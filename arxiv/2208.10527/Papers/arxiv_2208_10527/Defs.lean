module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico G. Leumer, "On symmetric Tetranacci
   polynomials in mathematics and physics", arXiv:2208.10527, https://arxiv.org/abs/2208.10527,
   DOI: https://doi.org/10.1088/1751-8121/acfbcd. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import PaperLib.Analysis.Toeplitz.Basic

/-!
# Symmetric Tetranacci Polynomials: Core Definitions and Basic Basis

Defines symmetric Tetranacci sequences `IsSymTetranacci` and `symTetranacci` over an arbitrary
commutative ring via `Mathlib.Algebra.LinearRecurrence`, the basic Tetranacci basis
`basicTetranacci`, the rescaled Chebyshev-S generalized Fibonacci polynomials `genFibPoly`, and
the boundary-perturbed pentadiagonal Toeplitz matrix `boundaryPerturbedToeplitz`.

## Main declarations

- `IsSymTetranacci`: two-sided symmetric fourth-order recurrence predicate on `ℤ → R`.
- `symTetranacciRecurrence`, `symTetranacci`: canonical solution via `LinearRecurrence`.
- `basicTetranacci`: the four selective basic Tetranacci sequences `T_i(j)` (`i ∈ {-2, -1, 0, 1}`).
- `IsSymTetranacci.eq_sum_basicTetranacci`: expansion `ξ j = ∑ i ∈ {-2,-1,0,1}, ξ i * T_i(j)`.
- `genFibPoly`: generalized Fibonacci polynomial `φ(S, j)` via `Polynomial.Chebyshev.S`.
- `boundaryPerturbedToeplitz`: `N × N` symmetric pentadiagonal Toeplitz matrix with boundary shifts.

## Source correspondence

- `Tetranacci.tex` (`arXiv:2208.10527`):
  - Section 1, eq. (3) (`equation: Toeplitz like matrix`): `boundaryPerturbedToeplitz`.
  - Section 2, Definition 2.1 (`def.: Tetranacci polynomial`) and eqs. (5a)–(5c):
    `IsSymTetranacci`, `symTetranacci`, `symTetranacci_two`, `symTetranacci_three`,
    `symTetranacci_four`.
  - Section 2, Definition 2.2 (`definition: the basic tetranacci polynomials`), Table 1, and
    Corollary 1 (`corollary: closed form for xij`): `basicTetranacci`,
    `basicTetranacci_init`, `IsSymTetranacci.eq_sum_basicTetranacci`.
  - Section 3, eq. (26) (`equation: hidden Fibonacci polynomials`), Proposition 2
    (`proposition: varphi is odd in j`), Table 2: `genFibPoly`, `genFibPoly_neg`.

## Formalization Notes

None in the definitions of this module.
-/

public section

namespace Papers.arxiv_2208_10527

open Polynomial

section TetranacciRecurrence

variable {R : Type*} [CommRing R]

/-- A two-sided sequence `ξ : ℤ → R` satisfies the symmetric Tetranacci recurrence with parameters
`ζ η : R` when `ξ (j + 2) = ζ * ξ j - ξ (j - 2) + η * (ξ (j + 1) + ξ (j - 1))` for all
`j : ℤ`. -/
def IsSymTetranacci (ζ η : R) (ξ : ℤ → R) : Prop :=
  ∀ j : ℤ, ξ (j + 2) = ζ * ξ j - ξ (j - 2) + η * (ξ (j + 1) + ξ (j - 1))

theorem isSymTetranacci_def (ζ η : R) (ξ : ℤ → R) :
    IsSymTetranacci ζ η ξ ↔
      ∀ j : ℤ, ξ (j + 2) = ζ * ξ j - ξ (j - 2) + η * (ξ (j + 1) + ξ (j - 1)) :=
  Iff.rfl

@[simp]
theorem isSymTetranacci_iff (ζ η : R) (ξ : ℤ → R) :
    IsSymTetranacci ζ η ξ ↔
      ∀ j : ℤ, ξ (j + 2) = ζ * ξ j - ξ (j - 2) + η * (ξ (j + 1) + ξ (j - 1)) :=
  Iff.rfl

/-- Backward recurrence identity satisfied by any symmetric Tetranacci sequence. -/
theorem IsSymTetranacci.sub_two {ζ η : R} {ξ : ℤ → R} (h : IsSymTetranacci ζ η ξ) (j : ℤ) :
    ξ (j - 2) = ζ * ξ j - ξ (j + 2) + η * (ξ (j + 1) + ξ (j - 1)) := by
  have hj := h j
  rw [hj]
  ring

/-- The zero sequence satisfies the symmetric Tetranacci recurrence. -/
theorem isSymTetranacci_zero (ζ η : R) : IsSymTetranacci ζ η (0 : ℤ → R) := by
  intro j
  simp

/-- Sum of two symmetric Tetranacci sequences. -/
theorem IsSymTetranacci.add {ζ η : R} {ξ₁ ξ₂ : ℤ → R} (h₁ : IsSymTetranacci ζ η ξ₁)
    (h₂ : IsSymTetranacci ζ η ξ₂) : IsSymTetranacci ζ η (ξ₁ + ξ₂) := by
  intro j
  simp only [Pi.add_apply, h₁ j, h₂ j]
  ring

/-- Negation of a symmetric Tetranacci sequence. -/
theorem IsSymTetranacci.neg {ζ η : R} {ξ : ℤ → R} (h : IsSymTetranacci ζ η ξ) :
    IsSymTetranacci ζ η (-ξ) := by
  intro j
  simp only [Pi.neg_apply, h j]
  ring

/-- Difference of two symmetric Tetranacci sequences. -/
theorem IsSymTetranacci.sub {ζ η : R} {ξ₁ ξ₂ : ℤ → R} (h₁ : IsSymTetranacci ζ η ξ₁)
    (h₂ : IsSymTetranacci ζ η ξ₂) : IsSymTetranacci ζ η (ξ₁ - ξ₂) := by
  intro j
  simp only [Pi.sub_apply, h₁ j, h₂ j]
  ring

/-- Scalar multiple of a symmetric Tetranacci sequence. -/
theorem IsSymTetranacci.smul {ζ η : R} (c : R) {ξ : ℤ → R} (h : IsSymTetranacci ζ η ξ) :
    IsSymTetranacci ζ η (c • ξ) := by
  intro j
  simp only [Pi.smul_apply, smul_eq_mul, h j]
  ring

/-- Index shift preserves the symmetric Tetranacci recurrence. -/
theorem IsSymTetranacci.shift {ζ η : R} {ξ : ℤ → R} (h : IsSymTetranacci ζ η ξ) (k : ℤ) :
    IsSymTetranacci ζ η (fun j ↦ ξ (j + k)) := by
  intro j
  simpa [add_assoc, add_comm, add_left_comm, sub_eq_add_neg] using h (j + k)

/-- Index reflection `j ↦ ξ (m - j)` preserves the symmetric Tetranacci recurrence. -/
theorem IsSymTetranacci.reflect {ζ η : R} {ξ : ℤ → R} (h : IsSymTetranacci ζ η ξ) (m : ℤ) :
    IsSymTetranacci ζ η (fun j ↦ ξ (m - j)) := by
  intro j
  dsimp only
  have hrec := h.sub_two (m - j)
  have h1 : m - (j + 2) = m - j - 2 := by ring
  have h2 : m - (j - 2) = m - j + 2 := by ring
  have h3 : m - (j + 1) = m - j - 1 := by ring
  have h4 : m - (j - 1) = m - j + 1 := by ring
  rw [h1, h2, h3, h4, hrec]
  ring

/-- Two symmetric Tetranacci sequences agreeing on four consecutive integers agree everywhere on
`ℤ`. -/
theorem IsSymTetranacci.eq_of_eq_four_consec {ζ η : R} {ξ₁ ξ₂ : ℤ → R}
    (h₁ : IsSymTetranacci ζ η ξ₁) (h₂ : IsSymTetranacci ζ η ξ₂) (a : ℤ)
    (heq : ∀ k : Fin 4, ξ₁ (a + k) = ξ₂ (a + k)) : ∀ j : ℤ, ξ₁ j = ξ₂ j := by
  have hfwd : ∀ n : ℕ, ξ₁ (a + n) = ξ₂ (a + n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n 4 with hn | hn
      · exact heq ⟨n, hn⟩
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
        have hm0 : a + ((m + 4 : ℕ) : ℤ) = (a + m + 2) + 2 := by push_cast; ring
        have hm1 : (a + m + 2) - 2 = a + (m : ℤ) := by ring
        have hm2 : (a + m + 2) + 1 = a + ((m + 3 : ℕ) : ℤ) := by push_cast; ring
        have hm3 : (a + m + 2) - 1 = a + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        have hm4 : (a + m + 2) = a + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [hm0, h₁ (a + m + 2), h₂ (a + m + 2), hm1, hm2, hm3, hm4]
        rw [ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega), ih (m + 3) (by omega)]
  have hbwd : ∀ n : ℕ, ξ₁ (a + 3 - n) = ξ₂ (a + 3 - n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n 4 with hn | hn
      · have : a + 3 - (n : ℤ) = a + ((3 - n : ℕ) : ℤ) := by omega
        rw [this]
        exact heq ⟨3 - n, by omega⟩
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
        have hm0 : a + 3 - ((m + 4 : ℕ) : ℤ) = (a + 1 - m) - 2 := by push_cast; ring
        have hm1 : (a + 1 - m) + 2 = a + 3 - (m : ℤ) := by ring
        have hm2 : (a + 1 - m) + 1 = a + 3 - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        have hm3 : (a + 1 - m) - 1 = a + 3 - ((m + 3 : ℕ) : ℤ) := by push_cast; ring
        have hm4 : (a + 1 - m) = a + 3 - ((m + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [hm0, h₁.sub_two (a + 1 - m), h₂.sub_two (a + 1 - m), hm1, hm2, hm3, hm4]
        rw [ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega), ih (m + 3) (by omega)]
  intro j
  rcases le_or_gt a j with haj | haj
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr haj)
    have hj : j = a + n := by omega
    rw [hj]
    exact hfwd n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (by omega : j ≤ a + 3))
    have hj : j = a + 3 - n := by omega
    rw [hj]
    exact hbwd n

/-- Uniqueness from the standard initial index window `{-2, -1, 0, 1}`. -/
theorem IsSymTetranacci.eq_of_eq_init {ζ η : R} {ξ₁ ξ₂ : ℤ → R} (h₁ : IsSymTetranacci ζ η ξ₁)
    (h₂ : IsSymTetranacci ζ η ξ₂) (hm2 : ξ₁ (-2) = ξ₂ (-2)) (hm1 : ξ₁ (-1) = ξ₂ (-1))
    (h0 : ξ₁ 0 = ξ₂ 0) (h1 : ξ₁ 1 = ξ₂ 1) : ∀ j : ℤ, ξ₁ j = ξ₂ j := by
  refine h₁.eq_of_eq_four_consec h₂ (-2) fun k ↦ ?_
  fin_cases k
  · simpa using hm2
  · simpa using hm1
  · simpa using h0
  · simpa using h1

/-- Canonical fourth-order `LinearRecurrence R` governing one-sided symmetric Tetranacci shifts:
`u (n + 4) = -u n + η * u (n + 1) + ζ * u (n + 2) + η * u (n + 3)`. -/
@[expose] def symTetranacciRecurrence (ζ η : R) : LinearRecurrence R where
  order := 4
  coeffs := ![-1, η, ζ, η]

@[simp]
theorem symTetranacciRecurrence_order (ζ η : R) :
    (symTetranacciRecurrence ζ η).order = 4 :=
  rfl

theorem symTetranacciRecurrence_isSolution_iff (ζ η : R) (u : ℕ → R) :
    (symTetranacciRecurrence ζ η).IsSolution u ↔
      ∀ n : ℕ, u (n + 4) = ζ * u (n + 2) - u n + η * (u (n + 3) + u (n + 1)) := by
  rw [LinearRecurrence.IsSolution]
  refine forall_congr' fun n ↦ ?_
  rw [symTetranacciRecurrence]
  dsimp only
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linear_combination h

/-- Constructive two-sided symmetric Tetranacci sequence on `ℤ → R` specified by parameters
`ζ η` and initial values `gNeg2, gNeg1, g0, g1` at indices `-2, -1, 0, 1`. -/
def symTetranacci (ζ η gNeg2 gNeg1 g0 g1 : R) (j : ℤ) : R :=
  if (-2 : ℤ) ≤ j then
    (symTetranacciRecurrence ζ η).mkSol ![gNeg2, gNeg1, g0, g1] (j + 2).toNat
  else
    (symTetranacciRecurrence ζ η).mkSol ![g1, g0, gNeg1, gNeg2] (1 - j).toNat

theorem symTetranacci_def (ζ η gNeg2 gNeg1 g0 g1 : R) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 = fun j : ℤ ↦
      if (-2 : ℤ) ≤ j then
        (symTetranacciRecurrence ζ η).mkSol ![gNeg2, gNeg1, g0, g1] (j + 2).toNat
      else
        (symTetranacciRecurrence ζ η).mkSol ![g1, g0, gNeg1, gNeg2] (1 - j).toNat := by
  funext j
  simp only [symTetranacci]

private theorem mkSol_fwd_step (ζ η gNeg2 gNeg1 g0 g1 : R) (n : ℕ) :
    (symTetranacciRecurrence ζ η).mkSol ![gNeg2, gNeg1, g0, g1] (n + 4) =
      ζ * (symTetranacciRecurrence ζ η).mkSol ![gNeg2, gNeg1, g0, g1] (n + 2) -
        (symTetranacciRecurrence ζ η).mkSol ![gNeg2, gNeg1, g0, g1] n +
      η * ((symTetranacciRecurrence ζ η).mkSol ![gNeg2, gNeg1, g0, g1] (n + 3) +
        (symTetranacciRecurrence ζ η).mkSol ![gNeg2, gNeg1, g0, g1] (n + 1)) :=
  (symTetranacciRecurrence_isSolution_iff ζ η _).mp
    ((symTetranacciRecurrence ζ η).is_sol_mkSol _) n

private theorem mkSol_bwd_step (ζ η gNeg2 gNeg1 g0 g1 : R) (n : ℕ) :
    (symTetranacciRecurrence ζ η).mkSol ![g1, g0, gNeg1, gNeg2] (n + 4) =
      ζ * (symTetranacciRecurrence ζ η).mkSol ![g1, g0, gNeg1, gNeg2] (n + 2) -
        (symTetranacciRecurrence ζ η).mkSol ![g1, g0, gNeg1, gNeg2] n +
      η * ((symTetranacciRecurrence ζ η).mkSol ![g1, g0, gNeg1, gNeg2] (n + 3) +
        (symTetranacciRecurrence ζ η).mkSol ![g1, g0, gNeg1, gNeg2] (n + 1)) :=
  (symTetranacciRecurrence_isSolution_iff ζ η _).mp
    ((symTetranacciRecurrence ζ η).is_sol_mkSol _) n

@[simp]
theorem symTetranacci_neg_two (ζ η gNeg2 gNeg1 g0 g1 : R) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 (-2) = gNeg2 := by
  have h := (symTetranacciRecurrence ζ η).mkSol_eq_init ![gNeg2, gNeg1, g0, g1] ⟨0, by simp⟩
  simpa [symTetranacci] using h

@[simp]
theorem symTetranacci_neg_one (ζ η gNeg2 gNeg1 g0 g1 : R) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 (-1) = gNeg1 := by
  have h := (symTetranacciRecurrence ζ η).mkSol_eq_init ![gNeg2, gNeg1, g0, g1] ⟨1, by simp⟩
  simpa [symTetranacci] using h

@[simp]
theorem symTetranacci_zero (ζ η gNeg2 gNeg1 g0 g1 : R) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 0 = g0 := by
  have h := (symTetranacciRecurrence ζ η).mkSol_eq_init ![gNeg2, gNeg1, g0, g1] ⟨2, by simp⟩
  simpa [symTetranacci] using h

@[simp]
theorem symTetranacci_one (ζ η gNeg2 gNeg1 g0 g1 : R) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 1 = g1 := by
  have h := (symTetranacciRecurrence ζ η).mkSol_eq_init ![gNeg2, gNeg1, g0, g1] ⟨3, by simp⟩
  simpa [symTetranacci] using h

private theorem symTetranacci_eq_neg (ζ η gNeg2 gNeg1 g0 g1 : R) {j : ℤ} (hj : j ≤ 1) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 j =
      (symTetranacciRecurrence ζ η).mkSol ![g1, g0, gNeg1, gNeg2] (1 - j).toNat := by
  rcases lt_or_ge j (-2) with hlt | hge
  · have hnot : ¬ ((-2 : ℤ) ≤ j) := by omega
    simp only [symTetranacci, hnot, ↓reduceIte]
  · have hcases : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hb := (symTetranacciRecurrence ζ η).mkSol_eq_init ![g1, g0, gNeg1, gNeg2] ⟨3, by simp⟩
      simpa using hb.symm
    · have hb := (symTetranacciRecurrence ζ η).mkSol_eq_init ![g1, g0, gNeg1, gNeg2] ⟨2, by simp⟩
      simpa using hb.symm
    · have hb := (symTetranacciRecurrence ζ η).mkSol_eq_init ![g1, g0, gNeg1, gNeg2] ⟨1, by simp⟩
      simpa using hb.symm
    · have hb := (symTetranacciRecurrence ζ η).mkSol_eq_init ![g1, g0, gNeg1, gNeg2] ⟨0, by simp⟩
      simpa using hb.symm

/-- `symTetranacci` satisfies `IsSymTetranacci` for all `j : ℤ`. -/
theorem symTetranacci_isSymTetranacci (ζ η gNeg2 gNeg1 g0 g1 : R) :
    IsSymTetranacci ζ η (symTetranacci ζ η gNeg2 gNeg1 g0 g1) := by
  intro j
  rcases le_or_gt (0 : ℤ) j with hj | hj
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hj
    subst hn
    have h0 : (-2 : ℤ) ≤ (n : ℤ) + 2 := by omega
    have h1 : (-2 : ℤ) ≤ (n : ℤ) := by omega
    have h2 : (-2 : ℤ) ≤ (n : ℤ) - 2 := by omega
    have h3 : (-2 : ℤ) ≤ (n : ℤ) + 1 := by omega
    have h4 : (-2 : ℤ) ≤ (n : ℤ) - 1 := by omega
    simp only [symTetranacci, h0, h1, h2, h3, h4, ↓reduceIte]
    have t0 : ((n : ℤ) + 2 + 2).toNat = n + 4 := by omega
    have t1 : ((n : ℤ) + 2).toNat = n + 2 := by omega
    have t2 : ((n : ℤ) - 2 + 2).toNat = n := by omega
    have t3 : ((n : ℤ) + 1 + 2).toNat = n + 3 := by omega
    have t4 : ((n : ℤ) - 1 + 2).toNat = n + 1 := by omega
    rw [t0, t1, t2, t3, t4]
    exact mkSol_fwd_step ζ η gNeg2 gNeg1 g0 g1 n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -1 - j)
    have hj_eq : j = -1 - (n : ℤ) := by omega
    rw [hj_eq]
    rw [symTetranacci_eq_neg _ _ _ _ _ _ (by omega),
      symTetranacci_eq_neg _ _ _ _ _ _ (by omega),
      symTetranacci_eq_neg _ _ _ _ _ _ (by omega),
      symTetranacci_eq_neg _ _ _ _ _ _ (by omega),
      symTetranacci_eq_neg _ _ _ _ _ _ (by omega)]
    have t0 : (1 - (-1 - (n : ℤ) + 2)).toNat = n := by omega
    have t1 : (1 - (-1 - (n : ℤ))).toNat = n + 2 := by omega
    have t2 : (1 - (-1 - (n : ℤ) - 2)).toNat = n + 4 := by omega
    have t3 : (1 - (-1 - (n : ℤ) + 1)).toNat = n + 1 := by omega
    have t4 : (1 - (-1 - (n : ℤ) - 1)).toNat = n + 3 := by omega
    rw [t0, t1, t2, t3, t4]
    have hrec := mkSol_bwd_step ζ η gNeg2 gNeg1 g0 g1 n
    rw [hrec]
    ring

/-- Recurrence step for `symTetranacci` at any `j : ℤ`. -/
theorem symTetranacci_add_two (ζ η gNeg2 gNeg1 g0 g1 : R) (j : ℤ) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 (j + 2) =
      ζ * symTetranacci ζ η gNeg2 gNeg1 g0 g1 j -
        symTetranacci ζ η gNeg2 gNeg1 g0 g1 (j - 2) +
      η * (symTetranacci ζ η gNeg2 gNeg1 g0 g1 (j + 1) +
        symTetranacci ζ η gNeg2 gNeg1 g0 g1 (j - 1)) :=
  symTetranacci_isSymTetranacci ζ η gNeg2 gNeg1 g0 g1 j

/-- Backward recurrence step for `symTetranacci` at any `j : ℤ`. -/
theorem symTetranacci_sub_two (ζ η gNeg2 gNeg1 g0 g1 : R) (j : ℤ) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 (j - 2) =
      ζ * symTetranacci ζ η gNeg2 gNeg1 g0 g1 j -
        symTetranacci ζ η gNeg2 gNeg1 g0 g1 (j + 2) +
      η * (symTetranacci ζ η gNeg2 gNeg1 g0 g1 (j + 1) +
        symTetranacci ζ η gNeg2 gNeg1 g0 g1 (j - 1)) :=
  (symTetranacci_isSymTetranacci ζ η gNeg2 gNeg1 g0 g1).sub_two j

/-- Explicit formula for `ξ₂` in terms of initial values at `-2, -1, 0, 1`. -/
theorem symTetranacci_two (ζ η gNeg2 gNeg1 g0 g1 : R) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 2 = -gNeg2 + η * gNeg1 + ζ * g0 + η * g1 := by
  have h := symTetranacci_add_two ζ η gNeg2 gNeg1 g0 g1 0
  simp only [zero_add, zero_sub, symTetranacci_zero, symTetranacci_neg_two, symTetranacci_one,
    symTetranacci_neg_one] at h
  rw [h]
  ring

/-- Explicit formula for `ξ₃` in terms of initial values at `-2, -1, 0, 1`. -/
theorem symTetranacci_three (ζ η gNeg2 gNeg1 g0 g1 : R) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 3 =
      -η * gNeg2 + (η ^ 2 - 1) * gNeg1 + η * (ζ + 1) * g0 + (η ^ 2 + ζ) * g1 := by
  have h := symTetranacci_add_two ζ η gNeg2 gNeg1 g0 g1 1
  have h2 := symTetranacci_two ζ η gNeg2 gNeg1 g0 g1
  simp only [show (1 : ℤ) + 2 = 3 from rfl, show (1 : ℤ) - 2 = -1 from rfl,
    show (1 : ℤ) + 1 = 2 from rfl, show (1 : ℤ) - 1 = 0 from rfl,
    symTetranacci_one, symTetranacci_neg_one, symTetranacci_zero] at h
  rw [h, h2]
  ring

/-- Explicit formula for `ξ₄` in terms of initial values at `-2, -1, 0, 1`. -/
theorem symTetranacci_four (ζ η gNeg2 gNeg1 g0 g1 : R) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 4 =
      -(η ^ 2 + ζ) * gNeg2 + η * (η ^ 2 + ζ - 1) * gNeg1 +
        (ζ + 1) * (ζ - 1 + η ^ 2) * g0 + η * (η ^ 2 + 2 * ζ + 1) * g1 := by
  have h := symTetranacci_add_two ζ η gNeg2 gNeg1 g0 g1 2
  have h2 := symTetranacci_two ζ η gNeg2 gNeg1 g0 g1
  have h3 := symTetranacci_three ζ η gNeg2 gNeg1 g0 g1
  simp only [show (2 : ℤ) + 2 = 4 from rfl, show (2 : ℤ) - 2 = 0 from rfl,
    show (2 : ℤ) + 1 = 3 from rfl, show (2 : ℤ) - 1 = 1 from rfl,
    symTetranacci_zero, symTetranacci_one] at h
  rw [h, h2, h3]
  ring

/-- Any sequence satisfying `IsSymTetranacci` equals `symTetranacci` with its initial values at
`-2, -1, 0, 1`. -/
theorem IsSymTetranacci.eq_symTetranacci {ζ η : R} {ξ : ℤ → R} (h : IsSymTetranacci ζ η ξ) :
    ∀ j : ℤ, ξ j = symTetranacci ζ η (ξ (-2)) (ξ (-1)) (ξ 0) (ξ 1) j := by
  refine h.eq_of_eq_init (symTetranacci_isSymTetranacci ζ η _ _ _ _) ?_ ?_ ?_ ?_ <;> simp

end TetranacciRecurrence

section BasicTetranacci

variable {R : Type*} [CommRing R]

/-- The basic Tetranacci polynomial `T_i(j)` (`i ∈ {-2, -1, 0, 1}`), uniquely determined by the
symmetric Tetranacci recurrence and the selective property `T_i(j) = δ_{ij}` for
`i, j ∈ {-2, -1, 0, 1}`. For `i ∉ {-2, -1, 0, 1}` this returns `0`. -/
def basicTetranacci (ζ η : R) (i j : ℤ) : R :=
  symTetranacci ζ η
    (if i = -2 then 1 else 0)
    (if i = -1 then 1 else 0)
    (if i = 0 then 1 else 0)
    (if i = 1 then 1 else 0) j

theorem basicTetranacci_def (ζ η : R) (i j : ℤ) :
    basicTetranacci ζ η i j =
      symTetranacci ζ η
        (if i = -2 then 1 else 0)
        (if i = -1 then 1 else 0)
        (if i = 0 then 1 else 0)
        (if i = 1 then 1 else 0) j := by
  rw [basicTetranacci]

/-- Each `basicTetranacci ζ η i` satisfies the symmetric Tetranacci recurrence. -/
theorem basicTetranacci_isSymTetranacci (ζ η : R) (i : ℤ) :
    IsSymTetranacci ζ η (basicTetranacci ζ η i) :=
  symTetranacci_isSymTetranacci ζ η _ _ _ _

/-- Selective property at `j = -2`: `T_i(-2) = δ_{i, -2}`. -/
@[simp]
theorem basicTetranacci_neg_two (ζ η : R) (i : ℤ) :
    basicTetranacci ζ η i (-2) = if i = -2 then 1 else 0 := by
  simp [basicTetranacci]

/-- Selective property at `j = -1`: `T_i(-1) = δ_{i, -1}`. -/
@[simp]
theorem basicTetranacci_neg_one (ζ η : R) (i : ℤ) :
    basicTetranacci ζ η i (-1) = if i = -1 then 1 else 0 := by
  simp [basicTetranacci]

/-- Selective property at `j = 0`: `T_i(0) = δ_{i, 0}`. -/
@[simp]
theorem basicTetranacci_zero (ζ η : R) (i : ℤ) :
    basicTetranacci ζ η i 0 = if i = 0 then 1 else 0 := by
  simp [basicTetranacci]

/-- Selective property at `j = 1`: `T_i(1) = δ_{i, 1}`. -/
@[simp]
theorem basicTetranacci_one (ζ η : R) (i : ℤ) :
    basicTetranacci ζ η i 1 = if i = 1 then 1 else 0 := by
  simp [basicTetranacci]

/-- Selective property on the initial window `j ∈ {-2, -1, 0, 1}` for any `i : ℤ`. -/
theorem basicTetranacci_init (ζ η : R) (i : ℤ) {j : ℤ}
    (hj : j ∈ ({-2, -1, 0, 1} : Finset ℤ)) :
    basicTetranacci ζ η i j = if i = j then 1 else 0 := by
  fin_cases hj <;> simp

/-- Recurrence step for `basicTetranacci ζ η i`. -/
theorem basicTetranacci_add_two (ζ η : R) (i j : ℤ) :
    basicTetranacci ζ η i (j + 2) =
      ζ * basicTetranacci ζ η i j - basicTetranacci ζ η i (j - 2) +
        η * (basicTetranacci ζ η i (j + 1) + basicTetranacci ζ η i (j - 1)) :=
  basicTetranacci_isSymTetranacci ζ η i j

/-- Backward recurrence step for `basicTetranacci ζ η i`. -/
theorem basicTetranacci_sub_two (ζ η : R) (i j : ℤ) :
    basicTetranacci ζ η i (j - 2) =
      ζ * basicTetranacci ζ η i j - basicTetranacci ζ η i (j + 2) +
        η * (basicTetranacci ζ η i (j + 1) + basicTetranacci ζ η i (j - 1)) :=
  (basicTetranacci_isSymTetranacci ζ η i).sub_two j

/-- Values of `T_i(-3)` for `i = -2, -1, 0, 1`. -/
theorem basicTetranacci_neg_three (ζ η : R) :
    basicTetranacci ζ η (-2) (-3) = η ∧
      basicTetranacci ζ η (-1) (-3) = ζ ∧
      basicTetranacci ζ η 0 (-3) = η ∧
      basicTetranacci ζ η 1 (-3) = -1 := by
  have h0 := basicTetranacci_sub_two ζ η (-2) (-1)
  have h1 := basicTetranacci_sub_two ζ η (-1) (-1)
  have h2 := basicTetranacci_sub_two ζ η 0 (-1)
  have h3 := basicTetranacci_sub_two ζ η 1 (-1)
  simp only [show (-1 : ℤ) - 2 = -3 from rfl, show (-1 : ℤ) + 2 = 1 from rfl,
    show (-1 : ℤ) + 1 = 0 from rfl, show (-1 : ℤ) - 1 = -2 from rfl,
    basicTetranacci_neg_one, basicTetranacci_one, basicTetranacci_zero,
    basicTetranacci_neg_two] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  exact ⟨by linear_combination h0, by linear_combination h1,
    by linear_combination h2, by linear_combination h3⟩

/-- Values of `T_i(2)` for `i = -2, -1, 0, 1`. -/
theorem basicTetranacci_two (ζ η : R) :
    basicTetranacci ζ η (-2) 2 = -1 ∧
      basicTetranacci ζ η (-1) 2 = η ∧
      basicTetranacci ζ η 0 2 = ζ ∧
      basicTetranacci ζ η 1 2 = η := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [basicTetranacci, symTetranacci_two]

/-- Every symmetric Tetranacci sequence expands as a linear combination of
`T_{-2}, T_{-1}, T_0, T_1`. -/
theorem IsSymTetranacci.eq_sum_basicTetranacci {ζ η : R} {ξ : ℤ → R}
    (h : IsSymTetranacci ζ η ξ) (j : ℤ) :
    ξ j = ξ (-2) * basicTetranacci ζ η (-2) j + ξ (-1) * basicTetranacci ζ η (-1) j +
      ξ 0 * basicTetranacci ζ η 0 j + ξ 1 * basicTetranacci ζ η 1 j := by
  let rhs : ℤ → R := fun k ↦
    ξ (-2) * basicTetranacci ζ η (-2) k + ξ (-1) * basicTetranacci ζ η (-1) k +
      ξ 0 * basicTetranacci ζ η 0 k + ξ 1 * basicTetranacci ζ η 1 k
  have hrhs : IsSymTetranacci ζ η rhs := by
    refine (((basicTetranacci_isSymTetranacci ζ η (-2)).smul (ξ (-2))).add
      ((basicTetranacci_isSymTetranacci ζ η (-1)).smul (ξ (-1)))).add
      (((basicTetranacci_isSymTetranacci ζ η 0).smul (ξ 0)).add
      ((basicTetranacci_isSymTetranacci ζ η 1).smul (ξ 1))) |>.shift 0 |> fun H ↦ ?_
    intro k
    simpa [rhs, add_assoc] using H k
  refine h.eq_of_eq_init hrhs ?_ ?_ ?_ ?_ j <;> simp [rhs]

/-- Explicit expansion of `symTetranacci` in terms of `basicTetranacci`. -/
theorem symTetranacci_eq_sum_basicTetranacci (ζ η gNeg2 gNeg1 g0 g1 : R) (j : ℤ) :
    symTetranacci ζ η gNeg2 gNeg1 g0 g1 j =
      gNeg2 * basicTetranacci ζ η (-2) j + gNeg1 * basicTetranacci ζ η (-1) j +
        g0 * basicTetranacci ζ η 0 j + g1 * basicTetranacci ζ η 1 j := by
  simpa using (symTetranacci_isSymTetranacci ζ η gNeg2 gNeg1 g0 g1).eq_sum_basicTetranacci j

end BasicTetranacci

section GeneralizedFibonacci

variable {R : Type*} [CommRing R]

/-- Generalized Fibonacci polynomial `φ(S, j)` solving `φ(j + 1) = S * φ(j) - φ(j - 1)` with
`φ(0) = 0`, `φ(1) = 1`, expressed via Mathlib's rescaled Chebyshev polynomial of the second kind
`Polynomial.Chebyshev.S R (j - 1)`. -/
noncomputable def genFibPoly (S : R) (j : ℤ) : R :=
  (Chebyshev.S R (j - 1)).eval S

theorem genFibPoly_def (S : R) (j : ℤ) :
    genFibPoly S j = (Chebyshev.S R (j - 1)).eval S := by
  rw [genFibPoly]

@[simp]
theorem genFibPoly_zero (S : R) : genFibPoly S 0 = 0 := by
  simp [genFibPoly]

@[simp]
theorem genFibPoly_one (S : R) : genFibPoly S 1 = 1 := by
  simp [genFibPoly]

@[simp]
theorem genFibPoly_neg_one (S : R) : genFibPoly S (-1) = -1 := by
  simp [genFibPoly]

@[simp]
theorem genFibPoly_two (S : R) : genFibPoly S 2 = S := by
  simp [genFibPoly]

@[simp]
theorem genFibPoly_neg_two (S : R) : genFibPoly S (-2) = -S := by
  have h := Chebyshev.S_neg_sub_one R 2
  norm_num at h
  simp [genFibPoly, show (-2 : ℤ) - 1 = -3 from rfl, h]

/-- Closed-form evaluation `genFibPoly S 3 = S ^ 2 - 1`. -/
theorem genFibPoly_three (S : R) : genFibPoly S 3 = S ^ 2 - 1 := by
  simp [genFibPoly, Chebyshev.S_two]

/-- Closed-form evaluation `genFibPoly S (-3) = -(S ^ 2 - 1)`. -/
theorem genFibPoly_neg_three (S : R) : genFibPoly S (-3) = -(S ^ 2 - 1) := by
  have h := Chebyshev.S_neg_sub_one R 3
  norm_num at h
  simp [genFibPoly, show (-3 : ℤ) - 1 = -4 from rfl, h, Chebyshev.S_two]

/-- Two-term recurrence `φ(j + 1) = S * φ(j) - φ(j - 1)` for all `j : ℤ`. -/
theorem genFibPoly_add_one (S : R) (j : ℤ) :
    genFibPoly S (j + 1) = S * genFibPoly S j - genFibPoly S (j - 1) := by
  have h := Chebyshev.S_add_one R (j - 1)
  have hj : (j + 1 : ℤ) - 1 = j := by ring
  have hj2 : (j - 1 : ℤ) - 1 = j - 2 := by ring
  rw [genFibPoly, genFibPoly, genFibPoly, hj]
  have h' := congr_arg (fun p : R[X] ↦ p.eval S) h
  simpa [show j - 1 + 1 = j from by ring, show j - 1 - 1 = j - 2 from by ring, hj2] using h'

/-- Odd parity of generalized Fibonacci polynomials: `φ(S, -j) = -φ(S, j)` for all `j : ℤ`. -/
theorem genFibPoly_neg (S : R) (j : ℤ) : genFibPoly S (-j) = -genFibPoly S j := by
  simp only [genFibPoly, Chebyshev.S_neg_sub_one, eval_neg]

/-- Evaluation at `S = 2`: `φ(2, j) = j` for all `j : ℤ`. -/
@[simp]
theorem genFibPoly_eval_two (j : ℤ) : genFibPoly (2 : R) j = (j : R) := by
  simp [genFibPoly]

/-- Evaluation at `S = -2`: `φ(-2, j) = (j - 1).negOnePow * j` for all `j : ℤ`. -/
theorem genFibPoly_eval_neg_two (j : ℤ) :
    genFibPoly (-2 : R) j = ((j - 1).negOnePow : R) * (j : R) := by
  simp [genFibPoly]

/-- Commutation of `genFibPoly` with ring homomorphisms. -/
theorem map_genFibPoly {T : Type*} [CommRing T] (f : R →+* T) (S : R) (j : ℤ) :
    f (genFibPoly S j) = genFibPoly (f S) j := by
  rw [genFibPoly, genFibPoly, ← Chebyshev.map_S f, Polynomial.eval_map, Polynomial.eval₂_hom]

/-- Cassini-type identity: `φ(S, j)^2 - φ(S, j - 1) * φ(S, j + 1) = 1`. -/
theorem genFibPoly_cassini (S : R) (j : ℤ) :
    genFibPoly S j ^ 2 - genFibPoly S (j - 1) * genFibPoly S (j + 1) = 1 := by
  have hs := congr_arg (fun p : R[X] ↦ p.eval S) (Chebyshev.S_sq_add_S_sq R (j - 1))
  have hrec := genFibPoly_add_one S j
  simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_one,
    show (j - 1 : ℤ) + 1 = j from by ring] at hs
  have g0 : (Chebyshev.S R (j - 2)).eval S = genFibPoly S (j - 1) := by
    rw [genFibPoly, show (j - 1 : ℤ) - 1 = j - 2 from by ring]
  have g1 : (Chebyshev.S R (j - 1)).eval S = genFibPoly S j := by rw [genFibPoly]
  have g2 : (Chebyshev.S R j).eval S = genFibPoly S (j + 1) := by
    rw [genFibPoly, show (j + 1 : ℤ) - 1 = j from by ring]
  rw [g1, g2] at hs
  linear_combination hs - genFibPoly S (j + 1) * hrec

end GeneralizedFibonacci

section BoundaryToeplitz

variable {R : Type*} [CommRing R]

/-- Symmetric pentadiagonal Toeplitz matrix `M(α, β)` of size `N × N`, with diagonal `c`, first
sub- and super-diagonals `b`, second sub- and super-diagonals `a`, and boundary shifts `-α` at
`(0, 0)` and `-β` at `(N - 1, N - 1)`, built on `Matrix.bandedToeplitz`. -/
def boundaryPerturbedToeplitz (N : ℕ) (a b c α β : R) : Matrix (Fin N) (Fin N) R :=
  Matrix.bandedToeplitz N 2 ![b, a] c ![b, a] -
    Matrix.of (fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then α else 0) -
    Matrix.of (fun i j ↦ if i.1 + 1 = N ∧ j.1 + 1 = N then β else 0)

theorem boundaryPerturbedToeplitz_def (N : ℕ) (a b c α β : R) :
    boundaryPerturbedToeplitz N a b c α β =
      Matrix.bandedToeplitz N 2 ![b, a] c ![b, a] -
        Matrix.of (fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then α else 0) -
        Matrix.of (fun i j ↦ if i.1 + 1 = N ∧ j.1 + 1 = N then β else 0) := by
  rw [boundaryPerturbedToeplitz]

@[simp]
theorem boundaryPerturbedToeplitz_zero_zero (N : ℕ) (a b c : R) :
    boundaryPerturbedToeplitz N a b c 0 0 =
      Matrix.bandedToeplitz N 2 ![b, a] c ![b, a] := by
  ext i j
  simp [boundaryPerturbedToeplitz]

/-- Entrywise formula for `boundaryPerturbedToeplitz`. -/
theorem boundaryPerturbedToeplitz_apply (N : ℕ) (a b c α β : R) (i j : Fin N) :
    boundaryPerturbedToeplitz N a b c α β i j =
      Matrix.bandedToeplitz N 2 ![b, a] c ![b, a] i j -
        (if i.1 = 0 ∧ j.1 = 0 then α else 0) -
        (if i.1 + 1 = N ∧ j.1 + 1 = N then β else 0) := by
  rw [boundaryPerturbedToeplitz]
  rfl

/-- `boundaryPerturbedToeplitz` is always symmetric (`Mᵀ = M`). -/
theorem boundaryPerturbedToeplitz_isSymm (N : ℕ) (a b c α β : R) :
    (boundaryPerturbedToeplitz N a b c α β).IsSymm := by
  rw [Matrix.IsSymm, boundaryPerturbedToeplitz_def]
  have hband := Matrix.isSymm_bandedToeplitz_of_eq (n := N) ![b, a] c
  rw [Matrix.IsSymm] at hband
  ext i j
  have hband_ij := congr_fun (congr_fun hband i) j
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply] at hband_ij ⊢
  rw [hband_ij]
  simp only [and_comm]

end BoundaryToeplitz

end Papers.arxiv_2208_10527
