module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mrinmoy Datta, Trygve Johnsen, "Codes from symmetric
polynomials", arXiv:2201.01930 (v3), https://arxiv.org/abs/2201.01930. Original
paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Fintype.Parity
public import Papers.arxiv_2201_01930.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Distinguished Zeros of Bivariate Symmetric Polynomials

This module formalizes the second half of Section 2 (lines 296–446) of Mrinmoy Datta and Trygve
Johnsen, *Codes from symmetric polynomials* (`arXiv:2201.01930v3`), giving the complete
classification of the number of distinguished zeros $|Z_{\mathbb{F}_q, D}(f)|$ for bivariate
symmetric polynomials $f = a_0 + a_1(x_1 + x_2) + a_2 x_1 x_2 \in \Sigma_2$ over finite fields of
odd and even characteristic, together with the exact enumeration of polynomials achieving each
possible distinguished zero count.

## Main declarations

* `Papers.arxiv_2201_01930.bivariateSymmPoly`: the bivariate symmetric polynomial
  $f = a_0 + a_1(x_1 + x_2) + a_2 x_1 x_2 \in \Sigma_2$.
* `Papers.arxiv_2201_01930.bivariateDisc`: the discriminant $\Delta = a_1^2 - a_0 a_2$.
* `Papers.arxiv_2201_01930.card_fieldDistinguishedZeros_bivariateSymmPoly_odd`: complete
  5-branch formula for $|Z_{\mathbb{F}_q, D}(f)|$ when $q$ is odd.
* `Papers.arxiv_2201_01930.bivariateZeroCount`: number of polynomials $f \in \Sigma_2$ over
  $F$ having exactly $z$ distinguished zeros.
* `Papers.arxiv_2201_01930.bivariateZeroCount_odd`,
  `Papers.arxiv_2201_01930.bivariateZeroCount_card_three`: distribution of distinguished zero
  counts over finite fields of odd characteristic ($q \ge 5$ and $q = 3$).
* `Papers.arxiv_2201_01930.card_fieldDistinguishedZeros_bivariateSymmPoly_even`: complete
  5-branch formula for $|Z_{\mathbb{F}_q, D}(f)|$ when $q$ is even.
* `Papers.arxiv_2201_01930.bivariateZeroCount_even`: distribution of distinguished zero counts
  over finite fields of even characteristic ($q \ge 4$).

## Source correspondence

* `main.tex`, Section 2 (lines 296–446):
  - Bivariate polynomial $f = a_0 + a_1(x_1 + x_2) + a_2 x_1 x_2$ and discriminant
    $\Delta = a_1^2 - a_0 a_2$ (lines 297, 374): `bivariateSymmPoly`, `eval_bivariateSymmPoly`,
    `bivariateDisc`.
  - Theorem 2.4 (, lines 296–337):
    `card_fieldDistinguishedZeros_bivariateSymmPoly_zero`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_const_ne_zero`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_odd_isSquare`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_odd_linear`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_odd_not_isSquare`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_odd_linear_or_not_isSquare`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_disc_eq_zero`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_odd`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_odd_eq_ite`.
  - Remark 2.5 (, lines 339–348), Table 1 (, lines 350–369), and
    $q = 3$ remark (line 370): `card_bivariateCoeff_const_ne_zero`,
    `card_bivariateCoeff_odd_isSquare`, `card_bivariateCoeff_linear`,
    `card_bivariateCoeff_odd_not_isSquare`, `card_bivariateCoeff_odd_linear_or_not_isSquare`,
    `card_bivariateCoeff_disc_eq_zero`, `card_bivariateCoeff_zero`, `bivariateZeroCount`,
    `bivariateZeroCount_odd`, `bivariateZeroCount_card_three`.
  - Theorem 2.6 (, lines 373–418):
    `card_fieldDistinguishedZeros_bivariateSymmPoly_even_linear_homog`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_even_zero_cases`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_even_linear_inhomog`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_even_disc_ne_zero`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_even`,
    `card_fieldDistinguishedZeros_bivariateSymmPoly_even_eq_ite`.
  - Table 2 (, lines 421–445): `card_bivariateCoeff_even_zero_cases`,
    `card_bivariateCoeff_even_linear_inhomog`, `card_bivariateCoeff_disc_ne_zero`,
    `bivariateZeroCount_even`.

## Formalization Notes

* In Table 1, the five rows list the zero counts $0$, $q - 3$, $q - 1$,
  $2(q - 1)$, and $q(q - 1)$ separately; as noted by the authors immediately after Table 1
  (line 370), these five values are pairwise distinct when $q \ge 5$ (`bivariateZeroCount_odd`),
  whereas when $q = 3$ the $0$ and $q - 3$ branches coincide and their polynomial counts add up
  to $(q - 1) + q(q - 1)^2 / 2 = 2 + 6 = 8$ (`bivariateZeroCount_card_three`).
* In Theorem 2.6, the hypothesis $q \ge 4$ is stated in the theorem header,
  although the 5-branch formula for $|Z_{\mathbb{F}_q, D}(f)|$ holds for all finite fields of
  characteristic $2$ (including $q = 2$); the condition $q \ge 4$ is needed only in Table 2
  (, `bivariateZeroCount_even`) to ensure that the five zero counts
  $0, q - 2, q, 2(q - 1), q(q - 1)$ are pairwise distinct.
-/

@[expose] public section

namespace Papers.arxiv_2201_01930

/-! ### 1. Bivariate symmetric polynomial and discriminant -/

/-- The bivariate symmetric polynomial
$f = a_0 \sigma_2^0 + a_1 \sigma_2^1 + a_2 \sigma_2^2 = a_0 + a_1(x_1 + x_2) + a_2 x_1 x_2 \in
k[x_1, x_2]$. -/
noncomputable def bivariateSymmPoly {k : Type*} [CommSemiring k] (a₀ a₁ a₂ : k) :
    MvPolynomial (Fin 2) k :=
  sigmaPoly ![a₀, a₁, a₂]

/-- Definitional unfolding of `bivariateSymmPoly`. -/
theorem bivariateSymmPoly_def {k : Type*} [CommSemiring k] (a₀ a₁ a₂ : k) :
    bivariateSymmPoly a₀ a₁ a₂ = sigmaPoly ![a₀, a₁, a₂] :=
  rfl

/-- Every bivariate symmetric polynomial `bivariateSymmPoly a₀ a₁ a₂` lies in $\Sigma_2$. -/
theorem bivariateSymmPoly_mem_sigmaSubspace {k : Type*} [CommSemiring k] (a₀ a₁ a₂ : k) :
    bivariateSymmPoly a₀ a₁ a₂ ∈ sigmaSubspace k 2 :=
  sigmaPoly_mem_sigmaSubspace _

private theorem eval_sigmaPoly_fin_one' {k : Type*} [CommSemiring k] (a : Fin 2 → k)
    (x : Fin 1 → k) :
    MvPolynomial.eval x (sigmaPoly (m := 1) a) = a 0 + a 1 * x 0 := by
  rw [sigmaPoly_def, map_sum, Fin.sum_univ_two]; simp

/-- Evaluating `bivariateSymmPoly a₀ a₁ a₂` at $x : \mathrm{Fin}\ 2 \to k$ yields
$a_0 + a_1(x_0 + x_1) + a_2(x_0 x_1)$. -/
@[simp, grind =]
theorem eval_bivariateSymmPoly {k : Type*} [CommSemiring k] (a₀ a₁ a₂ : k) (x : Fin 2 → k) :
    MvPolynomial.eval x (bivariateSymmPoly a₀ a₁ a₂) =
      a₀ + a₁ * (x 0 + x 1) + a₂ * (x 0 * x 1) := by
  rw [bivariateSymmPoly_def]
  have hx : x = Fin.snoc (α := fun _ ↦ k) ![x 0] (x 1) := by ext i; fin_cases i <;> rfl
  nth_rw 1 [hx]
  rw [eval_snoc_sigmaPoly, sigmaFirstPart_def, sigmaSecondPart_def,
    eval_sigmaPoly_fin_one', eval_sigmaPoly_fin_one']
  change (a₀ + a₁ * x 0) + x 1 * (a₁ + a₂ * x 0) = a₀ + a₁ * (x 0 + x 1) + a₂ * (x 0 * x 1)
  ring

@[simp, grind =]
theorem bivariateSymmPoly_zero {k : Type*} [CommSemiring k] :
    bivariateSymmPoly (0 : k) 0 0 = 0 := by
  rw [bivariateSymmPoly_def]
  have h0 : (![(0 : k), 0, 0] : Fin 3 → k) = 0 := by ext i; fin_cases i <;> rfl
  rw [h0, sigmaPoly_zero]

/-- Two bivariate symmetric polynomials are equal if and only if their coefficients agree. -/
theorem bivariateSymmPoly_eq_iff {k : Type*} [CommSemiring k] [Nontrivial k]
    {a₀ a₁ a₂ b₀ b₁ b₂ : k} :
    bivariateSymmPoly a₀ a₁ a₂ = bivariateSymmPoly b₀ b₁ b₂ ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  rw [bivariateSymmPoly_def, bivariateSymmPoly_def, (sigmaPoly_injective k 2).eq_iff]
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩; ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem bivariateSymmPoly_eq_zero_iff {k : Type*} [CommSemiring k] [Nontrivial k]
    {a₀ a₁ a₂ : k} :
    bivariateSymmPoly a₀ a₁ a₂ = 0 ↔ a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  rw [← bivariateSymmPoly_zero, bivariateSymmPoly_eq_iff]

/-- The discriminant $\Delta = a_1^2 - a_0 a_2$ of the bivariate symmetric polynomial
$a_0 + a_1(x_1 + x_2) + a_2 x_1 x_2$. -/
def bivariateDisc {k : Type*} [CommRing k] (a₀ a₁ a₂ : k) : k :=
  a₁ ^ 2 - a₀ * a₂

/-- Definitional unfolding of `bivariateDisc`. -/
theorem bivariateDisc_def {k : Type*} [CommRing k] (a₀ a₁ a₂ : k) :
    bivariateDisc a₀ a₁ a₂ = a₁ ^ 2 - a₀ * a₂ :=
  rfl

/-! ### 2. Distinguished zero counts in odd characteristic -/

private theorem finTwo_injective_iff {k : Type*} (x : Fin 2 → k) :
    Function.Injective x ↔ x 0 ≠ x 1 := by
  refine ⟨fun h hEq ↦ absurd (h hEq) (by decide), fun hne i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne hij).elim
  · exact (hne hij.symm).elim
  · rfl

private def bivariateZeroPairs {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    (a₀ a₁ a₂ : F) : Finset (F × F) :=
  Finset.univ.filter fun p : F × F ↦
    p.1 ≠ p.2 ∧ a₀ + a₁ * (p.1 + p.2) + a₂ * (p.1 * p.2) = 0

private theorem card_fieldDistinguishedZeros_bivariateSymmPoly_eq {F : Type*}
    [CommSemiring F] [Fintype F] [DecidableEq F] (a₀ a₁ a₂ : F) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card =
      (bivariateZeroPairs a₀ a₁ a₂).card := by
  have himg : bivariateZeroPairs a₀ a₁ a₂ =
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).image
        (fun x : Fin 2 → F ↦ (x 0, x 1)) := by
    ext ⟨x₀, x₁⟩
    simp only [bivariateZeroPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, mem_fieldDistinguishedZeros, finTwo_injective_iff,
      eval_bivariateSymmPoly, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, heval⟩; exact ⟨![x₀, x₁], ⟨hne, heval⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨hne, heval⟩, rfl, rfl⟩; exact ⟨hne, heval⟩
  rw [himg, Finset.card_image_of_injective]
  intro x y h
  rcases Prod.mk.injEq .. ▸ h with ⟨h0, h1⟩
  ext i; fin_cases i
  · exact h0
  · exact h1

private theorem arrangements_two (n : ℕ) : arrangements n 2 = n * (n - 1) := by
  cases n with
  | zero => rfl
  | succ m => rw [arrangements_succ, arrangements_one, Nat.add_sub_cancel]

/-- When $(a_0, a_1, a_2) = (0, 0, 0)$, the zero polynomial has $q(q - 1)$ distinguished zeros
over $F$. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_zero {F : Type*} [CommSemiring F]
    [Fintype F] [DecidableEq F] {a₀ a₁ a₂ : F} (h : (a₀, a₁, a₂) = (0, 0, 0)) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card =
      Fintype.card F * (Fintype.card F - 1) := by
  rcases Prod.mk.injEq .. ▸ h with ⟨rfl, h12⟩
  rcases Prod.mk.injEq .. ▸ h12 with ⟨rfl, rfl⟩
  have hEq : fieldDistinguishedZeros (bivariateSymmPoly (0 : F) 0 0) =
      gridDistinguishedPoints (Finset.univ : Finset F) 2 := by ext x; simp
  rw [hEq, card_gridDistinguishedPoints, Finset.card_univ, arrangements_two]

/-- A nonzero constant polynomial ($a_0 \neq 0$ and $a_1 = a_2 = 0$) has $0$ distinguished
zeros. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_const_ne_zero {F : Type*}
    [CommSemiring F] [Fintype F] [DecidableEq F] {a₀ a₁ a₂ : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ = 0) (ha₂ : a₂ = 0) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = 0 := by
  subst ha₁ ha₂
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_fieldDistinguishedZeros, eval_bivariateSymmPoly] at hx
  simp [ha₀] at hx

private def hyperbolaDistinguishedPairs {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (Δ : F) : Finset (F × F) :=
  Finset.univ.filter fun p : F × F ↦ p.1 ≠ p.2 ∧ p.1 * p.2 = Δ

private theorem card_bivariateZeroPairs_eq_hyperbola {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {a₀ a₁ a₂ : F} (ha₂ : a₂ ≠ 0) :
    (bivariateZeroPairs a₀ a₁ a₂).card =
      (hyperbolaDistinguishedPairs (bivariateDisc a₀ a₁ a₂)).card := by
  have himg : hyperbolaDistinguishedPairs (bivariateDisc a₀ a₁ a₂) =
      (bivariateZeroPairs a₀ a₁ a₂).image (fun p : F × F ↦ (a₂ * p.1 + a₁, a₂ * p.2 + a₁)) := by
    ext ⟨y₀, y₁⟩
    simp only [hyperbolaDistinguishedPairs, bivariateZeroPairs, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hprod⟩
      refine ⟨(y₀ - a₁) / a₂, (y₁ - a₁) / a₂, ⟨?_, ?_⟩,
        by rw [mul_div_cancel₀ _ ha₂, sub_add_cancel],
        by rw [mul_div_cancel₀ _ ha₂, sub_add_cancel]⟩
      · intro hEq
        apply hne
        have hEq' := congrArg (fun t ↦ a₂ * t + a₁) hEq
        simpa [mul_div_cancel₀ _ ha₂] using hEq'
      · have hid :
            a₂ * (a₀ + a₁ * ((y₀ - a₁) / a₂ + (y₁ - a₁) / a₂) +
              a₂ * (((y₀ - a₁) / a₂) * ((y₁ - a₁) / a₂))) =
              y₀ * y₁ - bivariateDisc a₀ a₁ a₂ := by
          have hy₀ : a₂ * ((y₀ - a₁) / a₂) = y₀ - a₁ := mul_div_cancel₀ _ ha₂
          have hy₁ : a₂ * ((y₁ - a₁) / a₂) = y₁ - a₁ := mul_div_cancel₀ _ ha₂
          unfold bivariateDisc
          calc
            a₂ * (a₀ + a₁ * ((y₀ - a₁) / a₂ + (y₁ - a₁) / a₂) +
                a₂ * (((y₀ - a₁) / a₂) * ((y₁ - a₁) / a₂)))
              = a₀ * a₂ + a₁ * (a₂ * ((y₀ - a₁) / a₂) + a₂ * ((y₁ - a₁) / a₂)) +
                  (a₂ * ((y₀ - a₁) / a₂)) * (a₂ * ((y₁ - a₁) / a₂)) := by ring
            _ = a₀ * a₂ + a₁ * ((y₀ - a₁) + (y₁ - a₁)) + (y₀ - a₁) * (y₁ - a₁) := by rw [hy₀, hy₁]
            _ = y₀ * y₁ - (a₁ ^ 2 - a₀ * a₂) := by ring
        have hzero :
            a₂ * (a₀ + a₁ * ((y₀ - a₁) / a₂ + (y₁ - a₁) / a₂) +
              a₂ * (((y₀ - a₁) / a₂) * ((y₁ - a₁) / a₂))) = 0 := by rw [hid, hprod, sub_self]
        exact (mul_eq_zero.mp hzero).resolve_left ha₂
    · rintro ⟨x₀, x₁, ⟨hne, heval⟩, rfl, rfl⟩
      refine ⟨fun hEq ↦ hne (mul_left_cancel₀ ha₂ (add_right_cancel hEq)), ?_⟩
      have hid : (a₂ * x₀ + a₁) * (a₂ * x₁ + a₁) - bivariateDisc a₀ a₁ a₂ =
          a₂ * (a₀ + a₁ * (x₀ + x₁) + a₂ * (x₀ * x₁)) := by unfold bivariateDisc; ring
      rw [← sub_eq_zero, hid, heval, mul_zero]
  rw [himg, Finset.card_image_of_injective]
  intro ⟨x₀, x₁⟩ ⟨z₀, z₁⟩ h
  rcases Prod.mk.injEq .. ▸ h with ⟨h0, h1⟩
  ext
  · exact mul_left_cancel₀ ha₂ (add_right_cancel h0)
  · exact mul_left_cancel₀ ha₂ (add_right_cancel h1)

/-- When $a_2 \neq 0$ and $\Delta = a_1^2 - a_0 a_2 = 0$, the bivariate symmetric polynomial has
$2(q - 1)$ distinguished zeros over $F$. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_disc_eq_zero {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {a₀ a₁ a₂ : F} (ha₂ : a₂ ≠ 0)
    (hΔ : bivariateDisc a₀ a₁ a₂ = 0) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card =
      2 * (Fintype.card F - 1) := by
  rw [card_fieldDistinguishedZeros_bivariateSymmPoly_eq,
    card_bivariateZeroPairs_eq_hyperbola ha₂, hΔ]
  let S₁ : Finset (F × F) := (Finset.univ.erase (0 : F)).image fun y ↦ ((0 : F), y)
  let S₂ : Finset (F × F) := (Finset.univ.erase (0 : F)).image fun y ↦ (y, (0 : F))
  have hunion : hyperbolaDistinguishedPairs (0 : F) = S₁ ∪ S₂ := by
    ext ⟨y₀, y₁⟩
    simp only [hyperbolaDistinguishedPairs, S₁, S₂, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true, mul_eq_zero, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact Or.inl ⟨y₁, hne.symm, rfl, rfl⟩
      · exact Or.inr ⟨y₀, hne, rfl, rfl⟩
    · rintro (⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
      · exact ⟨hy.symm, Or.inl rfl⟩
      · exact ⟨hy, Or.inr rfl⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨y₂, hy₂, hEq⟩
    rcases Prod.mk.injEq .. ▸ hEq with ⟨rfl, _⟩
    exact (Finset.mem_erase.mp hy₂).1 rfl
  have hcard₁ : S₁.card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.injEq .. ▸ h).2,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcard₂ : S₂.card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.injEq .. ▸ h).1,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂, two_mul]

private def squareRootFinset {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] (Δ : F) :
    Finset F :=
  Finset.univ.filter fun y : F ↦ y * y = Δ

private theorem squareRootFinset_subset_erase_zero {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {Δ : F} (hΔ : Δ ≠ 0) :
    squareRootFinset Δ ⊆ Finset.univ.erase 0 := by
  intro y hy
  rw [squareRootFinset, Finset.mem_filter] at hy
  rw [Finset.mem_erase]
  refine ⟨?_, Finset.mem_univ y⟩
  rintro rfl
  exact hΔ ((zero_mul (0 : F)).symm.trans hy.2).symm

private theorem card_hyperbolaDistinguishedPairs_of_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {Δ : F} (hΔ : Δ ≠ 0) :
    (hyperbolaDistinguishedPairs Δ).card =
      Fintype.card F - 1 - (squareRootFinset Δ).card := by
  have himg : hyperbolaDistinguishedPairs Δ =
      ((Finset.univ.erase (0 : F)) \ squareRootFinset Δ).image (fun y : F ↦ (y, Δ / y)) := by
    ext ⟨y₀, y₁⟩
    simp only [hyperbolaDistinguishedPairs, squareRootFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true, Finset.mem_image, Finset.mem_sdiff, Finset.mem_erase,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hprod⟩
      have hy₀ : y₀ ≠ 0 := by rintro rfl; exact hΔ ((zero_mul y₁).symm.trans hprod).symm
      refine ⟨y₀, ⟨hy₀, fun hsq ↦ hne (mul_left_cancel₀ hy₀ (hsq.trans hprod.symm))⟩, rfl, ?_⟩
      rw [← hprod, mul_div_cancel_left₀ y₁ hy₀]
    · rintro ⟨y, ⟨hy₀, hnsq⟩, rfl, rfl⟩
      refine ⟨fun hEq ↦ hnsq ?_, mul_div_cancel₀ Δ hy₀⟩
      calc
        y * y = y * (Δ / y) := by nth_rw 2 [hEq]
        _ = Δ := mul_div_cancel₀ Δ hy₀
  rw [himg, Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.injEq .. ▸ h).1,
    Finset.card_sdiff_of_subset (squareRootFinset_subset_erase_zero hΔ),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private theorem two_ne_zero_of_ringChar_ne_two {F : Type*} [NonAssocSemiring F] [Nontrivial F]
    (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  have hdvd2 : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by exact_mod_cast h2)
  have hndvd1 : ¬ ringChar F ∣ 1 := by rw [← ringChar.spec F 1]; simp
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  have hpos : 0 < ringChar F := Nat.pos_of_dvd_of_pos hdvd2 (by decide)
  have hne1 : ringChar F ≠ 1 := fun h1 ↦ hndvd1 (h1 ▸ dvd_rfl)
  omega

private theorem card_squareRootFinset_of_isSquare {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {Δ : F} (hsq : IsSquare Δ) (hΔ : Δ ≠ 0) :
    (squareRootFinset Δ).card = 2 := by
  rcases hsq with ⟨r, rfl⟩
  have hr : r ≠ 0 := by rintro rfl; exact hΔ (mul_zero 0)
  have hEq : squareRootFinset (r * r) = {r, -r} := by
    ext y
    simp only [squareRootFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    have hfac : y * y - r * r = (y - r) * (y + r) := by ring
    rw [← sub_eq_zero, hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hne : r ≠ -r := by
    intro h
    have h2r : (2 : F) * r = 0 := by
      calc
        (2 : F) * r = r + r := two_mul r
        _ = r + -r := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel r
    exact (mul_eq_zero.mp h2r).elim (two_ne_zero_of_ringChar_ne_two hchar) hr
  rw [hEq, Finset.card_pair hne]

private theorem card_squareRootFinset_of_not_isSquare {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {Δ : F} (hnsq : ¬ IsSquare Δ) :
    (squareRootFinset Δ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [squareRootFinset, Finset.mem_filter] at hy
  exact hnsq ⟨y, hy.2.symm⟩

/-- In odd characteristic, when $a_2 \neq 0$ and $\Delta = a_1^2 - a_0 a_2$ is a nonzero square in
$F$, the bivariate symmetric polynomial has $q - 3$ distinguished zeros. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_odd_isSquare {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hchar : ringChar F ≠ 2) {a₀ a₁ a₂ : F} (ha₂ : a₂ ≠ 0)
    (hsq : IsSquare (bivariateDisc a₀ a₁ a₂)) (hΔ : bivariateDisc a₀ a₁ a₂ ≠ 0) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = Fintype.card F - 3 := by
  rw [card_fieldDistinguishedZeros_bivariateSymmPoly_eq,
    card_bivariateZeroPairs_eq_hyperbola ha₂,
    card_hyperbolaDistinguishedPairs_of_ne_zero hΔ,
    card_squareRootFinset_of_isSquare hchar hsq hΔ]
  omega

/-- In odd characteristic, when $a_2 \neq 0$ and $\Delta = a_1^2 - a_0 a_2$ is a non-square in $F$,
the bivariate symmetric polynomial has $q - 1$ distinguished zeros. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_odd_not_isSquare {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {a₀ a₁ a₂ : F} (ha₂ : a₂ ≠ 0)
    (hnsq : ¬ IsSquare (bivariateDisc a₀ a₁ a₂)) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = Fintype.card F - 1 := by
  have hΔ : bivariateDisc a₀ a₁ a₂ ≠ 0 := fun h0 ↦ hnsq (h0 ▸ IsSquare.zero)
  rw [card_fieldDistinguishedZeros_bivariateSymmPoly_eq,
    card_bivariateZeroPairs_eq_hyperbola ha₂,
    card_hyperbolaDistinguishedPairs_of_ne_zero hΔ,
    card_squareRootFinset_of_not_isSquare hnsq, Nat.sub_zero]

/-- In odd characteristic, when $a_2 = 0$ and $a_1 \neq 0$, the linear bivariate symmetric
polynomial $a_0 + a_1(x_1 + x_2)$ has $q - 1$ distinguished zeros. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_odd_linear {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hchar : ringChar F ≠ 2) {a₀ a₁ a₂ : F}
    (ha₂ : a₂ = 0) (ha₁ : a₁ ≠ 0) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = Fintype.card F - 1 := by
  subst ha₂
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  rw [card_fieldDistinguishedZeros_bivariateSymmPoly_eq]
  let c : F := (-a₀ / a₁) / (2 : F)
  have h2c : -a₀ / a₁ - c = c := by
    have hmul : (2 : F) * c = -a₀ / a₁ := mul_div_cancel₀ _ h2
    calc
      -a₀ / a₁ - c = (2 : F) * c - c := by rw [hmul]
      _ = c := by ring
  have himg : bivariateZeroPairs a₀ a₁ 0 =
      (Finset.univ.erase c).image (fun x₀ : F ↦ (x₀, -a₀ / a₁ - x₀)) := by
    ext ⟨x₀, x₁⟩
    simp only [bivariateZeroPairs, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      zero_mul, add_zero, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, heval⟩
      have hx₁ : x₁ = -a₀ / a₁ - x₀ := by
        have h1 : a₁ * (x₀ + x₁) = -a₀ := eq_neg_of_add_eq_zero_right heval
        have h2' : x₀ + x₁ = -a₀ / a₁ := by rw [← h1, mul_div_cancel_left₀ _ ha₁]
        exact eq_sub_of_add_eq' h2'
      refine ⟨x₀, ?_, rfl, hx₁.symm⟩
      rintro rfl
      exact hne (hx₁.trans h2c).symm
    · rintro ⟨x, hxne, rfl, rfl⟩
      refine ⟨fun hEq ↦ hxne ?_, by rw [add_sub_cancel, mul_div_cancel₀ _ ha₁, add_neg_cancel]⟩
      have h2x : (2 : F) * x = -a₀ / a₁ := by
        calc
          (2 : F) * x = x + x := two_mul x
          _ = -a₀ / a₁ - x + x := by nth_rw 1 [hEq]
          _ = -a₀ / a₁ := sub_add_cancel _ _
      dsimp only [c]
      rw [← h2x, mul_div_cancel_left₀ _ h2]
  rw [himg, Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.injEq .. ▸ h).1,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- In odd characteristic, if either ($a_2 = 0$ and $a_1 \neq 0$) or ($a_2 \neq 0$ and $\Delta$ is
a nonzero non-square), then `bivariateSymmPoly a₀ a₁ a₂` has $q - 1$ distinguished zeros. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_odd_linear_or_not_isSquare {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (hchar : ringChar F ≠ 2) {a₀ a₁ a₂ : F}
    (h : (a₂ = 0 ∧ a₁ ≠ 0) ∨
      (a₂ ≠ 0 ∧ ¬ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0)) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = Fintype.card F - 1 := by
  rcases h with ⟨ha₂, ha₁⟩ | ⟨ha₂, hnsq, _⟩
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_odd_linear hchar ha₂ ha₁
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_odd_not_isSquare ha₂ hnsq

/-- Complete 5-branch classification of the number of distinguished zeros
$|Z_{F, D}(a_0 + a_1(x_1 + x_2) + a_2 x_1 x_2)|$ over a finite field $F$ of odd
characteristic. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) (a₀ a₁ a₂ : F) :
    ((a₀, a₁, a₂) = (0, 0, 0) →
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card =
        Fintype.card F * (Fintype.card F - 1)) ∧
    (a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0 →
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = 0) ∧
    (a₂ ≠ 0 ∧ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0 →
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = Fintype.card F - 3) ∧
    ((a₂ = 0 ∧ a₁ ≠ 0) ∨
      (a₂ ≠ 0 ∧ ¬ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0) →
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = Fintype.card F - 1) ∧
    (a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ = 0 →
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card =
        2 * (Fintype.card F - 1)) :=
  ⟨card_fieldDistinguishedZeros_bivariateSymmPoly_zero,
   fun ⟨ha₀, ha₁, ha₂⟩ ↦
     card_fieldDistinguishedZeros_bivariateSymmPoly_const_ne_zero ha₀ ha₁ ha₂,
   fun ⟨ha₂, hsq, hΔ⟩ ↦
     card_fieldDistinguishedZeros_bivariateSymmPoly_odd_isSquare hchar ha₂ hsq hΔ,
   card_fieldDistinguishedZeros_bivariateSymmPoly_odd_linear_or_not_isSquare hchar,
   fun ⟨ha₂, hΔ⟩ ↦ card_fieldDistinguishedZeros_bivariateSymmPoly_disc_eq_zero ha₂ hΔ⟩

/-- Piecewise equation form of the 5-branch distinguished zero formula in odd characteristic. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_odd_eq_ite {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hchar : ringChar F ≠ 2) (a₀ a₁ a₂ : F) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card =
      if a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0 then 0
      else if a₂ ≠ 0 ∧ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0 then
        Fintype.card F - 3
      else if (a₂ = 0 ∧ a₁ ≠ 0) ∨
          (a₂ ≠ 0 ∧ ¬ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0) then
        Fintype.card F - 1
      else if a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ = 0 then
        2 * (Fintype.card F - 1)
      else
        Fintype.card F * (Fintype.card F - 1) := by
  split_ifs with h1 h2 h3 h4
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_const_ne_zero h1.1 h1.2.1 h1.2.2
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_odd_isSquare hchar h2.1 h2.2.1 h2.2.2
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_odd_linear_or_not_isSquare hchar h3
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_disc_eq_zero h4.1 h4.2
  · apply card_fieldDistinguishedZeros_bivariateSymmPoly_zero
    by_cases ha₂ : a₂ = 0
    · by_cases ha₁ : a₁ = 0
      · by_cases ha₀ : a₀ = 0
        · simp [ha₀, ha₁, ha₂]
        · exact (h1 ⟨ha₀, ha₁, ha₂⟩).elim
      · exact (h3 (Or.inl ⟨ha₂, ha₁⟩)).elim
    · by_cases hΔ : bivariateDisc a₀ a₁ a₂ = 0
      · exact (h4 ⟨ha₂, hΔ⟩).elim
      · by_cases hsq : IsSquare (bivariateDisc a₀ a₁ a₂)
        · exact (h2 ⟨ha₂, hsq, hΔ⟩).elim
        · exact (h3 (Or.inr ⟨ha₂, hsq, hΔ⟩)).elim

/-! ### 3. Polynomial counts by distinguished zero count in odd characteristic -/

/-- Canonical `Fintype` instance on `sigmaSubspace F m` over a finite field $F$, induced by the
elementary symmetric polynomial basis `esymmBasis F m`. -/
noncomputable instance instFintypeSigmaSubspace (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fintype (sigmaSubspace F m) :=
  Fintype.ofEquiv (Fin (m + 1) → F) (esymmBasis F m).equivFun.symm.toEquiv

private theorem card_filter_a2_eq_zero {F : Type*} [Zero F] [Fintype F] [DecidableEq F]
    (P₀ P₁ : F → Prop) [DecidablePred P₀] [DecidablePred P₁] :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ P₀ a₀ ∧ P₁ a₁ ∧ a₂ = 0).card =
      (Finset.univ.filter P₀).card * (Finset.univ.filter P₁).card := by
  have himg : (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ P₀ a₀ ∧ P₁ a₁ ∧ a₂ = 0) =
      ((Finset.univ.filter P₀) ×ˢ (Finset.univ.filter P₁)).image
        (fun p : F × F ↦ (p.1, p.2, (0 : F))) := by
    ext ⟨a₀, a₁, a₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨a₀, a₁, ⟨h0, h1⟩, rfl, rfl, h2.symm⟩,
      fun ⟨_, _, ⟨h0, h1⟩, rfl, rfl, h2⟩ ↦ ⟨h0, h1, h2.symm⟩⟩
  rw [himg, Finset.card_image_of_injective, Finset.card_product]
  intro ⟨x₀, x₁⟩ ⟨y₀, y₁⟩ h
  rcases Prod.mk.injEq .. ▸ h with ⟨rfl, h1⟩
  rcases Prod.mk.injEq .. ▸ h1 with ⟨rfl, _⟩
  rfl

private theorem card_filter_eq_zero {F : Type*} [Zero F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun x : F ↦ x = 0).card = 1 := by
  have hEq : (Finset.univ.filter fun x : F ↦ x = 0) = {0} := by ext x; simp
  rw [hEq, Finset.card_singleton]

private theorem card_filter_ne_zero {F : Type*} [Zero F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun x : F ↦ x ≠ 0).card = Fintype.card F - 1 := by
  have hEq : (Finset.univ.filter fun x : F ↦ x ≠ 0) = Finset.univ.erase 0 := by
    ext x; simp [Finset.mem_erase]
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- There is exactly $1$ zero coefficient triple $(a_0, a_1, a_2) = (0, 0, 0)$ in $F^3$. -/
theorem card_bivariateCoeff_zero (F : Type*) [Zero F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0).card = 1 := by
  rw [card_filter_a2_eq_zero (· = 0) (· = 0), card_filter_eq_zero, mul_one]

/-- There are $q - 1$ coefficient triples $(a_0, a_1, a_2) \in F^3$ corresponding to nonzero
constant polynomials ($a_0 \neq 0$ and $a_1 = a_2 = 0$). -/
theorem card_bivariateCoeff_const_ne_zero (F : Type*) [Zero F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0).card =
      Fintype.card F - 1 := by
  rw [card_filter_a2_eq_zero (· ≠ 0) (· = 0), card_filter_ne_zero, card_filter_eq_zero, mul_one]

/-- There are $q(q - 1)$ coefficient triples $(a_0, a_1, a_2) \in F^3$ with $a_2 = 0$ and
$a_1 \neq 0$. -/
theorem card_bivariateCoeff_linear (F : Type*) [Zero F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun ((_a₀, a₁, a₂) : F × F × F) ↦ a₂ = 0 ∧ a₁ ≠ 0).card =
      Fintype.card F * (Fintype.card F - 1) := by
  have hEq :
      (Finset.univ.filter fun ((_a₀, a₁, a₂) : F × F × F) ↦ a₂ = 0 ∧ a₁ ≠ 0) =
        Finset.univ.filter fun ((_a₀, a₁, a₂) : F × F × F) ↦ True ∧ a₁ ≠ 0 ∧ a₂ = 0 := by
    ext ⟨a₀, a₁, a₂⟩; simp [and_comm]
  rw [hEq, card_filter_a2_eq_zero (fun _ ↦ True) (· ≠ 0), Finset.filter_true_of_mem (by simp),
    Finset.card_univ, card_filter_ne_zero]

private theorem card_filter_a2_ne_zero_disc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : F → Prop) [DecidablePred P] :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
      a₂ ≠ 0 ∧ P (bivariateDisc a₀ a₁ a₂)).card =
      Fintype.card F * (Fintype.card F - 1) * (Finset.univ.filter P).card := by
  let S : Finset (F × F × F) :=
    Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ a₂ ≠ 0 ∧ P (bivariateDisc a₀ a₁ a₂)
  let T : Finset ((F × F) × F) :=
    ((Finset.univ : Finset F) ×ˢ (Finset.univ.erase (0 : F))) ×ˢ (Finset.univ.filter P)
  let g : F × F × F → (F × F) × F := fun (a₀, a₁, a₂) ↦ ((a₁, a₂), bivariateDisc a₀ a₁ a₂)
  have himg : S.image g = T := by
    ext ⟨⟨a₁, a₂⟩, Δ⟩
    simp only [S, T, g, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true, Finset.mem_product, Finset.mem_erase, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a₀, b₁, b₂, ⟨hb₂, hP⟩, ⟨rfl, rfl⟩, rfl⟩; exact ⟨hb₂, hP⟩
    · rintro ⟨ha₂, hP⟩
      have hdisc : bivariateDisc ((a₁ ^ 2 - Δ) / a₂) a₁ a₂ = Δ := by
        rw [bivariateDisc_def, div_mul_cancel₀ _ ha₂, sub_sub_cancel]
      exact ⟨(a₁ ^ 2 - Δ) / a₂, a₁, a₂, ⟨ha₂, hdisc.symm ▸ hP⟩, ⟨rfl, rfl⟩, hdisc⟩
  have hinj : Set.InjOn g S := by
    intro ⟨a₀, a₁, a₂⟩ ha ⟨b₀, b₁, b₂⟩ _ hEq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases Prod.mk.injEq .. ▸ hEq with ⟨h12, hΔ⟩
    rcases Prod.mk.injEq .. ▸ h12 with ⟨rfl, rfl⟩
    rw [bivariateDisc_def, bivariateDisc_def] at hΔ
    have hmul : a₀ * a₂ = b₀ * a₂ := by
      have hsub := congrArg (a₁ ^ 2 - ·) hΔ
      simpa only [sub_sub_cancel] using hsub
    rw [mul_right_cancel₀ ha.1 hmul]
  have hcard : S.card = T.card := by rw [← himg, Finset.card_image_of_injOn hinj]
  rw [hcard]
  simp only [T, Finset.card_product, Finset.card_univ,
    Finset.card_erase_of_mem (Finset.mem_univ _)]

/-- Over any finite field $F$, there are $q(q - 1)$ coefficient triples $(a_0, a_1, a_2) \in F^3$
with $a_2 \neq 0$ and $\Delta = a_1^2 - a_0 a_2 = 0$. -/
theorem card_bivariateCoeff_disc_eq_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
      a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ = 0).card =
      Fintype.card F * (Fintype.card F - 1) := by
  rw [card_filter_a2_ne_zero_disc (· = 0), card_filter_eq_zero, mul_one]

private theorem two_mul_card_nonzero_squares {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    (Finset.univ.filter fun Δ : F ↦ IsSquare Δ ∧ Δ ≠ 0).card * 2 = Fintype.card F - 1 := by
  let S : Finset F := Finset.univ.filter fun Δ : F ↦ IsSquare Δ ∧ Δ ≠ 0
  have hbiUnion : Finset.univ.erase (0 : F) = S.biUnion squareRootFinset := by
    ext y
    simp only [S, squareRootFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_biUnion, Finset.mem_filter, true_and]
    refine ⟨fun hy ↦ ⟨y * y, ⟨⟨y, rfl⟩, mul_ne_zero hy hy⟩, rfl⟩, ?_⟩
    rintro ⟨Δ, ⟨_, hΔ⟩, rfl⟩ rfl
    exact hΔ (mul_zero 0)
  have hdisj : (S : Set F).PairwiseDisjoint squareRootFinset := by
    intro Δ₁ _ Δ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [squareRootFinset, Finset.mem_filter] at hy₁ hy₂
    exact hne (hy₁.2.symm.trans hy₂.2)
  have hcard := congrArg Finset.card hbiUnion
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.card_biUnion hdisj] at hcard
  have hsum : ∑ Δ ∈ S, (squareRootFinset Δ).card = ∑ _Δ ∈ S, 2 := by
    refine Finset.sum_congr rfl fun Δ hΔ ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hΔ
    exact card_squareRootFinset_of_isSquare hchar hΔ.1 hΔ.2
  rw [hsum, Finset.sum_const, smul_eq_mul] at hcard
  exact hcard.symm

private theorem card_filter_not_isSquare_eq_card_isSquare {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) :
    (Finset.univ.filter fun Δ : F ↦ ¬ IsSquare Δ ∧ Δ ≠ 0).card =
      (Finset.univ.filter fun Δ : F ↦ IsSquare Δ ∧ Δ ≠ 0).card := by
  let S₁ : Finset F := Finset.univ.filter fun Δ : F ↦ IsSquare Δ ∧ Δ ≠ 0
  let S₂ : Finset F := Finset.univ.filter fun Δ : F ↦ ¬ IsSquare Δ ∧ Δ ≠ 0
  have hunion : Finset.univ.erase (0 : F) = S₁ ∪ S₂ := by
    ext Δ
    simp only [S₁, S₂, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    by_cases hsq : IsSquare Δ <;> simp [hsq]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro Δ h₁ h₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact h₂.1 h₁.1
  have hcard := congrArg Finset.card hunion
  have h2 : S₁.card * 2 = Fintype.card F - 1 := two_mul_card_nonzero_squares hchar
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.card_union_of_disjoint hdisj, ← h2] at hcard
  change S₂.card = S₁.card
  omega

/-- In odd characteristic, there are $q(q - 1)^2 / 2$ coefficient triples
$(a_0, a_1, a_2) \in F^3$ with $a_2 \neq 0$ and $\Delta = a_1^2 - a_0 a_2$ a nonzero square in
$F$. -/
theorem card_bivariateCoeff_odd_isSquare {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
      a₂ ≠ 0 ∧ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0).card =
      Fintype.card F * (Fintype.card F - 1) ^ 2 / 2 := by
  rw [card_filter_a2_ne_zero_disc (fun Δ : F ↦ IsSquare Δ ∧ Δ ≠ 0)]
  let k := (Finset.univ.filter fun Δ : F ↦ IsSquare Δ ∧ Δ ≠ 0).card
  have hk : k * 2 = Fintype.card F - 1 := two_mul_card_nonzero_squares hchar
  change Fintype.card F * (Fintype.card F - 1) * k =
    Fintype.card F * (Fintype.card F - 1) ^ 2 / 2
  have hsq : Fintype.card F * (Fintype.card F - 1) ^ 2 =
      (Fintype.card F * (Fintype.card F - 1) * k) * 2 := by rw [sq, ← hk]; ring
  rw [hsq, Nat.mul_div_cancel _ (by decide)]

/-- In odd characteristic, there are $q(q - 1)^2 / 2$ coefficient triples
$(a_0, a_1, a_2) \in F^3$ with $a_2 \neq 0$ and $\Delta = a_1^2 - a_0 a_2$ a nonzero non-square in
$F$. -/
theorem card_bivariateCoeff_odd_not_isSquare {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
      a₂ ≠ 0 ∧ ¬ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0).card =
      Fintype.card F * (Fintype.card F - 1) ^ 2 / 2 := by
  rw [card_filter_a2_ne_zero_disc (fun Δ : F ↦ ¬ IsSquare Δ ∧ Δ ≠ 0),
    card_filter_not_isSquare_eq_card_isSquare hchar,
    ← card_filter_a2_ne_zero_disc (fun Δ : F ↦ IsSquare Δ ∧ Δ ≠ 0),
    card_bivariateCoeff_odd_isSquare hchar]

/-- In odd characteristic, there are $q(q - 1)(q + 1) / 2$ coefficient triples
$(a_0, a_1, a_2) \in F^3$ satisfying either ($a_2 = 0$ and $a_1 \neq 0$) or ($a_2 \neq 0$ and
$\Delta$ is a nonzero non-square). -/
theorem card_bivariateCoeff_odd_linear_or_not_isSquare {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
      (a₂ = 0 ∧ a₁ ≠ 0) ∨
        (a₂ ≠ 0 ∧ ¬ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0)).card =
      Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) / 2 := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  · rw [card_bivariateCoeff_linear,
      card_filter_a2_ne_zero_disc (fun Δ : F ↦ ¬ IsSquare Δ ∧ Δ ≠ 0),
      card_filter_not_isSquare_eq_card_isSquare hchar]
    let k := (Finset.univ.filter fun Δ : F ↦ IsSquare Δ ∧ Δ ≠ 0).card
    have hk : k * 2 = Fintype.card F - 1 := two_mul_card_nonzero_squares hchar
    have hqpos : 1 ≤ Fintype.card F := Fintype.card_pos_iff.mpr ⟨0⟩
    have hq : Fintype.card F = k * 2 + 1 := by omega
    change Fintype.card F * (Fintype.card F - 1) +
        Fintype.card F * (Fintype.card F - 1) * k =
      Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) / 2
    have hmul :
        Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) =
          (Fintype.card F * (Fintype.card F - 1) +
            Fintype.card F * (Fintype.card F - 1) * k) * 2 := by
      rw [hq, Nat.add_sub_cancel]; ring
    rw [hmul, Nat.mul_div_cancel _ (by decide)]
  · rw [Finset.disjoint_left]
    intro ⟨a₀, a₁, a₂⟩ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact h₂.1 h₁.1

/-- The number of bivariate symmetric polynomials $f \in \Sigma_2$ over a finite field $F$ having
exactly $z$ distinguished zeros in $\mathbb{A}^2(F)$. -/
noncomputable def bivariateZeroCount (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (z : ℕ) : ℕ :=
  (Finset.univ.filter fun f : sigmaSubspace F 2 ↦ (fieldDistinguishedZeros f.1).card = z).card

/-- Definitional unfolding of `bivariateZeroCount`. -/
theorem bivariateZeroCount_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (z : ℕ) :
    bivariateZeroCount F z =
      (Finset.univ.filter fun f : sigmaSubspace F 2 ↦
        (fieldDistinguishedZeros f.1).card = z).card :=
  rfl

/-- Reformulation of `bivariateZeroCount F z` as the number of coefficient triples
$(a_0, a_1, a_2) \in F^3$ whose bivariate symmetric polynomial has $z$ distinguished zeros. -/
theorem bivariateZeroCount_eq_card_filter_prod (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (z : ℕ) :
    bivariateZeroCount F z =
      (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
        (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = z).card := by
  rw [bivariateZeroCount_def]
  let φ : F × F × F → sigmaSubspace F 2 :=
    fun (a₀, a₁, a₂) ↦
      ⟨bivariateSymmPoly a₀ a₁ a₂, bivariateSymmPoly_mem_sigmaSubspace a₀ a₁ a₂⟩
  have himg :
      (Finset.univ.filter fun f : sigmaSubspace F 2 ↦
        (fieldDistinguishedZeros f.1).card = z) =
        (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
          (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = z).image φ := by
    ext ⟨f, hf⟩
    simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Subtype.mk.injEq, Prod.exists]
    constructor
    · intro hcard
      rcases mem_sigmaSubspace_iff.mp hf with ⟨a, rfl⟩
      have ha : sigmaPoly a = bivariateSymmPoly (a 0) (a 1) (a 2) := by
        rw [bivariateSymmPoly_def]; congr 1; ext i; fin_cases i <;> rfl
      exact ⟨a 0, a 1, a 2, ha ▸ hcard, ha.symm⟩
    · rintro ⟨a₀, a₁, a₂, hcard, rfl⟩; exact hcard
  rw [himg, Finset.card_image_of_injective]
  intro ⟨a₀, a₁, a₂⟩ ⟨b₀, b₁, b₂⟩ h
  rcases bivariateSymmPoly_eq_iff.mp (Subtype.mk.injEq .. ▸ h) with ⟨rfl, rfl, rfl⟩
  rfl

private theorem card_filter_five_branches {α : Type*} [Fintype α]
    (P₁ P₂ P₃ P₄ P₅ : α → Prop) [DecidablePred P₁] [DecidablePred P₂]
    [DecidablePred P₃] [DecidablePred P₄] [DecidablePred P₅]
    (g : α → ℕ) (z₁ z₂ z₃ z₄ z₅ : ℕ)
    (hiff : ∀ a z, g a = z ↔
      (P₁ a ∧ z₁ = z) ∨ (P₂ a ∧ z₂ = z) ∨ (P₃ a ∧ z₃ = z) ∨ (P₄ a ∧ z₄ = z) ∨ (P₅ a ∧ z₅ = z))
    (h12 : z₂ ≠ z₁) (h13 : z₃ ≠ z₁) (h14 : z₄ ≠ z₁) (h15 : z₅ ≠ z₁)
    (h23 : z₃ ≠ z₂) (h24 : z₄ ≠ z₂) (h25 : z₅ ≠ z₂)
    (h34 : z₄ ≠ z₃) (h35 : z₅ ≠ z₃) (h45 : z₅ ≠ z₄) (z : ℕ) :
    (Finset.univ.filter fun a ↦ g a = z).card =
      if z = z₁ then (Finset.univ.filter P₁).card
      else if z = z₂ then (Finset.univ.filter P₂).card
      else if z = z₃ then (Finset.univ.filter P₃).card
      else if z = z₄ then (Finset.univ.filter P₄).card
      else if z = z₅ then (Finset.univ.filter P₅).card
      else 0 := by
  split_ifs with hz1 hz2 hz3 hz4 hz5
  · subst hz1; congr 1; ext a; simp [hiff, h12, h13, h14, h15]
  · subst hz2; congr 1; ext a; simp [hiff, h12.symm, h23, h24, h25]
  · subst hz3; congr 1; ext a; simp [hiff, h13.symm, h23.symm, h34, h35]
  · subst hz4; congr 1; ext a; simp [hiff, h14.symm, h24.symm, h34.symm, h45]
  · subst hz5; congr 1; ext a; simp [hiff, h15.symm, h25.symm, h35.symm, h45.symm]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a hmem
    simp [hiff, Ne.symm hz1, Ne.symm hz2, Ne.symm hz3, Ne.symm hz4, Ne.symm hz5] at hmem

private theorem bivariateSymmPoly_branch_iff_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) (a : F × F × F) (z : ℕ) :
    (fieldDistinguishedZeros (bivariateSymmPoly a.1 a.2.1 a.2.2)).card = z ↔
      ((a.1 ≠ 0 ∧ a.2.1 = 0 ∧ a.2.2 = 0) ∧ 0 = z) ∨
      ((a.2.2 ≠ 0 ∧ IsSquare (bivariateDisc a.1 a.2.1 a.2.2) ∧
        bivariateDisc a.1 a.2.1 a.2.2 ≠ 0) ∧ Fintype.card F - 3 = z) ∨
      (((a.2.2 = 0 ∧ a.2.1 ≠ 0) ∨
        (a.2.2 ≠ 0 ∧ ¬ IsSquare (bivariateDisc a.1 a.2.1 a.2.2) ∧
          bivariateDisc a.1 a.2.1 a.2.2 ≠ 0)) ∧ Fintype.card F - 1 = z) ∨
      ((a.2.2 ≠ 0 ∧ bivariateDisc a.1 a.2.1 a.2.2 = 0) ∧ 2 * (Fintype.card F - 1) = z) ∨
      ((a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2 = 0) ∧ Fintype.card F * (Fintype.card F - 1) = z) := by
  rcases a with ⟨a₀, a₁, a₂⟩
  rw [card_fieldDistinguishedZeros_bivariateSymmPoly_odd_eq_ite hchar]
  by_cases ha₂ : a₂ = 0
  · by_cases ha₁ : a₁ = 0
    · by_cases ha₀ : a₀ = 0 <;> simp [ha₀, ha₁, ha₂]
    · simp [ha₁, ha₂]
  · by_cases hΔ : bivariateDisc a₀ a₁ a₂ = 0
    · simp [ha₂, hΔ]
    · by_cases hsq : IsSquare (bivariateDisc a₀ a₁ a₂) <;> simp [ha₂, hΔ, hsq]

/-- Distribution of bivariate symmetric polynomials in $\Sigma_2$ by their number of distinguished
zeros over a finite field $F$ of odd characteristic with $q = |F| \ge 5$. -/
theorem bivariateZeroCount_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (hq : 5 ≤ Fintype.card F) (z : ℕ) :
    bivariateZeroCount F z =
      if z = 0 then Fintype.card F - 1
      else if z = Fintype.card F - 3 then Fintype.card F * (Fintype.card F - 1) ^ 2 / 2
      else if z = Fintype.card F - 1 then
        Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) / 2
      else if z = 2 * (Fintype.card F - 1) then Fintype.card F * (Fintype.card F - 1)
      else if z = Fintype.card F * (Fintype.card F - 1) then 1
      else 0 := by
  have h5gt : 2 * (Fintype.card F - 1) < Fintype.card F * (Fintype.card F - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [bivariateZeroCount_eq_card_filter_prod]
  change (Finset.univ.filter fun a : F × F × F ↦
    (fieldDistinguishedZeros (bivariateSymmPoly a.1 a.2.1 a.2.2)).card = z).card = _
  rw [card_filter_five_branches
      (fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0)
      (fun ((a₀, a₁, a₂) : F × F × F) ↦
        a₂ ≠ 0 ∧ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0)
      (fun ((a₀, a₁, a₂) : F × F × F) ↦
        (a₂ = 0 ∧ a₁ ≠ 0) ∨
          (a₂ ≠ 0 ∧ ¬ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0))
      (fun ((a₀, a₁, a₂) : F × F × F) ↦ a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ = 0)
      (fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0)
      (fun a : F × F × F ↦
        (fieldDistinguishedZeros (bivariateSymmPoly a.1 a.2.1 a.2.2)).card)
      0 (Fintype.card F - 3) (Fintype.card F - 1) (2 * (Fintype.card F - 1))
      (Fintype.card F * (Fintype.card F - 1))
      (bivariateSymmPoly_branch_iff_odd hchar)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega),
    card_bivariateCoeff_const_ne_zero, card_bivariateCoeff_odd_isSquare hchar,
    card_bivariateCoeff_odd_linear_or_not_isSquare hchar, card_bivariateCoeff_disc_eq_zero,
    card_bivariateCoeff_zero]

private theorem ringChar_ne_two_of_card_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 3) : ringChar F ≠ 2 := by
  intro h2
  have : CharP F 2 := h2 ▸ ringChar.of_eq rfl
  have h1 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have h3 : ((Fintype.card F : ℕ) : F) = 0 := by simp
  rw [hq] at h3
  have h3' : (2 : F) + 1 = 0 := by exact_mod_cast h3
  rw [h1, zero_add] at h3'
  exact one_ne_zero h3'

/-- Over a finite field $F$ with $q = |F| = 3$, the $0$ and $q - 3$ branches merge so that $8$
polynomials in $\Sigma_2$ have $0$ distinguished zeros, $12$ have $2$, $6$ have $4$, $1$ has $6$,
and $0$ have any other count. -/
theorem bivariateZeroCount_card_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 3) (z : ℕ) :
    bivariateZeroCount F z =
      if z = 0 then 8
      else if z = 2 then 12
      else if z = 4 then 6
      else if z = 6 then 1
      else 0 := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_card_three hq
  rw [bivariateZeroCount_eq_card_filter_prod]
  split_ifs with hz0 hz2 hz4 hz6
  · subst hz0
    have hEq :
        (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
          (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = 0) =
          (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0) ∪
          (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
            a₂ ≠ 0 ∧ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0) := by
      ext a; simpa [hq] using bivariateSymmPoly_branch_iff_odd hchar a 0
    have hdisj :
        Disjoint
          (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0)
          (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
            a₂ ≠ 0 ∧ IsSquare (bivariateDisc a₀ a₁ a₂) ∧ bivariateDisc a₀ a₁ a₂ ≠ 0) := by
      rw [Finset.disjoint_left]
      intro ⟨a₀, a₁, a₂⟩ h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact h₂.1 h₁.2.2
    rw [hEq, Finset.card_union_of_disjoint hdisj, card_bivariateCoeff_const_ne_zero,
      card_bivariateCoeff_odd_isSquare hchar, hq]
    rfl
  · subst hz2
    have hEq :
        (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
          (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = 2) =
          Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
            (a₂ = 0 ∧ a₁ ≠ 0) ∨
              (a₂ ≠ 0 ∧ ¬ IsSquare (bivariateDisc a₀ a₁ a₂) ∧
                bivariateDisc a₀ a₁ a₂ ≠ 0) := by
      ext a; simpa [hq] using bivariateSymmPoly_branch_iff_odd hchar a 2
    rw [hEq, card_bivariateCoeff_odd_linear_or_not_isSquare hchar, hq]
  · subst hz4
    have hEq :
        (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
          (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = 4) =
          Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
            a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ = 0 := by
      ext a; simpa [hq] using bivariateSymmPoly_branch_iff_odd hchar a 4
    rw [hEq, card_bivariateCoeff_disc_eq_zero, hq]
  · subst hz6
    have hEq :
        (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
          (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = 6) =
          Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
            a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
      ext a; simpa [hq] using bivariateSymmPoly_branch_iff_odd hchar a 6
    rw [hEq, card_bivariateCoeff_zero]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a hmem
    have hbr := (bivariateSymmPoly_branch_iff_odd hchar a z).mp (Finset.mem_filter.mp hmem).2
    simp [hq, Ne.symm hz0, Ne.symm hz2, Ne.symm hz4, Ne.symm hz6] at hbr

/-! ### 4. Distinguished zero counts and polynomial counts in even characteristic -/

private theorem two_eq_zero_of_charP_two {F : Type*} [Ring F] [CharP F 2] : (2 : F) = 0 := by
  exact_mod_cast CharP.cast_eq_zero F 2

private theorem add_self_eq_zero_of_charP_two {F : Type*} [Ring F] [CharP F 2] (x : F) :
    x + x = 0 := by
  rw [← two_mul, two_eq_zero_of_charP_two, zero_mul]

private theorem add_eq_zero_iff_eq_of_charP_two {F : Type*} [Ring F] [CharP F 2] (x y : F) :
    x + y = 0 ↔ x = y := by
  have hneg : -y = y := neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero_of_charP_two y)
  rw [add_eq_zero_iff_eq_neg, hneg]

private theorem mul_self_injective_of_charP_two {F : Type*} [Field F] [CharP F 2] :
    Function.Injective (fun x : F ↦ x * x) := by
  intro x y h
  dsimp only at h
  have hfac : (x - y) * (x - y) = 0 := by
    calc
      (x - y) * (x - y) = x * x - (x + x) * y + y * y := by ring
      _ = y * y - 0 * y + y * y := by rw [h, add_self_eq_zero_of_charP_two]
      _ = y * y + y * y := by ring
      _ = 0 := add_self_eq_zero_of_charP_two (y * y)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).elim id id)

private theorem card_squareRootFinset_of_charP_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] (Δ : F) :
    (squareRootFinset Δ).card = 1 := by
  have hbij : Function.Bijective (fun x : F ↦ x * x) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨mul_self_injective_of_charP_two, rfl⟩
  rcases hbij.2 Δ with ⟨r, rfl⟩
  have hEq : squareRootFinset (r * r) = {r} := by
    ext y
    simp only [squareRootFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact mul_self_injective_of_charP_two.eq_iff
  rw [hEq, Finset.card_singleton]

/-- In characteristic $2$, the homogeneous linear symmetric polynomial $a_1(x_1 + x_2)$
($a_1 \neq 0$, $a_0 = a_2 = 0$) has $0$ distinguished zeros. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_even_linear_homog {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F 2] {a₀ a₁ a₂ : F}
    (ha₁ : a₁ ≠ 0) (ha₀ : a₀ = 0) (ha₂ : a₂ = 0) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = 0 := by
  subst ha₀ ha₂
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_fieldDistinguishedZeros, finTwo_injective_iff, eval_bivariateSymmPoly] at hx
  simp only [zero_add, zero_mul, add_zero, mul_eq_zero, ha₁, false_or,
    add_eq_zero_iff_eq_of_charP_two] at hx
  exact hx.1 hx.2

/-- In characteristic $2$, if either ($a_0 \neq 0$ and $a_1 = a_2 = 0$) or ($a_1 \neq 0$ and
$a_0 = a_2 = 0$), then `bivariateSymmPoly a₀ a₁ a₂` has $0$ distinguished zeros. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_even_zero_cases {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F 2] {a₀ a₁ a₂ : F}
    (h : (a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0) ∨ (a₁ ≠ 0 ∧ a₀ = 0 ∧ a₂ = 0)) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = 0 := by
  rcases h with ⟨ha₀, ha₁, ha₂⟩ | ⟨ha₁, ha₀, ha₂⟩
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_const_ne_zero ha₀ ha₁ ha₂
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_even_linear_homog ha₁ ha₀ ha₂

/-- In characteristic $2$, when $a_0 a_1 \neq 0$ and $a_2 = 0$, the inhomogeneous linear symmetric
polynomial $a_0 + a_1(x_1 + x_2)$ has $q$ distinguished zeros. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_even_linear_inhomog {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F 2] {a₀ a₁ a₂ : F}
    (ha₀₁ : a₀ * a₁ ≠ 0) (ha₂ : a₂ = 0) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = Fintype.card F := by
  subst ha₂
  have ha₀ : a₀ ≠ 0 := left_ne_zero_of_mul ha₀₁
  have ha₁ : a₁ ≠ 0 := right_ne_zero_of_mul ha₀₁
  rw [card_fieldDistinguishedZeros_bivariateSymmPoly_eq]
  have himg : bivariateZeroPairs a₀ a₁ 0 =
      (Finset.univ : Finset F).image (fun x₀ : F ↦ (x₀, -a₀ / a₁ - x₀)) := by
    ext ⟨x₀, x₁⟩
    simp only [bivariateZeroPairs, Finset.mem_filter, Finset.mem_univ, true_and, zero_mul,
      add_zero, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨_, heval⟩
      have hx₁ : x₁ = -a₀ / a₁ - x₀ := by
        have h1 : a₁ * (x₀ + x₁) = -a₀ := eq_neg_of_add_eq_zero_right heval
        have h2 : x₀ + x₁ = -a₀ / a₁ := by rw [← h1, mul_div_cancel_left₀ _ ha₁]
        exact eq_sub_of_add_eq' h2
      exact ⟨x₀, rfl, hx₁.symm⟩
    · rintro ⟨x, rfl, rfl⟩
      refine ⟨fun hEq ↦ ?_, by rw [add_sub_cancel, mul_div_cancel₀ _ ha₁, add_neg_cancel]⟩
      have hdiv : -a₀ / a₁ = 0 := by
        calc
          -a₀ / a₁ = -a₀ / a₁ - x + x := (sub_add_cancel _ _).symm
          _ = x + x := by nth_rw 1 [← hEq]
          _ = 0 := add_self_eq_zero_of_charP_two x
      have hneg0 : -a₀ = 0 := by rw [← div_mul_cancel₀ (-a₀) ha₁, hdiv, zero_mul]
      exact ha₀ (neg_eq_zero.mp hneg0)
  rw [himg, Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.injEq .. ▸ h).1,
    Finset.card_univ]

/-- In characteristic $2$, when $a_2 \neq 0$ and $\Delta = a_1^2 - a_0 a_2 \neq 0$, the bivariate
symmetric polynomial has $q - 2$ distinguished zeros. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_even_disc_ne_zero {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F 2] {a₀ a₁ a₂ : F} (ha₂ : a₂ ≠ 0)
    (hΔ : bivariateDisc a₀ a₁ a₂ ≠ 0) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = Fintype.card F - 2 := by
  rw [card_fieldDistinguishedZeros_bivariateSymmPoly_eq,
    card_bivariateZeroPairs_eq_hyperbola ha₂,
    card_hyperbolaDistinguishedPairs_of_ne_zero hΔ,
    card_squareRootFinset_of_charP_two]
  omega

/-- Complete 5-branch classification of the number of distinguished zeros
$|Z_{F, D}(a_0 + a_1(x_1 + x_2) + a_2 x_1 x_2)|$ over a finite field $F$ of characteristic
$2$. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] (a₀ a₁ a₂ : F) :
    ((a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0) ∨ (a₁ ≠ 0 ∧ a₀ = 0 ∧ a₂ = 0) →
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = 0) ∧
    (a₀ * a₁ ≠ 0 ∧ a₂ = 0 →
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = Fintype.card F) ∧
    (a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ ≠ 0 →
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card = Fintype.card F - 2) ∧
    (a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ = 0 →
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card =
        2 * (Fintype.card F - 1)) ∧
    (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 →
      (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card =
        Fintype.card F * (Fintype.card F - 1)) :=
  ⟨card_fieldDistinguishedZeros_bivariateSymmPoly_even_zero_cases,
   fun ⟨ha₀₁, ha₂⟩ ↦
     card_fieldDistinguishedZeros_bivariateSymmPoly_even_linear_inhomog ha₀₁ ha₂,
   fun ⟨ha₂, hΔ⟩ ↦
     card_fieldDistinguishedZeros_bivariateSymmPoly_even_disc_ne_zero ha₂ hΔ,
   fun ⟨ha₂, hΔ⟩ ↦ card_fieldDistinguishedZeros_bivariateSymmPoly_disc_eq_zero ha₂ hΔ,
   fun ⟨ha₀, ha₁, ha₂⟩ ↦
     card_fieldDistinguishedZeros_bivariateSymmPoly_zero (by simp [ha₀, ha₁, ha₂])⟩

/-- Piecewise equation form of the 5-branch distinguished zero formula in characteristic $2$. -/
theorem card_fieldDistinguishedZeros_bivariateSymmPoly_even_eq_ite {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F 2] (a₀ a₁ a₂ : F) :
    (fieldDistinguishedZeros (bivariateSymmPoly a₀ a₁ a₂)).card =
      if (a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0) ∨ (a₁ ≠ 0 ∧ a₀ = 0 ∧ a₂ = 0) then 0
      else if a₀ * a₁ ≠ 0 ∧ a₂ = 0 then Fintype.card F
      else if a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ ≠ 0 then Fintype.card F - 2
      else if a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ = 0 then 2 * (Fintype.card F - 1)
      else Fintype.card F * (Fintype.card F - 1) := by
  split_ifs with h1 h2 h3 h4
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_even_zero_cases h1
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_even_linear_inhomog h2.1 h2.2
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_even_disc_ne_zero h3.1 h3.2
  · exact card_fieldDistinguishedZeros_bivariateSymmPoly_disc_eq_zero h4.1 h4.2
  · apply card_fieldDistinguishedZeros_bivariateSymmPoly_zero
    by_cases ha₂ : a₂ = 0
    · by_cases ha₁ : a₁ = 0
      · by_cases ha₀ : a₀ = 0
        · simp [ha₀, ha₁, ha₂]
        · exact (h1 (Or.inl ⟨ha₀, ha₁, ha₂⟩)).elim
      · by_cases ha₀ : a₀ = 0
        · exact (h1 (Or.inr ⟨ha₁, ha₀, ha₂⟩)).elim
        · exact (h2 ⟨mul_ne_zero ha₀ ha₁, ha₂⟩).elim
    · by_cases hΔ : bivariateDisc a₀ a₁ a₂ = 0
      · exact (h4 ⟨ha₂, hΔ⟩).elim
      · exact (h3 ⟨ha₂, hΔ⟩).elim

/-- There are $2(q - 1)$ coefficient triples $(a_0, a_1, a_2) \in F^3$ satisfying either
($a_0 \neq 0$ and $a_1 = a_2 = 0$) or ($a_1 \neq 0$ and $a_0 = a_2 = 0$). -/
theorem card_bivariateCoeff_even_zero_cases (F : Type*) [Zero F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
      (a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0) ∨ (a₁ ≠ 0 ∧ a₀ = 0 ∧ a₂ = 0)).card =
      2 * (Fintype.card F - 1) := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  · rw [card_bivariateCoeff_const_ne_zero]
    have hEq :
        (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ a₁ ≠ 0 ∧ a₀ = 0 ∧ a₂ = 0) =
          Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ = 0 ∧ a₁ ≠ 0 ∧ a₂ = 0 := by
      ext ⟨a₀, a₁, a₂⟩; simp [and_left_comm]
    rw [hEq, card_filter_a2_eq_zero (· = 0) (· ≠ 0), card_filter_eq_zero, card_filter_ne_zero,
      one_mul, two_mul]
  · rw [Finset.disjoint_left]
    intro ⟨a₀, a₁, a₂⟩ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact h₁.1 h₂.2.1

/-- There are $(q - 1)^2$ coefficient triples $(a_0, a_1, a_2) \in F^3$ with $a_0 a_1 \neq 0$ and
$a_2 = 0$. -/
theorem card_bivariateCoeff_even_linear_inhomog (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ * a₁ ≠ 0 ∧ a₂ = 0).card =
      (Fintype.card F - 1) ^ 2 := by
  have hEq :
      (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ * a₁ ≠ 0 ∧ a₂ = 0) =
        Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ = 0 := by
    ext ⟨a₀, a₁, a₂⟩; simp [and_assoc]
  rw [hEq, card_filter_a2_eq_zero (· ≠ 0) (· ≠ 0), card_filter_ne_zero, sq]

/-- Over any finite field $F$, there are $q(q - 1)^2$ coefficient triples
$(a_0, a_1, a_2) \in F^3$ with $a_2 \neq 0$ and $\Delta = a_1^2 - a_0 a_2 \neq 0$. -/
theorem card_bivariateCoeff_disc_ne_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun ((a₀, a₁, a₂) : F × F × F) ↦
      a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ ≠ 0).card =
      Fintype.card F * (Fintype.card F - 1) ^ 2 := by
  rw [card_filter_a2_ne_zero_disc (· ≠ 0), card_filter_ne_zero, sq, mul_assoc]

private theorem bivariateSymmPoly_branch_iff_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] (a : F × F × F) (z : ℕ) :
    (fieldDistinguishedZeros (bivariateSymmPoly a.1 a.2.1 a.2.2)).card = z ↔
      (((a.1 ≠ 0 ∧ a.2.1 = 0 ∧ a.2.2 = 0) ∨ (a.2.1 ≠ 0 ∧ a.1 = 0 ∧ a.2.2 = 0)) ∧ 0 = z) ∨
      ((a.1 * a.2.1 ≠ 0 ∧ a.2.2 = 0) ∧ Fintype.card F = z) ∨
      ((a.2.2 ≠ 0 ∧ bivariateDisc a.1 a.2.1 a.2.2 ≠ 0) ∧ Fintype.card F - 2 = z) ∨
      ((a.2.2 ≠ 0 ∧ bivariateDisc a.1 a.2.1 a.2.2 = 0) ∧ 2 * (Fintype.card F - 1) = z) ∨
      ((a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2 = 0) ∧ Fintype.card F * (Fintype.card F - 1) = z) := by
  rcases a with ⟨a₀, a₁, a₂⟩
  rw [card_fieldDistinguishedZeros_bivariateSymmPoly_even_eq_ite]
  by_cases ha₂ : a₂ = 0
  · by_cases ha₁ : a₁ = 0
    · by_cases ha₀ : a₀ = 0 <;> simp [ha₀, ha₁, ha₂]
    · by_cases ha₀ : a₀ = 0 <;> simp [ha₀, ha₁, ha₂]
  · by_cases hΔ : bivariateDisc a₀ a₁ a₂ = 0 <;> simp [ha₂, hΔ]

/-- Distribution of bivariate symmetric polynomials in $\Sigma_2$ by their number of distinguished
zeros over a finite field $F$ of characteristic $2$ with $q = |F| \ge 4$. -/
theorem bivariateZeroCount_even {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hq : 4 ≤ Fintype.card F) (z : ℕ) :
    bivariateZeroCount F z =
      if z = 0 then 2 * (Fintype.card F - 1)
      else if z = Fintype.card F then (Fintype.card F - 1) ^ 2
      else if z = Fintype.card F - 2 then Fintype.card F * (Fintype.card F - 1) ^ 2
      else if z = 2 * (Fintype.card F - 1) then Fintype.card F * (Fintype.card F - 1)
      else if z = Fintype.card F * (Fintype.card F - 1) then 1
      else 0 := by
  have h5gt : 2 * (Fintype.card F - 1) < Fintype.card F * (Fintype.card F - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [bivariateZeroCount_eq_card_filter_prod]
  change (Finset.univ.filter fun a : F × F × F ↦
    (fieldDistinguishedZeros (bivariateSymmPoly a.1 a.2.1 a.2.2)).card = z).card = _
  rw [card_filter_five_branches
      (fun ((a₀, a₁, a₂) : F × F × F) ↦
        (a₀ ≠ 0 ∧ a₁ = 0 ∧ a₂ = 0) ∨ (a₁ ≠ 0 ∧ a₀ = 0 ∧ a₂ = 0))
      (fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ * a₁ ≠ 0 ∧ a₂ = 0)
      (fun ((a₀, a₁, a₂) : F × F × F) ↦ a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ ≠ 0)
      (fun ((a₀, a₁, a₂) : F × F × F) ↦ a₂ ≠ 0 ∧ bivariateDisc a₀ a₁ a₂ = 0)
      (fun ((a₀, a₁, a₂) : F × F × F) ↦ a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0)
      (fun a : F × F × F ↦
        (fieldDistinguishedZeros (bivariateSymmPoly a.1 a.2.1 a.2.2)).card)
      0 (Fintype.card F) (Fintype.card F - 2) (2 * (Fintype.card F - 1))
      (Fintype.card F * (Fintype.card F - 1))
      bivariateSymmPoly_branch_iff_even
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega),
    card_bivariateCoeff_even_zero_cases, card_bivariateCoeff_even_linear_inhomog,
    card_bivariateCoeff_disc_ne_zero, card_bivariateCoeff_disc_eq_zero,
    card_bivariateCoeff_zero]

end Papers.arxiv_2201_01930
