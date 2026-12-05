module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping
   Xing, "A New Construction of Nonlinear Codes via Algebraic Function Fields",
   arXiv:2208.14569, https://arxiv.org/abs/2208.14569, DOI:
   https://doi.org/10.1109/tit.2023.3280345. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import PaperLib.NumberTheory.FunctionField.ClosedPoint

/-!
# Function-Field and Riemann--Roch Preliminaries (`arXiv:2208.14569`)

Formalization of Subsections 2.1--2.2 (`Algebraic function fields` and `Riemann-Roch spaces`) of
Shu Liu, Liming Ma, Ting-Yi Wu, and Chaoping Xing, *A new construction of nonlinear codes via
algebraic function fields* (`arXiv:2208.14569v1`). Subsections 2.3--2.5 (`Zeta functions`, `Codes`,
and `Algebraic geometry codes`) are formalized in `Papers/arxiv-2208.14569/CodePreliminaries.lean`.

This module develops the function-field evaluation and Riemann--Roch interfaces inside
`namespace Papers.arxiv_2208_14569`:

1. **Rational place evaluation into $\mathbb{F}_q \cup \{\infty\}$ (`Option k`)**:
   `evalOption` evaluates a function $f \in F$ at a rational place $P$ into `Option k`, returning
   `some (P.evalAtRational hP ⟨f, hf⟩)` when $f \in \mathcal{O}_P$ and `none` ($\infty$) when
   $f \notin \mathcal{O}_P$, together with its `@[simp]` membership, zero/constant
   (`evalOption_zero`, `evalOption_algebraMap`), subtraction, and valuation API.
2. **Riemann--Roch join/meet and finite-field cardinality**:
   `riemannRochSpace_add_le_riemannRochSpace_sup`, `divisor_inf_add_sup_eq`,
   `natCard_riemannRochSpace_eq`, and the nonspecial high-degree cardinality formulas
   `natCard_riemannRochSpace_eq_of_two_mul_genus_sub_one_le` and
   `natCard_riemannRochSpace_eq_pow_of_intCast_eq`.
3. **Agreement at a rational place (`\label{lem:2.1}`)**:
   the shifted effective generalization
   `sub_mem_riemannRochSpace_add_add_sub_ofPoint_of_evalOption_eq`, the effective-divisor form
   `sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq_of_le`, and the exact pole-divisor
   statement `sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq`.
4. **Non-vacuity and sharpness witnesses on `RatFunc (ZMod 2)`**:
   `evalOption_ratFunc_zmod_two_witness` and
   `not_sub_mem_riemannRochSpace_add_sub_ofPoint_of_neg_coeff`.

## Main declarations

* `Papers.arxiv_2208_14569.evalOption`, `Papers.arxiv_2208_14569.evalOption_def`,
  `Papers.arxiv_2208_14569.evalOption_of_mem_integers`,
  `Papers.arxiv_2208_14569.evalOption_of_not_mem_integers`,
  `Papers.arxiv_2208_14569.evalOption_eq_none_iff`,
  `Papers.arxiv_2208_14569.evalOption_eq_some_iff`,
  `Papers.arxiv_2208_14569.evalOption_eq_some_iff_valuation_sub_lt_one`,
  `Papers.arxiv_2208_14569.evalOption_zero`, `Papers.arxiv_2208_14569.evalOption_algebraMap`,
  `Papers.arxiv_2208_14569.evalOption_sub`, `Papers.arxiv_2208_14569.evalOption_sub_eq_zero`,
  `Papers.arxiv_2208_14569.valuation_sub_lt_one_of_evalOption_eq`,
  `Papers.arxiv_2208_14569.not_mem_integers_of_evalOption_eq`,
  `Papers.arxiv_2208_14569.one_le_ord_sub_of_evalOption_eq`,
  `Papers.arxiv_2208_14569.card_option_field`.
* `Papers.arxiv_2208_14569.riemannRochSpace_add_le_riemannRochSpace_sup`,
  `Papers.arxiv_2208_14569.divisor_inf_add_sup_eq`,
  `Papers.arxiv_2208_14569.finite_riemannRochSpace`,
  `Papers.arxiv_2208_14569.natCard_riemannRochSpace_eq`,
  `Papers.arxiv_2208_14569.zero_le_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le`,
  `Papers.arxiv_2208_14569.natCard_riemannRochSpace_eq_of_two_mul_genus_sub_one_le`,
  `Papers.arxiv_2208_14569.natCard_riemannRochSpace_eq_pow_of_intCast_eq`,
  `Papers.arxiv_2208_14569.intCast_natCard_riemannRochSpace_eq_of_two_mul_genus_sub_one_le`.
* `Papers.arxiv_2208_14569.sub_mem_riemannRochSpace_add_add_sub_ofPoint_of_evalOption_eq`,
  `Papers.arxiv_2208_14569.sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq_of_le`,
  `Papers.arxiv_2208_14569.sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq`.
* `Papers.arxiv_2208_14569.evalOption_ratFunc_zmod_two_witness`,
  `Papers.arxiv_2208_14569.not_sub_mem_riemannRochSpace_add_sub_ofPoint_of_neg_coeff`.

## Source correspondence

Compiled Subsections 2.1--2.2 (`\section{Preliminaries}\label{sec:2}`, lines 256--297 of
`main.tex`):

* **Subsection 2.1 (Algebraic function fields, lines 256--273)**:
  * Rational place evaluation into $\mathbb{F}_q \cup \{\infty\}$: `evalOption`,
    `evalOption_eq_some_iff_valuation_sub_lt_one`, `evalOption_eq_none_iff`.
  * Principal, zero, pole, meet, and join divisors: `TauCeti.Divisor.zeros_sub_poles`,
    `TauCeti.Divisor.coeff_poles`, `divisor_inf_add_sup_eq`.
* **Subsection 2.2 (Riemann--Roch spaces, lines 275--297)**:
  * Riemann--Roch space and high-degree dimension/cardinality: `TauCeti.riemannRochSpace`,
    `natCard_riemannRochSpace_eq`, `natCard_riemannRochSpace_eq_of_two_mul_genus_sub_one_le`,
    `natCard_riemannRochSpace_eq_pow_of_intCast_eq`.
  * Meet and join of Riemann--Roch spaces: `TauCeti.riemannRochSpace_inf`,
    `riemannRochSpace_add_le_riemannRochSpace_sup`.
  * `\label{lem:2.1}` (lines 285--296):
    `sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq_of_le`,
    `sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq`.
-/

public section

namespace Papers.arxiv_2208_14569

open scoped WithZero
open Polynomial TauCeti
open TauCeti.AlgebraicGeometry

/-! ### 1. Rational place evaluation into `Option k` (`\Sigma = \mathbb{F}_q \cup \{\infty\}`) -/

section EvalOption

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Evaluation of a function `f : F` at a rational place `P` (`P.degree = 1`) into `Option k`,
modeling $\Sigma = \mathbb{F}_q \cup \{\infty\}$: returns `some (P.evalAtRational hP ⟨f, hf⟩)` when
`f ∈ P.integers`, and `none` ($\infty$) when `f ∉ P.integers`. -/
noncomputable def evalOption {P : Place k F} (hP : P.degree = 1) (f : F) : Option k :=
  let _ := Classical.propDecidable (f ∈ P.integers)
  if hf : f ∈ P.integers then some (P.evalAtRational hP ⟨f, hf⟩) else none

/-- Definitional expansion of `evalOption`. -/
theorem evalOption_def {P : Place k F} (hP : P.degree = 1) (f : F) :
    evalOption hP f =
      let _ := Classical.propDecidable (f ∈ P.integers)
      if hf : f ∈ P.integers then some (P.evalAtRational hP ⟨f, hf⟩) else none := by
  rfl

/-- Evaluation at a rational place of a regular function `f ∈ P.integers`. -/
@[simp, grind =]
theorem evalOption_of_mem_integers {P : Place k F} (hP : P.degree = 1) {f : F}
    (hf : f ∈ P.integers) :
    evalOption hP f = some (P.evalAtRational hP ⟨f, hf⟩) := by
  rw [evalOption_def, dite_eq_left]

/-- Evaluation at a rational place of a function with a pole (`f ∉ P.integers`) returns `none`. -/
@[simp, grind =]
theorem evalOption_of_not_mem_integers {P : Place k F} (hP : P.degree = 1) {f : F}
    (hf : f ∉ P.integers) :
    evalOption hP f = none := by
  rw [evalOption_def, dite_eq_right]
  intro hmem
  exact absurd hmem hf

/-- `evalOption hP f = none` if and only if `f ∉ P.integers`. -/
@[simp]
theorem evalOption_eq_none_iff {P : Place k F} (hP : P.degree = 1) {f : F} :
    evalOption hP f = none ↔ f ∉ P.integers := by
  by_cases hf : f ∈ P.integers <;> simp [hf]

/-- Characterization of `evalOption hP f = some c`. -/
theorem evalOption_eq_some_iff {P : Place k F} (hP : P.degree = 1) {f : F} {c : k} :
    evalOption hP f = some c ↔ ∃ hf : f ∈ P.integers, P.evalAtRational hP ⟨f, hf⟩ = c := by
  by_cases hf : f ∈ P.integers <;> simp [hf]

/-- Valuation characterization of `evalOption hP f = some c`: `v_P(f - c) < 1`. -/
theorem evalOption_eq_some_iff_valuation_sub_lt_one {P : Place k F} (hP : P.degree = 1)
    {f : F} {c : k} :
    evalOption hP f = some c ↔ P.valuation (f - algebraMap k F c) < 1 := by
  constructor
  · intro h
    obtain ⟨hf, hc⟩ := (evalOption_eq_some_iff hP).mp h
    rw [← hc]
    exact P.valuation_sub_evalAtRational_lt_one hP ⟨f, hf⟩
  · intro hlt
    have hf : f ∈ P.integers := by
      rw [Place.mem_integers_iff]
      have hadd : f = (f - algebraMap k F c) + algebraMap k F c := (sub_add_cancel f _).symm
      rw [hadd]
      exact (P.valuation.map_add _ _).trans
        (max_le hlt.le (P.mem_integers_iff.mp (P.algebraMap_mem_integers c)))
    rw [evalOption_of_mem_integers hP hf, Option.some.injEq,
      P.evalAtRational_eq_iff_valuation_sub_lt_one hP ⟨f, hf⟩ c]
    exact hlt

/-- Evaluating `⟨0, hf⟩` at a rational place returns `0`. -/
theorem evalAtRational_mk_zero {P : Place k F} (hP : P.degree = 1)
    (hf : (0 : F) ∈ P.integers) :
    P.evalAtRational hP ⟨0, hf⟩ = 0 :=
  map_zero (P.evalAtRational hP)

private lemma evalAtRational_mk_algebraMap {P : Place k F} (hP : P.degree = 1) (c : k)
    (hf : algebraMap k F c ∈ P.integers) :
    P.evalAtRational hP ⟨algebraMap k F c, hf⟩ = c :=
  P.evalAtRational_algebraMap hP c

/-- Evaluating `0` at any rational place yields `some 0`. -/
theorem evalOption_zero {P : Place k F} (hP : P.degree = 1) :
    evalOption hP 0 = some 0 := by
  rw [evalOption_of_mem_integers hP P.integers.zero_mem, evalAtRational_mk_zero]

/-- Evaluating a constant `c : k` at any rational place yields `some c`. -/
theorem evalOption_algebraMap {P : Place k F} (hP : P.degree = 1) (c : k) :
    evalOption hP (algebraMap k F c) = some c := by
  rw [evalOption_of_mem_integers hP (P.algebraMap_mem_integers c), evalAtRational_mk_algebraMap]

/-- Subtraction of finite evaluations at a rational place. -/
theorem evalOption_sub {P : Place k F} {hP : P.degree = 1} {f₁ f₂ : F} {c₁ c₂ : k}
    (h₁ : evalOption hP f₁ = some c₁) (h₂ : evalOption hP f₂ = some c₂) :
    evalOption hP (f₁ - f₂) = some (c₁ - c₂) := by
  obtain ⟨hf₁, rfl⟩ := (evalOption_eq_some_iff hP).mp h₁
  obtain ⟨hf₂, rfl⟩ := (evalOption_eq_some_iff hP).mp h₂
  have hsub : f₁ - f₂ ∈ P.integers := P.integers.sub_mem hf₁ hf₂
  rw [evalOption_of_mem_integers hP hsub]
  congr 1
  exact map_sub (P.evalAtRational hP) ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩

/-- If `f₁` and `f₂` have the same finite evaluation at `P`, then `(f₁ - f₂)(P) = 0`. -/
theorem evalOption_sub_eq_zero {P : Place k F} {hP : P.degree = 1} {f₁ f₂ : F} {c : k}
    (h₁ : evalOption hP f₁ = some c) (heq : evalOption hP f₁ = evalOption hP f₂) :
    evalOption hP (f₁ - f₂) = some 0 := by
  rw [evalOption_sub h₁ (heq.symm.trans h₁), sub_self]

/-- If `f₁` and `f₂` agree with a finite value at `P`, then `v_P(f₁ - f₂) < 1`. -/
theorem valuation_sub_lt_one_of_evalOption_eq {P : Place k F} {hP : P.degree = 1} {f₁ f₂ : F}
    {c : k} (h₁ : evalOption hP f₁ = some c) (heq : evalOption hP f₁ = evalOption hP f₂) :
    P.valuation (f₁ - f₂) < 1 := by
  have h0 := evalOption_sub_eq_zero h₁ heq
  rw [evalOption_eq_some_iff_valuation_sub_lt_one hP, map_zero, sub_zero] at h0
  exact h0

/-- If `f₁` and `f₂` both evaluate to `none` ($\infty$) at `P`, neither belongs to `P.integers`. -/
theorem not_mem_integers_of_evalOption_eq {P : Place k F} {hP : P.degree = 1} {f₁ f₂ : F}
    (h₁ : evalOption hP f₁ = none) (heq : evalOption hP f₁ = evalOption hP f₂) :
    f₁ ∉ P.integers ∧ f₂ ∉ P.integers :=
  ⟨(evalOption_eq_none_iff hP).mp h₁, (evalOption_eq_none_iff hP).mp (heq.symm.trans h₁)⟩

/-- If `f₁ ≠ f₂` have the same finite evaluation at `P`, then `1 ≤ P.ord (f₁ - f₂)`. -/
theorem one_le_ord_sub_of_evalOption_eq {P : Place k F} {hP : P.degree = 1} {f₁ f₂ : F} {c : k}
    (h₁ : evalOption hP f₁ = some c) (heq : evalOption hP f₁ = evalOption hP f₂)
    (hne : f₁ ≠ f₂) :
    1 ≤ P.ord (f₁ - f₂) := by
  have hlt := valuation_sub_lt_one_of_evalOption_eq h₁ heq
  have hpos := (P.valuation_lt_one_iff_ord_pos (sub_ne_zero.mpr hne)).mp hlt
  omega

end EvalOption

/-- Cardinality of the extended alphabet $\Sigma = k \cup \{\infty\}$ modeled as `Option k`. -/
theorem card_option_field (k : Type*) [Fintype k] :
    Fintype.card (Option k) = Fintype.card k + 1 :=
  Fintype.card_option

/-! ### 2. Riemann--Roch space join/meet and finite-field cardinality -/

section RiemannRochJoinAndCard

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The sum of two Riemann--Roch spaces is contained in the Riemann--Roch space of their join:
$\mathcal{L}(G) + \mathcal{L}(H) \subseteq \mathcal{L}(G \vee H)$. -/
theorem riemannRochSpace_add_le_riemannRochSpace_sup (G H : Divisor k F) :
    riemannRochSpace G + riemannRochSpace H ≤ riemannRochSpace (G ⊔ H) := by
  rw [Submodule.add_eq_sup]
  exact sup_le (riemannRochSpace_mono le_sup_left) (riemannRochSpace_mono le_sup_right)

/-- Lattice identity for Weil divisors: $(G \wedge H) + (G \vee H) = G + H$. -/
theorem divisor_inf_add_sup_eq (G H : Divisor k F) : G ⊓ H + G ⊔ H = G + H :=
  inf_add_sup G H

/-- Over a finite base field `k`, the Riemann--Roch space `L(D)` of any divisor of a function
field `F / k` is finite. -/
theorem finite_riemannRochSpace [Finite k] (hF : IsFunctionField k F) (D : Divisor k F) :
    Finite ↥(riemannRochSpace D) := by
  let _ := finiteDimensional_riemannRochSpace hF D
  exact Module.finite_of_finite (R := k) (M := ↥(riemannRochSpace D))

/-- Cardinality of a Riemann--Roch space: $|\mathcal{L}(D)| = |k|^{\ell(D)}$ (for finite `k`,
this is the genuine finite cardinality since `L(D)` is finite by `finite_riemannRochSpace`). -/
theorem natCard_riemannRochSpace_eq (hF : IsFunctionField k F) (D : Divisor k F) :
    Nat.card ↥(riemannRochSpace D) = Nat.card k ^ D.dim := by
  let _ := finiteDimensional_riemannRochSpace hF D
  rw [Divisor.dim_def, Module.natCard_eq_pow_finrank (K := k)]

/-- Guard lemma: when `2 * g - 1 ≤ deg D`, the Riemann--Roch exponent `deg D + 1 - g` is
nonnegative. -/
theorem zero_le_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le
    {D : Divisor k F} (hD : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D) :
    0 ≤ Divisor.degree D + 1 - (genus k F : ℤ) := by
  omega

/-- Over an exact constant field `k`, if `2 * g - 1 ≤ deg D`, then
$|\mathcal{L}(D)| = |k|^{\deg D + 1 - g}$ (with `0 ≤ deg D + 1 - g`). -/
theorem natCard_riemannRochSpace_eq_of_two_mul_genus_sub_one_le
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D) :
    Nat.card ↥(riemannRochSpace D) =
      Nat.card k ^ (Divisor.degree D + 1 - (genus k F : ℤ)).toNat := by
  rw [natCard_riemannRochSpace_eq hF D]
  have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hD
  have hnat : D.dim = (Divisor.degree D + 1 - (genus k F : ℤ)).toNat := by omega
  rw [hnat]

/-- `.toNat`-free natural-number form of
`natCard_riemannRochSpace_eq_of_two_mul_genus_sub_one_le`: whenever `2 * g - 1 ≤ deg D` and
`(n : ℤ) = deg D + 1 - g`, `Nat.card ↥(riemannRochSpace D) = Nat.card k ^ n`. -/
theorem natCard_riemannRochSpace_eq_pow_of_intCast_eq
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D) {n : ℕ}
    (hn : (n : ℤ) = Divisor.degree D + 1 - (genus k F : ℤ)) :
    Nat.card ↥(riemannRochSpace D) = Nat.card k ^ n := by
  rw [natCard_riemannRochSpace_eq hF D]
  have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hD
  have hnat : D.dim = n := by omega
  rw [hnat]

/-- Integer-cast and nonnegativity-guarded form of
`natCard_riemannRochSpace_eq_of_two_mul_genus_sub_one_le` avoiding `.toNat` truncation. -/
theorem intCast_natCard_riemannRochSpace_eq_of_two_mul_genus_sub_one_le
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D) :
    0 ≤ Divisor.degree D + 1 - (genus k F : ℤ) ∧
      (D.dim : ℤ) = Divisor.degree D + 1 - (genus k F : ℤ) ∧
      (Nat.card ↥(riemannRochSpace D) : ℤ) = (Nat.card k : ℤ) ^ D.dim := by
  refine ⟨by omega,
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hD, ?_⟩
  exact_mod_cast natCard_riemannRochSpace_eq hF D

end RiemannRochJoinAndCard

/-! ### 3. Lemma 2.1 (`\label{lem:2.1}`): agreement at a rational place -/

section Lemma2_1

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem valuation_le_exp_neg_one_of_lt_one_place {P : Place k F} {x : F}
    (hlt : P.valuation x < 1) : P.valuation x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos := (P.valuation_lt_one_iff_ord_pos hx).mp hlt
    rw [P.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp]
    omega

/-- **Shifted effective generalization of Lemma 2.1**: if `0 ≤ G₁`, `0 ≤ G₂`, `D.coeff P ≤ 0`,
`0 ≤ (D + G₁).coeff P`, `0 ≤ (D + G₂).coeff P`, `f₁ ∈ L(D + G₁)`, `f₂ ∈ L(D + G₂)`, and
`evalOption hP f₁ = evalOption hP f₂`, then `f₁ - f₂ ∈ L(D + G₁ + G₂ - P)`. -/
theorem sub_mem_riemannRochSpace_add_add_sub_ofPoint_of_evalOption_eq
    {P : Place k F} (hP : P.degree = 1) {D G₁ G₂ : Divisor k F}
    (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hDP : D.coeff P ≤ 0)
    (hDG₁ : 0 ≤ (D + G₁).coeff P) (hDG₂ : 0 ≤ (D + G₂).coeff P)
    {f₁ f₂ : F} (hf₁ : f₁ ∈ riemannRochSpace (D + G₁))
    (hf₂ : f₂ ∈ riemannRochSpace (D + G₂))
    (heval : evalOption hP f₁ = evalOption hP f₂) :
    f₁ - f₂ ∈ riemannRochSpace (D + G₁ + G₂ - WeilDivisor.ofPoint P) := by
  rw [mem_riemannRochSpace_iff]
  intro Q
  by_cases hQP : Q = P
  · subst hQP
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_add,
      WeilDivisor.coeff_ofPoint_self]
    by_cases hf₁_int : f₁ ∈ Q.integers
    · have h1 : evalOption hP f₁ = some (Q.evalAtRational hP ⟨f₁, hf₁_int⟩) :=
        evalOption_of_mem_integers hP hf₁_int
      have hlt := valuation_sub_lt_one_of_evalOption_eq h1 heval
      have hexp := valuation_le_exp_neg_one_of_lt_one_place hlt
      refine hexp.trans (WithZero.exp_le_exp.mpr ?_)
      have hG₂Q : 0 ≤ G₂.coeff Q := WeilDivisor.coeff_nonneg hG₂ Q
      rw [WeilDivisor.coeff_add] at hDG₁
      omega
    · have h1 : evalOption hP f₁ = none := evalOption_of_not_mem_integers hP hf₁_int
      obtain ⟨hf₁_nmem, hf₂_nmem⟩ := not_mem_integers_of_evalOption_eq h1 heval
      have hv₁ : 1 < Q.valuation f₁ := lt_of_not_ge fun hle ↦
        hf₁_nmem (Q.mem_integers_iff.mpr hle)
      have hv₂ : 1 < Q.valuation f₂ := lt_of_not_ge fun hle ↦
        hf₂_nmem (Q.mem_integers_iff.mpr hle)
      have hbd₁ : Q.valuation f₁ ≤ WithZero.exp ((D + G₁).coeff Q) :=
        mem_riemannRochSpace_iff.mp hf₁ Q
      have hbd₂ : Q.valuation f₂ ≤ WithZero.exp ((D + G₂).coeff Q) :=
        mem_riemannRochSpace_iff.mp hf₂ Q
      have hcoeff₁ : 1 ≤ (D + G₁).coeff Q := by
        have hlt_exp : WithZero.exp (0 : ℤ) < WithZero.exp ((D + G₁).coeff Q) := by
          simpa only [WithZero.exp_zero] using hv₁.trans_le hbd₁
        rw [WithZero.exp_lt_exp] at hlt_exp
        omega
      have hcoeff₂ : 1 ≤ (D + G₂).coeff Q := by
        have hlt_exp : WithZero.exp (0 : ℤ) < WithZero.exp ((D + G₂).coeff Q) := by
          simpa only [WithZero.exp_zero] using hv₂.trans_le hbd₂
        rw [WithZero.exp_lt_exp] at hlt_exp
        omega
      rw [WeilDivisor.coeff_add] at hcoeff₁ hcoeff₂
      have hle_max : Q.valuation (f₁ - f₂) ≤
          WithZero.exp (max ((D + G₁).coeff Q) ((D + G₂).coeff Q)) := by
        refine (Q.valuation.map_sub f₁ f₂).trans (max_le ?_ ?_)
        · exact hbd₁.trans (WithZero.exp_le_exp.mpr (le_max_left _ _))
        · exact hbd₂.trans (WithZero.exp_le_exp.mpr (le_max_right _ _))
      refine hle_max.trans (WithZero.exp_le_exp.mpr ?_)
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_add]
      omega
  · have hmem : f₁ - f₂ ∈ riemannRochSpace ((D + G₁) ⊔ (D + G₂)) := by
      refine riemannRochSpace_add_le_riemannRochSpace_sup (D + G₁) (D + G₂) ?_
      rw [Submodule.add_eq_sup]
      exact (riemannRochSpace (D + G₁) ⊔ riemannRochSpace (D + G₂)).sub_mem
        (Submodule.mem_sup_left hf₁) (Submodule.mem_sup_right hf₂)
    have hQ := mem_riemannRochSpace_iff.mp hmem Q
    refine hQ.trans (WithZero.exp_le_exp.mpr ?_)
    have hG₁Q : 0 ≤ G₁.coeff Q := WeilDivisor.coeff_nonneg hG₁ Q
    have hG₂Q : 0 ≤ G₂.coeff Q := WeilDivisor.coeff_nonneg hG₂ Q
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_sup,
      WeilDivisor.coeff_ofPoint_of_ne hQP, sub_zero]
    omega

/-- **Generalized Lemma 2.1 for effective bounding divisors**: if `0 ≤ D₁`, `0 ≤ D₂`,
`f₁ ∈ L(D₁)`, `f₂ ∈ L(D₂)`, and `evalOption hP f₁ = evalOption hP f₂` at a rational place `P`,
then `f₁ - f₂ ∈ L(D₁ + D₂ - P)`. -/
theorem sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq_of_le
    {P : Place k F} (hP : P.degree = 1) {D₁ D₂ : Divisor k F}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    {f₁ f₂ : F} (hf₁ : f₁ ∈ riemannRochSpace D₁) (hf₂ : f₂ ∈ riemannRochSpace D₂)
    (heval : evalOption hP f₁ = evalOption hP f₂) :
    f₁ - f₂ ∈ riemannRochSpace (D₁ + D₂ - WeilDivisor.ofPoint P) := by
  have h := sub_mem_riemannRochSpace_add_add_sub_ofPoint_of_evalOption_eq hP hD₁ hD₂
    (D := 0) (by simp) (by simpa using WeilDivisor.coeff_nonneg hD₁ P)
    (by simpa using WeilDivisor.coeff_nonneg hD₂ P)
    (by simpa using hf₁) (by simpa using hf₂) heval
  simpa only [zero_add] using h

/-- **Lemma 2.1** (`\label{lem:2.1}`): let $f_1, f_2 \in F \setminus \{0\}$ have pole divisors
$G_1 = (f_1)_\infty$ and $G_2 = (f_2)_\infty$. If $f_1(P) = f_2(P) \in \mathbb{F}_q \cup \{\infty\}$
at a rational place $P$, then $f_1 - f_2 \in \mathcal{L}(G_1 + G_2 - P)$. -/
theorem sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq
    (hF : IsFunctionField k F) {P : Place k F} (hP : P.degree = 1)
    {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (heval : evalOption hP f₁ = evalOption hP f₂) :
    f₁ - f₂ ∈ riemannRochSpace
      (Divisor.poles hF (Units.mk0 f₁ hf₁) + Divisor.poles hF (Units.mk0 f₂ hf₂) -
        WeilDivisor.ofPoint P) :=
  sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq_of_le hP
    (Divisor.poles_nonneg hF _) (Divisor.poles_nonneg hF _)
    (mem_riemannRochSpace_poles hF (Units.mk0 f₁ hf₁))
    (mem_riemannRochSpace_poles hF (Units.mk0 f₂ hf₂))
    heval

end Lemma2_1

/-! ### 4. Non-vacuity and sharpness witnesses on `RatFunc (ZMod 2)` -/

section Witnesses

/-- Concrete non-vacuity witness on `RatFunc (ZMod 2)` for `evalOption` and Lemma 2.1 across both
the finite-evaluation branch (`some 1 = some 1`, `some 0 = some 0`) and the pole branch
(`none = none`). -/
theorem evalOption_ratFunc_zmod_two_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let P₀ : Place (ZMod 2) (RatFunc (ZMod 2)) :=
      Place.adicOfIrreducible (irreducible_X (R := ZMod 2))
    let P₁ : Place (ZMod 2) (RatFunc (ZMod 2)) :=
      Place.adicOfIrreducible (irreducible_X_sub_C (1 : ZMod 2))
    let Pinf : Place (ZMod 2) (RatFunc (ZMod 2)) := Place.infty (ZMod 2)
    let f₁ : RatFunc (ZMod 2) := RatFunc.X
    let f₂ : RatFunc (ZMod 2) := RatFunc.X ^ 2
    have hP₀ : P₀.degree = 1 := by simp [P₀]
    have hP₁ : P₁.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C 1
    have hPinf : Pinf.degree = 1 := Place.degree_infty (ZMod 2)
    have hf₁ : f₁ ≠ 0 := RatFunc.X_ne_zero
    have hf₂ : f₂ ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero
    evalOption hP₀ f₁ = some 0 ∧
    evalOption hP₀ f₂ = some 0 ∧
    evalOption hP₁ f₁ = some 1 ∧
    evalOption hP₁ f₂ = some 1 ∧
    evalOption hPinf f₁ = none ∧
    evalOption hPinf f₂ = none ∧
    f₁ - f₂ ≠ 0 ∧
    f₁ - f₂ ∈ riemannRochSpace
      (Divisor.poles (IsFunctionField.ratFunc (ZMod 2)) (Units.mk0 f₁ hf₁) +
        Divisor.poles (IsFunctionField.ratFunc (ZMod 2)) (Units.mk0 f₂ hf₂) -
        WeilDivisor.ofPoint Pinf) ∧
    f₁ - f₂ ∈ riemannRochSpace
      (Divisor.poles (IsFunctionField.ratFunc (ZMod 2)) (Units.mk0 f₁ hf₁) +
        Divisor.poles (IsFunctionField.ratFunc (ZMod 2)) (Units.mk0 f₂ hf₂) -
        WeilDivisor.ofPoint P₁) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P₀ : Place (ZMod 2) (RatFunc (ZMod 2)) :=
    Place.adicOfIrreducible (irreducible_X (R := ZMod 2))
  let P₁ : Place (ZMod 2) (RatFunc (ZMod 2)) :=
    Place.adicOfIrreducible (irreducible_X_sub_C (1 : ZMod 2))
  let Pinf : Place (ZMod 2) (RatFunc (ZMod 2)) := Place.infty (ZMod 2)
  let f₁ : RatFunc (ZMod 2) := RatFunc.X
  let f₂ : RatFunc (ZMod 2) := RatFunc.X ^ 2
  have hP₀ : P₀.degree = 1 := by simp [P₀]
  have hP₁ : P₁.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C 1
  have hPinf : Pinf.degree = 1 := Place.degree_infty (ZMod 2)
  have hf₁ : f₁ ≠ 0 := RatFunc.X_ne_zero
  have hf₂ : f₂ ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero
  have hp₀_f₁ : evalOption hP₀ f₁ = some 0 := by
    rw [evalOption_eq_some_iff_valuation_sub_lt_one, map_zero, sub_zero,
      P₀.valuation_lt_one_iff_ord_pos hf₁]
    simp [P₀, f₁]
  have hp₀_f₂ : evalOption hP₀ f₂ = some 0 := by
    rw [evalOption_eq_some_iff_valuation_sub_lt_one, map_zero, sub_zero,
      P₀.valuation_lt_one_iff_ord_pos hf₂]
    dsimp only [P₀, f₂]
    rw [Place.ord_pow, Place.ord_adicOfIrreducible_X_self]
    omega
  have hp₁_f₁ : evalOption hP₁ f₁ = some 1 := by
    rw [evalOption_of_mem_integers hP₁ (Place.X_mem_integers_adicOfIrreducible _),
      Place.evalAtRational_X_adicOfIrreducible_X_sub_C]
  have hp₁_f₂ : evalOption hP₁ f₂ = some 1 := by
    rw [evalOption_eq_some_iff_valuation_sub_lt_one]
    have hsub : f₂ - algebraMap (ZMod 2) (RatFunc (ZMod 2)) 1 =
        (RatFunc.X - RatFunc.C (1 : ZMod 2)) ^ 2 := by
      dsimp only [f₂]
      have hz : ((2 : ℕ) : ZMod 2) = 0 := by decide
      have h2 : (2 : RatFunc (ZMod 2)) = 0 := by
        calc (2 : RatFunc (ZMod 2))
            = algebraMap (ZMod 2) (RatFunc (ZMod 2)) ((2 : ℕ) : ZMod 2) := by
              rw [map_natCast]; norm_cast
          _ = 0 := by rw [hz, map_zero]
      rw [map_one, map_one]
      linear_combination (RatFunc.X - 1) * h2
    have hsub_ne : f₂ - algebraMap (ZMod 2) (RatFunc (ZMod 2)) 1 ≠ 0 := by
      rw [hsub]
      exact pow_ne_zero 2 (RatFunc.X_sub_C_ne_zero 1)
    rw [hsub, P₁.valuation_lt_one_iff_ord_pos (hsub ▸ hsub_ne)]
    dsimp only [P₁]
    rw [Place.ord_pow, Place.ord_adicOfIrreducible_X_sub_C_self]
    omega
  have hpinf_f₁ : evalOption hPinf f₁ = none := by
    rw [evalOption_of_not_mem_integers hPinf (Place.X_notMem_integers_iff_eq_infty.mpr rfl)]
  have hpinf_f₂ : evalOption hPinf f₂ = none := by
    refine evalOption_of_not_mem_integers hPinf ?_
    rw [Place.mem_integers_iff_ord_nonneg]
    dsimp only [f₂, Pinf]
    rw [Place.ord_pow, Place.ord_infty, RatFunc.intDegree_X]
    omega
  have hne : f₁ - f₂ ≠ 0 := by
    intro heq
    have hord := congrArg (Place.infty (ZMod 2)).ord (sub_eq_zero.mp heq)
    dsimp only [f₁, f₂] at hord
    simp only [Place.ord_pow, Place.ord_infty, RatFunc.intDegree_X] at hord
    omega
  refine ⟨hp₀_f₁, hp₀_f₂, hp₁_f₁, hp₁_f₂, hpinf_f₁, hpinf_f₂, hne, ?_, ?_⟩
  · exact sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq
      (IsFunctionField.ratFunc (ZMod 2)) hPinf hf₁ hf₂ (hpinf_f₁.trans hpinf_f₂.symm)
  · exact sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq
      (IsFunctionField.ratFunc (ZMod 2)) hP₁ hf₁ hf₂ (hp₁_f₁.trans hp₁_f₂.symm)

/-- Sharpness witness for `sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq_of_le`:
dropping global effectivity `0 ≤ D₁`, `0 ≤ D₂` away from `P` breaks the conclusion, even when
`0 ≤ D₁.coeff P` and `0 ≤ D₂.coeff P`. -/
theorem not_sub_mem_riemannRochSpace_add_sub_ofPoint_of_neg_coeff :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (P : Place (ZMod 2) (RatFunc (ZMod 2))) (hP : P.degree = 1)
      (D₁ D₂ : Divisor (ZMod 2) (RatFunc (ZMod 2))) (f₁ f₂ : RatFunc (ZMod 2)),
      0 ≤ D₁.coeff P ∧ 0 ≤ D₂.coeff P ∧
      f₁ ∈ riemannRochSpace D₁ ∧ f₂ ∈ riemannRochSpace D₂ ∧
      evalOption hP f₁ = evalOption hP f₂ ∧
      f₁ - f₂ ∉ riemannRochSpace (D₁ + D₂ - WeilDivisor.ofPoint P) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Place (ZMod 2) (RatFunc (ZMod 2)) := Place.infty (ZMod 2)
  let Q : Place (ZMod 2) (RatFunc (ZMod 2)) :=
    Place.adicOfIrreducible (irreducible_X (R := ZMod 2))
  have hP : P.degree = 1 := Place.degree_infty (ZMod 2)
  have hQP : Q ≠ P := Place.adicOfIrreducible_ne_infty _
  let D : Divisor (ZMod 2) (RatFunc (ZMod 2)) :=
    (2 : ℤ) • WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q
  let f₁ : RatFunc (ZMod 2) := RatFunc.X
  let f₂ : RatFunc (ZMod 2) := RatFunc.X ^ 2
  have hf₁ : f₁ ∈ riemannRochSpace D := by
    rw [mem_riemannRochSpace_iff_neg_le_ord RatFunc.X_ne_zero]
    intro R
    rcases eq_or_ne R P with rfl | hRP
    · simp only [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQP.symm, mul_one,
        sub_zero, f₁, P, Place.ord_infty, RatFunc.intDegree_X]
      omega
    · rcases eq_or_ne R Q with rfl | hRQ
      · simp only [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero,
          zero_sub, neg_neg, f₁, Q, Place.ord_adicOfIrreducible_X_self]
        omega
      · simp only [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne hRP, WeilDivisor.coeff_ofPoint_of_ne hRQ,
          mul_zero, sub_zero, neg_zero]
        rw [Place.ord_X_eq_zero_of_ne hRQ hRP]
  have hf₂ : f₂ ∈ riemannRochSpace D := by
    rw [mem_riemannRochSpace_iff_neg_le_ord (pow_ne_zero 2 RatFunc.X_ne_zero)]
    intro R
    rcases eq_or_ne R P with rfl | hRP
    · simp only [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQP.symm, mul_one,
        sub_zero, f₂, P, Place.ord_pow, Place.ord_infty, RatFunc.intDegree_X]
      omega
    · rcases eq_or_ne R Q with rfl | hRQ
      · simp only [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero,
          zero_sub, neg_neg, f₂, Q, Place.ord_pow, Place.ord_adicOfIrreducible_X_self]
        omega
      · simp only [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne hRP, WeilDivisor.coeff_ofPoint_of_ne hRQ,
          mul_zero, sub_zero, neg_zero]
        dsimp only [f₂]
        rw [Place.ord_pow, Place.ord_X_eq_zero_of_ne hRQ hRP, mul_zero]
  have heval : evalOption hP f₁ = evalOption hP f₂ := by
    have h1 : evalOption hP f₁ = none :=
      evalOption_of_not_mem_integers hP (Place.X_notMem_integers_iff_eq_infty.mpr rfl)
    have h2 : evalOption hP f₂ = none := by
      refine evalOption_of_not_mem_integers hP ?_
      rw [Place.mem_integers_iff_ord_nonneg]
      dsimp only [f₂, P]
      rw [Place.ord_pow, Place.ord_infty, RatFunc.intDegree_X]
      omega
    exact h1.trans h2.symm
  have hDP : 0 ≤ D.coeff P := by
    simp only [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQP.symm, mul_one, sub_zero]
    omega
  refine ⟨P, hP, D, D, f₁, f₂, hDP, hDP, hf₁, hf₂, heval, ?_⟩
  intro hmem
  have hne : f₁ - f₂ ≠ 0 := by
    intro h0
    have hord := congrArg P.ord (sub_eq_zero.mp h0)
    dsimp only [f₁, f₂, P] at hord
    simp only [Place.ord_pow, Place.ord_infty, RatFunc.intDegree_X] at hord
    omega
  have hQmem := (mem_riemannRochSpace_iff_neg_le_ord hne).mp hmem Q
  have hfac : f₁ - f₂ = RatFunc.X * (1 - RatFunc.X) := by ring
  have h1X : (1 - RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := by
    intro h0
    have hord := congrArg P.ord (sub_eq_zero.mp h0)
    dsimp only [P] at hord
    simp only [Place.ord_one, Place.ord_infty, RatFunc.intDegree_X] at hord
    omega
  have hord_1X : Q.ord (1 - RatFunc.X) = 0 := by
    have hmem_int : (1 - RatFunc.X : RatFunc (ZMod 2)) ∈ Q.integers :=
      Q.integers.sub_mem Q.integers.one_mem (Place.X_mem_integers_adicOfIrreducible _)
    have hnot_pos : ¬ 0 < Q.ord (1 - RatFunc.X) := by
      intro hpos
      have hsub : (1 - RatFunc.X : RatFunc (ZMod 2)) = -(RatFunc.X - RatFunc.C (1 : ZMod 2)) := by
        simp
      rw [hsub, Q.ord_neg, Place.ord_X_sub_C_pos_iff] at hpos
      have hassoc : Associated (X : (ZMod 2)[X]) (X - C 1) :=
        (Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp hpos
      have h0 : (X - C (1 : ZMod 2)).eval 0 = 0 := by
        obtain ⟨u, hu⟩ := hassoc
        have := congrArg (eval 0) hu
        simp at this
      simp at h0
    have hnonneg := Q.mem_integers_iff_ord_nonneg.mp hmem_int
    omega
  have hord_sub : Q.ord (f₁ - f₂) = 1 := by
    rw [hfac, Q.ord_mul RatFunc.X_ne_zero h1X, Place.ord_adicOfIrreducible_X_self, hord_1X,
      add_zero]
  simp only [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, zero_sub]
    at hQmem
  omega

end Witnesses

end Papers.arxiv_2208_14569
