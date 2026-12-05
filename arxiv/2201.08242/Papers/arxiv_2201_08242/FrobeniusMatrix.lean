module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bartoli, Giovanni Zini, Ferdinando
   Zullo, "Non-minimum tensor rank Gabidulin codes", arXiv:2201.08242,
   https://arxiv.org/abs/2201.08242, DOI: https://doi.org/10.1016/j.laa.2022.06.012. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Frobenius-Orbit Linear System and Auxiliary Rational Functions

This module formalizes the degree-four Frobenius orbit injectivity lemma, the auxiliary
rational expressions $N(\lambda)$ and $D(\lambda)$ and their non-vanishing across the three
solution branches over a degree-four finite-field extension $\mathbb{F}_{q^4} / \mathbb{F}_q$,
the $10 \times 10$ Frobenius-orbit matrix $M$, Galois descent of its right kernel to
$\mathbb{F}_q^{10}$ whenever $\mathrm{rank}(M) < 10$, and the generic Cauchy matrix kernel
triviality lemma, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_08242.not_mem_frobeniusPow_two_orbit`: an element outside the quadratic
  subfield $\mathbb{F}_{q^2}$ is nonzero, not fixed by the $q$-Frobenius map, and has four
  distinct Frobenius conjugates.
* `Papers.arxiv_2201_08242.stepOneN`, `Papers.arxiv_2201_08242.stepOneD`: the auxiliary
  expressions $N(\lambda) = \lambda Z^{q^2} Y^q + 1$ and $D(\lambda) = \lambda Z^{q^2} Y + 1$.
* `Papers.arxiv_2201_08242.stepOneN_ne_zero_of_R1`,
  `Papers.arxiv_2201_08242.stepOneD_ne_zero_of_R1`,
  `Papers.arxiv_2201_08242.stepOneN_ne_zero_of_R2`,
  `Papers.arxiv_2201_08242.stepOneD_ne_zero_of_R2`,
  `Papers.arxiv_2201_08242.stepOneN_ne_zero_of_R3`,
  `Papers.arxiv_2201_08242.stepOneD_ne_zero_of_R3`,
  `Papers.arxiv_2201_08242.stepOneN_ne_zero`,
  `Papers.arxiv_2201_08242.stepOneD_ne_zero`: non-vanishing of $N(\lambda)$ and $D(\lambda)$.
* `Papers.arxiv_2201_08242.frobSystemMatrix`: the $10 \times 10$ Frobenius-orbit matrix $M$.
* `Papers.arxiv_2201_08242.frobRowPerm`,
  `Papers.arxiv_2201_08242.frobSystemMatrix_pow_card`,
  `Papers.arxiv_2201_08242.exists_rat_ker_of_frobSystemMatrix_rank_lt`: row-permutation
  equivariance under the $q$-Frobenius map and existence of a nonzero $\mathbb{F}_q$-rational
  kernel vector whenever $\mathrm{rank}(M) < 10$.
* `Papers.arxiv_2201_08242.cauchy_four_eq_zero`: invertibility of $4 \times 4$ Cauchy matrices
  via Lagrange polynomial degree bounds.

## Source correspondence

* `arXiv:2201.08242` (`main.tex`):
  * Section 4.1 (`main.tex:333`): `stepOneN`, `stepOneD`, `stepOneN_ne_zero`, `stepOneD_ne_zero`
  * Equation  (`main.tex:372–385`): `frobSystemMatrix`
  * Section 4.1 Frobenius-orbit descent (`main.tex:387–389`): `frobRowPerm`,
    `frobSystemMatrix_pow_card`, `exists_rat_ker_of_frobSystemMatrix_rank_lt`
  * Appendix  (`main.tex:667–685`): `cauchy_four_eq_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_08242

open scoped Matrix

/-! ### 1. Auxiliary Expressions $N(\lambda)$ and $D(\lambda)$ and Non-Vanishing -/

section StepOneND

/-- Given a finite base field `F` of cardinality `q = Fintype.card F` and an `F`-algebra field
`E`, `stepOneN F Y Z lam` is the numerator factor $\lambda Z^{q^2} Y^q + 1$. -/
def stepOneN (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (Y Z : E) (lam : F) : E :=
  algebraMap F E lam * Z ^ (Fintype.card F ^ 2) * Y ^ Fintype.card F + 1

theorem stepOneN_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (Y Z : E) :
    stepOneN F Y Z =
      fun lam ↦ algebraMap F E lam * Z ^ (Fintype.card F ^ 2) * Y ^ Fintype.card F + 1 := by
  rfl

@[simp, grind =]
theorem stepOneN_apply (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (Y Z : E) (lam : F) :
    stepOneN F Y Z lam =
      algebraMap F E lam * Z ^ (Fintype.card F ^ 2) * Y ^ Fintype.card F + 1 := by
  rfl

/-- Given a finite base field `F` of cardinality `q = Fintype.card F` and an `F`-algebra field
`E`, `stepOneD F Y Z lam` is the denominator factor $\lambda Z^{q^2} Y + 1$. -/
def stepOneD (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (Y Z : E) (lam : F) : E :=
  algebraMap F E lam * Z ^ (Fintype.card F ^ 2) * Y + 1

theorem stepOneD_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (Y Z : E) :
    stepOneD F Y Z =
      fun lam ↦ algebraMap F E lam * Z ^ (Fintype.card F ^ 2) * Y + 1 := by
  rfl

@[simp, grind =]
theorem stepOneD_apply (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (Y Z : E) (lam : F) :
    stepOneD F Y Z lam = algebraMap F E lam * Z ^ (Fintype.card F ^ 2) * Y + 1 := by
  rfl

private lemma frob_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (x : E) :
    FiniteField.frobeniusAlgHom F E x = x ^ Fintype.card F := by
  have h := TauCeti.FiniteField.frobeniusAlgHom_pow_apply (K := F) (A := E) 1 x
  rwa [pow_one, pow_one, Nat.card_eq_fintype_card] at h

private lemma add_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (a b : E) :
    (a + b) ^ Fintype.card F = a ^ Fintype.card F + b ^ Fintype.card F := by
  rw [← frob_apply (F := F), map_add, frob_apply, frob_apply]

private lemma sub_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (a b : E) :
    (a - b) ^ Fintype.card F = a ^ Fintype.card F - b ^ Fintype.card F := by
  rw [← frob_apply (F := F), map_sub, frob_apply, frob_apply]

private lemma neg_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (a : E) :
    (-a) ^ Fintype.card F = -a ^ Fintype.card F := by
  rw [← frob_apply (F := F), map_neg, frob_apply]

private lemma sum_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    {ι : Type*} (s : Finset ι) (f : ι → E) :
    (∑ i ∈ s, f i) ^ Fintype.card F = ∑ i ∈ s, (f i) ^ Fintype.card F := by
  rw [← frob_apply (F := F), map_sum]
  simp only [frob_apply]

private lemma algebraMap_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (c : F) :
    (algebraMap F E c) ^ Fintype.card F = algebraMap F E c := by
  rw [← map_pow, FiniteField.pow_card]

private lemma mem_frobeniusPow_one_iff {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {x : E} :
    x ∈ IntermediateField.frobeniusPow F E 1 ↔ x ^ Fintype.card F = x := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card, pow_one]

private lemma mem_frobeniusPow_two_iff {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {x : E} :
    x ∈ IntermediateField.frobeniusPow F E 2 ↔ x ^ (Fintype.card F ^ 2) = x := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card]

private lemma pow_card_eq_self_of_mul_add_one_eq_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {lam : F} {W : E} (h : algebraMap F E lam * W + 1 = 0) :
    W ^ Fintype.card F = W ∧ W ≠ 0 := by
  have hW0 : W ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hlam0 : lam ≠ 0 := fun hl0 ↦ by simp [hl0] at h
  have hW : W = algebraMap F E (-lam⁻¹) := by
    have hlamE : algebraMap F E lam ≠ 0 := by simpa using hlam0
    apply mul_left_cancel₀ hlamE
    rw [← map_mul, mul_neg, mul_inv_cancel₀ hlam0, map_neg, map_one]
    linear_combination h
  exact ⟨hW ▸ algebraMap_pow_card (-lam⁻¹), hW0⟩

private lemma pow_card_pow_four {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (x : E) :
    x ^ (Fintype.card F ^ 4) = x := by
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ 4 := by
    simpa [Nat.card_eq_fintype_card, hdim] using Module.natCard_eq_pow_finrank (K := F) (V := E)
  rw [← hcard]
  exact FiniteField.pow_card x

private lemma pow_card_injective (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] :
    Function.Injective (fun x : E ↦ x ^ Fintype.card F) := by
  intro a b hab
  apply (FiniteField.frobeniusAlgHom F E).injective
  change FiniteField.frobeniusAlgHom F E a = FiniteField.frobeniusAlgHom F E b
  rwa [frob_apply, frob_apply]

/-- Over a degree-four finite-field extension `E / F`, an element `x ∉ frobeniusPow F E 2` is
nonzero, satisfies `x ^ q ≠ x`, and has four distinct `q`-Frobenius conjugates
`x, x ^ q, x ^ (q ^ 2), x ^ (q ^ 3)`. -/
theorem not_mem_frobeniusPow_two_orbit {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) {x : E}
    (hx2 : x ∉ IntermediateField.frobeniusPow F E 2) :
    x ≠ 0 ∧ x ^ Fintype.card F ≠ x ∧
      Function.Injective
        (![x, x ^ Fintype.card F, x ^ (Fintype.card F ^ 2), x ^ (Fintype.card F ^ 3)] :
          Fin 4 → E) := by
  rw [mem_frobeniusPow_two_iff] at hx2
  have hq0 : Fintype.card F ≠ 0 := Fintype.card_pos.ne'
  set q := Fintype.card F
  have hx0 : x ≠ 0 := fun h ↦ hx2 (by simp [h, sq, hq0])
  have hxq : x ^ q ≠ x := fun h ↦ hx2 (by rw [sq, pow_mul, h, h])
  refine ⟨hx0, hxq, ?_⟩
  have hinj : ∀ {a b : E}, a ^ q = b ^ q → a = b := fun h ↦ pow_card_injective F h
  have hx4 : x ^ (q ^ 4) = x := pow_card_pow_four hdim x
  have h01 : x ≠ x ^ q := Ne.symm hxq
  have h02 : x ≠ x ^ (q ^ 2) := Ne.symm hx2
  have h12 : x ^ q ≠ x ^ (q ^ 2) := fun h ↦ h01 (hinj (by rwa [← pow_mul, ← sq]))
  have h23 : x ^ (q ^ 2) ≠ x ^ (q ^ 3) := fun h ↦
    h12 (hinj (by rwa [← pow_mul, ← sq, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring]))
  have h13 : x ^ q ≠ x ^ (q ^ 3) := fun h ↦
    h02 (hinj (by rwa [← pow_mul, show q ^ 2 * q = q ^ 3 by ring]))
  have h03 : x ≠ x ^ (q ^ 3) := by
    intro h
    have h' : x ^ q = (x ^ (q ^ 3)) ^ q := congrArg (· ^ q) h
    rw [← pow_mul, show q ^ 3 * q = q ^ 4 by ring, hx4] at h'
    exact hxq h'
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h01
  · exact absurd hij h02
  · exact absurd hij h03
  · exact absurd hij.symm h01
  · rfl
  · exact absurd hij h12
  · exact absurd hij h13
  · exact absurd hij.symm h02
  · exact absurd hij.symm h12
  · rfl
  · exact absurd hij h23
  · exact absurd hij.symm h03
  · exact absurd hij.symm h13
  · exact absurd hij.symm h23
  · rfl

/-- If at least one of `Y, Z` lies in `frobeniusPow F E 1`, while `Y` and `Z` do not both lie in
`frobeniusPow F E 1`, then `stepOneN F Y Z lam ≠ 0` for every `lam : F`. -/
theorem stepOneN_ne_zero_of_R1 {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {Y Z : E} (lam : F)
    (hnotboth : ¬ (Y ∈ IntermediateField.frobeniusPow F E 1 ∧
      Z ∈ IntermediateField.frobeniusPow F E 1))
    (hR1 : Y ∈ IntermediateField.frobeniusPow F E 1 ∨
      Z ∈ IntermediateField.frobeniusPow F E 1) :
    stepOneN F Y Z lam ≠ 0 := by
  intro h0
  rw [stepOneN_apply, mul_assoc] at h0
  obtain ⟨hWq, hW0⟩ := pow_card_eq_self_of_mul_add_one_eq_zero h0
  have hZ0 : Z ≠ 0 := fun hZ ↦ hW0 (by simp [hZ, sq, Fintype.card_pos.ne'])
  have hY0 : Y ≠ 0 := fun hY ↦ hW0 (by simp [hY, Fintype.card_pos.ne'])
  rcases hR1 with hY1 | hZ1
  · have hZnot : Z ∉ IntermediateField.frobeniusPow F E 1 := fun hZ1 ↦ hnotboth ⟨hY1, hZ1⟩
    rw [mem_frobeniusPow_one_iff] at hY1 hZnot
    rw [hY1, mul_pow, hY1] at hWq
    have hZq := mul_right_cancel₀ hY0 hWq
    exact hZnot (pow_card_injective F (pow_card_injective F (by simpa [sq, pow_mul] using hZq)))
  · have hYnot : Y ∉ IntermediateField.frobeniusPow F E 1 := fun hY1 ↦ hnotboth ⟨hY1, hZ1⟩
    rw [mem_frobeniusPow_one_iff] at hZ1 hYnot
    have hZ2 : Z ^ (Fintype.card F ^ 2) = Z := by rw [sq, pow_mul, hZ1, hZ1]
    rw [hZ2, mul_pow, hZ1] at hWq
    exact hYnot (pow_card_injective F (mul_left_cancel₀ hZ0 hWq))

/-- If at least one of `Y, Z` lies in `frobeniusPow F E 1`, while `Y` and `Z` do not both lie in
`frobeniusPow F E 1`, then `stepOneD F Y Z lam ≠ 0` for every `lam : F`. -/
theorem stepOneD_ne_zero_of_R1 {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {Y Z : E} (lam : F)
    (hnotboth : ¬ (Y ∈ IntermediateField.frobeniusPow F E 1 ∧
      Z ∈ IntermediateField.frobeniusPow F E 1))
    (hR1 : Y ∈ IntermediateField.frobeniusPow F E 1 ∨
      Z ∈ IntermediateField.frobeniusPow F E 1) :
    stepOneD F Y Z lam ≠ 0 := by
  intro h0
  rw [stepOneD_apply, mul_assoc] at h0
  obtain ⟨hWq, hW0⟩ := pow_card_eq_self_of_mul_add_one_eq_zero h0
  have hZ0 : Z ≠ 0 := fun hZ ↦ hW0 (by simp [hZ, sq, Fintype.card_pos.ne'])
  have hY0 : Y ≠ 0 := fun hY ↦ hW0 (by simp [hY])
  rcases hR1 with hY1 | hZ1
  · have hZnot : Z ∉ IntermediateField.frobeniusPow F E 1 := fun hZ1 ↦ hnotboth ⟨hY1, hZ1⟩
    rw [mem_frobeniusPow_one_iff] at hY1 hZnot
    rw [mul_pow, hY1] at hWq
    have hZq := mul_right_cancel₀ hY0 hWq
    exact hZnot (pow_card_injective F (pow_card_injective F (by simpa [sq, pow_mul] using hZq)))
  · have hYnot : Y ∉ IntermediateField.frobeniusPow F E 1 := fun hY1 ↦ hnotboth ⟨hY1, hZ1⟩
    rw [mem_frobeniusPow_one_iff] at hZ1 hYnot
    have hZ2 : Z ^ (Fintype.card F ^ 2) = Z := by rw [sq, pow_mul, hZ1, hZ1]
    rw [hZ2, mul_pow, hZ1] at hWq
    exact hYnot (mul_left_cancel₀ hZ0 hWq)

/-- Over a degree-four finite-field extension `E / F`, if `Y ∉ frobeniusPow F E 2` and
`Z = ρ Y^{q + 1}` for a unit `ρ : Fˣ`, then `stepOneN F Y Z lam ≠ 0` for every `lam : F`. -/
theorem stepOneN_ne_zero_of_R2 {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hY2 : Y ∉ IntermediateField.frobeniusPow F E 2)
    (hZ : ∃ ρ : Fˣ, Z = algebraMap F E (ρ : F) * Y ^ (Fintype.card F + 1)) :
    stepOneN F Y Z lam ≠ 0 := by
  rcases hZ with ⟨ρ, rfl⟩
  obtain ⟨_, hYq, _⟩ := not_mem_frobeniusPow_two_orbit hdim hY2
  intro h0
  rw [stepOneN_apply, mul_assoc] at h0
  obtain ⟨hWq, hW0⟩ := pow_card_eq_self_of_mul_add_one_eq_zero h0
  set q := Fintype.card F
  set W := (algebraMap F E (ρ : F) * Y ^ (q + 1)) ^ (q ^ 2) * Y ^ q
  have hWY : W * Y = algebraMap F E (ρ : F) * (Y * Y ^ q * Y ^ (q ^ 2) * Y ^ (q ^ 3)) := by
    have hρ2 : (algebraMap F E (ρ : F)) ^ (q ^ 2) = algebraMap F E (ρ : F) := by
      rw [sq, pow_mul, algebraMap_pow_card, algebraMap_pow_card]
    simp only [W, mul_pow, hρ2, ← pow_mul]
    rw [show (q + 1) * q ^ 2 = q ^ 3 + q ^ 2 by ring, pow_add]
    ring
  have hWYq : (W * Y) ^ q = W * Y := by
    rw [hWY, mul_pow, algebraMap_pow_card]
    congr 1
    calc
      (Y * Y ^ q * Y ^ (q ^ 2) * Y ^ (q ^ 3)) ^ q
          = Y ^ q * Y ^ (q ^ 2) * Y ^ (q ^ 3) * Y ^ (q ^ 4) := by
            simp only [mul_pow, ← pow_mul]; ring_nf
      _ = Y * Y ^ q * Y ^ (q ^ 2) * Y ^ (q ^ 3) := by rw [pow_card_pow_four hdim Y]; ring
  rw [mul_pow, hWq] at hWYq
  exact hYq (mul_left_cancel₀ hW0 hWYq)

/-- Over a degree-four finite-field extension `E / F`, if `Y ∉ frobeniusPow F E 2` and
`Z = ρ Y^{q + 1}` for a unit `ρ : Fˣ`, then `stepOneD F Y Z lam ≠ 0` for every `lam : F`. -/
theorem stepOneD_ne_zero_of_R2 {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hY2 : Y ∉ IntermediateField.frobeniusPow F E 2)
    (hZ : ∃ ρ : Fˣ, Z = algebraMap F E (ρ : F) * Y ^ (Fintype.card F + 1)) :
    stepOneD F Y Z lam ≠ 0 := by
  rcases hZ with ⟨ρ, rfl⟩
  obtain ⟨_, hYq, _⟩ := not_mem_frobeniusPow_two_orbit hdim hY2
  intro h0
  rw [stepOneD_apply, mul_assoc] at h0
  obtain ⟨hWq, hW0⟩ := pow_card_eq_self_of_mul_add_one_eq_zero h0
  set q := Fintype.card F
  set W := (algebraMap F E (ρ : F) * Y ^ (q + 1)) ^ (q ^ 2) * Y
  have hWY : W * Y ^ q = algebraMap F E (ρ : F) * (Y * Y ^ q * Y ^ (q ^ 2) * Y ^ (q ^ 3)) := by
    have hρ2 : (algebraMap F E (ρ : F)) ^ (q ^ 2) = algebraMap F E (ρ : F) := by
      rw [sq, pow_mul, algebraMap_pow_card, algebraMap_pow_card]
    simp only [W, mul_pow, hρ2, ← pow_mul]
    rw [show (q + 1) * q ^ 2 = q ^ 3 + q ^ 2 by ring, pow_add]
    ring
  have hWYq : (W * Y ^ q) ^ q = W * Y ^ q := by
    rw [hWY, mul_pow, algebraMap_pow_card]
    congr 1
    calc
      (Y * Y ^ q * Y ^ (q ^ 2) * Y ^ (q ^ 3)) ^ q
          = Y ^ q * Y ^ (q ^ 2) * Y ^ (q ^ 3) * Y ^ (q ^ 4) := by
            simp only [mul_pow, ← pow_mul]; ring_nf
      _ = Y * Y ^ q * Y ^ (q ^ 2) * Y ^ (q ^ 3) := by rw [pow_card_pow_four hdim Y]; ring
  rw [mul_pow, hWq] at hWYq
  exact hYq (pow_card_injective F (mul_left_cancel₀ hW0 hWYq))

/-- Over a degree-four finite-field extension `E / F`, if `Z ∉ frobeniusPow F E 2` and
`Y = ρ / Z^{q^2 + q}` for a unit `ρ : Fˣ`, then `stepOneN F Y Z lam ≠ 0` for every `lam : F`. -/
theorem stepOneN_ne_zero_of_R3 {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hY : ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    stepOneN F Y Z lam ≠ 0 := by
  rcases hY with ⟨ρ, rfl⟩
  obtain ⟨hZ0, _, hinjZ⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  intro h0
  rw [stepOneN_apply, mul_assoc] at h0
  obtain ⟨hWq, hW0⟩ := pow_card_eq_self_of_mul_add_one_eq_zero h0
  set q := Fintype.card F
  set W := Z ^ (q ^ 2) * (algebraMap F E (ρ : F) / Z ^ (q ^ 2 + q)) ^ q
  have hWZ : W * Z ^ (q ^ 3) = algebraMap F E (ρ : F) := by
    have hZ20 : Z ^ (q ^ 2) ≠ 0 := pow_ne_zero _ hZ0
    have hZ30 : Z ^ (q ^ 3) ≠ 0 := pow_ne_zero _ hZ0
    have hρq : (algebraMap F E (ρ : F)) ^ q = algebraMap F E (ρ : F) := algebraMap_pow_card _
    simp only [W, div_pow, hρq, pow_add, mul_pow, ← pow_mul]
    rw [show q ^ 2 * q = q ^ 3 by ring, show q * q = q ^ 2 by ring]
    field_simp
  have hWZq : (W * Z ^ (q ^ 3)) ^ q = W * Z ^ (q ^ 3) := by rw [hWZ, algebraMap_pow_card]
  rw [mul_pow, hWq, ← pow_mul, show q ^ 3 * q = q ^ 4 by ring, pow_card_pow_four hdim Z] at hWZq
  have hZ03 : Z = Z ^ (q ^ 3) := mul_left_cancel₀ hW0 hWZq
  exact absurd (hinjZ (show (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 0 =
    (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 3 from hZ03)) (by decide)

/-- Over a degree-four finite-field extension `E / F`, if `Z ∉ frobeniusPow F E 2` and
`Y = ρ / Z^{q^2 + q}` for a unit `ρ : Fˣ`, then `stepOneD F Y Z lam ≠ 0` for every `lam : F`. -/
theorem stepOneD_ne_zero_of_R3 {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hY : ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    stepOneD F Y Z lam ≠ 0 := by
  rcases hY with ⟨ρ, rfl⟩
  obtain ⟨hZ0, _, hinjZ⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  intro h0
  rw [stepOneD_apply, mul_assoc] at h0
  obtain ⟨hWq, hW0⟩ := pow_card_eq_self_of_mul_add_one_eq_zero h0
  set q := Fintype.card F
  set W := Z ^ (q ^ 2) * (algebraMap F E (ρ : F) / Z ^ (q ^ 2 + q))
  have hWZ : W * Z ^ q = algebraMap F E (ρ : F) := by
    have hZ20 : Z ^ (q ^ 2) ≠ 0 := pow_ne_zero _ hZ0
    have hZq0 : Z ^ q ≠ 0 := pow_ne_zero _ hZ0
    simp only [W, pow_add]
    field_simp
  have hWZq : (W * Z ^ q) ^ q = W * Z ^ q := by rw [hWZ, algebraMap_pow_card]
  rw [mul_pow, hWq, ← pow_mul, ← sq] at hWZq
  have hZ12 : Z ^ (q ^ 2) = Z ^ q := mul_left_cancel₀ hW0 hWZq
  exact absurd (hinjZ (show (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 2 =
    (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 1 from hZ12)) (by decide)

/-- Combined non-vanishing of `stepOneN F Y Z lam` across all three branches over a degree-four
finite-field extension `E / F`, assuming `Y` and `Z` do not both lie in `frobeniusPow F E 1`. -/
theorem stepOneN_ne_zero {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hnotboth : ¬ (Y ∈ IntermediateField.frobeniusPow F E 1 ∧
      Z ∈ IntermediateField.frobeniusPow F E 1))
    (hbranch :
      (Y ∈ IntermediateField.frobeniusPow F E 1 ∨
        Z ∈ IntermediateField.frobeniusPow F E 1) ∨
      (Y ∉ IntermediateField.frobeniusPow F E 2 ∧
        ∃ ρ : Fˣ, Z = algebraMap F E (ρ : F) * Y ^ (Fintype.card F + 1)) ∨
      (Z ∉ IntermediateField.frobeniusPow F E 2 ∧
        ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F))) :
    stepOneN F Y Z lam ≠ 0 := by
  rcases hbranch with h1 | ⟨hY2, hZ⟩ | ⟨hZ2, hY⟩
  · exact stepOneN_ne_zero_of_R1 lam hnotboth h1
  · exact stepOneN_ne_zero_of_R2 hdim lam hY2 hZ
  · exact stepOneN_ne_zero_of_R3 hdim lam hZ2 hY

/-- Combined non-vanishing of `stepOneD F Y Z lam` across all three branches over a degree-four
finite-field extension `E / F`, assuming `Y` and `Z` do not both lie in `frobeniusPow F E 1`. -/
theorem stepOneD_ne_zero {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hnotboth : ¬ (Y ∈ IntermediateField.frobeniusPow F E 1 ∧
      Z ∈ IntermediateField.frobeniusPow F E 1))
    (hbranch :
      (Y ∈ IntermediateField.frobeniusPow F E 1 ∨
        Z ∈ IntermediateField.frobeniusPow F E 1) ∨
      (Y ∉ IntermediateField.frobeniusPow F E 2 ∧
        ∃ ρ : Fˣ, Z = algebraMap F E (ρ : F) * Y ^ (Fintype.card F + 1)) ∨
      (Z ∉ IntermediateField.frobeniusPow F E 2 ∧
        ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F))) :
    stepOneD F Y Z lam ≠ 0 := by
  rcases hbranch with h1 | ⟨hY2, hZ⟩ | ⟨hZ2, hY⟩
  · exact stepOneD_ne_zero_of_R1 lam hnotboth h1
  · exact stepOneD_ne_zero_of_R2 hdim lam hY2 hZ
  · exact stepOneD_ne_zero_of_R3 hdim lam hZ2 hY

end StepOneND

/-! ### 2. The $10 \times 10$ Frobenius-Orbit Matrix $M$ and $\mathbb{F}_q$-Rational Kernel -/

section FrobSystemMatrix

/-- The $10 \times 10$ Frobenius-orbit matrix $M$ associated to `(Y, Z)` and eight parameters
`lam : Fin 8 → F`. Columns `0..7` evaluate the rational functions of `D(lam j)` and `N(lam j)`,
column `8` lists `(0, 1, YZ, Y^q Z^q, Y^{q^2} Z^{q^2}, Y^{q^3} Z^{q^3}, Y^q Z, Y^{q^2} Z^q,
Y^{q^3} Z^{q^2}, Y Z^{q^3})`, and column `9` lists `(1, 0, 1, 1, 1, 1, 1, 1, 1, 1)`. -/
def frobSystemMatrix (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (Y Z : E) (lam : Fin 8 → F) : Matrix (Fin 10) (Fin 10) E :=
  Matrix.of fun i j ↦
    let q := Fintype.card F
    if hj : j.val < 8 then
      let D := stepOneD F Y Z (lam ⟨j.val, hj⟩)
      let N := stepOneN F Y Z (lam ⟨j.val, hj⟩)
      ![1, algebraMap F E (lam ⟨j.val, hj⟩),
        D ^ (q ^ 2 + q + 1) / N ^ (q + 1), D ^ (q ^ 3 + q ^ 2 + q) / N ^ (q ^ 2 + q),
        D ^ (q ^ 3 + q ^ 2 + 1) / N ^ (q ^ 3 + q ^ 2), D ^ (q ^ 3 + q + 1) / N ^ (q ^ 3 + 1),
        D ^ (q ^ 2 + q) / N ^ q, D ^ (q ^ 3 + q ^ 2) / N ^ (q ^ 2),
        D ^ (q ^ 3 + 1) / N ^ (q ^ 3), D ^ (q + 1) / N] i
    else if j = 8 then
      ![0, 1, Y * Z, Y ^ q * Z ^ q, Y ^ (q ^ 2) * Z ^ (q ^ 2), Y ^ (q ^ 3) * Z ^ (q ^ 3),
        Y ^ q * Z, Y ^ (q ^ 2) * Z ^ q, Y ^ (q ^ 3) * Z ^ (q ^ 2), Y * Z ^ (q ^ 3)] i
    else
      ![1, 0, 1, 1, 1, 1, 1, 1, 1, 1] i

theorem frobSystemMatrix_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (Y Z : E) (lam : Fin 8 → F) :
    frobSystemMatrix F Y Z lam =
      Matrix.of fun i j ↦
        let q := Fintype.card F
        if hj : j.val < 8 then
          let D := stepOneD F Y Z (lam ⟨j.val, hj⟩)
          let N := stepOneN F Y Z (lam ⟨j.val, hj⟩)
          ![1, algebraMap F E (lam ⟨j.val, hj⟩),
            D ^ (q ^ 2 + q + 1) / N ^ (q + 1), D ^ (q ^ 3 + q ^ 2 + q) / N ^ (q ^ 2 + q),
            D ^ (q ^ 3 + q ^ 2 + 1) / N ^ (q ^ 3 + q ^ 2), D ^ (q ^ 3 + q + 1) / N ^ (q ^ 3 + 1),
            D ^ (q ^ 2 + q) / N ^ q, D ^ (q ^ 3 + q ^ 2) / N ^ (q ^ 2),
            D ^ (q ^ 3 + 1) / N ^ (q ^ 3), D ^ (q + 1) / N] i
        else if j = 8 then
          ![0, 1, Y * Z, Y ^ q * Z ^ q, Y ^ (q ^ 2) * Z ^ (q ^ 2), Y ^ (q ^ 3) * Z ^ (q ^ 3),
            Y ^ q * Z, Y ^ (q ^ 2) * Z ^ q, Y ^ (q ^ 3) * Z ^ (q ^ 2), Y * Z ^ (q ^ 3)] i
        else
          ![1, 0, 1, 1, 1, 1, 1, 1, 1, 1] i := by
  rfl

@[simp, grind =]
theorem frobSystemMatrix_col_eight (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (Y Z : E) (lam : Fin 8 → F) (i : Fin 10) :
    frobSystemMatrix F Y Z lam i 8 =
      let q := Fintype.card F
      ![0, 1, Y * Z, Y ^ q * Z ^ q, Y ^ (q ^ 2) * Z ^ (q ^ 2), Y ^ (q ^ 3) * Z ^ (q ^ 3),
        Y ^ q * Z, Y ^ (q ^ 2) * Z ^ q, Y ^ (q ^ 3) * Z ^ (q ^ 2), Y * Z ^ (q ^ 3)] i := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem frobSystemMatrix_col_nine (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (Y Z : E) (lam : Fin 8 → F) (i : Fin 10) :
    frobSystemMatrix F Y Z lam i 9 = ![1, 0, 1, 1, 1, 1, 1, 1, 1, 1] i := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem frobSystemMatrix_castLE (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (Y Z : E) (lam : Fin 8 → F) (i : Fin 10) (j : Fin 8) :
    frobSystemMatrix F Y Z lam i (Fin.castLE (by decide) j) =
      let q := Fintype.card F
      let D := stepOneD F Y Z (lam j)
      let N := stepOneN F Y Z (lam j)
      ![1, algebraMap F E (lam j),
        D ^ (q ^ 2 + q + 1) / N ^ (q + 1), D ^ (q ^ 3 + q ^ 2 + q) / N ^ (q ^ 2 + q),
        D ^ (q ^ 3 + q ^ 2 + 1) / N ^ (q ^ 3 + q ^ 2), D ^ (q ^ 3 + q + 1) / N ^ (q ^ 3 + 1),
        D ^ (q ^ 2 + q) / N ^ q, D ^ (q ^ 3 + q ^ 2) / N ^ (q ^ 2),
        D ^ (q ^ 3 + 1) / N ^ (q ^ 3), D ^ (q + 1) / N] i := by
  rw [frobSystemMatrix]
  simp only [Matrix.of_apply, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]

private lemma sum_fin_ten_split {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ j : Fin 10, f j =
      (∑ j : Fin 8, f (Fin.castLE (by decide) j)) + f 8 + f 9 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

/-- Expansion of row `0` of `frobSystemMatrix F Y Z lam *ᵥ v`. -/
theorem frobSystemMatrix_mulVec_zero (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (Y Z : E) (lam : Fin 8 → F) (v : Fin 10 → E) :
    (frobSystemMatrix F Y Z lam *ᵥ v) 0 =
      (∑ j : Fin 8, v (Fin.castLE (by decide) j)) + v 9 := by
  simp [Matrix.mulVec, dotProduct, sum_fin_ten_split]

/-- Expansion of row `1` of `frobSystemMatrix F Y Z lam *ᵥ v`. -/
theorem frobSystemMatrix_mulVec_one (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (Y Z : E) (lam : Fin 8 → F) (v : Fin 10 → E) :
    (frobSystemMatrix F Y Z lam *ᵥ v) 1 =
      (∑ j : Fin 8, algebraMap F E (lam j) * v (Fin.castLE (by decide) j)) + v 8 := by
  simp [Matrix.mulVec, dotProduct, sum_fin_ten_split]

/-- Expansion of row `2` of `frobSystemMatrix F Y Z lam *ᵥ v`. -/
theorem frobSystemMatrix_mulVec_two (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (Y Z : E) (lam : Fin 8 → F) (v : Fin 10 → E) :
    (frobSystemMatrix F Y Z lam *ᵥ v) 2 =
      (∑ j : Fin 8,
        (stepOneD F Y Z (lam j) ^ (Fintype.card F ^ 2 + Fintype.card F + 1) /
          stepOneN F Y Z (lam j) ^ (Fintype.card F + 1)) *
          v (Fin.castLE (by decide) j)) +
        Y * Z * v 8 + v 9 := by
  simp [Matrix.mulVec, dotProduct, sum_fin_ten_split, mul_assoc]

/-- Expansion of row `6` of `frobSystemMatrix F Y Z lam *ᵥ v`. -/
theorem frobSystemMatrix_mulVec_six (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (Y Z : E) (lam : Fin 8 → F) (v : Fin 10 → E) :
    (frobSystemMatrix F Y Z lam *ᵥ v) 6 =
      (∑ j : Fin 8,
        (stepOneD F Y Z (lam j) ^ (Fintype.card F ^ 2 + Fintype.card F) /
          stepOneN F Y Z (lam j) ^ Fintype.card F) *
          v (Fin.castLE (by decide) j)) +
        Y ^ Fintype.card F * Z * v 8 + v 9 := by
  simp [Matrix.mulVec, dotProduct, sum_fin_ten_split, mul_assoc]

/-- The permutation of `Fin 10` describing the action of the $q$-Frobenius endomorphism on the
rows of `frobSystemMatrix`: fixing rows `0` and `1` and cycling `(2 3 4 5)` and `(6 7 8 9)`. -/
def frobRowPerm : Equiv.Perm (Fin 10) where
  toFun := ![0, 1, 3, 4, 5, 2, 7, 8, 9, 6]
  invFun := ![0, 1, 5, 2, 3, 4, 9, 6, 7, 8]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =]
theorem frobRowPerm_apply (i : Fin 10) :
    frobRowPerm i = (![0, 1, 3, 4, 5, 2, 7, 8, 9, 6] : Fin 10 → Fin 10) i := by
  rfl

/-- Over a degree-four finite-field extension `E / F`, raising any entry of `frobSystemMatrix`
to the `Fintype.card F`-th power permutes its row index by `frobRowPerm`. -/
theorem frobSystemMatrix_pow_card {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) (Y Z : E) (lam : Fin 8 → F)
    (i j : Fin 10) :
    (frobSystemMatrix F Y Z lam i j) ^ Fintype.card F =
      frobSystemMatrix F Y Z lam (frobRowPerm i) j := by
  by_cases hj : j.val < 8
  · let j' : Fin 8 := ⟨j.val, hj⟩
    have hj_eq : j = Fin.castLE (by decide) j' := Fin.ext rfl
    rw [hj_eq, frobSystemMatrix_castLE, frobSystemMatrix_castLE]
    dsimp only [frobRowPerm, Equiv.coe_fn_mk]
    set q := Fintype.card F
    set D := stepOneD F Y Z (lam j')
    set N := stepOneN F Y Z (lam j')
    have hD4 : D ^ (q ^ 4) = D := pow_card_pow_four hdim D
    have hN4 : N ^ (q ^ 4) = N := pow_card_pow_four hdim N
    fin_cases i <;> dsimp
    · exact one_pow q
    · exact algebraMap_pow_card (lam j')
    · rw [div_pow, ← pow_mul, ← pow_mul]; congr 1 <;> ring_nf
    · rw [div_pow, ← pow_mul, ← pow_mul,
        show (q ^ 3 + q ^ 2 + q) * q = q ^ 4 + (q ^ 3 + q ^ 2) by ring,
        show (q ^ 2 + q) * q = q ^ 3 + q ^ 2 by ring, pow_add, hD4, pow_add, mul_comm D]
      simp [pow_add]
    · rw [div_pow, ← pow_mul, ← pow_mul,
        show (q ^ 3 + q ^ 2 + 1) * q = q ^ 4 + (q ^ 3 + q) by ring,
        show (q ^ 3 + q ^ 2) * q = q ^ 4 + q ^ 3 by ring]
      simp only [pow_add, hD4, hN4]; ring_nf
    · rw [div_pow, ← pow_mul, ← pow_mul,
        show (q ^ 3 + q + 1) * q = q ^ 4 + (q ^ 2 + q) by ring,
        show (q ^ 3 + 1) * q = q ^ 4 + q by ring]
      simp only [pow_add, hD4, hN4]; ring_nf
    · rw [div_pow, ← pow_mul, ← pow_mul]; congr 1 <;> ring_nf
    · rw [div_pow, ← pow_mul, ← pow_mul,
        show (q ^ 3 + q ^ 2) * q = q ^ 4 + q ^ 3 by ring,
        show q ^ 2 * q = q ^ 3 by ring, pow_add, hD4]
      ring_nf
    · rw [div_pow, ← pow_mul, ← pow_mul,
        show (q ^ 3 + 1) * q = q ^ 4 + q by ring,
        show q ^ 3 * q = q ^ 4 by ring]
      simp only [pow_add, hD4, hN4]; ring_nf
    · rw [div_pow, ← pow_mul]; congr 1; ring_nf
  · have hj89 : j = 8 ∨ j = 9 := by omega
    rcases hj89 with rfl | rfl
    · rw [frobSystemMatrix_col_eight, frobSystemMatrix_col_eight]
      dsimp only [frobRowPerm, Equiv.coe_fn_mk]
      set q := Fintype.card F
      have hq0 : q ≠ 0 := Fintype.card_pos.ne'
      have hY4 : Y ^ (q ^ 4) = Y := pow_card_pow_four hdim Y
      have hZ4 : Z ^ (q ^ 4) = Z := pow_card_pow_four hdim Z
      fin_cases i <;> dsimp
      · exact zero_pow hq0
      · exact one_pow q
      · exact mul_pow Y Z q
      · rw [mul_pow, ← pow_mul, ← pow_mul, ← sq]
      · rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
      · rw [mul_pow, ← pow_mul, ← pow_mul, show q ^ 3 * q = q ^ 4 by ring, hY4, hZ4]
      · rw [mul_pow, ← pow_mul, ← sq]
      · rw [mul_pow, ← pow_mul, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring, ← sq]
      · rw [mul_pow, ← pow_mul, ← pow_mul, show q ^ 3 * q = q ^ 4 by ring,
          show q ^ 2 * q = q ^ 3 by ring, hY4]
      · rw [mul_pow, ← pow_mul, show q ^ 3 * q = q ^ 4 by ring, hZ4]
    · fin_cases i <;> simp [frobRowPerm, zero_pow Fintype.card_pos.ne']

private lemma frobSystemMatrix_mulVec_frob_eq_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} {lam : Fin 8 → F}
    {w : Fin 10 → E} (hw : frobSystemMatrix F Y Z lam *ᵥ w = 0) :
    frobSystemMatrix F Y Z lam *ᵥ (fun j ↦ (w j) ^ Fintype.card F) = 0 := by
  ext i
  let i' := frobRowPerm.symm i
  have hi : frobRowPerm i' = i := frobRowPerm.apply_symm_apply i
  calc
    (frobSystemMatrix F Y Z lam *ᵥ (fun j ↦ (w j) ^ Fintype.card F)) i
        = ∑ j : Fin 10, (frobSystemMatrix F Y Z lam i' j * w j) ^ Fintype.card F := by
          simp only [Matrix.mulVec, dotProduct, ← hi, ← frobSystemMatrix_pow_card hdim, mul_pow]
    _ = ((frobSystemMatrix F Y Z lam *ᵥ w) i') ^ Fintype.card F := by
          rw [← sum_pow_card F]; rfl
    _ = 0 := by simp [hw, zero_pow Fintype.card_pos.ne']

private lemma exists_trace_sum_ne_zero {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) :
    ∃ c : E,
      c + c ^ Fintype.card F + c ^ (Fintype.card F ^ 2) + c ^ (Fintype.card F ^ 3) ≠ 0 := by
  classical
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq2 : 4 ≤ q ^ 2 := by nlinarith
  have hq3 : 8 ≤ q ^ 3 := by nlinarith
  have hcardE : Fintype.card E = q ^ 4 := by
    simpa [Nat.card_eq_fintype_card, hdim] using Module.natCard_eq_pow_finrank (K := F) (V := E)
  by_contra hall
  push Not at hall
  let P : Polynomial E :=
    Polynomial.X + Polynomial.X ^ q + Polynomial.X ^ (q ^ 2) + Polynomial.X ^ (q ^ 3)
  have hP0 : P ≠ 0 := by
    intro h0
    have hc1 : P.coeff 1 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hq1 : 1 ≠ q := by omega
    have hq21 : 1 ≠ q ^ 2 := by omega
    have hq31 : 1 ≠ q ^ 3 := by omega
    simp [P, Polynomial.coeff_X, Polynomial.coeff_X_pow, hq1, hq21, hq31] at hc1
  have hdeg : P.natDegree ≤ q ^ 3 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp; omega
        · simp; nlinarith
      · simp; nlinarith
    · simp
  have hsub : (Finset.univ : Finset E) ⊆ P.roots.toFinset := by
    intro c _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simpa [P] using hall c
  have hle1 : Fintype.card E ≤ P.roots.toFinset.card := by simpa using Finset.card_le_card hsub
  have hle2 : P.roots.toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  have hlt : q ^ 3 < q ^ 4 := by nlinarith
  omega

/-- Over a degree-four finite-field extension `E / F`, whenever the $10 \times 10$ matrix
`frobSystemMatrix F Y Z lam` has rank strictly smaller than `10`, its right kernel admits a
nonzero vector with entries in the base field `F`. -/
theorem exists_rat_ker_of_frobSystemMatrix_rank_lt {F : Type*} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] (hdim : Module.finrank F E = 4)
    {Y Z : E} {lam : Fin 8 → F} (hrank : (frobSystemMatrix F Y Z lam).rank < 10) :
    ∃ μ : Fin 10 → F,
      μ ≠ 0 ∧ frobSystemMatrix F Y Z lam *ᵥ (fun j ↦ algebraMap F E (μ j)) = 0 := by
  set M := frobSystemMatrix F Y Z lam
  have hexE : ∃ v : Fin 10 → E, v ≠ 0 ∧ M *ᵥ v = 0 := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective M.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      exact absurd hv (hno v hv0)
    have hr10 : M.rank = 10 := by
      simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp
        (LinearMap.injective_iff_surjective.mp hinj)
    omega
  rcases hexE with ⟨v, hv0, hvM⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
  obtain ⟨c, hc⟩ := exists_trace_sum_ne_zero hdim
  set q := Fintype.card F
  let w0 : Fin 10 → E := (c * (v j₀)⁻¹) • v
  have hw0 : M *ᵥ w0 = 0 := by simp [w0, Matrix.mulVec_smul, hvM]
  let w1 : Fin 10 → E := fun j ↦ (w0 j) ^ q
  let w2 : Fin 10 → E := fun j ↦ (w1 j) ^ q
  let w3 : Fin 10 → E := fun j ↦ (w2 j) ^ q
  have hw1 : M *ᵥ w1 = 0 := frobSystemMatrix_mulVec_frob_eq_zero hdim hw0
  have hw2 : M *ᵥ w2 = 0 := frobSystemMatrix_mulVec_frob_eq_zero hdim hw1
  have hw3 : M *ᵥ w3 = 0 := frobSystemMatrix_mulVec_frob_eq_zero hdim hw2
  let u : Fin 10 → E := w0 + w1 + w2 + w3
  have huM : M *ᵥ u = 0 := by simp [u, Matrix.mulVec_add, hw0, hw1, hw2, hw3]
  have hu_j0 : u j₀ ≠ 0 := by
    have hw0_j0 : w0 j₀ = c := by simp [w0, mul_assoc, inv_mul_cancel₀ hj₀]
    have hw1_j0 : w1 j₀ = c ^ q := by simp [w1, hw0_j0]
    have hw2_j0 : w2 j₀ = c ^ (q ^ 2) := by simp [w2, hw1_j0, ← pow_mul, ← sq]
    have hw3_j0 : w3 j₀ = c ^ (q ^ 3) := by
      simp [w3, hw2_j0, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
    simpa [u, Pi.add_apply, hw0_j0, hw1_j0, hw2_j0, hw3_j0] using hc
  have hu_mem : ∀ j : Fin 10, u j ∈ Set.range (algebraMap F E) := by
    intro j
    rw [← IntermediateField.mem_bot (F := F) (E := E), ← IntermediateField.frobeniusPow_one F E,
      mem_frobeniusPow_one_iff]
    have h4 : (w3 j) ^ q = w0 j := by
      calc
        (w3 j) ^ q = (w0 j) ^ (q ^ 4) := by
          simp only [w3, w2, w1, ← pow_mul]; congr 1; ring
        _ = w0 j := pow_card_pow_four hdim (w0 j)
    calc
      (u j) ^ q = (w0 j + w1 j + w2 j + w3 j) ^ q := rfl
      _ = w1 j + w2 j + w3 j + w0 j := by
            rw [add_pow_card F, add_pow_card F, add_pow_card F, h4]
      _ = u j := by simp [u]; ring
  choose μ hμ using hu_mem
  refine ⟨μ, fun hμ0 ↦ hu_j0 (by rw [← hμ j₀, hμ0]; simp), ?_⟩
  simpa [funext hμ] using huM

/-- Invertibility of $4 \times 4$ Cauchy matrices: if `x, p : Fin 4 → E` are injective with
`x k + p r ≠ 0` for all `k, r`, then `∑ r, u r / (x k + p r) = 0` for all `k` forces `u = 0`. -/
theorem cauchy_four_eq_zero {E : Type*} [Field E] {x p u : Fin 4 → E}
    (hx : Function.Injective x) (hp : Function.Injective p)
    (hxp : ∀ k r : Fin 4, x k + p r ≠ 0)
    (hsum : ∀ k : Fin 4, ∑ r : Fin 4, u r / (x k + p r) = 0) :
    ∀ r : Fin 4, u r = 0 := by
  classical
  let P : Polynomial E :=
    ∑ r : Fin 4, Polynomial.C (u r) *
      ∏ s ∈ Finset.univ.erase r, (Polynomial.X + Polynomial.C (p s))
  have heval_eq : ∀ z : E, P.eval z =
      ∑ r : Fin 4, u r * ∏ s ∈ Finset.univ.erase r, (z + p s) := by
    intro z
    change Polynomial.evalRingHom z P = _
    simp only [P, map_sum, map_mul, map_prod, map_add, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  have heval_x : ∀ k : Fin 4, P.eval (x k) = 0 := by
    intro k
    have hmul : (∑ r : Fin 4, u r / (x k + p r)) * ∏ s : Fin 4, (x k + p s) = 0 := by
      rw [hsum k, zero_mul]
    rw [Finset.sum_mul] at hmul
    have hterm : ∀ r : Fin 4,
        (u r / (x k + p r)) * ∏ s : Fin 4, (x k + p s) =
          u r * ∏ s ∈ Finset.univ.erase r, (x k + p s) := by
      intro r
      rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ x k + p s) (Finset.mem_univ r)]
      have hne : x k + p r ≠ 0 := hxp k r
      field_simp
    rw [heval_eq]
    simpa [hterm] using hmul
  have hP0 : P = 0 := by
    by_contra hPne
    have hdeg : P.natDegree ≤ 3 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_prod_le _ _).trans ?_)
      simp
    have hsub : Finset.image x Finset.univ ⊆ P.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      exact heval_x k
    have hle1 : 4 ≤ P.roots.toFinset.card := by
      simpa [Finset.card_image_of_injective _ hx] using Finset.card_le_card hsub
    have hle2 : P.roots.toFinset.card ≤ P.natDegree :=
      (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
    omega
  intro r₀
  have heval_p : P.eval (-p r₀) = 0 := by rw [hP0, Polynomial.eval_zero]
  rw [heval_eq, Finset.sum_eq_single r₀] at heval_p
  · have hprod_ne : ∏ s ∈ Finset.univ.erase r₀, (-p r₀ + p s) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro s hs h0
      exact (Finset.mem_erase.mp hs).1 (hp (by linear_combination h0))
    exact (mul_eq_zero.mp heval_p).resolve_right hprod_ne
  · intro r _ hrr₀
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrr₀.symm, Finset.mem_univ r₀⟩) (by ring),
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ r₀) h

end FrobSystemMatrix

end Papers.arxiv_2201_08242
