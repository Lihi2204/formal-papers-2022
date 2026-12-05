module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanathat Dechakulkamjorn, Nithi
   Rungtanapirom, "An algebraic approach to count the number of representations of an integer by
   the quadratic form $x^2+ay^2$ for certain values of $a$", arXiv:2208.02454 (v1,
   arXiv:2208.02454v1), https://arxiv.org/abs/2208.02454. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2208_02454.CubicCriterion
public import Papers.arxiv_2208_02454.Defs
public import Papers.arxiv_2208_02454.ModThreeBox
public import Papers.arxiv_2208_02454.NormCount

/-!
# Representation Counts via Eisenstein Integers for $a = 3$ and $a = 27$

Formalizes Section 4 under standard Lean axioms, proving representation formulas for
$x^2 + 3 y^2 = n$ (Theorem 4.1) and $x^2 + 27 y^2 = n$ (Theorem 4.3) inside
$\mathbb{Z}[\omega] = \mathcal{O}_{\mathbb{Q}(\sqrt{-3})}$ on `QuadraticAlgebra ℚ (-3) 0`.

## Main declarations

* `ncard_quadFormSolutions_three_of_even`, `three_mul_ncard_quadFormSolutions_three_of_odd`,
  `ncard_quadFormSolutions_three_of_odd`, `psi27To3`, `injective_psi27To3`,
  `mem_range_psi27To3_iff`, `nine_dvd_of_three_dvd_of_nonempty_quadFormSolutions_twentySeven`,
  `ncard_quadFormSolutions_twentySeven_of_nine_dvd`, `nonCubicResidueSplitPart`,
  `ncard_quadFormSolutions_twentySeven_of_not_three_dvd_of_even`,
  `ncard_quadFormSolutions_twentySeven_of_coprime_six` (all under `Papers.«arxiv-2208.02454»`).

## Source correspondence (`main.tex`, `arXiv:2208.02454v1`)

* `\label{thm:Xan-3}` (L842–860) and `\label{eqn:psi-27-3}`, `\label{thm:Xan-27}` (L877–933).
-/

public section
open scoped NumberField
namespace Papers.arxiv_2208_02454
open QuadraticAlgebra

private abbrev EisensteinField : Type := QuadraticAlgebra ℚ (-3) 0
private abbrev EisensteinRing : Type := 𝓞 EisensteinField

/-! ### Part 1: Eisenstein model compatibility and $a = 3$ representation counts -/

section EisensteinAndThree

private lemma imagHalfGen_three_eq_eisensteinOmega :
    imagHalfGen 3 (by decide) = eisensteinOmega := NumberField.RingOfIntegers.ext <| by
  change (imagHalfGen 3 (by decide) : EisensteinField) = (eisensteinOmega : EisensteinField)
  rw [coe_imagHalfGen, coe_eisensteinOmega, eisensteinOmegaField_def]
private lemma eisensteinOmega_sq_eq : eisensteinOmega ^ 2 = -1 - eisensteinOmega := by
  linear_combination one_add_eisensteinOmega_add_sq
private lemma imagConj_eisensteinOmega : imagConj 3 eisensteinOmega = eisensteinOmega ^ 2 := by
  rw [← imagHalfGen_three_eq_eisensteinOmega, imagConj_imagHalfGen,
    imagHalfGen_three_eq_eisensteinOmega, eisensteinOmega_sq_eq]
private lemma eisenstein_add_mul_eq_iff {a₁ b₁ a₂ b₂ : ℤ} :
    (a₁ : EisensteinRing) + b₁ * eisensteinOmega = (a₂ : _) + b₂ * eisensteinOmega ↔
      a₁ = a₂ ∧ b₁ = b₂ := by simpa [imagHalfGen_three_eq_eisensteinOmega] using
  intCast_add_intCast_mul_imagHalfGen_eq_iff (a := 3) (by decide) (b₁ := a₁) (c₁ := b₁)
private lemma three_mem_heegnerNumbers : 3 ∈ TauCeti.heegnerNumbers :=
  TauCeti.mem_heegnerNumbers.mpr (Or.inr (Or.inr (Or.inl rfl)))
private lemma norm_eisensteinOmega : Algebra.norm ℤ eisensteinOmega = 1 := by
  simpa using norm_intCast_add_intCast_mul_eisensteinOmega 0 1
private lemma norm_add_mul_eisensteinOmega (a b : ℤ) :
    Algebra.norm ℤ ((a : EisensteinRing) + b * eisensteinOmega) = a ^ 2 - a * b + b ^ 2 :=
  norm_intCast_add_intCast_mul_eisensteinOmega a b
private lemma two_dvd_add_mul_eisensteinOmega_iff {a b : ℤ} :
    (2 : EisensteinRing) ∣ (a : EisensteinRing) + b * eisensteinOmega ↔ 2 ∣ a ∧ 2 ∣ b := by
  simpa using intCast_dvd_intCast_add_intCast_mul_eisensteinOmega_iff (m := 2) (a := a) (b := b)
private lemma two_dvd_add_mul_eisensteinOmega_sub_one_iff {a b : ℤ} :
    (2 : EisensteinRing) ∣ (a : EisensteinRing) + b * eisensteinOmega - 1 ↔
      2 ∣ a - 1 ∧ 2 ∣ b := by
  rw [show (a : EisensteinRing) + b * eisensteinOmega - 1 = ((a - 1 : ℤ) : EisensteinRing) +
    b * eisensteinOmega by push_cast; ring, two_dvd_add_mul_eisensteinOmega_iff]
private lemma eisensteinOmega_pow_mod_three (m : ℕ) :
    eisensteinOmega ^ m = eisensteinOmega ^ (m % 3) := by conv_lhs =>
  rw [← Nat.div_add_mod m 3, pow_add, pow_mul, eisensteinOmega_pow_three, one_pow, one_mul]
private lemma eisenstein_mul_omega_pow_coeffs (a b : ℤ) :
    ((a : EisensteinRing) + b * eisensteinOmega) * eisensteinOmega =
      ((-b : ℤ) : EisensteinRing) + (a - b : ℤ) * eisensteinOmega ∧
    ((a : EisensteinRing) + b * eisensteinOmega) * eisensteinOmega ^ 2 =
      ((b - a : ℤ) : EisensteinRing) + (-a : ℤ) * eisensteinOmega :=
  ⟨by push_cast; linear_combination b * one_add_eisensteinOmega_add_sq,
   by rw [eisensteinOmega_sq_eq]; push_cast
      linear_combination -b * one_add_eisensteinOmega_add_sq⟩
private lemma two_dvd_omega_pow_sub_one_iff (m : ℕ) :
    (2 : EisensteinRing) ∣ eisensteinOmega ^ m - 1 ↔ 3 ∣ m := by
  rw [eisensteinOmega_pow_mod_three m]; have := Nat.mod_lt m (by decide : 0 < 3)
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;> rw [h]
  · simp [Nat.dvd_of_mod_eq_zero h]
  · rw [pow_one, show eisensteinOmega - 1 = ((-1 : ℤ) : EisensteinRing) +
      (1 : ℤ) * eisensteinOmega by push_cast; ring, two_dvd_add_mul_eisensteinOmega_iff]; omega
  · rw [eisensteinOmega_sq_eq, show -1 - eisensteinOmega - 1 = ((-2 : ℤ) : EisensteinRing) +
      (-1 : ℤ) * eisensteinOmega by push_cast; ring, two_dvd_add_mul_eisensteinOmega_iff]; omega
private lemma eisenstein_mul_omega_pow_sub_one_mod_two {n : ℕ} (hodd : Odd n)
    {z : EisensteinRing} (hz : Algebra.norm ℤ z = (n : ℤ)) :
    ∃ k : Fin 3, (2 : EisensteinRing) ∣ z * eisensteinOmega ^ (k : ℕ) - 1 := by
  obtain ⟨a, b, rfl⟩ := exists_intCast_add_intCast_mul_eisensteinOmega z
  rw [norm_add_mul_eisensteinOmega] at hz; obtain ⟨t, ht⟩ := hodd
  have hnot : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
    have hZ : (n : ℤ) = 2 * t + 1 := by exact_mod_cast ht
    rw [← hz, hu, hv] at hZ; ring_nf at hZ; omega
  have hco := eisenstein_mul_omega_pow_coeffs a b; by_cases hb : (2 : ℤ) ∣ b
  · exact ⟨0, by simpa [two_dvd_add_mul_eisensteinOmega_sub_one_iff] using ⟨by omega, hb⟩⟩
  · by_cases ha : (2 : ℤ) ∣ a
    · exact ⟨2, hco.2 ▸ two_dvd_add_mul_eisensteinOmega_sub_one_iff.mpr ⟨by omega, by omega⟩⟩
    · exact ⟨1, by rw [Fin.val_one, pow_one, hco.1,
        two_dvd_add_mul_eisensteinOmega_sub_one_iff]; exact ⟨by omega, by omega⟩⟩
private lemma three_mul_card_eq_ncard_normSolutions_of_orbit (n : ℕ) (S : Finset (ℤ × ℤ))
    (ι : ℤ × ℤ → EisensteinRing) (hnorm : ∀ p ∈ S, Algebra.norm ℤ (ι p) = (n : ℤ))
    (hinj : Set.InjOn ι (S : Set (ℤ × ℤ)))
    (hcan : ∀ z : EisensteinRing, Algebra.norm ℤ z = (n : ℤ) →
      ∃ p ∈ S, ∃ k : Fin 3, ι p = z * eisensteinOmega ^ (k : ℕ))
    (huniq : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ d : Fin 3,
      ι p₁ = ι p₂ * eisensteinOmega ^ (d : ℕ) → d = 0) :
    3 * S.card = (normSolutions n 3).ncard := by
  classical
  have hω0 : eisensteinOmega ≠ 0 := isPrimitiveRoot_eisensteinOmega.ne_zero (by decide)
  let f : Fin 3 × S → normSolutionsFinset n 3 := fun ⟨k, p⟩ ↦ ⟨ι p.1 * eisensteinOmega ^ (k : ℕ),
    mem_normSolutionsFinset.mpr
      (by rw [map_mul, map_pow, norm_eisensteinOmega, one_pow, mul_one, hnorm p.1 p.2])⟩
  have hfinj : Function.Injective f := fun ⟨k₁, p₁⟩ ⟨k₂, p₂⟩ hEq ↦ by
    have hEq' := congrArg Subtype.val hEq; have := k₁.isLt; have := k₂.isLt
    let d : Fin 3 := ⟨((3 - (k₁ : ℕ)) + (k₂ : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩
    have h0 := congrArg Fin.val (huniq p₁.1 p₁.2 p₂.1 p₂.2 d (mul_right_cancel₀
      (pow_ne_zero (k₁ : ℕ) hω0) (by rw [mul_assoc, ← pow_add,
        eisensteinOmega_pow_mod_three ((d : ℕ) + (k₁ : ℕ)),
        show ((d : ℕ) + (k₁ : ℕ)) % 3 = (k₂ : ℕ) by dsimp only [d]; omega]; exact hEq')))
    obtain rfl : k₁ = k₂ := Fin.ext (by dsimp only [d] at h0; omega)
    exact Prod.ext rfl (Subtype.ext (hinj p₁.2 p₂.2
      (mul_right_cancel₀ (pow_ne_zero (k₁ : ℕ) hω0) hEq')))
  have hfsurj : Function.Surjective f := fun ⟨z, hz⟩ ↦ by
    obtain ⟨p, hp, k, hk⟩ := hcan z (mem_normSolutionsFinset.mp hz); have := k.isLt
    refine ⟨(⟨(3 - (k : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩, ⟨p, hp⟩), Subtype.ext ?_⟩
    dsimp only [f]; rw [hk, mul_assoc, ← pow_add, eisensteinOmega_pow_mod_three,
      show ((k : ℕ) + (3 - (k : ℕ)) % 3) % 3 = 0 by omega, pow_zero, mul_one]
  rw [ncard_normSolutions_eq_card, ← Fintype.card_coe (normSolutionsFinset n 3),
    ← Fintype.card_of_bijective ⟨hfinj, hfsurj⟩]; simp

/-- For `n ≠ 0` even, `|X(n, 3)| = 6 * ∑_{c ∣ n} (c / 3)`. -/
theorem ncard_quadFormSolutions_three_of_even {n : ℕ} (hn : n ≠ 0) (heven : Even n) :
    ((quadFormSolutions n 3).ncard : ℤ) = 6 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym c 3 := by
  rw [ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_eight_eq_three_of_even
      Nat.prime_three.squarefree (by decide) heven,
    ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three three_mem_heegnerNumbers
      (by decide) hn, natCard_units_ringOfIntegers_neg Nat.prime_three.squarefree]; simp

/-- For odd `n`, `3 * |X(n, 3)| = |Y(n, 3)|`. -/
theorem three_mul_ncard_quadFormSolutions_three_of_odd {n : ℕ} (hodd : Odd n) :
    3 * (quadFormSolutions n 3).ncard = (normSolutions n 3).ncard := by
  let ι (p : ℤ × ℤ) : EisensteinRing :=
    ((p.1 + p.2 : ℤ) : EisensteinRing) + (2 * p.2 : ℤ) * eisensteinOmega
  have hcoe (q : quadFormSolutions n 3) :
      ((quadFormToNorm n 3 q : normSolutions n 3) : EisensteinRing) = ι q.1 := by
    rw [coe_quadFormToNorm_apply, ← one_add_two_mul_imagHalfGen 3 (by decide),
      imagHalfGen_three_eq_eisensteinOmega]; dsimp only [ι]; push_cast; ring
  rw [ncard_quadFormSolutions_eq_card]
  refine three_mul_card_eq_ncard_normSolutions_of_orbit n (quadFormSolutionsFinset n 3) ι
    (fun p hp ↦ by
      rw [norm_add_mul_eisensteinOmega]; linear_combination
        (by simpa using mem_quadFormSolutionsFinset.mp hp : p.1 ^ 2 + (3 : ℤ) * p.2 ^ 2 = n))
    (fun _ _ _ _ h ↦ by rw [eisenstein_add_mul_eq_iff] at h; exact Prod.ext (by omega) (by omega))
    (fun z hz ↦ by
      obtain ⟨k, hk⟩ := eisenstein_mul_omega_pow_sub_one_mod_two hodd hz
      obtain ⟨q, hEq⟩ := (mem_range_quadFormToNorm_iff_two_dvd_sub_one_of_odd
        Nat.prime_three.squarefree (by decide) hodd ⟨z * eisensteinOmega ^ (k : ℕ),
          mem_normSolutions.mpr (by rw [map_mul, map_pow, norm_eisensteinOmega, one_pow,
            mul_one, hz])⟩).mpr hk
      exact ⟨q.1, mem_quadFormSolutionsFinset.mpr (mem_quadFormSolutions.mp q.2), k,
        (hcoe q).symm ▸ congrArg (fun u : normSolutions n 3 ↦ (u : EisensteinRing)) hEq⟩)
    (fun p₁ hp₁ p₂ hp₂ d hEq ↦ by
      have hd (p) (hp : p ∈ quadFormSolutionsFinset n 3) : (2 : EisensteinRing) ∣ ι p - 1 :=
        let q : quadFormSolutions n 3 :=
          ⟨p, mem_quadFormSolutions.mpr (mem_quadFormSolutionsFinset.mp hp)⟩
        hcoe q ▸ (mem_range_quadFormToNorm_iff_two_dvd_sub_one_of_odd
          Nat.prime_three.squarefree (by decide) hodd (quadFormToNorm n 3 q)).mp ⟨q, rfl⟩
      have hs := dvd_sub (hd p₁ hp₁) (dvd_mul_of_dvd_left (hd p₂ hp₂) (eisensteinOmega ^ (d : ℕ)))
      rw [sub_mul, one_mul, ← hEq, sub_sub_sub_cancel_left] at hs
      exact Fin.ext (Nat.eq_zero_of_dvd_of_lt ((two_dvd_omega_pow_sub_one_iff (d : ℕ)).mp hs)
        d.isLt))

/-- For odd `n`, `|X(n, 3)| = 2 * ∑_{c ∣ n} (c / 3)`. -/
theorem ncard_quadFormSolutions_three_of_odd {n : ℕ} (hodd : Odd n) :
    ((quadFormSolutions n 3).ncard : ℤ) = 2 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym c 3 := by
  have hY := ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three
    three_mem_heegnerNumbers (by decide) hodd.pos.ne'
  rw [natCard_units_ringOfIntegers_neg Nat.prime_three.squarefree,
    ← three_mul_ncard_quadFormSolutions_three_of_odd hodd] at hY
  linarith [show (3 : ℤ) * (quadFormSolutions n 3).ncard =
    6 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym c 3 by simpa using hY]

end EisensteinAndThree

/-! ### Part 2: Connecting map $\psi_n : X(n, 27) \to Y(n, 3)$, $3 \mid n$, and even $n$ -/

section ConnectingPsiAndEven

private lemma psiVal_eq (x y : ℤ) : (x : EisensteinRing) + 3 * y + 6 * y * eisensteinOmega =
    ((x + 3 * y : ℤ) : EisensteinRing) + (6 * y : ℤ) * eisensteinOmega := by push_cast; ring

/-- The connecting map $\psi : X(n, 27) \to Y(n, 3)$ sending `(x, y)` to
`x + 3 * y * √(-3) = (x + 3 * y) + (6 * y) * ω`. -/
noncomputable def psi27To3 (n : ℕ) : quadFormSolutions n 27 → normSolutions n 3 := fun p ↦
  ⟨(p.1.1 : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) + 3 * p.1.2 + 6 * p.1.2 * eisensteinOmega, by
    rw [mem_normSolutions, psiVal_eq, norm_add_mul_eisensteinOmega]
    linear_combination mem_quadFormSolutions.mp p.2⟩

/-- Definitional unfolding of `psi27To3`. -/
theorem psi27To3_def (n : ℕ) : psi27To3 n = fun p ↦
    ⟨(p.1.1 : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) + 3 * p.1.2 + 6 * p.1.2 * eisensteinOmega, by
      rw [mem_normSolutions, psiVal_eq, norm_add_mul_eisensteinOmega]
      linear_combination mem_quadFormSolutions.mp p.2⟩ := by rfl

/-- Evaluation of the underlying Eisenstein integer of `psi27To3 n p`. -/
@[simp] theorem coe_psi27To3_apply {n : ℕ} (p : quadFormSolutions n 27) :
    ((psi27To3 n p : normSolutions n 3) : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) =
      (p.1.1 : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) + 3 * p.1.2 + 6 * p.1.2 * eisensteinOmega := by rfl

/-- For every `n`, `psi27To3 n : X(n, 27) → Y(n, 3)` is injective. -/
theorem injective_psi27To3 (n : ℕ) : Function.Injective (psi27To3 n) := fun p q h ↦ by
  have hv := congrArg (fun z : normSolutions n 3 ↦ (z : EisensteinRing)) h
  rw [coe_psi27To3_apply, coe_psi27To3_apply, psiVal_eq, psiVal_eq,
    eisenstein_add_mul_eq_iff] at hv; exact Subtype.ext (Prod.ext (by omega) (by omega))

/-- Characterization of the image of `psi27To3 n`: elements `a + (6 * y) * ω` in `Y(n, 3)`. -/
theorem mem_range_psi27To3_iff {n : ℕ} (z : normSolutions n 3) :
    z ∈ Set.range (psi27To3 n) ↔
      ∃ a y : ℤ, (z : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) = (a : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) +
        ((6 * y : ℤ) : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) * eisensteinOmega := by
  refine ⟨fun ⟨⟨⟨x, y⟩, _⟩, h⟩ ↦ ⟨x + 3 * y, y, by rw [← h, coe_psi27To3_apply]; push_cast; ring⟩,
    fun ⟨a, y, hz⟩ ↦ ?_⟩
  have hzn := mem_normSolutions.mp z.2
  rw [hz, show ((6 * y : ℤ) : EisensteinRing) * eisensteinOmega =
    (6 * y : ℤ) * eisensteinOmega by push_cast; rfl, norm_add_mul_eisensteinOmega] at hzn
  exact ⟨⟨(a - 3 * y, y), mem_quadFormSolutions.mpr (by linear_combination hzn)⟩,
    Subtype.ext (by rw [coe_psi27To3_apply, hz]; push_cast; ring)⟩

/-- Divisibility under `3 ∣ n`: if `3 ∣ n` and `X(n, 27)` is nonempty, then `9 ∣ n`. -/
theorem nine_dvd_of_three_dvd_of_nonempty_quadFormSolutions_twentySeven {n : ℕ}
    (hn3 : 3 ∣ n) (hne : (quadFormSolutions n 27).Nonempty) : 9 ∣ n := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hne; obtain ⟨m, rfl⟩ := hn3
  have hxy' : x ^ 2 + 27 * y ^ 2 = 3 * (m : ℤ) := by exact_mod_cast mem_quadFormSolutions.mp hxy
  obtain ⟨v, rfl⟩ := Int.prime_three.dvd_of_dvd_pow
    (⟨(m : ℤ) - 9 * y ^ 2, by linear_combination hxy'⟩ : (3 : ℤ) ∣ x ^ 2)
  exact Int.natCast_dvd_natCast.mp ⟨v ^ 2 + 3 * y ^ 2, by push_cast; linear_combination -hxy'⟩

/-- Count reduction under `9 ∣ n`: `|X(n, 27)| = |X(n / 9, 3)|`. -/
theorem ncard_quadFormSolutions_twentySeven_of_nine_dvd {n : ℕ} (hn9 : 9 ∣ n) :
    (quadFormSolutions n 27).ncard = (quadFormSolutions (n / 9) 3).ncard := by
  have hnZ : (n : ℤ) = 9 * ((n / 9 : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hn9).symm
  have hdvd3 (x y : ℤ) (h : x ^ 2 + 27 * y ^ 2 = n) : (3 : ℤ) ∣ x :=
    Int.prime_three.dvd_of_dvd_pow (n := 2)
      ⟨3 * ((n / 9 : ℕ) : ℤ) - 9 * y ^ 2, by linear_combination h + hnZ⟩
  rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(x / 3, y), by
        rw [mem_quadFormSolutions] at h ⊢; obtain ⟨v, rfl⟩ := hdvd3 x y h
        rw [Int.mul_ediv_cancel_left _ (by decide)]
        exact mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0) (by linear_combination h + hnZ)⟩
      invFun := fun ⟨⟨v, y⟩, h⟩ ↦ ⟨(3 * v, y), by
        rw [mem_quadFormSolutions] at h ⊢; linear_combination 9 * h - hnZ⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext <| Prod.ext
        (Int.mul_ediv_cancel' (hdvd3 x y (mem_quadFormSolutions.mp h))) rfl
      right_inv := fun ⟨⟨v, y⟩, _⟩ ↦
        Subtype.ext <| Prod.ext (Int.mul_ediv_cancel_left _ (by decide)) rfl }

private def ThreeDvdImCoeff (z : EisensteinRing) : Prop :=
  ∃ a b : ℤ, z = (a : EisensteinRing) + b * eisensteinOmega ∧ (3 : ℤ) ∣ b
private lemma threeDvdImCoeff_add_mul_iff {a b : ℤ} :
    ThreeDvdImCoeff ((a : EisensteinRing) + b * eisensteinOmega) ↔ (3 : ℤ) ∣ b :=
  ⟨fun ⟨_, _, h, hb⟩ ↦ (eisenstein_add_mul_eq_iff.mp h).2 ▸ hb, fun hb ↦ ⟨a, b, rfl, hb⟩⟩
private lemma threeDvdImCoeff_congr_mod_three {z w : EisensteinRing}
    (h : (3 : EisensteinRing) ∣ z - w) : ThreeDvdImCoeff z ↔ ThreeDvdImCoeff w := by
  obtain ⟨a, b, rfl⟩ := exists_intCast_add_intCast_mul_eisensteinOmega z
  obtain ⟨c, d, rfl⟩ := exists_intCast_add_intCast_mul_eisensteinOmega w
  rw [show (a : EisensteinRing) + b * eisensteinOmega - ((c : EisensteinRing) +
      d * eisensteinOmega) = ((a - c : ℤ) : EisensteinRing) + (b - d : ℤ) * eisensteinOmega by
      push_cast; ring, show (3 : EisensteinRing) = ((3 : ℤ) : EisensteinRing) from rfl,
    intCast_dvd_intCast_add_intCast_mul_eisensteinOmega_iff] at h
  rw [threeDvdImCoeff_add_mul_iff, threeDvdImCoeff_add_mul_iff]; omega
private lemma exists_unique_omega_pow_threeDvdImCoeff {n : ℕ} (hn3 : ¬ 3 ∣ n)
    {z : EisensteinRing} (hz : Algebra.norm ℤ z = (n : ℤ)) :
    (∃ k : Fin 3, ThreeDvdImCoeff (z * eisensteinOmega ^ (k : ℕ))) ∧ (ThreeDvdImCoeff z →
      ∀ k : Fin 3, ThreeDvdImCoeff (z * eisensteinOmega ^ (k : ℕ)) → k = 0) := by
  obtain ⟨a, b, rfl⟩ := exists_intCast_add_intCast_mul_eisensteinOmega z
  rw [norm_add_mul_eisensteinOmega] at hz
  have hsum : ¬ (3 : ℤ) ∣ a + b := fun ⟨t, ht⟩ ↦ hn3 <| Int.natCast_dvd_natCast.mp
    ⟨3 * t ^ 2 - 3 * t * b + b ^ 2, by push_cast; rw [← hz, show a = 3 * t - b by omega]; ring⟩
  have hco := eisenstein_mul_omega_pow_coeffs a b; refine ⟨?_, fun h0 k hk ↦ ?_⟩
  · by_cases hb : (3 : ℤ) ∣ b; · exact ⟨0, a, b, by simp, hb⟩
    by_cases hab : (3 : ℤ) ∣ a - b; · exact ⟨1, -b, a - b, by simpa using hco.1, hab⟩
    refine ⟨2, b - a, -a, by simpa using hco.2, Int.dvd_neg.mpr ?_⟩
    rw [Int.dvd_iff_emod_eq_zero] at hsum hb hab ⊢
    rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha | ha | ha <;>
      rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb' | hb' | hb' <;> omega
  · rw [threeDvdImCoeff_add_mul_iff] at h0; rw [Int.dvd_iff_emod_eq_zero] at h0 hsum
    fin_cases k; · rfl
    · dsimp at hk; rw [pow_one, hco.1, threeDvdImCoeff_add_mul_iff] at hk; exfalso; omega
    · dsimp at hk; rw [hco.2, threeDvdImCoeff_add_mul_iff] at hk; exfalso; omega
private lemma two_dvd_of_even_norm {n : ℕ} (heven : Even n) {z : EisensteinRing}
    (hz : Algebra.norm ℤ z = (n : ℤ)) : (2 : EisensteinRing) ∣ z := by
  obtain ⟨k, hk⟩ := heven
  have hprod : (2 : EisensteinRing) ∣ z * imagConj 3 z :=
    ⟨k, by rw [mul_imagConj_eq_norm, hz, hk, ← two_mul]; push_cast; rfl⟩
  exact (prime_two_ringOfIntegers_neg_three.dvd_or_dvd hprod).elim id fun ⟨w, hw⟩ ↦
    ⟨imagConj 3 w, by
      simpa only [imagConj_imagConj, map_mul, map_ofNat] using congrArg (imagConj 3) hw⟩

/-- For `¬ 3 ∣ n` and even `n`, `3 * |X(n, 27)| = |X(n, 3)|`. -/
theorem three_mul_ncard_quadFormSolutions_twentySeven_of_not_three_dvd_of_even {n : ℕ}
    (hn3 : ¬ 3 ∣ n) (heven : Even n) :
    3 * (quadFormSolutions n 27).ncard = (quadFormSolutions n 3).ncard := by
  let ι (p : ℤ × ℤ) : EisensteinRing :=
    ((p.1 + 3 * p.2 : ℤ) : EisensteinRing) + (6 * p.2 : ℤ) * eisensteinOmega
  have hnorm_ι (p) (hp : p ∈ quadFormSolutionsFinset n 27) : Algebra.norm ℤ (ι p) = (n : ℤ) := by
    rw [norm_add_mul_eisensteinOmega]; linear_combination
      (by simpa using mem_quadFormSolutionsFinset.mp hp : p.1 ^ 2 + (27 : ℤ) * p.2 ^ 2 = n)
  rw [ncard_quadFormSolutions_eq_card,
    ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_eight_eq_three_of_even
      Nat.prime_three.squarefree (by decide) heven]
  refine three_mul_card_eq_ncard_normSolutions_of_orbit n (quadFormSolutionsFinset n 27) ι
    hnorm_ι (fun _ _ _ _ h ↦ by
      rw [eisenstein_add_mul_eq_iff] at h; exact Prod.ext (by omega) (by omega))
    (fun z hz ↦ by
      obtain ⟨k, hk⟩ := (exists_unique_omega_pow_threeDvdImCoeff hn3 hz).1
      have h2zk := dvd_mul_of_dvd_left (two_dvd_of_even_norm heven hz) (eisensteinOmega ^ (k : ℕ))
      obtain ⟨a, b, hab, hb3⟩ := hk; rw [hab, two_dvd_add_mul_eisensteinOmega_iff] at h2zk
      obtain ⟨y, rfl⟩ : (6 : ℤ) ∣ b := IsCoprime.mul_dvd (by decide) h2zk.2 hb3
      have hN : a ^ 2 - a * (6 * y) + (6 * y) ^ 2 = n := by
        rw [← norm_add_mul_eisensteinOmega, ← hab, map_mul, map_pow, norm_eisensteinOmega,
          one_pow, mul_one, hz]
      refine ⟨(a - 3 * y, y), mem_quadFormSolutionsFinset.mpr
        (by dsimp only; push_cast; linear_combination hN), k,
        by dsimp only [ι]; rw [hab]; push_cast; ring⟩)
    (fun p₁ _ p₂ hp₂ d hEq ↦ (exists_unique_omega_pow_threeDvdImCoeff hn3 (hnorm_ι p₂ hp₂)).2
      ⟨p₂.1 + 3 * p₂.2, 6 * p₂.2, rfl, ⟨2 * p₂.2, by ring⟩⟩ d
      (hEq ▸ ⟨p₁.1 + 3 * p₁.2, 6 * p₁.2, rfl, ⟨2 * p₁.2, by ring⟩⟩))

/-- For `¬ 3 ∣ n` and even `n`, `|X(n, 27)| = (1 / 3) * |X(n, 3)|`. -/
theorem ncard_quadFormSolutions_twentySeven_of_not_three_dvd_of_even {n : ℕ}
    (hn3 : ¬ 3 ∣ n) (heven : Even n) :
    ((quadFormSolutions n 27).ncard : ℚ) = (1 / 3 : ℚ) * ((quadFormSolutions n 3).ncard : ℚ) := by
  rw [← three_mul_ncard_quadFormSolutions_twentySeven_of_not_three_dvd_of_even hn3 heven]
  push_cast; ring

end ConnectingPsiAndEven

/-! ### Part 3: `nonCubicResidueSplitPart` and the $\gcd(6, n) = 1$ case -/

section CoprimeSix

/-- For `n : ℕ`, the product `n_q` of prime-power factors `q ^ v_q(n)` over primes `q ∣ n` with
`q ≡ 1 (mod 3)` such that `2` is not a cubic residue modulo `q`. -/
def nonCubicResidueSplitPart (n : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors with q % 3 = 1 ∧ ¬ IsCubicResidueMod 2 q, q ^ n.factorization q
/-- Definitional unfolding of `nonCubicResidueSplitPart`. -/
theorem nonCubicResidueSplitPart_def (n : ℕ) : nonCubicResidueSplitPart n =
    ∏ q ∈ n.primeFactors with q % 3 = 1 ∧ ¬ IsCubicResidueMod 2 q,
      q ^ n.factorization q := by rfl
/-- `nonCubicResidueSplitPart n` is always positive. -/
theorem nonCubicResidueSplitPart_pos (n : ℕ) : 0 < nonCubicResidueSplitPart n := by
  rw [nonCubicResidueSplitPart_def]; exact Finset.prod_pos fun _ hq ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
/-- `nonCubicResidueSplitPart n` is always nonzero. -/
theorem nonCubicResidueSplitPart_ne_zero (n : ℕ) : nonCubicResidueSplitPart n ≠ 0 :=
  (nonCubicResidueSplitPart_pos n).ne'
private lemma sigma_zero_nonCubicResidueSplitPart (n : ℕ) :
    ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n) =
      ∏ q ∈ n.primeFactors with q % 3 = 1 ∧ ¬ IsCubicResidueMod 2 q,
        (n.factorization q + 1) := by
  classical
  have hp {q} (hq : q ∈ n.primeFactors.filter fun x ↦ x % 3 = 1 ∧ ¬ IsCubicResidueMod 2 x) :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [nonCubicResidueSplitPart_def, ArithmeticFunction.isMultiplicative_sigma.map_prod _ _
    fun _ h₁ _ h₂ hne ↦ ((Nat.coprime_primes (hp h₁) (hp h₂)).mpr hne).pow _ _]
  exact Finset.prod_congr rfl fun _ hq ↦ ArithmeticFunction.sigma_zero_apply_prime_pow (hp hq)
private lemma imagConj_add_mul_eisensteinOmega (a b : ℤ) : imagConj 3
    ((a : EisensteinRing) + b * eisensteinOmega) = ((a - b : ℤ) : EisensteinRing) +
      (-b : ℤ) * eisensteinOmega := by
  rw [map_add, map_mul, map_intCast, map_intCast, imagConj_eisensteinOmega, eisensteinOmega_sq_eq]
  push_cast; ring
private lemma isPrimaryEisenstein_imagConj_iff (z : EisensteinRing) :
    TauCeti.IsPrimaryEisenstein (imagConj 3 z) ↔ TauCeti.IsPrimaryEisenstein z := by
  obtain ⟨a, b, rfl⟩ := exists_intCast_add_intCast_mul_eisensteinOmega z
  rw [imagConj_add_mul_eisensteinOmega, isPrimaryEisenstein_add_mul_eisensteinOmega_iff,
    isPrimaryEisenstein_add_mul_eisensteinOmega_iff]; simp only [Int.ModEq]; omega
private lemma not_dvd_three_of_norm_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {π : EisensteinRing} (hN : Algebra.norm ℤ π = p) : ¬ π ∣ (3 : EisensteinRing) :=
  fun ⟨w, hw⟩ ↦ hp3 <| (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp <| hp.dvd_of_dvd_pow
    (n := 2) <| Int.natCast_dvd_natCast.mp ⟨Algebra.norm ℤ w, by
      have hm := congrArg (Algebra.norm ℤ) hw
      rw [map_mul, hN, show Algebra.norm ℤ (3 : EisensteinRing) = 9 by
        simpa using norm_add_mul_eisensteinOmega 3 0] at hm; norm_num; exact hm⟩
private lemma not_associated_imagConj_of_isPrimaryEisenstein {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {π : EisensteinRing} (hπ : Prime π) (hprim : TauCeti.IsPrimaryEisenstein π)
    (hN : Algebra.norm ℤ π = p) : ¬ Associated π (imagConj 3 π) := fun hassoc ↦ by
  have heq : π = imagConj 3 π := (existsUnique_associated_isPrimaryEisenstein_of_not_dvd_three hπ
    (not_dvd_three_of_norm_prime hp hp3 hN)).unique ⟨.refl π, hprim⟩
    ⟨hassoc, (isPrimaryEisenstein_imagConj_iff π).mpr hprim⟩
  obtain ⟨a, b, rfl⟩ := exists_intCast_add_intCast_mul_eisensteinOmega π
  rw [imagConj_add_mul_eisensteinOmega, eisenstein_add_mul_eq_iff] at heq
  rw [show b = 0 by omega, norm_add_mul_eisensteinOmega] at hN
  have hsq : a.natAbs ^ 2 = p := by
    exact_mod_cast (by simpa [sq_abs] using hN : (a.natAbs : ℤ) ^ 2 = p)
  rcases (Nat.dvd_prime hp).mp ⟨a.natAbs, by rw [← hsq, sq]⟩ with h1 | h1 <;>
    have := hp.two_le <;> rw [h1] at hsq <;> nlinarith
private lemma exists_eisensteinFactor {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ π : EisensteinRing, Prime π ∧ TauCeti.IsPrimaryEisenstein π ∧ Algebra.norm ℤ π = p ∧
      ¬ Associated π (imagConj 3 π) ∧ (IsCubicResidueMod 2 p →
        (2 : EisensteinRing) ∣ π - 1 ∧ (2 : EisensteinRing) ∣ imagConj 3 π - 1) ∧
      (¬ IsCubicResidueMod 2 p → (2 : EisensteinRing) ∣ π - eisensteinOmega ^ 2 ∧
        (2 : EisensteinRing) ∣ imagConj 3 π - eisensteinOmega) := by
  obtain ⟨ρ₀, hρ₀, hprim₀, hdvd₀, hN₀⟩ := exists_primary_prime_dvd_of_mod_three_eq_one hp hp3
  have hna := not_associated_imagConj_of_isPrimaryEisenstein hp (by omega) hρ₀ hprim₀ hN₀
  have hc2 {x y : EisensteinRing} (h : (2 : EisensteinRing) ∣ x - y) :
      (2 : EisensteinRing) ∣ imagConj 3 x - imagConj 3 y := by
    simpa only [map_sub, map_ofNat] using map_dvd (imagConj 3) h
  by_cases hcr : IsCubicResidueMod 2 p
  · have h2 := (isCubicResidueMod_two_iff_primary_dvd_sub_one hp hp3).mp hcr _ hρ₀ hprim₀ hdvd₀
    exact ⟨ρ₀, hρ₀, hprim₀, hN₀, hna,
      fun _ ↦ ⟨h2, by simpa only [map_one] using hc2 h2⟩, fun h ↦ absurd hcr h⟩
  have hprod : ρ₀ * imagConj 3 ρ₀ = (p : EisensteinRing) :=
    (mul_imagConj_eq_norm 3 ρ₀).trans (by rw [hN₀]; rfl)
  have hρc := prime_imagConj_iff.mpr hρ₀
  have hNc : Algebra.norm ℤ (imagConj 3 ρ₀) = p := by rw [norm_imagConj, hN₀]
  have hprimc := (isPrimaryEisenstein_imagConj_iff ρ₀).mpr hprim₀
  have h_uniq {π q : EisensteinRing} (hπ : Prime π) (hp_ : TauCeti.IsPrimaryEisenstein π)
      (hq : Prime q) (hq_ : TauCeti.IsPrimaryEisenstein q) (hNq : Algebra.norm ℤ q = p)
      (hd : π ∣ q) : π = q := (existsUnique_associated_isPrimaryEisenstein_of_not_dvd_three hq
    (not_dvd_three_of_norm_prime hp (by omega) hNq)).unique
    ⟨(hπ.irreducible.associated_of_dvd hq.irreducible hd).symm, hp_⟩ ⟨.refl q, hq_⟩
  obtain ⟨k, hk⟩ := eisenstein_mul_omega_pow_sub_one_mod_two (hp.odd_of_ne_two (by omega)) hN₀
  have hm : (2 : EisensteinRing) ∣ ρ₀ - eisensteinOmega ^ ((3 - (k : ℕ)) % 3) := by
    have hmul := dvd_mul_of_dvd_left hk (eisensteinOmega ^ ((3 - (k : ℕ)) % 3)); have := k.isLt
    rwa [sub_mul, one_mul, mul_assoc, ← pow_add, eisensteinOmega_pow_mod_three,
      show ((k : ℕ) + (3 - (k : ℕ)) % 3) % 3 = 0 by omega, pow_zero, mul_one] at hmul
  fin_cases k
  · exfalso; refine hcr ((isCubicResidueMod_two_iff_primary_dvd_sub_one hp hp3).mpr fun π hπ hprim
      hdvd ↦ ?_); rw [← hprod] at hdvd; rcases hπ.dvd_or_dvd hdvd with h1 | h2
    · rw [h_uniq hπ hprim hρ₀ hprim₀ hN₀ h1]; simpa using hm
    · have h2ρ : (2 : EisensteinRing) ∣ ρ₀ - 1 := by simpa using hm
      rw [h_uniq hπ hprim hρc hprimc hNc h2]; simpa only [map_one] using hc2 h2ρ
  · have h2c := hc2 (by simpa using hm : (2 : EisensteinRing) ∣ ρ₀ - eisensteinOmega ^ 2)
    rw [map_pow, imagConj_eisensteinOmega, ← pow_mul, eisensteinOmega_pow_mod_three,
      pow_one] at h2c
    exact ⟨ρ₀, hρ₀, hprim₀, hN₀, hna, fun h ↦ absurd h hcr, fun _ ↦ ⟨by simpa using hm, h2c⟩⟩
  · have h2w : (2 : EisensteinRing) ∣ ρ₀ - eisensteinOmega := by simpa using hm
    have h2w' := hc2 h2w; rw [imagConj_eisensteinOmega] at h2w'
    exact ⟨imagConj 3 ρ₀, hρc, hprimc, hNc, fun h ↦ hna (imagConj_imagConj 3 ρ₀ ▸ h).symm,
      fun h ↦ absurd h hcr, fun _ ↦ ⟨h2w', by simpa only [imagConj_imagConj] using h2w⟩⟩
private noncomputable def unitSix (s : Bool) (k : Fin 3) : EisensteinRing :=
  (if s then -1 else 1) * eisensteinOmega ^ (k : ℕ)
private def unitSixCoords : Bool → Fin 3 → ℤ × ℤ
  | false, 0 => (1, 0) | false, 1 => (0, 1) | false, 2 => (-1, -1)
  | true, 0 => (-1, 0) | true, 1 => (0, -1) | true, 2 => (1, 1)
private lemma unitSix_eq_coords (s : Bool) (k : Fin 3) : unitSix s k =
    ((unitSixCoords s k).1 : EisensteinRing) + ((unitSixCoords s k).2 : ℤ) * eisensteinOmega := by
  cases s <;> fin_cases k <;> simp only [unitSix, unitSixCoords] <;> norm_num <;>
    (rw [eisensteinOmega_sq_eq]; ring)
private lemma norm_unitSix (s : Bool) (k : Fin 3) : Algebra.norm ℤ (unitSix s k) = 1 := by
  rw [unitSix_eq_coords, norm_add_mul_eisensteinOmega]; cases s <;> fin_cases k <;> decide
private lemma unitSix_inj {s₁ s₂ : Bool} {k₁ k₂ : Fin 3} (h : unitSix s₁ k₁ = unitSix s₂ k₂) :
    s₁ = s₂ ∧ k₁ = k₂ := by
  rw [unitSix_eq_coords, unitSix_eq_coords, eisenstein_add_mul_eq_iff] at h
  cases s₁ <;> cases s₂ <;> fin_cases k₁ <;> fin_cases k₂ <;> simp_all [unitSixCoords]
private lemma threeDvdImCoeff_unitSix_iff (s : Bool) (k : Fin 3) :
    ThreeDvdImCoeff (unitSix s k) ↔ k = 0 := by
  rw [unitSix_eq_coords, threeDvdImCoeff_add_mul_iff]; cases s <;> fin_cases k <;> decide
private def SignModThree (x : EisensteinRing) : Prop :=
  (3 : EisensteinRing) ∣ x - 1 ∨ (3 : EisensteinRing) ∣ x + 1
private lemma signModThree_mul {x y : EisensteinRing}
    (hx : SignModThree x) (hy : SignModThree y) : SignModThree (x * y) := by
  rcases hx with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hy with ⟨b, hb⟩ | ⟨b, hb⟩
  exacts [Or.inl ⟨a * y + b, by linear_combination y * ha + hb⟩,
    Or.inr ⟨a * y + b, by linear_combination y * ha + hb⟩,
    Or.inr ⟨a * y - b, by linear_combination y * ha - hb⟩,
    Or.inl ⟨a * y - b, by linear_combination y * ha - hb⟩]
private noncomputable def modTwoMk :
    EisensteinRing →+* EisensteinRing ⧸ Ideal.span {(2 : EisensteinRing)} := Ideal.Quotient.mk _
private lemma modTwoMk_eq_iff (x y : EisensteinRing) :
    modTwoMk x = modTwoMk y ↔ (2 : EisensteinRing) ∣ x - y :=
  (Ideal.Quotient.eq (I := Ideal.span {(2 : EisensteinRing)})).trans
    (by rw [Ideal.mem_span_singleton, dvd_sub_comm])
private lemma modTwoMk_eq_one_iff (x : EisensteinRing) :
    modTwoMk x = 1 ↔ (2 : EisensteinRing) ∣ x - 1 := by
  simpa only [map_one] using modTwoMk_eq_iff x 1
private lemma kroneckerSym_nat_three {p : ℕ} (hp3 : p % 3 ≠ 0) :
    TauCeti.kroneckerSym p (3 : ℕ) = if p % 3 = 1 then 1 else -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [TauCeti.kroneckerSym_eq_legendreSym p 3 (by decide), legendreSym.mod 3 p]
  rcases (by omega : (p : ℤ) % 3 = 1 ∨ (p : ℤ) % 3 = 2) with h | h
  · rw [show (p : ℤ) % (3 : ℕ) = 1 from h, ite_eq_left_iff.mpr (by omega)]; simp
  · rw [show (p : ℤ) % (3 : ℕ) = 2 from h, ite_eq_right_iff.mpr (by omega),
      legendreSym.at_two (by decide)]; decide
private lemma sum_range_neg_one_pow_parity {k : ℕ} :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j = if Even k then 1 else 0 := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]; rcases Nat.even_or_odd k with hk | hk <;>
      simp [hk, Nat.not_even_iff_odd, Nat.even_add_one, hk.neg_one_pow]
private lemma ncard_normSolutions_three_prime_pow {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    (normSolutions (p ^ k) 3).ncard =
      6 * if p % 3 = 1 then k + 1 else if Even k then 1 else 0 := by
  have hpk := ncard_normSolutions_prime_pow three_mem_heegnerNumbers hp k
  have := hp.eq_one_or_self_of_dvd 3
  have hkr : TauCeti.kroneckerSym (-(3 : ℕ) : ℤ) p = TauCeti.kroneckerSym p (3 : ℕ) := by
    simpa using kroneckerSym_neg_eq_kroneckerSym_of_mod_four_eq_three (a := 3) (by decide) p
  rw [discr_imagQuadField_of_mod_four_eq_three Nat.prime_three.squarefree (by decide),
    natCard_units_ringOfIntegers_neg Nat.prime_three.squarefree,
    show (if (3 : ℕ) = 1 then 4 else if (3 : ℕ) = 3 then 6 else 2) = 6 from rfl, hkr,
    kroneckerSym_nat_three (by omega)] at hpk
  split_ifs at hpk ⊢ with h1 hk
  · exact Nat.cast_injective (R := ℤ) (by simpa using hpk)
  · rw [sum_range_neg_one_pow_parity, ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hpk
    exact Nat.cast_injective (R := ℤ) (by simpa using hpk)
  · rw [sum_range_neg_one_pow_parity, ite_eq_right_iff.mpr fun h ↦ absurd h hk] at hpk
    exact Nat.cast_injective (R := ℤ) (by simpa using hpk)
private lemma normSolutions_empty_of_odd_inert {n r : ℕ} (hr : r ∈ n.primeFactors)
    (hr3 : r % 3 = 2) (hodd : Odd (n.factorization r)) : normSolutions n 3 = ∅ := by
  have hrp := Nat.prime_of_mem_primeFactors hr; have hn0 : n ≠ 0 := fun h ↦ by simp [h] at hr
  have hk0 : (normSolutions (r ^ n.factorization r) 3).ncard = 0 := by
    rw [ncard_normSolutions_three_prime_pow hrp (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd))]
  have hmc := ncard_normSolutions_mul_of_coprime three_mem_heegnerNumbers
    ((Nat.coprime_ordCompl hrp hn0).pow_left (n.factorization r))
  rw [Nat.ordProj_mul_ordCompl_eq_self n r, hk0, zero_mul, eq_comm, mul_eq_zero,
    natCard_units_ringOfIntegers_neg Nat.prime_three.squarefree] at hmc
  exact (Set.ncard_eq_zero (finite_normSolutions n 3)).mp (hmc.resolve_left (by decide))
private lemma eq_of_conj_pair_mul_eq {π : EisensteinRing} (hπ : Prime π)
    (hna : ¬ Associated π (imagConj 3 π)) {v k₁ k₂ : ℕ} {r₁ r₂ : EisensteinRing}
    (hr₁ : ¬ π ∣ r₁) (hr₂ : ¬ π ∣ r₂) (heq : π ^ k₁ * (imagConj 3 π ^ (v - k₁) * r₁) =
      π ^ k₂ * (imagConj 3 π ^ (v - k₂) * r₂)) : k₁ = k₂ := by
  by_contra hne; wlog hlt : k₁ < k₂; · exact this hπ hna hr₂ hr₁ heq.symm (Ne.symm hne) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
  rw [pow_add, pow_succ', mul_assoc, mul_assoc] at heq
  exact (hπ.dvd_or_dvd ⟨π ^ d * _, mul_left_cancel₀ (pow_ne_zero k₁ hπ.ne_zero) heq⟩).elim
    (fun hd ↦ hna (hπ.irreducible.associated_of_dvd (prime_imagConj_iff.mpr hπ).irreducible
      (hπ.dvd_of_dvd_pow hd))) hr₁
private lemma range_psi27To3_iff_of_odd {n : ℕ} (hodd : Odd n) (z : normSolutions n 3) :
    z ∈ Set.range (psi27To3 n) ↔
      ThreeDvdImCoeff (z : EisensteinRing) ∧ (2 : EisensteinRing) ∣ (z : EisensteinRing) - 1 := by
  rw [mem_range_psi27To3_iff]; refine ⟨fun ⟨a, y, hay⟩ ↦ ?_, fun ⟨⟨a, b, hab, hb3⟩, h2z⟩ ↦ ?_⟩
  · have hzn := mem_normSolutions.mp z.2
    rw [hay, show ((6 * y : ℤ) : EisensteinRing) * eisensteinOmega =
      (6 * y : ℤ) * eisensteinOmega by push_cast; rfl, norm_add_mul_eisensteinOmega] at hzn
    obtain ⟨t, ht⟩ := hodd; rcases Int.even_or_odd a with ⟨u, hu⟩ | ⟨u, hu⟩
    · exfalso; have : 2 * (2 * u ^ 2 - 6 * u * y + 18 * y ^ 2) = 2 * t + 1 := by
        rw [← (by exact_mod_cast ht : (n : ℤ) = 2 * t + 1), ← hzn, hu]; ring
      omega
    · refine ⟨⟨a, 6 * y, hay, ⟨2 * y, by ring⟩⟩, ?_⟩
      rw [hay, show ((6 * y : ℤ) : EisensteinRing) = ((6 * y : ℤ) : _) from rfl,
        two_dvd_add_mul_eisensteinOmega_sub_one_iff]; exact ⟨⟨u, by omega⟩, ⟨3 * y, by ring⟩⟩
  · rw [hab, two_dvd_add_mul_eisensteinOmega_sub_one_iff] at h2z
    obtain ⟨y, rfl⟩ : (6 : ℤ) ∣ b := IsCoprime.mul_dvd (by decide) h2z.2 hb3
    exact ⟨a, y, by simpa using hab⟩
private lemma ncard_quadFormSolutions_twentySeven_of_coprime_six_even_inert {n : ℕ}
    (hn0 : n ≠ 0) (hn2 : ¬ 2 ∣ n) (hn3 : ¬ 3 ∣ n) (hodd : Odd n)
    (h_even_inert : ∀ r ∈ n.primeFactors, r % 3 = 2 → Even (n.factorization r)) :
    ((quadFormSolutions n 27).ncard : ℚ) = (1 / 3 : ℚ) * (1 + 2 * ((TauCeti.kroneckerSym
        (ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n)) 3 : ℚ) /
      (ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n) : ℚ))) *
      ((quadFormSolutions n 3).ncard : ℚ) := by
  classical
  let S := n.primeFactors.filter (· % 3 = 1); let R := n.primeFactors.filter (· % 3 = 2)
  let Pattach := S.attach.filter (fun p : S ↦ IsCubicResidueMod 2 p.1)
  let Qattach := S.attach.filter (fun q : S ↦ ¬ IsCubicResidueMod 2 q.1)
  have hSR_disj : Disjoint S R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hSR : S ∪ R = n.primeFactors := Finset.ext fun p ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, S, R]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
    have hp3 : p ≠ 3 := fun h3 ↦ hn3 (h3 ▸ Nat.dvd_of_mem_primeFactors hp)
    have := (Nat.prime_of_mem_primeFactors hp).eq_one_or_self_of_dvd 3
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h <;> simp [hp, h]
  have hp_spec (p : S) : p.1.Prime ∧ p.1 % 3 = 1 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1, (Finset.mem_filter.mp p.2).2⟩
  have hr_spec (r : R) : r.1.Prime ∧ r.1 % 3 = 2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp r.2).1, (Finset.mem_filter.mp r.2).2⟩
  let hch (p : S) := exists_eisensteinFactor (hp_spec p).1 (hp_spec p).2
  let π (p : S) := (hch p).choose; have hπ (p : S) := (hch p).choose_spec
  have hY_card : (normSolutions n 3).ncard = 6 * ∏ p ∈ S, (n.factorization p + 1) := by
    have hmult := (isMultiplicative_normCountDivUnits three_mem_heegnerNumbers)
      |>.multiplicative_factorization (normCountDivUnits 3) hn0
    have hnc {p} (hp : p ∈ n.primeFactors) : normCountDivUnits 3 (p ^ n.factorization p) =
        if p % 3 = 1 then (n.factorization p : ℚ) + 1 else 1 := by
      have hp' := Nat.prime_of_mem_primeFactors hp; have := hp'.eq_one_or_self_of_dvd 3
      have hp3 : p ≠ 3 := fun h3 ↦ hn3 (h3 ▸ Nat.dvd_of_mem_primeFactors hp)
      rw [normCountDivUnits_apply_ne 3 (pow_ne_zero _ hp'.ne_zero),
        ncard_normSolutions_three_prime_pow hp' hp3,
        natCard_units_ringOfIntegers_neg Nat.prime_three.squarefree]
      rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h <;> simp [h, h_even_inert p hp]
    have hR' : (∏ r ∈ R, normCountDivUnits 3 (r ^ n.factorization r)) = 1 := Finset.prod_eq_one
      fun r hr ↦ by rw [hnc (Finset.filter_subset _ _ hr), ite_eq_right_iff.mpr
        (by have := (Finset.mem_filter.mp hr).2; omega)]
    rw [normCountDivUnits_apply_ne 3 hn0,
      natCard_units_ringOfIntegers_neg Nat.prime_three.squarefree,
      show (if (3 : ℕ) = 1 then 4 else if (3 : ℕ) = 3 then 6 else 2) = 6 from rfl,
      Finsupp.prod, Nat.support_factorization, ← hSR, Finset.prod_union hSR_disj, hR', mul_one,
      Finset.prod_congr rfl fun p hp ↦ by rw [hnc (Finset.filter_subset _ _ hp),
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hp).2 h]] at hmult
    exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)
  let Idx := (Bool × Fin 3) × (Π p : S, Fin (n.factorization p.1 + 1))
  let pFactor (p : S) (k : ℕ) := π p ^ k * imagConj 3 (π p) ^ (n.factorization p.1 - k)
  let Rprod : EisensteinRing := ∏ r ∈ R.attach, (r.1 : EisensteinRing) ^ (n.factorization r.1 / 2)
  let Φ (x : Idx) : EisensteinRing :=
    unitSix x.1.1 x.1.2 * ((∏ p ∈ S.attach, pFactor p (x.2 p)) * Rprod)
  have hNpf (p : S) {k : ℕ} (hk : k ≤ n.factorization p.1) :
      Algebra.norm ℤ (pFactor p k) = (p.1 : ℤ) ^ n.factorization p.1 := by
    dsimp only [pFactor]
    rw [map_mul, map_pow, map_pow, norm_imagConj, (hπ p).2.2.1, ← pow_add, Nat.add_sub_of_le hk]
  have hNR : Algebra.norm ℤ Rprod = ∏ r ∈ R.attach, (r.1 : ℤ) ^ n.factorization r.1 :=
    (map_prod _ _ _).trans <| Finset.prod_congr rfl fun r _ ↦ by
      rw [map_pow, show Algebra.norm ℤ (r.1 : EisensteinRing) = (r.1 : ℤ) ^ 2 by
        simpa using norm_add_mul_eisensteinOmega r.1 0, ← pow_mul, Nat.mul_div_cancel'
        (even_iff_two_dvd.mp (h_even_inert r.1 (Finset.mem_filter.mp r.2).1 (hr_spec r).2))]
  have hΦ_mem (x : Idx) : Φ x ∈ normSolutionsFinset n 3 := by
    rw [mem_normSolutionsFinset]; dsimp only [Φ]
    rw [map_mul, norm_unitSix, one_mul, map_mul, map_prod,
      Finset.prod_congr rfl (fun p _ ↦ hNpf p (Nat.lt_succ_iff.mp (x.2 p).isLt)), hNR,
      Finset.prod_attach S (fun p ↦ (p : ℤ) ^ n.factorization p),
      Finset.prod_attach R (fun r ↦ (r : ℤ) ^ n.factorization r),
      ← Finset.prod_union hSR_disj, hSR]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  let evalMap : Idx → normSolutionsFinset n 3 := fun x ↦ ⟨Φ x, hΦ_mem x⟩
  have heval_inj : Function.Injective evalMap := fun x y hxy ↦ by
    have heq : Φ x = Φ y := congrArg Subtype.val hxy
    have hα : x.2 = y.2 := funext fun p₀ ↦ by
      let rest (z : Idx) : EisensteinRing :=
        unitSix z.1.1 z.1.2 * ((∏ p ∈ S.attach.erase p₀, pFactor p (z.2 p)) * Rprod)
      have hsplit (z : Idx) : pFactor p₀ (z.2 p₀) * rest z = Φ z := by
        dsimp only [Φ, rest]
        rw [← Finset.mul_prod_erase S.attach _ (Finset.mem_attach _ p₀)]; ring
      have hnd (z : Idx) : ¬ π p₀ ∣ rest z := fun hd ↦
        Nat.not_dvd_ordCompl (hp_spec p₀).1 hn0 <| Int.ofNat_dvd.mp <| by
          have hn_eq : Algebra.norm ℤ (rest z) = ↑(n / p₀.1 ^ n.factorization p₀.1) :=
            mul_left_cancel₀ (pow_ne_zero (n.factorization p₀.1)
              (Nat.cast_ne_zero.mpr (hp_spec p₀).1.ne_zero : (p₀.1 : ℤ) ≠ 0)) <| by
                conv_lhs => rw [← hNpf p₀ (Nat.lt_succ_iff.mp (z.2 p₀).isLt), ← map_mul, hsplit z,
                  mem_normSolutionsFinset.mp (hΦ_mem z)]
                exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self n p₀.1).symm
          rw [← (hπ p₀).2.2.1, ← hn_eq]; exact map_dvd (Algebra.norm ℤ) hd
      exact Fin.ext (eq_of_conj_pair_mul_eq (hπ p₀).1 (hπ p₀).2.2.2.1 (hnd x) (hnd y) <| by
        simpa only [pFactor, mul_assoc] using (hsplit x).trans (heq.trans (hsplit y).symm))
    have hΦy_ne0 : Φ y ≠ 0 := fun h0 ↦ hn0 <| by
      simpa [h0] using (mem_normSolutionsFinset.mp (hΦ_mem y)).symm
    dsimp only [Φ] at heq; rw [hα] at heq
    have h1 := unitSix_inj (mul_right_cancel₀ (right_ne_zero_of_mul hΦy_ne0) heq)
    exact Prod.ext (Prod.ext h1.1 h1.2) hα
  let eIdx : Idx ≃ normSolutions n 3 := (Equiv.ofBijective evalMap
    ((Fintype.bijective_iff_injective_and_card evalMap).mpr ⟨heval_inj, by
      rw [Fintype.card_coe, ← ncard_normSolutions_eq_card, hY_card]
      simp only [Idx, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_pi,
        Finset.prod_coe_sort S (n.factorization · + 1)]⟩)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [mem_normSolutionsFinset, mem_normSolutions])
  have hSR_sign (x : Idx) : SignModThree ((∏ p ∈ S.attach, pFactor p (x.2 p)) * Rprod) :=
    have hsm {z : EisensteinRing} (hz : TauCeti.IsPrimaryEisenstein z) (k) :
        SignModThree (z ^ k) := by
      have hz' : SignModThree z := let h := TauCeti.isPrimaryEisenstein_iff.mp hz
        Or.inr ⟨h.choose + 1, by linear_combination h.choose_spec⟩
      induction k with
      | zero => exact Or.inl ⟨0, by simp⟩ | succ _ ih => exact signModThree_mul ih hz'
    signModThree_mul (Finset.prod_induction _ SignModThree (fun _ _ ↦ signModThree_mul)
      (Or.inl ⟨0, by simp⟩) fun p _ ↦ signModThree_mul (hsm (hπ p).2.1 _)
        (hsm ((isPrimaryEisenstein_imagConj_iff _).mpr (hπ p).2.1) _))
      (Finset.prod_induction _ SignModThree (fun _ _ ↦ signModThree_mul) (Or.inl ⟨0, by simp⟩)
        fun r _ ↦ hsm (TauCeti.isPrimaryEisenstein_natCast_iff.mpr <| by
          rw [Nat.ModEq]; have := (hr_spec r).2; omega) _)
  have hΦ_range_iff (x : Idx) : eIdx x ∈ Set.range (psi27To3 n) ↔
      x.1.2 = 0 ∧ 3 ∣ ∑ q ∈ Qattach, (n.factorization q.1 + (x.2 q : ℕ)) := by
    rcases x with ⟨⟨s, k⟩, α⟩; rw [range_psi27To3_iff_of_odd hodd]
    change ThreeDvdImCoeff (Φ ((s, k), α)) ∧ (2 : EisensteinRing) ∣ Φ ((s, k), α) - 1 ↔ _
    have hz_3_iff : ThreeDvdImCoeff (Φ ((s, k), α)) ↔ k = 0 := by
      rcases hSR_sign ((s, k), α) with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact (threeDvdImCoeff_congr_mod_three ⟨unitSix s k * a, by
          dsimp only [Φ]; linear_combination unitSix s k * ha⟩).trans
            (threeDvdImCoeff_unitSix_iff s k)
      · exact (threeDvdImCoeff_congr_mod_three ⟨unitSix s k * a, by
          dsimp only [Φ]; rw [← show -unitSix s k = unitSix (!s) k by cases s <;> simp [unitSix]]
          linear_combination unitSix s k * ha⟩).trans (threeDvdImCoeff_unitSix_iff (!s) k)
    have hΦ_2_iff : (2 : EisensteinRing) ∣ Φ ((s, 0), α) - 1 ↔
        3 ∣ ∑ q ∈ Qattach, (n.factorization q.1 + (α q : ℕ)) := by
      rw [← modTwoMk_eq_one_iff]
      have hu : modTwoMk (unitSix s 0) = 1 := (modTwoMk_eq_one_iff _).mpr <| by
        cases s <;> [exact ⟨0, by simp [unitSix]⟩; exact ⟨-1, by simp [unitSix]; ring⟩]
      have hR1 : modTwoMk Rprod = 1 := (map_prod _ _ _).trans <| Finset.prod_eq_one fun r _ ↦ by
        obtain ⟨t, ht⟩ := (hr_spec r).1.odd_of_ne_two fun h2 ↦
          hn2 (h2 ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp r.2).1)
        rw [map_pow, (modTwoMk_eq_one_iff _).mpr ⟨t, by rw [ht]; push_cast; ring⟩, one_pow]
      have hp1 : ∏ p ∈ Pattach, modTwoMk (pFactor p (α p)) = 1 := Finset.prod_eq_one fun p hp ↦ by
        obtain ⟨h1, h2⟩ := (hπ p).2.2.2.2.1 (Finset.mem_filter.mp hp).2; dsimp only [pFactor]
        rw [map_mul, map_pow, map_pow, (modTwoMk_eq_one_iff _).mpr h1,
          (modTwoMk_eq_one_iff _).mpr h2, one_pow, one_pow, mul_one]
      have hq2 : ∏ q ∈ Qattach, modTwoMk (pFactor q (α q)) = modTwoMk
          (eisensteinOmega ^ ∑ q ∈ Qattach, (n.factorization q.1 + (α q : ℕ))) := by
        rw [map_pow, ← Finset.prod_pow_eq_pow_sum]; refine Finset.prod_congr rfl fun q hq ↦ ?_
        obtain ⟨h1, h2⟩ := (hπ q).2.2.2.2.2 (Finset.mem_filter.mp hq).2; have := (α q).isLt
        dsimp only [pFactor]; rw [map_mul, map_pow, map_pow, (modTwoMk_eq_iff _ _).mpr h1,
          (modTwoMk_eq_iff _ _).mpr h2, map_pow, ← pow_mul, ← pow_add, show 2 * (α q : ℕ) +
            (n.factorization q.1 - (α q : ℕ)) = n.factorization q.1 + (α q : ℕ) by omega]
      dsimp only [Φ]; rw [map_mul, map_mul, hu, hR1, map_prod,
        ← Finset.prod_filter_mul_prod_filter_not S.attach (IsCubicResidueMod 2 ·.1),
        hp1, one_mul, hq2, one_mul, mul_one, modTwoMk_eq_one_iff, two_dvd_omega_pow_sub_one_iff]
    exact ⟨fun ⟨h3, h2⟩ ↦ by obtain rfl := hz_3_iff.mp h3; exact ⟨rfl, hΦ_2_iff.mp h2⟩,
      fun ⟨hk, h2⟩ ↦ by subst hk; exact ⟨hz_3_iff.mpr rfl, hΦ_2_iff.mpr h2⟩⟩
  let e4 : {x : Idx | x.1.2 = 0 ∧ 3 ∣ ∑ q ∈ Qattach, (n.factorization q.1 + (x.2 q : ℕ))} ≃
      Bool × (Π p : Pattach, Fin (n.factorization p.1.1 + 1)) ×
        ↥(modThreeBoxFinset (fun q : Qattach ↦ n.factorization q.1.1)) :=
    { toFun := fun ⟨⟨⟨s, _⟩, α⟩, _, h3⟩ ↦ (s, fun p ↦ α p.1, ⟨fun q ↦ (α q.1 : ℕ),
        mem_modThreeBoxFinset.mpr ⟨fun q ↦ Nat.lt_succ_iff.mp (α q.1).isLt, by rwa
          [Finset.sum_coe_sort Qattach (fun q ↦ n.factorization q.1 + (α q : ℕ))]⟩⟩)
      invFun := fun ⟨s, α, ⟨b, hb⟩⟩ ↦ ⟨((s, 0), fun p ↦ if hp : IsCubicResidueMod 2 p.1 then
          α ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp⟩⟩ else ⟨b ⟨p,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp⟩⟩, Nat.lt_succ_of_le
          ((mem_modThreeBoxFinset.mp hb).1 _)⟩), rfl, by
        rw [← Finset.sum_coe_sort Qattach]; convert (mem_modThreeBoxFinset.mp hb).2 using 2
        rename_i q _; dsimp only; rw [dite_eq_right (Finset.mem_filter.mp q.2).2]⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hk, _⟩ ↦ Subtype.ext (Prod.ext (Prod.ext rfl hk.symm)
        (funext fun _ ↦ by dsimp only; split_ifs <;> rfl))
      right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ Prod.ext rfl (Prod.ext (funext fun p ↦ Fin.ext
        (by dsimp only; rw [dite_eq_left (Finset.mem_filter.mp p.2).2]))
        (Subtype.ext (funext fun q ↦ by
          dsimp only; rw [dite_eq_right (Finset.mem_filter.mp q.2).2]))) }
  have hX27_card : (quadFormSolutions n 27).ncard = 2 * (∏ p ∈ Pattach, (n.factorization p.1 + 1))
      * (modThreeBoxFinset (fun q : Qattach ↦ n.factorization q.1.1)).card := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (((Equiv.ofInjective (psi27To3 n)
      (injective_psi27To3 n)).trans (Equiv.subtypeEquiv eIdx.symm fun _ ↦ by simp)).trans
      ((Equiv.subtypeEquivRight hΦ_range_iff).trans e4)), Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin,
      Fintype.card_coe, Finset.prod_coe_sort Pattach (n.factorization ·.1 + 1), mul_assoc]
  have hQ_eq : ∏ q ∈ Qattach, (n.factorization q.1 + 1) =
      ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n) := by
    rw [sigma_zero_nonCubicResidueSplitPart, ← Finset.filter_filter, Finset.prod_filter,
      Finset.prod_attach S (fun q ↦ if ¬ IsCubicResidueMod 2 q then
        n.factorization q + 1 else 1), ← Finset.prod_filter]
  have hX3_card : (quadFormSolutions n 3).ncard = 2 * ∏ p ∈ S, (n.factorization p + 1) :=
    Nat.mul_left_cancel (by decide : 0 < 3)
      (by rw [three_mul_ncard_quadFormSolutions_three_of_odd hodd, hY_card]; ring)
  have hX3_card' : (quadFormSolutions n 3).ncard = 2 *
      (∏ p ∈ Pattach, (n.factorization p.1 + 1)) *
      ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n) := by
    rw [hX3_card, ← hQ_eq, mul_assoc, ← Finset.prod_attach S (fun p ↦ n.factorization p + 1),
      ← Finset.prod_filter_mul_prod_filter_not S.attach (fun p : S ↦ IsCubicResidueMod 2 p.1)]
  have hbox := card_modThreeBoxFinset_subtype_rat Qattach (fun q ↦ n.factorization q.1)
  rw [show (∏ q ∈ Qattach, ((n.factorization q.1 : ℤ) + 1)) =
      (ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n) : ℤ) by exact_mod_cast hQ_eq,
    show (∏ q ∈ Qattach, ((n.factorization q.1 : ℚ) + 1)) =
      (ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n) : ℚ) by
      exact_mod_cast hQ_eq] at hbox
  rw [hX27_card, hX3_card']; push_cast; rw [hbox]
  field_simp [Nat.cast_ne_zero.mpr (ArithmeticFunction.sigma_pos 0 _
    (nonCubicResidueSplitPart_ne_zero n)).ne']

/-- For `gcd(6, n) = 1`,
`|X(n, 27)| = (1 / 3) * (1 + 2 * ((τ(n_q) / 3) / τ(n_q))) * |X(n, 3)|`. -/
theorem ncard_quadFormSolutions_twentySeven_of_coprime_six {n : ℕ} (hcop : Nat.Coprime 6 n) :
    ((quadFormSolutions n 27).ncard : ℚ) =
      (1 / 3 : ℚ) * (1 + 2 * ((TauCeti.kroneckerSym
          (ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n)) 3 : ℚ) /
        (ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n) : ℚ))) *
        ((quadFormSolutions n 3).ncard : ℚ) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hcop
  have hn2 : ¬ 2 ∣ n := fun h ↦ absurd (hcop ▸ Nat.dvd_gcd (by decide) h) (by decide)
  have hn3 : ¬ 3 ∣ n := fun h ↦ absurd (hcop ▸ Nat.dvd_gcd (by decide) h) (by decide)
  by_cases h_inert : ∃ r ∈ n.primeFactors, r % 3 = 2 ∧ Odd (n.factorization r)
  · obtain ⟨r, hr, hr3, hodd_r⟩ := h_inert
    have hY0 := Set.eq_empty_iff_forall_notMem.mp (normSolutions_empty_of_odd_inert hr hr3 hodd_r)
    rw [Set.eq_empty_of_forall_notMem fun p hp ↦ hY0 _ (psi27To3 n ⟨p, hp⟩).2,
      Set.eq_empty_of_forall_notMem fun p hp ↦ hY0 _ (quadFormToNorm n 3 ⟨p, hp⟩).2]; simp
  · push Not at h_inert; exact ncard_quadFormSolutions_twentySeven_of_coprime_six_even_inert hn0
      hn2 hn3 (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hn2)) h_inert

end CoprimeSix
end Papers.arxiv_2208_02454
