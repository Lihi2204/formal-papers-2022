module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jaklitsch, Thomas C. Martinez,
   Steven J. Miller, and Sagnik Mukherjee, "Class Numbers and Pell's Equation $x^2 + 105y^2 = z^2$",
   arXiv:2203.16709 (v1), https://arxiv.org/abs/2203.16709. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BinaryQuadraticForm.Ambiguous
public import Papers.arxiv_2203_16709.PellCounting

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_16709.PellStructure
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# Explicit Class Group and Pell Equation Computations for $D = 105$

This module formalizes Section 2 of `arXiv:2203.16709v1` for the generalized Pell equation
$x^2 + 105 y^2 = z^2$:
1. Cox's order-$\le 2$ criterion for primitive reduced binary quadratic forms of discriminant
   $-4D$ and $-420$,
2. Complete determination of the eight primitive reduced forms of discriminant $-420$ and the
   resulting isomorphisms $\mathrm{Pic}(\mathcal{O}_{-420}) \simeq (\mathbb{Z}/2\mathbb{Z})^3$
   and $\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\sqrt{-105})}) \simeq (\mathbb{Z}/2\mathbb{Z})^3$,
3. Verification of split odd primes $p \in \{11, 13, 19\}$ and the canonical prime generators
   $\zeta_{11}, \zeta_{13}, \zeta_{19} \in G_{105}(\mathbb{Q})$,
4. Exact solution sets, generator factorizations, and Klein $4$-group quotient bijections
   $T_2 / \Gamma \simeq \mathrm{normalizedPellSolutions}\;105\;c$ for all five worked denominators
   $c \in \{11 \cdot 13,\; 13 \cdot 19,\; 11 \cdot 19,\; 11^2 \cdot 13^3,\; 11 \cdot 13 \cdot 19\}$,
5. Verification of the list of Euler convenient values of $D$ given at the close of Section 2.

## Main declarations

* `Papers.arxiv_2203_16709.claim_order_le_two_iff`,
  `Papers.arxiv_2203_16709.picClass_four_mul_sq_eq_one_iff`,
  `Papers.arxiv_2203_16709.orderOf_picClass_420_le_two_iff`,
  `Papers.arxiv_2203_16709.picClass_420_sq_eq_one_iff`: characterization of reduced forms of
  order dividing $2$ in $C(-4D)$ and $C(-420)$.
* `Papers.arxiv_2203_16709.squarefree_105`, `Papers.arxiv_2203_16709.mod_four_105`,
  `Papers.arxiv_2203_16709.not_isSquare_105`,
  `Papers.arxiv_2203_16709.pos_of_mem_paperConvenientDList`: arithmetic properties of $D = 105$
  and the $D$-list.
* `Papers.arxiv_2203_16709.primitiveReducedForms_420_eq`,
  `Papers.arxiv_2203_16709.card_primitiveReducedForms_420`,
  `Papers.arxiv_2203_16709.forall_pic_420_sq_eq_one`,
  `Papers.arxiv_2203_16709.nonempty_pic_420_mulEquiv_zmod_two_cube`,
  `Papers.arxiv_2203_16709.nonempty_pic_420_mulEquiv_zmod_two_prod`,
  `Papers.arxiv_2203_16709.nonempty_pic_420_addEquiv_zmod_two_prod`,
  `Papers.arxiv_2203_16709.forall_classGroup_sqrt_neg_105_sq_eq_one`,
  `Papers.arxiv_2203_16709.joint_hypotheses_105`: determination of $C(-420)$ and joint domain
  witness for $D = 105$.
* `Papers.arxiv_2203_16709.isSplitOddPrime_105_11`,
  `Papers.arxiv_2203_16709.isSplitOddPrime_105_13`,
  `Papers.arxiv_2203_16709.isSplitOddPrime_105_19`,
  `Papers.arxiv_2203_16709.canonPrimeSol_105_11`,
  `Papers.arxiv_2203_16709.canonPrimeSol_105_13`,
  `Papers.arxiv_2203_16709.canonPrimeSol_105_19`, `Papers.arxiv_2203_16709.zeta11`,
  `Papers.arxiv_2203_16709.zeta13`, `Papers.arxiv_2203_16709.zeta19`,
  `Papers.arxiv_2203_16709.zeta11_eq_splitPrimeGen`,
  `Papers.arxiv_2203_16709.zeta13_eq_splitPrimeGen`,
  `Papers.arxiv_2203_16709.zeta19_eq_splitPrimeGen`: canonical prime solutions and generators.
* `Papers.arxiv_2203_16709.instMulActionKleinNormOnePointsOfDenom`,
  `Papers.arxiv_2203_16709.normOneQuotientEquiv`, `Papers.arxiv_2203_16709.t2QuotientEquiv105`,
  `Papers.arxiv_2203_16709.t2Coset105`: canonical bijection between $T_2 / \Gamma$ and
  normalized Pell solutions.
* `Papers.arxiv_2203_16709.normalizedPellSolutions_105_143`,
  `Papers.arxiv_2203_16709.normalizedPellSolutions_105_247`,
  `Papers.arxiv_2203_16709.normalizedPellSolutions_105_209`,
  `Papers.arxiv_2203_16709.normalizedPellSolutions_105_265837`,
  `Papers.arxiv_2203_16709.normalizedPellSolutions_105_2717`,
  `Papers.arxiv_2203_16709.ex1_factorizations`,
  `Papers.arxiv_2203_16709.ex2_factorizations`,
  `Papers.arxiv_2203_16709.ex3_factorizations`,
  `Papers.arxiv_2203_16709.ex4_factorizations`,
  `Papers.arxiv_2203_16709.ex5_factorizations`, `Papers.arxiv_2203_16709.ex1_bijection`,
  `Papers.arxiv_2203_16709.ex2_bijection`, `Papers.arxiv_2203_16709.ex3_bijection`,
  `Papers.arxiv_2203_16709.ex4_bijection`, `Papers.arxiv_2203_16709.ex5_bijection`: exact
  solution sets, all $24$ generator factorizations, and all $12$ quotient bijection evaluations.
* `Papers.arxiv_2203_16709.paperConvenientDList`,
  `Papers.arxiv_2203_16709.squarefreeConvenientDList`,
  `Papers.arxiv_2203_16709.forall_paperConvenientDList_pic_sq_eq_one`,
  `Papers.arxiv_2203_16709.forall_squarefreeConvenientDList_hypotheses`,
  `Papers.arxiv_2203_16709.eight_mem_paperConvenientDList_not_squarefree`,
  `Papers.arxiv_2203_16709.card_normalizedPellSolutions_eight`: verification of the closing list
  of $D$ values.

## Source correspondence

* Section 2 ("Proof of the Main Results", lines 547–888 of `arXiv:2203.16709v1`):
  * Claim 2.1 (lines 555–561): `claim_order_le_two_iff`,
    `picClass_four_mul_sq_eq_one_iff`, `orderOf_picClass_420_le_two_iff`.
  * Claim 2.2 (lines 562–573): `primitiveReducedForms_420_eq`, `card_primitiveReducedForms_420`,
    `forall_pic_420_sq_eq_one`, `nonempty_pic_420_mulEquiv_zmod_two_cube`,
    `nonempty_pic_420_mulEquiv_zmod_two_prod`, `forall_classGroup_sqrt_neg_105_sq_eq_one`.
  * Prime generators (lines 583–590): `isSplitOddPrime_105_11`, `isSplitOddPrime_105_13`,
    `isSplitOddPrime_105_19`, `canonPrimeSol_105_11`, `canonPrimeSol_105_13`,
    `canonPrimeSol_105_19`, `zeta11_eq_splitPrimeGen`, `zeta13_eq_splitPrimeGen`,
    `zeta19_eq_splitPrimeGen`.
  * Worked examples 1–5 and tables (lines 593–872): `normalizedPellSolutions_105_143`,
    `normalizedPellSolutions_105_247`, `normalizedPellSolutions_105_209`,
    `normalizedPellSolutions_105_265837`, `normalizedPellSolutions_105_2717` and companion
    factorization and bijection theorems.
  * Closing list of $D$ values (lines 885–887): `forall_paperConvenientDList_pic_sq_eq_one`,
    `forall_squarefreeConvenientDList_hypotheses`, `card_normalizedPellSolutions_eight`.

## Formalization Notes

* In Example 3 ($c = 11 \cdot 19 = 209$, line 710 of `arXiv:2203.16709v1`), the prose sentence
  writes $\zeta_{13}\zeta_{19}$ and $\zeta_{13}\zeta_{19}^{-1}$ (denominator $13 \cdot 19 = 247$)
  before giving the intended representatives $-\zeta_{11}^{-1}\zeta_{19}^{-1}$ and
  $\zeta_{11}\zeta_{19}^{-1}$ on lines 711–713 (`ex3_prose_typo_neq`).
* In Example 4 ($c = 11^2 \cdot 13^3$, line 788), the table writes
  $\overline{-\zeta_{11}^{-2}\zeta_{13}^3}$ whereas line 761 writes
  $\overline{\zeta_{11}^{-2}\zeta_{13}^3}$; although $-\zeta_{11}^{-2}\zeta_{13}^3$ has negative
  coordinates (`ex4_table_sign_counterexample`), both define the same coset in $T_2 / \Gamma$
  (`ex4_table_coset_eq`).
* In the 35-element list on lines 885–886 described as squarefree Euler convenient numbers
  congruent to $1$ or $2 \pmod 4$, the entry $D = 8$ is neither squarefree nor congruent to
  $1, 2 \pmod 4$ (`eight_mem_paperConvenientDList_not_squarefree`), though the 34 remaining
  entries satisfy all hypotheses (`forall_squarefreeConvenientDList_hypotheses`) and the counting
  formula still holds at $D = 8$ by reduction to $D = 2$ (`card_normalizedPellSolutions_eight`).
-/

public section

namespace Papers.arxiv_2203_16709

open Finset NumberField TauCeti TauCeti.GlobalNumberFields QuadraticAlgebra
open scoped NumberField QuadraticAlgebra

attribute [local instance] instFactNotIsSquareNegNatCastRatNormOneSplitting
  instFactNotIsSquareNegOneRatNormOneSplitting instMulActionKleinUnitary

/-- `-420 : ℤ` is negative and hence not a square in `ℤ`. -/
local instance instFactNotIsSquareNeg420Int : Fact (¬ IsSquare (-420 : ℤ)) :=
  ⟨not_isSquare_of_neg (by decide)⟩

/-- `(-420 : ℤ) : ℚ` is negative and hence not a square in `ℚ`. -/
local instance instFactNotIsSquareNeg420Rat : Fact (¬ IsSquare ((-420 : ℤ) : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

/-- Restriction of the Klein `4`-group action `Γ = {±1} × {id, star}` to the finite set
`normOnePointsOfDenom D c` of norm-one points of reduced denominator `c`. -/
@[nolint defsWithUnderscore]
local instance instMulActionKleinNormOnePointsOfDenom {D c : ℕ} [NeZero D] :
    MulAction (Multiplicative (ZMod 2 × ZMod 2)) (normOnePointsOfDenom D c) where
  smul g z := ⟨g • z.1, by
    rw [mem_normOnePointsOfDenom, reducedDenom_klein_smul]
    exact mem_normOnePointsOfDenom.mp z.2⟩
  one_smul z := Subtype.ext (one_smul _ z.1)
  mul_smul g₁ g₂ z := Subtype.ext (mul_smul g₁ g₂ z.1)

/-! ### Ambiguous reduced forms of discriminant `-4D` and `-420` -/

section AmbiguousCriterion

/-- For any nonzero `D : ℕ`, the Picard class of a primitive reduced form `f` of discriminant
`-4D` has order at most `2` if and only if `f.b = 0 ∨ f.a = f.b ∨ f.a = f.c`. -/
theorem claim_order_le_two_iff (D : ℕ) [NeZero D]
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ primitiveReducedForms (4 * D)) :
    orderOf (BinaryQuadraticForm.picClass (-(4 * D : ℕ) : ℤ) (by omega)
      ⟨f, inf_le_right (a := BinaryQuadraticForm.posDef (4 * D))
        (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
          hf)⟩) ≤ 2 ↔ f.b = 0 ∨ f.a = f.b ∨ f.a = f.c :=
  BinaryQuadraticForm.orderOf_picClass_le_two_iff_of_mem_primitiveReducedForms (4 * D) (by omega) hf

/-- Exponent-`2` form of `claim_order_le_two_iff` for discriminant `-4D`. -/
theorem picClass_four_mul_sq_eq_one_iff (D : ℕ) [NeZero D]
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ primitiveReducedForms (4 * D)) :
    BinaryQuadraticForm.picClass (-(4 * D : ℕ) : ℤ) (by omega)
      ⟨f, inf_le_right (a := BinaryQuadraticForm.posDef (4 * D))
        (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
          hf)⟩ ^ 2 = 1 ↔ f.b = 0 ∨ f.a = f.b ∨ f.a = f.c :=
  BinaryQuadraticForm.picClass_sq_eq_one_iff_of_mem_primitiveReducedForms (4 * D) (by omega) hf

/-- Specialization of the order-`≤ 2` criterion to discriminant `-420` (`D = 105`). -/
theorem orderOf_picClass_420_le_two_iff
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ primitiveReducedForms 420) :
    orderOf (BinaryQuadraticForm.picClass (-420 : ℤ) (Or.inl rfl)
      ⟨f, inf_le_right (a := BinaryQuadraticForm.posDef 420)
        (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
          hf)⟩) ≤ 2 ↔ f.b = 0 ∨ f.a = f.b ∨ f.a = f.c :=
  BinaryQuadraticForm.orderOf_picClass_le_two_iff_of_mem_primitiveReducedForms 420 (Or.inl rfl) hf

/-- Specialization of the square-one criterion to discriminant `-420` (`D = 105`). -/
theorem picClass_420_sq_eq_one_iff
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ primitiveReducedForms 420) :
    BinaryQuadraticForm.picClass (-420 : ℤ) (Or.inl rfl)
      ⟨f, inf_le_right (a := BinaryQuadraticForm.posDef 420)
        (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
          hf)⟩ ^ 2 = 1 ↔ f.b = 0 ∨ f.a = f.b ∨ f.a = f.c :=
  BinaryQuadraticForm.picClass_sq_eq_one_iff_of_mem_primitiveReducedForms 420 (Or.inl rfl) hf

end AmbiguousCriterion

/-! ### Explicit determination of `C(-420)` and class group of `ℚ(√(-105))` -/

section ClassGroup420

/-- `105 = 3 * 5 * 7` is squarefree. -/
theorem squarefree_105 : Squarefree (105 : ℕ) := by
  have h35 : Squarefree (35 : ℕ) := (Nat.squarefree_mul (by decide)).mpr
    ⟨Nat.prime_five.squarefree, (by decide : Nat.Prime 7).squarefree⟩
  exact (Nat.squarefree_mul (by decide)).mpr ⟨Nat.prime_three.squarefree, h35⟩

/-- `105 ≡ 1 (mod 4)`. -/
theorem mod_four_105 : (105 : ℕ) % 4 = 1 := rfl

/-- `105` is not a square in `ℕ`. -/
theorem not_isSquare_105 : ¬ IsSquare (105 : ℕ) := by
  rintro ⟨r, hr⟩
  have hle : r ≤ 11 := by nlinarith
  interval_cases r <;> omega

/-- The primitive reduced binary quadratic forms of discriminant `-420` are precisely
`[1, 0, 105]`, `[3, 0, 35]`, `[5, 0, 21]`, `[7, 0, 15]`, `[2, 2, 53]`, `[6, 6, 19]`,
`[11, 8, 11]`, and `[10, 10, 13]`. -/
theorem primitiveReducedForms_420_eq :
    primitiveReducedForms 420 =
      { ⟨1, 0, 105⟩, ⟨3, 0, 35⟩, ⟨5, 0, 21⟩, ⟨7, 0, 15⟩,
        ⟨2, 2, 53⟩, ⟨6, 6, 19⟩, ⟨11, 8, 11⟩, ⟨10, 10, 13⟩ } := by
  ext ⟨a, b, c⟩
  rw [mem_primitiveReducedForms (by decide), isReducedForm_iff,
    BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def,
    BinaryQuadraticForm.discrim_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, BinaryQuadraticForm.ext_iff]
  constructor
  · rintro ⟨hd, ⟨hba, hac, hsign⟩, -⟩
    rw [discrim] at hd
    push_cast at hd
    have hba' := abs_le.mp hba
    have ha1 : 1 ≤ a := by
      by_contra hle
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      rw [ha0, hb0] at hd; omega
    have hbb : b ^ 2 ≤ a ^ 2 := by nlinarith
    have hac2 : a ^ 2 ≤ a * c := by nlinarith
    have ha11 : a ≤ 11 := by nlinarith
    rcases Int.even_or_odd' b with ⟨k, rfl | rfl⟩
    · have hk_eq : a * c = k ^ 2 + 105 := by nlinarith
      by_cases hk_neg : k < 0
      · exfalso
        have hne_ba : |2 * k| ≠ a := fun h ↦ by have := hsign (Or.inl h); omega
        have hne_ac : a ≠ c := fun h ↦ by have := hsign (Or.inr h); omega
        have habs_k : |2 * k| = -(2 * k) := abs_of_neg (by omega)
        rw [habs_k] at hba hne_ba
        have ha_gt : -2 * k + 1 ≤ a := by omega
        have hk_lo : -5 ≤ k := by omega
        clear hd hba hsign hba' hbb hac2 hne_ba habs_k
        interval_cases k <;> interval_cases a <;> omega
      · have hk0 : 0 ≤ k := not_lt.mp hk_neg
        have hk_hi : k ≤ 5 := by omega
        have ha_ge : 2 * k ≤ a := by omega
        clear hd hba hsign hba' hbb hac2 hk_neg
        interval_cases k <;> interval_cases a <;> omega
    · have hodd : 4 * (k * k + k - a * c) + 1 = -420 := by nlinarith
      omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      (rw [discrim]; decide)

/-- There are `8` primitive reduced forms of discriminant `-420`. -/
theorem card_primitiveReducedForms_420 : #(primitiveReducedForms 420) = 8 := by
  rw [primitiveReducedForms_420_eq]
  repeat rw [Finset.card_insert_of_notMem (by simp [BinaryQuadraticForm.ext_iff])]
  rfl

private theorem forall_mem_primitiveReducedForms_420_ambiguous :
    ∀ f ∈ primitiveReducedForms 420, f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  rw [primitiveReducedForms_420_eq]
  intro f hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Every element of `Pic(O_{-420})` squares to `1`. -/
theorem forall_pic_420_sq_eq_one :
    ∀ x : Pic (QuadraticOrder.numberFieldOrder (-420 : ℤ) (Or.inl rfl)), x ^ 2 = 1 :=
  (BinaryQuadraticForm.forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms
    420 (Or.inl rfl)).mpr forall_mem_primitiveReducedForms_420_ambiguous

/-- `Pic(O_{-420})` is multiplicatively isomorphic to `Multiplicative (Fin 3 → ZMod 2)`. -/
theorem nonempty_pic_420_mulEquiv_zmod_two_cube :
    Nonempty (Pic (QuadraticOrder.numberFieldOrder (-420 : ℤ) (Or.inl rfl)) ≃*
      Multiplicative (Fin 3 → ZMod 2)) :=
  BinaryQuadraticForm.nonempty_pic_mulEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms
    420 (Or.inl rfl) forall_mem_primitiveReducedForms_420_ambiguous
    (card_primitiveReducedForms_420.trans (by norm_num : 8 = 2 ^ 3))

private def finThreeZModTwoAddEquivProd : (Fin 3 → ZMod 2) ≃+ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun v := (v 0, v 1, v 2)
  invFun t i := match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `Additive (Pic(O_{-420}))` is additively isomorphic to `ZMod 2 × ZMod 2 × ZMod 2`. -/
theorem nonempty_pic_420_addEquiv_zmod_two_prod :
    Nonempty (Additive (Pic (QuadraticOrder.numberFieldOrder (-420 : ℤ) (Or.inl rfl))) ≃+
      ZMod 2 × ZMod 2 × ZMod 2) :=
  nonempty_pic_420_mulEquiv_zmod_two_cube.map fun e ↦
    e.toAdditiveLeft.trans finThreeZModTwoAddEquivProd

/-- `Pic(O_{-420})` is multiplicatively isomorphic to
`Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`. -/
theorem nonempty_pic_420_mulEquiv_zmod_two_prod :
    Nonempty (Pic (QuadraticOrder.numberFieldOrder (-420 : ℤ) (Or.inl rfl)) ≃*
      Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) :=
  nonempty_pic_420_addEquiv_zmod_two_prod.map AddEquiv.toMultiplicativeRight

/-- Every ideal class in `ClassGroup (𝓞 ℚ(√(-105)))` has order dividing `2`. -/
theorem forall_classGroup_sqrt_neg_105_sq_eq_one :
    ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0)), x ^ 2 = 1 := by
  obtain ⟨e⟩ := QuadraticAlgebra.nonempty_classGroup_mulEquiv_pic_four_mul
    105 squarefree_105 (Or.inl mod_four_105)
  exact fun x ↦ e.injective (by rw [map_pow, map_one]; exact forall_pic_420_sq_eq_one (e x))

/-- The ideal class group of `ℚ(√(-105))` is multiplicatively isomorphic to
`Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`. -/
theorem nonempty_classGroup_sqrt_neg_105_mulEquiv_zmod_two_prod :
    Nonempty (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0)) ≃*
      Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) := by
  obtain ⟨e₁⟩ := QuadraticAlgebra.nonempty_classGroup_mulEquiv_pic_four_mul
    105 squarefree_105 (Or.inl mod_four_105)
  obtain ⟨e₂⟩ := nonempty_pic_420_mulEquiv_zmod_two_prod
  exact ⟨e₁.trans e₂⟩

/-- Joint non-vacuity witness verifying that `D = 105` simultaneously satisfies all hypotheses
of the norm-one ellipse factorization and counting theorems together with `C(-420) ≃ (ℤ/2ℤ)^3`. -/
theorem joint_hypotheses_105 :
    1 < (105 : ℕ) ∧ Squarefree (105 : ℕ) ∧ ((105 : ℕ) % 4 = 1 ∨ (105 : ℕ) % 4 = 2) ∧
      (∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0)), x ^ 2 = 1) ∧
      Nonempty (Pic (QuadraticOrder.numberFieldOrder (-420 : ℤ) (Or.inl rfl)) ≃*
        Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) :=
  ⟨by decide, squarefree_105, Or.inl mod_four_105,
    forall_classGroup_sqrt_neg_105_sq_eq_one, nonempty_pic_420_mulEquiv_zmod_two_prod⟩

end ClassGroup420

/-! ### Split odd primes `11, 13, 19` and canonical generators `ζ₁₁, ζ₁₃, ζ₁₉` -/

section PrimeGenerators

private lemma isSplitOddPrime_105_of_sq_add {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (heq : a ^ 2 + 105 = p ^ 2) (hndvd : ¬ (p : ℤ) ∣ -(105 : ℤ)) :
    IsSplitOddPrime 105 p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isSplitOddPrime_iff, ← jacobiSym.legendreSym.to_jacobiSym]
  refine ⟨hp, hp2, (legendreSym.eq_one_iff p ?_).mpr ⟨(a : ZMod p), ?_⟩⟩
  · rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · have hZ : (-(105 : ℕ) : ℤ) = (a : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
      have hN : (a : ℤ) ^ 2 + 105 = (p : ℤ) ^ 2 := by exact_mod_cast heq
      push_cast; linarith
    rw [hZ]; push_cast; simp [sq]

/-- `11` is a split odd prime for `D = 105` (`(-105 / 11) = 1`). -/
theorem isSplitOddPrime_105_11 : IsSplitOddPrime 105 11 :=
  isSplitOddPrime_105_of_sq_add (a := 4) (by decide) (by decide) (by decide) (by decide)

/-- `13` is a split odd prime for `D = 105` (`(-105 / 13) = 1`). -/
theorem isSplitOddPrime_105_13 : IsSplitOddPrime 105 13 :=
  isSplitOddPrime_105_of_sq_add (a := 8) (by decide) (by decide) (by decide) (by decide)

/-- `19` is a split odd prime for `D = 105` (`(-105 / 19) = 1`). -/
theorem isSplitOddPrime_105_19 : IsSplitOddPrime 105 19 :=
  isSplitOddPrime_105_of_sq_add (a := 16) (by decide) (by decide) (by decide) (by decide)

/-- `(4, 1, 11)` is a normalized Pell solution for `D = 105` (`4² + 105 · 1² = 11²`). -/
theorem isNormalizedPellSolution_105_4_1_11 : IsNormalizedPellSolution 105 4 1 11 := by decide

/-- `(8, 1, 13)` is a normalized Pell solution for `D = 105` (`8² + 105 · 1² = 13²`). -/
theorem isNormalizedPellSolution_105_8_1_13 : IsNormalizedPellSolution 105 8 1 13 := by decide

/-- `(16, 1, 19)` is a normalized Pell solution for `D = 105` (`16² + 105 · 1² = 19²`). -/
theorem isNormalizedPellSolution_105_16_1_19 : IsNormalizedPellSolution 105 16 1 19 := by decide

private lemma canonPrimeSol_105_eq {p a b : ℕ} (hp : IsSplitOddPrime 105 p)
    (hsol : IsNormalizedPellSolution 105 a b p) :
    canonPrimeSol squarefree_105 (Or.inl mod_four_105)
      forall_classGroup_sqrt_neg_105_sq_eq_one ⟨p, hp⟩ = (a, b) :=
  (existsUnique_normalizedPellSolution_prime (D := 105) (p := p) (by decide) squarefree_105
    (Or.inl mod_four_105) forall_classGroup_sqrt_neg_105_sq_eq_one hp).unique
    (canonPrimeSol_spec squarefree_105 (Or.inl mod_four_105)
      forall_classGroup_sqrt_neg_105_sq_eq_one ⟨p, hp⟩).1 hsol

/-- The canonical prime Pell solution for `D = 105` at `p = 11` is `(4, 1)`. -/
theorem canonPrimeSol_105_11 :
    canonPrimeSol squarefree_105 (Or.inl mod_four_105)
      forall_classGroup_sqrt_neg_105_sq_eq_one ⟨11, isSplitOddPrime_105_11⟩ = (4, 1) :=
  canonPrimeSol_105_eq isSplitOddPrime_105_11 isNormalizedPellSolution_105_4_1_11

/-- The canonical prime Pell solution for `D = 105` at `p = 13` is `(8, 1)`. -/
theorem canonPrimeSol_105_13 :
    canonPrimeSol squarefree_105 (Or.inl mod_four_105)
      forall_classGroup_sqrt_neg_105_sq_eq_one ⟨13, isSplitOddPrime_105_13⟩ = (8, 1) :=
  canonPrimeSol_105_eq isSplitOddPrime_105_13 isNormalizedPellSolution_105_8_1_13

/-- The canonical prime Pell solution for `D = 105` at `p = 19` is `(16, 1)`. -/
theorem canonPrimeSol_105_19 :
    canonPrimeSol squarefree_105 (Or.inl mod_four_105)
      forall_classGroup_sqrt_neg_105_sq_eq_one ⟨19, isSplitOddPrime_105_19⟩ = (16, 1) :=
  canonPrimeSol_105_eq isSplitOddPrime_105_19 isNormalizedPellSolution_105_16_1_19

/-- The prime generator `ζ₁₁ = (4 + √(-105)) / 11` in `G₁₀₅(ℚ)`. -/
@[expose, nolint defsWithUnderscore] def zeta11 : unitary (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) :=
  ofPellSolution 105 4 1 11 isNormalizedPellSolution_105_4_1_11

/-- The prime generator `ζ₁₃ = (8 + √(-105)) / 13` in `G₁₀₅(ℚ)`. -/
@[expose, nolint defsWithUnderscore] def zeta13 : unitary (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) :=
  ofPellSolution 105 8 1 13 isNormalizedPellSolution_105_8_1_13

/-- The prime generator `ζ₁₉ = (16 + √(-105)) / 19` in `G₁₀₅(ℚ)`. -/
@[expose, nolint defsWithUnderscore] def zeta19 : unitary (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) :=
  ofPellSolution 105 16 1 19 isNormalizedPellSolution_105_16_1_19

@[simp] theorem zeta11_re : (zeta11 : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0).re = 4 / 11 := rfl
@[simp] theorem zeta11_im : (zeta11 : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0).im = 1 / 11 := rfl
@[simp] theorem zeta13_re : (zeta13 : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0).re = 8 / 13 := rfl
@[simp] theorem zeta13_im : (zeta13 : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0).im = 1 / 13 := rfl
@[simp] theorem zeta19_re : (zeta19 : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0).re = 16 / 19 := rfl
@[simp] theorem zeta19_im : (zeta19 : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0).im = 1 / 19 := rfl

private lemma ofPellSolution_eq_splitPrimeGen {p a b : ℕ} (hp : IsSplitOddPrime 105 p)
    (hsol : IsNormalizedPellSolution 105 a b p) :
    ofPellSolution 105 a b p hsol =
      splitPrimeGen squarefree_105 (Or.inl mod_four_105)
        forall_classGroup_sqrt_neg_105_sq_eq_one ⟨p, hp⟩ := by
  have hc := canonPrimeSol_105_eq hp hsol
  apply Subtype.ext
  conv_rhs =>
    rw [eq_mk_reduced (splitPrimeGen squarefree_105 (Or.inl mod_four_105)
      forall_classGroup_sqrt_neg_105_sq_eq_one ⟨p, hp⟩ : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0)]
  rw [reducedDenom_splitPrimeGen, reducedRe_splitPrimeGen, reducedIm_splitPrimeGen, hc]
  ext <;> simp

/-- `zeta11` coincides with the canonical split-prime generator `splitPrimeGen` at `p = 11`. -/
theorem zeta11_eq_splitPrimeGen :
    zeta11 = splitPrimeGen squarefree_105 (Or.inl mod_four_105)
      forall_classGroup_sqrt_neg_105_sq_eq_one ⟨11, isSplitOddPrime_105_11⟩ :=
  ofPellSolution_eq_splitPrimeGen isSplitOddPrime_105_11 isNormalizedPellSolution_105_4_1_11

/-- `zeta13` coincides with the canonical split-prime generator `splitPrimeGen` at `p = 13`. -/
theorem zeta13_eq_splitPrimeGen :
    zeta13 = splitPrimeGen squarefree_105 (Or.inl mod_four_105)
      forall_classGroup_sqrt_neg_105_sq_eq_one ⟨13, isSplitOddPrime_105_13⟩ :=
  ofPellSolution_eq_splitPrimeGen isSplitOddPrime_105_13 isNormalizedPellSolution_105_8_1_13

/-- `zeta19` coincides with the canonical split-prime generator `splitPrimeGen` at `p = 19`. -/
theorem zeta19_eq_splitPrimeGen :
    zeta19 = splitPrimeGen squarefree_105 (Or.inl mod_four_105)
      forall_classGroup_sqrt_neg_105_sq_eq_one ⟨19, isSplitOddPrime_105_19⟩ :=
  ofPellSolution_eq_splitPrimeGen isSplitOddPrime_105_19 isNormalizedPellSolution_105_16_1_19

end PrimeGenerators

/-! ### Canonical quotient bijection `T₂ / Γ ≃ normalizedPellSolutions` -/

section QuotientBijection

/-- Canonical bijection between the Klein `4`-group orbit quotient of `normOnePointsOfDenom D c`
(`T₂ / Γ`) and `normalizedPellSolutions D c` whenever `¬ IsSquare D` and `1 < c`. -/
@[expose, nolint defsWithUnderscore] def normOneQuotientEquiv
    {D c : ℕ} [NeZero D] (hns : ¬ IsSquare D) (hc : 1 < c) :
    MulAction.orbitRel.Quotient (Multiplicative (ZMod 2 × ZMod 2))
      (normOnePointsOfDenom D c) ≃ normalizedPellSolutions D c where
  toFun := Quotient.lift
    (fun z ↦ ⟨((reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs,
        (reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs), by
      rw [mem_normalizedPellSolutions (NeZero.pos D)]
      have hden := mem_normOnePointsOfDenom.mp z.2
      have hre := reducedRe_ne_zero_of_not_isSquare hns z.1
      have him := reducedIm_ne_zero_of_one_lt_reducedDenom (hden ▸ hc)
      simpa [pellTripleOfNormOne_def, hden] using
        isNormalizedPellSolution_pellTripleOfNormOne hre him⟩)
    (fun z₁ z₂ h ↦ by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      have hg1 : g • z₂.1 = z₁.1 := congrArg Subtype.val hg
      ext <;> simp [← hg1])
  invFun p := Quotient.mk _ ⟨ofPellSolution D p.1.1 p.1.2 c
    ((mem_normalizedPellSolutions (NeZero.pos D)).mp p.2), by
    rw [mem_normOnePointsOfDenom, reducedDenom_ofPellSolution]⟩
  left_inv q := Quotient.inductionOn q fun z ↦ by
    apply Quotient.sound
    change MulAction.orbitRel (Multiplicative (ZMod 2 × ZMod 2)) (normOnePointsOfDenom D c) _ z
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    have hden := mem_normOnePointsOfDenom.mp z.2
    have hre := reducedRe_ne_zero_of_not_isSquare hns z.1
    have him := reducedIm_ne_zero_of_one_lt_reducedDenom (hden ▸ hc)
    have hsol : IsNormalizedPellSolution D
        (reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs
        (reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs c := by
      simpa [pellTripleOfNormOne_def, hden] using
        isNormalizedPellSolution_pellTripleOfNormOne hre him
    have hpt : pellTripleOfNormOne (ofPellSolution D _ _ c hsol) = pellTripleOfNormOne z.1 := by
      simp [pellTripleOfNormOne_def, hden, Int.natAbs_abs]
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (pellTripleOfNormOne_eq_iff_orbitRel.mp hpt))
    exact ⟨g, Subtype.ext hg⟩
  right_inv p := by ext <;> simp

@[simp]
theorem normOneQuotientEquiv_mk {D c : ℕ} [NeZero D] (hns : ¬ IsSquare D) (hc : 1 < c)
    (z : normOnePointsOfDenom D c) :
    (normOneQuotientEquiv hns hc (Quotient.mk _ z)).1 =
      ((reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs,
        (reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs) := rfl

/-- Specialization of `normOneQuotientEquiv` to `D = 105` (`T₂ / Γ ≃ normalizedPellSolutions`). -/
@[expose, nolint defsWithUnderscore] def t2QuotientEquiv105 {c : ℕ} (hc : 1 < c) :
    MulAction.orbitRel.Quotient (Multiplicative (ZMod 2 × ZMod 2))
      (normOnePointsOfDenom 105 c) ≃ normalizedPellSolutions 105 c :=
  normOneQuotientEquiv not_isSquare_105 hc

/-- Projects a norm-one point `z ∈ G₁₀₅(ℚ)` of reduced denominator `c` to its `Γ`-coset in
`T₂ / Γ`. -/
@[expose, nolint defsWithUnderscore] def t2Coset105
    {c : ℕ} (z : unitary (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0))
    (hz : reducedDenom (z : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) = c) :
    MulAction.orbitRel.Quotient (Multiplicative (ZMod 2 × ZMod 2))
      (normOnePointsOfDenom 105 c) :=
  Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2 × ZMod 2)) (normOnePointsOfDenom 105 c))
    ⟨z, mem_normOnePointsOfDenom.mpr hz⟩

/-- Reduced denominator recovery for a point equal to `ofPellSolution 105 a b c hsol`. -/
theorem reducedDenom_of_eq_ofPellSolution {a b c : ℕ}
    {z : unitary (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0)}
    (hsol : IsNormalizedPellSolution 105 a b c) (hz : z = ofPellSolution 105 a b c hsol) :
    reducedDenom (z : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) = c := by
  rw [hz, reducedDenom_ofPellSolution]

private lemma t2QuotientEquiv105_t2Coset105_of_eq {a b c : ℕ} (hc : 1 < c)
    {z : unitary (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0)}
    (hsol : IsNormalizedPellSolution 105 a b c) (hz : z = ofPellSolution 105 a b c hsol)
    (hden : reducedDenom (z : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) = c) :
    (t2QuotientEquiv105 hc (t2Coset105 z hden)).1 = (a, b) := by
  rw [t2QuotientEquiv105, t2Coset105, normOneQuotientEquiv_mk]
  dsimp only
  rw [hz]; simp

private lemma primeFactors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  ext x; simp

private lemma primeFactors_prime_pow_mul {p q j k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hj : j ≠ 0) (hk : k ≠ 0) :
    (p ^ j * q ^ k).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul (pow_ne_zero j hp.ne_zero) (pow_ne_zero k hq.ne_zero),
    Nat.primeFactors_pow p hj, Nat.primeFactors_pow q hk, hp.primeFactors, hq.primeFactors]
  ext x; simp

private lemma card_normalizedPellSolutions_105_of_two_primes {c p q : ℕ}
    (hc : 1 < c) (hpf : c.primeFactors = {p, q}) (hpq : p ≠ q)
    (hp : IsSplitOddPrime 105 p) (hq : IsSplitOddPrime 105 q) :
    (normalizedPellSolutions 105 c).card = 2 := by
  classical
  rw [card_normalizedPellSolutions_of_one_lt (by decide) squarefree_105
    (Or.inl mod_four_105) forall_classGroup_sqrt_neg_105_sq_eq_one (by omega)]
  have hc1 : c ≠ 1 := by omega
  have hall : ∀ r ∈ c.primeFactors, IsSplitOddPrime 105 r := by
    intro r hr; rw [hpf] at hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hp
    · exact (Finset.mem_singleton.mp hr') ▸ hq
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1, ite_eq_left_iff.mpr fun h ↦ absurd hall h,
    hpf, Finset.card_pair hpq]
  rfl

private lemma normalizedPellSolutions_105_eq_pair {c a₁ b₁ a₂ b₂ : ℕ}
    (hcard : (normalizedPellSolutions 105 c).card = 2)
    (h₁ : IsNormalizedPellSolution 105 a₁ b₁ c) (h₂ : IsNormalizedPellSolution 105 a₂ b₂ c)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    normalizedPellSolutions 105 c = {(a₁, b₁), (a₂, b₂)} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hcard, Finset.card_pair hne])
  rw [mem_normalizedPellSolutions (by decide)]
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact h₁
  · exact (Finset.mem_singleton.mp hx') ▸ h₂

end QuotientBijection

/-! ### Example 1: `c = 11 · 13 = 143` -/

section Example1

/-- There are `2` normalized Pell solutions for `D = 105` and `c = 11 · 13`. -/
theorem card_normalizedPellSolutions_105_143 :
    (normalizedPellSolutions 105 (11 * 13)).card = 2 :=
  card_normalizedPellSolutions_105_of_two_primes (by decide)
    (primeFactors_mul_primes (by decide) (by decide)) (by decide)
    isSplitOddPrime_105_11 isSplitOddPrime_105_13

/-- Exact set of normalized Pell solutions for `D = 105` and `c = 11 · 13`. -/
theorem normalizedPellSolutions_105_143 :
    normalizedPellSolutions 105 (11 * 13) = {(73, 12), (137, 4)} :=
  normalizedPellSolutions_105_eq_pair card_normalizedPellSolutions_105_143
    (by decide) (by decide) (by decide)

/-- All four prime-generator factorizations for `c = 11 · 13 = 143`. -/
theorem ex1_factorizations :
    ((zeta11 * zeta13 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(-73 : ℚ) / (11 * 13), (12 : ℚ) / (11 * 13)⟩ ∧
    ((zeta11⁻¹ * zeta13 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(137 : ℚ) / (11 * 13), (-4 : ℚ) / (11 * 13)⟩ ∧
    ((zeta11 * zeta13⁻¹ : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(137 : ℚ) / (11 * 13), (4 : ℚ) / (11 * 13)⟩ ∧
    ((zeta11⁻¹ * zeta13⁻¹ : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(-73 : ℚ) / (11 * 13), (-12 : ℚ) / (11 * 13)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp <;> norm_num)

/-- Positive norm-one representatives for `c = 11 · 13 = 143`. -/
theorem ex1_pos_reps :
    -zeta11⁻¹ * zeta13⁻¹ = ofPellSolution 105 73 12 (11 * 13) (by decide) ∧
    zeta11 * zeta13⁻¹ = ofPellSolution 105 137 4 (11 * 13) (by decide) := by
  constructor <;> (apply Subtype.ext; ext <;> simp <;> norm_num)

/-- Explicit `T₂ / Γ` bijection evaluation for `c = 11 · 13`:
`⟦-ζ₁₁⁻¹ ζ₁₃⁻¹⟧ ↦ (73, 12)` and `⟦ζ₁₁ ζ₁₃⁻¹⟧ ↦ (137, 4)`. -/
theorem ex1_bijection :
    (t2QuotientEquiv105 (c := 11 * 13) (by decide)
      (t2Coset105 (-zeta11⁻¹ * zeta13⁻¹)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex1_pos_reps.1))).1 = (73, 12) ∧
    (t2QuotientEquiv105 (c := 11 * 13) (by decide)
      (t2Coset105 (zeta11 * zeta13⁻¹)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex1_pos_reps.2))).1 = (137, 4) :=
  ⟨t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex1_pos_reps.1 _,
   t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex1_pos_reps.2 _⟩

end Example1

/-! ### Example 2: `c = 13 · 19 = 247` -/

section Example2

/-- There are `2` normalized Pell solutions for `D = 105` and `c = 13 · 19`. -/
theorem card_normalizedPellSolutions_105_247 :
    (normalizedPellSolutions 105 (13 * 19)).card = 2 :=
  card_normalizedPellSolutions_105_of_two_primes (by decide)
    (primeFactors_mul_primes (by decide) (by decide)) (by decide)
    isSplitOddPrime_105_13 isSplitOddPrime_105_19

/-- Exact set of normalized Pell solutions for `D = 105` and `c = 13 · 19`. -/
theorem normalizedPellSolutions_105_247 :
    normalizedPellSolutions 105 (13 * 19) = {(23, 24), (233, 8)} :=
  normalizedPellSolutions_105_eq_pair card_normalizedPellSolutions_105_247
    (by decide) (by decide) (by decide)

/-- All four prime-generator factorizations for `c = 13 · 19 = 247`. -/
theorem ex2_factorizations :
    ((zeta13 * zeta19 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(23 : ℚ) / (13 * 19), (24 : ℚ) / (13 * 19)⟩ ∧
    ((zeta13⁻¹ * zeta19 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(233 : ℚ) / (13 * 19), (-8 : ℚ) / (13 * 19)⟩ ∧
    ((zeta13 * zeta19⁻¹ : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(233 : ℚ) / (13 * 19), (8 : ℚ) / (13 * 19)⟩ ∧
    ((zeta13⁻¹ * zeta19⁻¹ : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(23 : ℚ) / (13 * 19), (-24 : ℚ) / (13 * 19)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp <;> norm_num)

/-- Positive norm-one representatives for `c = 13 · 19 = 247`. -/
theorem ex2_pos_reps :
    zeta13 * zeta19 = ofPellSolution 105 23 24 (13 * 19) (by decide) ∧
    zeta13 * zeta19⁻¹ = ofPellSolution 105 233 8 (13 * 19) (by decide) := by
  constructor <;> (apply Subtype.ext; ext <;> simp <;> norm_num)

/-- Explicit `T₂ / Γ` bijection evaluation for `c = 13 · 19`:
`⟦ζ₁₃ ζ₁₉⟧ ↦ (23, 24)` and `⟦ζ₁₃ ζ₁₉⁻¹⟧ ↦ (233, 8)`. -/
theorem ex2_bijection :
    (t2QuotientEquiv105 (c := 13 * 19) (by decide)
      (t2Coset105 (zeta13 * zeta19)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex2_pos_reps.1))).1 = (23, 24) ∧
    (t2QuotientEquiv105 (c := 13 * 19) (by decide)
      (t2Coset105 (zeta13 * zeta19⁻¹)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex2_pos_reps.2))).1 = (233, 8) :=
  ⟨t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex2_pos_reps.1 _,
   t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex2_pos_reps.2 _⟩

end Example2

/-! ### Example 3: `c = 11 · 19 = 209` -/

section Example3

/-- There are `2` normalized Pell solutions for `D = 105` and `c = 11 · 19`. -/
theorem card_normalizedPellSolutions_105_209 :
    (normalizedPellSolutions 105 (11 * 19)).card = 2 :=
  card_normalizedPellSolutions_105_of_two_primes (by decide)
    (primeFactors_mul_primes (by decide) (by decide)) (by decide)
    isSplitOddPrime_105_11 isSplitOddPrime_105_19

/-- Exact set of normalized Pell solutions for `D = 105` and `c = 11 · 19`. -/
theorem normalizedPellSolutions_105_209 :
    normalizedPellSolutions 105 (11 * 19) = {(41, 20), (169, 12)} :=
  normalizedPellSolutions_105_eq_pair card_normalizedPellSolutions_105_209
    (by decide) (by decide) (by decide)

/-- All four prime-generator factorizations for `c = 11 · 19 = 209`. -/
theorem ex3_factorizations :
    ((zeta11 * zeta19 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(-41 : ℚ) / (11 * 19), (20 : ℚ) / (11 * 19)⟩ ∧
    ((zeta11⁻¹ * zeta19 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(169 : ℚ) / (11 * 19), (-12 : ℚ) / (11 * 19)⟩ ∧
    ((zeta11 * zeta19⁻¹ : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(169 : ℚ) / (11 * 19), (12 : ℚ) / (11 * 19)⟩ ∧
    ((zeta11⁻¹ * zeta19⁻¹ : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(-41 : ℚ) / (11 * 19), (-20 : ℚ) / (11 * 19)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp <;> norm_num)

/-- Positive norm-one representatives for `c = 11 · 19 = 209`. -/
theorem ex3_pos_reps :
    -zeta11⁻¹ * zeta19⁻¹ = ofPellSolution 105 41 20 (11 * 19) (by decide) ∧
    zeta11 * zeta19⁻¹ = ofPellSolution 105 169 12 (11 * 19) (by decide) := by
  constructor <;> (apply Subtype.ext; ext <;> simp <;> norm_num)

/-- Explicit `T₂ / Γ` bijection evaluation for `c = 11 · 19`:
`⟦-ζ₁₁⁻¹ ζ₁₉⁻¹⟧ ↦ (41, 20)` and `⟦ζ₁₁ ζ₁₉⁻¹⟧ ↦ (169, 12)`. -/
theorem ex3_bijection :
    (t2QuotientEquiv105 (c := 11 * 19) (by decide)
      (t2Coset105 (-zeta11⁻¹ * zeta19⁻¹)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex3_pos_reps.1))).1 = (41, 20) ∧
    (t2QuotientEquiv105 (c := 11 * 19) (by decide)
      (t2Coset105 (zeta11 * zeta19⁻¹)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex3_pos_reps.2))).1 = (169, 12) :=
  ⟨t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex3_pos_reps.1 _,
   t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex3_pos_reps.2 _⟩

/-- Formalization note for Example 3 (`c = 11 · 19`): `ζ₁₃ ζ₁₉` and `ζ₁₃ ζ₁₉⁻¹` have reduced
denominator `247 ≠ 209` and hence do not equal either positive solution of denominator `11 · 19`. -/
theorem ex3_prose_typo_neq :
    reducedDenom ((zeta13 * zeta19 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) ≠
      11 * 19 ∧
    zeta13 * zeta19 ≠ ofPellSolution 105 41 20 (11 * 19) (by decide) ∧
    zeta13 * zeta19⁻¹ ≠ ofPellSolution 105 169 12 (11 * 19) (by decide) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ex2_pos_reps.1, reducedDenom_ofPellSolution]; decide
  · intro h
    have hre := congrArg (fun u : unitary (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) ↦
      (u : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0).re) h
    simp at hre; norm_num at hre
  · intro h
    have hre := congrArg (fun u : unitary (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) ↦
      (u : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0).re) h
    simp at hre; norm_num at hre

end Example3

/-! ### Example 4: `c = 11² · 13³ = 265837` -/

section Example4

/-- There are `2` normalized Pell solutions for `D = 105` and `c = 11² · 13³`. -/
theorem card_normalizedPellSolutions_105_265837 :
    (normalizedPellSolutions 105 (11 ^ 2 * 13 ^ 3)).card = 2 :=
  card_normalizedPellSolutions_105_of_two_primes (by decide)
    (primeFactors_prime_pow_mul (by decide) (by decide) (by decide) (by decide))
    (by decide) isSplitOddPrime_105_11 isSplitOddPrime_105_13

/-- Exact set of normalized Pell solutions for `D = 105` and `c = 11² · 13³`. -/
theorem normalizedPellSolutions_105_265837 :
    normalizedPellSolutions 105 (11 ^ 2 * 13 ^ 3) = {(251792, 8321), (105632, 23807)} :=
  normalizedPellSolutions_105_eq_pair card_normalizedPellSolutions_105_265837
    (by decide) (by decide) (by decide)

/-- All four prime-generator factorizations for `c = 11² · 13³ = 265837`. -/
theorem ex4_factorizations :
    ((zeta11⁻¹ ^ 2 * zeta13 ^ 3 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(251792 : ℚ) / (11 ^ 2 * 13 ^ 3), (8321 : ℚ) / (11 ^ 2 * 13 ^ 3)⟩ ∧
    ((zeta11 ^ 2 * zeta13⁻¹ ^ 3 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(251792 : ℚ) / (11 ^ 2 * 13 ^ 3), (-8321 : ℚ) / (11 ^ 2 * 13 ^ 3)⟩ ∧
    ((zeta11 ^ 2 * zeta13 ^ 3 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(105632 : ℚ) / (11 ^ 2 * 13 ^ 3), (-23807 : ℚ) / (11 ^ 2 * 13 ^ 3)⟩ ∧
    ((zeta11⁻¹ ^ 2 * zeta13⁻¹ ^ 3 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(105632 : ℚ) / (11 ^ 2 * 13 ^ 3), (23807 : ℚ) / (11 ^ 2 * 13 ^ 3)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [pow_succ] <;> norm_num)

/-- Positive norm-one representatives for `c = 11² · 13³ = 265837`. -/
theorem ex4_pos_reps :
    zeta11⁻¹ ^ 2 * zeta13 ^ 3 =
      ofPellSolution 105 251792 8321 (11 ^ 2 * 13 ^ 3) (by decide) ∧
    zeta11⁻¹ ^ 2 * zeta13⁻¹ ^ 3 =
      ofPellSolution 105 105632 23807 (11 ^ 2 * 13 ^ 3) (by decide) := by
  constructor <;> (apply Subtype.ext; ext <;> simp [pow_succ] <;> norm_num)

/-- Explicit `T₂ / Γ` bijection evaluation for `c = 11² · 13³`:
`⟦ζ₁₁⁻² ζ₁₃³⟧ ↦ (251792, 8321)` and `⟦ζ₁₁⁻² ζ₁₃⁻³⟧ ↦ (105632, 23807)`. -/
theorem ex4_bijection :
    (t2QuotientEquiv105 (c := 11 ^ 2 * 13 ^ 3) (by decide)
      (t2Coset105 (zeta11⁻¹ ^ 2 * zeta13 ^ 3)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex4_pos_reps.1))).1 = (251792, 8321) ∧
    (t2QuotientEquiv105 (c := 11 ^ 2 * 13 ^ 3) (by decide)
      (t2Coset105 (zeta11⁻¹ ^ 2 * zeta13⁻¹ ^ 3)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex4_pos_reps.2))).1 = (105632, 23807) :=
  ⟨t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex4_pos_reps.1 _,
   t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex4_pos_reps.2 _⟩

/-- Formalization note for Example 4: in `G₁₀₅(ℚ)`, `-ζ₁₁⁻² ζ₁₃³` has negative real and
imaginary parts and so does not equal `(251792 + 8321√(-105)) / (11² · 13³)`. -/
theorem ex4_table_sign_counterexample :
    -(zeta11⁻¹ ^ 2 * zeta13 ^ 3) ≠
      ofPellSolution 105 251792 8321 (11 ^ 2 * 13 ^ 3) (by decide) := by
  intro h
  have hre := congrArg (fun u : unitary (QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) ↦
    (u : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0).re) h
  rw [ex4_pos_reps.1] at hre
  simp at hre; norm_num at hre

/-- In the quotient `T₂ / Γ`, the coset `⟦-ζ₁₁⁻² ζ₁₃³⟧` equals `⟦ζ₁₁⁻² ζ₁₃³⟧`. -/
theorem ex4_table_coset_eq :
    t2Coset105 (c := 11 ^ 2 * 13 ^ 3) (-(zeta11⁻¹ ^ 2 * zeta13 ^ 3)) (by
      rw [Unitary.coe_neg, reducedDenom_neg]
      exact reducedDenom_of_eq_ofPellSolution (by decide) ex4_pos_reps.1) =
    t2Coset105 (c := 11 ^ 2 * 13 ^ 3) (zeta11⁻¹ ^ 2 * zeta13 ^ 3)
      (reducedDenom_of_eq_ofPellSolution (by decide) ex4_pos_reps.1) := by
  apply Quotient.sound
  change MulAction.orbitRel (Multiplicative (ZMod 2 × ZMod 2))
    (normOnePointsOfDenom 105 (11 ^ 2 * 13 ^ 3)) _ _
  rw [MulAction.orbitRel_apply]
  have hpt : pellTripleOfNormOne (-(zeta11⁻¹ ^ 2 * zeta13 ^ 3)) =
      pellTripleOfNormOne (zeta11⁻¹ ^ 2 * zeta13 ^ 3) := by
    simp [pellTripleOfNormOne_def, Unitary.coe_neg]
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (pellTripleOfNormOne_eq_iff_orbitRel.mp hpt))
  exact MulAction.mem_orbit_iff.mpr ⟨g, Subtype.ext hg⟩

end Example4

/-! ### Example 5: `c = 11 · 13 · 19 = 2717` -/

section Example5

private lemma primeFactors_2717 : (11 * 13 * 19 : ℕ).primeFactors = {11, 13, 19} := by
  rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
    Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide),
    Nat.Prime.primeFactors (by decide)]
  ext p; simp

/-- There are `4` normalized Pell solutions for `D = 105` and `c = 11 · 13 · 19`. -/
theorem card_normalizedPellSolutions_105_2717 :
    (normalizedPellSolutions 105 (11 * 13 * 19)).card = 4 := by
  classical
  rw [card_normalizedPellSolutions_of_one_lt (by decide) squarefree_105
    (Or.inl mod_four_105) forall_classGroup_sqrt_neg_105_sq_eq_one (by decide)]
  have hall : ∀ p ∈ (11 * 13 * 19 : ℕ).primeFactors, IsSplitOddPrime 105 p := by
    intro p hp; rw [primeFactors_2717] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp1
    · exact isSplitOddPrime_105_11
    · rcases Finset.mem_insert.mp hp1 with rfl | hp2
      · exact isSplitOddPrime_105_13
      · exact (Finset.mem_singleton.mp hp2) ▸ isSplitOddPrime_105_19
  have hne1 : (11 * 13 * 19 : ℕ) ≠ 1 := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
    ite_eq_left_iff.mpr fun h ↦ absurd hall h, primeFactors_2717]
  decide

/-- Exact set of normalized Pell solutions for `D = 105` and `c = 11 · 13 · 19`. -/
theorem normalizedPellSolutions_105_2717 :
    normalizedPellSolutions 105 (11 * 13 * 19) =
      {(2612, 73), (2428, 119), (1772, 201), (92, 265)} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [card_normalizedPellSolutions_105_2717]; decide)
  rw [mem_normalizedPellSolutions (by decide)]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

/-- All eight prime-generator factorizations for `c = 11 · 13 · 19 = 2717`. -/
theorem ex5_factorizations :
    ((zeta11 * zeta13 * zeta19 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(-2428 : ℚ) / (11 * 13 * 19), (119 : ℚ) / (11 * 13 * 19)⟩ ∧
    ((zeta11⁻¹ * zeta13 * zeta19 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(2612 : ℚ) / (11 * 13 * 19), (73 : ℚ) / (11 * 13 * 19)⟩ ∧
    ((zeta11 * zeta13⁻¹ * zeta19 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(1772 : ℚ) / (11 * 13 * 19), (201 : ℚ) / (11 * 13 * 19)⟩ ∧
    ((zeta11⁻¹ * zeta13⁻¹ * zeta19 : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(92 : ℚ) / (11 * 13 * 19), (-265 : ℚ) / (11 * 13 * 19)⟩ ∧
    ((zeta11 * zeta13 * zeta19⁻¹ : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(92 : ℚ) / (11 * 13 * 19), (265 : ℚ) / (11 * 13 * 19)⟩ ∧
    ((zeta11⁻¹ * zeta13 * zeta19⁻¹ : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(1772 : ℚ) / (11 * 13 * 19), (-201 : ℚ) / (11 * 13 * 19)⟩ ∧
    ((zeta11 * zeta13⁻¹ * zeta19⁻¹ : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(2612 : ℚ) / (11 * 13 * 19), (-73 : ℚ) / (11 * 13 * 19)⟩ ∧
    ((zeta11⁻¹ * zeta13⁻¹ * zeta19⁻¹ : unitary _) : QuadraticAlgebra ℚ (-(105 : ℕ) : ℚ) 0) =
      ⟨(-2428 : ℚ) / (11 * 13 * 19), (-119 : ℚ) / (11 * 13 * 19)⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp <;> norm_num)

/-- Positive norm-one representatives for `c = 11 · 13 · 19 = 2717`. -/
theorem ex5_pos_reps :
    zeta11⁻¹ * zeta13 * zeta19 = ofPellSolution 105 2612 73 (11 * 13 * 19) (by decide) ∧
    -(zeta11⁻¹ * zeta13⁻¹ * zeta19⁻¹) =
      ofPellSolution 105 2428 119 (11 * 13 * 19) (by decide) ∧
    zeta11 * zeta13⁻¹ * zeta19 = ofPellSolution 105 1772 201 (11 * 13 * 19) (by decide) ∧
    zeta11 * zeta13 * zeta19⁻¹ = ofPellSolution 105 92 265 (11 * 13 * 19) (by decide) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Subtype.ext; ext <;> simp <;> norm_num)

/-- Explicit `T₂ / Γ` bijection evaluation on all four cosets for `c = 11 · 13 · 19`:
`⟦ζ₁₁⁻¹ ζ₁₃ ζ₁₉⟧ ↦ (2612, 73)`, `⟦-ζ₁₁⁻¹ ζ₁₃⁻¹ ζ₁₉⁻¹⟧ ↦ (2428, 119)`,
`⟦ζ₁₁ ζ₁₃⁻¹ ζ₁₉⟧ ↦ (1772, 201)`, and `⟦ζ₁₁ ζ₁₃ ζ₁₉⁻¹⟧ ↦ (92, 265)`. -/
theorem ex5_bijection :
    (t2QuotientEquiv105 (c := 11 * 13 * 19) (by decide)
      (t2Coset105 (zeta11⁻¹ * zeta13 * zeta19)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex5_pos_reps.1))).1 = (2612, 73) ∧
    (t2QuotientEquiv105 (c := 11 * 13 * 19) (by decide)
      (t2Coset105 (-(zeta11⁻¹ * zeta13⁻¹ * zeta19⁻¹))
        (reducedDenom_of_eq_ofPellSolution (by decide) ex5_pos_reps.2.1))).1 = (2428, 119) ∧
    (t2QuotientEquiv105 (c := 11 * 13 * 19) (by decide)
      (t2Coset105 (zeta11 * zeta13⁻¹ * zeta19)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex5_pos_reps.2.2.1))).1 = (1772, 201) ∧
    (t2QuotientEquiv105 (c := 11 * 13 * 19) (by decide)
      (t2Coset105 (zeta11 * zeta13 * zeta19⁻¹)
        (reducedDenom_of_eq_ofPellSolution (by decide) ex5_pos_reps.2.2.2))).1 = (92, 265) :=
  ⟨t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex5_pos_reps.1 _,
   t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex5_pos_reps.2.1 _,
   t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex5_pos_reps.2.2.1 _,
   t2QuotientEquiv105_t2Coset105_of_eq (by decide) (by decide) ex5_pos_reps.2.2.2 _⟩

end Example5

/-! ### Verification of the closing 35-value list of Euler convenient numbers -/

section ConvenientList

/-- The 35 values of `D` listed at the end of Section 2 of `arXiv:2203.16709v1`. -/
@[expose, nolint defsWithUnderscore] def paperConvenientDList : List ℕ :=
  [1, 2, 5, 6, 8, 10, 13, 21, 22, 30, 33, 37, 42, 57, 58, 70, 78, 85, 93,
   102, 105, 130, 133, 165, 177, 190, 210, 253, 273, 330, 345, 357, 385, 462, 1365]

/-- The 34 entries of `paperConvenientDList` that are squarefree and congruent to `1` or
`2 (mod 4)` (obtained by removing `8`). -/
@[expose, nolint defsWithUnderscore] def squarefreeConvenientDList : List ℕ :=
  [1, 2, 5, 6, 10, 13, 21, 22, 30, 33, 37, 42, 57, 58, 70, 78, 85, 93,
   102, 105, 130, 133, 165, 177, 190, 210, 253, 273, 330, 345, 357, 385, 462, 1365]

private def noUnambiguousAt (D m : ℕ) : Bool :=
  (List.range' (2 * m + 1) 35).all fun a ↦
    !(a * a < m * m + D && (m * m + D) % a == 0 &&
      Nat.gcd a (Nat.gcd (2 * m) ((m * m + D) / a)) == 1)

private lemma forall_ambiguous_of_noUnambiguousAt {D : ℕ} (hD : 0 < D) (hD_le : D ≤ 1365)
    (h1 : (List.range' 1 7).all (noUnambiguousAt D) = true)
    (h2 : (List.range' 8 7).all (noUnambiguousAt D) = true)
    (h3 : (List.range' 15 7).all (noUnambiguousAt D) = true) :
    ∀ f ∈ primitiveReducedForms (4 * D), f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  rintro ⟨a, b, c⟩ hf
  by_contra hne
  push Not at hne
  rcases hne with ⟨hb0, hab, hac⟩
  rw [mem_primitiveReducedForms (by omega), isReducedForm_iff,
    BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def,
    BinaryQuadraticForm.discrim_def] at hf
  rcases hf with ⟨hd, ⟨hba, hac_le, hsign⟩, hprim⟩
  rw [discrim] at hd
  push_cast at hd
  have hba_lt : |b| < a := lt_of_le_of_ne hba fun h ↦ hab (by
    have h0 := hsign (Or.inl h); rw [abs_of_nonneg h0] at h; exact h.symm)
  have hac_lt : a < c := lt_of_le_of_ne hac_le hac
  have ha_pos : 0 < a := lt_of_le_of_lt (abs_nonneg b) hba_lt
  have hc_pos : 0 < c := lt_trans ha_pos hac_lt
  rcases Int.even_or_odd' b with ⟨k, rfl | rfl⟩
  · have hk0 : k ≠ 0 := fun h ↦ hb0 (by dsimp only; omega)
    have hac_eq : a * c = k ^ 2 + (D : ℤ) := by nlinarith
    set m := k.natAbs
    have hm1 : 1 ≤ m := Int.natAbs_pos.mpr hk0
    lift a to ℕ using ha_pos.le
    lift c to ℕ using hc_pos.le
    have h2m_lt : 2 * m < a := by
      have habs : |(2 * k : ℤ)| = ((2 * m : ℕ) : ℤ) := by
        rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), ← Int.natCast_natAbs, Nat.cast_mul]
        rfl
      exact_mod_cast habs ▸ hba_lt
    have hac_nat : a * c = m * m + D := by
      have hZ : (a : ℤ) * (c : ℤ) = (m : ℤ) ^ 2 + (D : ℤ) := by
        rw [Int.natAbs_sq]; exact hac_eq
      have hN : a * c = m ^ 2 + D := by exact_mod_cast hZ
      simpa [sq] using hN
    have hac_lt_nat : a < c := by exact_mod_cast hac_lt
    have ha_sq : a * a < m * m + D := by nlinarith
    have hm21 : m ≤ 21 := by nlinarith
    have hm_ok : noUnambiguousAt D m = true := by
      by_cases hm7 : m ≤ 7
      · exact List.all_eq_true.mp h1 m (List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩)
      · by_cases hm14 : m ≤ 14
        · exact List.all_eq_true.mp h2 m (List.mem_range'.mpr ⟨m - 8, by omega, by omega⟩)
        · exact List.all_eq_true.mp h3 m (List.mem_range'.mpr ⟨m - 15, by omega, by omega⟩)
    have ha_hi : a < 2 * m + 1 + 35 := by nlinarith
    have hall := List.all_eq_true.mp hm_ok a
      (List.mem_range'.mpr ⟨a - (2 * m + 1), by omega, by omega⟩)
    have hmod0 : (m * m + D) % a = 0 := by rw [← hac_nat, Nat.mul_mod_right]
    have hdiv_c : (m * m + D) / a = c := by rw [← hac_nat, Nat.mul_div_right c (by omega)]
    have hgcd1 : Nat.gcd a (Nat.gcd (2 * m) c) = 1 := by
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      have hbc : Int.gcd (2 * k) (c : ℤ) = Nat.gcd (2 * m) c := by
        rw [Int.gcd, Int.natAbs_mul, h2, Int.natAbs_natCast]
      rwa [Int.gcd, Int.natAbs_natCast, hbc, Int.natAbs_natCast] at hprim
    simp [ha_sq, hmod0, hdiv_c, hgcd1] at hall
  · have hodd : 4 * (k * k + k - a * c + (D : ℤ)) + 1 = 0 := by nlinarith
    omega

private lemma squarefree_of_range_check {D : ℕ} (hD : 0 < D) (hD_le : D ≤ 1365)
    (h : (List.range' 2 35).all (fun k ↦ !(D % (k * k) == 0)) = true) : Squarefree D := by
  intro r hr
  by_cases hr1 : r ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with rfl | rfl
    · rw [zero_mul, zero_dvd_iff] at hr; omega
    · exact isUnit_one
  · exfalso
    have hp : r.minFac.Prime := Nat.minFac_prime (by omega)
    have hp2 : 2 ≤ r.minFac := hp.two_le
    have hp_dvd : r.minFac * r.minFac ∣ D :=
      dvd_trans (mul_dvd_mul (Nat.minFac_dvd r) (Nat.minFac_dvd r)) hr
    have hp_le : r.minFac * r.minFac ≤ D := Nat.le_of_dvd hD hp_dvd
    have hp36 : r.minFac ≤ 36 := by nlinarith
    have hall := List.all_eq_true.mp h r.minFac
      (List.mem_range'.mpr ⟨r.minFac - 2, by omega, by omega⟩)
    simp [Nat.mod_eq_zero_of_dvd hp_dvd] at hall

/-- In the 35-element list `paperConvenientDList`, `D = 8` belongs to the list while failing both
`Squarefree 8` and `8 % 4 ∈ {1, 2}`, whereas removing `8` yields `squarefreeConvenientDList`. -/
theorem eight_mem_paperConvenientDList_not_squarefree :
    8 ∈ paperConvenientDList ∧ paperConvenientDList.erase 8 = squarefreeConvenientDList ∧
      ¬ Squarefree (8 : ℕ) ∧ (8 : ℕ) % 4 ≠ 1 ∧ (8 : ℕ) % 4 ≠ 2 :=
  ⟨by decide, by decide, fun hsf ↦ absurd (Nat.isUnit_iff.mp (hsf 2 ⟨2, rfl⟩)) (by decide),
    by decide, by decide⟩

/-- Every `D` in `paperConvenientDList` is strictly positive. -/
theorem pos_of_mem_paperConvenientDList {D : ℕ} (hD : D ∈ paperConvenientDList) : 0 < D := by
  simp only [paperConvenientDList, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every `D` in the 35-element `paperConvenientDList` is an Euler convenient number:
`Pic(O_{-4D})` has exponent dividing `2`. -/
theorem forall_paperConvenientDList_pic_sq_eq_one (D : ℕ) [NeZero D]
    (hD : D ∈ paperConvenientDList) :
    ∀ x : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ) (by omega)), x ^ 2 = 1 := by
  refine (BinaryQuadraticForm.forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms
    (4 * D) (by omega)).mpr ?_
  have hpos := pos_of_mem_paperConvenientDList hD
  have hchecks : D ≤ 1365 ∧ (List.range' 1 7).all (noUnambiguousAt D) = true ∧
      (List.range' 8 7).all (noUnambiguousAt D) = true ∧
      (List.range' 15 7).all (noUnambiguousAt D) = true := by
    simp only [paperConvenientDList, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, by decide, by decide, by decide⟩
  exact forall_ambiguous_of_noUnambiguousAt hpos hchecks.1 hchecks.2.1 hchecks.2.2.1 hchecks.2.2.2

/-- Every `D` in the 34-element `squarefreeConvenientDList` is squarefree, congruent to
`1` or `2` modulo `4`, and has elementary `2`-abelian ideal class group `Cl(𝓞 ℚ(√(-D)))`. -/
theorem forall_squarefreeConvenientDList_hypotheses (D : ℕ) [NeZero D]
    (hD : D ∈ squarefreeConvenientDList) :
    Squarefree D ∧ (D % 4 = 1 ∨ D % 4 = 2) ∧
      ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1 := by
  have hmem_paper : D ∈ paperConvenientDList :=
    List.mem_of_mem_erase (eight_mem_paperConvenientDList_not_squarefree.2.1.symm ▸ hD)
  have hpic := forall_paperConvenientDList_pic_sq_eq_one D hmem_paper
  have hsf_mod : Squarefree D ∧ (D % 4 = 1 ∨ D % 4 = 2) := by
    have mk_sf : ∀ d : ℕ, 0 < d → d ≤ 1365 →
        (List.range' 2 35).all (fun k ↦ !(d % (k * k) == 0)) = true →
        (d % 4 = 1 ∨ d % 4 = 2) → Squarefree d ∧ (d % 4 = 1 ∨ d % 4 = 2) :=
      fun d hd hle hs hm ↦ ⟨squarefree_of_range_check hd hle hs, hm⟩
    simp only [squarefreeConvenientDList, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact mk_sf _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨e⟩ := QuadraticAlgebra.nonempty_classGroup_mulEquiv_pic_four_mul
    D hsf_mod.1 hsf_mod.2
  exact ⟨hsf_mod.1, hsf_mod.2, fun x ↦ e.injective (by rw [map_pow, map_one]; exact hpic (e x))⟩

private lemma mod_four_no_odd_pell_two {x y z : ℕ} (hy : y % 2 = 1) :
    x ^ 2 + 2 * y ^ 2 ≠ z ^ 2 := by
  intro heq
  have hz4 : ∀ u v w : ZMod 4, (v = 1 ∨ v = 3) → u ^ 2 + 2 * v ^ 2 ≠ w ^ 2 := by decide
  have hy4 : (y : ZMod 4) = 1 ∨ (y : ZMod 4) = 3 := by
    have h4 : y % 4 = 1 ∨ y % 4 = 3 := by omega
    rcases h4 with h1 | h3
    · left; rw [← ZMod.natCast_mod y 4, h1]; rfl
    · right; rw [← ZMod.natCast_mod y 4, h3]; rfl
  exact hz4 x y z hy4 (by simpa using congrArg (Nat.cast : ℕ → ZMod 4) heq)

private lemma isNormalizedPellSolution_eight_iff_two {a b c : ℕ} :
    IsNormalizedPellSolution 8 a b c ↔ IsNormalizedPellSolution 2 a (2 * b) c := by
  rw [isNormalizedPellSolution_iff, isNormalizedPellSolution_iff]
  have hsq_eq : a ^ 2 + 8 * b ^ 2 = a ^ 2 + 2 * (2 * b) ^ 2 := by ring
  refine ⟨fun ⟨ha, hb, hc, heq, hgcd⟩ ↦ ?_, fun ⟨ha, _, hc, heq2, hgcd2⟩ ↦ ?_⟩
  · have heq2 : a ^ 2 + 2 * (2 * b) ^ 2 = c ^ 2 := hsq_eq ▸ heq
    have hcop : Nat.Coprime a b := (gcd_eq_one_iff_coprime_of_sq_add_mul_sq heq).mp hgcd
    refine ⟨ha, by omega, hc, heq2, (gcd_eq_one_iff_coprime_of_sq_add_mul_sq heq2).mpr ?_⟩
    rw [mul_comm 2 b]
    refine hcop.mul_right (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr ?_).symm
    rintro ⟨a₁, rfl⟩
    have hc2 : 2 ∣ c ^ 2 := ⟨2 * a₁ ^ 2 + 4 * b ^ 2, by nlinarith⟩
    obtain ⟨c₁, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow hc2
    have hb_odd : b % 2 = 1 := by
      by_contra hbe
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
        (dvd_mul_right 2 a₁) ⟨b / 2, by omega⟩ hcop
    exact mod_four_no_odd_pell_two hb_odd (by nlinarith : a₁ ^ 2 + 2 * b ^ 2 = c₁ ^ 2)
  · have heq : a ^ 2 + 8 * b ^ 2 = c ^ 2 := hsq_eq.symm ▸ heq2
    exact ⟨ha, by omega, hc, heq, (gcd_eq_one_iff_coprime_of_sq_add_mul_sq heq).mpr
      (Nat.Coprime.coprime_mul_left_right
        ((gcd_eq_one_iff_coprime_of_sq_add_mul_sq heq2).mp hgcd2))⟩

private lemma even_of_isNormalizedPellSolution_two {a b₀ c : ℕ}
    (h : IsNormalizedPellSolution 2 a b₀ c) : 2 ∣ b₀ := by
  by_contra hnb
  exact mod_four_no_odd_pell_two (by omega) h.2.2.2.1

/-- Although `8` is not squarefree, doubling `b` gives a bijection between
`normalizedPellSolutions 8 c` and `normalizedPellSolutions 2 c`, so the `2 ^ (ω(c) - 1)` counting
formula continues to hold verbatim at `D = 8`. -/
theorem card_normalizedPellSolutions_eight {c : ℕ} (hc : 0 < c)
    [Decidable (∀ p ∈ c.primeFactors, IsSplitOddPrime 8 p)] :
    (normalizedPellSolutions 8 c).card =
      if c = 1 then 0
      else if ∀ p ∈ c.primeFactors, IsSplitOddPrime 8 p then 2 ^ (c.primeFactors.card - 1)
      else 0 := by
  classical
  have hbij : normalizedPellSolutions 8 c ≃ normalizedPellSolutions 2 c :=
    { toFun := fun p ↦ ⟨(p.1.1, 2 * p.1.2), (mem_normalizedPellSolutions (by decide)).mpr
        (isNormalizedPellSolution_eight_iff_two.mp
          ((mem_normalizedPellSolutions (by decide)).mp p.2))⟩
      invFun := fun q ↦ ⟨(q.1.1, q.1.2 / 2), by
        have hq := (mem_normalizedPellSolutions (by decide)).mp q.2
        obtain ⟨b, hb⟩ := even_of_isNormalizedPellSolution_two hq
        rw [mem_normalizedPellSolutions (by decide), hb, Nat.mul_div_right b (by decide),
          isNormalizedPellSolution_eight_iff_two, ← hb]
        exact hq⟩
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by
        obtain ⟨b, hb⟩ := even_of_isNormalizedPellSolution_two
          ((mem_normalizedPellSolutions (by decide)).mp q.2)
        ext
        · rfl
        · dsimp only; rw [hb, Nat.mul_div_right b (by decide)] }
  have hcard_eq : (normalizedPellSolutions 8 c).card = (normalizedPellSolutions 2 c).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr hbij
  have hsplit_iff : ∀ p : ℕ, IsSplitOddPrime 8 p ↔ IsSplitOddPrime 2 p := fun p ↦ by
    rw [isSplitOddPrime_iff, isSplitOddPrime_iff]
    refine and_congr_right fun hp ↦ and_congr_right fun hp2 ↦ ?_
    have : Fact p.Prime := ⟨hp⟩
    have h2_nz : ((2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hd
      have hdp : p ∣ 2 := Int.ofNat_dvd.mp (show (p : ℤ) ∣ ((2 : ℕ) : ℤ) from hd)
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdp |>.resolve_left hp.ne_one)
    rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym,
      show (-(8 : ℕ) : ℤ) = (2 : ℤ) ^ 2 * (-(2 : ℕ) : ℤ) by norm_num,
      legendreSym.mul, legendreSym.sq_one' p h2_nz, one_mul]
  obtain ⟨hsf2, hmod2, hCl2⟩ := forall_squarefreeConvenientDList_hypotheses 2 (by decide)
  rw [hcard_eq, card_normalizedPellSolutions_of_one_lt (by decide) hsf2 hmod2 hCl2 hc]
  by_cases hc1 : c = 1
  · simp [hc1]
  · simp only [hc1, ↓reduceIte]
    have hall_iff : (∀ p ∈ c.primeFactors, IsSplitOddPrime 8 p) ↔
        (∀ p ∈ c.primeFactors, IsSplitOddPrime 2 p) := forall₂_congr fun p _ ↦ hsplit_iff p
    by_cases h8 : ∀ p ∈ c.primeFactors, IsSplitOddPrime 8 p
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h8 h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hall_iff.mp h8) h]
    · have h2 : ¬ ∀ p ∈ c.primeFactors, IsSplitOddPrime 2 p := fun h ↦ h8 (hall_iff.mpr h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h8,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2]

end ConvenientList

end Papers.arxiv_2203_16709
