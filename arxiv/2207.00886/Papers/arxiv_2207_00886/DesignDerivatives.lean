module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassil Yorgov, "Derivatives of Complete
   Weight Enumerators and New Balance Principle of Binary Self-Dual Codes", arXiv:2207.00886
   (v1), https://arxiv.org/abs/2207.00886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00886.Derivatives
public import Papers.arxiv_2207_00886.ExtremalDesigns

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate Weight Distributions and 5-Design Derivatives of Length 24, 48, and 72 Self-Dual Codes

This module formalizes Sections 4.2, 4.3, and 4.4 of Vassil Yorgov, *Derivatives of Complete
Weight Enumerators and New Balance Principle of Binary Self-Dual Codes* (`arXiv:2207.00886v1`):

1. **The Extended Binary Golay Code of Length $24$**:
   the exact coordinate weight distribution table `golay24CoordWeightDist` ($A_{k, 0}$ and
   $A_{k, 1}$ for $k \in \{0, 8, 12, 16, 24\}$), the theorem that every $[24, 12, 8]$ binary
   self-dual code (and in particular `TauCeti.BinaryGolay.code`) has coordinate weight
   distribution `golay24CoordWeightDist` at every coordinate $t \in \mathrm{Fin}\, 24$, verification
   of the balance principle equation on `golay24CoordWeightDist`, the explicit $19$-th derivative
   $W_{<19>}$ (both by suffix Hamming weight `golay24Derivative19ByWeight` and as the $32$-entry
   lexicographic vector `golay24Derivative19Lex`), and the eigenspace equation
   $W_{<19>} K^{[5]} = W_{<19>}$.
2. **The Extended Quadratic Residue Code of Length $48$**:
   the explicit $43$-rd derivative $W_{<43>}$ (both by suffix Hamming weight
   `qr48Derivative43ByWeight` and as the $32$-entry lexicographic vector `qr48Derivative43Lex`),
   the theorem that every $[48, 24, 12]$ binary self-dual code (and in particular the concrete
   extended quadratic residue code `extendedQR48Code`) has $43$-rd complete weight enumerator
   derivative given by `qr48Derivative43ByWeight` (and `qr48Derivative43Lex`), and the
   unconditional eigenspace identity $W_{<43>} K^{[5]} = W_{<43>}$.
3. **The Putative $[72, 36, 16]$ Binary Self-Dual Code and Derivative Chains**:
   the explicit $67$-th derivative $W_{<67>}$ (both by suffix Hamming weight
   `putative72Derivative67ByWeight` and as the $32$-entry lexicographic vector
   `putative72Derivative67Lex`), the theorem that every $[72, 36, 16]$ binary self-dual code has
   $67$-th complete weight enumerator derivative given by `putative72Derivative67ByWeight` (and
   `putative72Derivative67Lex`), the unconditional eigenspace identity
   $W_{<67>} K^{[5]} = W_{<67>}$, and the equivalence between a binary self-dual code of length $72$
   and a chain of derivatives $W_{<67>}, \dots, W_{<0>}$ ending in a nontrivial $(0, 1)$-vector
   $W_{<0>} \in \mathrm{eigenspaceOneK}\, 72$.

## Main declarations

* `Papers.arxiv_2207_00886.golay24CoordWeightDist`,
  `Papers.arxiv_2207_00886.golay24CoordWeightDist_zero_add_one`,
  `Papers.arxiv_2207_00886.golay24CoordWeightDist_balance_eq`,
  `Papers.arxiv_2207_00886.golay24CoordWeightDist_balance_eq_top`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_eq_golay24CoordWeightDist`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_binaryGolay_code`.
* `Papers.arxiv_2207_00886.golay24Derivative19ByWeight`,
  `Papers.arxiv_2207_00886.golay24Derivative19Lex`,
  `Papers.arxiv_2207_00886.golay24Derivative19Lex_eq_byWeight`,
  `Papers.arxiv_2207_00886.cweDerivative_nineteen_eq_golay24Derivative19ByWeight`,
  `Papers.arxiv_2207_00886.cweDerivative_nineteen_eq_golay24Derivative19Lex`,
  `Papers.arxiv_2207_00886.cweDerivative_nineteen_binaryGolay_code`,
  `Papers.arxiv_2207_00886.cweDerivative_nineteen_binaryGolay_code_lex`,
  `Papers.arxiv_2207_00886.golay24Derivative19_vecMul_kroneckerPow_matrixK`.
* `Papers.arxiv_2207_00886.qr48Derivative43ByWeight`,
  `Papers.arxiv_2207_00886.qr48Derivative43Lex`,
  `Papers.arxiv_2207_00886.qr48Derivative43Lex_eq_byWeight`,
  `Papers.arxiv_2207_00886.cweDerivative_fortyThree_eq_qr48Derivative43ByWeight`,
  `Papers.arxiv_2207_00886.cweDerivative_fortyThree_eq_qr48Derivative43Lex`,
  `Papers.arxiv_2207_00886.cweDerivative_fortyThree_extendedQR48Code`,
  `Papers.arxiv_2207_00886.cweDerivative_fortyThree_extendedQR48Code_lex`,
  `Papers.arxiv_2207_00886.qr48Derivative43_vecMul_kroneckerPow_matrixK`.
* `Papers.arxiv_2207_00886.putative72Derivative67ByWeight`,
  `Papers.arxiv_2207_00886.putative72Derivative67Lex`,
  `Papers.arxiv_2207_00886.putative72Derivative67Lex_eq_byWeight`,
  `Papers.arxiv_2207_00886.cweDerivative_sixtySeven_eq_putative72Derivative67ByWeight`,
  `Papers.arxiv_2207_00886.cweDerivative_sixtySeven_eq_putative72Derivative67Lex`,
  `Papers.arxiv_2207_00886.putative72Derivative67_vecMul_kroneckerPow_matrixK`,
  `Papers.arxiv_2207_00886.exists_derivative_chain_of_putative72Code`,
  `Papers.arxiv_2207_00886.exists_selfDualCode_of_derivative_chain`.

## Source correspondence

* Section 4.2 (`main.tex`, lines 399–451):
  `golay24CoordWeightDist`, `coordWeightDistribution_eq_golay24CoordWeightDist`,
  `coordWeightDistribution_binaryGolay_code`, `golay24CoordWeightDist_balance_eq`,
  `golay24CoordWeightDist_balance_eq_top`, `golay24Derivative19ByWeight`,
  `golay24Derivative19Lex`, `golay24Derivative19Lex_eq_byWeight`,
  `cweDerivative_nineteen_eq_golay24Derivative19ByWeight`,
  `cweDerivative_nineteen_eq_golay24Derivative19Lex`,
  `cweDerivative_nineteen_binaryGolay_code`, `cweDerivative_nineteen_binaryGolay_code_lex`,
  `golay24Derivative19_vecMul_kroneckerPow_matrixK`.
* Section 4.3 (`main.tex`, lines 452–522):
  `qr48Derivative43ByWeight`, `qr48Derivative43Lex`, `qr48Derivative43Lex_eq_byWeight`,
  `cweDerivative_fortyThree_eq_qr48Derivative43ByWeight`,
  `cweDerivative_fortyThree_eq_qr48Derivative43Lex`,
  `cweDerivative_fortyThree_extendedQR48Code`, `cweDerivative_fortyThree_extendedQR48Code_lex`,
  `qr48Derivative43_vecMul_kroneckerPow_matrixK`.
* Section 4.4 (`main.tex`, lines 523–612):
  `putative72Derivative67ByWeight`, `putative72Derivative67Lex`,
  `putative72Derivative67Lex_eq_byWeight`,
  `cweDerivative_sixtySeven_eq_putative72Derivative67ByWeight`,
  `cweDerivative_sixtySeven_eq_putative72Derivative67Lex`,
  `putative72Derivative67_vecMul_kroneckerPow_matrixK`,
  `exists_derivative_chain_of_putative72Code`,
  `exists_selfDualCode_of_derivative_chain`.
-/

@[expose] public section

namespace Papers.arxiv_2207_00886

open Finset Function Matrix Module TauCeti
open scoped QuadraticAlgebra

/-! ### 1. The Extended Binary Golay Code of Length 24 -/

/-- The coordinate-refined weight distribution $A_{k, \delta}$ of the $[24, 12, 8]$ extended binary
Golay code:
for $\delta = 0$, $A_{0, 0} = 1$, $A_{8, 0} = 506$, $A_{12, 0} = \frac{2576}{2} = 1288$,
$A_{16, 0} = 759 - 506 = 253$, and $0$ otherwise;
for $\delta = 1$, $A_{8, 1} = 759 - 506 = 253$, $A_{12, 1} = \frac{2576}{2} = 1288$,
$A_{16, 1} = 506$, $A_{24, 1} = 1$, and $0$ otherwise. -/
def golay24CoordWeightDist (k : ℕ) (δ : ZMod 2) : ℕ :=
  if δ = 0 then
    (if k = 0 then 1
     else if k = 8 then 506
     else if k = 12 then 1288
     else if k = 16 then 253
     else 0)
  else
    (if k = 8 then 253
     else if k = 12 then 1288
     else if k = 16 then 506
     else if k = 24 then 1
     else 0)

/-- Definitional expansion of `golay24CoordWeightDist`. -/
theorem golay24CoordWeightDist_def (k : ℕ) (δ : ZMod 2) :
    golay24CoordWeightDist k δ =
      if δ = 0 then
        (if k = 0 then 1
         else if k = 8 then 506
         else if k = 12 then 1288
         else if k = 16 then 253
         else 0)
      else
        (if k = 8 then 253
         else if k = 12 then 1288
         else if k = 16 then 506
         else if k = 24 then 1
         else 0) := rfl

/-- Partition identity $A_{k, 0} + A_{k, 1} = A_k$ for `golay24CoordWeightDist` and
`golay24WeightDist`. -/
theorem golay24CoordWeightDist_zero_add_one (k : ℕ) :
    golay24CoordWeightDist k 0 + golay24CoordWeightDist k 1 = golay24WeightDist k := by
  unfold golay24CoordWeightDist
  change _ =
    if k = 0 ∨ k = 24 then 1
    else if k = 8 ∨ k = 16 then 759
    else if k = 12 then 2576
    else 0
  have h10 : ¬ (1 : ZMod 2) = 0 := by decide
  simp only [↓reduceIte, h10]
  split_ifs <;> omega

/-- The coordinate weight distribution values `golay24CoordWeightDist` of the $[24, 12, 8]$ Golay
code satisfy the first balance equation
$\sum_{k=0}^{24} A_{k, 1} \rho^{k-1} = \sum_{k=0}^{24} A_{k, 0} \rho^{k+1}$. -/
theorem golay24CoordWeightDist_balance_eq :
    ∑ k ∈ Finset.range 25,
        (golay24CoordWeightDist k 1 : QSqrt2) * rho ^ ((k : ℤ) - 1) =
      ∑ k ∈ Finset.range 25,
        (golay24CoordWeightDist k 0 : QSqrt2) * rho ^ (k + 1) := by
  decide +kernel

/-- The coordinate weight distribution values `golay24CoordWeightDist` of the $[24, 12, 8]$ Golay
code satisfy the second balance equation
$\sum_{k=0}^{24} A_{k, 1} \rho^{k-1} = \frac{1 + \rho}{4} \sum_{k=0}^{24} A_k \rho^k$. -/
theorem golay24CoordWeightDist_balance_eq_top :
    ∑ k ∈ Finset.range 25,
        (golay24CoordWeightDist k 1 : QSqrt2) * rho ^ ((k : ℤ) - 1) =
      ((1 + rho) / 4) *
        ∑ k ∈ Finset.range 25, (golay24WeightDist k : QSqrt2) * rho ^ k := by
  decide +kernel

private theorem golay24_balance_coeff_ne_zero :
    (rho ^ ((16 : ℤ) - 1) - rho ^ ((8 : ℤ) - 1) - (rho ^ (8 + 1) - rho ^ (16 + 1)) : QSqrt2) ≠
      0 := by
  decide +kernel

/-- For any $[24, 12, 8]$ binary self-dual code $C$, every coordinate position
$t \in \mathrm{Fin}\, 24$, every weight $k \in \mathbb{N}$, and every
$\delta \in \mathrm{ZMod}\, 2$, the coordinate weight distribution $A_{k, \delta}$ of $C$ equals
`golay24CoordWeightDist k δ`. -/
theorem coordWeightDistribution_eq_golay24CoordWeightDist
    (C : TauCeti.LinearCode (ZMod 2) (Fin 24)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (t : Fin 24) (k : ℕ) (δ : ZMod 2) :
    coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t k δ =
      golay24CoordWeightDist k δ := by
  have hsum (m : ℕ) :
      coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t m 0 +
        coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t m 1 =
      golay24WeightDist m := by
    rw [coordWeightDistribution_zero_add_one,
      weightDistribution_eq_golay24WeightDist C hC hd m]
  have hcompl {m : ℕ} (hm : m ≤ 24) :
      coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t (24 - m) 1 =
        coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t m 0 :=
    coordWeightDistribution_sub_one_eq_zero hC t hm
  have h00 : coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 0 0 = 1 :=
    coordWeightDistribution_zero_zero C.zero_mem t
  have h01 : coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 0 1 = 0 :=
    coordWeightDistribution_zero_one (C : Set (Fin 24 → ZMod 2)) t
  have h24_1 : coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 24 1 = 1 := by
    simpa [h00] using hcompl (m := 0) (by decide)
  have h24_0 : coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 24 0 = 0 := by
    have h24 := hsum 24
    change _ + _ = 1 at h24
    omega
  have h12_eq :
      coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 12 1 =
        coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 12 0 :=
    hcompl (m := 12) (by decide)
  have h12_0 : coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 12 0 = 1288 := by
    have h12 := hsum 12
    change _ + _ = 2576 at h12
    omega
  have h12_1 : coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 12 1 = 1288 := by
    omega
  have h16_1 :
      coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 16 1 =
        coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 8 0 :=
    hcompl (m := 8) (by decide)
  have h8_sum :
      coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 8 0 +
        coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 8 1 = 759 :=
    hsum 8
  have h16_sum :
      coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 16 0 +
        coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 16 1 = 759 :=
    hsum 16
  have hother {m : ℕ} (hm8 : m ≠ 8) (hm16 : m ≠ 16) (b : ZMod 2) :
      coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t m b =
        golay24CoordWeightDist m b := by
    have hb : b = 0 ∨ b = 1 := by revert b; decide
    by_cases hm0 : m = 0
    · subst hm0; rcases hb with rfl | rfl <;> [exact h00; exact h01]
    · by_cases hm12 : m = 12
      · subst hm12; rcases hb with rfl | rfl <;> [exact h12_0; exact h12_1]
      · by_cases hm24 : m = 24
        · subst hm24; rcases hb with rfl | rfl <;> [exact h24_0; exact h24_1]
        · have hgw0 (c : ZMod 2) : golay24CoordWeightDist m c = 0 := by
            unfold golay24CoordWeightDist; split_ifs <;> omega
          have hm_sum := hsum m
          rw [← golay24CoordWeightDist_zero_add_one m, hgw0 0, hgw0 1] at hm_sum
          rw [hgw0 b]
          rcases hb with rfl | rfl <;> omega
  set y : ℕ := coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 8 0
  have h8_1_q :
      (coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 8 1 : QSqrt2) =
        759 - (y : QSqrt2) := by
    have hy : (y : QSqrt2) + (coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 8 1 : QSqrt2) =
        759 := by exact_mod_cast h8_sum
    linear_combination hy
  have h16_0_q :
      (coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 16 0 : QSqrt2) =
        759 - (y : QSqrt2) := by
    have hy :
        (coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 16 0 : QSqrt2) + (y : QSqrt2) =
          759 := by
      rw [← h16_1]
      exact_mod_cast h16_sum
    linear_combination hy
  have hterm1 (m : ℕ) :
      (coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t m 1 : QSqrt2) *
          rho ^ ((m : ℤ) - 1) -
        (golay24CoordWeightDist m 1 : QSqrt2) * rho ^ ((m : ℤ) - 1) =
      if m = 8 then -((y : QSqrt2) - 506) * rho ^ ((8 : ℤ) - 1)
      else if m = 16 then ((y : QSqrt2) - 506) * rho ^ ((16 : ℤ) - 1)
      else 0 := by
    by_cases hm8 : m = 8
    · subst hm8
      rw [h8_1_q, show (golay24CoordWeightDist 8 1 : QSqrt2) = 253 from rfl]
      simp; ring
    · by_cases hm16 : m = 16
      · subst hm16
        rw [h16_1, show (golay24CoordWeightDist 16 1 : QSqrt2) = 506 from rfl]
        simp; ring
      · simp [hm8, hm16, hother hm8 hm16 1]
  have hterm0 (m : ℕ) :
      (coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t m 0 : QSqrt2) *
          rho ^ (m + 1) -
        (golay24CoordWeightDist m 0 : QSqrt2) * rho ^ (m + 1) =
      if m = 8 then ((y : QSqrt2) - 506) * rho ^ (8 + 1)
      else if m = 16 then -((y : QSqrt2) - 506) * rho ^ (16 + 1)
      else 0 := by
    by_cases hm8 : m = 8
    · subst hm8
      rw [show (golay24CoordWeightDist 8 0 : QSqrt2) = 506 from rfl]
      simp; ring
    · by_cases hm16 : m = 16
      · subst hm16
        rw [h16_0_q, show (golay24CoordWeightDist 16 0 : QSqrt2) = 253 from rfl]
        simp; ring
      · simp [hm8, hm16, hother hm8 hm16 0]
  have hbalC := balance_principle_one_eq_zero hC t
  have hbalG := golay24CoordWeightDist_balance_eq
  have hdiff :
      ∑ m ∈ Finset.range 25,
        ((coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t m 1 : QSqrt2) *
            rho ^ ((m : ℤ) - 1) -
          (golay24CoordWeightDist m 1 : QSqrt2) * rho ^ ((m : ℤ) - 1)) =
      ∑ m ∈ Finset.range 25,
        ((coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t m 0 : QSqrt2) *
            rho ^ (m + 1) -
          (golay24CoordWeightDist m 0 : QSqrt2) * rho ^ (m + 1)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hbalC, hbalG]
  simp_rw [hterm1, hterm0] at hdiff
  have hsum_ite (a b : QSqrt2) :
      (∑ m ∈ Finset.range 25, if m = 8 then a else if m = 16 then b else 0) = a + b := by
    rw [← Finset.add_sum_erase _ _ (by decide : 8 ∈ Finset.range 25)]
    rw [← Finset.add_sum_erase _ _ (by decide : 16 ∈ (Finset.range 25).erase 8)]
    simp only [↓reduceIte, show (16 : ℕ) ≠ 8 by decide]
    have hzero :
        ∑ x ∈ ((Finset.range 25).erase 8).erase 16,
          (if x = 8 then a else if x = 16 then b else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx16 : x ≠ 16 := (Finset.mem_erase.mp hx).1
      have hx8 : x ≠ 8 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx8, hx16]
    rw [hzero, add_zero]
  rw [hsum_ite, hsum_ite] at hdiff
  have hlin :
      ((y : QSqrt2) - 506) *
        (rho ^ ((16 : ℤ) - 1) - rho ^ ((8 : ℤ) - 1) - (rho ^ (8 + 1) - rho ^ (16 + 1))) = 0 := by
    linear_combination hdiff
  have hy_q : (y : QSqrt2) = (506 : ℕ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right golay24_balance_coeff_ne_zero)
  have hy : y = 506 := Nat.cast_inj.mp hy_q
  have hδ : δ = 0 ∨ δ = 1 := by revert δ; decide
  by_cases hk8 : k = 8
  · subst hk8
    rcases hδ with rfl | rfl
    · exact hy
    · change coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 8 1 = 253
      omega
  · by_cases hk16 : k = 16
    · subst hk16
      rcases hδ with rfl | rfl
      · change coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 16 0 = 253
        omega
      · change coordWeightDistribution (C : Set (Fin 24 → ZMod 2)) t 16 1 = 506
        omega
    · exact hother hk8 hk16 δ

/-- Specialization of `coordWeightDistribution_eq_golay24CoordWeightDist` to the concrete extended
binary Golay code `TauCeti.BinaryGolay.code`. -/
theorem coordWeightDistribution_binaryGolay_code (t : Fin 24) (k : ℕ) (δ : ZMod 2) :
    coordWeightDistribution (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2)) t k δ =
      golay24CoordWeightDist k δ :=
  coordWeightDistribution_eq_golay24CoordWeightDist TauCeti.BinaryGolay.code
    TauCeti.BinaryGolay.isSelfDual_code
    (fun _ hc hc0 ↦ TauCeti.BinaryGolay.eight_le_hammingNorm hc hc0) t k δ

/-- Value of the $19$-th derivative $W_{<19>}[v]$ of the $[24, 12, 8]$ extended binary Golay code
as a function of the suffix Hamming weight $j = \mathrm{wt}(v) \in \{0, 1, 2, 3, 4, 5\}$. -/
def golay24Derivative19ByWeight (j : ℕ) : QSqrt2 :=
  match j with
  | 0 => (-1167936 : QSqrt2) * rho + 483776
  | 1 => (1202240 : QSqrt2) * rho - 497984
  | 2 => (-1180608 : QSqrt2) * rho + 489024
  | 3 => (1023936 : QSqrt2) * rho - 424128
  | 4 => (-750144 : QSqrt2) * rho + 310720
  | 5 => (7081024 : QSqrt2) * rho - 2933056
  | _ => 0

/-- The $32$-entry lexicographic table of the $19$-th derivative $W_{<19>}$ of the $[24, 12, 8]$
extended binary Golay code. -/
def golay24Derivative19Lex (i : Fin 32) : QSqrt2 :=
  ![(-1167936 : QSqrt2) * rho + 483776, (1202240 : QSqrt2) * rho - 497984,
    (1202240 : QSqrt2) * rho - 497984, (-1180608 : QSqrt2) * rho + 489024,
    (1202240 : QSqrt2) * rho - 497984, (-1180608 : QSqrt2) * rho + 489024,
    (-1180608 : QSqrt2) * rho + 489024, (1023936 : QSqrt2) * rho - 424128,
    (1202240 : QSqrt2) * rho - 497984, (-1180608 : QSqrt2) * rho + 489024,
    (-1180608 : QSqrt2) * rho + 489024, (1023936 : QSqrt2) * rho - 424128,
    (-1180608 : QSqrt2) * rho + 489024, (1023936 : QSqrt2) * rho - 424128,
    (1023936 : QSqrt2) * rho - 424128, (-750144 : QSqrt2) * rho + 310720,
    (1202240 : QSqrt2) * rho - 497984, (-1180608 : QSqrt2) * rho + 489024,
    (-1180608 : QSqrt2) * rho + 489024, (1023936 : QSqrt2) * rho - 424128,
    (-1180608 : QSqrt2) * rho + 489024, (1023936 : QSqrt2) * rho - 424128,
    (1023936 : QSqrt2) * rho - 424128, (-750144 : QSqrt2) * rho + 310720,
    (-1180608 : QSqrt2) * rho + 489024, (1023936 : QSqrt2) * rho - 424128,
    (1023936 : QSqrt2) * rho - 424128, (-750144 : QSqrt2) * rho + 310720,
    (1023936 : QSqrt2) * rho - 424128, (-750144 : QSqrt2) * rho + 310720,
    (-750144 : QSqrt2) * rho + 310720, (7081024 : QSqrt2) * rho - 2933056] i

/-- Consistency of the $32$-entry lexicographic table `golay24Derivative19Lex` with
`golay24Derivative19ByWeight` under `bitVecLexEquiv 5`. -/
theorem golay24Derivative19Lex_eq_byWeight (i : Fin 32) :
    golay24Derivative19Lex i =
      golay24Derivative19ByWeight (hammingNorm (bitVecLexEquiv 5 i)) := by
  revert i
  decide +kernel

private theorem sum_golay24_suffix_rho_pow (s : Fin 6) :
    ∑ b ∈ Finset.range 20,
        ((golay24WeightDist (b + s.1) * (19 : ℕ).choose b /
          (24 : ℕ).choose (b + s.1) : ℕ) : QSqrt2) * rho ^ b =
      golay24Derivative19ByWeight s.1 := by
  revert s
  decide +kernel

/-- For any $[24, 12, 8]$ binary self-dual code $C$ and every suffix word
$v \in F^{24-19}$, the $19$-th derivative $W_{<19>}[v]$ equals
`golay24Derivative19ByWeight (hammingNorm v)`. -/
theorem cweDerivative_nineteen_eq_golay24Derivative19ByWeight
    (C : TauCeti.LinearCode (ZMod 2) (Fin 24)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (v : Fin (24 - 19) → ZMod 2) :
    cweDerivative (C : Set (Fin 24 → ZMod 2)) 19 (by decide) v =
      golay24Derivative19ByWeight (hammingNorm v) := by
  rw [cweDerivative_eq_sum_suffixWeightCount]
  have hv_lt : hammingNorm v < 6 := by
    have hle : hammingNorm v ≤ 24 - 19 := (Finset.card_le_univ _).trans (by simp)
    omega
  have hcongr :
      ∑ b ∈ Finset.range 20,
          (suffixWeightCount (C : Set (Fin 24 → ZMod 2)) (by decide : 19 ≤ 24) v b : QSqrt2) *
            rho ^ b =
        ∑ b ∈ Finset.range 20,
          ((golay24WeightDist (b + hammingNorm v) * (19 : ℕ).choose b /
            (24 : ℕ).choose (b + hammingNorm v) : ℕ) : QSqrt2) * rho ^ b := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [suffixWeightCount_eq_golay24WeightDist C hC hd v
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
  exact hcongr.trans (sum_golay24_suffix_rho_pow ⟨hammingNorm v, hv_lt⟩)

/-- Lexicographic form of `cweDerivative_nineteen_eq_golay24Derivative19ByWeight` indexed by
`i : Fin 32`. -/
theorem cweDerivative_nineteen_eq_golay24Derivative19Lex
    (C : TauCeti.LinearCode (ZMod 2) (Fin 24)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (i : Fin 32) :
    cweDerivative (C : Set (Fin 24 → ZMod 2)) 19 (by decide) (bitVecLexEquiv 5 i) =
      golay24Derivative19Lex i := by
  rw [cweDerivative_nineteen_eq_golay24Derivative19ByWeight C hC hd,
    golay24Derivative19Lex_eq_byWeight]

/-- Specialization of `cweDerivative_nineteen_eq_golay24Derivative19ByWeight` to the concrete
extended binary Golay code `TauCeti.BinaryGolay.code`. -/
theorem cweDerivative_nineteen_binaryGolay_code (v : Fin (24 - 19) → ZMod 2) :
    cweDerivative (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2)) 19 (by decide) v =
      golay24Derivative19ByWeight (hammingNorm v) :=
  cweDerivative_nineteen_eq_golay24Derivative19ByWeight TauCeti.BinaryGolay.code
    TauCeti.BinaryGolay.isSelfDual_code
    (fun _ hc hc0 ↦ TauCeti.BinaryGolay.eight_le_hammingNorm hc hc0) v

/-- Lexicographic specialization of `cweDerivative_nineteen_eq_golay24Derivative19Lex` to
`TauCeti.BinaryGolay.code`. -/
theorem cweDerivative_nineteen_binaryGolay_code_lex (i : Fin 32) :
    cweDerivative (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2)) 19 (by decide)
        (bitVecLexEquiv 5 i) =
      golay24Derivative19Lex i :=
  cweDerivative_nineteen_eq_golay24Derivative19Lex TauCeti.BinaryGolay.code
    TauCeti.BinaryGolay.isSelfDual_code
    (fun _ hc hc0 ↦ TauCeti.BinaryGolay.eight_le_hammingNorm hc hc0) i

/-- The $19$-th derivative vector $W_{<19>}$ of the $[24, 12, 8]$ Golay code satisfies the
eigenspace equation $W_{<19>} K^{[5]} = W_{<19>}$. -/
theorem golay24Derivative19_vecMul_kroneckerPow_matrixK :
    (fun v : Fin 5 → ZMod 2 ↦ golay24Derivative19ByWeight (hammingNorm v)) ᵥ*
        kroneckerPow matrixK 5 =
      fun v : Fin 5 → ZMod 2 ↦ golay24Derivative19ByWeight (hammingNorm v) := by
  have hfun :
      (fun v : Fin (24 - 19) → ZMod 2 ↦ golay24Derivative19ByWeight (hammingNorm v)) =
        cweDerivative (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2)) 19 (by decide) :=
    funext fun v ↦ (cweDerivative_nineteen_binaryGolay_code v).symm
  exact (congrArg (· ᵥ* kroneckerPow matrixK 5) hfun).trans
    ((cweDerivative_vecMul_kroneckerPow_matrixK
      TauCeti.BinaryGolay.isSelfDual_code 19 (by decide)).trans hfun.symm)

/-! ### 2. The Extended Quadratic Residue Code of Length 48 -/

/-- Value of the $43$-rd derivative $W_{<43>}[v]$ of a $[48, 24, 12]$ doubly-even self-dual binary
code (the extended quadratic residue code of length $48$) as a function of the suffix Hamming
weight $j = \mathrm{wt}(v) \in \{0, 1, 2, 3, 4, 5\}$. -/
def qr48Derivative43ByWeight (j : ℕ) : QSqrt2 :=
  match j with
  | 0 => (-1801295637184512 : QSqrt2) * rho + 746121082765312
  | 1 => (1799773991403520 : QSqrt2) * rho - 745490796445696
  | 2 => (-1787591301070848 : QSqrt2) * rho + 740444560883712
  | 3 => (1749670572392448 : QSqrt2) * rho - 724737280770048
  | 4 => (-1666630947373056 : QSqrt2) * rho + 690341141872640
  | 5 => (11704454583615488 : QSqrt2) * rho - 4848143828713472
  | _ => 0

/-- The $32$-entry lexicographic table of the $43$-rd derivative $W_{<43>}$ of the $[48, 24, 12]$
extended quadratic residue code. -/
def qr48Derivative43Lex (i : Fin 32) : QSqrt2 :=
  ![(-1801295637184512 : QSqrt2) * rho + 746121082765312,
    (1799773991403520 : QSqrt2) * rho - 745490796445696,
    (1799773991403520 : QSqrt2) * rho - 745490796445696,
    (-1787591301070848 : QSqrt2) * rho + 740444560883712,
    (1799773991403520 : QSqrt2) * rho - 745490796445696,
    (-1787591301070848 : QSqrt2) * rho + 740444560883712,
    (-1787591301070848 : QSqrt2) * rho + 740444560883712,
    (1749670572392448 : QSqrt2) * rho - 724737280770048,
    (1799773991403520 : QSqrt2) * rho - 745490796445696,
    (-1787591301070848 : QSqrt2) * rho + 740444560883712,
    (-1787591301070848 : QSqrt2) * rho + 740444560883712,
    (1749670572392448 : QSqrt2) * rho - 724737280770048,
    (-1787591301070848 : QSqrt2) * rho + 740444560883712,
    (1749670572392448 : QSqrt2) * rho - 724737280770048,
    (1749670572392448 : QSqrt2) * rho - 724737280770048,
    (-1666630947373056 : QSqrt2) * rho + 690341141872640,
    (1799773991403520 : QSqrt2) * rho - 745490796445696,
    (-1787591301070848 : QSqrt2) * rho + 740444560883712,
    (-1787591301070848 : QSqrt2) * rho + 740444560883712,
    (1749670572392448 : QSqrt2) * rho - 724737280770048,
    (-1787591301070848 : QSqrt2) * rho + 740444560883712,
    (1749670572392448 : QSqrt2) * rho - 724737280770048,
    (1749670572392448 : QSqrt2) * rho - 724737280770048,
    (-1666630947373056 : QSqrt2) * rho + 690341141872640,
    (-1787591301070848 : QSqrt2) * rho + 740444560883712,
    (1749670572392448 : QSqrt2) * rho - 724737280770048,
    (1749670572392448 : QSqrt2) * rho - 724737280770048,
    (-1666630947373056 : QSqrt2) * rho + 690341141872640,
    (1749670572392448 : QSqrt2) * rho - 724737280770048,
    (-1666630947373056 : QSqrt2) * rho + 690341141872640,
    (-1666630947373056 : QSqrt2) * rho + 690341141872640,
    (11704454583615488 : QSqrt2) * rho - 4848143828713472] i

/-- Consistency of the $32$-entry lexicographic table `qr48Derivative43Lex` with
`qr48Derivative43ByWeight` under `bitVecLexEquiv 5`. -/
theorem qr48Derivative43Lex_eq_byWeight (i : Fin 32) :
    qr48Derivative43Lex i =
      qr48Derivative43ByWeight (hammingNorm (bitVecLexEquiv 5 i)) := by
  revert i
  decide +kernel

private theorem sum_qr48_suffix_rho_pow (s : Fin 6) :
    ∑ b ∈ Finset.range 44,
        ((qr48WeightDist (b + s.1) * (43 : ℕ).choose b /
          (48 : ℕ).choose (b + s.1) : ℕ) : QSqrt2) * rho ^ b =
      qr48Derivative43ByWeight s.1 := by
  revert s
  decide +kernel

/-- For any $[48, 24, 12]$ binary self-dual code $C$ and every suffix word
$v \in F^{48-43}$, the $43$-rd derivative $W_{<43>}[v]$ equals
`qr48Derivative43ByWeight (hammingNorm v)`. -/
theorem cweDerivative_fortyThree_eq_qr48Derivative43ByWeight
    (C : TauCeti.LinearCode (ZMod 2) (Fin 48)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 12 ≤ hammingNorm c)
    (v : Fin (48 - 43) → ZMod 2) :
    cweDerivative (C : Set (Fin 48 → ZMod 2)) 43 (by decide) v =
      qr48Derivative43ByWeight (hammingNorm v) := by
  rw [cweDerivative_eq_sum_suffixWeightCount]
  have hv_lt : hammingNorm v < 6 := by
    have hle : hammingNorm v ≤ 48 - 43 := (Finset.card_le_univ _).trans (by simp)
    omega
  have hcongr :
      ∑ b ∈ Finset.range 44,
          (suffixWeightCount (C : Set (Fin 48 → ZMod 2)) (by decide : 43 ≤ 48) v b : QSqrt2) *
            rho ^ b =
        ∑ b ∈ Finset.range 44,
          ((qr48WeightDist (b + hammingNorm v) * (43 : ℕ).choose b /
            (48 : ℕ).choose (b + hammingNorm v) : ℕ) : QSqrt2) * rho ^ b := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [suffixWeightCount_eq_qr48WeightDist C hC hd v
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
  exact hcongr.trans (sum_qr48_suffix_rho_pow ⟨hammingNorm v, hv_lt⟩)

/-- Lexicographic form of `cweDerivative_fortyThree_eq_qr48Derivative43ByWeight` indexed by
`i : Fin 32`. -/
theorem cweDerivative_fortyThree_eq_qr48Derivative43Lex
    (C : TauCeti.LinearCode (ZMod 2) (Fin 48)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 12 ≤ hammingNorm c)
    (i : Fin 32) :
    cweDerivative (C : Set (Fin 48 → ZMod 2)) 43 (by decide) (bitVecLexEquiv 5 i) =
      qr48Derivative43Lex i := by
  rw [cweDerivative_fortyThree_eq_qr48Derivative43ByWeight C hC hd,
    qr48Derivative43Lex_eq_byWeight]

/-- Specialization of `cweDerivative_fortyThree_eq_qr48Derivative43ByWeight` to the concrete
$[48, 24, 12]$ extended quadratic residue code `extendedQR48Code`. -/
theorem cweDerivative_fortyThree_extendedQR48Code (v : Fin (48 - 43) → ZMod 2) :
    cweDerivative (extendedQR48Code : Set (Fin 48 → ZMod 2)) 43 (by decide) v =
      qr48Derivative43ByWeight (hammingNorm v) :=
  cweDerivative_fortyThree_eq_qr48Derivative43ByWeight extendedQR48Code
    isSelfDual_extendedQR48Code
    (fun _ hc hc0 ↦ twelve_le_hammingNorm_extendedQR48Code hc hc0) v

/-- Lexicographic specialization of `cweDerivative_fortyThree_eq_qr48Derivative43Lex` to
`extendedQR48Code`. -/
theorem cweDerivative_fortyThree_extendedQR48Code_lex (i : Fin 32) :
    cweDerivative (extendedQR48Code : Set (Fin 48 → ZMod 2)) 43 (by decide)
        (bitVecLexEquiv 5 i) =
      qr48Derivative43Lex i :=
  cweDerivative_fortyThree_eq_qr48Derivative43Lex extendedQR48Code
    isSelfDual_extendedQR48Code
    (fun _ hc hc0 ↦ twelve_le_hammingNorm_extendedQR48Code hc hc0) i

/-- The $43$-rd derivative vector $W_{<43>}$ of the $[48, 24, 12]$ extended quadratic residue code
satisfies the eigenspace equation $W_{<43>} K^{[5]} = W_{<43>}$. -/
theorem qr48Derivative43_vecMul_kroneckerPow_matrixK :
    (fun v : Fin 5 → ZMod 2 ↦ qr48Derivative43ByWeight (hammingNorm v)) ᵥ*
        kroneckerPow matrixK 5 =
      fun v : Fin 5 → ZMod 2 ↦ qr48Derivative43ByWeight (hammingNorm v) := by
  have hfun :
      (fun v : Fin (48 - 43) → ZMod 2 ↦ qr48Derivative43ByWeight (hammingNorm v)) =
        cweDerivative (extendedQR48Code : Set (Fin 48 → ZMod 2)) 43 (by decide) :=
    funext fun v ↦ (cweDerivative_fortyThree_extendedQR48Code v).symm
  exact (congrArg (· ᵥ* kroneckerPow matrixK 5) hfun).trans
    ((cweDerivative_vecMul_kroneckerPow_matrixK
      isSelfDual_extendedQR48Code 43 (by decide)).trans hfun.symm)

/-! ### 3. The Putative $[72, 36, 16]$ Binary Self-Dual Code and Derivative Chains -/

/-- Value of the $67$-th derivative $W_{<67>}[v]$ of a putative $[72, 36, 16]$ binary self-dual
code as a function of the suffix Hamming weight
$j = \mathrm{wt}(v) \in \{0, 1, 2, 3, 4, 5\}$. -/
def putative72Derivative67ByWeight (j : ℕ) : QSqrt2 :=
  match j with
  | 0 => (-2766052144192871265730560 : QSqrt2) * rho + 1145736312355867181711360
  | 1 => (2764814255733869297795072 : QSqrt2) * rho - 1145223562167443435552768
  | 2 => (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896
  | 3 => (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696
  | 4 => (-2713300183161139309314048 : QSqrt2) * rho + 1123885734654746797539328
  | 5 => (18297763639587213294960640 : QSqrt2) * rho - 7579181860614308846632960
  | _ => 0

/-- The $32$-entry lexicographic table of the $67$-th derivative $W_{<67>}$ of a putative
$[72, 36, 16]$ binary self-dual code. -/
def putative72Derivative67Lex (i : Fin 32) : QSqrt2 :=
  ![(-2766052144192871265730560 : QSqrt2) * rho + 1145736312355867181711360,
    (2764814255733869297795072 : QSqrt2) * rho - 1145223562167443435552768,
    (2764814255733869297795072 : QSqrt2) * rho - 1145223562167443435552768,
    (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896,
    (2764814255733869297795072 : QSqrt2) * rho - 1145223562167443435552768,
    (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896,
    (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896,
    (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696,
    (2764814255733869297795072 : QSqrt2) * rho - 1145223562167443435552768,
    (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896,
    (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896,
    (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696,
    (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896,
    (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696,
    (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696,
    (-2713300183161139309314048 : QSqrt2) * rho + 1123885734654746797539328,
    (2764814255733869297795072 : QSqrt2) * rho - 1145223562167443435552768,
    (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896,
    (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896,
    (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696,
    (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896,
    (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696,
    (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696,
    (-2713300183161139309314048 : QSqrt2) * rho + 1123885734654746797539328,
    (-2759776102730699957600256 : QSqrt2) * rho + 1143136690864219955920896,
    (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696,
    (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696,
    (-2713300183161139309314048 : QSqrt2) * rho + 1123885734654746797539328,
    (2745563299524396139413504 : QSqrt2) * rho - 1137249555016829104029696,
    (-2713300183161139309314048 : QSqrt2) * rho + 1123885734654746797539328,
    (-2713300183161139309314048 : QSqrt2) * rho + 1123885734654746797539328,
    (18297763639587213294960640 : QSqrt2) * rho - 7579181860614308846632960] i

/-- Consistency of the $32$-entry lexicographic table `putative72Derivative67Lex` with
`putative72Derivative67ByWeight` under `bitVecLexEquiv 5`. -/
theorem putative72Derivative67Lex_eq_byWeight (i : Fin 32) :
    putative72Derivative67Lex i =
      putative72Derivative67ByWeight (hammingNorm (bitVecLexEquiv 5 i)) := by
  revert i
  decide +kernel

private theorem sum_putative72_suffix_rho_pow (s : Fin 6) :
    ∑ b ∈ Finset.range 68,
        ((putative72WeightDist (b + s.1) * (67 : ℕ).choose b /
          (72 : ℕ).choose (b + s.1) : ℕ) : QSqrt2) * rho ^ b =
      putative72Derivative67ByWeight s.1 := by
  revert s
  decide +kernel

/-- For any $[72, 36, 16]$ binary self-dual code $C$ and every suffix word
$v \in F^{72-67}$, the $67$-th derivative $W_{<67>}[v]$ equals
`putative72Derivative67ByWeight (hammingNorm v)`. -/
theorem cweDerivative_sixtySeven_eq_putative72Derivative67ByWeight
    (C : TauCeti.LinearCode (ZMod 2) (Fin 72)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 16 ≤ hammingNorm c)
    (v : Fin (72 - 67) → ZMod 2) :
    cweDerivative (C : Set (Fin 72 → ZMod 2)) 67 (by decide) v =
      putative72Derivative67ByWeight (hammingNorm v) := by
  rw [cweDerivative_eq_sum_suffixWeightCount]
  have hv_lt : hammingNorm v < 6 := by
    have hle : hammingNorm v ≤ 72 - 67 := (Finset.card_le_univ _).trans (by simp)
    omega
  have hcongr :
      ∑ b ∈ Finset.range 68,
          (suffixWeightCount (C : Set (Fin 72 → ZMod 2)) (by decide : 67 ≤ 72) v b : QSqrt2) *
            rho ^ b =
        ∑ b ∈ Finset.range 68,
          ((putative72WeightDist (b + hammingNorm v) * (67 : ℕ).choose b /
            (72 : ℕ).choose (b + hammingNorm v) : ℕ) : QSqrt2) * rho ^ b := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [suffixWeightCount_eq_putative72WeightDist C hC hd v
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
  exact hcongr.trans (sum_putative72_suffix_rho_pow ⟨hammingNorm v, hv_lt⟩)

/-- Lexicographic form of `cweDerivative_sixtySeven_eq_putative72Derivative67ByWeight` indexed by
`i : Fin 32`. -/
theorem cweDerivative_sixtySeven_eq_putative72Derivative67Lex
    (C : TauCeti.LinearCode (ZMod 2) (Fin 72)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 16 ≤ hammingNorm c)
    (i : Fin 32) :
    cweDerivative (C : Set (Fin 72 → ZMod 2)) 67 (by decide) (bitVecLexEquiv 5 i) =
      putative72Derivative67Lex i := by
  rw [cweDerivative_sixtySeven_eq_putative72Derivative67ByWeight C hC hd,
    putative72Derivative67Lex_eq_byWeight]

/-- The $67$-th derivative vector $W_{<67>}$ of a putative $[72, 36, 16]$ binary self-dual
code satisfies the eigenspace equation $W_{<67>} K^{[5]} = W_{<67>}$. -/
theorem putative72Derivative67_vecMul_kroneckerPow_matrixK :
    (fun v : Fin 5 → ZMod 2 ↦ putative72Derivative67ByWeight (hammingNorm v)) ᵥ*
        kroneckerPow matrixK 5 =
      fun v : Fin 5 → ZMod 2 ↦ putative72Derivative67ByWeight (hammingNorm v) := by
  funext v
  revert v
  decide +kernel

/-- If a $[72, 36, 16]$ binary self-dual code $C$ exists, its derivatives
$W_{<t>} = \mathrm{cweDerivative}\, C\, t$ ($0 \le t \le 67$) form a chain starting at
$W_{<67>} = \mathrm{putative72Derivative67ByWeight} \circ \mathrm{wt}$ and ending at the nontrivial
$(0, 1)$-vector $W_{<0>} = W$, satisfying at every step $0 \le t < 67$ the recurrence
$W_{<t+1>}[v] = W_{<t>}[(0)v] + \rho W_{<t>}[(1)v]$, the second-half Galois symmetry
$W_{<t>}[(1)\overline{v}] = (-1)^{\mathrm{wt}(v)} \rho^t \Phi(W_{<t>}[(0)v])$, and the eigenspace
equation $W_{<t>} K^{[72-t]} = W_{<t>}$. -/
theorem exists_derivative_chain_of_putative72Code
    (C : TauCeti.LinearCode (ZMod 2) (Fin 72)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 16 ≤ hammingNorm c) :
    ∃ W : ∀ t : Fin 68, (Fin (72 - t.1) → ZMod 2) → QSqrt2,
      (∀ t : Fin 68, W t = cweDerivative (C : Set (Fin 72 → ZMod 2)) t.1 (by omega)) ∧
      (W ⟨67, by decide⟩ = fun v ↦ putative72Derivative67ByWeight (hammingNorm v)) ∧
      (W ⟨0, by decide⟩ = completeWeightEnumerator QSqrt2 (C : Set (Fin 72 → ZMod 2))) ∧
      (∀ v, W ⟨0, by decide⟩ v = 0 ∨ W ⟨0, by decide⟩ v = 1) ∧
      W ⟨0, by decide⟩ ≠ 0 ∧
      (∀ (t : ℕ) (ht : t + 1 < 68) (v : Fin (72 - (t + 1)) → ZMod 2),
        W ⟨t + 1, ht⟩ v =
          W ⟨t, by omega⟩ (prependBit (by omega) 0 v) +
            rho * W ⟨t, by omega⟩ (prependBit (by omega) 1 v)) ∧
      (∀ (t : ℕ) (ht : t + 1 < 68) (v : Fin (72 - (t + 1)) → ZMod 2),
        W ⟨t, by omega⟩ (prependBit (by omega) 1 (wordCompl v)) =
          (-1 : QSqrt2) ^ hammingNorm v * rho ^ t *
            phi (W ⟨t, by omega⟩ (prependBit (by omega) 0 v))) ∧
      (∀ t : Fin 68, W t ᵥ* kroneckerPow matrixK (72 - t.1) = W t) := by
  refine ⟨fun t ↦ cweDerivative (C : Set (Fin 72 → ZMod 2)) t.1 (by omega),
    fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext v
    exact cweDerivative_sixtySeven_eq_putative72Derivative67ByWeight C hC hd v
  · funext v
    exact cweDerivative_zero (C : Set (Fin 72 → ZMod 2)) v
  · intro v
    dsimp only
    rw [cweDerivative_zero]
    exact completeWeightEnumerator_eq_zero_or_one QSqrt2 (C : Set (Fin 72 → ZMod 2)) v
  · dsimp only
    have h0 :
        cweDerivative (C : Set (Fin 72 → ZMod 2)) 0 (Nat.zero_le 72) =
          completeWeightEnumerator QSqrt2 (C : Set (Fin 72 → ZMod 2)) :=
      funext (cweDerivative_zero (C : Set (Fin 72 → ZMod 2)))
    rw [h0]
    exact completeWeightEnumerator_ne_zero QSqrt2 C
  · intro t ht v
    exact cweDerivative_succ_apply (C : Set (Fin 72 → ZMod 2)) (by omega) v
  · intro t ht v
    exact cweDerivative_prependBit_one_wordCompl hC (by omega) v
  · intro t
    exact cweDerivative_vecMul_kroneckerPow_matrixK hC t.1 (by omega)

/-- Conversely, any chain of vectors $W_{<67>}, \dots, W_{<0>}$ satisfying the derivative
recurrence $W_{<t+1>}[v] = W_{<t>}[(0)v] + \rho W_{<t>}[(1)v]$ whose terminal vector $W_{<0>}$ is
a nontrivial $(0, 1)$-vector in the $+1$ eigenspace of $K^{[72]}$ comes from a unique binary
self-dual linear code $C$ of length $72$ via $W_{<t>} = \mathrm{cweDerivative}\, C\, t$. -/
theorem exists_selfDualCode_of_derivative_chain
    (W : ∀ t : Fin 68, (Fin (72 - t.1) → ZMod 2) → QSqrt2)
    (hrec : ∀ (t : ℕ) (ht : t + 1 < 68) (v : Fin (72 - (t + 1)) → ZMod 2),
      W ⟨t + 1, ht⟩ v =
        W ⟨t, by omega⟩ (prependBit (by omega) 0 v) +
          rho * W ⟨t, by omega⟩ (prependBit (by omega) 1 v))
    (hW01 : ∀ v, W ⟨0, by decide⟩ v = 0 ∨ W ⟨0, by decide⟩ v = 1)
    (hWne : W ⟨0, by decide⟩ ≠ 0)
    (hWeig : W ⟨0, by decide⟩ ᵥ* kroneckerPow matrixK 72 = W ⟨0, by decide⟩) :
    ∃! C : TauCeti.LinearCode (ZMod 2) (Fin 72),
      C.IsSelfDual ∧
        ∀ t : Fin 68, W t = cweDerivative (C : Set (Fin 72 → ZMod 2)) t.1 (by omega) := by
  obtain ⟨C, ⟨hC_sd, hW0_eq⟩, hC_uniq⟩ :=
    exists_isSelfDual_of_isZeroOne_of_vecMul_kroneckerPow_matrixK hW01 hWne hWeig
  have hchain : ∀ (m : ℕ) (hm : m < 68),
      W ⟨m, hm⟩ = cweDerivative (C : Set (Fin 72 → ZMod 2)) m (by omega) := by
    intro m
    induction m with
    | zero =>
      intro hm
      funext v
      rw [cweDerivative_zero]
      exact congrFun hW0_eq v
    | succ m ih =>
      intro hm
      funext v
      rw [hrec m hm v, ih (by omega), cweDerivative_succ_apply]
  refine ⟨C, ⟨hC_sd, fun t ↦ hchain t.1 t.2⟩, ?_⟩
  rintro C' ⟨hC'_sd, hW_C'⟩
  apply hC_uniq C'
  refine ⟨hC'_sd, ?_⟩
  funext v
  have hv := congrFun (hW_C' ⟨0, by decide⟩) v
  simpa only [cweDerivative_zero] using hv

end Papers.arxiv_2207_00886
