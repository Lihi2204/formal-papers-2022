/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Tinani, "Cryptanalysis of a System
   based on Twisted Dihedral Group Algebras", arXiv:2207.10979 (v1),
   https://arxiv.org/abs/2207.10979. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2207_10979.ReductionAndAttack

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Counterexamples for Source Paper Discrepancies

Formalizes public, standard-Lean-axioms counterexample and disproof theorems for every genuine
source discrepancy documented in `README.md#formalization-notes` for Simran Tinani,
"Cryptanalysis of a System based on Twisted Dihedral Group Algebras" (`arXiv:2207.10979v1`).

## Main declarations

* `Papers.arxiv_2207_10979.errata_lemma4_char_two`: in characteristic `2`, `2` does not divide
  `q - 1` while every `λ ∈ Fˣ` is a square and `F[D_{2n}] ≃ₐ[F] F^{α_λ}[D_{2n}]` holds
  unconditionally (Lemma 4).
* `Papers.arxiv_2207_10979.errata_prop1_literal_action_not_semigroupAction`,
  `Papers.arxiv_2207_10979.errata_prop1_literal_action_one_ne`,
  `Papers.arxiv_2207_10979.errata_prop1_star_not_unit_one`: the literal action
  `(s, ψ(t)) · h = s * h * t` fails the semigroup-action law for every binary operation on
  `ψ(Γ_{α_λ})`, does not act as the identity at `(1, 1)`, and `y * y^ = λ^2 • 1 ≠ 1` when
  `λ^2 ≠ 1` (Proposition 1).
* `Papers.arxiv_2207_10979.errata_corollary1_counterexample`: for `p = 3 > 2` and `n = 6`
  (`3 ∣ 6`), the proportion of invertible `6 × 6` circulant matrices over `ZMod 3` is
  `4 / 9 ≠ 2 / 3` (Corollary 1).
* `Papers.arxiv_2207_10979.errata_algorithm1_step5_counterexample`: the literal Algorithm 1
  step 5 formula with the extra `λ⁻¹` factor on `M_z(b, c)⁻¹ *ᵥ w` fails to produce a DPD solution
  whenever `λ ≠ 1` (Algorithm 1, Step 5).
* `Papers.arxiv_2207_10979.errata_successProb_nineteen_lt_nine_tenths`,
  `Papers.arxiv_2207_10979.errata_intro_prob_formula_mismatch`,
  `Papers.arxiv_2207_10979.errata_intro_prob_formula_mismatch_field`,
  `Papers.arxiv_2207_10979.errata_intro_prob_formula_ne_field`: at `q = 19`, exact success
  probability is `< 9 / 10` (failure probability `> 1 / 10`), and `1 - (1 - 1 / q)^2` is the
  failure probability rather than the success probability (Introduction and Section 5.2).
* `Papers.arxiv_2207_10979.errata_card_reversibleSubmodule_even_counterexample`: for `p = 3 > 2`,
  `n = 6` (`3 ∣ 6`), and non-square `λ = 2 ∈ (ZMod 3)ˣ`, `|Γ_{α_λ}| = 81 ≠ 3 ^ ((6 + 1) / 2)`
  (Section 5.2).

## Source correspondence

* `main.tex` (lines 135, 159, 280–282, 367, 378–386, 443–445,
  562, 575–581, 649).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2207_10979

open TauCeti
open scoped Papers.arxiv_2207_10979

/-- Over any finite field `F` of characteristic `2`, `2` does not divide `|F| - 1` (so the Euler
exponent `(q - 1) / 2` is not an integer), yet every `lam : Fˣ` is a square and therefore
`F[D_{2n}] ≃ₐ[F] F^{α_λ}[D_{2n}]` holds unconditionally (Lemma 4). -/
theorem errata_lemma4_char_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) (n : ℕ) (lam : Fˣ) :
    ¬ (2 ∣ Fintype.card F - 1) ∧
      Nonempty (twistedMonoidAlgebra F (DihedralGroup n)
          (1 : DihedralGroup n → DihedralGroup n → Fˣ) ≃ₐ[F]
        twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) := by
  have : CharP F 2 := hchar ▸ ringChar.charP F
  obtain ⟨m, -, hcard⟩ := FiniteField.card F 2
  refine ⟨?_, (algEquiv_untwisted_iff_isSquare n lam).mpr
    (FiniteField.isSquare_of_char_two hchar (lam : F))⟩
  have hm : 0 < (m : ℕ) := m.2
  have h2dvd : 2 ∣ Fintype.card F := by
    rw [hcard]
    exact dvd_pow_self 2 (Nat.ne_of_gt hm)
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  intro hodd
  have h1 : 2 ∣ Fintype.card F - (Fintype.card F - 1) := Nat.dvd_sub h2dvd hodd
  rw [Nat.sub_sub_self hpos] at h1
  norm_num at h1

private theorem psi_symm_one_val {F : Type*} [CommRing F] {n : ℕ} [NeZero n] (lam : Fˣ) :
    ((psi (cocycleAlpha n lam)).symm (1 : ReversibleSemigroup F n lam).1).1 =
      basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0) := by
  ext g
  rcases g with i | i
  · rw [coord_r_eq_zero_of_mem_reflection (cocycleAlpha n lam)
      ((psi (cocycleAlpha n lam)).symm _).2]
    have hne : (DihedralGroup.sr (0 : ZMod n) : DihedralGroup n) ≠ DihedralGroup.r i := by
      intro h
      cases h
    simp [coord_basisElem, hne]
  · conv_lhs => rw [← neg_neg i]
    rw [coord_psi_symm]
    change coord (cocycleAlpha n lam)
        (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam))
        (DihedralGroup.r (-i)) = _
    rw [← basisElem_one (cocycleAlpha n lam), ← DihedralGroup.r_zero]
    simp only [coord_basisElem, DihedralGroup.r.injEq, DihedralGroup.sr.injEq,
      eq_comm (a := (0 : ZMod n)), neg_eq_zero]

/-- For ANY binary operation `star` on `ψ(Γ_{α_λ})`, the literal action
`(s, ψ(t)) · h = s * h * t` fails to satisfy the semigroup-action compatibility law
(Proposition 1). -/
theorem errata_prop1_literal_action_not_semigroupAction {F : Type*} [CommRing F] [Nontrivial F]
    {n : ℕ} [NeZero n] (lam : Fˣ)
    (star : ReversibleSemigroup F n lam → ReversibleSemigroup F n lam →
      ReversibleSemigroup F n lam) :
    ¬ ∀ (p q : rotationSubalgebra (cocycleAlpha n lam) × ReversibleSemigroup F n lam)
        (h : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)),
        (p.1 * q.1).1 * h * ((psi (cocycleAlpha n lam)).symm (star p.2 q.2).1).1 =
          p.1.1 * (q.1.1 * h * ((psi (cocycleAlpha n lam)).symm q.2.1).1) *
            ((psi (cocycleAlpha n lam)).symm p.2.1).1 := by
  intro hact
  have hspec := hact (1, 1) (1, 1) 1
  have hlhs_mem :
      ((1 : rotationSubalgebra (cocycleAlpha n lam)) * 1).1 *
        (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) *
        ((psi (cocycleAlpha n lam)).symm (star 1 1).1).1 ∈
        reflectionSubmodule (cocycleAlpha n lam) := by
    have h1 : ((1 : rotationSubalgebra (cocycleAlpha n lam)) * 1).1 = 1 := by simp
    rw [h1, one_mul, one_mul]
    exact ((psi (cocycleAlpha n lam)).symm (star 1 1).1).2
  have hlhs_coord :
      coord (cocycleAlpha n lam)
        (((1 : rotationSubalgebra (cocycleAlpha n lam)) * 1).1 *
          (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) *
          ((psi (cocycleAlpha n lam)).symm (star 1 1).1).1)
        (DihedralGroup.r 0) = 0 :=
    coord_r_eq_zero_of_mem_reflection (cocycleAlpha n lam) hlhs_mem 0
  have hrhs_eq :
      (1 : rotationSubalgebra (cocycleAlpha n lam)).1 *
        ((1 : rotationSubalgebra (cocycleAlpha n lam)).1 *
          (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) *
          ((psi (cocycleAlpha n lam)).symm (1 : ReversibleSemigroup F n lam).1).1) *
        ((psi (cocycleAlpha n lam)).symm (1 : ReversibleSemigroup F n lam).1).1 =
        (lam : F) • basisElem (cocycleAlpha n lam) (DihedralGroup.r 0) := by
    have h1 : (1 : rotationSubalgebra (cocycleAlpha n lam)).1 = 1 := rfl
    rw [h1, one_mul, one_mul, one_mul, psi_symm_one_val, basisElem_mul, DihedralGroup.sr_mul_sr,
      cocycleAlpha_sr_sr, sub_self]
  have hcoord := congrArg (fun x ↦ coord (cocycleAlpha n lam) x (DihedralGroup.r 0)) hspec
  rw [hlhs_coord, hrhs_eq, coord_smul, coord_basisElem] at hcoord
  simp only [↓reduceIte, mul_one] at hcoord
  exact lam.ne_zero hcoord.symm

/-- The literal action `(s, ψ(t)) · h = s * h * t` does not send `1` to `1` at `(1, 1)`
(Proposition 1). -/
theorem errata_prop1_literal_action_one_ne {F : Type*} [CommRing F] [Nontrivial F]
    {n : ℕ} [NeZero n] (lam : Fˣ) :
    (1 : rotationSubalgebra (cocycleAlpha n lam)).1 *
        (1 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) *
        ((psi (cocycleAlpha n lam)).symm (1 : ReversibleSemigroup F n lam).1).1 ≠
      1 := by
  intro heq
  have h1 : (1 : rotationSubalgebra (cocycleAlpha n lam)).1 = 1 := rfl
  rw [h1, one_mul, one_mul, psi_symm_one_val] at heq
  have hcoord := congrArg (fun x ↦ coord (cocycleAlpha n lam) x 1) heq
  rw [← basisElem_one (cocycleAlpha n lam)] at hcoord
  have hne : (DihedralGroup.sr (0 : ZMod n) : DihedralGroup n) ≠ 1 := by
    rw [← DihedralGroup.r_zero]
    intro h
    cases h
  simp only [coord_basisElem, hne, ↓reduceIte] at hcoord
  exact zero_ne_one hcoord

/-- Under the literal product `t ⋆ t' = t * t'^`, the image `ψ(y) = 1` satisfies
`y * y^ = λ^2 • 1 ≠ 1` whenever `λ^2 ≠ 1` (Proposition 1). -/
theorem errata_prop1_star_not_unit_one {F : Type*} [CommRing F] {n : ℕ}
    (lam : Fˣ) (hlam : (lam : F) ^ 2 ≠ 1) :
    let y := basisElem (cocycleAlpha n lam) (DihedralGroup.sr 0)
    y * adjunct (cocycleAlpha n lam) y ≠ 1 := by
  dsimp only
  intro heq
  have hinv : (DihedralGroup.sr (0 : ZMod n))⁻¹ = DihedralGroup.sr 0 := rfl
  rw [adjunct_basisElem, hinv, cocycleAlpha_sr_sr, mul_smul_comm, basisElem_mul,
    DihedralGroup.sr_mul_sr, cocycleAlpha_sr_sr, sub_self, smul_smul, ← sq,
    DihedralGroup.r_zero, basisElem_one] at heq
  have hcoord := congrArg (fun x ↦ coord (cocycleAlpha n lam) x 1) heq
  rw [coord_smul, ← basisElem_one (cocycleAlpha n lam), coord_basisElem] at hcoord
  simp only [↓reduceIte, mul_one] at hcoord
  exact hlam hcoord

/-- Counterexample to Corollary 1 under the weaker hypothesis `p ∣ n`: for `p = 3 > 2` and
`n = 6` (`3 ∣ 6`), the proportion of invertible `6 × 6` circulant matrices over `ZMod 3` is
`4 / 9 ≠ 2 / 3 = 1 - 1 / 3` (Corollary 1). -/
theorem errata_corollary1_counterexample :
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    Nat.Prime 3 ∧ 2 < 3 ∧ 3 ∣ 6 ∧
      (Nat.card {c : ZMod 6 → ZMod 3 // IsUnit (Matrix.circulant c)} : ℚ) /
          (Fintype.card (ZMod 3) : ℚ) ^ 6 = 4 / 9 ∧
      (Nat.card {c : ZMod 6 → ZMod 3 // IsUnit (Matrix.circulant c)} : ℚ) /
          (Fintype.card (ZMod 3) : ℚ) ^ 6 ≠
        1 - 1 / (Fintype.card (ZMod 3) : ℚ) := by
  intro
  have hprob :
      (Nat.card {c : ZMod 6 → ZMod 3 // IsUnit (Matrix.circulant c)} : ℚ) /
          (Fintype.card (ZMod 3) : ℚ) ^ 6 = 4 / 9 := by
    let s : Finset Bool := {false, true}
    let f : Bool → Polynomial (ZMod 3) := fun b ↦
      if b then Polynomial.X + 1 else Polynomial.X - 1
    let e : Bool → ℕ := fun _ ↦ 3
    have hdeg_false : (Polynomial.X - 1 : Polynomial (ZMod 3)).degree = 1 := by
      simpa using Polynomial.degree_X_sub_C (1 : ZMod 3)
    have hdeg_true : (Polynomial.X + 1 : Polynomial (ZMod 3)).degree = 1 := by
      simpa using Polynomial.degree_X_add_C (1 : ZMod 3)
    have h_irred : ∀ i ∈ s, Irreducible (f i) := by
      intro i _
      cases i
      · exact Polynomial.irreducible_of_degree_eq_one hdeg_false
      · exact Polynomial.irreducible_of_degree_eq_one hdeg_true
    have h_monic : ∀ i ∈ s, (f i).Monic := by
      intro i _
      cases i
      · simpa [f] using Polynomial.monic_X_sub_C (1 : ZMod 3)
      · simpa [f] using Polynomial.monic_X_add_C (1 : ZMod 3)
    have h_pos : ∀ i ∈ s, 1 ≤ e i := fun _ _ ↦ by norm_num [e]
    have hcop : IsCoprime (Polynomial.X - 1 : Polynomial (ZMod 3)) (Polynomial.X + 1) := by
      refine ⟨1, -1, ?_⟩
      have h2 : (-2 : Polynomial (ZMod 3)) = 1 := by
        rw [← Polynomial.C_ofNat 2, ← map_neg Polynomial.C,
          (by decide : (-2 : ZMod 3) = 1), map_one]
      linear_combination h2
    have h_pairwise : Pairwise fun i j ↦ i ∈ s → j ∈ s → IsRelPrime (f i) (f j) := by
      intro i j hij _ _
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hcop.isRelPrime
      · exact hcop.symm.isRelPrime
      · exact (hij rfl).elim
    have h_prod : (Polynomial.X ^ 6 - 1 : Polynomial (ZMod 3)) = ∏ i ∈ s, f i ^ e i := by
      have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
        rw [← Polynomial.C_ofNat 3, (by decide : (3 : ZMod 3) = 0), map_zero]
      simp only [s, f, e, Finset.prod_pair (by decide : false ≠ true), Bool.false_eq_true,
        ↓reduceIte]
      linear_combination Polynomial.X ^ 4 * h3 - Polynomial.X ^ 2 * h3
    rw [prob_isUnit_circulant_zmod_eq_prod s f e h_irred h_monic h_pos h_pairwise h_prod]
    have hnat_false : (Polynomial.X - 1 : Polynomial (ZMod 3)).natDegree = 1 := by
      rw [← map_one Polynomial.C]
      exact Polynomial.natDegree_X_sub_C 1
    have hnat_true : (Polynomial.X + 1 : Polynomial (ZMod 3)).natDegree = 1 := by
      rw [← map_one Polynomial.C]
      exact Polynomial.natDegree_X_add_C 1
    simp only [s, f, Finset.prod_pair (by decide : false ≠ true), Bool.false_eq_true, ↓reduceIte,
      hnat_false, hnat_true, ZMod.card]
    norm_num
  refine ⟨by decide, by decide, by decide, hprob, ?_⟩
  rw [hprob, ZMod.card]
  norm_num

/-- Counterexample to the literal Algorithm 1 step 5 formula with the extra `λ⁻¹` factor on
`M_z(b, c)⁻¹ *ᵥ w`: for `h = 1 + y`, `s₀ = 1`, `t₀ = y`, and `b = Pi.single 0 1`, all standing
invertibility and non-zero conditions hold, yet the literal formula fails to solve the DPD equation
whenever `λ ≠ 1` (Algorithm 1, Step 5). -/
theorem errata_algorithm1_step5_counterexample {F : Type*} [CommRing F] [Nontrivial F]
    {n : ℕ} [NeZero n] (lam : Fˣ) (hlam : (lam : F) ≠ 1) :
    let h : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam) :=
      rotOfVec lam (Pi.single 0 1) + reflOfVec lam (Pi.single 0 1)
    let s₀ := rotOfVec lam (Pi.single (0 : ZMod n) 1)
    let t₀ := reflOfVec lam (Pi.single (0 : ZMod n) 1)
    let pk := s₀ * h * t₀
    let b : ZMod n → F := Pi.single 0 1
    let a_lit : ZMod n → F :=
      ((lam⁻¹ : Fˣ) : F) • ((Matrix.circulant (zVec b (rotVec lam h)))⁻¹ *ᵥ reflVec lam pk)
    rotOfVec lam (Pi.single (0 : ZMod n) 1) ≠ 0 ∧
      reflOfVec lam (Pi.single (0 : ZMod n) 1) ≠ 0 ∧
      IsUnit (Matrix.circulant (rotVec lam h)) ∧
      IsUnit (Matrix.circulant (reflVec lam h)) ∧
      IsDPDSolution lam h pk s₀ t₀ ∧
      ¬ IsDPDSolution lam h pk (rotOfVec lam a_lit) (reflOfVec lam b) := by
  intro h s₀ t₀ pk b a_lit
  have hb_sym : ∀ i : ZMod n, b i = b (-i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp [b]
    · have hni : -i ≠ 0 := neg_ne_zero.mpr hi
      simp [b, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hni]
  have hM_b : Matrix.circulant b = 1 := Matrix.circulant_single_one F (ZMod n)
  have hrot_h : rotVec lam h = b := by
    simp [h, b]
  have hrefl_h : reflVec lam h = b := by
    simp [h, b]
  have hrot0 :
      rotVec lam (0 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) =
        (0 : ZMod n → F) := by
    have h00 := rotVec_add lam
      (0 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) 0
    rw [add_zero] at h00
    exact (add_left_cancel (a := rotVec lam
      (0 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam))) (by
        rw [add_zero]
        exact h00)).symm
  have hrefl0 :
      reflVec lam (0 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) =
        (0 : ZMod n → F) := by
    have h00 := reflVec_add lam
      (0 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam)) 0
    rw [add_zero] at h00
    exact (add_left_cancel (a := reflVec lam
      (0 : twistedMonoidAlgebra F (DihedralGroup n) (cocycleAlpha n lam))) (by
        rw [add_zero]
        exact h00)).symm
  have hs₀_ne : s₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun x ↦ rotVec lam x 0) h0
    rw [hrot0] at hc
    simp [s₀] at hc
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun x ↦ reflVec lam x 0) h0
    rw [hrefl0] at hc
    simp [t₀] at hc
  have hMc : IsUnit (Matrix.circulant (rotVec lam h)) := by
    rw [hrot_h, hM_b]
    exact isUnit_one
  have hMd : IsUnit (Matrix.circulant (reflVec lam h)) := by
    rw [hrefl_h, hM_b]
    exact isUnit_one
  have hsol₀ : IsDPDSolution lam h pk s₀ t₀ :=
    ⟨rotOfVec_mem_rotationSubmodule lam b, reflOfVec_mem_reversibleSubmodule lam hb_sym, rfl⟩
  have hMz : Matrix.circulant (zVec b (rotVec lam h)) = 1 := by
    rw [circulant_zVec_eq_mul, hrot_h, hM_b, mul_one]
  have hrefl_pk : reflVec lam pk = b := by
    have hmat := (eq_acw_iff_matrix lam hsol₀.1 hsol₀.2.1).mp (by rfl : reflVec lam pk = _)
    change Matrix.circulant (zVec (reflVec lam (reflOfVec lam b)) (rotVec lam h)) *ᵥ
        rotVec lam (rotOfVec lam b) = reflVec lam pk at hmat
    rw [rotVec_rotOfVec, reflVec_reflOfVec, hMz, Matrix.one_mulVec] at hmat
    exact hmat.symm
  have h1inv : (1 : Matrix (ZMod n) (ZMod n) F)⁻¹ = 1 := by
    rw [← mul_one (1 : Matrix (ZMod n) (ZMod n) F)⁻¹, Matrix.nonsing_inv_mul _ (by simp)]
  have ha_lit : a_lit = ((lam⁻¹ : Fˣ) : F) • b := by
    dsimp only [a_lit]
    rw [hMz, h1inv, Matrix.one_mulVec, hrefl_pk]
  refine ⟨hs₀_ne, ht₀_ne, hMc, hMd, hsol₀, ?_⟩
  intro hbad
  have hmat := (eq_acw_iff_matrix lam hbad.1 hbad.2.1).mp (congrArg (reflVec lam) hbad.2.2)
  rw [rotVec_rotOfVec, reflVec_reflOfVec, hMz, Matrix.one_mulVec, ha_lit, hrefl_pk] at hmat
  have h0 := congrFun hmat 0
  simp only [Pi.smul_apply, b, Pi.single_eq_same, smul_eq_mul, mul_one] at h0
  have hlam1 : (lam : F) = 1 := by
    have hmul := congrArg (fun x : F ↦ (lam : F) * x) h0
    simpa [mul_one] using hmul.symm
  exact hlam hlam1

/-- At `q = 19`, the exact success probability `1 - attackFailureProb 19 = 324 / 361` is strictly
less than `9 / 10`, and the exact failure probability `37 / 361` is strictly greater than `1 / 10`
(Section 5.2). -/
theorem errata_successProb_nineteen_lt_nine_tenths :
    1 - attackFailureProb 19 < (9 : ℚ) / 10 ∧
      (1 : ℚ) / 10 < attackFailureProb 19 := by
  rw [attackFailureProb_nineteen]
  norm_num

/-- For every `q ≥ 20`, the failure probability `attackFailureProb q = 1 - (1 - 1 / q)^2` is
strictly smaller than the true success probability `1 - attackFailureProb q = (1 - 1 / q)^2`
(Introduction and Section 5.2). -/
theorem errata_intro_prob_formula_mismatch {q : ℚ} (hq : 20 ≤ q) :
    attackFailureProb q < 1 - attackFailureProb q := by
  have h := attackSuccessProb_ge_nine_tenths hq
  linarith

private theorem attackFailureProb_eq_of_field (K : Type*) [Field K] [Fintype K] :
    attackFailureProb (Fintype.card K) = 1 - (1 - 1 / (Fintype.card K : ℚ)) ^ 2 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right (by
    intro h0
    subst h0
    have : CharZero K := CharP.charP_to_charZero K
    have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
    exact not_finite K)
  have h1 := prob_isUnit_circulant_of_prime_pow_zmod (F := K) hprime (k := 1) le_rfl
  have h2 := prob_both_isUnit_circulant_of_prime_pow_zmod (K := K) hprime (k := 1) le_rfl
  dsimp only at h1 h2
  let : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hprime.ne_zero⟩
  let eqProd :
      {cd : (ZMod (p ^ 1) → K) × (ZMod (p ^ 1) → K) //
        IsUnit (Matrix.circulant cd.1) ∧ IsUnit (Matrix.circulant cd.2)} ≃
        {c : ZMod (p ^ 1) → K // IsUnit (Matrix.circulant c)} ×
          {d : ZMod (p ^ 1) → K // IsUnit (Matrix.circulant d)} :=
    { toFun := fun cd ↦ (⟨cd.1.1, cd.2.1⟩, ⟨cd.1.2, cd.2.2⟩)
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eqProd, Nat.card_prod, Nat.cast_mul, mul_div_mul_comm, h1] at h2
  linarith

/-- For every finite field `K` of cardinality `q ≥ 4`, the failure probability
`attackFailureProb q = 1 - (1 - 1 / q)^2` is strictly smaller than the true success probability
`1 - attackFailureProb q = (1 - 1 / q)^2` (Introduction and Section 5.2; at `q = 3`,
`5 / 9 > 4 / 9`). -/
theorem errata_intro_prob_formula_mismatch_field {K : Type*} [Field K] [Fintype K]
    (hq : 4 ≤ Fintype.card K) :
    attackFailureProb (Fintype.card K) < 1 - attackFailureProb (Fintype.card K) := by
  rw [attackFailureProb_eq_of_field]
  have hq' : (4 : ℚ) ≤ (Fintype.card K : ℚ) := by exact_mod_cast hq
  have h1 : (3 : ℚ) / 4 ≤ 1 - 1 / (Fintype.card K : ℚ) := by
    rw [le_sub_iff_add_le, one_div]
    have hinv : (Fintype.card K : ℚ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hq'
    linarith
  have h2 : ((3 : ℚ) / 4) ^ 2 ≤ (1 - 1 / (Fintype.card K : ℚ)) ^ 2 := by nlinarith
  have h3 : (1 : ℚ) / 2 < ((3 : ℚ) / 4) ^ 2 := by norm_num
  linarith

/-- For every finite field `K`, the failure probability `attackFailureProb |K|` never equals the
true success probability `1 - attackFailureProb |K|` (Introduction and Section 5.2). -/
theorem errata_intro_prob_formula_ne_field {K : Type*} [Field K] [Fintype K] :
    attackFailureProb (Fintype.card K) ≠ 1 - attackFailureProb (Fintype.card K) := by
  rw [attackFailureProb_eq_of_field]
  intro heq
  set q := Fintype.card K
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : 2 * ((q : ℚ) - 1) ^ 2 = (q : ℚ) ^ 2 := by
    have h1 : 2 * (1 - 1 / (q : ℚ)) ^ 2 = 1 := by linarith
    have h2 : 2 * (1 - 1 / (q : ℚ)) ^ 2 * (q : ℚ) ^ 2 = (q : ℚ) ^ 2 := by rw [h1, one_mul]
    have h3 : (1 - 1 / (q : ℚ)) * (q : ℚ) = (q : ℚ) - 1 := by
      field_simp
    calc
      2 * ((q : ℚ) - 1) ^ 2 = 2 * ((1 - 1 / (q : ℚ)) * (q : ℚ)) ^ 2 := by rw [h3]
      _ = 2 * (1 - 1 / (q : ℚ)) ^ 2 * (q : ℚ) ^ 2 := by ring
      _ = (q : ℚ) ^ 2 := h2
  have hnat : 2 * (q - 1) ^ 2 = q ^ 2 := by
    have hcast : ((2 * (q - 1) ^ 2 : ℕ) : ℚ) = ((q ^ 2 : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
      exact hsq
    exact Nat.cast_injective hcast
  have hcop : Nat.Coprime (q - 1) q := by
    have hq_eq : q = (q - 1) + 1 := by omega
    rw [hq_eq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdvd : q - 1 ∣ q ^ 2 := by
    refine ⟨2 * (q - 1), ?_⟩
    linarith [hnat]
  have h1 : q - 1 ∣ 1 := (hcop.pow_right 2).dvd_of_dvd_mul_right (by simpa using hdvd)
  have hq2 : q = 2 := by
    have := Nat.eq_one_of_dvd_one h1
    omega
  rw [hq2] at hnat
  norm_num at hnat

/-- Counterexample to the even-`n` cardinality formula `q ^ ((n + 1) / 2)` for `Γ_{α_λ}`:
for `p = 3 > 2`, `n = 6` (`3 ∣ 6`), and non-square `λ = 2 ∈ (ZMod 3)ˣ`,
`|Γ_{α_λ}| = 81 ≠ 27 = 3 ^ ((6 + 1) / 2)` and the keyspace product cardinality differs accordingly
(Section 5.2). -/
theorem errata_card_reversibleSubmodule_even_counterexample :
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let lam : (ZMod 3)ˣ := Units.mk0 2 (by decide)
    Nat.Prime 3 ∧ 2 < 3 ∧ 3 ∣ 6 ∧ ¬ IsSquare (lam : ZMod 3) ∧
      Nat.card (reversibleSubmodule (cocycleAlpha 6 lam)) = 81 ∧
      Nat.card (reversibleSubmodule (cocycleAlpha 6 lam)) ≠
        (Fintype.card (ZMod 3)) ^ ((6 + 1) / 2) ∧
      Nat.card (rotationSubmodule (cocycleAlpha 6 lam) ×
          reversibleSubmodule (cocycleAlpha 6 lam)) ≠
        (Fintype.card (ZMod 3)) ^ 6 * (Fintype.card (ZMod 3)) ^ ((6 + 1) / 2) := by
  intro
  let lam : (ZMod 3)ˣ := Units.mk0 2 (by decide)
  have hnsq : ¬ IsSquare (lam : ZMod 3) := by
    rintro ⟨x, hx⟩
    fin_cases x <;> exact absurd hx (by decide)
  refine ⟨by decide, by decide, by decide, hnsq, ?_, ?_, ?_⟩
  · rw [card_reversibleSubmodule, ZMod.card]
    norm_num
  · rw [card_reversibleSubmodule, ZMod.card]
    norm_num
  · rw [card_keyspace, ZMod.card]
    norm_num

end Papers.arxiv_2207_10979

end
