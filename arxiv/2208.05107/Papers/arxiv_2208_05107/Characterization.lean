module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2208_05107.Defs

import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Spectral Characterization of Fractional Revival on Abelian Cayley Graphs

This module formalizes the characterization theory of fractional revival on finite abelian
Cayley graphs from Section 2 of Xiwang Cao and Gaojun Luo, *"Fractional revival on abelian
Cayley graphs"*, `arXiv:2208.05107v1`, proved under standard Lean axioms.

## Main declarations

- **Permutation-matrix characterization and order-two difference**:
  `quantumWalk_addCayley_row_of_hasFractionalRevivalAt`, `quantumWalk_addCayley_eq_permMatrix`,
  `addOrderOf_sub_eq_two_of_hasFractionalRevivalAt`,
  `alpha_mul_star_beta_add_of_hasFractionalRevivalAt`, `hasFractionalRevivalAt_iff_permMatrix`,
  `even_card_of_hasFractionalRevivalAt`, `not_hasFractionalRevival_addCayley_of_odd_card`,
  `not_hasProperFractionalRevival_addCayley_of_odd_card`.
- **Fourier inversion, half-space sums, time rationality, and spectral integrality**:
  `quantumWalk_addCayley_zero_row_of_hasFractionalRevivalAt`,
  `exp_addCayleyAdjEig_of_hasFractionalRevivalAt`,
  `exp_addCayleyAdjEig_charSet_of_hasFractionalRevivalAt`, `sum_charFinset0_addCayleyAdjEig`,
  `sum_charFinset1_addCayleyAdjEig`, `isIntegral_addCayleyAdjEig`,
  `div_two_pi_mem_rat_of_hasFractionalRevivalAt`,
  `div_two_pi_mem_rat_of_hasProperFractionalRevivalAt`,
  `exists_pow_exp_I_mul_eq_one_of_hasProperFractionalRevivalAt`,
  `isIntegral_of_hasFractionalRevivalAt`,
  `isIntegral_of_hasProperFractionalRevivalAt`.
- **Necessary and sufficient spectral criterion and phase normalization**:
  `hasFractionalRevivalAt_addCayley_iff`, `hasProperFractionalRevivalAt_addCayley_iff`,
  `hasProperFractionalRevivalAt_addCayley_of_symm_iff`,
  `exists_hasFractionalRevivalAt_iff_phase`, `exists_hasProperFractionalRevivalAt_iff_phase`,
  `re_eq_zero_and_div_pi_mem_rat_of_phase_properFractionalRevivalAt`,
  `exists_hasProperFractionalRevivalAt_addCayley_iff_phase`.
- **Spectral GCD divisibility, PST order-`4` divisibility, `ZMod 2` sharpness, and `M = 1`**:
  `exists_int_mul_spectralGcd_of_hasFractionalRevivalAt`, `exp_I_mul_pow_spectralGcd_eq_one`,
  `spectralGcd_pos_and_dvd_card`, `spectralGcd_pos_and_dvd_card_of_connected`,
  `exp_I_mul_pow_card_eq_one`, `exp_I_mul_pow_card_eq_one_of_connected`,
  `four_dvd_card_of_connected_hasPerfectStateTransfer`,
  `connected_addCayley_zmodTwo`, `isIntegral_addCayley_zmodTwo`,
  `spectralGcd_zmodTwo_eq_zero`, `not_spectralGcd_zmodTwo_dvd_card`,
  `hasProperFractionalRevivalAt_zmodTwo_pi_div_three`,
  `exp_I_pi_div_three_pow_card_zmodTwo_ne_one`, `quantumWalk_addCayley_two_pi_mul_int`,
  `not_hasFractionalRevivalAt_of_spectralGcd_eq_one`,
  `not_hasFractionalRevival_of_spectralGcd_eq_one`,
  `not_hasProperFractionalRevival_of_spectralGcd_eq_one`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2208.05107v1`), lines 146–148,
224–463, and 715: Definition 1.1 phase factoring (`main.tex:146-148`), Lemma 2.1 (`\label{lem-1}`),
`(2.2)`–`(2.9)`, odd-order impossibility (`main.tex:296`), Theorem 2.2 (`\label{lem-2}`),
Remark 1 (`main.tex:392-402`), `(2.10)`–`(2.12)`, Lemma 2.3 (`\label{lem-M}`), Corollary 2.4,
Proposition 2.5, and Remark 3(1) (`main.tex:715`,
`four_dvd_card_of_connected_hasPerfectStateTransfer`).
In Remark 1 (`main.tex:393, 401`), the phase parameter `θ` satisfies `θ / π ∈ ℚ`
(`re_eq_zero_and_div_pi_mem_rat_of_phase_properFractionalRevivalAt`), not `θ ∈ ℚ`
(`not_rat_phase_of_example29` in `RamanujanConstructions.lean`). In Lemma 2.3 (`main.tex:429`),
choosing `z ∈ S` with `z ≠ 0, a` requires `∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ a`
(automatic when `Connected` and `|G| > 2`); on `ZMod 2` with `S = {1}`,
`spectralGcd {1} 1 = 0 ∤ 2` and `(e^{i π / 3}) ^ 2 ≠ 1` despite connected proper fractional
revival at `t = π / 3`. See `README.md#formalization-notes`.
-/

public section

open scoped Matrix Polynomial Pointwise

namespace Papers.arxiv_2208_05107

private lemma sum_eq_add_of_mem {α β : Type*} [Fintype α] [AddCommMonoid β]
    {a b : α} (hab : a ≠ b) (f : α → β) (hf : ∀ u, u ≠ a → u ≠ b → f u = 0) :
    ∑ u : α, f u = f a + f b := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun u hu ↦ hf u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      (Finset.mem_erase.mp hu).1, add_zero]

/-! ### 1. Permutation-Matrix Characterization and Order-Two Difference -/

section PermMatrixAndOrderTwo

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Row at `x` of `(SimpleGraph.addCayley S).quantumWalk t` under `(α, β)`-fractional revival
from `x` to `y` (`α` at `x`, `β` at `y`, and `0` elsewhere). -/
theorem quantumWalk_addCayley_row_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) (u : G) :
    (SimpleGraph.addCayley S).quantumWalk t x u =
      if u = x then α else if u = y then β else 0 := by
  have hmul := congrFun ((SimpleGraph.hasFractionalRevivalAt_def _ α β x y t).mp h).2.2.2 u
  rw [Matrix.mulVec_single_one, Matrix.col_apply,
    (SimpleGraph.addCayley S).quantumWalk_apply_comm t u x] at hmul
  by_cases hux : u = x
  · subst hux; simpa [Pi.single_eq_of_ne h.ne] using hmul
  · by_cases huy : u = y
    · subst huy; simpa [h.ne.symm, Pi.single_eq_of_ne h.ne.symm] using hmul
    · simpa [hux, huy, Pi.single_eq_of_ne hux, Pi.single_eq_of_ne huy] using hmul

/-- If `SimpleGraph.addCayley S` exhibits `(α, β)`-fractional revival from `x` to `y` at time
`t`, then its quantum walk matrix equals `α • 1 + β • permMatrix (Equiv.addRight (y - x))`. -/
theorem quantumWalk_addCayley_eq_permMatrix {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    (SimpleGraph.addCayley S).quantumWalk t =
      α • (1 : Matrix G G ℂ) + β • permMatrix (Equiv.addRight (y - x)) := by
  ext g w
  have htr := SimpleGraph.addCayley_quantumWalk_add S t x (w - g + x) (g - x)
  rw [add_sub_cancel x g, show w - g + x + (g - x) = w by abel] at htr
  rw [htr, quantumWalk_addCayley_row_of_hasFractionalRevivalAt h]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, permMatrix_apply,
    Equiv.coe_addRight, smul_eq_mul]
  have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr h.ne.symm
  by_cases hgw : g = w
  · subst hgw
    simp [show g ≠ g + (y - x) from fun hc ↦ hyx_ne (by
      simpa [sub_self] using
        (show y - x = g + (y - x) - g by abel).trans (congrArg (· - g) hc.symm))]
  · have hwx : w - g + x ≠ x := fun hc ↦ hgw (sub_eq_zero.mp (by
      simpa [sub_self] using
        (show w - g = w - g + x - x by abel).trans (congrArg (· - x) hc))).symm
    by_cases hwy : w = g + (y - x)
    · subst hwy; rw [show g + (y - x) - g + x = y by abel]; simp [h.ne.symm, hyx_ne]
    · simp [hgw, hwx, hwy, show w - g + x ≠ y from fun hc ↦ hwy (by rw [← hc]; abel)]

/-- On any finite abelian Cayley graph, `(α, β)`-fractional revival from `x` to `y` at time `t`
forces `x - y` to have additive order `2`. -/
theorem addOrderOf_sub_eq_two_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    addOrderOf (x - y) = 2 := by
  have htr : (SimpleGraph.addCayley S).quantumWalk t =
      ((SimpleGraph.addCayley S).quantumWalk t).transpose :=
    ((SimpleGraph.addCayley S).quantumWalk_transpose t).symm
  rw [quantumWalk_addCayley_eq_permMatrix h, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul] at htr
  have hperm_tr := (smul_right_inj h.beta_ne_zero).mp (add_left_cancel htr.symm)
  have hinv := (permMatrix_transpose_eq_self_iff (Equiv.addRight (y - x))).mp hperm_tr 0
  simp only [Equiv.coe_addRight] at hinv
  refine addOrderOf_eq_two_iff.mpr ⟨sub_ne_zero.mpr h.ne, ?_⟩
  rw [two_nsmul, show (x - y) + (x - y) = -(0 + (y - x) + (y - x)) by abel, hinv, neg_zero]

/-- On any finite abelian Cayley graph, `(α, β)`-fractional revival satisfies
`α * star β + star α * β = 0`. -/
theorem alpha_mul_star_beta_add_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    α * star β + star α * β = 0 :=
  h.addCayley_alpha_mul_star_beta_add

/-- Permutation-matrix characterization of `(α, β)`-fractional revival on
`SimpleGraph.addCayley S` for `β ≠ 0`: fractional revival occurs between some pair of vertices
at time `t` if and only if `quantumWalk t = α • 1 + β • Q` for a symmetric, involutive,
fixed-point-free permutation matrix `Q`. -/
theorem hasFractionalRevivalAt_iff_permMatrix (S : Set G)
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} (hβ : β ≠ 0) (t : ℝ) :
    (∃ x y : G, (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) ↔
      ∃ Q : Matrix G G ℂ, IsPermMatrix Q ∧ Q.transpose = Q ∧ Q ^ 2 = 1 ∧
        (∀ g : G, Q g g = 0) ∧
        (SimpleGraph.addCayley S).quantumWalk t = α • (1 : Matrix G G ℂ) + β • Q := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨_, h2⟩ :=
      addOrderOf_eq_two_iff.mp (addOrderOf_sub_eq_two_of_hasFractionalRevivalAt h)
    have hinv : ∀ u : G, Equiv.addRight (y - x) (Equiv.addRight (y - x) u) = u := fun u ↦ by
      simp only [Equiv.coe_addRight]
      rw [show u + (y - x) + (y - x) = u - ((x - y) + (x - y)) by abel, ← two_nsmul, h2,
        sub_zero]
    have hfp : ∀ u : G, Equiv.addRight (y - x) u ≠ u := fun u hc ↦ h.ne.symm (sub_eq_zero.mp
      (by simpa [Equiv.coe_addRight, sub_self] using
        (show y - x = u + (y - x) - u by abel).trans (congrArg (· - u) hc)))
    exact ⟨permMatrix (Equiv.addRight (y - x)),
      (isPermMatrix_iff _).mpr ⟨Equiv.addRight (y - x), rfl⟩,
      (permMatrix_transpose_eq_self_iff _).mpr hinv, (permMatrix_sq_eq_one_iff _).mpr hinv,
      (permMatrix_diag_eq_zero_iff _).mpr hfp, quantumWalk_addCayley_eq_permMatrix h⟩
  · rintro ⟨Q, hperm, -, -, hdiag, hwalk⟩
    obtain ⟨σ, rfl⟩ := (isPermMatrix_iff Q).mp hperm
    have hfp := (permMatrix_diag_eq_zero_iff σ).mp hdiag 0
    have hrow : ∀ u : G, (SimpleGraph.addCayley S).quantumWalk t 0 u =
        if u = 0 then α else if u = σ 0 then β else 0 := fun u ↦ by
      have hu := congrArg (fun M : Matrix G G ℂ ↦ M 0 u) hwalk
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, permMatrix_apply,
        smul_eq_mul] at hu
      by_cases hu0 : u = 0
      · subst hu0; simp [hu, hfp.symm]
      · by_cases hus : u = σ 0
        · subst hus; simp [hu, hfp, hfp.symm]
        · simp [hu, hu0, Ne.symm hu0, hus]
    have hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
      have hsum := (SimpleGraph.addCayley S).sum_norm_sq_quantumWalk_eq_one t 0
      rw [sum_eq_add_of_mem hfp.symm _ fun u hu0 hus ↦ by simp [hrow u, hu0, hus]] at hsum
      simpa [hrow 0, hrow (σ 0), hfp] using hsum
    exact ⟨0, σ 0,
      ((SimpleGraph.addCayley S).hasFractionalRevivalAt_iff_entries α β 0 (σ 0) t).mpr
        ⟨hfp.symm, hβ, hnorm, by simp [hrow 0], by simp [hrow (σ 0), hfp]⟩⟩

/-- Fractional revival on `SimpleGraph.addCayley S` implies that `Fintype.card G` is even. -/
theorem even_card_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    Even (Fintype.card G) :=
  even_iff_two_dvd.mpr (card_charFinset0_and_charFinset1_of_addOrderOf_eq_two
    (addOrderOf_sub_eq_two_of_hasFractionalRevivalAt h)).2.2.1

/-- Fractional revival cannot occur on any abelian Cayley graph of odd order. -/
theorem not_hasFractionalRevival_addCayley_of_odd_card {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] (hOdd : Odd (Fintype.card G)) (x y : G) :
    ¬ (SimpleGraph.addCayley S).HasFractionalRevival x y := fun hfr ↦ by
  obtain ⟨t, -, α, β, h⟩ := ((SimpleGraph.addCayley S).hasFractionalRevival_def x y).mp hfr
  exact (Nat.not_even_iff_odd.mpr hOdd) (even_card_of_hasFractionalRevivalAt h)

/-- Proper fractional revival cannot occur on any abelian Cayley graph of odd order. -/
theorem not_hasProperFractionalRevival_addCayley_of_odd_card {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] (hOdd : Odd (Fintype.card G)) (x y : G) :
    ¬ HasProperFractionalRevival (SimpleGraph.addCayley S) x y := fun h ↦
  not_hasFractionalRevival_addCayley_of_odd_card hOdd x y h.hasFractionalRevival

end PermMatrixAndOrderTwo

/-! ### 2. Fourier Inversion, Half-Space Sums, Time Rationality, and Integrality -/

section FourierAndIntegrality

private lemma isIntegral_addChar_apply {H : Type*} [AddCommGroup H] [Finite H]
    (χ : AddChar H ℂ) (g : H) : _root_.IsIntegral ℤ (χ g) := by
  cases nonempty_fintype H
  exact ⟨Polynomial.X ^ Fintype.card H - 1,
    Polynomial.monic_X_pow_sub_C (1 : ℤ) Fintype.card_ne_zero, by simp [← χ.map_nsmul_eq_pow]⟩

private lemma isIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, _root_.IsIntegral ℤ (f i)) : _root_.IsIntegral ℤ (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using isIntegral_zero
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

section CharacterSumsAndAlgebraicIntegers

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma mem_charSet0_of_finset {a : G} {χ : AddChar G ℂ} (h : χ ∈ charFinset0 a) :
    χ ∈ charSet0 a :=
  (mem_charSet0_iff a χ).mpr ((mem_charFinset0_iff a χ).mp h)

private lemma mem_charSet1_of_finset {a : G} {χ : AddChar G ℂ} (h : χ ∈ charFinset1 a) :
    χ ∈ charSet1 a :=
  (mem_charSet1_iff a χ).mpr ((mem_charFinset1_iff a χ).mp h)

private lemma sum_charFinset0_eq_half_sum {a : G} (ha : 2 • a = 0) (f : AddChar G ℂ → ℂ) :
    ∑ χ ∈ charFinset0 a, f χ = (2 : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, (1 + χ a) * f χ := by
  classical
  rw [← charFinset0_union_charFinset1_of_two_nsmul ha,
    Finset.sum_union (disjoint_charFinset0_charFinset1 a)]
  have hs0 : ∑ χ ∈ charFinset0 a, (1 + χ a) * f χ = 2 * ∑ χ ∈ charFinset0 a, f χ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ hχ ↦ by rw [(mem_charFinset0_iff a χ).mp hχ]; ring
  have hs1 : ∑ χ ∈ charFinset1 a, (1 + χ a) * f χ = 0 :=
    Finset.sum_eq_zero fun χ hχ ↦ by rw [(mem_charFinset1_iff a χ).mp hχ]; ring
  rw [hs0, hs1, add_zero, inv_mul_cancel_left₀ (by norm_num)]

private lemma sum_charFinset0_and_charFinset1_apply_eq_zero {a b : G} (ha : addOrderOf a = 2)
    (hb0 : b ≠ 0) (hba : b ≠ a) :
    (∑ χ ∈ charFinset0 a, χ b = 0) ∧ (∑ χ ∈ charFinset1 a, χ b = 0) := by
  classical
  obtain ⟨-, h2⟩ := addOrderOf_eq_two_iff.mp ha
  have haa : a + a = 0 := by rwa [← two_nsmul]
  have hab_ne : a + b ≠ 0 := fun hab ↦ hba (add_left_cancel (hab.trans haa.symm))
  have hs0 : ∑ χ ∈ charFinset0 a, χ b = 0 := by
    rw [sum_charFinset0_eq_half_sum h2, show ∑ χ : AddChar G ℂ, (1 + χ a) * χ b =
        (∑ χ : AddChar G ℂ, χ b) + ∑ χ : AddChar G ℂ, χ (a + b) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun χ _ ↦ by rw [add_mul, one_mul, ← χ.map_add_eq_mul],
      AddChar.sum_apply_eq_ite, ite_eq_right_iff.mpr fun hc ↦ absurd hc hb0,
      AddChar.sum_apply_eq_ite, ite_eq_right_iff.mpr fun hc ↦ absurd hc hab_ne]; simp
  have htot : ∑ χ : AddChar G ℂ, χ b = 0 := by
    rw [AddChar.sum_apply_eq_ite, ite_eq_right_iff.mpr fun hc ↦ absurd hc hb0]
  rw [← charFinset0_union_charFinset1_of_two_nsmul h2,
    Finset.sum_union (disjoint_charFinset0_charFinset1 a), hs0, zero_add] at htot
  exact ⟨hs0, htot⟩

/-- Sum of character eigenvalues over `charFinset0 a` for an element `a` of order `2`. -/
theorem sum_charFinset0_addCayleyAdjEig (S : Set G) {a : G}
    [Decidable (a ∈ SimpleGraph.addCayleyAdjSet S)] (ha : addOrderOf a = 2) :
    ∑ χ ∈ charFinset0 a, SimpleGraph.addCayleyAdjEig S χ =
      if a ∈ SimpleGraph.addCayleyAdjSet S then (Fintype.card G : ℝ) / 2 else 0 := by
  classical
  obtain ⟨_, h2⟩ := addOrderOf_eq_two_iff.mp ha
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]; simp_rw [SimpleGraph.ofReal_addCayleyAdjEig]
  rw [sum_charFinset0_eq_half_sum h2]
  set T : Finset G := Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet S)
  have hswap : ∑ χ : AddChar G ℂ, (1 + χ a) * ∑ s ∈ T, χ s =
      ∑ s ∈ T, ((∑ χ : AddChar G ℂ, χ s) + ∑ χ : AddChar G ℂ, χ (a + s)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦ by rw [add_mul, one_mul, ← χ.map_add_eq_mul]
  have hterm : ∀ s ∈ T, (∑ χ : AddChar G ℂ, χ s) + (∑ χ : AddChar G ℂ, χ (a + s)) =
      if s = a then (Fintype.card G : ℂ) else 0 := fun s hs ↦ by
    have hs0 : s ≠ 0 := fun h0 ↦
      SimpleGraph.zero_notMem_addCayleyAdjSet S (h0 ▸ (Finset.mem_filter.mp hs).2)
    rw [AddChar.sum_apply_eq_ite, ite_eq_right_iff.mpr fun hc ↦ absurd hc hs0, zero_add,
      AddChar.sum_apply_eq_ite]
    have haa : a + a = 0 := by rwa [← two_nsmul]
    by_cases hsa : s = a
    · subst hsa; simp [haa]
    · simp [hsa, show a + s ≠ 0 from fun h ↦ hsa (add_left_cancel (h.trans haa.symm))]
  rw [hswap, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases haS : a ∈ SimpleGraph.addCayleyAdjSet S
  · have haT : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS⟩
    simp only [haS, haT, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]; ring
  · simp [haS, show a ∉ T from fun h ↦ haS (Finset.mem_filter.mp h).2]

/-- Sum of character eigenvalues over `charFinset1 a` for an element `a` of order `2`. -/
theorem sum_charFinset1_addCayleyAdjEig (S : Set G) {a : G}
    [Decidable (a ∈ SimpleGraph.addCayleyAdjSet S)] (ha : addOrderOf a = 2) :
    ∑ χ ∈ charFinset1 a, SimpleGraph.addCayleyAdjEig S χ =
      if a ∈ SimpleGraph.addCayleyAdjSet S then -((Fintype.card G : ℝ) / 2) else 0 := by
  classical
  obtain ⟨-, h2⟩ := addOrderOf_eq_two_iff.mp ha
  have htot := SimpleGraph.sum_addCayleyAdjEig_eq_zero S
  rw [← charFinset0_union_charFinset1_of_two_nsmul h2,
    Finset.sum_union (disjoint_charFinset0_charFinset1 a),
    sum_charFinset0_addCayleyAdjEig S ha] at htot
  by_cases haS : a ∈ SimpleGraph.addCayleyAdjSet S <;> simp [haS] at htot ⊢ <;> linarith

/-- Every complex-cast adjacency eigenvalue `(addCayleyAdjEig S χ : ℂ)` of an abelian Cayley
graph is an algebraic integer over `ℤ`. -/
theorem isIntegral_addCayleyAdjEig (S : Set G) (χ : AddChar G ℂ) :
    _root_.IsIntegral ℤ (SimpleGraph.addCayleyAdjEig S χ : ℂ) := by
  classical
  rw [SimpleGraph.ofReal_addCayleyAdjEig]
  exact isIntegral_finset_sum _ _ fun s _ ↦ isIntegral_addChar_apply χ s

end CharacterSumsAndAlgebraicIntegers

section WalkFourierAndIntegrality

private lemma real_eq_int_of_exp_I_mul_eq_one {r : ℝ}
    (h : Complex.exp (Complex.I * (r : ℂ)) = 1) : ∃ k : ℤ, r / (2 * Real.pi) = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨k, Complex.ofReal_injective (mul_left_cancel₀ hne ?_)⟩
  rw [show (2 * (Real.pi : ℂ) * Complex.I) * ((r / (2 * Real.pi) : ℝ) : ℂ) =
      Complex.I * (r : ℂ) by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero], hk]
  push_cast; ring

private lemma exists_int_of_exp_I_mul_eq {t a b : ℝ}
    (h : Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (b : ℂ))) :
    ∃ k : ℤ, t / (2 * Real.pi) * (a - b) = k := by
  have h1 : Complex.exp (Complex.I * ((t * (a - b) : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((t * (a - b) : ℝ) : ℂ) =
        Complex.I * (t : ℂ) * (a : ℂ) - Complex.I * (t : ℂ) * (b : ℂ) by push_cast; ring,
      Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := real_eq_int_of_exp_I_mul_eq_one h1
  exact ⟨k, by rwa [← div_mul_eq_mul_div] at hk⟩

private lemma exp_I_mul_pow_eq_one_of_mul_eq_int {t : ℝ} {m : ℕ} {k : ℤ}
    (h : t / (2 * Real.pi) * (m : ℝ) = k) :
    Complex.exp (Complex.I * (t : ℂ)) ^ m = 1 := by
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  have htr : t * (m : ℝ) = (k : ℝ) * (2 * Real.pi) :=
    (div_eq_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)).mp (by rwa [div_mul_eq_mul_div] at h)
  have htc : (t : ℂ) * (m : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ)) := by exact_mod_cast htr
  exact ⟨k, by linear_combination Complex.I * htc⟩

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Row at `0` of `(SimpleGraph.addCayley S).quantumWalk t` under `(α, β)`-fractional revival
from `x` to `y`. -/
theorem quantumWalk_addCayley_zero_row_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) (u : G) :
    (SimpleGraph.addCayley S).quantumWalk t 0 u =
      if u = 0 then α else if u = y - x then β else 0 := by
  have hu := congrArg (fun M : Matrix G G ℂ ↦ M 0 u) (quantumWalk_addCayley_eq_permMatrix h)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, permMatrix_apply,
    Equiv.coe_addRight, zero_add, smul_eq_mul] at hu
  have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr h.ne.symm
  by_cases hu0 : u = 0
  · subst hu0; simp [hu, hyx_ne.symm]
  · by_cases huy : u = y - x
    · subst huy; simp [hu, hyx_ne, hyx_ne.symm]
    · simp [hu, hu0, Ne.symm hu0, huy]

/-- Fourier inversion formula for `(α, β)`-fractional revival on `SimpleGraph.addCayley S`: for
every character `χ : AddChar G ℂ`, `exp (i t λ_S(χ)) = α + star (χ (x - y)) * β`. -/
theorem exp_addCayleyAdjEig_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) (χ : AddChar G ℂ) :
    Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) =
      α + star (χ (x - y)) * β := by
  have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr h.ne.symm
  rw [← SimpleGraph.sum_addCayley_quantumWalk_mul_addChar S t χ,
    sum_eq_add_of_mem hyx_ne.symm _ fun u hu0 huy ↦ by
      simp [quantumWalk_addCayley_zero_row_of_hasFractionalRevivalAt h u, hu0, huy],
    quantumWalk_addCayley_zero_row_of_hasFractionalRevivalAt h 0,
    quantumWalk_addCayley_zero_row_of_hasFractionalRevivalAt h (y - x),
    ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, χ.map_zero_eq_one, mul_one,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc hyx_ne, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
    show y - x = -(x - y) by abel, χ.map_neg_eq_conj, ← Complex.star_def, mul_comm]

/-- Character half-space eigenvalue split under `(α, β)`-fractional revival: `exp (i t λ_S(χ))`
equals `α + β` on `charSet0 (x - y)` and `α - β` on `charSet1 (x - y)`. -/
theorem exp_addCayleyAdjEig_charSet_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    (∀ χ ∈ charSet0 (x - y),
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = α + β) ∧
    (∀ χ ∈ charSet1 (x - y),
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = α - β) := by
  refine ⟨fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
  · rw [exp_addCayleyAdjEig_of_hasFractionalRevivalAt h χ, (mem_charSet0_iff _ χ).mp hχ]; simp
  · rw [exp_addCayleyAdjEig_of_hasFractionalRevivalAt h χ, (mem_charSet1_iff _ χ).mp hχ]
    simp [sub_eq_add_neg]

private lemma pow_half_card_mul_eq_one_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    (α + β) ^ (Fintype.card G / 2) * (α - β) ^ (Fintype.card G / 2) = 1 := by
  classical
  have ha := addOrderOf_sub_eq_two_of_hasFractionalRevivalAt h
  obtain ⟨hc0, hc1, -, -⟩ := card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
  obtain ⟨-, h2⟩ := addOrderOf_eq_two_iff.mp ha
  obtain ⟨heig0, heig1⟩ := exp_addCayleyAdjEig_charSet_of_hasFractionalRevivalAt h
  rw [show (α + β) ^ (Fintype.card G / 2) = ∏ χ ∈ charFinset0 (x - y),
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) by
      rw [Finset.prod_congr rfl fun χ hχ ↦ heig0 χ (mem_charSet0_of_finset hχ),
        Finset.prod_const, hc0],
    show (α - β) ^ (Fintype.card G / 2) = ∏ χ ∈ charFinset1 (x - y),
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) by
      rw [Finset.prod_congr rfl fun χ hχ ↦ heig1 χ (mem_charSet1_of_finset hχ),
        Finset.prod_const, hc1],
    ← Finset.prod_union (disjoint_charFinset0_charFinset1 _),
    charFinset0_union_charFinset1_of_two_nsmul h2, ← Complex.exp_sum, ← Finset.mul_sum,
    ← Complex.ofReal_sum, SimpleGraph.sum_addCayleyAdjEig_eq_zero, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero]

/-- Whenever `SimpleGraph.addCayleyAdjSet S` contains an element distinct from `x - y`, any
time `t` of `(α, β)`-fractional revival from `x` to `y` satisfies `t / (2 * π) ∈ ℚ`. -/
theorem div_two_pi_mem_rat_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t)
    (hz : ∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ x - y) :
    t / (2 * Real.pi) ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  classical
  have ha := addOrderOf_sub_eq_two_of_hasFractionalRevivalAt h
  obtain ⟨_, hc1, hdvd2, hne1⟩ := card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
  obtain ⟨heig0, heig1⟩ := exp_addCayleyAdjEig_charSet_of_hasFractionalRevivalAt h
  set m : ℕ := Fintype.card G / 2
  have hm_pos : 0 < m := hc1 ▸ Finset.card_pos.mpr hne1
  have h2m : 2 * (m : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd2
  have he0 := heig0 0 (by simp [mem_charSet0_iff])
  rw [addCayleyAdjEig_zero_eq_cayleyDeg, Complex.ofReal_natCast] at he0
  have hexp_one : Complex.exp (Complex.I * ((t * ((m : ℝ) * (cayleyDeg S : ℝ) +
      ∑ χ ∈ charFinset1 (x - y), SimpleGraph.addCayleyAdjEig S χ) : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((t * ((m : ℝ) * (cayleyDeg S : ℝ) +
          ∑ χ ∈ charFinset1 (x - y), SimpleGraph.addCayleyAdjEig S χ) : ℝ) : ℂ) =
        (m : ℂ) * (Complex.I * (t : ℂ) * (cayleyDeg S : ℂ)) + ∑ χ ∈ charFinset1 (x - y),
          Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ) by
        rw [← Finset.mul_sum, ← Complex.ofReal_sum]; push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_sum, he0,
      Finset.prod_congr rfl fun χ hχ ↦ heig1 χ (mem_charSet1_of_finset hχ),
      Finset.prod_const, hc1]
    exact pow_half_card_mul_eq_one_of_hasFractionalRevivalAt h
  obtain ⟨z, hzS, hza⟩ := hz
  set T : Finset G := Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet S)
  have hdeg_eq : cayleyDeg S = T.card := by rw [cayleyDeg_def]
  have hzT : z ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzS⟩
  have hcoeff_pos : ∃ N : ℕ, 0 < N ∧ (m : ℝ) * (cayleyDeg S : ℝ) +
      (∑ χ ∈ charFinset1 (x - y), SimpleGraph.addCayleyAdjEig S χ) = (N : ℝ) := by
    rw [sum_charFinset1_addCayleyAdjEig S ha]
    by_cases haS : x - y ∈ SimpleGraph.addCayleyAdjSet S
    · have haT : x - y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS⟩
      have hcard2 : 2 ≤ cayleyDeg S :=
        hdeg_eq ▸ Finset.one_lt_card_iff.mpr ⟨z, x - y, hzT, haT, hza⟩
      refine ⟨m * (cayleyDeg S - 1), Nat.mul_pos hm_pos (by omega), ?_⟩
      simp only [haS, ↓reduceIte, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ cayleyDeg S),
        Nat.cast_one]; linarith [h2m]
    · have hcard1 : 1 ≤ cayleyDeg S := hdeg_eq ▸ Finset.card_pos.mpr ⟨z, hzT⟩
      exact ⟨m * cayleyDeg S, Nat.mul_pos hm_pos (by omega), by simp [haS]⟩
  obtain ⟨N, hN_pos, hN_eq⟩ := hcoeff_pos
  rw [hN_eq] at hexp_one
  obtain ⟨k, hk⟩ := real_eq_int_of_exp_I_mul_eq_one hexp_one
  refine ⟨(k : ℚ) / (N : ℚ), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ← hk, mul_div_right_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]

/-- Rationality of `t / (2 * π)` under proper fractional revival when
`∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ x - y`. -/
theorem div_two_pi_mem_rat_of_hasProperFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β x y t)
    (hz : ∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ x - y) :
    t / (2 * Real.pi) ∈ Set.range (Rat.cast : ℚ → ℝ) :=
  div_two_pi_mem_rat_of_hasFractionalRevivalAt h.hasFractionalRevivalAt hz

/-- Under proper fractional revival with `∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ x - y`,
`exp (i t)` is a complex root of unity. -/
theorem exists_pow_exp_I_mul_eq_one_of_hasProperFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β x y t)
    (hz : ∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ x - y) :
    ∃ m : ℕ, 0 < m ∧ Complex.exp (Complex.I * (t : ℂ)) ^ m = 1 := by
  obtain ⟨q, hq⟩ := div_two_pi_mem_rat_of_hasProperFractionalRevivalAt h hz
  refine ⟨q.den, q.den_pos, exp_I_mul_pow_eq_one_of_mul_eq_int (k := q.num) ?_⟩
  rw [← hq, Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]

/-- Any finite abelian Cayley graph admitting `(α, β)`-fractional revival is integral. -/
theorem isIntegral_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    (SimpleGraph.addCayley S).IsIntegral := by
  classical
  have ha := addOrderOf_sub_eq_two_of_hasFractionalRevivalAt h
  obtain ⟨-, h2⟩ := addOrderOf_eq_two_iff.mp ha
  rw [SimpleGraph.isIntegral_addCayley_iff]
  by_cases hz : ∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ x - y
  · obtain ⟨qT, hqT⟩ := div_two_pi_mem_rat_of_hasFractionalRevivalAt h hz
    have hqT_ne : (qT : ℝ) ≠ 0 :=
      hqT.symm ▸ div_ne_zero h.t_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    obtain ⟨_, hc1, -, hne1⟩ := card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
    set m : ℕ := Fintype.card G / 2
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hc1 ▸ Finset.card_pos.mpr hne1).ne'
    obtain ⟨heig0, heig1⟩ := exp_addCayleyAdjEig_charSet_of_hasFractionalRevivalAt h
    have he0 := heig0 0 (by simp [mem_charSet0_iff])
    rw [addCayleyAdjEig_zero_eq_cayleyDeg] at he0
    intro χ
    have hrat_real : ∃ qχ : ℚ, (qχ : ℝ) = SimpleGraph.addCayleyAdjEig S χ := by
      rcases addChar_apply_eq_one_or_neg_one_of_two_nsmul h2 χ with hχ0 | hχ1
      · obtain ⟨k, hk⟩ := exists_int_of_exp_I_mul_eq
          ((heig0 χ ((mem_charSet0_iff _ χ).mpr hχ0)).trans he0.symm)
        rw [← hqT] at hk
        refine ⟨(cayleyDeg S : ℚ) + (k : ℚ) / qT, ?_⟩
        rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_intCast, ← hk,
          mul_div_cancel_left₀ _ hqT_ne, add_sub_cancel]
      · have hpow : Complex.exp (Complex.I * ((t * ((m : ℝ) * ((cayleyDeg S : ℝ) +
            SimpleGraph.addCayleyAdjEig S χ)) : ℝ) : ℂ)) = 1 := by
          rw [show Complex.I * ((t * ((m : ℝ) * ((cayleyDeg S : ℝ) +
              SimpleGraph.addCayleyAdjEig S χ)) : ℝ) : ℂ) =
              (m : ℂ) * (Complex.I * (t : ℂ) * ((cayleyDeg S : ℝ) : ℂ)) +
                (m : ℂ) * (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) by
              push_cast; ring,
            Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, he0,
            heig1 χ ((mem_charSet1_iff _ χ).mpr hχ1)]
          exact pow_half_card_mul_eq_one_of_hasFractionalRevivalAt h
        obtain ⟨k, hk⟩ := real_eq_int_of_exp_I_mul_eq_one hpow
        rw [mul_div_right_comm, ← hqT] at hk
        refine ⟨(k : ℚ) / ((m : ℚ) * qT) - (cayleyDeg S : ℚ), ?_⟩
        rw [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
          Rat.cast_natCast, ← hk, show (qT : ℝ) * ((m : ℝ) * ((cayleyDeg S : ℝ) +
            SimpleGraph.addCayleyAdjEig S χ)) / ((m : ℝ) * (qT : ℝ)) =
            (cayleyDeg S : ℝ) + SimpleGraph.addCayleyAdjEig S χ by field_simp [hm_ne, hqT_ne],
          add_sub_cancel_left]
    obtain ⟨qχ, hqχ⟩ := hrat_real
    obtain ⟨k, hk⟩ :=
      PaperLib.RingHom.mem_range_intCast_of_mem_range_ratCast_of_isIntegral
        ⟨qχ, by simp [← hqχ]⟩ (isIntegral_addCayleyAdjEig S χ)
    exact ⟨k, Complex.ofReal_injective (by simpa using hk)⟩
  · push Not at hz
    intro χ
    set T : Finset G := Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet S)
    have hsub : T ⊆ {x - y} := fun s hs ↦
      Finset.mem_singleton.mpr (hz s (Finset.mem_filter.mp hs).2)
    have heig : (SimpleGraph.addCayleyAdjEig S χ : ℂ) = ∑ s ∈ T, χ s :=
      SimpleGraph.ofReal_addCayleyAdjEig S χ
    rcases Finset.subset_singleton_iff.mp hsub with hT0 | hT1
    · rw [hT0, Finset.sum_empty] at heig
      exact ⟨0, Complex.ofReal_injective (by simpa using heig.symm)⟩
    · rw [hT1, Finset.sum_singleton] at heig
      rcases addChar_apply_eq_one_or_neg_one_of_two_nsmul h2 χ with hχ0 | hχ1
      · exact ⟨1, Complex.ofReal_injective (by simpa [hχ0] using heig.symm)⟩
      · exact ⟨-1, Complex.ofReal_injective (by simpa [hχ1] using heig.symm)⟩

/-- Any finite abelian Cayley graph admitting proper `(α, β)`-fractional revival is integral. -/
theorem isIntegral_of_hasProperFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β x y t) :
    (SimpleGraph.addCayley S).IsIntegral :=
  isIntegral_of_hasFractionalRevivalAt h.hasFractionalRevivalAt

end WalkFourierAndIntegrality

end FourierAndIntegrality

/-! ### 3. Necessary and Sufficient Spectral Criterion and Phase Normalization -/

section SpectralCharacterizationAndRemark

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private lemma hasFractionalRevivalAt_of_charSet_exp {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} (hβ : β ≠ 0) {x y : G} {t : ℝ}
    (ha : addOrderOf (x - y) = 2)
    (h0 : ∀ χ ∈ charSet0 (x - y),
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = α + β)
    (h1 : ∀ χ ∈ charSet1 (x - y),
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = α - β) :
    (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t := by
  classical
  obtain ⟨ha_ne, h2⟩ := addOrderOf_eq_two_iff.mp ha
  obtain ⟨hc0, hc1, hdvd2, ⟨χ₁, hχ₁⟩⟩ :=
    card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
  have hnorm_plus : ‖α + β‖ = 1 := by
    rw [← h0 0 (by simp [mem_charSet0_iff]), show Complex.I * (t : ℂ) *
        (SimpleGraph.addCayleyAdjEig S 0 : ℂ) =
          ((t * SimpleGraph.addCayleyAdjEig S 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_minus : ‖α - β‖ = 1 := by
    rw [← h1 χ₁ (mem_charSet1_of_finset hχ₁), show Complex.I * (t : ℂ) *
        (SimpleGraph.addCayleyAdjEig S χ₁ : ℂ) =
          ((t * SimpleGraph.addCayleyAdjEig S χ₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    have hp := Complex.normSq_eq_norm_sq (α + β); have hm := Complex.normSq_eq_norm_sq (α - β)
    have ha_nsq := Complex.normSq_eq_norm_sq α; have hb_nsq := Complex.normSq_eq_norm_sq β
    rw [hnorm_plus, one_pow] at hp; rw [hnorm_minus, one_pow] at hm
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im] at hp hm ha_nsq hb_nsq; nlinarith
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2m : (2 : ℂ) * ((Fintype.card G / 2 : ℕ) : ℂ) = (Fintype.card G : ℂ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd2
  have hxx : (SimpleGraph.addCayley S).quantumWalk t x x = α := by
    rw [SimpleGraph.addCayley_quantumWalk_apply, sub_self]
    simp_rw [AddChar.map_zero_eq_one, mul_one]
    rw [← charFinset0_union_charFinset1_of_two_nsmul h2,
      Finset.sum_union (disjoint_charFinset0_charFinset1 _),
      Finset.sum_congr rfl fun χ hχ ↦ h0 χ (mem_charSet0_of_finset hχ),
      Finset.sum_congr rfl fun χ hχ ↦ h1 χ (mem_charSet1_of_finset hχ)]
    simp only [Finset.sum_const, hc0, hc1, nsmul_eq_mul]
    field_simp [hcard_ne]; linear_combination α * h2m
  have hxy : (SimpleGraph.addCayley S).quantumWalk t x y = β := by
    rw [SimpleGraph.addCayley_quantumWalk_apply,
      ← charFinset0_union_charFinset1_of_two_nsmul h2,
      Finset.sum_union (disjoint_charFinset0_charFinset1 _),
      Finset.sum_congr rfl fun χ hχ ↦ show
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) * χ (x - y) =
          α + β by
          rw [h0 χ (mem_charSet0_of_finset hχ), (mem_charFinset0_iff _ χ).mp hχ, mul_one],
      Finset.sum_congr rfl fun χ hχ ↦ show
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) * χ (x - y) =
          -(α - β) by
          rw [h1 χ (mem_charSet1_of_finset hχ), (mem_charFinset1_iff _ χ).mp hχ, mul_neg_one]]
    simp only [Finset.sum_const, hc0, hc1, nsmul_eq_mul]
    field_simp [hcard_ne]; linear_combination β * h2m
  exact ((SimpleGraph.addCayley S).hasFractionalRevivalAt_iff_entries α β x y t).mpr
    ⟨sub_ne_zero.mp ha_ne, hβ, hnorm, hxx, hxy⟩

/-- Necessary and sufficient spectral condition for `(α, β)`-fractional revival (`β ≠ 0`) on
`SimpleGraph.addCayley S`. -/
theorem hasFractionalRevivalAt_addCayley_iff (S : Set G)
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} (hβ : β ≠ 0) (x y : G) (t : ℝ) :
    (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t ↔
      addOrderOf (x - y) = 2 ∧
      (SimpleGraph.addCayley S).IsIntegral ∧
      (∀ χ ∈ charSet0 (x - y),
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = α + β) ∧
      (∀ χ ∈ charSet1 (x - y),
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = α - β) := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, _, h0, h1⟩ ↦ hasFractionalRevivalAt_of_charSet_exp hβ ha h0 h1⟩
  obtain ⟨h0, h1⟩ := exp_addCayleyAdjEig_charSet_of_hasFractionalRevivalAt h
  exact ⟨addOrderOf_sub_eq_two_of_hasFractionalRevivalAt h,
    isIntegral_of_hasFractionalRevivalAt h, h0, h1⟩

/-- Necessary and sufficient spectral condition for proper `(α, β)`-fractional revival (`α ≠ 0`
and `β ≠ 0`) on `SimpleGraph.addCayley S`. -/
theorem hasProperFractionalRevivalAt_addCayley_iff (S : Set G)
    [DecidableRel (SimpleGraph.addCayley S).Adj] {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (x y : G) (t : ℝ) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β x y t ↔
      addOrderOf (x - y) = 2 ∧
      (SimpleGraph.addCayley S).IsIntegral ∧
      (∀ χ ∈ charSet0 (x - y),
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = α + β) ∧
      (∀ χ ∈ charSet1 (x - y),
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = α - β) := by
  rw [hasProperFractionalRevivalAt_def, and_iff_right hα,
    hasFractionalRevivalAt_addCayley_iff S hβ x y t]

/-- Symmetric-connection-set formulation of the proper fractional revival characterization on
`SimpleGraph.addCayley S` when `-S = S` and `(0 : G) ∉ S`. -/
theorem hasProperFractionalRevivalAt_addCayley_of_symm_iff {S : Set G} [DecidablePred (· ∈ S)]
    [DecidableRel (SimpleGraph.addCayley S).Adj] (hSymm : -S = S) (h0 : (0 : G) ∉ S)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (x y : G) (t : ℝ) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β x y t ↔
      Even (Fintype.card G) ∧
      addOrderOf (x - y) = 2 ∧
      (SimpleGraph.addCayley S).IsIntegral ∧
      (∀ χ ∈ charSet0 (x - y),
        Complex.exp (Complex.I * (t : ℂ) * ∑ s ∈ Finset.univ.filter (· ∈ S), χ s) = α + β) ∧
      (∀ χ ∈ charSet1 (x - y),
        Complex.exp (Complex.I * (t : ℂ) * ∑ s ∈ Finset.univ.filter (· ∈ S), χ s) = α - β) := by
  rw [hasProperFractionalRevivalAt_addCayley_iff S hα hβ x y t]
  simp_rw [← SimpleGraph.ofReal_addCayleyAdjEig_eq_sum hSymm h0]
  exact ⟨fun ⟨ha, hInt, hc0, hc1⟩ ↦
    ⟨even_iff_two_dvd.mpr (card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha).2.2.1,
      ha, hInt, hc0, hc1⟩,
    fun ⟨_, ha, hInt, hc0, hc1⟩ ↦ ⟨ha, hInt, hc0, hc1⟩⟩

/-- Phase-factoring equivalence for fractional revival on any finite simple graph: `(α, β)` can
always be factored as `(e^{i θ} α₀, e^{i θ} β₀)` with `θ, α₀ : ℝ` and `β₀ : ℂ`. -/
theorem exists_hasFractionalRevivalAt_iff_phase {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V) (t : ℝ) :
    (∃ α β : ℂ, H.HasFractionalRevivalAt α β x y t) ↔
      ∃ (θ α₀ : ℝ) (β₀ : ℂ), H.HasFractionalRevivalAt
        (Complex.exp (Complex.I * (θ : ℂ)) * (α₀ : ℂ))
        (Complex.exp (Complex.I * (θ : ℂ)) * β₀) x y t := by
  refine ⟨fun ⟨α, β, h⟩ ↦ ⟨Complex.arg α, ‖α‖,
    Complex.exp (-(Complex.I * (Complex.arg α : ℂ))) * β, ?_⟩, fun ⟨θ, α₀, β₀, h⟩ ↦ ⟨_, _, h⟩⟩
  have hα : Complex.exp (Complex.I * (Complex.arg α : ℂ)) * (‖α‖ : ℂ) = α := by
    rw [mul_comm, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  have hβ : Complex.exp (Complex.I * (Complex.arg α : ℂ)) *
      (Complex.exp (-(Complex.I * (Complex.arg α : ℂ))) * β) = β := by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rwa [hα, hβ]

/-- Phase-factoring equivalence for proper fractional revival on any finite simple graph. -/
theorem exists_hasProperFractionalRevivalAt_iff_phase {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V) (t : ℝ) :
    (∃ α β : ℂ, HasProperFractionalRevivalAt H α β x y t) ↔
      ∃ (θ α₀ : ℝ) (β₀ : ℂ), HasProperFractionalRevivalAt H
        (Complex.exp (Complex.I * (θ : ℂ)) * (α₀ : ℂ))
        (Complex.exp (Complex.I * (θ : ℂ)) * β₀) x y t := by
  refine ⟨fun ⟨α, β, h⟩ ↦ ⟨Complex.arg α, ‖α‖,
    Complex.exp (-(Complex.I * (Complex.arg α : ℂ))) * β, ?_⟩, fun ⟨θ, α₀, β₀, h⟩ ↦ ⟨_, _, h⟩⟩
  have hα : Complex.exp (Complex.I * (Complex.arg α : ℂ)) * (‖α‖ : ℂ) = α := by
    rw [mul_comm, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  have hβ : Complex.exp (Complex.I * (Complex.arg α : ℂ)) *
      (Complex.exp (-(Complex.I * (Complex.arg α : ℂ))) * β) = β := by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rwa [hα, hβ]

/-- Phase-normalized proper fractional revival `e^{i θ} (α₀, β₀)` with `θ, α₀ ∈ ℝ` forces
`β₀` to be purely imaginary (`β₀.re = 0`) and `θ / π` to be rational. -/
theorem re_eq_zero_and_div_pi_mem_rat_of_phase_properFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {θ α₀ : ℝ} {β₀ : ℂ} {x y : G} {t : ℝ}
    (h : HasProperFractionalRevivalAt (SimpleGraph.addCayley S)
      (Complex.exp (Complex.I * (θ : ℂ)) * (α₀ : ℂ))
      (Complex.exp (Complex.I * (θ : ℂ)) * β₀) x y t) :
    β₀.re = 0 ∧ θ / Real.pi ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  obtain ⟨hα_ne, hfr⟩ := (hasProperFractionalRevivalAt_def _ _ _ x y t).mp h
  have hunit : star (Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp [Complex.conj_ofReal]
  have horth := hfr.addCayley_alpha_mul_star_beta_add
  rw [show Complex.exp (Complex.I * (θ : ℂ)) * (α₀ : ℂ) *
        star (Complex.exp (Complex.I * (θ : ℂ)) * β₀) +
      star (Complex.exp (Complex.I * (θ : ℂ)) * (α₀ : ℂ)) *
        (Complex.exp (Complex.I * (θ : ℂ)) * β₀) =
      (α₀ : ℂ) * (star (Complex.exp (Complex.I * (θ : ℂ))) *
        Complex.exp (Complex.I * (θ : ℂ))) * (star β₀ + β₀) by
      simp only [star_mul]; rw [show star (α₀ : ℂ) = (α₀ : ℂ) by simp]; ring,
    hunit, mul_one] at horth
  have hβ₀_re : β₀.re = 0 := by
    have hre := congrArg Complex.re
      ((mul_eq_zero.mp horth).resolve_left (right_ne_zero_of_mul hα_ne))
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
    linarith
  refine ⟨hβ₀_re, ?_⟩
  have hβ₀_eq : β₀ = (β₀.im : ℂ) * Complex.I := Complex.ext (by simp [hβ₀_re]) (by simp)
  have hnorm_e : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hsq_sum : α₀ ^ 2 + β₀.im ^ 2 = 1 := by
    have hn := hfr.norm_sq_add_norm_sq
    rwa [norm_mul, norm_mul, hnorm_e, one_mul, one_mul, Complex.norm_real, hβ₀_eq, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hn
  have hprod_one : ((α₀ : ℂ) + β₀) * ((α₀ : ℂ) - β₀) = 1 := by
    rw [hβ₀_eq]
    have hsq_c : (α₀ : ℂ) ^ 2 + (β₀.im : ℂ) ^ 2 = 1 := by exact_mod_cast hsq_sum
    linear_combination hsq_c - (β₀.im : ℂ) ^ 2 * Complex.I_sq
  have ha := addOrderOf_sub_eq_two_of_hasFractionalRevivalAt hfr
  obtain ⟨-, -, -, ⟨χ₁, hχ₁⟩⟩ := card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
  obtain ⟨heig0, heig1⟩ := exp_addCayleyAdjEig_charSet_of_hasFractionalRevivalAt hfr
  have he0 := heig0 0 (by simp [mem_charSet0_iff])
  rw [addCayleyAdjEig_zero_eq_cayleyDeg, Complex.ofReal_natCast] at he0
  have hexp_eq : Complex.exp (Complex.I *
      ((t * ((cayleyDeg S : ℝ) + SimpleGraph.addCayleyAdjEig S χ₁) - 2 * θ : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I *
          ((t * ((cayleyDeg S : ℝ) + SimpleGraph.addCayleyAdjEig S χ₁) - 2 * θ : ℝ) : ℂ) =
        (Complex.I * (t : ℂ) * (cayleyDeg S : ℂ) +
          Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ₁ : ℂ)) +
          (-(Complex.I * (θ : ℂ)) + -(Complex.I * (θ : ℂ))) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, he0,
      heig1 χ₁ (mem_charSet1_of_finset hχ₁), Complex.exp_neg]
    field_simp [Complex.exp_ne_zero (Complex.I * (θ : ℂ))]; exact hprod_one
  obtain ⟨k, hk⟩ := real_eq_int_of_exp_I_mul_eq_one hexp_eq
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hreal_eq := (div_eq_iff (mul_ne_zero two_ne_zero hpi_ne)).mp hk
  by_cases hz : ∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ x - y
  · obtain ⟨qT, hqT⟩ := div_two_pi_mem_rat_of_hasFractionalRevivalAt hfr hz
    rw [show t = (qT : ℝ) * (2 * Real.pi) by
        rw [hqT, div_mul_cancel₀ t (mul_ne_zero two_ne_zero hpi_ne)],
      ← coe_intCayleyEig (isIntegral_of_hasFractionalRevivalAt hfr) χ₁] at hreal_eq
    refine ⟨qT * ((cayleyDeg S : ℚ) + (intCayleyEig S χ₁ : ℚ)) - (k : ℚ), ?_⟩
    push_cast; exact eq_div_of_mul_eq hpi_ne (by linarith [hreal_eq])
  · push Not at hz
    classical
    have hsum_zero : (cayleyDeg S : ℝ) + SimpleGraph.addCayleyAdjEig S χ₁ = 0 :=
      Complex.ofReal_injective <| by
        rw [Complex.ofReal_add, Complex.ofReal_zero, ← addCayleyAdjEig_zero_eq_cayleyDeg,
          SimpleGraph.ofReal_addCayleyAdjEig, SimpleGraph.ofReal_addCayleyAdjEig,
          ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun s hs ↦ by
          rw [AddChar.zero_apply, hz s (Finset.mem_filter.mp hs).2,
            (mem_charFinset1_iff _ χ₁).mp hχ₁, add_neg_cancel]
    rw [hsum_zero, mul_zero, zero_sub] at hreal_eq
    exact ⟨-(k : ℚ), by push_cast; exact eq_div_of_mul_eq hpi_ne (by linarith [hreal_eq])⟩

/-- Canonical phase-normalized characterization of proper fractional revival on
`SimpleGraph.addCayley S`: amplitudes take the form `(e^{i θ} α₀, e^{i θ} (b₀ i))` with real
`θ, α₀, b₀` and `θ / π ∈ ℚ`. -/
theorem exists_hasProperFractionalRevivalAt_addCayley_iff_phase (S : Set G)
    [DecidableRel (SimpleGraph.addCayley S).Adj] (x y : G) (t : ℝ) :
    (∃ α β : ℂ, HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β x y t) ↔
      ∃ θ α₀ b₀ : ℝ, θ / Real.pi ∈ Set.range (Rat.cast : ℚ → ℝ) ∧
        HasProperFractionalRevivalAt (SimpleGraph.addCayley S)
          (Complex.exp (Complex.I * (θ : ℂ)) * (α₀ : ℂ))
          (Complex.exp (Complex.I * (θ : ℂ)) * ((b₀ : ℂ) * Complex.I)) x y t := by
  rw [exists_hasProperFractionalRevivalAt_iff_phase]
  refine ⟨fun ⟨θ, α₀, β₀, h⟩ ↦ ?_, fun ⟨θ, α₀, b₀, _, h⟩ ↦ ⟨θ, α₀, (b₀ : ℂ) * Complex.I, h⟩⟩
  obtain ⟨hre, hrat⟩ := re_eq_zero_and_div_pi_mem_rat_of_phase_properFractionalRevivalAt h
  have hβ₀ : β₀ = (β₀.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
  exact ⟨θ, α₀, β₀.im, hrat, hβ₀ ▸ h⟩

end SpectralCharacterizationAndRemark

/-! ### 4. Spectral GCD Divisibility, `ZMod 2` Sharpness, and `M = 1` Obstruction -/

section SpectralGcdAndObstructions

private lemma exists_int_mul_nat_gcd {T : ℝ} {u v : ℕ}
    (hu : ∃ k : ℤ, T * (u : ℝ) = k) (hv : ∃ k : ℤ, T * (v : ℝ) = k) :
    ∃ k : ℤ, T * ((u.gcd v : ℕ) : ℝ) = k := by
  obtain ⟨ku, hku⟩ := hu; obtain ⟨kv, hkv⟩ := hv
  have hbez : ((u.gcd v : ℕ) : ℝ) =
      (u : ℝ) * (Nat.gcdA u v : ℝ) + (v : ℝ) * (Nat.gcdB u v : ℝ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab u v
  refine ⟨ku * Nat.gcdA u v + kv * Nat.gcdB u v, ?_⟩
  rw [hbez]; push_cast
  linear_combination (Nat.gcdA u v : ℝ) * hku + (Nat.gcdB u v : ℝ) * hkv

private lemma exists_int_mul_finset_gcd {ι : Type*} (s : Finset ι) (f : ι → ℤ) (T : ℝ)
    (h : ∀ i ∈ s, ∃ k : ℤ, T * (f i : ℝ) = k) :
    ∃ k : ℤ, T * ((s.gcd fun i ↦ (f i).natAbs : ℕ) : ℝ) = k := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons a s _ ih =>
    obtain ⟨ka, hka⟩ := h a (Finset.mem_cons_self a s)
    rw [Finset.gcd_cons, gcd_eq_nat_gcd]
    refine exists_int_mul_nat_gcd ?_ (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))
    rcases Int.natAbs_eq (f a) with hpos | hneg
    · have hr : (f a : ℝ) = (((f a).natAbs : ℕ) : ℝ) := by
        simpa [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) hpos
      exact ⟨ka, hr ▸ hka⟩
    · have hr : (f a : ℝ) = -(((f a).natAbs : ℕ) : ℝ) := by
        simpa [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) hneg
      exact ⟨-ka, by rw [Int.cast_neg]; linarith [hka, congrArg (T * ·) hr]⟩

private lemma exists_ne_in_addCayleyAdjSet_of_connected {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Set G} (hConn : (SimpleGraph.addCayley S).Connected) (hCard : 2 < Fintype.card G)
    {a : G} (ha : addOrderOf a = 2) :
    ∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ a := by
  classical
  by_contra hsub; push Not at hsub
  obtain ⟨-, h2⟩ := addOrderOf_eq_two_iff.mp ha
  have hpair_lt : ({0, a} : Finset G).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ]; exact lt_of_le_of_lt Finset.card_le_two hCard
  obtain ⟨v, -, hv_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
  have hwalk_mem : ∀ {u w : G}, (SimpleGraph.addCayley S).Walk u w →
      u ∈ ({0, a} : Finset G) → w ∈ ({0, a} : Finset G) := by
    intro u w p
    induction p with
    | nil => exact id
    | @cons u u' w hadj p ih =>
      intro hu; apply ih
      have hu' : u' = u + a := by
        rw [← hsub (u' - u) ((SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet S).mp hadj),
          add_sub_cancel]
      rcases Finset.mem_insert.mp hu with rfl | hua
      · rw [hu', zero_add]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
      · rw [Finset.mem_singleton.mp hua] at hu'
        rw [hu', ← two_nsmul, h2]; exact Finset.mem_insert_self 0 {a}
  exact hv_notMem (hwalk_mem (hConn.preconnected 0 v).some (Finset.mem_insert_self 0 {a}))

section GeneralAbelian

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- On an integral abelian Cayley graph, `(α, β)`-fractional revival from `x` to `y` at time `t`
implies `(t / (2 * π)) * spectralGcd S (x - y) ∈ ℤ`. -/
theorem exists_int_mul_spectralGcd_of_hasFractionalRevivalAt {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    ∃ k : ℤ, (t / (2 * Real.pi)) * (spectralGcd S (x - y) : ℝ) = k := by
  obtain ⟨h0, h1⟩ := exp_addCayleyAdjEig_charSet_of_hasFractionalRevivalAt h
  have hd0 := h0 0 (by simp [mem_charSet0_iff])
  rw [addCayleyAdjEig_zero_eq_cayleyDeg] at hd0
  rw [spectralGcd_def]
  refine exists_int_mul_nat_gcd ?_ ?_
  · rw [spectralGcd0_def]
    refine exists_int_mul_finset_gcd (charFinset0 (x - y))
      (fun χ ↦ (cayleyDeg S : ℤ) - intCayleyEig S χ) (t / (2 * Real.pi)) fun χ hχ ↦ ?_
    have hχ0 := h0 χ (mem_charSet0_of_finset hχ)
    rw [← coe_intCayleyEig hInt χ] at hχ0
    obtain ⟨k, hk⟩ := exists_int_of_exp_I_mul_eq (hd0.trans hχ0.symm)
    exact ⟨k, by push_cast; exact hk⟩
  · rw [spectralGcd1_def]
    refine exists_int_mul_finset_gcd (charFinset1 (x - y) ×ˢ charFinset1 (x - y))
      (fun p ↦ intCayleyEig S p.1 - intCayleyEig S p.2) (t / (2 * Real.pi)) fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have he1 := h1 p.1 (mem_charSet1_of_finset hp1)
    have he2 := h1 p.2 (mem_charSet1_of_finset hp2)
    rw [← coe_intCayleyEig hInt p.1] at he1; rw [← coe_intCayleyEig hInt p.2] at he2
    obtain ⟨k, hk⟩ := exists_int_of_exp_I_mul_eq (he1.trans he2.symm)
    exact ⟨k, by push_cast; exact hk⟩

/-- On an integral abelian Cayley graph, `(α, β)`-fractional revival from `x` to `y` at time `t`
implies `exp (i t) ^ spectralGcd S (x - y) = 1`. -/
theorem exp_I_mul_pow_spectralGcd_eq_one {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    Complex.exp (Complex.I * (t : ℂ)) ^ spectralGcd S (x - y) = 1 := by
  obtain ⟨k, hk⟩ := exists_int_mul_spectralGcd_of_hasFractionalRevivalAt hInt h
  exact exp_I_mul_pow_eq_one_of_mul_eq_int hk

/-- On an integral abelian Cayley graph `SimpleGraph.addCayley S`, if `a` has order
`2` and `SimpleGraph.addCayleyAdjSet S` contains an element `z ≠ a`, then `spectralGcd S a` is
positive and divides `Fintype.card G`. -/
theorem spectralGcd_pos_and_dvd_card {S : Set G} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {a : G} (ha : addOrderOf a = 2)
    (hz : ∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ a) :
    0 < spectralGcd S a ∧ spectralGcd S a ∣ Fintype.card G := by
  classical
  obtain ⟨z, hzS, hza⟩ := hz
  have hz0 : z ≠ 0 := fun h0 ↦ SimpleGraph.zero_notMem_addCayleyAdjSet S (h0 ▸ hzS)
  obtain ⟨_, h2⟩ := addOrderOf_eq_two_iff.mp ha
  obtain ⟨-, -, -, ⟨χ₁, hχ₁⟩⟩ := card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
  set M : ℕ := spectralGcd S a
  set T : Finset G := Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet S)
  have hinv_sum : ∑ χ : AddChar G ℂ, (intCayleyEig S χ : ℂ) * χ (-z) =
      (Fintype.card G : ℂ) := by
    have hterm : ∀ χ : AddChar G ℂ, (intCayleyEig S χ : ℂ) * χ (-z) = ∑ s ∈ T, χ (s - z) :=
      fun χ ↦ by
        rw [← Complex.ofReal_intCast, coe_intCayleyEig hInt χ,
          SimpleGraph.ofReal_addCayleyAdjEig, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [sub_eq_add_neg, χ.map_add_eq_mul]
    simp_rw [hterm]; rw [Finset.sum_comm]
    have hs_inner : ∀ s ∈ T, (∑ χ : AddChar G ℂ, χ (s - z)) =
        if s = z then (Fintype.card G : ℂ) else 0 := fun s _ ↦ by
      rw [AddChar.sum_apply_eq_ite]; by_cases hsz : s = z <;> simp [hsz, sub_eq_zero]
    rw [Finset.sum_congr rfl hs_inner, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzS⟩) hc]
  set t₀ : AddChar G ℂ → ℤ := fun χ ↦ ((cayleyDeg S : ℤ) - intCayleyEig S χ) / (M : ℤ)
  set s₁ : AddChar G ℂ → ℤ := fun χ ↦ (intCayleyEig S χ₁ - intCayleyEig S χ) / (M : ℤ)
  have heig0 : ∀ χ ∈ charFinset0 a,
      (intCayleyEig S χ : ℂ) = (cayleyDeg S : ℂ) - (M : ℂ) * (t₀ χ : ℂ) := fun χ hχ ↦ by
    have hmul := Int.mul_ediv_cancel' (spectralGcd_dvd_deg_sub_eig (S := S) hχ)
    exact_mod_cast (by linarith : intCayleyEig S χ = (cayleyDeg S : ℤ) - (M : ℤ) * t₀ χ)
  have heig1 : ∀ χ ∈ charFinset1 a,
      (intCayleyEig S χ : ℂ) = (intCayleyEig S χ₁ : ℂ) - (M : ℂ) * (s₁ χ : ℂ) := fun χ hχ ↦ by
    have hmul := Int.mul_ediv_cancel' (spectralGcd_dvd_eig_sub_eig (S := S) hχ₁ hχ)
    exact_mod_cast (by linarith : intCayleyEig S χ = intCayleyEig S χ₁ - (M : ℤ) * s₁ χ)
  have hneg_nea : -z ≠ a := fun hna ↦ hza (by
    have haa : a + a = 0 := by rwa [← two_nsmul]
    rw [← neg_neg z, hna, ← add_zero (-a), ← haa]; abel)
  obtain ⟨hsum0_z, hsum1_z⟩ :=
    sum_charFinset0_and_charFinset1_apply_eq_zero ha (neg_ne_zero.mpr hz0) hneg_nea
  rw [← charFinset0_union_charFinset1_of_two_nsmul h2,
    Finset.sum_union (disjoint_charFinset0_charFinset1 a),
    show ∑ χ ∈ charFinset0 a, (intCayleyEig S χ : ℂ) * χ (-z) =
        -(M : ℂ) * ∑ χ ∈ charFinset0 a, (t₀ χ : ℂ) * χ (-z) by
      rw [Finset.sum_congr rfl fun χ hχ ↦ by rw [heig0 χ hχ, sub_mul], Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum0_z, mul_zero, zero_sub, neg_mul, Finset.mul_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun χ _ ↦ by ring),
    show ∑ χ ∈ charFinset1 a, (intCayleyEig S χ : ℂ) * χ (-z) =
        -(M : ℂ) * ∑ χ ∈ charFinset1 a, (s₁ χ : ℂ) * χ (-z) by
      rw [Finset.sum_congr rfl fun χ hχ ↦ by rw [heig1 χ hχ, sub_mul], Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum1_z, mul_zero, zero_sub, neg_mul, Finset.mul_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun χ _ ↦ by ring)] at hinv_sum
  set W : ℂ := -((∑ χ ∈ charFinset0 a, (t₀ χ : ℂ) * χ (-z)) +
      ∑ χ ∈ charFinset1 a, (s₁ χ : ℂ) * χ (-z))
  have hMW : (M : ℂ) * W = (Fintype.card G : ℂ) := by
    dsimp only [W]; linear_combination hinv_sum
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦
    (Nat.cast_ne_zero (R := ℂ)).mpr (Fintype.card_ne_zero (α := G))
      (by simpa [hM0] using hMW.symm)
  have hW_rat : W ∈ (algebraMap ℚ ℂ).range := ⟨(Fintype.card G : ℚ) / (M : ℚ), by
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
    exact (eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hM_pos.ne') (by rw [mul_comm, hMW])).symm⟩
  have hW_int : _root_.IsIntegral ℤ W :=
    ((isIntegral_finset_sum _ _ fun χ _ ↦
        (isIntegral_intCast (t₀ χ)).mul (isIntegral_addChar_apply χ (-z))).add
      (isIntegral_finset_sum _ _ fun χ _ ↦
        (isIntegral_intCast (s₁ χ)).mul (isIntegral_addChar_apply χ (-z)))).neg
  obtain ⟨qInt, hqInt⟩ :=
    PaperLib.RingHom.mem_range_intCast_of_mem_range_ratCast_of_isIntegral hW_rat hW_int
  simp only [Int.coe_castRingHom] at hqInt
  rw [← hqInt] at hMW
  exact ⟨hM_pos, Int.natCast_dvd_natCast.mp
    ⟨qInt, Int.cast_injective (α := ℂ) (by push_cast; exact hMW.symm)⟩⟩

/-- On any connected, integral abelian Cayley graph of order `|G| > 2`, `spectralGcd S a` is
positive and divides `Fintype.card G` for every order-two element `a`. -/
theorem spectralGcd_pos_and_dvd_card_of_connected {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    (hConn : (SimpleGraph.addCayley S).Connected) (hCard : 2 < Fintype.card G)
    {a : G} (ha : addOrderOf a = 2) :
    0 < spectralGcd S a ∧ spectralGcd S a ∣ Fintype.card G :=
  spectralGcd_pos_and_dvd_card hInt ha
    (exists_ne_in_addCayleyAdjSet_of_connected hConn hCard ha)

/-- On an integral abelian Cayley graph with `∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ x - y`,
any time `t` of `(α, β)`-fractional revival from `x` to `y` satisfies
`exp (i t) ^ Fintype.card G = 1`. -/
theorem exp_I_mul_pow_card_eq_one {S : Set G} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {α β : ℂ} {x y : G} {t : ℝ}
    (hz : ∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ x - y)
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    Complex.exp (Complex.I * (t : ℂ)) ^ Fintype.card G = 1 := by
  obtain ⟨_, k, hk⟩ :=
    spectralGcd_pos_and_dvd_card hInt (addOrderOf_sub_eq_two_of_hasFractionalRevivalAt h) hz
  rw [hk, pow_mul, exp_I_mul_pow_spectralGcd_eq_one hInt h, one_pow]

/-- On any connected, integral abelian Cayley graph of order `|G| > 2`, any time `t` of
`(α, β)`-fractional revival satisfies `exp (i t) ^ Fintype.card G = 1`. -/
theorem exp_I_mul_pow_card_eq_one_of_connected {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    (hConn : (SimpleGraph.addCayley S).Connected) (hCard : 2 < Fintype.card G)
    {α β : ℂ} {x y : G} {t : ℝ}
    (h : (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t) :
    Complex.exp (Complex.I * (t : ℂ)) ^ Fintype.card G = 1 :=
  exp_I_mul_pow_card_eq_one hInt
    (exists_ne_in_addCayleyAdjSet_of_connected hConn hCard
      (addOrderOf_sub_eq_two_of_hasFractionalRevivalAt h)) h

/-- On an integral abelian Cayley graph, `quantumWalk (2 * π * k) = 1` for every `k : ℤ`. -/
theorem quantumWalk_addCayley_two_pi_mul_int {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) (k : ℤ) :
    (SimpleGraph.addCayley S).quantumWalk (2 * Real.pi * (k : ℝ)) = 1 := by
  ext u v
  rw [SimpleGraph.addCayley_quantumWalk_apply, Matrix.one_apply]
  have hexp_one : ∀ χ : AddChar G ℂ,
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) *
        (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = 1 := fun χ ↦ by
    rw [← coe_intCayleyEig hInt χ, Complex.exp_eq_one_iff]
    exact ⟨k * intCayleyEig S χ, by push_cast; ring⟩
  simp_rw [hexp_one, one_mul]; rw [AddChar.sum_apply_eq_ite]
  by_cases huv : u = v <;>
    simp [huv, sub_eq_zero, Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G))]

/-- On an integral abelian Cayley graph, if `spectralGcd S (x - y) = 1`, then
`(α, β)`-fractional revival cannot occur from `x` to `y` at any time `t`. -/
theorem not_hasFractionalRevivalAt_of_spectralGcd_eq_one {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {x y : G}
    (hM : spectralGcd S (x - y) = 1) (α β : ℂ) (t : ℝ) :
    ¬ (SimpleGraph.addCayley S).HasFractionalRevivalAt α β x y t := fun h ↦ by
  obtain ⟨k, hk⟩ := exists_int_mul_spectralGcd_of_hasFractionalRevivalAt hInt h
  rw [hM, Nat.cast_one, mul_one] at hk
  have ht : t = 2 * Real.pi * (k : ℝ) := by
    linarith [(div_eq_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)).mp hk]
  obtain ⟨hne, hβ, -, -, hxy⟩ :=
    ((SimpleGraph.addCayley S).hasFractionalRevivalAt_iff_entries α β x y t).mp h
  rw [ht, quantumWalk_addCayley_two_pi_mul_int hInt k, Matrix.one_apply_ne hne] at hxy
  exact hβ hxy.symm

/-- On an integral abelian Cayley graph, if `spectralGcd S (x - y) = 1`, then fractional revival
cannot occur from `x` to `y`. -/
theorem not_hasFractionalRevival_of_spectralGcd_eq_one {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {x y : G}
    (hM : spectralGcd S (x - y) = 1) :
    ¬ (SimpleGraph.addCayley S).HasFractionalRevival x y := fun hfr ↦ by
  obtain ⟨t, -, α, β, h⟩ := ((SimpleGraph.addCayley S).hasFractionalRevival_def x y).mp hfr
  exact not_hasFractionalRevivalAt_of_spectralGcd_eq_one hInt hM α β t h

/-- On an integral abelian Cayley graph, if `spectralGcd S (x - y) = 1`, then proper fractional
revival cannot occur from `x` to `y`. -/
theorem not_hasProperFractionalRevival_of_spectralGcd_eq_one {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {x y : G}
    (hM : spectralGcd S (x - y) = 1) :
    ¬ HasProperFractionalRevival (SimpleGraph.addCayley S) x y := fun h ↦
  not_hasFractionalRevival_of_spectralGcd_eq_one hInt hM h.hasFractionalRevival

/-- On any connected finite abelian Cayley graph of order `|G| > 2`, perfect state transfer
between `x` and `y` forces `4 ∣ Fintype.card G`. -/
theorem four_dvd_card_of_connected_hasPerfectStateTransfer {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hConn : (SimpleGraph.addCayley S).Connected) (hCard : 2 < Fintype.card G) {x y : G}
    (hpst : (SimpleGraph.addCayley S).HasPerfectStateTransfer x y) :
    4 ∣ Fintype.card G := by
  classical
  obtain ⟨t, hpstAt⟩ := ((SimpleGraph.addCayley S).hasPerfectStateTransfer_def x y).mp hpst
  obtain ⟨β, hfr⟩ := hpstAt.hasFractionalRevivalAt_zero
  have ha := addOrderOf_sub_eq_two_of_hasFractionalRevivalAt hfr
  have hInt := isIntegral_of_hasFractionalRevivalAt hfr
  obtain ⟨_, h2⟩ := addOrderOf_eq_two_iff.mp ha
  obtain ⟨_, hc1, hdvd2, ⟨χ₁, hχ₁⟩⟩ := card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
  obtain ⟨heig0, heig1⟩ := exp_addCayleyAdjEig_charSet_of_hasFractionalRevivalAt hfr
  set a := x - y
  set M := spectralGcd S a
  set d : ℤ := (cayleyDeg S : ℤ)
  set u : ℕ := Fintype.card G / 2
  obtain ⟨_, hM_dvd⟩ := spectralGcd_pos_and_dvd_card_of_connected hInt hConn hCard ha
  change M ∣ Fintype.card G at hM_dvd
  obtain ⟨m, hm⟩ := exists_int_mul_spectralGcd_of_hasFractionalRevivalAt hInt hfr
  change (t / (2 * Real.pi)) * (M : ℝ) = (m : ℝ) at hm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm' : t * (M : ℝ) = 2 * (m : ℝ) * Real.pi := by
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero hpi)] at hm; linarith
  have he0 := heig0 0 (by simp [mem_charSet0_iff])
  rw [addCayleyAdjEig_zero_eq_cayleyDeg, zero_add] at he0
  have hodd1 : ∀ χ ∈ charFinset1 a, ∃ k : ℤ,
      t * ((d : ℝ) - (intCayleyEig S χ : ℝ)) = (2 * (k : ℝ) + 1) * Real.pi := fun χ hχ ↦ by
    have he1 := heig1 χ (mem_charSet1_of_finset hχ)
    rw [zero_sub, ← coe_intCayleyEig hInt χ] at he1
    have hneg : Complex.exp (Complex.I *
        ((t * ((d : ℝ) - (intCayleyEig S χ : ℝ)) - Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((t * ((d : ℝ) - (intCayleyEig S χ : ℝ)) - Real.pi : ℝ) : ℂ) =
          (Complex.I * (t : ℂ) * ((cayleyDeg S : ℝ) : ℂ) -
            Complex.I * (t : ℂ) * ((intCayleyEig S χ : ℝ) : ℂ)) -
            (Real.pi : ℂ) * Complex.I by push_cast [d]; ring,
        Complex.exp_sub, Complex.exp_sub, he0, he1, Complex.exp_pi_mul_I]
      field_simp [hfr.beta_ne_zero]
    obtain ⟨k, hk⟩ := real_eq_int_of_exp_I_mul_eq_one hneg
    have hk' := (div_eq_iff (mul_ne_zero two_ne_zero hpi)).mp hk
    exact ⟨k, by linarith⟩
  obtain ⟨k₁, hk₁⟩ := hodd1 χ₁ hχ₁
  have hM_even : Even M := by
    rcases Nat.even_or_odd M with hev | ⟨M', hM'⟩
    · exact hev
    · have hMr : (M : ℝ) = 2 * (M' : ℝ) + 1 := by exact_mod_cast hM'
      have hm'_odd : t * (2 * (M' : ℝ) + 1) = 2 * (m : ℝ) * Real.pi := by rwa [hMr] at hm'
      have hrel_pi : (((2 * M' + 1 : ℕ) : ℤ) * (2 * k₁ + 1) : ℝ) * Real.pi =
          ((2 * (m * (d - intCayleyEig S χ₁)) : ℤ) : ℝ) * Real.pi := by
        push_cast
        linear_combination ((d : ℝ) - (intCayleyEig S χ₁ : ℝ)) * hm'_odd -
          (2 * (M' : ℝ) + 1) * hk₁
      have hz : ((2 * M' + 1 : ℕ) : ℤ) * (2 * k₁ + 1) = 2 * (m * (d - intCayleyEig S χ₁)) := by
        exact_mod_cast mul_right_cancel₀ hpi hrel_pi
      set X1 : ℤ := 2 * (M' : ℤ) * k₁ + (M' : ℤ) + k₁
      set Y1 : ℤ := m * (d - intCayleyEig S χ₁)
      have hz' : 2 * X1 + 1 = 2 * Y1 := by
        dsimp only [X1, Y1]; push_cast at hz; linear_combination hz
      omega
  obtain ⟨M', hM'_add⟩ := hM_even
  have hM' : M = 2 * M' := by omega
  have hm'' : t * (M' : ℝ) = (m : ℝ) * Real.pi := by
    rw [hM', Nat.cast_mul, Nat.cast_ofNat] at hm'; linarith
  choose k hk using fun χ : AddChar G ℂ ↦
    show ∃ k : ℤ, χ ∈ charFinset1 a →
        t * ((d : ℝ) - (intCayleyEig S χ : ℝ)) = (2 * (k : ℝ) + 1) * Real.pi from
      if hχ : χ ∈ charFinset1 a then let ⟨k, hk⟩ := hodd1 χ hχ; ⟨k, fun _ ↦ hk⟩
      else ⟨0, fun h ↦ absurd h hχ⟩
  have hrel1 : ∀ χ ∈ charFinset1 a,
      m * (d - intCayleyEig S χ) = (M' : ℤ) * (2 * k χ + 1) := fun χ hχ ↦ by
    have hkχ := hk χ hχ
    have hr_pi : ((m * (d - intCayleyEig S χ) : ℤ) : ℝ) * Real.pi =
        (((M' : ℤ) * (2 * k χ + 1) : ℤ) : ℝ) * Real.pi := by
      push_cast
      linear_combination (M' : ℝ) * hkχ - ((d : ℝ) - (intCayleyEig S χ : ℝ)) * hm''
    exact_mod_cast mul_right_cancel₀ hpi hr_pi
  have hsum1_rel : m * (∑ χ ∈ charFinset1 a, (d - intCayleyEig S χ)) =
      (M' : ℤ) * (2 * (∑ χ ∈ charFinset1 a, k χ) + (u : ℤ)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hrel1, ← Finset.mul_sum]
    congr 1
    simp_rw [add_comm _ (1 : ℤ), Finset.sum_add_distrib, Finset.sum_const, hc1, nsmul_one,
      ← Finset.mul_sum, add_comm]
  have hdvd_s0 : (2 : ℤ) ∣ ∑ χ ∈ charFinset0 a, (d - intCayleyEig S χ) :=
    Finset.dvd_sum fun χ hχ ↦ dvd_trans ⟨M', by exact_mod_cast hM'⟩
      (spectralGcd_dvd_deg_sub_eig (S := S) hχ)
  have hsum_eig_zero : (∑ χ : AddChar G ℂ, intCayleyEig S χ) = 0 := by
    have hr : ((∑ χ : AddChar G ℂ, intCayleyEig S χ : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sum]
      simp_rw [coe_intCayleyEig hInt]
      exact SimpleGraph.sum_addCayleyAdjEig_eq_zero S
    exact_mod_cast hr
  have hcard_eq : Fintype.card G = 2 * u := (Nat.mul_div_cancel' hdvd2).symm
  have hdvd_tot : (2 : ℤ) ∣
      (∑ χ ∈ charFinset0 a, (d - intCayleyEig S χ)) +
        (∑ χ ∈ charFinset1 a, (d - intCayleyEig S χ)) := by
    rw [← Finset.sum_union (disjoint_charFinset0_charFinset1 a),
      charFinset0_union_charFinset1_of_two_nsmul h2, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, AddChar.card_eq, hcard_eq, hsum_eig_zero, sub_zero, nsmul_eq_mul]
    exact ⟨(u : ℤ) * d, by push_cast; ring⟩
  obtain ⟨s₁_half, hs₁_half⟩ := dvd_sub hdvd_tot hdvd_s0
  rw [add_sub_cancel_left] at hs₁_half
  have hM'_dvd_u : M' ∣ u := by
    rw [hM', hcard_eq] at hM_dvd
    exact (Nat.mul_dvd_mul_iff_left two_pos).mp hM_dvd
  have hu_even : 2 ∣ u := by
    rcases Nat.even_or_odd u with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨q, by omega⟩
    · obtain ⟨q', hq'⟩ : Odd M' := by
        rcases Nat.even_or_odd M' with ⟨r, hr⟩ | hodd
        · obtain ⟨c, hc⟩ : 2 ∣ u := dvd_trans ⟨r, by omega⟩ hM'_dvd_u
          omega
        · exact hodd
      rw [hs₁_half, hq', hq] at hsum1_rel
      set K := ∑ χ ∈ charFinset1 a, k χ
      set X2 : ℤ := m * s₁_half
      set Y2 : ℤ := 2 * (q' : ℤ) * K + 2 * (q' : ℤ) * (q : ℤ) + (q' : ℤ) + K + (q : ℤ)
      have hbad : 2 * X2 = 2 * Y2 + 1 := by
        dsimp only [X2, Y2]; push_cast at hsum1_rel; linear_combination hsum1_rel
      omega
  obtain ⟨q, hq⟩ := hu_even
  exact ⟨q, by omega⟩

end GeneralAbelian

section ZModTwoCounterexample

private lemma zmodTwo_dichotomy : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- The Cayley graph `SimpleGraph.addCayley ({1} : Set (ZMod 2))` (`K₂`) is connected. -/
theorem connected_addCayley_zmodTwo :
    (SimpleGraph.addCayley ({1} : Set (ZMod 2))).Connected where
  preconnected u v := by
    rcases eq_or_ne u v with rfl | hne
    · exact ⟨SimpleGraph.Walk.nil⟩
    · refine ⟨SimpleGraph.Adj.toWalk ?_⟩
      have hsub : v - u = 1 := by
        rcases zmodTwo_dichotomy u with rfl | rfl <;>
          rcases zmodTwo_dichotomy v with rfl | rfl <;> simp_all
      rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet, hsub]
      simp [SimpleGraph.mem_addCayleyAdjSet_iff]

/-- The Cayley graph `SimpleGraph.addCayley ({1} : Set (ZMod 2))` is integral. -/
theorem isIntegral_addCayley_zmodTwo :
    (SimpleGraph.addCayley ({1} : Set (ZMod 2))).IsIntegral :=
  isIntegral_of_hasFractionalRevivalAt
    SimpleGraph.hasFractionalRevivalAt_addCayley_zmodTwo_pi_div_three

/-- On `ZMod 2` with `S = {1}` and order-two element `a = 1`, `spectralGcd {1} 1 = 0`. -/
theorem spectralGcd_zmodTwo_eq_zero :
    spectralGcd ({1} : Set (ZMod 2)) 1 = 0 := by
  have ha : addOrderOf (1 : ZMod 2) = 2 := addOrderOf_eq_two_iff.mpr ⟨by decide, by decide⟩
  obtain ⟨hc0, hc1, -, ⟨χ₁, hχ₁⟩⟩ := card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
  have hcard2 : Fintype.card (ZMod 2) / 2 = 1 := by simp
  rw [hcard2] at hc0 hc1
  have hset0 : charFinset0 (1 : ZMod 2) = {0} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨zero_mem_charFinset0 1, fun χ hχ ↦
      Finset.card_le_one.mp hc0.le χ hχ 0 (zero_mem_charFinset0 1)⟩
  have hset1 : charFinset1 (1 : ZMod 2) = {χ₁} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hχ₁, fun χ hχ ↦
      Finset.card_le_one.mp hc1.le χ hχ χ₁ hχ₁⟩
  rw [spectralGcd_def, show spectralGcd0 ({1} : Set (ZMod 2)) 1 = 0 by
      rw [spectralGcd0_def, hset0, Finset.gcd_singleton, intCayleyEig_zero, sub_self]; rfl,
    show spectralGcd1 ({1} : Set (ZMod 2)) 1 = 0 by
      rw [spectralGcd1_eq_gcd_of_mem _ hχ₁, hset1, Finset.gcd_singleton, sub_self]; rfl,
    Nat.gcd_zero_left]

/-- Counterexample at `|G| = 2`: `spectralGcd ({1} : Set (ZMod 2)) 1` does not divide
`Fintype.card (ZMod 2)`. -/
theorem not_spectralGcd_zmodTwo_dvd_card :
    addOrderOf (1 : ZMod 2) = 2 ∧
      ¬ (spectralGcd ({1} : Set (ZMod 2)) 1 ∣ Fintype.card (ZMod 2)) := by
  refine ⟨addOrderOf_eq_two_iff.mpr ⟨by decide, by decide⟩, ?_⟩
  rw [spectralGcd_zmodTwo_eq_zero, ZMod.card]; decide

/-- On `ZMod 2` with `S = {1}`, proper fractional revival occurs from `0` to `1` at
`t = π / 3`. -/
theorem hasProperFractionalRevivalAt_zmodTwo_pi_div_three :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley ({1} : Set (ZMod 2)))
      (Complex.cos (Real.pi / 3 : ℝ)) (Complex.I * Complex.sin (Real.pi / 3 : ℝ))
      0 1 (Real.pi / 3) := by
  refine (hasProperFractionalRevivalAt_def _ _ _ 0 1 _).mpr
    ⟨?_, SimpleGraph.hasFractionalRevivalAt_addCayley_zmodTwo_pi_div_three⟩
  rw [← Complex.ofReal_cos, Real.cos_pi_div_three]; norm_num

/-- Counterexample at `|G| = 2`: at `t = π / 3`, `exp (i π / 3)` is not a `|ZMod 2|`-th root of
unity despite connected integral proper fractional revival on `ZMod 2`. -/
theorem exp_I_pi_div_three_pow_card_zmodTwo_ne_one :
    Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) ^ Fintype.card (ZMod 2) ≠ 1 := by
  intro hc
  rw [ZMod.card, ← Complex.exp_nat_mul] at hc
  obtain ⟨k, hk⟩ := real_eq_int_of_exp_I_mul_eq_one (r := 2 * (Real.pi / 3))
    (by convert hc using 2; push_cast; ring)
  have h3k : (3 * k : ℤ) = 1 := by
    exact_mod_cast (by field_simp [Real.pi_ne_zero] at hk; linarith : (3 : ℝ) * (k : ℝ) = 1)
  omega

end ZModTwoCounterexample

end SpectralGcdAndObstructions

end Papers.arxiv_2208_05107
