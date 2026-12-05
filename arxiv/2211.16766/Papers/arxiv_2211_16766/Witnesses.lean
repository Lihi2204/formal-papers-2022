module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Jing, Aixian Zhang, Keqin Feng,
   "Arithmetic autocorrelation distribution of binary $m$-sequences", arXiv:2211.16766 (v1),
   https://arxiv.org/abs/2211.16766v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16766.Distribution
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Binary $m$-Sequence Witnesses and Discrepancy Counterexamples

Concrete finite-field realizations $\mathbb{F}_{2^m} = \mathbb{F}_2[X]/(f(X))$ for $m = 2, 3, 4$,
verifying joint intended-domain non-vacuity of all regimes in Lemma 4, Theorem 2, the Remark, and
the Chen–Niu–Sang–Wu conjecture, together with Lean counterexamples on $\mathbb{F}_4$ for every
source statement discrepancy documented in `README.md#formalization-notes`
(`main.tex`).

## Main declarations

* **Primitive defining polynomials and field instances**:
  `Papers.arxiv_2211_16766.polyDegTwo`, `Papers.arxiv_2211_16766.polyDegThree`,
  `Papers.arxiv_2211_16766.polyDegFour`, their `_def` equations, and
  `Fact (Irreducible _)` / `Finite (AdjoinRoot _)` scoped instances.
* **$\mathbb{F}_4$ ($m = 2, n = 3$) witnesses**:
  `Papers.arxiv_2211_16766.finrank_adjoinRoot_polyDegTwo`,
  `Papers.arxiv_2211_16766.isPrimitiveRoot_adjoinRoot_polyDegTwo`,
  `Papers.arxiv_2211_16766.mSeq_adjoinRoot_polyDegTwo`,
  `Papers.arxiv_2211_16766.gfFour_invOneAdd_witnesses`,
  `Papers.arxiv_2211_16766.gfFour_distribution_witness`, and
  `Papers.arxiv_2211_16766.gfFour_canonical_mSequence_witness`.
* **$\mathbb{F}_8$ ($m = 3, n = 7$) witnesses**:
  `Papers.arxiv_2211_16766.finrank_adjoinRoot_polyDegThree`,
  `Papers.arxiv_2211_16766.isPrimitiveRoot_adjoinRoot_polyDegThree`,
  `Papers.arxiv_2211_16766.mSeq_adjoinRoot_polyDegThree`,
  `Papers.arxiv_2211_16766.gfEight_invOneAdd_witnesses`,
  `Papers.arxiv_2211_16766.gfEight_lemma4_and_thm2_witness`.
* **$\mathbb{F}_{16}$ ($m = 4, n = 15$) witnesses**:
  `Papers.arxiv_2211_16766.finrank_adjoinRoot_polyDegFour`,
  `Papers.arxiv_2211_16766.isPrimitiveRoot_adjoinRoot_polyDegFour`,
  `Papers.arxiv_2211_16766.mSeq_adjoinRoot_polyDegFour`,
  `Papers.arxiv_2211_16766.gfSixteen_invOneAdd_witnesses`,
  `Papers.arxiv_2211_16766.gfSixteen_lemma4_case_I1_and_thm2_witness`.
* **Source discrepancy counterexamples**:
  * `Papers.arxiv_2211_16766.erratum_def1_literal_ne_arithAutocorr_gf4` and
    `Papers.arxiv_2211_16766.erratum_def1_literal_violates_remark_pos_gf4`
    (`L193–L203` vs Eq. `(1)` / `L789`);
  * `Papers.arxiv_2211_16766.erratum_lemma4_literal_hyp_counterexample_gf4`
    (`L647` literal `(1 + π^e)⁻¹`);
  * `Papers.arxiv_2211_16766.erratum_thm2_part2_eps_zero_gf4`,
    `Papers.arxiv_2211_16766.erratum_thm2_part2_k_zero_gf4`,
    `Papers.arxiv_2211_16766.erratum_thm2_part2_k_ge_m_gf4`, and
    `Papers.arxiv_2211_16766.erratum_thm2_proof_sign_discrepancy` (`L732`, `L756`);
  * `Papers.arxiv_2211_16766.erratum_conj_part2_two_pow_n_sub_k_gf4`
    (`L217` `2^(n - k)` vs `2^(m - k)`).

## Source correspondence

* `main.tex`:
  * Section 1 (`L193–L203`, `L217`): sign comparison against Definition 1 and Conjecture Part 2
    exponent counterexample.
  * Section 3 (`\label{le4}`, `L647–L792`): non-vacuity across all Lemma 4
    (`I.1`, `I.2`, `I.3`, `II`) and Theorem 2 (`I`, `II`) branches, plus counterexamples for
    `L647`, `L732`, and `L756`.

## Formalization Notes

See the counterexample declarations in Section "Source discrepancy counterexamples" below and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_16766

open Finset PaperLib Polynomial

/-! ### Private irreducibility and `ZMod 2` evaluation helpers -/

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact h x

private lemma degTwo_monic : ((X ^ 2 + X + 1 : Polynomial (ZMod 2))).Monic := by
  rw [add_assoc]
  refine (monic_X_pow 2).add_of_left ?_
  have hdeg : ((X : Polynomial (ZMod 2)) + 1).degree < (X ^ 2 : Polynomial (ZMod 2)).degree := by
    have hle : ((X : Polynomial (ZMod 2)) + 1).degree ≤ 1 := by
      refine le_trans (degree_add_le _ _) ?_
      simp
    have h2 : (X ^ 2 : Polynomial (ZMod 2)).degree = 2 := by simp
    rw [h2]
    exact lt_of_le_of_lt hle (by decide)
  exact hdeg

private lemma degTwo_natDegree :
    ((X ^ 2 + X + 1 : Polynomial (ZMod 2))).natDegree = 2 := by
  rw [add_assoc]
  refine natDegree_add_eq_left_of_degree_lt ?_ |>.trans (natDegree_X_pow 2)
  have hle : ((X : Polynomial (ZMod 2)) + 1).degree ≤ 1 := by
    refine le_trans (degree_add_le _ _) ?_
    simp
  have h2 : (X ^ 2 : Polynomial (ZMod 2)).degree = 2 := by simp
  rw [h2]
  exact lt_of_le_of_lt hle (by decide)

private lemma degThree_monic : ((X ^ 3 + X + 1 : Polynomial (ZMod 2))).Monic := by
  rw [add_assoc]
  refine (monic_X_pow 3).add_of_left ?_
  have hle : ((X : Polynomial (ZMod 2)) + 1).degree ≤ 1 := by
    refine le_trans (degree_add_le _ _) ?_
    simp
  have h3 : (X ^ 3 : Polynomial (ZMod 2)).degree = 3 := by simp
  rw [h3]
  exact lt_of_le_of_lt hle (by decide)

private lemma degThree_natDegree :
    ((X ^ 3 + X + 1 : Polynomial (ZMod 2))).natDegree = 3 := by
  rw [add_assoc]
  refine natDegree_add_eq_left_of_degree_lt ?_ |>.trans (natDegree_X_pow 3)
  have hle : ((X : Polynomial (ZMod 2)) + 1).degree ≤ 1 := by
    refine le_trans (degree_add_le _ _) ?_
    simp
  have h3 : (X ^ 3 : Polynomial (ZMod 2)).degree = 3 := by simp
  rw [h3]
  exact lt_of_le_of_lt hle (by decide)

private lemma degFour_monic : ((X ^ 4 + X + 1 : Polynomial (ZMod 2))).Monic := by
  rw [add_assoc]
  refine (monic_X_pow 4).add_of_left ?_
  have hle : ((X : Polynomial (ZMod 2)) + 1).degree ≤ 1 := by
    refine le_trans (degree_add_le _ _) ?_
    simp
  have h4 : (X ^ 4 : Polynomial (ZMod 2)).degree = 4 := by simp
  rw [h4]
  exact lt_of_le_of_lt hle (by decide)

private lemma degFour_natDegree :
    ((X ^ 4 + X + 1 : Polynomial (ZMod 2))).natDegree = 4 := by
  rw [add_assoc]
  refine natDegree_add_eq_left_of_degree_lt ?_ |>.trans (natDegree_X_pow 4)
  have hle : ((X : Polynomial (ZMod 2)) + 1).degree ≤ 1 := by
    refine le_trans (degree_add_le _ _) ?_
    simp
  have h4 : (X ^ 4 : Polynomial (ZMod 2)).degree = 4 := by simp
  rw [h4]
  exact lt_of_le_of_lt hle (by decide)

private lemma degTwo_irreducible : Irreducible (X ^ 2 + X + 1 : Polynomial (ZMod 2)) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [degTwo_natDegree]
    decide
  · rw [IsRoot, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
    rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> exact absurd hx (by decide)

private lemma degThree_irreducible : Irreducible (X ^ 3 + X + 1 : Polynomial (ZMod 2)) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [degThree_natDegree]
    decide
  · rw [IsRoot, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
    rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> exact absurd hx (by decide)

private lemma degFour_eval_ne_zero (x : ZMod 2) :
    (X ^ 4 + X + 1 : Polynomial (ZMod 2)).eval x ≠ 0 := by
  rw [eval_add, eval_add, eval_pow, eval_X, eval_one]
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

private lemma eq_degTwo_of_monic_dvd_degFour {q : Polynomial (ZMod 2)} (hqm : q.Monic)
    (hqd : q.natDegree = 2) (hdvd : q ∣ X ^ 4 + X + 1) : q = X ^ 2 + X + 1 := by
  obtain ⟨r, hr⟩ := hdvd
  have hq_eval : ∀ x : ZMod 2, q.eval x ≠ 0 := fun x hx ↦
    degFour_eval_ne_zero x (by rw [hr, eval_mul, hx, zero_mul])
  have hqsum : q = C (q.coeff 0) + C (q.coeff 1) * X + C (q.coeff 2) * X ^ 2 := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hqd]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one,
      pow_one]
  have hlead : q.coeff 2 = 1 := by
    calc q.coeff 2 = q.coeff q.natDegree := by rw [hqd]
      _ = q.leadingCoeff := coeff_natDegree
      _ = 1 := hqm.leadingCoeff
  have hc0 : q.coeff 0 = 1 := by
    have h0 := hq_eval 0
    rw [hqsum, eval_add, eval_add, eval_mul, eval_mul, eval_pow, eval_X, eval_C, eval_C] at h0
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h0
    exact (zmod_two_eq_zero_or_one _).resolve_left h0
  have hc1 : q.coeff 1 = 1 := by
    have h1 := hq_eval 1
    rw [hqsum, eval_add, eval_add, eval_mul, eval_mul, eval_pow, eval_X, eval_C, eval_C, eval_C,
      hc0, hlead] at h1
    rcases zmod_two_eq_zero_or_one (q.coeff 1) with hzero | hone
    · rw [hzero] at h1
      exact absurd h1 (by decide)
    · exact hone
  rw [hqsum, hc0, hc1, hlead, C_1, one_mul, one_mul, add_comm (1 : Polynomial (ZMod 2)),
    add_assoc, add_comm (X ^ 2) X, ← add_assoc]
  ring

private lemma degFour_irreducible : Irreducible (X ^ 4 + X + 1 : Polynomial (ZMod 2)) := by
  have hp1 : (X ^ 4 + X + 1 : Polynomial (ZMod 2)) ≠ 1 := by
    intro h
    have hd := congrArg natDegree h
    rw [degFour_natDegree, natDegree_one] at hd
    exact absurd hd (by decide)
  rw [degFour_monic.irreducible_iff_lt_natDegree_lt hp1, degFour_natDegree]
  intro q hqm hdeg hdvd
  have hmem : q.natDegree = 1 ∨ q.natDegree = 2 := by
    rw [Finset.mem_Ioc] at hdeg
    omega
  rcases hmem with h1 | h2
  · obtain ⟨r, hr⟩ := hdvd
    have hqsum : q = C (q.coeff 0) + C (q.coeff 1) * X := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow, h1]
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one]
    have hlead : q.coeff 1 = 1 := by
      calc q.coeff 1 = q.coeff q.natDegree := by rw [h1]
        _ = q.leadingCoeff := coeff_natDegree
        _ = 1 := hqm.leadingCoeff
    have hev : ∀ x : ZMod 2, q.eval x = q.coeff 0 + x := by
      intro x
      conv_lhs => rw [hqsum, eval_add, eval_mul, eval_X, eval_C, eval_C, hlead, one_mul]
    have hroot : q.eval (q.coeff 0) = 0 := by
      rw [hev]
      rcases zmod_two_eq_zero_or_one (q.coeff 0) with hc0 | hc0 <;> rw [hc0] <;> decide
    exact degFour_eval_ne_zero (q.coeff 0) (by rw [hr, eval_mul, hroot, zero_mul])
  · obtain ⟨r, hr⟩ := hdvd
    have hr_mon : r.Monic := by
      have hm := hr ▸ degFour_monic
      exact hqm.of_mul_monic_left hm
    have hr_deg : r.natDegree = 2 := by
      have hdm : (q * r).natDegree = q.natDegree + r.natDegree := hqm.natDegree_mul hr_mon
      rw [← hr, degFour_natDegree, h2] at hdm
      omega
    have hq_eq : q = X ^ 2 + X + 1 := eq_degTwo_of_monic_dvd_degFour hqm h2 ⟨r, hr⟩
    have hr_eq : r = X ^ 2 + X + 1 :=
      eq_degTwo_of_monic_dvd_degFour hr_mon hr_deg ⟨q, hr.trans (mul_comm q r)⟩
    rw [hq_eq, hr_eq] at hr
    have hcoeff := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 1) hr
    have hsq : ((X ^ 2 + X + 1 : Polynomial (ZMod 2)) * (X ^ 2 + X + 1)).coeff 1 = 0 := by
      have hexp : (X ^ 2 + X + 1 : Polynomial (ZMod 2)) * (X ^ 2 + X + 1) =
          X ^ 4 + C (2 : ZMod 2) * X ^ 3 + C (3 : ZMod 2) * X ^ 2 + C (2 : ZMod 2) * X + 1 := by
        simp only [map_ofNat]
        ring
      rw [hexp, show (2 : ZMod 2) = 0 from rfl, show (3 : ZMod 2) = 1 from rfl, C_0, zero_mul,
        add_zero, C_1, one_mul]
      simp only [zero_mul, coeff_add, coeff_X_pow, coeff_one, coeff_zero]
      decide
    have hlhs : (X ^ 4 + X + 1 : Polynomial (ZMod 2)).coeff 1 = 1 := by
      simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
      decide
    rw [hlhs, hsq] at hcoeff
    exact one_ne_zero hcoeff

private lemma algebraMap_zmod_two_injective (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    Function.Injective (algebraMap (ZMod 2) F) :=
  RingHom.injective (algebraMap (ZMod 2) F)

private lemma eq_zero_of_algebraMap_zmod_two (F : Type*) [Field F] [Algebra (ZMod 2) F]
    {a : ZMod 2} (h : algebraMap (ZMod 2) F a = 0) : a = 0 :=
  algebraMap_zmod_two_injective F (h.trans (map_zero (algebraMap (ZMod 2) F)).symm)

private lemma eq_one_of_algebraMap_zmod_two (F : Type*) [Field F] [Algebra (ZMod 2) F]
    {a : ZMod 2} (h : algebraMap (ZMod 2) F a = 1) : a = 1 :=
  algebraMap_zmod_two_injective F (h.trans (map_one (algebraMap (ZMod 2) F)).symm)

private lemma eq_add_one_of_add_add_one_eq_zero {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {a π : F} (h : a + π + 1 = 0) : a = π + 1 := by
  calc
    a = a + (π + π) + (1 + 1) := by
      rw [add_self_eq_zero_of_algebra_zmod_two π,
        add_self_eq_zero_of_algebra_zmod_two (1 : F), add_zero, add_zero]
    _ = (a + π + 1) + (π + 1) := by ring
    _ = π + 1 := by rw [h, zero_add]

/-! ### Primitive defining polynomials and field instances -/

/-- Primitive polynomial `X ^ 2 + X + 1` over `ZMod 2` defining `GF(4)`. -/
@[expose] noncomputable def polyDegTwo : Polynomial (ZMod 2) := X ^ 2 + X + 1

/-- Definitional equation for `polyDegTwo`. -/
theorem polyDegTwo_def : polyDegTwo = (X ^ 2 + X + 1 : Polynomial (ZMod 2)) := rfl

/-- Primitive polynomial `X ^ 3 + X + 1` over `ZMod 2` defining `GF(8)`. -/
@[expose] noncomputable def polyDegThree : Polynomial (ZMod 2) := X ^ 3 + X + 1

/-- Definitional equation for `polyDegThree`. -/
theorem polyDegThree_def : polyDegThree = (X ^ 3 + X + 1 : Polynomial (ZMod 2)) := rfl

/-- Primitive polynomial `X ^ 4 + X + 1` over `ZMod 2` defining `GF(16)`. -/
@[expose] noncomputable def polyDegFour : Polynomial (ZMod 2) := X ^ 4 + X + 1

/-- Definitional equation for `polyDegFour`. -/
theorem polyDegFour_def : polyDegFour = (X ^ 4 + X + 1 : Polynomial (ZMod 2)) := rfl

private lemma polyDegTwo_monic : polyDegTwo.Monic := by
  rw [polyDegTwo_def]
  exact degTwo_monic

private lemma polyDegThree_monic : polyDegThree.Monic := by
  rw [polyDegThree_def]
  exact degThree_monic

private lemma polyDegFour_monic : polyDegFour.Monic := by
  rw [polyDegFour_def]
  exact degFour_monic

private lemma polyDegTwo_natDegree : polyDegTwo.natDegree = 2 := by
  rw [polyDegTwo_def]
  exact degTwo_natDegree

private lemma polyDegThree_natDegree : polyDegThree.natDegree = 3 := by
  rw [polyDegThree_def]
  exact degThree_natDegree

private lemma polyDegFour_natDegree : polyDegFour.natDegree = 4 := by
  rw [polyDegFour_def]
  exact degFour_natDegree

/-- Irreducibility instance for `polyDegTwo`. -/
scoped instance instFactIrreduciblePolyDegTwo : Fact (Irreducible polyDegTwo) :=
  ⟨by rw [polyDegTwo_def]; exact degTwo_irreducible⟩

/-- Irreducibility instance for `polyDegThree`. -/
scoped instance instFactIrreduciblePolyDegThree : Fact (Irreducible polyDegThree) :=
  ⟨by rw [polyDegThree_def]; exact degThree_irreducible⟩

/-- Irreducibility instance for `polyDegFour`. -/
scoped instance instFactIrreduciblePolyDegFour : Fact (Irreducible polyDegFour) :=
  ⟨by rw [polyDegFour_def]; exact degFour_irreducible⟩

/-- Finiteness instance for `AdjoinRoot polyDegTwo`. -/
scoped instance instFiniteAdjoinRootPolyDegTwo : Finite (AdjoinRoot polyDegTwo) :=
  Finite.of_equiv (Fin polyDegTwo.natDegree → ZMod 2)
    (AdjoinRoot.powerBasis polyDegTwo_monic.ne_zero).basis.equivFun.toEquiv.symm

/-- Finiteness instance for `AdjoinRoot polyDegThree`. -/
scoped instance instFiniteAdjoinRootPolyDegThree : Finite (AdjoinRoot polyDegThree) :=
  Finite.of_equiv (Fin polyDegThree.natDegree → ZMod 2)
    (AdjoinRoot.powerBasis polyDegThree_monic.ne_zero).basis.equivFun.toEquiv.symm

/-- Finiteness instance for `AdjoinRoot polyDegFour`. -/
scoped instance instFiniteAdjoinRootPolyDegFour : Finite (AdjoinRoot polyDegFour) :=
  Finite.of_equiv (Fin polyDegFour.natDegree → ZMod 2)
    (AdjoinRoot.powerBasis polyDegFour_monic.ne_zero).basis.equivFun.toEquiv.symm

/-! ### Concrete $\mathbb{F}_4$ ($m = 2, n = 3$) witnesses -/

section GFFourWitnesses

private lemma polyDegTwo_root_sq :
    AdjoinRoot.root polyDegTwo ^ 2 = AdjoinRoot.root polyDegTwo + 1 := by
  have hroot : AdjoinRoot.root polyDegTwo ^ 2 + AdjoinRoot.root polyDegTwo + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root polyDegTwo
    rw [polyDegTwo_def, eval₂_add, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
    exact h
  exact eq_add_one_of_add_add_one_eq_zero hroot

private lemma polyDegTwo_root_cube :
    AdjoinRoot.root polyDegTwo ^ 3 = 1 := by
  let π : AdjoinRoot polyDegTwo := AdjoinRoot.root polyDegTwo
  change π ^ 3 = 1
  calc
    π ^ 3 = π * π ^ 2 := by ring
    _ = π * (π + 1) := by rw [polyDegTwo_root_sq]
    _ = π ^ 2 + π := by ring
    _ = (π + 1) + π := by rw [polyDegTwo_root_sq]
    _ = (π + π) + 1 := by ring
    _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]

/-- The extension `AdjoinRoot polyDegTwo` has dimension `2` over `ZMod 2`. -/
theorem finrank_adjoinRoot_polyDegTwo :
    Module.finrank (ZMod 2) (AdjoinRoot polyDegTwo) = 2 := by
  rw [(AdjoinRoot.powerBasis polyDegTwo_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    polyDegTwo_natDegree]

private lemma polyDegTwo_root_ne_one :
    AdjoinRoot.root polyDegTwo ≠ 1 := by
  intro hone
  let π : AdjoinRoot polyDegTwo := AdjoinRoot.root polyDegTwo
  let pb := AdjoinRoot.powerBasis polyDegTwo_monic.ne_zero
  let b := pb.basis.reindex (finCongr polyDegTwo_natDegree)
  let c : Fin 2 → ZMod 2 := fun _ ↦ 1
  have hsum : ∑ i : Fin 2, c i • b i = 0 := by
    rw [Fin.sum_univ_two]
    have hb0 : b 0 = 1 := by
      dsimp only [b, pb]
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
      exact pow_zero _
    have hb1 : b 1 = π := by
      dsimp only [b, pb]
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
      exact pow_one _
    simp only [c, one_smul, hb0, hb1]
    dsimp only [π]
    rw [hone, add_self_eq_zero_of_algebra_zmod_two (1 : AdjoinRoot polyDegTwo)]
  exact one_ne_zero (Fintype.linearIndependent_iff.mp b.linearIndependent c hsum 0)

/-- `AdjoinRoot.root polyDegTwo` is a primitive `(2 ^ 2 - 1)`-th root of unity. -/
theorem isPrimitiveRoot_adjoinRoot_polyDegTwo :
    IsPrimitiveRoot (AdjoinRoot.root polyDegTwo) (2 ^ 2 - 1) := by
  let π : AdjoinRoot polyDegTwo := AdjoinRoot.root polyDegTwo
  rw [show 2 ^ 2 - 1 = 3 by decide, IsPrimitiveRoot.iff_def]
  refine ⟨polyDegTwo_root_cube, fun l hl ↦ ?_⟩
  have hdiv : 3 ∣ l ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  have hpow : π ^ l = π ^ (l % 3) := by
    conv_lhs => rw [← Nat.div_add_mod l 3]
    rw [pow_add, pow_mul, polyDegTwo_root_cube, one_pow, one_mul]
  have h1 : π ^ (l % 3) = 1 := hpow.symm.trans hl
  rcases hdiv with h3 | hm1 | hm2
  · exact h3
  · rw [hm1, pow_one] at h1
    exact absurd h1 polyDegTwo_root_ne_one
  · rw [hm2, polyDegTwo_root_sq] at h1
    have h0 : π = 0 := by
      calc π = (π + 1) + 1 := by
            rw [add_assoc, add_self_eq_zero_of_algebra_zmod_two (1 : AdjoinRoot polyDegTwo),
              add_zero]
        _ = 1 + 1 := by rw [h1]
        _ = 0 := add_self_eq_zero_of_algebra_zmod_two (1 : _)
    have hc := polyDegTwo_root_cube
    change π ^ 3 = 1 at hc
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hc
    exact False.elim (zero_ne_one hc)

/-- Concrete `mSeq` generated by `AdjoinRoot.root polyDegTwo` over `ZMod 2`. -/
theorem mSeq_adjoinRoot_polyDegTwo :
    mSeq (AdjoinRoot.root polyDegTwo) 3 = ![0, 1, 1] := by
  let π : AdjoinRoot polyDegTwo := AdjoinRoot.root polyDegTwo
  ext i
  rw [mSeq_apply]
  have htr : ∀ x : AdjoinRoot polyDegTwo,
      algebraMap (ZMod 2) (AdjoinRoot polyDegTwo) (Algebra.trace (ZMod 2) _ x) = x + x ^ 2 := by
    intro x
    rw [algebraMap_trace_eq_sum_two_pow finrank_adjoinRoot_polyDegTwo, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, pow_one, pow_two]
  fin_cases i
  · apply eq_zero_of_algebraMap_zmod_two (AdjoinRoot polyDegTwo)
    rw [pow_zero, htr 1, one_pow, add_self_eq_zero_of_algebra_zmod_two (1 : AdjoinRoot polyDegTwo)]
  · apply eq_one_of_algebraMap_zmod_two (AdjoinRoot polyDegTwo)
    rw [pow_one, htr π, polyDegTwo_root_sq, ← add_assoc,
      add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  · apply eq_one_of_algebraMap_zmod_two (AdjoinRoot polyDegTwo)
    rw [htr (π ^ 2)]
    have h4 : (π ^ 2) ^ 2 = π := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, polyDegTwo_root_cube, one_mul]
    rw [h4, polyDegTwo_root_sq, add_comm π 1, add_assoc,
      add_self_eq_zero_of_algebra_zmod_two π, add_zero]

/-- Explicit `invOneAddExp` and `invOneAddConst` values in `GF(4)` for shifts `τ = 1, 2`. -/
theorem gfFour_invOneAdd_witnesses :
    invOneAddExp finrank_adjoinRoot_polyDegTwo isPrimitiveRoot_adjoinRoot_polyDegTwo 1 = 1 ∧
    invOneAddConst finrank_adjoinRoot_polyDegTwo isPrimitiveRoot_adjoinRoot_polyDegTwo 1 = 0 ∧
    invOneAddExp finrank_adjoinRoot_polyDegTwo isPrimitiveRoot_adjoinRoot_polyDegTwo 2 = 1 ∧
    invOneAddConst finrank_adjoinRoot_polyDegTwo isPrimitiveRoot_adjoinRoot_polyDegTwo 2 = 1 := by
  let π : AdjoinRoot polyDegTwo := AdjoinRoot.root polyDegTwo
  have hr1 : (1 + π ^ 1)⁻¹ =
      (∑ i ∈ Finset.range 1, (fun _ : ℕ ↦ (0 : ZMod 2)) i • π ^ i) + π ^ 1 := by
    rw [Finset.sum_range_one, pow_zero, zero_smul, zero_add, pow_one]
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π) * π = π + π ^ 2 := by ring
      _ = π + (π + 1) := by rw [polyDegTwo_root_sq]
      _ = (π + π) + 1 := by ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  have hr2 : (1 + π ^ 2)⁻¹ =
      (∑ i ∈ Finset.range 1, (fun _ : ℕ ↦ (1 : ZMod 2)) i • π ^ i) + π ^ 1 := by
    rw [Finset.sum_range_one, pow_zero, one_smul, pow_one]
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π ^ 2) * (1 + π) = (1 + (π + 1)) * (1 + π) := by rw [polyDegTwo_root_sq]
      _ = ((1 + 1) + π) * (1 + π) := by ring
      _ = π * (1 + π) := by rw [add_self_eq_zero_of_algebra_zmod_two (1 : _), zero_add]
      _ = π + π ^ 2 := by ring
      _ = π + (π + 1) := by rw [polyDegTwo_root_sq]
      _ = (π + π) + 1 := by ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact invOneAddExp_eq_of_repr finrank_adjoinRoot_polyDegTwo
      isPrimitiveRoot_adjoinRoot_polyDegTwo (by decide) hr1
  · exact invOneAddConst_eq_of_repr finrank_adjoinRoot_polyDegTwo
      isPrimitiveRoot_adjoinRoot_polyDegTwo (by decide) (by decide) hr1
  · exact invOneAddExp_eq_of_repr finrank_adjoinRoot_polyDegTwo
      isPrimitiveRoot_adjoinRoot_polyDegTwo (by decide) hr2
  · exact invOneAddConst_eq_of_repr finrank_adjoinRoot_polyDegTwo
      isPrimitiveRoot_adjoinRoot_polyDegTwo (by decide) (by decide) hr2

/-- Non-vacuity witness on `GF(4)` (`m = 2, n = 3`): verifies minimal periodicity, classical
autocorrelation at `τ = 1`, arithmetic autocorrelations at `τ = 1, 2`, multiset multiplicities
of `-1` and `1` in `arithAutocorrDist 3 s`, and the `l = 1` (`m - 1`) block-count sums at
`τ = 1, 2`. -/
theorem gfFour_distribution_witness :
    HasMinimalPeriod (mSeq (AdjoinRoot.root polyDegTwo) 3) ∧
    classicalAutocorr (mSeq (AdjoinRoot.root polyDegTwo) 3) 1 = -1 ∧
    arithAutocorr (mSeq (AdjoinRoot.root polyDegTwo) 3) 1 = -1 ∧
    arithAutocorr (mSeq (AdjoinRoot.root polyDegTwo) 3) 2 = 1 ∧
    Multiset.count (-1 : ℤ) (arithAutocorrDist 3 (mSeq (AdjoinRoot.root polyDegTwo) 3)) = 1 ∧
    Multiset.count (1 : ℤ) (arithAutocorrDist 3 (mSeq (AdjoinRoot.root polyDegTwo) 3)) = 1 ∧
    ((blockTypeCount (mSeq (AdjoinRoot.root polyDegTwo) 3)
        (seqShift (mSeq (AdjoinRoot.root polyDegTwo) 3) 1) 0 0 1 +
      blockTypeCount (mSeq (AdjoinRoot.root polyDegTwo) 3)
        (seqShift (mSeq (AdjoinRoot.root polyDegTwo) 3) 1) 0 1 1 : ℕ) : ℚ) = 1 ∧
    ((blockTypeCount (mSeq (AdjoinRoot.root polyDegTwo) 3)
        (seqShift (mSeq (AdjoinRoot.root polyDegTwo) 3) 2) 0 0 1 +
      blockTypeCount (mSeq (AdjoinRoot.root polyDegTwo) 3)
        (seqShift (mSeq (AdjoinRoot.root polyDegTwo) 3) 2) 0 1 1 : ℕ) : ℚ) = 0 := by
  have hm := hasMinimalPeriod_mSeq finrank_adjoinRoot_polyDegTwo
    isPrimitiveRoot_adjoinRoot_polyDegTwo
  have hcl := classicalAutocorr_mSeq finrank_adjoinRoot_polyDegTwo
    isPrimitiveRoot_adjoinRoot_polyDegTwo (τ := 1) (by decide) (by decide)
  obtain ⟨he1, hb1, he2, hb2⟩ := gfFour_invOneAdd_witnesses
  have hac1 := arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegTwo
    isPrimitiveRoot_adjoinRoot_polyDegTwo (τ := 1) (by decide) (by decide)
  rw [he1, hb1] at hac1
  have hac2 := arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegTwo
    isPrimitiveRoot_adjoinRoot_polyDegTwo (τ := 2) (by decide) (by decide)
  rw [he2, hb2] at hac2
  have hcnt_neg := count_arithAutocorrDist_mSeq_eq finrank_adjoinRoot_polyDegTwo
    isPrimitiveRoot_adjoinRoot_polyDegTwo (ε := -1) (k := 1) (Or.inr rfl) (by decide) (by decide)
  have hcnt_pos := count_arithAutocorrDist_mSeq_eq finrank_adjoinRoot_polyDegTwo
    isPrimitiveRoot_adjoinRoot_polyDegTwo (ε := 1) (k := 1) (Or.inl rfl) (by decide) (by decide)
  have hl4_1 := blockTypeCount_mSeq_zero_add_sub_one_rat finrank_adjoinRoot_polyDegTwo
    isPrimitiveRoot_adjoinRoot_polyDegTwo (τ := 1) (by decide) (by decide)
  rw [hb1, show (0 : ZMod 2).val = 0 from rfl] at hl4_1
  norm_num at hl4_1
  have hl4_2 := blockTypeCount_mSeq_zero_add_sub_one_rat finrank_adjoinRoot_polyDegTwo
    isPrimitiveRoot_adjoinRoot_polyDegTwo (τ := 2) (by decide) (by decide)
  rw [hb2, show (1 : ZMod 2).val = 1 from rfl] at hl4_2
  norm_num at hl4_2
  refine ⟨hm, hcl, by simpa using hac1, by simpa using hac2,
    by simpa using hcnt_neg, by simpa using hcnt_pos, by simpa using hl4_1, by simpa using hl4_2⟩

/-- Canonical `InformationTheory.IsBinaryMSequence` witness on `GF(4)` (`m = 2, n = 3`),
verifying `InformationTheory.IsBinaryMSequence 2` and canonical
`InformationTheory.arithmeticAutocorrelation` values `-1` and `1` at shifts `τ = 1, 2`. -/
theorem gfFour_canonical_mSequence_witness :
    InformationTheory.IsBinaryMSequence 2
        (periodicExtend (mSeq (AdjoinRoot.root polyDegTwo) 3)) ∧
      InformationTheory.arithmeticAutocorrelation
        (periodicExtend (mSeq (AdjoinRoot.root polyDegTwo) 3)) 3 1 = -1 ∧
      InformationTheory.arithmeticAutocorrelation
        (periodicExtend (mSeq (AdjoinRoot.root polyDegTwo) 3)) 3 2 = 1 := by
  refine ⟨isBinaryMSequence_periodicExtend_mSeq finrank_adjoinRoot_polyDegTwo
    isPrimitiveRoot_adjoinRoot_polyDegTwo, ?_, ?_⟩
  · rw [← arithAutocorr_eq_arithmeticAutocorrelation]
    exact gfFour_distribution_witness.2.2.1
  · rw [← arithAutocorr_eq_arithmeticAutocorrelation]
    exact gfFour_distribution_witness.2.2.2.1

end GFFourWitnesses

/-! ### Concrete $\mathbb{F}_8$ ($m = 3, n = 7$) witnesses -/

section GFEightWitnesses

private lemma polyDegThree_root_cube :
    AdjoinRoot.root polyDegThree ^ 3 = AdjoinRoot.root polyDegThree + 1 := by
  have hroot : AdjoinRoot.root polyDegThree ^ 3 + AdjoinRoot.root polyDegThree + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root polyDegThree
    rw [polyDegThree_def, eval₂_add, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
    exact h
  exact eq_add_one_of_add_add_one_eq_zero hroot

private lemma polyDegThree_root_pow_seven :
    AdjoinRoot.root polyDegThree ^ 7 = 1 := by
  let π : AdjoinRoot polyDegThree := AdjoinRoot.root polyDegThree
  have h6 : π ^ 6 = π ^ 2 + 1 := by
    calc
      π ^ 6 = (π ^ 3) ^ 2 := by ring
      _ = (π + 1) ^ 2 := by rw [polyDegThree_root_cube]
      _ = π ^ 2 + (π + π) + 1 := by ring
      _ = π ^ 2 + 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, add_zero]
  change π ^ 7 = 1
  calc
    π ^ 7 = π * π ^ 6 := by ring
    _ = π * (π ^ 2 + 1) := by rw [h6]
    _ = π ^ 3 + π := by ring
    _ = (π + 1) + π := by rw [polyDegThree_root_cube]
    _ = (π + π) + 1 := by ring
    _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]

/-- The extension `AdjoinRoot polyDegThree` has dimension `3` over `ZMod 2`. -/
theorem finrank_adjoinRoot_polyDegThree :
    Module.finrank (ZMod 2) (AdjoinRoot polyDegThree) = 3 := by
  rw [(AdjoinRoot.powerBasis polyDegThree_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    polyDegThree_natDegree]

private lemma polyDegThree_root_ne_one :
    AdjoinRoot.root polyDegThree ≠ 1 := by
  intro hone
  have h4 : AdjoinRoot.root polyDegThree ^ 3 = AdjoinRoot.root polyDegThree + 1 :=
    polyDegThree_root_cube
  rw [hone, one_pow, add_self_eq_zero_of_algebra_zmod_two (1 : _)] at h4
  exact one_ne_zero h4

/-- `AdjoinRoot.root polyDegThree` is a primitive `(2 ^ 3 - 1)`-th root of unity. -/
theorem isPrimitiveRoot_adjoinRoot_polyDegThree :
    IsPrimitiveRoot (AdjoinRoot.root polyDegThree) (2 ^ 3 - 1) := by
  let π : AdjoinRoot polyDegThree := AdjoinRoot.root polyDegThree
  rw [show 2 ^ 3 - 1 = 7 by decide, IsPrimitiveRoot.iff_def]
  refine ⟨polyDegThree_root_pow_seven, fun l hl ↦ ?_⟩
  have hord : orderOf π ∣ 7 := orderOf_dvd_of_pow_eq_one polyDegThree_root_pow_seven
  have hne1 : orderOf π ≠ 1 := by
    intro h1
    exact polyDegThree_root_ne_one (orderOf_eq_one_iff.mp h1)
  have h7 : orderOf π = 7 := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hord |>.resolve_left hne1
  rw [← h7]
  exact orderOf_dvd_iff_pow_eq_one.mpr hl

/-- Concrete `mSeq` generated by `AdjoinRoot.root polyDegThree` over `ZMod 2`. -/
theorem mSeq_adjoinRoot_polyDegThree :
    mSeq (AdjoinRoot.root polyDegThree) 7 = ![1, 0, 0, 1, 0, 1, 1] := by
  let π : AdjoinRoot polyDegThree := AdjoinRoot.root polyDegThree
  have h3 : π ^ 3 = π + 1 := polyDegThree_root_cube
  have h4 : π ^ 4 = π ^ 2 + π := by
    calc
      π ^ 4 = π * π ^ 3 := by ring
      _ = π * (π + 1) := by rw [h3]
      _ = π ^ 2 + π := by ring
  have htr : ∀ x : AdjoinRoot polyDegThree,
      algebraMap (ZMod 2) (AdjoinRoot polyDegThree) (Algebra.trace (ZMod 2) _ x) =
        x + x ^ 2 + x ^ 4 := by
    intro x
    rw [algebraMap_trace_eq_sum_two_pow finrank_adjoinRoot_polyDegThree, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one, pow_two]
    norm_num
  have hs0 : Algebra.trace (ZMod 2) _ (π ^ 0) = 1 := by
    apply eq_one_of_algebraMap_zmod_two (AdjoinRoot polyDegThree)
    rw [pow_zero, htr 1, one_pow, one_pow, add_assoc,
      add_self_eq_zero_of_algebra_zmod_two (1 : _), add_zero]
  have hs1 : Algebra.trace (ZMod 2) _ (π ^ 1) = 0 := by
    apply eq_zero_of_algebraMap_zmod_two (AdjoinRoot polyDegThree)
    rw [pow_one, htr π, h4]
    calc
      π + π ^ 2 + (π ^ 2 + π) = (π + π) + (π ^ 2 + π ^ 2) := by ring
      _ = 0 := by
        rw [add_self_eq_zero_of_algebra_zmod_two π,
          add_self_eq_zero_of_algebra_zmod_two (π ^ 2), add_zero]
  have hs2 : Algebra.trace (ZMod 2) _ (π ^ 2) = 0 := by
    apply eq_zero_of_algebraMap_zmod_two (AdjoinRoot polyDegThree)
    have h8 : π ^ 8 = π := by
      rw [show (8 : ℕ) = 7 + 1 by decide, pow_succ, polyDegThree_root_pow_seven, one_mul]
    rw [htr (π ^ 2), show (π ^ 2) ^ 2 = π ^ 4 by ring, show (π ^ 2) ^ 4 = π ^ 8 by ring, h8, h4]
    calc
      π ^ 2 + (π ^ 2 + π) + π = (π ^ 2 + π ^ 2) + (π + π) := by ring
      _ = 0 := by
        rw [add_self_eq_zero_of_algebra_zmod_two (π ^ 2),
          add_self_eq_zero_of_algebra_zmod_two π, add_zero]
  have hrec : ∀ k : ℕ,
      Algebra.trace (ZMod 2) _ (π ^ (k + 3)) =
        Algebra.trace (ZMod 2) _ (π ^ (k + 1)) + Algebra.trace (ZMod 2) _ (π ^ k) := by
    intro k
    rw [pow_add, h3, mul_add, mul_one, map_add, ← pow_succ]
  have hs3 : Algebra.trace (ZMod 2) _ (π ^ 3) = 1 := by
    rw [hrec 0, show (0 + 1 : ℕ) = 1 from rfl, hs1, hs0]; decide
  have hs4 : Algebra.trace (ZMod 2) _ (π ^ 4) = 0 := by
    rw [hrec 1, show (1 + 1 : ℕ) = 2 from rfl, hs2, hs1]; decide
  have hs5 : Algebra.trace (ZMod 2) _ (π ^ 5) = 1 := by
    simpa [hs3, hs2] using hrec 2
  have hs6 : Algebra.trace (ZMod 2) _ (π ^ 6) = 1 := by
    simpa [hs4, hs3] using hrec 3
  ext i
  rw [mSeq_apply]
  fin_cases i
  · exact hs0
  · exact hs1
  · exact hs2
  · exact hs3
  · exact hs4
  · exact hs5
  · exact hs6

/-- Explicit `invOneAddExp` and `invOneAddConst` witnesses in `GF(8)` covering all four
combinations `(e, b₀) ∈ {(1, 0), (1, 1), (2, 0), (2, 1)}`. -/
theorem gfEight_invOneAdd_witnesses :
    (invOneAddExp finrank_adjoinRoot_polyDegThree isPrimitiveRoot_adjoinRoot_polyDegThree 1 = 2 ∧
     invOneAddConst finrank_adjoinRoot_polyDegThree isPrimitiveRoot_adjoinRoot_polyDegThree 1 = 0) ∧
    (invOneAddExp finrank_adjoinRoot_polyDegThree isPrimitiveRoot_adjoinRoot_polyDegThree 2 = 1 ∧
     invOneAddConst finrank_adjoinRoot_polyDegThree isPrimitiveRoot_adjoinRoot_polyDegThree 2 = 0) ∧
    (invOneAddExp finrank_adjoinRoot_polyDegThree isPrimitiveRoot_adjoinRoot_polyDegThree 3 = 2 ∧
     invOneAddConst finrank_adjoinRoot_polyDegThree isPrimitiveRoot_adjoinRoot_polyDegThree 3 = 1) ∧
    (invOneAddExp finrank_adjoinRoot_polyDegThree isPrimitiveRoot_adjoinRoot_polyDegThree 5 = 1 ∧
     invOneAddConst finrank_adjoinRoot_polyDegThree
       isPrimitiveRoot_adjoinRoot_polyDegThree 5 = 1) := by
  let π : AdjoinRoot polyDegThree := AdjoinRoot.root polyDegThree
  have h3 : π ^ 3 = π + 1 := polyDegThree_root_cube
  have hr1 : (1 + π ^ 1)⁻¹ =
      (∑ i ∈ Finset.range 2, (fun i ↦ if i = 0 then (0 : ZMod 2) else 1) i • π ^ i) + π ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, ↓reduceIte, zero_smul, zero_add, one_ne_zero, one_smul]
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π) * (π + π ^ 2) = π + (π ^ 2 + π ^ 2) + π ^ 3 := by ring
      _ = (π + π) + 1 := by
        rw [add_self_eq_zero_of_algebra_zmod_two (π ^ 2), add_zero, h3]; ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  have hr2 : (1 + π ^ 2)⁻¹ =
      (∑ i ∈ Finset.range 1, (fun _ : ℕ ↦ (0 : ZMod 2)) i • π ^ i) + π ^ 1 := by
    rw [Finset.sum_range_one, pow_zero, pow_one, zero_smul, zero_add]
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π ^ 2) * π = π + π ^ 3 := by ring
      _ = (π + π) + 1 := by rw [h3]; ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  have hr3 : (1 + π ^ 3)⁻¹ =
      (∑ i ∈ Finset.range 2, (fun i ↦ if i = 0 then (1 : ZMod 2) else 0) i • π ^ i) + π ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, ↓reduceIte, one_smul, one_ne_zero, zero_smul, add_zero]
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π ^ 3) * (1 + π ^ 2) = (1 + (π + 1)) * (1 + π ^ 2) := by rw [h3]
      _ = ((1 + 1) + π) * (1 + π ^ 2) := by ring
      _ = π * (1 + π ^ 2) := by rw [add_self_eq_zero_of_algebra_zmod_two (1 : _), zero_add]
      _ = π + π ^ 3 := by ring
      _ = (π + π) + 1 := by rw [h3]; ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  have hr5 : (1 + π ^ 5)⁻¹ =
      (∑ i ∈ Finset.range 1, (fun _ : ℕ ↦ (1 : ZMod 2)) i • π ^ i) + π ^ 1 := by
    rw [Finset.sum_range_one, pow_zero, pow_one, one_smul]
    have h5 : π ^ 5 = π ^ 2 + π + 1 := by
      calc
        π ^ 5 = π ^ 2 * π ^ 3 := by ring
        _ = π ^ 2 * (π + 1) := by rw [h3]
        _ = π ^ 3 + π ^ 2 := by ring
        _ = π ^ 2 + π + 1 := by rw [h3]; ring
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π ^ 5) * (1 + π) = (1 + (π ^ 2 + π + 1)) * (1 + π) := by rw [h5]
      _ = ((1 + 1) + π ^ 2 + π) * (1 + π) := by ring
      _ = (π ^ 2 + π) * (1 + π) := by rw [add_self_eq_zero_of_algebra_zmod_two (1 : _), zero_add]
      _ = (π ^ 2 + π ^ 2) + π + π ^ 3 := by ring
      _ = π + (π + 1) := by rw [add_self_eq_zero_of_algebra_zmod_two (π ^ 2), zero_add, h3]
      _ = (π + π) + 1 := by ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact invOneAddExp_eq_of_repr finrank_adjoinRoot_polyDegThree
      isPrimitiveRoot_adjoinRoot_polyDegThree (by decide) hr1
  · exact invOneAddConst_eq_of_repr finrank_adjoinRoot_polyDegThree
      isPrimitiveRoot_adjoinRoot_polyDegThree (by decide) (by decide) hr1
  · exact invOneAddExp_eq_of_repr finrank_adjoinRoot_polyDegThree
      isPrimitiveRoot_adjoinRoot_polyDegThree (by decide) hr2
  · exact invOneAddConst_eq_of_repr finrank_adjoinRoot_polyDegThree
      isPrimitiveRoot_adjoinRoot_polyDegThree (by decide) (by decide) hr2
  · exact invOneAddExp_eq_of_repr finrank_adjoinRoot_polyDegThree
      isPrimitiveRoot_adjoinRoot_polyDegThree (by decide) hr3
  · exact invOneAddConst_eq_of_repr finrank_adjoinRoot_polyDegThree
      isPrimitiveRoot_adjoinRoot_polyDegThree (by decide) (by decide) hr3
  · exact invOneAddExp_eq_of_repr finrank_adjoinRoot_polyDegThree
      isPrimitiveRoot_adjoinRoot_polyDegThree (by decide) hr5
  · exact invOneAddConst_eq_of_repr finrank_adjoinRoot_polyDegThree
      isPrimitiveRoot_adjoinRoot_polyDegThree (by decide) (by decide) hr5

/-- Non-vacuity witness on `GF(8)` (`m = 3, n = 7`): verifies the `l = 1` block-count sums at
`τ = 1, 3, 2, 5` (covering `(e, b₀) ∈ {(2, 0), (2, 1), (1, 0), (1, 1)}`), arithmetic
autocorrelations at `τ = 1, 2, 3, 5`, and multiset multiplicities of `-1, 1, -3, 3` in
`arithAutocorrDist 7 s`. -/
theorem gfEight_lemma4_and_thm2_witness :
    let s := mSeq (AdjoinRoot.root polyDegThree) 7
    (blockTypeCount s (seqShift s 1) 0 0 1 + blockTypeCount s (seqShift s 1) 0 1 1 = 0) ∧
    (blockTypeCount s (seqShift s 3) 0 0 1 + blockTypeCount s (seqShift s 3) 0 1 1 = 1) ∧
    (blockTypeCount s (seqShift s 2) 0 0 1 + blockTypeCount s (seqShift s 2) 0 1 1 = 1) ∧
    (blockTypeCount s (seqShift s 5) 0 0 1 + blockTypeCount s (seqShift s 5) 0 1 1 = 0) ∧
    arithAutocorr s 1 = -1 ∧ arithAutocorr s 2 = -3 ∧
    arithAutocorr s 3 = 1 ∧ arithAutocorr s 5 = 3 ∧
    Multiset.count (-1 : ℤ) (arithAutocorrDist 7 s) = 2 ∧
    Multiset.count (1 : ℤ) (arithAutocorrDist 7 s) = 2 ∧
    Multiset.count (-3 : ℤ) (arithAutocorrDist 7 s) = 1 ∧
    Multiset.count (3 : ℤ) (arithAutocorrDist 7 s) = 1 := by
  obtain ⟨⟨he1, hb1⟩, ⟨he2, hb2⟩, ⟨he3, hb3⟩, ⟨he5, hb5⟩⟩ := gfEight_invOneAdd_witnesses
  have hl1 := blockTypeCount_mSeq_zero_add_of_eq_sub_one finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (τ := 1) (l := 1) (by decide) (by decide)
    (by decide) (by decide) (by rw [he1])
  rw [hb1] at hl1
  have hl3 := blockTypeCount_mSeq_zero_add_of_eq_sub_one finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (τ := 3) (l := 1) (by decide) (by decide)
    (by decide) (by decide) (by rw [he3])
  rw [hb3] at hl3
  have hl2 := blockTypeCount_mSeq_zero_add_of_ge finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (τ := 2) (l := 1) (by decide) (by decide)
    (by decide) (by decide) (by rw [he2])
  rw [hb2] at hl2
  have hl5 := blockTypeCount_mSeq_zero_add_of_ge finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (τ := 5) (l := 1) (by decide) (by decide)
    (by decide) (by decide) (by rw [he5])
  rw [hb5] at hl5
  have hac1 := arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (τ := 1) (by decide) (by decide)
  rw [he1, hb1] at hac1
  have hac2 := arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (τ := 2) (by decide) (by decide)
  rw [he2, hb2] at hac2
  have hac3 := arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (τ := 3) (by decide) (by decide)
  rw [he3, hb3] at hac3
  have hac5 := arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (τ := 5) (by decide) (by decide)
  rw [he5, hb5] at hac5
  have hc_m1 := count_arithAutocorrDist_mSeq_eq finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (ε := -1) (k := 1) (Or.inr rfl) (by decide) (by decide)
  have hc_p1 := count_arithAutocorrDist_mSeq_eq finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (ε := 1) (k := 1) (Or.inl rfl) (by decide) (by decide)
  have hc_m3 := count_arithAutocorrDist_mSeq_eq finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (ε := -1) (k := 2) (Or.inr rfl) (by decide) (by decide)
  have hc_p3 := count_arithAutocorrDist_mSeq_eq finrank_adjoinRoot_polyDegThree
    isPrimitiveRoot_adjoinRoot_polyDegThree (ε := 1) (k := 2) (Or.inl rfl) (by decide) (by decide)
  refine ⟨by simpa using hl1, by simpa using hl3, by simpa using hl2, by simpa using hl5,
    by simpa using hac1, by simpa using hac2, by simpa using hac3, by simpa using hac5,
    by simpa using hc_m1, by simpa using hc_p1, by simpa using hc_m3, by simpa using hc_p3⟩

end GFEightWitnesses

/-! ### Concrete $\mathbb{F}_{16}$ ($m = 4, n = 15$) witnesses -/

section GFSixteenWitnesses

private lemma polyDegFour_root_pow_four :
    AdjoinRoot.root polyDegFour ^ 4 = AdjoinRoot.root polyDegFour + 1 := by
  have hroot : AdjoinRoot.root polyDegFour ^ 4 + AdjoinRoot.root polyDegFour + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root polyDegFour
    rw [polyDegFour_def, eval₂_add, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
    exact h
  exact eq_add_one_of_add_add_one_eq_zero hroot

private lemma polyDegFour_root_ne_zero :
    AdjoinRoot.root polyDegFour ≠ 0 := by
  intro hz
  have h := polyDegFour_root_pow_four
  rw [hz, zero_pow (by decide : 4 ≠ 0), zero_add] at h
  exact zero_ne_one h

private lemma polyDegFour_root_pow_fifteen :
    AdjoinRoot.root polyDegFour ^ 15 = 1 := by
  let π : AdjoinRoot polyDegFour := AdjoinRoot.root polyDegFour
  have h4 : π ^ 4 = π + 1 := polyDegFour_root_pow_four
  have h8 : π ^ 8 = π ^ 2 + 1 := by
    calc
      π ^ 8 = (π ^ 4) ^ 2 := by ring
      _ = (π + 1) ^ 2 := by rw [h4]
      _ = π ^ 2 + (π + π) + 1 := by ring
      _ = π ^ 2 + 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, add_zero]
  have h16 : π ^ 16 = π := by
    calc
      π ^ 16 = (π ^ 8) ^ 2 := by ring
      _ = (π ^ 2 + 1) ^ 2 := by rw [h8]
      _ = π ^ 4 + (π ^ 2 + π ^ 2) + 1 := by ring
      _ = (π + 1) + 0 + 1 := by rw [h4, add_self_eq_zero_of_algebra_zmod_two (π ^ 2)]
      _ = π + (1 + 1) := by ring
      _ = π := by rw [add_self_eq_zero_of_algebra_zmod_two (1 : _), add_zero]
  have hmul : π * π ^ 15 = π * 1 := by
    rw [← pow_succ', h16, mul_one]
  exact mul_left_cancel₀ polyDegFour_root_ne_zero hmul

/-- The extension `AdjoinRoot polyDegFour` has dimension `4` over `ZMod 2`. -/
theorem finrank_adjoinRoot_polyDegFour :
    Module.finrank (ZMod 2) (AdjoinRoot polyDegFour) = 4 := by
  rw [(AdjoinRoot.powerBasis polyDegFour_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    polyDegFour_natDegree]

private lemma polyDegFour_pow_eq_one_contradiction {c : Fin 4 → ZMod 2}
    (hsum : ∑ i : Fin 4, c i • AdjoinRoot.root polyDegFour ^ (i : ℕ) = 0) :
    ∀ i : Fin 4, c i = 0 := by
  let pb := AdjoinRoot.powerBasis polyDegFour_monic.ne_zero
  let b := pb.basis.reindex (finCongr polyDegFour_natDegree)
  refine Fintype.linearIndependent_iff.mp b.linearIndependent c ?_
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [b, pb]
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

/-- `AdjoinRoot.root polyDegFour` is a primitive `(2 ^ 4 - 1)`-th root of unity. -/
theorem isPrimitiveRoot_adjoinRoot_polyDegFour :
    IsPrimitiveRoot (AdjoinRoot.root polyDegFour) (2 ^ 4 - 1) := by
  let π : AdjoinRoot polyDegFour := AdjoinRoot.root polyDegFour
  have hne3 : π ^ 3 ≠ 1 := by
    intro h3
    let c : Fin 4 → ZMod 2 := fun i ↦ if i = 0 ∨ i = 3 then 1 else 0
    have hc0 : c 0 = 1 := by decide
    have hc1 : c 1 = 0 := by decide
    have hc2 : c 2 = 0 := by decide
    have hc3 : c 3 = 1 := by decide
    have hsum : ∑ i : Fin 4, c i • π ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3, one_smul, zero_smul, zero_smul, one_smul,
        add_zero, add_zero, show ((0 : Fin 4) : ℕ) = 0 from rfl,
        show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero]
      rw [h3, add_self_eq_zero_of_algebra_zmod_two (1 : _)]
    exact one_ne_zero (polyDegFour_pow_eq_one_contradiction hsum 0)
  have hne5 : π ^ 5 ≠ 1 := by
    intro h5
    have hpow5 : π ^ 5 = π ^ 2 + π := by
      calc
        π ^ 5 = π * π ^ 4 := by ring
        _ = π * (π + 1) := by rw [polyDegFour_root_pow_four]
        _ = π ^ 2 + π := by ring
    let c : Fin 4 → ZMod 2 := fun i ↦ if i = 3 then 0 else 1
    have hc0 : c 0 = 1 := by decide
    have hc1 : c 1 = 1 := by decide
    have hc2 : c 2 = 1 := by decide
    have hc3 : c 3 = 0 := by decide
    have hsum : ∑ i : Fin 4, c i • π ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3, one_smul, one_smul, one_smul, zero_smul,
        add_zero, show ((0 : Fin 4) : ℕ) = 0 from rfl,
        show ((1 : Fin 4) : ℕ) = 1 from rfl, show ((2 : Fin 4) : ℕ) = 2 from rfl,
        pow_zero, pow_one]
      rw [add_assoc, add_comm π (π ^ 2), ← hpow5, h5,
        add_self_eq_zero_of_algebra_zmod_two (1 : _)]
    exact one_ne_zero (polyDegFour_pow_eq_one_contradiction hsum 0)
  rw [show 2 ^ 4 - 1 = 15 by decide, IsPrimitiveRoot.iff_def]
  refine ⟨polyDegFour_root_pow_fifteen, fun l hl ↦ ?_⟩
  have hord : orderOf π ∣ 15 := orderOf_dvd_of_pow_eq_one polyDegFour_root_pow_fifteen
  have hle15 : orderOf π ≤ 15 := Nat.le_of_dvd (by decide) hord
  have hcases : orderOf π = 15 ∨ orderOf π ∣ 3 ∨ orderOf π ∣ 5 := by
    interval_cases h : orderOf π <;> simp_all
  rcases hcases with h15 | h3 | h5
  · rw [← h15]
    exact orderOf_dvd_iff_pow_eq_one.mpr hl
  · exact absurd (orderOf_dvd_iff_pow_eq_one.mp h3) hne3
  · exact absurd (orderOf_dvd_iff_pow_eq_one.mp h5) hne5

/-- Concrete `mSeq` generated by `AdjoinRoot.root polyDegFour` over `ZMod 2`. -/
theorem mSeq_adjoinRoot_polyDegFour :
    mSeq (AdjoinRoot.root polyDegFour) 15 =
      ![0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1] := by
  let π : AdjoinRoot polyDegFour := AdjoinRoot.root polyDegFour
  have h4 : π ^ 4 = π + 1 := polyDegFour_root_pow_four
  have h8 : π ^ 8 = π ^ 2 + 1 := by
    calc
      π ^ 8 = (π ^ 4) ^ 2 := by ring
      _ = (π + 1) ^ 2 := by rw [h4]
      _ = π ^ 2 + (π + π) + 1 := by ring
      _ = π ^ 2 + 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, add_zero]
  have h16 : π ^ 16 = π := by
    rw [show (16 : ℕ) = 15 + 1 by decide, pow_succ, polyDegFour_root_pow_fifteen, one_mul]
  have htr : ∀ x : AdjoinRoot polyDegFour,
      algebraMap (ZMod 2) (AdjoinRoot polyDegFour) (Algebra.trace (ZMod 2) _ x) =
        x + x ^ 2 + x ^ 4 + x ^ 8 := by
    intro x
    rw [algebraMap_trace_eq_sum_two_pow finrank_adjoinRoot_polyDegFour, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      pow_one]
    norm_num
  have hs0 : Algebra.trace (ZMod 2) _ (π ^ 0) = 0 := by
    apply eq_zero_of_algebraMap_zmod_two (AdjoinRoot polyDegFour)
    rw [pow_zero, htr 1, one_pow, one_pow, one_pow]
    calc
      (1 + 1 + 1 + 1 : AdjoinRoot polyDegFour) = (1 + 1) + (1 + 1) := by ring
      _ = 0 := by rw [add_self_eq_zero_of_algebra_zmod_two (1 : _), zero_add]
  have hs1 : Algebra.trace (ZMod 2) _ (π ^ 1) = 0 := by
    apply eq_zero_of_algebraMap_zmod_two (AdjoinRoot polyDegFour)
    rw [pow_one, htr π, h4, h8]
    calc
      π + π ^ 2 + (π + 1) + (π ^ 2 + 1) = (π + π) + (π ^ 2 + π ^ 2) + (1 + 1) := by ring
      _ = 0 := by
        rw [add_self_eq_zero_of_algebra_zmod_two π,
          add_self_eq_zero_of_algebra_zmod_two (π ^ 2),
          add_self_eq_zero_of_algebra_zmod_two (1 : _), add_zero, add_zero]
  have hs2 : Algebra.trace (ZMod 2) _ (π ^ 2) = 0 := by
    apply eq_zero_of_algebraMap_zmod_two (AdjoinRoot polyDegFour)
    rw [htr (π ^ 2), show (π ^ 2) ^ 2 = π ^ 4 by ring, show (π ^ 2) ^ 4 = π ^ 8 by ring,
      show (π ^ 2) ^ 8 = π ^ 16 by ring, h4, h8, h16]
    calc
      π ^ 2 + (π + 1) + (π ^ 2 + 1) + π = (π + π) + (π ^ 2 + π ^ 2) + (1 + 1) := by ring
      _ = 0 := by
        rw [add_self_eq_zero_of_algebra_zmod_two π,
          add_self_eq_zero_of_algebra_zmod_two (π ^ 2),
          add_self_eq_zero_of_algebra_zmod_two (1 : _), add_zero, add_zero]
  have hs3 : Algebra.trace (ZMod 2) _ (π ^ 3) = 1 := by
    apply eq_one_of_algebraMap_zmod_two (AdjoinRoot polyDegFour)
    have h6 : π ^ 6 = π ^ 3 + π ^ 2 := by
      calc
        π ^ 6 = π ^ 2 * π ^ 4 := by ring
        _ = π ^ 2 * (π + 1) := by rw [h4]
        _ = π ^ 3 + π ^ 2 := by ring
    have h12 : π ^ 12 = π ^ 3 + π ^ 2 + π + 1 := by
      calc
        π ^ 12 = π ^ 4 * π ^ 8 := by ring
        _ = (π + 1) * (π ^ 2 + 1) := by rw [h4, h8]
        _ = π ^ 3 + π ^ 2 + π + 1 := by ring
    have h24 : π ^ 24 = π ^ 3 + π := by
      calc
        π ^ 24 = π ^ 15 * (π * π ^ 8) := by ring
        _ = π * (π ^ 2 + 1) := by rw [polyDegFour_root_pow_fifteen, one_mul, h8]
        _ = π ^ 3 + π := by ring
    rw [htr (π ^ 3), show (π ^ 3) ^ 2 = π ^ 6 by ring, show (π ^ 3) ^ 4 = π ^ 12 by ring,
      show (π ^ 3) ^ 8 = π ^ 24 by ring, h6, h12, h24]
    calc
      π ^ 3 + (π ^ 3 + π ^ 2) + (π ^ 3 + π ^ 2 + π + 1) + (π ^ 3 + π)
          = ((π ^ 3 + π ^ 3) + (π ^ 3 + π ^ 3)) + (π ^ 2 + π ^ 2) + (π + π) + 1 := by ring
      _ = 1 := by
        simp only [add_self_eq_zero_of_algebra_zmod_two, zero_add]
  have hrec : ∀ k : ℕ,
      Algebra.trace (ZMod 2) _ (π ^ (k + 4)) =
        Algebra.trace (ZMod 2) _ (π ^ (k + 1)) + Algebra.trace (ZMod 2) _ (π ^ k) := by
    intro k
    rw [pow_add, h4, mul_add, mul_one, map_add, ← pow_succ]
  have hs4 : Algebra.trace (ZMod 2) _ (π ^ 4) = 0 := by
    rw [hrec 0, show (0 + 1 : ℕ) = 1 from rfl, hs1, hs0]; decide
  have hs5 : Algebra.trace (ZMod 2) _ (π ^ 5) = 0 := by
    rw [hrec 1, show (1 + 1 : ℕ) = 2 from rfl, hs2, hs1]; decide
  have hs6 : Algebra.trace (ZMod 2) _ (π ^ 6) = 1 := by
    rw [hrec 2, hs3, hs2]; decide
  have hs7 : Algebra.trace (ZMod 2) _ (π ^ 7) = 1 := by
    rw [hrec 3, hs4, hs3]; decide
  have hs8 : Algebra.trace (ZMod 2) _ (π ^ 8) = 0 := by
    rw [hrec 4, hs5, hs4]; decide
  have hs9 : Algebra.trace (ZMod 2) _ (π ^ 9) = 1 := by
    rw [hrec 5, hs6, hs5]; decide
  have hs10 : Algebra.trace (ZMod 2) _ (π ^ 10) = 0 := by
    rw [hrec 6, hs7, hs6]; decide
  have hs11 : Algebra.trace (ZMod 2) _ (π ^ 11) = 1 := by
    rw [hrec 7, hs8, hs7]; decide
  have hs12 : Algebra.trace (ZMod 2) _ (π ^ 12) = 1 := by
    rw [hrec 8, hs9, hs8]; decide
  have hs13 : Algebra.trace (ZMod 2) _ (π ^ 13) = 1 := by
    rw [hrec 9, hs10, hs9]; decide
  have hs14 : Algebra.trace (ZMod 2) _ (π ^ 14) = 1 := by
    rw [hrec 10, hs11, hs10]; decide
  ext i
  rw [mSeq_apply]
  fin_cases i
  · exact hs0
  · exact hs1
  · exact hs2
  · exact hs3
  · exact hs4
  · exact hs5
  · exact hs6
  · exact hs7
  · exact hs8
  · exact hs9
  · exact hs10
  · exact hs11
  · exact hs12
  · exact hs13
  · exact hs14

/-- Explicit `invOneAddExp` and `invOneAddConst` witnesses in `GF(16)` for shifts `τ = 1, 2, 3, 12`,
achieving top exponents `e = 3` (`≥ 3`) and `e = 1` with both `b₀ = 0` and `b₀ = 1`. -/
theorem gfSixteen_invOneAdd_witnesses :
    (invOneAddExp finrank_adjoinRoot_polyDegFour isPrimitiveRoot_adjoinRoot_polyDegFour 1 = 3 ∧
     invOneAddConst finrank_adjoinRoot_polyDegFour isPrimitiveRoot_adjoinRoot_polyDegFour 1 = 0) ∧
    (invOneAddExp finrank_adjoinRoot_polyDegFour isPrimitiveRoot_adjoinRoot_polyDegFour 2 = 3 ∧
     invOneAddConst finrank_adjoinRoot_polyDegFour isPrimitiveRoot_adjoinRoot_polyDegFour 2 = 1) ∧
    (invOneAddExp finrank_adjoinRoot_polyDegFour isPrimitiveRoot_adjoinRoot_polyDegFour 3 = 1 ∧
     invOneAddConst finrank_adjoinRoot_polyDegFour isPrimitiveRoot_adjoinRoot_polyDegFour 3 = 0) ∧
    (invOneAddExp finrank_adjoinRoot_polyDegFour isPrimitiveRoot_adjoinRoot_polyDegFour 12 = 1 ∧
     invOneAddConst finrank_adjoinRoot_polyDegFour
       isPrimitiveRoot_adjoinRoot_polyDegFour 12 = 1) := by
  let π : AdjoinRoot polyDegFour := AdjoinRoot.root polyDegFour
  have h4 : π ^ 4 = π + 1 := polyDegFour_root_pow_four
  have h5 : π ^ 5 = π ^ 2 + π := by
    calc
      π ^ 5 = π * π ^ 4 := by ring
      _ = π * (π + 1) := by rw [h4]
      _ = π ^ 2 + π := by ring
  have hr1 : (1 + π ^ 1)⁻¹ =
      (∑ i ∈ Finset.range 3, (fun i ↦ if i = 0 then (0 : ZMod 2) else 1) i • π ^ i) + π ^ 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, ↓reduceIte, zero_smul, zero_add, one_ne_zero,
      show (2 : ℕ) ≠ 0 from by decide, one_smul]
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π) * (π + π ^ 2 + π ^ 3) = π + (π ^ 2 + π ^ 2) + (π ^ 3 + π ^ 3) + π ^ 4 := by ring
      _ = (π + π) + 1 := by
        rw [add_self_eq_zero_of_algebra_zmod_two (π ^ 2),
          add_self_eq_zero_of_algebra_zmod_two (π ^ 3), h4]
        ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  have hr2 : (1 + π ^ 2)⁻¹ =
      (∑ i ∈ Finset.range 3, (fun i ↦ if i = 2 then (0 : ZMod 2) else 1) i • π ^ i) + π ^ 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, show (0 : ℕ) ≠ 2 from by decide,
      show (1 : ℕ) ≠ 2 from by decide, ↓reduceIte, zero_smul, add_zero, one_smul]
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π ^ 2) * (1 + π + π ^ 3) = 1 + π + π ^ 2 + (π ^ 3 + π ^ 3) + π ^ 5 := by ring
      _ = 1 + (π + π) + (π ^ 2 + π ^ 2) := by
        rw [add_self_eq_zero_of_algebra_zmod_two (π ^ 3), h5]
        ring
      _ = 1 := by
        rw [add_self_eq_zero_of_algebra_zmod_two π,
          add_self_eq_zero_of_algebra_zmod_two (π ^ 2), add_zero, add_zero]
  have hr3 : (1 + π ^ 3)⁻¹ =
      (∑ i ∈ Finset.range 1, (fun _ : ℕ ↦ (0 : ZMod 2)) i • π ^ i) + π ^ 1 := by
    rw [Finset.sum_range_one, pow_zero, pow_one, zero_smul, zero_add]
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π ^ 3) * π = π + π ^ 4 := by ring
      _ = (π + π) + 1 := by rw [h4]; ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  have hr12 : (1 + π ^ 12)⁻¹ =
      (∑ i ∈ Finset.range 1, (fun _ : ℕ ↦ (1 : ZMod 2)) i • π ^ i) + π ^ 1 := by
    rw [Finset.sum_range_one, pow_zero, pow_one, one_smul]
    have h12 : π ^ 12 = 1 + π + π ^ 2 + π ^ 3 := by
      calc
        π ^ 12 = (π ^ 4) ^ 3 := by ring
        _ = (π + 1) ^ 3 := by rw [h4]
        _ = 1 + π + (π + π) + π ^ 2 + (π ^ 2 + π ^ 2) + π ^ 3 := by ring
        _ = 1 + π + π ^ 2 + π ^ 3 := by
          rw [add_self_eq_zero_of_algebra_zmod_two π,
            add_self_eq_zero_of_algebra_zmod_two (π ^ 2), add_zero, add_zero]
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π ^ 12) * (1 + π) = (1 + (1 + π + π ^ 2 + π ^ 3)) * (1 + π) := by rw [h12]
      _ = ((1 + 1) + (π + π ^ 2 + π ^ 3)) * (1 + π) := by ring
      _ = (π + π ^ 2 + π ^ 3) * (1 + π) := by
        rw [add_self_eq_zero_of_algebra_zmod_two (1 : _), zero_add]
      _ = π + (π ^ 2 + π ^ 2) + (π ^ 3 + π ^ 3) + π ^ 4 := by ring
      _ = (π + π) + 1 := by
        rw [add_self_eq_zero_of_algebra_zmod_two (π ^ 2),
          add_self_eq_zero_of_algebra_zmod_two (π ^ 3), h4]
        ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact invOneAddExp_eq_of_repr finrank_adjoinRoot_polyDegFour
      isPrimitiveRoot_adjoinRoot_polyDegFour (by decide) hr1
  · exact invOneAddConst_eq_of_repr finrank_adjoinRoot_polyDegFour
      isPrimitiveRoot_adjoinRoot_polyDegFour (by decide) (by decide) hr1
  · exact invOneAddExp_eq_of_repr finrank_adjoinRoot_polyDegFour
      isPrimitiveRoot_adjoinRoot_polyDegFour (by decide) hr2
  · exact invOneAddConst_eq_of_repr finrank_adjoinRoot_polyDegFour
      isPrimitiveRoot_adjoinRoot_polyDegFour (by decide) (by decide) hr2
  · exact invOneAddExp_eq_of_repr finrank_adjoinRoot_polyDegFour
      isPrimitiveRoot_adjoinRoot_polyDegFour (by decide) hr3
  · exact invOneAddConst_eq_of_repr finrank_adjoinRoot_polyDegFour
      isPrimitiveRoot_adjoinRoot_polyDegFour (by decide) (by decide) hr3
  · exact invOneAddExp_eq_of_repr finrank_adjoinRoot_polyDegFour
      isPrimitiveRoot_adjoinRoot_polyDegFour (by decide) hr12
  · exact invOneAddConst_eq_of_repr finrank_adjoinRoot_polyDegFour
      isPrimitiveRoot_adjoinRoot_polyDegFour (by decide) (by decide) hr12

/-- Non-vacuity witness on `GF(16)` (`m = 4, n = 15`): verifies the `l = 1` block-count sums at
`τ = 1, 2` (with `e = 3`), the weighted block-count sums at `τ = 1, 2`, arithmetic
autocorrelations at `τ = 1, 2, 3, 12`, and the absolute-value shift counts for `k = 1, 2, 3`. -/
theorem gfSixteen_lemma4_case_I1_and_thm2_witness :
    let s := mSeq (AdjoinRoot.root polyDegFour) 15
    (blockTypeCount s (seqShift s 1) 0 0 1 + blockTypeCount s (seqShift s 1) 0 1 1 = 1) ∧
    (blockTypeCount s (seqShift s 2) 0 0 1 + blockTypeCount s (seqShift s 2) 0 1 1 = 1) ∧
    (∑ l ∈ Finset.range 4, l * (blockTypeCount s (seqShift s 1) 0 0 l +
      blockTypeCount s (seqShift s 1) 0 1 l) = 4) ∧
    (∑ l ∈ Finset.range 4, l * (blockTypeCount s (seqShift s 2) 0 0 l +
      blockTypeCount s (seqShift s 2) 0 1 l) = 3) ∧
    arithAutocorr s 1 = -1 ∧ arithAutocorr s 2 = 1 ∧
    arithAutocorr s 3 = -7 ∧ arithAutocorr s 12 = 7 ∧
    ((Finset.Ico 1 15).filter fun τ ↦ |arithAutocorr s τ| = (2 ^ 1 : ℤ) - 1).card = 8 ∧
    ((Finset.Ico 1 15).filter fun τ ↦ |arithAutocorr s τ| = (2 ^ 2 : ℤ) - 1).card = 4 ∧
    ((Finset.Ico 1 15).filter fun τ ↦ |arithAutocorr s τ| = (2 ^ 3 : ℤ) - 1).card = 2 := by
  obtain ⟨⟨he1, hb1⟩, ⟨he2, hb2⟩, ⟨he3, hb3⟩, ⟨he12, hb12⟩⟩ := gfSixteen_invOneAdd_witnesses
  have hl1 := blockTypeCount_mSeq_zero_add_of_le_sub_two finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (τ := 1) (l := 1) (by decide) (by decide)
    (by decide) (by rw [he1])
  have hl2 := blockTypeCount_mSeq_zero_add_of_le_sub_two finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (τ := 2) (l := 1) (by decide) (by decide)
    (by decide) (by rw [he2])
  have hs1 := sum_mul_blockTypeCount_mSeq_zero_add finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (τ := 1) (by decide) (by decide)
  rw [he1, hb1] at hs1
  have hs2 := sum_mul_blockTypeCount_mSeq_zero_add finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (τ := 2) (by decide) (by decide)
  rw [he2, hb2] at hs2
  have hac1 := arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (τ := 1) (by decide) (by decide)
  rw [he1, hb1] at hac1
  have hac2 := arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (τ := 2) (by decide) (by decide)
  rw [he2, hb2] at hac2
  have hac3 := arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (τ := 3) (by decide) (by decide)
  rw [he3, hb3] at hac3
  have hac12 := arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (τ := 12) (by decide) (by decide)
  rw [he12, hb12] at hac12
  have hk1 := card_filter_abs_arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (k := 1) (by decide) (by decide)
  have hk2 := card_filter_abs_arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (k := 2) (by decide) (by decide)
  have hk3 := card_filter_abs_arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegFour
    isPrimitiveRoot_adjoinRoot_polyDegFour (k := 3) (by decide) (by decide)
  refine ⟨by simpa using hl1, by simpa using hl2, by simpa using hs1, by simpa using hs2,
    by simpa using hac1, by simpa using hac2, by simpa using hac3, by simpa using hac12,
    by simpa using hk1, by simpa using hk2, by simpa using hk3⟩

end GFSixteenWitnesses

/-! ### Source discrepancy counterexamples on $\mathbb{F}_4$ -/

section ErrataCounterexamples

private lemma card_filter_arithAutocorr_gf4_eq_zero (c : ℤ) (hc1 : c ≠ -1) (hc2 : c ≠ 1) :
    ((Finset.Ico 1 3).filter fun τ ↦
      arithAutocorr (mSeq (AdjoinRoot.root polyDegTwo) 3) τ = c).card = 0 := by
  have hac1 := gfFour_distribution_witness.2.2.1
  have hac2 := gfFour_distribution_witness.2.2.2.1
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ hτ heq
  have hτ12 : τ = 1 ∨ τ = 2 := by
    rw [Finset.mem_Ico] at hτ
    omega
  rcases hτ12 with rfl | rfl
  · rw [hac1] at heq
    exact hc1 heq.symm
  · rw [hac2] at heq
    exact hc2 heq.symm

/-- Sign-convention comparison on the `GF(4)` `m`-sequence
`s = mSeq (AdjoinRoot.root polyDegTwo) 3` at shift `τ = 1`: `binaryEval (seqShift s 1) <
binaryEval s`, while `arithAutocorrDef1Literal s 1 = 1` differs from `arithAutocorr s 1 = -1`.
-/
theorem erratum_def1_literal_ne_arithAutocorr_gf4 :
    let s := mSeq (AdjoinRoot.root polyDegTwo) 3
    binaryEval (seqShift s 1) < binaryEval s ∧
    arithAutocorrDef1Literal s 1 = 1 ∧
    arithAutocorr s 1 = -1 ∧
    arithAutocorrDef1Literal s 1 ≠ arithAutocorr s 1 := by
  have hlt : binaryEval (seqShift (mSeq (AdjoinRoot.root polyDegTwo) 3) 1) <
      binaryEval (mSeq (AdjoinRoot.root polyDegTwo) 3) := by
    rw [mSeq_adjoinRoot_polyDegTwo]
    decide
  have hdef1 : arithAutocorrDef1Literal (mSeq (AdjoinRoot.root polyDegTwo) 3) 1 = 1 := by
    rw [arithAutocorrDef1Literal_eq_neg_arithAutocorr, gfFour_distribution_witness.2.2.1]
    decide
  have hac : arithAutocorr (mSeq (AdjoinRoot.root polyDegTwo) 3) 1 = -1 :=
    gfFour_distribution_witness.2.2.1
  refine ⟨hlt, hdef1, hac, ?_⟩
  rw [hdef1, hac]
  decide

/-- Counterexample showing `arithAutocorrDef1Literal` fails the positive-value constant-term
condition: on `GF(4)` at `τ = 1`, `invOneAddExp ... 1 = 2 - 1` and
`invOneAddConst ... 1 ≠ 1`, yet `arithAutocorrDef1Literal s 1 = 2 ^ 1 - 1`. -/
theorem erratum_def1_literal_violates_remark_pos_gf4 :
    let s := mSeq (AdjoinRoot.root polyDegTwo) 3
    invOneAddExp finrank_adjoinRoot_polyDegTwo isPrimitiveRoot_adjoinRoot_polyDegTwo 1 = 2 - 1 ∧
    invOneAddConst finrank_adjoinRoot_polyDegTwo isPrimitiveRoot_adjoinRoot_polyDegTwo 1 ≠ 1 ∧
    arithAutocorrDef1Literal s 1 = (2 ^ 1 : ℤ) - 1 := by
  obtain ⟨he1, hb1, _, _⟩ := gfFour_invOneAdd_witnesses
  refine ⟨he1, by rw [hb1]; decide, ?_⟩
  rw [erratum_def1_literal_ne_arithAutocorr_gf4.2.1]
  decide

/-- Counterexample on `GF(4)` (`m = 2, n = 3`) with `τ = 2`, `e = 1`, and `b₀ = 0`: the literal
bounds `1 ≤ τ < 2 ^ m - 1`, `1 ≤ e ≤ m - 1`, and identity `(1 + π ^ e)⁻¹ = b₀ • 1 + π ^ e` all
hold, yet the `l = m - 1 = 1` block-count sum `blockTypeCount s (seqShift s τ) 0 0 (m - 1) +
blockTypeCount s (seqShift s τ) 0 1 (m - 1)` disagrees with `(1 + (-1 : ℚ) ^ b₀.val) / 2`. -/
theorem erratum_lemma4_literal_hyp_counterexample_gf4 :
    let π := AdjoinRoot.root polyDegTwo
    let s := mSeq π 3
    let m : ℕ := 2
    let τ : ℕ := 2
    let e : ℕ := 1
    let b₀ : ZMod 2 := 0
    1 ≤ τ ∧ τ < 2 ^ m - 1 ∧ 1 ≤ e ∧ e ≤ m - 1 ∧
    (1 + π ^ e)⁻¹ = b₀ • (1 : AdjoinRoot polyDegTwo) + π ^ e ∧
    ((blockTypeCount s (seqShift s τ) 0 0 (m - 1) +
      blockTypeCount s (seqShift s τ) 0 1 (m - 1) : ℕ) : ℚ) ≠
      (1 + (-1 : ℚ) ^ b₀.val) / 2 := by
  let π := AdjoinRoot.root polyDegTwo
  have hinv : (1 + π ^ 1)⁻¹ = (0 : ZMod 2) • (1 : AdjoinRoot polyDegTwo) + π ^ 1 := by
    simp only [zero_smul, zero_add, pow_one]
    apply inv_eq_of_mul_eq_one_right
    calc
      (1 + π) * π = π + π ^ 2 := by ring
      _ = (π + π) + 1 := by rw [polyDegTwo_root_sq]; ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra_zmod_two π, zero_add]
  have hval := gfFour_distribution_witness.2.2.2.2.2.2.2
  refine ⟨by decide, by decide, by decide, by decide, hinv, ?_⟩
  rw [show (2 - 1 : ℕ) = 1 from rfl, hval, show (0 : ZMod 2).val = 0 from rfl]
  norm_num

/-- Counterexample on `GF(4)` (`m = 2, n = 3`) showing multiplicity discrepancy at `ε = 0` and
`k = 1`: the rational count of shifts `τ ∈ Finset.Ico 1 3` with
`arithAutocorr s τ = 0 * (2 ^ 1 - 1)` disagrees with `(2 : ℚ) ^ ((2 : ℤ) - 1 - 1)`. -/
theorem erratum_thm2_part2_eps_zero_gf4 :
    let s := mSeq (AdjoinRoot.root polyDegTwo) 3
    (((Finset.Ico 1 3).filter fun τ ↦
      arithAutocorr s τ = (0 : ℤ) * ((2 ^ 1 : ℤ) - 1)).card : ℚ) ≠
      (2 : ℚ) ^ ((2 : ℤ) - 1 - 1) := by
  have hzero := card_filter_arithAutocorr_gf4_eq_zero ((0 : ℤ) * ((2 ^ 1 : ℤ) - 1))
    (by decide) (by decide)
  dsimp only
  rw [hzero]
  norm_num

/-- Counterexample on `GF(4)` (`m = 2, n = 3`) showing multiplicity discrepancy at `k = 0` and
`ε = 1`: the rational count of shifts `τ ∈ Finset.Ico 1 3` with
`arithAutocorr s τ = 1 * (2 ^ 0 - 1)` disagrees with `(2 : ℚ) ^ ((2 : ℤ) - 0 - 1)`. -/
theorem erratum_thm2_part2_k_zero_gf4 :
    let s := mSeq (AdjoinRoot.root polyDegTwo) 3
    (((Finset.Ico 1 3).filter fun τ ↦
      arithAutocorr s τ = (1 : ℤ) * ((2 ^ 0 : ℤ) - 1)).card : ℚ) ≠
      (2 : ℚ) ^ ((2 : ℤ) - 0 - 1) := by
  have hzero := card_filter_arithAutocorr_gf4_eq_zero ((1 : ℤ) * ((2 ^ 0 : ℤ) - 1))
    (by decide) (by decide)
  dsimp only
  rw [hzero]
  norm_num

/-- Counterexample on `GF(4)` (`m = 2, n = 3`) showing multiplicity discrepancy at `k = 2` (`= m`)
and `ε = 1`: the rational count of shifts `τ ∈ Finset.Ico 1 3` with
`arithAutocorr s τ = 1 * (2 ^ 2 - 1)` disagrees with `(2 : ℚ) ^ ((2 : ℤ) - 2 - 1)`. -/
theorem erratum_thm2_part2_k_ge_m_gf4 :
    let s := mSeq (AdjoinRoot.root polyDegTwo) 3
    (((Finset.Ico 1 3).filter fun τ ↦
      arithAutocorr s τ = (1 : ℤ) * ((2 ^ 2 : ℤ) - 1)).card : ℚ) ≠
      (2 : ℚ) ^ ((2 : ℤ) - 2 - 1) := by
  have hzero := card_filter_arithAutocorr_gf4_eq_zero ((1 : ℤ) * ((2 ^ 2 : ℤ) - 1))
    (by decide) (by decide)
  dsimp only
  rw [hzero]
  norm_num

/-- Sign discrepancy in `ℚ`: for all `m, e : ℕ`,
`(2 : ℚ) ^ ((m : ℤ) - 3) * (2 - (2 : ℚ) ^ (-(e : ℤ) + 2))` differs from
`(2 : ℚ) ^ ((m : ℤ) - 2) + (2 : ℚ) ^ ((m : ℤ) - (e : ℤ) - 1)` (it equals the difference
with `-`). -/
theorem erratum_thm2_proof_sign_discrepancy (m e : ℕ) :
    (2 : ℚ) ^ ((m : ℤ) - 3) * (2 - (2 : ℚ) ^ (-(e : ℤ) + 2)) ≠
      (2 : ℚ) ^ ((m : ℤ) - 2) + (2 : ℚ) ^ ((m : ℤ) - (e : ℤ) - 1) := by
  have h2 : (2 : ℚ) ≠ 0 := by decide
  have hmul : (2 : ℚ) ^ ((m : ℤ) - 3) * (2 - (2 : ℚ) ^ (-(e : ℤ) + 2)) =
      (2 : ℚ) ^ ((m : ℤ) - 2) - (2 : ℚ) ^ ((m : ℤ) - (e : ℤ) - 1) := by
    rw [mul_sub]
    have h1 : (2 : ℚ) ^ ((m : ℤ) - 3) * 2 = (2 : ℚ) ^ ((m : ℤ) - 2) := by
      conv_lhs => enter [2]; rw [← zpow_one (2 : ℚ)]
      rw [← zpow_add₀ h2, show (m : ℤ) - 3 + 1 = (m : ℤ) - 2 by ring]
    have h2' : (2 : ℚ) ^ ((m : ℤ) - 3) * (2 : ℚ) ^ (-(e : ℤ) + 2) =
        (2 : ℚ) ^ ((m : ℤ) - (e : ℤ) - 1) := by
      rw [← zpow_add₀ h2, show (m : ℤ) - 3 + (-(e : ℤ) + 2) = (m : ℤ) - (e : ℤ) - 1 by ring]
    rw [h1, h2']
  intro heq
  rw [hmul, sub_eq_add_neg, add_left_cancel_iff] at heq
  have hpos : (0 : ℚ) < (2 : ℚ) ^ ((m : ℤ) - (e : ℤ) - 1) := zpow_pos (by decide) _
  exact absurd heq (ne_of_lt (lt_trans (neg_lt_zero.mpr hpos) hpos))

/-- Counterexample on `GF(4)` (`m = 2, n = 3`) at `k = 1`: the count of shifts
`τ ∈ Finset.Ico 1 3` satisfying `|arithAutocorr s τ| = 2 ^ 1 - 1` is not `2 ^ (3 - 1)` (the
`2 ^ (n - k)` bound). -/
theorem erratum_conj_part2_two_pow_n_sub_k_gf4 :
    let s := mSeq (AdjoinRoot.root polyDegTwo) 3
    ((Finset.Ico 1 3).filter fun τ ↦ |arithAutocorr s τ| = (2 ^ 1 : ℤ) - 1).card ≠ 2 ^ (3 - 1) := by
  have hcnt := card_filter_abs_arithAutocorr_mSeq_eq finrank_adjoinRoot_polyDegTwo
    isPrimitiveRoot_adjoinRoot_polyDegTwo (k := 1) (by decide) (by decide)
  rw [show (2 - 1 : ℕ) = 1 from rfl, show 2 ^ 2 - 1 = 3 by decide] at hcnt
  dsimp only
  rw [hcnt]
  decide

end ErrataCounterexamples

end Papers.arxiv_2211_16766
