module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v1, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08684.SimpleDisjoint

import Mathlib.Algebra.BigOperators.Fin

/-!
# Approximation Lemmas for Simple Functions

This module formalizes the countable-choice-free approximation index `simpleApproxIdx`
(`lem: pre-10.8`) and the positive-measure lower-bound subset lemma (`lem: pre-10.9`, with the
source notation slip `\lambda_1^0(j)` repaired to `\lambda_0^1(j)` and the negative-part
reading `\lambda_0^0(j)` refuted by `exists_neg_subset_of_le_const_false`) from Section 9 of
Petrakis and Zeuner, *Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng
measure theory*.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.clampNonneg`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleApproxIdxRaw`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleApproxIdx`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleApproxIdx_congr`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleApproxIdx_dom_le`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleApproxIdx_neg_lt`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleApproxIdx_mu_le`
- `Papers.arxiv_2207_08684.BishopMeasure.exists_pos_subset_of_le_const`,
  `Papers.arxiv_2207_08684.BishopMeasure.exists_neg_subset_of_le_const_false`
- `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpace` convenience wrappers for
  `simpleApproxIdx_*` and
  `exists_pos_subset_of_le_const`

## Source correspondence

`main.tex` (Section 9, lines 3574–3684):
- `\label{lem: pre-10.8}` (lines 3584–3659): `simpleApproxIdx`, `simpleApproxIdx_congr`,
  `simpleApproxIdx_dom_le`, `simpleApproxIdx_neg_lt`, `simpleApproxIdx_mu_le`.
- `\label{lem: pre-10.9}` (lines 3671–3683): `exists_pos_subset_of_le_const`,
  `exists_neg_subset_of_le_const_false`.

## Formalization Notes

In `lem: pre-10.9(b)` (`main.tex:3679`), the source prints `\forall_{x \in \lambda_1^0(j)}`,
whereas `\lambda_1^0` is the negative-part transport map from `def: famofcompl`
(`main.tex:2221`), not a subset of `X`; the intended subset is the positive part `\lambda_0^1(j)`
(`(M.complSubset j).pos`), matching Bishop–Bridges, Chapter 6, Lemma 10.9. Interpreting the
condition on the negative part `\lambda_0^0(j)` (`(M.complSubset j).neg`) fails on a valid
2-element `PreMeasureSpace` (`exists_neg_subset_of_le_const_false`), while
`exists_pos_subset_of_le_const` formalizes the intended `(M.complSubset j).pos` condition.
-/

@[expose] public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v

/-! ### 5. Approximation Subset Index (`lem: pre-10.8`) -/

section Pre10_8
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I]

/-- Replace each coefficient `a_k` of a simple function with `max a_k 0`. -/
def clampNonneg (v : SimpleFun I) : SimpleFun I where
  len := v.len
  coeff k := max (v.coeff k) 0
  idx := v.idx

private lemma clampNonneg_equiv {C : ComplementedFamily.{uᵢ, u, v} I X}
    {v : SimpleFun I} (hdisj : IsDisjointSimple C v)
    (hnonneg : (simplePartialFun C v).IsNonneg) :
    PartialFun.Equiv (simplePartialFun C (clampNonneg v)) (simplePartialFun C v) := by
  rw [simplePartialFun_equiv_iff]
  refine ⟨subsetEquiv_refl _, fun p ↦ ?_⟩
  let Φ := p.1.1; let Ψ := p.1.2
  rw [simplePartialFun_toFun, simplePartialFun_toFun]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdom_eq := Setoid.trans (simpleDom_toFun_equiv C (clampNonneg v) Φ k)
    (Setoid.trans p.2 (Setoid.symm (simpleDom_toFun_equiv C v Ψ k)))
  have hchar_eq : (charReal (C.complSubset (v.idx k))).toFun (Φ.1 k) =
      (charReal (C.complSubset (v.idx k))).toFun (Ψ.1 k) :=
    (real_equiv_iff _ _).mp ((charReal (C.complSubset (v.idx k))).map_equiv
      ((C.complSubset (v.idx k)).dom.inj_of_equiv hdom_eq))
  change max (v.coeff k) 0 * (charReal (C.complSubset (v.idx k))).toFun (Φ.1 k) =
    v.coeff k * (charReal (C.complSubset (v.idx k))).toFun (Ψ.1 k)
  rw [hchar_eq]
  by_cases hpos : (C.complSubset (v.idx k)).InPos ((C.complSubset (v.idx k)).dom.toFun (Ψ.1 k))
  · obtain ⟨a, ha⟩ := hpos
    have hcoeff : 0 ≤ v.coeff k := by
      rw [← simplePartialFun_eq_coeff_of_disjoint hdisj
        ⟨a, Setoid.trans ha (simpleDom_toFun_equiv C v Ψ k)⟩]
      exact hnonneg Ψ
    rw [max_eq_left hcoeff]
  · rw [charReal_eq_zero_of_not_inPos hpos, mul_zero, mul_zero]

variable [Nonempty X]

/-- Raw approximation index on a simple function `v` before quotienting by `simpleIndexSetoid`. -/
noncomputable def simpleApproxIdxRaw (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (N : ℕ+) (v : SimpleFun I) : I :=
  let u := clampNonneg (disjrep M v)
  M.finOrOp fun k : Fin u.len ↦
    if _ : u.coeff k < (N : ℝ)⁻¹ then M.diffOp (u.idx k) (u.idx k) else u.idx k

/-- Extensional approximation index `ϕ_N(v) : I` for `lem: pre-10.8`. -/
noncomputable def simpleApproxIdx (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (N : ℕ+) (v : SimpleFun I) : I :=
  simpleApproxIdxRaw M N (Quotient.out (Quotient.mk (simpleIndexSetoid M.family) v))

lemma simpleApproxIdx_def (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (N : ℕ+) (v : SimpleFun I) :
    simpleApproxIdx M N v =
      simpleApproxIdxRaw M N (Quotient.out (Quotient.mk (simpleIndexSetoid M.family) v)) := rfl

/-- Strong equality version of `simpleApproxIdx_congr`: equivalent simple functions yield the
exact same approximation index. -/
theorem simpleApproxIdx_eq_of_equiv (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (N : ℕ+)
    {v w : SimpleFun I}
    (heq : PartialFun.Equiv (simplePartialFun M.family v) (simplePartialFun M.family w)) :
    simpleApproxIdx M N v = simpleApproxIdx M N w := by
  have hr : (simpleIndexSetoid M.family).r v w := (simpleIndexSetoid_r M.family v w).mpr heq
  rw [simpleApproxIdx_def, simpleApproxIdx_def, Quotient.sound hr]

/-- `lem: pre-10.8` (extensionality): `simpleApproxIdx M N` respects `PartialFun.Equiv`. -/
theorem simpleApproxIdx_congr (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (N : ℕ+)
    {v w : SimpleFun I}
    (heq : PartialFun.Equiv (simplePartialFun M.family v) (simplePartialFun M.family w)) :
    simpleApproxIdx M N v ≈ simpleApproxIdx M N w := by
  rw [simpleApproxIdx_eq_of_equiv M N heq]

private lemma simpleApproxIdxRaw_spec (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (N : ℕ+)
    (v : SimpleFun I) (hv : (simplePartialFun M.family v).IsNonneg) :
    SubsetLE (M.complSubset (simpleApproxIdxRaw M N v)).dom (simpleDom M.family v) ∧
    (∀ (b : (M.complSubset (simpleApproxIdxRaw M N v)).neg.Carrier)
       (Φ : (simpleDom M.family v).Carrier),
      (M.complSubset (simpleApproxIdxRaw M N v)).neg.toFun b ≈ (simpleDom M.family v).toFun Φ →
      (simplePartialFun M.family v).toFun Φ < (N : ℝ)⁻¹) ∧
    M.mu (simpleApproxIdxRaw M N v) ≤ 2 * (N : ℝ) * simpleRawIntegral M v := by
  let d := disjrep M v; let u := clampNonneg d
  have hd_disj := disjrep_isDisjointSimple M v
  have hd_nonneg := (PartialFun.isNonneg_congr (disjrep_equiv M v)).mpr hv
  have hu_v_equiv : PartialFun.Equiv (simplePartialFun M.family u) (simplePartialFun M.family v) :=
    PartialFun.equiv_trans (clampNonneg_equiv hd_disj hd_nonneg) (disjrep_equiv M v)
  have hu_disj : IsDisjointSimple M.family u := hd_disj
  let t : Fin u.len → I := fun k ↦
    if _ : u.coeff k < (N : ℝ)⁻¹ then M.diffOp (u.idx k) (u.idx k) else u.idx k
  have ht_inPos : ∀ (k : Fin u.len) (x : X),
      (M.complSubset (t k)).InPos x → (M.complSubset (u.idx k)).InPos x := fun k x hkx ↦ by
    by_cases h : u.coeff k < (N : ℝ)⁻¹
    · rw [show t k = M.diffOp (u.idx k) (u.idx k) from dite_eq_left h, inPos_diffOp_self] at hkx
      exact False.elim hkx
    · rwa [show t k = u.idx k from dite_eq_right h] at hkx
  have ht_disj : ∀ k l : Fin u.len, k ≠ l → IsDisjointIndices M.family (t k) (t l) :=
    fun k l hkl ↦ (isDisjointIndices_iff_not_inPos_and M.family _ _).mpr fun x ⟨hkx, hlx⟩ ↦
      ((isDisjointSimple_iff_not_inPos_and M.family u).mp hu_disj k l hkl) x
        ⟨ht_inPos k x hkx, ht_inPos l x hlx⟩
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
  have hNinv : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN
  change SubsetLE (M.complSubset (M.finOrOp t)).dom _ ∧
    (∀ (b : (M.complSubset (M.finOrOp t)).neg.Carrier) (Φ : (simpleDom M.family v).Carrier),
      (M.complSubset (M.finOrOp t)).neg.toFun b ≈ (simpleDom M.family v).toFun Φ →
      (simplePartialFun M.family v).toFun Φ < (N : ℝ)⁻¹) ∧
    M.mu (M.finOrOp t) ≤ 2 * (N : ℝ) * simpleRawIntegral M v
  refine ⟨?_, ?_, ?_⟩
  · have hdom_t : SubsetEquiv (M.domInter t) (simpleDom M.family u) :=
      subsetEquiv_of_forall_iff fun x ↦ by
        rw [M.exists_domInter_equiv_iff, exists_simpleDom_equiv_iff]
        refine forall_congr' fun k ↦ ?_
        by_cases h : u.coeff k < (N : ℝ)⁻¹
        · rw [show t k = M.diffOp (u.idx k) (u.idx k) from dite_eq_left h,
            inDom_diffOp_self, inDom_complSubset_iff]
        · rw [show t k = u.idx k from dite_eq_right h, inDom_complSubset_iff]
    have hdom_uv := ((simplePartialFun_equiv_iff M.family u v).mp hu_v_equiv).1
    exact subsetLE_trans (M.dom_finOrOp t).1 (subsetLE_trans hdom_t.1 hdom_uv.1)
  · intro b Φ hbΦ
    obtain ⟨Φu, hΦu, hval⟩ := exists_eq_of_le hu_v_equiv.2 Φ
    let Φu' : (simpleDom M.family u).Carrier := Φu
    let x := (simpleDom M.family u).toFun Φu'
    have hx_neg : (M.complSubset (M.finOrOp t)).InNeg x := ⟨b, Setoid.trans hbΦ (Setoid.symm hΦu)⟩
    rw [M.inNeg_finOrOp_iff] at hx_neg
    rw [← hval]; change (simplePartialFun M.family u).toFun Φu' < (N : ℝ)⁻¹
    by_cases hex : ∃ k : Fin u.len, (M.complSubset (u.idx k)).InPos x
    · obtain ⟨k, hk⟩ := hex
      rw [simplePartialFun_eq_coeff_of_disjoint hu_disj hk]
      by_contra hge
      have hk_neg := hx_neg k
      rw [show t k = u.idx k from dite_eq_right hge] at hk_neg
      exact (M.complSubset (u.idx k)).not_inPos_and_inNeg x ⟨hk, hk_neg⟩
    · push Not at hex
      rw [simplePartialFun_toFun]
      have hsum0 : (∑ k : Fin u.len,
          u.coeff k * (charReal (M.family.complSubset (u.idx k))).toFun (Φu'.1 k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hnot : ¬ (M.family.complSubset (u.idx k)).InPos
              ((M.family.complSubset (u.idx k)).dom.toFun (Φu'.1 k)) := fun ⟨a, ha⟩ ↦
            hex k ((inPos_complSubset_iff M _ _).mpr
              ⟨a, Setoid.trans ha (simpleDom_toFun_equiv M.family u Φu' k)⟩)
          rw [charReal_eq_zero_of_not_inPos hnot, mul_zero]
      rw [hsum0]; exact hNinv
  · rw [mu_finOrOp_eq_sum M t ht_disj, ← simpleRawIntegral_congr M hu_v_equiv,
      simpleRawIntegral_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases h : u.coeff k < (N : ℝ)⁻¹
    · rw [show t k = M.diffOp (u.idx k) (u.idx k) from dite_eq_left h, mu_diffOp_self]
      exact mul_nonneg (mul_nonneg (by norm_num) hN.le)
        (mul_nonneg (le_max_right _ _) (M.mu_nonneg (u.idx k)))
    · rw [show t k = u.idx k from dite_eq_right h]
      have hle : 1 ≤ 2 * (N : ℝ) * u.coeff k := by
        have h2 : 1 ≤ (N : ℝ) * u.coeff k :=
          (mul_inv_cancel₀ hN.ne').symm ▸ mul_le_mul_of_nonneg_left (not_lt.mp h) hN.le
        nlinarith
      calc M.mu (u.idx k) = 1 * M.mu (u.idx k) := (one_mul _).symm
        _ ≤ (2 * (N : ℝ) * u.coeff k) * M.mu (u.idx k) :=
          mul_le_mul_of_nonneg_right hle (M.mu_nonneg (u.idx k))
        _ = 2 * (N : ℝ) * (u.coeff k * M.mu (u.idx k)) := by ring

/-- `lem: pre-10.8(i)`: `dom(simpleApproxIdx M N v) ⊆ simpleDom M.family v`. -/
theorem simpleApproxIdx_dom_le (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (N : ℕ+)
    (v : SimpleFun I) (hv : (simplePartialFun M.family v).IsNonneg) :
    SubsetLE (M.complSubset (simpleApproxIdx M N v)).dom (simpleDom M.family v) := by
  have heqv : PartialFun.Equiv
      (simplePartialFun M.family (Quotient.out (Quotient.mk (simpleIndexSetoid M.family) v)))
      (simplePartialFun M.family v) :=
    (simpleIndexSetoid_r M.family _ v).mp (Quotient.mk_out v)
  rw [simpleApproxIdx_def]
  exact subsetLE_trans (simpleApproxIdxRaw_spec M N _ ((PartialFun.isNonneg_congr heqv).mpr hv)).1
    ((simplePartialFun_equiv_iff M.family _ v).mp heqv).1.1

/-- `lem: pre-10.8(ii)`: on `neg(simpleApproxIdx M N v)`, `v < N⁻¹`. -/
theorem simpleApproxIdx_neg_lt (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (N : ℕ+)
    (v : SimpleFun I) (hv : (simplePartialFun M.family v).IsNonneg)
    (b : (M.complSubset (simpleApproxIdx M N v)).neg.Carrier)
    (Φ : (simpleDom M.family v).Carrier)
    (hbΦ : (M.complSubset (simpleApproxIdx M N v)).neg.toFun b ≈ (simpleDom M.family v).toFun Φ) :
    (simplePartialFun M.family v).toFun Φ < (N : ℝ)⁻¹ := by
  have heqv : PartialFun.Equiv
      (simplePartialFun M.family (Quotient.out (Quotient.mk (simpleIndexSetoid M.family) v)))
      (simplePartialFun M.family v) :=
    (simpleIndexSetoid_r M.family _ v).mp (Quotient.mk_out v)
  obtain ⟨Φ', hΦ', hval⟩ := exists_eq_of_le heqv.2 Φ; rw [← hval]
  exact (simpleApproxIdxRaw_spec M N _ ((PartialFun.isNonneg_congr heqv).mpr hv)).2.1
    b Φ' (Setoid.trans hbΦ (Setoid.symm hΦ'))

/-- `lem: pre-10.8(iii)`: `μ(simpleApproxIdx M N v) ≤ 2 · N · ∫ v dμ`. -/
theorem simpleApproxIdx_mu_le (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (N : ℕ+)
    (v : SimpleFun I) (hv : (simplePartialFun M.family v).IsNonneg) :
    M.mu (simpleApproxIdx M N v) ≤ 2 * (N : ℝ) * simpleRawIntegral M v := by
  have heqv : PartialFun.Equiv
      (simplePartialFun M.family (Quotient.out (Quotient.mk (simpleIndexSetoid M.family) v)))
      (simplePartialFun M.family v) :=
    (simpleIndexSetoid_r M.family _ v).mp (Quotient.mk_out v)
  rw [simpleApproxIdx_def, ← simpleRawIntegral_congr M heqv]
  exact (simpleApproxIdxRaw_spec M N _ ((PartialFun.isNonneg_congr heqv).mpr hv)).2.2

end Pre10_8

/-! ### 6. Positive-Measure Lower-Bound Subset (`lem: pre-10.9`) -/

section Pre10_9
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- `lem: pre-10.9` (with `\lambda_1^0` repaired to `(M.complSubset j).pos`):
if `v ≤ c` on `dom₀(v)` (`c > 0`) and `v ≤ 0` on `neg(i) ∩ dom₀(v)`, then for every `ε > 0`
there exists `j : I` with `dom(j) ⊆ dom₀(v)`, `ε < v` on `pos(j)`, and
`c⁻¹ * (∫ v dμ - 2 * ε * μ(i)) ≤ μ(j)`. -/
theorem exists_pos_subset_of_le_const (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v : SimpleFun I) (c : ℝ) (hc : 0 < c)
    (hvc : ∀ Φ : (simpleDom M.family v).Carrier, (simplePartialFun M.family v).toFun Φ ≤ c)
    (i : I)
    (hi : ∀ p : ((M.complSubset i).neg.inter (simpleDom M.family v)).Carrier,
      (simplePartialFun M.family v).toFun p.1.2 ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ j : I,
      SubsetLE (M.complSubset j).dom (simpleDom M.family v) ∧
      (∀ (a : (M.complSubset j).pos.Carrier) (Φ : (simpleDom M.family v).Carrier),
        (M.complSubset j).pos.toFun a ≈ (simpleDom M.family v).toFun Φ →
        ε < (simplePartialFun M.family v).toFun Φ) ∧
      c⁻¹ * (simpleRawIntegral M v - 2 * ε * M.mu i) ≤ M.mu j := by
  classical
  let d := disjrep M v
  have hd_disj := disjrep_isDisjointSimple M v
  have hd_equiv := disjrep_equiv M v
  have hdv_dom := ((simplePartialFun_equiv_iff M.family d v).mp hd_equiv).1
  let term : Fin d.len → I :=
    fun k ↦ if ε < d.coeff k then d.idx k else M.diffOp (d.idx k) (d.idx k)
  let j := M.finOrOp term
  have hterm_inPos : ∀ (k : Fin d.len) (x : X),
      (M.complSubset (term k)).InPos x → (M.complSubset (d.idx k)).InPos x := fun k x hkx ↦ by
    by_cases h : ε < d.coeff k
    · rwa [show term k = d.idx k from ite_eq_left h] at hkx
    · rw [show term k = M.diffOp (d.idx k) (d.idx k) from ite_eq_right h,
        inPos_diffOp_self] at hkx
      exact False.elim hkx
  have hterm_disj : ∀ k l : Fin d.len, k ≠ l → IsDisjointIndices M.family (term k) (term l) :=
    fun k l hkl ↦ (isDisjointIndices_iff_not_inPos_and M.family _ _).mpr fun x ⟨hkx, hlx⟩ ↦
      ((isDisjointSimple_iff_not_inPos_and M.family d).mp hd_disj k l hkl) x
        ⟨hterm_inPos k x hkx, hterm_inPos l x hlx⟩
  have hdom_j : SubsetLE (M.complSubset j).dom (simpleDom M.family v) := by
    have hterm_dom : SubsetEquiv (M.domInter term) (simpleDom M.family d) :=
      subsetEquiv_of_forall_iff fun x ↦ by
        rw [M.exists_domInter_equiv_iff, exists_simpleDom_equiv_iff]
        refine forall_congr' fun k ↦ ?_
        by_cases h : ε < d.coeff k
        · rw [show term k = d.idx k from ite_eq_left h, inDom_complSubset_iff]
        · rw [show term k = M.diffOp (d.idx k) (d.idx k) from ite_eq_right h,
            inDom_diffOp_self, inDom_complSubset_iff]
    exact subsetLE_trans (M.dom_finOrOp term).1 (subsetLE_trans hterm_dom.1 hdv_dom.1)
  have hpos_j : ∀ (a : (M.complSubset j).pos.Carrier) (Φ : (simpleDom M.family v).Carrier),
      (M.complSubset j).pos.toFun a ≈ (simpleDom M.family v).toFun Φ →
      ε < (simplePartialFun M.family v).toFun Φ := by
    intro a Φ haΦ
    obtain ⟨Ψ, hΨ, hval⟩ := exists_eq_of_le hd_equiv.2 Φ
    have hpos_x : (M.complSubset j).InPos ((simpleDom M.family d).toFun Ψ) :=
      ⟨a, Setoid.trans haΦ (Setoid.symm hΨ)⟩
    rw [M.inPos_finOrOp_iff] at hpos_x; obtain ⟨_, ⟨k, hk⟩⟩ := hpos_x
    have hk_gt : ε < d.coeff k := by
      by_contra hnot
      rw [show term k = M.diffOp (d.idx k) (d.idx k) from ite_eq_right hnot,
        inPos_diffOp_self] at hk
      exact hk
    rw [← hval, simplePartialFun_eq_coeff_of_disjoint hd_disj (hterm_inPos k _ hk)]
    exact hk_gt
  have hmu_j : M.mu j = ∑ k : Fin d.len, if ε < d.coeff k then M.mu (d.idx k) else 0 := by
    rw [mu_finOrOp_eq_sum M term hterm_disj]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : ε < d.coeff k
    · rw [ite_eq_left h, show term k = d.idx k from ite_eq_left h]
    · rw [ite_eq_right h, show term k = M.diffOp (d.idx k) (d.idx k) from ite_eq_right h,
        mu_diffOp_self]
  let s : Fin d.len → I := fun k ↦
    if 0 < d.coeff k ∧ ¬ ε < d.coeff k then M.andOp (d.idx k) i
    else M.diffOp (d.idx k) (d.idx k)
  have hs_inPos : ∀ (k : Fin d.len) (x : X),
      (M.complSubset (s k)).InPos x → (M.complSubset (d.idx k)).InPos x := fun k x hkx ↦ by
    by_cases h : 0 < d.coeff k ∧ ¬ ε < d.coeff k
    · rw [show s k = M.andOp (d.idx k) i from ite_eq_left h,
        ComplementedSubset.inPos_congr (M.complSubset_andOp _ _) x, inPos_cAnd] at hkx
      exact hkx.1
    · rw [show s k = M.diffOp (d.idx k) (d.idx k) from ite_eq_right h,
        inPos_diffOp_self] at hkx
      exact False.elim hkx
  have hs_disj : ∀ k l : Fin d.len, k ≠ l → IsDisjointIndices M.family (s k) (s l) :=
    fun k l hkl ↦ (isDisjointIndices_iff_not_inPos_and M.family _ _).mpr fun x ⟨hkx, hlx⟩ ↦
      ((isDisjointSimple_iff_not_inPos_and M.family d).mp hd_disj k l hkl) x
        ⟨hs_inPos k x hkx, hs_inPos l x hlx⟩
  have hmu_s_le : ∑ k : Fin d.len, M.mu (s k) ≤ M.mu i := by
    rw [← mu_finOrOp_eq_sum M s hs_disj]
    refine M.pre10_2_iv d.idx fun p ↦ ?_
    by_cases hpos : (M.complSubset (M.finOrOp s)).InPos
        ((M.complSubset (M.finOrOp s)).dom.toFun p.1.1.1.1)
    · rw [M.inPos_finOrOp_iff] at hpos; obtain ⟨_, ⟨k, hk⟩⟩ := hpos
      have hki : (M.complSubset i).InPos ((M.complSubset i).dom.toFun p.1.1.1.2) := by
        by_cases h : 0 < d.coeff k ∧ ¬ ε < d.coeff k
        · rw [show s k = M.andOp (d.idx k) i from ite_eq_left h,
            ComplementedSubset.inPos_congr (M.complSubset_andOp _ _) _, inPos_cAnd] at hk
          exact ⟨hk.2.choose, Setoid.trans hk.2.choose_spec p.1.1.2⟩
        · rw [show s k = M.diffOp (d.idx k) (d.idx k) from ite_eq_right h,
            inPos_diffOp_self] at hk
          exact False.elim hk
      rw [charReal_eq_one_of_inPos hki]; exact charReal_le_one _ _
    · rw [charReal_eq_zero_of_not_inPos hpos]; exact charReal_nonneg _ _
  have hterm_le : ∀ k : Fin d.len,
      d.coeff k * M.mu (d.idx k) ≤
        (if ε < d.coeff k then c * M.mu (d.idx k) else 0) + ε * M.mu (s k) := by
    intro k
    by_cases hgt : ε < d.coeff k
    · rw [ite_eq_left hgt]
      have hle_c : d.coeff k * M.mu (d.idx k) ≤ c * M.mu (d.idx k) := by
        by_cases hex : ∃ Φ : (simpleDom M.family d).Carrier,
            (M.complSubset (d.idx k)).InPos ((simpleDom M.family d).toFun Φ)
        · obtain ⟨Φ, hΦ⟩ := hex; obtain ⟨Ψ, _, hval⟩ := exists_eq_of_le hd_equiv.1 Φ
          have hcoeff : d.coeff k ≤ c := by
            rw [← simplePartialFun_eq_coeff_of_disjoint hd_disj hΦ, ← hval]; exact hvc Ψ
          exact mul_le_mul_of_nonneg_right hcoeff (M.mu_nonneg (d.idx k))
        · push Not at hex; rw [mu_eq_zero_of_not_inPos_on_domInter M d.idx hex, mul_zero, mul_zero]
      linarith [mul_nonneg hε.le (M.mu_nonneg (s k))]
    · rw [ite_eq_right hgt]
      by_cases hpos_c : 0 < d.coeff k
      · have hs_eq : s k = M.andOp (d.idx k) i := ite_eq_left ⟨hpos_c, hgt⟩
        have hdiff0 : M.mu (M.diffOp (d.idx k) i) = 0 := by
          apply mu_eq_zero_of_not_inPos_on_domInter M d.idx; intro Φ hΦ
          rw [ComplementedSubset.inPos_congr (M.complSubset_diffOp (d.idx k) i) _,
            inPos_cDiff] at hΦ
          obtain ⟨Ψ, hΨ, hval⟩ := exists_eq_of_le hd_equiv.1 Φ; obtain ⟨b, hb⟩ := hΦ.2
          have hle0 := hi ⟨(b, Ψ), Setoid.trans hb (Setoid.symm hΨ)⟩
          have hdk : d.coeff k = (simplePartialFun M.family d).toFun Φ :=
            (simplePartialFun_eq_coeff_of_disjoint hd_disj hΦ.1).symm
          linarith
        have hmu_k : M.mu (d.idx k) = M.mu (s k) := by
          rw [hs_eq, M.pms2Star (d.idx k) i, hdiff0, add_zero]
        rw [hmu_k, zero_add]
        exact mul_le_mul_of_nonneg_right (not_lt.mp hgt) (M.mu_nonneg (s k))
      · have hprod := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos_c) (M.mu_nonneg (d.idx k))
        linarith [mul_nonneg hε.le (M.mu_nonneg (s k))]
  have hsum_le : simpleRawIntegral M v ≤ c * M.mu j + ε * M.mu i := by
    rw [← disjrep_integral M v, simpleRawIntegral_def]
    have hsum_c : (∑ k : Fin d.len, if ε < d.coeff k then c * M.mu (d.idx k) else 0) =
        c * M.mu j := by
      rw [hmu_j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h : ε < d.coeff k <;> simp [h]
    calc ∑ k : Fin d.len, d.coeff k * M.mu (d.idx k)
        ≤ ∑ k : Fin d.len, ((if ε < d.coeff k then c * M.mu (d.idx k) else 0) + ε * M.mu (s k)) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = (∑ k : Fin d.len, if ε < d.coeff k then c * M.mu (d.idx k) else 0) +
            ε * ∑ k : Fin d.len, M.mu (s k) := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = c * M.mu j + ε * ∑ k : Fin d.len, M.mu (s k) := by rw [hsum_c]
      _ ≤ c * M.mu j + ε * M.mu i := by linarith [mul_le_mul_of_nonneg_left hmu_s_le hε.le]
  have hsum_le2 : simpleRawIntegral M v - 2 * ε * M.mu i ≤ c * M.mu j := by
    linarith [mul_nonneg hε.le (M.mu_nonneg i)]
  refine ⟨j, hdom_j, hpos_j, ?_⟩
  calc c⁻¹ * (simpleRawIntegral M v - 2 * ε * M.mu i)
    _ ≤ c⁻¹ * (c * M.mu j) := mul_le_mul_of_nonneg_left hsum_le2 (inv_nonneg.mpr hc.le)
    _ = M.mu j := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

end Pre10_9

/-! ### 7. `PreMeasureSpace` Convenience Wrappers -/

namespace PreMeasureSpace

section SimpleWrappers
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]
  (M : PreMeasureSpace.{uᵢ, u, v} X I)
/-- Convenience wrapper for `simpleApproxIdx_congr`. -/
theorem simpleApproxIdx_congr (N : ℕ+) {v w : SimpleFun I}
    (heq : PartialFun.Equiv (simplePartialFun M.family v) (simplePartialFun M.family w)) :
    BishopMeasure.simpleApproxIdx M.toStar N v ≈ BishopMeasure.simpleApproxIdx M.toStar N w :=
  BishopMeasure.simpleApproxIdx_congr M.toStar N heq

/-- Convenience wrapper for `simpleApproxIdx_dom_le`. -/
theorem simpleApproxIdx_dom_le (N : ℕ+) (v : SimpleFun I)
    (hv : (simplePartialFun M.family v).IsNonneg) :
    SubsetLE (M.family.complSubset (BishopMeasure.simpleApproxIdx M.toStar N v)).dom
      (simpleDom M.family v) :=
  BishopMeasure.simpleApproxIdx_dom_le M.toStar N v hv

/-- Convenience wrapper for `simpleApproxIdx_neg_lt`. -/
theorem simpleApproxIdx_neg_lt (N : ℕ+) (v : SimpleFun I)
    (hv : (simplePartialFun M.family v).IsNonneg)
    (b : (M.family.complSubset (BishopMeasure.simpleApproxIdx M.toStar N v)).neg.Carrier)
    (Φ : (simpleDom M.family v).Carrier)
    (hbΦ : (M.family.complSubset (BishopMeasure.simpleApproxIdx M.toStar N v)).neg.toFun b ≈
      (simpleDom M.family v).toFun Φ) :
    (simplePartialFun M.family v).toFun Φ < (N : ℝ)⁻¹ :=
  BishopMeasure.simpleApproxIdx_neg_lt M.toStar N v hv b Φ hbΦ

/-- Convenience wrapper for `simpleApproxIdx_mu_le`. -/
theorem simpleApproxIdx_mu_le (N : ℕ+) (v : SimpleFun I)
    (hv : (simplePartialFun M.family v).IsNonneg) :
    M.mu (BishopMeasure.simpleApproxIdx M.toStar N v) ≤
      2 * (N : ℝ) * simpleRawIntegral M.toStar v :=
  BishopMeasure.simpleApproxIdx_mu_le M.toStar N v hv

/-- Convenience wrapper for `exists_pos_subset_of_le_const`. -/
theorem exists_pos_subset_of_le_const (v : SimpleFun I) (c : ℝ) (hc : 0 < c)
    (hvc : ∀ Φ : (simpleDom M.family v).Carrier, (simplePartialFun M.family v).toFun Φ ≤ c)
    (i : I)
    (hi : ∀ p : ((M.family.complSubset i).neg.inter (simpleDom M.family v)).Carrier,
      (simplePartialFun M.family v).toFun p.1.2 ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ j : I,
      SubsetLE (M.family.complSubset j).dom (simpleDom M.family v) ∧
      (∀ (a : (M.family.complSubset j).pos.Carrier) (Φ : (simpleDom M.family v).Carrier),
        (M.family.complSubset j).pos.toFun a ≈ (simpleDom M.family v).toFun Φ →
        ε < (simplePartialFun M.family v).toFun Φ) ∧
      c⁻¹ * (simpleRawIntegral M.toStar v - 2 * ε * M.mu i) ≤ M.mu j :=
  BishopMeasure.exists_pos_subset_of_le_const M.toStar v c hc hvc i hi ε hε

end SimpleWrappers

end PreMeasureSpace

/-! ### 8. Source Discrepancies: Disproof of Negative-Part `lem: pre-10.9(b)` -/

section NegSubsetCounterexample

/-- Local equality setoid on `Fin 2` for the negative-part `lem: pre-10.9(b)` counterexample. -/
local instance instSetoidFin2Neg : Setoid (Fin 2) := eqSetoid (Fin 2)

/-- Local inequality on `Fin 2` for the negative-part `lem: pre-10.9(b)` counterexample. -/
local instance instInequalityFin2Neg : Inequality (Fin 2) := neInequality (Fin 2)

/-- Local equality setoid on `PUnit` for verifying `(PMS_2)` in the counterexample. -/
local instance instSetoidPUnitNeg : Setoid PUnit := eqSetoid PUnit

private def negCEPred (b : Bool) (x : Fin 2) : Bool := b && decide (x = 0)

private lemma negCEPred_zero (b : Bool) : negCEPred b 0 = b := by simp [negCEPred]

private lemma negCEPred_one (b : Bool) : negCEPred b 1 = false := by simp [negCEPred]

private def negCEPosSubset (b : Bool) : BishopSubset.{0, 0} (Fin 2) :=
  BishopSubset.ofPred fun x ↦ negCEPred b x = true

private def negCENegSubset (b : Bool) : BishopSubset.{0, 0} (Fin 2) :=
  BishopSubset.ofPred fun x ↦ negCEPred b x = false

private lemma in_negCEPosSubset (b : Bool) (x : Fin 2) :
    (∃ a : (negCEPosSubset b).Carrier, (negCEPosSubset b).toFun a ≈ x) ↔
      negCEPred b x = true := by
  constructor
  · rintro ⟨a, ha⟩
    have ha' : (a : { y : Fin 2 // negCEPred b y = true }).1 = x := ha
    exact ha' ▸ (a : { y : Fin 2 // negCEPred b y = true }).2
  · intro h
    let a : (negCEPosSubset b).Carrier := show { y : Fin 2 // negCEPred b y = true } from ⟨x, h⟩
    exact ⟨a, rfl⟩

private lemma in_negCENegSubset (b : Bool) (x : Fin 2) :
    (∃ a : (negCENegSubset b).Carrier, (negCENegSubset b).toFun a ≈ x) ↔
      negCEPred b x = false := by
  constructor
  · rintro ⟨a, ha⟩
    have ha' : (a : { y : Fin 2 // negCEPred b y = false }).1 = x := ha
    exact ha' ▸ (a : { y : Fin 2 // negCEPred b y = false }).2
  · intro h
    let a : (negCENegSubset b).Carrier := show { y : Fin 2 // negCEPred b y = false } from ⟨x, h⟩
    exact ⟨a, rfl⟩

private def negCEComplFamily : ComplementedFamily.{0, 0, 0} Bool (Fin 2) where
  posFamily := {
    subset := negCEPosSubset
    trans := fun h ↦ (equiv_bool_iff _ _).mp h ▸ SubsetEmbedding.id _
    trans_refl := fun _ a ↦ Setoid.refl a
  }
  negFamily := {
    subset := negCENegSubset
    trans := fun h ↦ (equiv_bool_iff _ _).mp h ▸ SubsetEmbedding.id _
    trans_refl := fun _ b ↦ Setoid.refl b
  }
  apart' b a c := by
    rcases a with ⟨x, hx⟩
    rcases c with ⟨y, hy⟩
    rw [neInequality_neq_iff]
    intro h
    have hxy : x = y := h
    subst hxy
    have hx' : negCEPred b x = true := hx
    have hy' : negCEPred b x = false := hy
    exact Bool.noConfusion (hx'.symm.trans hy')

@[simp] private lemma negCEComplFamily_pos (b : Bool) :
    negCEComplFamily.posFamily.subset b = negCEPosSubset b := rfl

@[simp] private lemma negCEComplFamily_neg (b : Bool) :
    negCEComplFamily.negFamily.subset b = negCENegSubset b := rfl

private lemma negCEComplFamily_isSet : negCEComplFamily.IsComplementedSet := by
  refine ⟨fun {a b} h ↦ ?_⟩
  rw [ComplementedSubset.equiv_iff_subsetEquiv] at h
  cases a <;> cases b
  · exact Setoid.refl false
  · obtain ⟨x, _⟩ := subsetLE_iff_forall_exists.mp h.1.2
      (⟨(0 : Fin 2), rfl⟩ : { y : Fin 2 // negCEPred true y = true })
    exact False.elim (Bool.noConfusion x.2)
  · obtain ⟨x, _⟩ := subsetLE_iff_forall_exists.mp h.1.1
      (⟨(0 : Fin 2), rfl⟩ : { y : Fin 2 // negCEPred true y = true })
    exact False.elim (Bool.noConfusion x.2)
  · exact Setoid.refl true

private lemma negCE_inPos_iff (b : Bool) (x : Fin 2) :
    (negCEComplFamily.complSubset b).InPos x ↔ negCEPred b x = true := by
  rw [ComplementedSubset.inPos_iff, ComplementedFamily.complSubset_pos, negCEComplFamily_pos,
    in_negCEPosSubset]

private lemma negCE_inNeg_iff (b : Bool) (x : Fin 2) :
    (negCEComplFamily.complSubset b).InNeg x ↔ negCEPred b x = false := by
  rw [ComplementedSubset.inNeg_iff, ComplementedFamily.complSubset_neg, negCEComplFamily_neg,
    in_negCENegSubset]

private lemma negCE_equiv_of_pointwise (A : ComplementedSubset.{0, 0} (Fin 2)) (k : Bool)
    (hpos : ∀ x : Fin 2, A.InPos x ↔ negCEPred k x = true)
    (hneg : ∀ x : Fin 2, A.InNeg x ↔ negCEPred k x = false) :
    A.Equiv (negCEComplFamily.complSubset k) :=
  ComplementedSubset.equiv_of_pointwise
    (fun x ↦ (hpos x).trans (negCE_inPos_iff k x).symm)
    (fun x ↦ (hneg x).trans (negCE_inNeg_iff k x).symm)

private lemma negCE_pms1_or (a b : Bool) :
    (cOr (negCEComplFamily.complSubset a) (negCEComplFamily.complSubset b)).Equiv
      (negCEComplFamily.complSubset (a || b)) := by
  refine negCE_equiv_of_pointwise _ (a || b) (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cOr, negCE_inPos_iff, negCE_inNeg_iff]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      cases a <;> cases b <;> simp [negCEPred]
  · simp only [inNeg_cOr, negCE_inNeg_iff]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      cases a <;> cases b <;> simp [negCEPred]

private lemma negCE_pms1_and (a b : Bool) :
    (cAnd (negCEComplFamily.complSubset a) (negCEComplFamily.complSubset b)).Equiv
      (negCEComplFamily.complSubset (a && b)) := by
  refine negCE_equiv_of_pointwise _ (a && b) (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cAnd, negCE_inPos_iff]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      cases a <;> cases b <;> simp [negCEPred]
  · simp only [inNeg_cAnd, negCE_inPos_iff, negCE_inNeg_iff]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      cases a <;> cases b <;> simp [negCEPred]

private lemma negCE_pms1_diff (a b : Bool) :
    (cDiff (negCEComplFamily.complSubset a) (negCEComplFamily.complSubset b)).Equiv
      (negCEComplFamily.complSubset (a && !b)) := by
  refine negCE_equiv_of_pointwise _ (a && !b) (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cDiff, negCE_inPos_iff, negCE_inNeg_iff]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      cases a <;> cases b <;> simp [negCEPred]
  · simp only [inNeg_cDiff, negCE_inPos_iff, negCE_inNeg_iff]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      cases a <;> cases b <;> simp [negCEPred]

private lemma negCE_pms2 (i : Bool)
    (A : @ComplementedFamily.{0, 0, 0} PUnit (Fin 2) (eqSetoid PUnit) _ _) (k : Bool)
    (hk : (cAnd (negCEComplFamily.complSubset i)
      (@ComplementedFamily.complSubset PUnit (Fin 2) (eqSetoid PUnit) _ _ A PUnit.unit)).Equiv
        (negCEComplFamily.complSubset k)) :
    (cDiff (negCEComplFamily.complSubset i)
      (@ComplementedFamily.complSubset PUnit (Fin 2) (eqSetoid PUnit) _ _ A PUnit.unit)).Equiv
        (negCEComplFamily.complSubset (i && !k)) ∧
    (if i then (1 : ℝ) else 0) =
      (if k then (1 : ℝ) else 0) + (if i && !k then (1 : ℝ) else 0) := by
  classical
  set B : ComplementedSubset.{0, 0} (Fin 2) :=
    @ComplementedFamily.complSubset PUnit (Fin 2) (eqSetoid PUnit) _ _ A PUnit.unit
  have hpos_x : ∀ x : Fin 2,
      (negCEPred i x = true ∧ B.InPos x) ↔ negCEPred k x = true := fun x ↦ by
    have h := ComplementedSubset.inPos_congr hk x
    rwa [inPos_cAnd, negCE_inPos_iff, negCE_inPos_iff] at h
  have hneg_x : ∀ x : Fin 2,
      ((negCEPred i x = true ∧ B.InNeg x) ∨ (negCEPred i x = false ∧ B.InPos x)) ∨
        (negCEPred i x = false ∧ B.InNeg x) ↔ negCEPred k x = false := fun x ↦ by
    have h := ComplementedSubset.inNeg_congr hk x
    rwa [inNeg_cAnd, negCE_inPos_iff, negCE_inNeg_iff, negCE_inNeg_iff] at h
  have hB_dom : ∀ x : Fin 2, B.InPos x ∨ B.InNeg x := fun x ↦ by
    cases hkx : negCEPred k x
    · rcases (hneg_x x).mpr hkx with (⟨_, hn⟩ | ⟨_, hp⟩) | ⟨_, hn⟩
      · exact Or.inr hn
      · exact Or.inl hp
      · exact Or.inr hn
    · exact Or.inl ((hpos_x x).mpr hkx).2
  let b0 : Bool := decide (B.InPos 0)
  have hb0_pos : B.InPos 0 ↔ b0 = true := by simp [b0]
  have hb0_neg : B.InNeg 0 ↔ b0 = false :=
    ⟨fun hn ↦ Bool.eq_false_iff.mpr fun hp ↦ B.not_inPos_and_inNeg 0 ⟨hb0_pos.mpr hp, hn⟩,
     fun hf ↦ (hB_dom 0).resolve_left fun hp ↦ Bool.noConfusion (hf.symm.trans (hb0_pos.mp hp))⟩
  have hpos0 := hpos_x 0
  simp only [negCEPred_zero, hb0_pos] at hpos0
  have hk_eq : k = (i && b0) :=
    Bool.eq_iff_iff.mpr (hpos0.symm.trans Bool.and_eq_true_iff.symm)
  refine ⟨negCE_equiv_of_pointwise _ (i && !k) (fun x ↦ ?_) (fun x ↦ ?_), ?_⟩
  · rw [inPos_cDiff, negCE_inPos_iff]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
    · rw [negCEPred_zero, negCEPred_zero, hb0_neg, hk_eq]
      cases i <;> cases b0 <;> simp
    · rw [negCEPred_one, negCEPred_one]; simp
  · rw [inNeg_cDiff, negCE_inPos_iff, negCE_inNeg_iff]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
    · rw [negCEPred_zero, negCEPred_zero, hb0_pos, hb0_neg, hk_eq]
      cases i <;> cases b0 <;> simp
    · rw [negCEPred_one, negCEPred_one]
      have h1 := hB_dom 1
      cases i <;> cases k <;> simp <;> tauto
  · rw [hk_eq]; cases i <;> cases b0 <;> norm_num

private lemma iterBinOp_boolAnd_eq_true (α : ℕ → Bool) (m : ℕ) :
    iterBinOp (· && ·) α m = true ↔ ∀ k ≤ m, α k = true := by
  induction m with
  | zero => simp only [iterBinOp_zero, Nat.le_zero, forall_eq]
  | succ m ih =>
    rw [iterBinOp_succ, Bool.and_eq_true, ih]
    exact ⟨fun ⟨hm, hm1⟩ k hk ↦ (Nat.le_succ_iff.mp hk).elim (hm k) (· ▸ hm1),
      fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (m + 1) (Nat.le_refl _)⟩⟩

private noncomputable def negCEPreMeasure : PreMeasureSpace.{0, 0, 0} (Fin 2) Bool where
  family := negCEComplFamily
  isSet := negCEComplFamily_isSet
  orOp := (· || ·)
  andOp := (· && ·)
  diffOp a b := a && !b
  mu b := if b then 1 else 0
  mu_congr h := by rw [(equiv_bool_iff _ _).mp h]
  mu_nonneg b := by cases b <;> norm_num
  pms1_or := negCE_pms1_or
  pms1_and := negCE_pms1_and
  pms1_diff := negCE_pms1_diff
  pms1_add a b := by cases a <;> cases b <;> norm_num
  pms2 := negCE_pms2
  pms3 := ⟨true, by norm_num⟩
  pms4 α l hl hlpos := by
    have hall : ∀ n : ℕ, α n = true := by
      intro n; by_contra hfalse
      have hn : α n = false := Bool.eq_false_iff.mpr hfalse
      have hzero : ∀ m ≥ n, (if iterBinOp (· && ·) α m then (1 : ℝ) else 0) = 0 := by
        intro m hm
        have hiter : iterBinOp (· && ·) α m = false := Bool.eq_false_iff.mpr fun htrue ↦
          Bool.noConfusion (hn.symm.trans ((iterBinOp_boolAnd_eq_true α m).mp htrue n hm))
        simp [hiter]
      have hz := (tendsto_const_nhds (x := (0 : ℝ))).congr'
        (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ (hzero m hm).symm⟩)
      have hl0 : l = 0 := tendsto_nhds_unique hl hz
      linarith
    refine ⟨0, fun n ↦ ?_⟩
    change (negCEComplFamily.complSubset (α n)).InPos 0
    rw [negCE_inPos_iff, negCEPred_zero, hall n]

/-- Disproof of the literal negative-part variant of `lem: pre-10.9(b)`: replacing
`(M.complSubset j).pos` (`\lambda_0^1(j)`) by `(M.complSubset j).neg` (`\lambda_0^0(j)`) fails
on the valid 2-element `PreMeasureSpace` `Fin 2` indexed by `Bool` (`false ↦ (∅, {0,1})`,
`true ↦ ({0}, {1})`) with Dirac measure at `0`, `v = SimpleFun.single 1 true`, `c = 1`,
`i = true`, and `ε = 1 / 4`: all hypotheses of `lem: pre-10.9` hold, yet for every `j : Bool`
there exists `a ∈ neg(j)` equivalent to `Φ ∈ dom₀(v)` with `¬ (ε < v(Φ))`, so no `j : Bool`
satisfies `(a), (b_neg), (c)`. -/
theorem exists_neg_subset_of_le_const_false :
    ∃ (M : PreMeasureSpace.{0, 0, 0} (Fin 2) Bool)
      (v : SimpleFun Bool) (c : ℝ) (i : Bool) (ε : ℝ),
      0 < c ∧
      (∀ Φ : (simpleDom M.family v).Carrier, (simplePartialFun M.family v).toFun Φ ≤ c) ∧
      (∀ p : ((M.family.complSubset i).neg.inter (simpleDom M.family v)).Carrier,
        (simplePartialFun M.family v).toFun p.1.2 ≤ 0) ∧
      0 < ε ∧
      (∀ j : Bool, ∃ (a : (M.family.complSubset j).neg.Carrier)
          (Φ : (simpleDom M.family v).Carrier),
        (M.family.complSubset j).neg.toFun a ≈ (simpleDom M.family v).toFun Φ ∧
        ¬ (ε < (simplePartialFun M.family v).toFun Φ)) ∧
      ¬ ∃ j : Bool,
        SubsetLE (M.family.complSubset j).dom (simpleDom M.family v) ∧
        (∀ (a : (M.family.complSubset j).neg.Carrier) (Φ : (simpleDom M.family v).Carrier),
          (M.family.complSubset j).neg.toFun a ≈ (simpleDom M.family v).toFun Φ →
          ε < (simplePartialFun M.family v).toFun Φ) ∧
        c⁻¹ * (simpleRawIntegral M.toStar v - 2 * ε * M.mu i) ≤ M.mu j := by
  let v : SimpleFun Bool := SimpleFun.single 1 true
  let b1 : (negCEPreMeasure.family.complSubset true).neg.Carrier :=
    (⟨(1 : Fin 2), negCEPred_one true⟩ : { y : Fin 2 // negCEPred true y = false })
  let z : (negCEPreMeasure.family.complSubset true).dom.Carrier := Sum.inr b1
  let Φ1 : (simpleDom negCEPreMeasure.family v).Carrier := ⟨fun _ ↦ z, fun _ _ ↦ Setoid.refl _⟩
  refine ⟨negCEPreMeasure, v, 1, true, 1 / 4, by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩
  · intro Φ
    rw [simplePartialFun_single_toFun]
    linarith [charReal_le_one (negCEPreMeasure.family.complSubset true) (Φ.1 0)]
  · intro p
    let Φ := p.1.2
    have hneg : (negCEPreMeasure.family.complSubset true).InNeg
        ((negCEPreMeasure.family.complSubset true).dom.toFun (Φ.1 0)) :=
      ⟨p.1.1, Setoid.trans p.2 (Setoid.symm (simpleDom_toFun_equiv negCEPreMeasure.family v Φ 0))⟩
    have hzero : (charReal (negCEPreMeasure.family.complSubset true)).toFun (Φ.1 0) = 0 :=
      (charReal_eq_zero_iff (negCEPreMeasure.family.complSubset true) (Φ.1 0)).mpr hneg
    rw [simplePartialFun_single_toFun, hzero, mul_zero]
  · intro j
    let a : (negCEPreMeasure.family.complSubset j).neg.Carrier :=
      (⟨(1 : Fin 2), by cases j <;> rfl⟩ : { y : Fin 2 // negCEPred j y = false })
    refine ⟨a, Φ1, rfl, ?_⟩
    rw [simplePartialFun_single_toFun]
    change ¬ ((1 / 4 : ℝ) <
      1 * (charReal (negCEPreMeasure.family.complSubset true)).toFun (Sum.inr b1))
    rw [charReal_toFun_inr, mul_zero]
    norm_num
  · rintro ⟨j, _, hj, _⟩
    let a : (negCEPreMeasure.family.complSubset j).neg.Carrier :=
      (⟨(1 : Fin 2), by cases j <;> rfl⟩ : { y : Fin 2 // negCEPred j y = false })
    have hlt := hj a Φ1 rfl
    rw [simplePartialFun_single_toFun] at hlt
    change (1 / 4 : ℝ) <
      1 * (charReal (negCEPreMeasure.family.complSubset true)).toFun (Sum.inr b1) at hlt
    rw [charReal_toFun_inr, mul_zero] at hlt
    norm_num at hlt

end NegSubsetCounterexample

end Papers.arxiv_2207_08684.BishopMeasure
