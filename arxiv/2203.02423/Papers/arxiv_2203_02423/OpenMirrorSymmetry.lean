module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Gross, Tyler L. Kelly, Ran J. Tessler,
   "Mirror Symmetry for open r-spin invariants", arXiv:2203.02423,
   https://arxiv.org/abs/2203.02423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02423.OpenRSpinPotential

import Papers.arxiv_2203_02423.PartitionPolynomialVanishing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open $r$-Spin Mirror Symmetry in Dimension One

This module completes the proof of `Theorem 1.1` and `Theorem 4.5` from Section 1 and Section 4
(`Eq. (4.8)`–`(4.16)`) of Gross, Kelly, and Tessler,
*Mirror Symmetry for open $r$-spin invariants* (`arXiv:2203.02423`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_02423

open scoped BigOperators Nat

/-! #### Combinatorial expansion for `|I| = l ≥ 2` (Eqs. (4.8)–(4.11)) -/

private noncomputable def validMultisetsBound (r L : ℕ) : Finset (Multiset ℕ) :=
  (Finset.Icc 1 (max r L)).biUnion fun l ↦
    (Finset.univ : Finset (Fin l → Fin (r - 1))).image
      (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ)))

private noncomputable def openRSpinWeightQ (r : ℕ) (J : Multiset ℕ) : ℚ :=
  (-1 : ℚ) ^ ((J.card : ℤ) - 1) * openRSpinInvariant r (twistRem r J) J /
    (((twistRem r J).factorial : ℚ) * (autCard J : ℚ))

private noncomputable def multisetToFinsupp (r : ℕ) (J : Multiset ℕ) : Fin (r - 1) →₀ ℕ :=
  (J.map (fun a ↦ if h : a < r - 1 then Finsupp.single ⟨a, h⟩ 1 else 0)).sum

private lemma multisetToFinsupp_zero (r : ℕ) : multisetToFinsupp r 0 = 0 := by
  simp [multisetToFinsupp]

private lemma multisetToFinsupp_add (r : ℕ) (J₁ J₂ : Multiset ℕ) :
    multisetToFinsupp r (J₁ + J₂) = multisetToFinsupp r J₁ + multisetToFinsupp r J₂ := by
  simp [multisetToFinsupp]

private lemma multisetToFinsupp_finset_sum {r n : ℕ} (g : Fin n → Multiset ℕ) :
    multisetToFinsupp r (∑ j : Fin n, g j) = ∑ j : Fin n, multisetToFinsupp r (g j) := by
  induction n with
  | zero => simp [multisetToFinsupp_zero]
  | succ n ih => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, multisetToFinsupp_add, ih]

private lemma multisetToPowerSeries_eq_monomial (r : ℕ) (J : Multiset ℕ)
    (hJ : ∀ x ∈ J, x < r - 1) :
    (J.map (fun a ↦ if h : a < r - 1 then (MvPowerSeries.X ⟨a, h⟩ : MvPowerSeries (Fin (r - 1)) ℂ)
      else 0)).prod =
    MvPowerSeries.monomial (multisetToFinsupp r J) 1 := by
  induction J using Multiset.induction_on with
  | empty => simp [multisetToFinsupp]
  | cons a s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hJ
    rw [Multiset.map_cons, Multiset.prod_cons, ih hJ.2]
    unfold multisetToFinsupp
    rw [Multiset.map_cons, Multiset.sum_cons]
    simp only [hJ.1, ↓reduceDIte]
    change MvPowerSeries.monomial (Finsupp.single (⟨a, hJ.1⟩ : Fin (r - 1)) 1) (1 : ℂ) *
        MvPowerSeries.monomial _ 1 = _
    rw [MvPowerSeries.monomial_mul_monomial, mul_one]

private lemma multisetToFinsupp_injOn (r : ℕ) :
    Set.InjOn (multisetToFinsupp r) {J : Multiset ℕ | ∀ x ∈ J, x < r - 1} := by
  intro J₁ hJ₁ J₂ hJ₂ heq
  ext x
  by_cases hx : x < r - 1
  · have hcount : ∀ J : Multiset ℕ, (∀ y ∈ J, y < r - 1) →
        multisetToFinsupp r J ⟨x, hx⟩ = J.count x := by
      intro J hJ
      induction J using Multiset.induction_on with
      | empty => simp [multisetToFinsupp]
      | cons y s ih =>
        simp only [Multiset.mem_cons, forall_eq_or_imp] at hJ
        have hstep :
            multisetToFinsupp r (y ::ₘ s) ⟨x, hx⟩ =
              (if h : y < r - 1 then Finsupp.single (⟨y, h⟩ : Fin (r - 1)) 1 else 0) ⟨x, hx⟩ +
                multisetToFinsupp r s ⟨x, hx⟩ := by
          unfold multisetToFinsupp; rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply]
        rw [hstep]
        simp only [hJ.1, ↓reduceDIte, Multiset.count_cons, ih hJ.2]
        by_cases hyx : x = y
        · subst hyx; simp; ring
        · have hne : (⟨y, hJ.1⟩ : Fin (r - 1)) ≠ ⟨x, hx⟩ := fun h ↦ hyx (congrArg Fin.val h).symm
          simp [hyx]
    rw [← hcount J₁ hJ₁, ← hcount J₂ hJ₂, heq]
  · rw [Multiset.count_eq_zero.mpr (fun hm ↦ hx (hJ₁ x hm)),
      Multiset.count_eq_zero.mpr (fun hm ↦ hx (hJ₂ x hm))]

private lemma validMultisetsBound_mem_props {r L : ℕ} {J : Multiset ℕ}
    (hJ : J ∈ validMultisetsBound r L) :
    (∀ x ∈ J, x < r - 1) ∧ J ≠ 0 ∧ 1 ≤ J.card := by
  rw [validMultisetsBound, Finset.mem_biUnion] at hJ
  obtain ⟨l', hl', hm'⟩ := hJ
  have hl'1 : 1 ≤ l' := (Finset.mem_Icc.mp hl').1
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hm'
  refine ⟨fun x hx ↦ ?_, fun h0 ↦ ?_, by simp; omega⟩
  · rw [multisetOfFn_def, Multiset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx; exact (b i).2
  · have hc := congrArg Multiset.card h0; simp at hc; omega

private lemma openRSpinPerturb_eq_sum_validMultisetsBound {r L : ℕ} (hr : 2 ≤ r) :
    openRSpinPerturb r =
      ∑ J ∈ validMultisetsBound r L,
        Polynomial.C
          (MvPowerSeries.C (openRSpinWeightQ r J : ℂ) *
            MvPowerSeries.monomial (multisetToFinsupp r J) 1) *
          Polynomial.X ^ (twistRem r J) := by
  have hdisj :
      ∀ l₁ ∈ Finset.Icc 1 (max r L), ∀ l₂ ∈ Finset.Icc 1 (max r L), l₁ ≠ l₂ →
        Disjoint
          ((Finset.univ : Finset (Fin l₁ → Fin (r - 1))).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))))
          ((Finset.univ : Finset (Fin l₂ → Fin (r - 1))).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ)))) := by
    intro l₁ _ l₂ _ hne
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp hA₂
    have hc := congrArg Multiset.card h2; simp at hc; exact hne hc.symm
  have hfilter_eq : (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l) = Finset.Icc 1 r := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [openRSpinPerturb_eq_sum_term, hfilter_eq, Finset.sum_comm]
  have hcollapse :
      ∀ l ∈ Finset.Icc 1 (max r L),
        (∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))),
          ∑ k ∈ Finset.range r, openRSpinTerm r k l A) =
        ∑ J ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))),
          Polynomial.C
            (MvPowerSeries.C (openRSpinWeightQ r J : ℂ) *
              MvPowerSeries.monomial (multisetToFinsupp r J) 1) *
            Polynomial.X ^ (twistRem r J) := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hJ
    let A := multisetOfFn (fun i : Fin l ↦ (a i : ℕ))
    have hA_card : A.card = l := by simp [A]
    have hA_ne : A ≠ 0 := fun h0 ↦ by
      have hc := congrArg Multiset.card h0; rw [hA_card, Multiset.card_zero] at hc; omega
    have hA_lt : ∀ x ∈ A, x < r - 1 := fun x hx ↦ by
      dsimp [A] at hx; rw [multisetOfFn_def] at hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact (a i).2
    have hA_le : ∀ x ∈ A, x ≤ r - 2 := fun x hx ↦ by have := hA_lt x hx; omega
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_range.mpr (twistRem_lt (by omega : 0 < r) A))]
    have hrest :
        (∑ k ∈ (Finset.range r).erase (twistRem r A), openRSpinTerm r k l A) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hinv0 : openRSpinInvariant r k A = 0 := by
        by_contra hinv
        exact (Finset.mem_erase.mp hk).1 ((openRSpinInvariant_ne_zero_iff hr hA_ne hA_le).mp hinv).1
      simp [openRSpinTerm_def, hinv0]
    rw [hrest, add_zero, openRSpinTerm_def, multisetToPowerSeries_eq_monomial r A hA_lt]
    dsimp only [A]
    simp [openRSpinWeightQ]
  have hext_l :
      (∑ l ∈ Finset.Icc 1 r,
        ∑ k ∈ Finset.range r,
          ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
              (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm r k l A) =
      ∑ l ∈ Finset.Icc 1 (max r L),
        ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))),
          ∑ k ∈ Finset.range r, openRSpinTerm r k l A := by
    rw [Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left r L))]
    · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    · intro l hl hnot
      have hgt : r < l := by simp only [Finset.mem_Icc] at hl hnot; omega
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun A hA ↦ ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      have hinv0 : openRSpinInvariant r k (multisetOfFn (fun i : Fin l ↦ (a i : ℕ))) = 0 := by
        by_contra hinv
        have hb := (openRSpinInvariant_ne_zero_bounds hr hinv).2; simp at hb; omega
      simp [openRSpinTerm_def, hinv0]
  rw [hext_l, Finset.sum_congr rfl hcollapse, validMultisetsBound, Finset.sum_biUnion hdisj]

private lemma prod_poly_C_monomial_mul_X_pow {n h : ℕ} (w : Fin h → ℂ)
    (m : Fin h → (Fin n →₀ ℕ)) (d : Fin h → ℕ) :
    (∏ j : Fin h,
      Polynomial.C (MvPowerSeries.C (w j) * MvPowerSeries.monomial (m j) 1) *
        Polynomial.X ^ (d j)) =
    Polynomial.C
      (MvPowerSeries.C (∏ j : Fin h, w j) * MvPowerSeries.monomial (∑ j : Fin h, m j) 1) *
      Polynomial.X ^ (∑ j : Fin h, d j) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.prod_univ_succ, ih, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
    simp only [map_mul, pow_add]
    have hcomm :
        Polynomial.C (MvPowerSeries.C (w 0)) * Polynomial.C ((MvPowerSeries.monomial (m 0)) 1) *
            Polynomial.X ^ d 0 *
          (Polynomial.C (MvPowerSeries.C (∏ j : Fin h, w j.succ)) *
              Polynomial.C ((MvPowerSeries.monomial (∑ j : Fin h, m j.succ)) 1) *
            Polynomial.X ^ ∑ j : Fin h, d j.succ) =
        Polynomial.C (MvPowerSeries.C (w 0)) *
            Polynomial.C (MvPowerSeries.C (∏ j : Fin h, w j.succ)) *
            (Polynomial.C ((MvPowerSeries.monomial (m 0)) 1) *
              Polynomial.C ((MvPowerSeries.monomial (∑ j : Fin h, m j.succ)) 1)) *
          (Polynomial.X ^ d 0 * Polynomial.X ^ ∑ j : Fin h, d j.succ) := by ring
    rw [hcomm, ← Polynomial.C_mul, ← Polynomial.C_mul, MvPowerSeries.monomial_mul_monomial, mul_one]

private lemma openRSpinPerturb_pow_coeff_expand {r L h k : ℕ} (hr : 2 ≤ r)
    (α : Fin (r - 1) →₀ ℕ) :
    MvPowerSeries.coeff α (((openRSpinPerturb r) ^ h * 1).coeff k) =
      ∑ J : Fin h → validMultisetsBound r L,
        if (∑ j : Fin h, twistRem r (J j).1) = k ∧
            (∑ j : Fin h, multisetToFinsupp r (J j).1) = α then
          ((∏ j : Fin h, openRSpinWeightQ r (J j).1 : ℚ) : ℂ)
        else 0 := by
  rw [mul_one, openRSpinPerturb_eq_sum_validMultisetsBound (L := L) hr]
  have hpow :
      (∑ J ∈ validMultisetsBound r L,
        Polynomial.C
          (MvPowerSeries.C (openRSpinWeightQ r J : ℂ) *
            MvPowerSeries.monomial (multisetToFinsupp r J) 1) *
          Polynomial.X ^ (twistRem r J)) ^ h =
      ∏ _j : Fin h,
        ∑ J ∈ validMultisetsBound r L,
          Polynomial.C
            (MvPowerSeries.C (openRSpinWeightQ r J : ℂ) *
              MvPowerSeries.monomial (multisetToFinsupp r J) 1) *
            Polynomial.X ^ (twistRem r J) := by
    rw [Finset.prod_const, Finset.card_fin]
  have hsum_coeff : ∀ s : Finset (Fin h → Multiset ℕ),
      (∑ x ∈ s,
        ∏ j : Fin h,
          Polynomial.C
            (MvPowerSeries.C (openRSpinWeightQ r (x j) : ℂ) *
              MvPowerSeries.monomial (multisetToFinsupp r (x j)) 1) *
            Polynomial.X ^ (twistRem r (x j))).coeff k =
      ∑ x ∈ s,
        (∏ j : Fin h,
          Polynomial.C
            (MvPowerSeries.C (openRSpinWeightQ r (x j) : ℂ) *
              MvPowerSeries.monomial (multisetToFinsupp r (x j)) 1) *
            Polynomial.X ^ (twistRem r (x j))).coeff k :=
    fun s ↦ Finset.induction_on s (by simp) (fun a t ha ih ↦ by simp [ha])
  rw [hpow, Finset.prod_univ_sum, hsum_coeff, map_sum, ← Finset.sum_coe_sort]
  let e_pi : (Fin h → validMultisetsBound r L) ≃
      ↥(Fintype.piFinset fun _ : Fin h ↦ validMultisetsBound r L) :=
    ⟨fun J ↦ ⟨fun j ↦ (J j).1, Fintype.mem_piFinset.mpr fun j ↦ (J j).2⟩,
     fun x j ↦ ⟨x.1 j, Fintype.mem_piFinset.mp x.2 j⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.sum_equiv e_pi _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  dsimp only [e_pi, Equiv.coe_fn_mk]
  rw [prod_poly_C_monomial_mul_X_pow
      (fun j ↦ (openRSpinWeightQ r (J j).1 : ℂ))
      (fun j ↦ multisetToFinsupp r (J j).1)
      (fun j ↦ twistRem r (J j).1),
    Polynomial.coeff_C_mul_X_pow]
  split_ifs with hdeg hcond1 hcond2
  · rw [← Rat.cast_prod, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial,
      ite_eq_left_iff.mpr (fun hn ↦ absurd hcond1.2.symm hn), mul_one]
  · rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial,
      ite_eq_right_iff.mpr (fun heq ↦ absurd ⟨hdeg.symm, heq.symm⟩ hcond1), mul_zero]
  · exact absurd hcond2.1.symm hdeg
  · simp

private lemma exists_finpartition_inducedMultisetPart_eq {l : ℕ} (a : Fin l → ℕ)
    (M : Multiset (Multiset ℕ)) (hM_ne : ∀ J ∈ M, J ≠ 0) (hM_sum : M.sum = multisetOfFn a) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin l)), inducedMultisetPart a P = M := by
  let h := M.card
  obtain ⟨xsM, hxsM⟩ := Quotient.exists_rep M
  have hM_eq : M = (xsM : Multiset (Multiset ℕ)) := hxsM.symm
  have hxsM_len : xsM.length = h := by simp [h, hM_eq]
  let J : Fin h → Multiset ℕ := fun j ↦ xsM[j.1]'(by omega)
  have hJ_mult : multisetOfFn J = M := by
    rw [multisetOfFn_eq_coe_listOfFn, hM_eq]
    exact Multiset.coe_eq_coe.mpr (List.Perm.of_eq (List.ext_getElem
      (by simp [hxsM_len]) (fun _ _ _ ↦ by simp [J])))
  have hJ_ne : ∀ j : Fin h, 1 ≤ (J j).card := fun j ↦
    Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp
      (hM_ne _ (hJ_mult ▸ Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
  have hJ_sum : ∑ j : Fin h, J j = multisetOfFn a := by
    have h1 : (multisetOfFn J).sum = M.sum := congrArg Multiset.sum hJ_mult
    exact h1.trans hM_sum
  have hcard_tot : ∑ j : Fin h, (J j).card = l := by
    have hc := congrArg Multiset.card hJ_sum; simpa using hc
  choose xsJ hxsJ using fun j : Fin h ↦ Quotient.exists_rep (J j)
  have hJ_rep : ∀ j : Fin h, J j = (xsJ j : Multiset ℕ) := fun j ↦ (hxsJ j).symm
  have hxsJ_len : ∀ j : Fin h, (xsJ j).length = (J j).card := fun j ↦ by simp [hJ_rep j]
  let b : ∀ j : Fin h, Fin (J j).card → ℕ :=
    fun j u ↦ (xsJ j)[u.1]'(by have := u.2; have := hxsJ_len j; omega)
  have hb_mult : ∀ j : Fin h, multisetOfFn (b j) = J j := fun j ↦ by
    rw [multisetOfFn_eq_coe_listOfFn]
    conv_rhs => rw [hJ_rep j]
    exact Multiset.coe_eq_coe.mpr (List.Perm.of_eq (List.ext_getElem
      (by simp [hxsJ_len j]) (fun _ _ _ ↦ by simp [b])))
  let e : (Σ j : Fin h, Fin (J j).card) ≃ Fin l := Fintype.equivOfCardEq (by simp [hcard_tot])
  let f : Fin l → ℕ := fun i ↦ b (e.symm i).1 (e.symm i).2
  have hf_mult : Finset.univ.val.map f = Finset.univ.val.map a := by
    have he_map :
        (Finset.univ : Finset (Fin l)).val.map e.symm =
          (Finset.univ : Finset (Σ j : Fin h, Fin (J j).card)).val :=
      congrArg Finset.val (Finset.map_univ_equiv e.symm)
    calc
      Finset.univ.val.map f
          = ((Finset.univ : Finset (Fin l)).val.map e.symm).map (fun p ↦ b p.1 p.2) := by
              rw [Multiset.map_map]; rfl
      _ = (Finset.univ : Finset (Σ j : Fin h, Fin (J j).card)).val.map (fun p ↦ b p.1 p.2) := by
            rw [he_map]
      _ = ∑ j : Fin h, multisetOfFn (b j) := by
            have hs : (Finset.univ : Finset (Σ j : Fin h, Fin (J j).card)).val =
                Finset.univ.val.bind (fun j : Fin h ↦
                  (Finset.univ : Finset (Fin (J j).card)).val.map (Sigma.mk j)) := rfl
            have hsum_bind : ∀ s : Multiset (Fin h),
                (s.map (fun j ↦ multisetOfFn (b j))).sum =
                  s.bind (fun j ↦ multisetOfFn (b j)) := by
              intro s; induction s using Multiset.induction_on with
              | empty => simp
              | cons x t ih => simp [ih, add_comm]
            rw [hs, Multiset.map_bind]
            change _ = (Finset.univ.val.map (fun j ↦ multisetOfFn (b j))).sum
            rw [hsum_bind]
            congr 1; ext j; rw [Multiset.map_map]; rfl
      _ = ∑ j : Fin h, J j := Finset.sum_congr rfl fun j _ ↦ hb_mult j
      _ = multisetOfFn a := hJ_sum
      _ = Finset.univ.val.map a := rfl
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_univ_eq hf_mult
  let emb (j : Fin h) : Fin (J j).card ↪ Fin l :=
    ⟨fun u ↦ σ (e ⟨j, u⟩), fun u₁ u₂ hu ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (e.injective (σ.injective hu))).2⟩
  let Q : Fin h → Finset (Fin l) := fun j ↦ Finset.univ.map (emb j)
  have hQ_inj : Function.Injective Q := fun j₁ j₂ hQ ↦ by
    let u₀ : Fin (J j₁).card := ⟨0, by have := hJ_ne j₁; omega⟩
    have hmem : emb j₁ u₀ ∈ Q j₂ := hQ ▸ Finset.mem_map.mpr ⟨u₀, Finset.mem_univ u₀, rfl⟩
    obtain ⟨u₂, _, hu₂⟩ := Finset.mem_map.mp hmem
    exact (Sigma.mk.inj_iff.mp (e.injective (σ.injective hu₂))).1.symm
  let P : Finpartition (Finset.univ : Finset (Fin l)) :=
    Finpartition.ofExistsUnique (Finset.univ.image Q) (fun _ _ ↦ Finset.subset_univ _)
      (fun i _ ↦ by
        refine ⟨Q (e.symm (σ.symm i)).1,
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
           Finset.mem_map.mpr ⟨(e.symm (σ.symm i)).2, Finset.mem_univ _, by
             change σ (e ⟨(e.symm (σ.symm i)).1, (e.symm (σ.symm i)).2⟩) = i
             simp⟩⟩,
          ?_⟩
        rintro R ⟨hR_mem, hiR⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR_mem
        obtain ⟨u, _, hiu⟩ := Finset.mem_map.mp hiR
        change σ (e ⟨j, u⟩) = i at hiu
        have hp_eq : (⟨j, u⟩ : Σ j : Fin h, Fin (J j).card) = e.symm (σ.symm i) :=
          e.injective (σ.injective (by simpa using hiu))
        exact congrArg Q (Sigma.mk.inj_iff.mp hp_eq).1)
      (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rintro ⟨j, hj⟩
        let u₀ : Fin (J j).card := ⟨0, by have := hJ_ne j; omega⟩
        have hmem : emb j u₀ ∈ Q j := Finset.mem_map.mpr ⟨u₀, Finset.mem_univ u₀, rfl⟩
        rw [hj] at hmem; exact Finset.notMem_empty _ hmem)
  refine ⟨P, ?_⟩
  rw [inducedMultisetPart_def]
  have hP_parts : P.parts = Finset.univ.image Q := rfl
  rw [hP_parts, Finset.image_val_of_injOn (fun j₁ _ j₂ _ h ↦ hQ_inj h), Multiset.map_map]
  have hpart_val : ∀ j : Fin h, (Q j).val.map a = J j := fun j ↦ by
    have h1 : (Q j).val = (Finset.univ : Finset (Fin (J j).card)).val.map (emb j) := by simp [Q]
    rw [h1, Multiset.map_map]; conv_rhs => rw [← hb_mult j]
    rw [multisetOfFn_def]; congr 1; ext u
    change a (σ (e ⟨j, u⟩)) = b j u
    rw [hσ (e ⟨j, u⟩)]
    dsimp [f]
    rw [e.symm_apply_apply]
  rw [show ((fun R : Finset (Fin l) ↦ R.val.map a) ∘ Q) = J from funext hpart_val]
  exact hJ_mult

private lemma flatCoord1D_openRSpinPerturb_coeff_eq_zero_of_not_twist {ℏ : ℂ} {theta : ℝ}
    {r d l : ℕ} (hr : 2 ≤ r) (hd : d < r - 1) (hl : 2 ≤ l)
    (a : Fin l → Fin (r - 1))
    (hnot : ¬ (d = twistRem r (multisetOfFn (fun i ↦ (a i : ℕ))) ∧
      (multisetOfFn (fun i ↦ (a i : ℕ))).sum =
        twistRem r (multisetOfFn (fun i ↦ (a i : ℕ))) + (l - 1) * r)) :
    MvPowerSeries.coeff (∑ i : Fin l, Finsupp.single (a i) 1)
      (flatCoord1D ℏ theta r (openRSpinPerturb r) 1 d) = 0 := by
  let α : Fin (r - 1) →₀ ℕ := ∑ i : Fin l, Finsupp.single (a i) 1
  let I : Multiset ℕ := multisetOfFn (fun i ↦ (a i : ℕ))
  have hα_sum : α.sum (fun _ n ↦ n) = l := by
    have hsum_s : ∀ s : Finset (Fin l),
        (∑ i ∈ s, Finsupp.single (a i) 1).sum (fun _ n ↦ n) = s.card := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert x t hx ih =>
        rw [Finset.sum_insert hx, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem hx]; omega
    simpa [α] using hsum_s Finset.univ
  have hα_eq_I : multisetToFinsupp r I = α := by
    dsimp only [I, α]; rw [multisetToFinsupp, multisetOfFn_def, Multiset.map_map]
    have hfn : ((fun x ↦ if h : x < r - 1 then Finsupp.single ⟨x, h⟩ 1 else 0) ∘
        fun i : Fin l ↦ (a i : ℕ)) = fun i ↦ Finsupp.single (a i) 1 := by ext i; simp
    rw [hfn]; rfl
  rw [MvPowerSeries.coeff_apply, flatCoord1D_def, oscIntegral1DCoeff_apply]
  refine Finset.sum_eq_zero fun h hh ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hcond
  · rcases hcond with ⟨hmod, hmj⟩
    rw [openRSpinPerturb_pow_coeff_expand (L := l) hr α]
    have hsum0 :
        (∑ J : Fin h → validMultisetsBound r l,
          if (∑ j : Fin h, twistRem r (J j).1) = k ∧
              (∑ j : Fin h, multisetToFinsupp r (J j).1) = α then
            ((∏ j : Fin h, openRSpinWeightQ r (J j).1 : ℚ) : ℂ)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      split_ifs with hJ
      · rcases hJ with ⟨hk_eq, hα_eq⟩
        by_cases hinv_all : ∀ j : Fin h, openRSpinInvariant r (twistRem r (J j).1) (J j).1 ≠ 0
        · exfalso; apply hnot
          have hJ_props :
              ∀ j : Fin h, (∀ x ∈ (J j).1, x < r - 1) ∧ (J j).1 ≠ 0 ∧ 1 ≤ (J j).1.card :=
            fun j ↦ validMultisetsBound_mem_props (J j).2
          have hI_bound : ∀ x ∈ I, x < r - 1 := fun x hx ↦ by
            obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact (a i).2
          have hsum_J : ∑ j : Fin h, (J j).1 = I := by
            apply multisetToFinsupp_injOn r
            · intro x hx
              change x ∈ Finset.univ.val.bind (fun j : Fin h ↦ (J j).1) at hx
              obtain ⟨j, _, hx⟩ := Multiset.mem_bind.mp hx; exact (hJ_props j).1 x hx
            · exact hI_bound
            · rw [multisetToFinsupp_finset_sum, hα_eq, ← hα_eq_I]
          have hh_lt : h < l + 1 := by
            have hh' := Finset.mem_range.mp hh
            dsimp [α] at hα_sum
            omega
          have hh_pos : 1 ≤ h := by
            have h1 : (1 : ℤ) ≤ (h : ℤ) := by
              have h2 : (0 : ℤ) ≤ (k / r : ℕ) := Int.natCast_nonneg _
              linarith
            exact_mod_cast h1
          have hk_mod_eq_d : k % r = d := by
            rw [Nat.mod_eq_of_lt (by omega : d < r)] at hmod; exact hmod
          have hk_eq_d : k = d + (h - 1) * r := by
            have hdm := Nat.div_add_mod k r
            rw [show k / r = h - 1 by omega, hk_mod_eq_d, Nat.mul_comm r (h - 1)] at hdm
            omega
          have hpart_rel : ∀ j : Fin h,
              (J j).1.sum = twistRem r (J j).1 + ((J j).1.card - 1) * r := fun j ↦
            ((openRSpinInvariant_ne_zero_iff hr (hJ_props j).2.1
              (fun x hx ↦ by have := (hJ_props j).1 x hx; omega)).mp (hinv_all j)).2
          have h2 : ∑ j : Fin h, (J j).1.card = l := by
            have hcard_fin : ∀ s : Finset (Fin h),
                (∑ j ∈ s, (J j).1).card = ∑ j ∈ s, (J j).1.card :=
              fun s ↦ Finset.induction_on s (by simp) (fun a s ha ih ↦ by simp [ha, ih])
            have hc := congrArg Multiset.card hsum_J
            rw [hcard_fin] at hc
            simpa [I] using hc
          have h4 : ∑ j : Fin h, ((J j).1.card - 1) * r = (l - h) * r := by
            rw [← Finset.sum_mul]; congr 1
            have hadd : (∑ j : Fin h, ((J j).1.card - 1)) + h = ∑ j : Fin h, (J j).1.card := by
              conv_lhs => arg 2; rw [show h = ∑ _j : Fin h, 1 by simp]
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by have := (hJ_props j).2.2; omega
            omega
          have hsum_all : I.sum = k + (l - h) * r := by
            have hsum_fin : ∀ s : Finset (Fin h), (∑ j ∈ s, (J j).1).sum = ∑ j ∈ s, (J j).1.sum :=
              fun s ↦ Finset.induction_on s (by simp) (fun a s ha ih ↦ by simp [ha, ih])
            rw [← hsum_J, hsum_fin]
            simp_rw [hpart_rel]
            rw [Finset.sum_add_distrib, hk_eq, h4]
          have hI_sum_d : I.sum = d + (l - 1) * r := by
            rw [hsum_all, hk_eq_d]
            have hlin : (h - 1) * r + (l - h) * r = (l - 1) * r := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have hrem_I : twistRem r I = d := by
            rw [twistRem_def, hI_sum_d, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega : d < r)]
          exact ⟨hrem_I.symm, by rw [hrem_I]; exact hI_sum_d⟩
        · push Not at hinv_all
          obtain ⟨j₀, hj₀⟩ := hinv_all
          have hw0 : openRSpinWeightQ r (J j₀).1 = 0 := by
            unfold openRSpinWeightQ; simp [hj₀]
          rw [Rat.cast_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hw0, Rat.cast_zero])
      · rfl
    rw [hsum0, zero_div, zero_mul]
  · rfl

private lemma partition_block_weight_eq {r l : ℕ} (hr : 2 ≤ r) (aNat : Fin l → ℕ)
    (ha_lt : ∀ i : Fin l, aNat i < r - 1)
    (hI_sum : (multisetOfFn aNat).sum = twistRem r (multisetOfFn aNat) + (l - 1) * r)
    (Q : Finset (Fin l)) (hQ : Q.Nonempty) :
    let J := Q.val.map aNat
    openRSpinWeightQ r J =
      (1 / ((r : ℚ) ^ (Q.card - 1) * (autCard J : ℚ))) *
        ∏ i ∈ Finset.range (Q.card - 1),
          ((r + i + 1 : ℚ) - ∑ m ∈ Q, ((r - aNat m : ℕ) : ℚ)) := by
  intro J
  have hQ_pos : 1 ≤ Q.card := Finset.one_le_card.mpr hQ
  have hl1 : 1 ≤ l := le_trans hQ_pos (by simpa using Finset.card_le_univ Q)
  have hI_card : (multisetOfFn aNat).card = l := by simp
  have hI_ne : multisetOfFn aNat ≠ 0 := fun h0 ↦ by
    have hc := congrArg Multiset.card h0
    rw [hI_card, Multiset.card_zero] at hc; omega
  have hI_le : ∀ x ∈ multisetOfFn aNat, x ≤ r - 2 := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; have := ha_lt i; omega
  have hJ_le : J ≤ multisetOfFn aNat := by
    dsimp only [J]; rw [multisetOfFn_def]
    refine Multiset.map_le_map (Multiset.le_iff_count.mpr fun x ↦ ?_)
    by_cases hx : x ∈ Q
    · simp [Multiset.count_eq_one_of_mem Q.nodup hx]
    · simp [Multiset.count_eq_zero.mpr hx]
  have hJ_ne : J ≠ 0 := fun h0 ↦ by
    have hc := congrArg Multiset.card h0
    simp only [J, Multiset.card_map, Finset.card_val, Multiset.card_zero] at hc
    exact Finset.nonempty_iff_ne_empty.mp hQ (Finset.card_eq_zero.mp hc)
  have hJ_card : J.card = Q.card := by simp [J]
  have hsub :=
    combo_corollary_submultiset hr hI_ne hI_le (by simpa [hI_card] using hI_sum) hJ_le hJ_ne
  obtain ⟨hJ_sum, _, _, _⟩ := hsub
  have hJ_le2 : ∀ x ∈ J, x ≤ r - 2 := fun x hx ↦ hI_le x (Multiset.mem_of_le hJ_le hx)
  have hJ_sel : openRSpinSelection r (twistRem r J) J := by
    rw [openRSpinSelection_iff_nat]
    refine ⟨fun x hx ↦ le_trans (hJ_le2 x hx) (by omega), ?_⟩
    have hrem_le : twistRem r J ≤ r := le_of_lt (twistRem_lt (by omega : 0 < r) J)
    have hrc : r * J.card = (J.card - 1) * r + r := by
      cases h_c : J.card with | zero => omega | succ m => change r * (m + 1) = m * r + r; ring
    omega
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((twistRem r J).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have haut_ne : (autCard J : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCard_pos J))
  have hpow_ne : (r : ℚ) ^ (Q.card - 1) ≠ 0 := pow_ne_zero _ hr_ne
  have hinv_eq :
      openRSpinInvariant r (twistRem r J) J =
        (((twistRem r J + Q.card - 1).factorial : ℚ)) /
          ((-1 : ℚ) ^ ((Q.card : ℤ) - 1) * (r : ℚ) ^ (Q.card - 1)) := by
    rw [openRSpinInvariant_def, ite_eq_left_iff.mpr (fun h ↦ absurd hJ_sel h), hJ_card]
    have hbase : (-(r : ℚ)) = (-1 : ℚ) * (r : ℚ) := by ring
    have hexp : ((Q.card : ℤ) - 1) = ((Q.card - 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hQ_pos, Nat.cast_one]
    rw [hbase, hexp, zpow_natCast, mul_pow, ← zpow_natCast]
  have hfac_prod :
      (((twistRem r J + Q.card - 1).factorial : ℚ) / ((twistRem r J).factorial : ℚ)) =
        ∏ i ∈ Finset.range (Q.card - 1), ((twistRem r J + i + 1 : ℚ)) := by
    have hprod_aux : ∀ m : ℕ,
        (((twistRem r J + m).factorial : ℚ) / ((twistRem r J).factorial : ℚ)) =
          ∏ i ∈ Finset.range m, ((twistRem r J + i + 1 : ℚ)) := by
      intro m; induction m with
      | zero => simp [div_self hfac_ne]
      | succ m ih =>
        have hadd : twistRem r J + (m + 1) = (twistRem r J + m) + 1 := by omega
        rw [hadd, Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul, mul_div_assoc, ih]
        push_cast; ring
    have hadd_q : twistRem r J + Q.card - 1 = twistRem r J + (Q.card - 1) := by omega
    rw [hadd_q, hprod_aux]
  have hsum_b :
      ∑ m ∈ Q, ((r - aNat m : ℕ) : ℚ) = (r : ℚ) - (twistRem r J : ℚ) := by
    have hnat_sum : ∑ m ∈ Q, (r - aNat m) = Q.card * r - J.sum := by
      have hJ_sum_eq : J.sum = ∑ m ∈ Q, aNat m := rfl
      rw [hJ_sum_eq]
      have hsum_add : (∑ m ∈ Q, (r - aNat m)) + ∑ m ∈ Q, aNat m = Q.card * r := by
        rw [← Finset.sum_add_distrib]
        have hconst_r : ∑ m ∈ Q, (r - aNat m + aNat m) = ∑ _m ∈ Q, r :=
          Finset.sum_congr rfl fun m _ ↦ Nat.sub_add_cancel (by have := ha_lt m; omega)
        rw [hconst_r, Finset.sum_const, smul_eq_mul]
      omega
    have hq_sum : (∑ m ∈ Q, ((r - aNat m : ℕ) : ℚ)) = ((∑ m ∈ Q, (r - aNat m) : ℕ) : ℚ) := by simp
    rw [hq_sum, hnat_sum]
    have hrc : Q.card * r = (Q.card - 1) * r + r := by
      cases h : Q.card with | zero => omega | succ m => change (m + 1) * r = m * r + r; ring
    rw [hJ_card] at hJ_sum
    have hdiff : Q.card * r - J.sum = r - twistRem r J := by omega
    rw [hdiff, Nat.cast_sub (le_of_lt (twistRem_lt (by omega : 0 < r) J))]
  have hterm_eq :
      (∏ i ∈ Finset.range (Q.card - 1), ((twistRem r J + i + 1 : ℚ))) =
        ∏ i ∈ Finset.range (Q.card - 1),
          ((r + i + 1 : ℚ) - ∑ m ∈ Q, ((r - aNat m : ℕ) : ℚ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [hsum_b]; ring
  unfold openRSpinWeightQ
  rw [hJ_card, hinv_eq]
  calc
    (-1 : ℚ) ^ ((Q.card : ℤ) - 1) *
        ((((twistRem r J + Q.card - 1).factorial : ℚ)) /
          ((-1 : ℚ) ^ ((Q.card : ℤ) - 1) * (r : ℚ) ^ (Q.card - 1))) /
        (((twistRem r J).factorial : ℚ) * (autCard J : ℚ))
      = ((-1 : ℚ) ^ ((Q.card : ℤ) - 1) / (-1 : ℚ) ^ ((Q.card : ℤ) - 1)) *
          ((((twistRem r J + Q.card - 1).factorial : ℚ)) / ((twistRem r J).factorial : ℚ)) *
          (1 / ((r : ℚ) ^ (Q.card - 1) * (autCard J : ℚ))) := by
          field_simp [hr_ne, hfac_ne, haut_ne, hpow_ne, zpow_ne_zero _ (by norm_num : (-1 : ℚ) ≠ 0)]
    _ = 1 * (∏ i ∈ Finset.range (Q.card - 1),
            ((r + i + 1 : ℚ) - ∑ m ∈ Q, ((r - aNat m : ℕ) : ℚ))) *
          (1 / ((r : ℚ) ^ (Q.card - 1) * (autCard J : ℚ))) := by
          rw [div_self (zpow_ne_zero _ (by norm_num)), hfac_prod, hterm_eq]
    _ = (1 / ((r : ℚ) ^ (Q.card - 1) * (autCard J : ℚ))) *
          ∏ i ∈ Finset.range (Q.card - 1),
            ((r + i + 1 : ℚ) - ∑ m ∈ Q, ((r - aNat m : ℕ) : ℚ)) := by
          ring

private lemma slice_eval_partContrib {ℏ : ℂ} {theta : ℝ} {r l h : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (hl : 2 ≤ l) (hh1 : 1 ≤ h) (hhl : h ≤ l)
    (a : Fin l → Fin (r - 1))
    (hI_sum : (multisetOfFn (fun i ↦ (a i : ℕ))).sum =
      twistRem r (multisetOfFn (fun i ↦ (a i : ℕ))) + (l - 1) * r) :
    let aNat : Fin l → ℕ := fun i ↦ (a i : ℕ)
    let I : Multiset ℕ := multisetOfFn aNat
    let α : Fin (r - 1) →₀ ℕ := ∑ i : Fin l, Finsupp.single (a i) 1
    (∑ k ∈ Finset.range (((openRSpinPerturb r) ^ h * 1).natDegree + 1),
      if k % r = twistRem r I % r ∧ (h : ℤ) - (k / r : ℕ) = 1 then
        (MvPowerSeries.coeff α (((openRSpinPerturb r) ^ h * 1).coeff k) / (h.factorial : ℂ)) *
          (dualCycleOscIntegral ℏ theta r (twistRem r I) k / ℏ ^ (k / r))
      else 0) =
    (((1 / ((r : ℚ) ^ (l - 1) * (autCard I : ℚ))) *
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
        P.parts.card = h),
        MvPolynomial.eval (fun i ↦ ((r - aNat i : ℕ) : ℚ)) (partContrib r l P) : ℚ) : ℂ) := by
  intro aNat I α
  have ha_lt : ∀ i : Fin l, aNat i < r - 1 := fun i ↦ (a i).2
  have hI_ne : I ≠ 0 := fun h0 ↦ by have hc := congrArg Multiset.card h0; simp [I] at hc; omega
  have hI_le2 : ∀ x ∈ I, x ≤ r - 2 := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; have := ha_lt i; omega
  have hI_card : I.card = l := by simp [I]
  have hrem_lt : twistRem r I < r := twistRem_lt (by omega : 0 < r) I
  have hd_rem : twistRem r I < r - 1 := by
    have hsum_le : I.sum ≤ l * (r - 2) := by
      have hgen : ∀ s : Multiset (Fin l),
          (s.map (fun i : Fin l ↦ aNat i)).sum ≤ s.card * (r - 2) := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons i t ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
          have := ha_lt i; omega
      simpa [I, multisetOfFn_def] using hgen Finset.univ.val
    have hrc : r * l = (l - 1) * r + r := by
      cases h_l : l with | zero => omega | succ m => change r * (m + 1) = m * r + r; ring
    have hrc2 : l * (r - 2) + 2 * l = r * l := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_comm l r]
      have : 2 * l ≤ r * l := Nat.mul_le_mul_right l hr
      omega
    dsimp [I, aNat] at *; omega
  have hα_eq_I : multisetToFinsupp r I = α := by
    dsimp only [I, aNat, α]; rw [multisetToFinsupp, multisetOfFn_def, Multiset.map_map]
    have hfn : ((fun x ↦ if h : x < r - 1 then Finsupp.single ⟨x, h⟩ 1 else 0) ∘
        fun i : Fin l ↦ (a i : ℕ)) = fun i ↦ Finsupp.single (a i) 1 := by ext i; simp
    rw [hfn]; rfl
  let k₀ := twistRem r I + (h - 1) * r
  have hk₀_eq : k₀ = r * (h - 1) + twistRem r I := by dsimp [k₀]; ring
  have hk₀_mod : k₀ % r = twistRem r I % r := by
    rw [hk₀_eq, Nat.mul_add_mod]
  have hk₀_div : k₀ / r = h - 1 := by
    rw [hk₀_eq, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt hrem_lt, add_zero]
  have hosc_k₀ :
      dualCycleOscIntegral ℏ theta r (twistRem r I) k₀ / ℏ ^ (k₀ / r) =
        (((-1 : ℚ) ^ (h - 1) *
          ∏ j ∈ Finset.range (h - 1),
            (((j + 1) * r + 1 : ℚ) - ∑ i : Fin l, ((r - aNat i : ℕ) : ℚ)) / (r : ℚ) : ℚ) : ℂ) := by
    have hk₀_eq' : k₀ = (h - 1) * r + twistRem r I := by ring
    rw [hk₀_div, hk₀_eq',
      dualCycleOscIntegral_pow_mul_add hr hℏ (twistRem r I) (h - 1) (twistRem r I),
      dualCycleOscIntegral_monomial hr hℏ hd_rem hd_rem,
      ite_eq_left_iff.mpr (fun h_eq ↦ absurd rfl h_eq)]
    have hhbar_pow : ℏ ^ (h - 1) ≠ 0 := pow_ne_zero _ hℏ.1
    have hr_c : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_b_tot :
        ∑ i : Fin l, ((r - aNat i : ℕ) : ℚ) = (r : ℚ) - (twistRem r I : ℚ) := by
      have hnat : ∑ i : Fin l, (r - aNat i) = l * r - I.sum := by
        have hI_sum_eq : I.sum = ∑ i : Fin l, aNat i := rfl
        rw [hI_sum_eq]
        have hsum_add : (∑ i : Fin l, (r - aNat i)) + ∑ i : Fin l, aNat i = l * r := by
          rw [← Finset.sum_add_distrib]
          have hconst_r : ∑ i : Fin l, (r - aNat i + aNat i) = ∑ _i : Fin l, r :=
            Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (by have := ha_lt i; omega)
          rw [hconst_r, Finset.sum_const, Finset.card_fin, smul_eq_mul]
        omega
      have hq :
          (∑ i : Fin l, ((r - aNat i : ℕ) : ℚ)) = ((∑ i : Fin l, (r - aNat i) : ℕ) : ℚ) := by simp
      rw [hq, hnat]
      have hrc : l * r = (l - 1) * r + r := by
        cases h_l : l with | zero => omega | succ m => change (m + 1) * r = m * r + r; ring
      have hdiff : l * r - I.sum = r - twistRem r I := by dsimp [I, aNat] at *; omega
      rw [hdiff, Nat.cast_sub (le_of_lt hrem_lt)]
    have hprod_eq :
        (∏ j ∈ Finset.range (h - 1), ((j : ℂ) + ((twistRem r I + 1 : ℂ) / r))) =
          (((∏ j ∈ Finset.range (h - 1),
            (((j + 1) * r + 1 : ℚ) - ∑ i : Fin l, ((r - aNat i : ℕ) : ℚ)) / (r : ℚ)) : ℚ) : ℂ) := by
      rw [Rat.cast_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      have hb_c : (∑ i : Fin l, ((r - aNat i : ℕ) : ℂ)) = (r : ℂ) - (twistRem r I : ℂ) := by
        exact_mod_cast hsum_b_tot
      rw [hb_c]; field_simp [hr_c]; ring
    calc
      (-1 : ℂ) ^ (h - 1) * ℏ ^ (h - 1) *
          (∏ j ∈ Finset.range (h - 1), ((j : ℂ) + ((twistRem r I + 1 : ℂ) / r))) * 1 /
          ℏ ^ (h - 1)
        = (-1 : ℂ) ^ (h - 1) *
            (∏ j ∈ Finset.range (h - 1), ((j : ℂ) + ((twistRem r I + 1 : ℂ) / r))) := by
            field_simp [hhbar_pow]; congr 1; ext j; ring
      _ = (((-1 : ℚ) ^ (h - 1) *
            ∏ j ∈ Finset.range (h - 1),
              (((j + 1) * r + 1 : ℚ) -
                ∑ i : Fin l, ((r - aNat i : ℕ) : ℚ)) / (r : ℚ) : ℚ) : ℂ) := by
            rw [hprod_eq]; norm_cast
  have hsum_k_eq :
      (∑ k ∈ Finset.range (((openRSpinPerturb r) ^ h * 1).natDegree + 1),
        if k % r = twistRem r I % r ∧ (h : ℤ) - (k / r : ℕ) = 1 then
          (MvPowerSeries.coeff α (((openRSpinPerturb r) ^ h * 1).coeff k) / (h.factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta r (twistRem r I) k / ℏ ^ (k / r))
        else 0) =
      (MvPowerSeries.coeff α (((openRSpinPerturb r) ^ h * 1).coeff k₀) / (h.factorial : ℂ)) *
        (dualCycleOscIntegral ℏ theta r (twistRem r I) k₀ / ℏ ^ (k₀ / r)) := by
    by_cases hk₀_mem : k₀ ∈ Finset.range (((openRSpinPerturb r) ^ h * 1).natDegree + 1)
    · rw [Finset.sum_eq_single k₀ _ (fun hn ↦ absurd hk₀_mem hn)]
      · have hcond : k₀ % r = twistRem r I % r ∧ (h : ℤ) - (k₀ / r : ℕ) = 1 := ⟨hk₀_mod, by omega⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn)]
      · intro k _ hne; split_ifs with hcond
        · exfalso; apply hne
          have hdm := Nat.div_add_mod k r
          have hmod_eq : k % r = twistRem r I := by
            rw [Nat.mod_eq_of_lt hrem_lt] at hcond; exact hcond.1
          rw [show k / r = h - 1 by omega, hmod_eq] at hdm; dsimp [k₀]; omega
        · rfl
    · have hcoeff0 : ((openRSpinPerturb r) ^ h * 1).coeff k₀ = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Finset.mem_range, not_lt] at hk₀_mem; omega)
      rw [hcoeff0, map_zero, zero_div, zero_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hcond
      · have hdm := Nat.div_add_mod k r
        have hmod_eq : k % r = twistRem r I := by
          rw [Nat.mod_eq_of_lt hrem_lt] at hcond; exact hcond.1
        rw [show k / r = h - 1 by omega, hmod_eq] at hdm
        have hk_eq : k = k₀ := by dsimp [k₀]; omega
        rw [hk_eq, hcoeff0, map_zero, zero_div, zero_mul]
      · rfl
  rw [hsum_k_eq, openRSpinPerturb_pow_coeff_expand (L := l) hr α, hosc_k₀]
  let S_M := (Finset.univ.image (inducedMultisetPart aNat)).filter (fun M ↦ M.card = h)
  have hJ_cond_simp :
      ∀ J : Fin h → validMultisetsBound r l,
        ((∑ j : Fin h, twistRem r (J j).1) = k₀ ∧
          (∑ j : Fin h, multisetToFinsupp r (J j).1) = α) ↔
        multisetOfFn (fun j ↦ (J j).1) ∈ S_M := by
    intro J
    have hJ_props : ∀ j : Fin h, (∀ x ∈ (J j).1, x < r - 1) ∧ (J j).1 ≠ 0 ∧ 1 ≤ (J j).1.card :=
      fun j ↦ validMultisetsBound_mem_props (J j).2
    constructor
    · rintro ⟨_, hα_J⟩
      have hsum_J : ∑ j : Fin h, (J j).1 = I := by
        apply multisetToFinsupp_injOn r
        · intro x hx
          change x ∈ Finset.univ.val.bind (fun j : Fin h ↦ (J j).1) at hx
          obtain ⟨j, _, hx⟩ := Multiset.mem_bind.mp hx; exact (hJ_props j).1 x hx
        · intro x hx; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact ha_lt i
        · rw [hα_eq_I, ← hα_J, multisetToFinsupp_finset_sum]
      let M := multisetOfFn (fun j ↦ (J j).1)
      have hM_ne : ∀ J' ∈ M, J' ≠ 0 := fun J' hJ' ↦ by
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hJ'; exact (hJ_props j).2.1
      obtain ⟨P, hP⟩ := exists_finpartition_inducedMultisetPart_eq aNat M hM_ne hsum_J
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨P, Finset.mem_univ P, hP⟩, by simp⟩
    · intro hM_mem
      obtain ⟨P, _, hP⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hM_mem).1
      have hsum_J : ∑ j : Fin h, (J j).1 = I := by
        change (multisetOfFn (fun j ↦ (J j).1)).sum = I
        rw [← hP]
        change (P.parts.val.map (fun Q : Finset (Fin l) ↦ Q.val.map aNat)).sum = I
        have hbind_eq : P.parts.val.bind (fun Q : Finset (Fin l) ↦ Q.val) =
            (Finset.univ : Finset (Fin l)).val := by
          have hnd : (P.parts.val.bind (fun Q : Finset (Fin l) ↦ Q.val)).Nodup :=
            Multiset.nodup_bind.mpr ⟨fun Q _ ↦ Q.nodup,
              P.parts.nodup.pairwise fun Q₁ h₁ Q₂ h₂ hne ↦
                (@Multiset.disjoint_left (Fin l) Q₁.val Q₂.val).mpr fun {x} hx₁ hx₂ ↦
                  Finset.disjoint_left.mp (P.disjoint h₁ h₂ hne) hx₁ hx₂⟩
          refine (Multiset.Nodup.ext hnd Finset.univ.nodup).mpr fun x ↦ ?_
          simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, iff_true]
          obtain ⟨Q, hQ, hxQ⟩ := P.exists_mem (Finset.mem_univ x)
          exact ⟨Q, hQ, hxQ⟩
        have hsum_bind_map : ∀ s : Multiset (Finset (Fin l)),
            (s.map (fun Q ↦ Q.val.map aNat)).sum = (s.bind (fun Q ↦ Q.val)).map aNat := by
          intro s; induction s using Multiset.induction_on with
          | empty => simp
          | cons Q t ih => simp [ih]
        rw [hsum_bind_map, hbind_eq]; rfl
      refine ⟨?_, ?_⟩
      · let parts := multisetOfFn (fun j ↦ (J j).1)
        have hparts_ne : ∀ J' ∈ parts, J' ≠ 0 := fun J' hJ' ↦ by
          obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hJ'; exact (hJ_props j).2.1
        have hcomb := combo_corollary_partition hr hI_ne hI_le2
          (by simpa [hI_card] using hI_sum) parts hparts_ne hsum_J
        have hparts_card : parts.card = h := by simp [parts]
        rw [hparts_card] at hcomb
        dsimp only [parts] at hcomb; rw [multisetOfFn_def, Multiset.map_map] at hcomb
        dsimp [k₀] at hcomb ⊢
        exact hcomb
      · rw [← hα_eq_I, ← hsum_J, multisetToFinsupp_finset_sum]
  have hM_valid : ∀ M ∈ S_M, ∀ J' ∈ M, J' ∈ validMultisetsBound r l := by
    intro M hM J' hJ'
    obtain ⟨P, _, hP⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hM).1
    rw [← hP] at hJ'
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hJ'
    have hQ_card : 1 ≤ Q.card := Finset.one_le_card.mpr (P.nonempty_of_mem_parts hQ)
    have hQ_le : Q.card ≤ l := by simpa using Finset.card_le_univ Q
    rw [validMultisetsBound, Finset.mem_biUnion]
    refine ⟨Q.card, Finset.mem_Icc.mpr ⟨hQ_card, le_trans hQ_le (le_max_right r l)⟩, ?_⟩
    obtain ⟨xsQ, hxsQ⟩ := Quotient.exists_rep Q.val
    have hQ_eq : Q.val = (xsQ : Multiset (Fin l)) := hxsQ.symm
    have hxsQ_len : xsQ.length = Q.card := by
      have hc := congrArg Multiset.card hQ_eq; simpa using hc.symm
    let b : Fin Q.card → Fin (r - 1) := fun i ↦ a (xsQ[i.1]'(by have := i.2; omega))
    refine Finset.mem_image.mpr ⟨b, Finset.mem_univ b, ?_⟩
    rw [multisetOfFn_eq_coe_listOfFn, hQ_eq, Multiset.map_coe]
    exact Multiset.coe_eq_coe.mpr (List.Perm.of_eq (List.ext_getElem
      (by simp [hxsQ_len]) (fun _ _ _ ↦ by simp [b, aNat])))
  let fQ (M : Multiset (Multiset ℕ)) : ℚ := (M.map (openRSpinWeightQ r)).prod
  have hJ_sum_q :
      (∑ J : Fin h → validMultisetsBound r l,
        if (∑ j : Fin h, twistRem r (J j).1) = k₀ ∧
            (∑ j : Fin h, multisetToFinsupp r (J j).1) = α then
          ((∏ j : Fin h, openRSpinWeightQ r (J j).1 : ℚ) : ℂ)
        else 0) / (h.factorial : ℂ) =
      ((∑ M ∈ S_M, fQ M / (autCard M : ℚ) : ℚ) : ℂ) := by
    let S_sub : Finset (Multiset (validMultisetsBound r l)) :=
      S_M.attach.image fun M ↦
        M.1.pmap (fun J' hJ' ↦ (⟨J', hJ'⟩ : validMultisetsBound r l)) (hM_valid M.1 M.2)
    have hS_sub_card : ∀ M' ∈ S_sub, M'.card = h := fun M' hM' ↦ by
      obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hM'
      simpa using (Finset.mem_filter.mp M.2).2
    have hsub_inj :
        Set.InjOn
          (fun M : {M // M ∈ S_M} ↦
            M.1.pmap (fun J' hJ' ↦ (⟨J', hJ'⟩ : validMultisetsBound r l)) (hM_valid M.1 M.2))
          (Finset.univ : Finset {M // M ∈ S_M}) := fun M₁ _ M₂ _ heq ↦
      Subtype.ext (by
        simpa [Multiset.map_pmap, Multiset.pmap_eq_map]
          using congrArg (Multiset.map Subtype.val) heq)
    have hsum_sub :
        (∑ M' ∈ S_sub, ((M'.map (fun x ↦ openRSpinWeightQ r x.1)).prod) / (autCard M' : ℚ)) =
          ∑ M ∈ S_M, fQ M / (autCard M : ℚ) := by
      dsimp only [S_sub]
      rw [Finset.sum_image (fun x _ y _ h ↦ hsub_inj (Finset.mem_univ x) (Finset.mem_univ y) h),
        ← Finset.sum_attach S_M]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      have hmap1 :
          ((M.1.pmap (fun J' hJ' ↦ (⟨J', hJ'⟩ : validMultisetsBound r l))
            (hM_valid M.1 M.2)).map (fun x ↦ openRSpinWeightQ r x.1)) =
          M.1.map (openRSpinWeightQ r) := by
        simp [Multiset.map_pmap, Multiset.pmap_eq_map]
      have haut_eq :
          autCard (M.1.pmap (fun J' hJ' ↦ (⟨J', hJ'⟩ : validMultisetsBound r l))
            (hM_valid M.1 M.2)) = autCard M.1 := by
        rw [autCard_def, autCard_def]
        have htoFin :
            (M.1.pmap (fun J' hJ' ↦ (⟨J', hJ'⟩ : validMultisetsBound r l))
              (hM_valid M.1 M.2)).toFinset.image Subtype.val = M.1.toFinset := by
          ext x; simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_pmap]
          exact ⟨by rintro ⟨y, ⟨J', hJ', _, rfl⟩, rfl⟩; exact hJ',
            fun hx ↦ ⟨⟨x, hM_valid M.1 M.2 x hx⟩, ⟨x, hx, rfl⟩, rfl⟩⟩
        rw [← htoFin, Finset.prod_image (fun _ _ _ _ h ↦ Subtype.val_injective h)]
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        congr 1
        have hmap_val :
            (M.1.pmap (fun J' hJ' ↦ (⟨J', hJ'⟩ : validMultisetsBound r l))
              (hM_valid M.1 M.2)).map Subtype.val = M.1 := by
          simp [Multiset.map_pmap, Multiset.pmap_eq_map]
        calc
          Multiset.count y
              (M.1.pmap (fun J' hJ' ↦ (⟨J', hJ'⟩ : validMultisetsBound r l))
                (hM_valid M.1 M.2))
            = Multiset.count y.1
                ((M.1.pmap (fun J' hJ' ↦ (⟨J', hJ'⟩ : validMultisetsBound r l))
                  (hM_valid M.1 M.2)).map Subtype.val) :=
              (Multiset.count_map_eq_count' Subtype.val
                (M.1.pmap (fun J' hJ' ↦ (⟨J', hJ'⟩ : validMultisetsBound r l))
                  (hM_valid M.1 M.2))
                Subtype.val_injective y).symm
          _ = Multiset.count y.1 M.1 := by rw [hmap_val]
      rw [hmap1, haut_eq]
    have h_orb := sum_multiset_div_autCard S_sub hS_sub_card
      (fun M' ↦ (M'.map (fun x ↦ openRSpinWeightQ r x.1)).prod)
    rw [hsum_sub] at h_orb
    have hfilt_eq :
        Finset.univ.filter (fun J : Fin h → validMultisetsBound r l ↦ multisetOfFn J ∈ S_sub) =
          Finset.univ.filter (fun J : Fin h → validMultisetsBound r l ↦
            multisetOfFn (fun j ↦ (J j).1) ∈ S_M) := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [S_sub]
      simp only [Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨M, hM⟩
        have hm := congrArg (Multiset.map Subtype.val) hM
        simp only [Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id',
          multisetOfFn_def, Multiset.map_map] at hm
        have hm' : M.1 = multisetOfFn (fun j ↦ (J j).1) := hm
        exact hm' ▸ M.2
      · intro hM
        refine ⟨⟨multisetOfFn (fun j ↦ (J j).1), hM⟩, ?_⟩
        apply Multiset.map_injective Subtype.val_injective
        simp only [Multiset.map_pmap, Multiset.pmap_eq_map,
          multisetOfFn_def, Multiset.map_map]
        rfl
    rw [hfilt_eq] at h_orb
    have hq_cast :
        ((∑ M ∈ S_M, fQ M / (autCard M : ℚ) : ℚ) : ℂ) =
          ((∑ J ∈ Finset.univ.filter (fun J : Fin h → validMultisetsBound r l ↦
              multisetOfFn (fun j ↦ (J j).1) ∈ S_M),
            ((multisetOfFn J).map (fun x ↦ openRSpinWeightQ r x.1)).prod : ℚ) : ℂ) /
            (h.factorial : ℂ) := by exact_mod_cast h_orb
    rw [hq_cast]; congr 1; push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    simp only [hJ_cond_simp]
    split_ifs with hmem
    · simp [multisetOfFn_def, Finset.prod_eq_multiset_prod]; rfl
    · rfl
  rw [hJ_sum_q]
  let F_part (M : Multiset (Multiset ℕ)) : ℚ :=
    if M.card = h then fQ M * (M.map (fun J' ↦ (autCard J' : ℚ))).prod else 0
  have hautI_ne : (autCard I : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCard_pos I))
  have hSM_eq :
      (∑ M ∈ S_M, fQ M / (autCard M : ℚ)) =
        (1 / (autCard I : ℚ)) *
          ∑ P : Finpartition (Finset.univ : Finset (Fin l)),
            F_part (inducedMultisetPart aNat P) := by
    have h1 :
        (∑ M ∈ S_M, fQ M / (autCard M : ℚ)) =
          ∑ M ∈ Finset.univ.image (inducedMultisetPart aNat),
            F_part M / ((autCard M : ℚ) * (M.map (fun J' ↦ (autCard J' : ℚ))).prod) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      dsimp only [F_part]
      split_ifs with hcard
      · have hprod_ne : (M.map (fun J' ↦ (autCard J' : ℚ))).prod ≠ 0 :=
          Multiset.prod_ne_zero fun hx ↦ by
            obtain ⟨J', _, hJ'⟩ := Multiset.mem_map.mp hx
            exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCard_pos J')) hJ'
        have haut_ne : (autCard M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCard_pos M))
        field_simp [haut_ne, hprod_ne]
      · simp
    rw [h1]
    have hreind := sum_finpartition_eq_sum_multisetPart aNat F_part
    change _ = (1 / (autCard (multisetOfFn aNat) : ℚ)) * _
    rw [hreind]
    have hautI_ne' : (autCard (multisetOfFn aNat) : ℚ) ≠ 0 := hautI_ne
    field_simp [hautI_ne']
  rw [hSM_eq]
  have hP_eval :
      (∑ P : Finpartition (Finset.univ : Finset (Fin l)), F_part (inducedMultisetPart aNat P)) *
        ((-1 : ℚ) ^ (h - 1) *
          ∏ j ∈ Finset.range (h - 1),
            (((j + 1) * r + 1 : ℚ) - ∑ i : Fin l, ((r - aNat i : ℕ) : ℚ)) / (r : ℚ)) =
      ((1 / (r : ℚ) ^ (l - h)) * (1 / (r : ℚ) ^ (h - 1))) *
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
          P.parts.card = h),
          MvPolynomial.eval (fun i ↦ ((r - aNat i : ℕ) : ℚ)) (partContrib r l P) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hind_card : (inducedMultisetPart aNat P).card = P.parts.card := by
      simp [inducedMultisetPart_def]
    dsimp only [F_part]
    rw [hind_card]
    split_ifs with hpcard
    · dsimp only [fQ]
      rw [inducedMultisetPart_def, Multiset.map_map, Multiset.map_map]
      have hprod_combine :
          ((P.parts.val.map (fun Q ↦ openRSpinWeightQ r (Q.val.map aNat))).prod *
            (P.parts.val.map (fun Q ↦ (autCard (Q.val.map aNat) : ℚ))).prod) =
          ∏ Q ∈ P.parts,
            ((1 / (r : ℚ) ^ (Q.card - 1)) *
              ∏ i ∈ Finset.range (Q.card - 1),
                ((r + i + 1 : ℚ) - ∑ m ∈ Q, ((r - aNat m : ℕ) : ℚ))) := by
        rw [← Multiset.prod_map_mul]
        change ∏ Q ∈ P.parts,
            (openRSpinWeightQ r (Q.val.map aNat) * (autCard (Q.val.map aNat) : ℚ)) = _
        refine Finset.prod_congr rfl fun Q hQ ↦ ?_
        have hQ_ne : Q.Nonempty := P.nonempty_of_mem_parts hQ
        rw [partition_block_weight_eq hr aNat ha_lt hI_sum Q hQ_ne]
        have haut_ne : (autCard (Q.val.map aNat) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCard_pos _))
        have hpow_ne : (r : ℚ) ^ (Q.card - 1) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
        field_simp [haut_ne, hpow_ne]
      have hsum_parts_sub : ∑ Q ∈ P.parts, (Q.card - 1) = l - h := by
        have hsum_cards : ∑ Q ∈ P.parts, Q.card = l := by simpa using P.sum_card_parts
        have hadd : (∑ Q ∈ P.parts, (Q.card - 1)) + P.parts.card = ∑ Q ∈ P.parts, Q.card := by
          conv_lhs => arg 2; rw [show P.parts.card = ∑ _Q ∈ P.parts, 1 by simp]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun Q hQ ↦ by
            have : 1 ≤ Q.card := Finset.one_le_card.mpr (P.nonempty_of_mem_parts hQ); omega
        omega
      have hprod_r :
          (∏ Q ∈ P.parts, (1 / (r : ℚ) ^ (Q.card - 1))) = 1 / (r : ℚ) ^ (l - h) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum,
          hsum_parts_sub]
      have hprod_r_h :
          (∏ j ∈ Finset.range (h - 1),
            (((j + 1) * r + 1 : ℚ) - ∑ i : Fin l, ((r - aNat i : ℕ) : ℚ)) / (r : ℚ)) =
          (1 / (r : ℚ) ^ (h - 1)) *
            ∏ j ∈ Finset.range (h - 1),
              (((j + 1) * r + 1 : ℚ) - ∑ i : Fin l, ((r - aNat i : ℕ) : ℚ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]; ring
      simp only [Function.comp_apply]
      rw [hprod_combine, Finset.prod_mul_distrib, hprod_r, hprod_r_h, partContrib_def]
      simp only [hpcard, map_mul, map_pow, map_neg, map_one, map_prod, map_sub,
        MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X]
      ring
    · simp
  have hr_pow_combine :
      (1 / (autCard I : ℚ)) * ((1 / (r : ℚ) ^ (l - h)) * (1 / (r : ℚ) ^ (h - 1))) =
        1 / ((r : ℚ) ^ (l - 1) * (autCard I : ℚ)) := by
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_add : (r : ℚ) ^ (l - h) * (r : ℚ) ^ (h - 1) = (r : ℚ) ^ (l - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [← hpow_add]
    field_simp [hautI_ne, pow_ne_zero _ hr_ne]
  have hq_eq :
      ((1 / (autCard I : ℚ)) *
        ∑ P : Finpartition (Finset.univ : Finset (Fin l)), F_part (inducedMultisetPart aNat P)) *
        ((-1 : ℚ) ^ (h - 1) *
          ∏ j ∈ Finset.range (h - 1),
            (((j + 1) * r + 1 : ℚ) - ∑ i : Fin l, ((r - aNat i : ℕ) : ℚ)) / (r : ℚ)) =
      (1 / ((r : ℚ) ^ (l - 1) * (autCard I : ℚ))) *
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
          P.parts.card = h),
          MvPolynomial.eval (fun i ↦ ((r - aNat i : ℕ) : ℚ)) (partContrib r l P) := by
    rw [mul_assoc (1 / (autCard I : ℚ)), hP_eval, ← mul_assoc, hr_pow_combine]
  exact_mod_cast hq_eq

/-- Vanishing of all higher-order coefficients (`|α| ≥ 2`) in the flat coordinates of
$W_{\mathbf{t}}$ (`Eq. (4.11)`–`(4.16)`). -/
theorem flatCoord1D_openRSpinPerturb_coeff_eq_zero {ℏ : ℂ} {theta : ℝ} {r d : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (hd : d < r - 1) {α : Fin (r - 1) →₀ ℕ}
    (hα : 2 ≤ α.sum (fun _ n ↦ n)) :
    MvPowerSeries.coeff α (flatCoord1D ℏ theta r (openRSpinPerturb r) 1 d) = 0 := by
  let l := α.sum (fun _ n ↦ n)
  have hl : 2 ≤ l := hα
  obtain ⟨xs, hxs⟩ := Quotient.exists_rep α.toMultiset
  have hxs_len : xs.length = l := by
    have hc : (xs : Multiset (Fin (r - 1))).card = α.toMultiset.card := congrArg Multiset.card hxs
    rw [Multiset.coe_card, Finsupp.card_toMultiset] at hc; exact hc
  let a : Fin l → Fin (r - 1) := fun i ↦ xs[i.1]'(by omega)
  have ha_mult : multisetOfFn a = α.toMultiset := by
    rw [multisetOfFn_eq_coe_listOfFn, ← hxs]
    exact Multiset.coe_eq_coe.mpr (List.Perm.of_eq (List.ext_getElem
      (by simp [hxs_len]) (fun _ _ _ ↦ by simp [a])))
  have hα_eq : α = ∑ i : Fin l, Finsupp.single (a i) 1 := by
    ext c
    have hsum_apply : ∀ s : Finset (Fin l),
        (∑ i ∈ s, Finsupp.single (a i) 1) c = ∑ i ∈ s, Finsupp.single (a i) 1 c :=
      fun s ↦ Finset.induction_on s (by simp) (fun x t hx ih ↦ by simp [hx])
    rw [hsum_apply]
    have hcount : (∑ i : Fin l, Finsupp.single (a i) 1 c) = (multisetOfFn a).count c := by
      have hgen : ∀ s : Multiset (Fin l),
          (s.map (fun i ↦ Finsupp.single (a i) 1 c)).sum = (s.map a).count c := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons i t ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.count_cons, ih]
          by_cases hic : a i = c
          · subst hic; simp; ring
          · simp [Ne.symm hic]
      exact hgen Finset.univ.val
    rw [hcount, ha_mult, Finsupp.count_toMultiset]
  rw [hα_eq]
  let aNat : Fin l → ℕ := fun i ↦ (a i : ℕ)
  let I : Multiset ℕ := multisetOfFn aNat
  by_cases htwist : d = twistRem r I ∧ I.sum = twistRem r I + (l - 1) * r
  · rcases htwist with ⟨hd_eq, hI_sum⟩
    rw [← hα_eq, hd_eq, MvPowerSeries.coeff_apply, flatCoord1D_def, oscIntegral1DCoeff_apply]
    have hrange_split :
        (∑ h ∈ Finset.range (l + 1),
          ∑ k ∈ Finset.range (((openRSpinPerturb r) ^ h * 1).natDegree + 1),
            if k % r = twistRem r I % r ∧ (h : ℤ) - (k / r : ℕ) = 1 then
              (MvPowerSeries.coeff α (((openRSpinPerturb r) ^ h * 1).coeff k) / (h.factorial : ℂ)) *
                (dualCycleOscIntegral ℏ theta r (twistRem r I) k / ℏ ^ (k / r))
            else 0) =
        ∑ h ∈ Finset.Icc 1 l,
          ∑ k ∈ Finset.range (((openRSpinPerturb r) ^ h * 1).natDegree + 1),
            if k % r = twistRem r I % r ∧ (h : ℤ) - (k / r : ℕ) = 1 then
              (MvPowerSeries.coeff α (((openRSpinPerturb r) ^ h * 1).coeff k) / (h.factorial : ℂ)) *
                (dualCycleOscIntegral ℏ theta r (twistRem r I) k / ℏ ^ (k / r))
            else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos l))]
      have h0zero :
          (∑ k ∈ Finset.range (((openRSpinPerturb r) ^ 0 * 1).natDegree + 1),
            if k % r = twistRem r I % r ∧ ((0 : ℕ) : ℤ) - (k / r : ℕ) = 1 then
              (MvPowerSeries.coeff α (((openRSpinPerturb r) ^ 0 * 1).coeff k) /
                  ((0 : ℕ).factorial : ℂ)) *
                (dualCycleOscIntegral ℏ theta r (twistRem r I) k / ℏ ^ (k / r))
            else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          split_ifs with hcond
          · exfalso
            have h1 : (0 : ℤ) - ((k / r : ℕ) : ℤ) = 1 := hcond.2
            have h2 : (0 : ℤ) ≤ ((k / r : ℕ) : ℤ) := Int.natCast_nonneg _
            linarith
          · rfl
      rw [h0zero, zero_add]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext h
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      dsimp [l] at hxs_len ⊢
      omega
    rw [hrange_split]
    have hslice_eq :
        ∀ h ∈ Finset.Icc 1 l,
          (∑ k ∈ Finset.range (((openRSpinPerturb r) ^ h * 1).natDegree + 1),
            if k % r = twistRem r I % r ∧ (h : ℤ) - (k / r : ℕ) = 1 then
              (MvPowerSeries.coeff α (((openRSpinPerturb r) ^ h * 1).coeff k) / (h.factorial : ℂ)) *
                (dualCycleOscIntegral ℏ theta r (twistRem r I) k / ℏ ^ (k / r))
            else 0) =
          (((1 / ((r : ℚ) ^ (l - 1) * (autCard I : ℚ))) *
            ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
              P.parts.card = h),
              MvPolynomial.eval (fun i ↦ ((r - aNat i : ℕ) : ℚ)) (partContrib r l P) : ℚ) : ℂ) := by
      intro h hh
      rcases Finset.mem_Icc.mp hh with ⟨hh1, hhl⟩
      convert slice_eval_partContrib hr hℏ hl hh1 hhl a hI_sum
    rw [Finset.sum_congr rfl hslice_eq]
    norm_cast
    rw [← Finset.mul_sum]
    have hpart_fib :
        (∑ h ∈ Finset.Icc 1 l,
          ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
            P.parts.card = h),
            MvPolynomial.eval (fun i ↦ ((r - aNat i : ℕ) : ℚ)) (partContrib r l P)) =
        ∑ P : Finpartition (Finset.univ : Finset (Fin l)),
          MvPolynomial.eval (fun i ↦ ((r - aNat i : ℕ) : ℚ)) (partContrib r l P) :=
      Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.Icc 1 l)
        (g := fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦ P.parts.card)
        (fun P _ ↦ Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr (P.parts_nonempty (fun h_empty ↦ by
          have hc := congrArg Finset.card h_empty; simp at hc; omega)),
          by simpa using P.card_parts_le_card⟩)
        (fun P ↦ MvPolynomial.eval (fun i ↦ ((r - aNat i : ℕ) : ℚ)) (partContrib r l P))
    rw [hpart_fib, ← map_sum, ← partContribSum_def, partContribSum_eq_zero r l hl, map_zero,
      mul_zero]
  · exact flatCoord1D_openRSpinPerturb_coeff_eq_zero_of_not_twist hr hd hl a htwist

/-! ### 4. Main Mirror Symmetry Theorem (Theorem 1.1 & Theorem 4.5) and r = 4 Check -/

/-- `1` is a primitive form for the open $r$-spin generating potential $W_{\mathbf{t}}$
(`Theorem 4.5`). -/
theorem open_r_spin_primitive_form {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) :
    IsPrimitiveForm1D ℏ theta r (openRSpinPerturb r) 1 :=
  ⟨openRSpinPerturb_const r,
   fun _ _ _ hj ↦ oscIntegral_openRSpinPerturb_neg_eq_zero hr hj,
   fun _ hd ↦ oscIntegral_openRSpinPerturb_zero_eq hr hℏ hd⟩

/-- General `n = 1` `IsPrimitiveForm` phrasing of `open_r_spin_primitive_form`. -/
theorem open_r_spin_isPrimitiveForm {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) :
    IsPrimitiveForm 1 (fun _ ↦ r) ℏ theta (polyToMv1 (openRSpinPerturb r)) 1 := by
  simpa [map_one] using
    (isPrimitiveForm_fin_one_iff ℏ theta r (openRSpinPerturb r) 1).mpr
      (open_r_spin_primitive_form hr hℏ)

/-- The canonical flat coordinates of $(W_{\mathbf{t}}, 1)$ coincide identically with the open
$r$-spin deformation parameters $t_0, \dots, t_{r-2}$ (`Theorem 1.1` & `Theorem 4.5`). -/
theorem open_r_spin_flat_coordinates {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (d : Fin (r - 1)) :
    flatCoord1D ℏ theta r (openRSpinPerturb r) 1 d = MvPowerSeries.X d := by
  ext α
  by_cases hα : α.sum (fun _ n ↦ n) ≤ 1
  · exact flatCoord1D_openRSpinPerturb_coeff_of_le_one hr hℏ d hα
  · have hα2 : 2 ≤ α.sum (fun _ n ↦ n) := by omega
    rw [flatCoord1D_openRSpinPerturb_coeff_eq_zero hr hℏ d.2 hα2,
      MvPowerSeries.coeff_X, ite_eq_right]
    rintro rfl
    simp [Finsupp.sum_single_index] at hα2

/-- General `n = 1` `flatCoord` phrasing of `open_r_spin_flat_coordinates`. -/
theorem open_r_spin_flatCoord {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (d : Fin (r - 1)) :
    flatCoord 1 (fun _ ↦ r) ℏ theta (polyToMv1 (openRSpinPerturb r)) 1 (fun _ ↦ d) =
      MvPowerSeries.X d := by
  have h1 : (1 : MvPolynomial (Fin 1) (MvPowerSeries (Fin (r - 1)) ℂ)) = polyToMv1 1 :=
    (map_one polyToMv1).symm
  rw [h1]
  exact (flatCoord_fin_one ℏ theta r (openRSpinPerturb r) 1 d).trans
    (open_r_spin_flat_coordinates hr hℏ d)

/-- **Open $r$-Spin Mirror Symmetry in Dimension One** (`Theorem 1.1` & `Theorem 4.5`):
For every $r \ge 2$ and $\hbar \in \mathbb{C}^*$ with $\arg \hbar = \theta$, the pair
$(W_{\mathbf{t}}, 1)$ has primitive form $1$, flat coordinates $\tau_d(\mathbf{t}) = t_d$ for all
$0 \le d \le r - 2$, and universal unfolding congruence
$W_{\mathbf{t}} \equiv x^r + \sum_{a=0}^{r-2} t_a x^a \pmod{\mathcal{I}_2}$. -/
theorem open_r_spin_mirror_symmetry {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) :
    IsPrimitiveForm1D ℏ theta r (openRSpinPerturb r) 1 ∧
      (∀ d : Fin (r - 1), flatCoord1D ℏ theta r (openRSpinPerturb r) 1 d = MvPowerSeries.X d) ∧
      (∀ k : ℕ, (openRSpinPotentialPoly r).coeff k -
        (Polynomial.X ^ r +
          ∑ a : Fin (r - 1), Polynomial.C (MvPolynomial.X a) * Polynomial.X ^ (a : ℕ)).coeff k ∈
        homogIdeal r 2) :=
  ⟨open_r_spin_primitive_form hr hℏ,
   open_r_spin_flat_coordinates hr hℏ,
   openRSpinPotentialPoly_mod_I2 hr⟩

/-- Verification at `r = 4`: `openRSpinPerturb 4` coincides identically with the quartic
flat-coordinate perturbation `quarticPerturbT = t_2 x^2 + t_1 x + t_0 + t_2^2 / 8` from
`Example 3.3`. -/
theorem openRSpinPerturb_four_eq_quarticPerturbT :
    openRSpinPerturb 4 = quarticPerturbT := by
  have hlin :
      (∑ a : Fin 3,
        Polynomial.C (MvPowerSeries.X a : MvPowerSeries (Fin 3) ℂ) * Polynomial.X ^ (a : ℕ)) =
        Polynomial.C (MvPowerSeries.X 2) * Polynomial.X ^ 2 +
          Polynomial.C (MvPowerSeries.X 1) * Polynomial.X +
          Polynomial.C (MvPowerSeries.X 0) := by
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two]; ring
  have hinv4_cond :
      ∀ {l : ℕ} (hl1 : 1 ≤ l) (k' : ℕ) (a : Fin l → Fin 3),
        openRSpinInvariant 4 k' (multisetOfFn (fun i ↦ (a i : ℕ))) ≠ 0 →
          k' = twistRem 4 (multisetOfFn (fun i ↦ (a i : ℕ))) ∧
          (multisetOfFn (fun i ↦ (a i : ℕ))).sum =
            twistRem 4 (multisetOfFn (fun i ↦ (a i : ℕ))) + (l - 1) * 4 := by
    intro l hl1 k' a hinv
    have hne0 : multisetOfFn (fun i : Fin l ↦ (a i : ℕ)) ≠ 0 := fun h0 ↦ by
      have hc := congrArg Multiset.card h0; simp at hc; omega
    have hle2 : ∀ x ∈ multisetOfFn (fun i : Fin l ↦ (a i : ℕ)), x ≤ 2 := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; have := (a i).2; omega
    have hcond := (openRSpinInvariant_ne_zero_iff (by omega) hne0 hle2).mp hinv
    have hcard : (multisetOfFn (fun i : Fin l ↦ (a i : ℕ))).card = l := by simp
    rw [hcard] at hcond; exact hcond
  have hR_eq :
      (∑ k' ∈ Finset.range 4,
        ∑ l ∈ ((Finset.range 5).filter (fun l ↦ 1 ≤ l)).erase 1,
          ∑ A ∈ (Finset.univ : Finset (Fin l → Fin 3)).image
              (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm 4 k' l A) =
      Polynomial.C ((1 / 8 : ℂ) • (MvPowerSeries.X 2) ^ 2) := by
    have hfilt : ((Finset.range 5).filter (fun l ↦ 1 ≤ l)).erase 1 = {2, 3, 4} := by decide
    have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
    rw [hfilt, hr4]
    have hl34_zero :
        ∀ l ∈ ({3, 4} : Finset ℕ),
          ∀ k' ∈ ({0, 1, 2, 3} : Finset ℕ),
            (∑ A ∈ (Finset.univ : Finset (Fin l → Fin 3)).image
                (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm 4 k' l A) = 0 := by
      intro l hl k' _
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      have hl_ge3 : 3 ≤ l := by simp only [Finset.mem_insert, Finset.mem_singleton] at hl; omega
      have hsum_le : (multisetOfFn (fun i : Fin l ↦ (a i : ℕ))).sum ≤ 2 * l := by
        have hgen : ∀ s : Multiset (Fin l),
            (s.map (fun i : Fin l ↦ (a i : ℕ))).sum ≤ 2 * s.card := by
          intro s; induction s using Multiset.induction_on with
          | empty => simp
          | cons i t ih =>
            rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
            have := (a i).2; omega
        simpa [multisetOfFn_def] using hgen Finset.univ.val
      have hinv0 : openRSpinInvariant 4 k' (multisetOfFn (fun i : Fin l ↦ (a i : ℕ))) = 0 :=
        by_contra fun hinv ↦ by have := (hinv4_cond (by omega) k' a hinv).2; omega
      simp [openRSpinTerm_def, hinv0]
    simp_rw [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton]
    have hsum3 :
        (∑ k' ∈ ({0, 1, 2, 3} : Finset ℕ),
          ∑ A ∈ (Finset.univ : Finset (Fin 3 → Fin 3)).image
              (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm 4 k' 3 A) = 0 :=
      Finset.sum_eq_zero fun k' hk' ↦ hl34_zero 3 (by decide) k' hk'
    have hsum4 :
        (∑ k' ∈ ({0, 1, 2, 3} : Finset ℕ),
          ∑ A ∈ (Finset.univ : Finset (Fin 4 → Fin 3)).image
              (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm 4 k' 4 A) = 0 :=
      Finset.sum_eq_zero fun k' hk' ↦ hl34_zero 4 (by decide) k' hk'
    simp_rw [Finset.sum_add_distrib]
    rw [hsum3, hsum4, add_zero, add_zero]
    have hk_ne0 :
        ∀ k' ∈ ({1, 2, 3} : Finset ℕ),
          (∑ A ∈ (Finset.univ : Finset (Fin 2 → Fin 3)).image
              (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm 4 k' 2 A) = 0 := by
      intro k' hk'
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      have hk_pos : 1 ≤ k' := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk'; omega
      have hsum_le : (multisetOfFn (fun i : Fin 2 ↦ (a i : ℕ))).sum ≤ 4 := by
        rw [multisetOfFn_eq_coe_listOfFn]; simp [List.ofFn_succ]
        have := (a 0).2; have := (a 1).2; omega
      have hinv0 : openRSpinInvariant 4 k' (multisetOfFn (fun i : Fin 2 ↦ (a i : ℕ))) = 0 :=
        by_contra fun hinv ↦ by
          obtain ⟨hk_eq, hcond⟩ := hinv4_cond (by omega) k' a hinv; omega
      simp [openRSpinTerm_def, hinv0]
    rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      hk_ne0 1 (by decide), hk_ne0 2 (by decide), hk_ne0 3 (by decide)]
    simp only [add_zero]
    let A₂ : Multiset ℕ := {2, 2}
    have hA₂_mem :
        A₂ ∈ (Finset.univ : Finset (Fin 2 → Fin 3)).image
          (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))) :=
      Finset.mem_image.mpr ⟨fun _ ↦ 2, Finset.mem_univ _, by rw [multisetOfFn_eq_coe_listOfFn]; rfl⟩
    rw [← Finset.add_sum_erase _ _ hA₂_mem]
    have hA₂_other :
        (∑ A ∈ ((Finset.univ : Finset (Fin 2 → Fin 3)).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ)))).erase A₂, openRSpinTerm 4 0 2 A) = 0 := by
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      obtain ⟨hA_ne, hA_img⟩ := Finset.mem_erase.mp hA
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA_img
      have hinv0 : openRSpinInvariant 4 0 (multisetOfFn (fun i : Fin 2 ↦ (a i : ℕ))) = 0 := by
        by_contra hinv
        have hcond := (hinv4_cond (by omega) 0 a hinv).2
        have ha_sum : (a 0 : ℕ) + (a 1 : ℕ) = 4 := by
          rw [multisetOfFn_eq_coe_listOfFn] at hcond; simp [List.ofFn_succ] at hcond; omega
        have ha0_eq : a 0 = 2 := Fin.ext (by have := (a 0).2; have := (a 1).2; omega)
        have ha1_eq : a 1 = 2 := Fin.ext (by have := (a 0).2; have := (a 1).2; omega)
        apply hA_ne
        rw [multisetOfFn_eq_coe_listOfFn]
        change ↑[(a 0 : ℕ), (a 1 : ℕ)] = A₂
        rw [ha0_eq, ha1_eq]; rfl
      simp [openRSpinTerm_def, hinv0]
    rw [hA₂_other, add_zero]
    have hsel2 : openRSpinSelection 4 0 A₂ := by rw [openRSpinSelection_iff_nat]; decide
    have hinv2 : openRSpinInvariant 4 0 A₂ = -(1 / 4 : ℚ) := by
      rw [openRSpinInvariant_def, ite_eq_left_iff.mpr (fun h ↦ absurd hsel2 h)]; norm_num [A₂]
    have haut2 : autCard A₂ = 2 := by decide
    have hprod2 :
        (A₂.map (fun a ↦ if h : a < 3 then (MvPowerSeries.X ⟨a, h⟩ : MvPowerSeries (Fin 3) ℂ)
          else 0)).prod = (MvPowerSeries.X 2) ^ 2 := by
      change (({2, 2} : Multiset ℕ).map
        (fun a ↦ if h : a < 3 then (MvPowerSeries.X ⟨a, h⟩ : MvPowerSeries (Fin 3) ℂ)
          else 0)).prod = _
      simp [sq]
    rw [openRSpinTerm_def, hinv2, haut2, hprod2]
    have hcoeff_eq :
        MvPowerSeries.C (((-1 : ℚ) ^ ((2 : ℤ) - 1) * -(1 / 4 : ℚ) /
          (((0 : ℕ).factorial : ℚ) * (2 : ℚ)) : ℚ) : ℂ) =
        ((1 / 8 : ℂ) • (1 : MvPowerSeries (Fin 3) ℂ)) := by
      ext α
      simp only [MvPowerSeries.coeff_C, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_one]
      split_ifs <;> norm_num
    convert congrArg (fun c ↦ Polynomial.C (c * (MvPowerSeries.X 2) ^ 2) * Polynomial.X ^ 0)
      hcoeff_eq using 1
    simp
  rw [openRSpinPerturb_split_l1 (r := 4) (by omega), hlin, hR_eq, quarticPerturbT_def]
  simp only [Polynomial.C_add]; ring

end Papers.arxiv_2203_02423
