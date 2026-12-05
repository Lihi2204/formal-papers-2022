module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01869.EllisEncoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Unconditional P-Check of Strict Markets and NP-Membership of Ellis's Decision Problem

Formalizes polynomial-time verification of strict market hypotheses (`isStrictEllisMarket_inP`)
and unconditional $\mathrm{NP}$-membership (`ellisDecisionLanguage_inNP`,
`ellisStrictDecisionLanguage_inNP`) for  in Section 4.1 of Max Kapur
and Sung-Pil Hong, *The College Application Problem* (`arXiv:2205.01869`, 2022-05-03). All
declarations live in `namespace Papers.arxiv_2205_01869`.

## Main declarations

* `isStrictEllisMarket_inP`: unconditional `InP encodeEllis {E | IsStrictEllisMarket E}`.
* `ellisDecisionLanguage_inNP`: unconditional `InNP encodeEllis ellisDecisionLanguage`.
* `ellisStrictDecisionLanguage_inNP`: unconditional `InNP encodeEllis ellisStrictDecisionLanguage`.

## Source correspondence

* Section 4.1, Theorem ("in NP", line 996): `isStrictEllisMarket_inP`,
  `ellisDecisionLanguage_inNP`, `ellisStrictDecisionLanguage_inNP`.

## Formalization Notes

None in `InNP` membership; see `NPCompleteness.lean` for Section 4.1's Karp reduction.
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open Computability
open scoped unitInterval

/-! ### 1. Polynomial-Time Verification and Unconditional $\mathrm{NP}$-Membership -/

section InNPProof

section PolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pltu {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peqU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pbsub {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_binary
private lemma pbmul {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_binary
private lemma pble {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binary
private lemma pblt {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_binary
private lemma pbeq {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binary

end PolyHelpers

private lemma sum_prod_bound_of_add {m : ℕ} (a b : ℕ → ℕ) :
    ∀ k ≤ m, ∑ j ∈ Finset.range k, a j * (∏ i ∈ Finset.range m, if i = j then 1 else b i) ≤
      ∏ i ∈ Finset.range m, (a i + b i) := by
  have hterm : ∀ k ≤ m,
      ∑ j ∈ Finset.range k, a j * (∏ i ∈ Finset.range m, if i = j then 1 else b i) +
      (∏ i ∈ Finset.range k, b i) * (∏ i ∈ Finset.range m \ Finset.range k, (a i + b i)) ≤
        ∏ i ∈ Finset.range m, (a i + b i) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k' ih =>
      have hk' : k' ≤ m := Nat.le_of_succ_le hk
      have hsplit : ∏ i ∈ Finset.range m, (if i = k' then 1 else b i) ≤
          (∏ i ∈ Finset.range k', b i) *
            (∏ i ∈ Finset.range m \ Finset.range (k' + 1), (a i + b i)) := by
        have hun : Finset.range m =
            Finset.range k' ∪ ({k'} ∪ (Finset.range m \ Finset.range (k' + 1))) := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_singleton]
          omega
        conv_lhs => rw [hun]
        rw [Finset.prod_union (Finset.disjoint_left.mpr fun i hi h2 ↦ by
            simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
              Finset.mem_sdiff] at hi h2; omega),
          Finset.prod_union (Finset.disjoint_singleton_left.mpr (by simp))]
        simp only [Finset.prod_singleton, ↓reduceIte, one_mul]
        refine Nat.mul_le_mul ?_ ?_
        · exact le_of_eq (Finset.prod_congr rfl fun i hi ↦ by
            have hlt := Finset.mem_range.mp hi
            simp only [show i ≠ k' by omega, ↓reduceIte])
        · refine Finset.prod_le_prod fun i hi ↦ ?_
          have hmem := Finset.mem_sdiff.mp hi; simp only [Finset.mem_range] at hmem
          have hne : i ≠ k' := by omega
          simp only [hne, ↓reduceIte]; exact Nat.le_add_left _ _
      have hsplit2 : Finset.range m \ Finset.range k' =
          insert k' (Finset.range m \ Finset.range (k' + 1)) := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]; omega
      have hterm_le := Nat.mul_le_mul_left (a k') hsplit
      have hprod_k' : (∏ i ∈ Finset.range (k' + 1), b i) *
          (∏ i ∈ Finset.range m \ Finset.range (k' + 1), (a i + b i)) +
          a k' * (∏ i ∈ Finset.range k', b i) *
            (∏ i ∈ Finset.range m \ Finset.range (k' + 1), (a i + b i)) =
          (∏ i ∈ Finset.range k', b i) * (∏ i ∈ Finset.range m \ Finset.range k', (a i + b i)) := by
        rw [Finset.prod_range_succ, hsplit2, Finset.prod_insert (by simp)]; ring
      rw [Finset.sum_range_succ]; have ih' := ih hk'; nlinarith
  exact fun k hk ↦ (Nat.le_add_right _ _).trans (hterm k hk)

private lemma rat_le_one_of_nonneg {q : ℚ} (hq : 0 ≤ q) : q ≤ 1 ↔ q.num.natAbs ≤ q.den := by
  have hcast : (q.num : ℚ) = (q.num.natAbs : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.pos
  conv_lhs => rw [← Rat.num_div_den q, hcast, div_le_one hden]
  exact Nat.cast_le

private lemma rat_eq_nat_div {q : ℚ} (hq : 0 ≤ q) :
    q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  have hcast : (q.num : ℚ) = (q.num.natAbs : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  conv_lhs => rw [← Rat.num_div_den q, hcast]

private lemma rat_real_eq_div {q : ℚ} (hq : 0 ≤ q) :
    (q : ℝ) = ((q.num.natAbs : ℝ) / (q.den : ℝ)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (rat_eq_nat_div hq)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h
  exact h

private lemma schoolTripleFlat_getD_1 (s : ℚ × ℚ × ℚ) :
    (schoolTripleFlat s).getD 1 0 = s.1.num.natAbs := by
  rw [schoolTripleFlat_def, ratFlat_def]; rfl

private lemma schoolTripleFlat_getD_2 (s : ℚ × ℚ × ℚ) :
    (schoolTripleFlat s).getD 2 0 = s.1.den := by
  rw [schoolTripleFlat_def, ratFlat_def]; rfl

private def ellisMaskDenProd (E : EllisDecisionInstance) (off : ℕ) : ℕ :=
  ∏ i ∈ Finset.range E.schools.length, (ellisFlatList E).getD (6 + 9 * i + off) 0

private def ellisBudgetMaskNum (E : EllisDecisionInstance) (mask : List Bool) : ℕ :=
  ∑ j ∈ Finset.range E.schools.length,
    if mask.getD j false then
      (ellisFlatList E).getD (6 + 9 * j + 7) 0 *
        ∏ i ∈ Finset.range E.schools.length,
          if i = j then 1 else (ellisFlatList E).getD (6 + 9 * i + 8) 0
    else 0

private lemma ellisMaskDenProd_poly (off : ℕ) (hbound : off = 2 ∨ off = 5 ∨ off = 8) :
    ComputableInPolyTime encodeEllis encodeBinaryNat (fun E ↦ ellisMaskDenProd E off) := by
  refine polyProd_binary computableInPolyTime_numSchools_ellis
    (computableInPolyTime_ellisSchoolField off) Polynomial.X fun E k hk ↦ ?_
  rw [Polynomial.eval_X]
  exact ellis_range_prod_bin_len_le E (fun i ↦ (ellisFlatList E).getD (6 + 9 * i + off) 0)
    (fun j ↦ (ellisFlatList E).getD (6 + 9 * j.1 + off) 0) (fun j ↦ by
      rw [ellisFlatList_getD_school E j.2 (by omega)]
      rcases hbound with rfl | rfl | rfl
      exacts [(school_triple_bounds _).1, (school_triple_bounds _).2.1,
        (school_triple_bounds _).2.2.1])
    (fun _ _ ↦ le_rfl) k hk

private lemma ellisBudgetMaskNum_poly :
    ComputableInPolyTime (encodeProdList encodeEllis (id : List Bool → List Bool))
      encodeBinaryNat (fun p ↦ ellisBudgetMaskNum p.1 p.2) := by
  let enc := encodeProdList encodeEllis (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit
  have hgd : ComputableInPolyTime (encodeProdList encJ unaryUnit) encodeBinaryNat
      (fun q : ((EllisDecisionInstance × List Bool) × ℕ) × ℕ ↦
        (ellisFlatList q.1.1.1).getD (6 + 9 * q.2 + 8) 0) :=
    ((pfst.comp (pfst.comp pfst)).prodMk psnd).comp (computableInPolyTime_ellisSchoolField 8)
  have hprod : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦
        ∏ i ∈ Finset.range q.1.1.schools.length,
          if i = q.2 then 1 else (ellisFlatList q.1.1).getD (6 + 9 * i + 8) 0) := by
    refine (polyProd_binary ((pfst.comp pfst).comp computableInPolyTime_numSchools_ellis)
      (ComputableInPolyTime.ite (peqU psnd (pfst.comp psnd)) (pconst 1) hgd)
      Polynomial.X fun q k hk ↦ ?_).of_eq fun q ↦ by simp [eq_comm]
    rw [Polynomial.eval_X, length_encodeProdList, length_encodeProdList]
    exact (ellis_range_prod_bin_len_le q.1.1 _ (fun j ↦ (q.1.1.schools[j]).2.2.den)
      (fun j ↦ (school_triple_bounds _).2.2.1) (fun i him ↦ by
        rw [ellisFlatList_getD_school q.1.1 him (by decide)]
        split_ifs <;> [exact (q.1.1.schools[i]).2.2.pos; exact le_rfl]) k hk).trans
      (by omega)
  have hgn : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦
        (ellisFlatList q.1.1).getD (6 + 9 * q.2 + 7) 0) :=
    ((pfst.comp pfst).prodMk psnd).comp (computableInPolyTime_ellisSchoolField 7)
  have hmask : ComputableInPolyTime encJ encodeBool
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦ q.1.2.getD q.2 false) :=
    ((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_list_getD
  refine polySum_binary (pfst.comp computableInPolyTime_numSchools_ellis)
    (ComputableInPolyTime.ite hmask (pbmul hgn hprod) (pconst 0)) Polynomial.X fun p k hk ↦ ?_
  rw [Polynomial.eval_X, length_encodeProdList]
  have hsum_le : (∑ j ∈ Finset.range k,
      if p.2.getD j false then
        (ellisFlatList p.1).getD (6 + 9 * j + 7) 0 *
          ∏ i ∈ Finset.range p.1.schools.length,
            if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 8) 0
      else 0) ≤
      ∏ i ∈ Finset.range p.1.schools.length,
        ((ellisFlatList p.1).getD (6 + 9 * i + 7) 0 +
          (ellisFlatList p.1).getD (6 + 9 * i + 8) 0) :=
    (Finset.sum_le_sum fun j _ ↦ by
      split_ifs <;> [exact le_rfl; exact Nat.zero_le _]).trans (sum_prod_bound_of_add _ _ k hk)
  have hprod_bd : (∏ i ∈ Finset.range p.1.schools.length,
      ((ellisFlatList p.1).getD (6 + 9 * i + 7) 0 +
        (ellisFlatList p.1).getD (6 + 9 * i + 8) 0)) ≤
      ((p.1.schools.flatMap schoolTripleFlat).map (· + 1)).prod := by
    have hbd := prod_finRange_school_le_ellisProd p.1
      (fun j ↦ (p.1.schools[j]).2.2.num.natAbs + (p.1.schools[j]).2.2.den)
      (fun j ↦ (school_triple_bounds _).2.2.2.2) p.1.schools.length
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun i hi ↦ ?_)) hbd
    have him := Finset.mem_range.mp hi
    simp only [him, ↓reduceDIte]
    rw [ellisFlatList_getD_school p.1 him (by decide),
      ellisFlatList_getD_school p.1 him (by decide)]; rfl
  exact (encodeBinaryNat_len_le_of_lt
    (((hsum_le.trans hprod_bd).trans (ellis_flatMap_prod_le p.1)).trans_lt
      (ellisFlatProd_lt_two_pow p.1))).trans (by omega)

private lemma ellisMaskDenProd_pos (E : EllisDecisionInstance) (off : ℕ)
    (hoff : off = 2 ∨ off = 5 ∨ off = 8) :
    (0 : ℝ) < (ellisMaskDenProd E off : ℝ) := by
  rw [Nat.cast_pos, ellisMaskDenProd]; refine Finset.prod_pos fun i hi ↦ ?_
  have him := Finset.mem_range.mp hi; rw [ellisFlatList_getD_school E him (by omega)]
  rcases hoff with rfl | rfl | rfl
  exacts [(E.schools[i]'him).1.pos, (E.schools[i]'him).2.1.pos, (E.schools[i]'him).2.2.pos]

private lemma ellisMaskDenProd_split (E : EllisDecisionInstance) (off : ℕ)
    (j : Fin E.schools.length) :
    (ellisMaskDenProd E off : ℝ) =
      ((ellisFlatList E).getD (6 + 9 * j.1 + off) 0 : ℝ) *
        ∏ i ∈ Finset.range E.schools.length,
          if i = j.1 then 1 else ((ellisFlatList E).getD (6 + 9 * i + off) 0 : ℝ) := by
  rw [ellisMaskDenProd, Nat.cast_prod,
    ← Finset.mul_prod_erase (Finset.range E.schools.length) _ (Finset.mem_range.mpr j.2)]
  congr 1
  rw [← Finset.mul_prod_erase (Finset.range E.schools.length)
    (fun i ↦ if i = j.1 then 1 else ((ellisFlatList E).getD (6 + 9 * i + off) 0 : ℝ))
    (Finset.mem_range.mpr j.2)]
  simp only [↓reduceIte, one_mul]
  exact Finset.prod_congr rfl fun i hi ↦ by simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]

private lemma ellisBudgetMaskNum_eq_sum_mul (E : EllisDecisionInstance) (mask : List Bool)
    (hnon : ∀ s ∈ E.schools, 0 ≤ s.2.2) :
    (ellisBudgetMaskNum E mask : ℝ) =
      (∑ j : Fin E.schools.length with mask.getD j.1 false = true, E.costVec j) *
        (ellisMaskDenProd E 8 : ℝ) := by
  rw [ellisBudgetMaskNum, Nat.cast_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_filter]
  rw [← Finset.sum_coe_sort (Finset.range E.schools.length)]
  symm
  refine Finset.sum_bij (fun (j : Fin E.schools.length) _ ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg Subtype.val h))
    (fun (x : ↥(Finset.range E.schools.length)) _ ↦
      ⟨⟨x.1, Finset.mem_range.mp x.2⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ ?_
  symm; dsimp only
  by_cases hm : mask.getD j.1 false = true
  · simp only [hm, ↓reduceIte, Nat.cast_mul, Nat.cast_prod]
    have hgj : E.costVec j =
        ((ellisFlatList E).getD (6 + 9 * j.1 + 7) 0 : ℝ) /
          ((ellisFlatList E).getD (6 + 9 * j.1 + 8) 0 : ℝ) := by
      rw [EllisDecisionInstance.costVec_def, ellisFlatList_getD_school E j.2 (by decide),
        ellisFlatList_getD_school E j.2 (by decide)]
      exact rat_real_eq_div (hnon _ (List.getElem_mem j.2))
    have hden_ne : ((ellisFlatList E).getD (6 + 9 * j.1 + 8) 0 : ℝ) ≠ 0 := by
      rw [ellisFlatList_getD_school E j.2 (by decide)]
      exact_mod_cast (E.schools[j]).2.2.pos.ne'
    have hcast_prod : (∏ i ∈ Finset.range E.schools.length,
        ((if i = j.1 then 1 else (ellisFlatList E).getD (6 + 9 * i + 8) 0 : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range E.schools.length,
          if i = j.1 then 1 else ((ellisFlatList E).getD (6 + 9 * i + 8) 0 : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hcast_prod, hgj, ellisMaskDenProd_split E 8 j]; field_simp [hden_ne]
  · have hmf : mask.getD j.1 false = false := Bool.eq_false_iff.mpr hm
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]

/-- Unconditional `InP` membership for `{E | IsStrictEllisMarket E}`. -/
theorem isStrictEllisMarket_inP : InP encodeEllis {E | IsStrictEllisMarket E} := by
  have hBPos := (pbeq (computableInPolyTime_ellisField 0) (pconst 0)).and
    (pblt (pconst 0) (computableInPolyTime_ellisField 1))
  have hVPos := (pbeq (computableInPolyTime_ellisField 3) (pconst 0)).and
    (pblt (pconst 0) (computableInPolyTime_ellisField 4))
  have htn := computableInPolyTime_ellisSchoolField 1
  have htd := computableInPolyTime_ellisSchoolField 2
  have hfs := computableInPolyTime_ellisSchoolField 3
  have hfn := computableInPolyTime_ellisSchoolField 4
  have hfd := computableInPolyTime_ellisSchoolField 5
  have hgs := computableInPolyTime_ellisSchoolField 6
  have hgn := computableInPolyTime_ellisSchoolField 7
  have hgd := computableInPolyTime_ellisSchoolField 8
  have hSchoolPos := computableInPolyTime_numSchools_ellis.forall_lt <|
    (((pbeq (computableInPolyTime_ellisSchoolField 0) (pconst 0)).and
        (pblt (pconst 0) htn)).and
      (((pbeq hfs (pconst 0)).and (pblt (pconst 0) hfn)).and (pble hfn hfd))).and
    (((pbeq hgs (pconst 0)).and (pblt (pconst 0) hgn)).and
      (pble (pbmul hgn (pfst.comp (computableInPolyTime_ellisField 2)))
        (pbmul (pfst.comp (computableInPolyTime_ellisField 1)) hgd)))
  have hPairs := (computableInPolyTime_numSchools_ellis.prodMk (pconst 1) |>.comp
      computableInPolyTime_sub_unary).forall_lt
    (pble
      (pbmul htn ((pfst.prodMk (psnd.comp computableInPolyTime_succ_unary)).comp htd))
      (pbmul ((pfst.prodMk (psnd.comp computableInPolyTime_succ_unary)).comp htn) htd))
  have hAllMask : ComputableInPolyTime encodeEllis (id : List Bool → List Bool)
      (fun E ↦ List.replicate E.schools.length true) :=
    (computableInPolyTime_numSchools_ellis.prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  have hSumAll := ((computableInPolyTime_id encodeEllis).prodMk hAllMask).comp
    ellisBudgetMaskNum_poly
  have hSumGt := pblt
    (pbmul (computableInPolyTime_ellisField 1) (ellisMaskDenProd_poly 8 (Or.inr (Or.inr rfl))))
    (pbmul (computableInPolyTime_ellisField 2) hSumAll)
  let d : EllisDecisionInstance → Bool := fun E ↦
    (decide ((ellisFlatList E).getD 0 0 = 0) && decide (0 < (ellisFlatList E).getD 1 0)) &&
    (decide ((ellisFlatList E).getD 3 0 = 0) && decide (0 < (ellisFlatList E).getD 4 0)) &&
    ((List.range E.schools.length).all fun j ↦
      ((decide ((ellisFlatList E).getD (6 + 9 * j + 0) 0 = 0) &&
          decide (0 < (ellisFlatList E).getD (6 + 9 * j + 1) 0)) &&
        ((decide ((ellisFlatList E).getD (6 + 9 * j + 3) 0 = 0) &&
          decide (0 < (ellisFlatList E).getD (6 + 9 * j + 4) 0)) &&
          decide ((ellisFlatList E).getD (6 + 9 * j + 4) 0 ≤
            (ellisFlatList E).getD (6 + 9 * j + 5) 0))) &&
      ((decide ((ellisFlatList E).getD (6 + 9 * j + 6) 0 = 0) &&
          decide (0 < (ellisFlatList E).getD (6 + 9 * j + 7) 0)) &&
        decide ((ellisFlatList E).getD (6 + 9 * j + 7) 0 * (ellisFlatList E).getD 2 0 ≤
          (ellisFlatList E).getD 1 0 * (ellisFlatList E).getD (6 + 9 * j + 8) 0))) &&
    ((List.range (E.schools.length - 1)).all fun j ↦
      decide ((ellisFlatList E).getD (6 + 9 * j + 1) 0 *
        (ellisFlatList E).getD (6 + 9 * (j + 1) + 2) 0 ≤
        (ellisFlatList E).getD (6 + 9 * (j + 1) + 1) 0 *
        (ellisFlatList E).getD (6 + 9 * j + 2) 0)) &&
    decide ((ellisFlatList E).getD 1 0 * ellisMaskDenProd E 8 <
      (ellisFlatList E).getD 2 0 * ellisBudgetMaskNum E (List.replicate E.schools.length true))
  refine inP_iff.mpr ⟨d, fun E ↦ ?_,
    ((((hBPos.and hVPos).and hSchoolPos).and hPairs).and hSumGt)⟩
  simp only [Set.mem_ofPred_eq, d, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, isStrictEllisMarket_iff]
  have hb_iff : ((ellisFlatList E).getD 0 0 = 0 ∧ 0 < (ellisFlatList E).getD 1 0) ↔
      0 < E.budget := by
    rw [ellisFlatList_getD_budget E (k := 0) (by decide),
      ellisFlatList_getD_budget E (k := 1) (by decide)]
    exact (rat_pos_iff_sign_zero_num_pos E.budget).symm
  have hv_iff : ((ellisFlatList E).getD 3 0 = 0 ∧ 0 < (ellisFlatList E).getD 4 0) ↔
      0 < E.targetVal := by
    rw [ellisFlatList_getD_targetVal E (k := 0) (by decide),
      ellisFlatList_getD_targetVal E (k := 1) (by decide)]
    exact (rat_pos_iff_sign_zero_num_pos E.targetVal).symm
  have hschool_iff (hB : 0 < E.budget) : (∀ j < E.schools.length,
      (((ellisFlatList E).getD (6 + 9 * j + 0) 0 = 0 ∧
          0 < (ellisFlatList E).getD (6 + 9 * j + 1) 0) ∧
        ((ellisFlatList E).getD (6 + 9 * j + 3) 0 = 0 ∧
          0 < (ellisFlatList E).getD (6 + 9 * j + 4) 0) ∧
          (ellisFlatList E).getD (6 + 9 * j + 4) 0 ≤
            (ellisFlatList E).getD (6 + 9 * j + 5) 0) ∧
      ((ellisFlatList E).getD (6 + 9 * j + 6) 0 = 0 ∧
          0 < (ellisFlatList E).getD (6 + 9 * j + 7) 0) ∧
        (ellisFlatList E).getD (6 + 9 * j + 7) 0 * (ellisFlatList E).getD 2 0 ≤
          (ellisFlatList E).getD 1 0 * (ellisFlatList E).getD (6 + 9 * j + 8) 0) ↔
      ∀ s ∈ E.schools, 0 < s.1 ∧ 0 < s.2.1 ∧ s.2.1 ≤ 1 ∧ 0 < s.2.2 ∧ s.2.2 ≤ E.budget := by
    constructor
    · intro hs s hm; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm; have h := hs j hj
      rw [ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_budget E (k := 2) (by decide),
        ellisFlatList_getD_budget E (k := 1) (by decide)] at h
      have ht := (rat_pos_iff_sign_zero_num_pos _).mpr h.1.1
      have hfpos := (rat_pos_iff_sign_zero_num_pos _).mpr h.1.2.1
      have hgpos := (rat_pos_iff_sign_zero_num_pos _).mpr h.2.1
      refine ⟨ht, hfpos, (rat_le_one_of_nonneg hfpos.le).mpr h.1.2.2, hgpos, ?_⟩
      rw [rat_eq_nat_div hgpos.le, rat_eq_nat_div hB.le,
        div_le_div_iff₀ (by exact_mod_cast (E.schools[j]'hj).2.2.pos)
          (by exact_mod_cast E.budget.pos)]
      exact_mod_cast h.2.2
    · intro hs j hj; have hsj := hs (E.schools[j]'hj) (List.getElem_mem hj)
      rw [ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_budget E (k := 2) (by decide),
        ellisFlatList_getD_budget E (k := 1) (by decide)]
      refine ⟨⟨(rat_pos_iff_sign_zero_num_pos _).mp hsj.1,
          (rat_pos_iff_sign_zero_num_pos _).mp hsj.2.1,
          (rat_le_one_of_nonneg hsj.2.1.le).mp hsj.2.2.1⟩,
        (rat_pos_iff_sign_zero_num_pos _).mp hsj.2.2.2.1, ?_⟩
      have hle := hsj.2.2.2.2
      rw [rat_eq_nat_div hsj.2.2.2.1.le, rat_eq_nat_div hB.le,
        div_le_div_iff₀ (by exact_mod_cast (E.schools[j]'hj).2.2.pos)
          (by exact_mod_cast E.budget.pos)] at hle
      exact_mod_cast hle
  have hpair_iff (hS : ∀ s ∈ E.schools, 0 ≤ s.1) :
      (∀ j < E.schools.length - 1,
        (ellisFlatList E).getD (6 + 9 * j + 1) 0 *
          (ellisFlatList E).getD (6 + 9 * (j + 1) + 2) 0 ≤
          (ellisFlatList E).getD (6 + 9 * (j + 1) + 1) 0 *
          (ellisFlatList E).getD (6 + 9 * j + 2) 0) ↔
        (E.schools.map Prod.fst).Pairwise (· ≤ ·) := by
    have hadj (k : ℕ) (hk : k < E.schools.length - 1) :
        ((ellisFlatList E).getD (6 + 9 * k + 1) 0 *
          (ellisFlatList E).getD (6 + 9 * (k + 1) + 2) 0 ≤
          (ellisFlatList E).getD (6 + 9 * (k + 1) + 1) 0 *
          (ellisFlatList E).getD (6 + 9 * k + 2) 0) ↔
          (E.schools[k]'(by omega)).1 ≤ (E.schools[k + 1]'(by omega)).1 := by
      rw [ellisFlatList_getD_school E (by omega) (by decide),
        ellisFlatList_getD_school E (by omega) (by decide),
        ellisFlatList_getD_school E (by omega) (by decide),
        ellisFlatList_getD_school E (by omega) (by decide)]
      have hk0 := rat_eq_nat_div (hS _ (List.getElem_mem (by omega : k < E.schools.length)))
      have hk1 := rat_eq_nat_div (hS _ (List.getElem_mem (by omega : k + 1 < E.schools.length)))
      conv_rhs => lhs; rw [hk0]
      conv_rhs => rhs; rw [hk1]
      rw [div_le_div_iff₀ (by exact_mod_cast (E.schools[k]'(by omega)).1.pos)
          (by exact_mod_cast (E.schools[k + 1]'(by omega)).1.pos)]
      norm_cast
    constructor
    · intro hp; rw [List.pairwise_iff_getElem]; intro a b ha hb hab
      have hchain : ∀ d a' (ha' : a' + d < E.schools.length),
          (E.schools[a']'(by omega)).1 ≤ (E.schools[a' + d]'ha').1 := fun d ↦ by
        induction d with
        | zero => intro a' _; rfl
        | succ d ih =>
          intro a' ha'
          exact (ih a' (by omega)).trans ((hadj (a' + d) (by omega)).mp (hp _ (by omega)))
      obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
      simp only [List.getElem_map]; exact hchain d a (by simp only [List.length_map] at hb; omega)
    · intro hPair k hk
      have hle := (List.pairwise_iff_getElem.mp hPair) k (k + 1) (by simp; omega)
        (by simp; omega) (by omega)
      simp only [List.getElem_map] at hle; exact (hadj k hk).mpr hle
  have hsum_iff (hB : 0 ≤ E.budget) (hS : ∀ s ∈ E.schools, 0 ≤ s.2.2) :
      ((ellisFlatList E).getD 1 0 * ellisMaskDenProd E 8 <
        (ellisFlatList E).getD 2 0 * ellisBudgetMaskNum E (List.replicate E.schools.length true)) ↔
        E.budget < (E.schools.map (fun s ↦ s.2.2)).sum := by
    have hsum_r : ((E.schools.map (fun s ↦ s.2.2)).sum : ℝ) =
        ∑ j : Fin E.schools.length with
          (List.replicate E.schools.length true).getD j.1 false = true, E.costVec j := by
      have hflt : Finset.univ.filter (fun j : Fin E.schools.length ↦
          (List.replicate E.schools.length true).getD j.1 false = true) = Finset.univ := by
        ext j; simp [List.getD_eq_getElem?_getD]
      rw [hflt, ← List.sum_ofFn]
      refine congrArg List.sum (List.ext_getElem (by simp) fun j hj _ ↦ ?_)
      simp [EllisDecisionInstance.costVec_def]
    have hB_r : (E.budget : ℝ) =
        ((ellisFlatList E).getD 1 0 : ℝ) / ((ellisFlatList E).getD 2 0 : ℝ) := by
      rw [ellisFlatList_getD_budget E (k := 1) (by decide),
        ellisFlatList_getD_budget E (k := 2) (by decide)]
      exact rat_real_eq_div hB
    have hden_pos : (0 : ℝ) < ((ellisFlatList E).getD 2 0 : ℝ) := by
      rw [ellisFlatList_getD_budget E (k := 2) (by decide)]; exact_mod_cast E.budget.pos
    have hGD_pos := ellisMaskDenProd_pos E 8 (Or.inr (Or.inr rfl))
    have hmul := ellisBudgetMaskNum_eq_sum_mul E (List.replicate E.schools.length true) hS
    rw [← hsum_r] at hmul
    rw [← Rat.cast_lt (K := ℝ), hB_r, div_lt_iff₀ hden_pos, Rat.cast_list_sum, List.map_map]
    have hmap : E.schools.map ((Rat.cast : ℚ → ℝ) ∘ fun s ↦ s.2.2) =
        E.schools.map (fun s ↦ (s.2.2 : ℝ)) := rfl
    rw [hmap, ← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, hmul,
      show ((ellisFlatList E).getD 1 0 : ℝ) * (ellisMaskDenProd E 8 : ℝ) =
        (ellisMaskDenProd E 8 : ℝ) * ((ellisFlatList E).getD 1 0 : ℝ) by ring,
      show ((ellisFlatList E).getD 2 0 : ℝ) *
          ((E.schools.map (fun s ↦ (s.2.2 : ℝ))).sum * (ellisMaskDenProd E 8 : ℝ)) =
        (ellisMaskDenProd E 8 : ℝ) *
          ((E.schools.map (fun s ↦ (s.2.2 : ℝ))).sum * ((ellisFlatList E).getD 2 0 : ℝ)) by ring,
      mul_lt_mul_iff_right₀ hGD_pos]
  constructor
  · rintro ⟨hB, hV, hS, hSum, hPair⟩
    refine ⟨⟨⟨⟨hb_iff.mpr hB, hv_iff.mpr hV⟩, (hschool_iff hB).mpr hS⟩,
      (hpair_iff fun s hm ↦ (hS s hm).1.le).mpr hPair⟩,
      (hsum_iff hB.le fun s hm ↦ (hS s hm).2.2.2.1.le).mpr hSum⟩
  · rintro ⟨⟨⟨⟨hb, hv⟩, hs⟩, hp⟩, hg⟩
    have hB := hb_iff.mp hb
    have hV := hv_iff.mp hv
    have hS := (hschool_iff hB).mp hs
    exact ⟨hB, hV, hS, (hsum_iff hB.le fun s hm ↦ (hS s hm).2.2.2.1.le).mp hg,
      (hpair_iff fun s hm ↦ (hS s hm).1.le).mp hp⟩

private def ellisBeforeCond (E : EllisDecisionInstance) (mask : List Bool) (j i : ℕ) : Bool :=
  let L := ellisFlatList E
  decide (i ≠ j) && mask.getD i false &&
    (decide (L.getD (6 + 9 * j + 1) 0 * L.getD (6 + 9 * i + 2) 0 <
        L.getD (6 + 9 * i + 1) 0 * L.getD (6 + 9 * j + 2) 0) ||
      (decide (L.getD (6 + 9 * j + 1) 0 * L.getD (6 + 9 * i + 2) 0 =
          L.getD (6 + 9 * i + 1) 0 * L.getD (6 + 9 * j + 2) 0) &&
        decide (j < i)))

private def ellisValMaskNum (E : EllisDecisionInstance) (mask : List Bool) : ℕ :=
  ∑ j ∈ Finset.range E.schools.length,
    if mask.getD j false then
      (min ((ellisFlatList E).getD (6 + 9 * j + 4) 0)
          ((ellisFlatList E).getD (6 + 9 * j + 5) 0)) *
        ((ellisFlatList E).getD (6 + 9 * j + 1) 0 *
          ∏ i ∈ Finset.range E.schools.length,
            if i = j then 1 else (ellisFlatList E).getD (6 + 9 * i + 2) 0) *
        ∏ i ∈ Finset.range E.schools.length,
          if i = j then 1
          else if ellisBeforeCond E mask j i
          then (ellisFlatList E).getD (6 + 9 * i + 5) 0 -
            (ellisFlatList E).getD (6 + 9 * i + 4) 0
          else (ellisFlatList E).getD (6 + 9 * i + 5) 0
    else 0

private lemma ellisValMaskNum_poly :
    ComputableInPolyTime (encodeProdList encodeEllis (id : List Bool → List Bool))
      encodeBinaryNat (fun p ↦ ellisValMaskNum p.1 p.2) := by
  let enc := encodeProdList encodeEllis (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit
  let encJI := encodeProdList encJ unaryUnit
  have hE_ij : ComputableInPolyTime encJI encodeEllis (fun q ↦ q.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hM_ij : ComputableInPolyTime encJI (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hj_ij : ComputableInPolyTime encJI unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hi_ij : ComputableInPolyTime encJI unaryUnit (fun q ↦ q.2) := psnd
  have hschool (off : ℕ) {idxFn : _ → ℕ} (idx : ComputableInPolyTime encJI unaryUnit idxFn) :=
    (hE_ij.prodMk idx).comp (computableInPolyTime_ellisSchoolField off)
  have htd_i := hschool 2 hi_ij; have htn_i := hschool 1 hi_ij
  have htd_j := hschool 2 hj_ij; have htn_j := hschool 1 hj_ij
  have hfn_i := hschool 4 hi_ij; have hfd_i := hschool 5 hi_ij
  have hprodTD : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦
        ∏ i ∈ Finset.range q.1.1.schools.length,
          if i = q.2 then 1 else (ellisFlatList q.1.1).getD (6 + 9 * i + 2) 0) := by
    have hfac : ComputableInPolyTime encJI encodeBinaryNat
        (fun q : ((EllisDecisionInstance × List Bool) × ℕ) × ℕ ↦
          if q.2 = q.1.2 then 1 else (ellisFlatList q.1.1.1).getD (6 + 9 * q.2 + 2) 0) :=
      (ComputableInPolyTime.ite (peqU hi_ij hj_ij) (pconst 1) htd_i).of_eq fun _ ↦ by
        simp only [Function.comp_apply, decide_eq_true_eq]
    refine polyProd_binary ((pfst.comp pfst).comp computableInPolyTime_numSchools_ellis)
      hfac Polynomial.X fun q k hk ↦ ?_
    rw [Polynomial.eval_X, length_encodeProdList, length_encodeProdList]
    exact (ellis_range_prod_bin_len_le q.1.1 _ (fun j ↦ (q.1.1.schools[j]).1.den)
      (fun j ↦ (school_triple_bounds _).1) (fun i him ↦ by
        dsimp only
        rw [ellisFlatList_getD_school q.1.1 him (by decide)]
        split_ifs <;> [exact (q.1.1.schools[i]).1.pos; exact le_rfl]) k hk).trans (by omega)
  have hcondF : ComputableInPolyTime encJI encodeBool
      (fun q ↦ ellisBeforeCond q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    (((peqU hi_ij hj_ij).not.and ((hM_ij.prodMk hi_ij).comp computableInPolyTime_list_getD)).and
      ((pblt (pbmul htn_j htd_i) (pbmul htn_i htd_j)).or
        ((pbeq (pbmul htn_j htd_i) (pbmul htn_i htd_j)).and (pltu hj_ij hi_ij)))).of_eq
      fun _ ↦ rfl
  have hprodF : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦
        ∏ i ∈ Finset.range q.1.1.schools.length,
          if i = q.2 then 1
          else if ellisBeforeCond q.1.1 q.1.2 q.2 i
          then (ellisFlatList q.1.1).getD (6 + 9 * i + 5) 0 -
            (ellisFlatList q.1.1).getD (6 + 9 * i + 4) 0
          else (ellisFlatList q.1.1).getD (6 + 9 * i + 5) 0) := by
    have hfac : ComputableInPolyTime encJI encodeBinaryNat
        (fun q : ((EllisDecisionInstance × List Bool) × ℕ) × ℕ ↦
          if q.2 = q.1.2 then 1
          else if ellisBeforeCond q.1.1.1 q.1.1.2 q.1.2 q.2
          then (ellisFlatList q.1.1.1).getD (6 + 9 * q.2 + 5) 0 -
            (ellisFlatList q.1.1.1).getD (6 + 9 * q.2 + 4) 0
          else (ellisFlatList q.1.1.1).getD (6 + 9 * q.2 + 5) 0) :=
      (ComputableInPolyTime.ite (peqU hi_ij hj_ij) (pconst 1)
        (ComputableInPolyTime.ite hcondF (pbsub hfd_i hfn_i) hfd_i)).of_eq fun _ ↦ by
          simp only [Function.comp_apply, decide_eq_true_eq]
    refine polyProd_binary ((pfst.comp pfst).comp computableInPolyTime_numSchools_ellis)
      hfac Polynomial.X fun q k hk ↦ ?_
    rw [Polynomial.eval_X, length_encodeProdList, length_encodeProdList]
    exact (ellis_range_prod_bin_len_le q.1.1 _ (fun j ↦ (q.1.1.schools[j]).2.1.den)
      (fun j ↦ (school_triple_bounds _).2.1) (fun i him ↦ by
        dsimp only
        rw [ellisFlatList_getD_school q.1.1 him (by decide)]
        split_ifs
        · exact (q.1.1.schools[i]).2.1.pos
        · exact Nat.sub_le _ _
        · exact le_rfl) k hk).trans (by omega)
  have hfnJ : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦
        (ellisFlatList q.1.1).getD (6 + 9 * q.2 + 4) 0) :=
    ((pfst.comp pfst).prodMk psnd).comp (computableInPolyTime_ellisSchoolField 4)
  have hfdJ : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦
        (ellisFlatList q.1.1).getD (6 + 9 * q.2 + 5) 0) :=
    ((pfst.comp pfst).prodMk psnd).comp (computableInPolyTime_ellisSchoolField 5)
  have htnJ : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦
        (ellisFlatList q.1.1).getD (6 + 9 * q.2 + 1) 0) :=
    ((pfst.comp pfst).prodMk psnd).comp (computableInPolyTime_ellisSchoolField 1)
  have hminF : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦
        min ((ellisFlatList q.1.1).getD (6 + 9 * q.2 + 4) 0)
          ((ellisFlatList q.1.1).getD (6 + 9 * q.2 + 5) 0)) :=
    (ComputableInPolyTime.ite (pble hfnJ hfdJ) hfnJ hfdJ).of_eq fun q ↦ by
      by_cases h : (ellisFlatList q.1.1).getD (6 + 9 * q.2 + 4) 0 ≤
          (ellisFlatList q.1.1).getD (6 + 9 * q.2 + 5) 0
      · simp only [decide_eq_true_eq, h, ↓reduceIte, min_eq_left]
      · simp only [decide_eq_true_eq, h, ↓reduceIte, min_eq_right (not_le.mp h).le]
  have hmaskJ : ComputableInPolyTime encJ encodeBool
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦ q.1.2.getD q.2 false) :=
    ((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_list_getD
  have hterm : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (EllisDecisionInstance × List Bool) × ℕ ↦
        if q.1.2.getD q.2 false then
          min ((ellisFlatList q.1.1).getD (6 + 9 * q.2 + 4) 0)
              ((ellisFlatList q.1.1).getD (6 + 9 * q.2 + 5) 0) *
            ((ellisFlatList q.1.1).getD (6 + 9 * q.2 + 1) 0 *
              ∏ i ∈ Finset.range q.1.1.schools.length,
                if i = q.2 then 1 else (ellisFlatList q.1.1).getD (6 + 9 * i + 2) 0) *
            ∏ i ∈ Finset.range q.1.1.schools.length,
              if i = q.2 then 1
              else if ellisBeforeCond q.1.1 q.1.2 q.2 i then
                (ellisFlatList q.1.1).getD (6 + 9 * i + 5) 0 -
                  (ellisFlatList q.1.1).getD (6 + 9 * i + 4) 0
              else (ellisFlatList q.1.1).getD (6 + 9 * i + 5) 0
        else 0) :=
    (ComputableInPolyTime.ite hmaskJ (pbmul (pbmul hminF (pbmul htnJ hprodTD)) hprodF)
      (pconst 0)).of_eq fun _ ↦ rfl
  refine (polySum_binary (pfst.comp computableInPolyTime_numSchools_ellis) hterm
    Polynomial.X fun p k hk ↦ ?_).of_eq fun _ ↦ rfl
  rw [Polynomial.eval_X, length_encodeProdList]
  dsimp only
  have hterm_le : ∀ j < p.1.schools.length,
      (if p.2.getD j false then
        min ((ellisFlatList p.1).getD (6 + 9 * j + 4) 0)
            ((ellisFlatList p.1).getD (6 + 9 * j + 5) 0) *
          ((ellisFlatList p.1).getD (6 + 9 * j + 1) 0 *
            ∏ i ∈ Finset.range p.1.schools.length,
              if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 2) 0) *
          ∏ i ∈ Finset.range p.1.schools.length,
            if i = j then 1
            else if ellisBeforeCond p.1 p.2 j i then
              (ellisFlatList p.1).getD (6 + 9 * i + 5) 0 -
                (ellisFlatList p.1).getD (6 + 9 * i + 4) 0
            else (ellisFlatList p.1).getD (6 + 9 * i + 5) 0
      else 0) ≤
      ellisMaskDenProd p.1 5 * ((ellisFlatList p.1).getD (6 + 9 * j + 1) 0 *
        ∏ i ∈ Finset.range p.1.schools.length,
          if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 2) 0) := by
    intro j hj
    by_cases hmj : p.2.getD j false = true
    · simp only [hmj, ↓reduceIte]
      have hmin_le : min ((ellisFlatList p.1).getD (6 + 9 * j + 4) 0)
          ((ellisFlatList p.1).getD (6 + 9 * j + 5) 0) ≤
          (ellisFlatList p.1).getD (6 + 9 * j + 5) 0 := min_le_right _ _
      have hprod_le : (∏ i ∈ Finset.range p.1.schools.length,
          if i = j then 1
          else if ellisBeforeCond p.1 p.2 j i then
            (ellisFlatList p.1).getD (6 + 9 * i + 5) 0 - (ellisFlatList p.1).getD (6 + 9 * i + 4) 0
          else (ellisFlatList p.1).getD (6 + 9 * i + 5) 0) ≤
          ∏ i ∈ Finset.range p.1.schools.length,
            if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 5) 0 :=
        Finset.prod_le_prod fun i _ ↦ by
          split_ifs <;> first | exact le_rfl | exact Nat.sub_le _ _
      have hsplit5 : min ((ellisFlatList p.1).getD (6 + 9 * j + 4) 0)
            ((ellisFlatList p.1).getD (6 + 9 * j + 5) 0) *
          (∏ i ∈ Finset.range p.1.schools.length,
            if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 5) 0) ≤
          ellisMaskDenProd p.1 5 := by
        rw [ellisMaskDenProd,
          ← Finset.mul_prod_erase (Finset.range p.1.schools.length)
            (fun i ↦ (ellisFlatList p.1).getD (6 + 9 * i + 5) 0) (Finset.mem_range.mpr hj),
          ← Finset.mul_prod_erase (Finset.range p.1.schools.length)
            (fun i ↦ if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 5) 0)
            (Finset.mem_range.mpr hj)]
        simp only [↓reduceIte, one_mul]
        refine Nat.mul_le_mul hmin_le (le_of_eq (Finset.prod_congr rfl fun i hi ↦ ?_))
        simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
      have h1 := Nat.mul_le_mul_left
        (min ((ellisFlatList p.1).getD (6 + 9 * j + 4) 0)
            ((ellisFlatList p.1).getD (6 + 9 * j + 5) 0) *
          ((ellisFlatList p.1).getD (6 + 9 * j + 1) 0 *
            ∏ i ∈ Finset.range p.1.schools.length,
              if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 2) 0))
        hprod_le
      have h2 := Nat.mul_le_mul_right
        ((ellisFlatList p.1).getD (6 + 9 * j + 1) 0 *
          ∏ i ∈ Finset.range p.1.schools.length,
            if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 2) 0)
        hsplit5
      exact h1.trans ((le_of_eq (by ring)).trans h2)
    · have hmf : p.2.getD j false = false := Bool.eq_false_iff.mpr hmj
      simp only [hmf, Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
  have hsum_le : (∑ j ∈ Finset.range k,
      if p.2.getD j false then
        min ((ellisFlatList p.1).getD (6 + 9 * j + 4) 0)
            ((ellisFlatList p.1).getD (6 + 9 * j + 5) 0) *
          ((ellisFlatList p.1).getD (6 + 9 * j + 1) 0 *
            ∏ i ∈ Finset.range p.1.schools.length,
              if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 2) 0) *
          ∏ i ∈ Finset.range p.1.schools.length,
            if i = j then 1
            else if ellisBeforeCond p.1 p.2 j i then
              (ellisFlatList p.1).getD (6 + 9 * i + 5) 0 -
                (ellisFlatList p.1).getD (6 + 9 * i + 4) 0
            else (ellisFlatList p.1).getD (6 + 9 * i + 5) 0
      else 0) ≤ ellisMaskDenProd p.1 5 *
      ∏ i ∈ Finset.range p.1.schools.length,
        ((ellisFlatList p.1).getD (6 + 9 * i + 1) 0 +
          (ellisFlatList p.1).getD (6 + 9 * i + 2) 0) := by
    calc (∑ j ∈ Finset.range k, _)
        ≤ ∑ j ∈ Finset.range k, ellisMaskDenProd p.1 5 *
            ((ellisFlatList p.1).getD (6 + 9 * j + 1) 0 *
              ∏ i ∈ Finset.range p.1.schools.length,
                if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 2) 0) :=
          Finset.sum_le_sum fun j hj ↦ hterm_le j ((Finset.mem_range.mp hj).trans_le hk)
      _ = ellisMaskDenProd p.1 5 * ∑ j ∈ Finset.range k,
            (ellisFlatList p.1).getD (6 + 9 * j + 1) 0 *
              ∏ i ∈ Finset.range p.1.schools.length,
                if i = j then 1 else (ellisFlatList p.1).getD (6 + 9 * i + 2) 0 := by
          rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_prod_bound_of_add _ _ k hk)
  have hprod_bd : ellisMaskDenProd p.1 5 *
      ∏ i ∈ Finset.range p.1.schools.length,
        ((ellisFlatList p.1).getD (6 + 9 * i + 1) 0 +
          (ellisFlatList p.1).getD (6 + 9 * i + 2) 0) ≤
      ((p.1.schools.flatMap schoolTripleFlat).map (· + 1)).prod := by
    rw [ellisMaskDenProd, ← Finset.prod_mul_distrib]
    have hbd := prod_finRange_school_le_ellisProd p.1
      (fun j ↦ ((p.1.schools[j]).1.num.natAbs + (p.1.schools[j]).1.den) *
        (p.1.schools[j]).2.1.den)
      (fun j ↦ (school_triple_bounds _).2.2.2.1) p.1.schools.length
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun i hi ↦ ?_)) hbd
    have him := Finset.mem_range.mp hi
    simp only [him, ↓reduceDIte]
    rw [ellisFlatList_getD_school p.1 him (by decide),
      ellisFlatList_getD_school p.1 him (by decide), ellisFlatList_getD_school p.1 him (by decide),
      schoolTripleFlat_def]
    simp only [ratFlat_def, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, Fin.getElem_fin]
    ring
  exact (encodeBinaryNat_len_le_of_lt
    (((hsum_le.trans hprod_bd).trans (ellis_flatMap_prod_le p.1)).trans_lt
      (ellisFlatProd_lt_two_pow p.1))).trans (by omega)

private lemma ellisValMaskNum_eq_val_mul (E : EllisDecisionInstance) (mask : List Bool)
    (hnon : ∀ s ∈ E.schools, 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ s.2.1 ≤ 1) :
    (ellisValMaskNum E mask : ℝ) =
      portfolioVal 0 E.utilVec E.probVec
        (Finset.univ.filter fun j : Fin E.schools.length ↦ mask.getD j.1 false = true) *
        ((ellisMaskDenProd E 5 : ℝ) * (ellisMaskDenProd E 2 : ℝ)) := by
  let S : Finset (Fin E.schools.length) :=
    Finset.univ.filter fun j : Fin E.schools.length ↦ mask.getD j.1 false = true
  rw [portfolioVal_def, zero_mul, zero_add, Finset.sum_mul, ellisValMaskNum, Nat.cast_sum]
  conv_rhs => rw [Finset.sum_filter]
  rw [← Finset.sum_coe_sort (Finset.range E.schools.length)]
  symm
  refine Finset.sum_bij (fun (j : Fin E.schools.length) _ ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg Subtype.val h))
    (fun (x : ↥(Finset.range E.schools.length)) _ ↦
      ⟨⟨x.1, Finset.mem_range.mp x.2⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ ?_
  symm; dsimp only
  by_cases hm : mask.getD j.1 false = true
  · simp only [hm, ↓reduceIte, Nat.cast_mul, Nat.cast_prod]
    have hfj_le : (ellisFlatList E).getD (6 + 9 * j.1 + 4) 0 ≤
        (ellisFlatList E).getD (6 + 9 * j.1 + 5) 0 := by
      rw [ellisFlatList_getD_school E j.2 (by decide), ellisFlatList_getD_school E j.2 (by decide)]
      exact (rat_le_one_of_nonneg (hnon _ (List.getElem_mem j.2)).2.1).mp
        (hnon _ (List.getElem_mem j.2)).2.2
    rw [min_eq_left hfj_le]
    have hfj : E.probVec j =
        ((ellisFlatList E).getD (6 + 9 * j.1 + 4) 0 : ℝ) /
          ((ellisFlatList E).getD (6 + 9 * j.1 + 5) 0 : ℝ) := by
      rw [EllisDecisionInstance.probVec_def, ellisFlatList_getD_school E j.2 (by decide),
        ellisFlatList_getD_school E j.2 (by decide)]
      exact rat_real_eq_div (hnon _ (List.getElem_mem j.2)).2.1
    have htj : E.utilVec j =
        ((ellisFlatList E).getD (6 + 9 * j.1 + 1) 0 : ℝ) /
          ((ellisFlatList E).getD (6 + 9 * j.1 + 2) 0 : ℝ) := by
      rw [EllisDecisionInstance.utilVec_def, ellisFlatList_getD_school E j.2 (by decide),
        ellisFlatList_getD_school E j.2 (by decide)]
      exact rat_real_eq_div (hnon _ (List.getElem_mem j.2)).1
    have hfdj_ne : ((ellisFlatList E).getD (6 + 9 * j.1 + 5) 0 : ℝ) ≠ 0 := by
      rw [ellisFlatList_getD_school E j.2 (by decide)]
      exact_mod_cast (E.schools[j]).2.1.pos.ne'
    have htdj_ne : ((ellisFlatList E).getD (6 + 9 * j.1 + 2) 0 : ℝ) ≠ 0 := by
      rw [ellisFlatList_getD_school E j.2 (by decide)]
      exact_mod_cast (E.schools[j]).1.pos.ne'
    let P (i : Fin E.schools.length) : Prop := E.utilVec j < E.utilVec i ∨
      (E.utilVec j = E.utilVec i ∧ j < i)
    have hP_iff (i : ℕ) (hi : i < E.schools.length) :
        ellisBeforeCond E mask j.1 i = true ↔ (⟨i, hi⟩ ∈ S.filter P) := by
      simp only [ellisBeforeCond, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Finset.mem_filter, S, Finset.mem_univ, true_and, P]
      rw [ellisFlatList_getD_school E j.2 (by decide), ellisFlatList_getD_school E j.2 (by decide),
        ellisFlatList_getD_school E hi (by decide), ellisFlatList_getD_school E hi (by decide),
        schoolTripleFlat_getD_1, schoolTripleFlat_getD_2,
        schoolTripleFlat_getD_1, schoolTripleFlat_getD_2]
      have hti : E.utilVec ⟨i, hi⟩ =
          ((E.schools[i]'hi).1.num.natAbs : ℝ) / ((E.schools[i]'hi).1.den : ℝ) := by
        rw [EllisDecisionInstance.utilVec_def]
        exact rat_real_eq_div (hnon _ (List.getElem_mem hi)).1
      have htj' : E.utilVec j =
          ((E.schools[j.1]'j.2).1.num.natAbs : ℝ) /
            ((E.schools[j.1]'j.2).1.den : ℝ) := by
        rw [htj, ellisFlatList_getD_school E j.2 (by decide),
          ellisFlatList_getD_school E j.2 (by decide),
          schoolTripleFlat_getD_1, schoolTripleFlat_getD_2]
      have hlt_iff : ((E.schools[j.1]'j.2).1.num.natAbs * (E.schools[i]'hi).1.den <
          (E.schools[i]'hi).1.num.natAbs * (E.schools[j.1]'j.2).1.den) ↔
          E.utilVec j < E.utilVec ⟨i, hi⟩ := by
        rw [htj', hti, div_lt_div_iff₀ (by exact_mod_cast (E.schools[j.1]'j.2).1.pos)
          (by exact_mod_cast (E.schools[i]'hi).1.pos)]; norm_cast
      have heq_iff : ((E.schools[j.1]'j.2).1.num.natAbs * (E.schools[i]'hi).1.den =
          (E.schools[i]'hi).1.num.natAbs * (E.schools[j.1]'j.2).1.den) ↔
          E.utilVec j = E.utilVec ⟨i, hi⟩ := by
        rw [htj', hti, div_eq_div_iff (by exact_mod_cast (E.schools[j.1]'j.2).1.pos.ne')
          (by exact_mod_cast (E.schools[i]'hi).1.pos.ne')]; norm_cast
      rw [hlt_iff, heq_iff]; constructor
      · rintro ⟨⟨_, hm_i⟩, hrel⟩; exact ⟨hm_i, hrel.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2⟩⟩
      · rintro ⟨hm_i, hrel⟩
        refine ⟨⟨?_, hm_i⟩, hrel.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2⟩⟩
        rintro rfl; rcases hrel with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
    have hj_not_P : j ∉ S.filter P := by
      simp only [Finset.mem_filter, P, lt_irrefl, or_self, and_false, not_false_eq_true]
    have hprodF_eq : (∏ i ∈ Finset.range E.schools.length,
        ((if i = j.1 then 1
          else if ellisBeforeCond E mask j.1 i then
            (ellisFlatList E).getD (6 + 9 * i + 5) 0 - (ellisFlatList E).getD (6 + 9 * i + 4) 0
          else (ellisFlatList E).getD (6 + 9 * i + 5) 0 : ℕ) : ℝ)) =
        (∏ i ∈ Finset.range E.schools.length,
          if i = j.1 then 1 else ((ellisFlatList E).getD (6 + 9 * i + 5) 0 : ℝ)) *
          ∏ i ∈ S with P i, (1 - E.probVec i) := by
      have hfd_pos : ∀ i : Fin E.schools.length,
          ((ellisFlatList E).getD (6 + 9 * i.1 + 5) 0 : ℝ) ≠ 0 := fun i ↦ by
        rw [ellisFlatList_getD_school E i.2 (by decide)]
        exact_mod_cast (E.schools[i]).2.1.pos.ne'
      have hle_i (i : Fin E.schools.length) :
          (ellisFlatList E).getD (6 + 9 * i.1 + 4) 0 ≤
            (ellisFlatList E).getD (6 + 9 * i.1 + 5) 0 := by
        rw [ellisFlatList_getD_school E i.2 (by decide),
          ellisFlatList_getD_school E i.2 (by decide)]
        exact (rat_le_one_of_nonneg (hnon _ (List.getElem_mem i.2)).2.1).mp
          (hnon _ (List.getElem_mem i.2)).2.2
      have hfrac : (∏ i ∈ S with P i, (1 - E.probVec i)) =
          ∏ i : Fin E.schools.length,
            if i ∈ S.filter P then
              (((ellisFlatList E).getD (6 + 9 * i.1 + 5) 0 -
                (ellisFlatList E).getD (6 + 9 * i.1 + 4) 0 : ℕ) : ℝ) /
                ((ellisFlatList E).getD (6 + 9 * i.1 + 5) 0 : ℝ)
            else 1 := by
        rw [← Finset.prod_filter (p := fun i : Fin E.schools.length ↦ i ∈ S.filter P)]
        refine Finset.prod_congr (by ext i; simp [S]) fun i _ ↦ ?_
        have hfi : E.probVec i =
            ((ellisFlatList E).getD (6 + 9 * i.1 + 4) 0 : ℝ) /
              ((ellisFlatList E).getD (6 + 9 * i.1 + 5) 0 : ℝ) := by
          rw [EllisDecisionInstance.probVec_def, ellisFlatList_getD_school E i.2 (by decide),
            ellisFlatList_getD_school E i.2 (by decide)]
          exact rat_real_eq_div (hnon _ (List.getElem_mem i.2)).2.1
        rw [hfi, Nat.cast_sub (hle_i i), one_sub_div (hfd_pos i)]
      rw [hfrac, ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hij : i.1 = j.1
      · obtain rfl : i = j := Fin.ext hij
        simp only [↓reduceIte, Nat.cast_one, hj_not_P, mul_one]
      · have hcond := hP_iff i.1 i.2
        simp only [Fin.eta] at hcond
        by_cases hc : i ∈ S.filter P
        · have htrue : ellisBeforeCond E mask j.1 i.1 = true := hcond.mpr hc
          simp only [hij, ↓reduceIte, htrue, hc, Nat.cast_sub (hle_i i)]
          exact (mul_div_cancel₀ _ (hfd_pos i)).symm
        · have hfalse : ellisBeforeCond E mask j.1 i.1 = false :=
            Bool.eq_false_iff.mpr fun h ↦ hc (hcond.mp h)
          simp only [hij, ↓reduceIte, hfalse, Bool.false_eq_true, hc, mul_one]
    have hcast_prod : (∏ i ∈ Finset.range E.schools.length,
        ((if i = j.1 then 1 else (ellisFlatList E).getD (6 + 9 * i + 2) 0 : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range E.schools.length,
          if i = j.1 then 1 else ((ellisFlatList E).getD (6 + 9 * i + 2) 0 : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hcast_prod, ellisMaskDenProd_split E 2 j, ellisMaskDenProd_split E 5 j, hprodF_eq]
    have hs_eq : (∏ i ∈ S with P i, (1 - E.probVec i)) =
        ∏ i ∈ S with (E.utilVec j < E.utilVec i ∨ (E.utilVec j = E.utilVec i ∧ j < i)),
          (1 - E.probVec i) := Finset.prod_congr rfl fun _ _ ↦ rfl
    rw [hs_eq]
    calc ((ellisFlatList E).getD (6 + 9 * j.1 + 4) 0 : ℝ) *
          (((ellisFlatList E).getD (6 + 9 * j.1 + 1) 0 : ℝ) *
            ∏ i ∈ Finset.range E.schools.length,
              if i = j.1 then 1 else ((ellisFlatList E).getD (6 + 9 * i + 2) 0 : ℝ)) *
          ((∏ i ∈ Finset.range E.schools.length,
              if i = j.1 then 1 else ((ellisFlatList E).getD (6 + 9 * i + 5) 0 : ℝ)) *
            ∏ i ∈ S with (E.utilVec j < E.utilVec i ∨ (E.utilVec j = E.utilVec i ∧ j < i)),
              (1 - E.probVec i))
        = ((((ellisFlatList E).getD (6 + 9 * j.1 + 4) 0 : ℝ) /
              ((ellisFlatList E).getD (6 + 9 * j.1 + 5) 0 : ℝ)) *
            (((ellisFlatList E).getD (6 + 9 * j.1 + 1) 0 : ℝ) /
              ((ellisFlatList E).getD (6 + 9 * j.1 + 2) 0 : ℝ)) *
            ∏ i ∈ S with (E.utilVec j < E.utilVec i ∨ (E.utilVec j = E.utilVec i ∧ j < i)),
              (1 - E.probVec i)) *
          (((ellisFlatList E).getD (6 + 9 * j.1 + 5) 0 : ℝ) *
              (∏ i ∈ Finset.range E.schools.length,
                if i = j.1 then 1 else ((ellisFlatList E).getD (6 + 9 * i + 5) 0 : ℝ)) *
            (((ellisFlatList E).getD (6 + 9 * j.1 + 2) 0 : ℝ) *
              ∏ i ∈ Finset.range E.schools.length,
                if i = j.1 then 1 else ((ellisFlatList E).getD (6 + 9 * i + 2) 0 : ℝ))) := by
          field_simp [hfdj_ne, htdj_ne]
      _ = _ := by rw [← hfj, ← htj]
  · simp only [List.getD_eq_getElem?_getD] at hm; simp [hm]

/-- `ellisDecisionLanguage` belongs to `InNP encodeEllis` (unconditionally). -/
theorem ellisDecisionLanguage_inNP : InNP encodeEllis ellisDecisionLanguage := by
  let enc := encodeProdList encodeEllis (id : List Bool → List Bool)
  have hLenChk : ComputableInPolyTime enc encodeBool
      (fun p : EllisDecisionInstance × List Bool ↦ decide (p.2.length = p.1.schools.length)) :=
    peqU (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (pfst.comp computableInPolyTime_numSchools_ellis)
  have hts := computableInPolyTime_ellisSchoolField 0
  have hfs := computableInPolyTime_ellisSchoolField 3
  have hfn := computableInPolyTime_ellisSchoolField 4
  have hfd := computableInPolyTime_ellisSchoolField 5
  have hgs := computableInPolyTime_ellisSchoolField 6
  have hSchoolNN := computableInPolyTime_numSchools_ellis.forall_lt <|
    ((pbeq hts (pconst 0)).and ((pbeq hfs (pconst 0)).and (pble hfn hfd))).and
      (pbeq hgs (pconst 0))
  have hModNN := (pbeq (computableInPolyTime_ellisField 0) (pconst 0)).and hSchoolNN
  have hBudgetChk := pble
    (pbmul (pfst.comp (computableInPolyTime_ellisField 2)) ellisBudgetMaskNum_poly)
    (pbmul (pfst.comp (computableInPolyTime_ellisField 1))
      (pfst.comp (ellisMaskDenProd_poly 8 (Or.inr (Or.inr rfl)))))
  have hVNonpos : ComputableInPolyTime enc encodeBool
      (fun p : EllisDecisionInstance × List Bool ↦
        decide ((ellisFlatList p.1).getD 3 0 = 1) ||
          decide ((ellisFlatList p.1).getD 4 0 = 0)) :=
    (pbeq (pfst.comp (computableInPolyTime_ellisField 3)) (pconst 1)).or
      (pbeq (pfst.comp (computableInPolyTime_ellisField 4)) (pconst 0))
  have hFDTD := pbmul (ellisMaskDenProd_poly 5 (Or.inr (Or.inl rfl)))
    (ellisMaskDenProd_poly 2 (Or.inl rfl))
  have hValChk := ComputableInPolyTime.ite hVNonpos (pconst true)
    (pble (pbmul (pfst.comp (computableInPolyTime_ellisField 4)) (pfst.comp hFDTD))
      (pbmul (pfst.comp (computableInPolyTime_ellisField 5)) ellisValMaskNum_poly))
  refine inNP_iff.mpr
    ⟨Polynomial.X, _, ((hLenChk.and (pfst.comp hModNN)).and hBudgetChk).and hValChk, fun E ↦ ?_⟩
  simp only [mem_ellisDecisionLanguage_iff, Polynomial.eval_X, Function.comp_apply,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  have hMod_iff : ((ellisFlatList E).getD 0 0 = 0 ∧
      ∀ j < E.schools.length,
        ((ellisFlatList E).getD (6 + 9 * j + 0) 0 = 0 ∧
          (ellisFlatList E).getD (6 + 9 * j + 3) 0 = 0 ∧
          (ellisFlatList E).getD (6 + 9 * j + 4) 0 ≤ (ellisFlatList E).getD (6 + 9 * j + 5) 0) ∧
        (ellisFlatList E).getD (6 + 9 * j + 6) 0 = 0) ↔
      0 ≤ E.budget ∧ ∀ s ∈ E.schools, 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ s.2.1 ≤ 1 ∧ 0 ≤ s.2.2 := by
    rw [ellisFlatList_getD_budget E (k := 0) (by decide), ← rat_nonneg_iff_sign_zero]
    refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h j hj ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs; have h0 := h j hj
      rw [ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_school E hj (by decide)] at h0
      have ht := (rat_nonneg_iff_sign_zero _).mpr h0.1.1
      have hf := (rat_nonneg_iff_sign_zero _).mpr h0.1.2.1
      exact ⟨ht, hf, (rat_le_one_of_nonneg hf).mpr h0.1.2.2, (rat_nonneg_iff_sign_zero _).mpr h0.2⟩
    · have hs := h _ (List.getElem_mem hj)
      rw [ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_school E hj (by decide), ellisFlatList_getD_school E hj (by decide),
        ellisFlatList_getD_school E hj (by decide)]
      exact ⟨⟨(rat_nonneg_iff_sign_zero _).mp hs.1, (rat_nonneg_iff_sign_zero _).mp hs.2.1,
        (rat_le_one_of_nonneg hs.2.1).mp hs.2.2.1⟩, (rat_nonneg_iff_sign_zero _).mp hs.2.2.2⟩
  have hmask_len : E.schools.length ≤ (encodeEllis E).length := by
    have h1 := length_le_length_encodeBinaryNatList (ellisFlatList E)
    rw [length_ellisFlatList, ← encodeEllis_def] at h1; omega
  have hBudget_iff (mask : List Bool) (hB : 0 ≤ E.budget) (hS : ∀ s ∈ E.schools, 0 ≤ s.2.2) :
      ((ellisFlatList E).getD 2 0 * ellisBudgetMaskNum E mask ≤
        (ellisFlatList E).getD 1 0 * ellisMaskDenProd E 8 ↔
        IsFeasiblePortfolio E.costVec (E.budget : ℝ)
          (Finset.univ.filter fun j : Fin E.schools.length ↦ mask.getD j.1 false = true)) := by
    rw [isFeasiblePortfolio_iff]
    have hB_r : (E.budget : ℝ) =
        ((ellisFlatList E).getD 1 0 : ℝ) / ((ellisFlatList E).getD 2 0 : ℝ) := by
      rw [ellisFlatList_getD_budget E (k := 1) (by decide),
        ellisFlatList_getD_budget E (k := 2) (by decide)]
      exact rat_real_eq_div hB
    have hden_pos : (0 : ℝ) < ((ellisFlatList E).getD 2 0 : ℝ) := by
      rw [ellisFlatList_getD_budget E (k := 2) (by decide)]; exact_mod_cast E.budget.pos
    have hGD_pos := ellisMaskDenProd_pos E 8 (Or.inr (Or.inr rfl))
    have hmul := ellisBudgetMaskNum_eq_sum_mul E mask hS
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, hmul,
      show ((ellisFlatList E).getD 2 0 : ℝ) *
          ((∑ j : Fin E.schools.length with mask.getD j.1 false = true, E.costVec j) *
            (ellisMaskDenProd E 8 : ℝ)) =
        (ellisMaskDenProd E 8 : ℝ) *
          ((∑ j : Fin E.schools.length with mask.getD j.1 false = true, E.costVec j) *
            ((ellisFlatList E).getD 2 0 : ℝ)) by ring,
      show ((ellisFlatList E).getD 1 0 : ℝ) * (ellisMaskDenProd E 8 : ℝ) =
        (ellisMaskDenProd E 8 : ℝ) * ((ellisFlatList E).getD 1 0 : ℝ) by ring,
      mul_le_mul_iff_right₀ hGD_pos, ← le_div_iff₀ hden_pos, ← hB_r]
  have hVal_iff (mask : List Bool) (hS : ∀ s ∈ E.schools, 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ s.2.1 ≤ 1) :
      ((if (decide ((ellisFlatList E).getD 3 0 = 1) ||
            decide ((ellisFlatList E).getD 4 0 = 0)) = true
        then true
        else decide ((ellisFlatList E).getD 4 0 * (ellisMaskDenProd E 5 * ellisMaskDenProd E 2) ≤
          (ellisFlatList E).getD 5 0 * ellisValMaskNum E mask)) = true ↔
        (E.targetVal : ℝ) ≤ portfolioVal 0 E.utilVec E.probVec
          (Finset.univ.filter fun j : Fin E.schools.length ↦ mask.getD j.1 false = true)) := by
    have hpos_val : 0 ≤ portfolioVal 0 E.utilVec E.probVec
        (Finset.univ.filter fun j : Fin E.schools.length ↦ mask.getD j.1 false = true) :=
      portfolioVal_nonneg
        (fun j ↦ by
          rw [EllisDecisionInstance.probVec_def]
          exact ⟨by exact_mod_cast (hS _ (List.getElem_mem j.2)).2.1,
            by exact_mod_cast (hS _ (List.getElem_mem j.2)).2.2⟩) le_rfl
        (fun j ↦ by
          rw [EllisDecisionInstance.utilVec_def]
          exact_mod_cast (hS _ (List.getElem_mem j.2)).1) _
    rw [ellisFlatList_getD_targetVal E (k := 0) (by decide),
      ellisFlatList_getD_targetVal E (k := 1) (by decide),
      ellisFlatList_getD_targetVal E (k := 2) (by decide),
      ratFlat_def]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    by_cases hneg : E.targetVal.num < 0
    · have hVneg : (E.targetVal : ℝ) < 0 := by exact_mod_cast Rat.num_neg.mp hneg
      simp only [hneg, ↓reduceIte, decide_true, Bool.true_or, true_iff]; linarith
    · simp only [hneg, ↓reduceIte]
      by_cases hn0 : E.targetVal.num.natAbs = 0
      · have hV0 : E.targetVal = 0 := by
          rw [rat_eq_nat_div (Rat.num_nonneg.mp (not_lt.mp hneg)), hn0]; simp
        have hd0 : (decide (0 = 1) || decide (E.targetVal.num.natAbs = 0)) = true := by simp [hn0]
        rw [hd0]
        simp only [↓reduceIte, hV0, Rat.cast_zero, true_iff]
        exact hpos_val
      · have hdz : (decide (0 = 1) || decide (E.targetVal.num.natAbs = 0)) = false := by simp [hn0]
        rw [hdz]
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        have hV_r : (E.targetVal : ℝ) = (E.targetVal.num.natAbs : ℝ) / (E.targetVal.den : ℝ) :=
          rat_real_eq_div (Rat.num_nonneg.mp (not_lt.mp hneg))
        have hVd_pos : (0 : ℝ) < (E.targetVal.den : ℝ) := by exact_mod_cast E.targetVal.pos
        have hFD_pos := ellisMaskDenProd_pos E 5 (Or.inr (Or.inl rfl))
        have hTD_pos := ellisMaskDenProd_pos E 2 (Or.inl rfl)
        rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul,
          Nat.cast_mul E.targetVal.den (ellisValMaskNum E mask),
          ellisValMaskNum_eq_val_mul E mask hS,
          show (E.targetVal.den : ℝ) *
              (portfolioVal 0 E.utilVec E.probVec
                  (Finset.univ.filter fun j : Fin E.schools.length ↦ mask.getD j.1 false = true) *
                ((ellisMaskDenProd E 5 : ℝ) * (ellisMaskDenProd E 2 : ℝ))) =
            ((E.targetVal.den : ℝ) *
                portfolioVal 0 E.utilVec E.probVec
                  (Finset.univ.filter fun j : Fin E.schools.length ↦ mask.getD j.1 false = true)) *
              ((ellisMaskDenProd E 5 : ℝ) * (ellisMaskDenProd E 2 : ℝ)) by ring,
          mul_le_mul_iff_left₀ (mul_pos hFD_pos hTD_pos), ← div_le_iff₀' hVd_pos, ← hV_r]
  constructor
  · rintro ⟨hB, hS, X, hX, hV⟩
    let mask : List Bool := (List.finRange E.schools.length).map fun j ↦ decide (j ∈ X)
    have hflt : (Finset.univ.filter fun j : Fin E.schools.length ↦ mask.getD j.1 false = true) =
        X := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mask, List.getD_eq_getElem?_getD,
        List.getElem?_map,
        List.getElem?_eq_getElem (by simp : j.1 < (List.finRange E.schools.length).length),
        Option.map_some, Option.getD_some, List.getElem_finRange, decide_eq_true_eq]
      exact iff_of_eq (congrArg (· ∈ X) (Fin.ext rfl))
    refine ⟨mask, by simp [mask, hmask_len], ⟨⟨by simp [mask], hMod_iff.mpr ⟨hB, hS⟩⟩,
      (hBudget_iff mask hB fun s hm ↦ (hS s hm).2.2.2).mpr (hflt ▸ hX)⟩,
      (hVal_iff mask fun s hm ↦ ⟨(hS s hm).1, (hS s hm).2.1, (hS s hm).2.2.1⟩).mpr (hflt ▸ hV)⟩
  · rintro ⟨w, _, ⟨⟨_, hmod⟩, hbud⟩, hval⟩
    obtain ⟨hB, hS⟩ := hMod_iff.mp hmod
    exact ⟨hB, hS, _, (hBudget_iff w hB fun s hm ↦ (hS s hm).2.2.2).mp hbud,
      (hVal_iff w fun s hm ↦ ⟨(hS s hm).1, (hS s hm).2.1, (hS s hm).2.2.1⟩).mp hval⟩

/-- `ellisStrictDecisionLanguage` belongs to `InNP encodeEllis` (unconditionally). -/
theorem ellisStrictDecisionLanguage_inNP : InNP encodeEllis ellisStrictDecisionLanguage := by
  have hSet : ellisStrictDecisionLanguage =
      ellisDecisionLanguage ∩ {E : EllisDecisionInstance | IsStrictEllisMarket E} := by
    ext E; simp [mem_ellisStrictDecisionLanguage_iff, and_comm]
  rw [hSet]
  exact ellisDecisionLanguage_inNP.inter_inP isStrictEllisMarket_inP

end InNPProof

end Papers.arxiv_2205_01869
