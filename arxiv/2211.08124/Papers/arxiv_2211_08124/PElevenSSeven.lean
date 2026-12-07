module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Domokos, Botond Miklósi, "Symmetric
   polynomials over finite fields", arXiv:2211.08124, https://arxiv.org/abs/2211.08124v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08124.Defs
public import Papers.arxiv_2211_08124.Minimality
public import Papers.arxiv_2211_08124.SmallFieldWitnesses

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Non-Irreplaceability of `s_7^{(7)}` over 11-Element Fields

This module formalizes the first claim of Subsection 4.5 (`subsec:p=11`) of Domokos and Miklósi,
*Symmetric polynomials over finite fields* (`arXiv:2211.08124v2`): `s_7^{(7)}` is not
irreplaceable over any finite field `F` with `Nat.card F = 11`.

## Proof summary

By field-isomorphism transport (`isIrreplaceable_of_natCard_eq`) and Lemma `lemma:characterization`,
irreplaceability of `s_7^{(7)}` over `ZMod 11` yields two monic splitting degree-7 polynomials
`F₀, G₀ : (ZMod 11)[X]` satisfying `F₀ - G₀ = C d` (`d ≠ 0`). Multiplicity accounting on
`F₀.derivative = G₀.derivative` gives `8 ≤ |S₀| + |T₀| ≤ 11` for their distinct root sets
`S₀, T₀ ⊆ ZMod 11`. Swapping if necessary makes `|S₀| ≤ 5`, `x ↦ x^7` injectivity mod 11 rules
out `|S₀| = 1`, and an affine normalization sending the two highest-multiplicity roots of `F₀` to
`0` and `1` reduces the remaining `2 ≤ |S₀| ≤ 5` cases to a finite family of 351 canonical root
multisets whose constant shifts all fail the verified synthetic-division splitting test.

## Source correspondence

* `main.tex` (`arXiv:2211.08124v2`), Subsection 4.5 (`subsec:p=11`):
  `subsec_p11_s7_not_irreplaceable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08124

section PolyListCertificate

open Polynomial

private noncomputable def listToPoly {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | c :: cs => C c + X * listToPoly cs

private lemma listToPoly_append_zero {R : Type*} [CommRing R] (cs : List R) :
    listToPoly (cs ++ [0]) = listToPoly cs := by
  induction cs with
  | nil => simp [listToPoly]
  | cons c cs ih =>
    simp only [List.cons_append, listToPoly, ih]

private lemma listToPoly_map_mul {R : Type*} [CommRing R] (a : R) (cs : List R) :
    listToPoly (cs.map (a * ·)) = C a * listToPoly cs := by
  induction cs with
  | nil => simp [listToPoly]
  | cons c cs ih =>
    simp only [List.map_cons, listToPoly, map_mul, ih]
    ring

private lemma listToPoly_zipWith_add {R : Type*} [CommRing R] :
    ∀ (as bs : List R), as.length = bs.length →
      listToPoly (List.zipWith (· + ·) as bs) = listToPoly as + listToPoly bs
  | [], [], _ => by simp [listToPoly]
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zipWith_cons_cons, listToPoly, map_add]
    rw [listToPoly_zipWith_add as bs h]
    ring

private def polyMulLin {R : Type*} [CommRing R] (r : R) (cs : List R) : List R :=
  List.zipWith (· + ·) (0 :: cs) (cs.map (-r * ·) ++ [0])

private lemma length_polyMulLin {R : Type*} [CommRing R] (r : R) (cs : List R) :
    (polyMulLin r cs).length = cs.length + 1 := by
  simp [polyMulLin]

private lemma listToPoly_polyMulLin {R : Type*} [CommRing R] (r : R) (cs : List R) :
    listToPoly (polyMulLin r cs) = (X - C r) * listToPoly cs := by
  have hlen : (0 :: cs).length = (cs.map (-r * ·) ++ [0]).length := by simp
  rw [polyMulLin, listToPoly_zipWith_add _ _ hlen, listToPoly, map_zero, zero_add,
    listToPoly_append_zero, listToPoly_map_mul, map_neg]
  ring

private def monicFromRoots (rs : List (ZMod 11)) : List (ZMod 11) :=
  rs.foldr polyMulLin [1]

private lemma length_monicFromRoots (rs : List (ZMod 11)) :
    (monicFromRoots rs).length = rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [monicFromRoots, List.foldr_cons, length_polyMulLin,
      Nat.add_right_cancel_iff] at ih ⊢
    exact ih

private lemma listToPoly_monicFromRoots (rs : List (ZMod 11)) :
    listToPoly (monicFromRoots rs) = ((rs : Multiset (ZMod 11)).map fun r ↦ X - C r).prod := by
  induction rs with
  | nil => simp [monicFromRoots, listToPoly]
  | cons r rs ih =>
    simp only [monicFromRoots, List.foldr_cons] at ih ⊢
    rw [listToPoly_polyMulLin, ih, ← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons]

private def evalList (cs : List (ZMod 11)) (x : ZMod 11) : ZMod 11 :=
  cs.foldr (fun c acc ↦ c + x * acc) 0

private lemma evalList_eq (cs : List (ZMod 11)) (x : ZMod 11) :
    evalList cs x = (listToPoly cs).eval x := by
  induction cs with
  | nil => simp [evalList, listToPoly]
  | cons c cs ih =>
    change c + x * evalList cs x = _
    rw [ih, listToPoly, eval_add, eval_C, eval_mul, eval_X]

private def subConstList (d : ZMod 11) : List (ZMod 11) → List (ZMod 11)
  | [] => [-d]
  | c :: cs => (c - d) :: cs

private lemma length_subConstList (d : ZMod 11) {cs : List (ZMod 11)} (hne : cs ≠ []) :
    (subConstList d cs).length = cs.length := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c cs => rfl

private lemma listToPoly_subConstList (d : ZMod 11) {cs : List (ZMod 11)} (hne : cs ≠ []) :
    listToPoly (subConstList d cs) = listToPoly cs - C d := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c cs =>
    simp only [subConstList, listToPoly, map_sub]
    ring

private def divXSubC (r : ZMod 11) : List (ZMod 11) → List (ZMod 11) × ZMod 11
  | [] => ([], 0)
  | [c] => ([], c)
  | c :: a :: rest =>
    let qr := divXSubC r (a :: rest)
    (qr.2 :: qr.1, c + r * qr.2)

private lemma length_divXSubC_fst (r : ZMod 11) (cs : List (ZMod 11)) :
    (divXSubC r cs).1.length = cs.length - 1 := by
  match cs with
  | [] => rfl
  | [_] => rfl
  | _ :: a :: rest =>
    have ih := length_divXSubC_fst r (a :: rest)
    simp only [divXSubC, List.length_cons] at ih ⊢
    omega

private lemma divXSubC_snd (r : ZMod 11) (cs : List (ZMod 11)) :
    (divXSubC r cs).2 = evalList cs r := by
  match cs with
  | [] => rfl
  | [c] => simp [divXSubC, evalList]
  | c :: a :: rest =>
    have ih := divXSubC_snd r (a :: rest)
    simp only [divXSubC, evalList, List.foldr_cons] at ih ⊢
    rw [ih]

private lemma listToPoly_eq_divXSubC (r : ZMod 11) (cs : List (ZMod 11)) :
    listToPoly cs =
      (X - C r) * listToPoly (divXSubC r cs).1 + C (divXSubC r cs).2 := by
  match cs with
  | [] => simp [divXSubC, listToPoly]
  | [c] => simp [divXSubC, listToPoly]
  | c :: a :: rest =>
    have ih := listToPoly_eq_divXSubC r (a :: rest)
    simp only [divXSubC]
    rw [listToPoly, ih, listToPoly, map_add, map_mul]
    ring

private def canSplitList : ℕ → List (ZMod 11) → Bool
  | 0, cs => cs.length == 1
  | n + 1, cs =>
    match (List.range 11).find? (fun x : ℕ ↦ evalList cs (x : ZMod 11) == 0) with
    | none => false
    | some x => canSplitList n (divXSubC (x : ZMod 11) cs).1

private lemma canSplitList_of_splits (h11 : Fact (Nat.Prime 11)) :
    ∀ (n : ℕ) (cs : List (ZMod 11)) (q : (ZMod 11)[X]),
      cs.length = n + 1 →
      listToPoly cs = q →
      q.Monic →
      q.natDegree = n →
      q.Splits →
      canSplitList n cs = true
  | 0, cs, _, hlen, _, _, _, _ => by
    simp [canSplitList, hlen]
  | n + 1, cs, q, hlen, hpoly, hmon, hdeg, hsp => by
    have hq_ne : q ≠ 0 := hmon.ne_zero
    have hroots_card : q.roots.card = n + 1 := hsp.natDegree_eq_card_roots.symm.trans hdeg
    have hroots_ne : q.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hroots_card
      omega
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hq_eval_r : q.eval r = 0 := (mem_roots hq_ne).mp hr
    have hr_cast : (r.val : ZMod 11) = r := ZMod.natCast_zmod_val r
    have hfind_ne :
        (List.range 11).find? (fun x : ℕ ↦ evalList cs (x : ZMod 11) == 0) ≠ none := by
      intro hnone
      have hfor := List.find?_eq_none.mp hnone r.val (List.mem_range.mpr (ZMod.val_lt r))
      have hev : evalList cs (r.val : ZMod 11) = 0 := by
        rw [evalList_eq, hpoly, hr_cast, hq_eval_r]
      rw [hr_cast] at hev
      exact hfor (by simp [hev])
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hfind_ne
    have hx_eval : evalList cs (x : ZMod 11) = 0 := by
      simpa using List.find?_some hx
    let cs' := (divXSubC (x : ZMod 11) cs).1
    let q' := listToPoly cs'
    have hq_eq : q = (X - C (x : ZMod 11)) * q' := by
      rw [← hpoly, listToPoly_eq_divXSubC (x : ZMod 11) cs, divXSubC_snd, hx_eval, map_zero,
        add_zero]
    have hlin_mon : (X - C (x : ZMod 11) : (ZMod 11)[X]).Monic := monic_X_sub_C _
    have hq'_mon : q'.Monic := hlin_mon.of_mul_monic_left (hq_eq ▸ hmon)
    have hq'_deg : q'.natDegree = n := by
      have hdm : q.natDegree = (X - C (x : ZMod 11)).natDegree + q'.natDegree := by
        rw [hq_eq, natDegree_mul' (by
          rw [hlin_mon.leadingCoeff, hq'_mon.leadingCoeff, one_mul]
          exact one_ne_zero)]
      rw [hdeg, natDegree_X_sub_C] at hdm
      omega
    have hq'_sp : q'.Splits := hsp.of_dvd hq_ne ⟨X - C (x : ZMod 11), by rw [hq_eq, mul_comm]⟩
    have hlen' : cs'.length = n + 1 := by
      rw [length_divXSubC_fst, hlen, Nat.add_sub_cancel]
    have hrec := canSplitList_of_splits h11 n cs' q' hlen' rfl hq'_mon hq'_deg hq'_sp
    simpa [canSplitList, hx, cs'] using hrec

private def checkPolyNoShift (minT : ℕ) (rs : List (ZMod 11)) : Bool :=
  let cs := monicFromRoots rs
  let vals := (List.range 11).map fun x : ℕ ↦ evalList cs (x : ZMod 11)
  (List.range' 1 10).all fun d : ℕ ↦
    decide (vals.count (d : ZMod 11) < minT) ||
      !canSplitList 7 (subConstList (d : ZMod 11) cs)

private def candRoots2 : List (List (ZMod 11)) :=
  [(6, 1), (5, 2), (4, 3)].map fun p ↦ List.replicate p.1 0 ++ List.replicate p.2 1

private def candRoots3 : List (List (ZMod 11)) :=
  (List.range' 2 9).flatMap fun r₂ : ℕ ↦
    [(5, 1, 1), (4, 2, 1), (3, 3, 1), (3, 2, 2)].map fun p ↦
      List.replicate p.1 0 ++ List.replicate p.2.1 1 ++ List.replicate p.2.2 (r₂ : ZMod 11)

private def pairs2to10 : List (ℕ × ℕ) :=
  (List.range' 2 9).flatMap fun a ↦
    (List.range' (a + 1) (10 - a)).map fun b ↦ (a, b)

private def candRoots4a : List (List (ZMod 11)) :=
  pairs2to10.flatMap fun r ↦
    [(4, 1, 1, 1), (3, 2, 1, 1)].map fun p ↦
      List.replicate p.1 0 ++ List.replicate p.2.1 1 ++
        List.replicate p.2.2.1 (r.1 : ZMod 11) ++ List.replicate p.2.2.2 (r.2 : ZMod 11)

private def candRoots4b : List (List (ZMod 11)) :=
  pairs2to10.flatMap fun r ↦
    [(2, 2, 2, 1), (2, 2, 1, 2)].map fun p ↦
      List.replicate p.1 0 ++ List.replicate p.2.1 1 ++
        List.replicate p.2.2.1 (r.1 : ZMod 11) ++ List.replicate p.2.2.2 (r.2 : ZMod 11)

private def triples2to10 : List (ℕ × ℕ × ℕ) :=
  (List.range' 2 9).flatMap fun a ↦
    (List.range' (a + 1) (10 - a)).flatMap fun b ↦
      (List.range' (b + 1) (10 - b)).map fun c ↦ (a, b, c)

private def candRoots5a : List (List (ZMod 11)) :=
  triples2to10.map fun r ↦
    List.replicate 3 0 ++ List.replicate 1 1 ++
      List.replicate 1 (r.1 : ZMod 11) ++ List.replicate 1 (r.2.1 : ZMod 11) ++
        List.replicate 1 (r.2.2 : ZMod 11)

private def candRoots5b : List (List (ZMod 11)) :=
  triples2to10.map fun r ↦
    List.replicate 2 0 ++ List.replicate 2 1 ++
      List.replicate 1 (r.1 : ZMod 11) ++ List.replicate 1 (r.2.1 : ZMod 11) ++
        List.replicate 1 (r.2.2 : ZMod 11)

private lemma check_candRoots2 : candRoots2.all (checkPolyNoShift 6) = true := by decide
private lemma check_candRoots3 : candRoots3.all (checkPolyNoShift 5) = true := by decide
private lemma check_candRoots4a : candRoots4a.all (checkPolyNoShift 4) = true := by decide
private lemma check_candRoots4b : candRoots4b.all (checkPolyNoShift 4) = true := by decide
private lemma check_candRoots5a : candRoots5a.all (checkPolyNoShift 3) = true := by decide
private lemma check_candRoots5b : candRoots5b.all (checkPolyNoShift 3) = true := by decide

private lemma zmod_eleven_pow_seven_inj (x y : ZMod 11) (h : x ^ 7 = y ^ 7) : x = y := by
  revert x y h
  decide

end PolyListCertificate

section PSSevenProof

open Polynomial

private lemma pairs2to10_mem {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ 10) :
    (a, b) ∈ pairs2to10 := by
  simp only [pairs2to10, List.mem_flatMap, List.mem_map, List.mem_range']
  refine ⟨a, ⟨a - 2, by omega, by omega⟩, b, ⟨b - (a + 1), by omega, by omega⟩, rfl⟩

private lemma triples2to10_mem {a b c : ℕ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c ≤ 10) : (a, b, c) ∈ triples2to10 := by
  simp only [triples2to10, List.mem_flatMap, List.mem_map, List.mem_range']
  refine ⟨a, ⟨a - 2, by omega, by omega⟩, b, ⟨b - (a + 1), by omega, by omega⟩, c,
    ⟨c - (b + 1), by omega, by omega⟩, rfl⟩

private lemma coe_replicate_count (k : ℕ) (a x : ZMod 11) :
    List.count x (List.replicate k a) = if a = x then k else 0 := by
  by_cases h : a = x <;> simp [List.count_replicate, h]

private lemma count_lt_checkPolyNoShift_absurd (h11 : Fact (Nat.Prime 11))
    {rs : List (ZMod 11)} {minT : ℕ} (hrs_len : rs.length = 7)
    (hchk : checkPolyNoShift minT rs = true)
    {F₁ G₁ : (ZMod 11)[X]} (hF1 : F₁ = ((rs : Multiset (ZMod 11)).map fun r ↦ X - C r).prod)
    {d₁ : ZMod 11} (hd1 : d₁ ≠ 0) (hG1 : G₁ = F₁ - C d₁)
    (hG1_mon : G₁.Monic) (hG1_deg : G₁.natDegree = 7) (hG1_sp : G₁.Splits)
    (hT1_card : minT ≤ G₁.roots.toFinset.card) : False := by
  have hd1_val : d₁.val ∈ List.range' 1 10 := by
    have hlt : d₁.val < 11 := ZMod.val_lt d₁
    have hne : d₁.val ≠ 0 := fun h0 ↦ hd1 (by rw [← ZMod.natCast_zmod_val d₁, h0, Nat.cast_zero])
    exact List.mem_range'.mpr ⟨d₁.val - 1, by omega, by omega⟩
  have hall := List.all_eq_true.mp hchk d₁.val hd1_val
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, ZMod.natCast_zmod_val] at hall
  set cs := monicFromRoots rs
  have hcs_ne : cs ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [show cs.length = rs.length + 1 from length_monicFromRoots rs, hrs_len] at hl
    simp at hl
  have hcs_poly : listToPoly cs = F₁ := by
    rw [show cs = monicFromRoots rs from rfl, listToPoly_monicFromRoots, hF1]
  have hcount_le : minT ≤
      ((List.range 11).map fun x : ℕ ↦ evalList cs (x : ZMod 11)).count d₁ := by
    let T₁ := G₁.roots.toFinset
    have hmem_T1 : ∀ t ∈ T₁, evalList cs (t.val : ZMod 11) = d₁ := fun t ht ↦ by
      have hrt : G₁.eval t = 0 := (mem_roots hG1_mon.ne_zero).mp (Multiset.mem_toFinset.mp ht)
      rw [hG1, eval_sub, eval_C, sub_eq_zero] at hrt
      rw [evalList_eq, hcs_poly, ZMod.natCast_zmod_val, hrt]
    have hinj : Set.InjOn ZMod.val (T₁ : Set (ZMod 11)) := fun _ _ _ _ h ↦ ZMod.val_injective _ h
    have hsub : T₁.image ZMod.val ⊆
        ((List.range 11).filter (fun x : ℕ ↦ evalList cs (x : ZMod 11) == d₁)).toFinset := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨ZMod.val_lt t, hmem_T1 t ht⟩
    have hcard_flt : T₁.card ≤
        ((List.range 11).filter (fun x : ℕ ↦ evalList cs (x : ZMod 11) == d₁)).length := by
      calc
        T₁.card = (T₁.image ZMod.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((List.range 11).filter (fun x : ℕ ↦ evalList cs (x : ZMod 11) == d₁)).toFinset.card :=
          Finset.card_le_card hsub
        _ ≤ ((List.range 11).filter (fun x : ℕ ↦ evalList cs (x : ZMod 11) == d₁)).length :=
          List.toFinset_card_le _
    have hcount_eq :
        ((List.range 11).map fun x : ℕ ↦ evalList cs (x : ZMod 11)).count d₁ =
          ((List.range 11).filter (fun x : ℕ ↦ evalList cs (x : ZMod 11) == d₁)).length := by
      rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
      rfl
    exact hT1_card.trans (hcard_flt.trans_eq hcount_eq.symm)
  rcases hall with hlt | hfalse
  · exact absurd hlt (not_lt.mpr hcount_le)
  · have hsplit_true : canSplitList 7 (subConstList d₁ cs) = true :=
      canSplitList_of_splits h11 7 (subConstList d₁ cs) G₁
        (by rw [length_subConstList d₁ hcs_ne,
          show cs.length = rs.length + 1 from length_monicFromRoots rs, hrs_len])
        (by rw [listToPoly_subConstList d₁ hcs_ne, hcs_poly, hG1])
        hG1_mon hG1_deg hG1_sp
    exact Bool.false_ne_true (hfalse.symm.trans hsplit_true)

private lemma zmod_eleven_seven_ne_zero : (7 : ZMod 11) ≠ 0 := by decide

private lemma card_two_ordered {S : Finset (ZMod 11)} (hcard : S.card = 2) :
    ∃ a b : ZMod 11, a.val < b.val ∧ S = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  have hval : x.val ≠ y.val := fun h ↦ hxy (ZMod.val_injective 11 h)
  rcases lt_or_gt_of_ne hval with hlt | hlt
  · exact ⟨x, y, hlt, rfl⟩
  · exact ⟨y, x, hlt, Finset.pair_comm x y⟩

private lemma card_three_ordered {S : Finset (ZMod 11)} (hcard : S.card = 3) :
    ∃ a b c : ZMod 11, a.val < b.val ∧ b.val < c.val ∧ S = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hvxy : x.val ≠ y.val := fun h ↦ hxy (ZMod.val_injective 11 h)
  have hvxz : x.val ≠ z.val := fun h ↦ hxz (ZMod.val_injective 11 h)
  have hvyz : y.val ≠ z.val := fun h ↦ hyz (ZMod.val_injective 11 h)
  by_cases h1 : x.val < y.val <;> by_cases h2 : y.val < z.val <;> by_cases h3 : x.val < z.val
  · exact ⟨x, y, z, h1, h2, rfl⟩
  · omega
  · exact ⟨x, z, y, h3, by omega,
      by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · exact ⟨z, x, y, by omega, h1,
      by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · exact ⟨y, x, z, by omega, h3,
      by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · exact ⟨y, z, x, h2, by omega,
      by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · omega
  · exact ⟨z, y, x, by omega, by omega,
      by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

private lemma p11_s7_no_pair (h11 : Fact (Nat.Prime 11))
    {F₀ G₀ : (ZMod 11)[X]} (hF0_mon : F₀.Monic) (hG0_mon : G₀.Monic)
    (hF0_deg : F₀.natDegree = 7) (hG0_deg : G₀.natDegree = 7)
    (hF0_sp : F₀.Splits) (hG0_sp : G₀.Splits)
    {d : ZMod 11} (hd : d ≠ 0) (hdiff : F₀ - G₀ = C d)
    (hle_card : F₀.roots.toFinset.card ≤ G₀.roots.toFinset.card) : False := by
  let S₀ := F₀.roots.toFinset
  let T₀ := G₀.roots.toFinset
  change S₀.card ≤ T₀.card at hle_card
  have hF0_roots_card : F₀.roots.card = 7 := hF0_sp.natDegree_eq_card_roots.symm.trans hF0_deg
  have hG0_roots_card : G₀.roots.card = 7 := hG0_sp.natDegree_eq_card_roots.symm.trans hG0_deg
  have hdisj : Disjoint S₀ T₀ := by
    rw [Finset.disjoint_left]
    intro r hrS hrT
    have h1 : F₀.eval r = 0 := (mem_roots hF0_mon.ne_zero).mp (Multiset.mem_toFinset.mp hrS)
    have h2 : G₀.eval r = 0 := (mem_roots hG0_mon.ne_zero).mp (Multiset.mem_toFinset.mp hrT)
    have h3 := congrArg (eval r) hdiff
    rw [eval_sub, h1, h2, sub_zero, eval_C] at h3
    exact hd h3.symm
  have hderiv_eq : F₀.derivative = G₀.derivative := by
    have h0 : (F₀ - G₀).derivative = 0 := by rw [hdiff, derivative_C]
    rwa [derivative_sub, sub_eq_zero] at h0
  have hderiv_coeff6 : F₀.derivative.coeff 6 = (7 : ZMod 11) := by
    rw [coeff_derivative, show (6 : ℕ) + 1 = 7 by decide, ← hF0_deg, coeff_natDegree,
      hF0_mon.leadingCoeff, one_mul]
    norm_num
  have hderiv_ne : F₀.derivative ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : (ZMod 11)[X] ↦ p.coeff 6) h0
    rw [hderiv_coeff6, coeff_zero] at hc
    exact zmod_eleven_seven_ne_zero hc
  have hderiv_deg : F₀.derivative.natDegree ≤ 6 :=
    (natDegree_derivative_le F₀).trans (by omega)
  let m : ZMod 11 → ℕ := fun r ↦
    if r ∈ S₀ then F₀.rootMultiplicity r - 1 else G₀.rootMultiplicity r - 1
  have hdvd_deriv : ∀ r ∈ S₀ ∪ T₀, (X - C r) ^ m r ∣ F₀.derivative := by
    intro r hr
    by_cases hrS : r ∈ S₀
    · simp only [m, hrS, ↓reduceIte]
      have hrm := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero F₀ r hderiv_ne
      exact (pow_dvd_pow (X - C r) hrm).trans (pow_rootMultiplicity_dvd F₀.derivative r)
    · have hrT : r ∈ T₀ := (Finset.mem_union.mp hr).resolve_left hrS
      simp only [m, hrS, ↓reduceIte]
      have hGderiv_ne : G₀.derivative ≠ 0 := hderiv_eq ▸ hderiv_ne
      have hrm :=
        rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero G₀ r hGderiv_ne
      rw [hderiv_eq]
      exact (pow_dvd_pow (X - C r) hrm).trans (pow_rootMultiplicity_dvd G₀.derivative r)
  have hcop : ((S₀ ∪ T₀ : Finset (ZMod 11)) : Set (ZMod 11)).Pairwise
      (Function.onFun IsCoprime fun r ↦ (X - C r) ^ m r) := by
    intro r₁ _ r₂ _ hne
    change IsCoprime ((X - C r₁) ^ m r₁) ((X - C r₂) ^ m r₂)
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow
  have hprod_dvd : (∏ r ∈ S₀ ∪ T₀, (X - C r) ^ m r) ∣ F₀.derivative :=
    Finset.prod_dvd_of_coprime hcop hdvd_deriv
  have hsum_m_le : ∑ r ∈ S₀ ∪ T₀, m r ≤ 6 := by
    have hdeg_le := natDegree_le_of_dvd hprod_dvd hderiv_ne
    have hdeg_prod : (∏ r ∈ S₀ ∪ T₀, (X - C r) ^ m r).natDegree = ∑ r ∈ S₀ ∪ T₀, m r := by
      rw [natDegree_prod _ _ fun r _ ↦ ((monic_X_sub_C r).pow (m r)).ne_zero]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    omega
  have hsum_F0 : (∑ r ∈ S₀, (F₀.rootMultiplicity r - 1)) + S₀.card = 7 := by
    have hsum_eq : (∑ r ∈ S₀, (F₀.rootMultiplicity r - 1)) + S₀.card =
        ∑ r ∈ S₀, F₀.rootMultiplicity r := by
      rw [Finset.card_eq_sum_ones (s := S₀), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel ?_
      rw [← count_roots]
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
    rw [hsum_eq]
    have hc : ∑ r ∈ S₀, F₀.rootMultiplicity r = F₀.roots.card := by
      simp_rw [← count_roots]
      exact Multiset.toFinset_sum_count_eq _
    omega
  have hsum_G0 : (∑ r ∈ T₀, (G₀.rootMultiplicity r - 1)) + T₀.card = 7 := by
    have hsum_eq : (∑ r ∈ T₀, (G₀.rootMultiplicity r - 1)) + T₀.card =
        ∑ r ∈ T₀, G₀.rootMultiplicity r := by
      rw [Finset.card_eq_sum_ones (s := T₀), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel ?_
      rw [← count_roots]
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
    rw [hsum_eq]
    have hc : ∑ r ∈ T₀, G₀.rootMultiplicity r = G₀.roots.card := by
      simp_rw [← count_roots]
      exact Multiset.toFinset_sum_count_eq _
    omega
  have hsum_split :
      (∑ r ∈ S₀ ∪ T₀, m r) =
        (∑ r ∈ S₀, (F₀.rootMultiplicity r - 1)) + ∑ r ∈ T₀, (G₀.rootMultiplicity r - 1) := by
    rw [Finset.sum_union hdisj]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r hr ↦ by simp [m, hr])
      (Finset.sum_congr rfl fun r hr ↦ by
        have hnot : r ∉ S₀ := Finset.disjoint_right.mp hdisj hr
        simp [m, hnot])
  have hcard_sum_ge : 8 ≤ S₀.card + T₀.card := by omega
  have hcard_sum_le : S₀.card + T₀.card ≤ 11 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (ZMod.card 11)
  have hS0_ne : S₀.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] at h0
    rw [h0, Multiset.card_zero] at hF0_roots_card
    omega
  have hS0_le : S₀.card ≤ 5 := by omega
  rcases Nat.eq_or_lt_of_le hS0_ne.card_pos with hS0_1 | hS0_ge2
  · obtain ⟨r₀, hr0⟩ := Finset.card_eq_one.mp hS0_1.symm
    have hF0_eq : F₀ = (X - C r₀) ^ 7 := by
      have hroots_eq : F₀.roots = Multiset.replicate 7 r₀ := by
        ext x
        by_cases hx : x = r₀
        · subst hx
          have hsum_c : ∑ r ∈ S₀, F₀.roots.count r = 7 :=
            (Multiset.toFinset_sum_count_eq _).trans hF0_roots_card
          rw [hr0, Finset.sum_singleton] at hsum_c
          simpa using hsum_c
        · have hnot : x ∉ S₀ := by rw [hr0, Finset.mem_singleton]; exact hx
          have hc0 : F₀.roots.count x = 0 := Multiset.count_eq_zero.mpr (by
            simpa [S₀] using hnot)
          simp [hc0, hx]
      rw [hF0_sp.eq_prod_roots_of_monic hF0_mon, hroots_eq, Multiset.map_replicate,
        Multiset.prod_replicate]
    have hT0_le1 : T₀.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun t₁ ht1 t₂ ht2 ↦ ?_
      have hev1 : G₀.eval t₁ = 0 := (mem_roots hG0_mon.ne_zero).mp (Multiset.mem_toFinset.mp ht1)
      have hev2 : G₀.eval t₂ = 0 := (mem_roots hG0_mon.ne_zero).mp (Multiset.mem_toFinset.mp ht2)
      have hp1 : (t₁ - r₀) ^ 7 = d := by
        have h := congrArg (eval t₁) hdiff
        rw [eval_sub, hF0_eq, eval_pow, eval_sub, eval_X, eval_C, hev1, sub_zero, eval_C] at h
        exact h
      have hp2 : (t₂ - r₀) ^ 7 = d := by
        have h := congrArg (eval t₂) hdiff
        rw [eval_sub, hF0_eq, eval_pow, eval_sub, eval_X, eval_C, hev2, sub_zero, eval_C] at h
        exact h
      have hsub := zmod_eleven_pow_seven_inj (t₁ - r₀) (t₂ - r₀) (hp1.trans hp2.symm)
      exact sub_left_inj.mp hsub
    omega
  · obtain ⟨r₀, hr0, hr0_max⟩ := S₀.exists_max_image (fun r ↦ F₀.roots.count r) hS0_ne
    have hS0_erase_ne : (S₀.erase r₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hr0]
      omega
    obtain ⟨r₁, hr1_mem, hr1_max⟩ :=
      (S₀.erase r₀).exists_max_image (fun r ↦ F₀.roots.count r) hS0_erase_ne
    have hr1 : r₁ ∈ S₀ := (Finset.mem_erase.mp hr1_mem).2
    have hr1_ne : r₁ ≠ r₀ := (Finset.mem_erase.mp hr1_mem).1
    let α : ZMod 11 := (r₁ - r₀)⁻¹
    have hα : α ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hr1_ne)
    let β : ZMod 11 := -α * r₀
    let φ : ZMod 11 → ZMod 11 := fun x ↦ α * x + β
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      dsimp only [φ] at hxy
      exact mul_left_cancel₀ hα (add_right_cancel hxy)
    have hφ0 : φ r₀ = 0 := by simp [φ, β]
    have hφ1 : φ r₁ = 1 := by
      dsimp only [φ, β]
      rw [show α * r₁ + -α * r₀ = α * (r₁ - r₀) by ring]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hr1_ne)
    let F₁ : (ZMod 11)[X] := (F₀.roots.map fun x ↦ X - C (φ x)).prod
    let G₁ : (ZMod 11)[X] := (G₀.roots.map fun x ↦ X - C (φ x)).prod
    have hcomp_prod : ∀ p : (ZMod 11)[X], p.Monic → p.natDegree = 7 → p.Splits →
        ((p.roots.map fun x ↦ X - C (φ x)).prod : (ZMod 11)[X]) =
          C (α ^ 7) * p.comp (C α⁻¹ * (X - C β)) := fun p hp_mon hp_deg hp_sp ↦ by
      have hp_card : p.roots.card = 7 := hp_sp.natDegree_eq_card_roots.symm.trans hp_deg
      conv_rhs => rw [hp_sp.eq_prod_roots_of_monic hp_mon]
      rw [multiset_prod_comp]
      have hconst : C (α ^ 7) = (p.roots.map fun _ ↦ C α).prod := by
        rw [Multiset.map_const', hp_card, Multiset.prod_replicate, map_pow]
      rw [hconst, Multiset.map_map, ← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hα, map_one, one_mul]
      simp only [φ, map_add, map_mul]
      ring
    have hF1_comp := hcomp_prod F₀ hF0_mon hF0_deg hF0_sp
    have hG1_comp := hcomp_prod G₀ hG0_mon hG0_deg hG0_sp
    let d₁ : ZMod 11 := α ^ 7 * d
    have hd1 : d₁ ≠ 0 := mul_ne_zero (pow_ne_zero 7 hα) hd
    have hdiff1 : G₁ = F₁ - C d₁ := by
      have h : F₁ - G₁ = C d₁ := by
        dsimp only [F₁, G₁]
        rw [hF1_comp, hG1_comp, ← mul_sub, ← sub_comp, hdiff, C_comp, ← map_mul]
      rw [← h]; ring
    have hF1_eq : F₁ = (((F₀.roots.map φ).map fun r ↦ X - C r).prod) := by
      simp [F₁, Multiset.map_map]
    have hG1_eq : G₁ = (((G₀.roots.map φ).map fun r ↦ X - C r).prod) := by
      simp [G₁, Multiset.map_map]
    have hF1_roots : F₁.roots = F₀.roots.map φ := by
      rw [hF1_eq, roots_multiset_prod_X_sub_C]
    have hG1_roots : G₁.roots = G₀.roots.map φ := by
      rw [hG1_eq, roots_multiset_prod_X_sub_C]
    have hF1_roots_card : F₁.roots.card = 7 := by
      rw [hF1_roots, Multiset.card_map, hF0_roots_card]
    have hG1_mon : G₁.Monic := by
      rw [hG1_eq]
      exact monic_multiset_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _
    have hG1_sp : G₁.Splits := by
      rw [hG1_eq]
      exact Splits.multisetProd fun p hp ↦ by
        obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
        exact Splits.X_sub_C _
    have hG1_deg : G₁.natDegree = 7 := by
      rw [hG1_sp.natDegree_eq_card_roots, hG1_roots, Multiset.card_map, hG0_roots_card]
    let S₁ := F₁.roots.toFinset
    let T₁ := G₁.roots.toFinset
    have hS1_eq : S₁ = S₀.image φ := by
      simp [S₁, S₀, hF1_roots, Multiset.toFinset_map]
    have hT1_eq : T₁ = T₀.image φ := by
      simp [T₁, T₀, hG1_roots, Multiset.toFinset_map]
    have hS1_card : S₁.card = S₀.card := by
      rw [hS1_eq, Finset.card_image_of_injOn (fun x _ y _ h ↦ hφ_inj h)]
    have hT1_card : T₁.card = T₀.card := by
      rw [hT1_eq, Finset.card_image_of_injOn (fun x _ y _ h ↦ hφ_inj h)]
    have h0_mem : (0 : ZMod 11) ∈ S₁ := by
      rw [hS1_eq]; exact Finset.mem_image.mpr ⟨r₀, hr0, hφ0⟩
    have h1_mem : (1 : ZMod 11) ∈ S₁ := by
      rw [hS1_eq]; exact Finset.mem_image.mpr ⟨r₁, hr1, hφ1⟩
    have hcount_0 : F₁.roots.count 0 = F₀.roots.count r₀ := by
      rw [hF1_roots, ← hφ0, Multiset.count_map_eq_count' φ F₀.roots hφ_inj]
    have hcount_1 : F₁.roots.count 1 = F₀.roots.count r₁ := by
      rw [hF1_roots, ← hφ1, Multiset.count_map_eq_count' φ F₀.roots hφ_inj]
    have hm1_le_m0 : F₁.roots.count 1 ≤ F₁.roots.count 0 := by
      rw [hcount_0, hcount_1]; exact hr0_max r₁ hr1
    have hcount_le_m1 : ∀ x ∈ S₁, x ≠ 0 → F₁.roots.count x ≤ F₁.roots.count 1 := by
      intro x hx hx0
      rw [hS1_eq] at hx
      obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hx
      have hne0 : r ≠ r₀ := fun h ↦ hx0 (h ▸ hφ0)
      rw [hcount_1, hF1_roots, Multiset.count_map_eq_count' φ F₀.roots hφ_inj]
      exact hr1_max r (Finset.mem_erase.mpr ⟨hne0, hrS⟩)
    have hm1_pos : 1 ≤ F₁.roots.count 1 :=
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h1_mem)
    let R₁ : Finset (ZMod 11) := (S₁.erase 0).erase 1
    have h1_er0 : (1 : ZMod 11) ∈ S₁.erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, h1_mem⟩
    have hS1_decomp : S₁ = insert 0 (insert 1 R₁) := by
      rw [Finset.insert_erase h1_er0, Finset.insert_erase h0_mem]
    have h0_not_er0 : (0 : ZMod 11) ∉ insert (1 : ZMod 11) R₁ := by
      simp [R₁, zero_ne_one]
    have h1_not_R1 : (1 : ZMod 11) ∉ R₁ := Finset.notMem_erase 1 _
    have hR1_card : R₁.card + 2 = S₁.card := by
      rw [hS1_decomp, Finset.card_insert_of_notMem h0_not_er0,
        Finset.card_insert_of_notMem h1_not_R1]
    have hR1_props : ∀ r ∈ R₁, r ≠ 0 ∧ r ≠ 1 ∧ 2 ≤ r.val ∧ r.val ≤ 10 ∧
        1 ≤ F₁.roots.count r ∧ F₁.roots.count r ≤ F₁.roots.count 1 := fun r hr ↦ by
      have hr_er0 := Finset.mem_erase.mp hr
      have hr_S1 := Finset.mem_erase.mp hr_er0.2
      have hr0_ne : r ≠ 0 := hr_S1.1
      have hr1_ne : r ≠ 1 := hr_er0.1
      have hlt11 : r.val < 11 := ZMod.val_lt r
      have hv0 : r.val ≠ 0 := fun h ↦ hr0_ne (by rw [← ZMod.natCast_zmod_val r, h]; rfl)
      have hv1 : r.val ≠ 1 := fun h ↦ hr1_ne (by rw [← ZMod.natCast_zmod_val r, h]; rfl)
      have hr_pos : 1 ≤ F₁.roots.count r :=
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr_S1.2)
      exact ⟨hr0_ne, hr1_ne, by omega, by omega, hr_pos, hcount_le_m1 r hr_S1.2 hr0_ne⟩
    have hF1_sum : F₁.roots.count 0 + F₁.roots.count 1 + ∑ r ∈ R₁, F₁.roots.count r = 7 := by
      have htot : ∑ r ∈ S₁, F₁.roots.count r = 7 :=
        (Multiset.toFinset_sum_count_eq _).trans hF1_roots_card
      rw [hS1_decomp, Finset.sum_insert h0_not_er0, Finset.sum_insert h1_not_R1] at htot
      omega
    have hnot_mem_count : ∀ x ∉ S₁, F₁.roots.count x = 0 := fun x hx ↦
      Multiset.count_eq_zero.mpr (by simpa [S₁] using hx)
    have hkill : ∀ (minT : ℕ) (rs : List (ZMod 11)), minT ≤ T₁.card →
        checkPolyNoShift minT rs = true → F₁.roots = (rs : Multiset (ZMod 11)) → False :=
      fun minT rs hminT hchk hroots_eq ↦ by
        have hrs_len : rs.length = 7 := by
          rw [← Multiset.coe_card rs, ← hroots_eq, hF1_roots_card]
        have hF1_prod : F₁ = ((rs : Multiset (ZMod 11)).map fun r ↦ X - C r).prod := by
          rw [hF1_eq, ← hF1_roots, hroots_eq]
        exact count_lt_checkPolyNoShift_absurd h11 hrs_len hchk hF1_prod hd1 hdiff1
          hG1_mon hG1_deg hG1_sp hminT
    have hS1_ge2 : 2 ≤ S₁.card := by omega
    have hS1_le5 : S₁.card ≤ 5 := by omega
    rcases (by omega : S₁.card = 2 ∨ S₁.card = 3 ∨ S₁.card = 4 ∨ S₁.card = 5) with
        h2 | h3 | h4 | h5
    · have hR1_0 : R₁.card = 0 := by omega
      rw [Finset.card_eq_zero.mp hR1_0] at hF1_sum hS1_decomp
      rw [Finset.sum_empty, add_zero] at hF1_sum
      let m0 := F₁.roots.count 0
      let m1 := F₁.roots.count 1
      let rs : List (ZMod 11) := List.replicate m0 0 ++ List.replicate m1 1
      have hrs_cand : rs ∈ candRoots2 := by
        have hcases : (m0 = 6 ∧ m1 = 1) ∨ (m0 = 5 ∧ m1 = 2) ∨ (m0 = 4 ∧ m1 = 3) := by omega
        rcases hcases with ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩
        · simp only [rs, hm0, hm1, candRoots2, List.mem_map]
          exact ⟨(6, 1), by simp, rfl⟩
        · simp only [rs, hm0, hm1, candRoots2, List.mem_map]
          exact ⟨(5, 2), by simp, rfl⟩
        · simp only [rs, hm0, hm1, candRoots2, List.mem_map]
          exact ⟨(4, 3), by simp, rfl⟩
      have hroots_eq : F₁.roots = (rs : Multiset (ZMod 11)) := by
        ext x
        rw [Multiset.coe_count]
        simp only [rs, List.count_append, coe_replicate_count]
        by_cases hx0 : x = 0
        · subst hx0; simp [m0, one_ne_zero]
        · by_cases hx1 : x = 1
          · subst hx1; simp [m1, zero_ne_one]
          · have hnot : x ∉ S₁ := by rw [hS1_decomp]; simp [hx0, hx1]
            rw [hnot_mem_count x hnot]
            simp [Ne.symm hx0, Ne.symm hx1]
      exact hkill 6 rs (by omega) (List.all_eq_true.mp check_candRoots2 rs hrs_cand) hroots_eq
    · have hR1_1 : R₁.card = 1 := by omega
      obtain ⟨r₂, hr2_eq⟩ := Finset.card_eq_one.mp hR1_1
      have hr2_mem : r₂ ∈ R₁ := by rw [hr2_eq]; exact Finset.mem_singleton_self r₂
      obtain ⟨hr2_0, hr2_1, hr2_lo, hr2_hi, hm2_pos, hm2_le⟩ := hR1_props r₂ hr2_mem
      rw [hr2_eq, Finset.sum_singleton] at hF1_sum
      rw [hr2_eq] at hS1_decomp
      let m0 := F₁.roots.count 0
      let m1 := F₁.roots.count 1
      let m2 := F₁.roots.count r₂
      let rs : List (ZMod 11) :=
        List.replicate m0 0 ++ List.replicate m1 1 ++ List.replicate m2 r₂
      have hrs_cand : rs ∈ candRoots3 := by
        have hr2_range : r₂.val ∈ List.range' 2 9 :=
          List.mem_range'.mpr ⟨r₂.val - 2, by omega, by omega⟩
        simp only [candRoots3, List.mem_flatMap, List.mem_map]
        have hcases : (m0 = 5 ∧ m1 = 1 ∧ m2 = 1) ∨ (m0 = 4 ∧ m1 = 2 ∧ m2 = 1) ∨
            (m0 = 3 ∧ m1 = 3 ∧ m2 = 1) ∨ (m0 = 3 ∧ m1 = 2 ∧ m2 = 2) := by omega
        rcases hcases with ⟨hm0, hm1, hm2⟩ | ⟨hm0, hm1, hm2⟩ | ⟨hm0, hm1, hm2⟩ |
            ⟨hm0, hm1, hm2⟩
        · exact ⟨r₂.val, hr2_range, (5, 1, 1), by decide, by simp [rs, hm0, hm1, hm2]⟩
        · exact ⟨r₂.val, hr2_range, (4, 2, 1), by decide, by simp [rs, hm0, hm1, hm2]⟩
        · exact ⟨r₂.val, hr2_range, (3, 3, 1), by decide, by simp [rs, hm0, hm1, hm2]⟩
        · exact ⟨r₂.val, hr2_range, (3, 2, 2), by decide, by simp [rs, hm0, hm1, hm2]⟩
      have hroots_eq : F₁.roots = (rs : Multiset (ZMod 11)) := by
        ext x
        rw [Multiset.coe_count]
        simp only [rs, List.count_append, coe_replicate_count]
        by_cases hx0 : x = 0
        · subst hx0; simp [m0, one_ne_zero, hr2_0]
        · by_cases hx1 : x = 1
          · subst hx1; simp [m1, zero_ne_one, hr2_1]
          · by_cases hx2 : x = r₂
            · subst hx2; simp [m2, hr2_0.symm, hr2_1.symm]
            · have hnot : x ∉ S₁ := by rw [hS1_decomp]; simp [hx0, hx1, hx2]
              rw [hnot_mem_count x hnot]
              simp [Ne.symm hx0, Ne.symm hx1, Ne.symm hx2]
      exact hkill 5 rs (by omega) (List.all_eq_true.mp check_candRoots3 rs hrs_cand) hroots_eq
    · have hR1_2 : R₁.card = 2 := by omega
      obtain ⟨a, b, hab, hR1_eq⟩ := card_two_ordered hR1_2
      have ha_mem : a ∈ R₁ := by rw [hR1_eq]; exact Finset.mem_insert_self a {b}
      have hb_mem : b ∈ R₁ := by
        rw [hR1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hab_ne : a ≠ b := fun h ↦ by have := congrArg ZMod.val h; omega
      obtain ⟨ha0, ha1, halo, hahi, hma_pos, hma_le⟩ := hR1_props a ha_mem
      obtain ⟨hb0, hb1, hblo, hbhi, hmb_pos, hmb_le⟩ := hR1_props b hb_mem
      rw [hR1_eq, Finset.sum_pair hab_ne] at hF1_sum
      rw [hR1_eq] at hS1_decomp
      let m0 := F₁.roots.count 0
      let m1 := F₁.roots.count 1
      let m2 := F₁.roots.count a
      let m3 := F₁.roots.count b
      let rs : List (ZMod 11) :=
        List.replicate m0 0 ++ List.replicate m1 1 ++ List.replicate m2 a ++ List.replicate m3 b
      have hroots_eq : F₁.roots = (rs : Multiset (ZMod 11)) := by
        ext x
        rw [Multiset.coe_count]
        simp only [rs, List.count_append, coe_replicate_count]
        by_cases hx0 : x = 0
        · subst hx0; simp [m0, one_ne_zero, ha0, hb0]
        · by_cases hx1 : x = 1
          · subst hx1; simp [m1, zero_ne_one, ha1, hb1]
          · by_cases hxa : x = a
            · subst hxa; simp [m2, ha0.symm, ha1.symm, hab_ne.symm]
            · by_cases hxb : x = b
              · subst hxb; simp [m3, hb0.symm, hb1.symm, hab_ne]
              · have hnot : x ∉ S₁ := by rw [hS1_decomp]; simp [hx0, hx1, hxa, hxb]
                rw [hnot_mem_count x hnot]
                simp [Ne.symm hx0, Ne.symm hx1, Ne.symm hxa, Ne.symm hxb]
      have hpairs : (a.val, b.val) ∈ pairs2to10 := pairs2to10_mem halo hab hbhi
      have hcases : (m0 = 4 ∧ m1 = 1 ∧ m2 = 1 ∧ m3 = 1) ∨
          (m0 = 3 ∧ m1 = 2 ∧ m2 = 1 ∧ m3 = 1) ∨
          (m0 = 2 ∧ m1 = 2 ∧ m2 = 2 ∧ m3 = 1) ∨
          (m0 = 2 ∧ m1 = 2 ∧ m2 = 1 ∧ m3 = 2) := by omega
      rcases hcases with ⟨hm0, hm1, hm2, hm3⟩ | ⟨hm0, hm1, hm2, hm3⟩ |
          ⟨hm0, hm1, hm2, hm3⟩ | ⟨hm0, hm1, hm2, hm3⟩
      · have hrs_cand : rs ∈ candRoots4a := by
          simp only [candRoots4a, List.mem_flatMap, List.mem_map]
          exact ⟨(a.val, b.val), hpairs, (4, 1, 1, 1), by decide,
            by simp [rs, hm0, hm1, hm2, hm3]⟩
        exact hkill 4 rs (by omega)
          (List.all_eq_true.mp check_candRoots4a rs hrs_cand) hroots_eq
      · have hrs_cand : rs ∈ candRoots4a := by
          simp only [candRoots4a, List.mem_flatMap, List.mem_map]
          exact ⟨(a.val, b.val), hpairs, (3, 2, 1, 1), by decide,
            by simp [rs, hm0, hm1, hm2, hm3]⟩
        exact hkill 4 rs (by omega)
          (List.all_eq_true.mp check_candRoots4a rs hrs_cand) hroots_eq
      · have hrs_cand : rs ∈ candRoots4b := by
          simp only [candRoots4b, List.mem_flatMap, List.mem_map]
          exact ⟨(a.val, b.val), hpairs, (2, 2, 2, 1), by decide,
            by simp [rs, hm0, hm1, hm2, hm3]⟩
        exact hkill 4 rs (by omega)
          (List.all_eq_true.mp check_candRoots4b rs hrs_cand) hroots_eq
      · have hrs_cand : rs ∈ candRoots4b := by
          simp only [candRoots4b, List.mem_flatMap, List.mem_map]
          exact ⟨(a.val, b.val), hpairs, (2, 2, 1, 2), by decide,
            by simp [rs, hm0, hm1, hm2, hm3]⟩
        exact hkill 4 rs (by omega)
          (List.all_eq_true.mp check_candRoots4b rs hrs_cand) hroots_eq
    · have hR1_3 : R₁.card = 3 := by omega
      obtain ⟨a, b, c, hab, hbc, hR1_eq⟩ := card_three_ordered hR1_3
      have ha_mem : a ∈ R₁ := by rw [hR1_eq]; simp
      have hb_mem : b ∈ R₁ := by rw [hR1_eq]; simp
      have hc_mem : c ∈ R₁ := by rw [hR1_eq]; simp
      have hab_ne : a ≠ b := fun h ↦ by have := congrArg ZMod.val h; omega
      have hac_ne : a ≠ c := fun h ↦ by have := congrArg ZMod.val h; omega
      have hbc_ne : b ≠ c := fun h ↦ by have := congrArg ZMod.val h; omega
      obtain ⟨ha0, ha1, halo, hahi, hma_pos, hma_le⟩ := hR1_props a ha_mem
      obtain ⟨hb0, hb1, hblo, hbhi, hmb_pos, hmb_le⟩ := hR1_props b hb_mem
      obtain ⟨hc0, hc1, hclo, hchi, hmc_pos, hmc_le⟩ := hR1_props c hc_mem
      have ha_not : a ∉ ({b, c} : Finset (ZMod 11)) := by simp [hab_ne, hac_ne]
      have hsum_R1 : ∑ r ∈ R₁, F₁.roots.count r =
          F₁.roots.count a + F₁.roots.count b + F₁.roots.count c := by
        rw [hR1_eq, Finset.sum_insert ha_not, Finset.sum_pair hbc_ne, add_assoc]
      rw [hsum_R1] at hF1_sum
      rw [hR1_eq] at hS1_decomp
      let m0 := F₁.roots.count 0
      let m1 := F₁.roots.count 1
      let m2 := F₁.roots.count a
      let m3 := F₁.roots.count b
      let m4 := F₁.roots.count c
      let rs : List (ZMod 11) :=
        List.replicate m0 0 ++ List.replicate m1 1 ++ List.replicate m2 a ++
          List.replicate m3 b ++ List.replicate m4 c
      have hroots_eq : F₁.roots = (rs : Multiset (ZMod 11)) := by
        ext x
        rw [Multiset.coe_count]
        simp only [rs, List.count_append, coe_replicate_count]
        by_cases hx0 : x = 0
        · subst hx0; simp [m0, one_ne_zero, ha0, hb0, hc0]
        · by_cases hx1 : x = 1
          · subst hx1; simp [m1, zero_ne_one, ha1, hb1, hc1]
          · by_cases hxa : x = a
            · subst hxa; simp [m2, ha0.symm, ha1.symm, hab_ne.symm, hac_ne.symm]
            · by_cases hxb : x = b
              · subst hxb; simp [m3, hb0.symm, hb1.symm, hab_ne, hbc_ne.symm]
              · by_cases hxc : x = c
                · subst hxc; simp [m4, hc0.symm, hc1.symm, hac_ne, hbc_ne]
                · have hnot : x ∉ S₁ := by rw [hS1_decomp]; simp [hx0, hx1, hxa, hxb, hxc]
                  rw [hnot_mem_count x hnot]
                  simp [Ne.symm hx0, Ne.symm hx1, Ne.symm hxa, Ne.symm hxb, Ne.symm hxc]
      have htrip : (a.val, b.val, c.val) ∈ triples2to10 := triples2to10_mem halo hab hbc hchi
      have hcases : (m0 = 3 ∧ m1 = 1 ∧ m2 = 1 ∧ m3 = 1 ∧ m4 = 1) ∨
          (m0 = 2 ∧ m1 = 2 ∧ m2 = 1 ∧ m3 = 1 ∧ m4 = 1) := by omega
      rcases hcases with ⟨hm0, hm1, hm2, hm3, hm4⟩ | ⟨hm0, hm1, hm2, hm3, hm4⟩
      · have hrs_cand : rs ∈ candRoots5a := by
          simp only [candRoots5a, List.mem_map]
          exact ⟨(a.val, b.val, c.val), htrip, by simp [rs, hm0, hm1, hm2, hm3, hm4]⟩
        exact hkill 3 rs (by omega)
          (List.all_eq_true.mp check_candRoots5a rs hrs_cand) hroots_eq
      · have hrs_cand : rs ∈ candRoots5b := by
          simp only [candRoots5b, List.mem_map]
          exact ⟨(a.val, b.val, c.val), htrip, by simp [rs, hm0, hm1, hm2, hm3, hm4]⟩
        exact hkill 3 rs (by omega)
          (List.all_eq_true.mp check_candRoots5b rs hrs_cand) hroots_eq

/-- **Subsection 4.5 (`subsec:p=11`)**: `s_7^{(7)}` is not irreplaceable over any finite field `F`
with `Nat.card F = 11`. -/
theorem subsec_p11_s7_not_irreplaceable (F : Type*) [Field F] [Finite F]
    (hcard : Nat.card F = 11) : ¬ IsIrreplaceable F 7 7 := by
  have h11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro hirrF
  have hirr : IsIrreplaceable (ZMod 11) 7 7 :=
    (isIrreplaceable_of_ringEquiv (ringEquivZModOfNatCard F (by decide) hcard)).mpr hirrF
  obtain ⟨v, w, heq, hne⟩ := (lemma_characterization (by decide) le_rfl).mp hirr
  let F₀ : (ZMod 11)[X] := (Finset.univ.val.map fun i : Fin 7 ↦ X - C (v i)).prod
  let G₀ : (ZMod 11)[X] := (Finset.univ.val.map fun i : Fin 7 ↦ X - C (w i)).prod
  have hF0_eq : F₀ = ((Finset.univ.val.map v).map fun r ↦ X - C r).prod := by
    dsimp only [F₀]
    rw [Multiset.map_map]
    rfl
  have hG0_eq : G₀ = ((Finset.univ.val.map w).map fun r ↦ X - C r).prod := by
    dsimp only [G₀]
    rw [Multiset.map_map]
    rfl
  have hF0_mon : F₀.Monic := by
    rw [hF0_eq]; exact monic_multiset_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _
  have hG0_mon : G₀.Monic := by
    rw [hG0_eq]; exact monic_multiset_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _
  have hF0_sp : F₀.Splits := by
    rw [hF0_eq]
    exact Splits.multisetProd fun p hp ↦ by
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
      exact Splits.X_sub_C _
  have hG0_sp : G₀.Splits := by
    rw [hG0_eq]
    exact Splits.multisetProd fun p hp ↦ by
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
      exact Splits.X_sub_C _
  have hF0_roots : F₀.roots = Finset.univ.val.map v := by
    rw [hF0_eq, roots_multiset_prod_X_sub_C]
  have hG0_roots : G₀.roots = Finset.univ.val.map w := by
    rw [hG0_eq, roots_multiset_prod_X_sub_C]
  have hF0_deg : F₀.natDegree = 7 := by
    rw [hF0_sp.natDegree_eq_card_roots, hF0_roots, Multiset.card_map, ← Finset.card_def,
      Finset.card_univ, Fintype.card_fin]
  have hG0_deg : G₀.natDegree = 7 := by
    rw [hG0_sp.natDegree_eq_card_roots, hG0_roots, Multiset.card_map, ← Finset.card_def,
      Finset.card_univ, Fintype.card_fin]
  have hF0_coeff : ∀ j ≤ 7, F₀.coeff (7 - j) =
      (-1 : ZMod 11) ^ j * MvPolynomial.aeval v (MvPolynomial.esymm (Fin 7) (ZMod 11) j) :=
    fun j hj ↦ by
      have hle : 7 - j ≤ F₀.natDegree := by omega
      rw [coeff_eq_esymm_roots_of_splits hF0_sp hle, hF0_mon.leadingCoeff, one_mul, hF0_deg,
        Nat.sub_sub_self hj, hF0_roots, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hG0_coeff : ∀ j ≤ 7, G₀.coeff (7 - j) =
      (-1 : ZMod 11) ^ j * MvPolynomial.aeval w (MvPolynomial.esymm (Fin 7) (ZMod 11) j) :=
    fun j hj ↦ by
      have hle : 7 - j ≤ G₀.natDegree := by omega
      rw [coeff_eq_esymm_roots_of_splits hG0_sp hle, hG0_mon.leadingCoeff, one_mul, hG0_deg,
        Nat.sub_sub_self hj, hG0_roots, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  let d : ZMod 11 := F₀.coeff 0 - G₀.coeff 0
  have hd : d ≠ 0 := fun h0 ↦ by
    have heq0 : F₀.coeff 0 = G₀.coeff 0 := sub_eq_zero.mp h0
    have hf0 := hF0_coeff 7 le_rfl
    have hg0 := hG0_coeff 7 le_rfl
    simp only [Nat.sub_self] at hf0 hg0
    rw [hf0, hg0] at heq0
    exact hne (mul_left_cancel₀ (pow_ne_zero 7 (neg_ne_zero.mpr one_ne_zero)) heq0)
  have hdiff : F₀ - G₀ = C d := by
    ext i
    rw [coeff_sub, coeff_C]
    rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · simp [d]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_pos.ne']
      by_cases hi7 : i < 7
      · let j : ℕ := 7 - i
        have hjIcc : j ∈ Set.Icc 1 7 := ⟨by omega, by omega⟩
        have hji : 7 - j = i := by omega
        have hF := hF0_coeff j hjIcc.2
        have hG := hG0_coeff j hjIcc.2
        rw [hji] at hF hG
        rw [hF, hG, heq j hjIcc (by omega), sub_self]
      · by_cases hi_eq : i = 7
        · subst hi_eq
          have hf7 : F₀.coeff 7 = 1 := by
            rw [← hF0_deg, coeff_natDegree, hF0_mon.leadingCoeff]
          have hg7 : G₀.coeff 7 = 1 := by
            rw [← hG0_deg, coeff_natDegree, hG0_mon.leadingCoeff]
          rw [hf7, hg7, sub_self]
        · have hgt : 7 < i := by omega
          rw [coeff_eq_zero_of_natDegree_lt (hF0_deg ▸ hgt),
            coeff_eq_zero_of_natDegree_lt (hG0_deg ▸ hgt), sub_self]
  rcases le_or_gt F₀.roots.toFinset.card G₀.roots.toFinset.card with hle | hgt
  · exact p11_s7_no_pair h11 hF0_mon hG0_mon hF0_deg hG0_deg hF0_sp hG0_sp hd hdiff hle
  · have hdiff' : G₀ - F₀ = C (-d) := by rw [map_neg, ← hdiff]; ring
    exact p11_s7_no_pair h11 hG0_mon hF0_mon hG0_deg hF0_deg hG0_sp hF0_sp
      (neg_ne_zero.mpr hd) hdiff' hgt.le

end PSSevenProof

end Papers.arxiv_2211_08124
