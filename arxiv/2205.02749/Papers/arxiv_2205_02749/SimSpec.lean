module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02749.Encoding
public import Papers.arxiv_2205_02749.ProofSearch
public import Papers.arxiv_2205_02749.SimMachine
public import Papers.arxiv_2205_02749.SimRel

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Papers.arxiv_2205_02749.SimTables

/-!
# Lockstep Simulation Correctness for `proveVerifierBits`

Proves the single-step lockstep simulation theorem `simStepBits_spec` and the end-to-end
equivalence `proveVerifierBits_eq_proofSearch` showing that `proveVerifierBits` accepts an
encoded standpoint implication `I` and witness `w : List Bool` if and only if `proofSearch`
accepts `I.normalizeStar star` under `coloringOfBits S star I w`.

## Main declarations

- `Papers.arxiv_2205_02749.proveVerifierBits_eq_proofSearch`: exact equivalence between
  `proveVerifierBits` and `(proofSearch star (I.normalizeStar star).antecedent
  (I.normalizeStar star).succedent (coloringOfBits S star I w)).1`.

## Source correspondence

- `proof-search.tex` (Corollary 1, item 3, lines 354--366):
  lockstep simulation of bottom-up proof search by the polynomial-time verifier.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02749

open Computability

private lemma div_mod_mul_add_gen' {m a b : ℕ} (hb : b < m) :
    (a * m + b) / m = a ∧ (a * m + b) % m = b := by
  have hm : 0 < m := Nat.zero_lt_of_lt hb
  exact ⟨by rw [Nat.mul_comm a m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero],
    by rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩

private lemma div_mod_mul_add3 {m K i u j : ℕ} (hu : u < m) (hj : j < K) :
    (i * (m * K) + u * K + j) / (m * K) = i ∧
    ((i * (m * K) + u * K + j) / K) % m = u ∧
    (i * (m * K) + u * K + j) % K = j := by
  have hrem : u * K + j < m * K := by nlinarith
  have hEq : i * (m * K) + u * K + j = (i * m + u) * K + j := by ring
  exact ⟨by rw [Nat.add_assoc]; exact (div_mod_mul_add_gen' hrem).1,
    by rw [hEq, (div_mod_mul_add_gen' hj).1, (div_mod_mul_add_gen' hu).2],
    by rw [hEq]; exact (div_mod_mul_add_gen' hj).2⟩

private lemma simStepBits_spec (S : Type) [Fintype S] [DecidableEq S] (star : S)
    (I : StandpointImplication ℕ S) (w : List Bool)
    {Φ : SearchSequent ℕ S} {st : List Bool}
    (hrel : StateRel S star I Φ st)
    (hAnt : Φ.antecedent = (I.normalizeStar star).antecedent)
    (hK : Φ.nestings.length + 1 ≤ 1 + Fintype.card S + I.succedent.astSize)
    (hU : ∀ (i : Fin (Φ.nestings.length + 1)) χ,
      χ ∈ Φ.component i → χ ∈ (I.normalizeStar star).succedent.subformulas)
    (hNextK : Φ.hasClashBool = false →
      ∀ p, nextSearchStep star (standpointList S)
        (I.normalizeStar star).succedent.subformulaList (coloringOfBits S star I w) Φ = some p →
        p.2.nestings.length + 1 ≤ 1 + Fintype.card S + I.succedent.astSize) :
    let enc := encodeStandpointImplication S I
    let q : SimInput := ((enc, w), simTables S star I)
    let st' := simStepBits (Fintype.card S) (standpointEquivFin S star).1 q st
    (Φ.hasClashBool = true → st'.getD 0 false = true ∧ st'.getD 1 false = true) ∧
    (Φ.hasClashBool = false →
      match nextSearchStep star (standpointList S)
          (I.normalizeStar star).succedent.subformulaList (coloringOfBits S star I w) Φ with
      | none => st'.getD 0 false = true ∧ st'.getD 1 false = false
      | some (_, Φ') => StateRel S star I Φ' st') := by
  let k := Fintype.card S
  let eS := standpointEquivFin S
  let starIdx := (eS star).1
  let enc := encodeStandpointImplication S I
  let t := simTables S star I
  let q : SimInput := ((enc, w), t)
  let m := I.succedent.astSize
  let K := 1 + k + m
  let ψ := (I.normalizeStar star).succedent
  let uList := ψ.subformulaList
  let sList := standpointList S
  let c := coloringOfBits S star I w
  have hm0 : 0 < m := I.succedent.one_le_astSize
  have hK0 : 0 < K := by omega
  have hm_eq : astLen k enc = m := astLen_encodeStandpointImplication S I
  have hK_eq : simK k enc = K := simK_enc S I
  have hmψ : ψ.astSize = m := StandpointImplication.astSize_normalizeStar star I
  have huList : uList.length = m := by simp [uList, hmψ]
  have hsList : sList = (List.finRange k).map eS.symm := by
    dsimp only [sList, k, eS]
    rw [standpointList_def, standpointEquivFin_def]
  have hnd : sList.Nodup := nodup_standpointList S
  have hcov : ∀ s : S, s ∈ sList := mem_standpointList
  have hrel' := hrel
  rw [stateRel_iff] at hrel'
  rcases hrel' with ⟨_, hd0, hact, hsp, hin⟩
  change ∀ i < K, st.getD (2 + i) false = true ↔ i < Φ.nestings.length + 1 at hact
  change ∀ i < K, ∀ s < k, st.getD (2 + K + i * k + s) false = true ↔
    ∃ (j : ℕ) (hj : j < Φ.nestings.length),
      i = j + 1 ∧ (eS (Φ.nestings[j]'hj).standpoint).1 = s at hsp
  change ∀ i < K, ∀ (u : ℕ) (hu : u < m), st.getD (2 + K + K * k + i * m + u) false = true ↔
    ∃ (hi : i < Φ.nestings.length + 1),
      (I.normalizeStar star).succedent.subformulaList[u]'(by simp [m, hu]) ∈
        Φ.component ⟨i, hi⟩ at hin
  have hclash_iff : simHasClash k (q, st) = true ↔ Φ.hasClashBool = true := by
    rw [simHasClash_iff S star I w hrel hK hU, SearchSequent.hasClashBool_eq_true_iff]
  have hmod_lt : ∀ idx, idx % m < m := fun idx ↦ Nat.mod_lt _ hm0
  have hdiv2_lt : ∀ idx, idx < K * m → idx / m < K := fun idx h ↦
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
  have hdiv3_lt : ∀ idx, idx < K * m * K → idx / (m * K) < K := fun idx h ↦
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (m * K) K, ← Nat.mul_assoc]; exact h)
  have hmid3_lt : ∀ idx, (idx / K) % m < m := fun idx ↦ Nat.mod_lt _ hm0
  have hrem3_lt : ∀ idx, idx % K < K := fun idx ↦ Nat.mod_lt _ hK0
  have htag : ∀ {u} (hu : u < m), tagAt k enc u = (uList[u]'(huList ▸ hu)).headTag := fun hu ↦
    tagAt_encodeStandpointImplication S star I hu
  have hnp : ∀ {u} (hu : u < m),
      normPayloadAt k starIdx enc t.normReach u =
        (uList[u]'(huList ▸ hu)).headPayload eS := fun hu ↦
    normPayloadAt_encodeStandpointImplication S star I hu
  have hor_spec : ∀ i (_ : i < K) u (hu : u < m),
      (getAct st i && decide (tagAt k enc u = 2) && getIn k enc st i u &&
        !(getIn k enc st i (u + 1) && getIn k enc st i (rightChildAt k enc t u))) = true ↔
      ∃ hi : i < Φ.nestings.length + 1,
        (match uList[u]'(huList ▸ hu) with
        | .or a b =>
          if decide (Formula.or a b ∈ Φ.component ⟨i, hi⟩) &&
              !decide (a ∈ Φ.component ⟨i, hi⟩ ∧ b ∈ Φ.component ⟨i, hi⟩) then
            some (RawSearchRule.orCand ⟨i, hi⟩ a b)
          else none
        | _ => none).isSome = true := by
    intro i hiK u hu
    simp only [getAct_def, getIn_def, hm_eq, hK_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, hact i hiK, htag hu]
    constructor
    · rintro ⟨⟨⟨hi, htg⟩, hinu⟩, hnot⟩
      cases hψu : uList[u]'(huList ▸ hu) with
      | or a b =>
        obtain ⟨hu1, hu2, hrc, ha, hb⟩ := rightChildAt_eq S star I hu (Or.inl hψu)
        have ha' : uList[u + 1]'(huList ▸ hu1) = a :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
        have hb' : uList[u + 1 + a.astSize]'(huList ▸ hu2) = b :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hb)
        have hmem := ((hin i hiK u hu).mp hinu).2
        have hmem' : Formula.or a b ∈ Φ.component ⟨i, hi⟩ := hψu ▸ hmem
        have hna : ¬ (a ∈ Φ.component ⟨i, hi⟩ ∧ b ∈ Φ.component ⟨i, hi⟩) := by
          rintro ⟨hma, hmb⟩
          have h1 := (hin i hiK (u + 1) hu1).mpr ⟨hi, ha' ▸ hma⟩
          have h2 := (hin i hiK (u + 1 + a.astSize) hu2).mpr ⟨hi, hb' ▸ hmb⟩
          rw [hrc, h1, h2] at hnot; simp at hnot
        exact ⟨hi, by simp [hmem', hna]⟩
      | atom _ | negAtom _ | and _ _ | box _ _ | dia _ _ => simp [hψu] at htg
    · rintro ⟨hi, hsome⟩
      cases hψu : uList[u]'(huList ▸ hu) with
      | or a b =>
        simp only [hψu] at hsome
        split_ifs at hsome with hcond
        · simp only [decide_eq_false_iff_not] at hcond
          obtain ⟨hu1, hu2, hrc, ha, hb⟩ := rightChildAt_eq S star I hu (Or.inl hψu)
          have ha' : uList[u + 1]'(huList ▸ hu1) = a :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
          have hb' : uList[u + 1 + a.astSize]'(huList ▸ hu2) = b :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hb)
          have h1 := (hin i hiK u hu).mpr ⟨hi, hψu ▸ hcond.1⟩
          refine ⟨⟨⟨hi, Formula.headTag_or a b⟩, h1⟩, ?_⟩
          rw [hrc]; simp only [Bool.and_eq_false_iff]
          by_cases hma : a ∈ Φ.component ⟨i, hi⟩
          · right; refine Bool.eq_false_iff.mpr fun h2 ↦ hcond.2 ⟨hma, ?_⟩
            exact hb' ▸ ((hin i hiK (u + 1 + a.astSize) hu2).mp h2).2
          · left; refine Bool.eq_false_iff.mpr fun h1' ↦ hma ?_
            exact ha' ▸ ((hin i hiK (u + 1) hu1).mp h1').2
        · simp at hsome
      | atom _ | negAtom _ | and _ _ | box _ _ | dia _ _ => simp [hψu] at hsome
  have hand_spec : ∀ i (_ : i < K) u (hu : u < m),
      (getAct st i && decide (tagAt k enc u = 3) && getIn k enc st i u &&
        !(getIn k enc st i (u + 1)) && !(getIn k enc st i (rightChildAt k enc t u))) = true ↔
      ∃ hi : i < Φ.nestings.length + 1,
        (match uList[u]'(huList ▸ hu) with
        | .and a b =>
          if decide (Formula.and a b ∈ Φ.component ⟨i, hi⟩) &&
              decide (a ∉ Φ.component ⟨i, hi⟩) && decide (b ∉ Φ.component ⟨i, hi⟩) then
            some (RawSearchRule.andCand ⟨i, hi⟩ a b)
          else none
        | _ => none).isSome = true := by
    intro i hiK u hu
    simp only [getAct_def, getIn_def, hm_eq, hK_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, hact i hiK, htag hu]
    constructor
    · rintro ⟨⟨⟨⟨hi, htg⟩, hinu⟩, hna⟩, hnb⟩
      cases hψu : uList[u]'(huList ▸ hu) with
      | and a b =>
        obtain ⟨hu1, hu2, hrc, ha, hb⟩ := rightChildAt_eq S star I hu (Or.inr hψu)
        have ha' : uList[u + 1]'(huList ▸ hu1) = a :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
        have hb' : uList[u + 1 + a.astSize]'(huList ▸ hu2) = b :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hb)
        have hmem : Formula.and a b ∈ Φ.component ⟨i, hi⟩ := hψu ▸ ((hin i hiK u hu).mp hinu).2
        have hna' : a ∉ Φ.component ⟨i, hi⟩ := fun hm ↦ by
          have h1 := (hin i hiK (u + 1) hu1).mpr ⟨hi, ha' ▸ hm⟩
          rw [h1] at hna; exact Bool.false_ne_true hna.symm
        have hnb' : b ∉ Φ.component ⟨i, hi⟩ := fun hm ↦ by
          have h2 := (hin i hiK (u + 1 + a.astSize) hu2).mpr ⟨hi, hb' ▸ hm⟩
          rw [hrc, h2] at hnb; exact Bool.false_ne_true hnb.symm
        exact ⟨hi, by simp [hmem, hna', hnb']⟩
      | atom _ | negAtom _ | or _ _ | box _ _ | dia _ _ => simp [hψu] at htg
    · rintro ⟨hi, hsome⟩
      cases hψu : uList[u]'(huList ▸ hu) with
      | and a b =>
        simp only [hψu] at hsome
        split_ifs at hsome with hcond
        · obtain ⟨hu1, hu2, hrc, ha, hb⟩ := rightChildAt_eq S star I hu (Or.inr hψu)
          have ha' : uList[u + 1]'(huList ▸ hu1) = a :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
          have hb' : uList[u + 1 + a.astSize]'(huList ▸ hu2) = b :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hb)
          refine ⟨⟨⟨⟨hi, Formula.headTag_and a b⟩, (hin i hiK u hu).mpr ⟨hi, hψu ▸ hcond.1.1⟩⟩,
            Bool.eq_false_iff.mpr fun h1 ↦
              hcond.1.2 (ha' ▸ ((hin i hiK (u + 1) hu1).mp h1).2)⟩,
            by rw [hrc]; exact Bool.eq_false_iff.mpr fun h2 ↦
              hcond.2 (hb' ▸ ((hin i hiK (u + 1 + a.astSize) hu2).mp h2).2)⟩
        · simp at hsome
      | atom _ | negAtom _ | or _ _ | box _ _ | dia _ _ => simp [hψu] at hsome
  let fDia (i : Fin (Φ.nestings.length + 1)) (χ : Formula ℕ S) (j : Fin Φ.nestings.length) :
      Option (RawSearchRule ℕ S Φ) :=
    match χ with
    | .dia s a =>
      if decide (Formula.dia s a ∈ Φ.component i) &&
          (reachInGammaBool sList Φ.antecedent (Φ.nestings.get j).standpoint s ||
            decide (s = star) || reachInGammaBool sList Φ.antecedent star s) &&
          decide (a ∉ (Φ.nestings.get j).formulas) then
        some (.diaCand i j s a)
      else none
    | _ => none
  have hdia_row : ∀ (i : Fin (Φ.nestings.length + 1)) (χ : Formula ℕ S),
      (match χ with
      | .dia s a =>
        if decide (Formula.dia s a ∈ Φ.component i) then
          (List.finRange Φ.nestings.length).findSome? fun j ↦
            if (reachInGammaBool sList Φ.antecedent (Φ.nestings.get j).standpoint s ||
                decide (s = star) || reachInGammaBool sList Φ.antecedent star s) &&
                decide (a ∉ (Φ.nestings.get j).formulas) then
              some (RawSearchRule.diaCand i j s a)
            else none
        else none
      | _ => none) = (List.finRange Φ.nestings.length).findSome? (fDia i χ) := by
    intro i χ
    cases χ with
    | dia s a =>
      dsimp only [fDia]
      by_cases hm : Formula.dia s a ∈ Φ.component i
      · simp [hm]
      · simp only [hm, decide_false, Bool.false_and]
        exact (findSome?_eq_none_of_forall _ _ fun _ _ ↦ rfl).symm
    | atom _ | negAtom _ | or _ _ | and _ _ | box _ _ =>
      exact (findSome?_eq_none_of_forall _ _ fun _ _ ↦ rfl).symm
  have hdia_spec : ∀ i (_ : i < K) u (hu : u < m) j (_ : j < K),
      (decide (j + 1 < K) && getAct st i && getAct st (j + 1) &&
        decide (tagAt k enc u = 5) && getIn k enc st i u &&
        ((List.range k).any fun sj ↦ getSp k enc st (j + 1) sj &&
          (t.reachMat.getD (sj * k + normPayloadAt k starIdx enc t.normReach u) false ||
            decide (normPayloadAt k starIdx enc t.normReach u = starIdx) ||
            t.reachMat.getD (starIdx * k + normPayloadAt k starIdx enc t.normReach u) false)) &&
        !(getIn k enc st (j + 1) (u + 1))) = true ↔
      ∃ (hi : i < Φ.nestings.length + 1) (hj : j < Φ.nestings.length),
        (fDia ⟨i, hi⟩ (uList[u]'(huList ▸ hu)) ⟨j, hj⟩).isSome = true := by
    intro i hiK u hu j hjK
    simp only [getAct_def, getIn_def, getSp_def, hm_eq, hK_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.any_eq_true, List.mem_range, hact i hiK, htag hu]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨hj1K, hi⟩, hactj⟩, htg⟩, hinu⟩, ⟨sj, hsj, hspj, hreach⟩⟩, hna⟩
      have hj1_lt : j + 1 < Φ.nestings.length + 1 := (hact (j + 1) hj1K).mp hactj
      have hj : j < Φ.nestings.length := by omega
      cases hψu : uList[u]'(huList ▸ hu) with
      | dia s a =>
        have hnp_eq : normPayloadAt k starIdx enc t.normReach u = (eS s).1 := by
          rw [hnp hu, hψu, Formula.headPayload_dia]
        have hs : (eS s).1 < k := (eS s).2
        have heq_s : eS.symm ⟨(eS s).1, hs⟩ = s := eS.symm_apply_apply s
        obtain ⟨hu1, ha⟩ := child_unary_eq S star I hu (Or.inr hψu)
        have ha' : uList[u + 1]'(huList ▸ hu1) = a :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
        have hmem : Formula.dia s a ∈ Φ.component ⟨i, hi⟩ := hψu ▸ ((hin i hiK u hu).mp hinu).2
        obtain ⟨j', hj', hjj', hstj⟩ := (hsp (j + 1) hj1K sj hsj).mp hspj
        have hjeq : j' = j := by omega
        subst j'
        have heq_sj : eS.symm ⟨sj, hsj⟩ = (Φ.nestings.get ⟨j, hj'⟩).standpoint := by
          apply eS.injective; apply Fin.ext; simpa [eS, List.get_eq_getElem] using hstj.symm
        have hreach_rel : ReachInGamma Φ.antecedent (Φ.nestings.get ⟨j, hj'⟩).standpoint s ∨
            s = star ∨ ReachInGamma Φ.antecedent star s := by
          rw [hnp_eq] at hreach
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hreach
          rcases hreach with (h1 | h2) | h3
          · left; rw [hAnt, ← heq_sj, ← heq_s]
            exact (reachMat_getD_iff S star I hsj hs).mp h1
          · right; left; exact eS.injective (Fin.ext h2)
          · right; right; rw [hAnt]
            have hrm := (reachMat_getD_iff S star I (eS star).2 hs).mp h3
            have hstar_eq : eS.symm ⟨(eS star).1, (eS star).2⟩ = star :=
              eS.symm_apply_apply star
            rw [hstar_eq, heq_s] at hrm
            exact hrm
        have hna' : a ∉ (Φ.nestings.get ⟨j, hj'⟩).formulas := fun hm ↦ by
          have hcomp : a ∈ Φ.component ⟨j + 1, hj1_lt⟩ := by
            have hfin : (⟨j + 1, hj1_lt⟩ : Fin (Φ.nestings.length + 1)) = Fin.succ ⟨j, hj'⟩ := rfl
            rw [hfin, SearchSequent.component_succ]; exact hm
          have h2 := (hin (j + 1) hj1K (u + 1) hu1).mpr ⟨hj1_lt, ha' ▸ hcomp⟩
          rw [h2] at hna; exact Bool.false_ne_true hna.symm
        refine ⟨hi, hj', ?_⟩
        simp only [List.get_eq_getElem] at hreach_rel hna'
        rcases hreach_rel with h | h | h
        · simp [fDia, hmem, reachInGammaBool_eq_true_iff hnd hcov, hna', h]
        · subst h; simp [fDia, hmem, reachInGammaBool_eq_true_iff hnd hcov, hna']
        · simp [fDia, hmem, reachInGammaBool_eq_true_iff hnd hcov, hna', h]
      | atom _ | negAtom _ | or _ _ | and _ _ | box _ _ => simp [hψu] at htg
    · rintro ⟨hi, hj, hsome⟩
      cases hψu : uList[u]'(huList ▸ hu) with
      | dia s a =>
        simp only [fDia, hψu] at hsome
        split_ifs at hsome with hcond
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            reachInGammaBool_eq_true_iff hnd hcov] at hcond
          have hj1K : j + 1 < K := lt_of_lt_of_le (Nat.succ_lt_succ hj) hK
          have hj1_lt : j + 1 < Φ.nestings.length + 1 := Nat.succ_lt_succ hj
          have hnp_eq : normPayloadAt k starIdx enc t.normReach u = (eS s).1 := by
            rw [hnp hu, hψu, Formula.headPayload_dia]
          have hs : (eS s).1 < k := (eS s).2
          have heq_s : eS.symm ⟨(eS s).1, hs⟩ = s := eS.symm_apply_apply s
          obtain ⟨hu1, ha⟩ := child_unary_eq S star I hu (Or.inr hψu)
          have ha' : uList[u + 1]'(huList ▸ hu1) = a :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
          let sj := (eS (Φ.nestings.get ⟨j, hj⟩).standpoint).1
          have hsj : sj < k := (eS _).2
          have heq_sj : eS.symm ⟨sj, hsj⟩ = (Φ.nestings.get ⟨j, hj⟩).standpoint :=
            eS.symm_apply_apply _
          have hspj : st.getD (2 + K + (j + 1) * k + sj) false = true :=
            (hsp (j + 1) hj1K sj hsj).mpr ⟨j, hj, rfl, by simp [sj, eS, List.get_eq_getElem]⟩
          have hreach : t.reachMat.getD (sj * k + (eS s).1) false = true ∨
              (eS s).1 = starIdx ∨ t.reachMat.getD (starIdx * k + (eS s).1) false = true := by
            rcases hcond.1.2 with (h1 | h2) | h3
            · left; rw [reachMat_getD_iff S star I hsj hs, ← hAnt, heq_sj, heq_s]; exact h1
            · right; left; subst h2; rfl
            · right; right; rw [reachMat_getD_iff S star I (eS star).2 hs, ← hAnt, heq_s]
              simpa [starIdx, eS] using h3
          refine ⟨⟨⟨⟨⟨⟨hj1K, hi⟩, (hact (j + 1) hj1K).mpr hj1_lt⟩, Formula.headTag_dia s a⟩,
            (hin i hiK u hu).mpr ⟨hi, hψu ▸ hcond.1.1⟩⟩,
            ⟨sj, hsj, hspj, by rw [hnp_eq]; simpa [or_assoc] using hreach⟩⟩, ?_⟩
          exact Bool.eq_false_iff.mpr fun h2 ↦ by
            have hcomp : a ∈ Φ.component ⟨j + 1, hj1_lt⟩ :=
              ha' ▸ ((hin (j + 1) hj1K (u + 1) hu1).mp h2).2
            have hfin : (⟨j + 1, hj1_lt⟩ : Fin (Φ.nestings.length + 1)) = Fin.succ ⟨j, hj⟩ := rfl
            rw [hfin, SearchSequent.component_succ] at hcomp
            exact hcond.2 hcomp
        · simp at hsome
      | atom _ | negAtom _ | or _ _ | and _ _ | box _ _ => simp [fDia, hψu] at hsome
  have hdiaS_spec : ∀ i (_ : i < K) u (hu : u < m),
      (getAct st i && decide (tagAt k enc u = 5) &&
        decide (normPayloadAt k starIdx enc t.normReach u = starIdx) &&
        getIn k enc st i u && !(getIn k enc st 0 (u + 1))) = true ↔
      ∃ hi : i < Φ.nestings.length + 1,
        (match uList[u]'(huList ▸ hu) with
        | .dia s a =>
          if _ : s = star then
            if decide (Formula.dia star a ∈ Φ.component ⟨i, hi⟩) && decide (a ∉ Φ.root) then
              some (RawSearchRule.diaStarCand ⟨i, hi⟩ a)
            else none
          else none
        | _ => none).isSome = true := by
    intro i hiK u hu
    simp only [getAct_def, getIn_def, hm_eq, hK_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, hact i hiK, htag hu]
    constructor
    · rintro ⟨⟨⟨⟨hi, htg⟩, hst⟩, hinu⟩, hna⟩
      cases hψu : uList[u]'(huList ▸ hu) with
      | dia s a =>
        have hs_eq : s = star := eS.injective (Fin.ext (by
          rw [hnp hu, hψu, Formula.headPayload_dia] at hst; exact hst))
        subst s
        obtain ⟨hu1, ha⟩ := child_unary_eq S star I hu (Or.inr hψu)
        have ha' : uList[u + 1]'(huList ▸ hu1) = a :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
        have hmem : Formula.dia star a ∈ Φ.component ⟨i, hi⟩ := hψu ▸ ((hin i hiK u hu).mp hinu).2
        have hna' : a ∉ Φ.root := fun hm ↦ by
          have h0 : a ∈ Φ.component 0 := by simpa using hm
          have h1 := (hin 0 hK0 (u + 1) hu1).mpr ⟨Nat.zero_lt_succ _, ha' ▸ h0⟩
          rw [h1] at hna; exact Bool.false_ne_true hna.symm
        exact ⟨hi, by simp [hmem, hna']⟩
      | atom _ | negAtom _ | or _ _ | and _ _ | box _ _ => simp [hψu] at htg
    · rintro ⟨hi, hsome⟩
      cases hψu : uList[u]'(huList ▸ hu) with
      | dia s a =>
        simp only [hψu] at hsome
        split_ifs at hsome with hs hcond
        · subst s
          obtain ⟨hu1, ha⟩ := child_unary_eq S star I hu (Or.inr hψu)
          have ha' : uList[u + 1]'(huList ▸ hu1) = a :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
          refine ⟨⟨⟨⟨hi, Formula.headTag_dia star a⟩,
            by rw [hnp hu, hψu, Formula.headPayload_dia]⟩,
            (hin i hiK u hu).mpr ⟨hi, hψu ▸ hcond.1⟩⟩, ?_⟩
          exact Bool.eq_false_iff.mpr fun h0 ↦ hcond.2 (by
            have hcomp : a ∈ Φ.component 0 := ha' ▸ ((hin 0 hK0 (u + 1) hu1).mp h0).2
            simpa using hcomp)
        · simp at hsome
        · simp at hsome
      | atom _ | negAtom _ | or _ _ | and _ _ | box _ _ => simp [hψu] at hsome
  have hbox_spec : ∀ i (_ : i < K) u (hu : u < m),
      (getAct st i && decide (tagAt k enc u = 4) && getIn k enc st i u &&
        (List.range K).all fun j ↦
          !(decide (j + 1 < K) && getAct st (j + 1) &&
            getSp k enc st (j + 1) (normPayloadAt k starIdx enc t.normReach u) &&
            getIn k enc st (j + 1) (u + 1))) = true ↔
      ∃ hi : i < Φ.nestings.length + 1,
        (match uList[u]'(huList ▸ hu) with
        | .box s a =>
          if decide (Formula.box s a ∈ Φ.component ⟨i, hi⟩) &&
              (List.finRange Φ.nestings.length).all (fun j ↦
                decide ((Φ.nestings.get j).standpoint = s →
                  a ∉ (Φ.nestings.get j).formulas)) then
            some (RawSearchRule.boxCand ⟨i, hi⟩ s a)
          else none
        | _ => none).isSome = true := by
    intro i hiK u hu
    simp only [getAct_def, getIn_def, getSp_def, hm_eq, hK_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.all_eq_true, List.mem_range, List.mem_finRange, hact i hiK, htag hu]
    constructor
    · rintro ⟨⟨⟨hi, htg⟩, hinu⟩, hall⟩
      cases hψu : uList[u]'(huList ▸ hu) with
      | box s a =>
        have hnp_eq : normPayloadAt k starIdx enc t.normReach u = (eS s).1 := by
          rw [hnp hu, hψu, Formula.headPayload_box]
        obtain ⟨hu1, ha⟩ := child_unary_eq S star I hu (Or.inl hψu)
        have ha' : uList[u + 1]'(huList ▸ hu1) = a :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
        have hmem : Formula.box s a ∈ Φ.component ⟨i, hi⟩ := hψu ▸ ((hin i hiK u hu).mp hinu).2
        have hall' : ∀ j : Fin Φ.nestings.length,
            (Φ.nestings.get j).standpoint = s → a ∉ (Φ.nestings.get j).formulas := by
          intro j hjs hma
          have hjK : j.1 < K := lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hK
          have hj1K : j.1 + 1 < K := lt_of_lt_of_le (Nat.succ_lt_succ j.2) hK
          have hj1_lt : j.1 + 1 < Φ.nestings.length + 1 := Nat.succ_lt_succ j.2
          have hspj : st.getD (2 + K + (j.1 + 1) * k + (eS s).1) false = true :=
            (hsp (j.1 + 1) hj1K (eS s).1 (eS s).2).mpr
              ⟨j.1, j.2, rfl, by rw [List.get_eq_getElem] at hjs; rw [hjs]⟩
          have hcomp : a ∈ Φ.component ⟨j.1 + 1, hj1_lt⟩ := by
            have hfin : (⟨j.1 + 1, hj1_lt⟩ : Fin (Φ.nestings.length + 1)) = Fin.succ j := rfl
            rw [hfin, SearchSequent.component_succ]; exact hma
          have hinj := (hin (j.1 + 1) hj1K (u + 1) hu1).mpr ⟨hj1_lt, ha' ▸ hcomp⟩
          have hfalse := hall j.1 hjK
          rw [hnp_eq] at hfalse
          simp only [decide_eq_true hj1K, (hact (j.1 + 1) hj1K).mpr hj1_lt, hspj, hinj,
            Bool.and_self] at hfalse
          exact Bool.false_ne_true hfalse.symm
        exact ⟨hi, by simpa [hmem, List.get_eq_getElem] using hall'⟩
      | atom _ | negAtom _ | or _ _ | and _ _ | dia _ _ => simp [hψu] at htg
    · rintro ⟨hi, hsome⟩
      cases hψu : uList[u]'(huList ▸ hu) with
      | box s a =>
        simp only [hψu] at hsome
        split_ifs at hsome with hcond
        · simp only [true_implies] at hcond
          have hnp_eq : normPayloadAt k starIdx enc t.normReach u = (eS s).1 := by
            rw [hnp hu, hψu, Formula.headPayload_box]
          obtain ⟨hu1, ha⟩ := child_unary_eq S star I hu (Or.inl hψu)
          have ha' : uList[u + 1]'(huList ▸ hu1) = a :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
          refine ⟨⟨⟨hi, Formula.headTag_box s a⟩, (hin i hiK u hu).mpr ⟨hi, hψu ▸ hcond.1⟩⟩,
            fun j _ ↦ ?_⟩
          rw [hnp_eq]
          rw [Bool.eq_false_iff]; intro h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨⟨hj1K, hactj⟩, hspj⟩, hinj⟩
          have hj1_lt : j + 1 < Φ.nestings.length + 1 := (hact (j + 1) hj1K).mp hactj
          obtain ⟨j', hj', hjj', hstj⟩ := (hsp (j + 1) hj1K (eS s).1 (eS s).2).mp hspj
          have hjeq : j' = j := by omega
          subst j'
          have hstand : (Φ.nestings.get ⟨j, hj'⟩).standpoint = s :=
            eS.injective (Fin.ext (by simpa [List.get_eq_getElem] using hstj))
          have hcomp : a ∈ Φ.component ⟨j + 1, hj1_lt⟩ :=
            ha' ▸ ((hin (j + 1) hj1K (u + 1) hu1).mp hinj).2
          have hfin : (⟨j + 1, hj1_lt⟩ : Fin (Φ.nestings.length + 1)) = Fin.succ ⟨j, hj'⟩ := rfl
          rw [hfin, SearchSequent.component_succ] at hcomp
          exact hcond.2 ⟨j, hj'⟩ hstand hcomp
        · simp at hsome
      | atom _ | negAtom _ | or _ _ | and _ _ | dia _ _ => simp [hψu] at hsome
  have hnest_spec : ∀ (sIdx : ℕ) (hs : sIdx < k),
      ((List.range K).all fun j ↦
        !(decide (j + 1 < K) && getAct st (j + 1) && getSp k enc st (j + 1) sIdx)) = true ↔
      (if (List.finRange Φ.nestings.length).all
          (fun j ↦ decide ((Φ.nestings.get j).standpoint ≠ eS.symm ⟨sIdx, hs⟩)) then
        some (RawSearchRule.nestCand (Φ := Φ) (eS.symm ⟨sIdx, hs⟩))
      else none).isSome = true := by
    intro sIdx hs
    simp only [getAct_def, getSp_def, hK_eq, Bool.not_eq_true',
      decide_eq_true_eq, List.all_eq_true, List.mem_range, List.mem_finRange]
    constructor
    · intro hall
      have hall' : ∀ j : Fin Φ.nestings.length,
          (Φ.nestings.get j).standpoint ≠ eS.symm ⟨sIdx, hs⟩ := by
        intro j heq
        have hjK : j.1 < K := lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hK
        have hj1K : j.1 + 1 < K := lt_of_lt_of_le (Nat.succ_lt_succ j.2) hK
        have hj1_lt : j.1 + 1 < Φ.nestings.length + 1 := Nat.succ_lt_succ j.2
        have hspj := (hsp (j.1 + 1) hj1K sIdx hs).mpr ⟨j.1, j.2, rfl, by
          rw [List.get_eq_getElem] at heq; rw [heq]; simp [eS]⟩
        have hfalse := hall j.1 hjK
        simp only [decide_eq_true hj1K, (hact (j.1 + 1) hj1K).mpr hj1_lt, hspj,
          Bool.and_self] at hfalse
        exact Bool.false_ne_true hfalse.symm
      have hall'' : ∀ x : Fin Φ.nestings.length,
          Φ.nestings[x.1].standpoint ≠ eS.symm ⟨sIdx, hs⟩ := by
        simpa [List.get_eq_getElem] using hall'
      simp [hall'']
    · intro hsome
      split_ifs at hsome with hall
      · simp only [true_implies] at hall
        intro j _
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨hj1K, hactj⟩, hspj⟩
        have hj1_lt : j + 1 < Φ.nestings.length + 1 := (hact (j + 1) hj1K).mp hactj
        obtain ⟨j', hj', hjj', hstj⟩ := (hsp (j + 1) hj1K sIdx hs).mp hspj
        have hjeq : j' = j := by omega
        subst j'
        exact hall ⟨j, hj'⟩ (eS.injective (Fin.ext (by
          simpa [List.get_eq_getElem, eS] using hstj)))
      · simp at hsome
  have hq1 : q.1.1 = enc := rfl
  have hq12 : q.1.2 = w := rfl
  have hq2 : q.2 = t := rfl
  constructor
  · intro hcl
    change (simStepBits k starIdx q st).getD 0 false = true ∧
      (simStepBits k starIdx q st).getD 1 false = true
    rw [simStepBits_def]; dsimp only
    simp only [hd0, Bool.false_eq_true, ↓reduceIte, hclash_iff.mpr hcl]
    exact stateRel_setDoneBits S I st true
  · intro hncl
    have hclF : simHasClash k (q, st) = false := Bool.eq_false_iff.mpr fun ht ↦ by
      have h := hclash_iff.mp ht
      rw [hncl] at h
      exact Bool.false_ne_true h
    change match nextSearchStep star sList uList c Φ with
      | none => (simStepBits k starIdx q st).getD 0 false = true ∧
          (simStepBits k starIdx q st).getD 1 false = false
      | some (_, Φ') => StateRel S star I Φ' (simStepBits k starIdx q st)
    rw [simStepBits_def]; dsimp only
    simp only [hd0, Bool.false_eq_true, ↓reduceIte, hclF, hq1, hq12, hq2, hm_eq, hK_eq]
    let fOr (i : Fin (Φ.nestings.length + 1)) (χ : Formula ℕ S) :
        Option (RawSearchRule ℕ S Φ) :=
      match χ with
      | .or a b =>
        if decide (Formula.or a b ∈ Φ.component i) &&
            !decide (a ∈ Φ.component i ∧ b ∈ Φ.component i) then
          some (RawSearchRule.orCand i a b)
        else none
      | _ => none
    let fAnd (i : Fin (Φ.nestings.length + 1)) (χ : Formula ℕ S) :
        Option (RawSearchRule ℕ S Φ) :=
      match χ with
      | .and a b =>
        if decide (Formula.and a b ∈ Φ.component i) &&
            decide (a ∉ Φ.component i) && decide (b ∉ Φ.component i) then
          some (RawSearchRule.andCand i a b)
        else none
      | _ => none
    let fDiaS (i : Fin (Φ.nestings.length + 1)) (χ : Formula ℕ S) :
        Option (RawSearchRule ℕ S Φ) :=
      match χ with
      | .dia s a =>
        if _ : s = star then
          if decide (Formula.dia star a ∈ Φ.component i) && decide (a ∉ Φ.root) then
            some (RawSearchRule.diaStarCand i a)
          else none
        else none
      | _ => none
    let fBox (i : Fin (Φ.nestings.length + 1)) (χ : Formula ℕ S) :
        Option (RawSearchRule ℕ S Φ) :=
      match χ with
      | .box s a =>
        if decide (Formula.box s a ∈ Φ.component i) &&
            (List.finRange Φ.nestings.length).all (fun j ↦
              decide ((Φ.nestings.get j).standpoint = s →
                a ∉ (Φ.nestings.get j).formulas)) then
          some (RawSearchRule.boxCand i s a)
        else none
      | _ => none
    let sOr := (List.finRange (Φ.nestings.length + 1)).findSome? fun i ↦ uList.findSome? (fOr i)
    let sAnd := (List.finRange (Φ.nestings.length + 1)).findSome? fun i ↦
      uList.findSome? (fAnd i)
    let sDia := (List.finRange (Φ.nestings.length + 1)).findSome? fun i ↦
      uList.findSome? fun χ ↦ (List.finRange Φ.nestings.length).findSome? (fDia i χ)
    let sDiaS := (List.finRange (Φ.nestings.length + 1)).findSome? fun i ↦
      uList.findSome? (fDiaS i)
    let sBox := (List.finRange (Φ.nestings.length + 1)).findSome? fun i ↦
      uList.findSome? (fBox i)
    let sNest := sList.findSome? fun s ↦
      if (List.finRange Φ.nestings.length).all
          (fun j ↦ decide ((Φ.nestings.get j).standpoint ≠ s)) then
        some (RawSearchRule.nestCand (Φ := Φ) s)
      else none
    have hsel_chain : selectRawRule star sList uList Φ =
        sOr.orElse (fun _ ↦ sAnd.orElse (fun _ ↦ sDia.orElse (fun _ ↦
          sDiaS.orElse (fun _ ↦ sBox.orElse (fun _ ↦ sNest))))) := by
      rw [selectRawRule_def]
      dsimp only
      rw [show ((List.finRange (Φ.nestings.length + 1)).findSome? _) = sOr from by
        congr 1; funext i; congr 1; funext χ; cases χ <;> rfl]
      rw [show ((List.finRange (Φ.nestings.length + 1)).findSome? _) = sAnd from by
        congr 1; funext i; congr 1; funext χ; cases χ <;> rfl]
      rw [show ((List.finRange (Φ.nestings.length + 1)).findSome? _) = sDia from by
        congr 1; funext i; congr 1; funext χ; rw [← hdia_row i χ]
        cases χ with
        | dia s a => dsimp only
        | atom _ | negAtom _ | or _ _ | and _ _ | box _ _ => rfl]
      rw [show ((List.finRange (Φ.nestings.length + 1)).findSome? _) = sDiaS from by
        congr 1; funext i; congr 1; funext χ
        cases χ with
        | dia s a => dsimp only
        | atom _ | negAtom _ | or _ _ | and _ _ | box _ _ => rfl]
      rw [show ((List.finRange (Φ.nestings.length + 1)).findSome? _) = sBox from by
        congr 1; funext i; congr 1; funext χ; cases χ <;> rfl]
      generalize sOr = o1
      generalize sAnd = o2
      generalize sDia = o3
      generalize sDiaS = o4
      generalize sBox = o5
      cases o1 with
      | some _ => rfl
      | none =>
        cases o2 with
        | some _ => rfl
        | none =>
          cases o3 with
          | some _ => rfl
          | none =>
            cases o4 with
            | some _ => rfl
            | none => cases o5 <;> rfl
    rw [nextSearchStep_def, hsel_chain]
    have hor_lex := findSome_lex2 K m (Φ.nestings.length + 1) hm0 hK uList huList
      (fun idx ↦ let i := idx / m; let u := idx % m
        getAct st i && decide (tagAt k enc u = 2) && getIn k enc st i u &&
          !(getIn k enc st i (u + 1) && getIn k enc st i (rightChildAt k enc t u)))
      fOr
      (fun i hiK u hu ↦ by
        obtain ⟨hdiv, hmod⟩ := div_mod_mul_add_gen' hu (a := i)
        simpa [hdiv, hmod, fOr] using hor_spec i hiK u hu)
    let predOr : Unit × ℕ → Bool := fun (_, idx) ↦
      let i := idx / m; let u := idx % m
      getAct st i && decide (tagAt k enc u = 2) && getIn k enc st i u &&
        !(getIn k enc st i (u + 1) && getIn k enc st i (rightChildAt k enc t u))
    let rOr := firstLT (fun _ : Unit ↦ K * m) predOr ()
    have hOr_eq : simOrIdx k (q, st) = rOr := by
      dsimp only [rOr, predOr]
      rw [simOrIdx_def, firstLT_def, firstLT_def]; dsimp only
      simp only [hq1, hq2, hK_eq, hm_eq]
    rw [hOr_eq]
    by_cases horLt : rOr < K * m
    · simp only [decide_eq_true horLt, ↓reduceIte]
      obtain ⟨hi, hu, hstepOr⟩ := hor_lex.1 horLt
      have horSome := firstLT_spec (firstLT_lt_iff_exists.mp horLt) |>.2.1
      dsimp only [predOr] at horSome
      have ⟨_, hsomeOr⟩ := (hor_spec _ (hdiv2_lt _ horLt) _ hu).mp horSome
      have hu' : rOr % m < uList.length := Nat.lt_of_lt_of_eq hu huList.symm
      cases hψu : uList[rOr % m]'hu' with
      | or a b =>
        rw [hψu] at hstepOr hsomeOr
        dsimp only [fOr] at hstepOr
        dsimp only at hsomeOr
        split_ifs at hsomeOr with hcond
        · have hstepOr' : sOr = some (RawSearchRule.orCand ⟨rOr / m, hi⟩ a b) := by
            dsimp only [sOr]
            split_ifs at hstepOr with hif
            · exact hstepOr
            · exact False.elim (hif hcond)
          rw [hstepOr', Option.orElse_some, Option.map_some, RawSearchRule.apply_orCand]
          dsimp only
          obtain ⟨hu1, hu2, hrc, ha, hb⟩ := rightChildAt_eq S star I hu (Or.inl hψu)
          have ha' : uList[rOr % m + 1]'(Nat.lt_of_lt_of_eq hu1 huList.symm) = a :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
          have hb' : uList[rOr % m + 1 + a.astSize]'(Nat.lt_of_lt_of_eq hu2 huList.symm) = b :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hb)
          rw [hrc]
          have hs := stateRel_addFormulasBits S star I hrel ⟨rOr / m, hi⟩ true hu1 (fun _ ↦ hu2)
          dsimp only at hs
          simp only [↓reduceDIte] at hs
          dsimp only [uList, ψ] at ha' hb'
          rw [ha', hb'] at hs
          exact hs
        · simp at hsomeOr
      | atom _ | negAtom _ | and _ _ | box _ _ | dia _ _ =>
        rw [hψu] at hsomeOr; simp at hsomeOr
    · have horGe : K * m ≤ rOr := by omega
      simp only [decide_eq_false (by omega : ¬ rOr < K * m), Bool.false_eq_true, ↓reduceIte]
      have hnoneOr : sOr = none := hor_lex.2 horGe
      rw [hnoneOr, Option.orElse_none]
      have hand_lex := findSome_lex2 K m (Φ.nestings.length + 1) hm0 hK uList huList
        (fun idx ↦ let i := idx / m; let u := idx % m
          getAct st i && decide (tagAt k enc u = 3) && getIn k enc st i u &&
            !(getIn k enc st i (u + 1)) && !(getIn k enc st i (rightChildAt k enc t u)))
        fAnd
        (fun i hiK u hu ↦ by
          obtain ⟨hdiv, hmod⟩ := div_mod_mul_add_gen' hu (a := i)
          simpa [hdiv, hmod, fAnd] using hand_spec i hiK u hu)
      let predAnd : Unit × ℕ → Bool := fun (_, idx) ↦
        let i := idx / m; let u := idx % m
        getAct st i && decide (tagAt k enc u = 3) && getIn k enc st i u &&
          !(getIn k enc st i (u + 1)) && !(getIn k enc st i (rightChildAt k enc t u))
      let rAnd := firstLT (fun _ : Unit ↦ K * m) predAnd ()
      have hAnd_eq : simAndIdx k (q, st) = rAnd := by
        dsimp only [rAnd, predAnd]
        rw [simAndIdx_def, firstLT_def, firstLT_def]; dsimp only
        simp only [hq1, hq2, hK_eq, hm_eq]
      rw [hAnd_eq]
      by_cases handLt : rAnd < K * m
      · simp only [decide_eq_true handLt, ↓reduceIte]
        obtain ⟨hi, hu, hstepAnd⟩ := hand_lex.1 handLt
        have handSome := firstLT_spec (firstLT_lt_iff_exists.mp handLt) |>.2.1
        dsimp only [predAnd] at handSome
        have ⟨_, hsomeAnd⟩ := (hand_spec _ (hdiv2_lt _ handLt) _ hu).mp handSome
        have hu' : rAnd % m < uList.length := Nat.lt_of_lt_of_eq hu huList.symm
        cases hψu : uList[rAnd % m]'hu' with
        | and a b =>
          rw [hψu] at hstepAnd hsomeAnd
          dsimp only [fAnd] at hstepAnd
          dsimp only at hsomeAnd
          split_ifs at hsomeAnd with hcond
          · have hstepAnd' : sAnd = some (RawSearchRule.andCand ⟨rAnd / m, hi⟩ a b) := by
              dsimp only [sAnd]
              split_ifs at hstepAnd with hif
              · exact hstepAnd
              · exact False.elim (hif hcond)
            rw [hstepAnd', Option.orElse_some, Option.map_some, RawSearchRule.apply_andCand]
            dsimp only
            obtain ⟨hu1, hu2, hrc, ha, hb⟩ := rightChildAt_eq S star I hu (Or.inr hψu)
            have ha' : uList[rAnd % m + 1]'(Nat.lt_of_lt_of_eq hu1 huList.symm) = a :=
              Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
            have hb' : uList[rAnd % m + 1 + a.astSize]'(Nat.lt_of_lt_of_eq hu2 huList.symm) =
                b :=
              Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hb)
            have hch_eq : w.getD (rAnd / m * m + repAt k enc t (rAnd % m)) false =
                c (rAnd / m) (.and a b) := by
              dsimp only [c, ψ]
              rw [repAt_eq_coloringIdx S star I hu, coloringOfBits_def]
              have hlen_sub : rAnd % m < (I.normalizeStar star).succedent.subformulaList.length :=
                by rw [Formula.length_subformulaList, hmψ]; exact hu
              have hsub : (I.normalizeStar star).succedent.subformulaList[rAnd % m]'hlen_sub =
                  .and a b := hψu
              dsimp only [rAnd, predAnd] at hsub
              dsimp only
              simp only [hsub]
              rw [StandpointImplication.astSize_normalizeStar]
              dsimp only [m]
              refine congrArg (fun p ↦ w.getD
                (rAnd / I.succedent.astSize * I.succedent.astSize +
                  firstLT (fun _ ↦ I.succedent.astSize) p ()) false) ?_
              funext x
              by_cases hx :
                  (I.normalizeStar star).succedent.subformulaList[x.2]? = some (.and a b) <;>
                simp [hx]
            rw [hch_eq, hrc]
            cases hcval : c (rAnd / m) (.and a b)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hs := stateRel_addFormulasBits S star I hrel ⟨rAnd / m, hi⟩ false hu1
                (n2 := 0) (fun h ↦ by simp at h)
              dsimp only at hs
              simp only [Bool.false_eq_true, ↓reduceDIte] at hs
              dsimp only [uList, ψ] at ha'
              rw [ha'] at hs
              exact hs
            · simp only [↓reduceIte]
              have hs := stateRel_addFormulasBits S star I hrel ⟨rAnd / m, hi⟩ false hu2
                (n2 := 0) (fun h ↦ by simp at h)
              dsimp only at hs
              simp only [Bool.false_eq_true, ↓reduceDIte] at hs
              dsimp only [uList, ψ] at hb'
              rw [hb'] at hs
              exact hs
          · simp at hsomeAnd
        | atom _ | negAtom _ | or _ _ | box _ _ | dia _ _ =>
          rw [hψu] at hsomeAnd; simp at hsomeAnd
      · have handGe : K * m ≤ rAnd := by omega
        simp only [decide_eq_false (by omega : ¬ rAnd < K * m), Bool.false_eq_true, ↓reduceIte]
        have hnoneAnd : sAnd = none := hand_lex.2 handGe
        rw [hnoneAnd, Option.orElse_none]
        have hdia_lex := findSome_lex3 K m (Φ.nestings.length + 1) Φ.nestings.length
          hm0 hK0 hK (by omega) uList huList
          (fun idx ↦ let i := idx / (m * K); let u := (idx / K) % m; let j := idx % K
            let sIdx := normPayloadAt k starIdx enc t.normReach u
            decide (j + 1 < K) && getAct st i && getAct st (j + 1) &&
              decide (tagAt k enc u = 5) && getIn k enc st i u &&
              ((List.range k).any fun sj ↦ getSp k enc st (j + 1) sj &&
                (t.reachMat.getD (sj * k + sIdx) false || decide (sIdx = starIdx) ||
                  t.reachMat.getD (starIdx * k + sIdx) false)) &&
              !(getIn k enc st (j + 1) (u + 1)))
          fDia
          (fun i hiK u hu j hjK ↦ by
            obtain ⟨h1, h2, h3⟩ := div_mod_mul_add3 hu hjK (m := m) (K := K) (i := i)
            simpa [h1, h2, h3] using hdia_spec i hiK u hu j hjK)
        let predDia : Unit × ℕ → Bool := fun (_, idx) ↦
          let i := idx / (m * K); let u := (idx / K) % m; let j := idx % K
          let sIdx := normPayloadAt k starIdx enc t.normReach u
          decide (j + 1 < K) && getAct st i && getAct st (j + 1) &&
            decide (tagAt k enc u = 5) && getIn k enc st i u &&
            ((List.range k).any fun sj ↦ getSp k enc st (j + 1) sj &&
              (t.reachMat.getD (sj * k + sIdx) false || decide (sIdx = starIdx) ||
                t.reachMat.getD (starIdx * k + sIdx) false)) &&
            !(getIn k enc st (j + 1) (u + 1))
        let rDia := firstLT (fun _ : Unit ↦ K * m * K) predDia ()
        have hDia_eq : simDiaIdx k starIdx (q, st) = rDia := by
          dsimp only [rDia, predDia]
          rw [simDiaIdx_def, firstLT_def, firstLT_def]; dsimp only
          simp only [hq1, hq2, hK_eq, hm_eq]
        rw [hDia_eq]
        by_cases hdiaLt : rDia < K * m * K
        · simp only [decide_eq_true hdiaLt, ↓reduceIte]
          obtain ⟨hi, hu, hj, hstepDia⟩ := hdia_lex.1 hdiaLt
          have hdiaSome := firstLT_spec (firstLT_lt_iff_exists.mp hdiaLt) |>.2.1
          dsimp only [predDia] at hdiaSome
          have ⟨_, _, hsomeDia⟩ :=
            (hdia_spec _ (hdiv3_lt _ hdiaLt) _ hu _ (hrem3_lt _)).mp hdiaSome
          have hu' : (rDia / K) % m < uList.length := Nat.lt_of_lt_of_eq hu huList.symm
          cases hψu : uList[(rDia / K) % m]'hu' with
          | dia s a =>
            rw [hψu] at hstepDia hsomeDia
            dsimp only [fDia] at hstepDia hsomeDia
            split_ifs at hsomeDia with hcond
            · have hstepDia' : sDia =
                  some (RawSearchRule.diaCand ⟨rDia / (m * K), hi⟩ ⟨rDia % K, hj⟩ s a) := by
                dsimp only [sDia]
                split_ifs at hstepDia with hif
                · exact hstepDia
                · exact False.elim (hif hcond)
              rw [hstepDia', Option.orElse_some, Option.map_some, RawSearchRule.apply_diaCand]
              dsimp only
              obtain ⟨hu1, ha⟩ := child_unary_eq S star I hu (Or.inr hψu)
              have ha' : uList[(rDia / K) % m + 1]'(Nat.lt_of_lt_of_eq hu1 huList.symm) = a :=
                Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
              have hs := stateRel_addFormulasBits S star I hrel
                ⟨rDia % K + 1, Nat.succ_lt_succ hj⟩ false hu1 (n2 := 0) (fun h ↦ by simp at h)
              dsimp only at hs
              simp only [Bool.false_eq_true, ↓reduceDIte] at hs
              dsimp only [uList, ψ] at ha'
              rw [ha'] at hs
              exact hs
            · simp at hsomeDia
          | atom _ | negAtom _ | or _ _ | and _ _ | box _ _ =>
            rw [hψu] at hsomeDia; simp [fDia] at hsomeDia
        · have hdiaGe : K * m * K ≤ rDia := by omega
          simp only [decide_eq_false (by omega : ¬ rDia < K * m * K), Bool.false_eq_true,
            ↓reduceIte]
          have hnoneDia : sDia = none := hdia_lex.2 hdiaGe
          rw [hnoneDia, Option.orElse_none]
          have hdiaS_lex := findSome_lex2 K m (Φ.nestings.length + 1) hm0 hK uList huList
            (fun idx ↦ let i := idx / m; let u := idx % m
              getAct st i && decide (tagAt k enc u = 5) &&
                decide (normPayloadAt k starIdx enc t.normReach u = starIdx) &&
                getIn k enc st i u && !(getIn k enc st 0 (u + 1)))
            fDiaS
            (fun i hiK u hu ↦ by
              obtain ⟨hdiv, hmod⟩ := div_mod_mul_add_gen' hu (a := i)
              simpa [hdiv, hmod, fDiaS] using hdiaS_spec i hiK u hu)
          let predDiaS : Unit × ℕ → Bool := fun (_, idx) ↦
            let i := idx / m; let u := idx % m
            getAct st i && decide (tagAt k enc u = 5) &&
              decide (normPayloadAt k starIdx enc t.normReach u = starIdx) &&
              getIn k enc st i u && !(getIn k enc st 0 (u + 1))
          let rDiaS := firstLT (fun _ : Unit ↦ K * m) predDiaS ()
          have hDiaS_eq : simDiaStarIdx k starIdx (q, st) = rDiaS := by
            dsimp only [rDiaS, predDiaS]
            rw [simDiaStarIdx_def, firstLT_def, firstLT_def]; dsimp only
            simp only [hq1, hq2, hK_eq, hm_eq]
          rw [hDiaS_eq]
          by_cases hdiaSLt : rDiaS < K * m
          · simp only [decide_eq_true hdiaSLt, ↓reduceIte]
            obtain ⟨hi, hu, hstepDiaS⟩ := hdiaS_lex.1 hdiaSLt
            have hdiaSSome := firstLT_spec (firstLT_lt_iff_exists.mp hdiaSLt) |>.2.1
            dsimp only [predDiaS] at hdiaSSome
            have ⟨_, hsomeDiaS⟩ := (hdiaS_spec _ (hdiv2_lt _ hdiaSLt) _ hu).mp hdiaSSome
            have hu' : rDiaS % m < uList.length := Nat.lt_of_lt_of_eq hu huList.symm
            cases hψu : uList[rDiaS % m]'hu' with
            | dia s a =>
              rw [hψu] at hstepDiaS hsomeDiaS
              dsimp only [fDiaS] at hstepDiaS
              dsimp only at hsomeDiaS
              split_ifs at hsomeDiaS with hs hcond
              · subst s
                have hstepDiaS' : sDiaS = some (RawSearchRule.diaStarCand ⟨rDiaS / m, hi⟩ a) := by
                  dsimp only [sDiaS]
                  simp only [↓reduceDIte] at hstepDiaS
                  split_ifs at hstepDiaS with hif
                  · exact hstepDiaS
                  · exact False.elim (hif hcond)
                rw [hstepDiaS', Option.orElse_some, Option.map_some,
                  RawSearchRule.apply_diaStarCand]
                dsimp only
                obtain ⟨hu1, ha⟩ := child_unary_eq S star I hu (Or.inr hψu)
                have ha' : uList[rDiaS % m + 1]'(Nat.lt_of_lt_of_eq hu1 huList.symm) = a :=
                  Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
                have hs := stateRel_addFormulasBits S star I hrel
                  0 false hu1 (n2 := 0) (fun h ↦ by simp at h)
                dsimp only at hs
                simp only [Bool.false_eq_true, ↓reduceDIte] at hs
                dsimp only [uList, ψ] at ha'
                rw [ha'] at hs
                exact hs
              · simp at hsomeDiaS
              · simp at hsomeDiaS
            | atom _ | negAtom _ | or _ _ | and _ _ | box _ _ =>
              rw [hψu] at hsomeDiaS; simp at hsomeDiaS
          · have hdiaSGe : K * m ≤ rDiaS := by omega
            simp only [decide_eq_false (by omega : ¬ rDiaS < K * m), Bool.false_eq_true, ↓reduceIte]
            have hnoneDiaS : sDiaS = none := hdiaS_lex.2 hdiaSGe
            rw [hnoneDiaS, Option.orElse_none]
            have hbox_lex := findSome_lex2 K m (Φ.nestings.length + 1) hm0 hK uList huList
              (fun idx ↦ let i := idx / m; let u := idx % m
                getAct st i && decide (tagAt k enc u = 4) && getIn k enc st i u &&
                  (List.range K).all fun j ↦
                    !(decide (j + 1 < K) && getAct st (j + 1) &&
                      getSp k enc st (j + 1) (normPayloadAt k starIdx enc t.normReach u) &&
                      getIn k enc st (j + 1) (u + 1)))
              fBox
              (fun i hiK u hu ↦ by
                obtain ⟨hdiv, hmod⟩ := div_mod_mul_add_gen' hu (a := i)
                simpa [hdiv, hmod, fBox] using hbox_spec i hiK u hu)
            let predBox : Unit × ℕ → Bool := fun (_, idx) ↦
              let i := idx / m; let u := idx % m
              getAct st i && decide (tagAt k enc u = 4) && getIn k enc st i u &&
                (List.range K).all fun j ↦
                  !(decide (j + 1 < K) && getAct st (j + 1) &&
                    getSp k enc st (j + 1) (normPayloadAt k starIdx enc t.normReach u) &&
                    getIn k enc st (j + 1) (u + 1))
            let rBox := firstLT (fun _ : Unit ↦ K * m) predBox ()
            have hBox_eq : simBoxIdx k starIdx (q, st) = rBox := by
              dsimp only [rBox, predBox]
              rw [simBoxIdx_def, firstLT_def, firstLT_def]; dsimp only
              simp only [hq1, hq2, hK_eq, hm_eq]
            rw [hBox_eq]
            by_cases hboxLt : rBox < K * m
            · simp only [decide_eq_true hboxLt, ↓reduceIte]
              obtain ⟨hi, hu, hstepBox⟩ := hbox_lex.1 hboxLt
              have hboxSome := firstLT_spec (firstLT_lt_iff_exists.mp hboxLt) |>.2.1
              dsimp only [predBox] at hboxSome
              have ⟨_, hsomeBox⟩ := (hbox_spec _ (hdiv2_lt _ hboxLt) _ hu).mp hboxSome
              have hu' : rBox % m < uList.length := Nat.lt_of_lt_of_eq hu huList.symm
              cases hψu : uList[rBox % m]'hu' with
              | box s a =>
                rw [hψu] at hstepBox hsomeBox
                dsimp only [fBox] at hstepBox
                dsimp only at hsomeBox
                split_ifs at hsomeBox with hcond
                · have hstepBox' : sBox = some (RawSearchRule.boxCand ⟨rBox / m, hi⟩ s a) := by
                    dsimp only [sBox]
                    split_ifs at hstepBox with hif
                    · exact hstepBox
                    · exact False.elim (hif hcond)
                  have hsel_eq : selectRawRule star sList uList Φ =
                      some (RawSearchRule.boxCand ⟨rBox / m, hi⟩ s a) := by
                    rw [hsel_chain, hnoneOr, hnoneAnd, hnoneDia, hnoneDiaS, hstepBox',
                      Option.orElse_none, Option.orElse_none, Option.orElse_none,
                      Option.orElse_none, Option.orElse_some]
                  have hNext := hNextK hncl _
                    (by simp [nextSearchStep_def, hsel_eq, sList, uList, ψ]; rfl)
                  simp only [SearchSequent.appendNesting_nestings,
                    List.length_append, List.length_singleton] at hNext
                  have hK_lt : Φ.nestings.length + 1 < K := by omega
                  rw [hstepBox', Option.orElse_some, Option.map_some, RawSearchRule.apply_boxCand]
                  dsimp only
                  obtain ⟨hu1, ha⟩ := child_unary_eq S star I hu (Or.inl hψu)
                  have ha' : uList[rBox % m + 1]'(Nat.lt_of_lt_of_eq hu1 huList.symm) = a :=
                    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ha)
                  have hnp_eq : normPayloadAt k starIdx enc t.normReach (rBox % m) = (eS s).1 := by
                    rw [hnp hu, hψu, Formula.headPayload_box]
                  have hnc_w : simNewComp k (q, st) =
                      simNewComp (Fintype.card S)
                        (((encodeStandpointImplication S I, ([] : List Bool)),
                          simTables S star I), st) := by
                    simp only [simNewComp_def, firstLT_def, k, q, enc]
                  rw [hnp_eq, hnc_w]
                  have hs := stateRel_newNestBits S star I hrel hK_lt s true (fun _ ↦ hu1)
                  dsimp only at hs
                  simp only [↓reduceDIte] at hs
                  dsimp only [uList, ψ] at ha'
                  rw [ha'] at hs
                  exact hs
                · simp at hsomeBox
              | atom _ | negAtom _ | or _ _ | and _ _ | dia _ _ =>
                rw [hψu] at hsomeBox; simp at hsomeBox
            · have hboxGe : K * m ≤ rBox := by omega
              simp only [decide_eq_false (by omega : ¬ rBox < K * m), Bool.false_eq_true,
                ↓reduceIte]
              have hnoneBox : sBox = none := hbox_lex.2 hboxGe
              rw [hnoneBox, Option.orElse_none]
              have hnest_lex := findSome_lex1 eS
                (fun sIdx ↦ (List.range K).all fun j ↦
                  !(decide (j + 1 < K) && getAct st (j + 1) && getSp k enc st (j + 1) sIdx))
                (fun s ↦ if (List.finRange Φ.nestings.length).all
                    (fun j ↦ decide ((Φ.nestings.get j).standpoint ≠ s)) then
                  some (RawSearchRule.nestCand s) else none)
                hnest_spec
              let predNest : Unit × ℕ → Bool := fun (_, sIdx) ↦
                (List.range K).all fun j ↦
                  !(decide (j + 1 < K) && getAct st (j + 1) && getSp k enc st (j + 1) sIdx)
              let rNest := firstLT (fun _ : Unit ↦ k) predNest ()
              have hNest_eq : simNestIdx k (q, st) = rNest := by
                dsimp only [rNest, predNest]
                rw [simNestIdx_def, firstLT_def, firstLT_def]; dsimp only
                simp only [hq1, hK_eq]
              rw [hNest_eq]
              by_cases hnestLt : rNest < k
              · simp only [decide_eq_true hnestLt, ↓reduceIte]
                obtain ⟨hsr, hstepNest⟩ := hnest_lex.1 hnestLt
                have hnestSome := firstLT_spec (firstLT_lt_iff_exists.mp hnestLt) |>.2.1
                dsimp only [predNest] at hnestSome
                have hsomeNest := (hnest_spec _ hsr).mp hnestSome
                split_ifs at hsomeNest with hcond
                · have hstepNest' : sNest =
                      some (RawSearchRule.nestCand (Φ := Φ) (eS.symm ⟨rNest, hsr⟩)) := by
                    dsimp only [sNest]
                    rw [hsList]
                    simp only [hcond, ↓reduceIte] at hstepNest
                    exact hstepNest
                  have hsel_eq : selectRawRule star sList uList Φ =
                      some (RawSearchRule.nestCand (Φ := Φ) (eS.symm ⟨rNest, hsr⟩)) := by
                    rw [hsel_chain, hnoneOr, hnoneAnd, hnoneDia, hnoneDiaS, hnoneBox, hstepNest',
                      Option.orElse_none, Option.orElse_none, Option.orElse_none,
                      Option.orElse_none, Option.orElse_none]
                  have hNext := hNextK hncl _
                    (by simp [nextSearchStep_def, hsel_eq, sList, uList, ψ]; rfl)
                  simp only [SearchSequent.appendNesting_nestings,
                    List.length_append, List.length_singleton] at hNext
                  have hK_lt : Φ.nestings.length + 1 < K := by omega
                  rw [hstepNest', Option.map_some, RawSearchRule.apply_nestCand]
                  dsimp only
                  have hnc_w : simNewComp k (q, st) =
                      simNewComp (Fintype.card S)
                        (((encodeStandpointImplication S I, ([] : List Bool)),
                          simTables S star I), st) := by
                    simp only [simNewComp_def, firstLT_def, k, q, enc]
                  have hrelNew := stateRel_newNestBits S star I hrel hK_lt
                    (eS.symm ⟨rNest, hsr⟩) false (n1 := 0) (fun h ↦ by simp at h)
                  dsimp only at hrelNew
                  simp only [Bool.false_eq_true, ↓reduceDIte] at hrelNew
                  have hfin : (standpointEquivFin S (eS.symm ⟨rNest, hsr⟩)).1 = rNest := by
                    dsimp only [eS]; simp
                  rw [hfin] at hrelNew
                  rw [hnc_w]
                  exact hrelNew
                · simp at hsomeNest
              · have hnestGe : k ≤ rNest := by omega
                simp only [decide_eq_false (by omega : ¬ rNest < k), Bool.false_eq_true, ↓reduceIte]
                have hnoneNest : sNest = none := by
                  dsimp only [sNest]; rw [hsList]; exact hnest_lex.2 hnestGe
                rw [hnoneNest]
                exact stateRel_setDoneBits S I st false

private lemma mem_subformulas_of_addFormulas {P S : Type*} [DecidableEq P] [DecidableEq S]
    {ψ : Formula P S} {Φ : SearchSequent P S}
    (hU : ∀ (i : Fin (Φ.nestings.length + 1)) χ, χ ∈ Φ.component i → χ ∈ ψ.subformulas)
    {i₀ : Fin (Φ.nestings.length + 1)} {Δ : Multiset (Formula P S)}
    (hΔ : ∀ χ ∈ Δ, χ ∈ ψ.subformulas) :
    ∀ (i : Fin ((Φ.addFormulas i₀ Δ).nestings.length + 1)) χ,
      χ ∈ (Φ.addFormulas i₀ Δ).component i → χ ∈ ψ.subformulas := by
  intro i χ hχ
  revert i hχ
  refine Fin.cases ?_ ?_ i₀
  · intro i hχ
    refine Fin.cases ?_ ?_ i hχ
    · intro hr
      rw [SearchSequent.component_zero, SearchSequent.addFormulas_zero, Multiset.mem_add] at hr
      rcases hr with hd | hm
      · exact hΔ χ hd
      · exact hU 0 χ (by simpa using hm)
    · rintro ⟨m, hm_lt⟩ hm
      simp only [SearchSequent.component_succ, List.get_eq_getElem,
        SearchSequent.addFormulas_zero] at hm
      have hm_lt' : m < Φ.nestings.length := by simpa using hm_lt
      exact hU (Fin.succ ⟨m, hm_lt'⟩) χ
        (by rw [SearchSequent.component_succ]; simpa [List.get_eq_getElem] using hm)
  · intro j i hχ
    refine Fin.cases ?_ ?_ i hχ
    · intro hr
      rw [SearchSequent.component_zero, SearchSequent.addFormulas_succ] at hr
      exact hU 0 χ (by simpa using hr)
    · rintro ⟨m, hm_lt⟩ hm
      simp only [SearchSequent.component_succ, List.get_eq_getElem,
        SearchSequent.addFormulas_succ, List.getElem_set] at hm
      have hm_lt' : m < Φ.nestings.length := by simpa using hm_lt
      split_ifs at hm with hjm
      · rcases Multiset.mem_add.mp hm with hd | hold
        · exact hΔ χ hd
        · exact hU j.succ χ
            (by rw [SearchSequent.component_succ]; simpa [List.get_eq_getElem] using hold)
      · exact hU (Fin.succ ⟨m, hm_lt'⟩) χ
          (by rw [SearchSequent.component_succ]; simpa [List.get_eq_getElem] using hm)

private lemma mem_subformulas_of_appendNesting {P S : Type*} [DecidableEq P] [DecidableEq S]
    {ψ : Formula P S} {Φ : SearchSequent P S}
    (hU : ∀ (i : Fin (Φ.nestings.length + 1)) χ, χ ∈ Φ.component i → χ ∈ ψ.subformulas)
    {s : S} {Δ : Multiset (Formula P S)} {π' : ℕ+}
    (hΔ : ∀ χ ∈ Δ, χ ∈ ψ.subformulas) :
    ∀ (i : Fin ((Φ.appendNesting s Δ π').nestings.length + 1)) χ,
      χ ∈ (Φ.appendNesting s Δ π').component i → χ ∈ ψ.subformulas := by
  intro i χ hχ
  refine Fin.cases (fun hr ↦ ?_) ?_ i hχ
  · rw [SearchSequent.component_zero, SearchSequent.appendNesting_root] at hr
    exact hU 0 χ (by simpa using hr)
  · rintro ⟨j, hj_lt⟩ hj
    simp only [SearchSequent.component_succ, List.get_eq_getElem,
      SearchSequent.appendNesting_nestings] at hj
    by_cases hjlt : j < Φ.nestings.length
    · rw [List.getElem_append_left hjlt] at hj
      exact hU (Fin.succ ⟨j, hjlt⟩) χ
        (by rw [SearchSequent.component_succ]; simpa [List.get_eq_getElem] using hj)
    · have hjlen : Φ.nestings.length ≤ j := Nat.le_of_not_lt hjlt
      have hlen := hj_lt
      simp only [SearchSequent.appendNesting_nestings, List.length_append,
        List.length_singleton] at hlen
      have hjeq : j = Φ.nestings.length := by omega
      rw [List.getElem_append_right hjlen] at hj
      simp only [hjeq, Nat.sub_self, List.getElem_cons_zero] at hj
      exact hΔ χ hj

private lemma mem_subformulas_of_searchStep {P S : Type*} [DecidableEq P] [DecidableEq S]
    {ψ : Formula P S} {star : S} {c : ComponentColoring P S} {r : SearchRuleTag}
    {Φ Φ' : SearchSequent P S} (hstep : SearchStep star c r Φ Φ')
    (hU : ∀ (i : Fin (Φ.nestings.length + 1)) χ, χ ∈ Φ.component i → χ ∈ ψ.subformulas) :
    ∀ (i : Fin (Φ'.nestings.length + 1)) χ, χ ∈ Φ'.component i → χ ∈ ψ.subformulas := by
  cases hstep with
  | orStep _ hmem _ =>
    have hm := hU _ _ hmem
    refine mem_subformulas_of_addFormulas hU fun χ hχ ↦ ?_
    rcases Multiset.mem_cons.mp hχ with rfl | hχ'
    · exact Formula.mem_subformulas_trans (by simp) hm
    · rw [Multiset.mem_singleton.mp hχ']; exact Formula.mem_subformulas_trans (by simp) hm
  | andLeftStep _ hmem _ _ _ =>
    have hm := hU _ _ hmem
    exact mem_subformulas_of_addFormulas hU fun χ hχ ↦ by
      rw [Multiset.mem_singleton.mp hχ]; exact Formula.mem_subformulas_trans (by simp) hm
  | andRightStep _ hmem _ _ _ =>
    have hm := hU _ _ hmem
    exact mem_subformulas_of_addFormulas hU fun χ hχ ↦ by
      rw [Multiset.mem_singleton.mp hχ]; exact Formula.mem_subformulas_trans (by simp) hm
  | diaStep _ hmem _ _ =>
    have hm := hU _ _ hmem
    exact mem_subformulas_of_addFormulas hU fun χ hχ ↦ by
      rw [Multiset.mem_singleton.mp hχ]; exact Formula.mem_subformulas_trans (by simp) hm
  | diaStarStep _ hmem _ =>
    have hm := hU _ _ hmem
    exact mem_subformulas_of_addFormulas hU fun χ hχ ↦ by
      rw [Multiset.mem_singleton.mp hχ]; exact Formula.mem_subformulas_trans (by simp) hm
  | boxStep _ hmem _ =>
    have hm := hU _ _ hmem
    exact mem_subformulas_of_appendNesting hU fun χ hχ ↦ by
      rw [Multiset.mem_singleton.mp hχ]; exact Formula.mem_subformulas_trans (by simp) hm
  | nestStep _ _ =>
    exact mem_subformulas_of_appendNesting hU fun χ hχ ↦ by simp at hχ

private lemma head_mem_proofSearchAux_thread {P S : Type*} [DecidableEq P] [DecidableEq S]
    (star : S) (sList : List S) (uList : List (Formula P S)) (c : ComponentColoring P S) :
    ∀ (t : ℕ) (Φ : SearchSequent P S), Φ ∈ (proofSearchAux star sList uList c t Φ).2.2.2
  | 0, Φ => by simp [proofSearchAux_zero]
  | t + 1, Φ => by
    rw [proofSearchAux_succ]
    split_ifs with hcl
    · simp
    · cases nextSearchStep star sList uList c Φ <;> simp

private lemma iterUnary_shift {α : Type} (g : α → List Bool → List Bool)
    (init : α → List Bool) (x : α) :
    ∀ n : ℕ,
      iterUnary (fun r : (α × ℕ) × List Bool ↦ g r.1.1 r.2) init x (n + 1) =
        iterUnary (fun r : (α × ℕ) × List Bool ↦ g r.1.1 r.2) (fun _ ↦ g x (init x)) x n
  | 0 => by simp [iterUnary_zero, iterUnary_succ]
  | n + 1 => by
    rw [iterUnary_succ, iterUnary_shift g init x n, iterUnary_succ]

private lemma iterUnary_done (k starIdx : ℕ) (q : SimInput) {st : List Bool}
    (hst : st.getD 0 false = true) :
    ∀ n : ℕ,
      iterUnary (fun r ↦ simStepBits k starIdx r.1.1 r.2) (fun _ ↦ st) q n = st
  | 0 => by rw [iterUnary_zero]
  | n + 1 => by
    rw [iterUnary_succ, iterUnary_done k starIdx q hst n, simStepBits_done k starIdx q hst]

private lemma iter_simStepBits_eq_proofSearchAux (S : Type) [Fintype S] [DecidableEq S]
    (star : S) (I : StandpointImplication ℕ S) (w : List Bool) :
    ∀ (t rem : ℕ) (Φ : SearchSequent ℕ S) (st : List Bool),
      t ≤ rem →
      StateRel S star I Φ st →
      Φ.antecedent = (I.normalizeStar star).antecedent →
      (∀ (i : Fin (Φ.nestings.length + 1)) χ,
        χ ∈ Φ.component i → χ ∈ (I.normalizeStar star).succedent.subformulas) →
      (∀ Ψ ∈ (proofSearchAux star (standpointList S)
          (I.normalizeStar star).succedent.subformulaList (coloringOfBits S star I w) t Φ).2.2.2,
        Ψ.nestings.length + 1 ≤ 1 + Fintype.card S + I.succedent.astSize) →
      (proofSearchAux star (standpointList S)
          (I.normalizeStar star).succedent.subformulaList
          (coloringOfBits S star I w) t Φ).2.2.1 < t →
      let enc := encodeStandpointImplication S I
      let q : SimInput := ((enc, w), simTables S star I)
      let stFin := iterUnary (fun r ↦ simStepBits (Fintype.card S)
        (standpointEquivFin S star).1 r.1.1 r.2) (fun _ ↦ st) q rem
      stFin.getD 0 false = true ∧
      stFin.getD 1 false = (proofSearchAux star (standpointList S)
        (I.normalizeStar star).succedent.subformulaList (coloringOfBits S star I w) t Φ).1
  | 0, _, _, _, _, _, _, _, _, hlt => False.elim (by omega)
  | t + 1, rem, Φ, st, htr, hrel, hAnt, hU, hbounds, hlt => by
    let ψ := (I.normalizeStar star).succedent
    let c := coloringOfBits S star I w
    let q : SimInput := ((encodeStandpointImplication S I, w), simTables S star I)
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
    have hKΦ : Φ.nestings.length + 1 ≤ 1 + Fintype.card S + I.succedent.astSize :=
      hbounds Φ (head_mem_proofSearchAux_thread star _ _ c (t + 1) Φ)
    have hNextK : Φ.hasClashBool = false →
        ∀ p, nextSearchStep star (standpointList S) ψ.subformulaList c Φ = some p →
          p.2.nestings.length + 1 ≤ 1 + Fintype.card S + I.succedent.astSize := by
      intro hclF p hp
      refine hbounds p.2 ?_
      simp only [proofSearchAux_succ, hclF, Bool.false_eq_true, ↓reduceIte]
      dsimp only [ψ, c] at hp
      rw [hp]
      exact List.mem_cons_of_mem _ (head_mem_proofSearchAux_thread star _ _ c t p.2)
    have hspec := simStepBits_spec S star I w hrel hAnt hKΦ hU hNextK
    dsimp only at hspec
    dsimp only
    rw [iterUnary_shift, proofSearchAux_succ]
    by_cases hcl : Φ.hasClashBool = true
    · obtain ⟨hd0, hd1⟩ := hspec.1 hcl
      rw [iterUnary_done _ _ _ hd0 rem']
      simp only [hcl, ↓reduceIte]
      exact ⟨hd0, hd1⟩
    · have hclF : Φ.hasClashBool = false := Bool.eq_false_iff.mpr hcl
      have hncl : ¬ Φ.HasClash := fun hc ↦
        hcl ((SearchSequent.hasClashBool_eq_true_iff Φ).mpr hc)
      have hsp2 := hspec.2 hclF
      simp only [hclF, Bool.false_eq_true, ↓reduceIte]
      cases hnx : nextSearchStep star (standpointList S)
          (I.normalizeStar star).succedent.subformulaList (coloringOfBits S star I w) Φ with
      | none =>
        rw [hnx] at hsp2
        dsimp only at hsp2 ⊢
        rw [iterUnary_done _ _ _ hsp2.1 rem']
        exact hsp2
      | some p =>
        rw [hnx] at hsp2
        dsimp only at hsp2 ⊢
        have hstep := nextSearchStep_some (nodup_standpointList S) mem_standpointList hncl hnx
        have hbounds' : ∀ Ψ ∈ (proofSearchAux star (standpointList S)
            ψ.subformulaList c t p.2).2.2.2,
            Ψ.nestings.length + 1 ≤ 1 + Fintype.card S + I.succedent.astSize := by
          intro Ψ hΨ
          dsimp only [ψ, c] at hΨ
          refine hbounds Ψ ?_
          simp only [proofSearchAux_succ, hclF, Bool.false_eq_true, ↓reduceIte, hnx]
          exact List.mem_cons_of_mem _ hΨ
        have hlt' : (proofSearchAux star (standpointList S)
            ψ.subformulaList c t p.2).2.2.1 < t := by
          dsimp only [ψ, c]
          simp only [proofSearchAux_succ, hclF, Bool.false_eq_true, ↓reduceIte, hnx] at hlt
          omega
        exact iter_simStepBits_eq_proofSearchAux S star I w t rem' p.2 _ (by omega) hsp2
          (hstep.antecedent_eq.trans hAnt) (mem_subformulas_of_searchStep hstep hU) hbounds' hlt'

/-- Exact equivalence between `proveVerifierBits` and the acceptance bit of `proofSearch` on
`I.normalizeStar star` under `coloringOfBits S star I w`. -/
theorem proveVerifierBits_eq_proofSearch (S : Type) [Fintype S] [DecidableEq S] (star : S)
    (I : StandpointImplication ℕ S) (w : List Bool) :
    proveVerifierBits (Fintype.card S) (standpointEquivFin S star).1
        (encodeStandpointImplication S I, w) =
      (proofSearch star (I.normalizeStar star).antecedent (I.normalizeStar star).succedent
        (coloringOfBits S star I w)).1 := by
  let I' := I.normalizeStar star
  let ψ := I'.succedent
  let Φ₀ := SearchSequent.initial I'.antecedent ψ
  let c := coloringOfBits S star I w
  have hsufo : ψ.sufoCard ≤ I.succedent.astSize := by
    have := ψ.sufoCard_le_astSize
    simpa [ψ, I', StandpointImplication.astSize_normalizeStar] using this
  let fuelSearch := searchFuel ψ
  let fuelBits := astLen (Fintype.card S) (encodeStandpointImplication S I) *
    simK (Fintype.card S) (encodeStandpointImplication S I) + 1
  have hfuel_eq : fuelBits =
      I.succedent.astSize * (1 + Fintype.card S + I.succedent.astSize) + 1 := by
    simp [fuelBits, astLen_encodeStandpointImplication, simK_enc]
  have hfuel_le : fuelSearch ≤ fuelBits := by
    rw [hfuel_eq]
    dsimp only [fuelSearch]
    rw [searchFuel_def]
    exact Nat.succ_le_succ (Nat.mul_le_mul hsufo (by omega))
  have hU₀ : ∀ (i : Fin (Φ₀.nestings.length + 1)) χ, χ ∈ Φ₀.component i → χ ∈ ψ.subformulas := by
    intro i χ hχ
    refine Fin.cases (fun hr ↦ ?_) (fun j ↦ ?_) i hχ
    · rw [SearchSequent.component_zero] at hr
      simp only [Φ₀, SearchSequent.initial_root, Multiset.mem_singleton] at hr
      subst hr; exact Formula.self_mem_subformulas _
    · exact False.elim (by have := j.2; simp [Φ₀] at this)
  have hbounds₀ : ∀ Ψ ∈ (proofSearchAux star (standpointList S) ψ.subformulaList c
      fuelSearch Φ₀).2.2.2, Ψ.nestings.length + 1 ≤ 1 + Fintype.card S + I.succedent.astSize := by
    intro Ψ hΨ
    have hΨ' : Ψ ∈ proofThread star I'.antecedent ψ c := by
      rw [proofThread_def, proofSearch_def]
      exact hΨ
    have hb := (proofThread_sequent_bounds star I' c hΨ').1
    dsimp only [ψ] at hsufo
    exact hb.trans (by omega)
  have hlt₀ : (proofSearchAux star (standpointList S) ψ.subformulaList c
      fuelSearch Φ₀).2.2.1 < fuelSearch := by
    have hs := proofSearch_steps_le_sufoCard star I'.antecedent ψ c
    rw [proofSearch_def, searchFuel_def] at hs
    dsimp only [fuelSearch]
    rw [searchFuel_def]
    exact Nat.lt_succ_of_le hs
  have hstep_sim := iter_simStepBits_eq_proofSearchAux S star I w fuelSearch fuelBits Φ₀
    (simInitState (Fintype.card S) ((encodeStandpointImplication S I, w), simTables S star I))
    hfuel_le (simInitState_rel S star I w)
    (SearchSequent.initial_antecedent I'.antecedent ψ) hU₀ hbounds₀ hlt₀
  have hconst : (iterUnary (fun r ↦ simStepBits (Fintype.card S)
      (standpointEquivFin S star).1 r.1.1 r.2) (simInitState (Fintype.card S))
      ((encodeStandpointImplication S I, w), simTables S star I) fuelBits) =
      iterUnary (fun r ↦ simStepBits (Fintype.card S)
        (standpointEquivFin S star).1 r.1.1 r.2)
        (fun _ ↦ simInitState (Fintype.card S)
          ((encodeStandpointImplication S I, w), simTables S star I))
        ((encodeStandpointImplication S I, w), simTables S star I) fuelBits := by
    induction fuelBits with
    | zero => simp [iterUnary_zero]
    | succ n ih => rw [iterUnary_succ, iterUnary_succ, ih]
  rw [proveVerifierBits_def]
  dsimp only
  rw [← simTables_def]
  change (iterUnary _ _ _ fuelBits).getD 1 false = _
  rw [hconst, hstep_sim.2, proofSearch_def]

end Papers.arxiv_2205_02749
