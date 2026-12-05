module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.EffectiveCFG
public import Papers.arxiv_2212_01301.IndexedSemilinear

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Sections
import Mathlib.Tactic.Linarith
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Sections

/-!
# Primitive-Recursive Cohort CFG Translation (`EffectiveUFINBase`)

This module constructs the primitive-recursive raw encoding `rawUfinToRawCFG` of the cohort
context-free grammar `cfgOfUfin` from `IndexedSemilinear.lean`, and proves exact language equality
between `(rawUfinToRawCFG ...).lang d` and `(cfgOfUfin G r hr).language`.

## Main definitions

- `rawCohorts`, `cohIdx`, `boxCode`: duplicate-free enumeration and integer coding of bounded
  cohorts and nonterminals of `cfgOfUfin`.
- `rawRhsVars`, `rawRhsTerms`, `encIGSym`, `RawUfinInput`, `rawUfinToRawCFG`: primitive-recursive
  raw representation of `cfgOfUfin`.

## Main results

- `primrec_rawUfinToRawCFG`: `rawUfinToRawCFG r nI` is primitive recursive.
- `lang_rawUfinToRawCFG`: exact language equality between `rawUfinToRawCFG` and `cfgOfUfin`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability Pointwise
open Cslib Cslib.Language Cslib.Automata

/-! ### Enumerating Bounded-Length Cohorts (`rawCohorts`) -/

/-- All cohorts (lists of length `≤ r` with entries `< numV`) as a duplicate-free list. -/
def rawCohorts (numV r : ℕ) : List (List ℕ) :=
  (List.range (r + 1)).flatMap fun len => (List.replicate len (List.range numV)).sections

private theorem primrec_rawCohorts (r : ℕ) : Primrec (fun numV => rawCohorts numV r) := by
  unfold rawCohorts
  refine Primrec.list_flatMap (Primrec.const (List.range (r + 1))) ?_
  have hrep : Primrec (fun p : ℕ × ℕ => List.replicate p.2 (List.range p.1)) :=
    Primrec.list_replicate.comp Primrec.snd (Primrec.list_range.comp Primrec.fst)
  exact (Primrec.list_sections.comp hrep).to₂

private lemma mem_rawCohorts {numV r : ℕ} {M : List ℕ} :
    M ∈ rawCohorts numV r ↔ M.length ≤ r ∧ ∀ x ∈ M, x < numV := by
  simp only [rawCohorts, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff,
    List.mem_sections_replicate]
  constructor
  · rintro ⟨len, hlen, rfl, hall⟩
    exact ⟨hlen, hall⟩
  · rintro ⟨hlen, hall⟩
    exact ⟨M.length, hlen, rfl, hall⟩

private lemma nodup_sections_of_nodup {α : Type*} :
    ∀ {ls : List (List α)}, (∀ l ∈ ls, l.Nodup) → ls.sections.Nodup
  | [], _ => List.nodup_singleton []
  | l :: ls, hall => by
    have hl : l.Nodup := hall l List.mem_cons_self
    have ih : ls.sections.Nodup :=
      nodup_sections_of_nodup fun m hm => hall m (List.mem_cons_of_mem _ hm)
    simp only [List.sections]
    refine List.nodup_flatMap.mpr ⟨fun s _ => hl.map fun _ _ h => (List.cons.inj h).1, ?_⟩
    refine ih.pairwise_of_forall_ne fun s₁ _ s₂ _ hne => ?_
    intro x hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨a₁, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨a₂, _, hEq⟩
    exact hne (List.cons.inj hEq).2.symm

private lemma nodup_rawCohorts (numV r : ℕ) : (rawCohorts numV r).Nodup := by
  unfold rawCohorts
  refine List.nodup_flatMap.mpr ⟨fun len _ => ?_, ?_⟩
  · refine nodup_sections_of_nodup fun l hl => ?_
    rw [List.mem_replicate] at hl
    exact hl.2 ▸ List.nodup_range
  · refine List.nodup_range.pairwise_of_forall_ne fun len₁ _ len₂ _ hne => ?_
    intro M hM₁ hM₂
    rw [List.mem_sections_replicate] at hM₁ hM₂
    exact hne (hM₁.1.symm.trans hM₂.1)

/-- Index of a cohort `M` in `cohs`. -/
def cohIdx (cohs : List (List ℕ)) (M : List ℕ) : ℕ :=
  cohs.findIdx fun c => decide (c = M)

private theorem primrec₂_cohIdx : Primrec₂ cohIdx := by
  have h : Primrec (fun p : List (List ℕ) × List ℕ => cohIdx p.1 p.2) := by
    unfold cohIdx
    refine Primrec.list_findIdx (Primrec.fst : Primrec (fun p : List (List ℕ) × List ℕ => p.1)) ?_
    have hpred : Primrec (fun q : (List (List ℕ) × List ℕ) × List ℕ => decide (q.2 = q.1.2)) :=
      (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.snd.comp Primrec.fst))
        (Primrec.const true) (Primrec.const false)).of_eq fun q => by
          by_cases h : q.2 = q.1.2 <;> simp [h]
    exact hpred.to₂
  exact h.to₂

private lemma cohIdx_lt {numV r : ℕ} {M : List ℕ} (hM : M ∈ rawCohorts numV r) :
    cohIdx (rawCohorts numV r) M < (rawCohorts numV r).length := by
  unfold cohIdx
  rw [List.findIdx_lt_length]
  exact ⟨M, hM, by simp⟩

private lemma getElem_cohIdx {numV r : ℕ} {M : List ℕ} (hM : M ∈ rawCohorts numV r) :
    (rawCohorts numV r)[cohIdx (rawCohorts numV r) M]'(cohIdx_lt hM) = M := by
  have h : decide ((rawCohorts numV r)[cohIdx (rawCohorts numV r) M]'(cohIdx_lt hM) = M) = true :=
    List.findIdx_getElem (xs := rawCohorts numV r) (p := fun c => decide (c = M))
      (w := cohIdx_lt hM)
  exact of_decide_eq_true h

private lemma cohIdx_getElem {numV r : ℕ} (i : Fin (rawCohorts numV r).length) :
    cohIdx (rawCohorts numV r) ((rawCohorts numV r)[i.1]'i.2) = i.1 := by
  have hget := getElem_cohIdx (List.getElem_mem i.2)
  exact (List.Nodup.getElem_inj_iff (nodup_rawCohorts numV r)).mp hget

private def cohortEquiv (numV r : ℕ) :
    UfinCohort (Fin numV) r ≃ Fin (rawCohorts numV r).length where
  toFun c :=
    ⟨cohIdx (rawCohorts numV r) (c.1.map Fin.val),
      cohIdx_lt (mem_rawCohorts.mpr ⟨by simpa using c.2, fun x hx => by
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩)⟩
  invFun i :=
    have hM := mem_rawCohorts.mp (List.getElem_mem i.2)
    ⟨((rawCohorts numV r)[i.1]'i.2).attach.map fun ⟨x, hx⟩ => ⟨x, hM.2 x hx⟩,
      by simpa using hM.1⟩
  left_inv c := by
    apply UfinCohort.ext
    dsimp only
    have hM : c.1.map Fin.val ∈ rawCohorts numV r :=
      mem_rawCohorts.mpr ⟨by simpa using c.2, fun x hx => by
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩
    have hget := getElem_cohIdx hM
    refine List.ext_getElem (by simp [hget]) fun k hk₁ hk₂ => ?_
    apply Fin.ext
    have hlt : k < ((rawCohorts numV r)[cohIdx (rawCohorts numV r)
        (c.1.map Fin.val)]'(cohIdx_lt hM)).length := by
      simpa using hk₁
    simp only [List.getElem_map, List.getElem_attach]
    have h1 := congrArg (fun l => l[k]?) hget
    rw [List.getElem?_eq_getElem hlt, List.getElem?_map, List.getElem?_eq_getElem hk₂] at h1
    exact Option.some.inj h1
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hmap : (((rawCohorts numV r)[i.1]'i.2).attach.map
        fun ⟨x, hx⟩ => (⟨x, (mem_rawCohorts.mp (List.getElem_mem i.2)).2 x hx⟩ : Fin numV)).map
          Fin.val = (rawCohorts numV r)[i.1]'i.2 := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, cohIdx_getElem]

/-- Encode `UfinNT (Fin numV) (Fin nI) r` into `0 .. C + nI * C * C - 1`. -/
def boxCode (C f iM iN : ℕ) : ℕ :=
  C + (f * C + iM) * C + iN

private lemma boxCode_lt {C nI f iM iN : ℕ} (hf : f < nI) (hM : iM < C) (hN : iN < C) :
    boxCode C f iM iN < C + nI * C * C := by
  unfold boxCode
  have h1 : f * C + iM + 1 ≤ nI * C := by nlinarith
  nlinarith

private def ufinNTEquiv (numV nI r : ℕ) :
    UfinNT (Fin numV) (Fin nI) r ≃
      Fin ((rawCohorts numV r).length + nI * (rawCohorts numV r).length *
        (rawCohorts numV r).length) := by
  let C := (rawCohorts numV r).length
  let eC := cohortEquiv numV r
  refine
    { toFun := fun
        | .top M => ⟨(eC M).1, by have : (eC M).1 < C := (eC M).2; omega⟩
        | .box f M N => ⟨boxCode C f.1 (eC M).1 (eC N).1, boxCode_lt f.2 (eC M).2 (eC N).2⟩
      invFun := fun k =>
        if hk : k.1 < C then .top (eC.symm ⟨k.1, hk⟩)
        else
          have hk2 : k.1 < C + nI * C * C := k.2
          have hpos : 0 < nI * C * C := by omega
          have hC : 0 < C := by
            by_contra h0; have hC0 : C = 0 := by omega
            rw [hC0] at hpos; simp at hpos
          have hnI : 0 < nI := by
            by_contra h0; have hn0 : nI = 0 := by omega
            rw [hn0] at hpos; simp at hpos
          let m := k.1 - C
          have hm : m < nI * C * C := by omega
          let iN := m % C
          let r1 := m / C
          have hr1 : r1 < nI * C := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          let iM := r1 % C
          let f := r1 / C
          have hf : f < nI := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          .box ⟨f, hf⟩ (eC.symm ⟨iM, Nat.mod_lt _ hC⟩) (eC.symm ⟨iN, Nat.mod_lt _ hC⟩)
      left_inv := fun x => by
        cases x with
        | top M =>
          have hM : (eC M).1 < C := (eC M).2
          simp [hM]
        | box f M N =>
          have hge : ¬ boxCode C f.1 (eC M).1 (eC N).1 < C := by unfold boxCode; omega
          simp only [hge, ↓reduceDIte]
          have hC : 0 < C := Nat.pos_of_ne_zero (by have : (eC M).1 < C := (eC M).2; omega)
          have hm : boxCode C f.1 (eC M).1 (eC N).1 - C = (f.1 * C + (eC M).1) * C + (eC N).1 := by
            unfold boxCode; omega
          have hmodN : ((f.1 * C + (eC M).1) * C + (eC N).1) % C = (eC N).1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (eC N).2]
          have hdivN : ((f.1 * C + (eC M).1) * C + (eC N).1) / C = f.1 * C + (eC M).1 := by
            rw [mul_comm _ C, Nat.mul_add_div hC, Nat.div_eq_of_lt (eC N).2, add_zero]
          have hmodM : (f.1 * C + (eC M).1) % C = (eC M).1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (eC M).2]
          have hdivf : (f.1 * C + (eC M).1) / C = f.1 := by
            rw [mul_comm _ C, Nat.mul_add_div hC, Nat.div_eq_of_lt (eC M).2, add_zero]
          have hf_eq : (⟨(boxCode C f.1 (eC M).1 (eC N).1 - C) / C / C,
              by rw [hm, hdivN, hdivf]; exact f.2⟩ : Fin nI) = f := by
            apply Fin.ext; simp [hm, hdivN, hdivf]
          have hM_eq : eC.symm ⟨(boxCode C f.1 (eC M).1 (eC N).1 - C) / C % C,
              Nat.mod_lt _ hC⟩ = M := by
            have : (⟨(boxCode C f.1 (eC M).1 (eC N).1 - C) / C % C,
                Nat.mod_lt _ hC⟩ : Fin C) = eC M := Fin.ext (by simp [hm, hdivN, hmodM])
            rw [this, eC.symm_apply_apply]
          have hN_eq : eC.symm ⟨(boxCode C f.1 (eC M).1 (eC N).1 - C) % C,
              Nat.mod_lt _ hC⟩ = N := by
            have : (⟨(boxCode C f.1 (eC M).1 (eC N).1 - C) % C,
                Nat.mod_lt _ hC⟩ : Fin C) = eC N := Fin.ext (by simp [hm, hmodN])
            rw [this, eC.symm_apply_apply]
          rw [hf_eq, hM_eq, hN_eq]
      right_inv := fun k => by
        rcases k with ⟨kv, hkv⟩
        have hkv' : kv < C + nI * C * C := hkv
        by_cases hk : kv < C
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          apply Fin.ext
          dsimp only [boxCode]
          simp only [Equiv.apply_symm_apply]
          have hpos : 0 < nI * C * C := by omega
          have hC : 0 < C := by
            by_contra h0; have hC0 : C = 0 := by omega
            rw [hC0] at hpos; simp at hpos
          have h1 : (kv - C) / C / C * C + (kv - C) / C % C = (kv - C) / C := by
            have := Nat.div_add_mod ((kv - C) / C) C; linarith
          have h2 : ((kv - C) / C) * C + (kv - C) % C = kv - C := by
            have := Nat.div_add_mod (kv - C) C; linarith
          rw [h1]; omega }

/-! ### Primitive-Recursive Cohort CFG Translation (`rawUfinToRawCFG`) -/

/-- Extract nonterminal codes `(false, B)` from a raw RHS. -/
def rawRhsVars (rhs : List (Bool × ℕ)) : List ℕ :=
  rhs.filterMap fun s => if s.1 then none else some s.2

/-- Extract terminal codes `(true, a)` from a raw RHS. -/
def rawRhsTerms (rhs : List (Bool × ℕ)) : List ℕ :=
  rhs.filterMap fun s => if s.1 then some s.2 else none

private theorem primrec_rawRhsVars : Primrec rawRhsVars := by
  have hf : Primrec (fun p : List (Bool × ℕ) × (Bool × ℕ) =>
      if p.2.1 then (none : Option ℕ) else some p.2.2) :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const (none : Option ℕ))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))).of_eq fun p => by
        cases p.2.1 <;> rfl
  exact Primrec.listFilterMap Primrec.id hf.to₂

private theorem primrec_rawRhsTerms : Primrec rawRhsTerms := by
  have hf : Primrec (fun p : List (Bool × ℕ) × (Bool × ℕ) =>
      if p.2.1 then some p.2.2 else (none : Option ℕ)) :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const (none : Option ℕ))).of_eq fun p => by
        cases p.2.1 <;> rfl
  exact Primrec.listFilterMap Primrec.id hf.to₂

/-- Input record `(numV, startV, cRules, pRules, qRules)` for `rawUfinToRawCFG`. -/
@[ext]
structure RawUfinInput where
  /-- Number of nonterminals. -/
  numV : ℕ
  /-- Start nonterminal index. -/
  startV : ℕ
  /-- Raw copy rules `(A, rhs)`. -/
  cRules : List (ℕ × List (Bool × ℕ))
  /-- Raw push rules `(A, B, f)`. -/
  pRules : List (ℕ × ℕ × ℕ)
  /-- Raw pop rules `(A, f, rhs)`. -/
  qRules : List (ℕ × ℕ × List (Bool × ℕ))

/-- Equivalence identifying `RawUfinInput` with its field tuple for `Primcodable` encoding. -/
@[expose] def rawUfinInputEquiv :
    RawUfinInput ≃
      ℕ × ℕ × List (ℕ × List (Bool × ℕ)) × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × List (Bool × ℕ)) where
  toFun x := (x.numV, x.startV, x.cRules, x.pRules, x.qRules)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RawUfinInput :=
  Primcodable.ofEquiv _ rawUfinInputEquiv

private theorem primrec_rawUfinInput_toEquiv : Primrec rawUfinInputEquiv :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ => rfl)

private theorem primrec_rawUfinInput_ofEquiv : Primrec rawUfinInputEquiv.symm :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ => rfl)

theorem primrec_rawUfinInput_numV : Primrec RawUfinInput.numV :=
  Primrec.fst.comp primrec_rawUfinInput_toEquiv

theorem primrec_rawUfinInput_startV : Primrec RawUfinInput.startV :=
  (Primrec.fst.comp Primrec.snd).comp primrec_rawUfinInput_toEquiv

theorem primrec_rawUfinInput_cRules : Primrec RawUfinInput.cRules :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp primrec_rawUfinInput_toEquiv

theorem primrec_rawUfinInput_pRules : Primrec RawUfinInput.pRules :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp
    primrec_rawUfinInput_toEquiv

theorem primrec_rawUfinInput_qRules : Primrec RawUfinInput.qRules :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp
    primrec_rawUfinInput_toEquiv

theorem primrec_rawUfinInput_mk {α : Type*} [Primcodable α]
    {f1 f2 : α → ℕ} {f3 : α → List (ℕ × List (Bool × ℕ))}
    {f4 : α → List (ℕ × ℕ × ℕ)} {f5 : α → List (ℕ × ℕ × List (Bool × ℕ))}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4) (h5 : Primrec f5) :
    Primrec (fun a => RawUfinInput.mk (f1 a) (f2 a) (f3 a) (f4 a) (f5 a)) :=
  primrec_rawUfinInput_ofEquiv.comp (h1.pair (h2.pair (h3.pair (h4.pair h5))))

private def rawUfinBaseRules (r nI numV : ℕ) : List (ℕ × List (Bool × ℕ)) :=
  let cohs := rawCohorts numV r
  let C := cohs.length
  (cohIdx cohs [], []) :: (List.range nI).map fun f =>
    (boxCode C f (cohIdx cohs []) (cohIdx cohs []), [])

private def rawUfinCopyRules (r nI numV : ℕ) (cRules : List (ℕ × List (Bool × ℕ))) :
    List (ℕ × List (Bool × ℕ)) :=
  let cohs := rawCohorts numV r
  let C := cohs.length
  cRules.flatMap fun rule =>
    let vs := rawRhsVars rule.2
    let ts := (rawRhsTerms rule.2).map fun a => (true, a)
    cohs.flatMap fun rest =>
      if rest.length + 1 ≤ r ∧ vs.length + rest.length ≤ r then
        let iM := cohIdx cohs (rule.1 :: rest)
        let iM' := cohIdx cohs (vs ++ rest)
        (iM, ts ++ [(false, iM')]) ::
        (List.range nI).flatMap fun f =>
          cohs.map fun N =>
            let iN := cohIdx cohs N
            (boxCode C f iM iN, ts ++ [(false, boxCode C f iM' iN)])
      else []

private def rawUfinPushRules (r nI numV : ℕ) (pRules : List (ℕ × ℕ × ℕ)) :
    List (ℕ × List (Bool × ℕ)) :=
  let cohs := rawCohorts numV r
  let C := cohs.length
  pRules.flatMap fun rule =>
    let iB1 := cohIdx cohs [rule.2.1]
    cohs.flatMap fun rest =>
      cohs.flatMap fun NB =>
        if rest.length + 1 ≤ r ∧ NB.length + rest.length ≤ r then
          let iM := cohIdx cohs (rule.1 :: rest)
          let iNB := cohIdx cohs NB
          let iM' := cohIdx cohs (NB ++ rest)
          let bBox := boxCode C rule.2.2 iB1 iNB
          (iM, [(false, bBox), (false, iM')]) ::
          (List.range nI).flatMap fun f =>
            cohs.map fun N =>
              let iN := cohIdx cohs N
              (boxCode C f iM iN, [(false, bBox), (false, boxCode C f iM' iN)])
        else []

private def rawUfinPopRules (r numV : ℕ) (qRules : List (ℕ × ℕ × List (Bool × ℕ))) :
    List (ℕ × List (Bool × ℕ)) :=
  let cohs := rawCohorts numV r
  let C := cohs.length
  qRules.flatMap fun rule =>
    let vs := rawRhsVars rule.2.2
    let ts := (rawRhsTerms rule.2.2).map fun a => (true, a)
    cohs.flatMap fun rest =>
      cohs.flatMap fun N' =>
        if rest.length + 1 ≤ r ∧ vs.length + N'.length ≤ r then
          let iM := cohIdx cohs (rule.1 :: rest)
          let iN := cohIdx cohs (vs ++ N')
          let iRest := cohIdx cohs rest
          let iN' := cohIdx cohs N'
          [(boxCode C rule.2.1 iM iN, ts ++ [(false, boxCode C rule.2.1 iRest iN')])]
        else []

/-- Translate a raw indexed grammar `(numV, startV, cRules, pRules, qRules)` with index bound `r`
and `nI` index symbols into a `RawCFG` isomorphic to `cfgOfUfin`. -/
def rawUfinToRawCFG (r nI : ℕ) (numV startV : ℕ)
    (cRules : List (ℕ × List (Bool × ℕ)))
    (pRules : List (ℕ × ℕ × ℕ))
    (qRules : List (ℕ × ℕ × List (Bool × ℕ))) : RawCFG :=
  { numNT := (rawCohorts numV r).length +
      nI * (rawCohorts numV r).length * (rawCohorts numV r).length
    start := cohIdx (rawCohorts numV r) [startV]
    rules := rawUfinBaseRules r nI numV ++
      (rawUfinCopyRules r nI numV cRules ++
        (rawUfinPushRules r nI numV pRules ++ rawUfinPopRules r numV qRules)) }

private theorem primrec_boxCode :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => boxCode p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  unfold boxCode
  have hC : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hf : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hM : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hC
      (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hf hC) hM) hC))
    Primrec.snd

private theorem primrec_rawUfinBaseRules (r nI : ℕ) : Primrec (rawUfinBaseRules r nI) := by
  unfold rawUfinBaseRules
  have hcohs : Primrec (fun numV : ℕ => rawCohorts numV r) := primrec_rawCohorts r
  have hC : Primrec (fun numV : ℕ => (rawCohorts numV r).length) := Primrec.list_length.comp hcohs
  have hnil : Primrec (fun numV : ℕ => cohIdx (rawCohorts numV r) []) :=
    primrec₂_cohIdx.comp hcohs (Primrec.const ([] : List ℕ))
  have hhd : Primrec (fun numV : ℕ => (cohIdx (rawCohorts numV r) [], ([] : List (Bool × ℕ)))) :=
    hnil.pair (Primrec.const ([] : List (Bool × ℕ)))
  have htl : Primrec (fun numV : ℕ =>
      (List.range nI).map fun f =>
        (boxCode (rawCohorts numV r).length f (cohIdx (rawCohorts numV r) [])
          (cohIdx (rawCohorts numV r) []), ([] : List (Bool × ℕ)))) := by
    refine Primrec.list_map (Primrec.const (List.range nI)) ?_
    have hstep : Primrec (fun p : ℕ × ℕ =>
        (boxCode (rawCohorts p.1 r).length p.2 (cohIdx (rawCohorts p.1 r) [])
          (cohIdx (rawCohorts p.1 r) []), ([] : List (Bool × ℕ)))) := by
      have hb := primrec_boxCode.comp
        ((((hC.comp Primrec.fst).pair Primrec.snd).pair (hnil.comp Primrec.fst)).pair
          (hnil.comp Primrec.fst))
      exact hb.pair (Primrec.const ([] : List (Bool × ℕ)))
    exact hstep.to₂
  exact Primrec.list_cons.comp hhd htl

private theorem primrec_rawUfinCopyRules (r nI : ℕ) :
    Primrec (fun p : ℕ × List (ℕ × List (Bool × ℕ)) => rawUfinCopyRules r nI p.1 p.2) := by
  unfold rawUfinCopyRules
  refine Primrec.list_flatMap Primrec.snd ?_
  have hstep : Primrec (fun p : (ℕ × List (ℕ × List (Bool × ℕ))) × (ℕ × List (Bool × ℕ)) =>
      let cohs := rawCohorts p.1.1 r
      let C := cohs.length
      let vs := rawRhsVars p.2.2
      let ts := (rawRhsTerms p.2.2).map fun a => (true, a)
      cohs.flatMap fun rest =>
        if rest.length + 1 ≤ r ∧ vs.length + rest.length ≤ r then
          let iM := cohIdx cohs (p.2.1 :: rest)
          let iM' := cohIdx cohs (vs ++ rest)
          (iM, ts ++ [(false, iM')]) ::
          (List.range nI).flatMap fun f =>
            cohs.map fun N =>
              let iN := cohIdx cohs N
              (boxCode C f iM iN, ts ++ [(false, boxCode C f iM' iN)])
        else []) := by
    have hcohsP : Primrec (fun p : (ℕ × List (ℕ × List (Bool × ℕ))) × (ℕ × List (Bool × ℕ)) =>
        rawCohorts p.1.1 r) :=
      (primrec_rawCohorts r).comp (Primrec.fst.comp Primrec.fst)
    refine Primrec.list_flatMap hcohsP ?_
    let Q := ((ℕ × List (ℕ × List (Bool × ℕ))) × (ℕ × List (Bool × ℕ))) × List ℕ
    have hcohsQ : Primrec (fun q : Q => rawCohorts q.1.1.1 r) := hcohsP.comp Primrec.fst
    have hCQ : Primrec (fun q : Q => (rawCohorts q.1.1.1 r).length) :=
      Primrec.list_length.comp hcohsQ
    have hvs : Primrec (fun q : Q => rawRhsVars q.1.2.2) :=
      primrec_rawRhsVars.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hts : Primrec (fun q : Q => (rawRhsTerms q.1.2.2).map fun a => (true, a)) :=
      Primrec.list_map
        (primrec_rawRhsTerms.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        ((Primrec.const true).pair Primrec.snd).to₂
    have hcond : PrimrecPred (fun q : Q =>
        q.2.length + 1 ≤ r ∧ (rawRhsVars q.1.2.2).length + q.2.length ≤ r) :=
      (PrimrecRel.comp Primrec.nat_le (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
        (Primrec.const r)).and
        (PrimrecRel.comp Primrec.nat_le
          (Primrec.nat_add.comp (Primrec.list_length.comp hvs)
            (Primrec.list_length.comp Primrec.snd))
          (Primrec.const r))
    have hiM : Primrec (fun q : Q => cohIdx (rawCohorts q.1.1.1 r) (q.1.2.1 :: q.2)) :=
      primrec₂_cohIdx.comp hcohsQ
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
    have hiM' : Primrec (fun q : Q =>
        cohIdx (rawCohorts q.1.1.1 r) (rawRhsVars q.1.2.2 ++ q.2)) :=
      primrec₂_cohIdx.comp hcohsQ (Primrec.list_append.comp hvs Primrec.snd)
    have htop : Primrec (fun q : Q =>
        (cohIdx (rawCohorts q.1.1.1 r) (q.1.2.1 :: q.2),
          (rawRhsTerms q.1.2.2).map (fun a => (true, a)) ++
            [(false, cohIdx (rawCohorts q.1.1.1 r) (rawRhsVars q.1.2.2 ++ q.2))])) :=
      hiM.pair (Primrec.list_append.comp hts
        (Primrec.list_cons.comp ((Primrec.const false).pair hiM')
          (Primrec.const ([] : List (Bool × ℕ)))))
    have hbox : Primrec (fun q : Q =>
        (List.range nI).flatMap fun f =>
          (rawCohorts q.1.1.1 r).map fun N =>
            let iN := cohIdx (rawCohorts q.1.1.1 r) N
            (boxCode (rawCohorts q.1.1.1 r).length f
                (cohIdx (rawCohorts q.1.1.1 r) (q.1.2.1 :: q.2)) iN,
              (rawRhsTerms q.1.2.2).map (fun a => (true, a)) ++
                [(false, boxCode (rawCohorts q.1.1.1 r).length f
                  (cohIdx (rawCohorts q.1.1.1 r) (rawRhsVars q.1.2.2 ++ q.2)) iN)])) := by
      refine Primrec.list_flatMap (Primrec.const (List.range nI)) ?_
      have hinner : Primrec (fun u : Q × ℕ =>
          (rawCohorts u.1.1.1.1 r).map fun N =>
            let iN := cohIdx (rawCohorts u.1.1.1.1 r) N
            (boxCode (rawCohorts u.1.1.1.1 r).length u.2
                (cohIdx (rawCohorts u.1.1.1.1 r) (u.1.1.2.1 :: u.1.2)) iN,
              (rawRhsTerms u.1.1.2.2).map (fun a => (true, a)) ++
                [(false, boxCode (rawCohorts u.1.1.1.1 r).length u.2
                  (cohIdx (rawCohorts u.1.1.1.1 r)
                    (rawRhsVars u.1.1.2.2 ++ u.1.2)) iN)])) := by
        refine Primrec.list_map (hcohsQ.comp Primrec.fst) ?_
        let Z := (Q × ℕ) × List ℕ
        have hQ : Primrec (fun z : Z => z.1.1) := Primrec.fst.comp Primrec.fst
        have hf2 : Primrec (fun z : Z => z.1.2) := Primrec.snd.comp Primrec.fst
        have hiN : Primrec (fun z : Z => cohIdx (rawCohorts z.1.1.1.1.1 r) z.2) :=
          primrec₂_cohIdx.comp (hcohsQ.comp hQ) Primrec.snd
        have hb1 := primrec_boxCode.comp ((((hCQ.comp hQ).pair hf2).pair (hiM.comp hQ)).pair hiN)
        have hb2 := primrec_boxCode.comp ((((hCQ.comp hQ).pair hf2).pair (hiM'.comp hQ)).pair hiN)
        exact (hb1.pair (Primrec.list_append.comp (hts.comp hQ)
          (Primrec.list_cons.comp ((Primrec.const false).pair hb2)
            (Primrec.const ([] : List (Bool × ℕ)))))).to₂
      exact hinner.to₂
    exact (Primrec.ite hcond (Primrec.list_cons.comp htop hbox)
      (Primrec.const ([] : List (ℕ × List (Bool × ℕ))))).to₂
  exact hstep.to₂

private theorem primrec_rawUfinPushRules (r nI : ℕ) :
    Primrec (fun p : ℕ × List (ℕ × ℕ × ℕ) => rawUfinPushRules r nI p.1 p.2) := by
  unfold rawUfinPushRules
  refine Primrec.list_flatMap Primrec.snd ?_
  have hstep1 : Primrec (fun p : (ℕ × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
      let cohs := rawCohorts p.1.1 r
      let C := cohs.length
      let iB1 := cohIdx cohs [p.2.2.1]
      cohs.flatMap fun rest =>
        cohs.flatMap fun NB =>
          if rest.length + 1 ≤ r ∧ NB.length + rest.length ≤ r then
            let iM := cohIdx cohs (p.2.1 :: rest)
            let iNB := cohIdx cohs NB
            let iM' := cohIdx cohs (NB ++ rest)
            let bBox := boxCode C p.2.2.2 iB1 iNB
            (iM, [(false, bBox), (false, iM')]) ::
            (List.range nI).flatMap fun f =>
              cohs.map fun N =>
                let iN := cohIdx cohs N
                (boxCode C f iM iN, [(false, bBox), (false, boxCode C f iM' iN)])
          else []) := by
    have hcohsP : Primrec (fun p : (ℕ × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        rawCohorts p.1.1 r) :=
      (primrec_rawCohorts r).comp (Primrec.fst.comp Primrec.fst)
    refine Primrec.list_flatMap hcohsP ?_
    have hstep2 : Primrec (fun p : ((ℕ × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × List ℕ =>
        let cohs := rawCohorts p.1.1.1 r
        let C := cohs.length
        let iB1 := cohIdx cohs [p.1.2.2.1]
        cohs.flatMap fun NB =>
          if p.2.length + 1 ≤ r ∧ NB.length + p.2.length ≤ r then
            let iM := cohIdx cohs (p.1.2.1 :: p.2)
            let iNB := cohIdx cohs NB
            let iM' := cohIdx cohs (NB ++ p.2)
            let bBox := boxCode C p.1.2.2.2 iB1 iNB
            (iM, [(false, bBox), (false, iM')]) ::
            (List.range nI).flatMap fun f =>
              cohs.map fun N =>
                let iN := cohIdx cohs N
                (boxCode C f iM iN, [(false, bBox), (false, boxCode C f iM' iN)])
          else []) := by
      refine Primrec.list_flatMap (hcohsP.comp Primrec.fst) ?_
      let Q := (((ℕ × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × List ℕ) × List ℕ
      have hcohsQ : Primrec (fun q : Q => rawCohorts q.1.1.1.1 r) :=
        hcohsP.comp (Primrec.fst.comp Primrec.fst)
      have hCQ : Primrec (fun q : Q => (rawCohorts q.1.1.1.1 r).length) :=
        Primrec.list_length.comp hcohsQ
      have hrest : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
      have hrule : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hcond : PrimrecPred (fun q : Q =>
          q.1.2.length + 1 ≤ r ∧ q.2.length + q.1.2.length ≤ r) :=
        (PrimrecRel.comp Primrec.nat_le (Primrec.succ.comp (Primrec.list_length.comp hrest))
          (Primrec.const r)).and
          (PrimrecRel.comp Primrec.nat_le
            (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.snd)
              (Primrec.list_length.comp hrest))
            (Primrec.const r))
      have hiB1 : Primrec (fun q : Q => cohIdx (rawCohorts q.1.1.1.1 r) [q.1.1.2.2.1]) :=
        primrec₂_cohIdx.comp hcohsQ
          (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp hrule))
            (Primrec.const ([] : List ℕ)))
      have hiM : Primrec (fun q : Q => cohIdx (rawCohorts q.1.1.1.1 r) (q.1.1.2.1 :: q.1.2)) :=
        primrec₂_cohIdx.comp hcohsQ (Primrec.list_cons.comp (Primrec.fst.comp hrule) hrest)
      have hiNB : Primrec (fun q : Q => cohIdx (rawCohorts q.1.1.1.1 r) q.2) :=
        primrec₂_cohIdx.comp hcohsQ Primrec.snd
      have hiM' : Primrec (fun q : Q => cohIdx (rawCohorts q.1.1.1.1 r) (q.2 ++ q.1.2)) :=
        primrec₂_cohIdx.comp hcohsQ (Primrec.list_append.comp Primrec.snd hrest)
      have hbBox : Primrec (fun q : Q =>
          boxCode (rawCohorts q.1.1.1.1 r).length q.1.1.2.2.2
            (cohIdx (rawCohorts q.1.1.1.1 r) [q.1.1.2.2.1])
            (cohIdx (rawCohorts q.1.1.1.1 r) q.2)) :=
        primrec_boxCode.comp
          (((hCQ.pair (Primrec.snd.comp (Primrec.snd.comp hrule))).pair hiB1).pair hiNB)
      have htop : Primrec (fun q : Q =>
          (cohIdx (rawCohorts q.1.1.1.1 r) (q.1.1.2.1 :: q.1.2),
            [(false, boxCode (rawCohorts q.1.1.1.1 r).length q.1.1.2.2.2
                (cohIdx (rawCohorts q.1.1.1.1 r) [q.1.1.2.2.1])
                (cohIdx (rawCohorts q.1.1.1.1 r) q.2)),
             (false, cohIdx (rawCohorts q.1.1.1.1 r) (q.2 ++ q.1.2))])) :=
        hiM.pair (Primrec.list_cons.comp ((Primrec.const false).pair hbBox)
          (Primrec.list_cons.comp ((Primrec.const false).pair hiM')
            (Primrec.const ([] : List (Bool × ℕ)))))
      have hbox : Primrec (fun q : Q =>
          (List.range nI).flatMap fun f =>
            (rawCohorts q.1.1.1.1 r).map fun N =>
              let iN := cohIdx (rawCohorts q.1.1.1.1 r) N
              (boxCode (rawCohorts q.1.1.1.1 r).length f
                  (cohIdx (rawCohorts q.1.1.1.1 r) (q.1.1.2.1 :: q.1.2)) iN,
                [(false, boxCode (rawCohorts q.1.1.1.1 r).length q.1.1.2.2.2
                    (cohIdx (rawCohorts q.1.1.1.1 r) [q.1.1.2.2.1])
                    (cohIdx (rawCohorts q.1.1.1.1 r) q.2)),
                 (false, boxCode (rawCohorts q.1.1.1.1 r).length f
                    (cohIdx (rawCohorts q.1.1.1.1 r) (q.2 ++ q.1.2)) iN)])) := by
        refine Primrec.list_flatMap (Primrec.const (List.range nI)) ?_
        have hinner : Primrec (fun u : Q × ℕ =>
            (rawCohorts u.1.1.1.1.1 r).map fun N =>
              let iN := cohIdx (rawCohorts u.1.1.1.1.1 r) N
              (boxCode (rawCohorts u.1.1.1.1.1 r).length u.2
                  (cohIdx (rawCohorts u.1.1.1.1.1 r) (u.1.1.1.2.1 :: u.1.1.2)) iN,
                [(false, boxCode (rawCohorts u.1.1.1.1.1 r).length u.1.1.1.2.2.2
                    (cohIdx (rawCohorts u.1.1.1.1.1 r) [u.1.1.1.2.2.1])
                    (cohIdx (rawCohorts u.1.1.1.1.1 r) u.1.2)),
                 (false, boxCode (rawCohorts u.1.1.1.1.1 r).length u.2
                    (cohIdx (rawCohorts u.1.1.1.1.1 r) (u.1.2 ++ u.1.1.2)) iN)])) := by
          refine Primrec.list_map (hcohsQ.comp Primrec.fst) ?_
          let Z := (Q × ℕ) × List ℕ
          have hQ : Primrec (fun z : Z => z.1.1) := Primrec.fst.comp Primrec.fst
          have hf2 : Primrec (fun z : Z => z.1.2) := Primrec.snd.comp Primrec.fst
          have hiN : Primrec (fun z : Z => cohIdx (rawCohorts z.1.1.1.1.1.1 r) z.2) :=
            primrec₂_cohIdx.comp (hcohsQ.comp hQ) Primrec.snd
          have hb1 := primrec_boxCode.comp ((((hCQ.comp hQ).pair hf2).pair (hiM.comp hQ)).pair hiN)
          have hb2 := primrec_boxCode.comp ((((hCQ.comp hQ).pair hf2).pair (hiM'.comp hQ)).pair hiN)
          exact (hb1.pair (Primrec.list_cons.comp
            ((Primrec.const false).pair (hbBox.comp hQ))
            (Primrec.list_cons.comp ((Primrec.const false).pair hb2)
              (Primrec.const ([] : List (Bool × ℕ)))))).to₂
        exact hinner.to₂
      exact (Primrec.ite hcond (Primrec.list_cons.comp htop hbox)
        (Primrec.const ([] : List (ℕ × List (Bool × ℕ))))).to₂
    exact hstep2.to₂
  exact hstep1.to₂

private theorem primrec_rawUfinPopRules (r : ℕ) :
    Primrec (fun p : ℕ × List (ℕ × ℕ × List (Bool × ℕ)) => rawUfinPopRules r p.1 p.2) := by
  unfold rawUfinPopRules
  refine Primrec.list_flatMap Primrec.snd ?_
  have hstep1 : Primrec (fun p : (ℕ × List (ℕ × ℕ × List (Bool × ℕ))) ×
        (ℕ × ℕ × List (Bool × ℕ)) =>
      let cohs := rawCohorts p.1.1 r
      let C := cohs.length
      let vs := rawRhsVars p.2.2.2
      let ts := (rawRhsTerms p.2.2.2).map fun a => (true, a)
      cohs.flatMap fun rest =>
        cohs.flatMap fun N' =>
          if rest.length + 1 ≤ r ∧ vs.length + N'.length ≤ r then
            let iM := cohIdx cohs (p.2.1 :: rest)
            let iN := cohIdx cohs (vs ++ N')
            let iRest := cohIdx cohs rest
            let iN' := cohIdx cohs N'
            [(boxCode C p.2.2.1 iM iN, ts ++ [(false, boxCode C p.2.2.1 iRest iN')])]
          else []) := by
    have hcohsP : Primrec (fun p : (ℕ × List (ℕ × ℕ × List (Bool × ℕ))) ×
          (ℕ × ℕ × List (Bool × ℕ)) => rawCohorts p.1.1 r) :=
      (primrec_rawCohorts r).comp (Primrec.fst.comp Primrec.fst)
    refine Primrec.list_flatMap hcohsP ?_
    have hstep2 : Primrec (fun p : ((ℕ × List (ℕ × ℕ × List (Bool × ℕ))) ×
          (ℕ × ℕ × List (Bool × ℕ))) × List ℕ =>
        let cohs := rawCohorts p.1.1.1 r
        let C := cohs.length
        let vs := rawRhsVars p.1.2.2.2
        let ts := (rawRhsTerms p.1.2.2.2).map fun a => (true, a)
        cohs.flatMap fun N' =>
          if p.2.length + 1 ≤ r ∧ vs.length + N'.length ≤ r then
            let iM := cohIdx cohs (p.1.2.1 :: p.2)
            let iN := cohIdx cohs (vs ++ N')
            let iRest := cohIdx cohs p.2
            let iN' := cohIdx cohs N'
            [(boxCode C p.1.2.2.1 iM iN, ts ++ [(false, boxCode C p.1.2.2.1 iRest iN')])]
          else []) := by
      refine Primrec.list_flatMap (hcohsP.comp Primrec.fst) ?_
      let Q := (((ℕ × List (ℕ × ℕ × List (Bool × ℕ))) × (ℕ × ℕ × List (Bool × ℕ))) × List ℕ) ×
        List ℕ
      have hcohsQ : Primrec (fun q : Q => rawCohorts q.1.1.1.1 r) :=
        hcohsP.comp (Primrec.fst.comp Primrec.fst)
      have hCQ : Primrec (fun q : Q => (rawCohorts q.1.1.1.1 r).length) :=
        Primrec.list_length.comp hcohsQ
      have hrest : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
      have hrule : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hvs : Primrec (fun q : Q => rawRhsVars q.1.1.2.2.2) :=
        primrec_rawRhsVars.comp (Primrec.snd.comp (Primrec.snd.comp hrule))
      have hts : Primrec (fun q : Q => (rawRhsTerms q.1.1.2.2.2).map fun a => (true, a)) :=
        Primrec.list_map (primrec_rawRhsTerms.comp (Primrec.snd.comp (Primrec.snd.comp hrule)))
          ((Primrec.const true).pair Primrec.snd).to₂
      have hcond : PrimrecPred (fun q : Q =>
          q.1.2.length + 1 ≤ r ∧ (rawRhsVars q.1.1.2.2.2).length + q.2.length ≤ r) :=
        (PrimrecRel.comp Primrec.nat_le (Primrec.succ.comp (Primrec.list_length.comp hrest))
          (Primrec.const r)).and
          (PrimrecRel.comp Primrec.nat_le
            (Primrec.nat_add.comp (Primrec.list_length.comp hvs)
              (Primrec.list_length.comp Primrec.snd))
            (Primrec.const r))
      have hiM := primrec₂_cohIdx.comp hcohsQ (Primrec.list_cons.comp (Primrec.fst.comp hrule)
        hrest)
      have hiN := primrec₂_cohIdx.comp hcohsQ (Primrec.list_append.comp hvs Primrec.snd)
      have hiRest := primrec₂_cohIdx.comp hcohsQ hrest
      have hiN' := primrec₂_cohIdx.comp hcohsQ Primrec.snd
      have hf := Primrec.fst.comp (Primrec.snd.comp hrule)
      have hb1 := primrec_boxCode.comp (((hCQ.pair hf).pair hiM).pair hiN)
      have hb2 := primrec_boxCode.comp (((hCQ.pair hf).pair hiRest).pair hiN')
      have hsing : Primrec (fun q : Q =>
          [(boxCode (rawCohorts q.1.1.1.1 r).length q.1.1.2.2.1
              (cohIdx (rawCohorts q.1.1.1.1 r) (q.1.1.2.1 :: q.1.2))
              (cohIdx (rawCohorts q.1.1.1.1 r) (rawRhsVars q.1.1.2.2.2 ++ q.2)),
            (rawRhsTerms q.1.1.2.2.2).map (fun a => (true, a)) ++
              [(false, boxCode (rawCohorts q.1.1.1.1 r).length q.1.1.2.2.1
                  (cohIdx (rawCohorts q.1.1.1.1 r) q.1.2)
                  (cohIdx (rawCohorts q.1.1.1.1 r) q.2))])]) :=
        Primrec.list_cons.comp
          (hb1.pair (Primrec.list_append.comp hts
            (Primrec.list_cons.comp ((Primrec.const false).pair hb2)
              (Primrec.const ([] : List (Bool × ℕ))))))
          (Primrec.const ([] : List (ℕ × List (Bool × ℕ))))
      exact (Primrec.ite hcond hsing (Primrec.const ([] : List (ℕ × List (Bool × ℕ))))).to₂
    exact hstep2.to₂
  exact hstep1.to₂

private theorem primrec_rawUfinNumNT (r nI : ℕ) :
    Primrec (fun x : RawUfinInput =>
      (rawCohorts x.numV r).length +
        nI * (rawCohorts x.numV r).length * (rawCohorts x.numV r).length) := by
  have hcohs : Primrec (fun x : RawUfinInput => rawCohorts x.numV r) :=
    (primrec_rawCohorts r).comp primrec_rawUfinInput_numV
  have hC : Primrec (fun x : RawUfinInput => (rawCohorts x.numV r).length) :=
    Primrec.list_length.comp hcohs
  exact Primrec.nat_add.comp hC
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const nI) hC) hC)

private theorem primrec_rawUfinStart (r : ℕ) :
    Primrec (fun x : RawUfinInput => cohIdx (rawCohorts x.numV r) [x.startV]) := by
  have hcohs : Primrec (fun x : RawUfinInput => rawCohorts x.numV r) :=
    (primrec_rawCohorts r).comp primrec_rawUfinInput_numV
  exact primrec₂_cohIdx.comp hcohs
    (Primrec.list_cons.comp primrec_rawUfinInput_startV (Primrec.const ([] : List ℕ)))

private theorem primrec_happend_list {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a ++ g a) :=
  Primrec.list_append.comp hf hg

private theorem primrec_comp_unary {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f (g a)) :=
  hf.comp hg

private theorem primrec_comp_pair {α β₁ β₂ γ : Type*}
    [Primcodable α] [Primcodable β₁] [Primcodable β₂] [Primcodable γ]
    {f : β₁ → β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : Primrec (fun p : β₁ × β₂ => f p.1 p.2)) (hg₁ : Primrec g₁) (hg₂ : Primrec g₂) :
    Primrec (fun a => f (g₁ a) (g₂ a)) :=
  hf.comp (hg₁.pair hg₂)

private theorem primrec_hrBase (r nI : ℕ) :
    Primrec (fun x : RawUfinInput => rawUfinBaseRules r nI x.numV) :=
  primrec_comp_unary (primrec_rawUfinBaseRules r nI) primrec_rawUfinInput_numV

private theorem primrec_hrCopy (r nI : ℕ) :
    Primrec (fun x : RawUfinInput => rawUfinCopyRules r nI x.numV x.cRules) :=
  primrec_comp_pair (primrec_rawUfinCopyRules r nI)
    primrec_rawUfinInput_numV primrec_rawUfinInput_cRules

private theorem primrec_hrPush (r nI : ℕ) :
    Primrec (fun x : RawUfinInput => rawUfinPushRules r nI x.numV x.pRules) :=
  primrec_comp_pair (primrec_rawUfinPushRules r nI)
    primrec_rawUfinInput_numV primrec_rawUfinInput_pRules

private theorem primrec_hrPop (r : ℕ) :
    Primrec (fun x : RawUfinInput => rawUfinPopRules r x.numV x.qRules) :=
  primrec_comp_pair (primrec_rawUfinPopRules r)
    primrec_rawUfinInput_numV primrec_rawUfinInput_qRules

private theorem primrec_rawUfinRules (r nI : ℕ) :
    Primrec (fun x : RawUfinInput =>
      rawUfinBaseRules r nI x.numV ++
        (rawUfinCopyRules r nI x.numV x.cRules ++
          (rawUfinPushRules r nI x.numV x.pRules ++ rawUfinPopRules r x.numV x.qRules))) :=
  primrec_happend_list (primrec_hrBase r nI)
    (primrec_happend_list (primrec_hrCopy r nI)
      (primrec_happend_list (primrec_hrPush r nI) (primrec_hrPop r)))

/-- `rawUfinToRawCFG r nI` is primitive recursive. -/
theorem primrec_rawUfinToRawCFG (r nI : ℕ) :
    Primrec (fun x : RawUfinInput =>
      rawUfinToRawCFG r nI x.numV x.startV x.cRules x.pRules x.qRules) := by
  have hmk := primrec_rawCFG_mk (primrec_rawUfinNumNT r nI) (primrec_rawUfinStart r)
    (primrec_rawUfinRules r nI)
  exact hmk.of_eq fun x => by rw [rawUfinToRawCFG]

/-! ### Exact Correspondence Between `rawUfinToRawCFG` and `cfgOfUfin` -/

/-- Encode an indexed-grammar RHS symbol (`Fin nV ⊕ Fin d`) as a raw symbol `Bool × ℕ`. -/
def encIGSym {nV d : ℕ} : Fin nV ⊕ Fin d → Bool × ℕ
  | Sum.inl A => (false, A.1)
  | Sum.inr a => (true, a.1)

theorem encIGSym_inl {nV d : ℕ} (A : Fin nV) :
    encIGSym (d := d) (Sum.inl A) = (false, A.1) := by rfl

theorem encIGSym_inr {nV d : ℕ} (a : Fin d) :
    encIGSym (nV := nV) (Sum.inr a) = (true, a.1) := by rfl

private lemma rawRhsVars_encIGSym {nV d : ℕ} (rhs : List (Fin nV ⊕ Fin d)) :
    rawRhsVars (rhs.map encIGSym) = (rhsVars rhs).map Fin.val := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl A =>
      change A.1 :: rawRhsVars (rhs.map encIGSym) = A.1 :: (rhsVars rhs).map Fin.val
      exact congrArg (A.1 :: ·) ih
    | inr a =>
      change rawRhsVars (rhs.map encIGSym) = (rhsVars rhs).map Fin.val
      exact ih

private lemma rawRhsTerms_encIGSym {nV d : ℕ} (rhs : List (Fin nV ⊕ Fin d)) :
    rawRhsTerms (rhs.map encIGSym) = (rhsTerms rhs).map Fin.val := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl A =>
      change rawRhsTerms (rhs.map encIGSym) = (rhsTerms rhs).map Fin.val
      exact ih
    | inr a =>
      change a.1 :: rawRhsTerms (rhs.map encIGSym) = a.1 :: (rhsTerms rhs).map Fin.val
      exact congrArg (a.1 :: ·) ih

/-- Exact language equality between `rawUfinToRawCFG` and `cfgOfUfin G r hr`. -/
theorem lang_rawUfinToRawCFG {d numV nI r : ℕ} (hr : 1 ≤ r)
    (G : IndexedGrammar (Fin numV) (Fin nI) (Fin d))
    {cRules : List (ℕ × List (Bool × ℕ))}
    {pRules : List (ℕ × ℕ × ℕ)}
    {qRules : List (ℕ × ℕ × List (Bool × ℕ))}
    (hc : ∀ x, x ∈ cRules ↔
      ∃ (A : Fin numV) (rhs : List (Fin numV ⊕ Fin d)),
        (A, rhs) ∈ G.copyRules ∧ x = (A.1, rhs.map encIGSym))
    (hp : ∀ x, x ∈ pRules ↔
      ∃ (A B : Fin numV) (f : Fin nI),
        (A, B, f) ∈ G.pushRules ∧ x = (A.1, B.1, f.1))
    (hq : ∀ x, x ∈ qRules ↔
      ∃ (A : Fin numV) (f : Fin nI) (rhs : List (Fin numV ⊕ Fin d)),
        (A, f, rhs) ∈ G.popRules ∧ x = (A.1, f.1, rhs.map encIGSym)) :
    (rawUfinToRawCFG r nI numV G.start.1 cRules pRules qRules).lang d =
      (cfgOfUfin G r hr).language := by
  classical
  let raw := rawUfinToRawCFG r nI numV G.start.1 cRules pRules qRules
  let cohs := rawCohorts numV r
  let C := cohs.length
  let eNT : UfinNT (Fin numV) (Fin nI) r ≃ Fin raw.numNT := ufinNTEquiv numV nI r
  have hstart_mem : [G.start.1] ∈ cohs :=
    mem_rawCohorts.mpr ⟨by simp [hr], fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact G.start.2⟩
  have hstart_lt : raw.start < raw.numNT := by
    have hlt : cohIdx cohs [G.start.1] < cohs.length := cohIdx_lt hstart_mem
    change cohIdx cohs [G.start.1] < cohs.length + nI * cohs.length * cohs.length
    omega
  rw [RawCFG.lang_of_start_lt hstart_lt]
  symm
  change (⟨UfinNT (Fin numV) (Fin nI) r, .top ⟨[G.start], by simp [hr]⟩,
    cfgOfUfinRules G r hr⟩ : ContextFreeGrammar (Fin d)).language = _
  refine cfg_language_eq_of_equiv
    ⟨UfinNT (Fin numV) (Fin nI) r, .top ⟨[G.start], by simp [hr]⟩, cfgOfUfinRules G r hr⟩
    (raw.toCFG d hstart_lt) eNT ?_ ?_
  · apply Fin.ext; rfl
  · intro A rhs
    dsimp only at A rhs ⊢
    rw [RawCFG.mem_toCFG_rules hstart_lt]
    simp only [decodeRawRule_eq_some_iff, exists_eq_right]
    let mapS : Symbol (Fin d) (UfinNT (Fin numV) (Fin nI) r) →
        Symbol (Fin d) (Fin raw.numNT) := fun x =>
      match x with
      | Symbol.nonterminal B => Symbol.nonterminal (eNT B)
      | Symbol.terminal a => Symbol.terminal a
    have hmap_eq : ∀ f : Symbol (Fin d) (UfinNT (Fin numV) (Fin nI) r) →
          Symbol (Fin d) (Fin raw.numNT),
        (∀ B, f (Symbol.nonterminal B) = Symbol.nonterminal (eNT B)) →
        (∀ a, f (Symbol.terminal a) = Symbol.terminal a) →
        rhs.map f = rhs.map mapS :=
      fun f hnt ht => List.map_congr_left fun x _ => by
        cases x with
        | nonterminal B => exact hnt B
        | terminal a => exact ht a
    rw [hmap_eq _ (fun _ => rfl) (fun _ => rfl)]
    have hmapS_nt : ∀ B : UfinNT (Fin numV) (Fin nI) r,
        mapS (Symbol.nonterminal B) = Symbol.nonterminal (eNT B) := fun _ => rfl
    have hts_enc : ∀ ts : List (Fin d),
        ((ts.map (Symbol.terminal : Fin d → Symbol (Fin d) (UfinNT (Fin numV) (Fin nI) r))).map
          mapS).map encodeSym = ts.map fun a => (true, a.1) := by
      intro ts; induction ts with
      | nil => rfl
      | cons a ts ih =>
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons]
        have hhead : encodeSym (mapS (Symbol.terminal a)) = (true, a.1) := encodeSym_terminal a
        rw [hhead]
        exact congrArg ((true, a.1) :: ·) ih
    let _ : Fintype (Fin numV) := inferInstance
    let _ : Fintype (Fin nI) := inferInstance
    let _ : Fintype (UfinCohort (Fin numV) r) := Fintype.ofFinite _
    have hinj_rule : ∀ (A₁ A₂ : UfinNT (Fin numV) (Fin nI) r)
        (r₁ r₂ : List (Symbol (Fin d) (UfinNT (Fin numV) (Fin nI) r))),
        ((eNT A₁).1, (r₁.map mapS).map encodeSym) = ((eNT A₂).1, (r₂.map mapS).map encodeSym) →
          A₁ = A₂ ∧ r₁ = r₂ := by
      intro A₁ A₂ r₁ r₂ hEq
      have hA : A₁ = A₂ := eNT.injective (Fin.ext (congrArg Prod.fst hEq))
      have hr_eq : (r₁.map mapS).map encodeSym = (r₂.map mapS).map encodeSym :=
        congrArg Prod.snd hEq
      have hsym_inj : Function.Injective (fun s => encodeSym (mapS s)) := by
        intro s₁ s₂ h
        cases s₁ <;> cases s₂ <;>
          simp only [mapS, encodeSym_terminal, encodeSym_nonterminal, Prod.mk.injEq] at h
        · exact congrArg Symbol.terminal (Fin.ext h.2)
        · exact False.elim (Bool.noConfusion h.1)
        · exact False.elim (Bool.noConfusion h.1)
        · exact congrArg Symbol.nonterminal (eNT.injective (Fin.ext h.2))
      rw [List.map_map, List.map_map] at hr_eq
      exact ⟨hA, List.map_injective_iff.mpr hsym_inj hr_eq⟩
    have henc_top : ∀ M : UfinCohort (Fin numV) r,
        (eNT (.top M)).1 = cohIdx cohs (M.1.map Fin.val) := fun _ => rfl
    have henc_box : ∀ (f : Fin nI) (M N : UfinCohort (Fin numV) r),
        (eNT (.box f M N)).1 =
          boxCode C f.1 (cohIdx cohs (M.1.map Fin.val)) (cohIdx cohs (N.1.map Fin.val)) :=
      fun _ _ _ => rfl
    have hraw_eq : ∀ {A₀ : UfinNT (Fin numV) (Fin nI) r}
        {r₀ : List (Symbol (Fin d) (UfinNT (Fin numV) (Fin nI) r))},
        ((eNT A).1, (rhs.map mapS).map encodeSym) = ((eNT A₀).1, (r₀.map mapS).map encodeSym) ↔
          (⟨A, rhs⟩ : ContextFreeRule (Fin d) (UfinNT (Fin numV) (Fin nI) r)) = ⟨A₀, r₀⟩ := by
      intro A₀ r₀
      constructor
      · intro h
        obtain ⟨rfl, rfl⟩ := hinj_rule A A₀ rhs r₀ h
        rfl
      · intro h; cases h; rfl
    constructor
    · intro hmem
      rw [mem_cfgOfUfinRules] at hmem
      dsimp only [raw, rawUfinToRawCFG, rawUfinBaseRules, rawUfinCopyRules, rawUfinPushRules,
        rawUfinPopRules]
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap, List.mem_range]
      rcases hmem with (h1 | ⟨f, h2⟩) | (⟨⟨A₀, rhs₀⟩, htr, rest, hlen, hcopy⟩ |
          (⟨⟨A₀, B₀, gIdx⟩, htr, ⟨rest, NB⟩, hlen, hpush⟩ |
            ⟨⟨A₀, f₀, rhs₀⟩, htr, ⟨rest, N'⟩, hlen, hpop⟩))
      · left; left
        exact (hraw_eq (A₀ := .top ⟨[], Nat.zero_le r⟩) (r₀ := [])).mpr h1
      · left; right
        refine ⟨f.1, f.2, ?_⟩
        exact ((hraw_eq (A₀ := .box f ⟨[], Nat.zero_le r⟩ ⟨[], Nat.zero_le r⟩) (r₀ := [])).mpr
          h2.symm).symm
      · right; left
        dsimp only at hlen hcopy
        refine ⟨(A₀.1, rhs₀.map encIGSym), (hc _).mpr ⟨A₀, rhs₀, htr, rfl⟩, rest.1.map Fin.val,
          mem_rawCohorts.mpr ⟨by simpa using rest.2, fun x hx => by
            rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩, ?_⟩
        have hlen' : (rest.1.map Fin.val).length + 1 ≤ r ∧
            (rawRhsVars (rhs₀.map encIGSym)).length + (rest.1.map Fin.val).length ≤ r := by
          simpa [rawRhsVars_encIGSym] using hlen
        simp only [hlen', and_self, ↓reduceIte, List.mem_cons, List.mem_flatMap, List.mem_range,
          List.mem_map]
        have hM'_eq : rawRhsVars (rhs₀.map encIGSym) ++ rest.1.map Fin.val =
            (rhsVars rhs₀).map Fin.val ++ rest.1.map Fin.val := by
          simp [rawRhsVars_encIGSym]
        have hts_eq : (rawRhsTerms (rhs₀.map encIGSym)).map (fun a => (true, a)) =
            (((rhsTerms rhs₀).map Symbol.terminal).map mapS).map encodeSym := by
          rw [rawRhsTerms_encIGSym, hts_enc]; simp [List.map_map, Function.comp_def]
        rcases hcopy with ht | ⟨⟨f, N⟩, hEq⟩
        · left
          have heq := hraw_eq.mpr ht
          simp only [List.map_append, List.map_cons, List.map_nil, hmapS_nt,
            encodeSym_nonterminal, henc_top] at heq
          rw [hM'_eq, hts_eq]
          exact heq
        · right
          refine ⟨f.1, f.2, N.1.map Fin.val,
            mem_rawCohorts.mpr ⟨by simpa using N.2, fun x hx => by
              rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩, ?_⟩
          have heq := (hraw_eq.mpr hEq.symm).symm
          simp only [List.map_append, List.map_cons, List.map_nil, hmapS_nt,
            encodeSym_nonterminal, henc_box] at heq
          rw [hM'_eq, hts_eq]
          exact heq
      · right; right; left
        dsimp only at hlen hpush
        refine ⟨(A₀.1, B₀.1, gIdx.1), (hp _).mpr ⟨A₀, B₀, gIdx, htr, rfl⟩, rest.1.map Fin.val,
          mem_rawCohorts.mpr ⟨by simpa using rest.2, fun x hx => by
            rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩,
          NB.1.map Fin.val,
          mem_rawCohorts.mpr ⟨by simpa using NB.2, fun x hx => by
            rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩, ?_⟩
        have hlen' : (rest.1.map Fin.val).length + 1 ≤ r ∧
            (NB.1.map Fin.val).length + (rest.1.map Fin.val).length ≤ r := by simpa using hlen
        simp only [hlen', and_self, ↓reduceIte, List.mem_cons, List.mem_flatMap, List.mem_range,
          List.mem_map]
        rcases hpush with ht | ⟨⟨f, N⟩, hEq⟩
        · left
          have heq := hraw_eq.mpr ht
          simp only [List.map_cons, List.map_nil, hmapS_nt, encodeSym_nonterminal, henc_top,
            henc_box, List.map_append] at heq
          exact heq
        · right
          refine ⟨f.1, f.2, N.1.map Fin.val,
            mem_rawCohorts.mpr ⟨by simpa using N.2, fun x hx => by
              rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩, ?_⟩
          have heq := (hraw_eq.mpr hEq.symm).symm
          simp only [List.map_cons, List.map_nil, hmapS_nt, encodeSym_nonterminal, henc_box,
            List.map_append] at heq
          exact heq
      · right; right; right
        dsimp only at hlen hpop
        refine ⟨(A₀.1, f₀.1, rhs₀.map encIGSym), (hq _).mpr ⟨A₀, f₀, rhs₀, htr, rfl⟩,
          rest.1.map Fin.val,
          mem_rawCohorts.mpr ⟨by simpa using rest.2, fun x hx => by
            rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩,
          N'.1.map Fin.val,
          mem_rawCohorts.mpr ⟨by simpa using N'.2, fun x hx => by
            rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩, ?_⟩
        have hlen' : (rest.1.map Fin.val).length + 1 ≤ r ∧
            (rawRhsVars (rhs₀.map encIGSym)).length + (N'.1.map Fin.val).length ≤ r := by
          simpa [rawRhsVars_encIGSym] using hlen
        simp only [hlen', and_self, ↓reduceIte, List.mem_singleton]
        have hN_eq : rawRhsVars (rhs₀.map encIGSym) ++ N'.1.map Fin.val =
            (rhsVars rhs₀).map Fin.val ++ N'.1.map Fin.val := by
          simp [rawRhsVars_encIGSym]
        have hts_eq : (rawRhsTerms (rhs₀.map encIGSym)).map (fun a => (true, a)) =
            (((rhsTerms rhs₀).map Symbol.terminal).map mapS).map encodeSym := by
          rw [rawRhsTerms_encIGSym, hts_enc]; simp [List.map_map, Function.comp_def]
        have heq := hraw_eq.mpr hpop
        simp only [List.map_append, List.map_cons, List.map_nil, hmapS_nt, encodeSym_nonterminal,
          henc_box] at heq
        rw [hN_eq, hts_eq]
        exact heq
    · intro hmem
      dsimp only [raw, rawUfinToRawCFG, rawUfinBaseRules, rawUfinCopyRules, rawUfinPushRules,
        rawUfinPopRules] at hmem
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
        List.mem_range] at hmem
      rw [mem_cfgOfUfinRules]
      have hlift_coh : ∀ L ∈ cohs, ∃ c : UfinCohort (Fin numV) r, c.1.map Fin.val = L := by
        intro L hL
        have hL' := mem_rawCohorts.mp hL
        refine ⟨⟨L.attach.map fun ⟨x, hx⟩ => ⟨x, hL'.2 x hx⟩, by simpa using hL'.1⟩, ?_⟩
        simp [List.map_map, Function.comp_def]
      rcases hmem with (h1 | ⟨f, hf, h2⟩) | (⟨r₀, hr₀, restL, hrestL, hcopy⟩ |
          (⟨r₀, hr₀, restL, hrestL, NBL, hNBL, hpush⟩ |
            ⟨r₀, hr₀, restL, hrestL, N'L, hN'L, hpop⟩))
      · left; left
        exact (hraw_eq (A₀ := .top ⟨[], Nat.zero_le r⟩) (r₀ := [])).mp h1
      · left; right
        refine ⟨⟨f, hf⟩, ?_⟩
        exact ((hraw_eq (A₀ := .box ⟨f, hf⟩ ⟨[], Nat.zero_le r⟩ ⟨[], Nat.zero_le r⟩) (r₀ := [])).mp
          h2.symm).symm
      · right; left
        obtain ⟨A₀, rhs₀, htr, rfl⟩ := (hc r₀).mp hr₀
        obtain ⟨rest, rfl⟩ := hlift_coh restL hrestL
        split_ifs at hcopy with hlen
        · have hlen' : rest.1.length + 1 ≤ r ∧ (rhsVars rhs₀).length + rest.1.length ≤ r := by
            simpa [rawRhsVars_encIGSym] using hlen
          refine ⟨(A₀, rhs₀), htr, rest, hlen', ?_⟩
          have hM'_eq : rawRhsVars (rhs₀.map encIGSym) ++ rest.1.map Fin.val =
              (rhsVars rhs₀).map Fin.val ++ rest.1.map Fin.val := by
            simp [rawRhsVars_encIGSym]
          have hts_eq : (rawRhsTerms (rhs₀.map encIGSym)).map (fun a => (true, a)) =
              (((rhsTerms rhs₀).map Symbol.terminal).map mapS).map encodeSym := by
            rw [rawRhsTerms_encIGSym, hts_enc]; simp [List.map_map, Function.comp_def]
          simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hcopy
          rcases hcopy with ht | ⟨f, hf, NL, hNL, hb⟩
          · left
            apply hraw_eq.mp
            rw [hM'_eq, hts_eq] at ht
            simp only [List.map_append, List.map_cons, List.map_nil, hmapS_nt,
              encodeSym_nonterminal, henc_top]
            exact ht
          · right
            obtain ⟨N, rfl⟩ := hlift_coh NL hNL
            refine ⟨(⟨f, hf⟩, N), ?_⟩
            symm; apply hraw_eq.mp
            rw [hM'_eq, hts_eq] at hb
            simp only [List.map_append, List.map_cons, List.map_nil, hmapS_nt,
              encodeSym_nonterminal, henc_box]
            exact hb.symm
        · cases hcopy
      · right; right; left
        obtain ⟨A₀, B₀, gIdx, htr, rfl⟩ := (hp r₀).mp hr₀
        obtain ⟨rest, rfl⟩ := hlift_coh restL hrestL
        obtain ⟨NB, rfl⟩ := hlift_coh NBL hNBL
        split_ifs at hpush with hlen
        · have hlen' : rest.1.length + 1 ≤ r ∧ NB.1.length + rest.1.length ≤ r := by
            simpa using hlen
          refine ⟨(A₀, B₀, gIdx), htr, (rest, NB), hlen', ?_⟩
          simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hpush
          rcases hpush with ht | ⟨f, hf, NL, hNL, hb⟩
          · left
            apply hraw_eq.mp
            simp only [List.map_cons, List.map_nil, hmapS_nt, encodeSym_nonterminal, henc_top,
              henc_box, List.map_append]
            exact ht
          · right
            obtain ⟨N, rfl⟩ := hlift_coh NL hNL
            refine ⟨(⟨f, hf⟩, N), ?_⟩
            symm; apply hraw_eq.mp
            simp only [List.map_cons, List.map_nil, hmapS_nt, encodeSym_nonterminal, henc_box,
              List.map_append]
            exact hb.symm
        · cases hpush
      · right; right; right
        obtain ⟨A₀, f₀, rhs₀, htr, rfl⟩ := (hq r₀).mp hr₀
        obtain ⟨rest, rfl⟩ := hlift_coh restL hrestL
        obtain ⟨N', rfl⟩ := hlift_coh N'L hN'L
        split_ifs at hpop with hlen
        · have hlen' : rest.1.length + 1 ≤ r ∧ (rhsVars rhs₀).length + N'.1.length ≤ r := by
            simpa [rawRhsVars_encIGSym] using hlen
          refine ⟨(A₀, f₀, rhs₀), htr, (rest, N'), hlen', ?_⟩
          rw [List.mem_singleton] at hpop
          have hN_eq : rawRhsVars (rhs₀.map encIGSym) ++ N'.1.map Fin.val =
              (rhsVars rhs₀).map Fin.val ++ N'.1.map Fin.val := by
            simp [rawRhsVars_encIGSym]
          have hts_eq : (rawRhsTerms (rhs₀.map encIGSym)).map (fun a => (true, a)) =
              (((rhsTerms rhs₀).map Symbol.terminal).map mapS).map encodeSym := by
            rw [rawRhsTerms_encIGSym, hts_enc]; simp [List.map_map, Function.comp_def]
          apply hraw_eq.mp
          rw [hN_eq, hts_eq] at hpop
          dsimp only at hpop
          simp only [List.map_append, List.map_cons, List.map_nil, hmapS_nt, encodeSym_nonterminal,
            henc_box]
          exact hpop
        · cases hpop

end Papers.arxiv_2212_01301
