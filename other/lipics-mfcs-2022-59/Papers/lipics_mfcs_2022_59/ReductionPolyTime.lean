module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.ReductionBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Computability of `padCNF` and `obddHardReduction`

This module certifies `computableInPolyTime_padCNF` and `computableInPolyTime_obddHardReduction`
over `encCNF`. All intermediate stages (`amFormula`, 2-block `liftClause`, `dualRail`, and
2-negative-variable `segerlindTransform`) operate on unary variable encodings `encCNFOver encUnary`,
converting back to binary `encCNF` in one final `CNF.relabel id` step.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: Basic PolyTime Combinators (`dedup`, `bitsNe`, `max`, `segerlindPrime`) -/

private theorem flatMap_singleton_eq_map {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [ih]

private theorem dedup_eq_reverse_eraseDupsBy_reverse {α : Type*} [DecidableEq α] [BEq α]
    [LawfulBEq α] (l : List α) :
    l.dedup = (l.reverse.eraseDupsBy (fun a b => a == b)).reverse := by
  induction l with
  | nil => simp [List.eraseDupsBy_eq_foldl]
  | cons a rest ih =>
    rw [List.dedup_cons, List.reverse_cons, List.eraseDupsBy_eq_foldl, List.foldl_append,
      ← List.eraseDupsBy_eq_foldl]
    simp only [List.foldl_cons, List.foldl_nil]
    have hfn : (fun x y : α => x == y) = (fun x y => decide (x = y)) := by
      funext x y; exact Bool.eq_iff_iff.2 (by simp)
    have hmem_iff : (rest.reverse.eraseDupsBy fun x y => x == y).any (fun y => a == y) = true ↔
        a ∈ rest := by
      rw [hfn, List.any_eq_true]
      constructor
      · rintro ⟨y, hy, hay⟩
        have hay' : a = y := beq_iff_eq.1 hay
        subst hay'
        exact List.mem_reverse.1 ((List.mem_eraseDupsBy_eq (l := rest.reverse)).1 hy)
      · intro ha
        exact ⟨a, (List.mem_eraseDupsBy_eq (l := rest.reverse)).2 (List.mem_reverse.2 ha),
          beq_self_eq_true a⟩
    by_cases ha : a ∈ rest
    · have hany : (rest.reverse.eraseDupsBy fun x y => x == y).any (fun y => a == y) = true :=
        hmem_iff.2 ha
      simp only [ha, ↓reduceIte, hany, ih]
    · have hany : (rest.reverse.eraseDupsBy fun x y => x == y).any (fun y => a == y) = false := by
        cases h : (rest.reverse.eraseDupsBy fun x y => x == y).any (fun y => a == y) with
        | false => rfl
        | true => exact (ha (hmem_iff.1 h)).elim
      simp only [ha, ↓reduceIte, hany, Bool.false_eq_true, List.reverse_append,
        List.reverse_singleton, List.singleton_append, ih]

private theorem computableInPolyTime_dedup_unary {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (f x).dedup) encIn (encList encUnary) := by
  have hrev1 : ComputableInPolyTime (fun x => (f x).reverse) encIn (encList encUnary) :=
    listReverseWithInput hf
  have hpred : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.1.2 == p.2)
      (encPair (encPair encIn encUnary) encUnary) encBool :=
    unary_beq' (by fun_prop) (by fun_prop)
  have herase : ComputableInPolyTime
      (fun x => (f x).reverse.eraseDupsBy fun a b => a == b) encIn (encList encUnary) :=
    eraseDupsByWithInput hrev1 hpred
  have hrev2 : ComputableInPolyTime
      (fun x => ((f x).reverse.eraseDupsBy fun a b => a == b).reverse) encIn (encList encUnary) :=
    listReverseWithInput herase
  convert hrev2 using 1
  funext x
  exact dedup_eq_reverse_eraseDupsBy_reverse (f x)

private theorem testBit_eq_bits_getD (val : ℕ) :
    ∀ j, Nat.testBit val j = (Nat.bits val).getD j false := by
  induction val using Nat.binaryRec with
  | zero =>
    intro j
    change Nat.testBit 0 j = [].getD j false
    simp
  | bit b m ih =>
    intro j
    by_cases hbm : b = false ∧ m = 0
    · rcases hbm with ⟨rfl, rfl⟩
      change Nat.testBit 0 j = [].getD j false
      simp
    · have hbits : Nat.bits (Nat.bit b m) = b :: Nat.bits m := by
        rw [Nat.bits_append_bit]
        cases b
        · exact fun hm => (hbm ⟨rfl, hm⟩).elim
        · simp
      rw [hbits]
      cases j with
      | zero => simp
      | succ j' => simp [Nat.testBit_bit_succ, ih j']

private theorem computableInPolyTime_congr {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encA encB) (hfg : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  have h : f = g := funext hfg
  rwa [← h]

private theorem computableInPolyTime_bitsNe :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => bitsNe p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encClause encUnary) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hrange : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => List.range p.1.2)
      encIn (encList encUnary) := unary_range' (by fun_prop)
  have hbits : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => Nat.bits q.1.2)
      (encPair encIn encUnary) encBits :=
    (by fun_prop : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2)
      (encPair encIn encUnary) encUnary).trans (unary_to_binary.trans natBits)
  have htb : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (Nat.bits q.1.2).getD q.2 false)
      (encPair encIn encUnary) encBool :=
    bitsGetDWithInput hbits (by fun_prop) false
  have hvar : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 + q.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  have hpol : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => !Nat.testBit q.1.2 q.2)
      (encPair encIn encUnary) encBool :=
    computableInPolyTime_congr (htb.trans bool_not) fun q => by simp [testBit_eq_bits_getD]
  exact mapWithInput hrange (hvar.prod hpol)

private theorem computableInPolyTime_bitsNe' {γ : Type} {encIn : γ ↪ List Bool}
    {base k val : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hval : ComputableInPolyTime val encIn encUnary) :
    ComputableInPolyTime (fun x => bitsNe (base x) (k x) (val x))
      encIn (encClause encUnary) :=
  ((hbase.prod hk).prod hval).trans computableInPolyTime_bitsNe

private theorem computableInPolyTime_unary_max' {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → ℕ} (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => max (a x) (b x)) encIn encUnary :=
  computableInPolyTime_congr (ite_decide (unary_le' ha hb) hb ha) fun x => by
    by_cases h : a x ≤ b x
    · simp [h]
    · simp [max_eq_left (Nat.le_of_not_le h), h]

private theorem computableInPolyTime_unary_pow_const {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → ℕ} (ha : ComputableInPolyTime a encIn encUnary) (d : ℕ) :
    ComputableInPolyTime (fun x => (a x) ^ d) encIn encUnary :=
  ha.trans (unary_pow d)

private theorem findPrimeFrom_eq_find (start : ℕ) :
    ∀ fuel, findPrimeFrom start fuel =
      start + (((List.range fuel).find? fun d => decide (Nat.Prime (start + d))).getD fuel)
  | 0 => by simp [findPrimeFrom]
  | fuel + 1 => by
    unfold findPrimeFrom
    rw [List.range_succ_eq_map, List.find?_cons]
    by_cases hp : Nat.Prime start
    · simp [hp]
    · simp only [hp, ↓reduceIte, Nat.add_zero]
      have hmap : ((List.range fuel).map (· + 1)).find?
            (fun d => decide (Nat.Prime (start + d))) =
          ((List.range fuel).find?
            (fun d => decide (Nat.Prime ((start + 1) + d)))).map (· + 1) := by
        rw [List.find?_map]
        have hfn : ((fun d => decide (Nat.Prime (start + d))) ∘ fun x => x + 1) =
            (fun d => decide (Nat.Prime (start + 1 + d))) := by
          funext d
          have : start + (d + 1) = start + 1 + d := by omega
          simp [this]
        rw [hfn]
      rw [hmap, findPrimeFrom_eq_find (start + 1) fuel]
      cases ((List.range fuel).find? fun d => decide (Nat.Prime (start + 1 + d))) <;>
        simp <;> omega

private theorem computableInPolyTime_segerlindPrime :
    ComputableInPolyTime segerlindPrime encUnary encUnary := by
  have hm : ComputableInPolyTime (fun n : ℕ => max n 1) encUnary encUnary :=
    computableInPolyTime_unary_max' id' (const 1)
  have hfuel : ComputableInPolyTime (fun n : ℕ => 4 * (max n 1) ^ 3) encUnary encUnary :=
    unary_mul' (const 4) (computableInPolyTime_unary_pow_const hm 3)
  have hstart : ComputableInPolyTime (fun n : ℕ => 4 * (max n 1) ^ 3 + 1) encUnary encUnary :=
    unary_add' hfuel (const 1)
  have hrange : ComputableInPolyTime (fun n : ℕ => List.range (4 * (max n 1) ^ 3))
      encUnary (encList encUnary) := unary_range' hfuel
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (Nat.Prime (4 * (max p.1 1) ^ 3 + 1 + p.2)))
      (encPair encUnary encUnary) encBool :=
    (unary_add' ((fst encUnary encUnary).trans hstart) (snd encUnary encUnary)).trans
      unary_decide_prime
  have hfind : ComputableInPolyTime
      (fun n : ℕ => (List.range (4 * (max n 1) ^ 3)).find?
        fun d => decide (Nat.Prime (4 * (max n 1) ^ 3 + 1 + d)))
      encUnary (encOption encUnary) := findWithInput hrange htest
  have hget : ComputableInPolyTime
      (fun n : ℕ => ((List.range (4 * (max n 1) ^ 3)).find?
        fun d => decide (Nat.Prime (4 * (max n 1) ^ 3 + 1 + d))).getD (4 * (max n 1) ^ 3))
      encUnary encUnary := optionGetDWithInput hfind hfuel
  exact computableInPolyTime_congr (unary_add' hstart hget) fun n => by
    rw [segerlindPrime_eq]; exact (findPrimeFrom_eq_find _ _).symm

/-! ### Part 2: Non-Recursive 2-Block / 2-NegVar Lifting Equalities -/

private def liftClause2 (K ℓ d powD : ℕ) (c : Clause ℕ) : CNF ℕ :=
  let bs := (c.map fun l => l.1 / ℓ).dedup
  if bs.length = 0 then
    [c.map fun l => (K * d + (l.1 % ℓ) * (K * powD) + (l.1 / ℓ) * powD, l.2)]
  else if bs.length = 1 then
    let i0 := bs.getD 0 0
    (List.range powD).map fun v0 =>
      bitsNe (i0 * d) d v0 ++
        c.map fun l =>
          let blk := l.1 / ℓ
          let val := if blk = i0 then v0 else 0
          (K * d + (l.1 % ℓ) * (K * powD) + blk * powD + val, l.2)
  else if bs.length = 2 then
    let i0 := bs.getD 0 0
    let i1 := bs.getD 1 0
    (List.range powD).flatMap fun v0 =>
      (List.range powD).map fun v1 =>
        bitsNe (i0 * d) d v0 ++ (bitsNe (i1 * d) d v1 ++
          c.map fun l =>
            let blk := l.1 / ℓ
            let val := if blk = i1 then v1 else if blk = i0 then v0 else 0
            (K * d + (l.1 % ℓ) * (K * powD) + blk * powD + val, l.2))
  else []

private theorem liftClause_eq_liftClause2 {K ℓ d : ℕ} {c : Clause ℕ}
    (hbw : clauseBlockWidth (fun v => v / ℓ) c ≤ 2) :
    liftClause K ℓ d c = liftClause2 K ℓ d (2 ^ d) c := by
  have hlen : (c.map fun l => l.1 / ℓ).dedup.length ≤ 2 := by
    have hcard : (c.map fun l => l.1 / ℓ).dedup.length =
        (c.map fun l => l.1 / ℓ).toFinset.card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]
    rw [hcard]; exact hbw
  rw [liftClause_eq]; unfold liftClause2
  dsimp only
  generalize hbs : (c.map fun l => l.1 / ℓ).dedup = bs at hlen ⊢
  rcases bs with _ | ⟨i0, _ | ⟨i1, rest⟩⟩
  · simp [varBob_eq]
  · simp only [List.length_cons, List.length_nil, Nat.zero_add, ↓reduceIte,
      List.getD_cons_zero, liftClauseAux_cons, liftClauseAux_nil, List.map_cons, List.map_nil,
      varAlice_eq, varBob_eq, Nat.add_zero]
    rw [flatMap_singleton_eq_map]
    refine List.map_congr_left fun v0 _ => ?_
    congr 1
    refine List.map_congr_left fun l _ => ?_
    simp [Function.update]
  · have hrest : rest = [] := by cases rest <;> simp at hlen ⊢
    subst hrest
    simp only [List.length_cons, List.length_nil, Nat.zero_add, ↓reduceIte,
      List.getD_cons_zero, List.getD_cons_succ, liftClauseAux_cons, liftClauseAux_nil,
      List.map_cons, List.map_nil, varAlice_eq, varBob_eq, Nat.add_zero]
    refine List.flatMap_congr fun v0 _ => ?_
    rw [flatMap_singleton_eq_map, List.map_map]
    refine List.map_congr_left fun v1 _ => ?_
    simp only [Function.comp_def]
    congr 2
    refine List.map_congr_left fun l _ => ?_
    simp [Function.update]

private def segerlindLiftClause2 (n p t : ℕ) (c : Clause ℕ) : CNF ℕ :=
  let B := segerlindBlock n p
  let negVars := ((c.filter fun l => !l.2).map Prod.fst).dedup
  let posPart := (c.filter fun l => l.2).flatMap fun l =>
    (List.range B).map fun r => (affinePerm p t (l.1 * B + r), true)
  let negLits := c.filter fun l => !l.2
  if negVars.length = 0 then
    [(p + t, false) :: (posPart ++ negLits.map fun l => (affinePerm p t (l.1 * B), false))]
  else if negVars.length = 1 then
    let u0 := negVars.getD 0 0
    (List.range B).map fun r0 =>
      (p + t, false) :: (posPart ++ negLits.map fun l =>
        (affinePerm p t (l.1 * B + if l.1 = u0 then r0 else 0), false))
  else if negVars.length = 2 then
    let u0 := negVars.getD 0 0
    let u1 := negVars.getD 1 0
    (List.range B).flatMap fun r0 =>
      (List.range B).map fun r1 =>
        (p + t, false) :: (posPart ++ negLits.map fun l =>
          (affinePerm p t (l.1 * B + if l.1 = u0 then r0 else if l.1 = u1 then r1 else 0), false))
  else []

private theorem segerlindLiftClause_eq_segerlindLiftClause2 {n p t : ℕ} {c : Clause ℕ}
    (hnw : clauseNegWidth c ≤ 2) :
    segerlindLiftClause n p t c = segerlindLiftClause2 n p t c := by
  have hlen : ((c.filter fun l => !l.2).map Prod.fst).dedup.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]
    have hsub : ((c.filter fun l => !l.2).map Prod.fst).toFinset ⊆
        (c.filter fun l => !l.2).toFinset.image Prod.fst := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 ha)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hnw)
  rw [segerlindLiftClause_eq]; unfold segerlindLiftClause2
  simp_rw [segerlindClause_eq]
  generalize hnv : ((c.filter fun l => !l.2).map Prod.fst).dedup = nv at hlen ⊢
  rcases nv with _ | ⟨u0, _ | ⟨u1, rest⟩⟩
  · simp
  · simp only [List.length_cons, List.length_nil, Nat.zero_add, ↓reduceIte,
      List.getD_cons_zero, enumNegMaps_cons, enumNegMaps_nil, List.map_cons, List.map_nil]
    rw [flatMap_singleton_eq_map, List.map_map]
    refine List.map_congr_left fun r0 _ => ?_
    simp only [Function.comp_def]
    congr 2
    refine List.map_congr_left fun l _ => ?_
    simp [Function.update]
  · have hrest : rest = [] := by cases rest <;> simp at hlen ⊢
    subst hrest
    simp only [List.length_cons, List.length_nil, Nat.zero_add, ↓reduceIte,
      List.getD_cons_zero, List.getD_cons_succ, enumNegMaps_cons, enumNegMaps_nil,
      List.map_cons, List.map_nil, List.map_flatMap]
    refine List.flatMap_congr fun r0 _ => ?_
    rw [flatMap_singleton_eq_map]
    refine List.map_congr_left fun r1 _ => ?_
    congr 2
    refine List.map_congr_left fun l _ => ?_
    simp [Function.update]

/-! ### Part 3: Polynomial-Time Computability of `padCNF` and `obddHardReduction` -/

theorem computableInPolyTime_padCNF (N₀ : ℕ) :
    ComputableInPolyTime (padCNF N₀) encCNF encCNF := by
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    length_list (encClause encNat)
  have hmax : ComputableInPolyTime (fun φ : CNF ℕ => max φ.length N₀) encCNF encUnary :=
    computableInPolyTime_unary_max' hlen (const N₀)
  have hrange : ComputableInPolyTime (fun φ : CNF ℕ => List.range (max φ.length N₀))
      encCNF (encList encUnary) := unary_range' hmax
  have hclause : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => ([(p.2, true), (p.2, false)] : Clause ℕ))
      (encPair encCNF encUnary) (encClause encNat) := by
    have hv : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2) (encPair encCNF encUnary) encNat :=
      (snd encCNF encUnary).trans unary_to_binary
    have hl1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (p.2, true))
        (encPair encCNF encUnary) (encPair encNat encBool) := hv.prod (const true)
    have hl2 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (p.2, false))
        (encPair encCNF encUnary) (encPair encNat encBool) := hv.prod (const false)
    have hnil : ComputableInPolyTime (fun _ : CNF ℕ × ℕ => ([] : Clause ℕ))
        (encPair encCNF encUnary) (encClause encNat) := const []
    have htail : ComputableInPolyTime (fun p : CNF ℕ × ℕ => ([(p.2, false)] : Clause ℕ))
        (encPair encCNF encUnary) (encClause encNat) :=
      (hl2.prod hnil).trans (cons (encPair encNat encBool))
    exact (hl1.prod htail).trans (cons (encPair encNat encBool))
  have hpad : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range (max φ.length N₀)).map fun v => [(v, true), (v, false)])
      encCNF encCNF := mapWithInput hrange hclause
  exact listAppend' id' hpad

private theorem computableInPolyTime_amFormula :
    ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) => amFormula p.1 p.2.1 p.2.2)
      (encPair (encCNFOver encUnary) (encPair encUnary encUnary))
      (encCNFOver encUnary) := by
  let encIn := encPair (encCNFOver encUnary) (encPair encUnary encUnary)
  have hφ : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => p.1) encIn (encCNFOver encUnary) := by
    fun_prop
  have hn : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => p.2.1) encIn encUnary := by fun_prop
  have hb : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => p.2.2) encIn encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => p.1.length) encIn encUnary :=
    hφ.trans (length_list (encClause encUnary))
  have hL : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => amWidthL p.2.2) encIn encUnary :=
    unary_add' (unary_mul' (const 3) hb) (const 2)
  have hkL : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => amBitsL p.2.2) encIn encUnary :=
    hL.trans (unary_clog_const 2)
  have hpowL : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => 2 ^ amBitsL p.2.2)
      encIn encUnary := unary_pow_clog_const hL 2 2
  have hkQ : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => amBitsQ p.1.length) encIn encUnary :=
    computableInPolyTime_unary_max' (hm.trans (unary_clog_const 2)) (const 1)
  have hpowQ : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => 2 ^ amBitsQ p.1.length)
      encIn encUnary := by
    have h1 : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => 2 ^ Nat.clog 2 p.1.length)
        encIn encUnary := unary_pow_clog_const hm 2 2
    have hle := unary_le' (hm.trans (unary_clog_const 2)) (const 1)
    have hite := ite_decide hle (const 2) h1
    convert hite using 1
    funext p
    rw [amBitsQ_eq]
    by_cases h : Nat.clog 2 p.1.length ≤ 1
    · simp [h]
    · simp [max_eq_left (by omega : 1 ≤ Nat.clog 2 p.1.length), h]
  have hℓ : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) => amBlockSize p.2.1 p.1.length p.2.2) encIn encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) hn) (unary_mul' (const 2) hkL)) hkQ
  have hsing : ∀ {γ : Type} {e : γ ↪ List Bool} {v : γ → ℕ} {pol : γ → Bool},
      ComputableInPolyTime v e encUnary → ComputableInPolyTime pol e encBool →
      ComputableInPolyTime (fun x => [(v x, pol x)]) e (encClause encUnary) :=
    fun hv hpol => ((hv.prod hpol).prod (const [])).trans (cons (encPair encUnary encBool))
  -- 1. amRootClauses
  have hroot : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) => amRootClauses p.2.1 p.1.length p.2.2)
      encIn (encCNFOver encUnary) := by
    have hvr := unary_range' hn
    have hc1 : ComputableInPolyTime
        (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ => [(varD q.1.2.1 q.1.1.length q.1.2.2 0 q.2 false, false)])
        (encPair encIn encUnary) (encClause encUnary) :=
      hsing (by simp_rw [varD_eq]; simp only [Nat.zero_mul, Nat.zero_add, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]; fun_prop) (const false)
    have hc2 : ComputableInPolyTime
        (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ => [(varD q.1.2.1 q.1.1.length q.1.2.2 0 q.2 true, false)])
        (encPair encIn encUnary) (encClause encUnary) :=
      hsing (by simp_rw [varD_eq]; simp only [Nat.zero_mul, Nat.zero_add, ↓reduceIte]; fun_prop)
        (const false)
    have hpair : ComputableInPolyTime
        (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ =>
          [[(varD q.1.2.1 q.1.1.length q.1.2.2 0 q.2 false, false)],
           [(varD q.1.2.1 q.1.1.length q.1.2.2 0 q.2 true, false)]])
        (encPair encIn encUnary) (encCNFOver encUnary) :=
      (hc1.prod ((hc2.prod (const [])).trans (cons (encClause encUnary)))).trans
        (cons (encClause encUnary))
    exact flatMapWithInput hvr hpair
  -- 2. amLeafClauses
  have hleaf : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) => amLeafClauses p.1 p.2.1 p.2.2)
      encIn (encCNFOver encUnary) := by
    let encA := encPair encIn encUnary
    have hA_in : ComputableInPolyTime (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ => q.1) encA encIn := by
      fun_prop
    have ht : ComputableInPolyTime
        (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ => childBlock (amWidthL q.1.2.2) (q.1.2.1 - 1) q.2)
        encA encUnary :=
      unary_add' (unary_add' (const 1)
        (unary_mul' (unary_sub' (hA_in.trans hn) (const 1)) (hA_in.trans hL))) (snd encIn encUnary)
    have hbaseQ : ComputableInPolyTime
        (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ =>
          varQ q.1.2.1 q.1.1.length q.1.2.2 (childBlock (amWidthL q.1.2.2) (q.1.2.1 - 1) q.2) 0)
        encA encUnary :=
      unary_add' (unary_add' (unary_add' (unary_mul' ht (hA_in.trans hℓ))
        (unary_mul' (const 2) (hA_in.trans hn))) (unary_mul' (const 2) (hA_in.trans hkL))) (const 0)
    have hoob_list : ComputableInPolyTime
        (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ =>
          (List.range (2 ^ amBitsQ q.1.1.length)).filter fun r => decide (q.1.1.length ≤ r))
        encA (encList encUnary) :=
      filterWithInput (unary_range' (hA_in.trans hpowQ))
        (unary_le' ((fst encA encUnary).trans (hA_in.trans hm)) (snd encA encUnary))
    have hoob_fn : ComputableInPolyTime
        (fun q : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
          bitsNe (varQ q.1.1.2.1 q.1.1.1.length q.1.1.2.2
            (childBlock (amWidthL q.1.1.2.2) (q.1.1.2.1 - 1) q.1.2) 0)
            (amBitsQ q.1.1.1.length) q.2)
        (encPair encA encUnary) (encClause encUnary) :=
      computableInPolyTime_bitsNe' ((fst encA encUnary).trans hbaseQ)
        ((fst encA encUnary).trans (hA_in.trans hkQ)) (snd encA encUnary)
    have hoob := mapWithInput (f := fun (q : (CNF ℕ × (ℕ × ℕ)) × ℕ) (a : ℕ) =>
        bitsNe (varQ q.1.2.1 q.1.1.length q.1.2.2
          (childBlock (amWidthL q.1.2.2) (q.1.2.1 - 1) q.2) 0)
          (amBitsQ q.1.1.length) a) hoob_list hoob_fn
    have hzip : ComputableInPolyTime (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ => q.1.1.zipIdx)
        encA (encList (encPair (encClause encUnary) encUnary)) :=
      (hA_in.trans hφ).trans (zipIdx (encClause encUnary))
    let encB := encPair encA (encPair (encClause encUnary) encUnary)
    let encC := encPair encB (encPair encUnary encBool)
    have hC_A : ComputableInPolyTime
        (fun s : (((CNF ℕ × (ℕ × ℕ)) × ℕ) × (Clause ℕ × ℕ)) × Literal ℕ => s.1.1) encC encA := by
      fun_prop
    have hC_q : ComputableInPolyTime
        (fun s : (((CNF ℕ × (ℕ × ℕ)) × ℕ) × (Clause ℕ × ℕ)) × Literal ℕ => s.1.2.2)
        encC encUnary := by
      fun_prop
    have hC_v : ComputableInPolyTime
        (fun s : (((CNF ℕ × (ℕ × ℕ)) × ℕ) × (Clause ℕ × ℕ)) × Literal ℕ => s.2.1)
        encC encUnary := by
      fun_prop
    have hC_b : ComputableInPolyTime
        (fun s : (((CNF ℕ × (ℕ × ℕ)) × ℕ) × (Clause ℕ × ℕ)) × Literal ℕ => s.2.2) encC encBool := by
      fun_prop
    have hB_cl : ComputableInPolyTime
        (fun r : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × (Clause ℕ × ℕ) => r.2.1) encB (encClause encUnary) := by
      fun_prop
    have hval_inner : ComputableInPolyTime
        (fun r : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × (Clause ℕ × ℕ) =>
          r.2.1.map fun lit =>
            bitsNe (varQ r.1.1.2.1 r.1.1.1.length r.1.1.2.2
              (childBlock (amWidthL r.1.1.2.2) (r.1.1.2.1 - 1) r.1.2) 0)
              (amBitsQ r.1.1.1.length) r.2.2 ++
            [(varD r.1.1.2.1 r.1.1.1.length r.1.1.2.2
              (childBlock (amWidthL r.1.1.2.2) (r.1.1.2.1 - 1) r.1.2) lit.1 lit.2, true)])
        encB (encList (encClause encUnary)) := by
      have hbn := computableInPolyTime_bitsNe' (hC_A.trans hbaseQ)
        (hC_A.trans (hA_in.trans hkQ)) hC_q
      have hvd : ComputableInPolyTime
          (fun s : (((CNF ℕ × (ℕ × ℕ)) × ℕ) × (Clause ℕ × ℕ)) × Literal ℕ =>
            varD s.1.1.1.2.1 s.1.1.1.1.length s.1.1.1.2.2
              (childBlock (amWidthL s.1.1.1.2.2) (s.1.1.1.2.1 - 1) s.1.1.2) s.2.1 s.2.2)
          encC encUnary :=
        unary_add' (unary_add' (unary_mul' (hC_A.trans ht) (hC_A.trans (hA_in.trans hℓ)))
          (unary_mul' (const 2) hC_v)) (ite_decide hC_b (const 1) (const 0))
      exact mapWithInput hB_cl (listAppend' hbn (hsing hvd (const true)))
    have hval := flatMapWithInput
      (f := fun (q : (CNF ℕ × (ℕ × ℕ)) × ℕ) (clq : Clause ℕ × ℕ) =>
        clq.1.map fun lit =>
          bitsNe (varQ q.1.2.1 q.1.1.length q.1.2.2
            (childBlock (amWidthL q.1.2.2) (q.1.2.1 - 1) q.2) 0)
            (amBitsQ q.1.1.length) clq.2 ++
          [(varD q.1.2.1 q.1.1.length q.1.2.2
            (childBlock (amWidthL q.1.2.2) (q.1.2.1 - 1) q.2) lit.1 lit.2, true)])
      hzip hval_inner
    exact flatMapWithInput (unary_range' hL) (listAppend' hoob hval)
  -- 3. amInternalClauses
  have hint : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) => amInternalClauses p.2.1 p.1.length p.2.2)
      encIn (encCNFOver encUnary) := by
    let encD := encPair encIn encUnary
    have hD_in : ComputableInPolyTime (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ => q.1) encD encIn := by
      fun_prop
    have hlb : ComputableInPolyTime
        (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ => levelBlocks (amWidthL q.1.2.2) q.2)
        encD (encList encUnary) := by
      have h0 := unary_eq' (snd encIn encUnary) (const 0)
      have hz : ComputableInPolyTime (fun _ : (CNF ℕ × (ℕ × ℕ)) × ℕ => ([0] : List ℕ))
          encD (encList encUnary) := const [0]
      have hDA_d : ComputableInPolyTime (fun s : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ => s.1.2)
          (encPair encD encUnary) encUnary := by fun_prop
      have hnz : ComputableInPolyTime
          (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ =>
            (List.range (amWidthL q.1.2.2)).map fun a => childBlock (amWidthL q.1.2.2) (q.2 - 1) a)
          encD (encList encUnary) :=
        mapWithInput (unary_range' (hD_in.trans hL))
          (unary_add' (unary_add' (const 1)
            (unary_mul' (unary_sub' hDA_d (const 1))
              ((fst encD encUnary).trans (hD_in.trans hL)))) (snd encD encUnary))
      have hite := ite_decide h0 hz hnz
      convert hite using 1
      funext ⟨p, d⟩
      cases d <;> simp
    let encT := encPair encD encUnary
    have hT_in : ComputableInPolyTime (fun q : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1)
        encT encIn := by
      fun_prop
    have hbase1 : ComputableInPolyTime
        (fun q : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
          varP1 q.1.1.2.1 q.1.1.1.length q.1.1.2.2 q.2 0) encT encUnary :=
      unary_add' (unary_add' (unary_mul' (snd encD encUnary) (hT_in.trans hℓ))
        (unary_mul' (const 2) (hT_in.trans hn))) (const 0)
    have hbase2 : ComputableInPolyTime
        (fun q : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
          varP2 q.1.1.2.1 q.1.1.1.length q.1.1.2.2 q.2 0) encT encUnary :=
      unary_add' (unary_add' (unary_add' (unary_mul' (snd encD encUnary) (hT_in.trans hℓ))
        (unary_mul' (const 2) (hT_in.trans hn))) (hT_in.trans hkL)) (const 0)
    have hoob_filter : ComputableInPolyTime
        (fun q : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
          (List.range (2 ^ amBitsL q.1.1.2.2)).filter fun a => decide (amWidthL q.1.1.2.2 ≤ a))
        encT (encList encUnary) :=
      filterWithInput (unary_range' (hT_in.trans hpowL))
        (unary_le' ((fst encT encUnary).trans (hT_in.trans hL)) (snd encT encUnary))
    have hoob1_fn : ComputableInPolyTime
        (fun q : (((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
          bitsNe (varP1 q.1.1.1.2.1 q.1.1.1.1.length q.1.1.1.2.2 q.1.2 0)
            (amBitsL q.1.1.1.2.2) q.2) (encPair encT encUnary) (encClause encUnary) :=
      computableInPolyTime_bitsNe' ((fst encT encUnary).trans hbase1)
        ((fst encT encUnary).trans (hT_in.trans hkL)) (snd encT encUnary)
    have hoob2_fn : ComputableInPolyTime
        (fun q : (((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
          bitsNe (varP2 q.1.1.1.2.1 q.1.1.1.1.length q.1.1.1.2.2 q.1.2 0)
            (amBitsL q.1.1.1.2.2) q.2) (encPair encT encUnary) (encClause encUnary) :=
      computableInPolyTime_bitsNe' ((fst encT encUnary).trans hbase2)
        ((fst encT encUnary).trans (hT_in.trans hkL)) (snd encT encUnary)
    have hoob1 := mapWithInput (f := fun (q : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) (a : ℕ) =>
        bitsNe (varP1 q.1.1.2.1 q.1.1.1.length q.1.1.2.2 q.2 0)
          (amBitsL q.1.1.2.2) a) hoob_filter hoob1_fn
    have hoob2 := mapWithInput (f := fun (q : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) (a : ℕ) =>
        bitsNe (varP2 q.1.1.2.1 q.1.1.1.length q.1.1.2.2 q.2 0)
          (amBitsL q.1.1.2.2) a) hoob_filter hoob2_fn
    have mkStep : ∀ (baseFn : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ → ℕ) (forbPol : Bool),
        ComputableInPolyTime baseFn encT encUnary →
        ComputableInPolyTime
          (fun q : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
            (List.range (amWidthL q.1.1.2.2)).flatMap fun a =>
              (List.range q.1.1.2.1).flatMap fun v =>
                [false, true].flatMap fun pol =>
                  if v = q.1.2 ∧ pol = forbPol then []
                  else [bitsNe (baseFn q) (amBitsL q.1.1.2.2) a ++
                    [(varD q.1.1.2.1 q.1.1.1.length q.1.1.2.2
                        (childBlock (amWidthL q.1.1.2.2) q.1.2 a) v pol, false),
                     (varD q.1.1.2.1 q.1.1.1.length q.1.1.2.2 q.2 v pol, true)]])
          encT (encCNFOver encUnary) := by
      intro baseFn forbPol hbf
      let encTA := encPair encT encUnary
      let encTAV := encPair encTA encUnary
      let encTAVP := encPair encTAV encBool
      have hP_T : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool => s.1.1.1) encTAVP encT := by
        fun_prop
      have hP_in : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool => s.1.1.1.1.1)
          encTAVP encIn := by fun_prop
      have hP_d : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool => s.1.1.1.1.2)
          encTAVP encUnary := by fun_prop
      have hP_t : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool => s.1.1.1.2)
          encTAVP encUnary := by fun_prop
      have hP_a : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool => s.1.1.2)
          encTAVP encUnary := by fun_prop
      have hP_v : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool => s.1.2)
          encTAVP encUnary := by fun_prop
      have hcond' : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool =>
            decide (s.1.2 = s.1.1.1.1.2 ∧ s.2 = forbPol))
          encTAVP encBool := by
        have h1 := unary_eq' hP_v hP_d
        have h2 : ComputableInPolyTime
            (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool =>
              decide (s.2 = forbPol)) encTAVP encBool := by
          cases forbPol
          · exact computableInPolyTime_congr ((snd encTAV encBool).trans bool_not) fun s => by
              cases s.2 <;> rfl
          · exact computableInPolyTime_congr (snd encTAV encBool) fun s => by
              cases s.2 <;> rfl
        exact computableInPolyTime_congr (bool_and' h1 h2) fun s => by simp
      have hch : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool =>
            childBlock (amWidthL s.1.1.1.1.1.2.2) s.1.1.1.1.2 s.1.1.2)
          encTAVP encUnary :=
        unary_add' (unary_add' (const 1) (unary_mul' hP_d (hP_in.trans hL))) hP_a
      have hℓs := hP_in.trans hℓ
      have hpol_off : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool =>
            if s.2 then (1 : ℕ) else 0) encTAVP encUnary :=
        ite_decide (snd encTAV encBool) (const 1) (const 0)
      have hvd1 := unary_add'
        (unary_add' (unary_mul' hch hℓs) (unary_mul' (const 2) hP_v)) hpol_off
      have hvd2 := unary_add'
        (unary_add' (unary_mul' hP_t hℓs) (unary_mul' (const 2) hP_v)) hpol_off
      have hl1 : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool =>
            (varD s.1.1.1.1.1.2.1 s.1.1.1.1.1.1.length s.1.1.1.1.1.2.2
              (childBlock (amWidthL s.1.1.1.1.1.2.2) s.1.1.1.1.2 s.1.1.2) s.1.2 s.2, false))
          encTAVP (encPair encUnary encBool) := hvd1.prod (const false)
      have hl2 : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool =>
            (varD s.1.1.1.1.1.2.1 s.1.1.1.1.1.1.length s.1.1.1.1.1.2.2 s.1.1.1.2 s.1.2 s.2, true))
          encTAVP (encPair encUnary encBool) := hvd2.prod (const true)
      have hnilL : ComputableInPolyTime
          (fun _ : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool => ([] : Clause ℕ))
          encTAVP (encClause encUnary) := const []
      have h2lits : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool =>
            [(varD s.1.1.1.1.1.2.1 s.1.1.1.1.1.1.length s.1.1.1.1.1.2.2
                (childBlock (amWidthL s.1.1.1.1.1.2.2) s.1.1.1.1.2 s.1.1.2) s.1.2 s.2, false),
             (varD s.1.1.1.1.1.2.1 s.1.1.1.1.1.1.length s.1.1.1.1.1.2.2
                s.1.1.1.2 s.1.2 s.2, true)])
          encTAVP (encClause encUnary) :=
        (hl1.prod ((hl2.prod hnilL).trans (cons (encPair encUnary encBool)))).trans
          (cons (encPair encUnary encBool))
      have hbn := computableInPolyTime_bitsNe' (hP_T.trans hbf) (hP_in.trans hkL) hP_a
      have hcl := listAppend' hbn h2lits
      have hnilC : ComputableInPolyTime
          (fun _ : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool => ([] : CNF ℕ))
          encTAVP (encCNFOver encUnary) := const []
      have hsingCl : ComputableInPolyTime
          (fun s : (((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × Bool =>
            [bitsNe (baseFn s.1.1.1) (amBitsL s.1.1.1.1.1.2.2) s.1.1.2 ++
              [(varD s.1.1.1.1.1.2.1 s.1.1.1.1.1.1.length s.1.1.1.1.1.2.2
                  (childBlock (amWidthL s.1.1.1.1.1.2.2) s.1.1.1.1.2 s.1.1.2) s.1.2 s.2, false),
               (varD s.1.1.1.1.1.2.1 s.1.1.1.1.1.1.length s.1.1.1.1.1.2.2
                  s.1.1.1.2 s.1.2 s.2, true)]])
          encTAVP (encCNFOver encUnary) :=
        (hcl.prod hnilC).trans (cons (encClause encUnary))
      have hbody := ite_decide hcond' hnilC hsingCl
      have hpols : ComputableInPolyTime
          (fun _ : ((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => ([false, true] : List Bool))
          encTAV (encList encBool) := const [false, true]
      have hpol_loop := flatMapWithInput
        (f := fun (s : ((((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) (pol : Bool) =>
          if s.2 = s.1.1.1.2 ∧ pol = forbPol then []
          else [bitsNe (baseFn s.1.1) (amBitsL s.1.1.1.1.2.2) s.1.2 ++
            [(varD s.1.1.1.1.2.1 s.1.1.1.1.1.length s.1.1.1.1.2.2
                (childBlock (amWidthL s.1.1.1.1.2.2) s.1.1.1.2 s.1.2) s.2 pol, false),
             (varD s.1.1.1.1.2.1 s.1.1.1.1.1.length s.1.1.1.1.2.2 s.1.1.2 s.2 pol, true)]])
        hpols hbody
      have hv_loop := flatMapWithInput
        (f := fun (s : (((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) (v : ℕ) =>
          [false, true].flatMap fun pol =>
            if v = s.1.1.2 ∧ pol = forbPol then []
            else [bitsNe (baseFn s.1) (amBitsL s.1.1.1.2.2) s.2 ++
              [(varD s.1.1.1.2.1 s.1.1.1.1.length s.1.1.1.2.2
                  (childBlock (amWidthL s.1.1.1.2.2) s.1.1.2 s.2) v pol, false),
               (varD s.1.1.1.2.1 s.1.1.1.1.length s.1.1.1.2.2 s.1.2 v pol, true)]])
        (unary_range' ((fst encT encUnary).trans (hT_in.trans hn))) hpol_loop
      exact flatMapWithInput
        (f := fun (q : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ) (a : ℕ) =>
          (List.range q.1.1.2.1).flatMap fun v =>
            [false, true].flatMap fun pol =>
              if v = q.1.2 ∧ pol = forbPol then []
              else [bitsNe (baseFn q) (amBitsL q.1.1.2.2) a ++
                [(varD q.1.1.2.1 q.1.1.1.length q.1.1.2.2
                    (childBlock (amWidthL q.1.1.2.2) q.1.2 a) v pol, false),
                 (varD q.1.1.2.1 q.1.1.1.length q.1.1.2.2 q.2 v pol, true)]])
        (unary_range' (hT_in.trans hL)) hv_loop
    have hstep1 := mkStep _ true hbase1
    have hstep2 := mkStep _ false hbase2
    have hper_t := listAppend' (listAppend' (listAppend' hoob1 hoob2) hstep1) hstep2
    have hper_d := flatMapWithInput
      (f := fun (q : (CNF ℕ × (ℕ × ℕ)) × ℕ) (t : ℕ) =>
        let base1 := varP1 q.1.2.1 q.1.1.length q.1.2.2 t 0
        let base2 := varP2 q.1.2.1 q.1.1.length q.1.2.2 t 0
        (((List.range (2 ^ amBitsL q.1.2.2)).filter fun a => decide (amWidthL q.1.2.2 ≤ a)).map
            fun a => bitsNe base1 (amBitsL q.1.2.2) a) ++
        (((List.range (2 ^ amBitsL q.1.2.2)).filter fun a => decide (amWidthL q.1.2.2 ≤ a)).map
            fun a => bitsNe base2 (amBitsL q.1.2.2) a) ++
        ((List.range (amWidthL q.1.2.2)).flatMap fun a =>
          (List.range q.1.2.1).flatMap fun v =>
            [false, true].flatMap fun pol =>
              if v = q.2 ∧ pol = true then []
              else [bitsNe base1 (amBitsL q.1.2.2) a ++
                [(varD q.1.2.1 q.1.1.length q.1.2.2
                    (childBlock (amWidthL q.1.2.2) q.2 a) v pol, false),
                 (varD q.1.2.1 q.1.1.length q.1.2.2 t v pol, true)]]) ++
        ((List.range (amWidthL q.1.2.2)).flatMap fun a =>
          (List.range q.1.2.1).flatMap fun v =>
            [false, true].flatMap fun pol =>
              if v = q.2 ∧ pol = false then []
              else [bitsNe base2 (amBitsL q.1.2.2) a ++
                [(varD q.1.2.1 q.1.1.length q.1.2.2
                    (childBlock (amWidthL q.1.2.2) q.2 a) v pol, false),
                 (varD q.1.2.1 q.1.1.length q.1.2.2 t v pol, true)]]))
      hlb hper_t
    exact flatMapWithInput
      (f := fun (p : CNF ℕ × (ℕ × ℕ)) (d : ℕ) =>
        (levelBlocks (amWidthL p.2.2) d).flatMap fun t =>
          let base1 := varP1 p.2.1 p.1.length p.2.2 t 0
          let base2 := varP2 p.2.1 p.1.length p.2.2 t 0
          (((List.range (2 ^ amBitsL p.2.2)).filter fun a => decide (amWidthL p.2.2 ≤ a)).map
              fun a => bitsNe base1 (amBitsL p.2.2) a) ++
          (((List.range (2 ^ amBitsL p.2.2)).filter fun a => decide (amWidthL p.2.2 ≤ a)).map
              fun a => bitsNe base2 (amBitsL p.2.2) a) ++
          ((List.range (amWidthL p.2.2)).flatMap fun a =>
            (List.range p.2.1).flatMap fun v =>
              [false, true].flatMap fun pol =>
                if v = d ∧ pol = true then []
                else [bitsNe base1 (amBitsL p.2.2) a ++
                  [(varD p.2.1 p.1.length p.2.2
                      (childBlock (amWidthL p.2.2) d a) v pol, false),
                   (varD p.2.1 p.1.length p.2.2 t v pol, true)]]) ++
          ((List.range (amWidthL p.2.2)).flatMap fun a =>
            (List.range p.2.1).flatMap fun v =>
              [false, true].flatMap fun pol =>
                if v = d ∧ pol = false then []
                else [bitsNe base2 (amBitsL p.2.2) a ++
                  [(varD p.2.1 p.1.length p.2.2
                      (childBlock (amWidthL p.2.2) d a) v pol, false),
                   (varD p.2.1 p.1.length p.2.2 t v pol, true)]]))
      (unary_range' hn) hper_d
  exact listAppend' (listAppend' hroot hleaf) hint

private theorem computableInPolyTime_liftClause2 :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ =>
        liftClause2 p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encClause encUnary))
      (encCNFOver encUnary) := by
  let encP := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  let encIn := encPair encP (encClause encUnary)
  have hpowD : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ => p.1.2.2)
      encIn encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ => p.2)
      encIn (encClause encUnary) := by fun_prop
  have hbs_elem : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ => q.2.1 / q.1.1.1.2)
      (encPair encIn (encPair encUnary encBool)) encUnary :=
    unary_div' (by fun_prop) (by fun_prop)
  have hbs : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ => (p.2.map fun l => l.1 / p.1.1.2).dedup)
      encIn (encList encUnary) :=
    computableInPolyTime_dedup_unary (mapWithInput hc hbs_elem)
  have hbs_len := hbs.trans (length_list encUnary)
  have hi0 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ =>
        ((p.2.map fun l => l.1 / p.1.1.2).dedup).getD 0 0) encIn encUnary :=
    (hbs.prod (const 0)).trans (listGetD (encA := encUnary) (encL := encList encUnary) 0)
  have hi1 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ =>
        ((p.2.map fun l => l.1 / p.1.1.2).dedup).getD 1 0) encIn encUnary :=
    (hbs.prod (const 1)).trans (listGetD (encA := encUnary) (encL := encList encUnary) 0)
  -- Case 0
  have hcase0_elem : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ =>
        (q.1.1.1.1 * q.1.1.2.1 + (q.2.1 % q.1.1.1.2) * (q.1.1.1.1 * q.1.1.2.2) +
          (q.2.1 / q.1.1.1.2) * q.1.1.2.2, q.2.2))
      (encPair encIn (encPair encUnary encBool)) (encPair encUnary encBool) := by
    have hv : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ =>
          q.1.1.1.1 * q.1.1.2.1 + (q.2.1 % q.1.1.1.2) * (q.1.1.1.1 * q.1.1.2.2) +
            (q.2.1 / q.1.1.1.2) * q.1.1.2.2)
        (encPair encIn (encPair encUnary encBool)) encUnary :=
      unary_add'
        (unary_add' (unary_mul' (by fun_prop) (by fun_prop))
          (unary_mul' (unary_mod' (by fun_prop) (by fun_prop))
            (unary_mul' (by fun_prop) (by fun_prop))))
        (unary_mul' (unary_div' (by fun_prop) (by fun_prop)) (by fun_prop))
    exact hv.prod (by fun_prop)
  have hcase0_cl := mapWithInput
    (f := fun (p : ((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) (l : Literal ℕ) =>
      (p.1.1.1 * p.1.2.1 + (l.1 % p.1.1.2) * (p.1.1.1 * p.1.2.2) +
        (l.1 / p.1.1.2) * p.1.2.2, l.2)) hc hcase0_elem
  have hnilC : ComputableInPolyTime
      (fun _ : ((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ => ([] : CNF ℕ)) encIn (encCNFOver encUnary) :=
    const []
  have hcase0 := (hcase0_cl.prod hnilC).trans (cons (encClause encUnary))
  -- Case 1
  have hcase1 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ =>
        let i0 := ((p.2.map fun l => l.1 / p.1.1.2).dedup).getD 0 0
        (List.range p.1.2.2).map fun v0 =>
          bitsNe (i0 * p.1.2.1) p.1.2.1 v0 ++
            p.2.map fun l =>
              let blk := l.1 / p.1.1.2
              let val := if blk = i0 then v0 else 0
              (p.1.1.1 * p.1.2.1 + (l.1 % p.1.1.2) * (p.1.1.1 * p.1.2.2) +
                blk * p.1.2.2 + val, l.2))
      encIn (encCNFOver encUnary) := by
    let encV0 := encPair encIn encUnary
    have hV0_d : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ => q.1.1.2.1) encV0 encUnary := by fun_prop
    have hbn0 := computableInPolyTime_bitsNe'
      (unary_mul' ((fst encIn encUnary).trans hi0) hV0_d) hV0_d (snd encIn encUnary)
    have hV0_c : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ => q.1.2) encV0 (encClause encUnary) := by
      fun_prop
    have hmap0_elem : ComputableInPolyTime
        (fun s : ((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × Literal ℕ =>
          let blk := s.2.1 / s.1.1.1.1.2
          let val := if blk = ((s.1.1.2.map fun l => l.1 / s.1.1.1.1.2).dedup).getD 0 0
            then s.1.2 else 0
          (s.1.1.1.1.1 * s.1.1.1.2.1 + (s.2.1 % s.1.1.1.1.2) * (s.1.1.1.1.1 * s.1.1.1.2.2) +
            blk * s.1.1.1.2.2 + val, s.2.2))
        (encPair encV0 (encPair encUnary encBool)) (encPair encUnary encBool) := by
      let encL := encPair encV0 (encPair encUnary encBool)
      have hL_in : ComputableInPolyTime
          (fun s : ((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × Literal ℕ => s.1.1) encL encIn := by
        fun_prop
      have hL_v0 : ComputableInPolyTime
          (fun s : ((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × Literal ℕ => s.1.2) encL encUnary := by
        fun_prop
      have hblk : ComputableInPolyTime
          (fun s : ((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × Literal ℕ => s.2.1 / s.1.1.1.1.2)
          encL encUnary := unary_div' (by fun_prop) (by fun_prop)
      have hval := ite_decide (unary_eq' hblk (hL_in.trans hi0)) hL_v0 (const 0)
      have hvar : ComputableInPolyTime
          (fun s : ((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × Literal ℕ =>
            s.1.1.1.1.1 * s.1.1.1.2.1 + (s.2.1 % s.1.1.1.1.2) * (s.1.1.1.1.1 * s.1.1.1.2.2) +
              (s.2.1 / s.1.1.1.1.2) * s.1.1.1.2.2 +
              if s.2.1 / s.1.1.1.1.2 = ((s.1.1.2.map fun l => l.1 / s.1.1.1.1.2).dedup).getD 0 0
              then s.1.2 else 0) encL encUnary :=
        unary_add'
          (unary_add'
            (unary_add' (unary_mul' (by fun_prop) (by fun_prop))
              (unary_mul' (unary_mod' (by fun_prop) (by fun_prop))
                (unary_mul' (by fun_prop) (by fun_prop))))
            (unary_mul' hblk (by fun_prop))) hval
      exact hvar.prod (by fun_prop)
    exact mapWithInput (unary_range' hpowD) (listAppend' hbn0 (mapWithInput hV0_c hmap0_elem))
  -- Case 2
  have hcase2 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ =>
        let i0 := ((p.2.map fun l => l.1 / p.1.1.2).dedup).getD 0 0
        let i1 := ((p.2.map fun l => l.1 / p.1.1.2).dedup).getD 1 0
        (List.range p.1.2.2).flatMap fun v0 =>
          (List.range p.1.2.2).map fun v1 =>
            bitsNe (i0 * p.1.2.1) p.1.2.1 v0 ++
              (bitsNe (i1 * p.1.2.1) p.1.2.1 v1 ++
                p.2.map fun l =>
                  let blk := l.1 / p.1.1.2
                  let val := if blk = i1 then v1 else if blk = i0 then v0 else 0
                  (p.1.1.1 * p.1.2.1 + (l.1 % p.1.1.2) * (p.1.1.1 * p.1.2.2) +
                    blk * p.1.2.2 + val, l.2)))
      encIn (encCNFOver encUnary) := by
    let encV0 := encPair encIn encUnary
    let encV1 := encPair encV0 encUnary
    have hV1_in : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ => q.1.1) encV1 encIn := by fun_prop
    have hV1_d : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ => q.1.1.1.2.1) encV1 encUnary := by
      fun_prop
    have hV1_v0 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ => q.1.2) encV1 encUnary := by fun_prop
    have hV1_c : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ => q.1.1.2) encV1
        (encClause encUnary) := by fun_prop
    have hbn0 := computableInPolyTime_bitsNe'
      (unary_mul' (hV1_in.trans hi0) hV1_d) hV1_d hV1_v0
    have hbn1 := computableInPolyTime_bitsNe'
      (unary_mul' (hV1_in.trans hi1) hV1_d) hV1_d (snd encV0 encUnary)
    have hmap1_elem : ComputableInPolyTime
        (fun s : (((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ =>
          let blk := s.2.1 / s.1.1.1.1.1.2
          let i0 := ((s.1.1.1.2.map fun l => l.1 / s.1.1.1.1.1.2).dedup).getD 0 0
          let i1 := ((s.1.1.1.2.map fun l => l.1 / s.1.1.1.1.1.2).dedup).getD 1 0
          let val := if blk = i1 then s.1.2 else if blk = i0 then s.1.1.2 else 0
          (s.1.1.1.1.1.1 * s.1.1.1.1.2.1 +
            (s.2.1 % s.1.1.1.1.1.2) * (s.1.1.1.1.1.1 * s.1.1.1.1.2.2) +
            blk * s.1.1.1.1.2.2 + val, s.2.2))
        (encPair encV1 (encPair encUnary encBool)) (encPair encUnary encBool) := by
      let encL := encPair encV1 (encPair encUnary encBool)
      have hL_in : ComputableInPolyTime
          (fun s : (((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ => s.1.1.1)
          encL encIn := by fun_prop
      have hL_v0 : ComputableInPolyTime
          (fun s : (((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ => s.1.1.2)
          encL encUnary := by fun_prop
      have hL_v1 : ComputableInPolyTime
          (fun s : (((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ => s.1.2)
          encL encUnary := by fun_prop
      have hblk : ComputableInPolyTime
          (fun s : (((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ =>
            s.2.1 / s.1.1.1.1.1.2) encL encUnary := unary_div' (by fun_prop) (by fun_prop)
      have hval := ite_decide (unary_eq' hblk (hL_in.trans hi1)) hL_v1
        (ite_decide (unary_eq' hblk (hL_in.trans hi0)) hL_v0 (const 0))
      have hvar : ComputableInPolyTime
          (fun s : (((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ =>
            s.1.1.1.1.1.1 * s.1.1.1.1.2.1 +
              (s.2.1 % s.1.1.1.1.1.2) * (s.1.1.1.1.1.1 * s.1.1.1.1.2.2) +
              (s.2.1 / s.1.1.1.1.1.2) * s.1.1.1.1.2.2 +
              if s.2.1 / s.1.1.1.1.1.2 =
                ((s.1.1.1.2.map fun l => l.1 / s.1.1.1.1.1.2).dedup).getD 1 0 then s.1.2
              else if s.2.1 / s.1.1.1.1.1.2 =
                ((s.1.1.1.2.map fun l => l.1 / s.1.1.1.1.1.2).dedup).getD 0 0 then s.1.1.2
              else 0) encL encUnary :=
        unary_add'
          (unary_add'
            (unary_add' (unary_mul' (by fun_prop) (by fun_prop))
              (unary_mul' (unary_mod' (by fun_prop) (by fun_prop))
                (unary_mul' (by fun_prop) (by fun_prop))))
            (unary_mul' hblk (by fun_prop))) hval
      exact hvar.prod (by fun_prop)
    have hmap1' := mapWithInput
      (f := fun (q : ((((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) (l : Literal ℕ) =>
        let blk := l.1 / q.1.1.1.1.2
        let i0 := ((q.1.1.2.map fun l => l.1 / q.1.1.1.1.2).dedup).getD 0 0
        let i1 := ((q.1.1.2.map fun l => l.1 / q.1.1.1.1.2).dedup).getD 1 0
        let val := if blk = i1 then q.2 else if blk = i0 then q.1.2 else 0
        (q.1.1.1.1.1 * q.1.1.1.2.1 + (l.1 % q.1.1.1.1.2) * (q.1.1.1.1.1 * q.1.1.1.2.2) +
          blk * q.1.1.1.2.2 + val, l.2)) hV1_c hmap1_elem
    have hinner := mapWithInput
      (f := fun (q : (((ℕ × ℕ) × (ℕ × ℕ)) × Clause ℕ) × ℕ) (v1 : ℕ) =>
        let i0 := ((q.1.2.map fun l => l.1 / q.1.1.1.2).dedup).getD 0 0
        let i1 := ((q.1.2.map fun l => l.1 / q.1.1.1.2).dedup).getD 1 0
        bitsNe (i0 * q.1.1.2.1) q.1.1.2.1 q.2 ++
          (bitsNe (i1 * q.1.1.2.1) q.1.1.2.1 v1 ++
            q.1.2.map fun l =>
              let blk := l.1 / q.1.1.1.2
              let val := if blk = i1 then v1 else if blk = i0 then q.2 else 0
              (q.1.1.1.1 * q.1.1.2.1 + (l.1 % q.1.1.1.2) * (q.1.1.1.1 * q.1.1.2.2) +
                blk * q.1.1.2.2 + val, l.2)))
      (unary_range' ((fst encIn encUnary).trans hpowD))
      (listAppend' hbn0 (listAppend' hbn1 hmap1'))
    exact flatMapWithInput (unary_range' hpowD) hinner
  exact ite_decide (unary_eq' hbs_len (const 0)) hcase0
    (ite_decide (unary_eq' hbs_len (const 1)) hcase1
      (ite_decide (unary_eq' hbs_len (const 2)) hcase2 hnilC))

private theorem computableInPolyTime_dualRail :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => dualRail p.1 p.2)
      (encPair encUnary (encCNFOver encUnary)) (encCNFOver encUnary) := by
  let encIn := encPair encUnary (encCNFOver encUnary)
  have hdl : ComputableInPolyTime dualLit (encPair encUnary encBool) (encPair encUnary encBool) :=
    (ite_decide (snd encUnary encBool) (unary_mul' (const 2) (fst encUnary encBool))
      (unary_add' (unary_mul' (const 2) (fst encUnary encBool)) (const 1))).prod (const true)
  have hdc : ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × Clause ℕ => dualClause p.2)
      (encPair encIn (encClause encUnary)) (encClause encUnary) :=
    mapWithInput (snd encIn (encClause encUnary))
      ((snd (encPair encIn (encClause encUnary)) (encPair encUnary encBool)).trans hdl)
  have hmap := mapWithInput (f := fun (_ : ℕ × CNF ℕ) (c : Clause ℕ) => dualClause c)
    (snd encUnary (encCNFOver encUnary)) hdc
  have hax : ComputableInPolyTime (fun p : ℕ × CNF ℕ => dualAxioms p.1)
      encIn (encCNFOver encUnary) := by
    have hnilL : ComputableInPolyTime (fun _ : (ℕ × CNF ℕ) × ℕ => ([] : Clause ℕ))
        (encPair encIn encUnary) (encClause encUnary) := const []
    have hnilC : ComputableInPolyTime (fun _ : (ℕ × CNF ℕ) × ℕ => ([] : CNF ℕ))
        (encPair encIn encUnary) (encCNFOver encUnary) := const []
    have hmk : ∀ b : Bool,
        ComputableInPolyTime
          (fun q : (ℕ × CNF ℕ) × ℕ => ([(2 * q.2, b), (2 * q.2 + 1, b)] : Clause ℕ))
          (encPair encIn encUnary) (encClause encUnary) := fun b =>
      let hl1 : ComputableInPolyTime
          (fun q : (ℕ × CNF ℕ) × ℕ => (2 * q.2, b))
          (encPair encIn encUnary) (encPair encUnary encBool) :=
        (unary_mul' (const 2) (snd encIn encUnary)).prod (const b)
      let hl2 : ComputableInPolyTime
          (fun q : (ℕ × CNF ℕ) × ℕ => (2 * q.2 + 1, b))
          (encPair encIn encUnary) (encPair encUnary encBool) :=
        (unary_add' (unary_mul' (const 2) (snd encIn encUnary)) (const 1)).prod (const b)
      (hl1.prod ((hl2.prod hnilL).trans (cons (encPair encUnary encBool)))).trans
        (cons (encPair encUnary encBool))
    have hpair := ((hmk true).prod (((hmk false).prod hnilC).trans
      (cons (encClause encUnary)))).trans (cons (encClause encUnary))
    exact flatMapWithInput (unary_range' (fst encUnary (encCNFOver encUnary))) hpair
  exact listAppend' hmap hax

private theorem computableInPolyTime_segerlindLiftClause2 :
    ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ => segerlindLiftClause2 p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) (encClause encUnary))
      (encCNFOver encUnary) := by
  let encP := encPair encUnary (encPair encUnary encUnary)
  let encIn := encPair encP (encClause encUnary)
  have hn : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ => p.1.1) encIn encUnary := by
    fun_prop
  have hp : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ => p.1.2.1) encIn encUnary := by
    fun_prop
  have ht : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ => p.1.2.2) encIn encUnary := by
    fun_prop
  have hc : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ => p.2)
      encIn (encClause encUnary) := by fun_prop
  have hB : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ => segerlindBlock p.1.1 p.1.2.1) encIn encUnary :=
    unary_div' hp (computableInPolyTime_unary_max' hn (const 1))
  have hposF : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ => p.2.filter fun l => l.2)
      encIn (encClause encUnary) :=
    filterWithInput hc (by fun_prop : ComputableInPolyTime
      (fun q : ((ℕ × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ => q.2.2)
      (encPair encIn (encPair encUnary encBool)) encBool)
  have hnegF : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ => p.2.filter fun l => !l.2)
      encIn (encClause encUnary) :=
    filterWithInput hc
      ((by fun_prop : ComputableInPolyTime
        (fun q : ((ℕ × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ => q.2.2)
        (encPair encIn (encPair encUnary encBool)) encBool).trans bool_not)
  have hnv : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ => ((p.2.filter fun l => !l.2).map Prod.fst).dedup)
      encIn (encList encUnary) :=
    computableInPolyTime_dedup_unary
      (mapWithInput hnegF (by fun_prop : ComputableInPolyTime
        (fun q : ((ℕ × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ => q.2.1)
        (encPair encIn (encPair encUnary encBool)) encUnary))
  have hnv_len := hnv.trans (length_list encUnary)
  have hu0 : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ =>
        (((p.2.filter fun l => !l.2).map Prod.fst).dedup).getD 0 0) encIn encUnary :=
    (hnv.prod (const 0)).trans (listGetD (encA := encUnary) (encL := encList encUnary) 0)
  have hu1 : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ =>
        (((p.2.filter fun l => !l.2).map Prod.fst).dedup).getD 1 0) encIn encUnary :=
    (hnv.prod (const 1)).trans (listGetD (encA := encUnary) (encL := encList encUnary) 0)
  have haff : ∀ {γ : Type} {e : γ ↪ List Bool} {pf tf uf : γ → ℕ},
      ComputableInPolyTime pf e encUnary → ComputableInPolyTime tf e encUnary →
      ComputableInPolyTime uf e encUnary →
      ComputableInPolyTime (fun x => affinePerm (pf x) (tf x) (uf x)) e encUnary :=
    fun hpf htf huf =>
      unary_mod' (unary_add' (unary_mul' (unary_add' (unary_div' htf hpf) (const 1)) huf)
        (unary_mod' htf hpf)) hpf
  have hposPart : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ =>
        (p.2.filter fun l => l.2).flatMap fun l =>
          (List.range (segerlindBlock p.1.1 p.1.2.1)).map fun r =>
            (affinePerm p.1.2.1 p.1.2.2 (l.1 * segerlindBlock p.1.1 p.1.2.1 + r), true))
      encIn (encClause encUnary) := by
    let encL := encPair encIn (encPair encUnary encBool)
    let encLR := encPair encL encUnary
    have hLR_in : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ) × ℕ => q.1.1) encLR encIn := by fun_prop
    have hLR_p : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ) × ℕ => q.1.1.1.2.1) encLR encUnary := by
      fun_prop
    have hLR_t : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ) × ℕ => q.1.1.1.2.2) encLR encUnary := by
      fun_prop
    have hLR_v : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ) × ℕ => q.1.2.1) encLR encUnary := by
      fun_prop
    have hLR_r : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ) × ℕ => q.2) encLR encUnary := by fun_prop
    have hlit : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ) × ℕ =>
          (affinePerm q.1.1.1.2.1 q.1.1.1.2.2
            (q.1.2.1 * segerlindBlock q.1.1.1.1 q.1.1.1.2.1 + q.2), true))
        encLR (encPair encUnary encBool) :=
      (haff hLR_p hLR_t (unary_add' (unary_mul' hLR_v (hLR_in.trans hB)) hLR_r)).prod (const true)
    exact flatMapWithInput hposF
      (mapWithInput (unary_range' ((fst encIn (encPair encUnary encBool)).trans hB)) hlit)
  have hsel : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ => (p.1.2.1 + p.1.2.2, false))
      encIn (encPair encUnary encBool) := (unary_add' hp ht).prod (const false)
  have hnilC : ComputableInPolyTime
      (fun _ : (ℕ × (ℕ × ℕ)) × Clause ℕ => ([] : CNF ℕ)) encIn (encCNFOver encUnary) := const []
  -- Case 0
  have hneg0_elem : ComputableInPolyTime
      (fun q : ((ℕ × (ℕ × ℕ)) × Clause ℕ) × Literal ℕ =>
        (affinePerm q.1.1.2.1 q.1.1.2.2 (q.2.1 * segerlindBlock q.1.1.1 q.1.1.2.1), false))
      (encPair encIn (encPair encUnary encBool)) (encPair encUnary encBool) :=
    (haff (by fun_prop) (by fun_prop)
      (unary_mul' (by fun_prop) ((fst encIn (encPair encUnary encBool)).trans hB))).prod
      (const false)
  have hneg0 := mapWithInput
    (f := fun (p : (ℕ × (ℕ × ℕ)) × Clause ℕ) (l : Literal ℕ) =>
      (affinePerm p.1.2.1 p.1.2.2 (l.1 * segerlindBlock p.1.1 p.1.2.1), false))
    hnegF hneg0_elem
  have hcase0_cl := (hsel.prod (listAppend' hposPart hneg0)).trans (cons (encPair encUnary encBool))
  have hcase0 := (hcase0_cl.prod hnilC).trans (cons (encClause encUnary))
  -- Case 1
  have hcase1 : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ =>
        let B := segerlindBlock p.1.1 p.1.2.1
        let u0 := (((p.2.filter fun l => !l.2).map Prod.fst).dedup).getD 0 0
        (List.range B).map fun r0 =>
          (p.1.2.1 + p.1.2.2, false) ::
            (((p.2.filter fun l => l.2).flatMap fun l =>
              (List.range B).map fun r => (affinePerm p.1.2.1 p.1.2.2 (l.1 * B + r), true)) ++
             (p.2.filter fun l => !l.2).map fun l =>
              (affinePerm p.1.2.1 p.1.2.2 (l.1 * B + if l.1 = u0 then r0 else 0), false)))
      encIn (encCNFOver encUnary) := by
    let encR0 := encPair encIn encUnary
    have hR0_in : ComputableInPolyTime (fun q : ((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ => q.1)
        encR0 encIn := by fun_prop
    let encL := encPair encR0 (encPair encUnary encBool)
    have hL_in : ComputableInPolyTime
        (fun s : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × Literal ℕ => s.1.1) encL encIn := by fun_prop
    have hL_r0 : ComputableInPolyTime
        (fun s : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × Literal ℕ => s.1.2) encL encUnary := by fun_prop
    have hL_v : ComputableInPolyTime
        (fun s : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × Literal ℕ => s.2.1) encL encUnary := by fun_prop
    have hneg1_elem : ComputableInPolyTime
        (fun s : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × Literal ℕ =>
          (affinePerm s.1.1.1.2.1 s.1.1.1.2.2
            (s.2.1 * segerlindBlock s.1.1.1.1 s.1.1.1.2.1 +
              if s.2.1 = (((s.1.1.2.filter fun l => !l.2).map Prod.fst).dedup).getD 0 0
              then s.1.2 else 0), false)) encL (encPair encUnary encBool) :=
      (haff (by fun_prop) (by fun_prop)
        (unary_add' (unary_mul' hL_v (hL_in.trans hB))
          (ite_decide (unary_eq' hL_v (hL_in.trans hu0)) hL_r0 (const 0)))).prod (const false)
    have hneg1 := mapWithInput
      (f := fun (q : ((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) (l : Literal ℕ) =>
        (affinePerm q.1.1.2.1 q.1.1.2.2
          (l.1 * segerlindBlock q.1.1.1 q.1.1.2.1 +
            if l.1 = (((q.1.2.filter fun l => !l.2).map Prod.fst).dedup).getD 0 0
            then q.2 else 0), false))
      (hR0_in.trans hnegF) hneg1_elem
    exact mapWithInput (unary_range' hB)
      (((hR0_in.trans hsel).prod (listAppend' (hR0_in.trans hposPart) hneg1)).trans
        (cons (encPair encUnary encBool)))
  -- Case 2
  have hcase2 : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × Clause ℕ =>
        let B := segerlindBlock p.1.1 p.1.2.1
        let u0 := (((p.2.filter fun l => !l.2).map Prod.fst).dedup).getD 0 0
        let u1 := (((p.2.filter fun l => !l.2).map Prod.fst).dedup).getD 1 0
        (List.range B).flatMap fun r0 =>
          (List.range B).map fun r1 =>
            (p.1.2.1 + p.1.2.2, false) ::
              (((p.2.filter fun l => l.2).flatMap fun l =>
                (List.range B).map fun r => (affinePerm p.1.2.1 p.1.2.2 (l.1 * B + r), true)) ++
               (p.2.filter fun l => !l.2).map fun l =>
                (affinePerm p.1.2.1 p.1.2.2
                  (l.1 * B + if l.1 = u0 then r0 else if l.1 = u1 then r1 else 0), false)))
      encIn (encCNFOver encUnary) := by
    let encR0 := encPair encIn encUnary
    let encR1 := encPair encR0 encUnary
    have hR1_in : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ => q.1.1) encR1 encIn := by fun_prop
    let encL := encPair encR1 (encPair encUnary encBool)
    have hL_in : ComputableInPolyTime
        (fun s : ((((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ => s.1.1.1) encL encIn := by
      fun_prop
    have hL_r0 : ComputableInPolyTime
        (fun s : ((((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ => s.1.1.2) encL encUnary := by
      fun_prop
    have hL_r1 : ComputableInPolyTime
        (fun s : ((((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ => s.1.2) encL encUnary := by
      fun_prop
    have hL_v : ComputableInPolyTime
        (fun s : ((((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ => s.2.1) encL encUnary := by
      fun_prop
    have hneg2_elem : ComputableInPolyTime
        (fun s : ((((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) × Literal ℕ =>
          (affinePerm s.1.1.1.1.2.1 s.1.1.1.1.2.2
            (s.2.1 * segerlindBlock s.1.1.1.1.1 s.1.1.1.1.2.1 +
              if s.2.1 = (((s.1.1.1.2.filter fun l => !l.2).map Prod.fst).dedup).getD 0 0
              then s.1.1.2
              else if s.2.1 = (((s.1.1.1.2.filter fun l => !l.2).map Prod.fst).dedup).getD 1 0
              then s.1.2 else 0), false)) encL (encPair encUnary encBool) :=
      (haff (by fun_prop) (by fun_prop)
        (unary_add' (unary_mul' hL_v (hL_in.trans hB))
          (ite_decide (unary_eq' hL_v (hL_in.trans hu0)) hL_r0
            (ite_decide (unary_eq' hL_v (hL_in.trans hu1)) hL_r1 (const 0))))).prod (const false)
    have hneg2 := mapWithInput
      (f := fun (q : (((ℕ × (ℕ × ℕ)) × Clause ℕ) × ℕ) × ℕ) (l : Literal ℕ) =>
        (affinePerm q.1.1.1.2.1 q.1.1.1.2.2
          (l.1 * segerlindBlock q.1.1.1.1 q.1.1.1.2.1 +
            if l.1 = (((q.1.1.2.filter fun l => !l.2).map Prod.fst).dedup).getD 0 0
            then q.1.2
            else if l.1 = (((q.1.1.2.filter fun l => !l.2).map Prod.fst).dedup).getD 1 0
            then q.2 else 0), false))
      (hR1_in.trans hnegF) hneg2_elem
    exact flatMapWithInput (unary_range' hB)
      (mapWithInput (unary_range' ((fst encIn encUnary).trans hB))
        (((hR1_in.trans hsel).prod (listAppend' (hR1_in.trans hposPart) hneg2)).trans
          (cons (encPair encUnary encBool))))
  exact ite_decide (unary_eq' hnv_len (const 0)) hcase0
    (ite_decide (unary_eq' hnv_len (const 1)) hcase1
      (ite_decide (unary_eq' hnv_len (const 2)) hcase2 hnilC))

private def redK (φ : CNF ℕ) : ℕ :=
  amNumBlocks (amN (cleanCNF φ)) (amB 3 (cleanCNF φ))

private def redEll (φ : CNF ℕ) : ℕ :=
  amBlockSize (amN (cleanCNF φ)) (normalizeCNF (cleanCNF φ)).length (amB 3 (cleanCNF φ))

private def redQ (φ : CNF ℕ) : ℕ :=
  obddLiftQ (redK φ) (redEll φ)

private def redIndN (φ : CNF ℕ) : ℕ :=
  indNumVars (redK φ) (redEll φ) (4 * redQ φ)

private def redΦ2 (φ : CNF ℕ) : CNF ℕ :=
  cnfComposeInd (redK φ) (redEll φ) (4 * redQ φ) (encodeAM 3 (cleanCNF φ))

private def redΦ3 (φ : CNF ℕ) : CNF ℕ :=
  dualRail (redIndN φ) (redΦ2 φ)

private theorem computableInPolyTime_redBase :
    ComputableInPolyTime (fun φ : CNF ℕ => normalizeCNF (cleanCNF φ)) encCNF (encCNFOver encUnary) ∧
    ComputableInPolyTime (fun φ : CNF ℕ => amN (cleanCNF φ)) encCNF encUnary ∧
    ComputableInPolyTime (fun φ : CNF ℕ => amB 3 (cleanCNF φ)) encCNF encUnary ∧
    ComputableInPolyTime redK encCNF encUnary ∧
    ComputableInPolyTime redEll encCNF encUnary ∧
    ComputableInPolyTime redQ encCNF encUnary ∧
    ComputableInPolyTime (fun φ : CNF ℕ => 2 ^ (4 * redQ φ)) encCNF encUnary ∧
    ComputableInPolyTime redIndN encCNF encUnary := by
  have hclean : ComputableInPolyTime cleanCNF encCNF encCNF := computableInPolyTime_padCNF 0
  have hcomp : ComputableInPolyTime (fun φ : CNF ℕ => (cleanCNF φ).compact)
      encCNF (encCNFOver encUnary) :=
    hclean.trans (CNF.isPolyTime_compact encNat)
  have hnorm : ComputableInPolyTime (fun φ : CNF ℕ => normalizeCNF (cleanCNF φ))
      encCNF (encCNFOver encUnary) := by
    have hempty : ComputableInPolyTime (fun φ : CNF ℕ => decide ((cleanCNF φ).compact = []))
        encCNF encBool :=
      computableInPolyTime_congr
        (hcomp.trans (listIsEmpty (encA := encClause encUnary))) fun φ => by
        cases (cleanCNF φ).compact <;> rfl
    exact ite_decide hempty (const [[(0, true), (0, false)]]) hcomp
  have hn : ComputableInPolyTime (fun φ : CNF ℕ => amN (cleanCNF φ)) encCNF encUnary :=
    computableInPolyTime_unary_max' (CNF.computableInPolyTime_vars_length hclean) (const 2)
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => (normalizeCNF (cleanCNF φ)).length)
      encCNF encUnary := hnorm.trans (length_list (encClause encUnary))
  have hb : ComputableInPolyTime (fun φ : CNF ℕ => amB 3 (cleanCNF φ)) encCNF encUnary :=
    computableInPolyTime_unary_pow_const hn 2
  have hL : ComputableInPolyTime (fun φ : CNF ℕ => amWidthL (amB 3 (cleanCNF φ)))
      encCNF encUnary := unary_add' (unary_mul' (const 3) hb) (const 2)
  have hK : ComputableInPolyTime redK encCNF encUnary :=
    unary_add' (unary_mul' hn hL) (const 1)
  have hℓ : ComputableInPolyTime redEll encCNF encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) hn)
      (unary_mul' (const 2) (hL.trans (unary_clog_const 2))))
      (computableInPolyTime_unary_max' (hm.trans (unary_clog_const 2)) (const 1))
  have hqArg : ComputableInPolyTime
      (fun φ : CNF ℕ => 64 * (2 * max (redK φ) (redEll φ)) * (redK φ) ^ 2) encCNF encUnary :=
    unary_mul' (unary_mul' (const 64)
      (unary_mul' (const 2) (computableInPolyTime_unary_max' hK hℓ)))
      (computableInPolyTime_unary_pow_const hK 2)
  have hq : ComputableInPolyTime redQ encCNF encUnary :=
    computableInPolyTime_unary_max' (hqArg.trans (unary_clog_const 2)) (const 4)
  have h2q : ComputableInPolyTime (fun φ : CNF ℕ => 2 ^ redQ φ) encCNF encUnary :=
    computableInPolyTime_congr
      (ite_decide (unary_le' (hqArg.trans (unary_clog_const 2)) (const 4))
        (const 16) (unary_pow_clog_const hqArg 2 2))
      fun φ => by
        unfold redQ; rw [obddLiftQ_eq]
        by_cases h : Nat.clog 2 (64 * (2 * max (redK φ) (redEll φ)) * (redK φ) ^ 2) ≤ 4
        · simp [h]
        · simp [max_eq_left
            (by omega : 4 ≤ Nat.clog 2 (64 * (2 * max (redK φ) (redEll φ)) * (redK φ) ^ 2)), h]
  have h24q : ComputableInPolyTime (fun φ : CNF ℕ => 2 ^ (4 * redQ φ)) encCNF encUnary :=
    computableInPolyTime_congr (computableInPolyTime_unary_pow_const h2q 4) fun φ => by
      rw [Nat.mul_comm 4, pow_mul]
  have h4q : ComputableInPolyTime (fun φ : CNF ℕ => 4 * redQ φ) encCNF encUnary :=
    unary_mul' (const 4) hq
  have hN : ComputableInPolyTime redIndN encCNF encUnary :=
    unary_add' (unary_mul' hK h4q) (unary_mul' hℓ (unary_mul' hK h24q))
  exact ⟨hnorm, hn, hb, hK, hℓ, hq, h24q, hN⟩

private theorem computableInPolyTime_redΦ3 :
    ComputableInPolyTime redΦ3 encCNF (encCNFOver encUnary) := by
  obtain ⟨hnorm, hn, hb, hK, hℓ, hq, h24q, hN⟩ := computableInPolyTime_redBase
  have h4q : ComputableInPolyTime (fun φ : CNF ℕ => 4 * redQ φ) encCNF encUnary :=
    unary_mul' (const 4) hq
  have hΦ1 : ComputableInPolyTime (fun φ : CNF ℕ => encodeAM 3 (cleanCNF φ))
      encCNF (encCNFOver encUnary) :=
    computableInPolyTime_congr ((hnorm.prod (hn.prod hb)).trans computableInPolyTime_amFormula)
      fun _ => rfl
  have hΦ2 : ComputableInPolyTime redΦ2 encCNF (encCNFOver encUnary) := by
    have hf1 : ComputableInPolyTime (fun q : CNF ℕ × Clause ℕ => q.1)
        (encPair encCNF (encClause encUnary)) encCNF := fst encCNF (encClause encUnary)
    have hstepRaw :=
      ((((hf1.trans hK).prod (hf1.trans hℓ)).prod
        ((hf1.trans h4q).prod (hf1.trans h24q))).prod (snd encCNF (encClause encUnary))).trans
        computableInPolyTime_liftClause2
    have hstep : ComputableInPolyTime
        (fun q : CNF ℕ × Clause ℕ =>
          liftClause2 (redK q.1) (redEll q.1) (4 * redQ q.1) (2 ^ (4 * redQ q.1)) q.2)
        (encPair encCNF (encClause encUnary)) (encCNFOver encUnary) :=
      computableInPolyTime_congr hstepRaw fun _ => rfl
    have hflat := flatMapWithInput
      (f := fun (φ : CNF ℕ) (c : Clause ℕ) =>
        liftClause2 (redK φ) (redEll φ) (4 * redQ φ) (2 ^ (4 * redQ φ)) c) hΦ1 hstep
    exact computableInPolyTime_congr hflat fun φ => by
      unfold redΦ2; rw [cnfComposeInd_eq]
      refine List.flatMap_congr fun c hc => ?_
      exact (liftClause_eq_liftClause2
        ((theorem6_blockWidth_hardness 3 (cleanCNF φ)).2.1 c hc)).symm
  exact computableInPolyTime_congr ((hN.prod hΦ2).trans computableInPolyTime_dualRail) fun _ => rfl

private def segerlindTransform2 (n p : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  ((List.range (p * (p - 1))).map fun t => (p + t, true)) ::
    (List.range (p * (p - 1))).flatMap fun t =>
      φ.flatMap fun c => segerlindLiftClause2 n p t c

private theorem computableInPolyTime_segerlindTransform2 :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × CNF ℕ => segerlindTransform2 x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) (encCNFOver encUnary)) (encCNFOver encUnary) := by
  let encIn := encPair (encPair encUnary encUnary) (encCNFOver encUnary)
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ) × CNF ℕ => x.1.2) encIn encUnary := by fun_prop
  have hφ : ComputableInPolyTime (fun x : (ℕ × ℕ) × CNF ℕ => x.2) encIn (encCNFOver encUnary) :=
    snd (encPair encUnary encUnary) (encCNFOver encUnary)
  have hKseg : ComputableInPolyTime (fun x : (ℕ × ℕ) × CNF ℕ => x.1.2 * (x.1.2 - 1))
      encIn encUnary := unary_mul' hp (unary_sub' hp (const 1))
  have hselCl : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × CNF ℕ => (List.range (x.1.2 * (x.1.2 - 1))).map fun t => (x.1.2 + t, true))
      encIn (encClause encUnary) :=
    mapWithInput (f := fun (x : (ℕ × ℕ) × CNF ℕ) (t : ℕ) => (x.1.2 + t, true))
      (unary_range' hKseg)
      ((unary_add' ((fst encIn encUnary).trans hp) (snd encIn encUnary)).prod (const true))
  let encT := encPair encIn encUnary
  let encTC := encPair encT (encClause encUnary)
  have hTC_n : ComputableInPolyTime (fun s : (((ℕ × ℕ) × CNF ℕ) × ℕ) × Clause ℕ => s.1.1.1.1)
      encTC encUnary := by fun_prop
  have hTC_p : ComputableInPolyTime (fun s : (((ℕ × ℕ) × CNF ℕ) × ℕ) × Clause ℕ => s.1.1.1.2)
      encTC encUnary := by fun_prop
  have hTC_t : ComputableInPolyTime (fun s : (((ℕ × ℕ) × CNF ℕ) × ℕ) × Clause ℕ => s.1.2)
      encTC encUnary := by fun_prop
  have hinnerRaw :=
    ((hTC_n.prod (hTC_p.prod hTC_t)).prod (snd encT (encClause encUnary))).trans
      computableInPolyTime_segerlindLiftClause2
  have hinnerStep : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × CNF ℕ) × ℕ) × Clause ℕ =>
        segerlindLiftClause2 s.1.1.1.1 s.1.1.1.2 s.1.2 s.2)
      encTC (encCNFOver encUnary) :=
    computableInPolyTime_congr hinnerRaw fun _ => rfl
  have hT_φ : ComputableInPolyTime (fun q : ((ℕ × ℕ) × CNF ℕ) × ℕ => q.1.2)
      encT (encCNFOver encUnary) :=
    computableInPolyTime_congr ((fst encIn encUnary).trans hφ) fun _ => rfl
  have hinner := flatMapWithInput
    (f := fun (q : ((ℕ × ℕ) × CNF ℕ) × ℕ) (c : Clause ℕ) =>
      segerlindLiftClause2 q.1.1.1 q.1.1.2 q.2 c) hT_φ hinnerStep
  have hbody := flatMapWithInput
    (f := fun (x : (ℕ × ℕ) × CNF ℕ) (t : ℕ) =>
      x.2.flatMap fun c => segerlindLiftClause2 x.1.1 x.1.2 t c) (unary_range' hKseg) hinner
  exact (hselCl.prod hbody).trans (cons (encClause encUnary))

/-- **Polynomial-time computability of `obddHardReduction`** (`encCNF → encCNF`). -/
theorem computableInPolyTime_obddHardReduction :
    ComputableInPolyTime obddHardReduction encCNF encCNF := by
  have hN : ComputableInPolyTime redIndN encCNF encUnary :=
    computableInPolyTime_redBase.2.2.2.2.2.2.2
  have hΦ3 : ComputableInPolyTime redΦ3 encCNF (encCNFOver encUnary) :=
    computableInPolyTime_redΦ3
  have h2N : ComputableInPolyTime (fun φ : CNF ℕ => 2 * redIndN φ) encCNF encUnary :=
    unary_mul' (const 2) hN
  have hp : ComputableInPolyTime (fun φ : CNF ℕ => segerlindPrime (2 * redIndN φ))
      encCNF encUnary :=
    computableInPolyTime_congr (h2N.trans computableInPolyTime_segerlindPrime) fun _ => rfl
  have hred_eq : ∀ φ, obddHardReduction φ = segerlindTransform (2 * redIndN φ) (redΦ3 φ) :=
    fun _ => rfl
  have hunary : ComputableInPolyTime obddHardReduction encCNF (encCNFOver encUnary) :=
    computableInPolyTime_congr
      (((h2N.prod hp).prod hΦ3).trans computableInPolyTime_segerlindTransform2) fun φ => by
        rw [hred_eq φ, segerlindTransform_eq]
        unfold segerlindTransform2
        dsimp only
        refine congrArg (List.cons _) ?_
        refine List.flatMap_congr fun t _ => List.flatMap_congr fun c hc => ?_
        exact (segerlindLiftClause_eq_segerlindLiftClause2 (dualRail_negWidth_le _ _ c hc)).symm
  exact computableInPolyTime_congr
    (hunary.trans (CNF.computableInPolyTime_relabel unary_to_binary)) fun φ => CNF.relabel_id _

end Papers.lipics_mfcs_2022_59

end
