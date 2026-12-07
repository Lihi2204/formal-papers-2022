module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQUpperBase
import Mathlib.Tactic.Linarith

/-!
# Bit-Vector Saturation Engine `satClosureB` and Exact Equivalence with `SatFact`

This module implements the computable bit-vector saturation engine `satClosureB` for
`HornALCHOIQTBox` using `boolFixpoint` over the 7 concatenated blocks (`bot`, `active`, `named`,
`eq`, `concept`, `role`, `roles`) and proves exact soundness and completeness against `SatFact`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Index Helpers and Precomputed Role Tables -/

theorem list_finIdxOf?_map_val {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    (l.finIdxOf? x).map Fin.val = l.idxOf? x := by
  cases hf : l.finIdxOf? x with
  | none =>
    have hnot : x ∉ l := List.finIdxOf?_eq_none_iff.mp hf
    simp [List.idxOf?_eq_none_iff.mpr hnot]
  | some i =>
    have ⟨hget, hmin⟩ := List.finIdxOf?_eq_some_iff.mp hf
    simp only [Option.map_some]
    symm
    rw [List.idxOf?_eq_some_iff]
    refine ⟨i.2, ?_, fun j hj => ?_⟩
    · simpa using hget
    · exact hmin ⟨j, lt_trans hj i.2⟩ hj

theorem cIdx_eq_some_iff_idxOf? {T : HornALCHOIQTBox} {c i : ℕ} :
    (∃ hi : i < T.concepts.length, T.cIdx c = some ⟨i, hi⟩) ↔ T.concepts.idxOf? c = some i := by
  rw [← list_finIdxOf?_map_val]
  dsimp only [HornALCHOIQTBox.cIdx_def]
  cases T.concepts.finIdxOf? c with
  | none => simp
  | some j =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro ⟨_, h⟩; exact congrArg Fin.val h
    · intro h; subst h; exact ⟨j.2, rfl⟩

theorem rIdx_eq_some_iff_idxOf? {T : HornALCHOIQTBox} {r j : ℕ} :
    (∃ hj : j < T.roles.length, T.rIdx r = some ⟨j, hj⟩) ↔ T.roles.idxOf? r = some j := by
  rw [← list_finIdxOf?_map_val]
  dsimp only [HornALCHOIQTBox.rIdx_def]
  cases T.roles.finIdxOf? r with
  | none => simp
  | some k =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro ⟨_, h⟩; exact congrArg Fin.val h
    · intro h; subst h; exact ⟨k.2, rfl⟩

/-- Computable inverse role index on `ℕ`. -/
@[expose]
def invFinN (T : HornALCHOIQTBox) (j : ℕ) : ℕ :=
  (T.roles.idxOf? (invRole (T.roles.getD j 0))).getD j

theorem invFinN_eq (T : HornALCHOIQTBox) (j : Fin T.roles.length) :
    invFinN T j.1 = (T.invFin j).1 := by
  dsimp only [invFinN, HornALCHOIQTBox.invFin_def]
  have hget : T.roles.getD j.1 0 = T.roles.get j := by
    simp [List.getD_eq_getElem?_getD, j.2]
  rw [hget, ← list_finIdxOf?_map_val]
  dsimp only [HornALCHOIQTBox.rIdx_def]
  cases T.roles.finIdxOf? (invRole (T.roles.get j)) <;> rfl

/-- Super-role closure bit-vector for role index `j`. -/
@[expose]
def supClosureBits (T : HornALCHOIQTBox) (j : ℕ) : List Bool :=
  boolFixpoint T.roles.length fun st =>
    (List.range T.roles.length).map fun k =>
      (k == j) ||
      T.axioms.any fun ax => match ax with
        | .roleSub r s =>
          match T.roles.idxOf? r, T.roles.idxOf? s with
          | some jr, some js =>
            (st.getD jr false && (k == js)) ||
            (st.getD (invFinN T jr) false && (k == invFinN T js))
          | _, _ => false
        | _ => false

theorem supClosureBits_length (T : HornALCHOIQTBox) (j : ℕ) :
    (supClosureBits T j).length = T.roles.length :=
  boolFixpoint_length T.roles.length _

theorem supClosureBits_iff (T : HornALCHOIQTBox) (j k : Fin T.roles.length) :
    (supClosureBits T j.1).getD k.1 false = true ↔ k ∈ T.supClosure j := by
  constructor
  · intro h
    unfold supClosureBits at h
    have hsound := boolFixpoint_sound (V := T.roles.length)
      (P := fun x => ∃ hx : x < T.roles.length, ⟨x, hx⟩ ∈ T.supClosure j)
      (fun st _ hst x hx hxst => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx] at hxst
        simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, beq_iff_eq,
          List.any_eq_true] at hxst
        rcases hxst with rfl | ⟨ax, hax, hmatch⟩
        · exact ⟨j.2, T.mem_supClosure_self j⟩
        · cases ax with
          | roleSub r s =>
            dsimp only at hmatch
            cases hr : T.roles.idxOf? r with
            | none => simp [hr] at hmatch
            | some jr =>
              cases hs : T.roles.idxOf? s with
              | none => simp [hr, hs] at hmatch
              | some js =>
                rw [hr, hs] at hmatch
                obtain ⟨hjr, hfr⟩ := rIdx_eq_some_iff_idxOf?.mpr hr
                obtain ⟨hjs, hfs⟩ := rIdx_eq_some_iff_idxOf?.mpr hs
                have hcl := T.supClosure_closed j hax hfr hfs
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
                rcases hmatch with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
                · obtain ⟨_, hm⟩ := hst jr hjr h1
                  exact ⟨hjs, hcl.1 hm⟩
                · rw [invFinN_eq T ⟨jr, hjr⟩] at h1
                  rw [invFinN_eq T ⟨js, hjs⟩]
                  obtain ⟨_, hm⟩ := hst (T.invFin ⟨jr, hjr⟩).1 (T.invFin ⟨jr, hjr⟩).2 h1
                  exact ⟨(T.invFin ⟨js, hjs⟩).2, hcl.2 hm⟩
          | _ => simp at hmatch)
      k.1 k.2 h
    obtain ⟨_, hm⟩ := hsound
    exact hm
  · intro hk
    dsimp only [HornALCHOIQTBox.supClosure_def] at hk
    have hiter : ∀ t (z : Fin T.roles.length), z ∈ (HornALCHOIQTBox.supStep T)^[t] {j} →
        (supClosureBits T j.1).getD z.1 false = true := by
      intro t
      induction t with
      | zero =>
        intro z hz
        simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hz
        subst hz
        unfold supClosureBits
        apply boolFixpoint_closed z.2
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range z.2]
        simp
      | succ t ih =>
        intro z hz
        rw [Function.iterate_succ_apply'] at hz
        dsimp only [HornALCHOIQTBox.supStep_def] at hz
        set R := (HornALCHOIQTBox.supStep T)^[t] {j}
        let stepF : HornALCHOIQAxiom → Finset (Fin T.roles.length) → Finset (Fin T.roles.length) :=
          fun ax acc => match ax with
          | .roleSub r s => match T.rIdx r, T.rIdx s with
            | some jr, some js =>
              let acc1 := if jr ∈ R then insert js acc else acc
              if T.invFin jr ∈ R then insert (T.invFin js) acc1 else acc1
            | _, _ => acc
          | _ => acc
        have hfold : ∀ axs : List HornALCHOIQAxiom, (∀ ax ∈ axs, ax ∈ T.axioms) →
            ∀ w ∈ axs.foldr stepF R,
            (supClosureBits T j.1).getD w.1 false = true := by
          intro axs haxs
          induction axs with
          | nil => exact ih
          | cons ax tl ihA =>
            intro w hw
            simp only [List.foldr_cons] at hw
            have htl := ihA fun a ha => haxs a (List.mem_cons_of_mem _ ha)
            cases ax with
            | roleSub r s =>
              dsimp only [stepF] at hw
              cases hfr : T.rIdx r with
              | none => rw [hfr] at hw; exact htl w hw
              | some jr =>
                cases hfs : T.rIdx s with
                | none => rw [hfr, hfs] at hw; exact htl w hw
                | some js =>
                  rw [hfr, hfs] at hw
                  dsimp only at hw
                  have hr : T.roles.idxOf? r = some jr.1 :=
                    rIdx_eq_some_iff_idxOf?.mp ⟨jr.2, hfr⟩
                  have hs : T.roles.idxOf? s = some js.1 :=
                    rIdx_eq_some_iff_idxOf?.mp ⟨js.2, hfs⟩
                  have h1 : ∀ {w'}, w' ∈ (if jr ∈ R then insert js (tl.foldr stepF R)
                      else tl.foldr stepF R) →
                      (supClosureBits T j.1).getD w'.1 false = true := by
                    intro w' hw'
                    split_ifs at hw' with hjr
                    · rcases Finset.mem_insert.mp hw' with rfl | hrest
                      · have hih : (supClosureBits T j.1).getD jr.1 false = true := ih jr hjr
                        unfold supClosureBits at hih ⊢
                        apply boolFixpoint_closed w'.2
                        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                          List.getElem?_range w'.2]
                        simp only [Option.map_some, Option.getD_some, Bool.or_eq_true,
                          List.any_eq_true]
                        right
                        exact ⟨.roleSub r s, haxs _ List.mem_cons_self, by
                          simp only [hr, hs, hih, beq_self_eq_true, Bool.and_true, Bool.true_or]⟩
                      · exact htl w' hrest
                    · exact htl w' hw'
                  by_cases hinv : T.invFin jr ∈ R
                  · simp only [hinv, ↓reduceIte] at hw
                    rcases Finset.mem_insert.mp hw with rfl | hrest
                    · have hih : (supClosureBits T j.1).getD (T.invFin jr).1 false = true :=
                        ih _ hinv
                      unfold supClosureBits at hih ⊢
                      apply boolFixpoint_closed (T.invFin js).2
                      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_range (T.invFin js).2]
                      simp only [Option.map_some, Option.getD_some, Bool.or_eq_true,
                        List.any_eq_true]
                      right
                      exact ⟨.roleSub r s, haxs _ List.mem_cons_self, by
                        simp only [hr, hs, invFinN_eq T jr, invFinN_eq T js, hih,
                          beq_self_eq_true, Bool.and_true, Bool.or_true]⟩
                    · exact h1 hrest
                  · simp only [hinv, ↓reduceIte] at hw
                    exact h1 hw
            | _ => exact htl w hw
        exact hfold T.axioms (fun _ h => h) z hz
    exact hiter T.roles.length k hk

/-- Convert a boolean list to a capped bitmask `< 2 ^ bs.length`. -/
@[expose]
def bitsToMaskP (P : ℕ) (bs : List Bool) : ℕ :=
  (List.range bs.length).foldl
    (fun acc i => if bs.getD i false then min P (acc ||| min P (2 ^ i)) else acc) 0

theorem bitsToMaskP_eq {P : ℕ} {bs : List Bool} (hP : 2 ^ bs.length ≤ P) :
    bitsToMaskP P bs = finsetToMask (Finset.univ.filter fun i : Fin bs.length =>
      bs.getD i.1 false = true) := by
  unfold bitsToMaskP
  have hfold : ∀ t ≤ bs.length,
      let v := (List.range t).foldl
        (fun acc i => if bs.getD i false then min P (acc ||| min P (2 ^ i)) else acc) 0
      v < 2 ^ bs.length ∧
      ∀ j, v.testBit j = decide (j < t ∧ bs.getD j false = true) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Nat.pos_of_ne_zero (by positivity), fun j => by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨hlt, htb⟩ := ih (Nat.le_of_succ_le ht)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      have hpow : 2 ^ t < 2 ^ bs.length := Nat.pow_lt_pow_right (by decide) ht
      have hmin1 : min P (2 ^ t) = 2 ^ t := min_eq_right (by omega)
      split_ifs with hb
      · set acc := (List.range t).foldl
          (fun acc j => if bs.getD j false then min P (acc ||| min P (2 ^ j)) else acc) 0
        have hor : acc ||| 2 ^ t < 2 ^ bs.length := or_lt_two_pow hlt hpow
        have hmin2 : min P (acc ||| min P (2 ^ t)) = acc ||| 2 ^ t := by
          rw [hmin1]; exact min_eq_right (by omega)
        rw [hmin2]
        refine ⟨hor, fun j => ?_⟩
        rw [Nat.testBit_or, htb j, Nat.testBit_two_pow]
        by_cases hjt : t = j
        · subst hjt
          simp only [decide_true, Bool.or_true]
          symm; rw [decide_eq_true_eq]
          exact ⟨Nat.lt_succ_self t, hb⟩
        · simp only [hjt, decide_false, Bool.or_false]
          congr 1; apply propext; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      · refine ⟨hlt, fun j => ?_⟩
        rw [htb j]
        congr 1; apply propext; constructor
        · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · intro ⟨h1, h2⟩
          have hne : j ≠ t := by intro heq; subst heq; exact hb h2
          exact ⟨by omega, h2⟩
  obtain ⟨_, htb⟩ := hfold bs.length le_rfl
  apply Nat.eq_of_testBit_eq
  intro j
  rw [htb j, testBit_finsetToMask]
  by_cases hj : j < bs.length
  · simp [hj]
  · simp [hj]

/-- Computable inverse role bitmask `T.invFinset R` capped at `P`. -/
@[expose]
def invMaskP (T : HornALCHOIQTBox) (P mask : ℕ) : ℕ :=
  (List.range T.roles.length).foldl
    (fun acc j => if maskBit mask j then min P (acc ||| min P (2 ^ invFinN T j)) else acc) 0

theorem invMaskP_eq {T : HornALCHOIQTBox} (hwf : T.WellFormed) {P mask : ℕ}
    (hP : 2 ^ T.roles.length ≤ P) :
    invMaskP T P mask = finsetToMask (T.invFinset (maskToFinset T.roles.length mask)) := by
  unfold invMaskP
  have hfold : ∀ t ≤ T.roles.length,
      let v := (List.range t).foldl
        (fun acc j => if maskBit mask j then min P (acc ||| min P (2 ^ invFinN T j)) else acc) 0
      v < 2 ^ T.roles.length ∧
      ∀ k, v.testBit k = decide (∃ hj : k < T.roles.length,
        (T.invFin ⟨k, hj⟩).1 < t ∧ mask.testBit (T.invFin ⟨k, hj⟩).1 = true) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Nat.pos_of_ne_zero (by positivity), fun k => by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨hlt, htb⟩ := ih (Nat.le_of_succ_le ht)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      have hinv_eq : invFinN T t = (T.invFin ⟨t, ht⟩).1 := invFinN_eq T ⟨t, ht⟩
      have hpow : 2 ^ invFinN T t < 2 ^ T.roles.length := by
        rw [hinv_eq]; exact Nat.pow_lt_pow_right (by decide) (T.invFin ⟨t, ht⟩).2
      have hmin1 : min P (2 ^ invFinN T t) = 2 ^ invFinN T t := min_eq_right (by omega)
      rw [maskBit_eq_testBit]
      split_ifs with hb
      · set acc := (List.range t).foldl
          (fun acc j => if maskBit mask j then min P (acc ||| min P (2 ^ invFinN T j)) else acc) 0
        have hor : acc ||| 2 ^ invFinN T t < 2 ^ T.roles.length := or_lt_two_pow hlt hpow
        have hmin2 : min P (acc ||| min P (2 ^ invFinN T t)) = acc ||| 2 ^ invFinN T t := by
          rw [hmin1]; exact min_eq_right (by omega)
        rw [hmin2]
        refine ⟨hor, fun k => ?_⟩
        rw [Nat.testBit_or, htb k, Nat.testBit_two_pow, hinv_eq]
        by_cases hk : (T.invFin ⟨t, ht⟩).1 = k
        · subst hk
          simp only [decide_true, Bool.or_true]
          symm; rw [decide_eq_true_eq]
          refine ⟨(T.invFin ⟨t, ht⟩).2, ?_⟩
          rw [T.invFin_invFin hwf]
          exact ⟨Nat.lt_succ_self t, hb⟩
        · simp only [hk, decide_false, Bool.or_false]
          congr 1; apply propext; constructor
          · rintro ⟨hklt, h1, h2⟩; exact ⟨hklt, by omega, h2⟩
          · rintro ⟨hklt, h1, h2⟩
            refine ⟨hklt, ?_, h2⟩
            have hne : (T.invFin ⟨k, hklt⟩).1 ≠ t := by
              intro heq
              have hfin : T.invFin ⟨k, hklt⟩ = ⟨t, ht⟩ := Fin.ext heq
              have hback : (⟨k, hklt⟩ : Fin T.roles.length) = T.invFin ⟨t, ht⟩ := by
                rw [← hfin, T.invFin_invFin hwf]
              exact hk (congrArg Fin.val hback).symm
            omega
      · refine ⟨hlt, fun k => ?_⟩
        rw [htb k]
        congr 1; apply propext; constructor
        · rintro ⟨hklt, h1, h2⟩; exact ⟨hklt, by omega, h2⟩
        · rintro ⟨hklt, h1, h2⟩
          refine ⟨hklt, ?_, h2⟩
          have hne : (T.invFin ⟨k, hklt⟩).1 ≠ t := by
            intro heq; rw [heq] at h2; exact hb h2
          omega
  obtain ⟨_, htb⟩ := hfold T.roles.length le_rfl
  apply Nat.eq_of_testBit_eq
  intro k
  rw [htb k, testBit_finsetToMask]
  congr 1; apply propext; constructor
  · rintro ⟨hk, _, hbit⟩
    exact ⟨hk, (T.mem_invFinset hwf).mpr (mem_maskToFinset.mpr hbit)⟩
  · rintro ⟨hk, hmem⟩
    exact ⟨hk, (T.invFin ⟨k, hk⟩).2, mem_maskToFinset.mp ((T.mem_invFinset hwf).mp hmem)⟩

/-- Precomputed inverse-index table of length `T.roles.length`. -/
@[expose]
def satInvTbl (T : HornALCHOIQTBox) : List ℕ :=
  (List.range T.roles.length).map (invFinN T)

/-- Precomputed super-role closure bitmask table of length `T.roles.length`. -/
@[expose]
def satSupTbl (T : HornALCHOIQTBox) (P : ℕ) : List ℕ :=
  (List.range T.roles.length).map fun j => bitsToMaskP P (supClosureBits T j)

/-- Precomputed inverse-role-mask table of length `min P (2 ^ T.roles.length)`. -/
@[expose]
def satInvMaskTbl (T : HornALCHOIQTBox) (P : ℕ) : List ℕ :=
  (List.range (min P (2 ^ T.roles.length))).map (invMaskP T P)

theorem satInvTbl_getD (T : HornALCHOIQTBox) (j : Fin T.roles.length) :
    (satInvTbl T).getD j.1 0 = (T.invFin j).1 :=
  (by
    unfold satInvTbl
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2]
    simp [invFinN_eq] : (satInvTbl T).getD j.1 0 = (T.invFin j).1)

theorem satSupTbl_getD_eq {T : HornALCHOIQTBox} {P : ℕ} (hP : 2 ^ T.roles.length ≤ P)
    (j : Fin T.roles.length) :
    (satSupTbl T P).getD j.1 0 = finsetToMask (T.supClosure j) := by
  unfold satSupTbl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2]
  simp only [Option.map_some, Option.getD_some]
  rw [bitsToMaskP_eq (by rw [supClosureBits_length]; exact hP)]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_finsetToMask, testBit_finsetToMask]
  congr 1; apply propext
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, supClosureBits_length]
  constructor
  · rintro ⟨hk, hb⟩; exact ⟨hk, (supClosureBits_iff T j ⟨k, hk⟩).mp hb⟩
  · rintro ⟨hk, hm⟩; exact ⟨hk, (supClosureBits_iff T j ⟨k, hk⟩).mpr hm⟩

theorem satInvMaskTbl_getD {T : HornALCHOIQTBox} (hwf : T.WellFormed) {P R : ℕ}
    (hP : 2 ^ T.roles.length ≤ P) (hR : R < 2 ^ T.roles.length) :
    (satInvMaskTbl T P).getD R 0 = finsetToMask (T.invFinset (maskToFinset T.roles.length R)) := by
  unfold satInvMaskTbl
  have hlt : R < min P (2 ^ T.roles.length) := lt_min (lt_of_lt_of_le hR hP) hR
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some]
  exact invMaskP_eq hwf hP

/-! ### `SatNode` Encoding and Flat 7-Block Bit-Vector Layout -/

/-- Number of concept-subset masks capped by `P`. -/
@[expose] def satTwoM (m P : ℕ) : ℕ := min P (2 ^ m)

/-- Number of role-subset masks capped by `P`. -/
@[expose] def satTwoN (n P : ℕ) : ℕ := min P (2 ^ n)

/-- Total number of `SatNode` indices `|OList| + satTwoM m P`. -/
@[expose] def satU (kO m P : ℕ) : ℕ := kO + satTwoM m P

/-- Bit-vector offset for the `active` predicate block. -/
@[expose] def satOffAct : ℕ := 1
/-- Bit-vector offset for the `named` predicate block. -/
@[expose] def satOffNam (U : ℕ) : ℕ := 1 + U
/-- Bit-vector offset for the `eq` predicate block. -/
@[expose] def satOffEq (U : ℕ) : ℕ := 1 + 2 * U
/-- Bit-vector offset for the `concept` predicate block. -/
@[expose] def satOffCon (U : ℕ) : ℕ := 1 + 2 * U + U * U
/-- Bit-vector offset for the `role` predicate block. -/
@[expose] def satOffRol (U m : ℕ) : ℕ := 1 + 2 * U + U * U + m * U
/-- Bit-vector offset for the `roles` predicate block. -/
@[expose] def satOffRls (U m n : ℕ) : ℕ := 1 + 2 * U + U * U + m * U + n * U * U

/-- Total bit-vector length for saturation. -/
@[expose] def satTotalBits (kO m n P : ℕ) : ℕ :=
  let U := satU kO m P
  satOffRls U m n + satTwoN n P * U * U

/-- Read the `bot` (inconsistency) flag from a saturation bit-vector `st`. -/
@[expose] def satGetBot (st : List Bool) : Bool := st.getD 0 false
/-- Read `active(u)` from a saturation bit-vector `st`. -/
@[expose] def satGetAct (st : List Bool) (u : ℕ) : Bool := st.getD (satOffAct + u) false
/-- Read `named(u)` from a saturation bit-vector `st`. -/
@[expose] def satGetNam (U : ℕ) (st : List Bool) (u : ℕ) : Bool := st.getD (satOffNam U + u) false
/-- Read `eq(u, v)` from a saturation bit-vector `st`. -/
@[expose] def satGetEq (U : ℕ) (st : List Bool) (u v : ℕ) : Bool :=
  st.getD (satOffEq U + u * U + v) false
/-- Read `concept(i, u)` from a saturation bit-vector `st`. -/
@[expose] def satGetCon (U : ℕ) (st : List Bool) (i u : ℕ) : Bool :=
  st.getD (satOffCon U + i * U + u) false
/-- Read `role(j, u, v)` from a saturation bit-vector `st`. -/
@[expose] def satGetRol (U m : ℕ) (st : List Bool) (j u v : ℕ) : Bool :=
  st.getD (satOffRol U m + (j * U + u) * U + v) false
/-- Read `roles(R, u, v)` from a saturation bit-vector `st`. -/
@[expose] def satGetRls (U m n : ℕ) (st : List Bool) (R u v : ℕ) : Bool :=
  st.getD (satOffRls U m n + (R * U + u) * U + v) false

/-- Decode a node index `u < satU OList.length m P` to a `SatNode m`. -/
@[expose]
def decodeSatNode (OList : List ℕ) (m u : ℕ) : SatNode m :=
  if u < OList.length then .ind (OList.getD u 0)
  else .anon (maskToFinset m (u - OList.length))

/-- Encode a `SatNode m` (with named individuals in `OList`) as a node index. -/
@[expose]
def encodeSatNode {m : ℕ} (OList : List ℕ) : SatNode m → ℕ
  | .ind a => (OList.idxOf? a).getD 0
  | .anon X => OList.length + finsetToMask X

/-- Named individuals occurring in a `SatNode` belong to `OList`. -/
@[expose]
def SatNodeInO {m : ℕ} (OList : List ℕ) : SatNode m → Prop
  | .ind a => a ∈ OList
  | .anon _ => True

theorem encodeSatNode_lt {m P : ℕ} {OList : List ℕ} {u : SatNode m}
    (hP : 2 ^ m ≤ P) (hu : SatNodeInO OList u) :
    encodeSatNode OList u < satU OList.length m P := by
  unfold satU satTwoM
  rw [min_eq_right hP]
  cases u with
  | ind a =>
    simp only [SatNodeInO] at hu
    obtain ⟨i, hi⟩ : ∃ i, OList.idxOf? a = some i := by
      cases h : OList.idxOf? a with
      | none => exact absurd hu (List.idxOf?_eq_none_iff.mp h)
      | some i => exact ⟨i, rfl⟩
    have hlt : i < OList.length := (List.idxOf?_eq_some_iff.mp hi).1
    simp only [encodeSatNode, hi, Option.getD_some]
    exact Nat.lt_add_right _ hlt
  | anon X =>
    simp only [encodeSatNode]
    have := finsetToMask_lt X
    omega

theorem decodeSatNode_encodeSatNode {m : ℕ} {OList : List ℕ} {u : SatNode m}
    (hu : SatNodeInO OList u) :
    decodeSatNode OList m (encodeSatNode OList u) = u := by
  cases u with
  | ind a =>
    simp only [SatNodeInO] at hu
    obtain ⟨i, hi⟩ : ∃ i, OList.idxOf? a = some i := by
      cases h : OList.idxOf? a with
      | none => exact absurd hu (List.idxOf?_eq_none_iff.mp h)
      | some i => exact ⟨i, rfl⟩
    have ⟨hlt, hget, _⟩ := List.idxOf?_eq_some_iff.mp hi
    simp only [encodeSatNode, hi, Option.getD_some, decodeSatNode, hlt, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, hget]
  | anon X =>
    simp only [encodeSatNode, decodeSatNode, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte,
      Nat.add_sub_cancel_left, maskToFinset_finsetToMask]

theorem encodeSatNode_decodeSatNode {m P : ℕ} {OList : List ℕ} (hnodup : OList.Nodup)
    (hP : 2 ^ m ≤ P) {u : ℕ} (hu : u < satU OList.length m P) :
    encodeSatNode OList (decodeSatNode OList m u) = u := by
  unfold satU satTwoM at hu
  rw [min_eq_right hP] at hu
  unfold decodeSatNode
  split_ifs with hlt
  · simp only [encodeSatNode, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
    have hidx : OList.idxOf? OList[u] = some u := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨hlt, rfl, fun j hj heq => ?_⟩
      have := hnodup.getElem_inj_iff.mp heq
      omega
    rw [hidx]; rfl
  · simp only [encodeSatNode]
    rw [finsetToMask_maskToFinset (by omega)]
    omega

theorem decodeSatNode_inO {m : ℕ} {OList : List ℕ} (u : ℕ) :
    SatNodeInO OList (decodeSatNode OList m u) := by
  unfold decodeSatNode
  split_ifs with hlt
  · simp only [SatNodeInO, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
    exact List.getElem_mem hlt
  · trivial

/-! ### The 7 Saturation Step Functions -/

/-- Step function for `bot` (`ax_conj_bot`). -/
@[expose]
def satStepBot (T : HornALCHOIQTBox) (OList : List ℕ) (P : ℕ) (st : List Bool) : Bool :=
  let U := satU OList.length T.concepts.length P
  T.axioms.any fun ax => match ax with
    | .conj lhs none =>
      (List.range U).any fun u =>
        satGetAct st u &&
        lhs.all fun c => match T.concepts.idxOf? c with
          | some ic => satGetCon U st ic u
          | none => true
    | _ => false

/-- Step function for `active u` (`active_ind`, `roles_active_r`). -/
@[expose]
def satStepAct (T : HornALCHOIQTBox) (OList : List ℕ) (P : ℕ) (st : List Bool) (u : ℕ) : Bool :=
  let m := T.concepts.length; let n := T.roles.length
  let twoN := satTwoN n P; let U := satU OList.length m P
  decide (u < OList.length) ||
  (List.range twoN).any fun R => (List.range U).any fun v => satGetRls U m n st R v u

/-- Step function for `named u` (`named_ind`, `named_eq`, `ax_func_named`). -/
@[expose]
def satStepNam (T : HornALCHOIQTBox) (OList : List ℕ) (P : ℕ) (invTbl : List ℕ)
    (st : List Bool) (u : ℕ) : Bool :=
  let m := T.concepts.length; let U := satU OList.length m P
  decide (u < OList.length) ||
  (List.range U).any (fun v => satGetNam U st v && satGetEq U st v u) ||
  T.axioms.any fun ax => match ax with
    | .func c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        satGetCon U st id u &&
        (List.range U).any fun x =>
          satGetRol U m st (invTbl.getD jr 0) u x &&
          satGetCon U st ic x && satGetNam U st x
      | _, _, _ => false
    | _ => false

/-- Step function for `eq u v` (`eq_symm`, `eq_trans`, `ax_func_eq`, `ax_func_parent_eq`,
`ax_nomR`). -/
@[expose]
def satStepEq (T : HornALCHOIQTBox) (OList : List ℕ) (P : ℕ) (invTbl : List ℕ)
    (st : List Bool) (u v : ℕ) : Bool :=
  let m := T.concepts.length; let n := T.roles.length
  let twoN := satTwoN n P; let U := satU OList.length m P
  satGetEq U st v u ||
  (List.range U).any (fun w => satGetEq U st u w && satGetEq U st w v) ||
  T.axioms.any fun ax => match ax with
    | .func c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        let invJr := invTbl.getD jr 0
        satGetCon U st id u && satGetCon U st id v && satGetNam U st v &&
        (List.range U).any fun x =>
          satGetCon U st ic x && satGetRol U m st jr x v &&
          (satGetRol U m st invJr u x ||
           (List.range twoN).any fun R => maskBit R invJr && satGetRls U m n st R u x)
      | _, _, _ => false
    | .nomR c a =>
      match T.concepts.idxOf? c, OList.idxOf? a with
      | some ic, some ia => (u == ia) && satGetCon U st ic v
      | _, _ => false
    | _ => false

/-- Step function for `concept i u` (`abox_concept`, `anon_mem_concept`, `concept_eq`,
`ax_conj_pos`, `ax_exL_fwd`, `ax_func_pull_concept`, `ax_func_named_concept`, `ax_nomL`). -/
@[expose]
def satStepCon (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ) (invTbl : List ℕ)
    (st : List Bool) (i u : ℕ) : Bool :=
  let m := T.concepts.length; let n := T.roles.length
  let twoM := satTwoM m P; let twoN := satTwoN n P; let U := satU OList.length m P
  (decide (u < OList.length) &&
    s.contains ⟨conceptPred (T.concepts.getD i 0), [OList.getD u 0]⟩) ||
  (decide (OList.length ≤ u) && maskBit (u - OList.length) i &&
    (List.range n).any fun j => (List.range U).any fun v => satGetRol U m st j v u) ||
  (List.range U).any (fun v => satGetCon U st i v && satGetEq U st v u) ||
  T.axioms.any fun ax => match ax with
    | .conj lhs (some d) =>
      match T.concepts.idxOf? d with
      | some id =>
        (i == id) && satGetAct st u &&
        lhs.all fun c => match T.concepts.idxOf? c with
          | some ic => satGetCon U st ic u
          | none => true
      | none => false
    | .exL r c d =>
      match T.roles.idxOf? r, T.concepts.idxOf? c, T.concepts.idxOf? d with
      | some jr, some ic, some id =>
        (i == id) &&
        (List.range U).any fun v => satGetRol U m st jr u v && satGetCon U st ic v
      | _, _, _ => false
    | .func c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        let invJr := invTbl.getD jr 0
        -- `ax_func_pull_concept`
        (satGetCon U st id u &&
          (List.range U).any fun x =>
            satGetCon U st ic x &&
            ((List.range twoN).any fun R => maskBit R invJr && satGetRls U m n st R u x) &&
            ((List.range twoN).any fun S => maskBit S jr &&
              (List.range twoM).any fun Z =>
                maskBit Z i && satGetRls U m n st S x (OList.length + Z) &&
                satGetCon U st id (OList.length + Z))) ||
        -- `ax_func_named_concept`
        (satGetCon U st id u && satGetNam U st u &&
          (List.range U).any fun x =>
            satGetCon U st ic x && satGetRol U m st jr x u &&
            (List.range twoN).any fun R => maskBit R jr &&
              (List.range twoM).any fun Z =>
                maskBit Z i && satGetRls U m n st R x (OList.length + Z) &&
                satGetCon U st id (OList.length + Z))
      | _, _, _ => false
    | .nomL a c =>
      match OList.idxOf? a, T.concepts.idxOf? c with
      | some ia, some ic => (i == ic) && (u == ia)
      | _, _ => false
    | _ => false

/-- Step function for `role j u v` (`abox_role`, `role_of_roles`, `ax_exR`,
`ax_func_named_role`). -/
@[expose]
def satStepRol (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    (st : List Bool) (j u v : ℕ) : Bool :=
  let m := T.concepts.length; let n := T.roles.length
  let twoM := satTwoM m P; let twoN := satTwoN n P; let U := satU OList.length m P
  (decide (u < OList.length) && decide (v < OList.length) &&
    s.contains ⟨rolePred (T.roles.getD j 0), [OList.getD u 0, OList.getD v 0]⟩) ||
  (List.range twoN).any (fun R => maskBit R j && satGetRls U m n st R u v) ||
  T.axioms.any fun ax => match ax with
    | .exR c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        (j == jr) && (v == OList.length + min P (2 ^ id)) && satGetCon U st ic u
      | _, _, _ => false
    | .func c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        satGetCon U st ic u && satGetRol U m st jr u v &&
        satGetCon U st id v && satGetNam U st v &&
        (List.range twoN).any fun R =>
          maskBit R jr && maskBit R j &&
          (List.range twoM).any fun Z =>
            satGetRls U m n st R u (OList.length + Z) &&
            satGetCon U st id (OList.length + Z)
      | _, _, _ => false
    | _ => false

/-- Step function for `roles R u v` (`roles_of_role`, `roles_inv_named`, `roles_eq_l`,
`roles_eq_r`, `ax_exL_anon`, `ax_func_merge`, `ax_func_pull_roles`). -/
@[expose]
def satStepRls (T : HornALCHOIQTBox) (OList : List ℕ) (P : ℕ)
    (invTbl supTbl invMaskTbl : List ℕ) (st : List Bool) (R u v : ℕ) : Bool :=
  let m := T.concepts.length; let n := T.roles.length
  let twoM := satTwoM m P; let twoN := satTwoN n P; let U := satU OList.length m P
  (List.range n).any (fun j => (R == supTbl.getD j 0) && satGetRol U m st j u v) ||
  (satGetNam U st u &&
    (List.range twoN).any fun R0 =>
      (R == invMaskTbl.getD R0 0) && satGetRls U m n st R0 v u) ||
  (List.range U).any (fun u0 => satGetRls U m n st R u0 v && satGetEq U st u0 u) ||
  (List.range U).any (fun v0 => satGetRls U m n st R u v0 && satGetEq U st v0 v) ||
  T.axioms.any fun ax => match ax with
    | .exL r c d =>
      match T.roles.idxOf? r, T.concepts.idxOf? c, T.concepts.idxOf? d with
      | some jr, some ic, some id =>
        decide (OList.length ≤ v) && satGetCon U st ic u &&
        maskBit R (invTbl.getD jr 0) &&
        (List.range twoM).any fun Y =>
          (v == OList.length + min P (Y ||| min P (2 ^ id))) &&
          satGetRls U m n st R u (OList.length + Y)
      | _, _, _ => false
    | .func c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        let invJr := invTbl.getD jr 0
        -- `ax_func_merge`
        (decide (OList.length ≤ v) && satGetCon U st ic u &&
          (List.range twoN).any fun R1 => maskBit R1 jr &&
            (List.range twoN).any fun R2 => maskBit R2 jr && (R == min P (R1 ||| R2)) &&
              (List.range twoM).any fun Y =>
                satGetRls U m n st R1 u (OList.length + Y) &&
                satGetCon U st id (OList.length + Y) &&
                (List.range twoM).any fun Z =>
                  (v == OList.length + min P (Y ||| Z)) &&
                  satGetRls U m n st R2 u (OList.length + Z) &&
                  satGetCon U st id (OList.length + Z)) ||
        -- `ax_func_pull_roles`
        (satGetCon U st ic v && satGetCon U st id u &&
          (List.range twoN).any fun R1 => maskBit R1 invJr &&
            satGetRls U m n st R1 u v &&
            (List.range twoN).any fun S => maskBit S jr &&
              (R == min P (R1 ||| invMaskTbl.getD S 0)) &&
              (List.range twoM).any fun Z =>
                satGetRls U m n st S v (OList.length + Z) &&
                satGetCon U st id (OList.length + Z))
      | _, _, _ => false
    | _ => false

/-- Combined single-step function for all 7 blocks of `satClosureB`. -/
@[expose]
def satStepB (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    (invTbl supTbl invMaskTbl : List ℕ) (st : List Bool) : List Bool :=
  let m := T.concepts.length; let n := T.roles.length
  let twoN := satTwoN n P; let U := satU OList.length m P
  [satStepBot T OList P st] ++
  (List.range U).map (satStepAct T OList P st) ++
  (List.range U).map (satStepNam T OList P invTbl st) ++
  (List.range (U * U)).map (fun q => satStepEq T OList P invTbl st (q / U) (q % U)) ++
  (List.range (m * U)).map (fun q => satStepCon T s OList P invTbl st (q / U) (q % U)) ++
  (List.range (n * U * U)).map (fun q =>
    satStepRol T s OList P st (q / (U * U)) ((q % (U * U)) / U) (q % U)) ++
  (List.range (twoN * U * U)).map (fun q =>
    satStepRls T OList P invTbl supTbl invMaskTbl st (q / (U * U)) ((q % (U * U)) / U) (q % U))

/-- Full bit-vector saturation closure for `(T, s, OList)` capped by `P`. -/
@[expose]
def satClosureB (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ) : List Bool :=
  let invTbl := satInvTbl T
  let supTbl := satSupTbl T P
  let invMaskTbl := satInvMaskTbl T P
  let V := satTotalBits OList.length T.concepts.length T.roles.length P
  boolFixpoint V (satStepB T s OList P invTbl supTbl invMaskTbl)

/-! ### Block Lookup Lemmas for `satStepB` -/

private theorem getD_append_left {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : i < l₁.length) (d : α) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : l₁.length ≤ i)
    (d : α) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem satStepB_getD_bot (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    (invTbl supTbl invMaskTbl : List ℕ) (st : List Bool) :
    (satStepB T s OList P invTbl supTbl invMaskTbl st).getD 0 false =
      satStepBot T OList P st :=
  (by simp [satStepB] :
    (satStepB T s OList P invTbl supTbl invMaskTbl st).getD 0 false =
      satStepBot T OList P st)

theorem satStepB_getD_act (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    (invTbl supTbl invMaskTbl : List ℕ) (st : List Bool)
    {u : ℕ} (hu : u < satU OList.length T.concepts.length P) :
    (satStepB T s OList P invTbl supTbl invMaskTbl st).getD (satOffAct + u) false =
      satStepAct T OList P st u :=
  (by
    unfold satStepB satOffAct
    simp only [List.append_assoc]
    rw [getD_append_right [_] _ (by simp), getD_append_left]
    · simp [List.getD_eq_getElem?_getD, hu]
    · simp [hu] :
    (satStepB T s OList P invTbl supTbl invMaskTbl st).getD (satOffAct + u) false =
      satStepAct T OList P st u)

theorem satStepB_getD_nam (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    (invTbl supTbl invMaskTbl : List ℕ) (st : List Bool)
    {u : ℕ} (hu : u < satU OList.length T.concepts.length P) :
    let U := satU OList.length T.concepts.length P
    (satStepB T s OList P invTbl supTbl invMaskTbl st).getD (satOffNam U + u) false =
      satStepNam T OList P invTbl st u := by
  intro U
  unfold satStepB satOffNam
  dsimp only [U]
  set uLen := satU OList.length T.concepts.length P
  simp only [List.append_assoc]
  rw [getD_append_right [_] _ (by simp; omega),
      getD_append_right (List.map _ _) _ (by simp only [List.length_cons, List.length_nil,
        List.length_map, List.length_range]; omega),
      getD_append_left]
  · simp only [List.length_cons, List.length_nil, List.length_map, List.length_range]
    have hsub : 1 + uLen + u - 1 - uLen = u := by omega
    rw [hsub]; simp [List.getD_eq_getElem?_getD, hu]
  · simp only [List.length_cons, List.length_nil, List.length_map, List.length_range]; omega

private theorem getD_append_map_range {α : Type*} (f : ℕ → α) (n : ℕ) (l₂ : List α)
    {i : ℕ} (hi : n ≤ i) (d : α) :
    (((List.range n).map f) ++ l₂).getD i d = l₂.getD (i - n) d := by
  have hlen : ((List.range n).map f).length = n := by simp
  simpa [hlen] using getD_append_right ((List.range n).map f) l₂ (by simpa [hlen] using hi) d

private theorem getD_append_map_range_left {α : Type*} (f : ℕ → α) (n : ℕ) (l₂ : List α)
    {i : ℕ} (hi : i < n) (d : α) :
    (((List.range n).map f) ++ l₂).getD i d = f i := by
  rw [getD_append_left _ _ (by simp [hi]), List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi]
  rfl

theorem satStepB_getD_eq (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    (invTbl supTbl invMaskTbl : List ℕ) (st : List Bool)
    {u v : ℕ} (hu : u < satU OList.length T.concepts.length P)
    (hv : v < satU OList.length T.concepts.length P) :
    let U := satU OList.length T.concepts.length P
    (satStepB T s OList P invTbl supTbl invMaskTbl st).getD (satOffEq U + u * U + v) false =
      satStepEq T OList P invTbl st u v := by
  intro U
  unfold satStepB satOffEq
  dsimp only [U]
  set uLen := satU OList.length T.concepts.length P
  have hUpos : 0 < uLen := by omega
  have hq : u * uLen + v < uLen * uLen := by nlinarith
  simp only [List.append_assoc]
  rw [getD_append_right [_] _ (by simp; omega),
      getD_append_map_range _ uLen _ (by simp; omega),
      getD_append_map_range _ uLen _ (by simp; omega),
      getD_append_map_range_left _ (uLen * uLen) _ (by simp; omega)]
  simp only [List.length_cons, List.length_nil]
  have hsub : 1 + 2 * uLen + u * uLen + v - 1 - uLen - uLen = u * uLen + v := by omega
  rw [hsub]
  have hdiv : (u * uLen + v) / uLen = u := by
    rw [Nat.mul_comm u uLen, Nat.mul_add_div hUpos, Nat.div_eq_of_lt hv, Nat.add_zero]
  have hmod : (u * uLen + v) % uLen = v := by
    rw [Nat.mul_comm u uLen, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  rw [hdiv, hmod]

private theorem getD_append_eq_prefix {α : Type*} (b : α) (f1 f2 f3 : ℕ → α) (uLen : ℕ)
    (rest : List α) {i : ℕ} (hi : 1 + 2 * uLen + uLen * uLen ≤ i) (d : α) :
    ([b] ++ (List.range uLen).map f1 ++ (List.range uLen).map f2 ++
      (List.range (uLen * uLen)).map f3 ++ rest).getD i d =
      rest.getD (i - (1 + 2 * uLen + uLen * uLen)) d := by
  simp only [List.append_assoc]
  rw [getD_append_right [_] _ (by simp; omega),
      getD_append_map_range _ uLen _ (by simp; omega),
      getD_append_map_range _ uLen _ (by simp; omega),
      getD_append_map_range _ (uLen * uLen) _ (by simp; omega)]
  have hsub : i - 1 - uLen - uLen - uLen * uLen = i - (1 + 2 * uLen + uLen * uLen) := by omega
  simp only [List.length_cons, List.length_nil, hsub]

theorem satStepB_getD_con (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    (invTbl supTbl invMaskTbl : List ℕ) (st : List Bool)
    {i u : ℕ} (hi : i < T.concepts.length)
    (hu : u < satU OList.length T.concepts.length P) :
    let U := satU OList.length T.concepts.length P
    (satStepB T s OList P invTbl supTbl invMaskTbl st).getD (satOffCon U + i * U + u) false =
      satStepCon T s OList P invTbl st i u := by
  intro U
  unfold satStepB satOffCon
  dsimp only [U]
  set uLen := satU OList.length T.concepts.length P
  have hUpos : 0 < uLen := by omega
  have hq : i * uLen + u < T.concepts.length * uLen := by nlinarith
  rw [List.append_assoc ([_] ++ _ ++ _ ++ _), List.append_assoc ([_] ++ _ ++ _ ++ _),
      getD_append_eq_prefix _ _ _ _ uLen _ (by omega), List.append_assoc,
      getD_append_map_range_left _ (T.concepts.length * uLen) _ (by omega)]
  have hsub : 1 + 2 * uLen + uLen * uLen + i * uLen + u - (1 + 2 * uLen + uLen * uLen) =
      i * uLen + u := by omega
  rw [hsub]
  have hdiv : (i * uLen + u) / uLen = i := by
    rw [Nat.mul_comm i uLen, Nat.mul_add_div hUpos, Nat.div_eq_of_lt hu, Nat.add_zero]
  have hmod : (i * uLen + u) % uLen = u := by
    rw [Nat.mul_comm i uLen, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  rw [hdiv, hmod]

theorem satStepB_getD_rol (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    (invTbl supTbl invMaskTbl : List ℕ) (st : List Bool)
    {j u v : ℕ} (hj : j < T.roles.length)
    (hu : u < satU OList.length T.concepts.length P)
    (hv : v < satU OList.length T.concepts.length P) :
    let U := satU OList.length T.concepts.length P
    (satStepB T s OList P invTbl supTbl invMaskTbl st).getD
        (satOffRol U T.concepts.length + (j * U + u) * U + v) false =
      satStepRol T s OList P st j u v := by
  intro U
  unfold satStepB satOffRol
  dsimp only [U]
  set uLen := satU OList.length T.concepts.length P
  have hUpos : 0 < uLen := by omega
  have hUUpos : 0 < uLen * uLen := Nat.mul_pos hUpos hUpos
  have hq : (j * uLen + u) * uLen + v < T.roles.length * uLen * uLen := by nlinarith
  rw [List.append_assoc ([_] ++ _ ++ _ ++ _), List.append_assoc ([_] ++ _ ++ _ ++ _),
      getD_append_eq_prefix _ _ _ _ uLen _ (by omega), List.append_assoc,
      getD_append_map_range _ (T.concepts.length * uLen) _ (by omega),
      getD_append_map_range_left _ (T.roles.length * uLen * uLen) _ (by omega)]
  have hsub : 1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen + (j * uLen + u) * uLen + v -
      (1 + 2 * uLen + uLen * uLen) - T.concepts.length * uLen = (j * uLen + u) * uLen + v := by
    omega
  rw [hsub]
  have hrem : u * uLen + v < uLen * uLen := by nlinarith
  have hsplit : (j * uLen + u) * uLen + v = uLen * uLen * j + (u * uLen + v) := by ring
  have h1 : ((j * uLen + u) * uLen + v) / (uLen * uLen) = j := by
    rw [hsplit, Nat.mul_add_div hUUpos, Nat.div_eq_of_lt hrem, Nat.add_zero]
  have h2 : ((j * uLen + u) * uLen + v) % (uLen * uLen) = u * uLen + v := by
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  have h3 : (u * uLen + v) / uLen = u := by
    rw [Nat.mul_comm u uLen, Nat.mul_add_div hUpos, Nat.div_eq_of_lt hv, Nat.add_zero]
  have h4 : ((j * uLen + u) * uLen + v) % uLen = v := by
    rw [Nat.mul_comm (j * uLen + u) uLen, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  rw [h1, h2, h3, h4]

theorem satStepB_getD_rls (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    (invTbl supTbl invMaskTbl : List ℕ) (st : List Bool)
    {R u v : ℕ} (hR : R < satTwoN T.roles.length P)
    (hu : u < satU OList.length T.concepts.length P)
    (hv : v < satU OList.length T.concepts.length P) :
    let U := satU OList.length T.concepts.length P
    (satStepB T s OList P invTbl supTbl invMaskTbl st).getD
        (satOffRls U T.concepts.length T.roles.length + (R * U + u) * U + v) false =
      satStepRls T OList P invTbl supTbl invMaskTbl st R u v := by
  intro U
  unfold satStepB satOffRls
  dsimp only [U]
  set uLen := satU OList.length T.concepts.length P
  have hUpos : 0 < uLen := by omega
  have hUUpos : 0 < uLen * uLen := Nat.mul_pos hUpos hUpos
  have hq : (R * uLen + u) * uLen + v < satTwoN T.roles.length P * uLen * uLen := by nlinarith
  rw [List.append_assoc ([_] ++ _ ++ _ ++ _), List.append_assoc ([_] ++ _ ++ _ ++ _),
      getD_append_eq_prefix _ _ _ _ uLen _ (by omega), List.append_assoc,
      getD_append_map_range _ (T.concepts.length * uLen) _ (by omega),
      getD_append_map_range _ (T.roles.length * uLen * uLen) _ (by omega)]
  have hsub : 1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      T.roles.length * uLen * uLen + (R * uLen + u) * uLen + v -
      (1 + 2 * uLen + uLen * uLen) - T.concepts.length * uLen -
      T.roles.length * uLen * uLen = (R * uLen + u) * uLen + v := by
    omega
  rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]
  simp only [Option.map_some, Option.getD_some]
  have hrem : u * uLen + v < uLen * uLen := by nlinarith
  have hsplit : (R * uLen + u) * uLen + v = uLen * uLen * R + (u * uLen + v) := by ring
  have h1 : ((R * uLen + u) * uLen + v) / (uLen * uLen) = R := by
    rw [hsplit, Nat.mul_add_div hUUpos, Nat.div_eq_of_lt hrem, Nat.add_zero]
  have h2 : ((R * uLen + u) * uLen + v) % (uLen * uLen) = u * uLen + v := by
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  have h3 : (u * uLen + v) / uLen = u := by
    rw [Nat.mul_comm u uLen, Nat.mul_add_div hUpos, Nat.div_eq_of_lt hv, Nat.add_zero]
  have h4 : ((R * uLen + u) * uLen + v) % uLen = v := by
    rw [Nat.mul_comm (R * uLen + u) uLen, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  rw [h1, h2, h3, h4]

/-! ### Exact Soundness and Completeness of `satClosureB` -/

/-- Decode a flat bit index `idx < satTotalBits` into its corresponding `SatFact` proposition. -/
@[expose]
def SatIdxProp (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P idx : ℕ) : Prop :=
  let m := T.concepts.length; let n := T.roles.length
  let U := satU OList.length m P; let O' := OList.toFinset
  if idx = 0 then SatFact T s O' .bot
  else if idx < satOffNam U then
    SatFact T s O' (.active (decodeSatNode OList m (idx - satOffAct)))
  else if idx < satOffEq U then
    SatFact T s O' (.named (decodeSatNode OList m (idx - satOffNam U)))
  else if idx < satOffCon U then
    let q := idx - satOffEq U
    SatFact T s O' (.eq (decodeSatNode OList m (q / U)) (decodeSatNode OList m (q % U)))
  else if idx < satOffRol U m then
    let q := idx - satOffCon U
    ∃ hi : q / U < m, SatFact T s O' (.concept ⟨q / U, hi⟩ (decodeSatNode OList m (q % U)))
  else if idx < satOffRls U m n then
    let q := idx - satOffRol U m
    ∃ hj : q / (U * U) < n,
      SatFact T s O' (.role ⟨q / (U * U), hj⟩
        (decodeSatNode OList m ((q % (U * U)) / U)) (decodeSatNode OList m (q % U)))
  else
    let q := idx - satOffRls U m n
    SatFact T s O' (.roles (maskToFinset n (q / (U * U)))
      (decodeSatNode OList m ((q % (U * U)) / U)) (decodeSatNode OList m (q % U)))

theorem satIdxProp_bot (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ) :
    SatIdxProp T s OList P 0 ↔ SatFact T s OList.toFinset .bot :=
  (by simp [SatIdxProp] : SatIdxProp T s OList P 0 ↔ SatFact T s OList.toFinset .bot)

theorem satIdxProp_act (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    {u : ℕ} (hu : u < satU OList.length T.concepts.length P) :
    SatIdxProp T s OList P (satOffAct + u) ↔
      SatFact T s OList.toFinset (.active (decodeSatNode OList T.concepts.length u)) := by
  unfold SatIdxProp satOffAct satOffNam
  dsimp only
  have h1 : ¬ (1 + u = 0) := by omega
  have h2 : 1 + u < 1 + satU OList.length T.concepts.length P := by omega
  simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]

theorem satIdxProp_nam (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    {u : ℕ} (hu : u < satU OList.length T.concepts.length P) :
    let U := satU OList.length T.concepts.length P
    SatIdxProp T s OList P (satOffNam U + u) ↔
      SatFact T s OList.toFinset (.named (decodeSatNode OList T.concepts.length u)) := by
  dsimp only
  unfold SatIdxProp satOffNam satOffEq
  dsimp only
  set uLen := satU OList.length T.concepts.length P
  have h1 : ¬ (1 + uLen + u = 0) := by omega
  have h2 : ¬ (1 + uLen + u < 1 + uLen) := by omega
  have h3 : 1 + uLen + u < 1 + 2 * uLen := by omega
  simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]

theorem satIdxProp_eq (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    {u v : ℕ} (hu : u < satU OList.length T.concepts.length P)
    (hv : v < satU OList.length T.concepts.length P) :
    let U := satU OList.length T.concepts.length P
    SatIdxProp T s OList P (satOffEq U + u * U + v) ↔
      SatFact T s OList.toFinset
        (.eq (decodeSatNode OList T.concepts.length u)
          (decodeSatNode OList T.concepts.length v)) := by
  dsimp only
  unfold SatIdxProp satOffNam satOffEq satOffCon
  dsimp only
  set uLen := satU OList.length T.concepts.length P
  have hUpos : 0 < uLen := by omega
  have hq : u * uLen + v < uLen * uLen := by nlinarith
  have h1 : ¬ (1 + 2 * uLen + u * uLen + v = 0) := by omega
  have h2 : ¬ (1 + 2 * uLen + u * uLen + v < 1 + uLen) := by omega
  have h3 : ¬ (1 + 2 * uLen + u * uLen + v < 1 + 2 * uLen) := by omega
  have h4 : 1 + 2 * uLen + u * uLen + v < 1 + 2 * uLen + uLen * uLen := by omega
  have hsub : 1 + 2 * uLen + u * uLen + v - (1 + 2 * uLen) = u * uLen + v := by omega
  have hdiv : (u * uLen + v) / uLen = u := by
    rw [Nat.mul_comm u uLen, Nat.mul_add_div hUpos, Nat.div_eq_of_lt hv, Nat.add_zero]
  have hmod : (u * uLen + v) % uLen = v := by
    rw [Nat.mul_comm u uLen, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  simp only [h1, h2, h3, h4, ↓reduceIte, hsub, hdiv, hmod]

theorem satIdxProp_con (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    {i : Fin T.concepts.length} {u : ℕ}
    (hu : u < satU OList.length T.concepts.length P) :
    let U := satU OList.length T.concepts.length P
    SatIdxProp T s OList P (satOffCon U + i.1 * U + u) ↔
      SatFact T s OList.toFinset (.concept i (decodeSatNode OList T.concepts.length u)) := by
  dsimp only
  unfold SatIdxProp satOffNam satOffEq satOffCon satOffRol
  dsimp only
  set uLen := satU OList.length T.concepts.length P
  have hUpos : 0 < uLen := by omega
  have hq : i.1 * uLen + u < T.concepts.length * uLen := by nlinarith [i.2]
  have h1 : ¬ (1 + 2 * uLen + uLen * uLen + i.1 * uLen + u = 0) := by omega
  have h2 : ¬ (1 + 2 * uLen + uLen * uLen + i.1 * uLen + u < 1 + uLen) := by omega
  have h3 : ¬ (1 + 2 * uLen + uLen * uLen + i.1 * uLen + u < 1 + 2 * uLen) := by omega
  have h4 : ¬ (1 + 2 * uLen + uLen * uLen + i.1 * uLen + u < 1 + 2 * uLen + uLen * uLen) := by
    omega
  have h5 : 1 + 2 * uLen + uLen * uLen + i.1 * uLen + u <
      1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen := by omega
  have hsub : 1 + 2 * uLen + uLen * uLen + i.1 * uLen + u - (1 + 2 * uLen + uLen * uLen) =
      i.1 * uLen + u := by omega
  have hdiv : (i.1 * uLen + u) / uLen = i.1 := by
    rw [Nat.mul_comm i.1 uLen, Nat.mul_add_div hUpos, Nat.div_eq_of_lt hu, Nat.add_zero]
  have hmod : (i.1 * uLen + u) % uLen = u := by
    rw [Nat.mul_comm i.1 uLen, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  simp only [h1, h2, h3, h4, h5, ↓reduceIte, hsub, hdiv, hmod, i.2, exists_true_left]

theorem satIdxProp_rol (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    {j : Fin T.roles.length} {u v : ℕ}
    (hu : u < satU OList.length T.concepts.length P)
    (hv : v < satU OList.length T.concepts.length P) :
    let U := satU OList.length T.concepts.length P
    SatIdxProp T s OList P (satOffRol U T.concepts.length + (j.1 * U + u) * U + v) ↔
      SatFact T s OList.toFinset
        (.role j (decodeSatNode OList T.concepts.length u)
          (decodeSatNode OList T.concepts.length v)) := by
  dsimp only
  unfold SatIdxProp satOffNam satOffEq satOffCon satOffRol satOffRls
  dsimp only
  set uLen := satU OList.length T.concepts.length P
  have hUpos : 0 < uLen := by omega
  have hUUpos : 0 < uLen * uLen := Nat.mul_pos hUpos hUpos
  have hrem : u * uLen + v < uLen * uLen := by nlinarith
  have hq : (j.1 * uLen + u) * uLen + v < T.roles.length * uLen * uLen := by nlinarith [j.2]
  have h1 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      (j.1 * uLen + u) * uLen + v = 0) := by omega
  have h2 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      (j.1 * uLen + u) * uLen + v < 1 + uLen) := by omega
  have h3 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      (j.1 * uLen + u) * uLen + v < 1 + 2 * uLen) := by omega
  have h4 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      (j.1 * uLen + u) * uLen + v < 1 + 2 * uLen + uLen * uLen) := by omega
  have h5 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      (j.1 * uLen + u) * uLen + v < 1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen) := by
    omega
  have h6 : 1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      (j.1 * uLen + u) * uLen + v <
      1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen + T.roles.length * uLen * uLen := by
    omega
  have hsub : 1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      (j.1 * uLen + u) * uLen + v -
      (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen) =
      (j.1 * uLen + u) * uLen + v := by omega
  have hsplit : (j.1 * uLen + u) * uLen + v = uLen * uLen * j.1 + (u * uLen + v) := by ring
  have hd1 : ((j.1 * uLen + u) * uLen + v) / (uLen * uLen) = j.1 := by
    rw [hsplit, Nat.mul_add_div hUUpos, Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hm1 : ((j.1 * uLen + u) * uLen + v) % (uLen * uLen) = u * uLen + v := by
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  have hd2 : (u * uLen + v) / uLen = u := by
    rw [Nat.mul_comm u uLen, Nat.mul_add_div hUpos, Nat.div_eq_of_lt hv, Nat.add_zero]
  have hm2 : ((j.1 * uLen + u) * uLen + v) % uLen = v := by
    rw [Nat.mul_comm (j.1 * uLen + u) uLen, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, hsub, hd1, hm1, hd2, hm2, j.2,
    exists_true_left]

theorem satIdxProp_rls (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    {R u v : ℕ} (hu : u < satU OList.length T.concepts.length P)
    (hv : v < satU OList.length T.concepts.length P) :
    let U := satU OList.length T.concepts.length P
    SatIdxProp T s OList P
        (satOffRls U T.concepts.length T.roles.length + (R * U + u) * U + v) ↔
      SatFact T s OList.toFinset
        (.roles (maskToFinset T.roles.length R)
          (decodeSatNode OList T.concepts.length u) (decodeSatNode OList T.concepts.length v)) := by
  dsimp only
  unfold SatIdxProp satOffNam satOffEq satOffCon satOffRol satOffRls
  dsimp only
  set uLen := satU OList.length T.concepts.length P
  have hUpos : 0 < uLen := by omega
  have hUUpos : 0 < uLen * uLen := Nat.mul_pos hUpos hUpos
  have hrem : u * uLen + v < uLen * uLen := by nlinarith
  have h1 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      T.roles.length * uLen * uLen + (R * uLen + u) * uLen + v = 0) := by omega
  have h2 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      T.roles.length * uLen * uLen + (R * uLen + u) * uLen + v < 1 + uLen) := by omega
  have h3 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      T.roles.length * uLen * uLen + (R * uLen + u) * uLen + v < 1 + 2 * uLen) := by omega
  have h4 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      T.roles.length * uLen * uLen + (R * uLen + u) * uLen + v <
      1 + 2 * uLen + uLen * uLen) := by omega
  have h5 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      T.roles.length * uLen * uLen + (R * uLen + u) * uLen + v <
      1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen) := by omega
  have h6 : ¬ (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      T.roles.length * uLen * uLen + (R * uLen + u) * uLen + v <
      1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      T.roles.length * uLen * uLen) := by omega
  have hsub : 1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      T.roles.length * uLen * uLen + (R * uLen + u) * uLen + v -
      (1 + 2 * uLen + uLen * uLen + T.concepts.length * uLen +
      T.roles.length * uLen * uLen) = (R * uLen + u) * uLen + v := by omega
  have hsplit : (R * uLen + u) * uLen + v = uLen * uLen * R + (u * uLen + v) := by ring
  have hd1 : ((R * uLen + u) * uLen + v) / (uLen * uLen) = R := by
    rw [hsplit, Nat.mul_add_div hUUpos, Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hm1 : ((R * uLen + u) * uLen + v) % (uLen * uLen) = u * uLen + v := by
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  have hd2 : (u * uLen + v) / uLen = u := by
    rw [Nat.mul_comm u uLen, Nat.mul_add_div hUpos, Nat.div_eq_of_lt hv, Nat.add_zero]
  have hm2 : ((R * uLen + u) * uLen + v) % uLen = v := by
    rw [Nat.mul_comm (R * uLen + u) uLen, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, hsub, hd1, hm1, hd2, hm2]

theorem decodeSatNode_def (OList : List ℕ) (m u : ℕ) :
    decodeSatNode OList m u = (
  if u < OList.length then .ind (OList.getD u 0)
  else .anon (maskToFinset m (u - OList.length))
) := rfl

theorem encodeSatNode_eq1 {m : ℕ} (OList : List ℕ) (a : ℕ) :
    encodeSatNode OList (SatNode.ind (m := m) a) = (List.idxOf? a OList).getD 0 := rfl

theorem encodeSatNode_eq2 {m : ℕ} (OList : List ℕ) (X : Finset (Fin m)) :
    encodeSatNode OList (SatNode.anon X) = OList.length + finsetToMask X := rfl

theorem satClosureB_def (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ) :
    satClosureB T s OList P = (
  let invTbl := satInvTbl T
  let supTbl := satSupTbl T P
  let invMaskTbl := satInvMaskTbl T P
  let V := satTotalBits OList.length T.concepts.length T.roles.length P
  boolFixpoint V (satStepB T s OList P invTbl supTbl invMaskTbl)
) := rfl

theorem satGetAct_def (st : List Bool) (u : ℕ) :
    satGetAct st u = st.getD (satOffAct + u) false := rfl

theorem satGetBot_def (st : List Bool) : satGetBot st = st.getD 0 false := rfl

theorem satGetCon_def (U : ℕ) (st : List Bool) (i u : ℕ) :
    satGetCon U st i u = st.getD (satOffCon U + i * U + u) false := rfl

theorem satGetEq_def (U : ℕ) (st : List Bool) (u v : ℕ) :
    satGetEq U st u v = st.getD (satOffEq U + u * U + v) false := rfl

theorem satGetNam_def (U : ℕ) (st : List Bool) (u : ℕ) :
    satGetNam U st u = st.getD (satOffNam U + u) false := rfl

theorem satGetRls_def (U m n : ℕ) (st : List Bool) (R u v : ℕ) :
    satGetRls U m n st R u v = st.getD (satOffRls U m n + (R * U + u) * U + v) false := rfl

theorem satGetRol_def (U m : ℕ) (st : List Bool) (j u v : ℕ) :
    satGetRol U m st j u v = st.getD (satOffRol U m + (j * U + u) * U + v) false := rfl

theorem satInvTbl_def (T : HornALCHOIQTBox) :
    satInvTbl T = (List.range T.roles.length).map (invFinN T) := rfl

theorem satOffAct_def : satOffAct = 1 := rfl

theorem satOffCon_def (U : ℕ) : satOffCon U = 1 + 2 * U + U * U := rfl

theorem satOffEq_def (U : ℕ) : satOffEq U = 1 + 2 * U := rfl

theorem satOffNam_def (U : ℕ) : satOffNam U = 1 + U := rfl

theorem satOffRls_def (U m n : ℕ) : satOffRls U m n = 1 + 2 * U + U * U + m * U + n * U * U := rfl

theorem satOffRol_def (U m : ℕ) : satOffRol U m = 1 + 2 * U + U * U + m * U := rfl

theorem satStepAct_def (T : HornALCHOIQTBox) (OList : List ℕ) (P : ℕ) (st : List Bool) (u : ℕ) :
    satStepAct T OList P st u = (
  let m := T.concepts.length; let n := T.roles.length
  let twoN := satTwoN n P; let U := satU OList.length m P
  decide (u < OList.length) ||
  (List.range twoN).any fun R => (List.range U).any fun v => satGetRls U m n st R v u
) := rfl

theorem satStepBot_def (T : HornALCHOIQTBox) (OList : List ℕ) (P : ℕ) (st : List Bool) :
    satStepBot T OList P st = (
  let U := satU OList.length T.concepts.length P
  T.axioms.any fun ax => match ax with
    | .conj lhs none =>
      (List.range U).any fun u =>
        satGetAct st u &&
        lhs.all fun c => match T.concepts.idxOf? c with
          | some ic => satGetCon U st ic u
          | none => true
    | _ => false
) := rfl

theorem satStepCon_def (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ)
    (invTbl : List ℕ) (st : List Bool) (i u : ℕ) :
    satStepCon T s OList P invTbl st i u = (
  let m := T.concepts.length; let n := T.roles.length
  let twoM := satTwoM m P; let twoN := satTwoN n P; let U := satU OList.length m P
  (decide (u < OList.length) &&
    s.contains ⟨conceptPred (T.concepts.getD i 0), [OList.getD u 0]⟩) ||
  (decide (OList.length ≤ u) && maskBit (u - OList.length) i &&
    (List.range n).any fun j => (List.range U).any fun v => satGetRol U m st j v u) ||
  (List.range U).any (fun v => satGetCon U st i v && satGetEq U st v u) ||
  T.axioms.any fun ax => match ax with
    | .conj lhs (some d) =>
      match T.concepts.idxOf? d with
      | some id =>
        (i == id) && satGetAct st u &&
        lhs.all fun c => match T.concepts.idxOf? c with
          | some ic => satGetCon U st ic u
          | none => true
      | none => false
    | .exL r c d =>
      match T.roles.idxOf? r, T.concepts.idxOf? c, T.concepts.idxOf? d with
      | some jr, some ic, some id =>
        (i == id) &&
        (List.range U).any fun v => satGetRol U m st jr u v && satGetCon U st ic v
      | _, _, _ => false
    | .func c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        let invJr := invTbl.getD jr 0
        -- `ax_func_pull_concept`
        (satGetCon U st id u &&
          (List.range U).any fun x =>
            satGetCon U st ic x &&
            ((List.range twoN).any fun R => maskBit R invJr && satGetRls U m n st R u x) &&
            ((List.range twoN).any fun S => maskBit S jr &&
              (List.range twoM).any fun Z =>
                maskBit Z i && satGetRls U m n st S x (OList.length + Z) &&
                satGetCon U st id (OList.length + Z))) ||
        -- `ax_func_named_concept`
        (satGetCon U st id u && satGetNam U st u &&
          (List.range U).any fun x =>
            satGetCon U st ic x && satGetRol U m st jr x u &&
            (List.range twoN).any fun R => maskBit R jr &&
              (List.range twoM).any fun Z =>
                maskBit Z i && satGetRls U m n st R x (OList.length + Z) &&
                satGetCon U st id (OList.length + Z))
      | _, _, _ => false
    | .nomL a c =>
      match OList.idxOf? a, T.concepts.idxOf? c with
      | some ia, some ic => (i == ic) && (u == ia)
      | _, _ => false
    | _ => false
) := rfl

theorem satStepEq_def (T : HornALCHOIQTBox) (OList : List ℕ) (P : ℕ) (invTbl : List ℕ)
    (st : List Bool) (u v : ℕ) :
    satStepEq T OList P invTbl st u v = (
  let m := T.concepts.length; let n := T.roles.length
  let twoN := satTwoN n P; let U := satU OList.length m P
  satGetEq U st v u ||
  (List.range U).any (fun w => satGetEq U st u w && satGetEq U st w v) ||
  T.axioms.any fun ax => match ax with
    | .func c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        let invJr := invTbl.getD jr 0
        satGetCon U st id u && satGetCon U st id v && satGetNam U st v &&
        (List.range U).any fun x =>
          satGetCon U st ic x && satGetRol U m st jr x v &&
          (satGetRol U m st invJr u x ||
           (List.range twoN).any fun R => maskBit R invJr && satGetRls U m n st R u x)
      | _, _, _ => false
    | .nomR c a =>
      match T.concepts.idxOf? c, OList.idxOf? a with
      | some ic, some ia => (u == ia) && satGetCon U st ic v
      | _, _ => false
    | _ => false
) := rfl

theorem satStepNam_def (T : HornALCHOIQTBox) (OList : List ℕ) (P : ℕ) (invTbl : List ℕ)
    (st : List Bool) (u : ℕ) :
    satStepNam T OList P invTbl st u = (
  let m := T.concepts.length; let U := satU OList.length m P
  decide (u < OList.length) ||
  (List.range U).any (fun v => satGetNam U st v && satGetEq U st v u) ||
  T.axioms.any fun ax => match ax with
    | .func c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        satGetCon U st id u &&
        (List.range U).any fun x =>
          satGetRol U m st (invTbl.getD jr 0) u x &&
          satGetCon U st ic x && satGetNam U st x
      | _, _, _ => false
    | _ => false
) := rfl

theorem satStepRls_def (T : HornALCHOIQTBox) (OList : List ℕ) (P : ℕ)
    (invTbl supTbl invMaskTbl : List ℕ) (st : List Bool) (R u v : ℕ) :
    satStepRls T OList P invTbl supTbl invMaskTbl st R u v = (
  let m := T.concepts.length; let n := T.roles.length
  let twoM := satTwoM m P; let twoN := satTwoN n P; let U := satU OList.length m P
  (List.range n).any (fun j => (R == supTbl.getD j 0) && satGetRol U m st j u v) ||
  (satGetNam U st u &&
    (List.range twoN).any fun R0 =>
      (R == invMaskTbl.getD R0 0) && satGetRls U m n st R0 v u) ||
  (List.range U).any (fun u0 => satGetRls U m n st R u0 v && satGetEq U st u0 u) ||
  (List.range U).any (fun v0 => satGetRls U m n st R u v0 && satGetEq U st v0 v) ||
  T.axioms.any fun ax => match ax with
    | .exL r c d =>
      match T.roles.idxOf? r, T.concepts.idxOf? c, T.concepts.idxOf? d with
      | some jr, some ic, some id =>
        decide (OList.length ≤ v) && satGetCon U st ic u &&
        maskBit R (invTbl.getD jr 0) &&
        (List.range twoM).any fun Y =>
          (v == OList.length + min P (Y ||| min P (2 ^ id))) &&
          satGetRls U m n st R u (OList.length + Y)
      | _, _, _ => false
    | .func c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        let invJr := invTbl.getD jr 0
        -- `ax_func_merge`
        (decide (OList.length ≤ v) && satGetCon U st ic u &&
          (List.range twoN).any fun R1 => maskBit R1 jr &&
            (List.range twoN).any fun R2 => maskBit R2 jr && (R == min P (R1 ||| R2)) &&
              (List.range twoM).any fun Y =>
                satGetRls U m n st R1 u (OList.length + Y) &&
                satGetCon U st id (OList.length + Y) &&
                (List.range twoM).any fun Z =>
                  (v == OList.length + min P (Y ||| Z)) &&
                  satGetRls U m n st R2 u (OList.length + Z) &&
                  satGetCon U st id (OList.length + Z)) ||
        -- `ax_func_pull_roles`
        (satGetCon U st ic v && satGetCon U st id u &&
          (List.range twoN).any fun R1 => maskBit R1 invJr &&
            satGetRls U m n st R1 u v &&
            (List.range twoN).any fun S => maskBit S jr &&
              (R == min P (R1 ||| invMaskTbl.getD S 0)) &&
              (List.range twoM).any fun Z =>
                satGetRls U m n st S v (OList.length + Z) &&
                satGetCon U st id (OList.length + Z))
      | _, _, _ => false
    | _ => false
) := rfl

theorem satStepRol_def (T : HornALCHOIQTBox) (s : State) (OList : List ℕ) (P : ℕ) (st : List Bool)
    (j u v : ℕ) :
    satStepRol T s OList P st j u v = (
  let m := T.concepts.length; let n := T.roles.length
  let twoM := satTwoM m P; let twoN := satTwoN n P; let U := satU OList.length m P
  (decide (u < OList.length) && decide (v < OList.length) &&
    s.contains ⟨rolePred (T.roles.getD j 0), [OList.getD u 0, OList.getD v 0]⟩) ||
  (List.range twoN).any (fun R => maskBit R j && satGetRls U m n st R u v) ||
  T.axioms.any fun ax => match ax with
    | .exR c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        (j == jr) && (v == OList.length + min P (2 ^ id)) && satGetCon U st ic u
      | _, _, _ => false
    | .func c r d =>
      match T.concepts.idxOf? c, T.roles.idxOf? r, T.concepts.idxOf? d with
      | some ic, some jr, some id =>
        satGetCon U st ic u && satGetRol U m st jr u v &&
        satGetCon U st id v && satGetNam U st v &&
        (List.range twoN).any fun R =>
          maskBit R jr && maskBit R j &&
          (List.range twoM).any fun Z =>
            satGetRls U m n st R u (OList.length + Z) &&
            satGetCon U st id (OList.length + Z)
      | _, _, _ => false
    | _ => false
) := rfl

theorem satTotalBits_def (kO m n P : ℕ) :
    satTotalBits kO m n P = (
  let U := satU kO m P
  satOffRls U m n + satTwoN n P * U * U
) := rfl

theorem satTwoM_def (m P : ℕ) : satTwoM m P = min P (2 ^ m) := rfl

theorem satTwoN_def (n P : ℕ) : satTwoN n P = min P (2 ^ n) := rfl

theorem satU_def (kO m P : ℕ) : satU kO m P = kO + satTwoM m P := rfl

end Papers.arxiv_2203_09361
