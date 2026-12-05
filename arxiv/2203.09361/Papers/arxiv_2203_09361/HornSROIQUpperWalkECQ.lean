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

public import Papers.arxiv_2203_09361.HornSROIQUpperEval
public import Papers.arxiv_2203_09361.HornSROIQUpperParse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Step ECQ AST Walkers for Free-Variable Checking and UCQ Extraction

Provides polynomial-time worklist walkers over serialized epistemic conjunctive queries (`ECQ`):
- `ecqFreeVarsSubB`: checks `φ.freeVars ⊆ allowed.toFinset` in polynomial time.
- `ecqExtractUCQsB`: extracts all UCQs occurring in `φ` in polynomial time.
Also exports `ECQ.evalSet_list` and the poly-time duplicate-free checker `listNodupB`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Helper Lemmas -/

theorem ECQ.evalSet_list (O : Finset ℕ) (s : State) (T : TBox) (θ : ℕ → ℕ) (φ : ECQ) :
    φ.evalSet O { a | a ∈ s } T θ ↔ φ.eval O s T θ := by
  induction φ generalizing θ with
  | atom a => rfl
  | ucq q fv => exact entailsUCQSet_list s T θ q
  | not φ ih => exact not_congr (ih θ)
  | and φ ψ ih1 ih2 => exact and_congr (ih1 θ) (ih2 θ)
  | ex v φ ih => exact exists_congr fun o => and_congr_right fun _ => ih (Function.update θ v o)

/-- Boolean duplicate-free check on `List ℕ`. -/
@[expose]
def listNodupB (l : List ℕ) : Bool :=
  (dedupList l).length == l.length

private lemma dedupList_length_le {α : Type*} [DecidableEq α] (l : List α) :
    (dedupList l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupList_eq1]
  | cons x xs ih =>
    simp only [dedupList_eq2]
    split_ifs <;> simp <;> omega

theorem listNodupB_iff (l : List ℕ) : listNodupB l = true ↔ l.Nodup := by
  unfold listNodupB
  rw [beq_iff_eq]
  induction l with
  | nil => simp [dedupList_eq1]
  | cons x xs ih =>
    simp only [dedupList_eq2, List.nodup_cons]
    split_ifs with hx
    · constructor
      · intro h
        have hle := dedupList_length_le xs
        simp only [List.length_cons] at h
        omega
      · rintro ⟨hnot, _⟩; exact absurd hx hnot
    · simp only [List.length_cons, Nat.add_right_cancel_iff]
      exact ⟨fun h => ⟨hx, ih.mp h⟩, fun h => ih.mpr h.2⟩

theorem poly_listNodupB : ComputableInPolyTime listNodupB (encList encNat) encBool :=
  ComputableInPolyTime.beq
    ((ComputableInPolyTime.length_list encNat).comp poly_dedupList_nat)
    (ComputableInPolyTime.length_list encNat)

/-! ### Linear-Step ECQ Free-Variable Checker -/

/-- Check whether a serialized `Term` either is a constant or has its variable in `allowedBits`. -/
@[expose]
def termVarInBits (allowedBits : List (List Bool)) (tb : List Bool) : Bool :=
  if tb.getD 0 false then true else allowedBits.contains (tb.drop 1)

private lemma termVarInBits_iff (allowed : List ℕ) (t : Term) :
    termVarInBits (allowed.map encNat) (encTerm t) = true ↔ t.vars ⊆ allowed.toFinset := by
  cases t with
  | const c =>
    change termVarInBits (allowed.map encNat) (true :: encNat c) = true ↔ _
    simp [termVarInBits, Term.vars_eq2]
  | var v =>
    change termVarInBits (allowed.map encNat) (false :: encNat v) = true ↔ _
    simp only [termVarInBits, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, List.contains_iff_mem, List.mem_map,
      Term.vars_eq1, Finset.singleton_subset_iff, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, h⟩; rwa [encNat.injective h] at hx
    · intro h; exact ⟨v, h, rfl⟩

/-- One worklist step checking `φ.freeVars ⊆ allowed`. -/
@[expose]
def ecqFreeVarsStep (st : Bool × List (List (List Bool) × List Bool)) :
    Bool × List (List (List Bool) × List Bool) :=
  match st.2 with
  | [] => st
  | (allowedBits, fb) :: rest =>
    let hd3 := fb.take 3
    let body := fb.drop 3
    if hd3 == [false, false, false] then
      let ok := (splitFrames (dropFrame body)).all (termVarInBits allowedBits)
      (st.1 && ok, rest)
    else if hd3 == [false, false, true] then
      let ok := (splitFrames (dropFrame body)).all (fun vb => allowedBits.contains vb)
      (st.1 && ok, rest)
    else if hd3 == [false, true, false] then
      (st.1, (allowedBits, body) :: rest)
    else if hd3 == [false, true, true] then
      (st.1, (allowedBits, unframe body) :: (allowedBits, dropFrame body) :: rest)
    else if hd3 == [true, false, false] then
      (st.1, (unframe body :: allowedBits, dropFrame body) :: rest)
    else (false, rest)

/-- Check in polynomial time whether `φ.freeVars ⊆ allowed.toFinset`. -/
@[expose]
def ecqFreeVarsSubB (allowed : List ℕ) (φ : ECQ) : Bool :=
  (ecqFreeVarsStep^[(encECQ φ).length] (true, [(allowed.map encNat, encECQ φ)])).1

private lemma encList_map_bits' {α : Type} (e : α ↪ List Bool) (l : List α) :
    encList e l = encList encBits (l.map e) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [encList_cons, ih]

private lemma ecqFreeVarsStep_nil (b : Bool) (n : ℕ) :
    ecqFreeVarsStep^[n] (b, []) = (b, []) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; simpa [ecqFreeVarsStep] using ih

private lemma ecqFreeVarsStep_spec (B : ℕ) (φ : ECQ) (hφB : (encECQ φ).length ≤ B)
    (allowed : List ℕ) (hAB : ∀ v ∈ allowed, (encNat v).length ≤ B)
    (b : Bool) (rest : List (List (List Bool) × List Bool)) :
    ecqFreeVarsStep^[ecqSize φ] (b, (allowed.map encNat, encECQ φ) :: rest) =
      (b && decide (φ.freeVars ⊆ allowed.toFinset), rest) ∧
    ∀ j ≤ ecqSize φ,
      let st := ecqFreeVarsStep^[j] (b, (allowed.map encNat, encECQ φ) :: rest)
      st.2.length ≤ rest.length + ecqSize φ ∧
      ∀ item ∈ st.2, item ∈ rest ∨
        (item.1.length ≤ allowed.length + ecqSize φ ∧
         (∀ bs ∈ item.1, bs.length ≤ B) ∧
         item.2.length ≤ B) := by
  induction φ generalizing allowed b rest with
  | atom a =>
    have ha : encECQ (.atom a) = false :: false :: false :: encAtom a := rfl
    have hstep : ecqFreeVarsStep (b, (allowed.map encNat, encECQ (.atom a)) :: rest) =
        (b && decide ((ECQ.atom a).freeVars ⊆ allowed.toFinset), rest) := by
      rw [ha]
      simp only [ecqFreeVarsStep, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, beq_self_eq_true, ↓reduceIte]
      have hd : dropFrame (encAtom a) = encList encBits (a.args.map encTerm) := by
        rw [show dropFrame (encAtom a) = encList encTerm a.args from dropFrame_frame_append _ _]
        exact encList_map_bits' encTerm a.args
      rw [hd, splitFrames_encList]
      congr 2
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
      simp only [ECQ.freeVars_eq1]
      constructor
      · intro h v hv
        rw [Atom.mem_vars_iff] at hv
        have htv := h (encTerm (.var v)) (List.mem_map_of_mem hv)
        exact (termVarInBits_iff allowed (.var v)).mp htv (by simp [Term.vars_eq1])
      · intro h bs hbs
        rcases List.mem_map.mp hbs with ⟨t, ht, rfl⟩
        rw [termVarInBits_iff]
        intro v hv
        cases t with
        | const c => simp [Term.vars_eq2] at hv
        | var w =>
          simp only [Term.vars_eq1, Finset.mem_singleton] at hv
          subst hv
          exact h ((Atom.mem_vars_iff a v).mpr ht)
    refine ⟨by
      simpa [ecqSize_eq1, ecqSize_eq2, ecqSize_eq3, ecqSize_eq4,
      ecqSize_eq5] using hstep, fun j hj => ?_⟩
    simp only [ecqSize_eq1] at hj
    interval_cases j
    · refine ⟨by
      simp [ecqSize_eq1], fun item hitem => ?_⟩
      rcases List.mem_cons.mp hitem with rfl | hr
      · exact Or.inr ⟨by
        simp [ecqSize_eq1], fun bs hbs => by
          rcases List.mem_map.mp hbs with ⟨v, hv, rfl⟩; exact hAB v hv, hφB⟩
      · exact Or.inl hr
    · rw [Function.iterate_one, hstep]
      exact ⟨by
        simp [ecqSize_eq1], fun _ hr => Or.inl hr⟩
  | ucq q fv =>
    have hu : encECQ (.ucq q fv) =
        false :: false :: true :: (frame (encUCQ q) ++ encList encNat fv) := rfl
    have hstep : ecqFreeVarsStep (b, (allowed.map encNat, encECQ (.ucq q fv)) :: rest) =
        (b && decide ((ECQ.ucq q fv).freeVars ⊆ allowed.toFinset), rest) := by
      rw [hu]
      simp only [ecqFreeVarsStep, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, dropFrame_frame_append,
        encList_map_bits' encNat fv, splitFrames_encList]
      have hne : ([false, false, true] == [false, false, false]) = false := by decide
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      congr 2
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
      simp only [ECQ.freeVars_eq2]
      constructor
      · intro h v hv
        rw [List.mem_toFinset] at hv ⊢
        have hmem := List.contains_iff_mem.mp (h (encNat v) (List.mem_map_of_mem hv))
        rcases List.mem_map.mp hmem with ⟨w, hw, heq⟩
        rwa [encNat.injective heq] at hw
      · intro h bs hbs
        rcases List.mem_map.mp hbs with ⟨v, hv, rfl⟩
        rw [List.contains_iff_mem, List.mem_map]
        exact ⟨v, List.mem_toFinset.mp (h (List.mem_toFinset.mpr hv)), rfl⟩
    refine ⟨by
      simpa [ecqSize_eq1, ecqSize_eq2, ecqSize_eq3, ecqSize_eq4,
      ecqSize_eq5] using hstep, fun j hj => ?_⟩
    simp only [ecqSize_eq2] at hj
    interval_cases j
    · refine ⟨by
      simp [ecqSize_eq2], fun item hitem => ?_⟩
      rcases List.mem_cons.mp hitem with rfl | hr
      · exact Or.inr ⟨by
        simp [ecqSize_eq2], fun bs hbs => by
          rcases List.mem_map.mp hbs with ⟨v, hv, rfl⟩; exact hAB v hv, hφB⟩
      · exact Or.inl hr
    · rw [Function.iterate_one, hstep]
      exact ⟨by
        simp [ecqSize_eq2], fun _ hr => Or.inl hr⟩
  | not φ ih =>
    have hφB' : (encECQ φ).length ≤ B := by
      have : (encECQ (.not φ)).length = (encECQ φ).length + 3 := by
        simp [encECQ_def, mkEnc_def, serializeECQ_eq3]
      omega
    have hstep : ecqFreeVarsStep (b, (allowed.map encNat, encECQ (.not φ)) :: rest) =
        (b, (allowed.map encNat, encECQ φ) :: rest) := by
      change ecqFreeVarsStep
        (b, (allowed.map encNat, false :: true :: false :: encECQ φ) :: rest) = _
      simp [ecqFreeVarsStep]
    obtain ⟨heq, htr⟩ := ih hφB' allowed hAB b rest
    refine ⟨?_, ?_⟩
    · simp only [ecqSize_eq3]
      rw [Function.iterate_succ_apply, hstep, heq]
      congr 2
    · intro j hj
      cases j with
      | zero =>
        refine ⟨by
          simp [ecqSize_eq3], fun item hitem => ?_⟩
        rcases List.mem_cons.mp hitem with rfl | hr
        · exact Or.inr ⟨by
          simp [ecqSize_eq3], fun bs hbs => by
            rcases List.mem_map.mp hbs with ⟨v, hv, rfl⟩; exact hAB v hv, hφB⟩
        · exact Or.inl hr
      | succ j' =>
        rw [Function.iterate_succ_apply, hstep]
        obtain ⟨hlen, hitems⟩ := htr j' (by
          simp [ecqSize_eq3] at hj; omega)
        refine ⟨by
          simp [ecqSize_eq3]; omega, fun item hitem => ?_⟩
        rcases hitems item hitem with hr | ⟨hl, hbs, hb2⟩
        · exact Or.inl hr
        · exact Or.inr ⟨by
          simp [ecqSize_eq3]; omega, hbs, hb2⟩
  | and φ ψ ih1 ih2 =>
    have hlenAnd : (encECQ (.and φ ψ)).length =
        2 * (encECQ φ).length + 1 + (encECQ ψ).length + 3 := by
      have h1 : encECQ (.and φ ψ) =
          false :: true :: true :: (frame (encECQ φ) ++ encECQ ψ) := rfl
      rw [h1]; simp [length_frame]
    have hφB' : (encECQ φ).length ≤ B := by omega
    have hψB' : (encECQ ψ).length ≤ B := by omega
    have hstep : ecqFreeVarsStep (b, (allowed.map encNat, encECQ (.and φ ψ)) :: rest) =
        (b, (allowed.map encNat, encECQ φ) :: (allowed.map encNat, encECQ ψ) :: rest) := by
      change ecqFreeVarsStep (b, (allowed.map encNat,
        false :: true :: true :: (frame (encECQ φ) ++ encECQ ψ)) :: rest) = _
      simp [ecqFreeVarsStep, unframe_frame_append, dropFrame_frame_append]
    obtain ⟨heq1, htr1⟩ := ih1 hφB' allowed hAB b ((allowed.map encNat, encECQ ψ) :: rest)
    obtain ⟨heq2, htr2⟩ := ih2 hψB' allowed hAB
      (b && decide (φ.freeVars ⊆ allowed.toFinset)) rest
    refine ⟨?_, ?_⟩
    · simp only [ecqSize_eq5]
      rw [show ecqSize φ + ecqSize ψ + 1 = ecqSize ψ + (ecqSize φ + 1) by omega,
        Function.iterate_add_apply, Function.iterate_succ_apply, hstep, heq1, heq2, Bool.and_assoc]
      congr 2
      rw [Bool.eq_iff_iff]
      simp [ECQ.freeVars_eq4, Finset.union_subset_iff]
    · intro j hj
      cases j with
      | zero =>
        refine ⟨by
          simp [ecqSize_eq5], fun item hitem => ?_⟩
        rcases List.mem_cons.mp hitem with rfl | hr
        · exact Or.inr ⟨by
          simp [ecqSize_eq5], fun bs hbs => by
            rcases List.mem_map.mp hbs with ⟨v, hv, rfl⟩; exact hAB v hv, hφB⟩
        · exact Or.inl hr
      | succ j' =>
        by_cases hj' : j' ≤ ecqSize φ
        · rw [Function.iterate_succ_apply, hstep]
          obtain ⟨hlen, hitems⟩ := htr1 j' hj'
          refine ⟨by
            simp [ecqSize_eq5] at hlen ⊢; omega, fun item hitem => ?_⟩
          rcases hitems item hitem with hcons | ⟨hl, hbs, hb2⟩
          · rcases List.mem_cons.mp hcons with rfl | hr
            · exact Or.inr ⟨by
              simp [ecqSize_eq5], fun bs hbs => by
                rcases List.mem_map.mp hbs with ⟨v, hv, rfl⟩; exact hAB v hv, hψB'⟩
            · exact Or.inl hr
          · exact Or.inr ⟨by
            simp [ecqSize_eq5]; omega, hbs, hb2⟩
        · have hj2 : j' + 1 = (j' - ecqSize φ) + (ecqSize φ + 1) := by omega
          rw [hj2, Function.iterate_add_apply, Function.iterate_succ_apply, hstep, heq1]
          obtain ⟨hlen, hitems⟩ := htr2 (j' - ecqSize φ) (by
            simp [ecqSize_eq5] at hj; omega)
          refine ⟨by
            simp [ecqSize_eq5] at hlen ⊢; omega, fun item hitem => ?_⟩
          rcases hitems item hitem with hr | ⟨hl, hbs, hb2⟩
          · exact Or.inl hr
          · exact Or.inr ⟨by
            simp [ecqSize_eq5]; omega, hbs, hb2⟩
  | ex v φ ih =>
    have hlenEx : (encECQ (.ex v φ)).length =
        2 * (encNat v).length + 1 + (encECQ φ).length + 3 := by
      have h1 : encECQ (.ex v φ) =
          true :: false :: false :: (frame (encNat v) ++ encECQ φ) := rfl
      rw [h1]; simp [length_frame]
    have hvB : (encNat v).length ≤ B := by omega
    have hφB' : (encECQ φ).length ≤ B := by omega
    have hAB' : ∀ w ∈ v :: allowed, (encNat w).length ≤ B := fun w hw => by
      rcases List.mem_cons.mp hw with rfl | h
      · exact hvB
      · exact hAB w h
    have hstep : ecqFreeVarsStep (b, (allowed.map encNat, encECQ (.ex v φ)) :: rest) =
        (b, ((v :: allowed).map encNat, encECQ φ) :: rest) := by
      change ecqFreeVarsStep (b, (allowed.map encNat,
        true :: false :: false :: (frame (encNat v) ++ encECQ φ)) :: rest) = _
      simp [ecqFreeVarsStep, unframe_frame_append, dropFrame_frame_append]
    obtain ⟨heq, htr⟩ := ih hφB' (v :: allowed) hAB' b rest
    refine ⟨?_, ?_⟩
    · simp only [ecqSize_eq4]
      rw [Function.iterate_succ_apply, hstep, heq]
      congr 2
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      simp only [ECQ.freeVars_eq5, List.toFinset_cons]
      constructor
      · intro h w hw
        rcases Finset.mem_erase.mp hw with ⟨hne, hwf⟩
        rcases Finset.mem_insert.mp (h hwf) with rfl | ha
        · exact absurd rfl hne
        · exact ha
      · intro h w hw
        by_cases hwv : w = v
        · exact hwv ▸ Finset.mem_insert_self v allowed.toFinset
        · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hwv, hw⟩))
    · intro j hj
      cases j with
      | zero =>
        refine ⟨by
          simp [ecqSize_eq4], fun item hitem => ?_⟩
        rcases List.mem_cons.mp hitem with rfl | hr
        · exact Or.inr ⟨by
          simp [ecqSize_eq4], fun bs hbs => by
            rcases List.mem_map.mp hbs with ⟨w, hw, rfl⟩; exact hAB w hw, hφB⟩
        · exact Or.inl hr
      | succ j' =>
        rw [Function.iterate_succ_apply, hstep]
        obtain ⟨hlen, hitems⟩ := htr j' (by
          simp [ecqSize_eq4] at hj; omega)
        refine ⟨by
          simp only [ecqSize_eq4]; omega, fun item hitem => ?_⟩
        rcases hitems item hitem with hr | ⟨hl, hbs, hb2⟩
        · exact Or.inl hr
        · exact Or.inr ⟨by
          simp only [ecqSize_eq4, List.length_cons] at hl ⊢; omega, hbs, hb2⟩

theorem ecqFreeVarsSubB_iff (allowed : List ℕ) (φ : ECQ) :
    ecqFreeVarsSubB allowed φ = true ↔ φ.freeVars ⊆ allowed.toFinset := by
  unfold ecqFreeVarsSubB
  let B := (encList encNat allowed).length + (encECQ φ).length
  have hAB : ∀ v ∈ allowed, (encNat v).length ≤ B := fun v hv => by
    have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) allowed v hv
    omega
  obtain ⟨heq, _⟩ := ecqFreeVarsStep_spec B φ (by omega) allowed hAB true []
  have hle : ecqSize φ ≤ (encECQ φ).length := ecqSize_le_encLen φ
  rw [show (encECQ φ).length = ((encECQ φ).length - ecqSize φ) + ecqSize φ by omega,
    Function.iterate_add_apply, heq, ecqFreeVarsStep_nil]
  simp

private theorem poly_termVarInBits :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => termVarInBits p.1 p.2)
      (encPair (encList encBits) encBits) encBool := by
  have hA := ComputableInPolyTime.fst (encList encBits) encBits
  have htb := ComputableInPolyTime.snd (encList encBits) encBits
  have hb0 := ComputableInPolyTime.bitsGetDWithInput htb (ComputableInPolyTime.const 0) false
  have hdrop := ComputableInPolyTime.bitsDropWithInput htb (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.ite hb0 (ComputableInPolyTime.const true)
    (poly_list_contains hA hdrop)

private theorem poly_ecqFreeVarsStep :
    ComputableInPolyTime ecqFreeVarsStep
      (encPair encBool (encList (encPair (encList encBits) encBits)))
      (encPair encBool (encList (encPair (encList encBits) encBits))) := by
  let eItem := encPair (encList encBits) encBits
  have hok := ComputableInPolyTime.fst encBool (encList eItem)
  have hstk := ComputableInPolyTime.snd encBool (encList eItem)
  have hisNil := ComputableInPolyTime.beq
    ((ComputableInPolyTime.length_list eItem).comp hstk) (ComputableInPolyTime.const 0)
  have hhd := (ComputableInPolyTime.headD (encA := eItem)
    (([] : List (List Bool)), ([] : List Bool))).comp hstk
  have htl := (ComputableInPolyTime.tail (encA := eItem)).comp hstk
  have hA := (ComputableInPolyTime.fst (encList encBits) encBits).comp hhd
  have hfb := (ComputableInPolyTime.snd (encList encBits) encBits).comp hhd
  have hhd3 := ComputableInPolyTime.bitsTakeWithInput hfb (ComputableInPolyTime.const 3)
  have hbody := ComputableInPolyTime.bitsDropWithInput hfb (ComputableInPolyTime.const 3)
  have htag0 := ComputableInPolyTime.beq hhd3
    (ComputableInPolyTime.const (encOut := encBits) [false, false, false])
  have htag1 := ComputableInPolyTime.beq hhd3
    (ComputableInPolyTime.const (encOut := encBits) [false, false, true])
  have htag2 := ComputableInPolyTime.beq hhd3
    (ComputableInPolyTime.const (encOut := encBits) [false, true, false])
  have htag3 := ComputableInPolyTime.beq hhd3
    (ComputableInPolyTime.const (encOut := encBits) [false, true, true])
  have htag4 := ComputableInPolyTime.beq hhd3
    (ComputableInPolyTime.const (encOut := encBits) [true, false, false])
  have hdrop := ComputableInPolyTime.dropFrame.comp hbody
  have hunf := ComputableInPolyTime.unframe.comp hbody
  have hframes := computableInPolyTime_splitFrames.comp hdrop
  have hbr0 := (ComputableInPolyTime.bool_and' hok
    (ComputableInPolyTime.allWith poly_termVarInBits hA hframes)).prod htl
  have hbr1 := (ComputableInPolyTime.bool_and' hok
    (ComputableInPolyTime.allWith
      (poly_list_contains (ComputableInPolyTime.fst (encList encBits) encBits)
        (ComputableInPolyTime.snd (encList encBits) encBits)) hA hframes)).prod htl
  have hbr2 := hok.prod ((ComputableInPolyTime.cons eItem).comp ((hA.prod hbody).prod htl))
  have hbr3 := hok.prod ((ComputableInPolyTime.cons eItem).comp
    ((hA.prod hunf).prod ((ComputableInPolyTime.cons eItem).comp ((hA.prod hdrop).prod htl))))
  have hbr4 := hok.prod ((ComputableInPolyTime.cons eItem).comp
    ((((ComputableInPolyTime.cons encBits).comp (hunf.prod hA)).prod hdrop).prod htl))
  have hbrErr := (ComputableInPolyTime.const (encOut := encBool) false).prod htl
  have hnonNil := ComputableInPolyTime.ite htag0 hbr0
    (ComputableInPolyTime.ite htag1 hbr1
      (ComputableInPolyTime.ite htag2 hbr2
        (ComputableInPolyTime.ite htag3 hbr3
          (ComputableInPolyTime.ite htag4 hbr4 hbrErr))))
  exact (ComputableInPolyTime.ite hisNil ComputableInPolyTime.id' hnonNil).of_enc_eq fun st => by
    congr 1; rcases st with ⟨b, stk⟩; cases stk with
    | nil => rfl
    | cons hd tl => rcases hd with ⟨A, fb⟩; rfl

theorem length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih => simp [encList_cons, length_frame]; omega

private lemma ecqFreeVarsStep_iterate_bound (p : List ℕ × ECQ) (i : ℕ) :
    ((encPair encBool (encList (encPair (encList encBits) encBits)))
      (ecqFreeVarsStep^[i] (true, [(p.1.map encNat, encECQ p.2)]))).length ≤
      30 * (((encPair (encList encNat) encECQ) p).length + 1) ^ 3 := by
  let eItem := encPair (encList encBits) encBits
  let eSt := encPair encBool (encList eItem)
  let eIn := encPair (encList encNat) encECQ
  change (eSt (ecqFreeVarsStep^[i] (true, [(p.1.map encNat, encECQ p.2)]))).length ≤
    30 * ((eIn p).length + 1) ^ 3
  set N := (eIn p).length
  have hN_A : (encList encNat p.1).length ≤ N := by
    simp only [N, eIn, length_encPair]; omega
  have hN_φ : (encECQ p.2).length ≤ N := by
    simp only [N, eIn, length_encPair]; omega
  have hAlen : p.1.length ≤ N := le_trans (length_le_encList encNat p.1) hN_A
  have hAB : ∀ v ∈ p.1, (encNat v).length ≤ N := fun v hv =>
    le_trans (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) p.1 v hv)
      hN_A
  obtain ⟨heq, htr⟩ := ecqFreeVarsStep_spec N p.2 hN_φ p.1 hAB true []
  set st := ecqFreeVarsStep^[i] (true, [(p.1.map encNat, encECQ p.2)])
  have hstB : st.2.length ≤ N ∧
      ∀ item ∈ st.2, item.1.length ≤ 2 * N ∧
        (∀ bs ∈ item.1, bs.length ≤ N) ∧ item.2.length ≤ N := by
    by_cases hi : i ≤ ecqSize p.2
    · obtain ⟨hl, hit⟩ := htr i hi
      have hsz := ecqSize_le_encLen p.2
      refine ⟨by dsimp only [st]; simp at hl; omega, fun item hitem => ?_⟩
      exact (hit item hitem).resolve_left (by simp) |>.imp_left (by omega)
    · have hstNil : st = (true && decide (p.2.freeVars ⊆ p.1.toFinset), []) := by
        dsimp only [st]
        rw [show i = (i - ecqSize p.2) + ecqSize p.2 by omega,
          Function.iterate_add_apply, heq, ecqFreeVarsStep_nil]
      rw [hstNil]; simp
  have hlistBits : ∀ (α : Type) (e : α ↪ List Bool) (l : List α) (M : ℕ),
      (∀ x ∈ l, (e x).length ≤ M) → (encList e l).length ≤ l.length * (2 * M + 1) := by
    intro α e l M hM
    induction l with
    | nil => simp [encList_nil]
    | cons x xs ih =>
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      have hx := hM x List.mem_cons_self
      have hxs := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
      have hmul : (xs.length + 1) * (2 * M + 1) = xs.length * (2 * M + 1) + (2 * M + 1) := by ring
      omega
  have hitemLen : ∀ item ∈ st.2, (eItem item).length ≤ 4 * N * (2 * N + 1) + N + 1 := by
    intro item hitem
    obtain ⟨h1, h2, h3⟩ := hstB.2 item hitem
    have hl1 := hlistBits (List Bool) encBits item.1 N (fun bs hbs => h2 bs hbs)
    have hmul : item.1.length * (2 * N + 1) ≤ (2 * N) * (2 * N + 1) :=
      Nat.mul_le_mul_right _ h1
    simp only [eItem, length_encPair]
    have hmul2 : 2 * (2 * N * (2 * N + 1)) = 4 * N * (2 * N + 1) := by ring
    have h2' : (encBits item.2).length ≤ N := h3
    omega
  have hstkLen := le_trans (hlistBits _ eItem st.2 _ hitemLen) (Nat.mul_le_mul_right _ hstB.1)
  have hbLen : (encBool st.1).length = 1 := by cases st.1 <;> rfl
  simp only [eSt, length_encPair, hbLen]
  have hpoly : 3 + N * (2 * (4 * N * (2 * N + 1) + N + 1) + 1) ≤ 30 * (N + 1) ^ 3 := by
    have h1 : 30 * (N + 1) ^ 3 = 30 * N ^ 3 + 90 * N ^ 2 + 90 * N + 30 := by ring
    have h2 : N * (2 * (4 * N * (2 * N + 1) + N + 1) + 1) =
        16 * N ^ 3 + 10 * N ^ 2 + 3 * N := by ring
    omega
  omega

theorem poly_ecqFreeVarsSubB :
    ComputableInPolyTime (fun p : List ℕ × ECQ => ecqFreeVarsSubB p.1 p.2)
      (encPair (encList encNat) encECQ) encBool := by
  unfold ecqFreeVarsSubB
  let eItem := encPair (encList encBits) encBits
  let eSt := encPair encBool (encList eItem)
  let eIn := encPair (encList encNat) encECQ
  have hA := ComputableInPolyTime.fst (encList encNat) encECQ
  have hφ := ComputableInPolyTime.snd (encList encNat) encECQ
  have hφBits : ComputableInPolyTime (fun p : List ℕ × ECQ => encECQ p.2) eIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encECQ) (encOut := encBits) fun _ => rfl).comp hφ
  have hABits : ComputableInPolyTime (fun p : List ℕ × ECQ => p.1.map encNat) eIn
      (encList encBits) :=
    ((ComputableInPolyTime.map (ComputableInPolyTime.of_eq (f := fun n : ℕ => encNat n)
      (encIn := encNat) (encOut := encBits) fun _ => rfl)).comp hA).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun p : List ℕ × ECQ => (true, [(p.1.map encNat, encECQ p.2)])) eIn eSt :=
    ((ComputableInPolyTime.const (encOut := encBool) true).prod
      ((ComputableInPolyTime.cons eItem).comp
        ((hABits.prod hφBits).prod
          (ComputableInPolyTime.const (encOut := encList eItem) [])))).of_enc_eq fun _ => rfl
  have hsteps := ComputableInPolyTime.length_bits.comp hφBits
  have hiter := ComputableInPolyTime.iterateWith (encIn := eIn) (encPar := encBool)
    (encState := eSt) (par := fun _ => false) (count := fun p => (encECQ p.2).length)
    (init := fun p => (true, [(p.1.map encNat, encECQ p.2)]))
    (step := fun _ st => ecqFreeVarsStep st)
    (ComputableInPolyTime.const (encOut := encBool) false) hsteps hinit
    (poly_ecqFreeVarsStep.comp (ComputableInPolyTime.snd encBool eSt))
    (bound := fun p => 30 * ((eIn p).length + 1) ^ 3)
    ⟨fun N => 30 * (N + 1) ^ 3, by fun_prop, fun _ => le_rfl⟩
    (fun p i _ => ecqFreeVarsStep_iterate_bound p i)
  exact ((ComputableInPolyTime.fst encBool (encList eItem)).comp hiter).of_enc_eq fun _ => rfl

/-! ### Linear-Step ECQ UCQ Extractor -/

/-- One worklist step extracting all serialized UCQs occurring inside an ECQ. -/
@[expose]
def ecqExtractUCQStep (st : List (List Bool) × List (List Bool)) :
    List (List Bool) × List (List Bool) :=
  match st.2 with
  | [] => st
  | fb :: rest =>
    let hd3 := fb.take 3
    let body := fb.drop 3
    if hd3 == [false, false, false] then
      (st.1, rest)
    else if hd3 == [false, false, true] then
      (unframe body :: st.1, rest)
    else if hd3 == [false, true, false] then
      (st.1, body :: rest)
    else if hd3 == [false, true, true] then
      (st.1, unframe body :: dropFrame body :: rest)
    else if hd3 == [true, false, false] then
      (st.1, dropFrame body :: rest)
    else (st.1, rest)

/-- Extract serialized UCQ bitstrings from an ECQ in polynomial time. -/
@[expose]
def ecqExtractUCQBitsB (φ : ECQ) : List (List Bool) :=
  (ecqExtractUCQStep^[(encECQ φ).length] ([], [encECQ φ])).1

/-- Extract all UCQs occurring in an ECQ in polynomial time. -/
@[expose]
def ecqExtractUCQsB (φ : ECQ) : List UCQ :=
  (ecqExtractUCQBitsB φ).map decodeUCQBits

private lemma ecqExtractUCQStep_nil (acc : List (List Bool)) (n : ℕ) :
    ecqExtractUCQStep^[n] (acc, []) = (acc, []) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; simpa [ecqExtractUCQStep] using ih

private lemma ecqExtractUCQStep_spec (B : ℕ) (φ : ECQ) (hφB : (encECQ φ).length ≤ B)
    (acc rest : List (List Bool)) :
    ecqExtractUCQStep^[ecqSize φ] (acc, encECQ φ :: rest) =
      ((φ.ucqs.map (fun p => encUCQ p.1)).reverse ++ acc, rest) ∧
    ∀ j ≤ ecqSize φ,
      let st := ecqExtractUCQStep^[j] (acc, encECQ φ :: rest)
      st.1.length ≤ acc.length + ecqSize φ ∧
      st.2.length ≤ rest.length + ecqSize φ ∧
      (∀ bs ∈ st.1, bs ∈ acc ∨ bs.length ≤ B) ∧
      (∀ bs ∈ st.2, bs ∈ rest ∨ bs.length ≤ B) := by
  induction φ generalizing acc rest with
  | atom a =>
    have hstep : ecqExtractUCQStep (acc, encECQ (.atom a) :: rest) = (acc, rest) := by
      change ecqExtractUCQStep (acc, (false :: false :: false :: encAtom a) :: rest) = _
      simp [ecqExtractUCQStep]
    refine ⟨by
      simpa [ecqSize_eq1, ecqSize_eq2, ecqSize_eq3, ecqSize_eq4, ecqSize_eq5, ECQ.ucqs_eq1,
      ECQ.ucqs_eq2, ECQ.ucqs_eq3, ECQ.ucqs_eq4, ECQ.ucqs_eq5] using hstep, fun j hj => ?_⟩
    simp only [ecqSize_eq1] at hj
    interval_cases j
    · refine ⟨by
      simp [ecqSize_eq1], by
          simp [ecqSize_eq1], fun _ h => Or.inl h, fun bs hbs => ?_⟩
      rcases List.mem_cons.mp hbs with rfl | hr
      · exact Or.inr hφB
      · exact Or.inl hr
    · rw [Function.iterate_one, hstep]
      exact ⟨by
        simp [ecqSize_eq1], by
          simp [ecqSize_eq1], fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | ucq q fv =>
    have hlenU : (encECQ (.ucq q fv)).length =
        2 * (encUCQ q).length + 1 + (encList encNat fv).length + 3 := by
      have h1 : encECQ (.ucq q fv) =
          false :: false :: true :: (frame (encUCQ q) ++ encList encNat fv) := rfl
      rw [h1]; simp [length_frame]
    have hqB : (encUCQ q).length ≤ B := by omega
    have hstep : ecqExtractUCQStep (acc, encECQ (.ucq q fv) :: rest) =
        (encUCQ q :: acc, rest) := by
      change ecqExtractUCQStep (acc,
        (false :: false :: true :: (frame (encUCQ q) ++ encList encNat fv)) :: rest) = _
      simp [ecqExtractUCQStep, unframe_frame_append]
    refine ⟨by
      simpa [ecqSize_eq1, ecqSize_eq2, ecqSize_eq3, ecqSize_eq4, ecqSize_eq5, ECQ.ucqs_eq1,
      ECQ.ucqs_eq2, ECQ.ucqs_eq3, ECQ.ucqs_eq4, ECQ.ucqs_eq5] using hstep, fun j hj => ?_⟩
    simp only [ecqSize_eq2] at hj
    interval_cases j
    · refine ⟨by
      simp [ecqSize_eq2], by
          simp [ecqSize_eq2], fun _ h => Or.inl h, fun bs hbs => ?_⟩
      rcases List.mem_cons.mp hbs with rfl | hr
      · exact Or.inr hφB
      · exact Or.inl hr
    · rw [Function.iterate_one, hstep]
      refine ⟨by
        simp [ecqSize_eq2], by
          simp [ecqSize_eq2], fun bs hbs => ?_, fun _ h => Or.inl h⟩
      rcases List.mem_cons.mp hbs with rfl | ha
      · exact Or.inr hqB
      · exact Or.inl ha
  | not φ ih =>
    have hφB' : (encECQ φ).length ≤ B := by
      have : (encECQ (.not φ)).length = (encECQ φ).length + 3 := by
        simp [encECQ_def, mkEnc_def, serializeECQ_eq3]
      omega
    have hstep : ecqExtractUCQStep (acc, encECQ (.not φ) :: rest) =
        (acc, encECQ φ :: rest) := by
      change ecqExtractUCQStep (acc, (false :: true :: false :: encECQ φ) :: rest) = _
      simp [ecqExtractUCQStep]
    obtain ⟨heq, htr⟩ := ih hφB' acc rest
    refine ⟨by
      simp only [ecqSize_eq3, ECQ.ucqs_eq3]
      rw [Function.iterate_succ_apply, hstep, heq], ?_⟩
    intro j hj
    cases j with
    | zero =>
      refine ⟨by
        simp [ecqSize_eq3], by simp [ecqSize_eq3],
        fun _ h => Or.inl h, fun bs hbs => ?_⟩
      rcases List.mem_cons.mp hbs with rfl | hr
      · exact Or.inr hφB
      · exact Or.inl hr
    | succ j' =>
      rw [Function.iterate_succ_apply, hstep]
      obtain ⟨h1, h2, h3, h4⟩ := htr j' (by
        simp [ecqSize_eq3] at hj; omega)
      exact ⟨by
        simp [ecqSize_eq3]; omega, by
          simp [ecqSize_eq3]; omega, h3, h4⟩
  | and φ ψ ih1 ih2 =>
    have hlenAnd : (encECQ (.and φ ψ)).length =
        2 * (encECQ φ).length + 1 + (encECQ ψ).length + 3 := by
      have h1 : encECQ (.and φ ψ) =
          false :: true :: true :: (frame (encECQ φ) ++ encECQ ψ) := rfl
      rw [h1]; simp [length_frame]
    have hφB' : (encECQ φ).length ≤ B := by omega
    have hψB' : (encECQ ψ).length ≤ B := by omega
    have hstep : ecqExtractUCQStep (acc, encECQ (.and φ ψ) :: rest) =
        (acc, encECQ φ :: encECQ ψ :: rest) := by
      change ecqExtractUCQStep (acc,
        (false :: true :: true :: (frame (encECQ φ) ++ encECQ ψ)) :: rest) = _
      simp [ecqExtractUCQStep, unframe_frame_append, dropFrame_frame_append]
    obtain ⟨heq1, htr1⟩ := ih1 hφB' acc (encECQ ψ :: rest)
    obtain ⟨heq2, htr2⟩ := ih2 hψB' ((φ.ucqs.map (fun p => encUCQ p.1)).reverse ++ acc) rest
    have hucqLen : φ.ucqs.length ≤ ecqSize φ := by
      clear ih1 ih2 heq1 htr1 heq2 htr2 hφB hφB' hψB' hstep hlenAnd
      induction φ with
      | atom _ => simp [ECQ.ucqs_eq1, ecqSize_eq1]
      | ucq _ _ => simp [ECQ.ucqs_eq2, ecqSize_eq2]
      | not _ ih => simp [ECQ.ucqs_eq3, ecqSize_eq3]; omega
      | and _ _ ih1 ih2 => simp [ECQ.ucqs_eq4, ecqSize_eq5]; omega
      | ex _ _ ih => simp [ECQ.ucqs_eq5, ecqSize_eq4]; omega
    have hucqMemB : ∀ bs ∈ (φ.ucqs.map (fun p => encUCQ p.1)).reverse, bs.length ≤ B := by
      have hsub : ∀ φ' : ECQ, ∀ p ∈ φ'.ucqs, (encUCQ p.1).length ≤ (encECQ φ').length := by
        intro φ'
        induction φ' with
        | atom _ => simp [ECQ.ucqs_eq1]
        | ucq q fv =>
          intro p hp
          simp only [ECQ.ucqs_eq2, List.mem_singleton] at hp; subst hp
          have h1 : encECQ (.ucq q fv) =
              false :: false :: true :: (frame (encUCQ q) ++ encList encNat fv) := rfl
          have hlen1 : (encECQ (.ucq q fv)).length =
              2 * (encUCQ q).length + 1 + (encList encNat fv).length + 3 := by
            rw [h1]; simp [length_frame]
          dsimp only; omega
        | not f ihf =>
          intro p hp
          have : (encECQ (.not f)).length = (encECQ f).length + 3 := by
            simp [encECQ_def, mkEnc_def, serializeECQ_eq3]
          have := ihf p hp; omega
        | and f g ihf ihg =>
          intro p hp
          have h1 : encECQ (.and f g) =
              false :: true :: true :: (frame (encECQ f) ++ encECQ g) := rfl
          have hlen1 : (encECQ (.and f g)).length =
              2 * (encECQ f).length + 1 + (encECQ g).length + 3 := by
            rw [h1]; simp [length_frame]
          rcases List.mem_append.mp hp with hf | hg
          · have := ihf p hf; omega
          · have := ihg p hg; omega
        | ex v f ihf =>
          intro p hp
          have h1 : encECQ (.ex v f) =
              true :: false :: false :: (frame (encNat v) ++ encECQ f) := rfl
          have hlen1 : (encECQ (.ex v f)).length =
              2 * (encNat v).length + 1 + (encECQ f).length + 3 := by
            rw [h1]; simp [length_frame]
          have := ihf p hp; omega
      intro bs hbs
      rw [List.mem_reverse, List.mem_map] at hbs
      obtain ⟨p, hp, rfl⟩ := hbs
      exact le_trans (hsub φ p hp) hφB'
    refine ⟨?_, ?_⟩
    · simp only [ecqSize_eq5, ECQ.ucqs_eq4, List.map_append, List.reverse_append, List.append_assoc]
      rw [show ecqSize φ + ecqSize ψ + 1 = ecqSize ψ + (ecqSize φ + 1) by omega,
        Function.iterate_add_apply, Function.iterate_succ_apply, hstep, heq1, heq2]
    · intro j hj
      cases j with
      | zero =>
        refine ⟨by
          simp [ecqSize_eq5], by simp [ecqSize_eq5],
          fun _ h => Or.inl h, fun bs hbs => ?_⟩
        rcases List.mem_cons.mp hbs with rfl | hr
        · exact Or.inr hφB
        · exact Or.inl hr
      | succ j' =>
        by_cases hj' : j' ≤ ecqSize φ
        · rw [Function.iterate_succ_apply, hstep]
          obtain ⟨h1, h2, h3, h4⟩ := htr1 j' hj'
          refine ⟨by
            simp [ecqSize_eq5]; omega, by
              simp [ecqSize_eq5] at h2 ⊢; omega, h3, fun bs hbs => ?_⟩
          rcases h4 bs hbs with hcons | hb
          · rcases List.mem_cons.mp hcons with rfl | hr
            · exact Or.inr hψB'
            · exact Or.inl hr
          · exact Or.inr hb
        · have hj2 : j' + 1 = (j' - ecqSize φ) + (ecqSize φ + 1) := by omega
          rw [hj2, Function.iterate_add_apply, Function.iterate_succ_apply, hstep, heq1]
          obtain ⟨h1, h2, h3, h4⟩ := htr2 (j' - ecqSize φ) (by
            simp [ecqSize_eq5] at hj; omega)
          refine ⟨?_, by
            simp [ecqSize_eq5] at h2 ⊢; omega, fun bs hbs => ?_, h4⟩
          · simp only [List.length_append, List.length_reverse, List.length_map] at h1
            simp only [ecqSize_eq5]; omega
          · rcases h3 bs hbs with happ | hb
            · rcases List.mem_append.mp happ with hl | hr
              · exact Or.inr (hucqMemB bs hl)
              · exact Or.inl hr
            · exact Or.inr hb
  | ex v φ ih =>
    have hlenEx : (encECQ (.ex v φ)).length =
        2 * (encNat v).length + 1 + (encECQ φ).length + 3 := by
      have h1 : encECQ (.ex v φ) =
          true :: false :: false :: (frame (encNat v) ++ encECQ φ) := rfl
      rw [h1]; simp [length_frame]
    have hφB' : (encECQ φ).length ≤ B := by omega
    have hstep : ecqExtractUCQStep (acc, encECQ (.ex v φ) :: rest) =
        (acc, encECQ φ :: rest) := by
      change ecqExtractUCQStep (acc,
        (true :: false :: false :: (frame (encNat v) ++ encECQ φ)) :: rest) = _
      simp [ecqExtractUCQStep, dropFrame_frame_append]
    obtain ⟨heq, htr⟩ := ih hφB' acc rest
    refine ⟨by
      simp only [ecqSize_eq4, ECQ.ucqs_eq5]
      rw [Function.iterate_succ_apply, hstep, heq], ?_⟩
    intro j hj
    cases j with
    | zero =>
      refine ⟨by
        simp [ecqSize_eq4], by simp [ecqSize_eq4],
        fun _ h => Or.inl h, fun bs hbs => ?_⟩
      rcases List.mem_cons.mp hbs with rfl | hr
      · exact Or.inr hφB
      · exact Or.inl hr
    | succ j' =>
      rw [Function.iterate_succ_apply, hstep]
      obtain ⟨h1, h2, h3, h4⟩ := htr j' (by
        simp [ecqSize_eq4] at hj; omega)
      exact ⟨by
        simp [ecqSize_eq4]; omega, by
          simp [ecqSize_eq4]; omega, h3, h4⟩

theorem mem_ecqExtractUCQsB_iff (φ : ECQ) (q : UCQ) :
    q ∈ ecqExtractUCQsB φ ↔ ∃ fv, (q, fv) ∈ φ.ucqs := by
  unfold ecqExtractUCQsB ecqExtractUCQBitsB
  obtain ⟨heq, _⟩ := ecqExtractUCQStep_spec (encECQ φ).length φ le_rfl [] []
  have hle := ecqSize_le_encLen φ
  rw [show (encECQ φ).length = ((encECQ φ).length - ecqSize φ) + ecqSize φ by omega,
    Function.iterate_add_apply, heq, ecqExtractUCQStep_nil]
  simp only [List.append_nil, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨bs, ⟨⟨q', fv⟩, hp, rfl⟩, rfl⟩
    rw [decodeUCQBits_encUCQ]
    exact ⟨fv, hp⟩
  · rintro ⟨fv, hp⟩
    exact ⟨encUCQ q, ⟨(q, fv), hp, rfl⟩, decodeUCQBits_encUCQ q⟩

private theorem poly_ecqExtractUCQStep :
    ComputableInPolyTime ecqExtractUCQStep
      (encPair (encList encBits) (encList encBits))
      (encPair (encList encBits) (encList encBits)) := by
  have hacc := ComputableInPolyTime.fst (encList encBits) (encList encBits)
  have hstk := ComputableInPolyTime.snd (encList encBits) (encList encBits)
  have hisNil := ComputableInPolyTime.beq
    ((ComputableInPolyTime.length_list encBits).comp hstk) (ComputableInPolyTime.const 0)
  have hfb := (ComputableInPolyTime.headD (encA := encBits) ([] : List Bool)).comp hstk
  have htl := (ComputableInPolyTime.tail (encA := encBits)).comp hstk
  have hhd3 := ComputableInPolyTime.bitsTakeWithInput hfb (ComputableInPolyTime.const 3)
  have hbody := ComputableInPolyTime.bitsDropWithInput hfb (ComputableInPolyTime.const 3)
  have htag0 := ComputableInPolyTime.beq hhd3
    (ComputableInPolyTime.const (encOut := encBits) [false, false, false])
  have htag1 := ComputableInPolyTime.beq hhd3
    (ComputableInPolyTime.const (encOut := encBits) [false, false, true])
  have htag2 := ComputableInPolyTime.beq hhd3
    (ComputableInPolyTime.const (encOut := encBits) [false, true, false])
  have htag3 := ComputableInPolyTime.beq hhd3
    (ComputableInPolyTime.const (encOut := encBits) [false, true, true])
  have htag4 := ComputableInPolyTime.beq hhd3
    (ComputableInPolyTime.const (encOut := encBits) [true, false, false])
  have hunf := ComputableInPolyTime.unframe.comp hbody
  have hdrop := ComputableInPolyTime.dropFrame.comp hbody
  have hbr0 := hacc.prod htl
  have hbr1 := ((ComputableInPolyTime.cons encBits).comp (hunf.prod hacc)).prod htl
  have hbr2 := hacc.prod ((ComputableInPolyTime.cons encBits).comp (hbody.prod htl))
  have hbr3 := hacc.prod ((ComputableInPolyTime.cons encBits).comp
    (hunf.prod ((ComputableInPolyTime.cons encBits).comp (hdrop.prod htl))))
  have hbr4 := hacc.prod ((ComputableInPolyTime.cons encBits).comp (hdrop.prod htl))
  have hnonNil := ComputableInPolyTime.ite htag0 hbr0
    (ComputableInPolyTime.ite htag1 hbr1
      (ComputableInPolyTime.ite htag2 hbr2
        (ComputableInPolyTime.ite htag3 hbr3
          (ComputableInPolyTime.ite htag4 hbr4 hbr0))))
  exact (ComputableInPolyTime.ite hisNil ComputableInPolyTime.id' hnonNil).of_enc_eq fun st => by
    congr 1; rcases st with ⟨acc, stk⟩; cases stk <;> rfl

theorem poly_ecqExtractUCQsB :
    ComputableInPolyTime ecqExtractUCQsB encECQ (encList encUCQ) := by
  unfold ecqExtractUCQsB ecqExtractUCQBitsB
  let eSt := encPair (encList encBits) (encList encBits)
  have hφBits : ComputableInPolyTime (fun φ : ECQ => encECQ φ) encECQ encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hinit : ComputableInPolyTime (fun φ : ECQ => (([] : List (List Bool)), [encECQ φ]))
      encECQ eSt :=
    (ComputableInPolyTime.const (encOut := encList encBits) []).prod
      ((ComputableInPolyTime.cons encBits).comp
        (hφBits.prod (ComputableInPolyTime.const (encOut := encList encBits) [])))
  have hsteps := ComputableInPolyTime.length_bits.comp hφBits
  have hbound : ∀ (φ : ECQ) (i : ℕ), i ≤ (encECQ φ).length →
      (eSt (ecqExtractUCQStep^[i] ([], [encECQ φ]))).length ≤
        10 * ((encECQ φ).length + 1) ^ 2 := by
    intro φ i _
    set N := (encECQ φ).length
    obtain ⟨heq, htr⟩ := ecqExtractUCQStep_spec N φ le_rfl [] []
    set st := ecqExtractUCQStep^[i] ([], [encECQ φ])
    have hlistBits : ∀ (l : List (List Bool)), (∀ bs ∈ l, bs.length ≤ N) →
        (encList encBits l).length ≤ l.length * (2 * N + 1) := by
      intro l hl
      induction l with
      | nil => simp [encList_nil]
      | cons x xs ih =>
        simp only [encList_cons, List.length_append, length_frame, List.length_cons]
        have hx : (encBits x).length ≤ N := hl x List.mem_cons_self
        have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        have hmul : (xs.length + 1) * (2 * N + 1) = xs.length * (2 * N + 1) + (2 * N + 1) := by
          ring
        omega
    have hstB : st.1.length ≤ N ∧ st.2.length ≤ N ∧
        (∀ bs ∈ st.1, bs.length ≤ N) ∧ (∀ bs ∈ st.2, bs.length ≤ N) := by
      by_cases hi : i ≤ ecqSize φ
      · obtain ⟨h1, h2, h3, h4⟩ := htr i hi
        have hsz := ecqSize_le_encLen φ
        refine ⟨by dsimp only [st]; simp at h1; omega, by dsimp only [st]; simp at h2; omega,
          fun bs hbs => (h3 bs hbs).resolve_left (by simp),
          fun bs hbs => (h4 bs hbs).resolve_left (by simp)⟩
      · have hstEnd : st = ((φ.ucqs.map (fun p => encUCQ p.1)).reverse, []) := by
          dsimp only [st]
          rw [show i = (i - ecqSize φ) + ecqSize φ by omega,
            Function.iterate_add_apply, heq, ecqExtractUCQStep_nil, List.append_nil]
        obtain ⟨h1, _, h3, _⟩ := htr (ecqSize φ) le_rfl
        rw [heq, List.append_nil] at h1 h3
        have hsz := ecqSize_le_encLen φ
        rw [hstEnd]
        refine ⟨by simp at h1 ⊢; omega, by simp,
          fun bs hbs => (h3 bs hbs).resolve_left (by simp),
          fun _ h => by simp at h⟩
    have hl1 := le_trans (hlistBits st.1 hstB.2.2.1) (Nat.mul_le_mul_right _ hstB.1)
    have hl2 := le_trans (hlistBits st.2 hstB.2.2.2) (Nat.mul_le_mul_right _ hstB.2.1)
    simp only [eSt, length_encPair]
    have hpoly : 2 * (N * (2 * N + 1)) + 1 + N * (2 * N + 1) ≤ 10 * (N + 1) ^ 2 := by
      have : 10 * (N + 1) ^ 2 = 10 * N ^ 2 + 20 * N + 10 := by ring
      have : 2 * (N * (2 * N + 1)) + 1 + N * (2 * N + 1) = 6 * N ^ 2 + 3 * N + 1 := by ring
      nlinarith
    omega
  have hiter := ComputableInPolyTime.iterateWith (encIn := encECQ) (encPar := encBool)
    (encState := eSt) (par := fun _ => false) (count := fun φ => (encECQ φ).length)
    (init := fun φ => ([], [encECQ φ])) (step := fun _ st => ecqExtractUCQStep st)
    (ComputableInPolyTime.const false) hsteps hinit
    (poly_ecqExtractUCQStep.comp (ComputableInPolyTime.snd encBool eSt))
    (bound := fun φ => 10 * ((encECQ φ).length + 1) ^ 2)
    ⟨fun N => 10 * (N + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩ hbound
  exact ((ComputableInPolyTime.map poly_decodeUCQBits).comp
    ((ComputableInPolyTime.fst (encList encBits) (encList encBits)).comp hiter)).of_enc_eq
    fun _ => rfl

end Papers.arxiv_2203_09361
