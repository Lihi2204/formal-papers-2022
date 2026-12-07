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

public import Papers.arxiv_2203_09361.HornSROIQForest
public import Papers.arxiv_2203_09361.PDDLDatalogEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Foundational Poly-Time Utilities, `boolFixpoint`, Bitmasks, and Encodings for Horn-SROIQ

This module provides the foundational building blocks for the `2EXP` upper bound of 1-step
Horn-$\mathcal{SROIQ}$ planning (Theorem 4 of Borgwardt et al., `arXiv:2203.09361`):
1. Poly-time conversions (`poly_unary_to_binary`, `bitsToNat`, `poly_bitsToNat`, `poly_invRole`,
   `poly_list_idxOf?`).
2. Universal fixed-length boolean fixpoint engine `boolFixpoint` with unconditional termination,
   soundness, closure, and polynomial-time computability.
3. Bitmask ↔ `Finset (Fin k)` bijection (`maskBit`, `maskSubB`, `maskToFinset`, `finsetToMask`)
   and poly-time bitwise operations.
4. Bit-string encodings and poly-time field projections for eKAB structures, CQ/UCQ/CQAtom,
   `HornALCHOIQAxiom`, `ParsedSROIQItem`, `HornALCHOIQTBox`, `HornSROIQTBox`, and `RoleNFA`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Poly-Time Conversions and List Index Lookup -/

/-- Converting unary `ℕ` to binary `ℕ` is polynomial-time computable. -/
theorem poly_unary_to_binary :
    ComputableInPolyTime (fun n : ℕ => n) encUnary encNat := by
  have hrep : ComputableInPolyTime (fun n : ℕ => List.replicate n 1) encUnary (encList encNat) :=
    ComputableInPolyTime.replicate ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encOut := encNat) 1)
  exact (ComputableInPolyTime.binary_sum.comp hrep).of_enc_eq fun n => by
    simp [List.sum_replicate]

/-- Decode a little-endian binary bitstring (`Nat.bits`) back to a natural number. -/
@[expose]
def bitsToNat (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b => acc + acc + if b then 1 else 0) 0

private theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = 2 * bitsToNat bs + if b then 1 else 0 := by
  unfold bitsToNat
  simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  omega

theorem bitsToNat_bits (n : ℕ) : bitsToNat n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsToNat]
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [bitsToNat]
    · have hbits : (Nat.bit b n).bits = b :: n.bits := by
        cases b with
        | false =>
          have hn : n ≠ 0 := fun h => h0 ⟨h, rfl⟩
          simpa [Nat.bit] using Nat.bit0_bits n hn
        | true =>
          simp [Nat.bit]
      rw [hbits, bitsToNat_cons, ih]
      cases b <;> simp [Nat.bit]

theorem bitsToNat_encNat (n : ℕ) : bitsToNat (encNat n) = n :=
  bitsToNat_bits n

private theorem nat_bits_length_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encNat n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; simp [encNat_apply]
  | succ k ih =>
    cases n using Nat.binaryRec with
    | zero => simp [encNat_apply]
    | bit b m =>
      by_cases h0 : m = 0 ∧ b = false
      · rcases h0 with ⟨rfl, rfl⟩; simp [encNat_apply]
      · have hbits : (Nat.bit b m).bits = b :: m.bits := by
          cases b with
          | false =>
            have hm : m ≠ 0 := fun h' => h0 ⟨h', rfl⟩
            simpa [Nat.bit] using Nat.bit0_bits m hm
          | true => simp [Nat.bit]
        have hm_lt : m < 2 ^ k := by
          rw [pow_succ'] at h
          cases b <;> simp [Nat.bit] at h <;> omega
        have hih := ih hm_lt
        simp only [encNat_apply, hbits, List.length_cons] at hih ⊢
        omega

theorem poly_bitsToNat : ComputableInPolyTime bitsToNat encBits encNat := by
  unfold bitsToNat
  have hrev : ComputableInPolyTime (fun bs : List Bool => bs.reverse) encBits (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp ComputableInPolyTime.bitsReverse
  let stepFn : (List Bool × ℕ) × Bool → ℕ :=
    fun q => q.1.2 + q.1.2 + if q.2 then 1 else 0
  have hstep : ComputableInPolyTime stepFn
      (encPair (encPair encBits encNat) encBool) encNat := by
    let eQ := encPair (encPair encBits encNat) encBool
    have hacc : ComputableInPolyTime (fun q : (List Bool × ℕ) × Bool => q.1.2) eQ encNat :=
      (ComputableInPolyTime.snd encBits encNat).comp
        (ComputableInPolyTime.fst (encPair encBits encNat) encBool)
    have hb : ComputableInPolyTime (fun q : (List Bool × ℕ) × Bool => q.2) eQ encBool :=
      ComputableInPolyTime.snd (encPair encBits encNat) encBool
    have hbit : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × Bool => if q.2 then (1 : ℕ) else 0) eQ encNat :=
      ComputableInPolyTime.ite hb
        (ComputableInPolyTime.const (encOut := encNat) 1)
        (ComputableInPolyTime.const (encOut := encNat) 0)
    exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hacc hacc) hbit
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encBits) (encP := encBits) (encA := encBool) (encB := encNat)
    (par := fun bs => bs) (list := fun bs => bs.reverse)
    (init := fun _ => (0 : ℕ)) (step := fun _ acc b => acc + acc + if b then 1 else 0)
    ComputableInPolyTime.id' hrev (ComputableInPolyTime.const (encOut := encNat) 0) hstep
    (invariant := fun _ consumed acc => acc < 2 ^ consumed.length)
    (fun _ => by simp)
    (fun _ consumed acc b _ hlt => by
      simp only [List.length_append, List.length_singleton, pow_succ']
      cases b <;> simp <;> omega)
    (size := fun bs => bs.length + 1)
    (by
      refine ⟨fun N => N + 1, by fun_prop, fun bs => ?_⟩
      simp only [encBits_apply]; omega)
    (fun bs consumed acc hpref hlt => by
      have hle : consumed.length ≤ bs.length := by
        have := hpref.length_le; simpa using this
      have hlt' : acc < 2 ^ bs.length := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hle)
      have := nat_bits_length_le_of_lt_two_pow hlt'
      omega)
  exact hfold.1

theorem poly_invRole : ComputableInPolyTime invRole encNat encNat := by
  have hisOdd : ComputableInPolyTime (fun r : ℕ => r.bits.getD 0 false) encNat encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      ComputableInPolyTime.natBits (ComputableInPolyTime.const 0) false
  have hadd := ComputableInPolyTime.binary_add' ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encNat) 1)
  have hsub := ComputableInPolyTime.binary_sub' ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encNat) 1)
  exact (ComputableInPolyTime.ite hisOdd hsub hadd).of_enc_eq fun r => by
    congr 1
    have hbit : r.bits.getD 0 false = decide (r % 2 = 1) := by
      cases r using Nat.binaryRec with
      | zero => simp
      | bit b m =>
        by_cases h0 : m = 0 ∧ b = false
        · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit]
        · have hbits : (Nat.bit b m).bits = b :: m.bits := by
            cases b with
            | false =>
              have hm : m ≠ 0 := fun h' => h0 ⟨h', rfl⟩
              simpa [Nat.bit] using Nat.bit0_bits m hm
            | true => simp [Nat.bit]
          rw [hbits, List.getD_cons_zero]
          cases b <;> simp [Nat.bit]
    rw [hbit]
    dsimp only [invRole_def]
    by_cases he : r % 2 = 0
    · simp [he]
    · have ho : r % 2 = 1 := by omega
      simp [ho]

/-- Poly-time `List.idxOf?` returning unary index. -/
theorem poly_list_idxOf? {α : Type} [BEq α] [LawfulBEq α] (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × α => p.1.idxOf? p.2)
      (encPair (encList encA) encA) (encOption encUnary) := by
  let eIn := encPair (encList encA) encA
  have hzip : ComputableInPolyTime (fun p : List α × α => p.1.zipIdx)
      eIn (encList (encPair encA encUnary)) :=
    (ComputableInPolyTime.zipIdx encA).comp (ComputableInPolyTime.fst (encList encA) encA)
  have hfind : ComputableInPolyTime
      (fun p : List α × α => p.1.zipIdx.find? fun q => q.1 == p.2)
      eIn (encOption (encPair encA encUnary)) :=
    ComputableInPolyTime.findWithInput hzip
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encA encUnary).comp
          (ComputableInPolyTime.snd eIn (encPair encA encUnary)))
        ((ComputableInPolyTime.snd (encList encA) encA).comp
          (ComputableInPolyTime.fst eIn (encPair encA encUnary))))
  have hmap : ComputableInPolyTime
      (fun p : List α × α => (p.1.zipIdx.find? fun q => q.1 == p.2).map Prod.snd)
      eIn (encOption encUnary) :=
    ComputableInPolyTime.optionMapWithInput (f := fun _ q => q.2) hfind
      ((ComputableInPolyTime.snd encA encUnary).comp
        (ComputableInPolyTime.snd eIn (encPair encA encUnary)))
  exact hmap.of_enc_eq fun p => by
    congr 1
    rcases p with ⟨l, x⟩
    suffices ∀ (k : ℕ),
        (l.idxOf? x).map (· + k) =
          ((l.zipIdx k).find? fun q => q.1 == x).map Prod.snd by
      simpa using this 0
    induction l with
    | nil => intro k; simp [List.idxOf?_nil]
    | cons a tl ih =>
      intro k
      simp only [List.zipIdx_cons, List.find?_cons, List.idxOf?_cons]
      by_cases hax : (a == x) = true
      · simp [hax]
      · have haxF : (a == x) = false := Bool.eq_false_iff.mpr hax
        simp only [haxF]
        rw [← ih (k + 1)]
        cases tl.idxOf? x with
        | none => rfl
        | some j =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
          congr 1; omega

/-- Poly-time unary `≤` comparison. -/
theorem poly_unary_le' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) enc encBool := by
  have hsub := ComputableInPolyTime.unary_sub' hf hg
  exact (ComputableInPolyTime.unary_beq hsub (ComputableInPolyTime.const 0)).of_enc_eq fun x => by
    congr 1
    rcases Nat.lt_or_ge (g x) (f x) with h | h
    · have hpos : 0 < f x - g x := by omega
      have hnot : ¬ (f x ≤ g x) := by omega
      simp [hnot, Nat.ne_of_gt hpos]
    · have hsub0 : f x - g x = 0 := by omega
      simp [h, hsub0]

/-- Poly-time unary `<` comparison. -/
theorem poly_unary_lt' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) enc encBool := by
  have hf1 := ComputableInPolyTime.unary_add' hf (ComputableInPolyTime.const 1)
  exact (poly_unary_le' hf1 hg).of_enc_eq fun _ => rfl

/-! ### Universal Fixed-Length Boolean Fixpoint Engine (`boolFixpoint`) -/

/-- One monotone fixed-length boolean fixpoint step on a bitvector of length `V`. -/
@[expose]
def boolFixpointStep (V : ℕ) (step : List Bool → List Bool) (st : List Bool) : List Bool :=
  let nxt := step st
  (List.range V).map fun i => st.getD i false || nxt.getD i false

/-- Least fixpoint of `step` over bitvectors of fixed length `V`, computed in `V` iterations. -/
@[expose]
def boolFixpoint (V : ℕ) (step : List Bool → List Bool) : List Bool :=
  (boolFixpointStep V step)^[V] (List.replicate V false)

theorem boolFixpointStep_length (V : ℕ) (step : List Bool → List Bool) (st : List Bool) :
    (boolFixpointStep V step st).length = V := by
  simp [boolFixpointStep]

theorem boolFixpointStep_getD {V : ℕ} {step : List Bool → List Bool} {st : List Bool}
    {i : ℕ} (hi : i < V) :
    (boolFixpointStep V step st).getD i false = (st.getD i false || (step st).getD i false) := by
  unfold boolFixpointStep
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

private theorem boolFixpoint_iter_length (V : ℕ) (step : List Bool → List Bool) (k : ℕ) :
    ((boolFixpointStep V step)^[k] (List.replicate V false)).length = V := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact boolFixpointStep_length V step _

theorem boolFixpoint_length (V : ℕ) (step : List Bool → List Bool) :
    (boolFixpoint V step).length = V :=
  boolFixpoint_iter_length V step V

theorem boolFixpoint_sound {V : ℕ} {step : List Bool → List Bool} {P : ℕ → Prop}
    (hstep : ∀ st, st.length = V → (∀ i < V, st.getD i false = true → P i) →
      ∀ i < V, (step st).getD i false = true → P i) :
    ∀ i < V, (boolFixpoint V step).getD i false = true → P i := by
  suffices ∀ k, ∀ i < V, ((boolFixpointStep V step)^[k] (List.replicate V false)).getD i false =
      true → P i from this V
  intro k
  induction k with
  | zero =>
    intro i hi hget
    simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some, Bool.false_eq_true] at hget
  | succ k ih =>
    intro i hi hget
    rw [Function.iterate_succ_apply', boolFixpointStep_getD hi, Bool.or_eq_true] at hget
    rcases hget with hprev | hnew
    · exact ih i hi hprev
    · exact hstep _ (boolFixpoint_iter_length V step k) ih i hi hnew

theorem boolFixpoint_fixed (V : ℕ) (step : List Bool → List Bool) :
    boolFixpointStep V step (boolFixpoint V step) = boolFixpoint V step := by
  let f := boolFixpointStep V step
  let init := List.replicate V false
  let T (st : List Bool) : Finset (Fin V) := Finset.univ.filter fun i => st.getD i.1 false = true
  have hsub : ∀ st, T st ⊆ T (f st) := by
    intro st i hi
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [boolFixpointStep_getD i.2, hi]; rfl
  have hstrict : ∀ st, st.length = V → f st ≠ st → (T st).card < (T (f st)).card := by
    intro st hlen hne
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (hsub st) |>.mpr ?_)
    have hex : ∃ i < V, (f st).getD i false ≠ st.getD i false := by
      by_contra hall
      push Not at hall
      apply hne
      apply List.ext_getElem (by rw [boolFixpointStep_length, hlen])
      intro i h1 h2
      have hV : i < V := by rw [boolFixpointStep_length] at h1; exact h1
      have := hall i hV
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Option.getD_some] using this
    obtain ⟨i, hi, hne_i⟩ := hex
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hst : st.getD i false with
      | false =>
        cases hfn : (f st).getD i false with
        | false => exact absurd (hfn.trans hst.symm) hne_i
        | true => rfl
      | true =>
        rw [boolFixpointStep_getD hi, hst] at hne_i
        simp at hne_i
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hst
      rw [boolFixpointStep_getD hi, hst] at hne_i
      simp at hne_i
  have hex_fix : ∃ k ≤ V, f (f^[k] init) = f^[k] init := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ V + 1, k ≤ (T (f^[k] init)).card := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        have hkV : k ≤ V := by omega
        have hlt := hstrict (f^[k] init) (boolFixpoint_iter_length V step k) (hno k hkV)
        rw [Function.iterate_succ_apply']
        have := ih (Nat.le_succ_of_le hkV); omega
    have h1 := hcard (V + 1) le_rfl
    have h2 : (T (f^[V + 1] init)).card ≤ V := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (T (f^[V + 1] init))
    omega
  obtain ⟨k, hk, hfix⟩ := hex_fix
  have hconst : ∀ m, f^[k + m] init = f^[k] init := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have hVeq : f^[V] init = f^[k] init := by
    have := hconst (V - k)
    rwa [Nat.add_sub_cancel' hk] at this
  change f (f^[V] init) = f^[V] init
  rw [hVeq, hfix]

theorem boolFixpoint_closed {V : ℕ} {step : List Bool → List Bool} {i : ℕ} (hi : i < V)
    (h : (step (boolFixpoint V step)).getD i false = true) :
    (boolFixpoint V step).getD i false = true := by
  have hfix := boolFixpoint_fixed V step
  have := congrArg (fun l => l.getD i false) hfix
  rw [boolFixpointStep_getD hi, h, Bool.or_true] at this
  exact this.symm

theorem poly_boolFixpoint {γ π : Type} {encIn : γ ↪ List Bool} {encPar : π ↪ List Bool}
    {par : γ → π} {V : γ → ℕ} {step : π × List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encPar)
    (hV : ComputableInPolyTime V encIn encUnary)
    (hstep : ComputableInPolyTime step (encPair encPar encBits) encBits) :
    ComputableInPolyTime (fun x => boolFixpoint (V x) (fun st => step (par x, st)))
      encIn encBits := by
  let ePar2 := encPair encPar encUnary
  let step2 : (π × ℕ) × List Bool → List Bool :=
    fun q => boolFixpointStep q.1.2 (fun st => step (q.1.1, st)) q.2
  have hstep2 : ComputableInPolyTime step2 (encPair ePar2 encBits) encBits := by
    let eQ := encPair ePar2 encBits
    have hq1 : ComputableInPolyTime (fun q : (π × ℕ) × List Bool => q.1.1) eQ encPar :=
      (ComputableInPolyTime.fst encPar encUnary).comp (ComputableInPolyTime.fst ePar2 encBits)
    have hqV : ComputableInPolyTime (fun q : (π × ℕ) × List Bool => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd encPar encUnary).comp (ComputableInPolyTime.fst ePar2 encBits)
    have hqSt : ComputableInPolyTime (fun q : (π × ℕ) × List Bool => q.2) eQ encBits :=
      ComputableInPolyTime.snd ePar2 encBits
    have hnxt : ComputableInPolyTime
        (fun q : (π × ℕ) × List Bool => step (q.1.1, q.2)) eQ encBits :=
      hstep.comp (hq1.prod hqSt)
    have hrange : ComputableInPolyTime (fun q : (π × ℕ) × List Bool => List.range q.1.2)
        eQ (encList encUnary) :=
      ComputableInPolyTime.range.comp hqV
    have hbody : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × ℕ => r.1.1.getD r.2 false || r.1.2.getD r.2 false)
        (encPair (encPair encBits encBits) encUnary) encBool := by
      let eR := encPair (encPair encBits encBits) encUnary
      have hstR : ComputableInPolyTime (fun r : (List Bool × List Bool) × ℕ => r.1.1) eR encBits :=
        (ComputableInPolyTime.fst encBits encBits).comp
          (ComputableInPolyTime.fst (encPair encBits encBits) encUnary)
      have hnxR : ComputableInPolyTime (fun r : (List Bool × List Bool) × ℕ => r.1.2) eR encBits :=
        (ComputableInPolyTime.snd encBits encBits).comp
          (ComputableInPolyTime.fst (encPair encBits encBits) encUnary)
      have hiR : ComputableInPolyTime (fun r : (List Bool × List Bool) × ℕ => r.2) eR encUnary :=
        ComputableInPolyTime.snd (encPair encBits encBits) encUnary
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bitsGetDWithInput hstR hiR false)
        (ComputableInPolyTime.bitsGetDWithInput hnxR hiR false)
    have hmap : ComputableInPolyTime
        (fun q : (π × ℕ) × List Bool =>
          (List.range q.1.2).map fun i => q.2.getD i false || (step (q.1.1, q.2)).getD i false)
        eQ (encList encBool) :=
      ComputableInPolyTime.mapWith hbody (hqSt.prod hnxt) hrange
    exact ((bits_encList_polyTime encBool).2.comp hmap).of_enc_eq fun q => rfl
  have hinit : ComputableInPolyTime (fun x : γ => List.replicate (V x) false) encIn encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate hV (ComputableInPolyTime.const false))
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := encIn) (encPar := ePar2) (encState := encBits)
    (par := fun x => (par x, V x)) (count := V)
    (init := fun x => List.replicate (V x) false)
    (step := fun p st => step2 (p, st))
    (hpar.prod hV) hV hinit hstep2
    (invariant := fun x _ st => st.length = V x)
    (fun x => by simp)
    (fun x _ _ _ _ => boolFixpointStep_length (V x) _ _)
    (size := V)
    hV.polyBounded
    (fun x _ st _ hlen => by simp only [encBits_apply]; omega)
  exact hiter.1

/-! ### Bitmask ↔ `Finset (Fin k)` Bijection and Poly-Time Bitwise Operations -/

/-- Test bit `i` of a bitmask `mask`. -/
@[expose]
def maskBit (mask i : ℕ) : Bool :=
  ((mask >>> i) &&& 1) == 1

/-- Bitmask subset test (`a ⊆ b`). -/
@[expose]
def maskSubB (a b : ℕ) : Bool :=
  (a &&& b) == a

theorem maskBit_eq_testBit (mask i : ℕ) : maskBit mask i = mask.testBit i := by
  unfold maskBit
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  have hlt : (mask >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (mask >>> i) % 2 with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; rfl

/-- Decode a bitmask `< 2 ^ k` to a `Finset (Fin k)`. -/
@[expose]
def maskToFinset (k mask : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i => mask.testBit i.1

/-- Encode a `Finset (Fin k)` as a bitmask `< 2 ^ k`. -/
@[expose]
def finsetToMask {k : ℕ} (S : Finset (Fin k)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.1

theorem mem_maskToFinset {k mask : ℕ} {i : Fin k} :
    i ∈ maskToFinset k mask ↔ mask.testBit i.1 = true := by
  simp [maskToFinset]

theorem finsetToMask_lt {k : ℕ} (S : Finset (Fin k)) : finsetToMask S < 2 ^ k := by
  unfold finsetToMask
  have hsub : ∑ i ∈ S, 2 ^ i.1 ≤ ∑ i : Fin k, 2 ^ i.1 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hgeom : ∀ n, ∑ i : Fin n, 2 ^ i.1 = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ']
      rw [ih]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [hgeom k] at hsub
  omega

private theorem add_eq_or_of_and_zero {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit ba ma ih =>
    cases b using Nat.binaryRec with
    | zero => simp
    | bit bb mb =>
      have h0 : (Nat.bit ba ma &&& Nat.bit bb mb).testBit 0 = false := by rw [h]; simp
      simp only [Nat.testBit_and, Nat.testBit_bit_zero] at h0
      have hdiv : ma &&& mb = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        have := congrArg (fun n => n.testBit (j + 1)) h
        simpa [Nat.testBit_and, Nat.testBit_bit_succ] using this
      have hrec := ih hdiv
      have hor : Nat.bit ba ma ||| Nat.bit bb mb = Nat.bit (ba || bb) (ma ||| mb) := by
        apply Nat.eq_of_testBit_eq
        intro j
        cases j with
        | zero => simp
        | succ j => simp [Nat.testBit_or, Nat.testBit_bit_succ]
      rw [hor, ← hrec]
      cases ba <;> cases bb <;> simp [Nat.bit] at h0 ⊢ <;> omega

private theorem testBit_sum_two_pow {k : ℕ} (S : Finset (Fin k)) (j : ℕ) :
    (∑ i ∈ S, 2 ^ i.1).testBit j = decide (∃ hi : j < k, ⟨j, hi⟩ ∈ S) := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj : (2 ^ a.1) &&& (∑ i ∈ S, 2 ^ i.1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_and, Nat.testBit_two_pow, ih t, Nat.zero_testBit]
      by_cases hta : a.1 = t
      · subst hta
        simp [ha]
      · simp [hta]
    rw [add_eq_or_of_and_zero hdisj, Nat.testBit_or, Nat.testBit_two_pow, ih j]
    by_cases hj : a.1 = j
    · subst hj; simp
    · simp only [hj, decide_false, Bool.false_or]
      congr 1
      apply propext
      constructor
      · rintro ⟨hi, hm⟩; exact ⟨hi, Finset.mem_insert_of_mem hm⟩
      · rintro ⟨hi, hm⟩
        rcases Finset.mem_insert.mp hm with heq | hm'
        · exact absurd (congrArg Fin.val heq).symm hj
        · exact ⟨hi, hm'⟩

theorem testBit_finsetToMask {k : ℕ} (S : Finset (Fin k)) (j : ℕ) :
    (finsetToMask S).testBit j = decide (∃ hi : j < k, ⟨j, hi⟩ ∈ S) :=
  testBit_sum_two_pow S j

theorem maskToFinset_finsetToMask {k : ℕ} (S : Finset (Fin k)) :
    maskToFinset k (finsetToMask S) = S := by
  ext i
  rw [mem_maskToFinset, testBit_finsetToMask, decide_eq_true_eq]
  exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨i.2, hm⟩⟩

theorem finsetToMask_maskToFinset {k mask : ℕ} (h : mask < 2 ^ k) :
    finsetToMask (maskToFinset k mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_finsetToMask]
  by_cases hj : j < k
  · simp [hj, mem_maskToFinset]
  · simp only [hj, IsEmpty.exists_iff, decide_false]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega)
      (Nat.le_of_not_lt hj)))).symm

theorem maskToFinset_or (k a b : ℕ) :
    maskToFinset k (a ||| b) = maskToFinset k a ∪ maskToFinset k b := by
  ext i
  simp [mem_maskToFinset, Nat.testBit_or]

theorem maskToFinset_two_pow {k : ℕ} (i : Fin k) :
    maskToFinset k (2 ^ i.1) = {i} := by
  ext j
  simp only [mem_maskToFinset, Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton]
  exact ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩

theorem maskToFinset_insert {k a : ℕ} (i : Fin k) :
    maskToFinset k (a ||| 2 ^ i.1) = insert i (maskToFinset k a) := by
  rw [maskToFinset_or, maskToFinset_two_pow, Finset.union_singleton]

theorem maskSubB_iff {k a b : ℕ} (ha : a < 2 ^ k) :
    maskSubB a b = true ↔ maskToFinset k a ⊆ maskToFinset k b := by
  unfold maskSubB
  rw [beq_iff_eq]
  constructor
  · intro heq i hi
    rw [mem_maskToFinset] at hi ⊢
    have := congrArg (fun n => n.testBit i.1) heq
    rw [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : j < k
    · cases hja : a.testBit j with
      | false => simp
      | true =>
        have : (⟨j, hj⟩ : Fin k) ∈ maskToFinset k b := hsub (mem_maskToFinset.mpr hja)
        rw [mem_maskToFinset] at this
        simp [this]
    · have h1 : a.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega)
          (Nat.le_of_not_lt hj)))
      simp [h1]

theorem or_lt_two_pow {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : a ||| b < 2 ^ k := by
  have heq : a ||| b = finsetToMask (maskToFinset k a ∪ maskToFinset k b) := by
    rw [← maskToFinset_or]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_finsetToMask]
    by_cases hj : j < k
    · simp [hj, mem_maskToFinset]
    · have h1 : a.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega)
          (Nat.le_of_not_lt hj)))
      have h2 : b.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega)
          (Nat.le_of_not_lt hj)))
      simp [hj, Nat.testBit_or, h1, h2]
  rw [heq]
  exact finsetToMask_lt _

theorem poly_maskBit :
    ComputableInPolyTime (fun p : ℕ × ℕ => maskBit p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  unfold maskBit
  let eIn := encPair encUnary encUnary
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eIn encNat :=
    poly_unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) eIn encNat :=
    poly_unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary)
  have hsh := ComputableInPolyTime.binary_shiftRight.comp (hm.prod hi)
  have hand := ComputableInPolyTime.binary_and' hsh
    (ComputableInPolyTime.const (encOut := encNat) 1)
  exact ComputableInPolyTime.beq hand (ComputableInPolyTime.const (encOut := encNat) 1)

theorem poly_maskSubB :
    ComputableInPolyTime (fun p : ℕ × ℕ => maskSubB p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  unfold maskSubB
  let eIn := encPair encUnary encUnary
  have ha : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eIn encNat :=
    poly_unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hb : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) eIn encNat :=
    poly_unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary)
  exact ComputableInPolyTime.beq (ComputableInPolyTime.binary_and' ha hb) ha

theorem poly_maskOrP :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min p.1.1 (p.1.2 ||| p.2))
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let eIn := encPair (encPair encUnary encUnary) encUnary
  have hP : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) eIn encNat :=
    poly_unary_to_binary.comp ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary))
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) eIn encNat :=
    poly_unary_to_binary.comp (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary)
  exact ComputableInPolyTime.binary_min_unary' hP (ComputableInPolyTime.binary_or' ha hb)

theorem poly_maskTwoPowP :
    ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 (2 ^ p.2))
      (encPair encUnary encUnary) encUnary := by
  let eIn := encPair encUnary encUnary
  have hP := ComputableInPolyTime.fst encUnary encUnary
  have hpow := ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.snd encUnary encUnary)
  exact ComputableInPolyTime.binary_min_unary' hP hpow

/-! ### Encodings and Poly-Time Projections for eKAB, CQ/UCQ, Horn-SROIQ, and `RoleNFA` -/

/-- Poly-time projections for `PredSym`. -/
private theorem poly_predSym_unpack :
    ComputableInPolyTime (fun p : PredSym => (p.id, p.arity))
      encPredSym (encPair encNat encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_predSym_id : ComputableInPolyTime PredSym.id encPredSym encNat :=
  (ComputableInPolyTime.fst encNat encNat).comp poly_predSym_unpack

theorem poly_predSym_arity : ComputableInPolyTime PredSym.arity encPredSym encNat :=
  (ComputableInPolyTime.snd encNat encNat).comp poly_predSym_unpack

theorem poly_predSym_mk :
    ComputableInPolyTime (fun p : ℕ × ℕ => PredSym.mk p.1 p.2)
      (encPair encNat encNat) encPredSym :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Poly-time projections for `EKABEffect`. -/
private theorem poly_ekabEff_unpack :
    ComputableInPolyTime (fun e : EKABEffect => (e.vars, (e.cond, (e.add, e.del))))
      encEKABEffect
      (encPair (encList encNat)
        (encPair encECQ (encPair (encList encAtom) (encList encAtom)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_ekabEff_vars : ComputableInPolyTime EKABEffect.vars encEKABEffect (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp poly_ekabEff_unpack

theorem poly_ekabEff_cond : ComputableInPolyTime EKABEffect.cond encEKABEffect encECQ :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_ekabEff_unpack)

theorem poly_ekabEff_add : ComputableInPolyTime EKABEffect.add encEKABEffect (encList encAtom) :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_ekabEff_unpack))

theorem poly_ekabEff_del : ComputableInPolyTime EKABEffect.del encEKABEffect (encList encAtom) :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_ekabEff_unpack))

/-- Poly-time projections for `EKABAction`. -/
private theorem poly_ekabAct_unpack :
    ComputableInPolyTime (fun a : EKABAction => (a.params, (a.pre, a.effs)))
      encEKABAction (encPair (encList encNat) (encPair encECQ (encList encEKABEffect))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_ekabAct_params :
    ComputableInPolyTime EKABAction.params encEKABAction (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp poly_ekabAct_unpack

theorem poly_ekabAct_pre : ComputableInPolyTime EKABAction.pre encEKABAction encECQ :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_ekabAct_unpack)

theorem poly_ekabAct_effs :
    ComputableInPolyTime EKABAction.effs encEKABAction (encList encEKABEffect) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_ekabAct_unpack)

/-- Poly-time projections for `EKABDomain`. -/
private theorem poly_ekabDom_unpack :
    ComputableInPolyTime (fun d : EKABDomain => (d.preds, (d.actions, d.tbox)))
      encEKABDomain
      (encPair (encList encPredSym) (encPair (encList encEKABAction) (encList encFOFormula))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_ekabDom_preds :
    ComputableInPolyTime EKABDomain.preds encEKABDomain (encList encPredSym) :=
  (ComputableInPolyTime.fst _ _).comp poly_ekabDom_unpack

theorem poly_ekabDom_actions :
    ComputableInPolyTime EKABDomain.actions encEKABDomain (encList encEKABAction) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_ekabDom_unpack)

theorem poly_ekabDom_tbox :
    ComputableInPolyTime EKABDomain.tbox encEKABDomain (encList encFOFormula) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_ekabDom_unpack)

/-- Poly-time projections for `EKABTask`. -/
private theorem poly_ekabTask_unpack :
    ComputableInPolyTime (fun t : EKABTask => (t.domain, (t.objs, (t.init, t.goal))))
      encEKABTask
      (encPair encEKABDomain (encPair (encList encNat) (encPair encState encGroundAtom))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_ekabTask_domain : ComputableInPolyTime EKABTask.domain encEKABTask encEKABDomain :=
  (ComputableInPolyTime.fst _ _).comp poly_ekabTask_unpack

theorem poly_ekabTask_objs : ComputableInPolyTime EKABTask.objs encEKABTask (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_ekabTask_unpack)

theorem poly_ekabTask_init : ComputableInPolyTime EKABTask.init encEKABTask encState :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_ekabTask_unpack))

theorem poly_ekabTask_goal : ComputableInPolyTime EKABTask.goal encEKABTask encGroundAtom :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_ekabTask_unpack))

/-- Poly-time projections for `CQ`. -/
private theorem poly_cq_unpack :
    ComputableInPolyTime (fun q : CQ => (q.exVars, q.atoms))
      encCQ (encPair (encList encNat) (encList encCQAtom)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_cq_exVars : ComputableInPolyTime CQ.exVars encCQ (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp poly_cq_unpack

theorem poly_cq_atoms : ComputableInPolyTime CQ.atoms encCQ (encList encCQAtom) :=
  (ComputableInPolyTime.snd _ _).comp poly_cq_unpack

/-- Tag of a `CQAtom`: `0 = top`, `1 = bot`, `2 = concept`, `3 = role`. -/
@[expose]
def cqAtomTag : CQAtom → ℕ
  | .top _ => 0
  | .bot _ => 1
  | .concept _ _ => 2
  | .role _ _ _ => 3

/-- Predicate/role ID of a `CQAtom` (0 for `top`/`bot`). -/
@[expose]
def cqAtomPred : CQAtom → ℕ
  | .top _ | .bot _ => 0
  | .concept c _ => c
  | .role r _ _ => r

/-- First term of a `CQAtom`. -/
@[expose]
def cqAtomTerm1 : CQAtom → Term
  | .top t | .bot t | .concept _ t | .role _ t _ => t

/-- Second term of a `CQAtom` (first term for unary atoms). -/
@[expose]
def cqAtomTerm2 : CQAtom → Term
  | .top t | .bot t | .concept _ t => t
  | .role _ _ t₂ => t₂

theorem poly_cqAtomTag : ComputableInPolyTime cqAtomTag encCQAtom encUnary := by
  have hbits : ComputableInPolyTime (fun a : CQAtom => encCQAtom a) encCQAtom encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hb0 := ComputableInPolyTime.bitsGetDWithInput hbits (ComputableInPolyTime.const 0) false
  have hb1 := ComputableInPolyTime.bitsGetDWithInput hbits (ComputableInPolyTime.const 1) false
  exact (ComputableInPolyTime.ite hb0
    (ComputableInPolyTime.ite hb1 (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.ite hb1 (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 0))).of_enc_eq fun a => by
    congr 1; cases a <;> rfl

theorem poly_cqAtomPred : ComputableInPolyTime cqAtomPred encCQAtom encNat := by
  have hbits : ComputableInPolyTime (fun a : CQAtom => encCQAtom a) encCQAtom encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hb0 := ComputableInPolyTime.bitsGetDWithInput hbits (ComputableInPolyTime.const 0) false
  have hdrop := ComputableInPolyTime.bitsDropWithInput hbits (ComputableInPolyTime.const 2)
  have hpid : ComputableInPolyTime (fun a : CQAtom => bitsToNat (unframe ((encCQAtom a).drop 2)))
      encCQAtom encNat :=
    poly_bitsToNat.comp (ComputableInPolyTime.unframe.comp hdrop)
  exact (ComputableInPolyTime.ite hb0 hpid
    (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq fun a => by
    congr 1
    cases a with
    | top _ | bot _ => rfl
    | concept c t =>
      simp [encCQAtom_def, mkEnc_def, serializeCQAtom_eq3, encPair_apply, unframe_frame_append,
        bitsToNat_bits, cqAtomPred]
    | role r t₁ t₂ =>
      simp [encCQAtom_def, mkEnc_def, serializeCQAtom_eq4, encPair_apply, unframe_frame_append,
        bitsToNat_bits, cqAtomPred]

theorem poly_cqAtomTerm1 : ComputableInPolyTime cqAtomTerm1 encCQAtom encTerm := by
  have hbits : ComputableInPolyTime (fun a : CQAtom => encCQAtom a) encCQAtom encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hb0 := ComputableInPolyTime.bitsGetDWithInput hbits (ComputableInPolyTime.const 0) false
  have hb1 := ComputableInPolyTime.bitsGetDWithInput hbits (ComputableInPolyTime.const 1) false
  have hdrop := ComputableInPolyTime.bitsDropWithInput hbits (ComputableInPolyTime.const 2)
  have hrest := ComputableInPolyTime.dropFrame.comp hdrop
  have hr1 := ComputableInPolyTime.unframe.comp hrest
  exact (ComputableInPolyTime.ite hb0
    (ComputableInPolyTime.ite hb1 hr1 hrest) hdrop).of_enc_eq fun a => by
    cases a with
    | top t | bot t => rfl
    | concept c t =>
      simp [encCQAtom_def, mkEnc_def, serializeCQAtom_eq3,
        encPair_apply, dropFrame_frame_append, cqAtomTerm1]
    | role r t₁ t₂ =>
      simp [encCQAtom_def, mkEnc_def, serializeCQAtom_eq4, encPair_apply, dropFrame_frame_append,
        unframe_frame_append, cqAtomTerm1]

theorem poly_cqAtomTerm2 : ComputableInPolyTime cqAtomTerm2 encCQAtom encTerm := by
  have hbits : ComputableInPolyTime (fun a : CQAtom => encCQAtom a) encCQAtom encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hb0 := ComputableInPolyTime.bitsGetDWithInput hbits (ComputableInPolyTime.const 0) false
  have hb1 := ComputableInPolyTime.bitsGetDWithInput hbits (ComputableInPolyTime.const 1) false
  have hdrop := ComputableInPolyTime.bitsDropWithInput hbits (ComputableInPolyTime.const 2)
  have hrest := ComputableInPolyTime.dropFrame.comp hdrop
  have hr2 := ComputableInPolyTime.dropFrame.comp hrest
  exact (ComputableInPolyTime.ite hb0
    (ComputableInPolyTime.ite hb1 hr2 hrest) hdrop).of_enc_eq fun a => by
    cases a with
    | top t | bot t => rfl
    | concept c t =>
      simp [encCQAtom_def, mkEnc_def, serializeCQAtom_eq3,
        encPair_apply, dropFrame_frame_append, cqAtomTerm2]
    | role r t₁ t₂ =>
      simp [encCQAtom_def, mkEnc_def,
        serializeCQAtom_eq4, encPair_apply, dropFrame_frame_append, cqAtomTerm2]

/-- Bit-string encoding of `HornALCHOIQAxiom`. -/
@[expose]
def encHornALCHOIQAxiom : HornALCHOIQAxiom ↪ List Bool :=
  mkEnc (fun
    | .conj lhs rhs => false :: false :: false ::
        encPair (encList encNat) (encOption encNat) (lhs, rhs)
    | .exR c r d => false :: false :: true ::
        encPair encNat (encPair encNat encNat) (c, (r, d))
    | .exL r c d => false :: true :: false ::
        encPair encNat (encPair encNat encNat) (r, (c, d))
    | .func c r d => false :: true :: true ::
        encPair encNat (encPair encNat encNat) (c, (r, d))
    | .nomR c a => true :: false :: false :: encPair encNat encNat (c, a)
    | .roleSub r s => true :: false :: true :: encPair encNat encNat (r, s)
    | .nomL a c => true :: true :: false :: encPair encNat encNat (a, c))
  fun a b h => by
    cases a <;> cases b <;>
      simp only [List.cons.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false,
        and_false, false_and] at h
    · have h' := (encPair (encList encNat) (encOption encNat)).injective h
      simp only [Prod.mk.injEq] at h'; rw [h'.1, h'.2]
    · have h' := (encPair encNat (encPair encNat encNat)).injective h
      simp only [Prod.mk.injEq] at h'; rw [h'.1, h'.2.1, h'.2.2]
    · have h' := (encPair encNat (encPair encNat encNat)).injective h
      simp only [Prod.mk.injEq] at h'; rw [h'.1, h'.2.1, h'.2.2]
    · have h' := (encPair encNat (encPair encNat encNat)).injective h
      simp only [Prod.mk.injEq] at h'; rw [h'.1, h'.2.1, h'.2.2]
    · have h' := (encPair encNat encNat).injective h
      simp only [Prod.mk.injEq] at h'; rw [h'.1, h'.2]
    · have h' := (encPair encNat encNat).injective h
      simp only [Prod.mk.injEq] at h'; rw [h'.1, h'.2]
    · have h' := (encPair encNat encNat).injective h
      simp only [Prod.mk.injEq] at h'; rw [h'.1, h'.2]

/-- Bit-string encoding of `ParsedSROIQItem`. -/
@[expose]
def encParsedSROIQItem : ParsedSROIQItem ↪ List Bool :=
  mkEnc (fun
    | .ax a => false :: false :: encHornALCHOIQAxiom a
    | .inv r => false :: true :: encNat r
    | .chain c => true :: false :: encPair encNat (encPair encNat encNat) c)
  fun a b h => by
    cases a <;> cases b <;>
      simp only [List.cons.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false,
        and_false, false_and] at h
    · exact congrArg ParsedSROIQItem.ax (encHornALCHOIQAxiom.injective h)
    · exact congrArg ParsedSROIQItem.inv (encNat.injective h)
    · exact congrArg ParsedSROIQItem.chain
        ((encPair encNat (encPair encNat encNat)).injective h)

/-- Bit-string encoding of `HornALCHOIQTBox`. -/
@[expose]
def encHornALCHOIQTBox : HornALCHOIQTBox ↪ List Bool :=
  mkEnc (fun T =>
    encPair (encList encNat)
      (encPair (encList encNat) (encPair (encList encNat) (encList encHornALCHOIQAxiom)))
      (T.concepts, (T.roles, (T.inds, T.axioms))))
  fun a b h => by
    have h' := (encPair (encList encNat)
      (encPair (encList encNat)
        (encPair (encList encNat) (encList encHornALCHOIQAxiom)))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

/-- Bit-string encoding of `HornSROIQTBox`. -/
@[expose]
def encHornSROIQTBox : HornSROIQTBox ↪ List Bool :=
  mkEnc (fun T =>
    encPair encHornALCHOIQTBox (encList (encPair encNat (encPair encNat encNat)))
      (T.base, T.roleChains))
  fun a b h => by
    have h' := (encPair encHornALCHOIQTBox
      (encList (encPair encNat (encPair encNat encNat)))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]

/-- Bit-string encoding of `RoleNFA` (states in unary for direct bounded iteration). -/
@[expose]
def encRoleNFA : RoleNFA ↪ List Bool :=
  mkEnc (fun A =>
    encPair encUnary (encList (encPair encUnary (encPair (encOption encNat) encUnary)))
      (A.numStates, A.edges))
  fun a b h => by
    have h' := (encPair encUnary
      (encList (encPair encUnary (encPair (encOption encNat) encUnary)))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]

/-- Tag of a `HornALCHOIQAxiom`: `0..6` for `conj, exR, exL, func, nomR, roleSub, nomL`. -/
@[expose]
def axTag : HornALCHOIQAxiom → ℕ
  | .conj _ _ => 0
  | .exR _ _ _ => 1
  | .exL _ _ _ => 2
  | .func _ _ _ => 3
  | .nomR _ _ => 4
  | .roleSub _ _ => 5
  | .nomL _ _ => 6

/-- Extract `lhs` of a `conj` axiom (empty for others). -/
@[expose]
def axConjLhs : HornALCHOIQAxiom → List ℕ
  | .conj lhs _ => lhs
  | _ => []

/-- Extract `rhs` of a `conj` axiom (`none` for others). -/
@[expose]
def axConjRhs : HornALCHOIQAxiom → Option ℕ
  | .conj _ rhs => rhs
  | _ => none

/-- First `ℕ` payload of a non-`conj` `HornALCHOIQAxiom`. -/
@[expose]
def axArg1 : HornALCHOIQAxiom → ℕ
  | .conj _ _ => 0
  | .exR c _ _ | .exL c _ _ | .func c _ _ | .nomR c _ | .roleSub c _ | .nomL c _ => c

/-- Second `ℕ` payload of a non-`conj` `HornALCHOIQAxiom`. -/
@[expose]
def axArg2 : HornALCHOIQAxiom → ℕ
  | .conj _ _ => 0
  | .exR _ r _ | .exL _ r _ | .func _ r _ | .nomR _ r | .roleSub _ r | .nomL _ r => r

/-- Third `ℕ` payload of a ternary `HornALCHOIQAxiom`. -/
@[expose]
def axArg3 : HornALCHOIQAxiom → ℕ
  | .exR _ _ d | .exL _ _ d | .func _ _ d => d
  | _ => 0

theorem poly_axTag : ComputableInPolyTime axTag encHornALCHOIQAxiom encUnary := by
  have hb : ComputableInPolyTime (fun a : HornALCHOIQAxiom => encHornALCHOIQAxiom a)
      encHornALCHOIQAxiom encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have b0 := ComputableInPolyTime.bitsGetDWithInput hb (ComputableInPolyTime.const 0) false
  have b1 := ComputableInPolyTime.bitsGetDWithInput hb (ComputableInPolyTime.const 1) false
  have b2 := ComputableInPolyTime.bitsGetDWithInput hb (ComputableInPolyTime.const 2) false
  exact (ComputableInPolyTime.ite b0
    (ComputableInPolyTime.ite b1 (ComputableInPolyTime.const 6)
      (ComputableInPolyTime.ite b2 (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 4)))
    (ComputableInPolyTime.ite b1
      (ComputableInPolyTime.ite b2 (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.ite b2 (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 0)))).of_enc_eq fun a => by
    congr 1; cases a <;> rfl

theorem poly_axConjLhs :
    ComputableInPolyTime axConjLhs encHornALCHOIQAxiom (encList encNat) := by
  have hb : ComputableInPolyTime (fun a : HornALCHOIQAxiom => encHornALCHOIQAxiom a)
      encHornALCHOIQAxiom encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have h0 := ComputableInPolyTime.unary_beq poly_axTag (ComputableInPolyTime.const 0)
  have hpay := ComputableInPolyTime.unframe.comp
    (ComputableInPolyTime.bitsDropWithInput hb (ComputableInPolyTime.const 3))
  exact (ComputableInPolyTime.ite h0 hpay
    (ComputableInPolyTime.const (encOut := encBits) (encList encNat []))).of_enc_eq fun a => by
    cases a with
    | conj lhs rhs =>
      simp [encHornALCHOIQAxiom, mkEnc_def, encPair_apply, unframe_frame_append, axTag, axConjLhs]
    | exR _ _ _ | exL _ _ _ | func _ _ _ | nomR _ _ | roleSub _ _ | nomL _ _ => rfl

theorem poly_axConjRhs :
    ComputableInPolyTime axConjRhs encHornALCHOIQAxiom (encOption encNat) := by
  have hb : ComputableInPolyTime (fun a : HornALCHOIQAxiom => encHornALCHOIQAxiom a)
      encHornALCHOIQAxiom encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have h0 := ComputableInPolyTime.unary_beq poly_axTag (ComputableInPolyTime.const 0)
  have hpay := ComputableInPolyTime.dropFrame.comp
    (ComputableInPolyTime.bitsDropWithInput hb (ComputableInPolyTime.const 3))
  exact (ComputableInPolyTime.ite h0 hpay
    (ComputableInPolyTime.const (encOut := encBits) (encOption encNat none))).of_enc_eq fun a => by
    cases a with
    | conj lhs rhs =>
      simp [encHornALCHOIQAxiom, mkEnc_def, encPair_apply, dropFrame_frame_append, axTag, axConjRhs]
    | exR _ _ _ | exL _ _ _ | func _ _ _ | nomR _ _ | roleSub _ _ | nomL _ _ => rfl

theorem poly_axArg1 : ComputableInPolyTime axArg1 encHornALCHOIQAxiom encNat := by
  have hb : ComputableInPolyTime (fun a : HornALCHOIQAxiom => encHornALCHOIQAxiom a)
      encHornALCHOIQAxiom encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have h0 := ComputableInPolyTime.unary_beq poly_axTag (ComputableInPolyTime.const 0)
  have hpay := poly_bitsToNat.comp (ComputableInPolyTime.unframe.comp
    (ComputableInPolyTime.bitsDropWithInput hb (ComputableInPolyTime.const 3)))
  exact (ComputableInPolyTime.ite h0
    (ComputableInPolyTime.const (encOut := encNat) 0) hpay).of_enc_eq fun a => by
    congr 1
    cases a <;> try rfl
    all_goals simp [encHornALCHOIQAxiom, mkEnc_def, encPair_apply, unframe_frame_append,
      bitsToNat_bits, axTag, axArg1]

theorem poly_axArg2 : ComputableInPolyTime axArg2 encHornALCHOIQAxiom encNat := by
  have hb : ComputableInPolyTime (fun a : HornALCHOIQAxiom => encHornALCHOIQAxiom a)
      encHornALCHOIQAxiom encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have h0 := ComputableInPolyTime.unary_beq poly_axTag (ComputableInPolyTime.const 0)
  have hlt4 := poly_unary_lt' poly_axTag (ComputableInPolyTime.const 4)
  have hdrop := ComputableInPolyTime.dropFrame.comp
    (ComputableInPolyTime.bitsDropWithInput hb (ComputableInPolyTime.const 3))
  have htern := poly_bitsToNat.comp (ComputableInPolyTime.unframe.comp hdrop)
  have hbin := poly_bitsToNat.comp hdrop
  exact (ComputableInPolyTime.ite h0
    (ComputableInPolyTime.const (encOut := encNat) 0)
    (ComputableInPolyTime.ite hlt4 htern hbin)).of_enc_eq fun a => by
    congr 1
    cases a <;> try rfl
    all_goals simp [encHornALCHOIQAxiom, mkEnc_def, encPair_apply, unframe_frame_append,
      dropFrame_frame_append, bitsToNat_bits, axTag, axArg2]

theorem poly_axArg3 : ComputableInPolyTime axArg3 encHornALCHOIQAxiom encNat := by
  have hb : ComputableInPolyTime (fun a : HornALCHOIQAxiom => encHornALCHOIQAxiom a)
      encHornALCHOIQAxiom encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have h0 := ComputableInPolyTime.unary_beq poly_axTag (ComputableInPolyTime.const 0)
  have hlt4 := poly_unary_lt' poly_axTag (ComputableInPolyTime.const 4)
  have hdrop := ComputableInPolyTime.dropFrame.comp
    (ComputableInPolyTime.dropFrame.comp
      (ComputableInPolyTime.bitsDropWithInput hb (ComputableInPolyTime.const 3)))
  have htern := poly_bitsToNat.comp hdrop
  exact (ComputableInPolyTime.ite h0
    (ComputableInPolyTime.const (encOut := encNat) 0)
    (ComputableInPolyTime.ite hlt4 htern
      (ComputableInPolyTime.const (encOut := encNat) 0))).of_enc_eq fun a => by
    congr 1
    cases a <;> try rfl
    all_goals simp [encHornALCHOIQAxiom, mkEnc_def, encPair_apply, dropFrame_frame_append,
      bitsToNat_bits, axTag, axArg3]

/-- Poly-time constructors for `HornALCHOIQAxiom`. -/
theorem poly_ax_conj :
    ComputableInPolyTime (fun p : List ℕ × Option ℕ => HornALCHOIQAxiom.conj p.1 p.2)
      (encPair (encList encNat) (encOption encNat)) encHornALCHOIQAxiom :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encIn := encPair (encList encNat) (encOption encNat))
      [false, false, false])
    (ComputableInPolyTime.of_eq (f := encPair (encList encNat) (encOption encNat))
      (encOut := encBits) fun _ => rfl)).of_enc_eq fun _ => rfl

theorem poly_ax_exR :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => HornALCHOIQAxiom.exR p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encHornALCHOIQAxiom :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encIn := encPair encNat (encPair encNat encNat))
      [false, false, true])
    (ComputableInPolyTime.of_eq (f := encPair encNat (encPair encNat encNat))
      (encOut := encBits) fun _ => rfl)).of_enc_eq fun _ => rfl

theorem poly_ax_exL :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => HornALCHOIQAxiom.exL p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encHornALCHOIQAxiom :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encIn := encPair encNat (encPair encNat encNat))
      [false, true, false])
    (ComputableInPolyTime.of_eq (f := encPair encNat (encPair encNat encNat))
      (encOut := encBits) fun _ => rfl)).of_enc_eq fun _ => rfl

theorem poly_ax_func :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => HornALCHOIQAxiom.func p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encHornALCHOIQAxiom :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encIn := encPair encNat (encPair encNat encNat))
      [false, true, true])
    (ComputableInPolyTime.of_eq (f := encPair encNat (encPair encNat encNat))
      (encOut := encBits) fun _ => rfl)).of_enc_eq fun _ => rfl

theorem poly_ax_nomR :
    ComputableInPolyTime (fun p : ℕ × ℕ => HornALCHOIQAxiom.nomR p.1 p.2)
      (encPair encNat encNat) encHornALCHOIQAxiom :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encIn := encPair encNat encNat) [true, false, false])
    (ComputableInPolyTime.of_eq (f := encPair encNat encNat)
      (encOut := encBits) fun _ => rfl)).of_enc_eq fun _ => rfl

theorem poly_ax_roleSub :
    ComputableInPolyTime (fun p : ℕ × ℕ => HornALCHOIQAxiom.roleSub p.1 p.2)
      (encPair encNat encNat) encHornALCHOIQAxiom :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encIn := encPair encNat encNat) [true, false, true])
    (ComputableInPolyTime.of_eq (f := encPair encNat encNat)
      (encOut := encBits) fun _ => rfl)).of_enc_eq fun _ => rfl

theorem poly_ax_nomL :
    ComputableInPolyTime (fun p : ℕ × ℕ => HornALCHOIQAxiom.nomL p.1 p.2)
      (encPair encNat encNat) encHornALCHOIQAxiom :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encIn := encPair encNat encNat) [true, true, false])
    (ComputableInPolyTime.of_eq (f := encPair encNat encNat)
      (encOut := encBits) fun _ => rfl)).of_enc_eq fun _ => rfl

/-- Poly-time projections & constructors for `HornALCHOIQTBox`, `HornSROIQTBox`, `RoleNFA`. -/
private theorem poly_alchoiq_unpack :
    ComputableInPolyTime (fun T : HornALCHOIQTBox => (T.concepts, (T.roles, (T.inds, T.axioms))))
      encHornALCHOIQTBox
      (encPair (encList encNat)
        (encPair (encList encNat) (encPair (encList encNat) (encList encHornALCHOIQAxiom)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_alchoiq_concepts :
    ComputableInPolyTime HornALCHOIQTBox.concepts encHornALCHOIQTBox (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp poly_alchoiq_unpack

theorem poly_alchoiq_roles :
    ComputableInPolyTime HornALCHOIQTBox.roles encHornALCHOIQTBox (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_alchoiq_unpack)

theorem poly_alchoiq_inds :
    ComputableInPolyTime HornALCHOIQTBox.inds encHornALCHOIQTBox (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_alchoiq_unpack))

theorem poly_alchoiq_axioms :
    ComputableInPolyTime HornALCHOIQTBox.axioms encHornALCHOIQTBox (encList encHornALCHOIQAxiom) :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp poly_alchoiq_unpack))

theorem poly_alchoiq_mk :
    ComputableInPolyTime
      (fun p : List ℕ × (List ℕ × (List ℕ × List HornALCHOIQAxiom)) =>
        HornALCHOIQTBox.mk p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encList encNat)
        (encPair (encList encNat) (encPair (encList encNat) (encList encHornALCHOIQAxiom))))
      encHornALCHOIQTBox :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_sroiq_unpack :
    ComputableInPolyTime (fun T : HornSROIQTBox => (T.base, T.roleChains))
      encHornSROIQTBox
      (encPair encHornALCHOIQTBox (encList (encPair encNat (encPair encNat encNat)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_sroiq_base :
    ComputableInPolyTime HornSROIQTBox.base encHornSROIQTBox encHornALCHOIQTBox :=
  (ComputableInPolyTime.fst _ _).comp poly_sroiq_unpack

theorem poly_sroiq_roleChains :
    ComputableInPolyTime HornSROIQTBox.roleChains encHornSROIQTBox
      (encList (encPair encNat (encPair encNat encNat))) :=
  (ComputableInPolyTime.snd _ _).comp poly_sroiq_unpack

theorem poly_sroiq_mk :
    ComputableInPolyTime
      (fun p : HornALCHOIQTBox × List (ℕ × ℕ × ℕ) => HornSROIQTBox.mk p.1 p.2)
      (encPair encHornALCHOIQTBox (encList (encPair encNat (encPair encNat encNat))))
      encHornSROIQTBox :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_nfa_unpack :
    ComputableInPolyTime (fun A : RoleNFA => (A.numStates, A.edges))
      encRoleNFA
      (encPair encUnary (encList (encPair encUnary (encPair (encOption encNat) encUnary)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_nfa_numStates : ComputableInPolyTime RoleNFA.numStates encRoleNFA encUnary :=
  (ComputableInPolyTime.fst _ _).comp poly_nfa_unpack

theorem poly_nfa_edges :
    ComputableInPolyTime RoleNFA.edges encRoleNFA
      (encList (encPair encUnary (encPair (encOption encNat) encUnary))) :=
  (ComputableInPolyTime.snd _ _).comp poly_nfa_unpack

theorem poly_nfa_mk :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × Option ℕ × ℕ) => RoleNFA.mk p.1 p.2)
      (encPair encUnary (encList (encPair encUnary (encPair (encOption encNat) encUnary))))
      encRoleNFA :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem axArg3_eq4 :
    ∀ (x : HornALCHOIQAxiom),
      (∀ (c r d : ℕ), x = HornALCHOIQAxiom.exR c r d → False) →
        (∀ (r c d : ℕ), x = HornALCHOIQAxiom.exL r c d → False) →
          (∀ (c r d : ℕ), x = HornALCHOIQAxiom.func c r d → False) → axArg3 x = 0 :=
  axArg3.eq_4

theorem axConjLhs_eq2 :
    ∀ (x : HornALCHOIQAxiom),
      (∀ (lhs : List ℕ) (rhs : Option ℕ), x = HornALCHOIQAxiom.conj lhs rhs → False) →
        axConjLhs x = [] :=
  axConjLhs.eq_2

theorem axConjRhs_eq2 :
    ∀ (x : HornALCHOIQAxiom),
      (∀ (lhs : List ℕ) (rhs : Option ℕ), x = HornALCHOIQAxiom.conj lhs rhs → False) →
        axConjRhs x = none :=
  axConjRhs.eq_2

theorem axArg1_eq1 (lhs : List ℕ) (rhs : Option ℕ) :
    axArg1 (HornALCHOIQAxiom.conj lhs rhs) = 0 := rfl

theorem axArg1_eq2 (c r d : ℕ) :
    axArg1 (HornALCHOIQAxiom.exR c r d) = c := rfl

theorem axArg1_eq3 (r c d : ℕ) :
    axArg1 (HornALCHOIQAxiom.exL r c d) = r := rfl

theorem axArg1_eq4 (c r d : ℕ) :
    axArg1 (HornALCHOIQAxiom.func c r d) = c := rfl

theorem axArg1_eq5 (c a : ℕ) :
    axArg1 (HornALCHOIQAxiom.nomR c a) = c := rfl

theorem axArg1_eq6 (r s : ℕ) :
    axArg1 (HornALCHOIQAxiom.roleSub r s) = r := rfl

theorem axArg1_eq7 (a c : ℕ) :
    axArg1 (HornALCHOIQAxiom.nomL a c) = a := rfl

theorem axArg2_eq1 (lhs : List ℕ) (rhs : Option ℕ) :
    axArg2 (HornALCHOIQAxiom.conj lhs rhs) = 0 := rfl

theorem axArg2_eq2 (c r d : ℕ) :
    axArg2 (HornALCHOIQAxiom.exR c r d) = r := rfl

theorem axArg2_eq3 (r c d : ℕ) :
    axArg2 (HornALCHOIQAxiom.exL r c d) = c := rfl

theorem axArg2_eq4 (c r d : ℕ) :
    axArg2 (HornALCHOIQAxiom.func c r d) = r := rfl

theorem axArg2_eq5 (c a : ℕ) :
    axArg2 (HornALCHOIQAxiom.nomR c a) = a := rfl

theorem axArg2_eq6 (r s : ℕ) :
    axArg2 (HornALCHOIQAxiom.roleSub r s) = s := rfl

theorem axArg2_eq7 (a c : ℕ) :
    axArg2 (HornALCHOIQAxiom.nomL a c) = c := rfl

theorem axArg3_eq1 (c r d : ℕ) :
    axArg3 (HornALCHOIQAxiom.exR c r d) = d := rfl

theorem axArg3_eq2 (r c d : ℕ) :
    axArg3 (HornALCHOIQAxiom.exL r c d) = d := rfl

theorem axArg3_eq3 (c r d : ℕ) :
    axArg3 (HornALCHOIQAxiom.func c r d) = d := rfl

theorem axConjLhs_eq1 (lhs : List ℕ) (rhs : Option ℕ) :
    axConjLhs (HornALCHOIQAxiom.conj lhs rhs) = lhs := rfl

theorem axConjRhs_eq1 (lhs : List ℕ) (rhs : Option ℕ) :
    axConjRhs (HornALCHOIQAxiom.conj lhs rhs) = rhs := rfl

theorem axTag_eq1 (lhs : List ℕ) (rhs : Option ℕ) :
    axTag (HornALCHOIQAxiom.conj lhs rhs) = 0 := rfl

theorem axTag_eq2 (c r d : ℕ) :
    axTag (HornALCHOIQAxiom.exR c r d) = 1 := rfl

theorem axTag_eq3 (r c d : ℕ) :
    axTag (HornALCHOIQAxiom.exL r c d) = 2 := rfl

theorem axTag_eq4 (c r d : ℕ) :
    axTag (HornALCHOIQAxiom.func c r d) = 3 := rfl

theorem axTag_eq5 (c a : ℕ) :
    axTag (HornALCHOIQAxiom.nomR c a) = 4 := rfl

theorem axTag_eq6 (r s : ℕ) :
    axTag (HornALCHOIQAxiom.roleSub r s) = 5 := rfl

theorem axTag_eq7 (a c : ℕ) :
    axTag (HornALCHOIQAxiom.nomL a c) = 6 := rfl

theorem bitsToNat_def (bs : List Bool) :
    bitsToNat bs = (
  bs.reverse.foldl (fun acc b => acc + acc + if b then 1 else 0) 0
) := rfl

theorem cqAtomPred_eq1 (t : Term) :
    cqAtomPred (CQAtom.top t) = 0 := rfl

theorem cqAtomPred_eq2 (t : Term) :
    cqAtomPred (CQAtom.bot t) = 0 := rfl

theorem cqAtomPred_eq3 (c : ℕ) (t : Term) :
    cqAtomPred (CQAtom.concept c t) = c := rfl

theorem cqAtomPred_eq4 (r : ℕ) (t₁ t₂ : Term) :
    cqAtomPred (CQAtom.role r t₁ t₂) = r := rfl

theorem cqAtomTag_eq1 (t : Term) :
    cqAtomTag (CQAtom.top t) = 0 := rfl

theorem cqAtomTag_eq2 (t : Term) :
    cqAtomTag (CQAtom.bot t) = 1 := rfl

theorem cqAtomTag_eq3 (c : ℕ) (t : Term) :
    cqAtomTag (CQAtom.concept c t) = 2 := rfl

theorem cqAtomTag_eq4 (r : ℕ) (t₁ t₂ : Term) :
    cqAtomTag (CQAtom.role r t₁ t₂) = 3 := rfl

theorem cqAtomTerm1_eq1 (t : Term) :
    cqAtomTerm1 (CQAtom.top t) = t := rfl

theorem cqAtomTerm1_eq2 (t : Term) :
    cqAtomTerm1 (CQAtom.bot t) = t := rfl

theorem cqAtomTerm1_eq3 (c : ℕ) (t : Term) :
    cqAtomTerm1 (CQAtom.concept c t) = t := rfl

theorem cqAtomTerm1_eq4 (r : ℕ) (t₁ t₂ : Term) :
    cqAtomTerm1 (CQAtom.role r t₁ t₂) = t₁ := rfl

theorem cqAtomTerm2_eq1 (t : Term) :
    cqAtomTerm2 (CQAtom.top t) = t := rfl

theorem cqAtomTerm2_eq2 (t : Term) :
    cqAtomTerm2 (CQAtom.bot t) = t := rfl

theorem cqAtomTerm2_eq3 (c : ℕ) (t : Term) :
    cqAtomTerm2 (CQAtom.concept c t) = t := rfl

theorem cqAtomTerm2_eq4 (r : ℕ) (t₁ t₂ : Term) :
    cqAtomTerm2 (CQAtom.role r t₁ t₂) = t₂ := rfl

theorem encHornALCHOIQTBox_def :
    encHornALCHOIQTBox = (
  mkEnc (fun T =>
    encPair (encList encNat)
      (encPair (encList encNat) (encPair (encList encNat) (encList encHornALCHOIQAxiom)))
      (T.concepts, (T.roles, (T.inds, T.axioms))))
  fun a b h => by
    have h' := (encPair (encList encNat)
      (encPair (encList encNat)
        (encPair (encList encNat) (encList encHornALCHOIQAxiom)))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]
) := rfl

theorem encHornSROIQTBox_def :
    encHornSROIQTBox = (
  mkEnc (fun T =>
    encPair encHornALCHOIQTBox (encList (encPair encNat (encPair encNat encNat)))
      (T.base, T.roleChains))
  fun a b h => by
    have h' := (encPair encHornALCHOIQTBox
      (encList (encPair encNat (encPair encNat encNat)))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]
) := rfl

theorem encParsedSROIQItem_def :
    encParsedSROIQItem = (
  mkEnc (fun
    | .ax a => false :: false :: encHornALCHOIQAxiom a
    | .inv r => false :: true :: encNat r
    | .chain c => true :: false :: encPair encNat (encPair encNat encNat) c)
  fun a b h => by
    cases a <;> cases b <;>
      simp only [List.cons.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false,
        and_false, false_and] at h
    · exact congrArg ParsedSROIQItem.ax (encHornALCHOIQAxiom.injective h)
    · exact congrArg ParsedSROIQItem.inv (encNat.injective h)
    · exact congrArg ParsedSROIQItem.chain
        ((encPair encNat (encPair encNat encNat)).injective h)
) := rfl

theorem encRoleNFA_def :
    encRoleNFA = (
  mkEnc (fun A =>
    encPair encUnary (encList (encPair encUnary (encPair (encOption encNat) encUnary)))
      (A.numStates, A.edges))
  fun a b h => by
    have h' := (encPair encUnary
      (encList (encPair encUnary (encPair (encOption encNat) encUnary)))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]
) := rfl

theorem finsetToMask_def {k : ℕ} (S : Finset (Fin k)) : finsetToMask S = ∑ i ∈ S, 2 ^ i.1 := rfl

end Papers.arxiv_2203_09361
