module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "An $2\sqrt{k}$-approximation
   algorithm for minimum power $k$ edge disjoint $st$ -paths", arXiv:2208.09373,
   https://arxiv.org/abs/2208.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09373.Algorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
# Polynomial-Time Complexity of the $2\sqrt{2k}$-Approximation Algorithm (Theorem `t2`)

This module proves that the executable Successive Shortest Path algorithm `minPowerKEDPAlgo`
defined in `BellmanFord.lean` and verified to achieve approximation ratio $2\sqrt{2k}$ in
`Algorithm.lean` is formally computable in deterministic polynomial time on a multi-tape Turing
machine (`Turing.MultiTapeTM.ComputableInPolyTime`) under the standard graph encoding
`encMinPowerKEDPInstance` (explicit vertex count `numVerts` in unary, binary edge endpoints,
binary non-negative integer edge weights, and binary `s`, `t`, `k`).

## Main definitions

* `Papers.arxiv_2208_09373.encMinPowerKEDPInstance`: Turing-machine bit-string encoding of
  `MinPowerKEDPInstance` with unary `numVerts` and binary `edges`, `s`, `t`, `k`.

## Main results

* `Papers.arxiv_2208_09373.computableInPolyTime_minPowerKEDPAlgo`:
  `minPowerKEDPAlgo` is computable in deterministic multi-tape Turing-machine polynomial time.
* `Papers.arxiv_2208_09373.theorem_t2_polyTime_approx`: Theorem `t2` of `main.tex:138-140,
  159-166`, combining multi-tape Turing-machine polynomial time with the $2\sqrt{2k}$-approximation
  guarantee for `Min-Power k-EDP`.
-/

public section

namespace Papers.arxiv_2208_09373

open Turing MultiTapeTM ComputableInPolyTime Cslib

/-- Standard Turing-machine encoding of `MinPowerKEDPInstance`: explicit vertex count `numVerts` in
unary, weighted edge list `edges` with binary endpoints and binary costs, and binary `s`, `t`, `k`.
-/
enc_structure encMinPowerKEDPInstance : MinPowerKEDPInstance where
  numVerts : encUnary,
  edges : (encList (encPair (encPair encNat encNat) encNat)),
  s : encNat,
  t : encNat,
  k : encNat

/-! ### Part 1: Encoding-length bounds and elementary lookups -/

private lemma length_encOption_le {α : Type} (enc : α ↪ List Bool) (o : Option α) {b : ℕ}
    (h : ∀ a, o = some a → (enc a).length ≤ b) :
    (encOption enc o).length ≤ b + 1 := by
  cases o with
  | none => simp
  | some a =>
    have ha := h a rfl
    simp only [encOption_some, List.length_cons]
    omega

private lemma numVerts_le_encLen (I : MinPowerKEDPInstance) :
    I.numVerts ≤ (encMinPowerKEDPInstance I).length := by
  simpa only [encUnary_apply, List.length_replicate] using
    encMinPowerKEDPInstance_numVerts_length_le I

private lemma findEdgeCost_size_le_encLen (I : MinPowerKEDPInstance) (u v : ℕ) :
    (findEdgeCost I u v).size ≤ (encMinPowerKEDPInstance I).length := by
  rcases findEdgeCost_eq_zero_or_mem I u v with h0 | ⟨e, he, hval⟩
  · rw [h0]; simp
  · rw [← hval]
    have h1 := SizedListEncoding.length_elem_le
      (encA := encPair (encPair encNat encNat) encNat)
      (encL := encList (encPair (encPair encNat encNat) encNat)) I.edges e he
    have h2 := encMinPowerKEDPInstance_edges_length_le I
    have h3 : (encNat e.2).length ≤ (encPair (encPair encNat encNat) encNat e).length := by
      simp only [length_encPair]
      omega
    have h4 : e.2.size = (encNat e.2).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]
    omega

private lemma resWeight_size_le_encLen (I : MinPowerKEDPInstance) (f : List Bool) (u v : ℕ) :
    (resWeight I f u v).natAbs.size ≤ (encMinPowerKEDPInstance I).length := by
  rw [resWeight_natAbs]
  exact findEdgeCost_size_le_encLen I u v

attribute [local irreducible] encMinPowerKEDPInstance encIntBin encNat encUnary encList encPair
  encOption encBool

private theorem poly_edgeMatch :
    ComputableInPolyTime
      (fun q : ((MinPowerKEDPInstance × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
        (q.2.1.1 == q.1.1.2 && q.2.1.2 == q.1.2) || (q.2.1.1 == q.1.2 && q.2.1.2 == q.1.1.2))
      (encPair (encPair (encPair encMinPowerKEDPInstance encNat) encNat)
        (encPair (encPair encNat encNat) encNat)) encBool := by
  let encQ := encPair (encPair (encPair encMinPowerKEDPInstance encNat) encNat)
    (encPair (encPair encNat encNat) encNat)
  have q : ComputableInPolyTime id encQ encQ := id'
  have hu := q.fst'.fst'.snd'
  have hv := q.fst'.snd'
  have ha := q.snd'.fst'.fst'
  have hb := q.snd'.fst'.snd'
  exact bool_or' (bool_and' (ha.beq hu) (hb.beq hv)) (bool_and' (ha.beq hv) (hb.beq hu))

private theorem poly_adjBool_nat :
    ComputableInPolyTime (fun p : (MinPowerKEDPInstance × ℕ) × ℕ ↦ adjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encMinPowerKEDPInstance encNat) encNat) encBool := by
  let encP := encPair (encPair encMinPowerKEDPInstance encNat) encNat
  have p : ComputableInPolyTime id encP encP := id'
  have hne := p.fst'.snd'.bne p.snd'
  have hedges := encMinPowerKEDPInstance_edges_polyTime p.fst'.fst'
  exact bool_and' hne (anyWithInput hedges poly_edgeMatch)

private theorem poly_adjBool_unary :
    ComputableInPolyTime (fun p : (MinPowerKEDPInstance × ℕ) × ℕ ↦ adjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encMinPowerKEDPInstance encUnary) encUnary) encBool := by
  let encP := encPair (encPair encMinPowerKEDPInstance encUnary) encUnary
  have p : ComputableInPolyTime id encP encP := id'
  exact poly_adjBool_nat.comp
    ((p.fst'.fst'.prod (unary_to_binary.comp p.fst'.snd')).prod (unary_to_binary.comp p.snd'))

private theorem poly_findEdgeCost_nat :
    ComputableInPolyTime (fun p : (MinPowerKEDPInstance × ℕ) × ℕ ↦ findEdgeCost p.1.1 p.1.2 p.2)
      (encPair (encPair encMinPowerKEDPInstance encNat) encNat) encNat := by
  let encP := encPair (encPair encMinPowerKEDPInstance encNat) encNat
  have p : ComputableInPolyTime id encP encP := id'
  have hfind := findWithInput
    (test := fun p e ↦ (e.1.1 == p.1.2 && e.1.2 == p.2) || (e.1.1 == p.2 && e.1.2 == p.1.2))
    (encMinPowerKEDPInstance_edges_polyTime p.fst'.fst') poly_edgeMatch
  let encR := encPair encP (encPair (encPair encNat encNat) encNat)
  have r : ComputableInPolyTime id encR encR := id'
  exact hfind.optionElimWithInput (const 0) r.snd'.snd'

private theorem poly_findEdgeCost_unary :
    ComputableInPolyTime (fun p : (MinPowerKEDPInstance × ℕ) × ℕ ↦ findEdgeCost p.1.1 p.1.2 p.2)
      (encPair (encPair encMinPowerKEDPInstance encUnary) encUnary) encNat := by
  let encP := encPair (encPair encMinPowerKEDPInstance encUnary) encUnary
  have p : ComputableInPolyTime id encP encP := id'
  exact poly_findEdgeCost_nat.comp
    ((p.fst'.fst'.prod (unary_to_binary.comp p.fst'.snd')).prod (unary_to_binary.comp p.snd'))

private theorem poly_flowGet :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × ℕ) ↦ flowGet p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encList encBool)) (encPair encUnary encUnary)) encBool := by
  let encP := encPair (encPair encUnary (encList encBool)) (encPair encUnary encUnary)
  have p : ComputableInPolyTime id encP encP := id'
  exact listGetDWithInput p.fst'.snd' (unary_add' (unary_mul' p.snd'.fst' p.fst'.fst') p.snd'.snd')
    false

private theorem poly_flowGet_comp {α : Type} {enc : α ↪ List Bool}
    {n u v : α → ℕ} {f : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hf : ComputableInPolyTime f enc (encList encBool))
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x ↦ flowGet (n x) (f x) (u x) (v x)) enc encBool :=
  poly_flowGet.comp ((hn.prod hf).prod (hu.prod hv))

private theorem poly_resAvail :
    ComputableInPolyTime
      (fun p : (MinPowerKEDPInstance × List Bool) × (ℕ × ℕ) ↦ resAvail p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encMinPowerKEDPInstance (encList encBool)) (encPair encUnary encUnary))
      encBool := by
  let encP := encPair (encPair encMinPowerKEDPInstance (encList encBool))
    (encPair encUnary encUnary)
  have p : ComputableInPolyTime id encP encP := id'
  have hadj := poly_adjBool_unary.comp ((p.fst'.fst'.prod p.snd'.fst').prod p.snd'.snd')
  have hfl := poly_flowGet_comp (encMinPowerKEDPInstance_numVerts_polyTime p.fst'.fst')
    p.fst'.snd' p.snd'.fst' p.snd'.snd'
  exact bool_and' hadj (bool_not.comp hfl)

private theorem poly_resAvail_comp {α : Type} {enc : α ↪ List Bool}
    {I : α → MinPowerKEDPInstance} {f : α → List Bool} {u v : α → ℕ}
    (hI : ComputableInPolyTime I enc encMinPowerKEDPInstance)
    (hf : ComputableInPolyTime f enc (encList encBool))
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x ↦ resAvail (I x) (f x) (u x) (v x)) enc encBool :=
  poly_resAvail.comp ((hI.prod hf).prod (hu.prod hv))

private theorem poly_resWeight :
    ComputableInPolyTime
      (fun p : (MinPowerKEDPInstance × List Bool) × (ℕ × ℕ) ↦ resWeight p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encMinPowerKEDPInstance (encList encBool)) (encPair encUnary encUnary))
      encIntBin := by
  let encP := encPair (encPair encMinPowerKEDPInstance (encList encBool))
    (encPair encUnary encUnary)
  have p : ComputableInPolyTime id encP encP := id'
  have hfl := poly_flowGet_comp (encMinPowerKEDPInstance_numVerts_polyTime p.fst'.fst')
    p.fst'.snd' p.snd'.snd' p.snd'.fst'
  have hcost := intBin_natCast.comp <|
    poly_findEdgeCost_unary.comp ((p.fst'.fst'.prod p.snd'.fst').prod p.snd'.snd')
  exact hfl.ite' (intBin_neg.comp hcost) hcost

private theorem poly_resWeight_comp {α : Type} {enc : α ↪ List Bool}
    {I : α → MinPowerKEDPInstance} {f : α → List Bool} {u v : α → ℕ}
    (hI : ComputableInPolyTime I enc encMinPowerKEDPInstance)
    (hf : ComputableInPolyTime f enc (encList encBool))
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x ↦ resWeight (I x) (f x) (u x) (v x)) enc encIntBin :=
  poly_resWeight.comp ((hI.prod hf).prod (hu.prod hv))

private theorem poly_optMin :
    ComputableInPolyTime (fun p : Option ℤ × Option ℤ ↦ optMin p.1 p.2)
      (encPair (encOption encIntBin) (encOption encIntBin)) (encOption encIntBin) := by
  have hEq : (fun p : Option ℤ × Option ℤ ↦ optMin p.1 p.2) =
      fun p ↦ p.1.elim p.2 (fun x ↦
        p.2.elim (some x) (fun y ↦ if decide (x ≤ y) then some x else some y)) := by
    funext ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [hEq]
  let encP := encPair (encOption encIntBin) (encOption encIntBin)
  have p : ComputableInPolyTime id encP encP := id'
  let encQ := encPair encP encIntBin
  have q : ComputableInPolyTime id encQ encQ := id'
  let encR := encPair encQ encIntBin
  have r : ComputableInPolyTime id encR encR := id'
  have hinner : ComputableInPolyTime
      (fun r : ((Option ℤ × Option ℤ) × ℤ) × ℤ ↦
        if decide (r.1.2 ≤ r.2) then some r.1.2 else some r.2) encR (encOption encIntBin) :=
    (intBin_le' r.fst'.snd' r.snd').ite'
      ((optionSome encIntBin).comp r.fst'.snd') ((optionSome encIntBin).comp r.snd')
  have hmid : ComputableInPolyTime
      (fun q : (Option ℤ × Option ℤ) × ℤ ↦
        q.1.2.elim (some q.2) (fun y ↦ if decide (q.2 ≤ y) then some q.2 else some y))
      encQ (encOption encIntBin) :=
    q.fst'.snd'.optionElimWithInput ((optionSome encIntBin).comp q.snd') hinner
  exact p.fst'.optionElimWithInput p.snd' hmid

/-! ### Part 2: Bellman–Ford relaxation and layer history -/

private lemma foldl_relaxVertex_bound (I : MinPowerKEDPInstance) (f : List Bool)
    (prev : List (Option ℤ)) (v : ℕ) (us : List ℕ) (acc : Option ℤ)
    (hacc : ∀ d, acc = some d →
      d.natAbs.size ≤ (encList (encOption encIntBin) prev).length +
        (encMinPowerKEDPInstance I).length + 1) :
    ∀ d, (us.foldl (fun best u ↦
      if resAvail I f u v then
        (prev.getD u none).elim best (fun du ↦ optMin best (some (du + resWeight I f u v)))
      else best) acc) = some d →
      d.natAbs.size ≤ (encList (encOption encIntBin) prev).length +
        (encMinPowerKEDPInstance I).length + 1 := by
  induction us generalizing acc with
  | nil => exact hacc
  | cons u rest ih =>
    apply ih
    intro d hd
    by_cases hav : resAvail I f u v = true
    · simp only [hav, ↓reduceIte] at hd
      cases hdu : prev.getD u none with
      | none =>
        rw [hdu, Option.elim_none] at hd
        exact hacc d hd
      | some du =>
        rw [hdu, Option.elim_some] at hd
        rcases optMin_eq_left_or_right acc (some (du + resWeight I f u v)) with hL | hR
        · exact hacc d (hL.symm.trans hd)
        · have hdeq : d = du + resWeight I f u v := Option.some.inj (hd.symm.trans hR)
          subst hdeq
          have hmem : some du ∈ prev := by
            rw [List.getD_eq_getElem?_getD] at hdu
            cases hget : prev[u]? with
            | none => rw [hget] at hdu; simp at hdu
            | some x =>
              rw [hget] at hdu
              simp only [Option.getD_some] at hdu
              subst hdu
              exact List.mem_of_getElem? hget
          have hdu_len : du.natAbs.size ≤ (encList (encOption encIntBin) prev).length := by
            have h1 := SizedListEncoding.length_elem_le
              (encA := encOption encIntBin) (encL := encList (encOption encIntBin)) prev _ hmem
            simp only [encOption_some, List.length_cons, length_encIntBin] at h1
            omega
          have hw_len := resWeight_size_le_encLen I f u v
          have hadd := Int.size_natAbs_add_le du (resWeight I f u v)
          omega
    · simp only [hav, Bool.false_eq_true, ↓reduceIte] at hd
      exact hacc d hd

private theorem poly_relaxVertex :
    ComputableInPolyTime
      (fun p : ((MinPowerKEDPInstance × List Bool) × List (Option ℤ)) × ℕ ↦
        relaxVertex p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMinPowerKEDPInstance (encList encBool))
        (encList (encOption encIntBin))) encUnary)
      (encOption encIntBin) := by
  let encIn := encPair (encPair (encPair encMinPowerKEDPInstance (encList encBool))
    (encList (encOption encIntBin))) encUnary
  let stepFn : (((MinPowerKEDPInstance × List Bool) × List (Option ℤ)) × ℕ) →
      Option ℤ → ℕ → Option ℤ :=
    fun p best u ↦
      if resAvail p.1.1.1 p.1.1.2 u p.2 then
        (p.1.2.getD u none).elim best (fun du ↦
          optMin best (some (du + resWeight p.1.1.1 p.1.1.2 u p.2)))
      else best
  have p : ComputableInPolyTime id encIn encIn := id'
  have hlist := range.comp (encMinPowerKEDPInstance_numVerts_polyTime p.fst'.fst'.fst')
  have hinit := listGetDWithInput p.fst'.snd' p.snd' none
  let encQ := encPair (encPair encIn (encOption encIntBin)) encUnary
  have q : ComputableInPolyTime id encQ encQ := id'
  have hstep : ComputableInPolyTime
      (fun q : ((((MinPowerKEDPInstance × List Bool) × List (Option ℤ)) × ℕ) × Option ℤ) × ℕ ↦
        stepFn q.1.1 q.1.2 q.2) encQ (encOption encIntBin) := by
    dsimp only [stepFn]
    have hcond := poly_resAvail_comp q.fst'.fst'.fst'.fst'.fst' q.fst'.fst'.fst'.fst'.snd'
      q.snd' q.fst'.fst'.snd'
    have hget := listGetDWithInput q.fst'.fst'.fst'.snd' q.snd' none
    let encR := encPair encQ encIntBin
    have r : ComputableInPolyTime id encR encR := id'
    have hwt := poly_resWeight_comp r.fst'.fst'.fst'.fst'.fst'.fst'
      r.fst'.fst'.fst'.fst'.fst'.snd' r.fst'.snd' r.fst'.fst'.fst'.snd'
    have hsum := (optionSome encIntBin).comp (intBin_add' r.snd' hwt)
    have hbody := poly_optMin.comp (r.fst'.fst'.snd'.prod hsum)
    exact hcond.ite' (hget.optionElimWithInput q.fst'.snd' hbody) q.fst'.snd'
  refine foldlWith (encIn := encIn) (encA := encUnary) (encB := encOption encIntBin)
    (encL := encList encUnary) (encP := encIn) id' hlist hinit hstep
    (B := fun p ↦ (encIn p).length + 4) (PolyBounded.self.add (.const 4)) ?_
  intro p i _
  have hinit_bd : ∀ d, p.1.2.getD p.2 none = some d →
      d.natAbs.size ≤ (encList (encOption encIntBin) p.1.2).length +
        (encMinPowerKEDPInstance p.1.1.1).length + 1 := by
    intro d hd
    rw [List.getD_eq_getElem?_getD] at hd
    cases hget : p.1.2[p.2]? with
    | none => rw [hget] at hd; simp at hd
    | some x =>
      rw [hget] at hd
      simp only [Option.getD_some] at hd
      subst hd
      have h1 := SizedListEncoding.length_elem_le
        (encA := encOption encIntBin) (encL := encList (encOption encIntBin)) p.1.2 _
        (List.mem_of_getElem? hget)
      simp only [encOption_some, List.length_cons, length_encIntBin] at h1
      omega
  have hbd := foldl_relaxVertex_bound p.1.1.1 p.1.1.2 p.1.2 p.2
    ((List.range p.1.1.1.numVerts).take i) (p.1.2.getD p.2 none) hinit_bd
  have hlen_sub : (encList (encOption encIntBin) p.1.2).length +
      (encMinPowerKEDPInstance p.1.1.1).length ≤ (encIn p).length := by
    dsimp only [encIn]
    simp only [length_encPair]
    omega
  refine (length_encOption_le encIntBin _ (b := (encIn p).length + 3) fun d hd ↦ ?_).trans
    (by omega)
  rw [length_encIntBin]
  have := hbd d hd
  omega

private theorem poly_initLayer :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ initLayer p.1 p.2)
      (encPair encUnary encUnary) (encList (encOption encIntBin)) := by
  let encQ := encPair (encPair encUnary encUnary) encUnary
  have q : ComputableInPolyTime id encQ encQ := id'
  have hmap : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ if q.2 == q.1.2 then some (0 : ℤ) else none)
      encQ (encOption encIntBin) :=
    (unary_beq q.snd' q.fst'.snd').ite' (const (some (0 : ℤ))) (const none)
  exact mapWithInput (range.comp (fst encUnary encUnary)) hmap

private theorem poly_relaxLayer :
    ComputableInPolyTime
      (fun p : (MinPowerKEDPInstance × List Bool) × List (Option ℤ) ↦
        relaxLayer p.1.1 p.1.2 p.2)
      (encPair (encPair encMinPowerKEDPInstance (encList encBool))
        (encList (encOption encIntBin)))
      (encList (encOption encIntBin)) := by
  let encP := encPair (encPair encMinPowerKEDPInstance (encList encBool))
    (encList (encOption encIntBin))
  have p : ComputableInPolyTime id encP encP := id'
  exact mapWithInput (range.comp (encMinPowerKEDPInstance_numVerts_polyTime p.fst'.fst'))
    poly_relaxVertex

private theorem poly_bellmanFordStep :
    ComputableInPolyTime
      (fun p : (MinPowerKEDPInstance × List Bool) × List (List (Option ℤ)) ↦
        bellmanFordStep p.1.1 p.1.2 p.2)
      (encPair (encPair encMinPowerKEDPInstance (encList encBool))
        (encList (encList (encOption encIntBin))))
      (encList (encList (encOption encIntBin))) := by
  let encP := encPair (encPair encMinPowerKEDPInstance (encList encBool))
    (encList (encList (encOption encIntBin)))
  have p : ComputableInPolyTime id encP encP := id'
  have hhd := listHeadDWithInput p.snd' (const [])
  exact (cons (encList (encOption encIntBin))).comp ((poly_relaxLayer.comp (p.fst'.prod hhd)).prod
    p.snd')

private lemma relaxLayer_iter_entry_size (I : MinPowerKEDPInstance) (f : List Bool) (sU : ℕ) :
    ∀ r : ℕ, ∀ x ∈ (relaxLayer I f)^[r] (initLayer I.numVerts sU),
      ∀ d : ℤ, x = some d → d.natAbs.size ≤ r + (encMinPowerKEDPInstance I).length := by
  intro r
  induction r with
  | zero =>
    intro x hx d hxd
    subst hxd
    obtain ⟨v, _, hv⟩ := (mem_initLayer_iff I.numVerts sU (some d)).mp hx
    split_ifs at hv with h
    obtain rfl := Option.some.inj hv
    simp
  | succ r ih =>
    intro x hx d hxd
    subst hxd
    rw [Function.iterate_succ_apply'] at hx
    obtain ⟨v, _, hv⟩ := (mem_relaxLayer_iff I f _ (some d)).mp hx
    set prev := (relaxLayer I f)^[r] (initLayer I.numVerts sU)
    rcases (relaxVertex_spec I f prev v).2.2 with hsame | ⟨u, _, _, du, hdu, heq⟩
    · have hget : prev.getD v none = some d := hsame.symm.trans hv.symm
      rw [List.getD_eq_getElem?_getD] at hget
      cases hq : prev[v]? with
      | none => rw [hq] at hget; simp at hget
      | some y =>
        rw [hq] at hget
        simp only [Option.getD_some] at hget
        subst hget
        have hle := ih (some d) (List.mem_of_getElem? hq) d rfl
        omega
    · have hdeq : d = du + resWeight I f u v := Option.some.inj (hv.trans heq)
      subst hdeq
      rw [List.getD_eq_getElem?_getD] at hdu
      cases hq : prev[u]? with
      | none => rw [hq] at hdu; simp at hdu
      | some y =>
        rw [hq] at hdu
        simp only [Option.getD_some] at hdu
        subst hdu
        have hdu_le := ih (some du) (List.mem_of_getElem? hq) du rfl
        have hw_le := resWeight_size_le_encLen I f u v
        have hadd := Int.size_natAbs_add_le du (resWeight I f u v)
        omega

private lemma relaxLayer_iter_length (I : MinPowerKEDPInstance) (f : List Bool) (sU : ℕ) :
    ∀ r : ℕ, ((relaxLayer I f)^[r] (initLayer I.numVerts sU)).length = I.numVerts := by
  intro r
  induction r with
  | zero => exact length_initLayer I.numVerts sU
  | succ r _ =>
    rw [Function.iterate_succ_apply']
    exact length_relaxLayer I f _

private theorem poly_bellmanFordLayers :
    ComputableInPolyTime (fun p : MinPowerKEDPInstance × List Bool ↦ bellmanFordLayers p.1 p.2)
      (encPair encMinPowerKEDPInstance (encList encBool))
      (encList (encList (encOption encIntBin))) := by
  let encIn := encPair encMinPowerKEDPInstance (encList encBool)
  let encLay := encList (encOption encIntBin)
  let encSt := encList encLay
  have p : ComputableInPolyTime id encIn encIn := id'
  have hn := encMinPowerKEDPInstance_numVerts_polyTime p.fst'
  have hcount := unary_sub' hn (const 1)
  have hsU := binary_min_unary' hn (encMinPowerKEDPInstance_s_polyTime p.fst')
  have hinit := (cons encLay).comp ((poly_initLayer.comp (hn.prod hsU)).prod (const []))
  let B : ℕ → ℕ := fun L ↦ (L + 1) * (2 * (L * (4 * L + 5)) + 1)
  have hB_poly : PolynomiallyBounded B := by dsimp [B]; fun_prop
  have hiter : ComputableInPolyTime
      (fun p : MinPowerKEDPInstance × List Bool ↦
        (bellmanFordStep p.1 p.2)^[p.1.numVerts - 1]
          [initLayer p.1.numVerts (min p.1.numVerts p.1.s)]) encIn encSt := by
    refine iterateWith (encIn := encIn) (encState := encSt) (encPar := encIn)
      id' hcount hinit poly_bellmanFordStep
      (bound := fun p ↦ B (encIn p).length)
      (PolyBounded.of_polynomiallyBounded (fun p ↦ (encIn p).length) hB_poly) ?_
    intro p r hr
    set L := (encIn p).length
    have hI_le : (encMinPowerKEDPInstance p.1).length ≤ L := by
      dsimp only [L, encIn]
      simp only [length_encPair]
      omega
    have hn_le : p.1.numVerts ≤ L := (numVerts_le_encLen p.1).trans hI_le
    have hrev := bellmanFordStep_iterate_eq p.1 p.2
      (initLayer p.1.numVerts (min p.1.numVerts p.1.s)) r
    set st := (bellmanFordStep p.1 p.2)^[r] [initLayer p.1.numVerts (min p.1.numVerts p.1.s)]
    have hst_len : st.length = r + 1 := by
      have h1 := congrArg List.length hrev
      simp only [List.length_reverse, List.length_map, List.length_range] at h1
      exact h1
    have hlayer_bd : ∀ lay ∈ st, (encLay lay).length ≤ L * (4 * L + 5) := by
      intro lay hlay
      have hlay' : lay ∈ st.reverse := List.mem_reverse.mpr hlay
      rw [hrev] at hlay'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hlay'
      have hj_lt : j < r + 1 := List.mem_range.mp hj
      have hlen_j := relaxLayer_iter_length p.1 p.2 (min p.1.numVerts p.1.s) j
      have hentry_bd : ∀ x ∈ (relaxLayer p.1 p.2)^[j]
          (initLayer p.1.numVerts (min p.1.numVerts p.1.s)),
          (encOption encIntBin x).length ≤ 2 * L + 2 := by
        intro x hx
        refine (length_encOption_le encIntBin x (b := 2 * L + 1) fun d hxd ↦ ?_).trans (by omega)
        rw [length_encIntBin]
        have hsz := relaxLayer_iter_entry_size p.1 p.2 (min p.1.numVerts p.1.s) j x hx d hxd
        omega
      have hlist_bd := length_encList_le (encOption encIntBin) _ hentry_bd
      rw [hlen_j] at hlist_bd
      refine hlist_bd.trans ?_
      have h1 : 2 * (2 * L + 2) + 1 = 4 * L + 5 := by omega
      rw [h1]
      exact Nat.mul_le_mul_right (4 * L + 5) hn_le
    have htot := length_encList_le encLay st hlayer_bd
    rw [hst_len] at htot
    refine htot.trans ?_
    dsimp only [B]
    exact Nat.mul_le_mul_right _ (by omega)
  exact (listReverse encLay).comp hiter

/-! ### Part 3: Backtracking, flow augmentation, SSP loop, and edge extraction -/

private theorem idFun {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun x ↦ x) enc enc :=
  id'

attribute [local irreducible] resAvail resWeight

private theorem poly_findPred :
    ComputableInPolyTime
      (fun p : (((MinPowerKEDPInstance × List Bool) × List (Option ℤ)) × ℕ) × ℤ ↦
        findPred p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encMinPowerKEDPInstance (encList encBool))
        (encList (encOption encIntBin))) encUnary) encIntBin)
      encUnary := by
  let encIn := encPair (encPair (encPair (encPair encMinPowerKEDPInstance (encList encBool))
    (encList (encOption encIntBin))) encUnary) encIntBin
  have p := idFun encIn
  have hrange := range.comp (encMinPowerKEDPInstance_numVerts_polyTime p.fst'.fst'.fst'.fst')
  let encQ := encPair encIn encUnary
  have q := idFun encQ
  have hav := poly_resAvail_comp q.fst'.fst'.fst'.fst'.fst' q.fst'.fst'.fst'.fst'.snd'
    q.snd' q.fst'.fst'.snd'
  have hget := listGetDWithInput q.fst'.fst'.fst'.snd' q.snd' none
  let encR := encPair encQ encIntBin
  have r := idFun encR
  have hwt := poly_resWeight_comp r.fst'.fst'.fst'.fst'.fst'.fst'
    r.fst'.fst'.fst'.fst'.fst'.snd' r.fst'.snd' r.fst'.fst'.fst'.snd'
  have hbody := (intBin_add' r.snd' hwt).decide_eq' r.fst'.fst'.snd'
  have htest := bool_and' hav (hget.optionElimWithInput (body := fun q du ↦
    decide (du + resWeight q.1.1.1.1.1 q.1.1.1.1.2 q.2 q.1.1.2 = q.1.2)) (const false) hbody)
  exact optionGetDWithInput (findWithInput
    (test := fun p u ↦ resAvail p.1.1.1.1 p.1.1.1.2 u p.1.2 &&
      (p.1.1.2.getD u none).elim false (fun du ↦
        decide (du + resWeight p.1.1.1.1 p.1.1.1.2 u p.1.2 = p.2))) hrange htest) (const 0)

private theorem poly_backtrackStep :
    ComputableInPolyTime
      (fun p : ((MinPowerKEDPInstance × List Bool) × List (List (Option ℤ))) ×
          ((ℕ × ℕ) × List (ℕ × ℕ)) ↦
        backtrackStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMinPowerKEDPInstance (encList encBool))
        (encList (encList (encOption encIntBin))))
        (encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary))))
      (encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary))) := by
  let encPar := encPair (encPair encMinPowerKEDPInstance (encList encBool))
    (encList (encList (encOption encIntBin)))
  let encSt := encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary))
  let encIn := encPair encPar encSt
  have p : ComputableInPolyTime id encIn encIn := id'
  have hcond := unary_beq p.snd'.fst'.fst' (const 0)
  have hopt := listGetDWithInput (listGetDWithInput p.fst'.snd' p.snd'.fst'.fst' [])
    p.snd'.fst'.snd' none
  let encR := encPair encIn encIntBin
  have r : ComputableInPolyTime id encR encR := id'
  have hjm := unary_sub' r.fst'.snd'.fst'.fst' (const 1)
  have hprev := listGetDWithInput r.fst'.fst'.snd' hjm []
  have hu := poly_findPred.comp
    (((r.fst'.fst'.fst'.prod hprev).prod r.fst'.snd'.fst'.snd').prod r.snd')
  have hbody := (hjm.prod hu).prod
    ((cons (encPair encUnary encUnary)).comp
      ((hu.prod r.fst'.snd'.fst'.snd').prod r.fst'.snd'.snd'))
  exact hcond.ite' p.snd' (hopt.optionElimWithInput p.snd' hbody)

private theorem poly_augmentFlow :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (ℕ × ℕ) ↦ augmentFlow p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBool)) (encList (encPair encUnary encUnary)))
      (encList encBool) := by
  let encIn := encPair (encPair encUnary (encList encBool)) (encList (encPair encUnary encUnary))
  have p : ComputableInPolyTime id encIn encIn := id'
  let encQ := encPair encIn encUnary
  have q : ComputableInPolyTime id encQ encQ := id'
  let encR := encPair encQ encUnary
  have r : ComputableInPolyTime id encR encR := id'
  let encE := encPair encR (encPair encUnary encUnary)
  have e : ComputableInPolyTime id encE encE := id'
  have ha1 := anyWithInput (test := fun r e ↦ e.1 == r.1.2 && e.2 == r.2) r.fst'.fst'.snd'
    (bool_and' (unary_beq e.snd'.fst' e.fst'.fst'.snd') (unary_beq e.snd'.snd' e.fst'.snd'))
  have ha2 := anyWithInput (test := fun r e ↦ e.1 == r.2 && e.2 == r.1.2) r.fst'.fst'.snd'
    (bool_and' (unary_beq e.snd'.fst' e.fst'.snd') (unary_beq e.snd'.snd' e.fst'.fst'.snd'))
  have hfvu := bool_not.comp <|
    poly_flowGet_comp r.fst'.fst'.fst'.fst' r.fst'.fst'.fst'.snd' r.snd' r.fst'.snd'
  have hfuv := poly_flowGet_comp r.fst'.fst'.fst'.fst' r.fst'.fst'.fst'.snd' r.fst'.snd' r.snd'
  have hbody := ha1.ite' hfvu (ha2.ite' (const false) hfuv)
  have hinner := mapWithInput (f := fun q v ↦
      if q.1.2.any (fun e ↦ e.1 == q.2 && e.2 == v) then !(flowGet q.1.1.1 q.1.1.2 v q.2)
      else if q.1.2.any (fun e ↦ e.1 == v && e.2 == q.2) then false
      else flowGet q.1.1.1 q.1.1.2 q.2 v)
    (range.comp q.fst'.fst'.fst') hbody
  exact flatMapWithInput (f := fun p u ↦
      (List.range p.1.1).map fun v ↦
        if p.2.any (fun e ↦ e.1 == u && e.2 == v) then !(flowGet p.1.1 p.1.2 v u)
        else if p.2.any (fun e ↦ e.1 == v && e.2 == u) then false
        else flowGet p.1.1 p.1.2 u v)
    (range.comp p.fst'.fst') hinner

private def sspFindJ0 (I : MinPowerKEDPInstance) (layers : List (List (Option ℤ)))
    (dStar : ℤ) : ℕ :=
  ((List.range I.numVerts).find? fun j ↦
    ((layers.getD j []).getD (min I.numVerts I.t) none).elim false
      (fun d ↦ decide (d = dStar))).getD 0

private lemma sspFindJ0_le_numVerts (I : MinPowerKEDPInstance) (layers : List (List (Option ℤ)))
    (dStar : ℤ) : sspFindJ0 I layers dStar ≤ I.numVerts := by
  unfold sspFindJ0
  cases hf : (List.range I.numVerts).find? _ with
  | none => simp
  | some j0 =>
    have hj0_lt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [Option.getD_some]
    omega

private theorem poly_sspFindJ0 :
    ComputableInPolyTime
      (fun r : ((MinPowerKEDPInstance × List Bool) × List (List (Option ℤ))) × ℤ ↦
        sspFindJ0 r.1.1.1 r.1.2 r.2)
      (encPair (encPair (encPair encMinPowerKEDPInstance (encList encBool))
        (encList (encList (encOption encIntBin)))) encIntBin)
      encUnary := by
  unfold sspFindJ0
  let encQ := encPair (encPair encMinPowerKEDPInstance (encList encBool))
    (encList (encList (encOption encIntBin)))
  let encR := encPair encQ encIntBin
  have r := idFun encR
  have hn_r := encMinPowerKEDPInstance_numVerts_polyTime r.fst'.fst'.fst'
  let encU := encPair encR encUnary
  have u := idFun encU
  have hn_u := encMinPowerKEDPInstance_numVerts_polyTime u.fst'.fst'.fst'.fst'
  have htU_u := binary_min_unary' hn_u (encMinPowerKEDPInstance_t_polyTime u.fst'.fst'.fst'.fst')
  have hval := listGetDWithInput (listGetDWithInput u.fst'.fst'.snd' u.snd' []) htU_u none
  let encW := encPair encU encIntBin
  have w := idFun encW
  have htest := hval.optionElimWithInput (body := fun u d ↦ decide (d = u.1.2))
    (const false) (w.snd'.decide_eq' w.fst'.fst'.snd')
  exact optionGetDWithInput (findWithInput
    (test := fun r j ↦ ((r.1.2.getD j []).getD (min r.1.1.1.numVerts r.1.1.1.t) none).elim false
      (fun d ↦ decide (d = r.2)))
    (range.comp hn_r) htest) (const 0)

private def sspBacktrackPath (I : MinPowerKEDPInstance) (f : List Bool)
    (layers : List (List (Option ℤ))) (dStar : ℤ) : List (ℕ × ℕ) :=
  let j0 := sspFindJ0 I layers dStar
  ((backtrackStep I f layers)^[j0] ((j0, min I.numVerts I.t), [])).2

attribute [local irreducible] backtrackStep augmentFlow bellmanFordLayers

private theorem poly_sspBacktrackPath :
    ComputableInPolyTime
      (fun r : ((MinPowerKEDPInstance × List Bool) × List (List (Option ℤ))) × ℤ ↦
        sspBacktrackPath r.1.1.1 r.1.1.2 r.1.2 r.2)
      (encPair (encPair (encPair encMinPowerKEDPInstance (encList encBool))
        (encList (encList (encOption encIntBin)))) encIntBin)
      (encList (encPair encUnary encUnary)) := by
  unfold sspBacktrackPath
  let encQ := encPair (encPair encMinPowerKEDPInstance (encList encBool))
    (encList (encList (encOption encIntBin)))
  let encR := encPair encQ encIntBin
  let encBTSt := encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary))
  have r := idFun encR
  have hn_r := encMinPowerKEDPInstance_numVerts_polyTime r.fst'.fst'.fst'
  have htU_r := binary_min_unary' hn_r (encMinPowerKEDPInstance_t_polyTime r.fst'.fst'.fst')
  let B_bt : ℕ → ℕ := fun L ↦ 2 * (3 * L + 1) + 1 + L * (6 * L + 3)
  have hB_bt : PolynomiallyBounded B_bt := by dsimp [B_bt]; fun_prop
  have hbt := iterateWith (encIn := encR) (encState := encBTSt) (encPar := encQ)
    (par := fun r ↦ r.1) (step := fun q st ↦ backtrackStep q.1.1 q.1.2 q.2 st)
    r.fst' poly_sspFindJ0 ((poly_sspFindJ0.prod htU_r).prod (const []))
    poly_backtrackStep (bound := fun r ↦ B_bt (encR r).length)
    (PolyBounded.of_polynomiallyBounded (fun r ↦ (encR r).length) hB_bt) (by
      intro r i hi
      set n := r.1.1.1.numVerts
      set L := (encR r).length
      have hn_le : n ≤ L := by
        have h1 := numVerts_le_encLen r.1.1.1
        dsimp only [L, encR, encQ]
        simp only [length_encPair]
        omega
      have hj0_le : sspFindJ0 r.1.1.1 r.1.2 r.2 ≤ n := sspFindJ0_le_numVerts r.1.1.1 r.1.2 r.2
      have htU_le : min n r.1.1.1.t ≤ n := Nat.min_le_left _ _
      obtain ⟨hj_le, hc_le, hlen_le, hmem_le⟩ :=
        backtrackStep_iter_bound r.1.1.1 r.1.1.2 r.1.2 _ (min n r.1.1.1.t) hj0_le htU_le i
      set st := (backtrackStep r.1.1.1 r.1.1.2 r.1.2)^[i] _
      have hpath_bd : (encList (encPair encUnary encUnary) st.2).length ≤ L * (6 * L + 3) := by
        have h1 := length_encList_le (encPair encUnary encUnary) st.2 (b := 3 * L + 1)
          (fun e he ↦ by
            obtain ⟨he1, he2⟩ := hmem_le e he
            simp only [length_encPair, encUnary_apply, List.length_replicate]
            omega)
        refine h1.trans ?_
        have h2 : 2 * (3 * L + 1) + 1 = 6 * L + 3 := by omega
        rw [h2]
        exact Nat.mul_le_mul_right (6 * L + 3) (by omega)
      dsimp only [encBTSt, B_bt]
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega)
  exact hbt.snd'

private theorem poly_sspAugmentStep :
    ComputableInPolyTime (fun p : MinPowerKEDPInstance × List Bool ↦ sspAugmentStep p.1 p.2)
      (encPair encMinPowerKEDPInstance (encList encBool)) (encList encBool) := by
  let encIn := encPair encMinPowerKEDPInstance (encList encBool)
  let encLayers := encList (encList (encOption encIntBin))
  let encQ := encPair encIn encLayers
  have q := idFun encQ
  have hn_q := encMinPowerKEDPInstance_numVerts_polyTime q.fst'.fst'
  have htU_q := binary_min_unary' hn_q (encMinPowerKEDPInstance_t_polyTime q.fst'.fst')
  have hopt_q := listGetDWithInput (listGetDWithInput q.snd' (unary_sub' hn_q (const 1)) [])
    htU_q none
  let encR := encPair encQ encIntBin
  have r := idFun encR
  have hn_r := encMinPowerKEDPInstance_numVerts_polyTime r.fst'.fst'.fst'
  have hbody : ComputableInPolyTime
      (fun r : ((MinPowerKEDPInstance × List Bool) × List (List (Option ℤ))) × ℤ ↦
        augmentFlow r.1.1.1.numVerts r.1.1.2 (sspBacktrackPath r.1.1.1 r.1.1.2 r.1.2 r.2))
      encR (encList encBool) :=
    poly_augmentFlow.comp ((hn_r.prod r.fst'.fst'.snd').prod poly_sspBacktrackPath)
  have hwithLay := hopt_q.optionElimWithInput
    (body := fun q dStar ↦
      augmentFlow q.1.1.numVerts q.1.2 (sspBacktrackPath q.1.1 q.1.2 q.2 dStar))
    q.fst'.snd' hbody
  have hcomp := hwithLay.comp ((idFun encIn).prod poly_bellmanFordLayers)
  refine hcomp.of_enc_eq fun p ↦ congrArg (encList encBool) ?_
  unfold sspBacktrackPath sspFindJ0
  rfl

private theorem poly_sspFlow :
    ComputableInPolyTime sspFlow encMinPowerKEDPInstance (encList encBool) := by
  have hcount : ComputableInPolyTime (fun I : MinPowerKEDPInstance ↦ min I.numVerts I.k)
      encMinPowerKEDPInstance encUnary :=
    binary_min_unary' (encMinPowerKEDPInstance_numVerts_polyTime id')
      (encMinPowerKEDPInstance_k_polyTime id')
  have hinit : ComputableInPolyTime
      (fun I : MinPowerKEDPInstance ↦ List.replicate (I.numVerts * I.numVerts) false)
      encMinPowerKEDPInstance (encList encBool) :=
    replicate (unary_mul' (encMinPowerKEDPInstance_numVerts_polyTime id')
      (encMinPowerKEDPInstance_numVerts_polyTime id')) (const false)
  let B : ℕ → ℕ := fun L ↦ 3 * (L * L)
  have hB : PolynomiallyBounded B := by dsimp [B]; fun_prop
  refine iterateWith (encIn := encMinPowerKEDPInstance) (encState := encList encBool)
    (encPar := encMinPowerKEDPInstance) id' hcount hinit poly_sspAugmentStep
    (bound := fun I ↦ B (encMinPowerKEDPInstance I).length)
    (PolyBounded.of_polynomiallyBounded (fun I ↦ (encMinPowerKEDPInstance I).length) hB) ?_
  intro I i _
  have hlen : ∀ j : ℕ,
      ((sspAugmentStep I)^[j] (List.replicate (I.numVerts * I.numVerts) false)).length =
        I.numVerts * I.numVerts := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact length_sspAugmentStep I _ ih
  have h1 := length_encList_le encBool
    ((sspAugmentStep I)^[i] (List.replicate (I.numVerts * I.numVerts) false))
    (b := 1) (fun b _ ↦ by simp)
  rw [hlen i] at h1
  have hn := numVerts_le_encLen I
  have hsq : I.numVerts * I.numVerts ≤
      (encMinPowerKEDPInstance I).length * (encMinPowerKEDPInstance I).length :=
    Nat.mul_le_mul hn hn
  dsimp only [B]
  omega

private theorem poly_extractEdges :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ extractEdges p.1 p.2)
      (encPair encUnary (encList encBool)) (encList (encPair encUnary encUnary)) := by
  let encIn := encPair encUnary (encList encBool)
  have p : ComputableInPolyTime id encIn encIn := id'
  let encQ := encPair encIn encUnary
  have q : ComputableInPolyTime id encQ encQ := id'
  let encR := encPair encQ encUnary
  have r : ComputableInPolyTime id encR encR := id'
  have hlt := unary_lt.comp (r.fst'.snd'.prod r.snd')
  have hf1 := poly_flowGet_comp r.fst'.fst'.fst' r.fst'.fst'.snd' r.fst'.snd' r.snd'
  have hf2 := poly_flowGet_comp r.fst'.fst'.fst' r.fst'.fst'.snd' r.snd' r.fst'.snd'
  have hfilt := filterWithInput
    (test := fun q v ↦ decide (q.2 < v) &&
      (flowGet q.1.1 q.1.2 q.2 v || flowGet q.1.1 q.1.2 v q.2))
    (range.comp q.fst'.fst') (bool_and' hlt (bool_or' hf1 hf2))
  have hinner := mapWithInput (f := fun q v ↦ (q.2, v)) hfilt (r.fst'.snd'.prod r.snd')
  exact flatMapWithInput (f := fun p u ↦
      ((List.range p.1).filter fun v ↦
        decide (u < v) && (flowGet p.1 p.2 u v || flowGet p.1 p.2 v u)).map fun v ↦ (u, v))
    (range.comp p.fst') hinner

/-- The executable Successive Shortest Path algorithm `minPowerKEDPAlgo` is computable in
deterministic multi-tape Turing-machine polynomial time (`encMinPowerKEDPInstance` input with
binary edge weights and binary `s`, `t`, `k`, and binary edge-list output). -/
theorem computableInPolyTime_minPowerKEDPAlgo :
    ComputableInPolyTime minPowerKEDPAlgo encMinPowerKEDPInstance
      (encList (encPair encNat encNat)) := by
  have hunary : ComputableInPolyTime minPowerKEDPAlgo encMinPowerKEDPInstance
      (encList (encPair encUnary encUnary)) := by
    have hcond : ComputableInPolyTime (fun I : MinPowerKEDPInstance ↦ I.s == I.t)
        encMinPowerKEDPInstance encBool :=
      ComputableInPolyTime.beq (encMinPowerKEDPInstance_s_polyTime id')
        (encMinPowerKEDPInstance_t_polyTime id')
    have helse : ComputableInPolyTime
        (fun I : MinPowerKEDPInstance ↦ extractEdges I.numVerts (sspFlow I))
        encMinPowerKEDPInstance (encList (encPair encUnary encUnary)) :=
      poly_extractEdges.comp ((encMinPowerKEDPInstance_numVerts_polyTime id').prod poly_sspFlow)
    exact hcond.ite' (const []) helse
  have hconvPair : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p)
      (encPair encUnary encUnary) (encPair encNat encNat) :=
    (unary_to_binary.comp (fst encUnary encUnary)).prod
      (unary_to_binary.comp (snd encUnary encUnary))
  have hconvList : ComputableInPolyTime (fun L : List (ℕ × ℕ) ↦ L.map fun p ↦ p)
      (encList (encPair encUnary encUnary)) (encList (encPair encNat encNat)) :=
    mapWithInput id' (hconvPair.comp (snd _ _))
  exact (hconvList.comp hunary).of_enc_eq fun I ↦ by simp

/-- **Theorem `t2` of `main.tex:138-140, 159-166`**: `Min-Power k-EDP` admits a polynomial-time
$2\sqrt{2k}$-approximation algorithm (`minPowerKEDPAlgo`): it runs in deterministic multi-tape
Turing-machine polynomial time and on every valid instance outputs a feasible spanning subgraph
whose power cost is at most $2\sqrt{2k}$ times the minimum achievable power cost. -/
theorem theorem_t2_polyTime_approx :
    ComputableInPolyTime minPowerKEDPAlgo encMinPowerKEDPInstance
      (encList (encPair encNat encNat)) ∧
    ∀ I : MinPowerKEDPInstance, I.IsValid →
      I.Feasible (minPowerKEDPAlgo I) ∧
      powerCost (I.subgraphOf (minPowerKEDPAlgo I)) I.edgeWeight ≤
        2 * Real.sqrt (2 * (I.k : ℝ)) * I.optPower :=
  ⟨computableInPolyTime_minPowerKEDPAlgo, fun I hvalid ↦ minPowerKEDPAlgo_isApprox I hvalid⟩

end Papers.arxiv_2208_09373
