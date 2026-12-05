module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import Papers.arxiv_2208_01953.Defs
public import Papers.arxiv_2208_01953.GraphPolyTime
public import Papers.arxiv_2208_01953.Section5_Reductions

import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Section 3: Vertex-Cover FPT Witness Checker

Polynomial-time verifier `vcCheckMask` for the $2^{O(\mathsf{vc}\log\mathsf{vc})} n^{O(1)}$
algorithm solving **Max Min FVS** parameterized by vertex cover number (Theorem 2,
`thmintro:mmfvsvc`, `main.tex:207-210, 577-851`).

## Main definitions

* `Papers.arxiv_2208_01953.extractField`: bounded bit-slice extraction returning a unary counter.
* `Papers.arxiv_2208_01953.vcBitWidth`, `Papers.arxiv_2208_01953.vcTotalBits`: bit budget
  `O(t log(t + 2))`.
* `Papers.arxiv_2208_01953.vcCheckMask`: polynomial-time verifier for one structural guess.

## Main results

* `Papers.arxiv_2208_01953.computableInPolyTime_vcCheckMask`: native multitape polynomial-time
  certificate for `vcCheckMask`.
* `Papers.arxiv_2208_01953.vcAbstractGraph_adj_iff`: adjacency characterization of the decoded
  abstract forest `vcAbstractGraph`.
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Bit-field extraction and `O(t log(t + 2))` bit budget -/

section BitFields

/-- Extract a `w`-bit unsigned field from `mask` starting at bit `offset`, capped by `cap`. -/
@[expose] def extractField (cap mask offset w : ℕ) : ℕ :=
  min cap ((mask >>> offset) &&& (2 ^ w - 1))

theorem extractField_le (cap mask offset w : ℕ) : extractField cap mask offset w ≤ cap :=
  Nat.min_le_left _ _

theorem extractField_eq_of_testBit {cap mask offset w val : ℕ}
    (hcap : val ≤ cap) (hlt : val < 2 ^ w)
    (hbits : ∀ j < w, mask.testBit (offset + j) = val.testBit j) :
    extractField cap mask offset w = val := by
  unfold extractField
  have hmod : ((mask >>> offset) &&& (2 ^ w - 1)) = val := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < w
    · simp only [hj, decide_true, Bool.true_and]
      exact hbits j hj
    · simp only [hj, decide_false, Bool.false_and]
      have hval_lt : val < 2 ^ j :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj))
      exact (Nat.testBit_lt_two_pow hval_lt).symm
  rw [hmod]
  exact Nat.min_eq_right hcap

theorem extractField_congr_mask {cap m1 m2 offset w : ℕ}
    (h : ∀ j < w, m1.testBit (offset + j) = m2.testBit (offset + j)) :
    extractField cap m1 offset w = extractField cap m2 offset w := by
  unfold extractField
  congr 1
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hj : j < w
  · simp only [hj, decide_true, Bool.true_and]; exact h j hj
  · simp [hj]

/-- Bit width sufficient to represent every index in `{0, …, 2 * t + 1}`. -/
@[expose] def vcBitWidth (t : ℕ) : ℕ :=
  Nat.size (2 * t + 1)

/-- Total bit budget for one structural guess on a vertex cover of size `t`:
`t + (5 * t + 1) * Nat.size (2 * t + 1) = O(t log(t + 2))`. -/
@[expose] def vcTotalBits (t : ℕ) : ℕ :=
  t + (5 * t + 1) * vcBitWidth t

theorem vcBitWidth_pos (t : ℕ) : 1 ≤ vcBitWidth t := by
  unfold vcBitWidth
  have hne : 2 * t + 1 ≠ 0 := by omega
  have hpos : 0 < (2 * t + 1).size := Nat.size_pos.mpr (by omega)
  exact hpos

theorem lt_two_pow_vcBitWidth (t : ℕ) : 2 * t + 1 < 2 ^ vcBitWidth t :=
  Nat.lt_size_self (2 * t + 1)

theorem vcBitWidth_le_log (t : ℕ) : vcBitWidth t ≤ Nat.log 2 (t + 2) + 2 := by
  unfold vcBitWidth
  rw [Nat.size_le]
  have hlt : t + 2 < 2 ^ (Nat.log 2 (t + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (t + 2)
  have hpow : 2 ^ (Nat.log 2 (t + 2) + 2) = 2 * 2 ^ (Nat.log 2 (t + 2) + 1) := by
    rw [show Nat.log 2 (t + 2) + 2 = (Nat.log 2 (t + 2) + 1) + 1 by omega, pow_succ']
  omega

theorem vcTotalBits_le (t : ℕ) : vcTotalBits t ≤ 7 * t * (Nat.log 2 (t + 2) + 2) + 3 := by
  unfold vcTotalBits
  have hw := vcBitWidth_le_log t
  have hlog : 1 ≤ Nat.log 2 (t + 2) :=
    Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ t + 2)
  cases t with
  | zero =>
    have : vcBitWidth 0 = 1 := by decide
    omega
  | succ t' => nlinarith

theorem le_vcTotalBits (t : ℕ) : t ≤ vcTotalBits t := by
  unfold vcTotalBits; omega

theorem vcTotalBits_split (t : ℕ) :
    t + (1 + 2 * t) * vcBitWidth t + 3 * t * vcBitWidth t = vcTotalBits t := by
  unfold vcTotalBits; ring

@[fun_prop]
theorem computableInPolyTime_extractField :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => extractField p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encNat) encUnary) encUnary) encUnary := by
  unfold extractField
  let encIn := encPair (encPair (encPair encUnary encNat) encUnary) encUnary
  have hcap : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) encIn encUnary := by
    fun_prop
  have hmask : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) encIn encNat := by
    fun_prop
  have hoff : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) encIn encNat :=
    unary_to_binary.comp (by fun_prop : ComputableInPolyTime _ encIn encUnary)
  have hw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encIn encUnary := by
    fun_prop
  have hshift : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2 >>> p.1.2)
      encIn encNat := binary_shiftRight' hmask hoff
  have hpow : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 ^ p.2 - 1)
      encIn encNat := binary_sub' (binary_two_pow.comp hw) (const 1)
  exact binary_min_unary' hcap (binary_and' hshift hpow)

@[fun_prop]
theorem computableInPolyTime_vcBitWidth :
    ComputableInPolyTime vcBitWidth encUnary encUnary := by
  unfold vcBitWidth
  have h2t1 : ComputableInPolyTime (fun t : ℕ => 2 * t + 1) encUnary encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod id')).prod (const 1))
  exact binary_size.comp (unary_to_binary.comp h2t1)

@[fun_prop]
theorem computableInPolyTime_vcTotalBits :
    ComputableInPolyTime vcTotalBits encUnary encUnary := by
  unfold vcTotalBits
  have h5t1 : ComputableInPolyTime (fun t : ℕ => 5 * t + 1) encUnary encUnary :=
    unary_add.comp ((unary_mul.comp ((const 5).prod id')).prod (const 1))
  exact unary_add.comp (id'.prod (unary_mul.comp (h5t1.prod computableInPolyTime_vcBitWidth)))

end BitFields

/-! ### Decoded fields and executable verifier `vcCheckMask` -/

section CheckerDefs

/-- Independent vertices `V \ C` with at most one neighbor in `C_out`. -/
@[expose] def lowDegIndep (G : Graph) (C C_out : List ℕ) : List ℕ :=
  (G.distinctVertices.filter fun v => !decide (v ∈ C)).filter fun u =>
    decide ((C_out.filter fun c => G.adjBool u c).length < 2)

theorem lowDegIndep_sublist (G : Graph) (C C_out : List ℕ) :
    (lowDegIndep G C C_out).Sublist G.distinctVertices :=
  List.filter_sublist.trans List.filter_sublist

theorem lowDegIndep_nodup (G : Graph) (C C_out : List ℕ) :
    (lowDegIndep G C C_out).Nodup :=
  G.nodup_distinctVertices.sublist (lowDegIndep_sublist G C C_out)

theorem mem_lowDegIndep_iff {G : Graph} {C C_out : List ℕ} {u : ℕ} :
    u ∈ lowDegIndep G C C_out ↔
      u ∈ G.vertices ∧ u ∉ C ∧ (C_out.filter fun c => G.adjBool u c).length < 2 := by
  simp only [lowDegIndep, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, and_assoc]

/-- Decoded size `s = |Z₂|` from `mask`. -/
@[expose] def vcSlotCount (t mask : ℕ) : ℕ :=
  extractField (2 * t + 1) mask t (vcBitWidth t)

/-- Decoded parent pointer `par(a)` for node `a` of the abstract forest `F₀`. -/
@[expose] def vcSlotPar (t mask a : ℕ) : ℕ :=
  extractField (2 * t + 1) mask (t + (1 + a) * vcBitWidth t) (vcBitWidth t)

/-- First private-cycle witness slot `j₁(i)` for `C_in[i]`. -/
@[expose] def vcWitJ1 (t mask i : ℕ) : ℕ :=
  extractField (2 * t + 1) mask (t + (1 + 2 * t + 2 * i) * vcBitWidth t) (vcBitWidth t)

/-- Second private-cycle witness slot `j₂(i)` for `C_in[i]`. -/
@[expose] def vcWitJ2 (t mask i : ℕ) : ℕ :=
  extractField (2 * t + 1) mask (t + (1 + 2 * t + 2 * i + 1) * vcBitWidth t) (vcBitWidth t)

/-- Pinned slot `mslot(i)` for mandatory vertex `Must[i]`. -/
@[expose] def vcMustSlot (t mask i : ℕ) : ℕ :=
  extractField (2 * t + 1) mask (t + (1 + 4 * t + i) * vcBitWidth t) (vcBitWidth t)

/-- Abstract forest graph `F₀` on vertex set `{0, …, r + s - 1}` where `0..r-1` represent `C_out`
and `r..r+s-1` represent abstract slots `z₀..z_{s-1}`. -/
@[expose] def vcAbstractGraph (G : Graph) (C : List ℕ) (mask : ℕ) : Graph :=
  let C_out := maskSubsetCompl C mask 0
  let r := C_out.length
  let s := vcSlotCount C.length mask
  let verts := List.range (r + s)
  let edgesCC := (List.range r).flatMap fun a =>
    ((List.range r).filter fun b => G.adjBool (C_out.getD a 0) (C_out.getD b 0)).map
      fun b => (a, b)
  let edgesCZ := (List.range (r + s)).flatMap fun a =>
    let p := vcSlotPar C.length mask a
    if p < r + s ∧ ((a < r ∧ r ≤ p) ∨ (r ≤ a ∧ p < r)) then [(a, p)] else []
  { vertices := verts, edges := edgesCC ++ edgesCZ }

/-- Whether vertex `u ∈ I₂` has two distinct neighbors in `C_out` in the same connected component
of `F₀`. -/
@[expose] def vcHasCycleInF0 (G : Graph) (C : List ℕ) (mask u : ℕ) : Bool :=
  let C_out := maskSubsetCompl C mask 0
  let r := C_out.length
  let s := vcSlotCount C.length mask
  let F0 := vcAbstractGraph G C mask
  let V0 := List.range (r + s)
  (List.range r).any fun a =>
    (List.range r).any fun b =>
      decide (a ≠ b) && G.adjBool u (C_out.getD a 0) && G.adjBool u (C_out.getD b 0) &&
        reachableBool F0 V0 a b

/-- Mandatory vertices of `I₂`: those lacking a private cycle purely via `F₀`. -/
@[expose] def vcMustVerts (G : Graph) (C : List ℕ) (mask : ℕ) : List ℕ :=
  let C_out := maskSubsetCompl C mask 0
  (highDegIndep G C C_out).filter fun u => !vcHasCycleInF0 G C mask u

/-- Anchored vertices `(v, a)` with `v ∈ C_out ∪ I₀` and `a < r` such that either `v = C_out[a]`
or `v ∈ I₀` is adjacent to `C_out[a]`. -/
@[expose] def vcFixedAnchors (G : Graph) (C : List ℕ) (mask : ℕ) : List (ℕ × ℕ) :=
  let C_out := maskSubsetCompl C mask 0
  let r := C_out.length
  let I0 := lowDegIndep G C C_out
  (List.range r).map (fun a => (C_out.getD a 0, a)) ++
    I0.flatMap fun u =>
      ((List.range r).filter fun a => G.adjBool u (C_out.getD a 0)).map fun a => (u, a)

/-- Whether `w` already has two distinct neighbors in `C_out ∪ I₀` lying in the same component of
`F₀`. -/
@[expose] def vcHasFixedCycle (G : Graph) (C : List ℕ) (mask w : ℕ) : Bool :=
  let C_out := maskSubsetCompl C mask 0
  let r := C_out.length
  let s := vcSlotCount C.length mask
  let F0 := vcAbstractGraph G C mask
  let V0 := List.range (r + s)
  let fixed := vcFixedAnchors G C mask
  fixed.any fun p =>
    fixed.any fun q =>
      decide (p.1 ≠ q.1) && G.adjBool w p.1 && G.adjBool w q.1 && reachableBool F0 V0 p.2 q.2

/-- Whether `C_in[i]` has a certified private cycle via fixed neighbors, one slot, or two slots. -/
@[expose] def vcCinWitnessOk (G : Graph) (C : List ℕ) (mask i : ℕ) : Bool :=
  let C_in := maskSubset C mask 0
  let C_out := maskSubsetCompl C mask 0
  let r := C_out.length
  let s := vcSlotCount C.length mask
  let F0 := vcAbstractGraph G C mask
  let V0 := List.range (r + s)
  let w := C_in.getD i 0
  let j1 := vcWitJ1 C.length mask i
  let j2 := vcWitJ2 C.length mask i
  let fixed := vcFixedAnchors G C mask
  vcHasFixedCycle G C mask w ||
    (decide (j1 < s) && decide (j2 = s) &&
      fixed.any fun p => G.adjBool w p.1 && reachableBool F0 V0 p.2 (r + j1)) ||
    (decide (j1 < s) && decide (j2 < s) && decide (j1 ≠ j2) &&
      reachableBool F0 V0 (r + j1) (r + j2))

/-- Whether `u ∈ I₂` is a valid concrete realization of abstract slot `j < s`: exact neighborhood
in `C_out` matching `F₀`, and adjacent to every `C_in[i]` whose private-cycle witness cites `j`. -/
@[expose] def vcValidCand (G : Graph) (C : List ℕ) (mask j u : ℕ) : Bool :=
  let C_in := maskSubset C mask 0
  let C_out := maskSubsetCompl C mask 0
  let r := C_out.length
  let t := C.length
  ((List.range r).all fun a =>
      G.adjBool u (C_out.getD a 0) ==
        decide (vcSlotPar t mask (r + j) = a ∨ vcSlotPar t mask a = r + j)) &&
    ((List.range C_in.length).all fun i =>
      (!decide (vcWitJ1 t mask i = j ∨ vcWitJ2 t mask i = j)) ||
        G.adjBool u (C_in.getD i 0))

/-- Slots occupied by mandatory vertices `Must`. -/
@[expose] def vcUsedSlots (G : Graph) (C : List ℕ) (mask : ℕ) : List ℕ :=
  let Must := vcMustVerts G C mask
  (List.range Must.length).map fun i => vcMustSlot C.length mask i

/-- Unassigned abstract slots `{0, …, s - 1} \ UsedSlots`. -/
@[expose] def vcFreeSlots (G : Graph) (C : List ℕ) (mask : ℕ) : List ℕ :=
  let s := vcSlotCount C.length mask
  let used := vcUsedSlots G C mask
  (List.range s).filter fun j => !decide (j ∈ used)

/-- Non-mandatory vertices of `I₂`. -/
@[expose] def vcFreeIndep (G : Graph) (C : List ℕ) (mask : ℕ) : List ℕ :=
  let C_out := maskSubsetCompl C mask 0
  (highDegIndep G C C_out).filter fun u => vcHasCycleInF0 G C mask u

/-- Bipartite matching graph `H` between `FreeSlots` (tagged `2 * j`) and `FreeIndep` indices
(tagged `2 * idx + 1`). -/
@[expose] def vcBipartiteGraph (G : Graph) (C : List ℕ) (mask : ℕ) : Graph :=
  let freeS := vcFreeSlots G C mask
  let freeI := vcFreeIndep G C mask
  let leftV := freeS.map fun j => 2 * j
  let rightV := (List.range freeI.length).map fun idx => 2 * idx + 1
  let edges := freeS.flatMap fun j =>
    ((List.range freeI.length).filter fun idx =>
        vcValidCand G C mask j (freeI.getD idx 0)).map
      fun idx => (2 * j, 2 * idx + 1)
  { vertices := leftV ++ rightV, edges := edges }

/-- Polynomial-time verifier checking whether `mask` encodes a valid minimal feedback vertex set of
size at least `k` relative to vertex cover `C`. -/
@[expose] def vcCheckMask (G : Graph) (C : List ℕ) (k mask : ℕ) : Bool :=
  let C_in := maskSubset C mask 0
  let C_out := maskSubsetCompl C mask 0
  let r := C_out.length
  let t := C.length
  let s := vcSlotCount t mask
  let I2 := highDegIndep G C C_out
  let F0 := vcAbstractGraph G C mask
  let Must := vcMustVerts G C mask
  let freeS := vcFreeSlots G C mask
  let H := vcBipartiteGraph G C mask
  decide (s ≤ r) &&
    decide (s ≤ I2.length) &&
    decide (k + s ≤ C_in.length + I2.length) &&
    isAcyclicBool F0 (List.range (r + s)) &&
    decide (Must.length ≤ s) &&
    ((List.range Must.length).all fun i => decide (vcMustSlot t mask i < s)) &&
    ((List.range Must.length).all fun i1 =>
      (List.range Must.length).all fun i2 =>
        decide (i1 = i2) || decide (vcMustSlot t mask i1 ≠ vcMustSlot t mask i2)) &&
    ((List.range Must.length).all fun i =>
      vcValidCand G C mask (vcMustSlot t mask i) (Must.getD i 0)) &&
    ((List.range C_in.length).all fun i => vcCinWitnessOk G C mask i) &&
    decide (H.maximumMatching.length = freeS.length)

end CheckerDefs

/-! ### Polynomial-time certificate for `vcCheckMask` -/

section CheckerPolyTime

private abbrev encVCBase : (Graph × List ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encGraph (encList encNat)) encNat

private theorem vcBase_G :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1) encVCBase encGraph := by fun_prop

private theorem vcBase_C :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      encVCBase (encList encNat) := by fun_prop

private theorem vcBase_m :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2) encVCBase encNat := by fun_prop

private theorem vcBase_Cout :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => maskSubsetCompl p.1.2 p.2 0)
      encVCBase (encList encNat) :=
  computableInPolyTime_maskSubsetCompl.comp ((vcBase_C.prod vcBase_m).prod (const 0))

private theorem vcBase_r :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => (maskSubsetCompl p.1.2 p.2 0).length)
      encVCBase encUnary := (length_list encNat).comp vcBase_Cout

private theorem computableInPolyTime_lowDegIndep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => lowDegIndep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold lowDegIndep
  let encIn := encPair (encPair encGraph (encList encNat)) (encList encNat)
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.1)
      encIn encGraph := (fst _ _).comp (fst _ _)
  have hC : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.2)
      encIn (encList encNat) := (snd _ _).comp (fst _ _)
  have hCout : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.2)
      encIn (encList encNat) := snd _ _
  have hI : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × List ℕ =>
        p.1.1.distinctVertices.filter fun v => !decide (v ∈ p.1.2))
      encIn (encList encNat) := by
    refine filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hG) ?_
    exact bool_not.comp (decide_mem (hC.comp (fst _ _)) (snd _ _))
  refine filterWithInput hI ?_
  have hnbrs : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ =>
        q.1.2.filter fun c => q.1.1.1.adjBool q.2 c)
      (encPair encIn encNat) (encList encNat) := by
    refine filterWithInput (hCout.comp (fst _ _)) ?_
    exact Graph.computableInPolyTime_adjBool_comp
      (hG.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) (snd _ _)
  exact unary_lt.comp (((length_list encNat).comp hnbrs).prod (const 2))

private theorem computableInPolyTime_vcSlotCount :
    ComputableInPolyTime (fun p : ℕ × ℕ => vcSlotCount p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  unfold vcSlotCount
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encNat) encUnary :=
    fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encNat) encNat :=
    snd _ _
  have hcap : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1 + 1)
      (encPair encUnary encNat) encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod ht)).prod (const 1))
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => vcBitWidth p.1)
      (encPair encUnary encNat) encUnary := computableInPolyTime_vcBitWidth.comp ht
  exact computableInPolyTime_extractField.comp (((hcap.prod hm).prod ht).prod hw)

private lemma computableInPolyTime_vcFieldSlot
    {idx : (ℕ × ℕ) × ℕ → ℕ}
    (hidx : ComputableInPolyTime idx (encPair (encPair encUnary encNat) encUnary) encUnary) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        extractField (2 * p.1.1 + 1) p.1.2 (p.1.1 + idx p * vcBitWidth p.1.1) (vcBitWidth p.1.1))
      (encPair (encPair encUnary encNat) encUnary) encUnary := by
  let encIn := encPair (encPair encUnary encNat) encUnary
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encNat := by fun_prop
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => vcBitWidth p.1.1) encIn encUnary :=
    computableInPolyTime_vcBitWidth.comp ht
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1 + 1) encIn encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod ht)).prod (const 1))
  have hoff : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => p.1.1 + idx p * vcBitWidth p.1.1) encIn encUnary :=
    unary_add.comp (ht.prod (unary_mul.comp (hidx.prod hw)))
  exact computableInPolyTime_extractField.comp (((hcap.prod hm).prod hoff).prod hw)

private theorem computableInPolyTime_vcSlotPar :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => vcSlotPar p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encUnary) encUnary := by
  unfold vcSlotPar
  exact computableInPolyTime_vcFieldSlot (unary_add.comp ((const 1).prod (snd _ _)))

private lemma computableInPolyTime_vcAffineSlot (a b c : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        extractField (2 * p.1.1 + 1) p.1.2
          (p.1.1 + (1 + a * p.1.1 + b * p.2 + c) * vcBitWidth p.1.1) (vcBitWidth p.1.1))
      (encPair (encPair encUnary encNat) encUnary) encUnary := by
  let encIn := encPair (encPair encUnary encNat) encUnary
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary := by fun_prop
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary := by fun_prop
  exact computableInPolyTime_vcFieldSlot
    (unary_add.comp ((unary_add.comp
      ((unary_add.comp ((const 1).prod (unary_mul.comp ((const a).prod ht)))).prod
        (unary_mul.comp ((const b).prod hi)))).prod (const c)))

private theorem computableInPolyTime_vcWitJ1 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => vcWitJ1 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encUnary) encUnary :=
  (computableInPolyTime_vcAffineSlot 2 2 0).of_enc_eq fun p =>
    congrArg encUnary (by unfold vcWitJ1; simp only [add_zero])

private theorem computableInPolyTime_vcWitJ2 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => vcWitJ2 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encUnary) encUnary :=
  computableInPolyTime_vcAffineSlot 2 2 1

private theorem computableInPolyTime_vcMustSlot :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => vcMustSlot p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encUnary) encUnary :=
  (computableInPolyTime_vcAffineSlot 4 1 0).of_enc_eq fun p =>
    congrArg encUnary (by unfold vcMustSlot; simp only [one_mul, add_zero])

private theorem computableInPolyTime_range_nat {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => List.range (f a)) encIn (encList encNat) := by
  have hr : ComputableInPolyTime (fun a => List.range (f a)) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hf
  have hmap : ComputableInPolyTime (fun a => (List.range (f a)).map fun x => x)
      encIn (encList encNat) := mapWithInput hr (unary_to_binary.comp (snd _ _))
  simpa only [List.map_id'] using hmap

private theorem vcBase_s :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => vcSlotCount p.1.2.length p.2)
      encVCBase encUnary :=
  computableInPolyTime_vcSlotCount.comp (((length_list encNat).comp vcBase_C).prod vcBase_m)

private theorem vcBase_rs :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (maskSubsetCompl p.1.2 p.2 0).length + vcSlotCount p.1.2.length p.2)
      encVCBase encUnary := unary_add.comp (vcBase_r.prod vcBase_s)

private theorem computableInPolyTime_vcAbstractGraph :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => vcAbstractGraph p.1.1 p.1.2 p.2)
      encVCBase encGraph := by
  have ht : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.length)
      encVCBase encUnary := (length_list encNat).comp vcBase_C
  have hverts : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        List.range ((maskSubsetCompl p.1.2 p.2 0).length + vcSlotCount p.1.2.length p.2))
      encVCBase (encList encNat) := computableInPolyTime_range_nat vcBase_rs
  have hedgesCC : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        let C_out := maskSubsetCompl p.1.2 p.2 0
        (List.range C_out.length).flatMap fun a =>
          ((List.range C_out.length).filter fun b =>
            p.1.1.adjBool (C_out.getD a 0) (C_out.getD b 0)).map fun b => (a, b))
      encVCBase (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (ComputableInPolyTime.range.comp vcBase_r) ?_
    have hflt : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
          let C_out := maskSubsetCompl q.1.1.2 q.1.2 0
          (List.range C_out.length).filter fun b =>
            q.1.1.1.adjBool (C_out.getD q.2 0) (C_out.getD b 0))
        (encPair encVCBase encUnary) (encList encUnary) := by
      refine filterWithInput (ComputableInPolyTime.range.comp (vcBase_r.comp (fst _ _))) ?_
      have hff := (fst encVCBase encUnary).comp (fst (encPair encVCBase encUnary) encUnary)
      have hG2 := vcBase_G.comp hff
      have hCout2 := vcBase_Cout.comp hff
      exact Graph.computableInPolyTime_adjBool_comp hG2
        ((listGetD (encA := encNat) 0).comp (hCout2.prod ((snd _ _).comp (fst _ _))))
        ((listGetD (encA := encNat) 0).comp (hCout2.prod (snd _ _)))
    exact mapWithInput hflt
      ((unary_to_binary.comp ((snd _ _).comp (fst _ _))).prod (unary_to_binary.comp (snd _ _)))
  have hedgesCZ : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        let r := (maskSubsetCompl p.1.2 p.2 0).length
        let s := vcSlotCount p.1.2.length p.2
        (List.range (r + s)).flatMap fun a =>
          let par := vcSlotPar p.1.2.length p.2 a
          if par < r + s ∧ ((a < r ∧ r ≤ par) ∨ (r ≤ a ∧ par < r)) then [(a, par)] else [])
      encVCBase (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (ComputableInPolyTime.range.comp vcBase_rs) ?_
    let encQ := encPair encVCBase encUnary
    have hrQ := vcBase_r.comp (fst encVCBase encUnary)
    have hrsQ := vcBase_rs.comp (fst encVCBase encUnary)
    have haQ := snd encVCBase encUnary
    have hparQ := computableInPolyTime_vcSlotPar.comp
      (((ht.comp (fst _ _)).prod (vcBase_m.comp (fst _ _))).prod haQ)
    have hcond : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
        let r := (maskSubsetCompl q.1.1.2 q.1.2 0).length
        let s := vcSlotCount q.1.1.2.length q.1.2
        let par := vcSlotPar q.1.1.2.length q.1.2 q.2
        decide (par < r + s ∧ ((q.2 < r ∧ r ≤ par) ∨ (r ≤ q.2 ∧ par < r)))) encQ encBool := by
      have h1 := unary_lt.comp (hparQ.prod hrsQ)
      have h2 := bool_and' (unary_lt.comp (haQ.prod hrQ)) (unary_le.comp (hrQ.prod hparQ))
      have h3 := bool_and' (unary_le.comp (hrQ.prod haQ)) (unary_lt.comp (hparQ.prod hrQ))
      exact (bool_and' h1 (bool_or' h2 h3)).of_enc_eq fun q =>
        congrArg encBool (by
          dsimp only [Function.comp_apply]
          by_cases hA : vcSlotPar q.1.1.2.length q.1.2 q.2 <
              (maskSubsetCompl q.1.1.2 q.1.2 0).length + vcSlotCount q.1.1.2.length q.1.2 <;>
            by_cases hB : q.2 < (maskSubsetCompl q.1.1.2 q.1.2 0).length <;>
            by_cases hC : (maskSubsetCompl q.1.1.2 q.1.2 0).length ≤
              vcSlotPar q.1.1.2.length q.1.2 q.2 <;>
            simp [hA, hB, hC])
    have hnil : ComputableInPolyTime (fun _ : ((Graph × List ℕ) × ℕ) × ℕ => ([] : List (ℕ × ℕ)))
        encQ (encList (encPair encNat encNat)) := const []
    have hsing : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
        [(q.2, vcSlotPar q.1.1.2.length q.1.2 q.2)]) encQ (encList (encPair encNat encNat)) :=
      cons' ((unary_to_binary.comp haQ).prod (unary_to_binary.comp hparQ)) hnil
    exact (ite' hcond hsing hnil).of_enc_eq fun q =>
      congrArg (encList (encPair encNat encNat)) (by
        dsimp only
        by_cases hA : vcSlotPar q.1.1.2.length q.1.2 q.2 <
            (maskSubsetCompl q.1.1.2 q.1.2 0).length + vcSlotCount q.1.1.2.length q.1.2 <;>
          by_cases hB : q.2 < (maskSubsetCompl q.1.1.2 q.1.2 0).length <;>
          by_cases hC : (maskSubsetCompl q.1.1.2 q.1.2 0).length ≤
            vcSlotPar q.1.1.2.length q.1.2 q.2 <;>
          simp [hA, hB, hC])
  exact (encGraph_mk_polyTime hverts (listAppend' hedgesCC hedgesCZ)).of_enc_eq fun p =>
    congrArg encGraph (by unfold vcAbstractGraph; rfl)

private theorem computableInPolyTime_vcHasCycleInF0 :
    ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ => vcHasCycleInF0 q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encVCBase encNat) encBool := by
  unfold vcHasCycleInF0
  let encQ := encPair encVCBase encNat
  have hf := fst encVCBase encNat
  have hr := vcBase_r.comp hf
  have hF0 := computableInPolyTime_vcAbstractGraph.comp hf
  have hV0 := computableInPolyTime_range_nat (vcBase_rs.comp hf)
  refine anyWithInput (ComputableInPolyTime.range.comp hr) ?_
  refine anyWithInput (ComputableInPolyTime.range.comp (hr.comp (fst _ _))) ?_
  let encR := encPair (encPair encQ encUnary) encUnary
  have ha : ComputableInPolyTime _ encR encUnary := (snd _ _).comp (fst _ _)
  have hb : ComputableInPolyTime _ encR encUnary := snd _ _
  have hneR : ComputableInPolyTime
      (fun r : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => decide (r.1.2 ≠ r.2)) encR encBool :=
    (bool_not.comp (unary_beq ha hb)).of_enc_eq fun r =>
      congrArg encBool (by by_cases h : r.1.2 = r.2 <;> simp [h])
  have hqR := (fst encQ encUnary).comp (fst (encPair encQ encUnary) encUnary)
  have hG2 := (vcBase_G.comp hf).comp hqR
  have hu2 := (snd encVCBase encNat).comp hqR
  have hCout2 := (vcBase_Cout.comp hf).comp hqR
  have hadjA := Graph.computableInPolyTime_adjBool_comp hG2 hu2
    ((listGetD (encA := encNat) 0).comp (hCout2.prod ha))
  have hadjB := Graph.computableInPolyTime_adjBool_comp hG2 hu2
    ((listGetD (encA := encNat) 0).comp (hCout2.prod hb))
  have hreach := computableInPolyTime_reachableBool.comp
    ((((hF0.comp hqR).prod (hV0.comp hqR)).prod (unary_to_binary.comp ha)).prod
      (unary_to_binary.comp hb))
  exact bool_and' (bool_and' (bool_and' hneR hadjA) hadjB) hreach

private theorem computableInPolyTime_vcMustVerts :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => vcMustVerts p.1.1 p.1.2 p.2)
      encVCBase (encList encNat) := by
  unfold vcMustVerts
  have hI2 := computableInPolyTime_highDegIndep.comp ((vcBase_G.prod vcBase_C).prod vcBase_Cout)
  exact filterWithInput hI2 (bool_not.comp computableInPolyTime_vcHasCycleInF0)

private theorem computableInPolyTime_vcFixedAnchors :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => vcFixedAnchors p.1.1 p.1.2 p.2)
      encVCBase (encList (encPair encNat encUnary)) := by
  unfold vcFixedAnchors
  have hI0 := computableInPolyTime_lowDegIndep.comp ((vcBase_G.prod vcBase_C).prod vcBase_Cout)
  have hpart1 : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (List.range (maskSubsetCompl p.1.2 p.2 0).length).map fun a =>
          ((maskSubsetCompl p.1.2 p.2 0).getD a 0, a))
      encVCBase (encList (encPair encNat encUnary)) :=
    mapWithInput (ComputableInPolyTime.range.comp vcBase_r)
      (((listGetD (encA := encNat) 0).comp ((vcBase_Cout.comp (fst _ _)).prod (snd _ _))).prod
        (snd _ _))
  have hpart2 : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (lowDegIndep p.1.1 p.1.2 (maskSubsetCompl p.1.2 p.2 0)).flatMap fun u =>
          ((List.range (maskSubsetCompl p.1.2 p.2 0).length).filter fun a =>
            p.1.1.adjBool u ((maskSubsetCompl p.1.2 p.2 0).getD a 0)).map fun a => (u, a))
      encVCBase (encList (encPair encNat encUnary)) := by
    refine flatMapWithInput hI0 ?_
    have hflt : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
          (List.range (maskSubsetCompl q.1.1.2 q.1.2 0).length).filter fun a =>
            q.1.1.1.adjBool q.2 ((maskSubsetCompl q.1.1.2 q.1.2 0).getD a 0))
        (encPair encVCBase encNat) (encList encUnary) := by
      refine filterWithInput (ComputableInPolyTime.range.comp (vcBase_r.comp (fst _ _))) ?_
      exact Graph.computableInPolyTime_adjBool_comp
        (vcBase_G.comp ((fst _ _).comp (fst _ _)))
        ((snd _ _).comp (fst _ _))
        ((listGetD (encA := encNat) 0).comp
          ((vcBase_Cout.comp ((fst _ _).comp (fst _ _))).prod (snd _ _)))
    exact mapWithInput hflt (((snd _ _).comp (fst _ _)).prod (snd _ _))
  exact listAppend' hpart1 hpart2

private theorem computableInPolyTime_vcHasFixedCycle :
    ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ => vcHasFixedCycle q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encVCBase encNat) encBool := by
  unfold vcHasFixedCycle
  let encQ := encPair encVCBase encNat
  have hf := fst encVCBase encNat
  have hF0 := computableInPolyTime_vcAbstractGraph.comp hf
  have hV0 := computableInPolyTime_range_nat (vcBase_rs.comp hf)
  have hfixed := computableInPolyTime_vcFixedAnchors.comp hf
  refine anyWithInput hfixed ?_
  refine anyWithInput (hfixed.comp (fst _ _)) ?_
  let encR := encPair (encPair encQ (encPair encNat encUnary)) (encPair encNat encUnary)
  have hp1 : ComputableInPolyTime _ encR encNat :=
    (fst encNat encUnary).comp ((snd _ _).comp (fst _ _))
  have hp2 : ComputableInPolyTime _ encR encUnary :=
    (snd encNat encUnary).comp ((snd _ _).comp (fst _ _))
  have hq1 : ComputableInPolyTime _ encR encNat := (fst encNat encUnary).comp (snd _ _)
  have hq2 : ComputableInPolyTime _ encR encUnary := (snd encNat encUnary).comp (snd _ _)
  have hne : ComputableInPolyTime
      (fun r : ((((Graph × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => decide (r.1.2.1 ≠ r.2.1))
      encR encBool :=
    (bool_not.comp (bool_and' (binary_le.comp (hp1.prod hq1))
      (binary_le.comp (hq1.prod hp1)))).of_enc_eq fun r =>
      congrArg encBool (by
        dsimp only [Function.comp_apply]
        by_cases h : r.1.2.1 = r.2.1
        · simp [h]
        · have : ¬ (r.1.2.1 ≤ r.2.1 ∧ r.2.1 ≤ r.1.2.1) := fun ⟨h1, h2⟩ => h (le_antisymm h1 h2)
          by_cases h1 : r.1.2.1 ≤ r.2.1 <;> by_cases h2 : r.2.1 ≤ r.1.2.1 <;> simp_all)
  have hfstR := (fst encQ (encPair encNat encUnary)).comp
    (fst (encPair encQ (encPair encNat encUnary)) (encPair encNat encUnary))
  have hadj1 := Graph.computableInPolyTime_adjBool_comp ((vcBase_G.comp hf).comp hfstR)
    ((snd encVCBase encNat).comp hfstR) hp1
  have hadj2 := Graph.computableInPolyTime_adjBool_comp ((vcBase_G.comp hf).comp hfstR)
    ((snd encVCBase encNat).comp hfstR) hq1
  have hreach := computableInPolyTime_reachableBool.comp
    ((((hF0.comp hfstR).prod (hV0.comp hfstR)).prod
      (unary_to_binary.comp hp2)).prod (unary_to_binary.comp hq2))
  exact bool_and' (bool_and' (bool_and' hne hadj1) hadj2) hreach

private theorem computableInPolyTime_vcCinWitnessOk :
    ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ => vcCinWitnessOk q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encVCBase encUnary) encBool := by
  unfold vcCinWitnessOk
  let encQ := encPair encVCBase encUnary
  have hG : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1) encQ encGraph := by
    fun_prop
  have hC : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.2)
      encQ (encList encNat) := by fun_prop
  have hm : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2) encQ encNat := by
    fun_prop
  have hi : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2) encQ encUnary := by
    fun_prop
  have ht := (length_list encNat).comp hC
  have hCin := computableInPolyTime_maskSubset.comp ((hC.prod hm).prod (const 0))
  have hCout := computableInPolyTime_maskSubsetCompl.comp ((hC.prod hm).prod (const 0))
  have hr := (length_list encNat).comp hCout
  have hs := computableInPolyTime_vcSlotCount.comp (ht.prod hm)
  have hF0 := computableInPolyTime_vcAbstractGraph.comp (fst encVCBase encUnary)
  have hV0 := computableInPolyTime_range_nat (unary_add.comp (hr.prod hs))
  have hw := (listGetD (encA := encNat) 0).comp (hCin.prod hi)
  have hj1 := computableInPolyTime_vcWitJ1.comp ((ht.prod hm).prod hi)
  have hj2 := computableInPolyTime_vcWitJ2.comp ((ht.prod hm).prod hi)
  have hfixed := computableInPolyTime_vcFixedAnchors.comp (fst encVCBase encUnary)
  have hcaseA := computableInPolyTime_vcHasFixedCycle.comp ((fst encVCBase encUnary).prod hw)
  have hcaseB_any : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
        let C_in := maskSubset q.1.1.2 q.1.2 0
        let C_out := maskSubsetCompl q.1.1.2 q.1.2 0
        let r := C_out.length
        let s := vcSlotCount q.1.1.2.length q.1.2
        (vcFixedAnchors q.1.1.1 q.1.1.2 q.1.2).any fun p =>
          q.1.1.1.adjBool (C_in.getD q.2 0) p.1 &&
            reachableBool (vcAbstractGraph q.1.1.1 q.1.1.2 q.1.2) (List.range (r + s))
              p.2 (r + vcWitJ1 q.1.1.2.length q.1.2 q.2))
      encQ encBool := by
    refine anyWithInput hfixed ?_
    let encP := encPair encNat encUnary
    have hfstQ := fst encQ encP
    have hsndP := snd encQ encP
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (hG.comp hfstQ) (hw.comp hfstQ) ((fst encNat encUnary).comp hsndP)
    have hrj1 := unary_to_binary.comp (unary_add.comp ((hr.comp hfstQ).prod (hj1.comp hfstQ)))
    have hreach := computableInPolyTime_reachableBool.comp
      ((((hF0.comp hfstQ).prod (hV0.comp hfstQ)).prod
        (unary_to_binary.comp ((snd encNat encUnary).comp hsndP))).prod hrj1)
    exact bool_and' hadj hreach
  have heq_j2s : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
        decide (vcWitJ2 q.1.1.2.length q.1.2 q.2 = vcSlotCount q.1.1.2.length q.1.2))
      encQ encBool :=
    (unary_beq hj2 hs).of_enc_eq fun q =>
      congrArg encBool (by
        by_cases h : vcWitJ2 q.1.1.2.length q.1.2 q.2 = vcSlotCount q.1.1.2.length q.1.2 <;>
          simp [h])
  have hcaseB := bool_and' (bool_and' (unary_lt.comp (hj1.prod hs)) heq_j2s) hcaseB_any
  have hne12 : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
        decide (vcWitJ1 q.1.1.2.length q.1.2 q.2 ≠ vcWitJ2 q.1.1.2.length q.1.2 q.2))
      encQ encBool :=
    (bool_not.comp (unary_beq hj1 hj2)).of_enc_eq fun q =>
      congrArg encBool (by
        by_cases h : vcWitJ1 q.1.1.2.length q.1.2 q.2 = vcWitJ2 q.1.1.2.length q.1.2 q.2 <;>
          simp [h])
  have hreach12 := computableInPolyTime_reachableBool.comp
    (((hF0.prod hV0).prod (unary_to_binary.comp (unary_add.comp (hr.prod hj1)))).prod
      (unary_to_binary.comp (unary_add.comp (hr.prod hj2))))
  have hcaseC := bool_and' (bool_and' (bool_and' (unary_lt.comp (hj1.prod hs))
    (unary_lt.comp (hj2.prod hs))) hne12) hreach12
  exact bool_or' (bool_or' hcaseA hcaseB) hcaseC

private theorem computableInPolyTime_vcValidCand :
    ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
        vcValidCand q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair encVCBase encUnary) encNat) encBool := by
  unfold vcValidCand
  let encQ := encPair (encPair encVCBase encUnary) encNat
  have hG : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1)
      encQ encGraph := by fun_prop
  have hC : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
      encQ (encList encNat) := by fun_prop
  have hm : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
      encQ encNat := by fun_prop
  have hj : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
      encQ encUnary := by fun_prop
  have hu : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.2)
      encQ encNat := by fun_prop
  have ht := (length_list encNat).comp hC
  have hCin := computableInPolyTime_maskSubset.comp ((hC.prod hm).prod (const 0))
  have hCout := computableInPolyTime_maskSubsetCompl.comp ((hC.prod hm).prod (const 0))
  have hr := (length_list encNat).comp hCout
  have hpart1 : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
        let C_out := maskSubsetCompl q.1.1.1.2 q.1.1.2 0
        let r := C_out.length
        let t := q.1.1.1.2.length
        (List.range r).all fun a =>
          q.1.1.1.1.adjBool q.2 (C_out.getD a 0) ==
            decide (vcSlotPar t q.1.1.2 (r + q.1.2) = a ∨ vcSlotPar t q.1.1.2 a = r + q.1.2))
      encQ encBool := by
    refine allWithInput (ComputableInPolyTime.range.comp hr) ?_
    let encR := encPair encQ encUnary
    have hfstQ := fst encQ encUnary
    have hsndU := snd encQ encUnary
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (hG.comp hfstQ) (hu.comp hfstQ)
      ((listGetD (encA := encNat) 0).comp ((hCout.comp hfstQ).prod hsndU))
    have hrj := unary_add.comp ((hr.comp hfstQ).prod (hj.comp hfstQ))
    have hpar_rj := computableInPolyTime_vcSlotPar.comp
      (((ht.comp hfstQ).prod (hm.comp hfstQ)).prod hrj)
    have hpar_a := computableInPolyTime_vcSlotPar.comp
      (((ht.comp hfstQ).prod (hm.comp hfstQ)).prod hsndU)
    have hreq : ComputableInPolyTime
        (fun r : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let C_out := maskSubsetCompl r.1.1.1.1.2 r.1.1.1.2 0
          let r0 := C_out.length
          let t := r.1.1.1.1.2.length
          decide (vcSlotPar t r.1.1.1.2 (r0 + r.1.1.2) = r.2 ∨
            vcSlotPar t r.1.1.1.2 r.2 = r0 + r.1.1.2))
        encR encBool :=
      (bool_or' (unary_beq hpar_rj hsndU) (unary_beq hpar_a hrj)).of_enc_eq fun r =>
        congrArg encBool (by
          dsimp only [Function.comp_apply]
          by_cases h1 : vcSlotPar r.1.1.1.1.2.length r.1.1.1.2
              ((maskSubsetCompl r.1.1.1.1.2 r.1.1.1.2 0).length + r.1.1.2) = r.2 <;>
            by_cases h2 : vcSlotPar r.1.1.1.1.2.length r.1.1.1.2 r.2 =
              (maskSubsetCompl r.1.1.1.1.2 r.1.1.1.2 0).length + r.1.1.2 <;>
            simp [h1, h2])
    exact ((of_finite fun p : Bool × Bool => p.1 == p.2).comp (hadj.prod hreq)).of_enc_eq
      fun _ => congrArg encBool rfl
  have hpart2 : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
        let C_in := maskSubset q.1.1.1.2 q.1.1.2 0
        let t := q.1.1.1.2.length
        (List.range C_in.length).all fun i =>
          (!decide (vcWitJ1 t q.1.1.2 i = q.1.2 ∨ vcWitJ2 t q.1.1.2 i = q.1.2)) ||
            q.1.1.1.1.adjBool q.2 (C_in.getD i 0))
      encQ encBool := by
    refine allWithInput (ComputableInPolyTime.range.comp ((length_list encNat).comp hCin)) ?_
    let encR := encPair encQ encUnary
    have hfstQ := fst encQ encUnary
    have hsndU := snd encQ encUnary
    have hj1 := computableInPolyTime_vcWitJ1.comp
      (((ht.comp hfstQ).prod (hm.comp hfstQ)).prod hsndU)
    have hj2 := computableInPolyTime_vcWitJ2.comp
      (((ht.comp hfstQ).prod (hm.comp hfstQ)).prod hsndU)
    have hreq : ComputableInPolyTime
        (fun r : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          !decide (vcWitJ1 r.1.1.1.1.2.length r.1.1.1.2 r.2 = r.1.1.2 ∨
            vcWitJ2 r.1.1.1.1.2.length r.1.1.1.2 r.2 = r.1.1.2))
        encR encBool :=
      (bool_not.comp (bool_or' (unary_beq hj1 (hj.comp hfstQ))
        (unary_beq hj2 (hj.comp hfstQ)))).of_enc_eq fun r =>
          congrArg encBool (by
            dsimp only [Function.comp_apply]
            by_cases h1 : vcWitJ1 r.1.1.1.1.2.length r.1.1.1.2 r.2 = r.1.1.2 <;>
              by_cases h2 : vcWitJ2 r.1.1.1.1.2.length r.1.1.1.2 r.2 = r.1.1.2 <;>
              simp [h1, h2])
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (hG.comp hfstQ) (hu.comp hfstQ)
      ((listGetD (encA := encNat) 0).comp ((hCin.comp hfstQ).prod hsndU))
    exact bool_or' hreq hadj
  exact bool_and' hpart1 hpart2

private theorem computableInPolyTime_vcUsedSlots :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => vcUsedSlots p.1.1 p.1.2 p.2)
      encVCBase (encList encUnary) := by
  unfold vcUsedSlots
  have ht : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.length)
      encVCBase encUnary := (length_list encNat).comp ((snd _ _).comp (fst _ _))
  have hm : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2) encVCBase encNat := snd _ _
  have hmlen : ComputableInPolyTime _ encVCBase encUnary :=
    (length_list encNat).comp computableInPolyTime_vcMustVerts
  refine mapWithInput (ComputableInPolyTime.range.comp hmlen) ?_
  exact computableInPolyTime_vcMustSlot.comp
    (((ht.comp (fst _ _)).prod (hm.comp (fst _ _))).prod (snd _ _))

private theorem computableInPolyTime_vcFreeSlots :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => vcFreeSlots p.1.1 p.1.2 p.2)
      encVCBase (encList encUnary) := by
  unfold vcFreeSlots
  have ht : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.length)
      encVCBase encUnary := (length_list encNat).comp ((snd _ _).comp (fst _ _))
  have hm : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2) encVCBase encNat := snd _ _
  have hs := computableInPolyTime_vcSlotCount.comp (ht.prod hm)
  refine filterWithInput (ComputableInPolyTime.range.comp hs) ?_
  exact bool_not.comp (decide_mem (computableInPolyTime_vcUsedSlots.comp (fst _ _)) (snd _ _))

private theorem computableInPolyTime_vcFreeIndep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => vcFreeIndep p.1.1 p.1.2 p.2)
      encVCBase (encList encNat) := by
  unfold vcFreeIndep
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1) encVCBase encGraph := by
    fun_prop
  have hC : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      encVCBase (encList encNat) := by fun_prop
  have hm : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2) encVCBase encNat := by
    fun_prop
  have hCout := computableInPolyTime_maskSubsetCompl.comp ((hC.prod hm).prod (const 0))
  have hI2 := computableInPolyTime_highDegIndep.comp ((hG.prod hC).prod hCout)
  exact filterWithInput hI2 computableInPolyTime_vcHasCycleInF0

private theorem computableInPolyTime_vcBipartiteGraph :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => vcBipartiteGraph p.1.1 p.1.2 p.2)
      encVCBase encGraph := by
  have hFS := computableInPolyTime_vcFreeSlots
  have hFI := computableInPolyTime_vcFreeIndep
  have hFIlen : ComputableInPolyTime _ encVCBase encUnary := (length_list encNat).comp hFI
  have hleft : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => (vcFreeSlots p.1.1 p.1.2 p.2).map fun j => 2 * j)
      encVCBase (encList encNat) :=
    mapWithInput hFS (unary_to_binary.comp (unary_mul.comp ((const 2).prod (snd _ _))))
  have hright : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (List.range (vcFreeIndep p.1.1 p.1.2 p.2).length).map fun idx => 2 * idx + 1)
      encVCBase (encList encNat) :=
    mapWithInput (ComputableInPolyTime.range.comp hFIlen)
      (unary_to_binary.comp (unary_add.comp ((unary_mul.comp ((const 2).prod (snd _ _))).prod
        (const 1))))
  have hedges : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (vcFreeSlots p.1.1 p.1.2 p.2).flatMap fun j =>
          ((List.range (vcFreeIndep p.1.1 p.1.2 p.2).length).filter fun idx =>
            vcValidCand p.1.1 p.1.2 p.2 j ((vcFreeIndep p.1.1 p.1.2 p.2).getD idx 0)).map
            fun idx => (2 * j, 2 * idx + 1))
      encVCBase (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hFS ?_
    have hflt : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
          (List.range (vcFreeIndep q.1.1.1 q.1.1.2 q.1.2).length).filter fun idx =>
            vcValidCand q.1.1.1 q.1.1.2 q.1.2 q.2
              ((vcFreeIndep q.1.1.1 q.1.1.2 q.1.2).getD idx 0))
        (encPair encVCBase encUnary) (encList encUnary) := by
      refine filterWithInput
        (ComputableInPolyTime.range.comp (hFIlen.comp (fst encVCBase encUnary))) ?_
      have hfst1 := fst (encPair encVCBase encUnary) encUnary
      have hsnd1 := snd (encPair encVCBase encUnary) encUnary
      have hu := (listGetD (encA := encNat) 0).comp
        ((hFI.comp ((fst encVCBase encUnary).comp hfst1)).prod hsnd1)
      exact computableInPolyTime_vcValidCand.comp (hfst1.prod hu)
    exact mapWithInput hflt
      ((unary_to_binary.comp (unary_mul.comp ((const 2).prod ((snd _ _).comp (fst _ _))))).prod
        (unary_to_binary.comp (unary_add.comp ((unary_mul.comp ((const 2).prod (snd _ _))).prod
          (const 1)))))
  exact (encGraph_mk_polyTime (listAppend' hleft hright) hedges).of_enc_eq fun p =>
    congrArg encGraph (by unfold vcBipartiteGraph; rfl)

private lemma bool_and_10_assoc (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) :
    (((((b1 && b2) && b3) && b4) && b5) && ((b6 && b7) && ((b8 && b9) && b10))) =
      (b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10) := by
  simp only [Bool.and_assoc]

private lemma beq_eq_decide_eq (a b : ℕ) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

private abbrev encVCIn : ((Graph × List ℕ) × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat

private theorem vcIn_G :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.1) encVCIn encGraph :=
  (((fst encGraph (encList encNat)).comp (fst _ _)).comp (fst _ _)).of_enc_eq fun _ => rfl

private theorem vcIn_C :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.2)
      encVCIn (encList encNat) :=
  (((snd encGraph (encList encNat)).comp (fst _ _)).comp (fst _ _)).of_enc_eq fun _ => rfl

private theorem vcIn_k :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.2) encVCIn encNat :=
  ((snd (encPair encGraph (encList encNat)) encNat).comp (fst _ _)).of_enc_eq fun _ => rfl

private theorem vcIn_m :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.2) encVCIn encNat :=
  snd _ _

private theorem vcIn_base :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => ((p.1.1.1, p.1.1.2), p.2))
      encVCIn encVCBase :=
  (vcIn_G.prod vcIn_C).prod vcIn_m

private theorem vcIn_t :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.2.length)
      encVCIn encUnary :=
  ((length_list encNat).comp vcIn_C).of_enc_eq fun _ => rfl

private theorem vcIn_Cin :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => maskSubset p.1.1.2 p.2 0)
      encVCIn (encList encNat) :=
  (computableInPolyTime_maskSubset.comp ((vcIn_C.prod vcIn_m).prod (const 0))).of_enc_eq
    fun _ => rfl

private theorem vcIn_Cout :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => maskSubsetCompl p.1.1.2 p.2 0)
      encVCIn (encList encNat) :=
  (computableInPolyTime_maskSubsetCompl.comp ((vcIn_C.prod vcIn_m).prod (const 0))).of_enc_eq
    fun _ => rfl

private theorem vcIn_CinLen :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => (maskSubset p.1.1.2 p.2 0).length)
      encVCIn encUnary :=
  ((length_list encNat).comp vcIn_Cin).of_enc_eq fun _ => rfl

private theorem vcIn_r :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => (maskSubsetCompl p.1.1.2 p.2 0).length)
      encVCIn encUnary :=
  ((length_list encNat).comp vcIn_Cout).of_enc_eq fun _ => rfl

private theorem vcIn_s :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => vcSlotCount p.1.1.2.length p.2)
      encVCIn encUnary :=
  (computableInPolyTime_vcSlotCount.comp (vcIn_t.prod vcIn_m)).of_enc_eq fun _ => rfl

private theorem vcIn_I2 :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        highDegIndep p.1.1.1 p.1.1.2 (maskSubsetCompl p.1.1.2 p.2 0))
      encVCIn (encList encNat) :=
  (computableInPolyTime_highDegIndep.comp ((vcIn_G.prod vcIn_C).prod vcIn_Cout)).of_enc_eq
    fun _ => rfl

private theorem vcIn_I2Len :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        (highDegIndep p.1.1.1 p.1.1.2 (maskSubsetCompl p.1.1.2 p.2 0)).length)
      encVCIn encUnary :=
  ((length_list encNat).comp vcIn_I2).of_enc_eq fun _ => rfl

private theorem vcIn_Must :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => vcMustVerts p.1.1.1 p.1.1.2 p.2)
      encVCIn (encList encNat) :=
  (computableInPolyTime_vcMustVerts.comp vcIn_base).of_enc_eq fun _ => rfl

private theorem vcIn_MustLen :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => (vcMustVerts p.1.1.1 p.1.1.2 p.2).length)
      encVCIn encUnary :=
  ((length_list encNat).comp vcIn_Must).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_vcCheckMask_p1 :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        ((((decide (vcSlotCount p.1.1.2.length p.2 ≤ (maskSubsetCompl p.1.1.2 p.2 0).length) &&
          decide (vcSlotCount p.1.1.2.length p.2 ≤
            (highDegIndep p.1.1.1 p.1.1.2 (maskSubsetCompl p.1.1.2 p.2 0)).length)) &&
          decide (p.1.2 + vcSlotCount p.1.1.2.length p.2 ≤
            (maskSubset p.1.1.2 p.2 0).length +
              (highDegIndep p.1.1.1 p.1.1.2 (maskSubsetCompl p.1.1.2 p.2 0)).length)) &&
          isAcyclicBool (vcAbstractGraph p.1.1.1 p.1.1.2 p.2)
            (List.range ((maskSubsetCompl p.1.1.2 p.2 0).length +
              vcSlotCount p.1.1.2.length p.2))) &&
          decide ((vcMustVerts p.1.1.1 p.1.1.2 p.2).length ≤
            vcSlotCount p.1.1.2.length p.2)))
      encVCIn encBool := by
  have hF0 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => vcAbstractGraph p.1.1.1 p.1.1.2 p.2)
      encVCIn encGraph :=
    (computableInPolyTime_vcAbstractGraph.comp vcIn_base).of_enc_eq fun _ => rfl
  have hV0 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        List.range ((maskSubsetCompl p.1.1.2 p.2 0).length + vcSlotCount p.1.1.2.length p.2))
      encVCIn (encList encNat) :=
    (computableInPolyTime_range_nat (unary_add.comp (vcIn_r.prod vcIn_s))).of_enc_eq fun _ => rfl
  have hc1 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        decide (vcSlotCount p.1.1.2.length p.2 ≤ (maskSubsetCompl p.1.1.2 p.2 0).length))
      encVCIn encBool := (unary_le.comp (vcIn_s.prod vcIn_r)).of_enc_eq fun _ => rfl
  have hc2 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        decide (vcSlotCount p.1.1.2.length p.2 ≤
          (highDegIndep p.1.1.1 p.1.1.2 (maskSubsetCompl p.1.1.2 p.2 0)).length))
      encVCIn encBool := (unary_le.comp (vcIn_s.prod vcIn_I2Len)).of_enc_eq fun _ => rfl
  have hc3 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        decide (p.1.2 + vcSlotCount p.1.1.2.length p.2 ≤
          (maskSubset p.1.1.2 p.2 0).length +
            (highDegIndep p.1.1.1 p.1.1.2 (maskSubsetCompl p.1.1.2 p.2 0)).length))
      encVCIn encBool :=
    (binary_le.comp ((binary_add' vcIn_k (unary_to_binary.comp vcIn_s)).prod
      (unary_to_binary.comp (unary_add.comp (vcIn_CinLen.prod vcIn_I2Len))))).of_enc_eq
      fun _ => rfl
  have hc4 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        isAcyclicBool (vcAbstractGraph p.1.1.1 p.1.1.2 p.2)
          (List.range ((maskSubsetCompl p.1.1.2 p.2 0).length +
            vcSlotCount p.1.1.2.length p.2)))
      encVCIn encBool :=
    (computableInPolyTime_isAcyclicBool.comp (hF0.prod hV0)).of_enc_eq fun _ => rfl
  have hc5 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        decide ((vcMustVerts p.1.1.1 p.1.1.2 p.2).length ≤ vcSlotCount p.1.1.2.length p.2))
      encVCIn encBool := (unary_le.comp (vcIn_MustLen.prod vcIn_s)).of_enc_eq fun _ => rfl
  exact bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5

private theorem computableInPolyTime_vcCheckMask_p2 :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        ((List.range (vcMustVerts p.1.1.1 p.1.1.2 p.2).length).all fun i =>
            decide (vcMustSlot p.1.1.2.length p.2 i < vcSlotCount p.1.1.2.length p.2)) &&
          ((List.range (vcMustVerts p.1.1.1 p.1.1.2 p.2).length).all fun i1 =>
            (List.range (vcMustVerts p.1.1.1 p.1.1.2 p.2).length).all fun i2 =>
              decide (i1 = i2) ||
                decide (vcMustSlot p.1.1.2.length p.2 i1 ≠ vcMustSlot p.1.1.2.length p.2 i2)))
      encVCIn encBool := by
  have hc6 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        (List.range (vcMustVerts p.1.1.1 p.1.1.2 p.2).length).all fun i =>
          decide (vcMustSlot p.1.1.2.length p.2 i < vcSlotCount p.1.1.2.length p.2))
      encVCIn encBool := by
    refine allWithInput (ComputableInPolyTime.range.comp vcIn_MustLen) ?_
    have hfstI := fst encVCIn encUnary
    have hsndU := snd encVCIn encUnary
    have hms := computableInPolyTime_vcMustSlot.comp
      (((vcIn_t.comp hfstI).prod (vcIn_m.comp hfstI)).prod hsndU)
    exact (unary_lt.comp (hms.prod (vcIn_s.comp hfstI))).of_enc_eq fun _ => rfl
  have hc7 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        (List.range (vcMustVerts p.1.1.1 p.1.1.2 p.2).length).all fun i1 =>
          (List.range (vcMustVerts p.1.1.1 p.1.1.2 p.2).length).all fun i2 =>
            decide (i1 = i2) ||
              decide (vcMustSlot p.1.1.2.length p.2 i1 ≠ vcMustSlot p.1.1.2.length p.2 i2))
      encVCIn encBool := by
    refine allWithInput (ComputableInPolyTime.range.comp vcIn_MustLen) ?_
    refine allWithInput (ComputableInPolyTime.range.comp (vcIn_MustLen.comp (fst encVCIn encUnary)))
      ?_
    let encR := encPair (encPair encVCIn encUnary) encUnary
    have hfst1 := fst (encPair encVCIn encUnary) encUnary
    have hi1 : ComputableInPolyTime _ encR encUnary := (snd encVCIn encUnary).comp hfst1
    have hi2 : ComputableInPolyTime _ encR encUnary := snd (encPair encVCIn encUnary) encUnary
    have ht2 := vcIn_t.comp ((fst encVCIn encUnary).comp hfst1)
    have hm2 := vcIn_m.comp ((fst encVCIn encUnary).comp hfst1)
    have hms1 := computableInPolyTime_vcMustSlot.comp ((ht2.prod hm2).prod hi1)
    have hms2 := computableInPolyTime_vcMustSlot.comp ((ht2.prod hm2).prod hi2)
    have heq12 : ComputableInPolyTime
        (fun r : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => decide (r.1.2 = r.2)) encR encBool :=
      (unary_beq hi1 hi2).of_enc_eq fun r => congrArg encBool (beq_eq_decide_eq _ _)
    have hne_ms : ComputableInPolyTime
        (fun r : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          decide (vcMustSlot r.1.1.1.1.2.length r.1.1.2 r.1.2 ≠
            vcMustSlot r.1.1.1.1.2.length r.1.1.2 r.2)) encR encBool :=
      (bool_not.comp (unary_beq hms1 hms2)).of_enc_eq fun r =>
        congrArg encBool (by
          dsimp only [Function.comp_apply]
          rw [beq_eq_decide_eq]
          by_cases h : vcMustSlot r.1.1.1.1.2.length r.1.1.2 r.1.2 =
            vcMustSlot r.1.1.1.1.2.length r.1.1.2 r.2 <;> simp [h])
    exact bool_or' heq12 hne_ms
  exact bool_and' hc6 hc7

private theorem computableInPolyTime_vcCheckMask_p3 :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        (((List.range (vcMustVerts p.1.1.1 p.1.1.2 p.2).length).all fun i =>
            vcValidCand p.1.1.1 p.1.1.2 p.2 (vcMustSlot p.1.1.2.length p.2 i)
              ((vcMustVerts p.1.1.1 p.1.1.2 p.2).getD i 0)) &&
          ((List.range (maskSubset p.1.1.2 p.2 0).length).all fun i =>
            vcCinWitnessOk p.1.1.1 p.1.1.2 p.2 i)) &&
          decide ((vcBipartiteGraph p.1.1.1 p.1.1.2 p.2).maximumMatching.length =
            (vcFreeSlots p.1.1.1 p.1.1.2 p.2).length))
      encVCIn encBool := by
  have hFS : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => vcFreeSlots p.1.1.1 p.1.1.2 p.2)
      encVCIn (encList encUnary) :=
    (computableInPolyTime_vcFreeSlots.comp vcIn_base).of_enc_eq fun _ => rfl
  have hH : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => vcBipartiteGraph p.1.1.1 p.1.1.2 p.2)
      encVCIn encGraph :=
    (computableInPolyTime_vcBipartiteGraph.comp vcIn_base).of_enc_eq fun _ => rfl
  have hc8 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        (List.range (vcMustVerts p.1.1.1 p.1.1.2 p.2).length).all fun i =>
          vcValidCand p.1.1.1 p.1.1.2 p.2 (vcMustSlot p.1.1.2.length p.2 i)
            ((vcMustVerts p.1.1.1 p.1.1.2 p.2).getD i 0))
      encVCIn encBool := by
    refine allWithInput (ComputableInPolyTime.range.comp vcIn_MustLen) ?_
    have hfstI := fst encVCIn encUnary
    have hsndU := snd encVCIn encUnary
    have hms := computableInPolyTime_vcMustSlot.comp
      (((vcIn_t.comp hfstI).prod (vcIn_m.comp hfstI)).prod hsndU)
    have hmu := (listGetD (encA := encNat) 0).comp ((vcIn_Must.comp hfstI).prod hsndU)
    exact (computableInPolyTime_vcValidCand.comp
      (((vcIn_base.comp hfstI).prod hms).prod hmu)).of_enc_eq fun _ => rfl
  have hc9 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        (List.range (maskSubset p.1.1.2 p.2 0).length).all fun i =>
          vcCinWitnessOk p.1.1.1 p.1.1.2 p.2 i)
      encVCIn encBool := by
    refine allWithInput (ComputableInPolyTime.range.comp vcIn_CinLen) ?_
    exact (computableInPolyTime_vcCinWitnessOk.comp
      ((vcIn_base.comp (fst encVCIn encUnary)).prod (snd encVCIn encUnary))).of_enc_eq
      fun _ => rfl
  have hc10 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        decide ((vcBipartiteGraph p.1.1.1 p.1.1.2 p.2).maximumMatching.length =
          (vcFreeSlots p.1.1.1 p.1.1.2 p.2).length))
      encVCIn encBool :=
    (unary_beq ((length_list (encPair encNat encNat)).comp
      (Graph.computableInPolyTime_maximumMatching.comp hH))
      ((length_list encUnary).comp hFS)).of_enc_eq fun p =>
        congrArg encBool (beq_eq_decide_eq _ _)
  exact bool_and' (bool_and' hc8 hc9) hc10

/-- Native multitape polynomial-time certificate for `vcCheckMask`. -/
theorem computableInPolyTime_vcCheckMask :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => vcCheckMask p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encBool :=
  (bool_and' computableInPolyTime_vcCheckMask_p1
    (bool_and' computableInPolyTime_vcCheckMask_p2
      computableInPolyTime_vcCheckMask_p3)).of_enc_eq fun p =>
    congrArg encBool (by
      unfold vcCheckMask
      dsimp only
      exact (bool_and_10_assoc _ _ _ _ _ _ _ _ _ _).symm)

end CheckerPolyTime

/-! ### Graph-structural helpers and soundness of `vcCheckMask` -/

section CheckerSoundness

theorem vcAbstractGraph_vertices (G : Graph) (C : List ℕ) (mask : ℕ) :
    (vcAbstractGraph G C mask).vertices =
      List.range ((maskSubsetCompl C mask 0).length + vcSlotCount C.length mask) := rfl

theorem vcAbstractGraph_congr {G : Graph} {C : List ℕ} {m1 m2 : ℕ}
    (hCout : maskSubsetCompl C m1 0 = maskSubsetCompl C m2 0)
    (hs : vcSlotCount C.length m1 = vcSlotCount C.length m2)
    (hpar : ∀ a < (maskSubsetCompl C m2 0).length + vcSlotCount C.length m2,
      vcSlotPar C.length m1 a = vcSlotPar C.length m2 a) :
    vcAbstractGraph G C m1 = vcAbstractGraph G C m2 := by
  unfold vcAbstractGraph; dsimp only; simp only [hCout, hs]
  congr 1; congr 1
  exact List.flatMap_congr fun a ha => by simp only [hpar a (List.mem_range.mp ha)]

theorem vcHasCycleInF0_eq_true_iff {G : Graph} {C : List ℕ} {mask u : ℕ} :
    vcHasCycleInF0 G C mask u = true ↔
      ∃ a < (maskSubsetCompl C mask 0).length, ∃ b < (maskSubsetCompl C mask 0).length,
        a ≠ b ∧ G.adjBool u ((maskSubsetCompl C mask 0).getD a 0) = true ∧
        G.adjBool u ((maskSubsetCompl C mask 0).getD b 0) = true ∧
        reachableBool (vcAbstractGraph G C mask)
          (List.range ((maskSubsetCompl C mask 0).length + vcSlotCount C.length mask)) a b =
          true := by
  unfold vcHasCycleInF0
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem vcHasCycleInF0_congr {G : Graph} {C : List ℕ} {m1 m2 u : ℕ}
    (hCout : maskSubsetCompl C m1 0 = maskSubsetCompl C m2 0)
    (hs : vcSlotCount C.length m1 = vcSlotCount C.length m2)
    (hF0 : vcAbstractGraph G C m1 = vcAbstractGraph G C m2) :
    vcHasCycleInF0 G C m1 u = vcHasCycleInF0 G C m2 u := by
  unfold vcHasCycleInF0; dsimp only; rw [hCout, hs, hF0]

theorem mem_vcMustVerts_iff {G : Graph} {C : List ℕ} {mask u : ℕ} :
    u ∈ vcMustVerts G C mask ↔
      u ∈ highDegIndep G C (maskSubsetCompl C mask 0) ∧ vcHasCycleInF0 G C mask u = false := by
  simp only [vcMustVerts, List.mem_filter, Bool.not_eq_true']

theorem vcMustVerts_sublist (G : Graph) (C : List ℕ) (mask : ℕ) :
    (vcMustVerts G C mask).Sublist (highDegIndep G C (maskSubsetCompl C mask 0)) :=
  List.filter_sublist

theorem vcMustVerts_congr {G : Graph} {C : List ℕ} {m1 m2 : ℕ}
    (hCout : maskSubsetCompl C m1 0 = maskSubsetCompl C m2 0)
    (hcyc : ∀ u, vcHasCycleInF0 G C m1 u = vcHasCycleInF0 G C m2 u) :
    vcMustVerts G C m1 = vcMustVerts G C m2 := by
  unfold vcMustVerts; dsimp only; rw [hCout]
  exact List.filter_congr fun u _ => by rw [hcyc u]

theorem mem_vcFixedAnchors_iff {G : Graph} {C : List ℕ} {mask : ℕ} {p : ℕ × ℕ} :
    p ∈ vcFixedAnchors G C mask ↔
      (∃ a < (maskSubsetCompl C mask 0).length, ((maskSubsetCompl C mask 0).getD a 0, a) = p) ∨
      (∃ u ∈ lowDegIndep G C (maskSubsetCompl C mask 0), ∃ a < (maskSubsetCompl C mask 0).length,
        G.adjBool u ((maskSubsetCompl C mask 0).getD a 0) = true ∧ (u, a) = p) := by
  simp only [vcFixedAnchors, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_filter, and_assoc]

theorem vcFixedAnchors_congr {G : Graph} {C : List ℕ} {m1 m2 : ℕ}
    (hCout : maskSubsetCompl C m1 0 = maskSubsetCompl C m2 0) :
    vcFixedAnchors G C m1 = vcFixedAnchors G C m2 := by
  unfold vcFixedAnchors; dsimp only; rw [hCout]

theorem vcHasFixedCycle_eq_true_iff {G : Graph} {C : List ℕ} {mask w : ℕ} :
    vcHasFixedCycle G C mask w = true ↔
      ∃ p ∈ vcFixedAnchors G C mask, ∃ q ∈ vcFixedAnchors G C mask,
        p.1 ≠ q.1 ∧ G.adjBool w p.1 = true ∧ G.adjBool w q.1 = true ∧
        reachableBool (vcAbstractGraph G C mask)
          (List.range ((maskSubsetCompl C mask 0).length + vcSlotCount C.length mask)) p.2 q.2 =
          true := by
  unfold vcHasFixedCycle
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem vcHasFixedCycle_congr {G : Graph} {C : List ℕ} {m1 m2 w : ℕ}
    (hCout : maskSubsetCompl C m1 0 = maskSubsetCompl C m2 0)
    (hs : vcSlotCount C.length m1 = vcSlotCount C.length m2)
    (hF0 : vcAbstractGraph G C m1 = vcAbstractGraph G C m2) :
    vcHasFixedCycle G C m1 w = vcHasFixedCycle G C m2 w := by
  unfold vcHasFixedCycle; dsimp only; rw [hCout, hs, hF0, vcFixedAnchors_congr hCout]

theorem vcCinWitnessOk_eq_true_iff {G : Graph} {C : List ℕ} {mask i : ℕ} :
    vcCinWitnessOk G C mask i = true ↔
      vcHasFixedCycle G C mask ((maskSubset C mask 0).getD i 0) = true ∨
      (vcWitJ1 C.length mask i < vcSlotCount C.length mask ∧
        vcWitJ2 C.length mask i = vcSlotCount C.length mask ∧
        ∃ p ∈ vcFixedAnchors G C mask,
          G.adjBool ((maskSubset C mask 0).getD i 0) p.1 = true ∧
          reachableBool (vcAbstractGraph G C mask)
            (List.range ((maskSubsetCompl C mask 0).length + vcSlotCount C.length mask))
            p.2 ((maskSubsetCompl C mask 0).length + vcWitJ1 C.length mask i) = true) ∨
      (vcWitJ1 C.length mask i < vcSlotCount C.length mask ∧
        vcWitJ2 C.length mask i < vcSlotCount C.length mask ∧
        vcWitJ1 C.length mask i ≠ vcWitJ2 C.length mask i ∧
        reachableBool (vcAbstractGraph G C mask)
          (List.range ((maskSubsetCompl C mask 0).length + vcSlotCount C.length mask))
          ((maskSubsetCompl C mask 0).length + vcWitJ1 C.length mask i)
          ((maskSubsetCompl C mask 0).length + vcWitJ2 C.length mask i) = true) := by
  unfold vcCinWitnessOk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    or_assoc, and_assoc]

theorem vcValidCand_eq_true_iff {G : Graph} {C : List ℕ} {mask j u : ℕ} :
    vcValidCand G C mask j u = true ↔
      (∀ a < (maskSubsetCompl C mask 0).length,
        G.adjBool u ((maskSubsetCompl C mask 0).getD a 0) =
          decide (vcSlotPar C.length mask ((maskSubsetCompl C mask 0).length + j) = a ∨
            vcSlotPar C.length mask a = (maskSubsetCompl C mask 0).length + j)) ∧
      (∀ i < (maskSubset C mask 0).length,
        ¬ (vcWitJ1 C.length mask i = j ∨ vcWitJ2 C.length mask i = j) ∨
          G.adjBool u ((maskSubset C mask 0).getD i 0) = true) := by
  unfold vcValidCand
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]

theorem mem_vcUsedSlots_iff {G : Graph} {C : List ℕ} {mask j : ℕ} :
    j ∈ vcUsedSlots G C mask ↔
      ∃ i < (vcMustVerts G C mask).length, vcMustSlot C.length mask i = j := by
  simp only [vcUsedSlots, List.mem_map, List.mem_range]

theorem mem_vcFreeSlots_iff {G : Graph} {C : List ℕ} {mask j : ℕ} :
    j ∈ vcFreeSlots G C mask ↔
      j < vcSlotCount C.length mask ∧ j ∉ vcUsedSlots G C mask := by
  simp only [vcFreeSlots, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not]

theorem mem_vcFreeIndep_iff {G : Graph} {C : List ℕ} {mask u : ℕ} :
    u ∈ vcFreeIndep G C mask ↔
      u ∈ highDegIndep G C (maskSubsetCompl C mask 0) ∧ vcHasCycleInF0 G C mask u = true := by
  simp only [vcFreeIndep, List.mem_filter]

theorem mem_vcBipartiteGraph_vertices_iff {G : Graph} {C : List ℕ} {mask v : ℕ} :
    v ∈ (vcBipartiteGraph G C mask).vertices ↔
      (∃ j ∈ vcFreeSlots G C mask, 2 * j = v) ∨
      (∃ idx < (vcFreeIndep G C mask).length, 2 * idx + 1 = v) := by
  simp only [vcBipartiteGraph, List.mem_append, List.mem_map, List.mem_range]

theorem mem_vcBipartiteGraph_edges_iff {G : Graph} {C : List ℕ} {mask : ℕ} {e : ℕ × ℕ} :
    e ∈ (vcBipartiteGraph G C mask).edges ↔
      ∃ j ∈ vcFreeSlots G C mask, ∃ idx < (vcFreeIndep G C mask).length,
        vcValidCand G C mask j ((vcFreeIndep G C mask).getD idx 0) = true ∧
        (2 * j, 2 * idx + 1) = e := by
  simp only [vcBipartiteGraph, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, and_assoc]

theorem vcCheckMask_eq_true_iff {G : Graph} {C : List ℕ} {k mask : ℕ} :
    vcCheckMask G C k mask = true ↔
      vcSlotCount C.length mask ≤ (maskSubsetCompl C mask 0).length ∧
      vcSlotCount C.length mask ≤ (highDegIndep G C (maskSubsetCompl C mask 0)).length ∧
      k + vcSlotCount C.length mask ≤
        (maskSubset C mask 0).length + (highDegIndep G C (maskSubsetCompl C mask 0)).length ∧
      isAcyclicBool (vcAbstractGraph G C mask)
        (List.range ((maskSubsetCompl C mask 0).length + vcSlotCount C.length mask)) = true ∧
      (vcMustVerts G C mask).length ≤ vcSlotCount C.length mask ∧
      (∀ i < (vcMustVerts G C mask).length,
        vcMustSlot C.length mask i < vcSlotCount C.length mask) ∧
      (∀ i1 < (vcMustVerts G C mask).length, ∀ i2 < (vcMustVerts G C mask).length,
        i1 = i2 ∨ vcMustSlot C.length mask i1 ≠ vcMustSlot C.length mask i2) ∧
      (∀ i < (vcMustVerts G C mask).length,
        vcValidCand G C mask (vcMustSlot C.length mask i)
          ((vcMustVerts G C mask).getD i 0) = true) ∧
      (∀ i < (maskSubset C mask 0).length, vcCinWitnessOk G C mask i = true) ∧
      (vcBipartiteGraph G C mask).maximumMatching.length = (vcFreeSlots G C mask).length := by
  unfold vcCheckMask
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, and_assoc]

/-- Adjacency characterization of `vcAbstractGraph`. -/
theorem vcAbstractGraph_adj_iff (G : Graph) (C : List ℕ) (mask : ℕ)
    {x y : {v // v ∈ (vcAbstractGraph G C mask).vertices}} :
    let C_out := maskSubsetCompl C mask 0
    let r := C_out.length
    let t := C.length
    (vcAbstractGraph G C mask).induced.Adj x y ↔
      (x.1 < r ∧ y.1 < r ∧ G.adjBool (C_out.getD x.1 0) (C_out.getD y.1 0) = true) ∨
      (x.1 < r ∧ r ≤ y.1 ∧ (vcSlotPar t mask y.1 = x.1 ∨ vcSlotPar t mask x.1 = y.1)) ∨
      (r ≤ x.1 ∧ y.1 < r ∧ (vcSlotPar t mask x.1 = y.1 ∨ vcSlotPar t mask y.1 = x.1)) := by
  intro C_out r t
  set s := vcSlotCount t mask
  have hx : x.1 < r + s := List.mem_range.mp x.2
  have hy : y.1 < r + s := List.mem_range.mp y.2
  change (x.1 ≠ y.1 ∧ ((x.1, y.1) ∈ (vcAbstractGraph G C mask).edges ∨
    (y.1, x.1) ∈ (vcAbstractGraph G C mask).edges)) ↔ _
  have hmemE : ∀ u v : ℕ, (u, v) ∈ (vcAbstractGraph G C mask).edges ↔
      (u < r ∧ v < r ∧ G.adjBool (C_out.getD u 0) (C_out.getD v 0) = true) ∨
      (u < r + s ∧ v = vcSlotPar t mask u ∧ v < r + s ∧
        ((u < r ∧ r ≤ v) ∨ (r ≤ u ∧ v < r))) := by
    intro u v
    simp only [vcAbstractGraph, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_map, List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro (⟨a, ha, b, ⟨hb, hadj⟩, rfl, rfl⟩ | ⟨a, ha, hmem⟩)
      · exact Or.inl ⟨ha, hb, hadj⟩
      · split_ifs at hmem with hcond
        · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
          obtain ⟨rfl, rfl⟩ := hmem
          exact Or.inr ⟨ha, rfl, hcond.1, hcond.2⟩
        · simp at hmem
    · rintro (⟨hu, hv, hadj⟩ | ⟨hu, rfl, hv, hcross⟩)
      · exact Or.inl ⟨u, hu, v, ⟨hv, hadj⟩, rfl, rfl⟩
      · right
        refine ⟨u, hu, ?_⟩
        rw [ite_eq_left_iff.mpr fun h => (h ⟨hv, hcross⟩).elim]
        exact List.mem_singleton_self _
  rw [hmemE, hmemE]
  constructor
  · rintro ⟨hne, (⟨hx', hy', hadj⟩ | ⟨_, hpy, _, hcross⟩) |
      (⟨hy', hx', hadj⟩ | ⟨_, hpx, _, hcross⟩)⟩
    · exact Or.inl ⟨hx', hy', hadj⟩
    · rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2, Or.inr hpy.symm⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, Or.inl hpy.symm⟩)
    · refine Or.inl ⟨hx', hy', ?_⟩
      rw [G.adjBool_eq_true_iff] at hadj ⊢
      exact hadj.symm
    · rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h2, h1, Or.inr hpx.symm⟩)
      · exact Or.inr (Or.inl ⟨h2, h1, Or.inl hpx.symm⟩)
  · rintro (⟨hx', hy', hadj⟩ | ⟨hx', hy', hpar⟩ | ⟨hx', hy', hpar⟩)
    · refine ⟨?_, Or.inl (Or.inl ⟨hx', hy', hadj⟩)⟩
      intro heq
      rw [heq, G.adjBool_eq_true_iff] at hadj
      exact hadj.ne rfl
    · refine ⟨by omega, ?_⟩
      rcases hpar with h | h
      · exact Or.inr (Or.inr ⟨hy, h.symm, hx, Or.inr ⟨hy', hx'⟩⟩)
      · exact Or.inl (Or.inr ⟨hx, h.symm, hy, Or.inl ⟨hx', hy'⟩⟩)
    · refine ⟨by omega, ?_⟩
      rcases hpar with h | h
      · exact Or.inl (Or.inr ⟨hx, h.symm, hy, Or.inr ⟨hx', hy'⟩⟩)
      · exact Or.inr (Or.inr ⟨hy, h.symm, hx, Or.inl ⟨hy', hx'⟩⟩)

end CheckerSoundness

end Papers.arxiv_2208_01953
