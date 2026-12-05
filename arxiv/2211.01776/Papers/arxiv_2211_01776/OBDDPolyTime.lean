module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Zantema, "Complexity of Simon's
   problem in classical sense", arXiv:2211.01776, https://arxiv.org/abs/2211.01776. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2211_01776.GF2PolyTime
public import Papers.arxiv_2211_01776.OBDD
public import Papers.arxiv_2211_01776.OBDDReduce
public import Papers.arxiv_2211_01776.OBDDSymmetry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Complexity Certificates for OBDD Symmetry (Theorem 3)

Proves `ComputableInPolyTime` on `CslibFrontier` multi-tape Turing machines for Bryant's
bottom-up OBDD reduction `rawReduceOBDD`, the bottom-up symmetry basis algorithm
`OBDD.symmetryBasis` (completing Theorem 3 of `arXiv:2211.01776`, `simonarx.tex:324-327`), and
deduces that the OBDD symmetry decision problem `OBDD_SIM` lies in `P encOBDD`.

## Main definitions

* `Papers.arxiv_2211_01776.encRawOBDD`, `Papers.arxiv_2211_01776.encOBDD`: canonical
  polynomial-size encodings of raw and structured ordered BDDs.
* `Papers.arxiv_2211_01776.OBDD_SIM`: decision problem asking whether an ordered BDD has a
  nonzero symmetry vector.

## Main results

* `Papers.arxiv_2211_01776.computableInPolyTime_rawReduceOBDD`: `rawReduceOBDD` is
  polynomial-time.
* `Papers.arxiv_2211_01776.computableInPolyTime_rawSymmetryBasis`: `rawSymmetryBasis` is
  polynomial-time.
* `Papers.arxiv_2211_01776.computableInPolyTime_symmetryBasis`: **Theorem 3 (polytime)** —
  `OBDD.symmetryBasis` is computable in polynomial time with respect to `encOBDD`.
* `Papers.arxiv_2211_01776.obdd_sim_mem_P`: `OBDD_SIM ∈ P encOBDD`.
-/

public section

namespace Papers.arxiv_2211_01776

open Cslib Cslib.BitString Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Composition helper avoiding kernel `whnf` blowup when composing with `@[expose]` defs. -/
private theorem polyComp {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : α → β} {h : α → γ}
    (hf : ComputableInPolyTime f encB encC) (hg : ComputableInPolyTime g encA encB)
    (heq : ∀ x, f (g x) = h x) : ComputableInPolyTime h encA encC :=
  (funext heq) ▸ hf.comp hg

private theorem polyOptionElim {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {value : α → Option β} {fallback : α → γ} {bodyPair : α × β → γ}
    {h : α → γ}
    (hvalue : ComputableInPolyTime value encA (encOption encB))
    (hfallback : ComputableInPolyTime fallback encA encC)
    (hbody : ComputableInPolyTime bodyPair (encPair encA encB) encC)
    (heq : ∀ x, (value x).elim (fallback x) (fun b => bodyPair (x, b)) = h x) :
    ComputableInPolyTime h encA encC :=
  (funext heq) ▸ optionElimWithInput (body := fun a b => bodyPair (a, b)) hvalue hfallback hbody

private theorem polyIte {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {c : α → Bool} {t e h : α → β}
    (hc : ComputableInPolyTime c encA encBool)
    (ht : ComputableInPolyTime t encA encB) (he : ComputableInPolyTime e encA encB)
    (heq : ∀ x, (if c x then t x else e x) = h x) : ComputableInPolyTime h encA encB :=
  (funext heq) ▸ ite' hc ht he

private theorem polyMapWith {α β γ δ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {encD : δ ↪ List Bool}
    {f : β × γ → δ} {p : α → β} {l : α → List γ} {h : α → List δ}
    (hf : ComputableInPolyTime f (encPair encB encC) encD)
    (hp : ComputableInPolyTime p encA encB) (hl : ComputableInPolyTime l encA (encList encC))
    (heq : ∀ x, (l x).map (fun c => f (p x, c)) = h x) :
    ComputableInPolyTime h encA (encList encD) :=
  (funext heq) ▸ mapWith hf hp hl

/-! ### Encodings for raw and structured OBDDs -/

/-- Encoding for a raw OBDD node triple `(var, hi, lo)`. -/
abbrev encRawNode : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

/-- Encoding for a raw OBDD `(n, (nodes, outputs))`. -/
abbrev encRawOBDD : (ℕ × (List (ℕ × ℕ × ℕ) × List ℕ)) ↪ List Bool :=
  encPair encUnary (encPair (encList encRawNode) (encList encUnary))

/-- Encoding for the symmetry DP state `(bases, shifts)`. -/
abbrev encSymState :
    (List (List (List Bool)) × List (List (Option (List Bool)))) ↪ List Bool :=
  encPair (encList (encList encBits)) (encList (encList (encOption encBits)))

/-- Convert a structured OBDD into its canonical raw representation `(n, (rawNodes, rawOutputs))`.
-/
@[expose] def toRawOBDD (x : Σ n m, OBDD n m) : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) :=
  (x.1, (x.2.2.rawNodes, x.2.2.rawOutputs))

theorem toRawOBDD_injective : Function.Injective toRawOBDD := by
  rintro ⟨n₁, m₁, B₁⟩ ⟨n₂, m₂, B₂⟩ h
  simp only [toRawOBDD, Prod.mk.injEq] at h
  obtain ⟨rfl, hnodes, houts⟩ := h
  have hm : m₁ = m₂ := by
    have := congrArg List.length houts
    simpa only [OBDD.length_rawOutputs] using this
  subst hm
  have hB : B₁ = B₂ := by
    have hsize : B₁.size = B₂.size := by
      have := congrArg List.length hnodes
      simpa only [OBDD.length_rawNodes] using this
    cases B₁ with
    | mk sz₁ var₁ hi₁ lo₁ out₁ hlt₁ llt₁ =>
      cases B₂ with
      | mk sz₂ var₂ hi₂ lo₂ out₂ hlt₂ llt₂ =>
        dsimp only at hsize
        subst hsize
        congr 1
        · funext i
          have hi := congrArg (fun l => l.getD i.val (0, 0, 0)) hnodes
          rw [OBDD.getD_rawNodes _ i.isLt, OBDD.getD_rawNodes _ i.isLt] at hi
          simp only [Prod.mk.injEq] at hi
          exact Fin.ext hi.1
        · funext i
          have hi := congrArg (fun l => l.getD i.val (0, 0, 0)) hnodes
          rw [OBDD.getD_rawNodes _ i.isLt, OBDD.getD_rawNodes _ i.isLt] at hi
          simp only [Prod.mk.injEq] at hi
          have := congrArg (decodeRef sz₁) hi.2.1
          simpa only [decodeRef_encodeRef] using this
        · funext i
          have hi := congrArg (fun l => l.getD i.val (0, 0, 0)) hnodes
          rw [OBDD.getD_rawNodes _ i.isLt, OBDD.getD_rawNodes _ i.isLt] at hi
          simp only [Prod.mk.injEq] at hi
          have := congrArg (decodeRef sz₁) hi.2.2
          simpa only [decodeRef_encodeRef] using this
        · funext o
          have ho := congrArg (fun l => l.getD o.val 0) houts
          rw [OBDD.getD_rawOutputs _ o.isLt, OBDD.getD_rawOutputs _ o.isLt] at ho
          have := congrArg (decodeRef sz₁) ho
          simpa only [decodeRef_encodeRef] using this
  subst hB
  rfl

/-- Canonical polynomial-size encoding of ordered BDDs. -/
@[expose] def encOBDD : (Σ n m, OBDD n m) ↪ List Bool :=
  ⟨fun x => encRawOBDD (toRawOBDD x), encRawOBDD.injective.comp toRawOBDD_injective⟩

theorem encOBDD_apply (x : Σ n m, OBDD n m) : encOBDD x = encRawOBDD (toRawOBDD x) := rfl

/-- The OBDD symmetry decision problem: does an ordered BDD have a nonzero symmetry vector? -/
def OBDD_SIM : Set (Σ n m, OBDD n m) :=
  { x | ∃ s : BitString x.1, s ≠ 0 ∧ s ∈ symmetrySet x.2.2.eval }

/-! ### `List.set` and `gf2SetBit` polynomial-time helpers -/

private theorem list_set_eq {α : Type} (l : List α) (i : ℕ) (x : α) :
    l.set i x = if i < l.length then l.take i ++ x :: l.drop (i + 1) else l := by
  induction l generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.set_cons_succ, List.length_cons, Nat.succ_lt_succ_iff, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append]
      rw [ih k]
      split_ifs <;> rfl

private theorem computableInPolyTime_listSet {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : (List α × ℕ) × α => p.1.1.set p.1.2 p.2)
      (encPair (encPair (encList encA) encUnary) encA) (encList encA) := by
  let encIn := encPair (encPair (encList encA) encUnary) encA
  have hl : ComputableInPolyTime (fun p : (List α × ℕ) × α => p.1.1) encIn (encList encA) :=
    (fst _ _).fst'
  have hi : ComputableInPolyTime (fun p : (List α × ℕ) × α => p.1.2) encIn encUnary :=
    (fst _ _).snd'
  have hx : ComputableInPolyTime (fun p : (List α × ℕ) × α => p.2) encIn encA := snd _ _
  have hcond : ComputableInPolyTime (fun p : (List α × ℕ) × α => decide (p.1.2 < p.1.1.length))
      encIn encBool :=
    polyComp unary_lt (hi.prod ((length_list encA).comp hl)) fun _ => rfl
  have htake := listTakeWithInput hl hi
  have hdrop := listDropWithInput hl (unary_add' hi (const 1))
  have hthen := listAppend' htake (cons' hx hdrop)
  have hite := ite' hcond hthen hl
  convert hite using 1
  funext p
  simp [list_set_eq]

private theorem computableInPolyTime_gf2SetBit :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × (ℕ × Bool) => gf2SetBit p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encBits) (encPair encUnary encBool)) encBits := by
  let encIn := encPair (encPair encUnary encBits) (encPair encUnary encBool)
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × (ℕ × Bool) => p.1.1) encIn encUnary :=
    (fst _ _).fst'
  have hv : ComputableInPolyTime (fun p : (ℕ × List Bool) × (ℕ × Bool) => p.1.2) encIn encBits :=
    (fst _ _).snd'
  have hi : ComputableInPolyTime (fun p : (ℕ × List Bool) × (ℕ × Bool) => p.2.1) encIn encUnary :=
    (snd _ _).fst'
  have hb : ComputableInPolyTime (fun p : (ℕ × List Bool) × (ℕ × Bool) => p.2.2) encIn encBool :=
    (snd _ _).snd'
  have hnorm : ComputableInPolyTime (fun p : (ℕ × List Bool) × (ℕ × Bool) => gf2Norm p.1.1 p.1.2)
      encIn encBits :=
    computableInPolyTime_gf2Xor hn hv ((bitsReplicate false).comp hn)
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × Bool) => decide (p.2.1 < (gf2Norm p.1.1 p.1.2).length))
      encIn encBool :=
    polyComp unary_lt (hi.prod hn) fun p => by simp only [length_gf2Norm]
  have htake := bitsTakeWithInput hnorm hi
  have hdrop := bitsDropWithInput hnorm (unary_add' hi (const 1))
  have hcons : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × Bool) => [p.2.2]) encIn encBits := by
    have h1 := (bits_encList_polyTime encBool).2
    have h2 : ComputableInPolyTime (fun p : (ℕ × List Bool) × (ℕ × Bool) => [p.2.2])
        encIn (encList encBool) := cons' hb (const [])
    exact h1.comp h2
  have hthen := bitsAppend htake (bitsAppend hcons hdrop)
  have hite := ite' hcond hthen hnorm
  convert hite using 1
  funext p
  rw [gf2SetBit_eq_set]
  simp [list_set_eq]

/-! ### Polynomial-time reduction (`rawReduceOBDD`) -/

private theorem computableInPolyTime_findNodeIdx :
    ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => findNodeIdx p.1 p.2)
      (encPair (encList encRawNode) encRawNode) (encOption encUnary) := by
  let encIn := encPair (encList encRawNode) encRawNode
  have hnodes := fst (encList encRawNode) encRawNode
  have hrange : ComputableInPolyTime
      (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => List.range p.1.length)
      encIn (encList encUnary) := by fun_prop
  have htest : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ =>
        decide (q.1.1.getD q.2 (0, 0, 0) = q.1.2))
      (encPair encIn encUnary) encBool := by
    let encQ := encPair encIn encUnary
    have hnd := listGetDWithInput (fst encIn encUnary).fst' (snd encIn encUnary) (0, 0, 0)
    have htgt := (fst encIn encUnary).snd'
    have heq1 := unary_beq hnd.fst' htgt.fst'
    have heq2 := unary_beq hnd.snd'.fst' htgt.snd'.fst'
    have heq3 := unary_beq hnd.snd'.snd' htgt.snd'.snd'
    have hand := bool_and.comp (heq1.prod (bool_and.comp (heq2.prod heq3)))
    convert hand using 1
    funext q
    rcases h : q.1.1.getD q.2 (0, 0, 0) with ⟨a, b, c⟩
    rcases hq : q.1.2 with ⟨a', b', c'⟩
    dsimp only [Function.comp_apply]
    rw [h, hq]
    simp [Prod.mk.injEq]
    rfl
  exact findWithInput hrange htest

private theorem computableInPolyTime_rawReduceNodeStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × ℕ × ℕ)) × (List (ℕ × ℕ × ℕ) × List ℕ)) × ℕ =>
        rawReduceNodeStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encRawNode))
        (encPair (encList encRawNode) (encList encUnary))) encUnary)
      (encPair (encList encRawNode) (encList encUnary)) := by
  let encSt := encPair (encList encRawNode) (encList encUnary)
  let encPar := encPair encUnary (encList encRawNode)
  let encIn := encPair (encPair encPar encSt) encUnary
  have hv : ComputableInPolyTime (fun p : ((ℕ × _) × _) × ℕ => p.1.1.1) encIn encUnary :=
    (fst _ _).fst'.fst'
  have hnodes : ComputableInPolyTime (fun p : ((ℕ × _) × _) × ℕ => p.1.1.2) encIn
      (encList encRawNode) := (fst _ _).fst'.snd'
  have hst : ComputableInPolyTime (fun p : ((ℕ × _) × _) × ℕ => p.1.2) encIn encSt :=
    (fst _ _).snd'
  have hi : ComputableInPolyTime (fun p : ((ℕ × _) × _) × ℕ => p.2) encIn encUnary := snd _ _
  have hnd := listGetDWithInput hnodes hi (0, 0, 0)
  have hh' := listGetDWithInput hst.snd' hnd.snd'.fst' 0
  have hl' := listGetDWithInput hst.snd' hnd.snd'.snd' 0
  have hi2 := unary_add' hi (const 2)
  have htriple := hv.prod (hh'.prod hl')
  have hfind := polyComp computableInPolyTime_findNodeIdx (hst.fst'.prod htriple) fun _ => rfl
  have hset_h := polyComp (computableInPolyTime_listSet encUnary)
    ((hst.snd'.prod hi2).prod hh') fun _ => rfl
  have hset_new := polyComp (computableInPolyTime_listSet encUnary)
    ((hst.snd'.prod hi2).prod
      (unary_add' (polyComp (length_list encRawNode) hst.fst' fun _ => rfl) (const 2)))
    fun _ => rfl
  have hnew_st := (listAppend' hst.fst' (cons' htriple (const []))).prod hset_new
  have hsome_st : ComputableInPolyTime
      (fun q : (((ℕ × _) × _) × ℕ) × ℕ =>
        (q.1.1.2.1, q.1.1.2.2.set (q.1.2 + 2) (q.2 + 2)))
      (encPair encIn encUnary) encSt := by
    have hst' := polyComp hst (fst encIn encUnary) fun _ => rfl
    have hi2' := polyComp hi2 (fst encIn encUnary) fun _ => rfl
    have hj2 := unary_add' (snd encIn encUnary) (const 2)
    exact hst'.fst'.prod
      (polyComp (computableInPolyTime_listSet encUnary) ((hst'.snd'.prod hi2').prod hj2)
        fun _ => rfl)
  have helim := optionElimWithInput
    (body := fun p j => (p.1.2.1, p.1.2.2.set (p.2 + 2) (j + 2))) hfind hnew_st hsome_st
  have hbranch := ite' (unary_beq hh' hl') (hst.fst'.prod hset_h) helim
  have hres := ite' (unary_beq hnd.fst' hv) hbranch hst
  have heq : (fun p : ((ℕ × List (ℕ × ℕ × ℕ)) × (List (ℕ × ℕ × ℕ) × List ℕ)) × ℕ =>
      if (p.1.1.2.getD p.2 (0, 0, 0)).1 == p.1.1.1 then
        if p.1.2.2.getD (p.1.1.2.getD p.2 (0, 0, 0)).2.1 0 ==
            p.1.2.2.getD (p.1.1.2.getD p.2 (0, 0, 0)).2.2 0 then
          (p.1.2.1, p.1.2.2.set (p.2 + 2) (p.1.2.2.getD (p.1.1.2.getD p.2 (0, 0, 0)).2.1 0))
        else
          (findNodeIdx p.1.2.1
            (p.1.1.1, p.1.2.2.getD (p.1.1.2.getD p.2 (0, 0, 0)).2.1 0,
              p.1.2.2.getD (p.1.1.2.getD p.2 (0, 0, 0)).2.2 0)).elim
            (p.1.2.1 ++ [(p.1.1.1, p.1.2.2.getD (p.1.1.2.getD p.2 (0, 0, 0)).2.1 0,
              p.1.2.2.getD (p.1.1.2.getD p.2 (0, 0, 0)).2.2 0)],
              p.1.2.2.set (p.2 + 2) (p.1.2.1.length + 2))
            fun j => (p.1.2.1, p.1.2.2.set (p.2 + 2) (j + 2))
      else p.1.2) =
      (fun p => rawReduceNodeStep p.1.1.1 p.1.1.2 p.1.2 p.2) := by
    funext p
    rfl
  exact heq ▸ hres

/-- Raw value/size bound invariant for `rawReduceOBDD` on arbitrary inputs. -/
private def RawReduceBound (cap maxVal m : ℕ) (st : List (ℕ × ℕ × ℕ) × List ℕ) : Prop :=
  st.1.length ≤ cap ∧
  st.2.length = m ∧
  (∀ t ∈ st.1, t.1 ≤ maxVal ∧ t.2.1 ≤ maxVal ∧ t.2.2 ≤ maxVal) ∧
  (∀ r ∈ st.2, r ≤ maxVal)

private theorem rawReduceNodeStep_bound {v cap maxVal m : ℕ} {nodes : List (ℕ × ℕ × ℕ)}
    {st : List (ℕ × ℕ × ℕ) × List ℕ} {i : ℕ}
    (hv : v ≤ maxVal) (hcap : cap + 2 ≤ maxVal)
    (h : RawReduceBound cap maxVal m st) :
    RawReduceBound (cap + 1) maxVal m (rawReduceNodeStep v nodes st i) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hget : ∀ r, st.2.getD r 0 ≤ maxVal := fun r => by
    by_cases hr : r < st.2.length
    · rw [List.getD_eq_getElem _ _ hr]; exact h4 _ (List.getElem_mem hr)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr)]; omega
  have hset : ∀ (a b : ℕ), b ≤ maxVal → ∀ r ∈ st.2.set a b, r ≤ maxVal := fun a b hb r hr => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    by_cases hja : j = a
    · subst hja; rw [List.getElem_set_self]; exact hb
    · rw [List.getElem_set_ne (Ne.symm hja)]
      exact h4 _ (List.getElem_mem (by simp only [List.length_set] at hj; exact hj))
  rw [rawReduceNodeStep_eq]
  dsimp only
  split_ifs
  · exact ⟨by dsimp only; omega, by simp [h2], h3, hset _ _ (hget _)⟩
  · rcases hfind : findNodeIdx st.1 _ with _ | j
    · simp only [Option.elim_none]
      refine ⟨by simp; omega, by simp [h2], fun t ht => ?_, hset _ _ (by omega)⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact h3 t ht
      · rw [List.mem_singleton.mp ht]; exact ⟨hv, hget _, hget _⟩
    · simp only [Option.elim_some]
      have hjlt : j < st.1.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      exact ⟨by dsimp only; omega, by simp [h2], h3, hset _ _ (by omega)⟩
  · exact ⟨by omega, h2, h3, h4⟩

private theorem length_encRawReduceState_le {cap maxVal m : ℕ}
    {st : List (ℕ × ℕ × ℕ) × List ℕ} (h : RawReduceBound cap maxVal m st) :
    (encPair (encList encRawNode) (encList encUnary) st).length ≤
      2 * (cap * (2 * (6 * maxVal + 3) + 1)) + 1 + m * (2 * maxVal + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hb1 : (encList encRawNode st.1).length ≤ cap * (2 * (6 * maxVal + 3) + 1) := by
    have hitem : ∀ t ∈ st.1, (encRawNode t).length ≤ 6 * maxVal + 3 := fun t ht => by
      obtain ⟨ha, hb, hc⟩ := h3 t ht
      simp only [encRawNode, length_encPair, encUnary_apply, List.length_replicate]
      omega
    exact (length_encList_le _ st.1 hitem).trans (Nat.mul_le_mul_right _ h1)
  have hb2 : (encList encUnary st.2).length ≤ m * (2 * maxVal + 1) := by
    have hitem : ∀ r ∈ st.2, (encUnary r).length ≤ maxVal := fun r hr => by
      simpa only [encUnary_apply, List.length_replicate] using h4 r hr
    have := length_encList_le _ st.2 hitem
    rw [h2] at this
    exact this
  rw [length_encPair]
  omega

private theorem le_length_encList_of_mem {α : Type} (encA : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (encA a).length ≤ (encList encA l).length := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    have hpair : encPair encA (encList encA) (hd, tl) =
        Turing.MultiTapeTM.frame (encA hd) ++ encList encA tl := rfl
    rw [encList_cons, ← hpair, length_encPair]
    dsimp only
    rcases List.mem_cons.mp ha with rfl | htl
    · omega
    · have := ih htl; omega

private theorem computableInPolyTime_rawReduceLevel :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ) × (List (ℕ × ℕ × ℕ) × List ℕ)) × ℕ =>
        rawReduceLevel p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encRawNode) (encPair (encList encRawNode) (encList encUnary)))
        encUnary)
      (encPair (encList encRawNode) (encList encUnary)) := by
  let encSt := encPair (encList encRawNode) (encList encUnary)
  let encPar := encPair encUnary (encList encRawNode)
  let encIn := encPair (encPair (encList encRawNode) encSt) encUnary
  have hpar : ComputableInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × _) × ℕ => (p.2, p.1.1))
      encIn encPar :=
    (snd _ _).prod (fst _ _).fst'
  have hlist : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ) × _) × ℕ => List.range p.1.1.length)
      encIn (encList encUnary) := by
    have hlen : ComputableInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × _) × ℕ => p.1.1.length)
        encIn encUnary := (length_list encRawNode).comp (fst _ _).fst'
    exact (ComputableInPolyTime.range).comp hlen
  have hinit : ComputableInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × _) × ℕ => p.1.2) encIn encSt :=
    (fst _ _).snd'
  have hfold : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ) × (List (ℕ × ℕ × ℕ) × List ℕ)) × ℕ =>
        (List.range p.1.1.length).foldl (rawReduceNodeStep p.2 p.1.1) p.1.2)
      encIn encSt := by
    refine (foldlWith_spec
      (step := fun (par : ℕ × List (ℕ × ℕ × ℕ)) st i => rawReduceNodeStep par.1 par.2 st i)
      hpar hlist hinit computableInPolyTime_rawReduceNodeStep
      (fun p consumed st =>
        let cap := p.1.2.1.length + consumed.length
        let maxVal := p.2 + p.1.2.1.length + p.1.1.length + (encSt p.1.2).length + 2
        RawReduceBound cap maxVal p.1.2.2.length st)
      (fun p => by
        refine ⟨by simp, rfl, fun t ht => ?_, fun r hr => ?_⟩
        · have hle := le_length_encList_of_mem encRawNode ht
          have hpair : (encList encRawNode p.1.2.1).length ≤ (encSt p.1.2).length := by
            simp only [encSt, length_encPair]; omega
          simp only [encRawNode, length_encPair, encUnary_apply, List.length_replicate] at hle hpair
          omega
        · have hle := le_length_encList_of_mem encUnary hr
          have hpair : (encList encUnary p.1.2.2).length ≤ (encSt p.1.2).length := by
            simp only [encSt, length_encPair]; omega
          simp only [encUnary_apply, List.length_replicate] at hle
          omega)
      (fun p consumed st i hi hinv => by
        have hlen : consumed.length < p.1.1.length := by
          have := hi.length_le
          simp only [List.length_append, List.length_singleton, List.length_range] at this
          omega
        have h1 := rawReduceNodeStep_bound (v := p.2)
          (cap := p.1.2.1.length + consumed.length)
          (maxVal := p.2 + p.1.2.1.length + p.1.1.length + (encSt p.1.2).length + 2)
          (m := p.1.2.2.length) (nodes := p.1.1) (st := st) (i := i)
          (by omega) (by omega) hinv
        simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using h1)
      (size := fun p =>
        let cap := p.1.2.1.length + p.1.1.length
        let maxVal := p.2 + p.1.2.1.length + p.1.1.length + (encSt p.1.2).length + 2
        2 * (cap * (2 * (6 * maxVal + 3) + 1)) + 1 + p.1.2.2.length * (2 * maxVal + 1))
      ?_
      (fun p consumed st hpref hinv => by
        have hclen : consumed.length ≤ p.1.1.length := by
          have := hpref.length_le; simpa using this
        have hmono : RawReduceBound (p.1.2.1.length + p.1.1.length)
            (p.2 + p.1.2.1.length + p.1.1.length + (encSt p.1.2).length + 2) p.1.2.2.length st :=
          ⟨by have := hinv.1; omega, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩
        exact length_encRawReduceState_le hmono)).1
    have hv : PolyBounded (fun p => (encIn p).length) (fun p => p.2) := by
      simpa only [encUnary_apply, List.length_replicate] using
        (snd (encPair (encList encRawNode) encSt) encUnary).polyBounded_length
    have hk : PolyBounded (fun p => (encIn p).length) (fun p => p.1.1.length) := by
      have := ((length_list encRawNode).comp
        (fst (encPair (encList encRawNode) encSt) encUnary).fst').polyBounded_length
      simp only [encUnary_apply, List.length_replicate, Function.comp_apply] at this
      exact this
    have hstLen : PolyBounded (fun p => (encIn p).length) (fun p => (encSt p.1.2).length) :=
      hinit.polyBounded_length
    have hs1 : PolyBounded (fun p => (encIn p).length) (fun p => p.1.2.1.length) := by
      have := ((length_list encRawNode).comp hinit.fst').polyBounded_length
      simp only [encUnary_apply, List.length_replicate, Function.comp_apply] at this
      exact this
    have hs2 : PolyBounded (fun p => (encIn p).length) (fun p => p.1.2.2.length) := by
      have := ((length_list encUnary).comp hinit.snd').polyBounded_length
      simp only [encUnary_apply, List.length_replicate, Function.comp_apply] at this
      exact this
    have hcap := hs1.add hk
    have hmax := (((hv.add hs1).add hk).add hstLen).add (.const 2)
    have hterm1 := ((PolyBounded.const 2).mul (hcap.mul
      (((PolyBounded.const 2).mul (((PolyBounded.const 6).mul hmax).add (.const 3))).add
        (.const 1)))).add (.const 1)
    exact hterm1.add (hs2.mul (((PolyBounded.const 2).mul hmax).add (.const 1)))
  have heq : (fun p : (List (ℕ × ℕ × ℕ) × (List (ℕ × ℕ × ℕ) × List ℕ)) × ℕ =>
      (List.range p.1.1.length).foldl (rawReduceNodeStep p.2 p.1.1) p.1.2) =
      (fun p => rawReduceLevel p.1.1 p.1.2 p.2) := by
    funext p
    rfl
  exact heq ▸ hfold

private theorem rawReduceLevel_bound {v cap maxVal m : ℕ} {nodes : List (ℕ × ℕ × ℕ)}
    {st : List (ℕ × ℕ × ℕ) × List ℕ}
    (hv : v ≤ maxVal) (hcap : cap + nodes.length + 2 ≤ maxVal)
    (h : RawReduceBound cap maxVal m st) :
    RawReduceBound (cap + nodes.length) maxVal m (rawReduceLevel nodes st v) := by
  rw [rawReduceLevel_eq]
  have hfold : ∀ k ≤ nodes.length,
      RawReduceBound (cap + k) maxVal m
        ((List.range k).foldl (rawReduceNodeStep v nodes) st) := by
    intro k hk
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := rawReduceNodeStep_bound (nodes := nodes) (i := k) hv (by omega) (ih (by omega))
      rwa [Nat.add_assoc] at h1
  exact hfold nodes.length le_rfl

/-- `rawReduceOBDD` is computable in polynomial time. -/
theorem computableInPolyTime_rawReduceOBDD :
    ComputableInPolyTime (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => rawReduceOBDD p.1 p.2.1 p.2.2)
      encRawOBDD (encPair (encList encRawNode) (encList encUnary)) := by
  let encSt := encPair (encList encRawNode) (encList encUnary)
  have hn : ComputableInPolyTime (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => p.1)
      encRawOBDD encUnary := fst _ _
  have hnodes : ComputableInPolyTime (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => p.2.1)
      encRawOBDD (encList encRawNode) := (snd _ _).fst'
  have houts : ComputableInPolyTime (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => p.2.2)
      encRawOBDD (encList encUnary) := (snd _ _).snd'
  have hlist : ComputableInPolyTime
      (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => (List.range p.1).reverse)
      encRawOBDD (encList encUnary) :=
    (listReverse encUnary).comp ((ComputableInPolyTime.range).comp hn)
  have hinit : ComputableInPolyTime
      (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) =>
        (([] : List (ℕ × ℕ × ℕ)), [0, 1] ++ List.replicate p.2.1.length 0))
      encRawOBDD encSt := by
    have hrep : ComputableInPolyTime
        (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => List.replicate p.2.1.length 0)
        encRawOBDD (encList encUnary) :=
      ComputableInPolyTime.replicate ((length_list encRawNode).comp hnodes) (const 0)
    exact (const []).prod (listAppend' (const [0, 1]) hrep)
  have hfold : ComputableInPolyTime
      (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) =>
        ((List.range p.1).reverse).foldl (rawReduceLevel p.2.1)
          ([], [0, 1] ++ List.replicate p.2.1.length 0))
      encRawOBDD encSt := by
    refine (foldlWith_spec hnodes hlist hinit computableInPolyTime_rawReduceLevel
      (fun p consumed st =>
        let cap := consumed.length * p.2.1.length
        let maxVal := p.1 + p.1 * p.2.1.length + 2
        RawReduceBound cap maxVal (p.2.1.length + 2) st)
      (fun p => by
        refine ⟨Nat.zero_le _, by simp, nofun, fun r hr => ?_⟩
        rcases List.mem_append.mp hr with hr | hr
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> omega
        · rw [List.mem_replicate.mp hr |>.2]; omega)
      (fun p consumed st v hv hinv => by
        have hclen : consumed.length < p.1 := by
          have := hv.length_le
          simp only [List.length_append, List.length_singleton, List.length_reverse,
            List.length_range] at this
          omega
        have hvlt : v ≤ p.1 + p.1 * p.2.1.length + 2 := by
          have hmem : v ∈ (List.range p.1).reverse := hv.subset (by simp)
          rw [List.mem_reverse, List.mem_range] at hmem
          omega
        have hcap : consumed.length * p.2.1.length + p.2.1.length + 2 ≤
            p.1 + p.1 * p.2.1.length + 2 := by
          have hmul : (consumed.length + 1) * p.2.1.length ≤ p.1 * p.2.1.length :=
            Nat.mul_le_mul_right _ (by omega)
          have : (consumed.length + 1) * p.2.1.length =
              consumed.length * p.2.1.length + p.2.1.length := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        have hstep := rawReduceLevel_bound hvlt hcap hinv
        simpa only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
          using hstep)
      (size := fun p =>
        let cap := p.1 * p.2.1.length
        let maxVal := p.1 + p.1 * p.2.1.length + 2
        2 * (cap * (2 * (6 * maxVal + 3) + 1)) + 1 + (p.2.1.length + 2) * (2 * maxVal + 1))
      ?_
      (fun p consumed st hpref hinv => by
        have hclen : consumed.length ≤ p.1 := by
          have := hpref.length_le; simpa using this
        have hcap_le : consumed.length * p.2.1.length ≤ p.1 * p.2.1.length :=
          Nat.mul_le_mul_right _ hclen
        exact length_encRawReduceState_le
          ⟨le_trans hinv.1 hcap_le, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩)).1
    have hpn : PolyBounded (fun p => (encRawOBDD p).length) (fun p => p.1) := by
      simpa only [encUnary_apply, List.length_replicate] using hn.polyBounded_length
    have hpk : PolyBounded (fun p => (encRawOBDD p).length) (fun p => p.2.1.length) := by
      have := ((length_list encRawNode).comp hnodes).polyBounded_length
      simp only [encUnary_apply, List.length_replicate, Function.comp_apply] at this
      exact this
    have hcap := hpn.mul hpk
    have hmax := (hpn.add hcap).add (.const 2)
    have hterm1 := ((PolyBounded.const 2).mul (hcap.mul
      (((PolyBounded.const 2).mul (((PolyBounded.const 6).mul hmax).add (.const 3))).add
        (.const 1)))).add (.const 1)
    exact hterm1.add ((hpk.add (.const 2)).mul (((PolyBounded.const 2).mul hmax).add (.const 1)))
  have hremap : ComputableInPolyTime
      (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) =>
        p.2.2.map fun r =>
          (((List.range p.1).reverse).foldl (rawReduceLevel p.2.1)
            ([], [0, 1] ++ List.replicate p.2.1.length 0)).2.getD r 0)
      encRawOBDD (encList encUnary) :=
    mapWith (listGetDWithInput (fst _ _) (snd _ _) 0) hfold.snd' houts
  have hres := hfold.fst'.prod hremap
  have heq : (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) =>
      ((((List.range p.1).reverse).foldl (rawReduceLevel p.2.1)
          ([], [0, 1] ++ List.replicate p.2.1.length 0)).1,
        p.2.2.map fun r =>
          (((List.range p.1).reverse).foldl (rawReduceLevel p.2.1)
            ([], [0, 1] ++ List.replicate p.2.1.length 0)).2.getD r 0)) =
      (fun p => rawReduceOBDD p.1 p.2.1 p.2.2) := by
    funext p
    rfl
  exact heq ▸ hres

/-! ### Polynomial-time symmetry DP and Theorem 3 -/

private theorem computableInPolyTime_rawAffineShift :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × Bool) ×
          (List (List (List Bool)) × List (List (Option (List Bool))))) ×
          ((ℕ × ℕ) × (ℕ × ℕ))) =>
        rawAffineShift p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2
          p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encBool) encSymState)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
      (encOption encBits) := by
  let encL := encPair (encPair (encPair encUnary encUnary) encBool) encSymState
  let encR := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  let encIn := encPair encL encR
  have hn := (fst encL encR).fst'.fst'.fst'
  have hv := (fst encL encR).fst'.fst'.snd'
  have hb := (fst encL encR).fst'.snd'
  have hbases := (fst encL encR).snd'.fst'
  have hshifts := (fst encL encR).snd'.snd'
  have ha1 := (snd encL encR).fst'.fst'
  have ha2 := (snd encL encR).fst'.snd'
  have hb1 := (snd encL encR).snd'.fst'
  have hb2 := (snd encL encR).snd'.snd'
  have hopt1 := listGetDWithInput (listGetDWithInput hshifts ha1 []) ha2 none
  have hinner1 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × Bool) × _) × ((ℕ × ℕ) × (ℕ × ℕ))) × List Bool) =>
        ((q.1.1.2.2.getD q.1.2.2.1 []).getD q.1.2.2.2 none).elim none fun s₂ =>
          (gf2AffineInter q.1.1.1.1.1 q.2 (q.1.1.2.1.getD q.1.2.1.1 []) s₂
            (q.1.1.2.1.getD q.1.2.2.1 [])).elim none fun s =>
            some (gf2SetBit q.1.1.1.1.1 s q.1.1.1.1.2 q.1.1.1.2))
      (encPair encIn encBits) (encOption encBits) := by
    let encQ := encPair encIn encBits
    have hopt2 := listGetDWithInput
      (listGetDWithInput (polyComp hshifts (fst encIn encBits) fun _ => rfl)
        (polyComp hb1 (fst encIn encBits) fun _ => rfl) [])
      (polyComp hb2 (fst encIn encBits) fun _ => rfl) none
    have hinner2 : ComputableInPolyTime
        (fun r : ((((((ℕ × ℕ) × Bool) × _) × ((ℕ × ℕ) × (ℕ × ℕ))) × List Bool) × List Bool) =>
          (gf2AffineInter r.1.1.1.1.1.1 r.1.2 (r.1.1.1.2.1.getD r.1.1.2.1.1 []) r.2
            (r.1.1.1.2.1.getD r.1.1.2.2.1 [])).elim none fun s =>
            some (gf2SetBit r.1.1.1.1.1.1 s r.1.1.1.1.1.2 r.1.1.1.1.2))
        (encPair encQ encBits) (encOption encBits) := by
      let encR' := encPair encQ encBits
      have hfstQ := fst encQ encBits
      have hfstP := polyComp (fst encIn encBits) hfstQ fun _ => rfl
      have hn' := polyComp hn hfstP fun _ => rfl
      have hv' := polyComp hv hfstP fun _ => rfl
      have hb' := polyComp hb hfstP fun _ => rfl
      have hbases' := polyComp hbases hfstP fun _ => rfl
      have ha1' := polyComp ha1 hfstP fun _ => rfl
      have hb1' := polyComp hb1 hfstP fun _ => rfl
      have hs1 := polyComp (snd encIn encBits) hfstQ fun _ => rfl
      have hs2 := snd encQ encBits
      have hba1 := listGetDWithInput hbases' ha1' []
      have hbb1 := listGetDWithInput hbases' hb1' []
      have haff := polyComp computableInPolyTime_gf2AffineInter
        ((hn'.prod (hs1.prod hba1)).prod (hs2.prod hbb1)) fun _ => rfl
      have hset : ComputableInPolyTime
          (fun t : (((((((ℕ × ℕ) × Bool) × _) × ((ℕ × ℕ) × (ℕ × ℕ))) × List Bool) ×
              List Bool) × List Bool) =>
            some (gf2SetBit t.1.1.1.1.1.1.1 t.2 t.1.1.1.1.1.1.2 t.1.1.1.1.1.2))
          (encPair encR' encBits) (encOption encBits) := by
        have hfstR := fst encR' encBits
        have hsetBit := polyComp computableInPolyTime_gf2SetBit
          (((polyComp hn' hfstR fun _ => rfl).prod (snd encR' encBits)).prod
            ((polyComp hv' hfstR fun _ => rfl).prod (polyComp hb' hfstR fun _ => rfl)))
          fun _ => rfl
        exact polyComp (optionSome encBits) hsetBit fun _ => rfl
      exact polyOptionElim haff (const none) hset fun _ => rfl
    exact polyOptionElim hopt2 (const none) hinner2 fun _ => rfl
  exact polyOptionElim hopt1 (const none) hinner1 fun _ => rfl

private theorem computableInPolyTime_rawSymmetryInit :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawSymmetryInit p.1 p.2)
      (encPair encUnary encUnary) encSymState := by
  let encIn := encPair encUnary encUnary
  have hn := fst encUnary encUnary
  have hk := snd encUnary encUnary
  have hk2 := unary_add' hk (const 2)
  have hbases := ComputableInPolyTime.replicate hk2 (polyComp bitsSingles hn fun _ => rfl)
  have hrange := polyComp ComputableInPolyTime.range hk2 fun _ => rfl
  have hrow : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        (List.range (q.1.2 + 2)).map fun r₂ =>
          if q.2 == r₂ then some (List.replicate q.1.1 false) else none)
      (encPair encIn encUnary) (encList (encOption encBits)) := by
    let encQ := encPair encIn encUnary
    have hcell : ComputableInPolyTime
        (fun t : ((ℕ × ℕ) × ℕ) × ℕ =>
          if t.1.2 == t.2 then some (List.replicate t.1.1.1 false) else none)
        (encPair encQ encUnary) (encOption encBits) := by
      have hcond := unary_beq ((fst encQ encUnary).snd') (snd encQ encUnary)
      have hsome := polyComp (optionSome encBits)
        (polyComp (bitsReplicate false) ((fst encQ encUnary).fst'.fst') fun _ => rfl)
        fun _ => rfl
      exact polyIte hcond hsome (const none) fun _ => rfl
    exact polyMapWith hcell id' (polyComp hrange (fst encIn encUnary) fun _ => rfl) fun _ => rfl
  have hshifts := polyMapWith hrow id' hrange fun _ => rfl
  have hres := hbases.prod hshifts
  have heq : (fun p : ℕ × ℕ =>
      (List.replicate (p.2 + 2) (BitString.listSingles p.1),
        (List.range (p.2 + 2)).map fun r₁ =>
          (List.range (p.2 + 2)).map fun r₂ =>
            if r₁ == r₂ then some (List.replicate p.1 false) else none)) =
      (fun p => rawSymmetryInit p.1 p.2) := by
    funext p
    rfl
  exact heq ▸ hres

private theorem computableInPolyTime_rawSymmetryStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × ℕ × ℕ)) ×
          (List (List (List Bool)) × List (List (Option (List Bool))))) × ℕ =>
        rawSymmetryStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encRawNode)) encSymState) encUnary)
      encSymState := by
  let encPar := encPair encUnary (encList encRawNode)
  let encIn := encPair (encPair encPar encSymState) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × _) × _) × ℕ => p.1.1.1) encIn encUnary :=
    (fst _ _).fst'.fst'
  have hnodes : ComputableInPolyTime (fun p : ((ℕ × _) × _) × ℕ => p.1.1.2) encIn
      (encList encRawNode) := (fst _ _).fst'.snd'
  have hst : ComputableInPolyTime (fun p : ((ℕ × _) × _) × ℕ => p.1.2) encIn encSymState :=
    (fst _ _).snd'
  have hv : ComputableInPolyTime (fun p : ((ℕ × _) × _) × ℕ => p.2) encIn encUnary := snd _ _
  have hk2 : ComputableInPolyTime (fun p : ((ℕ × _) × _) × ℕ => p.1.1.2.length + 2)
      encIn encUnary :=
    unary_add' (polyComp (length_list encRawNode) hnodes fun _ => rfl) (const 2)
  have hrange : ComputableInPolyTime (fun p : ((ℕ × _) × _) × ℕ => List.range (p.1.1.2.length + 2))
      encIn (encList encUnary) :=
    polyComp ComputableInPolyTime.range hk2 fun _ => rfl
  have hbaseCell : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ × ℕ)) ×
          (List (List (List Bool)) × List (List (Option (List Bool))))) × ℕ) × ℕ =>
        let p := q.1; let r := q.2
        if r < 2 then p.1.2.1.getD r []
        else
          let nd := p.1.1.2.getD (r - 2) (0, 0, 0)
          if nd.1 == p.2 then
            let b0 := gf2RestrictZero p.1.1.1 p.2
              (gf2InterBasis p.1.1.1 (p.1.2.1.getD nd.2.1 []) (p.1.2.1.getD nd.2.2 []))
            ((p.1.2.2.getD nd.2.1 []).getD nd.2.2 none).elim b0 fun s =>
              gf2SetBit p.1.1.1 s p.2 true :: b0
          else p.1.2.1.getD r [])
      (encPair encIn encUnary) (encList encBits) := by
    let encQ := encPair encIn encUnary
    have hp := fst encIn encUnary
    have hr := snd encIn encUnary
    have hn' := polyComp hn hp fun _ => rfl
    have hnodes' := polyComp hnodes hp fun _ => rfl
    have hst' := polyComp hst hp fun _ => rfl
    have hv' := polyComp hv hp fun _ => rfl
    have hgetR := listGetDWithInput hst'.fst' hr []
    have hnd := listGetDWithInput hnodes' (unary_sub' hr (const 2)) (0, 0, 0)
    have hbHi := listGetDWithInput hst'.fst' hnd.snd'.fst' []
    have hbLo := listGetDWithInput hst'.fst' hnd.snd'.snd' []
    have hinter := polyComp computableInPolyTime_gf2InterBasis
      (hn'.prod (hbHi.prod hbLo)) fun _ => rfl
    have hb0 := polyComp computableInPolyTime_gf2RestrictZero
      ((hn'.prod hv').prod hinter) fun _ => rfl
    have hshiftOpt := listGetDWithInput (listGetDWithInput hst'.snd' hnd.snd'.fst' [])
      hnd.snd'.snd' none
    have hsomeCons : ComputableInPolyTime
        (fun t : ((((ℕ × _) × _) × ℕ) × ℕ) × List Bool =>
          let q := t.1; let s := t.2
          let nd := q.1.1.1.2.getD (q.2 - 2) (0, 0, 0)
          gf2SetBit q.1.1.1.1 s q.1.2 true ::
            gf2RestrictZero q.1.1.1.1 q.1.2
              (gf2InterBasis q.1.1.1.1 (q.1.1.2.1.getD nd.2.1 []) (q.1.1.2.1.getD nd.2.2 [])))
        (encPair encQ encBits) (encList encBits) := by
      have hq := fst encQ encBits
      have hset := polyComp computableInPolyTime_gf2SetBit
        (((polyComp hn' hq fun _ => rfl).prod (snd encQ encBits)).prod
          ((polyComp hv' hq fun _ => rfl).prod (const true))) fun _ => rfl
      exact cons' hset (polyComp hb0 hq fun _ => rfl)
    have helim := polyOptionElim hshiftOpt hb0 hsomeCons fun _ => rfl
    have hbranch := polyIte (unary_beq hnd.fst' hv') helim hgetR fun _ => rfl
    exact polyIte (polyComp unary_lt (hr.prod (const 2)) fun _ => rfl) hgetR hbranch fun q => by
      dsimp only; simp only [decide_eq_true_eq]
  have hbases' := polyMapWith hbaseCell id' hrange fun _ => rfl
  have hshiftRow : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ × ℕ)) ×
          (List (List (List Bool)) × List (List (Option (List Bool))))) × ℕ) × ℕ =>
        let p := q.1; let r₁ := q.2
        (List.range (p.1.1.2.length + 2)).map fun r₂ =>
          if r₁ == r₂ then some (List.replicate p.1.1.1 false)
          else if r₁ < 2 || r₂ < 2 then (p.1.2.2.getD r₁ []).getD r₂ none
          else
            let nd₁ := p.1.1.2.getD (r₁ - 2) (0, 0, 0)
            let nd₂ := p.1.1.2.getD (r₂ - 2) (0, 0, 0)
            if nd₁.1 == p.2 && nd₂.1 == p.2 then
              let opt0 := rawAffineShift p.1.1.1 p.2 false p.1.2.1 p.1.2.2
                nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2
              let opt1 := rawAffineShift p.1.1.1 p.2 true p.1.2.1 p.1.2.2
                nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1
              opt0.elim opt1 some
            else (p.1.2.2.getD r₁ []).getD r₂ none)
      (encPair encIn encUnary) (encList (encOption encBits)) := by
    let encQ := encPair encIn encUnary
    have hcell : ComputableInPolyTime
        (fun t : ((((ℕ × List (ℕ × ℕ × ℕ)) ×
            (List (List (List Bool)) × List (List (Option (List Bool))))) × ℕ) × ℕ) × ℕ =>
          let p := t.1.1; let r₁ := t.1.2; let r₂ := t.2
          if r₁ == r₂ then some (List.replicate p.1.1.1 false)
          else if r₁ < 2 || r₂ < 2 then (p.1.2.2.getD r₁ []).getD r₂ none
          else
            let nd₁ := p.1.1.2.getD (r₁ - 2) (0, 0, 0)
            let nd₂ := p.1.1.2.getD (r₂ - 2) (0, 0, 0)
            if nd₁.1 == p.2 && nd₂.1 == p.2 then
              let opt0 := rawAffineShift p.1.1.1 p.2 false p.1.2.1 p.1.2.2
                nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2
              let opt1 := rawAffineShift p.1.1.1 p.2 true p.1.2.1 p.1.2.2
                nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1
              opt0.elim opt1 some
            else (p.1.2.2.getD r₁ []).getD r₂ none)
        (encPair encQ encUnary) (encOption encBits) := by
      let encT := encPair encQ encUnary
      have hq := fst encQ encUnary
      have hp := polyComp (fst encIn encUnary) hq fun _ => rfl
      have hr1 := polyComp (snd encIn encUnary) hq fun _ => rfl
      have hr2 := snd encQ encUnary
      have hn' := polyComp hn hp fun _ => rfl
      have hnodes' := polyComp hnodes hp fun _ => rfl
      have hst' := polyComp hst hp fun _ => rfl
      have hv' := polyComp hv hp fun _ => rfl
      have hsome0 := polyComp (optionSome encBits)
        (polyComp (bitsReplicate false) hn' fun _ => rfl) fun _ => rfl
      have hkeep := listGetDWithInput (listGetDWithInput hst'.snd' hr1 []) hr2 none
      have hnd1 := listGetDWithInput hnodes' (unary_sub' hr1 (const 2)) (0, 0, 0)
      have hnd2 := listGetDWithInput hnodes' (unary_sub' hr2 (const 2)) (0, 0, 0)
      have hopt0 := polyComp computableInPolyTime_rawAffineShift
        ((((hn'.prod hv').prod (const false)).prod hst').prod
          ((hnd1.snd'.fst'.prod hnd2.snd'.fst').prod (hnd1.snd'.snd'.prod hnd2.snd'.snd')))
        fun _ => rfl
      have hopt1 := polyComp computableInPolyTime_rawAffineShift
        ((((hn'.prod hv').prod (const true)).prod hst').prod
          ((hnd1.snd'.fst'.prod hnd2.snd'.snd').prod (hnd1.snd'.snd'.prod hnd2.snd'.fst')))
        fun _ => rfl
      have hcomb := polyOptionElim hopt0 hopt1
        (polyComp (optionSome encBits) (snd encT encBits) fun _ => rfl) fun _ => rfl
      have hcondVar := polyComp bool_and
        ((unary_beq hnd1.fst' hv').prod (unary_beq hnd2.fst' hv')) fun _ => rfl
      have hcondLt := polyComp bool_or
        ((polyComp unary_lt (hr1.prod (const 2)) fun _ => rfl).prod
          (polyComp unary_lt (hr2.prod (const 2)) fun _ => rfl)) fun _ => rfl
      have hinner := polyIte hcondVar hcomb hkeep fun _ => rfl
      have hmid := polyIte hcondLt hkeep hinner fun _ => rfl
      exact polyIte (unary_beq hr1 hr2) hsome0 hmid fun _ => rfl
    exact polyMapWith hcell id' (polyComp hrange (fst encIn encUnary) fun _ => rfl) fun _ => rfl
  have hshifts' := polyMapWith hshiftRow id' hrange fun _ => rfl
  have hres := hbases'.prod hshifts'
  have heq : (fun p : ((ℕ × List (ℕ × ℕ × ℕ)) ×
        (List (List (List Bool)) × List (List (Option (List Bool))))) × ℕ =>
      ((List.range (p.1.1.2.length + 2)).map fun r =>
          if r < 2 then p.1.2.1.getD r []
          else
            let nd := p.1.1.2.getD (r - 2) (0, 0, 0)
            if nd.1 == p.2 then
              let b0 := gf2RestrictZero p.1.1.1 p.2
                (gf2InterBasis p.1.1.1 (p.1.2.1.getD nd.2.1 []) (p.1.2.1.getD nd.2.2 []))
              ((p.1.2.2.getD nd.2.1 []).getD nd.2.2 none).elim b0 fun s =>
                gf2SetBit p.1.1.1 s p.2 true :: b0
            else p.1.2.1.getD r [],
        (List.range (p.1.1.2.length + 2)).map fun r₁ =>
          (List.range (p.1.1.2.length + 2)).map fun r₂ =>
            if r₁ == r₂ then some (List.replicate p.1.1.1 false)
            else if r₁ < 2 || r₂ < 2 then (p.1.2.2.getD r₁ []).getD r₂ none
            else
              let nd₁ := p.1.1.2.getD (r₁ - 2) (0, 0, 0)
              let nd₂ := p.1.1.2.getD (r₂ - 2) (0, 0, 0)
              if nd₁.1 == p.2 && nd₂.1 == p.2 then
                let opt0 := rawAffineShift p.1.1.1 p.2 false p.1.2.1 p.1.2.2
                  nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2
                let opt1 := rawAffineShift p.1.1.1 p.2 true p.1.2.1 p.1.2.2
                  nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1
                opt0.elim opt1 some
              else (p.1.2.2.getD r₁ []).getD r₂ none)) =
      (fun p => rawSymmetryStep p.1.1.1 p.1.1.2 p.1.2 p.2) := by
    funext p
    rfl
  exact heq ▸ hres

/-- Unconditional size bound invariant for `rawSymmetryDP` on arbitrary raw inputs. -/
private def RawSymBound (n k : ℕ)
    (st : List (List (List Bool)) × List (List (Option (List Bool)))) : Prop :=
  st.1.length = k + 2 ∧
  (∀ b ∈ st.1, b.length ≤ n + 1 ∧ ∀ w ∈ b, w.length = n) ∧
  st.2.length = k + 2 ∧
  (∀ row ∈ st.2, row.length = k + 2 ∧ ∀ opt ∈ row, ∀ s, opt = some s → s.length = n)

private theorem rawAffineShift_len {n v : ℕ} {b : Bool}
    {bases : List (List (List Bool))} {shifts : List (List (Option (List Bool)))}
    {a₁ a₂ b₁ b₂ : ℕ} {s : List Bool}
    (h : rawAffineShift n v b bases shifts a₁ a₂ b₁ b₂ = some s) : s.length = n := by
  rw [rawAffineShift_eq] at h
  rcases h1 : (shifts.getD a₁ []).getD a₂ none with _ | s₁
  · rw [h1] at h; simp only [Option.elim_none] at h; cases h
  · rw [h1] at h; simp only [Option.elim_some] at h
    rcases h2 : (shifts.getD b₁ []).getD b₂ none with _ | s₂
    · rw [h2] at h; simp only [Option.elim_none] at h; cases h
    · rw [h2] at h; simp only [Option.elim_some] at h
      rcases h3 : gf2AffineInter n s₁ (bases.getD a₁ []) s₂ (bases.getD b₁ []) with _ | s₀
      · rw [h3] at h; simp only [Option.elim_none] at h; cases h
      · rw [h3] at h; simp only [Option.elim_some, Option.some.injEq] at h
        rw [← h, length_gf2SetBit]

private theorem rawSymmetryInit_bound (n k : ℕ) : RawSymBound n k (rawSymmetryInit n k) := by
  refine ⟨by rw [rawSymmetryInit_fst]; simp, fun b hb => ?_,
    by rw [rawSymmetryInit_snd]; simp, fun row hrow => ?_⟩
  · rw [rawSymmetryInit_fst] at hb
    simp only [List.mem_replicate] at hb
    rw [hb.2]
    have hbas := isListBasis_listSingles n
    exact ⟨by simp [BitString.listSingles_eq_ofFn], hbas.1⟩
  · rw [rawSymmetryInit_snd] at hrow
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨r₁, _, rfl⟩ := hrow
    refine ⟨by simp, fun opt hopt s hs => ?_⟩
    simp only [List.mem_map, List.mem_range] at hopt
    obtain ⟨r₂, _, rfl⟩ := hopt
    split_ifs at hs with heq
    · simp only [Option.some.injEq] at hs; rw [← hs, List.length_replicate]

private theorem rawSymmetryStep_bound (n : ℕ) (nodes : List (ℕ × ℕ × ℕ))
    (st : List (List (List Bool)) × List (List (Option (List Bool)))) (v : ℕ)
    (h : RawSymBound n nodes.length st) :
    RawSymBound n nodes.length (rawSymmetryStep n nodes st v) := by
  obtain ⟨hl1, hb1, hl2, hb2⟩ := h
  have hgetB : ∀ r, (st.1.getD r []).length ≤ n + 1 ∧ ∀ w ∈ st.1.getD r [], w.length = n := by
    intro r
    by_cases hr : r < st.1.length
    · rw [List.getD_eq_getElem _ _ hr]; exact hb1 _ (List.getElem_mem hr)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr)]; exact ⟨Nat.zero_le _, nofun⟩
  have hgetS : ∀ r₁ r₂ s, (st.2.getD r₁ []).getD r₂ none = some s → s.length = n := by
    intro r₁ r₂ s hs
    by_cases h1 : r₁ < st.2.length
    · rw [List.getD_eq_getElem _ _ h1] at hs
      have hrow := hb2 _ (List.getElem_mem h1)
      by_cases h2 : r₂ < st.2[r₁].length
      · rw [List.getD_eq_getElem _ _ h2] at hs
        exact hrow.2 _ (List.getElem_mem h2) s hs
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h2)] at hs; cases hs
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h1)] at hs
      simp at hs
  refine ⟨by rw [rawSymmetryStep_fst]; simp, fun b hb => ?_,
      by rw [rawSymmetryStep_snd]; simp, fun row hrow => ?_⟩
  · rw [rawSymmetryStep_fst] at hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨r, _, rfl⟩ := hb
    split_ifs with hlt hvar
    · exact hgetB r
    · set b0 := gf2RestrictZero n v
        (gf2InterBasis n (st.1.getD (nodes.getD (r - 2) (0, 0, 0)).2.1 [])
          (st.1.getD (nodes.getD (r - 2) (0, 0, 0)).2.2 []))
      have hb0_bas := gf2InterBasis_isListBasis n
        (gf2InterBasis n (st.1.getD (nodes.getD (r - 2) (0, 0, 0)).2.1 [])
          (st.1.getD (nodes.getD (r - 2) (0, 0, 0)).2.2 []))
        (((List.range n).filter fun j => j != v).map (BitString.listSingle n))
      have hb0_len : b0.length ≤ n := hb0_bas.length_le
      rcases hopt : (st.2.getD (nodes.getD (r - 2) (0, 0, 0)).2.1 []).getD
          (nodes.getD (r - 2) (0, 0, 0)).2.2 none with _ | s
      · simp only [Option.elim_none]
        exact ⟨by omega, hb0_bas.1⟩
      · simp only [Option.elim_some]
        refine ⟨by simp; omega, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact length_gf2SetBit n s v true
        · exact hb0_bas.1 w hw
    · exact hgetB r
  · rw [rawSymmetryStep_snd] at hrow
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨r₁, _, rfl⟩ := hrow
    refine ⟨by simp, fun opt hopt s hs => ?_⟩
    simp only [List.mem_map, List.mem_range] at hopt
    obtain ⟨r₂, _, rfl⟩ := hopt
    split_ifs at hs with heq hlt hvar
    · simp only [Option.some.injEq] at hs; rw [← hs, List.length_replicate]
    · exact hgetS r₁ r₂ s hs
    · rcases h0 : rawAffineShift n v false st.1 st.2 _ _ _ _ with _ | s₀
      · rw [h0] at hs; exact rawAffineShift_len hs
      · rw [h0] at hs; simp only [Option.elim_some, Option.some.injEq] at hs
        rw [← hs]; exact rawAffineShift_len h0
    · exact hgetS r₁ r₂ s hs

private theorem length_encSymState_le {n k : ℕ}
    {st : List (List (List Bool)) × List (List (Option (List Bool)))}
    (h : RawSymBound n k st) :
    (encSymState st).length ≤
      2 * ((k + 2) * (2 * ((n + 1) * (2 * n + 1)) + 1)) + 1 +
        (k + 2) * (2 * ((k + 2) * (2 * (n + 1) + 1)) + 1) := by
  obtain ⟨hl1, hb1, hl2, hb2⟩ := h
  have h1 : (encList (encList encBits) st.1).length ≤
      (k + 2) * (2 * ((n + 1) * (2 * n + 1)) + 1) := by
    have hitem : ∀ b ∈ st.1, (encList encBits b).length ≤ (n + 1) * (2 * n + 1) := fun b hb => by
      obtain ⟨hbl, hbw⟩ := hb1 b hb
      have hw : ∀ w ∈ b, (encBits w).length ≤ n := fun w hw => by
        simp only [encBits_apply, hbw w hw, le_refl]
      exact (length_encList_le _ b hw).trans (Nat.mul_le_mul_right _ hbl)
    have := length_encList_le _ st.1 hitem
    rw [hl1] at this; exact this
  have h2 : (encList (encList (encOption encBits)) st.2).length ≤
      (k + 2) * (2 * ((k + 2) * (2 * (n + 1) + 1)) + 1) := by
    have hitem : ∀ row ∈ st.2,
        (encList (encOption encBits) row).length ≤ (k + 2) * (2 * (n + 1) + 1) :=
      fun row hrow => by
        obtain ⟨hrl, hro⟩ := hb2 row hrow
        have ho : ∀ opt ∈ row, (encOption encBits opt).length ≤ n + 1 := fun opt hopt => by
          cases opt with
          | none => simp [encOption_none]
          | some s =>
            simp only [encOption_some, List.length_cons, encBits_apply, hro _ hopt s rfl, le_refl]
        have := length_encList_le _ row ho
        rw [hrl] at this; exact this
    have := length_encList_le _ st.2 hitem
    rw [hl2] at this; exact this
  change (encPair (encList (encList encBits)) (encList (encList (encOption encBits))) st).length ≤ _
  rw [length_encPair]
  omega

/-- `rawSymmetryDP` is computable in polynomial time. -/
theorem computableInPolyTime_rawSymmetryDP :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ × ℕ) => rawSymmetryDP p.1 p.2)
      (encPair encUnary (encList encRawNode)) encSymState := by
  let encIn := encPair encUnary (encList encRawNode)
  have hn : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ × ℕ) => p.1) encIn encUnary := fst _ _
  have hnodes : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ × ℕ) => p.2) encIn
      (encList encRawNode) := snd _ _
  have hlist : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ × ℕ) => (List.range p.1).reverse)
      encIn (encList encUnary) :=
    (listReverse encUnary).comp (ComputableInPolyTime.range.comp hn)
  have hinit : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ × ℕ) => rawSymmetryInit p.1 p.2.length)
      encIn encSymState :=
    polyComp computableInPolyTime_rawSymmetryInit
      (hn.prod (polyComp (length_list encRawNode) hnodes fun _ => rfl)) fun _ => rfl
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ × ℕ) =>
        ((List.range p.1).reverse).foldl (rawSymmetryStep p.1 p.2) (rawSymmetryInit p.1 p.2.length))
      encIn encSymState := by
    refine (foldlWith_spec id' hlist hinit computableInPolyTime_rawSymmetryStep
      (fun p _ st => RawSymBound p.1 p.2.length st)
      (fun p => rawSymmetryInit_bound p.1 p.2.length)
      (fun p _ st v _ hinv => rawSymmetryStep_bound p.1 p.2 st v hinv)
      (size := fun p =>
        2 * ((p.2.length + 2) * (2 * ((p.1 + 1) * (2 * p.1 + 1)) + 1)) + 1 +
          (p.2.length + 2) * (2 * ((p.2.length + 2) * (2 * (p.1 + 1) + 1)) + 1))
      ?_
      (fun _ _ _ _ hinv => length_encSymState_le hinv)).1
    have hpn : PolyBounded (fun p => (encIn p).length) (fun p : ℕ × List (ℕ × ℕ × ℕ) => p.1) := by
      simpa only [encUnary_apply, List.length_replicate] using hn.polyBounded_length
    have hpk : PolyBounded (fun p => (encIn p).length)
        (fun p : ℕ × List (ℕ × ℕ × ℕ) => p.2.length) := by
      have := (polyComp (length_list encRawNode) hnodes fun _ => rfl).polyBounded_length
      simp only [encUnary_apply, List.length_replicate] at this
      exact this
    have hk2 := hpk.add (.const 2)
    have hn1 := hpn.add (.const 1)
    have h2n1 := ((PolyBounded.const 2).mul hpn).add (.const 1)
    have hA := ((PolyBounded.const 2).mul (hn1.mul h2n1)).add (.const 1)
    have hB := ((PolyBounded.const 2).mul (hk2.mul
      (((PolyBounded.const 2).mul hn1).add (.const 1)))).add (.const 1)
    exact (((PolyBounded.const 2).mul (hk2.mul hA)).add (.const 1)).add (hk2.mul hB)
  have heq : (fun p : ℕ × List (ℕ × ℕ × ℕ) =>
      ((List.range p.1).reverse).foldl (rawSymmetryStep p.1 p.2) (rawSymmetryInit p.1 p.2.length)) =
      (fun p => rawSymmetryDP p.1 p.2) := by
    funext p
    rfl
  exact heq ▸ hfold

/-- `rawSymmetryBasisReduced` is computable in polynomial time. -/
theorem computableInPolyTime_rawSymmetryBasisReduced :
    ComputableInPolyTime
      (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => rawSymmetryBasisReduced p.1 p.2.1 p.2.2)
      encRawOBDD (encList encBits) := by
  have hn : ComputableInPolyTime (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => p.1)
      encRawOBDD encUnary := fst _ _
  have hnodes : ComputableInPolyTime (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => p.2.1)
      encRawOBDD (encList encRawNode) := (snd _ _).fst'
  have houts : ComputableInPolyTime (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => p.2.2)
      encRawOBDD (encList encUnary) := (snd _ _).snd'
  have hbases : ComputableInPolyTime
      (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => (rawSymmetryDP p.1 p.2.1).1)
      encRawOBDD (encList (encList encBits)) :=
    (polyComp computableInPolyTime_rawSymmetryDP (hn.prod hnodes) fun _ => rfl).fst'
  have hinit : ComputableInPolyTime
      (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => BitString.listSingles p.1)
      encRawOBDD (encList encBits) :=
    polyComp bitsSingles hn fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (List (List Bool))) × List (List Bool)) × ℕ =>
        gf2InterBasis q.1.1.1 q.1.2 (q.1.1.2.getD q.2 []))
      (encPair (encPair (encPair encUnary (encList (encList encBits))) (encList encBits)) encUnary)
      (encList encBits) := by
    let encPar := encPair encUnary (encList (encList encBits))
    have hq := fst (encPair encPar (encList encBits)) encUnary
    have hn' := hq.fst'.fst'
    have hbas' := hq.fst'.snd'
    have hacc := hq.snd'
    have hr := snd (encPair encPar (encList encBits)) encUnary
    exact polyComp computableInPolyTime_gf2InterBasis
      (hn'.prod (hacc.prod (listGetDWithInput hbas' hr []))) fun _ => rfl
  have hfold := (foldlWith_spec
    (step := fun (par : ℕ × List (List (List Bool))) acc r =>
      gf2InterBasis par.1 acc (par.2.getD r []))
    (hn.prod hbases) houts hinit hstep
    (fun p _ acc => acc.length ≤ p.1 ∧ ∀ w ∈ acc, w.length = p.1)
    (fun p => by
      have hbas := isListBasis_listSingles p.1
      exact ⟨by simp [BitString.listSingles_eq_ofFn], hbas.1⟩)
    (fun p _ acc r _ _ => by
      have hb := gf2InterBasis_isListBasis p.1 acc ((rawSymmetryDP p.1 p.2.1).1.getD r [])
      exact ⟨hb.length_le, hb.1⟩)
    (size := fun p => p.1 * (2 * p.1 + 1))
    (by
      have hpn : PolyBounded (fun p => (encRawOBDD p).length)
          (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => p.1) := by
        simpa only [encUnary_apply, List.length_replicate] using hn.polyBounded_length
      exact hpn.mul (((PolyBounded.const 2).mul hpn).add (.const 1)))
    (fun p _ acc _ hinv => by
      have hw : ∀ w ∈ acc, (encBits w).length ≤ p.1 := fun w hw => by
        simp only [encBits_apply, hinv.2 w hw, le_refl]
      exact (length_encList_le _ acc hw).trans (Nat.mul_le_mul_right _ hinv.1))).1
  have heq : (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) =>
      p.2.2.foldl (fun acc r => gf2InterBasis p.1 acc ((rawSymmetryDP p.1 p.2.1).1.getD r []))
        (BitString.listSingles p.1)) =
      (fun p => rawSymmetryBasisReduced p.1 p.2.1 p.2.2) := by
    funext p
    rfl
  exact heq ▸ hfold

/-- `rawSymmetryBasis` is computable in polynomial time. -/
theorem computableInPolyTime_rawSymmetryBasis :
    ComputableInPolyTime
      (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => rawSymmetryBasis p.1 p.2.1 p.2.2)
      encRawOBDD (encList encBits) := by
  have hn : ComputableInPolyTime (fun p : ℕ × (List (ℕ × ℕ × ℕ) × List ℕ) => p.1)
      encRawOBDD encUnary := fst _ _
  exact polyComp computableInPolyTime_rawSymmetryBasisReduced
    (hn.prod computableInPolyTime_rawReduceOBDD) fun _ => rfl

/-- `OBDD.symmetryBasis` is computable in polynomial time with respect to `encOBDD` (Theorem 3 of
`arXiv:2211.01776`, `simonarx.tex:324-327`). -/
theorem computableInPolyTime_symmetryBasis :
    ComputableInPolyTime (fun x : Σ n m, OBDD n m => x.2.2.symmetryBasis)
      encOBDD (encList encBits) := by
  have htoRaw : ComputableInPolyTime toRawOBDD encOBDD encRawOBDD := of_eq fun _ => rfl
  exact polyComp computableInPolyTime_rawSymmetryBasis htoRaw fun _ => rfl

/-- **Decision corollary of Theorem 3 (`simonarx.tex:295-297`)**: The OBDD symmetry decision
problem `OBDD_SIM` is in `P encOBDD`. -/
theorem obdd_sim_mem_P : OBDD_SIM ∈ P encOBDD := by
  rw [mem_P]
  refine ⟨fun x => !x.2.2.symmetryBasis.isEmpty,
    bool_not.comp ((listIsEmpty' encBits).comp computableInPolyTime_symmetryBasis), fun x => ?_⟩
  simp only [OBDD_SIM, Set.mem_ofPred_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact OBDD.symmetryBasis_nonempty_iff x.2.2

end Papers.arxiv_2211_01776
