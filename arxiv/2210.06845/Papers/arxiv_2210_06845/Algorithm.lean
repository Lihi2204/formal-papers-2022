/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.DpCompiler

import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Live-Label Dynamic Programming Algorithm (`thm:algorithm-main`, `cor:algorithm-factors`)

This module completes the parameterized dynamic programming algorithm of Ganian, Hamm, Korchemna,
Okrasa, and Simonov (`arXiv:2210.06845`, Section 3 and Corollary `cor:algorithm-factors`):

* **`thm_algorithm_main`** (`\label{thm:algorithm-main}`): for every finite loopless graph $H$,
  given a clique-width expression `inp : CwInput` of width `inp.width`, $\textsc{Hom}(H)$
  (`HomGivenCw H`) is decidable on deterministic multi-tape Turing machines in time
  $\mathcal{O}^*(s(H)^{\mathrm{inp.width}})$ (`DecidableInBaseExpTime`).
* **`cor_algorithm_factors`** (`\label{cor:algorithm-factors}`): if $H$ admits a direct-product
  factorization $H \simeq \prod_{i=1}^m H_i$ (`F : SymmFactorization (ofSimpleGraph H)`), then
  $\textsc{Hom}(H)$ (`HomGivenCw H`) is decidable in time
  $\mathcal{O}^*((\max_i s(H_i))^{\mathrm{inp.width}})$.
-/

public section

open Cslib.Complexity PaperLib PaperLib.Computability PaperLib.SimpleGraph Set
open Turing.MultiTapeTM

namespace Papers.arxiv_2210_06845

/-! ### 3. Polynomial-Time Certificate for `compileGridCmds` and Runtime Iteration -/

private theorem computableInPolyTime_pass1 :
    ComputableInPolyTime
      (fun inp : CwInput ↦ inp.ops.foldl (pass1Step (inp.width, activeLabels inp)) ([], []))
      encCwInput
      (encPair (encList encBits)
        (encList (encPair (encPair encNat (encPair encNat encNat))
          (encPair encBool (encPair encBits encBits))))) := by
  open ComputableInPolyTime in
  let encOp := encPair encNat (encPair encNat encNat)
  let encLog : LogEntry ↪ List Bool :=
    encPair encOp (encPair encBool (encPair encBits encBits))
  let encPar := encPair encNat (encList encNat)
  let encP1 := encPair (encList encBits) (encList encLog)
  have hpar : ComputableInPolyTime (fun inp : CwInput ↦ (inp.width, activeLabels inp))
      encCwInput encPar :=
    (encCwInput_width_polyTime id').prod computableInPolyTime_activeLabels
  have hzipOr : ComputableInPolyTime
      (fun q : List Bool × List Bool ↦ List.zipWith (· || ·) q.1 q.2)
      (encPair encBits encBits) encBits := by
    have hl1 := ComputableInDegree.bitsToList.computableInPolyTime.comp (fst encBits encBits)
    have hl2 := ComputableInDegree.bitsToList.computableInPolyTime.comp (snd encBits encBits)
    have hz := (zip encBool encBool).comp (hl1.prod hl2)
    have hm := mapWith (bool_or.comp (snd encBool (encPair encBool encBool))) (const true) hz
    have hzw_eq : ∀ l₁ l₂ : List Bool,
        List.zipWith (· || ·) l₁ l₂ = (l₁.zip l₂).map fun a ↦ a.1 || a.2 := by
      intro l₁
      induction l₁ with
      | nil => intro _; simp
      | cons x xs ih =>
          intro l₂; cases l₂ with
          | nil => simp
          | cons y ys => simp [ih ys]
    exact (ComputableInDegree.listToBits.computableInPolyTime.comp hm).of_enc_eq fun ⟨l₁, l₂⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [hzw_eq l₁ l₂]
  have hstep1 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (List (List Bool) × List LogEntry) × (ℕ × (ℕ × ℕ)) ↦
        pass1Step q.1 q.2.1 q.2.2)
      (encPair encPar (encPair encP1 encOp)) encP1 := by
    let encIn1 := encPair encPar (encPair encP1 encOp)
    have hk : ComputableInPolyTime (fun q ↦ q.1.1) encIn1 encNat := (fst _ _).fst'
    have hact : ComputableInPolyTime (fun q ↦ q.1.2) encIn1 (encList encNat) := (fst _ _).snd'
    have hm : ComputableInPolyTime (fun q ↦ q.1.2.length) encIn1 encUnary :=
      (length_list encNat).comp hact
    have hpStk : ComputableInPolyTime (fun q ↦ q.2.1.1) encIn1 (encList encBits) :=
      ((snd _ _).fst').fst'
    have hrevLog : ComputableInPolyTime (fun q ↦ q.2.1.2) encIn1 (encList encLog) :=
      ((snd _ _).fst').snd'
    have hop : ComputableInPolyTime (fun q ↦ q.2.2) encIn1 encOp := (snd _ _).snd'
    have htag : ComputableInPolyTime (fun q ↦ q.2.2.1) encIn1 encNat := hop.fst'
    have ha : ComputableInPolyTime (fun q ↦ q.2.2.2.1) encIn1 encNat := hop.snd'.fst'
    have hb : ComputableInPolyTime (fun q ↦ q.2.2.2.2) encIn1 encNat := hop.snd'.snd'
    have hia : ComputableInPolyTime (fun q ↦ q.1.2.idxOf q.2.2.2.1) encIn1 encUnary :=
      idxOfWithInput hact ha
    have hib : ComputableInPolyTime (fun q ↦ q.1.2.idxOf q.2.2.2.2) encIn1 encUnary :=
      idxOfWithInput hact hb
    have hP2 : ComputableInPolyTime (fun q ↦ q.2.1.1.headD []) encIn1 encBits :=
      (headD (encA := encBits) ([] : List Bool)).comp hpStk
    have htail1 : ComputableInPolyTime (fun q ↦ q.2.1.1.tail) encIn1 (encList encBits) :=
      (listTail encBits).comp hpStk
    have hP1 : ComputableInPolyTime (fun q ↦ q.2.1.1.tail.headD []) encIn1 encBits :=
      (headD (encA := encBits) ([] : List Bool)).comp htail1
    have htail2 := (listTail encBits).comp htail1
    have hne1 := bool_not.comp ((listIsEmpty' encBits).comp hpStk)
    have hne2 := bool_not.comp ((listIsEmpty' encBits).comp htail1)
    have hinvLog := (cons encLog).comp ((hop.prod (const (false, ([], [])))).prod hrevLog)
    have hinvSt := hpStk.prod hinvLog
    have hzeros := ComputableInDegree.listToBits.computableInPolyTime.comp
      (replicate hm (const false))
    have hP0 : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (List (List Bool) × List LogEntry) × (ℕ × (ℕ × ℕ)) ↦
          if q.2.2.2.1 < q.1.1 then singleBitVec q.1.2.length (q.1.2.idxOf q.2.2.2.1)
          else List.replicate q.1.2.length false)
        encIn1 encBits :=
      ((nat_lt ha hk).ite' (computableInPolyTime_singleBitVec.comp (hm.prod hia)) hzeros).of_enc_eq
        fun q ↦ by
          dsimp only [Function.comp_apply]
          by_cases h : q.2.2.2.1 < q.1.1 <;> simp [h]
    have hb0 := ((cons encBits).comp (hP0.prod hpStk)).prod
      ((cons encLog).comp ((hop.prod (const (true, ([], [])))).prod hrevLog))
    have hb1 := (bool_and.comp (hne1.prod hne2)).ite'
      (((cons encBits).comp ((hzipOr.comp (hP1.prod hP2)).prod htail2)).prod
        ((cons encLog).comp ((hop.prod ((const true).prod (hP1.prod hP2))).prod hrevLog)))
      hinvSt
    have hcond23 := bool_and.comp
      ((bool_and.comp ((bool_and.comp (hne1.prod (nat_lt ha hk))).prod (nat_lt hb hk))).prod
        (bool_not.comp (ComputableInPolyTime.beq ha hb)))
    have hb2 := hcond23.ite'
      (((cons encBits).comp (hP2.prod htail1)).prod
        ((cons encLog).comp ((hop.prod ((const true).prod (hP2.prod (const [])))).prod hrevLog)))
      hinvSt
    have hPnew := (bitsGetDWithInput hP2 hia false).ite'
      (computableInPolyTime_setBitAt.comp
        ((((hm.prod hib).prod (const true)).prod
          (computableInPolyTime_setBitAt.comp
            (((hm.prod hia).prod (const false)).prod hP2)))))
      hP2
    have hb3 := hcond23.ite'
      (((cons encBits).comp (hPnew.prod htail1)).prod
        ((cons encLog).comp ((hop.prod ((const true).prod (hP2.prod (const [])))).prod hrevLog)))
      hinvSt
    exact ((ComputableInPolyTime.beq htag (const 0)).ite' hb0
      ((ComputableInPolyTime.beq htag (const 1)).ite' hb1
        ((ComputableInPolyTime.beq htag (const 2)).ite' hb2
          ((ComputableInPolyTime.beq htag (const 3)).ite' hb3 hinvSt)))).of_enc_eq fun _ ↦ rfl
  have hstep1' : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × (List (List Bool) × List LogEntry)) × (ℕ × (ℕ × ℕ)) ↦
        pass1Step q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encP1) encOp) encP1 :=
    hstep1.comp ((fst _ _).fst'.prod (((fst _ _).snd').prod (snd _ _)))
  have hbool_len : ∀ b : Bool, (encBool b).length = 1 := by rintro (_ | _) <;> rfl
  have hop_enc_le : ∀ {inp : CwInput} {op : ℕ × (ℕ × ℕ)}, op ∈ inp.ops →
      (encOp op).length ≤ (encCwInput inp).length := by
    intro inp op hop
    have hmem : ∀ l : List (ℕ × (ℕ × ℕ)), op ∈ l →
      (encOp op).length ≤ (encList encOp l).length := by
      intro l; induction l with
      | nil => intro h; cases h
      | cons x tl ih =>
          intro h
          rcases List.mem_cons.mp h with rfl | htl
          · simp only [encList_cons, List.length_append, length_frame]; omega
          · have := ih htl; simp only [encList_cons, List.length_append]; omega
    have hcw : (encList encOp inp.ops).length ≤ (encCwInput inp).length := by
      change (encList encOp inp.ops).length ≤
        (encPair encNat (encList encOp) (inp.width, inp.ops)).length
      simp only [length_encPair]; omega
    exact (hmem inp.ops hop).trans hcw
  have hp1_bound : PolyBounded (fun inp : CwInput ↦ (encCwInput inp).length)
      (fun inp : CwInput ↦
        (inp.ops.length + 1) * (8 * (encCwInput inp).length + 32 * (activeLabels inp).length + 64) +
          16) := by
    refine ⟨fun L ↦ 256 * (L + 1) ^ 2, by fun_prop, fun inp ↦ ?_⟩
    dsimp only
    have hops : inp.ops.length ≤ (encCwInput inp).length := by
      have h1 := SizedListEncoding.length_le (encA := encOp) (encL := encList encOp) inp.ops
      have h2 : (encList encOp inp.ops).length ≤
          (encPair encNat (encList encOp) (inp.width, inp.ops)).length := by
        simp only [length_encPair]; omega
      exact h1.trans h2
    have hact_le : (activeLabels inp).length ≤ 2 * (encCwInput inp).length :=
      (length_activeLabels_le_two_mul_ops inp).trans (Nat.mul_le_mul_left 2 hops)
    nlinarith
  refine foldlWith hpar (encCwInput_ops_polyTime id') (const ([],
    [])) hstep1' hp1_bound fun inp i _ ↦ ?_
  obtain ⟨hl1, hl2, hP, hent⟩ :=
    pass1Step_fold_inv inp (inp.ops.take i) fun _ h ↦ List.mem_of_mem_take h
  let st := (inp.ops.take i).foldl (pass1Step (inp.width, activeLabels inp)) ([], [])
  let m := (activeLabels inp).length
  have henc1 : ∀ s : List (List Bool), (∀ P ∈ s, P.length ≤ m) →
      (encList encBits s).length ≤ s.length * (2 * m + 4) := by
    intro s hs; induction s with
    | nil => simp
    | cons P tl ih =>
        have h1 := hs P List.mem_cons_self
        have h2 := ih fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
        simp only [encList_cons, List.length_append, length_frame, encBits_apply,
          List.length_cons]
        nlinarith
  have henc2 : ∀ s : List LogEntry,
      (∀ e ∈ s, e.1 ∈ inp.ops ∧ e.2.2.1.length ≤ m ∧ e.2.2.2.length ≤ m) →
      (encList encLog s).length ≤ s.length * (4 * (encCwInput inp).length + 16 * m + 32) := by
    intro s hs; induction s with
    | nil => simp
    | cons e tl ih =>
        obtain ⟨he_op, he1, he2⟩ := hs e List.mem_cons_self
        have hop_le := hop_enc_le he_op
        have htl := ih fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
        have hb_e : (encBool e.2.1).length = 1 := hbool_len e.2.1
        change (frame (encLog e) ++ encList encLog tl).length ≤
          (tl.length + 1) * (4 * (encCwInput inp).length + 16 * m + 32)
        simp only [List.length_append, length_frame, encLog, length_encPair, hb_e, encBits_apply]
        nlinarith
  have htake_ops : (inp.ops.take i).length ≤ inp.ops.length := by
    rw [List.length_take]; exact Nat.min_le_right i inp.ops.length
  have hb1 := (henc1 st.1 hP).trans (Nat.mul_le_mul_right _ (hl1.trans htake_ops))
  have hb2 := (henc2 st.2 hent).trans (Nat.mul_le_mul_right _ (hl2.trans_le htake_ops))
  change (encP1 st).length ≤ _
  rw [show (encP1 st).length = 2 * (encList encBits st.1).length + 1 +
    (encList encLog st.2).length from length_encPair st]
  nlinarith

private theorem computableInPolyTime_compileGridCmds (B : ℕ) :
    ComputableInPolyTime (compileGridCmds B) encCwInput (encList encNat) := by
  open ComputableInPolyTime in
  let encOp := encPair encNat (encPair encNat encNat)
  let encLog : LogEntry ↪ List Bool :=
    encPair encOp (encPair encBool (encPair encBits encBits))
  let encPar := encPair encNat (encList encNat)
  let encP1 := encPair (encList encBits) (encList encLog)
  let encElemD := encPair encBool encBits
  let encP2 := encPair (encList encElemD) (encList encNat)
  -- Helper: `pushScalarTrueCmds m` in poly-time from unary `m`
  have hPushScalar : ∀ {γ : Type} {encG : γ ↪ List Bool} {fm : γ → ℕ},
      ComputableInPolyTime fm encG encUnary →
      ComputableInPolyTime (fun x ↦ pushScalarTrueCmds (fm x)) encG (encList encNat) := by
    intro γ encG fm hfm
    exact ((listAppend encNat).comp
      ((const [0]).prod (replicate hfm (const 1)))).of_enc_eq fun _ ↦ rfl
  -- Helper: `onCoordCmds m p fnId` in poly-time from unary `m, p` and constant `fnId`
  have hOnCoord : ∀ {γ : Type} {encG : γ ↪ List Bool} {fm fp : γ → ℕ} (fnId : ℕ),
      ComputableInPolyTime fm encG encUnary →
      ComputableInPolyTime fp encG encUnary →
      ComputableInPolyTime (fun x ↦ onCoordCmds (fm x) (fp x) fnId) encG (encList encNat) := by
    intro γ encG fm fp fnId hfm hfp
    have hrem := unary_sub' (unary_sub' hfm (const 1)) hfp
    have hr1 := replicate hrem (const (encOut := encNat) 2)
    have hr2 := replicate hfp (const (encOut := encNat) 2)
    exact ((listAppend encNat).comp
      (((listAppend encNat).comp (hr1.prod (const [10 + fnId]))).prod hr2)).of_enc_eq fun _ ↦ rfl
  have hOnSecond : ∀ {γ : Type} {encG : γ ↪ List Bool} {fm fp : γ → ℕ} (fnId : ℕ),
      ComputableInPolyTime fm encG encUnary →
      ComputableInPolyTime fp encG encUnary →
      ComputableInPolyTime (fun x ↦ onSecondCoordCmds (fm x) (fp x) fnId)
        encG (encList encNat) := by
    intro γ encG fm fp fnId hfm hfp
    exact ((listAppend encNat).comp
      (((listAppend encNat).comp ((const [4]).prod (hOnCoord fnId hfm hfp))).prod
        (const [4]))).of_enc_eq fun _ ↦ rfl
  have hBinComb : ∀ {γ : Type} {encG : γ ↪ List Bool} {fm : γ → ℕ} (endOp : ℕ),
      ComputableInPolyTime fm encG encUnary →
      ComputableInPolyTime (fun x ↦ [5] ++ List.replicate (fm x) 2 ++ [endOp])
        encG (encList encNat) := by
    intro γ encG fm endOp hfm
    have hr := replicate hfm (const (encOut := encNat) 2)
    exact (listAppend encNat).comp
      (((listAppend encNat).comp ((const [5]).prod hr)).prod (const [endOp]))
  have hSumFinB : ∀ {γ : Type} {encG : γ ↪ List Bool} {fm : γ → ℕ}
      {br : Fin B → γ → List ℕ},
      ComputableInPolyTime fm encG encUnary →
      (∀ c : Fin B, ComputableInPolyTime (br c) encG (encList encNat)) →
      ComputableInPolyTime (fun x ↦ sumOverFinBCmds B (fm x) (fun c ↦ br c x))
        encG (encList encNat) := by
    intro γ encG fm br hfm hbr
    have hcs : ∀ cs : List (Fin B),
        ComputableInPolyTime (fun x ↦ sumBranchesCmds (fm x) (cs.map fun c ↦ br c x))
          encG (encList encNat) := by
      intro cs; induction cs with
      | nil => exact (const []).of_enc_eq fun _ ↦ rfl
      | cons c tl ih =>
          cases tl with
          | nil => exact (hbr c).of_enc_eq fun _ ↦ rfl
          | cons c' tl' =>
              have h1 := (listAppend encNat).comp ((const [3]).prod (hbr c))
              have h2 := (listAppend encNat).comp (h1.prod (const [4]))
              have h3 := (listAppend encNat).comp (h2.prod ih)
              exact ((listAppend encNat).comp (h3.prod (hBinComb 7 hfm))).of_enc_eq fun _ ↦ rfl
    exact (hcs (List.finRange B)).of_enc_eq fun _ ↦ rfl
  have hpar : ComputableInPolyTime (fun inp : CwInput ↦ (inp.width, activeLabels inp))
      encCwInput encPar :=
    (encCwInput_width_polyTime id').prod computableInPolyTime_activeLabels
  have hbool_len : ∀ b : Bool, (encBool b).length = 1 := by rintro (_ | _) <;> rfl
  have hP1Fold : ComputableInPolyTime
      (fun inp : CwInput ↦ inp.ops.foldl (pass1Step (inp.width, activeLabels inp)) ([], []))
      encCwInput encP1 := computableInPolyTime_pass1
  -- Pass 2 `ComputableInPolyTime`
  have hstep2 : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × (List (Bool × List Bool) × List ℕ)) × LogEntry ↦
        pass2Step B q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encP2) encLog) encP2 := by
    let encIn2 := encPair (encPair encPar encP2) encLog
    have hk : ComputableInPolyTime (fun q ↦ q.1.1.1) encIn2 encNat := ((fst _ _).fst').fst'
    have hact : ComputableInPolyTime (fun q ↦ q.1.1.2) encIn2 (encList encNat) :=
      ((fst _ _).fst').snd'
    have hm : ComputableInPolyTime (fun q ↦ q.1.1.2.length) encIn2 encUnary :=
      (length_list encNat).comp hact
    have hdStk : ComputableInPolyTime (fun q ↦ q.1.2.1) encIn2 (encList encElemD) :=
      ((fst _ _).snd').fst'
    have hcmds : ComputableInPolyTime (fun q ↦ q.1.2.2) encIn2 (encList encNat) :=
      ((fst _ _).snd').snd'
    have hent : ComputableInPolyTime (fun q ↦ q.2) encIn2 encLog := snd _ _
    have hop : ComputableInPolyTime (fun q ↦ q.2.1) encIn2 encOp := hent.fst'
    have hvalid : ComputableInPolyTime (fun q ↦ q.2.2.1) encIn2 encBool := hent.snd'.fst'
    have hP1 : ComputableInPolyTime (fun q ↦ q.2.2.2.1) encIn2 encBits := hent.snd'.snd'.fst'
    have hP2_v : ComputableInPolyTime (fun q ↦ q.2.2.2.2) encIn2 encBits := hent.snd'.snd'.snd'
    have htag : ComputableInPolyTime (fun q ↦ q.2.1.1) encIn2 encNat := hop.fst'
    have ha : ComputableInPolyTime (fun q ↦ q.2.1.2.1) encIn2 encNat := hop.snd'.fst'
    have hb : ComputableInPolyTime (fun q ↦ q.2.1.2.2) encIn2 encNat := hop.snd'.snd'
    have hia : ComputableInPolyTime (fun q ↦ q.1.1.2.idxOf q.2.1.2.1) encIn2 encUnary :=
      idxOfWithInput hact ha
    have hib : ComputableInPolyTime (fun q ↦ q.1.1.2.idxOf q.2.1.2.2) encIn2 encUnary :=
      idxOfWithInput hact hb
    have hdTop : ComputableInPolyTime (fun q ↦ q.1.2.1.headD (false, [])) encIn2 encElemD :=
      (headD (encA := encElemD) (false, ([] : List Bool))).comp hdStk
    have hdRest : ComputableInPolyTime (fun q ↦ q.1.2.1.tail) encIn2 (encList encElemD) :=
      (listTail encElemD).comp hdStk
    have hdFlag := hdTop.fst'
    have hN := hdTop.snd'
    -- `unionLiftCmds`
    have hUnionCmd : ComputableInPolyTime
        (fun q ↦ unionLiftCmds q.1.1.2.length q.2.2.2.1 q.2.2.2.2 (q.1.2.1.headD (false, [])).2)
        encIn2 (encList encNat) := by
      have hrng := range.comp hm
      let uBody : (((ℕ × List ℕ) × (List (Bool × List Bool) × List ℕ)) × LogEntry) → ℕ →
          List ℕ := fun q j ↦
        if (q.1.2.1.headD (false, [])).2.getD j false &&
            !q.2.2.2.1.getD j false && q.2.2.2.2.getD j false then
          onSecondCoordCmds q.1.1.2.length j 1
        else if (q.1.2.1.headD (false, [])).2.getD j false &&
            q.2.2.2.1.getD j false && !q.2.2.2.2.getD j false then
          onCoordCmds q.1.1.2.length j 1
        else []
      have hfl := flatMapWithInput (f := uBody) hrng (by
        have hq := fst encIn2 encUnary
        have hj := snd encIn2 encUnary
        have hm' := hm.comp hq
        have hN_j := bitsGetDWithInput (hN.comp hq) hj false
        have hP1_j := bitsGetDWithInput (hP1.comp hq) hj false
        have hP2_j := bitsGetDWithInput (hP2_v.comp hq) hj false
        have hc1 := bool_and.comp ((bool_and.comp (hN_j.prod (bool_not.comp hP1_j))).prod hP2_j)
        have hc2 := bool_and.comp ((bool_and.comp (hN_j.prod hP1_j)).prod (bool_not.comp hP2_j))
        exact (hc1.ite' (hOnSecond 1 hm' hj)
          (hc2.ite' (hOnCoord 1 hm' hj) (const []))).of_enc_eq fun _ ↦ rfl)
      exact ((listAppend encNat).comp (hfl.prod (hBinComb 6 hm))).of_enc_eq fun _ ↦ rfl
    -- `joinStepCmds`
    have hJoinCmd : ComputableInPolyTime
        (fun q ↦ joinStepCmds B q.1.1.2.length (q.1.1.2.idxOf q.2.1.2.1) (q.1.1.2.idxOf q.2.1.2.2)
          ((q.1.2.1.headD (false, [])).2.getD (q.1.1.2.idxOf q.2.1.2.1) false)
          ((q.1.2.1.headD (false, [])).2.getD (q.1.1.2.idxOf q.2.1.2.2) false))
        encIn2 (encList encNat) := by
      have hsum := hSumFinB hm fun c ↦
        (listAppend encNat).comp
          ((hOnCoord (4 + B + c.1) hm hib).prod (hOnCoord (4 + 2 * B + c.1) hm hia))
      have hcloseA := (bitsGetDWithInput hN hia false).ite' (hOnCoord 2 hm hia) (hOnCoord 3 hm hia)
      have hcloseB := (bitsGetDWithInput hN hib false).ite' (hOnCoord 2 hm hib) (hOnCoord 3 hm hib)
      exact ((listAppend encNat).comp
        (((listAppend encNat).comp (hsum.prod hcloseA)).prod hcloseB)).of_enc_eq fun q ↦ by
          dsimp only [Function.comp_apply]
          cases (q.1.2.1.headD (false, [])).2.getD (q.1.1.2.idxOf q.2.1.2.1) false <;>
            cases (q.1.2.1.headD (false, [])).2.getD (q.1.1.2.idxOf q.2.1.2.2) false <;> rfl
    -- `relabelStepCmds`
    have hRelCmd : ComputableInPolyTime
        (fun q ↦ relabelStepCmds B q.1.1.2.length (q.1.1.2.idxOf q.2.1.2.1)
          (q.1.1.2.idxOf q.2.1.2.2)
          (q.2.2.2.1.getD (q.1.1.2.idxOf q.2.1.2.1) false)
          (q.2.2.2.1.getD (q.1.1.2.idxOf q.2.1.2.2) false)
          ((q.1.2.1.headD (false, [])).2.getD (q.1.1.2.idxOf q.2.1.2.2) false))
        encIn2 (encList encNat) := by
      have hpa := bitsGetDWithInput hP1 hia false
      have hpb := bitsGetDWithInput hP1 hib false
      have hnb := bitsGetDWithInput hN hib false
      have hsum1 := hSumFinB hm fun c ↦
        (listAppend encNat).comp
          ((hOnCoord (4 + c.1) hm hia).prod (hOnCoord (4 + 3 * B + c.1) hm hib))
      have hsum2 := hSumFinB hm fun c ↦
        (listAppend encNat).comp
          ((hOnCoord (4 + B + c.1) hm hib).prod (hOnCoord (4 + c.1) hm hia))
      exact ((bool_or.comp ((bool_not.comp hpa).prod (bool_not.comp hnb))).ite' (const [])
        ((bool_not.comp hpb).ite' hsum1 hsum2)).of_enc_eq fun _ ↦ rfl
    -- Assemble branches of `pass2Step`
    have hLeafC := (bool_and.comp ((nat_lt ha hk).prod (bitsGetDWithInput hN hia false))).ite'
      ((listAppend encNat).comp ((hPushScalar hm).prod (hOnCoord 0 hm hia)))
      (hPushScalar hm)
    have hb0 := (bool_not.comp hdFlag).ite' (hdRest.prod hcmds)
      (hdRest.prod ((listAppend encNat).comp (hLeafC.prod hcmds)))
    have hdFalse1 := (cons encElemD).comp ((const (false, ([] : List Bool))).prod hdRest)
    have hdFalse2 := (cons encElemD).comp ((const (false, ([] : List Bool))).prod hdFalse1)
    have hdTrueN := (cons encElemD).comp (((const true).prod hN).prod hdRest)
    have hdTrueN2 := (cons encElemD).comp (((const true).prod hN).prod hdTrueN)
    have hb1 := (bool_not.comp hdFlag).ite' (hdFalse2.prod hcmds)
      (hdTrueN2.prod ((listAppend encNat).comp (hUnionCmd.prod hcmds)))
    have hNJ := computableInPolyTime_setBitAt.comp
      ((((hm.prod hib).prod (const true)).prod
        (computableInPolyTime_setBitAt.comp (((hm.prod hia).prod (const true)).prod hN))))
    have hb2_act := (bool_and.comp
      ((bitsGetDWithInput hP1 hia false).prod (bitsGetDWithInput hP1 hib false))).ite'
      (((cons encElemD).comp (((const true).prod hNJ).prod hdRest)).prod
        ((listAppend encNat).comp (hJoinCmd.prod hcmds)))
      (hdTrueN.prod hcmds)
    have hb2 := (bool_not.comp hdFlag).ite' (hdFalse1.prod hcmds) hb2_act
    have hNR := computableInPolyTime_setBitAt.comp
      ((((hm.prod hia).prod (bitsGetDWithInput hN hib false)).prod hN))
    have hb3 := (bool_not.comp hdFlag).ite' (hdFalse1.prod hcmds)
      (((cons encElemD).comp (((const true).prod hNR).prod hdRest)).prod
        ((listAppend encNat).comp (hRelCmd.prod hcmds)))
    exact ((bool_not.comp hvalid).ite' (hdStk.prod hcmds)
      ((ComputableInPolyTime.beq htag (const 0)).ite' hb0
        ((ComputableInPolyTime.beq htag (const 1)).ite' hb1
          ((ComputableInPolyTime.beq htag (const 2)).ite' hb2 hb3)))).of_enc_eq fun _ ↦ rfl
  -- Bound encoded size of `pass2Step` accumulator across `p1.2.take i`
  let maxOpVal := 14 + 4 * B
  let codeW := 2 * (encNat maxOpVal).length + 4
  have hcode_le : ∀ c ≤ maxOpVal, (encFramed encNat c).length ≤ codeW := fun c hc ↦ by
    have := length_encNat_mono hc
    change (frame (encNat c)).length ≤ codeW
    rw [length_frame]
    dsimp only [codeW]; omega
  -- Initial demand stack `dInit`
  have hm_inp : ComputableInPolyTime (fun inp : CwInput ↦ (activeLabels inp).length)
      encCwInput encUnary :=
    (length_list encNat).comp computableInPolyTime_activeLabels
  have hp1_len : ComputableInPolyTime
      (fun inp : CwInput ↦
        (inp.ops.foldl (pass1Step (inp.width, activeLabels inp)) ([], [])).1.length)
      encCwInput encUnary :=
    (length_list encBits).comp hP1Fold.fst'
  have hdInit : ComputableInPolyTime
      (fun inp : CwInput ↦
        ((true, List.replicate (activeLabels inp).length false) ::
          List.replicate
            ((inp.ops.foldl (pass1Step (inp.width, activeLabels inp)) ([], [])).1.length - 1)
            (false, ([] : List Bool)),
          ([] : List ℕ)))
      encCwInput encP2 := by
    have hrep0 := ComputableInDegree.listToBits.computableInPolyTime.comp
      (replicate hm_inp (const false))
    have htailD : ComputableInPolyTime
        (fun inp : CwInput ↦
          List.replicate
            ((inp.ops.foldl (pass1Step (inp.width, activeLabels inp)) ([], [])).1.length - 1)
            (false, ([] : List Bool)))
        encCwInput (encList encElemD) :=
      replicate (unary_sub' hp1_len (const 1)) (const (false, ([] : List Bool)))
    exact ((cons encElemD).comp (((const true).prod hrep0).prod htailD)).prod (const [])
  have hp2_bound : PolyBounded (fun inp : CwInput ↦ (encCwInput inp).length)
      (fun inp : CwInput ↦
        (6 * inp.ops.length + 2) * (4 * (activeLabels inp).length + 16) +
        inp.ops.length * ((3 * B + (activeLabels inp).length + 8) *
          ((activeLabels inp).length + 8)) * codeW + 16) := by
    refine ⟨fun L ↦ (64 * B + 288) * (codeW + 1) * (L + 1) ^ 3, by fun_prop, fun inp ↦ ?_⟩
    dsimp only
    have hops : inp.ops.length ≤ (encCwInput inp).length := by
      have h1 := SizedListEncoding.length_le (encA := encOp) (encL := encList encOp) inp.ops
      have h2 : (encList encOp inp.ops).length ≤
          (encPair encNat (encList encOp) (inp.width, inp.ops)).length := by
        simp only [length_encPair]; omega
      exact h1.trans h2
    have hact_le : (activeLabels inp).length ≤ 2 * (encCwInput inp).length :=
      (length_activeLabels_le_two_mul_ops inp).trans (Nat.mul_le_mul_left 2 hops)
    set L := (encCwInput inp).length
    have hcube : (L + 1) ^ 3 = L ^ 3 + 3 * L ^ 2 + 3 * L + 1 := by ring
    have h1 : (6 * inp.ops.length + 2) * (4 * (activeLabels inp).length + 16) ≤
        64 * (L + 1) ^ 3 := by
      rw [hcube]
      nlinarith
    have h2 : inp.ops.length * ((3 * B + (activeLabels inp).length + 8) *
        ((activeLabels inp).length + 8)) ≤ (64 * B + 192) * (L + 1) ^ 3 := by
      have hm1 : 3 * B + (activeLabels inp).length + 8 ≤ (3 * B + 8) * (L + 1) := by nlinarith
      have hm2 : (activeLabels inp).length + 8 ≤ 8 * (L + 1) := by omega
      have hprod12 : (3 * B + (activeLabels inp).length + 8) * ((activeLabels inp).length + 8) ≤
          ((3 * B + 8) * (L + 1)) * (8 * (L + 1)) := Nat.mul_le_mul hm1 hm2
      have hprod3 : inp.ops.length *
          ((3 * B + (activeLabels inp).length + 8) * ((activeLabels inp).length + 8)) ≤
          (L + 1) * (((3 * B + 8) * (L + 1)) * (8 * (L + 1))) :=
        Nat.mul_le_mul (by omega) hprod12
      exact hprod3.trans (by ring_nf; nlinarith)
    have h2w : inp.ops.length * ((3 * B + (activeLabels inp).length + 8) *
        ((activeLabels inp).length + 8)) * codeW ≤
        (64 * B + 192) * codeW * (L + 1) ^ 3 := by
      have hm := Nat.mul_le_mul_right codeW h2
      linarith [show (64 * B + 192) * (L + 1) ^ 3 * codeW =
        (64 * B + 192) * codeW * (L + 1) ^ 3 by ring]
    have hpos3 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (Nat.succ_pos L)
    have hcoef : 64 + (64 * B + 192) * codeW + 16 ≤ (64 * B + 288) * (codeW + 1) := by nlinarith
    have hmul_c := Nat.mul_le_mul_right ((L + 1) ^ 3) hcoef
    nlinarith
  have hP2Fold : ComputableInPolyTime
      (fun inp : CwInput ↦
        let act := activeLabels inp
        let m := act.length
        let p1 := inp.ops.foldl (pass1Step (inp.width, act)) ([], [])
        let dInit := (true, List.replicate m false) ::
          List.replicate (p1.1.length - 1) (false, ([] : List Bool))
        p1.2.foldl (pass2Step B (inp.width, act)) (dInit, []))
      encCwInput encP2 := by
    refine foldlWith hpar hP1Fold.snd' hdInit hstep2 hp2_bound fun inp i _ ↦ ?_
    let act := activeLabels inp
    let m := act.length
    let p1 := inp.ops.foldl (pass1Step (inp.width, act)) ([], [])
    obtain ⟨hp1_l1, hp1_l2, _, _⟩ := pass1Step_fold_inv inp inp.ops fun _ h ↦ h
    change p1.1.length ≤ inp.ops.length at hp1_l1
    change p1.2.length = inp.ops.length at hp1_l2
    let dInit : List (Bool × List Bool) :=
      (true, List.replicate m false) :: List.replicate (p1.1.length - 1) (false, [])
    have hiter : ∀ l : List LogEntry,
        let st := l.foldl (pass2Step B (inp.width, act)) (dInit, [])
        st.1.length ≤ dInit.length + 2 * l.length ∧
        st.2.length ≤ l.length * ((3 * B + m + 8) * (m + 8)) ∧
        (∀ d ∈ st.1, d.2.length ≤ m) ∧
        (∀ c ∈ st.2, c ≤ maxOpVal) := by
      intro l; induction l using List.reverseRecOn with
      | nil =>
          refine ⟨by simp, by simp, fun d hd ↦ ?_, fun _ h ↦ (List.not_mem_nil h).elim⟩
          rcases List.mem_cons.mp hd with rfl | hrep
          · simp
          · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrep; simp
      | append_singleton l ent ih =>
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
            List.length_singleton]
          obtain ⟨g1, g2, g3, g4⟩ :=
            pass2Step_growth B inp.width act (l.foldl (pass2Step B (inp.width, act)) (dInit, []))
              ent ih.2.2.1 ih.2.2.2
          have h1' := ih.1
          have h2' := ih.2.1
          refine ⟨by omega, ?_, g3, g4⟩
          have hmul1 : (l.length + 1) * ((3 * B + m + 8) * (m + 8)) =
              l.length * ((3 * B + m + 8) * (m + 8)) + (3 * B + m + 8) * (m + 8) := by
            ring
          change _ ≤ (l.length + 1) * ((3 * B + m + 8) * (m + 8))
          rw [hmul1]
          exact g2.trans (Nat.add_le_add_right h2' _)
    obtain ⟨hs1, hs2, hd_m, hc_m⟩ := hiter (p1.2.take i)
    let st := (p1.2.take i).foldl (pass2Step B (inp.width, act)) (dInit, [])
    change st.1.length ≤ dInit.length + 2 * (p1.2.take i).length at hs1
    have htake_le : (p1.2.take i).length ≤ inp.ops.length := by
      rw [List.length_take, hp1_l2]
      exact Nat.min_le_right i inp.ops.length
    have hdinit_le : dInit.length ≤ inp.ops.length + 1 := by simp [dInit]; omega
    have hencD : ∀ s : List (Bool × List Bool), (∀ d ∈ s, d.2.length ≤ m) →
        (encList encElemD s).length ≤ s.length * (4 * m + 16) := by
      intro s hs; induction s with
      | nil => simp
      | cons d tl ih =>
          have h1 := hs d List.mem_cons_self
          have h2 := ih fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
          have hb_d : (encBool d.1).length = 1 := hbool_len d.1
          change (frame (encElemD d) ++ encList encElemD tl).length ≤ (tl.length + 1) * (4 * m + 16)
          simp only [List.length_append, length_frame, encElemD, length_encPair, hb_d,
            encBits_apply]
          nlinarith
    have hencC : ∀ s : List ℕ, (∀ c ∈ s, c ≤ maxOpVal) →
        (encList encNat s).length ≤ s.length * codeW := by
      intro s hs; induction s with
      | nil => simp
      | cons c tl ih =>
          have h1 := hcode_le c (hs c List.mem_cons_self)
          have h2 := ih fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
          change (encFramed encNat c ++ encList encNat tl).length ≤ (tl.length + 1) * codeW
          rw [List.length_append, Nat.add_one_mul]
          omega
    have hst1_le : st.1.length ≤ 3 * inp.ops.length + 1 := by omega
    have hbD := (hencD st.1 hd_m).trans (Nat.mul_le_mul_right _ hst1_le)
    have hbC := (hencC st.2 hc_m).trans (Nat.mul_le_mul_right _
      (hs2.trans (Nat.mul_le_mul_right _ htake_le)))
    change (encP2 st).length ≤ _
    rw [show (encP2 st).length = 2 * (encList encElemD st.1).length + 1 +
      (encList encNat st.2).length from length_encPair st]
    dsimp only [m, act] at hbD hbC
    have h2_mul : 2 * ((3 * inp.ops.length + 1) * (4 * (activeLabels inp).length + 16)) =
        (6 * inp.ops.length + 2) * (4 * (activeLabels inp).length + 16) := by ring
    linarith
  exact (((listIsEmpty' encBits).comp hP1Fold.fst').ite' (hPushScalar hm_inp)
    hP2Fold.snd').of_enc_eq fun _ ↦ rfl

/-! ### 4. Headline Theorem `thm_algorithm_main` and Corollary `cor_algorithm_factors` -/

/-- **Theorem (`thm:algorithm-main`, `main-homocliquewidth.tex:305-350`)**: for every finite
loopless graph $H$, given an input clique-width expression `inp : CwInput` of width `inp.width`,
$\textsc{Hom}(H)$ (`HomGivenCw H`) is decidable on deterministic multi-tape Turing machines in time
$\mathcal{O}^*(s(H)^{\mathrm{inp.width}})$. -/
theorem thm_algorithm_main {W : Type} [Finite W] (H : _root_.SimpleGraph W) :
    DecidableInBaseExpTime (HomGivenCw H) encCwInput CwInput.width (signatureNumber H) := by
  classical
  cases nonempty_fintype W
  rcases signatureNumber_eq_zero_or_two_le H with h0 | hB
  · exact decidableInBaseExpTime_of_signatureNumber_eq_zero h0
  · set B := signatureNumber H
    have hBpos : 0 < B := by omega
    have hneW : Nonempty W := nonempty_of_two_le_signatureNumber hB
    let sigEquiv : Fin B ≃ SignatureSets H :=
      (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
    let init : CwInput → List ℕ × List (List Bool) := fun inp ↦ (compileGridCmds B inp, [])
    let cnt : CwInput → ℕ := fun inp ↦ (compileGridCmds B inp).length
    have hCompPoly := computableInPolyTime_compileGridCmds B
    have hInitPoly : ComputableInPolyTime init encCwInput encGridState :=
      hCompPoly.prod (ComputableInPolyTime.const [])
    have hCntPoly : ComputableInPolyTime cnt encCwInput encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hCompPoly)
    obtain ⟨dI, eI, hInitDeg⟩ := hInitPoly.exists_degree
    obtain ⟨dN, eN, hCntDeg⟩ := hCntPoly.exists_degree
    obtain ⟨cCmd, hCmdLen⟩ := hInitDeg.2
    have hCntLe : ∀ inp : CwInput, cnt inp ≤ cCmd * ((encCwInput inp).length + 1) ^ eI := by
      intro inp
      have h1 : cnt inp ≤ (encList encNat (compileGridCmds B inp)).length :=
        SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
          (compileGridCmds B inp)
      have h2 : (encList encNat (compileGridCmds B inp)).length ≤
        (encGridState (init inp)).length := by
        simp [init]; omega
      exact (h1.trans h2).trans (hCmdLen inp)
    -- State bound across all iterates `k ≤ cnt inp`
    let stateBound (inp : CwInput) : ℕ :=
      2 * (cCmd * ((encCwInput inp).length + 1) ^ eI) +
        (cCmd * ((encCwInput inp).length + 1) ^ eI) * (2 * B * B ^ inp.width + 4) + 8
    have hStateLe : ∀ (inp : CwInput) (k : ℕ), k ≤ cnt inp →
        (encGridState ((gridMachineStep hB sigEquiv)^[k] (init inp))).length ≤ stateBound inp := by
      intro inp k hk
      obtain ⟨hsafe, _⟩ := compileGridCmds_correct_and_safe hB sigEquiv hneW inp
      have h1 := encGridState_iterate_le hB sigEquiv hsafe hk
      have hpow : B ^ ((activeLabels inp).length + 1) ≤ B * B ^ inp.width := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left B
          (Nat.pow_le_pow_right hBpos (length_activeLabels_le_width inp))
      have hcmd_enc : (encList encNat (compileGridCmds B inp)).length ≤
          cCmd * ((encCwInput inp).length + 1) ^ eI :=
        (by simp [init]; omega :
          (encList encNat (compileGridCmds B inp)).length ≤ (encGridState (init inp)).length).trans
          (hCmdLen inp)
      have hcnt_le := hCntLe inp
      have hmul : cnt inp * (2 * B ^ ((activeLabels inp).length + 1) + 4) ≤
          (cCmd * ((encCwInput inp).length + 1) ^ eI) * (2 * B * B ^ inp.width + 4) :=
        Nat.mul_le_mul hcnt_le (by linarith)
      dsimp only [stateBound]
      dsimp only [cnt, init] at h1 hmul
      linarith
    have hIterO := Turing.MultiTapeTM.ComputableInO.iterate
      hCntDeg.inO hInitDeg.inO (computableInO_gridMachineStep hB sigEquiv)
      hStateLe hStateLe hStateLe
    -- Extract final boolean `((st.2.headD []).headD false)` in linear time
    have hExtractDeg : ComputableInDegree
        (fun st : List ℕ × List (List Bool) ↦ (st.2.headD []).headD false)
        encGridState encBool 1 1 :=
      (ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).comp
        ((ComputableInDegree.listHeadD encBits []).comp
          (ComputableInDegree.snd (encList encNat) (encList encBits)))
    have hFullO := hExtractDeg.inO_one.comp_linear hIterO
    -- Dominate runtime and space by `B ^ inp.width * (|inp| + 1) ^ E`
    let E := dN + dI + 3 * eI + 4
    let C := (cCmd + 8) ^ 3 * (4 * B + 16)
    have hDomTime : ∀ inp : CwInput,
        ((encCwInput inp).length + 1) ^ dN + ((encCwInput inp).length + 1) ^ dI +
          (cnt inp + 1) * (stateBound inp + stateBound inp + ((encNat (cnt inp)).length + 1) ^ 2) ≤
        C * (B ^ inp.width * ((encCwInput inp).length + 1) ^ E + 1) := by
      intro inp
      set L := (encCwInput inp).length + 1
      have hLpos : 1 ≤ L := Nat.le_add_left 1 _
      have hPowPos : 1 ≤ B ^ inp.width := Nat.one_le_pow inp.width B hBpos
      have hdN_le : L ^ dN ≤ B ^ inp.width * L ^ E :=
        (Nat.pow_le_pow_right hLpos (by dsimp [E]; omega)).trans
          (Nat.le_mul_of_pos_left _ hPowPos)
      have hdI_le : L ^ dI ≤ B ^ inp.width * L ^ E :=
        (Nat.pow_le_pow_right hLpos (by dsimp [E]; omega)).trans
          (Nat.le_mul_of_pos_left _ hPowPos)
      have hcnt_L : cnt inp ≤ cCmd * L ^ eI := hCntLe inp
      have h1L : 1 ≤ L ^ eI := Nat.one_le_pow eI L hLpos
      have hcnt1 : cnt inp + 1 ≤ (cCmd + 1) * L ^ eI := by nlinarith
      have hsb_le : stateBound inp ≤ (cCmd + 8) * (2 * B + 8) * B ^ inp.width * L ^ eI := by
        have hsb_eq : stateBound inp =
            2 * (cCmd * L ^ eI) + 2 * cCmd * B * (B ^ inp.width * L ^ eI) +
              4 * (cCmd * L ^ eI) + 8 := by
          dsimp only [stateBound, L]; ring
        rw [hsb_eq]
        set X := B ^ inp.width * L ^ eI
        have hX : L ^ eI ≤ X := Nat.le_mul_of_pos_left _ hPowPos
        have hX1 : 1 ≤ X := Nat.mul_pos hPowPos h1L
        have hmul1 : cCmd * L ^ eI ≤ cCmd * X := Nat.mul_le_mul_left cCmd hX
        have hcoef : 2 * cCmd + 2 * cCmd * B + 4 * cCmd + 8 ≤
            (cCmd + 8) * (2 * B + 8) := by nlinarith
        have hmulX := Nat.mul_le_mul_right X hcoef
        have hlin_sum : 2 * (cCmd * X) + 2 * cCmd * B * X + 4 * (cCmd * X) + 8 * X =
            (2 * cCmd + 2 * cCmd * B + 4 * cCmd + 8) * X := by ring
        have hre : (cCmd + 8) * (2 * B + 8) * B ^ inp.width * L ^ eI =
            (cCmd + 8) * (2 * B + 8) * X := by dsimp only [X]; ring
        rw [hre]
        linarith
      have hnat_len : (encNat (cnt inp)).length + 1 ≤ (cCmd + 2) * L ^ eI := by
        have hlen_le : (encNat (cnt inp)).length ≤ cnt inp :=
          length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self
        nlinarith
      have hsq : ((encNat (cnt inp)).length + 1) ^ 2 ≤
          (cCmd + 2) ^ 2 * B ^ inp.width * L ^ (2 * eI) := by
        have h1 := Nat.pow_le_pow_left hnat_len 2
        rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm eI 2] at h1
        exact h1.trans (by
          have := Nat.mul_le_mul_right (L ^ (2 * eI))
            (Nat.le_mul_of_pos_right ((cCmd + 2) ^ 2) hPowPos)
          linarith)
      have hsum_in : stateBound inp + stateBound inp + ((encNat (cnt inp)).length + 1) ^ 2 ≤
          (cCmd + 8) ^ 2 * (4 * B + 16) * B ^ inp.width * L ^ (2 * eI) := by
        have hle_e : L ^ eI ≤ L ^ (2 * eI) := Nat.pow_le_pow_right hLpos (by omega)
        have hsb2 : stateBound inp ≤ (cCmd + 8) * (2 * B + 8) * B ^ inp.width * L ^ (2 * eI) :=
          hsb_le.trans (Nat.mul_le_mul_left _ hle_e)
        have hcoef_sq : 2 * ((cCmd + 8) * (2 * B + 8)) + (cCmd + 2) ^ 2 ≤
            (cCmd + 8) ^ 2 * (4 * B + 16) := by nlinarith
        have hmul_sq := Nat.mul_le_mul_right (B ^ inp.width * L ^ (2 * eI)) hcoef_sq
        nlinarith
      have hprod_main : (cnt inp + 1) *
          (stateBound inp + stateBound inp + ((encNat (cnt inp)).length + 1) ^ 2) ≤
          ((cCmd + 1) * L ^ eI) *
            ((cCmd + 8) ^ 2 * (4 * B + 16) * B ^ inp.width * L ^ (2 * eI)) :=
        Nat.mul_le_mul hcnt1 hsum_in
      have hexp_3e : L ^ eI * L ^ (2 * eI) ≤ L ^ E := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right hLpos (by dsimp [E]; omega)
      have hprod_simp : ((cCmd + 1) * L ^ eI) *
          ((cCmd + 8) ^ 2 * (4 * B + 16) * B ^ inp.width * L ^ (2 * eI)) ≤
          (cCmd + 1) * (cCmd + 8) ^ 2 * (4 * B + 16) * (B ^ inp.width * L ^ E) := by
        have hrearr : ((cCmd + 1) * L ^ eI) *
            ((cCmd + 8) ^ 2 * (4 * B + 16) * B ^ inp.width * L ^ (2 * eI)) =
            (cCmd + 1) * (cCmd + 8) ^ 2 * (4 * B + 16) * B ^ inp.width *
              (L ^ eI * L ^ (2 * eI)) := by ring
        rw [hrearr]
        have := Nat.mul_le_mul_left
          ((cCmd + 1) * (cCmd + 8) ^ 2 * (4 * B + 16) * B ^ inp.width) hexp_3e
        linarith
      have htot := hprod_main.trans hprod_simp
      have hC_ge : (cCmd + 1) * (cCmd + 8) ^ 2 * (4 * B + 16) + 2 ≤ C := by
        dsimp only [C]; nlinarith
      have hmul_C := Nat.mul_le_mul_right (B ^ inp.width * L ^ E) hC_ge
      linarith
    refine DecidableInBaseExpTime.of_computableInO hFullO ?_ (2 * C + 1) E fun inp ↦ ?_
    · intro inp
      rw [mem_homGivenCw_iff]
      dsimp only [Function.comp_apply, init, cnt]
      rw [gridMachineStep_iterate hB sigEquiv (compileGridCmds B inp) [] _ le_rfl,
        List.take_length, (compileGridCmds_correct_and_safe hB sigEquiv hneW inp).2]
      exact iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _)).symm
    · have hdom := hDomTime inp
      have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
      rw [baseExpFactor_eq_pow_of_one_le hB1 inp.width]
      have hge1 : 1 ≤ B ^ inp.width * ((encCwInput inp).length + 1) ^ E :=
        Nat.mul_pos (Nat.pow_pos hBpos) (Nat.pow_pos (Nat.succ_pos _))
      have hnat : ((encCwInput inp).length + 1) ^ dN + ((encCwInput inp).length + 1) ^ dI +
            (cnt inp + 1) *
              (stateBound inp + stateBound inp + ((encNat (cnt inp)).length + 1) ^ 2) ≤
          (2 * C + 1) * (B ^ inp.width * ((encCwInput inp).length + 1) ^ E) := by
        nlinarith
      exact_mod_cast hnat

/-- **Corollary (`cor:algorithm-factors`, `main-homocliquewidth.tex:509-515`)**: if a finite
loopless graph $H$ admits a direct-product factorization $H \simeq \prod_{i=1}^m H_i$ (`F`) such
that every factor satisfies $s(H_i) \le B$, then $\textsc{Hom}(H)$ (`HomGivenCw H`) is decidable in
time $\mathcal{O}^*(B^{\mathrm{inp.width}})$. -/
theorem cor_algorithm_factors {W : Type} [Finite W] (H : _root_.SimpleGraph W)
    (F : SymmFactorization (ofSimpleGraph H)) {B : ℕ}
    (hB : ∀ i : Fin F.m, symmSignatureNumber (F.factor i) ≤ B) :
    DecidableInBaseExpTime (HomGivenCw H) encCwInput CwInput.width B := by
  by_cases hW : Nonempty W
  · obtain ⟨w₀⟩ := hW
    have hfin_pi : Finite (∀ i : Fin F.m, F.Carrier i) := Finite.of_equiv W F.iso.toEquiv
    have hfin_i : ∀ i : Fin F.m, Finite (F.Carrier i) := fun i ↦ by
      classical
      exact Finite.of_surjective (fun f : (∀ j, F.Carrier j) ↦ f i) fun x ↦
        ⟨fun j ↦ if h : j = i then h ▸ x else F.iso w₀ j, by simp⟩
    have heq_inter : HomGivenCw H = ⋂ i : Fin F.m, SymmHomGivenCw (F.factor i) := by
      rw [← symmHomGivenCw_ofSimpleGraph]
      ext inp
      simp only [Set.mem_iInter, mem_symmHomGivenCw_iff]
      exact obs_homo_products F
    rw [heq_inter]
    refine DecidableInBaseExpTime.iInter_fin (fun _ ↦ le_rfl) fun i ↦ ?_
    have : Finite (F.Carrier i) := hfin_i i
    by_cases hloop : ∃ v₀ : F.Carrier i, (F.factor i).Adj v₀ v₀
    · obtain ⟨v₀, hv₀⟩ := hloop
      have huniv : SymmHomGivenCw (F.factor i) = Set.univ := by
        ext inp
        simp only [mem_symmHomGivenCw_iff, Set.mem_univ, iff_true]
        exact ⟨⟨fun _ ↦ v₀, fun _ _ _ ↦ hv₀⟩⟩
      rw [huniv]
      exact DecidableInBaseExpTime.of_computableInPolyTime (ComputableInPolyTime.const true)
        (fun _ ↦ by simp) CwInput.width B
    · push Not at hloop
      have hll : IsSymmLoopless (F.factor i) := hloop
      let H_i := toSimpleGraphOfLoopless hll
      have hfac_eq : ofSimpleGraph H_i = F.factor i := ofSimpleGraph_toSimpleGraphOfLoopless hll
      have hset_eq : SymmHomGivenCw (F.factor i) = HomGivenCw H_i := by
        rw [← hfac_eq, symmHomGivenCw_ofSimpleGraph]
      rw [hset_eq]
      have hsig_eq : signatureNumber H_i ≤ B := by
        have : signatureNumber H_i = symmSignatureNumber (F.factor i) := by
          rw [← hfac_eq, symmSignatureNumber_ofSimpleGraph]
        exact this ▸ hB i
      exact (thm_algorithm_main H_i).mono (by exact_mod_cast hsig_eq)
  · have : IsEmpty W := not_nonempty_iff.mp hW
    have : IsEmpty (SignatureSets H) := ⟨fun ⟨_, ⟨w, _⟩, _⟩ ↦ isEmptyElim w⟩
    have h0 : signatureNumber H = 0 := by simp [signatureNumber_eq_card]
    exact (decidableInBaseExpTime_of_signatureNumber_eq_zero h0).mono
      (by rw [h0]; exact_mod_cast Nat.zero_le B)

/-- Canonical `Finset.sup` form of `cor_algorithm_factors`: $\textsc{Hom}(H)$ is decidable in time
$\mathcal{O}^*((\max_i s(H_i))^{\mathrm{inp.width}})$. -/
theorem cor_algorithm_factors_sup {W : Type} [Finite W] (H : _root_.SimpleGraph W)
    (F : SymmFactorization (ofSimpleGraph H)) :
    DecidableInBaseExpTime (HomGivenCw H) encCwInput CwInput.width
      ((Finset.univ.sup fun i : Fin F.m ↦ symmSignatureNumber (F.factor i) : ℕ) : ℝ) :=
  cor_algorithm_factors H F fun i ↦
    Finset.le_sup (f := fun j : Fin F.m ↦ symmSignatureNumber (F.factor j)) (Finset.mem_univ i)

end Papers.arxiv_2210_06845
