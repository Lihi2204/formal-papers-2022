module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.Defs
public import Papers.arxiv_2208_06847.SubsetConvDP
public import Papers.arxiv_2208_06847.StreamingButterfly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape TM Complexity of Facility-Location Subset-Convolution Primitives

Certifies `ComputableInPolyTime` for all cell-level operations of `SubsetConvDP.lean` and proves
`ComputableInO` running-time and space certificates for the streaming table builder
`buildCost1Table` and each ranked subset-convolution stage `convStage`.

## Main results

* `Papers.arxiv_2208_06847.computableInPolyTime_maxMatDist`
* `Papers.arxiv_2208_06847.computableInPolyTime_boundedNatToUnary`
* `Papers.arxiv_2208_06847.computableInPolyTime_squareFacilityInstance`
* `Papers.arxiv_2208_06847.computableInO_buildCost1Table`
* `Papers.arxiv_2208_06847.computableInO_convStage`
-/

public section

namespace Papers.arxiv_2208_06847

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Cell Operations -/

private theorem length_encPolyGrid_of_gridBound {n M K : ℕ} {G : PolyGrid}
    (hG : GridBound n M K G) :
    (encPolyGrid G).length ≤ (n + 1) * (2 * ((M + 1) * (2 * (K + 1) + 1)) + 1) := by
  have h1 := length_encList_le_of_forall (encList encIntBin) G ((M + 1) * (2 * (K + 1) + 1))
    fun row hrow ↦ by
      have hlen := hG.1.2 row hrow
      have h2 := length_encList_le_of_forall encIntBin row (K + 1) fun z hz ↦ by
        rw [length_encIntBin]; have := hG.2 row hrow z hz; omega
      simpa [hlen] using h2
  simpa [hG.1.1] using h1

/-- Computing the maximum entry `maxMatDist` of a distance matrix is polynomial-time. -/
theorem computableInPolyTime_maxMatDist :
    ComputableInPolyTime maxMatDist (encList (encList encNat)) encNat := by
  have hrowMax : ComputableInPolyTime (fun row : List ℕ ↦ row.foldl max 0)
      (encList encNat) encNat := by
    have hstep : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ ↦ max q.1.2 q.2)
        (encPair (encPair (encList encNat) encNat) encNat) encNat := by
      have h1 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair (encList encNat) encNat) encNat) encNat := by fun_prop
      have h2 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ ↦ q.2)
          (encPair (encPair (encList encNat) encNat) encNat) encNat := by fun_prop
      exact ((binary_le.comp (h1.prod h2)).ite_decide h2 h1).of_enc_eq fun q ↦
        congrArg encNat (by simp [Nat.max_def])
    exact foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat) (encB := encNat)
      (par := id) (list := id) (step := fun _ acc a ↦ max acc a) id' id' (const 0) hstep
      (growth := fun l ↦ (encList encNat l).length) .self fun l acc a ha ↦ by
        have hm : (encNat a).length ≤ (encList encNat l).length :=
          length_le_encList_of_mem encNat ha
        rcases max_cases acc a with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have hstep : ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ max q.1.2 (q.2.foldl max 0))
      (encPair (encPair (encList (encList encNat)) encNat) (encList encNat)) encNat := by
    have h1 : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ q.1.2)
        (encPair (encPair (encList (encList encNat)) encNat) (encList encNat)) encNat := by fun_prop
    have h2 : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ q.2.foldl max 0)
        (encPair (encPair (encList (encList encNat)) encNat) (encList encNat)) encNat :=
      hrowMax.comp (snd _ _)
    exact ((binary_le.comp (h1.prod h2)).ite_decide h2 h1).of_enc_eq fun q ↦
      congrArg encNat (by simp [Nat.max_def])
  have hrow_len : ∀ row : List ℕ,
      (encNat (row.foldl max 0)).length ≤ (encList encNat row).length := by
    intro row
    have hmem : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl max acc = acc ∨ xs.foldl max acc ∈ xs := by
      intro xs
      induction xs with
      | nil => intro acc; exact Or.inl rfl
      | cons b xs ih =>
        intro acc; simp only [List.foldl_cons]
        rcases ih (max acc b) with h | h
        · rw [h]; rcases max_cases acc b with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact Or.inl hm
          · rw [hm]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ h)
    rcases hmem row 0 with h | h
    · rw [h]; simp
    · exact length_le_encList_of_mem encNat h
  exact foldlWith_of_bounded_growth (encA := encList encNat)
    (encL := encList (encList encNat)) (encB := encNat)
    (par := id) (list := id) (step := fun _ acc row ↦ max acc (row.foldl max 0))
    id' id' (const 0) hstep (growth := fun D ↦ (encList (encList encNat) D).length) .self
    fun D acc row hrow ↦ by
      have hm : (encNat (row.foldl max 0)).length ≤ (encList (encList encNat) D).length :=
        (hrow_len row).trans (length_le_encList_of_mem (encList encNat) hrow)
      rcases max_cases acc (row.foldl max 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

private theorem computableInPolyTime_minNatList :
    ComputableInPolyTime minNatList (encList encNat) (encOption encNat) := by
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × Option ℕ) × ℕ ↦
        match q.1.2 with | none => some q.2 | some a => some (min a q.2))
      (encPair (encPair (encList encNat) (encOption encNat)) encNat) (encOption encNat) := by
    have heq : (fun q : (List ℕ × Option ℕ) × ℕ ↦
        match q.1.2 with | none => some q.2 | some a => some (min a q.2)) =
        fun q ↦ q.1.2.elim (some q.2) fun a ↦ some (if a ≤ q.2 then a else q.2) := by
      funext ⟨⟨_, o⟩, b⟩; cases o <;> simp [Nat.min_def]
    rw [heq]
    refine optionElimWithInput ((snd _ _).comp (fst _ _)) ((optionSome encNat).comp (snd _ _)) ?_
    refine (optionSome encNat).comp ?_
    have ha : ComputableInPolyTime (fun p : ((List ℕ × Option ℕ) × ℕ) × ℕ ↦ p.2)
        (encPair (encPair (encPair (encList encNat) (encOption encNat)) encNat) encNat) encNat :=
      snd _ _
    have hb : ComputableInPolyTime (fun p : ((List ℕ × Option ℕ) × ℕ) × ℕ ↦ p.1.2)
        (encPair (encPair (encPair (encList encNat) (encOption encNat)) encNat) encNat) encNat :=
      (snd _ _).comp (fst _ _)
    exact (binary_le.comp (ha.prod hb)).ite_decide ha hb
  have hfold := foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encOption encNat) (par := id) (list := id)
    (step := fun _ acc a ↦ match acc with | none => some a | some b => some (min b a))
    id' id' (const none) hstep (growth := fun l ↦ (encList encNat l).length + 1)
    (.add .self (.const 1)) fun l acc a ha ↦ by
      have hm : (encNat a).length ≤ (encList encNat l).length :=
        length_le_encList_of_mem encNat ha
      cases acc with
      | none => simp only [encOption_some, List.length_cons]; omega
      | some b =>
        simp only [encOption_some, List.length_cons]
        rcases min_cases b a with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  refine hfold.of_enc_eq fun l ↦ congrArg (encOption encNat) ?_
  cases l with
  | nil => rfl
  | cons a rest =>
    have haux : ∀ (xs : List ℕ) (acc : ℕ),
        xs.foldl (fun o b ↦ match o with | none => some b | some c => some (min c b)) (some acc) =
          some (xs.foldl min acc) := by
      intro xs; induction xs with | nil => intro _; rfl | cons b xs ih => intro acc; exact ih _
    rw [minNatList_cons]
    exact (haux rest a).symm

/-- Converting a binary natural bounded by a unary cap into unary is polynomial-time. -/
theorem computableInPolyTime_boundedNatToUnary :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ boundedNatToUnary p.1 p.2)
      (encPair encUnary encNat) encUnary :=
  ((length_list encUnary).comp
    (filterWithInput (unary_range' (fst encUnary encNat))
      (binary_lt.comp ((unary_to_binary.comp (snd _ _)).prod
        ((snd encUnary encNat).comp (fst _ _)))))).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_facRowOf :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ × ℕ) × ℕ ↦ facRowOf p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encPair encUnary encUnary)) encUnary)
      (encList encNat) := by
  let encIn := encPair (encPair (encList (encList encNat)) (encPair encUnary encUnary)) encUnary
  have hD : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ × ℕ) × ℕ ↦ p.1.1)
      encIn (encList (encList encNat)) := (fst _ _).comp (fst _ _)
  have hn : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ × ℕ) × ℕ ↦ p.1.2.1)
      encIn encUnary := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hm : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ × ℕ) × ℕ ↦ p.1.2.2)
      encIn encUnary := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hrow := listGetDWithInput hD (snd _ _) []
  exact (mapWithInput (unary_range' hm)
    (listGetDWithInput (hrow.comp (fst _ _))
      (unary_add' (hn.comp (fst _ _)) (snd _ _)) 0)).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_addClientRow :
    ComputableInPolyTime (fun p : List ℕ × AccCell ↦ addClientRow p.1 p.2)
      (encPair (encList encNat) encAccCell) encAccCell := by
  let encIn := encPair (encList encNat) encAccCell
  have hrow : ComputableInPolyTime (fun p : List ℕ × AccCell ↦ p.1) encIn (encList encNat) :=
    fst _ _
  have hs : ComputableInPolyTime (fun p : List ℕ × AccCell ↦ p.2.2) encIn (encList encNat) :=
    (snd _ _).comp (snd _ _)
  exact ((unary_succ.comp ((fst _ _).comp (snd _ _))).prod
    (mapWithInput (unary_range' ((length_list encNat).comp hs))
      (binary_add' (listGetDWithInput (hs.comp (fst _ _)) (snd _ _) 0)
        (listGetDWithInput (hrow.comp (fst _ _)) (snd _ _) 0)))).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_embedOne :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × Option ℕ ↦ embedOne p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encOption encNat)) encPolyGrid := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) (encOption encNat)
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × Option ℕ ↦ p.1.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × Option ℕ ↦ p.1.1.2) encIn encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hpop : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × Option ℕ ↦ p.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hval : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × Option ℕ ↦ p.2) encIn
      (encOption encNat) := snd _ _
  have hzeroRow : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × Option ℕ) × ℕ ↦
      List.replicate (q.1.1.1.2 + 1) (0 : ℤ)) (encPair encIn encUnary) (encList encIntBin) :=
    replicate (unary_succ.comp (hM.comp (fst _ _))) (const (0 : ℤ))
  have hmatch : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × Option ℕ) × ℕ ↦
      match q.1.2 with
      | none => List.replicate (q.1.1.1.2 + 1) (0 : ℤ)
      | some v => (List.range (q.1.1.1.2 + 1)).map fun d ↦ if d = v then (1 : ℤ) else 0)
      (encPair encIn encUnary) (encList encIntBin) := by
    have heq : (fun q : (((ℕ × ℕ) × ℕ) × Option ℕ) × ℕ ↦
        match q.1.2 with
        | none => List.replicate (q.1.1.1.2 + 1) (0 : ℤ)
        | some v => (List.range (q.1.1.1.2 + 1)).map fun d ↦ if d = v then (1 : ℤ) else 0) =
        fun q ↦ q.1.2.elim (List.replicate (q.1.1.1.2 + 1) (0 : ℤ)) fun v ↦
          (List.range (q.1.1.1.2 + 1)).map fun d ↦ if d = v then (1 : ℤ) else 0 := by
      funext ⟨⟨_, o⟩, _⟩; cases o <;> rfl
    rw [heq]
    refine optionElimWithInput (hval.comp (fst _ _)) hzeroRow
      (mapWithInput (unary_range' (unary_succ.comp (hM.comp ((fst _ _).comp (fst _ _))))) ?_)
    exact ((ComputableInDegree.eq encNat).computableInPolyTime.comp
      ((unary_to_binary.comp (snd _ _)).prod ((snd _ _).comp (fst _ _)))).ite_decide
      (const (1 : ℤ)) (const (0 : ℤ))
  exact (mapWithInput (unary_range' (unary_succ.comp hn))
    (((ComputableInDegree.eq encUnary).computableInPolyTime.comp
      ((snd _ _).prod (hpop.comp (fst _ _)))).ite_decide hmatch hzeroRow)).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_embedCell :
    ComputableInPolyTime embedCell (encPair (encPair encUnary encUnary) encDPCell) encZetaCell := by
  let encIn := encPair (encPair encUnary encUnary) encDPCell
  have hnm : ComputableInPolyTime (fun p : (ℕ × ℕ) × DPCell ↦ p.1) encIn
      (encPair encUnary encUnary) := fst _ _
  have hpop : ComputableInPolyTime (fun p : (ℕ × ℕ) × DPCell ↦ p.2.1) encIn encUnary :=
    (fst _ _).comp (snd _ _)
  have hf : ComputableInPolyTime (fun p : (ℕ × ℕ) × DPCell ↦ p.2.2.1) encIn (encOption encNat) :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hg : ComputableInPolyTime (fun p : (ℕ × ℕ) × DPCell ↦ p.2.2.2) encIn (encOption encNat) :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  exact ((hpop.prod hg).prod
    ((computableInPolyTime_embedOne.comp ((hnm.prod hpop).prod hf)).prod
      (computableInPolyTime_embedOne.comp ((hnm.prod hpop).prod hg)))).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_gridAdd :
    ComputableInPolyTime (fun p : PolyGrid × PolyGrid ↦ gridAdd p.1 p.2)
      (encPair encPolyGrid encPolyGrid) encPolyGrid := by
  let encRow := encPair (encPair encPolyGrid encPolyGrid) encUnary
  have hrA : ComputableInPolyTime (fun p : (PolyGrid × PolyGrid) × ℕ ↦ p.1.1.getD p.2 [])
      encRow (encList encIntBin) :=
    listGetDWithInput ((fst encPolyGrid encPolyGrid).comp (fst _ _)) (snd _ _) ([] : List ℤ)
  have hrB : ComputableInPolyTime (fun p : (PolyGrid × PolyGrid) × ℕ ↦ p.1.2.getD p.2 [])
      encRow (encList encIntBin) :=
    listGetDWithInput ((snd encPolyGrid encPolyGrid).comp (fst _ _)) (snd _ _) ([] : List ℤ)
  exact (mapWithInput (unary_range' ((length_list (encList encIntBin)).comp (fst _ _)))
    (mapWithInput (unary_range' ((length_list encIntBin).comp hrA))
      (intBin_add' (listGetDWithInput (hrA.comp (fst encRow encUnary)) (snd encRow encUnary) 0)
        (listGetDWithInput (hrB.comp (fst encRow encUnary)) (snd encRow encUnary) 0)))).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_zetaCombine :
    ComputableInPolyTime (fun p : ZetaCell × ZetaCell ↦ zetaCombine p.1 p.2)
      (encPair encZetaCell encZetaCell) encZetaCell := by
  exact (((fst _ _).comp (snd _ _)).prod
    ((computableInPolyTime_gridAdd.comp
      (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod
        ((fst _ _).comp ((snd _ _).comp (snd _ _))))).prod
      (computableInPolyTime_gridAdd.comp
        (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod
          ((snd _ _).comp ((snd _ _).comp (snd _ _))))))).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_gridSub :
    ComputableInPolyTime (fun p : PolyGrid × PolyGrid ↦ gridSub p.1 p.2)
      (encPair encPolyGrid encPolyGrid) encPolyGrid := by
  let encRow := encPair (encPair encPolyGrid encPolyGrid) encUnary
  have hrA : ComputableInPolyTime (fun p : (PolyGrid × PolyGrid) × ℕ ↦ p.1.1.getD p.2 [])
      encRow (encList encIntBin) :=
    listGetDWithInput ((fst encPolyGrid encPolyGrid).comp (fst _ _)) (snd _ _) ([] : List ℤ)
  have hrB : ComputableInPolyTime (fun p : (PolyGrid × PolyGrid) × ℕ ↦ p.1.2.getD p.2 [])
      encRow (encList encIntBin) :=
    listGetDWithInput ((snd encPolyGrid encPolyGrid).comp (fst _ _)) (snd _ _) ([] : List ℤ)
  exact (mapWithInput (unary_range' ((length_list (encList encIntBin)).comp (fst _ _)))
    (mapWithInput (unary_range' ((length_list encIntBin).comp hrA))
      (intBin_sub' (listGetDWithInput (hrA.comp (fst encRow encUnary)) (snd encRow encUnary) 0)
        (listGetDWithInput (hrB.comp (fst encRow encUnary)) (snd encRow encUnary) 0)))).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_mobiusCombine :
    ComputableInPolyTime (fun p : MobiusCell × MobiusCell ↦ mobiusCombine p.1 p.2)
      (encPair encMobiusCell encMobiusCell) encMobiusCell := by
  exact (((fst _ _).comp (snd _ _)).prod
    (computableInPolyTime_gridSub.comp
      (((snd _ _).comp (snd _ _)).prod ((snd _ _).comp (fst _ _))))).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_mulCell :
    ComputableInPolyTime mulCell (encPair (encPair encUnary encUnary) encZetaCell)
      encMobiusCell := by
  let encIn := encPair (encPair encUnary encUnary) encZetaCell
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ZetaCell ↦ p.1.1) encIn encUnary :=
    (fst _ _).comp (fst _ _)
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × ZetaCell ↦ p.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hFA : ComputableInPolyTime (fun p : (ℕ × ℕ) × ZetaCell ↦ p.2.2.1) encIn encPolyGrid :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hGB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ZetaCell ↦ p.2.2.2) encIn encPolyGrid :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  let enc1 := encPair encIn encUnary
  let enc2 := encPair enc1 encUnary
  let enc3 := encPair enc2 encUnary
  let enc4 := encPair enc3 encUnary
  have hFA4 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ZetaCell) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.2.2.1) enc4 encPolyGrid :=
    hFA.comp ((fst encIn encUnary).comp ((fst enc1 encUnary).comp
      ((fst enc2 encUnary).comp (fst enc3 encUnary))))
  have hGB4 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ZetaCell) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.2.2.2) enc4 encPolyGrid :=
    hGB.comp ((fst encIn encUnary).comp ((fst enc1 encUnary).comp
      ((fst enc2 encUnary).comp (fst enc3 encUnary))))
  have hr4 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ZetaCell) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.2) enc4 encUnary :=
    (snd encIn encUnary).comp ((fst enc1 encUnary).comp
      ((fst enc2 encUnary).comp (fst enc3 encUnary)))
  have hd4 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ZetaCell) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) enc4 encUnary :=
    (snd enc1 encUnary).comp ((fst enc2 encUnary).comp (fst enc3 encUnary))
  have ha4 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ZetaCell) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.2) enc4 encUnary :=
    (snd enc2 encUnary).comp (fst enc3 encUnary)
  have ht4 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ZetaCell) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2) enc4 encUnary :=
    snd enc3 encUnary
  have hFA_at := listGetDWithInput (listGetDWithInput hFA4 ha4 []) ht4 0
  have hGB_at := listGetDWithInput
    (listGetDWithInput hGB4 (unary_sub' hr4 ha4) []) (unary_sub' hd4 ht4) 0
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ZetaCell ↦
        (p.2.1, (List.range (p.1.1 + 1)).map fun r ↦
          (List.range (p.1.2 + 1)).map fun d ↦
            ((List.range (r + 1)).map fun a ↦
              ((List.range (d + 1)).map fun t ↦
                (p.2.2.1.getD a []).getD t 0 *
                  (p.2.2.2.getD (r - a) []).getD (d - t) 0).sum).sum))
      encIn encMobiusCell :=
    ((fst _ _).comp (snd _ _)).prod
      (mapWithInput (unary_range' (unary_succ.comp hn))
        (mapWithInput (unary_range' (unary_succ.comp (hM.comp (fst _ _))))
          (intBin_sum.comp (mapWithInput (unary_range' (unary_succ.comp
            ((snd _ _).comp (fst _ _))))
            (intBin_sum.comp (mapWithInput (unary_range' (unary_succ.comp
              ((snd _ _).comp (fst _ _)))) (intBin_mul' hFA_at hGB_at)))))))
  exact hbody.of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_readoutCell :
    ComputableInPolyTime readoutCell (encPair encUnary encMobiusCell) encDPCell := by
  let encIn := encPair encUnary encMobiusCell
  have hM : ComputableInPolyTime (fun p : ℕ × MobiusCell ↦ p.1) encIn encUnary := fst _ _
  have hpop : ComputableInPolyTime (fun p : ℕ × MobiusCell ↦ p.2.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hg : ComputableInPolyTime (fun p : ℕ × MobiusCell ↦ p.2.1.2) encIn (encOption encNat) :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hrow := listGetDWithInput ((snd _ _).comp (snd _ _)) hpop ([] : List ℤ)
  have hfindU : ComputableInPolyTime (fun p : ℕ × MobiusCell ↦
      (List.range (p.1 + 1)).find? fun d ↦ !(decide ((p.2.2.getD p.2.1.1 []).getD d 0 = 0)))
      encIn (encOption encUnary) :=
    findWithInput (unary_range' (unary_succ.comp hM))
      (bool_not.comp (intBin_isZero.comp (listGetDWithInput (hrow.comp (fst _ _)) (snd _ _) 0)))
  have hfindB : ComputableInPolyTime (fun p : ℕ × MobiusCell ↦
      (List.range (p.1 + 1)).find? fun d ↦ !(decide ((p.2.2.getD p.2.1.1 []).getD d 0 = 0)))
      encIn (encOption encNat) :=
    (optionMapWithInput hfindU (unary_to_binary.comp (snd encIn encUnary))).of_enc_eq fun p ↦ by
      cases (List.range (p.1 + 1)).find?
        (fun d ↦ !(decide ((p.2.2.getD p.2.1.1 []).getD d 0 = 0))) <;> rfl
  exact (hpop.prod (hfindB.prod hg)).of_enc_eq fun _ ↦ congrArg _ rfl

/-- Squaring every distance entry of a facility-location instance is polynomial-time. -/
theorem computableInPolyTime_squareFacilityInstance :
    ComputableInPolyTime squareFacilityInstance encKMedianFacility encKMedianFacility := by
  have hdist : ComputableInPolyTime KMedianFacilityInstance.dist encKMedianFacility
      (encList (encList encNat)) := encKMedianFacility_dist_polyTime id'
  have hsq : ComputableInPolyTime
      (fun x : KMedianFacilityInstance ↦ x.dist.map fun row ↦ row.map fun v ↦ v * v)
      encKMedianFacility (encList (encList encNat)) :=
    mapWithInput hdist (mapWithInput (snd _ _) (binary_mul' (snd _ _) (snd _ _)))
  have hn : ComputableInPolyTime KMedianFacilityInstance.numClients encKMedianFacility encNat :=
    encKMedianFacility_numClients_polyTime id'
  have hm : ComputableInPolyTime KMedianFacilityInstance.numFacilities encKMedianFacility
      encNat := encKMedianFacility_numFacilities_polyTime id'
  have hk : ComputableInPolyTime KMedianFacilityInstance.k encKMedianFacility encNat :=
    encKMedianFacility_k_polyTime id'
  have hb : ComputableInPolyTime KMedianFacilityInstance.bound encKMedianFacility encNat :=
    encKMedianFacility_bound_polyTime id'
  exact (encKMedianFacility_mk_polyTime hn hm hsq hk hb).of_enc_eq fun _ ↦ congrArg _ rfl

/-! ### Streaming `ComputableInO` Certificates for `buildCost1Table` and `convStage` -/

private theorem computableInO_iterate_passStep {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {count : γ → ℕ} {init : γ → List α} {fn : α → α → α}
    {Tn Sn Ti Si C : γ → ℕ}
    (hcount : ComputableInO count encIn encNat Tn Sn)
    (hinit : ComputableInO init encIn (encList encA) Ti Si)
    (hfn : ComputableInPolyTime (fun p : α × α ↦ fn p.1 p.2) (encPair encA encA) encA)
    (hcell : ∀ x i, i ≤ count x → ∀ a ∈ (passStep fn)^[i] (init x), (encA a).length ≤ C x) :
    ∃ d : ℕ, ComputableInO (fun x ↦ (passStep fn)^[count x] (init x)) encIn (encList encA)
      (fun x ↦ Tn x + Ti x + (count x + 1) *
        (((init x).length + 1) * (C x + 1) ^ d + ((encNat (count x)).length + 1) ^ 2))
      (fun x ↦ Sn x + Si x + ((init x).length + 1) * (C x + 1) ^ d +
        (encNat (count x)).length) := by
  obtain ⟨dp, hpass⟩ := computableInO_passStep hfn
  let d := max dp 1 + 1
  have hlen_it : ∀ x i, ((passStep fn)^[i] (init x)).length ≤ (init x).length := by
    intro x i; induction i with | zero => exact le_rfl | succ i ih =>
      rw [Function.iterate_succ_apply']; exact (length_passStep_le fn _).trans ih
  have hbound : ∀ x i, i ≤ count x →
      let L := (passStep fn)^[i] (init x)
      (encList encA L).length + (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + 1) ^ dp ≤
        4 * (((init x).length + 1) * (C x + 1) ^ d) ∧
      (encList encA L).length ≤ 4 * (((init x).length + 1) * (C x + 1) ^ d) := by
    intro x i hi
    set L := (passStep fn)^[i] (init x)
    have hl : L.length ≤ (init x).length := hlen_it x i
    have henc := (length_encList_le_of_forall encA L (C x) (hcell x i hi)).trans
      (Nat.mul_le_mul (hl.trans (Nat.le_succ _)) (show 2 * C x + 1 ≤ 2 * (C x + 1) by omega))
    have hpow1 : C x + 1 ≤ (C x + 1) ^ d := Nat.le_self_pow (by omega) _
    have hpow2 : (listMax (fun a ↦ (encA a).length) L + 1) ^ dp ≤ (C x + 1) ^ d :=
      (Nat.pow_le_pow_left (Nat.add_le_add_right (listMax_le (hcell x i hi)) 1) dp).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by simp [d]; omega))
    have h1 : (encList encA L).length ≤ 2 * (((init x).length + 1) * (C x + 1) ^ d) := by
      calc (encList encA L).length ≤ ((init x).length + 1) * (2 * (C x + 1)) := henc
        _ = 2 * (((init x).length + 1) * (C x + 1)) := by ring
        _ ≤ 2 * (((init x).length + 1) * (C x + 1) ^ d) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hpow1)
    have h2 : (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + 1) ^ dp ≤
        ((init x).length + 1) * (C x + 1) ^ d := Nat.mul_le_mul (Nat.succ_le_succ hl) hpow2
    exact ⟨by omega, by omega⟩
  have hit := ComputableInO.iterate hcount hinit hpass
    (R := fun x ↦ 4 * (((init x).length + 1) * (C x + 1) ^ d))
    (Q := fun x ↦ 4 * (((init x).length + 1) * (C x + 1) ^ d))
    (B := fun x ↦ 4 * (((init x).length + 1) * (C x + 1) ^ d))
    (fun x i hi ↦ (hbound x i hi).1) (fun x i hi ↦ (hbound x i hi).1)
    (fun x i hi ↦ (hbound x i hi).2)
  refine ⟨d, hit.mono 16 (fun x ↦ ?_) (fun x ↦ ?_)⟩
  · have hmul : (count x + 1) * (4 * (((init x).length + 1) * (C x + 1) ^ d) +
        4 * (((init x).length + 1) * (C x + 1) ^ d) + ((encNat (count x)).length + 1) ^ 2) ≤
        8 * ((count x + 1) * (((init x).length + 1) * (C x + 1) ^ d +
          ((encNat (count x)).length + 1) ^ 2)) := by ring_nf; omega
    omega
  · omega

/-- Multi-tape TM `O(2 ^ n · poly(|D|, n, m))` certificate for `buildCost1Table`. -/
theorem computableInO_buildCost1Table :
    ∃ e : ℕ, ComputableInO
      (fun q : List (List ℕ) × ℕ × ℕ ↦ buildCost1Table q.1 q.2.1 q.2.2)
      (encPair (encList (encList encNat)) (encPair encUnary encUnary))
      (encList encDPCell)
      (fun q ↦ 2 ^ q.2.1 * ((encList (encList encNat) q.1).length + q.2.1 + q.2.2 + 1) ^ e)
      (fun q ↦ 2 ^ q.2.1 * ((encList (encList encNat) q.1).length + q.2.1 + q.2.2 + 1) ^ e) := by
  let encParam := encPair (encList (encList encNat)) (encPair encUnary encUnary)
  let encStepSt := encPair (encPair encParam encUnary) (encList encAccCell)
  obtain ⟨dm, hmap⟩ := computableInO_streamMap computableInPolyTime_addClientRow
  obtain ⟨Tr, Sr, hTr, hSr, hrow_inO⟩ := computableInPolyTime_facRowOf.exists_computableInO
  obtain ⟨cr, dr, hcdr⟩ := (hTr.add hSr).exists_le
  have hstep_raw : ComputableInO buildAccStep encStepSt encStepSt
      (fun st ↦ Tr st.1 + Sr st.1 + (encStepSt st).length +
        ((encList encNat (facRowOf st.1.1.1 st.1.1.2.1 st.1.1.2.2 st.1.2)).length +
          (encList encAccCell st.2).length +
          (st.2.length + 1) *
            ((encList encNat (facRowOf st.1.1.1 st.1.1.2.1 st.1.1.2.2 st.1.2)).length +
              listMax (fun a ↦ (encAccCell a).length) st.2 + 1) ^ dm))
      (fun st ↦ Tr st.1 + Sr st.1 + (encStepSt st).length +
        ((encList encNat (facRowOf st.1.1.1 st.1.1.2.1 st.1.1.2.2 st.1.2)).length +
          (encList encAccCell st.2).length +
          (st.2.length + 1) *
            ((encList encNat (facRowOf st.1.1.1 st.1.1.2.1 st.1.1.2.2 st.1.2)).length +
              listMax (fun a ↦ (encAccCell a).length) st.2 + 1) ^ dm)) := by
    have hfst := ComputableInO.fst (encPair encParam encUnary) (encList encAccCell)
    have hsnd := ComputableInO.snd (encPair encParam encUnary) (encList encAccCell)
    have hnextIdx : ComputableInO (fun p : (List (List ℕ) × ℕ × ℕ) × ℕ ↦ (p.1, p.2 + 1))
        (encPair encParam encUnary) (encPair encParam encUnary)
        (fun p ↦ (encPair encParam encUnary p).length + 1)
        (fun p ↦ (encPair encParam encUnary p).length + 1) :=
      ((ComputableInO.fst encParam encUnary).prod
        (ComputableInDegree.unary_succ.inO_one.comp_linear
          (ComputableInO.snd encParam encUnary))).mono
        4 (fun p ↦ by rw [length_encPair]; omega) (fun p ↦ by rw [length_encPair]; omega)
    have hcomb := (hnextIdx.comp hfst).prod
      (ComputableInO.listAppend' hsnd (hmap.comp ((hrow_inO.comp hfst).prod hsnd)))
    refine hcomb.mono 8 (fun st ↦ ?_) (fun st ↦ ?_)
    all_goals
      dsimp only [encStepSt, Function.comp_apply]
      rw [length_encPair]
      omega
  let L_sz (q : List (List ℕ) × ℕ × ℕ) : ℕ :=
    (encList (encList encNat) q.1).length + q.2.1 + q.2.2 + 1
  have hcell_bound : ∀ (q : List (List ℕ) × ℕ × ℕ) (j : ℕ), j ≤ q.2.1 →
      ∀ c ∈ (buildAccStep^[j] (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)])).2,
        (encAccCell c).length ≤ 8 * (L_sz q) ^ 2 := by
    intro q j hj c hc
    rw [(buildAccStep_invariant q.1 q.2.1 q.2.2 j hj).2] at hc
    obtain ⟨bs, _, rfl⟩ := mem_tabulateLSB j _ hc
    have hcard : (setOfBits j bs).card ≤ j := (Finset.card_le_univ _).trans_eq (Fintype.card_fin j)
    have hD_sz : (maxMatDist q.1).size ≤ (encList (encList encNat) q.1).length := by
      rcases maxMatDist_eq_zero_or_mem q.1 with h0 | ⟨row, hrow, hv⟩
      · simp [h0]
      · have h1 := length_le_encList_of_mem encNat hv
        have h2 := length_le_encList_of_mem (encList encNat) hrow
        rw [encNat_apply, Nat.size_eq_bits_len] at h1
        exact h1.trans h2
    have hsum_sz : ∀ f : ℕ, (encNat (∑ x ∈ setOfBits j bs, matDist q.1 x.1 (q.2.1 + f))).length ≤
        L_sz q := by
      intro f
      have hle : ∑ x ∈ setOfBits j bs, matDist q.1 x.1 (q.2.1 + f) ≤ j * maxMatDist q.1 := by
        calc ∑ x ∈ setOfBits j bs, matDist q.1 x.1 (q.2.1 + f)
            ≤ ∑ _x ∈ setOfBits j bs, maxMatDist q.1 :=
              Finset.sum_le_sum fun x _ ↦ matDist_le_maxMatDist q.1 x.1 (q.2.1 + f)
          _ = (setOfBits j bs).card * maxMatDist q.1 := by simp
          _ ≤ j * maxMatDist q.1 := Nat.mul_le_mul_right _ hcard
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 := (Nat.size_le_size hle).trans (Nat.size_mul_le j (maxMatDist q.1))
      have h2 : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [L_sz]; omega
    have hlist := length_encList_le_of_forall encNat
      ((List.range q.2.2).map fun f ↦ ∑ x ∈ setOfBits j bs, matDist q.1 x.1 (q.2.1 + f))
      (L_sz q) fun v hv ↦ by
        simp only [List.mem_map, List.mem_range] at hv; obtain ⟨f, _, rfl⟩ := hv; exact hsum_sz f
    simp only [List.length_map, List.length_range] at hlist
    have hL1 : 1 ≤ L_sz q := by simp [L_sz]
    have hq22 : q.2.2 ≤ L_sz q := by simp [L_sz]; omega
    have hjL : j ≤ L_sz q := by simp [L_sz]; omega
    have hL_sq : L_sz q ≤ (L_sz q) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hmul : q.2.2 * (2 * L_sz q + 1) ≤ 3 * (L_sz q) ^ 2 := by
      calc q.2.2 * (2 * L_sz q + 1) ≤ L_sz q * (3 * L_sz q) :=
            Nat.mul_le_mul hq22 (by omega)
        _ = 3 * (L_sz q) ^ 2 := by ring
    have hlist' : (encList encNat ((List.range q.2.2).map fun f ↦
        ∑ x ∈ setOfBits j bs, matDist q.1 x.1 (q.2.1 + f))).length ≤ 3 * (L_sz q) ^ 2 :=
      hlist.trans hmul
    rw [length_encAccCell]
    calc 2 * (setOfBits j bs).card + 1 +
          (encList encNat ((List.range q.2.2).map fun f ↦
            ∑ x ∈ setOfBits j bs, matDist q.1 x.1 (q.2.1 + f))).length
        ≤ 2 * (L_sz q) ^ 2 + 1 + 3 * (L_sz q) ^ 2 := by
          have : (setOfBits j bs).card ≤ (L_sz q) ^ 2 := hcard.trans (hjL.trans hL_sq)
          exact Nat.add_le_add (by omega) hlist'
      _ ≤ 8 * (L_sz q) ^ 2 := by omega
  have hfac_bound : ∀ (q : List (List ℕ) × ℕ × ℕ) (j : ℕ),
      (encList encNat (facRowOf q.1 q.2.1 q.2.2 j)).length ≤ 3 * (L_sz q) ^ 2 := by
    intro q j
    have hle := length_encList_le_of_forall encNat (facRowOf q.1 q.2.1 q.2.2 j)
      (encList (encList encNat) q.1).length fun v hv ↦ by
        obtain ⟨f, _, rfl⟩ := mem_facRowOf_iff.mp hv
        rw [matDist_eq_getD]
        by_cases hi : j < q.1.length
        · rw [List.getD_eq_getElem _ _ hi]
          by_cases hf : q.2.1 + f < q.1[j].length
          · rw [List.getD_eq_getElem _ _ hf]
            exact (length_le_encList_of_mem encNat (List.getElem_mem hf)).trans
              (length_le_encList_of_mem (encList encNat) (List.getElem_mem hi))
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hf)]; simp
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), List.getD_nil]; simp
    rw [length_facRowOf] at hle
    have hL1 : 1 ≤ L_sz q := by simp [L_sz]
    have hq22 : q.2.2 ≤ L_sz q := by simp [L_sz]; omega
    have hDle : (encList (encList encNat) q.1).length ≤ L_sz q := by simp [L_sz]; omega
    calc (encList encNat (facRowOf q.1 q.2.1 q.2.2 j)).length
        ≤ q.2.2 * (2 * (encList (encList encNat) q.1).length + 1) := hle
      _ ≤ L_sz q * (3 * L_sz q) := Nat.mul_le_mul hq22 (by omega)
      _ = 3 * (L_sz q) ^ 2 := by ring
  let e_it := max dr (2 * dm + 2) + 4
  let B_it (q : List (List ℕ) × ℕ × ℕ) : ℕ :=
    (cr + 120) * 14 ^ e_it * (2 ^ q.2.1 * (L_sz q) ^ e_it)
  have hinit_poly : ComputableInPolyTime
      (fun q : List (List ℕ) × ℕ × ℕ ↦ (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)]))
      encParam encStepSt :=
    (id'.prod (const 0)).prod
      (cons' ((const 0).prod (replicate ((snd _ _).comp (snd _ _)) (const 0))) (const []))
  obtain ⟨Ti, Si, hTi, hSi, hinit_inO⟩ := hinit_poly.exists_computableInO
  obtain ⟨ci, di, hcdi⟩ := (hTi.add hSi).exists_le
  obtain ⟨Tn, Sn, hTn, hSn, hn_inO⟩ :=
    (unary_to_binary.comp ((fst encUnary encUnary).comp (snd _ _))).exists_computableInO
  obtain ⟨cn, dn, hcdn⟩ := (hTn.add hSn).exists_le
  have hst_len : ∀ q j, j ≤ q.2.1 →
      (encStepSt (buildAccStep^[j]
        (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)]))).length ≤
        48 * (2 ^ q.2.1 * (L_sz q) ^ 2) := by
    intro q j hj
    obtain ⟨h1, h2⟩ := buildAccStep_invariant q.1 q.2.1 q.2.2 j hj
    have hl := length_encList_le_of_forall encAccCell _ (8 * (L_sz q) ^ 2) (hcell_bound q j hj)
    rw [h2, length_tabulateLSB] at hl
    have hl' := hl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj))
    rw [show encStepSt = encPair (encPair encParam encUnary) (encList encAccCell) from rfl,
      length_encPair, h1, h2, length_encPair,
      show encParam = encPair (encList (encList encNat)) (encPair encUnary encUnary) from rfl,
      length_encPair, length_encPair, encUnary_apply, encUnary_apply, encUnary_apply,
      List.length_replicate, List.length_replicate, List.length_replicate]
    have hL1 : 1 ≤ (L_sz q) ^ 2 := Nat.one_le_pow _ _ (by simp [L_sz])
    have h2pos : 1 ≤ 2 ^ q.2.1 := Nat.one_le_two_pow
    have hlin : (encList (encList encNat) q.1).length + q.2.1 + q.2.2 + j ≤ 2 * (L_sz q) ^ 2 := by
      have : L_sz q ≤ (L_sz q) ^ 2 := Nat.le_self_pow two_ne_zero _
      simp only [L_sz] at this ⊢; omega
    have hhl : 2 ^ q.2.1 * (2 * (8 * (L_sz q) ^ 2) + 1) ≤ 17 * (2 ^ q.2.1 * (L_sz q) ^ 2) := by
      calc 2 ^ q.2.1 * (2 * (8 * (L_sz q) ^ 2) + 1)
          ≤ 2 ^ q.2.1 * (17 * (L_sz q) ^ 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 17 * (2 ^ q.2.1 * (L_sz q) ^ 2) := by ring
    have hP : (L_sz q) ^ 2 ≤ 2 ^ q.2.1 * (L_sz q) ^ 2 := Nat.le_mul_of_pos_left _ h2pos
    dsimp only
    omega
  have hround : ∀ q j, j ≤ q.2.1 →
      let st := buildAccStep^[j] (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)])
      Tr st.1 + Sr st.1 + (encStepSt st).length +
        ((encList encNat (facRowOf st.1.1.1 st.1.1.2.1 st.1.1.2.2 st.1.2)).length +
          (encList encAccCell st.2).length +
          (st.2.length + 1) *
            ((encList encNat (facRowOf st.1.1.1 st.1.1.2.1 st.1.1.2.2 st.1.2)).length +
              listMax (fun a ↦ (encAccCell a).length) st.2 + 1) ^ dm) ≤ B_it q := by
    intro q j hj
    obtain ⟨h1, h2⟩ := buildAccStep_invariant q.1 q.2.1 q.2.2 j hj
    have hLge : 1 ≤ L_sz q := by simp [L_sz]
    have h2pos : 1 ≤ 2 ^ q.2.1 := Nat.one_le_two_pow
    have h14pos : 1 ≤ 14 ^ e_it := Nat.one_le_pow _ _ (by decide)
    have hL2_le : (L_sz q) ^ 2 ≤ (L_sz q) ^ e_it :=
      Nat.pow_le_pow_right hLge (by omega)
    set P := 14 ^ e_it * (2 ^ q.2.1 * (L_sz q) ^ e_it)
    have hP2 : 2 ^ q.2.1 * (L_sz q) ^ 2 ≤ P := by
      calc 2 ^ q.2.1 * (L_sz q) ^ 2 ≤ 2 ^ q.2.1 * (L_sz q) ^ e_it := Nat.mul_le_mul_left _ hL2_le
        _ ≤ P := Nat.le_mul_of_pos_left _ h14pos
    have hP3 : 14 ^ e_it * (L_sz q) ^ e_it ≤ P :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h2pos)
    have hTr_le : Tr ((q.1, q.2.1, q.2.2), j) + Sr ((q.1, q.2.1, q.2.2), j) ≤ cr * P := by
      have hlen : (encPair encParam encUnary ((q.1, q.2.1, q.2.2), j)).length + 1 ≤
          14 * L_sz q := by
        simp only [encParam, length_encPair, encUnary_apply, List.length_replicate, L_sz]; omega
      have h1' := (hcdr ((q.1, q.2.1, q.2.2), j)).trans (Nat.mul_le_mul_left cr
        ((Nat.pow_le_pow_left hlen dr).trans
          (Nat.pow_le_pow_right (by simp [L_sz]) (show dr ≤ e_it by omega))))
      rw [mul_pow] at h1'
      exact h1'.trans (Nat.mul_le_mul_left cr hP3)
    have hst : (encStepSt (buildAccStep^[j]
        (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)]))).length ≤ 48 * P :=
      (hst_len q j hj).trans (Nat.mul_le_mul_left 48 hP2)
    have hfac : (encList encNat (facRowOf q.1 q.2.1 q.2.2 j)).length ≤ 3 * P :=
      (hfac_bound q j).trans (Nat.mul_le_mul_left 3 ((Nat.le_mul_of_pos_left _ h2pos).trans hP2))
    have hlm : listMax (fun a ↦ (encAccCell a).length)
        (buildAccStep^[j] (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)])).2 ≤
        8 * (L_sz q) ^ 2 := listMax_le (hcell_bound q j hj)
    have hlen2 : (buildAccStep^[j] (((q.1, q.2.1, q.2.2), 0),
        [(0, List.replicate q.2.2 0)])).2.length = 2 ^ j := by rw [h2, length_tabulateLSB]
    have h2j : 2 ^ j ≤ 2 ^ q.2.1 := Nat.pow_le_pow_right (by decide) hj
    have hbase : (encList encNat (facRowOf q.1 q.2.1 q.2.2 j)).length +
        listMax (fun a ↦ (encAccCell a).length)
          (buildAccStep^[j] (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)])).2 + 1 ≤
        12 * (L_sz q) ^ 2 := by
      have hf0 := hfac_bound q j
      have : 1 ≤ (L_sz q) ^ 2 := Nat.one_le_pow _ _ hLge
      omega
    have hpow_dm : ((encList encNat (facRowOf q.1 q.2.1 q.2.2 j)).length +
        listMax (fun a ↦ (encAccCell a).length)
          (buildAccStep^[j] (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)])).2 + 1) ^ dm ≤
        14 ^ e_it * (L_sz q) ^ e_it := by
      have hp1 := Nat.pow_le_pow_left hbase dm; rw [mul_pow, ← pow_mul] at hp1
      exact hp1.trans (Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by decide : 12 ≤ 14) dm).trans
          (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right hLge (by omega)))
    have hdm_term : (2 ^ j + 1) * ((encList encNat (facRowOf q.1 q.2.1 q.2.2 j)).length +
        listMax (fun a ↦ (encAccCell a).length)
          (buildAccStep^[j] (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)])).2 + 1) ^ dm ≤
        2 * P := by
      calc _ ≤ (2 * 2 ^ q.2.1) * (14 ^ e_it * (L_sz q) ^ e_it) :=
            Nat.mul_le_mul (by omega) hpow_dm
        _ = 2 * P := by dsimp [P]; ring
    have hlist_le_st : (encList encAccCell (buildAccStep^[j]
        (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)])).2).length ≤ 48 * P := by
      have hsub : (encList encAccCell (buildAccStep^[j]
          (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)])).2).length ≤
          (encStepSt (buildAccStep^[j]
            (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)]))).length := by
        rw [show encStepSt = encPair (encPair encParam encUnary) (encList encAccCell) from rfl,
          length_encPair]
        omega
      exact hsub.trans hst
    have hBit : B_it q = (cr + 120) * P := by dsimp [B_it, P]; ring
    have hsum : cr * P + 48 * P + (3 * P + 48 * P + 2 * P) ≤ (cr + 120) * P := by
      have h101 : cr * P + 48 * P + (3 * P + 48 * P + 2 * P) = (cr + 101) * P := by ring
      rw [h101]; exact Nat.mul_le_mul_right P (by omega)
    simp only [h1, hlen2, hBit]
    omega
  have hit := ComputableInO.iterate (encIn := encParam) (encB := encStepSt)
    hn_inO hinit_inO hstep_raw (R := B_it) (Q := B_it) (B := B_it) hround hround fun q j hj ↦ by
      have hst := hst_len q j hj
      have hLge : 1 ≤ L_sz q := by simp [L_sz]
      have hL2_le : (L_sz q) ^ 2 ≤ (L_sz q) ^ e_it :=
        Nat.pow_le_pow_right hLge (by omega)
      have h14pos : 1 ≤ 14 ^ e_it := Nat.one_le_pow _ _ (by decide)
      calc (encStepSt _).length ≤ 48 * (2 ^ q.2.1 * (L_sz q) ^ 2) := hst
        _ ≤ 48 * (2 ^ q.2.1 * (L_sz q) ^ e_it) :=
            Nat.mul_le_mul_left 48 (Nat.mul_le_mul_left _ hL2_le)
        _ ≤ 48 * (14 ^ e_it * (2 ^ q.2.1 * (L_sz q) ^ e_it)) :=
            Nat.mul_le_mul_left 48 (Nat.le_mul_of_pos_left _ h14pos)
        _ = 48 * 14 ^ e_it * (2 ^ q.2.1 * (L_sz q) ^ e_it) := by ring
        _ ≤ B_it q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hfin_fn : ComputableInPolyTime (fun p : Unit × AccCell ↦
      let c := minNatList p.2.2; (p.2.1, c, c)) (encPair encUnit encAccCell) encDPCell := by
    have hc : ComputableInPolyTime (fun p : Unit × AccCell ↦ minNatList p.2.2)
        (encPair encUnit encAccCell) (encOption encNat) :=
      computableInPolyTime_minNatList.comp
        ((snd encUnary (encList encNat)).comp (snd encUnit encAccCell))
    exact ((fst encUnary (encList encNat)).comp (snd encUnit encAccCell)).prod (hc.prod hc)
  obtain ⟨df, hfin_map⟩ := computableInO_streamMap hfin_fn
  have hcomp := hfin_map.comp ((ComputableInO.const ()).prod
    ((ComputableInO.snd (encPair encParam encUnary) (encList encAccCell)).comp_linear hit))
  let e_tot := max (max (e_it + 2) (max di dn + 2)) (2 * df + 4)
  let K_tot := (cn + ci + 1) * 10 ^ max di dn + 4 * (cr + 120) * 14 ^ e_it + 64 * 10 ^ df + 80
  have hbounds : ∀ q : List (List ℕ) × ℕ × ℕ,
      let P := 2 ^ q.2.1 * (L_sz q) ^ e_tot
      let stN := buildAccStep^[q.2.1] (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)])
      Tn q + Sn q ≤ cn * 10 ^ max di dn * P ∧
      Ti q + Si q ≤ ci * 10 ^ max di dn * P ∧
      (q.2.1 + 1) * B_it q ≤ (cr + 120) * 14 ^ e_it * P ∧
      B_it q ≤ (cr + 120) * 14 ^ e_it * P ∧
      (q.2.1 + 1) * ((encNat q.2.1).length + 1) ^ 2 ≤ 4 * P ∧
      (encNat q.2.1).length ≤ P ∧
      (encParam q).length ≤ 10 * P ∧
      (encList encAccCell stN.2).length ≤ 48 * P ∧
      (stN.2.length + 1) * (0 + listMax (fun a ↦ (encAccCell a).length) stN.2 + 1) ^ df ≤
        2 * (10 ^ df * P) ∧
      1 ≤ P := by
    intro q
    set P := 2 ^ q.2.1 * (L_sz q) ^ e_tot
    set stN := buildAccStep^[q.2.1] (((q.1, q.2.1, q.2.2), 0), [(0, List.replicate q.2.2 0)])
    have hLge : 1 ≤ L_sz q := by simp [L_sz]
    have h2pos : 1 ≤ 2 ^ q.2.1 := Nat.one_le_two_pow
    have hPe : 1 ≤ (L_sz q) ^ e_tot := Nat.one_le_pow _ _ hLge
    have hP1 : 1 ≤ P := Nat.mul_pos h2pos hPe
    have hLP : (L_sz q) ^ e_tot ≤ P := Nat.le_mul_of_pos_left _ h2pos
    have hL_le_P : L_sz q ≤ P := (Nat.le_self_pow (by omega) _).trans hLP
    have hparam_le : (encParam q).length + 1 ≤ 10 * L_sz q := by
      simp only [encParam, length_encPair, encUnary_apply, List.length_replicate, L_sz]; omega
    have hparam_P : (encParam q).length ≤ 10 * P := by
      have : 10 * L_sz q ≤ 10 * P := Nat.mul_le_mul_left 10 hL_le_P; omega
    have hTnSn : Tn q + Sn q ≤ cn * 10 ^ max di dn * P := by
      have hpow : ((encParam q).length + 1) ^ dn ≤ 10 ^ max di dn * (L_sz q) ^ e_tot := by
        have h1 := (Nat.pow_le_pow_left hparam_le dn).trans
          (Nat.pow_le_pow_right (by omega) (le_max_right di dn))
        rw [mul_pow] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLge (by omega)))
      calc Tn q + Sn q ≤ cn * ((encParam q).length + 1) ^ dn := hcdn q
        _ ≤ cn * (10 ^ max di dn * (L_sz q) ^ e_tot) := Nat.mul_le_mul_left cn hpow
        _ = cn * 10 ^ max di dn * (L_sz q) ^ e_tot := by ring
        _ ≤ cn * 10 ^ max di dn * P := Nat.mul_le_mul_left _ hLP
    have hTiSi : Ti q + Si q ≤ ci * 10 ^ max di dn * P := by
      have hpow : ((encParam q).length + 1) ^ di ≤ 10 ^ max di dn * (L_sz q) ^ e_tot := by
        have h1 := (Nat.pow_le_pow_left hparam_le di).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left di dn))
        rw [mul_pow] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLge (by omega)))
      calc Ti q + Si q ≤ ci * ((encParam q).length + 1) ^ di := hcdi q
        _ ≤ ci * (10 ^ max di dn * (L_sz q) ^ e_tot) := Nat.mul_le_mul_left ci hpow
        _ = ci * 10 ^ max di dn * (L_sz q) ^ e_tot := by ring
        _ ≤ ci * 10 ^ max di dn * P := Nat.mul_le_mul_left _ hLP
    have hsz_q : (encNat q.2.1).length ≤ L_sz q := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have : q.2.1.size ≤ q.2.1 := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [L_sz]; omega
    have hq21_le : q.2.1 + 1 ≤ L_sz q := by simp [L_sz]; omega
    have hBit_mul : (q.2.1 + 1) * B_it q ≤ (cr + 120) * 14 ^ e_it * P := by
      simp only [B_it]
      have hpow : L_sz q * (L_sz q) ^ e_it ≤ (L_sz q) ^ e_tot := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right hLge (by omega)
      calc (q.2.1 + 1) * ((cr + 120) * 14 ^ e_it * (2 ^ q.2.1 * (L_sz q) ^ e_it))
          ≤ L_sz q * ((cr + 120) * 14 ^ e_it * (2 ^ q.2.1 * (L_sz q) ^ e_it)) :=
            Nat.mul_le_mul_right _ hq21_le
        _ = (cr + 120) * 14 ^ e_it * (2 ^ q.2.1 * (L_sz q * (L_sz q) ^ e_it)) := by ring
        _ ≤ (cr + 120) * 14 ^ e_it * P :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
    have hBit_le : B_it q ≤ (cr + 120) * 14 ^ e_it * P :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hBit_mul
    have hnat_sq : (q.2.1 + 1) * ((encNat q.2.1).length + 1) ^ 2 ≤ 4 * P := by
      have h2 : ((encNat q.2.1).length + 1) ^ 2 ≤ 4 * (L_sz q) ^ 2 := by
        calc ((encNat q.2.1).length + 1) ^ 2 ≤ (2 * L_sz q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * (L_sz q) ^ 2 := by ring
      have h3 : (L_sz q) ^ 3 ≤ (L_sz q) ^ e_tot :=
        Nat.pow_le_pow_right hLge (by omega)
      calc (q.2.1 + 1) * ((encNat q.2.1).length + 1) ^ 2
          ≤ L_sz q * (4 * (L_sz q) ^ 2) := Nat.mul_le_mul hq21_le h2
        _ = 4 * (L_sz q) ^ 3 := by ring
        _ ≤ 4 * P := Nat.mul_le_mul_left 4 (h3.trans hLP)
    have hlist_le : (encList encAccCell stN.2).length ≤ 48 * P := by
      have hle_st : (encList encAccCell stN.2).length ≤ (encStepSt stN).length := by
        rw [show encStepSt = encPair (encPair encParam encUnary) (encList encAccCell) from rfl,
          length_encPair]; omega
      exact hle_st.trans ((hst_len q q.2.1 le_rfl).trans (Nat.mul_le_mul_left 48
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLge (by omega)))))
    have hlen_n : stN.2.length = 2 ^ q.2.1 := by
      rw [(buildAccStep_invariant q.1 q.2.1 q.2.2 q.2.1 le_rfl).2, length_tabulateLSB]
    have hlm_n : listMax (fun a ↦ (encAccCell a).length) stN.2 ≤ 8 * (L_sz q) ^ 2 :=
      listMax_le (hcell_bound q q.2.1 le_rfl)
    have hmap_term : (stN.2.length + 1) *
        (0 + listMax (fun a ↦ (encAccCell a).length) stN.2 + 1) ^ df ≤ 2 * (10 ^ df * P) := by
      have hb : 0 + listMax (fun a ↦ (encAccCell a).length) stN.2 + 1 ≤ 10 * (L_sz q) ^ 2 := by
        have : 1 ≤ (L_sz q) ^ 2 := Nat.one_le_pow _ _ hLge; omega
      have hpow : (10 * (L_sz q) ^ 2) ^ df ≤ 10 ^ df * (L_sz q) ^ e_tot := by
        rw [mul_pow, ← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLge (by omega))
      rw [hlen_n]
      calc (2 ^ q.2.1 + 1) * _ ≤ (2 * 2 ^ q.2.1) * (10 ^ df * (L_sz q) ^ e_tot) :=
            Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left hb df).trans hpow)
        _ = 2 * (10 ^ df * P) := by dsimp [P]; ring
    exact ⟨hTnSn, hTiSi, hBit_mul, hBit_le, hnat_sq, hsz_q.trans hL_le_P, hparam_P,
      hlist_le, hmap_term, hP1⟩
  refine ⟨e_tot, (hcomp.mono (4 * K_tot + 4) (fun q ↦ ?_) (fun q ↦ ?_)).of_enc_eq fun _ ↦ rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, _, hp, h7, h8, h9⟩ := hbounds q
    set P := 2 ^ q.2.1 * (L_sz q) ^ e_tot
    have hK0 : (4 * K_tot + 4) * P =
        4 * (cn * 10 ^ max di dn * P) + 4 * (ci * 10 ^ max di dn * P) +
        4 * (10 ^ max di dn * P) + 16 * ((cr + 120) * 14 ^ e_it * P) +
        256 * (10 ^ df * P) + 324 * P := by dsimp [K_tot]; ring
    simp only [Function.comp_apply, encUnit_apply, List.length_nil, mul_add] at h8 ⊢
    rw [hK0]; omega
  · obtain ⟨h1, h2, _, h4, _, h6, hp, h7, h8, h9⟩ := hbounds q
    set P := 2 ^ q.2.1 * (L_sz q) ^ e_tot
    have hK : (4 * K_tot + 4) * (P + 1) = (4 * K_tot + 4) * P + (4 * K_tot + 4) := by ring
    have hK0 : (4 * K_tot + 4) * P =
        4 * (cn * 10 ^ max di dn * P) + 4 * (ci * 10 ^ max di dn * P) +
        4 * (10 ^ max di dn * P) + 16 * ((cr + 120) * 14 ^ e_it * P) +
        256 * (10 ^ df * P) + 324 * P := by dsimp [K_tot]; ring
    simp only [Function.comp_apply, encUnit_apply, List.length_nil] at h8 ⊢
    rw [hK, hK0]; omega

/-- Multi-tape TM `O(|L| + (|L| + 1) · poly(n, M, maxCell))` certificate for one `convStage`. -/
theorem computableInO_convStage :
    ∃ e : ℕ, ComputableInO convStage
      (encPair (encPair encUnary encUnary) (encList encDPCell))
      (encPair (encPair encUnary encUnary) (encList encDPCell))
      (fun p ↦ (encList encDPCell p.2).length +
        (p.2.length + 1) *
          (p.1.1 + p.1.2 + listMax (fun c ↦ (encDPCell c).length) p.2 + 1) ^ e)
      (fun p ↦ (encList encDPCell p.2).length +
        (p.2.length + 1) *
          (p.1.1 + p.1.2 + listMax (fun c ↦ (encDPCell c).length) p.2 + 1) ^ e) := by
  let encNM := encPair encUnary encUnary
  let encIn := encPair encNM (encList encDPCell)
  obtain ⟨d_emb, hemb⟩ := computableInO_streamMap computableInPolyTime_embedCell
  obtain ⟨d_mul, hmul⟩ := computableInO_streamMap computableInPolyTime_mulCell
  obtain ⟨d_rd, hrd⟩ := computableInO_streamMap computableInPolyTime_readoutCell
  obtain ⟨Tu, Su, hTu, hSu, hu⟩ := unary_to_binary.exists_computableInO
  obtain ⟨cu, du, hcdu⟩ := (hTu.add hSu).exists_le
  have hn_inO : ComputableInO (fun p : (ℕ × ℕ) × List DPCell ↦ p.1.1) encIn encNat
      (fun p ↦ (encIn p).length + Tu p.1.1) (fun p ↦ (encIn p).length + Su p.1.1) := by
    have hcomp := hu.comp ((ComputableInO.fst encUnary encUnary).comp_linear
      (ComputableInO.fst encNM (encList encDPCell)))
    refine hcomp.mono 2 (fun p ↦ ?_) (fun p ↦ ?_)
    all_goals
      dsimp only [Function.comp_apply]
      change (encIn p).length + _ ≤ _
      omega
  let S (p : (ℕ × ℕ) × List DPCell) : ℕ :=
    p.1.1 + p.1.2 + listMax (fun c ↦ (encDPCell c).length) p.2 + 1
  have hzeta_inv : ∀ (p : (ℕ × ℕ) × List DPCell) (i : ℕ), i ≤ p.1.1 →
      ∀ c ∈ (passStep zetaCombine)^[i] (p.2.map fun c ↦ embedCell (p.1, c)),
        (encPair encUnary (encOption encNat) c.1).length ≤ S p ∧
        GridBound p.1.1 p.1.2 (1 + i) c.2.1 ∧ GridBound p.1.1 p.1.2 (1 + i) c.2.2 := by
    intro p i hi
    induction i with
    | zero =>
      intro c hc; simp only [Function.iterate_zero_apply, List.mem_map] at hc
      obtain ⟨dp, hdp, rfl⟩ := hc
      have hdp_len := le_listMax (f := fun c ↦ (encDPCell c).length) hdp
      refine ⟨?_, gridBound_embedOne p.1.1 p.1.2 _ _, gridBound_embedOne p.1.1 p.1.2 _ _⟩
      rw [embedCell_fst, length_encPair, encUnary_apply, List.length_replicate]
      rw [length_encDPCell] at hdp_len
      dsimp only [S]; omega
    | succ i ih =>
      intro c hc; rw [Function.iterate_succ_apply'] at hc
      rcases mem_passStep zetaCombine _ hc with h1 | ⟨a, ha, b, hb, rfl⟩
      · obtain ⟨hm, hb1, hb2⟩ := ih (by omega) c h1
        exact ⟨hm, ⟨hb1.1, fun r hr z hz ↦ (hb1.2 r hr z hz).trans (Nat.le_succ _)⟩,
          ⟨hb2.1, fun r hr z hz ↦ (hb2.2 r hr z hz).trans (Nat.le_succ _)⟩⟩
      · obtain ⟨_, ha1, ha2⟩ := ih (by omega) a ha
        obtain ⟨hm, hb1, hb2⟩ := ih (by omega) b hb
        exact ⟨hm, gridBound_gridAdd ha1 hb1, gridBound_gridAdd ha2 hb2⟩
  have hzcell_len : ∀ p i, i ≤ p.1.1 →
      ∀ c ∈ (passStep zetaCombine)^[i] (p.2.map fun c ↦ embedCell (p.1, c)),
        (encZetaCell c).length ≤ 64 * (S p) ^ 3 := by
    intro p i hi c hc
    obtain ⟨hm, hb1, hb2⟩ := hzeta_inv p i hi c hc
    have h1 := length_encPolyGrid_of_gridBound hb1
    have h2 := length_encPolyGrid_of_gridBound hb2
    have hS1 : 1 ≤ S p := by simp [S]
    have hp1 : p.1.1 + 1 ≤ S p := by simp [S]; omega
    have hp2 : p.1.2 + 1 ≤ S p := by simp [S]; omega
    have hki : 1 + i + 1 ≤ 2 * S p := by simp [S]; omega
    have hmid : (p.1.2 + 1) * (2 * (1 + i + 1) + 1) ≤ 5 * (S p) ^ 2 := by
      calc _ ≤ S p * (5 * S p) := Nat.mul_le_mul hp2 (by omega)
        _ = 5 * (S p) ^ 2 := by ring
    have hg : (p.1.1 + 1) * (2 * ((p.1.2 + 1) * (2 * (1 + i + 1) + 1)) + 1) ≤ 11 * (S p) ^ 3 := by
      have hsq : 1 ≤ (S p) ^ 2 := Nat.one_le_pow _ _ hS1
      calc _ ≤ S p * (11 * (S p) ^ 2) := Nat.mul_le_mul hp1 (by omega)
        _ = 11 * (S p) ^ 3 := by ring
    have hS3 : S p ≤ (S p) ^ 3 := Nat.le_self_pow (by decide) _
    have h1' : (encPolyGrid c.2.1).length ≤ 11 * (S p) ^ 3 := h1.trans hg
    have h2' : (encPolyGrid c.2.2).length ≤ 11 * (S p) ^ 3 := h2.trans hg
    rw [length_encZetaCell]
    omega
  obtain ⟨dz, hzeta_it⟩ := computableInO_iterate_passStep (encIn := encIn) (encA := encZetaCell)
    hn_inO (hemb.comp ((ComputableInO.fst encNM (encList encDPCell)).prod
      (ComputableInO.snd encNM (encList encDPCell))))
    computableInPolyTime_zetaCombine (C := fun p ↦ 64 * (S p) ^ 3) hzcell_len
  let zN_fn (p : (ℕ × ℕ) × List DPCell) : List ZetaCell :=
    (passStep zetaCombine)^[p.1.1] (p.2.map fun c ↦ embedCell (p.1, c))
  have hmul_comp := hmul.comp ((ComputableInO.fst encNM (encList encDPCell)).prod hzeta_it)
  let m0_fn (p : (ℕ × ℕ) × List DPCell) : List MobiusCell :=
    (zN_fn p).map fun c ↦ mulCell (p.1, c)
  have hmob_inv : ∀ p i, i ≤ p.1.1 →
      ∀ c ∈ (passStep mobiusCombine)^[i] (m0_fn p),
        (encPair encUnary (encOption encNat) c.1).length ≤ S p ∧
        GridBound p.1.1 p.1.2 (3 * p.1.1 + p.1.2 + 4 + i) c.2 := by
    intro p i hi
    induction i with
    | zero =>
      intro c hc; simp only [Function.iterate_zero_apply, m0_fn, List.mem_map] at hc
      obtain ⟨z, hz, rfl⟩ := hc
      obtain ⟨hm, hb1, hb2⟩ := hzeta_inv p p.1.1 le_rfl z hz
      have hgm := gridBound_mulCell hb1 hb2
      exact ⟨hm, ⟨hgm.1, fun row hr v hv ↦ (hgm.2 row hr v hv).trans (by omega)⟩⟩
    | succ i ih =>
      intro c hc; rw [Function.iterate_succ_apply'] at hc
      rcases mem_passStep mobiusCombine _ hc with h1 | ⟨a, ha, b, hb, rfl⟩
      · obtain ⟨hm, hb1⟩ := ih (by omega) c h1
        exact ⟨hm, ⟨hb1.1, fun r hr z hz ↦ (hb1.2 r hr z hz).trans (by omega)⟩⟩
      · obtain ⟨_, ha1⟩ := ih (by omega) a ha
        obtain ⟨hm, hb1⟩ := ih (by omega) b hb
        exact ⟨hm, by
          have hsub := gridBound_gridSub hb1 ha1
          exact ⟨hsub.1, fun row hr z hz ↦ (hsub.2 row hr z hz).trans (by omega)⟩⟩
  have hmcell_len : ∀ p i, i ≤ p.1.1 →
      ∀ c ∈ (passStep mobiusCombine)^[i] (m0_fn p),
        (encMobiusCell c).length ≤ 128 * (S p) ^ 3 := by
    intro p i hi c hc
    obtain ⟨hm, hb⟩ := hmob_inv p i hi c hc
    have h1 := length_encPolyGrid_of_gridBound hb
    have hS1 : 1 ≤ S p := by simp [S]
    have hp1 : p.1.1 + 1 ≤ S p := by simp [S]; omega
    have hp2 : p.1.2 + 1 ≤ S p := by simp [S]; omega
    have hk : 3 * p.1.1 + p.1.2 + 4 + i + 1 ≤ 8 * S p := by simp [S]; omega
    have h1b : (p.1.2 + 1) * (2 * (3 * p.1.1 + p.1.2 + 4 + i + 1) + 1) ≤ 17 * (S p) ^ 2 := by
      calc _ ≤ S p * (17 * S p) := Nat.mul_le_mul hp2 (by omega)
        _ = 17 * (S p) ^ 2 := by ring
    have hg : (encPolyGrid c.2).length ≤ 35 * (S p) ^ 3 := by
      have hsq : 1 ≤ (S p) ^ 2 := Nat.one_le_pow _ _ hS1
      exact h1.trans (by
        calc _ ≤ S p * (35 * (S p) ^ 2) := Nat.mul_le_mul hp1 (by omega)
          _ = 35 * (S p) ^ 3 := by ring)
    have hS3 : S p ≤ (S p) ^ 3 := Nat.le_self_pow (by decide) _
    rw [length_encMobiusCell]
    omega
  obtain ⟨dm, hmob_it⟩ := computableInO_iterate_passStep (encIn := encIn) (encA := encMobiusCell)
    hn_inO hmul_comp computableInPolyTime_mobiusCombine (C := fun p ↦ 128 * (S p) ^ 3) hmcell_len
  have hM_inO : ComputableInO (fun p : (ℕ × ℕ) × List DPCell ↦ p.1.2) encIn encUnary
      (fun p ↦ (encIn p).length) (fun p ↦ (encIn p).length) :=
    (ComputableInO.snd encUnary encUnary).comp_linear (ComputableInO.fst encNM (encList encDPCell))
  have hfull := (ComputableInO.fst encNM (encList encDPCell)).prod
    (hrd.comp (hM_inO.prod hmob_it))
  have hlen_zN : ∀ p, (zN_fn p).length ≤ p.2.length := by
    intro p
    have hlen_it : ∀ k, ((passStep zetaCombine)^[k] (p.2.map fun c ↦ embedCell (p.1, c))).length ≤
        p.2.length := by
      intro k; induction k with | zero => simp | succ k ih =>
        rw [Function.iterate_succ_apply']; exact (length_passStep_le _ _).trans ih
    exact hlen_it p.1.1
  have hlen_mN : ∀ p, ((passStep mobiusCombine)^[p.1.1] (m0_fn p)).length ≤ p.2.length := by
    intro p
    have hlen_it : ∀ k, ((passStep mobiusCombine)^[k] (m0_fn p)).length ≤ p.2.length := by
      intro k; induction k with | zero => simp [m0_fn, hlen_zN] | succ k ih =>
        rw [Function.iterate_succ_apply']; exact (length_passStep_le _ _).trans ih
    exact hlen_it p.1.1
  let e := max (max (3 * dz + 4) (3 * dm + 4))
    (max (3 * d_mul + 4) (max (3 * d_rd + 4) (max d_emb du + 4)))
  let K := 16 * (cu + 65 ^ dz + 129 ^ dm + 70 ^ d_mul + 132 ^ d_rd + 5 ^ d_emb + 512)
  have hbounds : ∀ p : (ℕ × ℕ) × List DPCell,
      let P := (p.2.length + 1) * (S p) ^ e
      let E := (encList encDPCell p.2).length
      (encNM p.1).length ≤ 3 * P ∧
      (encUnary p.1.2).length ≤ P ∧
      (encNat p.1.1).length ≤ P ∧
      (encIn p).length ≤ E + 7 * P ∧
      Tu p.1.1 + Su p.1.1 ≤ cu * P ∧
      (p.2.length + 1) *
        ((encNM p.1).length + listMax (fun c ↦ (encDPCell c).length) p.2 + 1) ^ d_emb ≤
        5 ^ d_emb * P ∧
      (p.1.1 + 1) * (((p.2.map fun c ↦ embedCell (p.1, c)).length + 1) *
        (64 * (S p) ^ 3 + 1) ^ dz + ((encNat p.1.1).length + 1) ^ 2) ≤ 65 ^ dz * P + 4 * P ∧
      ((p.2.map fun c ↦ embedCell (p.1, c)).length + 1) * (64 * (S p) ^ 3 + 1) ^ dz ≤
        65 ^ dz * P ∧
      (encList encZetaCell (zN_fn p)).length ≤ 129 * P ∧
      ((zN_fn p).length + 1) *
        ((encNM p.1).length + listMax (fun c ↦ (encZetaCell c).length) (zN_fn p) + 1) ^ d_mul ≤
        70 ^ d_mul * P ∧
      (p.1.1 + 1) * (((m0_fn p).length + 1) * (128 * (S p) ^ 3 + 1) ^ dm +
        ((encNat p.1.1).length + 1) ^ 2) ≤ 129 ^ dm * P + 4 * P ∧
      ((m0_fn p).length + 1) * (128 * (S p) ^ 3 + 1) ^ dm ≤ 129 ^ dm * P ∧
      (encList encMobiusCell ((passStep mobiusCombine)^[p.1.1] (m0_fn p))).length ≤ 257 * P ∧
      (((passStep mobiusCombine)^[p.1.1] (m0_fn p)).length + 1) *
        ((encUnary p.1.2).length +
          listMax (fun c ↦ (encMobiusCell c).length)
            ((passStep mobiusCombine)^[p.1.1] (m0_fn p)) + 1) ^ d_rd ≤ 132 ^ d_rd * P := by
    intro p
    set P := (p.2.length + 1) * (S p) ^ e
    have hS1 : 1 ≤ S p := by simp [S]
    have hSe_le : (S p) ^ e ≤ P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hpow_S : ∀ k ≤ e, (S p) ^ k ≤ (S p) ^ e := fun k hk ↦ Nat.pow_le_pow_right hS1 hk
    have hS3_le : (S p) ^ 3 ≤ (S p) ^ e := hpow_S 3 (by dsimp [e]; omega)
    have hS_le_e : S p ≤ (S p) ^ e := Nat.le_self_pow (by dsimp [e]; omega) (S p)
    have hS_le_P : S p ≤ P := hS_le_e.trans hSe_le
    have hNM : (encNM p.1).length ≤ 3 * S p := by
      simp only [encNM, length_encPair, encUnary_apply, List.length_replicate, S]; omega
    have hU2 : (encUnary p.1.2).length ≤ S p := by
      simp only [encUnary_apply, List.length_replicate, S]; omega
    have hp1 : p.1.1 + 1 ≤ S p := by simp only [S]; omega
    have hnat1 : (encNat p.1.1).length ≤ S p := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have : p.1.1.size ≤ p.1.1 := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [S]; omega
    have hIn : (encIn p).length ≤ (encList encDPCell p.2).length + 7 * P := by
      dsimp only [encIn]; rw [length_encPair]; omega
    have hTuSu : Tu p.1.1 + Su p.1.1 ≤ cu * P := by
      have hlen : (encUnary p.1.1).length + 1 ≤ S p := by
        simp only [encUnary_apply, List.length_replicate, S]; omega
      exact (hcdu p.1.1).trans (Nat.mul_le_mul_left cu ((Nat.pow_le_pow_left hlen du).trans
        ((hpow_S du (by dsimp [e]; omega)).trans hSe_le)))
    have hemb_len_le : (p.2.length + 1) *
        ((encNM p.1).length + listMax (fun c ↦ (encDPCell c).length) p.2 + 1) ^ d_emb ≤
        5 ^ d_emb * P := by
      have hb : (encNM p.1).length + listMax (fun c ↦ (encDPCell c).length) p.2 + 1 ≤ 5 * S p := by
        simp only [S] at hNM ⊢; omega
      have hterm : ((encNM p.1).length + listMax (fun c ↦ (encDPCell c).length) p.2 + 1) ^ d_emb ≤
          5 ^ d_emb * (S p) ^ e :=
        (Nat.pow_le_pow_left hb d_emb).trans
          (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (hpow_S d_emb (by dsimp [e]; omega)))
      calc _ ≤ (p.2.length + 1) * (5 ^ d_emb * (S p) ^ e) := Nat.mul_le_mul_left _ hterm
        _ = 5 ^ d_emb * P := by dsimp [P]; ring
    have hz_pow : (64 * (S p) ^ 3 + 1) ^ dz ≤ 65 ^ dz * (S p) ^ (3 * dz) := by
      have h1 : 64 * (S p) ^ 3 + 1 ≤ 65 * (S p) ^ 3 := by
        have : 1 ≤ (S p) ^ 3 := Nat.one_le_pow _ _ hS1; omega
      exact (Nat.pow_le_pow_left h1 dz).trans_eq (by rw [mul_pow, ← pow_mul])
    have hnat_sq : (p.1.1 + 1) * ((encNat p.1.1).length + 1) ^ 2 ≤ 4 * P := by
      have hsq : ((encNat p.1.1).length + 1) ^ 2 ≤ 4 * (S p) ^ 2 := by
        calc _ ≤ (2 * S p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * (S p) ^ 2 := by ring
      calc _ ≤ S p * (4 * (S p) ^ 2) := Nat.mul_le_mul hp1 hsq
        _ = 4 * (S p) ^ 3 := by ring
        _ ≤ 4 * P := Nat.mul_le_mul_left 4 (hS3_le.trans hSe_le)
    have hz_term : (p.1.1 + 1) * (((p.2.map fun c ↦ embedCell (p.1, c)).length + 1) *
        (64 * (S p) ^ 3 + 1) ^ dz + ((encNat p.1.1).length + 1) ^ 2) ≤ 65 ^ dz * P + 4 * P := by
      simp only [List.length_map, mul_add]
      have h1 : (p.1.1 + 1) * ((p.2.length + 1) * (64 * (S p) ^ 3 + 1) ^ dz) ≤ 65 ^ dz * P := by
        calc _ ≤ S p * ((p.2.length + 1) * (65 ^ dz * (S p) ^ (3 * dz))) :=
              Nat.mul_le_mul hp1 (Nat.mul_le_mul_left _ hz_pow)
          _ = 65 ^ dz * ((p.2.length + 1) * (S p) ^ (3 * dz + 1)) := by rw [pow_succ']; ring
          _ ≤ 65 ^ dz * P := Nat.mul_le_mul_left _
              (Nat.mul_le_mul_left _ (hpow_S _ (by dsimp [e]; omega)))
      omega
    have hz_s : ((p.2.map fun c ↦ embedCell (p.1, c)).length + 1) * (64 * (S p) ^ 3 + 1) ^ dz ≤
        65 ^ dz * P := by
      simp only [List.length_map]
      calc _ ≤ (p.2.length + 1) * (65 ^ dz * (S p) ^ (3 * dz)) := Nat.mul_le_mul_left _ hz_pow
        _ ≤ (p.2.length + 1) * (65 ^ dz * (S p) ^ e) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpow_S _ (by dsimp [e]; omega)))
        _ = 65 ^ dz * P := by dsimp [P]; ring
    have hz_enc : (encList encZetaCell (zN_fn p)).length ≤ 129 * P := by
      have hl := length_encList_le_of_forall encZetaCell (zN_fn p) (64 * (S p) ^ 3)
        (hzcell_len p p.1.1 le_rfl)
      have h1 : 2 * (64 * (S p) ^ 3) + 1 ≤ 129 * (S p) ^ 3 := by
        have : 1 ≤ (S p) ^ 3 := Nat.one_le_pow _ _ hS1; omega
      calc _ ≤ (zN_fn p).length * (2 * (64 * (S p) ^ 3) + 1) := hl
        _ ≤ (p.2.length + 1) * (129 * (S p) ^ 3) :=
            Nat.mul_le_mul ((hlen_zN p).trans (Nat.le_succ _)) h1
        _ = 129 * ((p.2.length + 1) * (S p) ^ 3) := by ring
        _ ≤ 129 * P := Nat.mul_le_mul_left 129 (Nat.mul_le_mul_left _ hS3_le)
    have hmul_len_le : ((zN_fn p).length + 1) *
        ((encNM p.1).length + listMax (fun c ↦ (encZetaCell c).length) (zN_fn p) + 1) ^ d_mul ≤
        70 ^ d_mul * P := by
      have hlm : listMax (fun c ↦ (encZetaCell c).length) (zN_fn p) ≤ 64 * (S p) ^ 3 :=
        listMax_le (hzcell_len p p.1.1 le_rfl)
      have hb : (encNM p.1).length + listMax (fun c ↦ (encZetaCell c).length) (zN_fn p) + 1 ≤
          70 * (S p) ^ 3 := by
        have : S p ≤ (S p) ^ 3 := Nat.le_self_pow (by decide) _; omega
      have hpow : ((encNM p.1).length + listMax (fun c ↦ (encZetaCell c).length) (zN_fn p) + 1) ^
          d_mul ≤ 70 ^ d_mul * (S p) ^ e :=
        (Nat.pow_le_pow_left hb d_mul).trans
          (by rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_left _ (hpow_S _ (by dsimp [e]; omega)))
      calc _ ≤ (p.2.length + 1) * (70 ^ d_mul * (S p) ^ e) :=
            Nat.mul_le_mul (Nat.add_le_add_right (hlen_zN p) 1) hpow
        _ = 70 ^ d_mul * P := by dsimp [P]; ring
    have hm_pow : (128 * (S p) ^ 3 + 1) ^ dm ≤ 129 ^ dm * (S p) ^ (3 * dm) := by
      have h1 : 128 * (S p) ^ 3 + 1 ≤ 129 * (S p) ^ 3 := by
        have : 1 ≤ (S p) ^ 3 := Nat.one_le_pow _ _ hS1; omega
      exact (Nat.pow_le_pow_left h1 dm).trans_eq (by rw [mul_pow, ← pow_mul])
    have hmlen : (m0_fn p).length ≤ p.2.length := by simp [m0_fn, hlen_zN]
    have hm_term : (p.1.1 + 1) * (((m0_fn p).length + 1) * (128 * (S p) ^ 3 + 1) ^ dm +
        ((encNat p.1.1).length + 1) ^ 2) ≤ 129 ^ dm * P + 4 * P := by
      rw [mul_add]
      have h1 : (p.1.1 + 1) * (((m0_fn p).length + 1) * (128 * (S p) ^ 3 + 1) ^ dm) ≤
          129 ^ dm * P := by
        calc _ ≤ S p * ((p.2.length + 1) * (129 ^ dm * (S p) ^ (3 * dm))) :=
              Nat.mul_le_mul hp1 (Nat.mul_le_mul (by omega) hm_pow)
          _ = 129 ^ dm * ((p.2.length + 1) * (S p) ^ (3 * dm + 1)) := by rw [pow_succ']; ring
          _ ≤ 129 ^ dm * P := Nat.mul_le_mul_left _
              (Nat.mul_le_mul_left _ (hpow_S _ (by dsimp [e]; omega)))
      omega
    have hm_s : ((m0_fn p).length + 1) * (128 * (S p) ^ 3 + 1) ^ dm ≤ 129 ^ dm * P := by
      calc _ ≤ (p.2.length + 1) * (129 ^ dm * (S p) ^ (3 * dm)) := Nat.mul_le_mul (by omega) hm_pow
        _ ≤ (p.2.length + 1) * (129 ^ dm * (S p) ^ e) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpow_S _ (by dsimp [e]; omega)))
        _ = 129 ^ dm * P := by dsimp [P]; ring
    have hm_enc : (encList encMobiusCell ((passStep mobiusCombine)^[p.1.1] (m0_fn p))).length ≤
        257 * P := by
      have hl := length_encList_le_of_forall encMobiusCell _ (128 * (S p) ^ 3)
        (hmcell_len p p.1.1 le_rfl)
      have h1 : 2 * (128 * (S p) ^ 3) + 1 ≤ 257 * (S p) ^ 3 := by
        have : 1 ≤ (S p) ^ 3 := Nat.one_le_pow _ _ hS1; omega
      calc _ ≤ ((passStep mobiusCombine)^[p.1.1] (m0_fn p)).length *
            (2 * (128 * (S p) ^ 3) + 1) := hl
        _ ≤ (p.2.length + 1) * (257 * (S p) ^ 3) :=
            Nat.mul_le_mul ((hlen_mN p).trans (Nat.le_succ _)) h1
        _ = 257 * ((p.2.length + 1) * (S p) ^ 3) := by ring
        _ ≤ 257 * P := Nat.mul_le_mul_left 257 (Nat.mul_le_mul_left _ hS3_le)
    have hrd_len_le : (((passStep mobiusCombine)^[p.1.1] (m0_fn p)).length + 1) *
        ((encUnary p.1.2).length + listMax (fun c ↦ (encMobiusCell c).length)
          ((passStep mobiusCombine)^[p.1.1] (m0_fn p)) + 1) ^ d_rd ≤ 132 ^ d_rd * P := by
      have hlm := listMax_le (hmcell_len p p.1.1 le_rfl)
      have hb : (encUnary p.1.2).length + listMax (fun c ↦ (encMobiusCell c).length)
          ((passStep mobiusCombine)^[p.1.1] (m0_fn p)) + 1 ≤ 132 * (S p) ^ 3 := by
        have : S p ≤ (S p) ^ 3 := Nat.le_self_pow (by decide) _; omega
      have hpow : ((encUnary p.1.2).length + listMax (fun c ↦ (encMobiusCell c).length)
          ((passStep mobiusCombine)^[p.1.1] (m0_fn p)) + 1) ^ d_rd ≤ 132 ^ d_rd * (S p) ^ e :=
        (Nat.pow_le_pow_left hb d_rd).trans
          (by rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_left _ (hpow_S _ (by dsimp [e]; omega)))
      calc _ ≤ (p.2.length + 1) * (132 ^ d_rd * (S p) ^ e) :=
            Nat.mul_le_mul (Nat.add_le_add_right (hlen_mN p) 1) hpow
        _ = 132 ^ d_rd * P := by dsimp [P]; ring
    exact ⟨hNM.trans (Nat.mul_le_mul_left 3 hS_le_P), hU2.trans hS_le_P, hnat1.trans hS_le_P,
      hIn, hTuSu, hemb_len_le, hz_term, hz_s, hz_enc, hmul_len_le, hm_term, hm_s, hm_enc,
      hrd_len_le⟩
  refine ⟨e, hfull.mono K (fun p ↦ ?_) (fun p ↦ ?_)⟩
  · obtain ⟨hNM, hU2, _, hIn, hTuSu, hemb_l, hz_t, _, hz_e, hmul_l, hm_t, _, hm_e, hrd_l⟩ :=
      hbounds p
    set P := (p.2.length + 1) * (S p) ^ e
    set E := (encList encDPCell p.2).length
    have hK : K * (E + P + 1) = K * (E + P) + K := by ring
    have hK0 : K * (E + P) = 16 * (cu * E + 65 ^ dz * E + 129 ^ dm * E + 70 ^ d_mul * E +
        132 ^ d_rd * E + 5 ^ d_emb * E + 512 * E) +
        16 * (cu * P + 65 ^ dz * P + 129 ^ dm * P + 70 ^ d_mul * P +
        132 ^ d_rd * P + 5 ^ d_emb * P + 512 * P) := by dsimp [K]; ring
    dsimp only [Function.comp_apply]
    change (encIn p).length + ((encIn p).length + ((encIn p).length + Tu p.1.1 +
      ((encIn p).length + ((encIn p).length + Tu p.1.1 + ((encIn p).length + (encIn p).length +
        ((encNM p.1).length + E + (p.2.length + 1) *
          ((encNM p.1).length + listMax (fun a ↦ (encDPCell a).length) p.2 + 1) ^ d_emb)) +
        (p.1.1 + 1) *
          (((p.2.map fun a ↦ embedCell (p.1, a)).length + 1) * (64 * (S p) ^ 3 + 1) ^ dz +
            ((encNat p.1.1).length + 1) ^ 2)) +
        ((encNM p.1).length + (encList encZetaCell (zN_fn p)).length + ((zN_fn p).length + 1) *
          ((encNM p.1).length + listMax (fun a ↦ (encZetaCell a).length) (zN_fn p) + 1) ^ d_mul)) +
      (p.1.1 + 1) * (((m0_fn p).length + 1) * (128 * (S p) ^ 3 + 1) ^ dm +
        ((encNat p.1.1).length + 1) ^ 2)) +
      ((encUnary p.1.2).length +
        (encList encMobiusCell ((passStep mobiusCombine)^[p.1.1] (m0_fn p))).length +
        (((passStep mobiusCombine)^[p.1.1] (m0_fn p)).length + 1) *
          ((encUnary p.1.2).length +
            listMax (fun a ↦ (encMobiusCell a).length)
              ((passStep mobiusCombine)^[p.1.1] (m0_fn p)) + 1) ^ d_rd)) ≤ K * (E + P + 1)
    rw [hK, hK0]; omega
  · obtain ⟨hNM, hU2, hnat1, hIn, hTuSu, hemb_l, _, hz_s, hz_e, hmul_l, _, hm_s, hm_e, hrd_l⟩ :=
      hbounds p
    set P := (p.2.length + 1) * (S p) ^ e
    set E := (encList encDPCell p.2).length
    have hK : K * (E + P + 1) = K * (E + P) + K := by ring
    have hK0 : K * (E + P) = 16 * (cu * E + 65 ^ dz * E + 129 ^ dm * E + 70 ^ d_mul * E +
        132 ^ d_rd * E + 5 ^ d_emb * E + 512 * E) +
        16 * (cu * P + 65 ^ dz * P + 129 ^ dm * P + 70 ^ d_mul * P +
        132 ^ d_rd * P + 5 ^ d_emb * P + 512 * P) := by dsimp [K]; ring
    dsimp only [Function.comp_apply]
    change (encIn p).length + ((encIn p).length + ((encIn p).length + Su p.1.1 +
      ((encIn p).length + ((encIn p).length + Su p.1.1 + ((encIn p).length + (encIn p).length +
        ((encNM p.1).length + E + (p.2.length + 1) *
          ((encNM p.1).length + listMax (fun a ↦ (encDPCell a).length) p.2 + 1) ^ d_emb)) +
        ((p.2.map fun a ↦ embedCell (p.1, a)).length + 1) * (64 * (S p) ^ 3 + 1) ^ dz +
        (encNat p.1.1).length) +
        ((encNM p.1).length + (encList encZetaCell (zN_fn p)).length + ((zN_fn p).length + 1) *
          ((encNM p.1).length + listMax (fun a ↦ (encZetaCell a).length) (zN_fn p) + 1) ^ d_mul)) +
      ((m0_fn p).length + 1) * (128 * (S p) ^ 3 + 1) ^ dm + (encNat p.1.1).length) +
      ((encUnary p.1.2).length +
        (encList encMobiusCell ((passStep mobiusCombine)^[p.1.1] (m0_fn p))).length +
        (((passStep mobiusCombine)^[p.1.1] (m0_fn p)).length + 1) *
          ((encUnary p.1.2).length +
            listMax (fun a ↦ (encMobiusCell a).length)
              ((passStep mobiusCombine)^[p.1.1] (m0_fn p)) + 1) ^ d_rd)) ≤ K * (E + P + 1)
    rw [hK, hK0]; omega

end Papers.arxiv_2208_06847
