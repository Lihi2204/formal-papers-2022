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

public import Papers.arxiv_2208_06847.WeightedMatching
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Complexity of Edmonds' Primal-Dual Loop

Certifies `Turing.MultiTapeTM.ComputableInPolyTime` for every component of Edmonds'
minimum-weight perfect matching algorithm (`WeightedMatching.lean`), including the Gallai–Edmonds
subroutines, primal-dual loop (`runDualLoop`), recursive blossom-lifting pass (`liftMatching`),
and the top-level algorithm `edmondsMWPM`.

## Main results

* `Papers.arxiv_2208_06847.computableInPolyTime_runDualLoop`
-/

public section

namespace Papers.arxiv_2208_06847

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Helper Combinators & Encoding Length Bounds -/

private theorem computableInPolyTime_rangeNat :
    ComputableInPolyTime List.range encUnary (encList encNat) :=
  ((map unary_to_binary).comp range).of_enc_eq fun n ↦ by simp

/-- `List.range` in binary from unary input is polynomial-time. -/
theorem computableInPolyTime_rangeNat' {α : Type} {encIn : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x ↦ List.range (n x)) encIn (encList encNat) :=
  computableInPolyTime_rangeNat.comp hn

/-- Prepending an element to a framed list is polynomial-time. -/
theorem computableInPolyTime_cons' {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a : γ → α} {l : γ → List α}
    (ha : ComputableInPolyTime a encIn encA)
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x ↦ a x :: l x) encIn (encList encA) :=
  (cons encA).comp (ha.prod hl)

/-- Decidable equality in polynomial time. -/
theorem computableInPolyTime_beq {α γ : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {f g : γ → α}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encA) :
    ComputableInPolyTime (fun x ↦ decide (f x = g x)) encIn encBool :=
  (beq hf hg).of_enc_eq fun x ↦ congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))

/-- Decidable inequality in polynomial time. -/
theorem computableInPolyTime_bne {α γ : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {f g : γ → α}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encA) :
    ComputableInPolyTime (fun x ↦ decide (f x ≠ g x)) encIn encBool :=
  (bool_not.comp (computableInPolyTime_beq hf hg)).of_enc_eq fun x ↦
    congrArg encBool (Bool.eq_iff_iff.mpr (by simp))

private theorem computableInPolyTime_wEdge :
    ComputableInPolyTime (fun p : (WeightedGraph × ℕ) × ℕ ↦ p.1.1.wEdge p.1.2 p.2)
      (encPair (encPair encWeightedGraph encNat) encNat) (encOption encNat) := by
  have hwt : ComputableInPolyTime (fun p : (WeightedGraph × ℕ) × ℕ ↦ p.1.1.weight)
      (encPair (encPair encWeightedGraph encNat) encNat)
      (encList (encList (encOption encNat))) :=
    encWeightedGraph_weight_polyTime ((fst _ _).comp (fst _ _))
  have hrow := listGetD_binary (encA := encList (encOption encNat)) ([] : List (Option ℕ))
    hwt ((snd _ _).comp (fst _ _))
  exact (listGetD_binary (encA := encOption encNat) (none : Option ℕ) hrow (snd _ _)).of_enc_eq
    fun _ ↦ congrArg _ rfl

/-- Lookup of weighted graph edge `wEdge` is polynomial-time. -/
theorem computableInPolyTime_wEdge' {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → WeightedGraph} {u v : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encWeightedGraph)
    (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x ↦ (G x).wEdge (u x) (v x)) encIn (encOption encNat) :=
  computableInPolyTime_wEdge.comp ((hG.prod hu).prod hv)

/-- Graph validity check `WeightedGraph.isValidBool` is polynomial-time. -/
theorem computableInPolyTime_isValidBool :
    ComputableInPolyTime WeightedGraph.isValidBool encWeightedGraph encBool := by
  have hN : ComputableInPolyTime WeightedGraph.numVerts encWeightedGraph encUnary :=
    encWeightedGraph_numVerts_polyTime id'
  have hW : ComputableInPolyTime WeightedGraph.weight encWeightedGraph
      (encList (encList (encOption encNat))) := encWeightedGraph_weight_polyTime id'
  have h1 : ComputableInPolyTime (fun G : WeightedGraph ↦ decide (G.weight.length = G.numVerts))
      encWeightedGraph encBool :=
    computableInPolyTime_beq ((length_list _).comp hW) hN
  have h2 : ComputableInPolyTime
      (fun G : WeightedGraph ↦ G.weight.all fun row ↦ decide (row.length = G.numVerts))
      encWeightedGraph encBool :=
    allWithInput hW (computableInPolyTime_beq ((length_list _).comp (snd _ _)) (hN.comp (fst _ _)))
  have h3 : ComputableInPolyTime
      (fun G : WeightedGraph ↦ (List.range G.numVerts).all fun u ↦
        decide (G.wEdge u u = none) &&
        (List.range G.numVerts).all fun v ↦ decide (G.wEdge u v = G.wEdge v u))
      encWeightedGraph encBool := by
    refine allWithInput (computableInPolyTime_rangeNat' hN) ?_
    have hdiag : ComputableInPolyTime
        (fun p : WeightedGraph × ℕ ↦ decide (p.1.wEdge p.2 p.2 = none))
        (encPair encWeightedGraph encNat) encBool :=
      computableInPolyTime_beq (computableInPolyTime_wEdge' (fst _ _) (snd _ _) (snd _ _))
        (const none)
    have hsym : ComputableInPolyTime
        (fun p : WeightedGraph × ℕ ↦ (List.range p.1.numVerts).all fun v ↦
          decide (p.1.wEdge p.2 v = p.1.wEdge v p.2))
        (encPair encWeightedGraph encNat) encBool :=
      allWithInput (computableInPolyTime_rangeNat' (hN.comp (fst _ _)))
        (computableInPolyTime_beq
          (computableInPolyTime_wEdge' ((fst _ _).comp (fst _ _))
            ((snd _ _).comp (fst _ _)) (snd _ _))
          (computableInPolyTime_wEdge' ((fst _ _).comp (fst _ _)) (snd _ _)
            ((snd _ _).comp (fst _ _))))
    exact bool_and.comp (hdiag.prod hsym)
  exact (bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_halfNonneg :
    ComputableInPolyTime halfNonneg encIntBin encIntBin :=
  intBin_natCast.comp (binary_shiftRight' intBin_toNat (const 1))

private theorem computableInPolyTime_minIntOption :
    ComputableInPolyTime minIntOption (encList encIntBin) (encOption encIntBin) := by
  let encIn := encPair (encPair (encList encIntBin) (encOption encIntBin)) encIntBin
  have hstep : ComputableInPolyTime
      (fun q : (List ℤ × Option ℤ) × ℤ ↦
        match q.1.2 with
        | none => some q.2
        | some m => if decide (q.2 < m) then some q.2 else some m)
      encIn (encOption encIntBin) := by
    have h1 : ComputableInPolyTime
        (fun q : (List ℤ × Option ℤ) × ℤ ↦
          q.1.2.elim (some q.2) fun m ↦ if decide (q.2 < m) then some q.2 else some m)
        encIn (encOption encIntBin) :=
      optionElimWithInput ((snd _ _).comp (fst _ _))
        ((optionSome encIntBin).comp (snd _ _))
        ((intBin_lt' ((snd _ _).comp (fst encIn encIntBin)) (snd encIn encIntBin)).ite
          ((optionSome encIntBin).comp ((snd _ _).comp (fst encIn encIntBin)))
          ((optionSome encIntBin).comp (snd encIn encIntBin)))
    exact h1.of_enc_eq fun ⟨⟨_, o⟩, a⟩ ↦ congrArg (encOption encIntBin) (by cases o <;> rfl)
  exact foldlWith_of_bounded_growth (encA := encIntBin) (encL := encList encIntBin)
    (encB := encOption encIntBin) (par := id) (list := id)
    (step := fun _ acc x ↦ match acc with
      | none => some x
      | some m => if decide (x < m) then some x else some m)
    id' id' (const none) hstep (growth := fun l ↦ (encList encIntBin l).length + 1)
    (.add .self (.const 1)) fun l acc a ha ↦ by
      have hm : (encIntBin a).length ≤ (encList encIntBin l).length :=
        length_le_encList_of_mem encIntBin ha
      cases acc with
      | none => simp only [encOption_some, List.length_cons]; omega
      | some m =>
        dsimp only
        split_ifs <;> simp only [encOption_some, List.length_cons] <;> omega

/-! ### Executable Gallai–Edmonds Primitives in Polynomial Time -/

private theorem computableInPolyTime_computeD :
    ComputableInPolyTime computeD encGraph (encList encNat) := by
  have hdv := Graph.computableInPolyTime_distinctVertices
  have hnu : ComputableInPolyTime (fun H : Graph ↦ H.maximumMatching.length) encGraph encUnary :=
    (length_list _).comp Graph.computableInPolyTime_maximumMatching
  have hverts : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ p.1.distinctVertices.filter fun u ↦ decide (u ≠ p.2))
      (encPair encGraph encNat) (encList encNat) :=
    filterWithInput (hdv.comp (fst _ _))
      (computableInPolyTime_bne (snd _ _) ((snd _ _).comp (fst _ _)))
  have hsubG : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        Graph.mk (p.1.distinctVertices.filter fun u ↦ decide (u ≠ p.2)) p.1.edges)
      (encPair encGraph encNat) encGraph :=
    encGraph_mk_polyTime hverts (encGraph_edges_polyTime (fst encGraph encNat))
  exact (filterWithInput hdv
    (computableInPolyTime_beq (hnu.comp hsubG) (hnu.comp (fst _ _)))).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_computeA :
    ComputableInPolyTime (fun p : Graph × List ℕ ↦ computeA p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  let encIn := encPair encGraph (encList encNat)
  have hH : ComputableInPolyTime (fun p : Graph × List ℕ ↦ p.1) encIn encGraph := fst _ _
  have hD : ComputableInPolyTime (fun p : Graph × List ℕ ↦ p.2) encIn (encList encNat) := snd _ _
  have hbase : ComputableInPolyTime
      (fun p : Graph × List ℕ ↦ p.1.distinctVertices.filter fun v ↦ !p.2.contains v)
      encIn (encList encNat) :=
    filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hH)
      (bool_not.comp (contains (hD.comp (fst encIn encNat)) (snd encIn encNat)))
  let encV := encPair encIn encNat
  exact (filterWithInput hbase (anyWithInput (hD.comp (fst encIn encNat))
    (Graph.computableInPolyTime_adjBool_comp ((hH.comp (fst encIn encNat)).comp (fst encV encNat))
      (snd encV encNat) ((snd encIn encNat).comp (fst encV encNat))))).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_expandCompStep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ ↦ expandCompStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  let encIn := encPair (encPair encGraph (encList encNat)) (encList encNat)
  have hH : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ ↦ p.1.1) encIn encGraph :=
    (fst _ _).comp (fst _ _)
  have hD : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ ↦ p.1.2)
      encIn (encList encNat) := (snd _ _).comp (fst _ _)
  have hS : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ ↦ p.2)
      encIn (encList encNat) := snd _ _
  let encV := encPair encIn encNat
  have hc1 : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ ↦ q.1.2.contains q.2) encV encBool :=
    contains (hS.comp (fst encIn encNat)) (snd encIn encNat)
  have hc2 : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ ↦ q.1.2.any fun w ↦ q.1.1.1.adjBool w q.2)
      encV encBool :=
    anyWithInput (hS.comp (fst encIn encNat))
      (Graph.computableInPolyTime_adjBool_comp
        ((hH.comp (fst encIn encNat)).comp (fst encV encNat))
        (snd encV encNat) ((snd encIn encNat).comp (fst encV encNat)))
  exact (filterWithInput hD (bool_or' hc1 hc2)).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_reachComp :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ ↦ reachComp p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  let encIn := encPair (encPair encGraph (encList encNat)) encNat
  have hpar : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ ↦ p.1)
      encIn (encPair encGraph (encList encNat)) := fst _ _
  have hcnt : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ ↦ p.1.2.length)
      encIn encUnary := (length_list encNat).comp ((snd _ _).comp (fst _ _))
  have hinit : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ ↦ [p.2])
      encIn (encList encNat) := (cons encNat).comp ((snd _ _).prod (const []))
  have hstep : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × List ℕ ↦ expandCompStep q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) :=
    computableInPolyTime_expandCompStep
  let inv (p : (Graph × List ℕ) × ℕ) (i : ℕ) (S : List ℕ) : Prop :=
    (i = 0 ∧ S = [p.2]) ∨ (S.length ≤ p.1.2.length ∧ ∀ x ∈ S, x ∈ p.1.2)
  have hsz : PolyBounded (fun p : (Graph × List ℕ) × ℕ ↦ (encIn p).length)
      (fun p ↦ 4 * ((encIn p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 4 2 fun _ ↦ le_rfl
  exact (iterateWith_spec (step := fun (q : Graph × List ℕ) S ↦ expandCompStep q.1 q.2 S)
    hpar hcnt hinit hstep inv (fun _ ↦ Or.inl ⟨rfl, rfl⟩)
    (fun p _ _ _ _ ↦ Or.inr ⟨List.length_filter_le _ _, fun x hx ↦ (List.mem_filter.mp hx).1⟩)
    hsz fun p _ S _ hS ↦ by
      have hD_le : (encList encNat p.1.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      have hu_le : (encNat p.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      rcases hS with ⟨_, rfl⟩ | ⟨hlen, hsub⟩
      · have h1 := length_encList_le encNat [p.2] (b := (encNat p.2).length) fun a ha ↦ by
          rw [List.mem_singleton.mp ha]
        simp only [List.length_singleton, one_mul] at h1
        have : (encIn p).length + 1 ≤ ((encIn p).length + 1) ^ 2 := by nlinarith
        omega
      · have hlenD : p.1.2.length ≤ (encList encNat p.1.2).length :=
          length_le_length_encList encNat p.1.2
        have h1 := length_encList_le encNat S (b := (encList encNat p.1.2).length) fun a ha ↦
          length_le_encList_of_mem encNat (hsub a ha)
        have h2 : S.length * (2 * (encList encNat p.1.2).length + 1) ≤
            (encIn p).length * (2 * (encIn p).length + 1) :=
          Nat.mul_le_mul (hlen.trans (hlenD.trans hD_le)) (by omega)
        nlinarith).1.of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_computeDComps :
    ComputableInPolyTime (fun p : Graph × List ℕ ↦ computeDComps p.1 p.2)
      (encPair encGraph (encList encNat)) (encList (encList encNat)) := by
  have hfilt : ComputableInPolyTime
      (fun p : Graph × List ℕ ↦ p.2.filter fun u ↦ decide ((reachComp p.1 p.2 u).head? = some u))
      (encPair encGraph (encList encNat)) (encList encNat) :=
    filterWithInput (snd _ _)
      (computableInPolyTime_beq ((head? encNat).comp computableInPolyTime_reachComp)
        ((optionSome encNat).comp (snd _ _)))
  exact (mapWithInput hfilt computableInPolyTime_reachComp).of_enc_eq fun _ ↦ congrArg _ rfl

/-! ### Blossom Contraction & `dualStep` in Polynomial Time -/

private theorem computableInPolyTime_isSubList :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ isSubList p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool :=
  (allWithInput (fst _ _) (contains ((snd _ _).comp (fst _ _)) (snd _ _))).of_enc_eq
    fun _ ↦ congrArg _ rfl

/-- Proper sublist test `isProperSubList` is polynomial-time. -/
theorem computableInPolyTime_isProperSubList :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ isProperSubList p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool :=
  (bool_and.comp (computableInPolyTime_isSubList.prod
    (unary_lt.comp
      (((length_list encNat).comp (fst _ _)).prod
        ((length_list encNat).comp (snd _ _)))))).of_enc_eq fun _ ↦ congrArg _ rfl

/-- Encoding of a blossom pair `(B, z)`. -/
abbrev encBlossomElem := encPair (encList encNat) encIntBin
/-- Encoding of a blossom list. -/
abbrev encBlossoms := encList encBlossomElem

theorem length_encBlossoms_le_encDualState (st : DualState) :
    (encBlossoms st.blossoms).length ≤ (encDualState st).length := by
  rw [encDualState_apply, length_encPair, length_encPair]
  dsimp only [encBlossoms, encBlossomElem]; omega

/-- Extracting `outermostBlossoms` is polynomial-time. -/
theorem computableInPolyTime_outermostBlossoms :
    ComputableInPolyTime outermostBlossoms encBlossoms encBlossoms := by
  let encP := encPair encBlossoms encBlossomElem
  have hpred : ComputableInPolyTime
      (fun q : List (List ℕ × ℤ) × (List ℕ × ℤ) ↦
        !(q.1.any fun bz' ↦ isProperSubList q.2.1 bz'.1))
      encP encBool :=
    bool_not.comp (anyWithInput (fst encBlossoms encBlossomElem)
      (computableInPolyTime_isProperSubList.comp
        (((fst (encList encNat) encIntBin).comp
            ((snd encBlossoms encBlossomElem).comp (fst encP encBlossomElem))).prod
          ((fst (encList encNat) encIntBin).comp (snd encP encBlossomElem)))))
  exact (filterWithInput id' hpred).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_outerBlossom :
    ComputableInPolyTime (fun p : List (List ℕ × ℤ) × ℕ ↦ outerBlossom p.1 p.2)
      (encPair encBlossoms encNat) (encOption (encList encNat)) := by
  let encP := encPair encBlossoms encNat
  have hfind : ComputableInPolyTime
      (fun p : List (List ℕ × ℤ) × ℕ ↦ (outermostBlossoms p.1).find? fun bz ↦ bz.1.contains p.2)
      encP (encOption encBlossomElem) :=
    findWithInput (computableInPolyTime_outermostBlossoms.comp (fst encBlossoms encNat))
      (contains ((fst (encList encNat) encIntBin).comp (snd encP encBlossomElem))
        ((snd encBlossoms encNat).comp (fst encP encBlossomElem)))
  exact (optionMapWithInput (encB := encBlossomElem) hfind
    ((fst (encList encNat) encIntBin).comp (snd encP encBlossomElem))).of_enc_eq
    fun _ ↦ congrArg _ rfl

/-- Computing the contracted representative `repNode` is polynomial-time. -/
theorem computableInPolyTime_repNode :
    ComputableInPolyTime (fun p : List (List ℕ × ℤ) × ℕ ↦ repNode p.1 p.2)
      (encPair encBlossoms encNat) encNat := by
  let encP := encPair encBlossoms encNat
  have h1 : ComputableInPolyTime
      (fun p : List (List ℕ × ℤ) × ℕ ↦ (outerBlossom p.1 p.2).elim p.2 fun B ↦ B.headD p.2)
      encP encNat :=
    optionElimWithInput computableInPolyTime_outerBlossom (snd encBlossoms encNat)
      (listHeadDWithInput (snd encP (encList encNat))
        ((snd encBlossoms encNat).comp (fst encP (encList encNat))))
  exact h1.of_enc_eq fun ⟨bl, v⟩ ↦ congrArg encNat (by
    cases ho : outerBlossom bl v with
    | none => rw [repNode_eq_of_outerBlossom_none ho]; rfl
    | some B => rw [repNode_eq_of_outerBlossom_some ho]; rfl)

private theorem computableInPolyTime_blossomSum :
    ComputableInPolyTime (fun p : (List (List ℕ × ℤ) × ℕ) × ℕ ↦ blossomSum p.1.1 p.1.2 p.2)
      (encPair (encPair encBlossoms encNat) encNat) encIntBin := by
  let encP := encPair encBlossoms encNat
  let encIn := encPair encP encNat
  have h1 := contains ((fst (encList encNat) encIntBin).comp (snd encIn encBlossomElem))
    (((snd encBlossoms encNat).comp (fst encP encNat)).comp (fst encIn encBlossomElem))
  have h2 := contains ((fst (encList encNat) encIntBin).comp (snd encIn encBlossomElem))
    ((snd encP encNat).comp (fst encIn encBlossomElem))
  have hfilt : ComputableInPolyTime
      (fun p : (List (List ℕ × ℤ) × ℕ) × ℕ ↦
        p.1.1.filter fun bz ↦ bz.1.contains p.1.2 && bz.1.contains p.2)
      encIn encBlossoms :=
    filterWithInput ((fst encBlossoms encNat).comp (fst encP encNat))
      (bool_and.comp (h1.prod h2))
  exact (intBin_sum.comp (mapWithInput (encA := encBlossomElem) hfilt
    ((snd (encList encNat) encIntBin).comp (snd encIn encBlossomElem)))).of_enc_eq
    fun _ ↦ congrArg _ rfl

/-- Encoding of `(G, y, blossoms)` dual configuration. -/
abbrev encDualCfg := encPair (encPair encWeightedGraph (encList encIntBin)) encBlossoms

/-- Tight-edge predicate `isTightEdge` is polynomial-time. -/
theorem computableInPolyTime_isTightEdge :
    ComputableInPolyTime
      (fun p : (((WeightedGraph × List ℤ) × List (List ℕ × ℤ)) × ℕ) × ℕ ↦
        isTightEdge p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encDualCfg encNat) encNat) encBool := by
  let encIn := encPair (encPair encDualCfg encNat) encNat
  have hG : ComputableInPolyTime
      (fun p : (((WeightedGraph × List ℤ) × List (List ℕ × ℤ)) × ℕ) × ℕ ↦ p.1.1.1.1)
      encIn encWeightedGraph := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hy : ComputableInPolyTime
      (fun p : (((WeightedGraph × List ℤ) × List (List ℕ × ℤ)) × ℕ) × ℕ ↦ p.1.1.1.2)
      encIn (encList encIntBin) := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hbl : ComputableInPolyTime
      (fun p : (((WeightedGraph × List ℤ) × List (List ℕ × ℤ)) × ℕ) × ℕ ↦ p.1.1.2)
      encIn encBlossoms := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hu : ComputableInPolyTime (fun p : (((WeightedGraph × List ℤ) × List (List ℕ × ℤ)) × ℕ) × ℕ ↦
      p.1.2) encIn encNat := (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun p : (((WeightedGraph × List ℤ) × List (List ℕ × ℤ)) × ℕ) × ℕ ↦
      p.2) encIn encNat := snd _ _
  have h1 : ComputableInPolyTime
      (fun p : (((WeightedGraph × List ℤ) × List (List ℕ × ℤ)) × ℕ) × ℕ ↦
        (p.1.1.1.1.wEdge p.1.2 p.2).elim false fun w ↦
          decide (p.1.1.1.2.getD p.1.2 0 + p.1.1.1.2.getD p.2 0 -
            blossomSum p.1.1.2 p.1.2 p.2 = 2 * (w : ℤ)))
      encIn encBool := by
    refine optionElimWithInput (computableInPolyTime_wEdge' hG hu hv) (const false) ?_
    have hyu := listGetD_binary (encA := encIntBin) (0 : ℤ)
      (hy.comp (fst encIn encNat)) (hu.comp (fst encIn encNat))
    have hyv := listGetD_binary (encA := encIntBin) (0 : ℤ)
      (hy.comp (fst encIn encNat)) (hv.comp (fst encIn encNat))
    have hbs := computableInPolyTime_blossomSum.comp
      (((hbl.comp (fst encIn encNat)).prod (hu.comp (fst encIn encNat))).prod
        (hv.comp (fst encIn encNat)))
    have hlhs := intBin_sub' (intBin_add' hyu hyv) hbs
    have hrhs := intBin_mul' (const (2 : ℤ)) (intBin_natCast.comp (snd encIn encNat))
    exact computableInPolyTime_beq hlhs hrhs
  exact h1.of_enc_eq fun p ↦ congrArg encBool (by
    cases hw : p.1.1.1.1.wEdge p.1.2 p.2 with
    | none => rw [isTightEdge_eq_of_wEdge_none hw]; rfl
    | some w => rw [isTightEdge_eq_of_wEdge_some hw]; rfl)

/-- Building `contractedTightGraph` is polynomial-time. -/
theorem computableInPolyTime_contractedTightGraph :
    ComputableInPolyTime
      (fun p : (WeightedGraph × List ℤ) × List (List ℕ × ℤ) ↦
        contractedTightGraph p.1.1 p.1.2 p.2)
      encDualCfg encGraph := by
  have hG : ComputableInPolyTime (fun p : (WeightedGraph × List ℤ) × List (List ℕ × ℤ) ↦ p.1.1)
      encDualCfg encWeightedGraph := (fst _ _).comp (fst _ _)
  have hbl : ComputableInPolyTime (fun p : (WeightedGraph × List ℤ) × List (List ℕ × ℤ) ↦ p.2)
      encDualCfg encBlossoms := snd _ _
  have hN := encWeightedGraph_numVerts_polyTime hG
  have hrng := computableInPolyTime_rangeNat' hN
  have hverts : ComputableInPolyTime
      (fun p : (WeightedGraph × List ℤ) × List (List ℕ × ℤ) ↦
        (List.range p.1.1.numVerts).filter fun v ↦ decide (repNode p.2 v = v))
      encDualCfg (encList encNat) :=
    filterWithInput hrng
      (computableInPolyTime_beq
        (computableInPolyTime_repNode.comp ((hbl.comp (fst _ _)).prod (snd _ _))) (snd _ _))
  have hedges : ComputableInPolyTime
      (fun p : (WeightedGraph × List ℤ) × List (List ℕ × ℤ) ↦
        (List.range p.1.1.numVerts).flatMap fun u ↦
          ((List.range p.1.1.numVerts).filter fun v ↦
            decide (repNode p.2 u ≠ repNode p.2 v) &&
              isTightEdge p.1.1 p.1.2 p.2 u v).map fun v ↦
                (repNode p.2 u, repNode p.2 v))
      encDualCfg (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrng ?_
    let encU := encPair encDualCfg encNat
    have hbl1 := hbl.comp (fst encDualCfg encNat)
    have hrng1 := hrng.comp (fst encDualCfg encNat)
    have hru1 := computableInPolyTime_repNode.comp (hbl1.prod (snd encDualCfg encNat))
    have hfilt : ComputableInPolyTime
        (fun q : ((WeightedGraph × List ℤ) × List (List ℕ × ℤ)) × ℕ ↦
          (List.range q.1.1.1.numVerts).filter fun v ↦
            decide (repNode q.1.2 q.2 ≠ repNode q.1.2 v) &&
              isTightEdge q.1.1.1 q.1.1.2 q.1.2 q.2 v)
        encU (encList encNat) :=
      filterWithInput hrng1
        (bool_and.comp
          ((computableInPolyTime_bne (hru1.comp (fst encU encNat))
            (computableInPolyTime_repNode.comp
              ((hbl1.comp (fst encU encNat)).prod (snd encU encNat)))).prod
           computableInPolyTime_isTightEdge))
    exact mapWithInput hfilt ((hru1.comp (fst encU encNat)).prod
      (computableInPolyTime_repNode.comp
        ((hbl1.comp (fst encU encNat)).prod (snd encU encNat))))
  exact (encGraph_mk_polyTime hverts hedges).of_enc_eq fun _ ↦ congrArg _ rfl

private abbrev encDualCtx :=
  encPair (encPair encWeightedGraph encDualState) (encPair (encList encNat) (encList encNat))

private def dualCands1 (q : (WeightedGraph × DualState) × (List ℕ × List ℕ)) : List ℤ :=
  (List.range q.1.1.numVerts).flatMap fun u ↦
    if q.2.1.contains (repNode q.1.2.blossoms u) then
      (List.range q.1.1.numVerts).flatMap fun v ↦
        if decide (repNode q.1.2.blossoms u ≠ repNode q.1.2.blossoms v) &&
            q.2.1.contains (repNode q.1.2.blossoms v) then
          match q.1.1.wEdge u v with
          | none => []
          | some w => [halfNonneg (2 * (w : ℤ) - q.1.2.y.getD u 0 - q.1.2.y.getD v 0)]
        else []
    else []

private def dualCands2 (q : (WeightedGraph × DualState) × (List ℕ × List ℕ)) : List ℤ :=
  (List.range q.1.1.numVerts).flatMap fun u ↦
    if q.2.1.contains (repNode q.1.2.blossoms u) then
      (List.range q.1.1.numVerts).flatMap fun v ↦
        if !q.2.1.contains (repNode q.1.2.blossoms v) &&
            !q.2.2.contains (repNode q.1.2.blossoms v) then
          match q.1.1.wEdge u v with
          | none => []
          | some w => [2 * (w : ℤ) - q.1.2.y.getD u 0 - q.1.2.y.getD v 0]
        else []
    else []

private def dualCands3 (q : (WeightedGraph × DualState) × (List ℕ × List ℕ)) : List ℤ :=
  ((outermostBlossoms q.1.2.blossoms).filter fun bz ↦
    q.2.2.contains (bz.1.headD 0)).map fun bz ↦ halfNonneg bz.2

private def dualOp3Body (q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℤ) :
    DualState :=
  let outs := outermostBlossoms q.1.1.2.blossoms
  let y' := (List.range q.1.1.1.numVerts).map fun v ↦
    let r := repNode q.1.1.2.blossoms v
    if q.1.2.1.contains r then q.1.1.2.y.getD v 0 + q.2
    else if q.1.2.2.contains r then q.1.1.2.y.getD v 0 - q.2
    else q.1.1.2.y.getD v 0
  let blossoms' := q.1.1.2.blossoms.map fun bz ↦
    if outs.contains bz then
      let r := bz.1.headD 0
      if q.1.2.1.contains r then (bz.1, bz.2 + 2 * q.2)
      else if q.1.2.2.contains r then (bz.1, bz.2 - 2 * q.2)
      else bz
    else bz
  DualState.mk y' blossoms' 0

private theorem computableInPolyTime_dualCands1 :
    ComputableInPolyTime dualCands1 encDualCtx (encList encIntBin) := by
  unfold dualCands1
  have hG : ComputableInPolyTime
      (fun q : (WeightedGraph × DualState) × (List ℕ × List ℕ) ↦ q.1.1)
      encDualCtx encWeightedGraph := (fst _ _).comp (fst _ _)
  have hst : ComputableInPolyTime
      (fun q : (WeightedGraph × DualState) × (List ℕ × List ℕ) ↦ q.1.2)
      encDualCtx encDualState := (snd _ _).comp (fst _ _)
  have hD : ComputableInPolyTime
      (fun q : (WeightedGraph × DualState) × (List ℕ × List ℕ) ↦ q.2.1)
      encDualCtx (encList encNat) := (fst _ _).comp (snd _ _)
  have hy := encDualState_y_polyTime hst
  have hbl := encDualState_blossoms_polyTime hst
  have hrng := computableInPolyTime_rangeNat' (encWeightedGraph_numVerts_polyTime hG)
  refine flatMapWithInput hrng ?_
  let encU := encPair encDualCtx encNat
  have hu_in_D := contains (hD.comp (fst encDualCtx encNat))
    (computableInPolyTime_repNode.comp
      ((hbl.comp (fst encDualCtx encNat)).prod (snd encDualCtx encNat)))
  refine hu_in_D.ite ?_ (const [])
  refine flatMapWithInput (hrng.comp (fst encDualCtx encNat)) ?_
  let encUV := encPair encU encNat
  have hG2 := (hG.comp (fst encDualCtx encNat)).comp (fst encU encNat)
  have hy2 := (hy.comp (fst encDualCtx encNat)).comp (fst encU encNat)
  have hbl2 := (hbl.comp (fst encDualCtx encNat)).comp (fst encU encNat)
  have hD2 := (hD.comp (fst encDualCtx encNat)).comp (fst encU encNat)
  have hu2 := (snd encDualCtx encNat).comp (fst encU encNat)
  have hv2 := snd encU encNat
  have hru2 := computableInPolyTime_repNode.comp (hbl2.prod hu2)
  have hrv2 := computableInPolyTime_repNode.comp (hbl2.prod hv2)
  have hcond := bool_and.comp ((computableInPolyTime_bne hru2 hrv2).prod (contains hD2 hrv2))
  refine hcond.ite ?_ (const [])
  have helim : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        (r.1.1.1.1.wEdge r.1.2 r.2).elim [] fun w ↦
          [halfNonneg (2 * (w : ℤ) - r.1.1.1.2.y.getD r.1.2 0 - r.1.1.1.2.y.getD r.2 0)])
      encUV (encList encIntBin) := by
    refine optionElimWithInput (computableInPolyTime_wEdge' hG2 hu2 hv2) (const []) ?_
    have h2w := intBin_mul' (const (2 : ℤ)) (intBin_natCast.comp (snd encUV encNat))
    have hyu := listGetD_binary (encA := encIntBin) (0 : ℤ)
      (hy2.comp (fst encUV encNat)) (hu2.comp (fst encUV encNat))
    have hyv := listGetD_binary (encA := encIntBin) (0 : ℤ)
      (hy2.comp (fst encUV encNat)) (hv2.comp (fst encUV encNat))
    have hval := computableInPolyTime_halfNonneg.comp (intBin_sub' (intBin_sub' h2w hyu) hyv)
    exact computableInPolyTime_cons' hval (const [])
  exact helim.of_enc_eq fun r ↦ congrArg (encList encIntBin) (by
    cases r.1.1.1.1.wEdge r.1.2 r.2 <;> rfl)

private theorem computableInPolyTime_dualCands2 :
    ComputableInPolyTime dualCands2 encDualCtx (encList encIntBin) := by
  unfold dualCands2
  have hG : ComputableInPolyTime
      (fun q : (WeightedGraph × DualState) × (List ℕ × List ℕ) ↦ q.1.1)
      encDualCtx encWeightedGraph := (fst _ _).comp (fst _ _)
  have hst : ComputableInPolyTime
      (fun q : (WeightedGraph × DualState) × (List ℕ × List ℕ) ↦ q.1.2)
      encDualCtx encDualState := (snd _ _).comp (fst _ _)
  have hD : ComputableInPolyTime
      (fun q : (WeightedGraph × DualState) × (List ℕ × List ℕ) ↦ q.2.1)
      encDualCtx (encList encNat) := (fst _ _).comp (snd _ _)
  have hA : ComputableInPolyTime
      (fun q : (WeightedGraph × DualState) × (List ℕ × List ℕ) ↦ q.2.2)
      encDualCtx (encList encNat) := (snd _ _).comp (snd _ _)
  have hy := encDualState_y_polyTime hst
  have hbl := encDualState_blossoms_polyTime hst
  have hrng := computableInPolyTime_rangeNat' (encWeightedGraph_numVerts_polyTime hG)
  refine flatMapWithInput hrng ?_
  let encU := encPair encDualCtx encNat
  have hu_in_D := contains (hD.comp (fst encDualCtx encNat))
    (computableInPolyTime_repNode.comp
      ((hbl.comp (fst encDualCtx encNat)).prod (snd encDualCtx encNat)))
  refine hu_in_D.ite ?_ (const [])
  refine flatMapWithInput (hrng.comp (fst encDualCtx encNat)) ?_
  let encUV := encPair encU encNat
  have hG2 : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦ r.1.1.1.1)
      encUV encWeightedGraph := (hG.comp (fst encDualCtx encNat)).comp (fst encU encNat)
  have hy2 : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦ r.1.1.1.2.y)
      encUV (encList encIntBin) := (hy.comp (fst encDualCtx encNat)).comp (fst encU encNat)
  have hbl2 : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦ r.1.1.1.2.blossoms)
      encUV encBlossoms := (hbl.comp (fst encDualCtx encNat)).comp (fst encU encNat)
  have hD2 : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦ r.1.1.2.1)
      encUV (encList encNat) := (hD.comp (fst encDualCtx encNat)).comp (fst encU encNat)
  have hA2 : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦ r.1.1.2.2)
      encUV (encList encNat) := (hA.comp (fst encDualCtx encNat)).comp (fst encU encNat)
  have hu2 : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦ r.1.2)
      encUV encNat := (snd encDualCtx encNat).comp (fst encU encNat)
  have hv2 : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦ r.2)
      encUV encNat := snd encU encNat
  have hrv2 : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        repNode r.1.1.1.2.blossoms r.2)
      encUV encNat := computableInPolyTime_repNode.comp (hbl2.prod hv2)
  have hcond : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        !r.1.1.2.1.contains (repNode r.1.1.1.2.blossoms r.2) &&
          !r.1.1.2.2.contains (repNode r.1.1.1.2.blossoms r.2))
      encUV encBool :=
    bool_and.comp ((bool_not.comp (contains hD2 hrv2)).prod (bool_not.comp (contains hA2 hrv2)))
  refine hcond.ite ?_ (const [])
  have helim : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        (r.1.1.1.1.wEdge r.1.2 r.2).elim [] fun w ↦
          [2 * (w : ℤ) - r.1.1.1.2.y.getD r.1.2 0 - r.1.1.1.2.y.getD r.2 0])
      encUV (encList encIntBin) := by
    refine optionElimWithInput (computableInPolyTime_wEdge' hG2 hu2 hv2) (const []) ?_
    have h2w : ComputableInPolyTime
        (fun s : ((((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ ↦
          2 * (s.2 : ℤ))
        (encPair encUV encNat) encIntBin :=
      intBin_mul' (const (2 : ℤ)) (intBin_natCast.comp (snd encUV encNat))
    have hyu : ComputableInPolyTime
        (fun s : ((((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ ↦
          s.1.1.1.1.2.y.getD s.1.1.2 0)
        (encPair encUV encNat) encIntBin :=
      listGetD_binary (encA := encIntBin) (0 : ℤ)
        (hy2.comp (fst encUV encNat)) (hu2.comp (fst encUV encNat))
    have hyv : ComputableInPolyTime
        (fun s : ((((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ ↦
          s.1.1.1.1.2.y.getD s.1.2 0)
        (encPair encUV encNat) encIntBin :=
      listGetD_binary (encA := encIntBin) (0 : ℤ)
        (hy2.comp (fst encUV encNat)) (hv2.comp (fst encUV encNat))
    exact computableInPolyTime_cons' (intBin_sub' (intBin_sub' h2w hyu) hyv) (const [])
  exact helim.of_enc_eq fun r ↦ congrArg (encList encIntBin) (by
    cases r.1.1.1.1.wEdge r.1.2 r.2 <;> rfl)

private theorem computableInPolyTime_dualCands3 :
    ComputableInPolyTime dualCands3 encDualCtx (encList encIntBin) := by
  unfold dualCands3
  have hst : ComputableInPolyTime
      (fun q : (WeightedGraph × DualState) × (List ℕ × List ℕ) ↦ q.1.2)
      encDualCtx encDualState := (snd _ _).comp (fst _ _)
  have hA : ComputableInPolyTime
      (fun q : (WeightedGraph × DualState) × (List ℕ × List ℕ) ↦ q.2.2)
      encDualCtx (encList encNat) := (snd _ _).comp (snd _ _)
  have hOuts := computableInPolyTime_outermostBlossoms.comp (encDualState_blossoms_polyTime hst)
  have hfilt : ComputableInPolyTime
      (fun q : (WeightedGraph × DualState) × (List ℕ × List ℕ) ↦
        (outermostBlossoms q.1.2.blossoms).filter fun bz ↦ q.2.2.contains (bz.1.headD 0))
      encDualCtx encBlossoms :=
    filterWithInput hOuts
      (contains (hA.comp (fst encDualCtx encBlossomElem))
        ((headD (encA := encNat) 0).comp
          ((fst (encList encNat) encIntBin).comp (snd encDualCtx encBlossomElem))))
  exact mapWithInput hfilt
    (computableInPolyTime_halfNonneg.comp
      ((snd (encList encNat) encIntBin).comp (snd encDualCtx encBlossomElem)))

private theorem computableInPolyTime_dualOp3Body :
    ComputableInPolyTime dualOp3Body (encPair encDualCtx encIntBin) encDualState := by
  unfold dualOp3Body
  let encQ := encPair encDualCtx encIntBin
  have hG : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℤ ↦ q.1.1.1)
      encQ encWeightedGraph := ((fst _ _).comp (fst _ _)).comp (fst _ _)
  have hst : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℤ ↦ q.1.1.2)
      encQ encDualState := ((snd _ _).comp (fst _ _)).comp (fst _ _)
  have hD : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℤ ↦ q.1.2.1)
      encQ (encList encNat) := ((fst _ _).comp (snd _ _)).comp (fst _ _)
  have hA : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℤ ↦ q.1.2.2)
      encQ (encList encNat) := ((snd _ _).comp (snd _ _)).comp (fst _ _)
  have hdel : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℤ ↦ q.2)
      encQ encIntBin := snd _ _
  have hy := encDualState_y_polyTime hst
  have hbl := encDualState_blossoms_polyTime hst
  have hOuts := computableInPolyTime_outermostBlossoms.comp hbl
  have hrng := computableInPolyTime_rangeNat' (encWeightedGraph_numVerts_polyTime hG)
  have hy' : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℤ ↦
        (List.range q.1.1.1.numVerts).map fun v ↦
          if q.1.2.1.contains (repNode q.1.1.2.blossoms v) then q.1.1.2.y.getD v 0 + q.2
          else if q.1.2.2.contains (repNode q.1.1.2.blossoms v) then q.1.1.2.y.getD v 0 - q.2
          else q.1.1.2.y.getD v 0)
      encQ (encList encIntBin) := by
    refine mapWithInput hrng ?_
    have hr := computableInPolyTime_repNode.comp
      ((hbl.comp (fst encQ encNat)).prod (snd encQ encNat))
    have hyv := listGetD_binary (encA := encIntBin) (0 : ℤ)
      (hy.comp (fst encQ encNat)) (snd encQ encNat)
    have hd := hdel.comp (fst encQ encNat)
    exact (contains (hD.comp (fst encQ encNat)) hr).ite (intBin_add' hyv hd)
      ((contains (hA.comp (fst encQ encNat)) hr).ite (intBin_sub' hyv hd) hyv)
  have hbl' : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℤ ↦
        q.1.1.2.blossoms.map fun bz ↦
          if (outermostBlossoms q.1.1.2.blossoms).contains bz then
            if q.1.2.1.contains (bz.1.headD 0) then (bz.1, bz.2 + 2 * q.2)
            else if q.1.2.2.contains (bz.1.headD 0) then (bz.1, bz.2 - 2 * q.2)
            else bz
          else bz)
      encQ encBlossoms := by
    refine mapWithInput hbl ?_
    let encR := encPair encQ encBlossomElem
    have hbz1 : ComputableInPolyTime
        (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℤ) × (List ℕ × ℤ) ↦ r.2.1)
        encR (encList encNat) := (fst (encList encNat) encIntBin).comp (snd encQ encBlossomElem)
    have hbz2 : ComputableInPolyTime
        (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × ℤ) × (List ℕ × ℤ) ↦ r.2.2)
        encR encIntBin := (snd (encList encNat) encIntBin).comp (snd encQ encBlossomElem)
    have h2d := intBin_mul' (const (2 : ℤ)) (hdel.comp (fst encQ encBlossomElem))
    have hr := (headD (encA := encNat) 0).comp hbz1
    exact (contains (hOuts.comp (fst encQ encBlossomElem)) (snd encQ encBlossomElem)).ite
      ((contains (hD.comp (fst encQ encBlossomElem)) hr).ite
        (hbz1.prod (intBin_add' hbz2 h2d))
        ((contains (hA.comp (fst encQ encBlossomElem)) hr).ite
          (hbz1.prod (intBin_sub' hbz2 h2d)) (snd encQ encBlossomElem)))
      (snd encQ encBlossomElem)
  exact encDualState_mk_polyTime hy' hbl' (const 0)

private theorem computableInPolyTime_dualStepCore :
    ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦
        if q.1.1.2.done ≠ 0 then q.1.1.2
        else if q.1.2.1.isEmpty then { q.1.1.2 with done := 1 }
        else match q.2.find? fun K ↦ decide (1 < K.length) with
          | some K =>
            let BK := (List.range q.1.1.1.numVerts).filter fun v ↦
              K.contains (repNode q.1.1.2.blossoms v)
            { q.1.1.2 with blossoms := (BK, 0) :: q.1.1.2.blossoms }
          | none =>
            match (outermostBlossoms q.1.1.2.blossoms).find? fun bz ↦
                q.1.2.2.contains (bz.1.headD 0) && decide (bz.2 = 0) with
            | some bz =>
              { q.1.1.2 with blossoms := q.1.1.2.blossoms.filter fun bz' ↦ decide (bz'.1 ≠ bz.1) }
            | none =>
              match minIntOption (dualCands1 q.1 ++ dualCands2 q.1 ++ dualCands3 q.1) with
              | none => { q.1.1.2 with done := 2 }
              | some delta => dualOp3Body (q.1, delta))
      (encPair encDualCtx (encList (encList encNat))) encDualState := by
  let encAll := encPair encDualCtx (encList (encList encNat))
  have hctx : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ q.1)
      encAll encDualCtx := fst _ _
  have hComps : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ q.2)
      encAll (encList (encList encNat)) := snd _ _
  have hG : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ q.1.1.1)
      encAll encWeightedGraph := ((fst _ _).comp (fst _ _)).comp hctx
  have hst : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ q.1.1.2)
      encAll encDualState := ((snd _ _).comp (fst _ _)).comp hctx
  have hD : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ q.1.2.1)
      encAll (encList encNat) := ((fst _ _).comp (snd _ _)).comp hctx
  have hA : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ q.1.2.2)
      encAll (encList encNat) := ((snd _ _).comp (snd _ _)).comp hctx
  have hy : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ q.1.1.2.y)
      encAll (encList encIntBin) := encDualState_y_polyTime hst
  have hbl : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦
        q.1.1.2.blossoms)
      encAll encBlossoms := encDualState_blossoms_polyTime hst
  have hdone : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ q.1.1.2.done)
      encAll encUnary := encDualState_done_polyTime hst
  have hOuts : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦
        outermostBlossoms q.1.1.2.blossoms)
      encAll encBlossoms := computableInPolyTime_outermostBlossoms.comp hbl
  have hrng : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦
        List.range q.1.1.1.numVerts)
      encAll (encList encNat) :=
    computableInPolyTime_rangeNat' (encWeightedGraph_numVerts_polyTime hG)
  have hDone1 : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦
        { q.1.1.2 with done := 1 }) encAll encDualState :=
    encDualState_mk_polyTime hy hbl (const 1)
  have hDone2 : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦
        { q.1.1.2 with done := 2 }) encAll encDualState :=
    encDualState_mk_polyTime hy hbl (const 2)
  have hFindK : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦
        q.2.find? fun K ↦ decide (1 < K.length))
      encAll (encOption (encList encNat)) :=
    findWithInput hComps
      (unary_lt.comp ((const 1).prod ((length_list encNat).comp (snd encAll (encList encNat)))))
  have hOp1Body : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ)) × List ℕ ↦
        let BK := (List.range r.1.1.1.1.numVerts).filter fun v ↦
          r.2.contains (repNode r.1.1.1.2.blossoms v)
        { r.1.1.1.2 with blossoms := (BK, 0) :: r.1.1.1.2.blossoms })
      (encPair encAll (encList encNat)) encDualState := by
    let encK := encPair encAll (encList encNat)
    have hBK : ComputableInPolyTime
        (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ)) × List ℕ ↦
          (List.range r.1.1.1.1.numVerts).filter fun v ↦
            r.2.contains (repNode r.1.1.1.2.blossoms v))
        encK (encList encNat) :=
      filterWithInput (hrng.comp (fst encAll (encList encNat)))
        (contains ((snd encAll (encList encNat)).comp (fst encK encNat))
          (computableInPolyTime_repNode.comp
            (((hbl.comp (fst encAll (encList encNat))).comp (fst encK encNat)).prod
              (snd encK encNat))))
    have hnewB : ComputableInPolyTime
        (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ)) × List ℕ ↦
          ((List.range r.1.1.1.1.numVerts).filter fun v ↦
            r.2.contains (repNode r.1.1.1.2.blossoms v), (0 : ℤ)))
        encK encBlossomElem := hBK.prod (const (0 : ℤ))
    exact encDualState_mk_polyTime (hy.comp (fst encAll (encList encNat)))
      (computableInPolyTime_cons' hnewB (hbl.comp (fst encAll (encList encNat))))
      (hdone.comp (fst encAll (encList encNat)))
  have hFindZeroA : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦
        (outermostBlossoms q.1.1.2.blossoms).find? fun bz ↦
          q.1.2.2.contains (bz.1.headD 0) && decide (bz.2 = 0))
      encAll (encOption encBlossomElem) :=
    findWithInput hOuts
      (bool_and.comp
        ((contains (hA.comp (fst encAll encBlossomElem))
          ((headD (encA := encNat) 0).comp
            ((fst (encList encNat) encIntBin).comp (snd encAll encBlossomElem)))).prod
         (computableInPolyTime_beq
           ((snd (encList encNat) encIntBin).comp (snd encAll encBlossomElem)) (const (0 : ℤ)))))
  have hOp2Body : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ)) ×
          (List ℕ × ℤ) ↦
        { r.1.1.1.2 with blossoms := r.1.1.1.2.blossoms.filter fun bz' ↦ decide (bz'.1 ≠ r.2.1) })
      (encPair encAll encBlossomElem) encDualState := by
    let encB := encPair encAll encBlossomElem
    have hfilt : ComputableInPolyTime
        (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ)) ×
            (List ℕ × ℤ) ↦
          r.1.1.1.2.blossoms.filter fun bz' ↦ decide (bz'.1 ≠ r.2.1))
        encB encBlossoms :=
      filterWithInput (hbl.comp (fst encAll encBlossomElem))
        (computableInPolyTime_bne
          ((fst (encList encNat) encIntBin).comp (snd encB encBlossomElem))
          ((fst (encList encNat) encIntBin).comp
            ((snd encAll encBlossomElem).comp (fst encB encBlossomElem))))
    exact encDualState_mk_polyTime (hy.comp (fst encAll encBlossomElem)) hfilt
      (hdone.comp (fst encAll encBlossomElem))
  have hC1 : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ dualCands1 q.1)
      encAll (encList encIntBin) := computableInPolyTime_dualCands1.comp hctx
  have hC2 : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ dualCands2 q.1)
      encAll (encList encIntBin) := computableInPolyTime_dualCands2.comp hctx
  have hC3 : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦ dualCands3 q.1)
      encAll (encList encIntBin) := computableInPolyTime_dualCands3.comp hctx
  have hMinDelta : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ) ↦
        minIntOption (dualCands1 q.1 ++ dualCands2 q.1 ++ dualCands3 q.1))
      encAll (encOption encIntBin) :=
    computableInPolyTime_minIntOption.comp
      ((listAppend encIntBin).comp (((listAppend encIntBin).comp (hC1.prod hC2)).prod hC3))
  have hOp3Body : ComputableInPolyTime
      (fun r : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ)) × ℤ ↦
        dualOp3Body (r.1.1, r.2))
      (encPair encAll encIntBin) encDualState :=
    computableInPolyTime_dualOp3Body.comp
      ((hctx.comp (fst encAll encIntBin)).prod (snd encAll encIntBin))
  let fOp3 : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ)) → DualState :=
    fun q ↦ (minIntOption (dualCands1 q.1 ++ dualCands2 q.1 ++ dualCands3 q.1)).elim
      { q.1.1.2 with done := 2 } fun delta ↦ dualOp3Body (q.1, delta)
  have hOp3 : ComputableInPolyTime fOp3 encAll encDualState :=
    optionElimWithInput hMinDelta hDone2 hOp3Body
  let fOp2 : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ)) → DualState :=
    fun q ↦ ((outermostBlossoms q.1.1.2.blossoms).find? fun bz ↦
        q.1.2.2.contains (bz.1.headD 0) && decide (bz.2 = 0)).elim (fOp3 q) fun bz ↦
      { q.1.1.2 with blossoms := q.1.1.2.blossoms.filter fun bz' ↦ decide (bz'.1 ≠ bz.1) }
  have hOp2 : ComputableInPolyTime fOp2 encAll encDualState :=
    optionElimWithInput hFindZeroA hOp3 hOp2Body
  let fOp1 : (((WeightedGraph × DualState) × (List ℕ × List ℕ)) × List (List ℕ)) → DualState :=
    fun q ↦ (q.2.find? fun K ↦ decide (1 < K.length)).elim (fOp2 q) fun K ↦
      let BK := (List.range q.1.1.1.numVerts).filter fun v ↦
        K.contains (repNode q.1.1.2.blossoms v)
      { q.1.1.2 with blossoms := (BK, 0) :: q.1.1.2.blossoms }
  have hOp1 : ComputableInPolyTime fOp1 encAll encDualState :=
    optionElimWithInput hFindK hOp2 hOp1Body
  have hMain := (computableInPolyTime_bne hdone (const 0)).ite hst
    (((listIsEmpty' encNat).comp hD).ite hDone1 hOp1)
  refine hMain.of_enc_eq fun q ↦ congrArg encDualState ?_
  dsimp only [Function.comp_apply, fOp1, fOp2, fOp3]
  by_cases h1 : q.1.1.2.done ≠ 0
  · simp [h1]
  · by_cases h2 : q.1.2.1.isEmpty = true
    · simp [h1, h2]
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases q.2.find? fun K ↦ decide (1 < K.length) with
      | some K => rfl
      | none =>
        dsimp only [Option.elim]
        cases (outermostBlossoms q.1.1.2.blossoms).find? fun bz ↦
            q.1.2.2.contains (bz.1.headD 0) && decide (bz.2 = 0) with
        | some bz => rfl
        | none =>
          dsimp only [Option.elim]
          cases minIntOption _ <;> rfl

private theorem computableInPolyTime_dualStep :
    ComputableInPolyTime (fun p : WeightedGraph × DualState ↦ dualStep p.1 p.2)
      (encPair encWeightedGraph encDualState) encDualState := by
  let encIn := encPair encWeightedGraph encDualState
  have hG : ComputableInPolyTime (fun p : WeightedGraph × DualState ↦ p.1)
      encIn encWeightedGraph := fst _ _
  have hst : ComputableInPolyTime (fun p : WeightedGraph × DualState ↦ p.2)
      encIn encDualState := snd _ _
  have hy := encDualState_y_polyTime hst
  have hbl := encDualState_blossoms_polyTime hst
  have hH := computableInPolyTime_contractedTightGraph.comp ((hG.prod hy).prod hbl)
  have hD := computableInPolyTime_computeD.comp hH
  have hA := computableInPolyTime_computeA.comp (hH.prod hD)
  have hComps := computableInPolyTime_computeDComps.comp (hH.prod hD)
  have hres := computableInPolyTime_dualStepCore.comp ((id'.prod (hD.prod hA)).prod hComps)
  exact hres.of_enc_eq fun _ ↦ congrArg encDualState rfl

/-! ### `runDualLoop` in Polynomial Time -/

/-- `G.numVerts` is bounded by the encoded length of `G`. -/
theorem numVerts_le_encWeightedGraph (G : WeightedGraph) :
    G.numVerts ≤ (encWeightedGraph G).length := by
  have h1 : (encWeightedGraph G).length =
      2 * (encUnary G.numVerts).length + 1 +
        (encList (encList (encOption encNat)) G.weight).length := by
    rw [encWeightedGraph_apply]; exact length_encPair _
  simp only [encUnary_apply, List.length_replicate] at h1
  omega

private theorem maxWeight_size_le_encWeightedGraph (G : WeightedGraph) :
    G.maxWeight.size ≤ (encWeightedGraph G).length := by
  rcases G.maxWeight_eq_zero_or_mem with h0 | ⟨row, hrow, w, hw, hval⟩
  · simp [h0]
  · rw [hval]
    have h1 : (encNat w).length ≤ (encOption encNat (some w)).length := by
      simp [encOption_some]
    have h2 := h1.trans (length_le_encList_of_mem (encOption encNat) hw)
    have h3 := h2.trans (length_le_encList_of_mem (encList (encOption encNat)) hrow)
    have h4 : (encList (encList (encOption encNat)) G.weight).length ≤
        (encWeightedGraph G).length := by
      rw [encWeightedGraph_apply, length_encPair]; dsimp only; omega
    rw [← length_encNat_eq_size]
    exact h3.trans h4

/-- Primal-dual loop `runDualLoop` is computable in polynomial time. -/
theorem computableInPolyTime_runDualLoop :
    ComputableInPolyTime runDualLoop encWeightedGraph encDualState := by
  have hcnt : ComputableInPolyTime (fun G : WeightedGraph ↦ dualStepBound G.numVerts)
      encWeightedGraph encUnary := by
    have hN := encWeightedGraph_numVerts_polyTime id'
    exact (unary_add' (unary_mul' (unary_add' hN (const 1))
      (unary_add' (unary_mul' (const 6) hN) (const 2))) (const 1)).of_enc_eq
      fun _ ↦ congrArg _ rfl
  have hinit : ComputableInPolyTime initDualState encWeightedGraph encDualState :=
    (encDualState_mk_polyTime
      (replicate (encWeightedGraph_numVerts_polyTime id') (const (0 : ℤ)))
      (const []) (const 0)).of_enc_eq fun _ ↦ congrArg _ rfl
  let inv (G : WeightedGraph) (i : ℕ) (st : DualState) : Prop :=
    st.y.length ≤ G.numVerts ∧
    st.blossoms.length ≤ i ∧
    (∀ bz ∈ st.blossoms, bz.1.length ≤ G.numVerts ∧ ∀ v ∈ bz.1, v < G.numVerts) ∧
    st.done ≤ 2 ∧
    max (maxDualAbs st) (2 * G.maxWeight + 1) ≤ 8 ^ i * (2 * G.maxWeight + 1)
  let sizeFn (G : WeightedGraph) : ℕ :=
    2000 * ((encWeightedGraph G).length + 1) ^ 5
  have hsz : PolyBounded (fun G : WeightedGraph ↦ (encWeightedGraph G).length) sizeFn :=
    PolyBounded.of_forall_le 2000 5 fun _ ↦ le_rfl
  exact (iterateWith_spec id' hcnt hinit computableInPolyTime_dualStep inv
    (fun G ↦ by
      have h0 := iter_dualStep_maxDualAbs_le G 0
      simp only [Function.iterate_zero, id_eq] at h0
      exact ⟨by simp [initDualState_y], by simp [initDualState_blossoms],
        fun _ h ↦ by simp [initDualState_blossoms] at h, by simp [initDualState_done], h0⟩)
    (fun G i st _ hI ↦ by
      have hs := dualStep_shape G hI.1 hI.2.2.1 hI.2.2.2.1
      have hm : max (maxDualAbs (dualStep G st)) (2 * G.maxWeight + 1) ≤
          8 ^ (i + 1) * (2 * G.maxWeight + 1) := by
        rw [pow_succ']
        calc _ ≤ 8 * max (maxDualAbs st) (2 * G.maxWeight + 1) := dualStep_maxDualAbs_le G st
          _ ≤ 8 * (8 ^ i * (2 * G.maxWeight + 1)) := Nat.mul_le_mul_left 8 hI.2.2.2.2
          _ = 8 * 8 ^ i * (2 * G.maxWeight + 1) := (Nat.mul_assoc ..).symm
      exact ⟨hs.1, hs.2.1.trans (Nat.add_le_add_right hI.2.1 1), hs.2.2.1, hs.2.2.2, hm⟩)
    hsz fun G i st hi hI ↦ by
      set L := (encWeightedGraph G).length
      set M := L + 1
      have hNL : G.numVerts ≤ L := numVerts_le_encWeightedGraph G
      have hWL : G.maxWeight.size ≤ L := maxWeight_size_le_encWeightedGraph G
      have hi_le : i ≤ 7 * M ^ 2 := by
        have : dualStepBound G.numVerts ≤ 7 * M ^ 2 := by
          rw [dualStepBound_eq]
          have h1 : G.numVerts + 1 ≤ M := by omega
          have h2 : 6 * G.numVerts + 2 ≤ 6 * M := by omega
          have h3 : (G.numVerts + 1) * (6 * G.numVerts + 2) ≤ M * (6 * M) :=
            Nat.mul_le_mul h1 h2
          have h4 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (Nat.succ_pos L)
          nlinarith
        omega
      have h2W_sz : (2 * G.maxWeight + 1).size ≤ L + 2 := by
        have h1 : 2 * G.maxWeight + 1 < 2 ^ (L + 2) := by
          have hlt : G.maxWeight < 2 ^ L := Nat.size_le.mp hWL
          have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
          omega
        exact Nat.size_le.mpr h1
      have h8i_sz : (8 ^ i).size ≤ 3 * i + 1 := by
        have h1 : 8 ^ i = 2 ^ (3 * i) := by rw [pow_mul]; rfl
        rw [h1, ← length_encNat_eq_size, length_encNat_two_pow]
      have hM_le_M2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
      have h1_le_M2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (Nat.succ_pos L)
      have hmax_sz : ∀ z : ℤ, z.natAbs ≤ maxDualAbs st →
          (encIntBin z).length ≤ 30 * M ^ 2 := by
        intro z hz
        rw [length_encIntBin]
        have hle : z.natAbs ≤ 8 ^ i * (2 * G.maxWeight + 1) :=
          hz.trans ((le_max_left _ _).trans hI.2.2.2.2)
        have hs1 := (Nat.size_le_size hle).trans (Nat.size_mul_le (8 ^ i) (2 * G.maxWeight + 1))
        omega
      have hy_len : (encList encIntBin st.y).length ≤ M * (61 * M ^ 2) := by
        have h1 := length_encList_le encIntBin st.y (b := 30 * M ^ 2) fun z hz ↦ by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
          have hget : st.y[k] = st.y.getD k 0 := (List.getD_eq_getElem st.y 0 hk).symm
          exact hmax_sz _ (hget ▸ getD_natAbs_le_maxDualAbs st k)
        exact h1.trans (Nat.mul_le_mul (hI.1.trans (by omega)) (by omega))
      have hbl_elem : ∀ bz ∈ st.blossoms,
          (encBlossomElem bz).length ≤ 40 * M ^ 2 := by
        intro bz hbz
        rw [length_encPair]
        have hB := length_encList_le encNat bz.1 (b := L) fun v hv ↦
          (length_encNat_le_self v).trans (le_of_lt ((hI.2.2.1 bz hbz).2 v hv) |>.trans hNL)
        have hB2 : (encList encNat bz.1).length ≤ M * (2 * M) :=
          hB.trans (Nat.mul_le_mul ((hI.2.2.1 bz hbz).1.trans (by omega)) (by omega))
        have hB3 : (encList encNat bz.1).length ≤ 2 * M ^ 2 := by
          simpa [pow_two, Nat.mul_left_comm, Nat.mul_assoc] using hB2
        have hz := hmax_sz bz.2 (blossom_natAbs_le_maxDualAbs hbz)
        omega
      have hbl_len : (encBlossoms st.blossoms).length ≤ (7 * M ^ 2) * (81 * M ^ 2) :=
        (length_encList_le _ st.blossoms hbl_elem).trans
          (Nat.mul_le_mul (hI.2.1.trans hi_le) (by omega))
      have hds_eq : (encDualState st).length =
          2 * (encList encIntBin st.y).length + 1 +
            (2 * (encBlossoms st.blossoms).length + 1 + st.done) := by
        rw [encDualState_apply, length_encPair, length_encPair,
          encUnary_apply, List.length_replicate]
      have hM3 : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by decide)
      have hM4 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by decide)
      have h1M5 : 1 ≤ M ^ 5 := Nat.one_le_pow 5 M (Nat.succ_pos L)
      have hy_le : (encList encIntBin st.y).length ≤ 61 * M ^ 5 := by
        calc _ ≤ 61 * M ^ 3 := by
              simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hy_len
          _ ≤ 61 * M ^ 5 := Nat.mul_le_mul_left 61 hM3
      have hbl_le : (encBlossoms st.blossoms).length ≤ 567 * M ^ 5 := by
        calc _ ≤ 567 * M ^ 4 := by
              have : (7 * M ^ 2) * (81 * M ^ 2) = 567 * M ^ 4 := by ring
              omega
          _ ≤ 567 * M ^ 5 := Nat.mul_le_mul_left 567 hM4
      have hdone_le : st.done ≤ 2 := hI.2.2.2.1
      change (encDualState st).length ≤ 2000 * M ^ 5
      omega).1.of_enc_eq fun _ ↦ congrArg _ rfl

end Papers.arxiv_2208_06847
