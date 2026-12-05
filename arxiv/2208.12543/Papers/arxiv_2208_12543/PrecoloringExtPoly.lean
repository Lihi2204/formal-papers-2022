module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.PrecoloringExtHard
public import Papers.arxiv_2208_12543.PrecoloringExtCore
public import Papers.arxiv_2208_12543.ListColoringMem
public import CslibFrontier.Computability.Complexity.Parameterized
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Precoloring Extension: Polynomial-Time Building Blocks & Generic FPT Odometer (Appendix C.2)

This module proves the full Appendix C.2 corollary of Bodlaender, Groenland, and Pilipczuk
(`arXiv:2208.12543`):

* `precoloring_vc_fpt`: `PrecoloringExtension` parameterized by `vertexCoverNum` belongs to `FPT`.
* `precoloring_mod_even_mem`: for every `d ≥ 2`, `PrecoloringExtension` parameterized by
  `graphModToTreedepth d` belongs to `W[2d - 2]`.
* `cor_precoloring_extension`: unified statement combining `precoloring_vc_fpt`,
  `precoloring_mod_odd_hard`, and `precoloring_mod_even_mem`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

/-! ### Part 1: Polynomial-time building blocks -/

section PolyPrecol

private theorem poly_anyWithInput {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} {p : α × β → Bool}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hp : ComputableInPolyTime p (encPair encA encB) encBool) :
    ComputableInPolyTime (fun a => (f a).any fun b => p (a, b)) encA encBool :=
  ComputableInPolyTime.anyWithInput (test := fun a b => p (a, b)) hf hp

private theorem poly_allWithInput {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} {p : α × β → Bool}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hp : ComputableInPolyTime p (encPair encA encB) encBool) :
    ComputableInPolyTime (fun a => (f a).all fun b => p (a, b)) encA encBool :=
  ComputableInPolyTime.allWithInput (test := fun a b => p (a, b)) hf hp

private theorem poly_filterWithInput {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} {p : α × β → Bool}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hp : ComputableInPolyTime p (encPair encA encB) encBool) :
    ComputableInPolyTime (fun a => (f a).filter fun b => p (a, b)) encA (encList encB) :=
  ComputableInPolyTime.filterWithInput (test := fun a b => p (a, b)) hf hp

public theorem poly_precolGraph :
    ComputableInPolyTime PrecoloringInstance.graph encPrecoloring encGraph :=
  computableInPolyTime_precoloringGraph ComputableInPolyTime.id'

public theorem poly_precolColors :
    ComputableInPolyTime PrecoloringInstance.colors encPrecoloring (encList encNat) :=
  computableInPolyTime_precoloringColors ComputableInPolyTime.id'

public theorem poly_precolPrecoloring :
    ComputableInPolyTime PrecoloringInstance.precoloring encPrecoloring
      (encList (encPair encNat encNat)) :=
  computableInPolyTime_precoloringPartial ComputableInPolyTime.id'

private theorem computableInDegree_graphFields :
    ComputableInDegree (fun G : Cslib.Complexity.Graph => (G.vertices, G.edges))
      encGraph (encPair (encList encNat) (encList (encPair encNat encNat))) 1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

public theorem poly_graphVertices :
    ComputableInPolyTime Cslib.Complexity.Graph.vertices encGraph (encList encNat) :=
  (ComputableInDegree.fst' computableInDegree_graphFields).computableInPolyTime

public theorem poly_graphEdges :
    ComputableInPolyTime Cslib.Complexity.Graph.edges encGraph
      (encList (encPair encNat encNat)) :=
  (ComputableInDegree.snd' computableInDegree_graphFields).computableInPolyTime

public theorem poly_nat_mem {γ : Type} {encγ : γ ↪ List Bool}
    {fl : γ → List ℕ} {fx : γ → ℕ}
    (hfl : ComputableInPolyTime fl encγ (encList encNat))
    (hfx : ComputableInPolyTime fx encγ encNat) :
    ComputableInPolyTime (fun a => decide (fx a ∈ fl a)) encγ encBool := by
  have hany := poly_anyWithInput hfl
    (poly_binary_beq (ComputableInPolyTime.snd encγ encNat)
      (hfx.comp (ComputableInPolyTime.fst encγ encNat)))
  refine hany.of_enc_eq fun a => congrArg encBool (Bool.eq_iff_iff.2 ?_)
  simp only [decide_eq_true_eq, List.any_eq_true, beq_iff_eq, Function.comp_apply]
  exact ⟨fun h => ⟨fx a, h, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ hy⟩

public theorem poly_list_isEmpty {α γ : Type} {encA : α ↪ List Bool} {encγ : γ ↪ List Bool}
    {f : γ → List α} (hf : ComputableInPolyTime f encγ (encList encA)) :
    ComputableInPolyTime (fun a => (f a).isEmpty) encγ encBool := by
  have hlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encA).comp hf)
  refine (poly_binary_beq hlen (ComputableInPolyTime.const 0)).of_enc_eq fun a =>
    congrArg encBool (Bool.eq_iff_iff.2 ?_)
  cases h : f a <;> simp [h]

public theorem poly_listNat_dedup {γ : Type} {encγ : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encγ (encList encNat)) :
    ComputableInPolyTime (fun a => (f a).dedup) encγ (encList encNat) := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hlen := (ComputableInPolyTime.length_list encNat).comp hf
  have hrange := ComputableInPolyTime.range.comp hlen
  have hfilt : ComputableInPolyTime
      (fun x => (List.range (f x).length).filter fun i =>
        !((List.range (f x).length).any fun j =>
          decide (i < j) && ((f x).getD i 0 == (f x).getD j 0)))
      encγ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrange ?_
    let enc1 := encPair encγ encUnary
    have hx1 : ComputableInPolyTime (fun p : γ × ℕ => p.1) enc1 encγ :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun p : γ × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    refine poly_bool_not (ComputableInPolyTime.anyWithInput (hrange.comp hx1) ?_)
    let enc2 := encPair enc1 encUnary
    have hp2 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => q.1) enc2 enc1 :=
      ComputableInPolyTime.fst _ _
    have hx2 := hx1.comp hp2
    have hi2 := hi1.comp hp2
    have hj2 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => q.2) enc2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hlt := poly_binary_le
      (ComputableInPolyTime.binary_add' (hb.comp hi2) (ComputableInPolyTime.const 1))
      (hb.comp hj2)
    have hgi := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hf.comp hx2) hi2
    have hgj := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hf.comp hx2) hj2
    exact (poly_bool_and hlt (poly_binary_beq hgi hgj)).of_enc_eq fun q => congrArg encBool <| by
      dsimp only [Function.comp_apply]
      have h1 : decide (q.1.2 + 1 ≤ q.2) = decide (q.1.2 < q.2) :=
        Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; omega)
      rw [h1]
  have hmap : ComputableInPolyTime
      (fun x => ((List.range (f x).length).filter fun i =>
        !((List.range (f x).length).any fun j =>
          decide (i < j) && ((f x).getD i 0 == (f x).getD j 0))).map
        fun i => (f x).getD i 0) encγ (encList encNat) :=
    ComputableInPolyTime.mapWithInput hfilt
      (ComputableInPolyTime.listGetDWithInput (fallback := 0)
        (hf.comp (ComputableInPolyTime.fst encγ encUnary))
        (ComputableInPolyTime.snd encγ encUnary))
  have hdedup_eq : ∀ l : List ℕ, ((List.range l.length).filter fun i =>
        !((List.range l.length).any fun j =>
          decide (i < j) && (l.getD i 0 == l.getD j 0))).map
        (fun i => l.getD i 0) = l.dedup := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hrange' : List.range (x :: xs).length = 0 :: (List.range xs.length).map Nat.succ := by
        rw [List.length_cons, List.range_succ_eq_map]
      rw [hrange', List.filter_cons]
      have h0 : (!((0 :: (List.range xs.length).map Nat.succ).any fun j =>
          decide (0 < j) && ((x :: xs).getD 0 0 == (x :: xs).getD j 0))) =
          decide (x ∉ xs) := by
        apply Bool.eq_iff_iff.2
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_cons, Bool.or_eq_true,
          List.any_eq_true, List.mem_map, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, not_or, not_exists, not_and]
        constructor
        · rintro ⟨_, h2⟩ hmem
          obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hmem
          refine h2 (k + 1) ⟨k, hk, rfl⟩ (Nat.succ_pos k) ?_
          rw [List.getD_eq_getElem (x :: xs) 0 (Nat.succ_lt_succ hk)]
          exact hkx.symm
        · intro hnot
          refine ⟨by omega, fun j ⟨k, hk, hjk⟩ _ heq => ?_⟩
          subst hjk
          rw [List.getD_eq_getElem (x :: xs) 0 (Nat.succ_lt_succ hk)] at heq
          simp only [List.getD_cons_zero, List.getElem_cons_succ] at heq
          exact hnot (heq ▸ List.getElem_mem hk)
      have htail :
          (((List.range xs.length).map Nat.succ).filter fun i =>
            !((0 :: (List.range xs.length).map Nat.succ).any fun j =>
              decide (i < j) && ((x :: xs).getD i 0 == (x :: xs).getD j 0))).map
            (fun i => (x :: xs).getD i 0) = xs.dedup := by
        rw [List.filter_map, List.map_map, ← ih]
        congr 1; apply List.filter_congr; intro i _
        have h0lt : decide (i + 1 < 0) = false := by simp
        simp only [Function.comp_apply, List.any_cons, h0lt, Bool.false_and, Bool.false_or,
          List.any_map]
        congr 1
      rw [h0]
      by_cases hmem : x ∈ xs
      · simp only [hmem, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, htail]
        exact (List.dedup_cons_of_mem hmem).symm
      · simp only [hmem, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, htail]
        exact (List.dedup_cons_of_notMem hmem).symm
  exact hmap.of_enc_eq fun a => congrArg (encList encNat) (hdedup_eq (f a)).symm

private theorem poly_parentOf_tbl :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (ElimForestData.mk p.1 0).parentOf p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  let enc0 := encPair (encList (encPair encNat encNat)) encNat
  have hP : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1) enc0
      (encList (encPair encNat encNat)) := ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.2) enc0 encNat :=
    ComputableInPolyTime.snd _ _
  have hfilt : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => (p.1.filter fun q => q.1 == p.2).map Prod.snd)
      enc0 (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.filterWithInput hP
        (poly_binary_beq
          ((ComputableInPolyTime.fst encNat encNat).comp
            (ComputableInPolyTime.snd enc0 (encPair encNat encNat)))
          (hu.comp (ComputableInPolyTime.fst enc0 (encPair encNat encNat)))))
      ((ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd enc0 (encPair encNat encNat)))
  have hget := ComputableInPolyTime.listGetDWithInput (fallback := 0) hfilt
    (ComputableInPolyTime.const (encOut := encUnary) 0)
  refine (ComputableInPolyTime.ite (poly_list_isEmpty hfilt) hu hget).of_enc_eq fun ⟨P, u⟩ =>
    congrArg encNat <| by
      dsimp only [ElimForestData.parentOf_eq, Function.comp_apply]
      induction P with
      | nil => simp
      | cons q qs ih =>
        simp only [List.find?_cons, List.filter_cons]
        by_cases h : q.1 = u
        · simp [h]
        · have hbeq : (q.1 == u) = false := beq_eq_false_iff_ne.2 h
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          exact ih

public theorem poly_isAdjB_apply {γ : Type} {encγ : γ ↪ List Bool}
    {fG : γ → Cslib.Complexity.Graph} {fu fv : γ → ℕ}
    (hG : ComputableInPolyTime fG encγ encGraph)
    (hu : ComputableInPolyTime fu encγ encNat)
    (hv : ComputableInPolyTime fv encγ encNat) :
    ComputableInPolyTime (fun a => isAdjB (fG a) (fu a) (fv a)) encγ encBool := by
  have hne := poly_bool_not (poly_binary_beq hu hv)
  have hE := poly_graphEdges.comp hG
  have hany := poly_anyWithInput hE (by
    have ha := ComputableInPolyTime.fst encγ (encPair encNat encNat)
    have he := ComputableInPolyTime.snd encγ (encPair encNat encNat)
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    exact poly_bool_or
      (poly_bool_and (poly_binary_beq he1 (hu.comp ha)) (poly_binary_beq he2 (hv.comp ha)))
      (poly_bool_and (poly_binary_beq he1 (hv.comp ha)) (poly_binary_beq he2 (hu.comp ha))))
  exact (poly_bool_and hne hany).of_enc_eq fun a => congrArg encBool <| by
    simp only [isAdjB_eq]; rfl

public theorem poly_precolValidB :
    ComputableInPolyTime (fun p : PrecoloringInstance × List ℕ => precolValidB p.1 p.2)
      (encPair encPrecoloring (encList encNat)) encBool := by
  let enc0 := encPair encPrecoloring (encList encNat)
  have hI : ComputableInPolyTime (fun p : PrecoloringInstance × List ℕ => p.1) enc0
      encPrecoloring :=
    ComputableInPolyTime.fst _ _
  have hC : ComputableInPolyTime (fun p : PrecoloringInstance × List ℕ => p.2) enc0
      (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hG := poly_precolGraph.comp hI
  have hV := poly_graphVertices.comp hG
  have hPre := poly_precolPrecoloring.comp hI
  let enc1 := encPair enc0 (encPair encNat encNat)
  have ha1 := ComputableInPolyTime.fst enc0 (encPair encNat encNat)
  have hp1 := ComputableInPolyTime.snd enc0 (encPair encNat encNat)
  have hp11 := (ComputableInPolyTime.fst encNat encNat).comp hp1
  have hp12 := (ComputableInPolyTime.snd encNat encNat).comp hp1
  have hpV := poly_nat_mem (hV.comp ha1) hp11
  have hpC := poly_nat_mem (hC.comp ha1) hp12
  have hallQ := poly_allWithInput (hPre.comp ha1) (by
    have hb2 := ComputableInPolyTime.fst enc1 (encPair encNat encNat)
    have hq2 := ComputableInPolyTime.snd enc1 (encPair encNat encNat)
    have hq21 := (ComputableInPolyTime.fst encNat encNat).comp hq2
    have hq22 := (ComputableInPolyTime.snd encNat encNat).comp hq2
    have hqV := poly_nat_mem (hV.comp (ha1.comp hb2)) hq21
    have hfun := poly_bool_or
      (poly_bool_not (poly_binary_beq (hp11.comp hb2) hq21))
      (poly_binary_beq (hp12.comp hb2) hq22)
    have hadj := poly_bool_or
      (poly_bool_not (poly_isAdjB_apply (hG.comp (ha1.comp hb2)) (hp11.comp hb2) hq21))
      (poly_bool_not (poly_binary_beq (hp12.comp hb2) hq22))
    exact poly_bool_or (poly_bool_not hqV) (poly_bool_and hfun hadj))
  have hbody := poly_bool_or (poly_bool_not hpV) (poly_bool_and hpC hallQ)
  exact (poly_allWithInput hPre hbody).of_enc_eq fun _ => rfl

/-- Bundled context `(I, colors, parents, V)` for polynomial-time subtree precoloring extension. -/
public abbrev ExtCtx := (PrecoloringInstance × List ℕ) × (List (ℕ × ℕ) × List ℕ)

/-- Binary encoding of `ExtCtx`. -/
@[expose] public def encExtCtx : ExtCtx ↪ List Bool :=
  encPair (encPair encPrecoloring (encList encNat))
    (encPair (encList (encPair encNat encNat)) (encList encNat))

private theorem poly_extendSubtree : ∀ depth : ℕ, ComputableInPolyTime
      (fun q : ExtCtx × (ℕ × List (ℕ × ℕ)) =>
        extendSubtree q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 depth q.2.1 q.2.2)
      (encPair encExtCtx (encPair encNat (encList (encPair encNat encNat)))) encBool
  | 0 => ComputableInPolyTime.const false
  | depth + 1 => by
    let encArg := encPair encExtCtx (encPair encNat (encList (encPair encNat encNat)))
    have hCtx : ComputableInPolyTime (fun q : ExtCtx × (ℕ × List (ℕ × ℕ)) => q.1)
        encArg encExtCtx :=
      ComputableInPolyTime.fst _ _
    have hI : ComputableInPolyTime (fun q : ExtCtx × (ℕ × List (ℕ × ℕ)) => q.1.1.1) encArg
        encPrecoloring :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hCtx)
    have hRem : ComputableInPolyTime (fun q : ExtCtx × (ℕ × List (ℕ × ℕ)) => q.1.1.2) encArg
        (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hCtx)
    have hP : ComputableInPolyTime (fun q : ExtCtx × (ℕ × List (ℕ × ℕ)) => q.1.2.1) encArg
        (encList (encPair encNat encNat)) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hCtx)
    have hC : ComputableInPolyTime (fun q : ExtCtx × (ℕ × List (ℕ × ℕ)) => q.1.2.2) encArg
        (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hCtx)
    have hu : ComputableInPolyTime (fun q : ExtCtx × (ℕ × List (ℕ × ℕ)) => q.2.1) encArg encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hFix : ComputableInPolyTime (fun q : ExtCtx × (ℕ × List (ℕ × ℕ)) => q.2.2) encArg
        (encList (encPair encNat encNat)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hPreU : ComputableInPolyTime
        (fun q : ExtCtx × (ℕ × List (ℕ × ℕ)) =>
          (q.1.1.1.precoloring.filter fun p => p.1 == q.2.1).map Prod.snd)
        encArg (encList encNat) :=
      ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.filterWithInput (poly_precolPrecoloring.comp hI)
          (poly_binary_beq
            ((ComputableInPolyTime.fst encNat encNat).comp
              (ComputableInPolyTime.snd encArg (encPair encNat encNat)))
            (hu.comp (ComputableInPolyTime.fst encArg (encPair encNat encNat)))))
        ((ComputableInPolyTime.snd encNat encNat).comp
          (ComputableInPolyTime.snd encArg (encPair encNat encNat)))
    have hAvail := ComputableInPolyTime.ite (poly_list_isEmpty hPreU) hC hPreU
    have hCh : ComputableInPolyTime
        (fun q : ExtCtx × (ℕ × List (ℕ × ℕ)) =>
          q.1.1.2.filter fun v => v != q.2.1 && (ElimForestData.mk q.1.2.1 0).parentOf v == q.2.1)
        encArg (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hRem ?_
      have hq1 := ComputableInPolyTime.fst encArg encNat
      have hv1 := ComputableInPolyTime.snd encArg encNat
      exact poly_bool_and (poly_bool_not (poly_binary_beq hv1 (hu.comp hq1)))
        (poly_binary_beq (poly_parentOf_tbl.comp ((hP.comp hq1).prod hv1)) (hu.comp hq1))
    have hRec := poly_extendSubtree depth
    let enc1 := encPair encArg encNat
    have hq1 := ComputableInPolyTime.fst encArg encNat
    have hc1 := ComputableInPolyTime.snd encArg encNat
    have hcInC := poly_nat_mem (hC.comp hq1) hc1
    have hFixOk := poly_allWithInput (hFix.comp hq1) (by
      have hqc := ComputableInPolyTime.fst enc1 (encPair encNat encNat)
      have hp := ComputableInPolyTime.snd enc1 (encPair encNat encNat)
      exact poly_bool_or
        (poly_bool_not (poly_isAdjB_apply (poly_precolGraph.comp (hI.comp (hq1.comp hqc)))
          (hu.comp (hq1.comp hqc)) ((ComputableInPolyTime.fst encNat encNat).comp hp)))
        (poly_bool_not (poly_binary_beq (hc1.comp hqc)
          ((ComputableInPolyTime.snd encNat encNat).comp hp))))
    have hChOk := poly_allWithInput (hCh.comp hq1) (by
      have hqc := ComputableInPolyTime.fst enc1 encNat
      have hv := ComputableInPolyTime.snd enc1 encNat
      have hNewFix := ComputableInPolyTime.cons'
        ((hu.comp (hq1.comp hqc)).prod (hc1.comp hqc)) (hFix.comp (hq1.comp hqc))
      exact hRec.comp ((hCtx.comp (hq1.comp hqc)).prod (hv.prod hNewFix)))
    have hbody := poly_bool_and (poly_bool_and hcInC hFixOk) hChOk
    exact (poly_anyWithInput hAvail hbody).of_enc_eq fun q => congrArg encBool <| by
      dsimp only [extendSubtree_zero, extendSubtree_succ, Function.comp_apply, bne]

public theorem poly_extendForest (d : ℕ) :
    ComputableInPolyTime
      (fun q : ExtCtx × List (ℕ × ℕ) =>
        extendForest d q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair encExtCtx (encList (encPair encNat encNat))) encBool := by
  let encArg := encPair encExtCtx (encList (encPair encNat encNat))
  have hCtx : ComputableInPolyTime (fun q : ExtCtx × List (ℕ × ℕ) => q.1) encArg encExtCtx :=
    ComputableInPolyTime.fst _ _
  have hI : ComputableInPolyTime (fun q : ExtCtx × List (ℕ × ℕ) => q.1.1.1) encArg encPrecoloring :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hCtx)
  have hRem : ComputableInPolyTime (fun q : ExtCtx × List (ℕ × ℕ) => q.1.1.2) encArg
      (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hCtx)
  have hP : ComputableInPolyTime (fun q : ExtCtx × List (ℕ × ℕ) => q.1.2.1) encArg
      (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hCtx)
  have hC : ComputableInPolyTime (fun q : ExtCtx × List (ℕ × ℕ) => q.1.2.2) encArg
      (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hCtx)
  have hW : ComputableInPolyTime (fun q : ExtCtx × List (ℕ × ℕ) => q.2) encArg
      (encList (encPair encNat encNat)) := ComputableInPolyTime.snd _ _
  have hWok := poly_allWithInput hW (by
    let enc1 := encPair encArg (encPair encNat encNat)
    have hq1 := ComputableInPolyTime.fst encArg (encPair encNat encNat)
    have hp1 := ComputableInPolyTime.snd encArg (encPair encNat encNat)
    have hp11 := (ComputableInPolyTime.fst encNat encNat).comp hp1
    have hp12 := (ComputableInPolyTime.snd encNat encNat).comp hp1
    have hcC := poly_nat_mem (hC.comp hq1) hp12
    have hPre := poly_allWithInput (poly_precolPrecoloring.comp (hI.comp hq1)) (by
      have hb := ComputableInPolyTime.fst enc1 (encPair encNat encNat)
      have hq := ComputableInPolyTime.snd enc1 (encPair encNat encNat)
      exact poly_bool_or
        (poly_bool_not (poly_binary_beq ((ComputableInPolyTime.fst encNat encNat).comp hq)
          (hp11.comp hb)))
        (poly_binary_beq (hp12.comp hb) ((ComputableInPolyTime.snd encNat encNat).comp hq)))
    have hProp := poly_allWithInput (hW.comp hq1) (by
      have hb := ComputableInPolyTime.fst enc1 (encPair encNat encNat)
      have hq := ComputableInPolyTime.snd enc1 (encPair encNat encNat)
      exact poly_bool_or
        (poly_bool_not (poly_isAdjB_apply (poly_precolGraph.comp (hI.comp (hq1.comp hb)))
          (hp11.comp hb) ((ComputableInPolyTime.fst encNat encNat).comp hq)))
        (poly_bool_not (poly_binary_beq (hp12.comp hb)
          ((ComputableInPolyTime.snd encNat encNat).comp hq))))
    exact poly_bool_and (poly_bool_and hcC hPre) hProp)
  have hRoots := poly_filterWithInput hRem (by
    have hq1 := ComputableInPolyTime.fst encArg encNat
    have hr1 := ComputableInPolyTime.snd encArg encNat
    exact poly_binary_beq (poly_parentOf_tbl.comp ((hP.comp hq1).prod hr1)) hr1)
  have hTrees := poly_allWithInput hRoots (by
    have hq1 := ComputableInPolyTime.fst encArg encNat
    have hr1 := ComputableInPolyTime.snd encArg encNat
    exact (poly_extendSubtree d).comp ((hCtx.comp hq1).prod (hr1.prod (hW.comp hq1))))
  exact (poly_bool_and hWok hTrees).of_enc_eq fun _ => rfl

/-- Non-recursive list formulation of `odomInc` (agrees with `odomInc` on equal-length lists). -/
private def odomIncFlat (bs xs : List ℕ) : Option (List ℕ) :=
  let n := bs.length
  if xs.length != n then none
  else
    let cands := (List.range n).filter fun i => decide (xs.getD i 0 + 1 < bs.getD i 0)
    if cands.isEmpty then none
    else
      let idx := cands.getD 0 0
      some ((List.range n).map fun j =>
        if j < idx then 0
        else if j == idx then xs.getD j 0 + 1
        else xs.getD j 0)

private theorem odomIncFlat_eq_of_length_eq :
    ∀ {bs xs : List ℕ}, xs.length = bs.length → odomIncFlat bs xs = odomInc bs xs
  | [], [], _ => by simp [odomIncFlat, odomInc]
  | b :: bs, x :: xs, hlen => by
    have hlen' : xs.length = bs.length := by simpa using hlen
    unfold odomIncFlat
    simp only [List.length_cons, hlen', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hrange : List.range (bs.length + 1) = 0 :: (List.range bs.length).map Nat.succ := by
      rw [List.range_succ_eq_map]
    simp only [hrange, List.filter_cons, List.getD_cons_zero]
    by_cases hlt : x + 1 < b
    · simp only [hlt, decide_true, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
        List.getD_cons_zero, List.map_cons, lt_self_iff_false, beq_self_eq_true, odomInc_cons]
      congr 1; congr 1
      rw [List.map_map]
      refine List.ext_getElem (by simp [hlen']) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte, beq_iff_eq]
      exact List.getD_eq_getElem xs 0 hi2
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, odomInc_cons]
      have hfilt : ((List.range bs.length).map Nat.succ).filter
          (fun i => decide ((x :: xs).getD i 0 + 1 < (b :: bs).getD i 0)) =
          ((List.range bs.length).filter fun i =>
            decide (xs.getD i 0 + 1 < bs.getD i 0)).map Nat.succ := by
        rw [List.filter_map]; rfl
      rw [hfilt]
      have ih := odomIncFlat_eq_of_length_eq hlen'
      unfold odomIncFlat at ih
      simp only [hlen', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ih
      rw [← ih]
      set c := (List.range bs.length).filter fun i => decide (xs.getD i 0 + 1 < bs.getD i 0)
      cases hc : c with
      | nil => simp
      | cons k ks =>
        simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.getD_cons_zero, Option.map_some, Option.some.injEq, List.map_cons, Nat.zero_lt_succ]
        congr 1
        rw [List.map_map]
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply, Nat.succ_lt_succ_iff, beq_iff_eq, Nat.succ_inj,
          List.getD_cons_succ]

private theorem poly_odomIncFlat :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => odomIncFlat p.1 p.2)
      (encPair (encList encNat) (encList encNat)) (encOption (encList encNat)) := by
  let enc0 := encPair (encList encNat) (encList encNat)
  have hb := ComputableInPolyTime.unary_to_binary
  have hbs : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1) enc0 (encList encNat) :=
    ComputableInPolyTime.fst _ _
  have hxs : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2) enc0 (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hnU := (ComputableInPolyTime.length_list encNat).comp hbs
  have hmU := (ComputableInPolyTime.length_list encNat).comp hxs
  have hneLen := poly_bool_not (poly_binary_beq (hb.comp hmU) (hb.comp hnU))
  have hrange := ComputableInPolyTime.range.comp hnU
  have hcands : ComputableInPolyTime
      (fun p : List ℕ × List ℕ =>
        (List.range p.1.length).filter fun i => decide (p.2.getD i 0 + 1 < p.1.getD i 0))
      enc0 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrange ?_
    have hp1 := ComputableInPolyTime.fst enc0 encUnary
    have hi1 := ComputableInPolyTime.snd enc0 encUnary
    have hxi := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hxs.comp hp1) hi1
    have hbi := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hbs.comp hp1) hi1
    exact (poly_binary_le
      (ComputableInPolyTime.binary_add' hxi (ComputableInPolyTime.const 2)) hbi).of_enc_eq
      fun q => congrArg encBool (Bool.eq_iff_iff.2 (by
        dsimp only [Function.comp_apply]; simp only [decide_eq_true_eq]; omega))
  have hidx := ComputableInPolyTime.listGetDWithInput (fallback := 0) hcands
    (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hnew : ComputableInPolyTime
      (fun p : List ℕ × List ℕ =>
        let cands := (List.range p.1.length).filter fun i =>
          decide (p.2.getD i 0 + 1 < p.1.getD i 0)
        let idx := cands.getD 0 0
        (List.range p.1.length).map fun j =>
          if j < idx then 0
          else if j == idx then p.2.getD j 0 + 1
          else p.2.getD j 0)
      enc0 (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    have hp1 := ComputableInPolyTime.fst enc0 encUnary
    have hj1 := ComputableInPolyTime.snd enc0 encUnary
    have hidx1 := hidx.comp hp1
    have hlt : ComputableInPolyTime
        (fun q : (List ℕ × List ℕ) × ℕ =>
          decide (q.2 < ((List.range q.1.1.length).filter fun i =>
            decide (q.1.2.getD i 0 + 1 < q.1.1.getD i 0)).getD 0 0))
        (encPair enc0 encUnary) encBool :=
      (poly_binary_le
        (ComputableInPolyTime.binary_add' (hb.comp hj1) (ComputableInPolyTime.const 1))
        (hb.comp hidx1)).of_enc_eq fun q => congrArg encBool (Bool.eq_iff_iff.2 (by
          dsimp only [Function.comp_apply]; simp only [decide_eq_true_eq]; omega))
    have heq := poly_binary_beq (hb.comp hj1) (hb.comp hidx1)
    have hxj := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hxs.comp hp1) hj1
    have hxj1 := ComputableInPolyTime.binary_add' hxj (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.ite hlt (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.ite heq hxj1 hxj)).of_enc_eq fun _ => congrArg encNat <| by
        simp only [Function.comp_apply, decide_eq_true_eq]
  have hsome := (ComputableInPolyTime.optionSome (encList encNat)).comp hnew
  have hnone := ComputableInPolyTime.const (encIn := enc0) (encOut := encOption (encList encNat))
    none
  exact (ComputableInPolyTime.ite hneLen hnone
    (ComputableInPolyTime.ite (poly_list_isEmpty hcands) hnone hsome)).of_enc_eq fun p =>
    congrArg (encOption (encList encNat)) <| by
      unfold odomIncFlat; rfl

private theorem poly_peelUnprecoloredStep :
    ComputableInPolyTime
      (fun q : (PrecoloringInstance × List (ℕ × ℕ)) × List ℕ =>
        peelUnprecoloredStep q.1.1 q.1.2 q.2)
      (encPair (encPair encPrecoloring (encList (encPair encNat encNat))) (encList encNat))
      (encList encNat) := by
  let enc0 := encPair (encPair encPrecoloring (encList (encPair encNat encNat))) (encList encNat)
  have hI : ComputableInPolyTime (fun q : (PrecoloringInstance × List (ℕ × ℕ)) × List ℕ => q.1.1)
      enc0 encPrecoloring :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hP : ComputableInPolyTime (fun q : (PrecoloringInstance × List (ℕ × ℕ)) × List ℕ => q.1.2)
      enc0 (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hR : ComputableInPolyTime (fun q : (PrecoloringInstance × List (ℕ × ℕ)) × List ℕ => q.2)
      enc0 (encList encNat) := ComputableInPolyTime.snd _ _
  refine (ComputableInPolyTime.filterWithInput hR ?_).of_enc_eq fun _ => rfl
  let enc1 := encPair enc0 encNat
  have hq1 := ComputableInPolyTime.fst enc0 encNat
  have hv1 := ComputableInPolyTime.snd enc0 encNat
  have hpre := poly_anyWithInput (poly_precolPrecoloring.comp (hI.comp hq1)) (by
    have hb := ComputableInPolyTime.fst enc1 (encPair encNat encNat)
    have hp := ComputableInPolyTime.snd enc1 (encPair encNat encNat)
    exact poly_binary_beq ((ComputableInPolyTime.fst encNat encNat).comp hp) (hv1.comp hb))
  have hch := poly_anyWithInput (hR.comp hq1) (by
    have hb := ComputableInPolyTime.fst enc1 encNat
    have hw := ComputableInPolyTime.snd enc1 encNat
    exact poly_bool_and (poly_bool_not (poly_binary_beq hw (hv1.comp hb)))
      (poly_binary_beq (poly_parentOf_tbl.comp ((hP.comp (hq1.comp hb)).prod hw)) (hv1.comp hb)))
  exact (poly_bool_or hpre hch).of_enc_eq fun _ => rfl

private theorem poly_peelUnprecolored : ∀ d : ℕ, ComputableInPolyTime
      (fun q : (PrecoloringInstance × List (ℕ × ℕ)) × List ℕ =>
        peelUnprecolored d q.1.1 q.1.2 q.2)
      (encPair (encPair encPrecoloring (encList (encPair encNat encNat))) (encList encNat))
      (encList encNat)
  | 0 => ComputableInPolyTime.snd _ _
  | d + 1 => by
    have ih := poly_peelUnprecolored d
    refine (poly_peelUnprecoloredStep.comp ((ComputableInPolyTime.fst _ _).prod ih)).of_enc_eq
      fun q => congrArg (encList encNat) <| by
        simp only [peelUnprecolored_eq, Function.comp_apply, Function.iterate_succ_apply']

public theorem poly_precolPeelToListCol (d : ℕ) :
    ComputableInPolyTime
      (fun I : PrecoloringInstance =>
        let rem := approxModRem d I.graph
        let W := (approxModTreedepth d I.graph).1
        let P := (approxModTreedepth d I.graph).2
        precolPeelToListCol d I W rem P I.colors.dedup)
      encPrecoloring encListColoring := by
  have hG := poly_precolGraph
  have hPre := poly_precolPrecoloring
  have hV := poly_graphVertices.comp hG
  have hE := poly_graphEdges.comp hG
  have hRem := (computableInPolyTime_approxModRem d).comp hG
  have hMod := (computableInPolyTime_approxModTreedepth d).comp hG
  have hW := (ComputableInPolyTime.fst _ _).comp hMod
  have hP := (ComputableInPolyTime.snd _ _).comp hMod
  have hC := poly_listNat_dedup poly_precolColors
  have hValid := poly_precolValidB.comp (ComputableInPolyTime.id'.prod hC)
  have hRem' := (poly_peelUnprecolored d).comp ((ComputableInPolyTime.id'.prod hP).prod hRem)
  have hKeepV : ComputableInPolyTime
      (fun I : PrecoloringInstance =>
        ((approxModTreedepth d I.graph).1 ++
          peelUnprecolored d I (approxModTreedepth d I.graph).2 (approxModRem d I.graph)).filter
          fun v => !I.precoloring.any fun p => p.1 == v)
      encPrecoloring (encList encNat) := by
    let enc1 := encPair encPrecoloring encNat
    have hI1 := ComputableInPolyTime.fst encPrecoloring encNat
    have hv1 := ComputableInPolyTime.snd encPrecoloring encNat
    have hp := poly_bool_not (poly_anyWithInput (hPre.comp hI1) (by
      have hb := ComputableInPolyTime.fst enc1 (encPair encNat encNat)
      have hp := ComputableInPolyTime.snd enc1 (encPair encNat encNat)
      exact poly_binary_beq ((ComputableInPolyTime.fst encNat encNat).comp hp) (hv1.comp hb)))
    exact (poly_filterWithInput (hW.listAppend' hRem') hp).of_enc_eq fun _ => rfl
  have hKeepE : ComputableInPolyTime
      (fun I : PrecoloringInstance =>
        let keepV := ((approxModTreedepth d I.graph).1 ++
          peelUnprecolored d I (approxModTreedepth d I.graph).2 (approxModRem d I.graph)).filter
          fun v => !I.precoloring.any fun p => p.1 == v
        I.graph.edges.filter fun e => decide (e.1 ∈ keepV) && decide (e.2 ∈ keepV))
      encPrecoloring (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hE ?_
    have hI1 := ComputableInPolyTime.fst encPrecoloring (encPair encNat encNat)
    have he1 := ComputableInPolyTime.snd encPrecoloring (encPair encNat encNat)
    exact poly_bool_and
      (poly_nat_mem (hKeepV.comp hI1) ((ComputableInPolyTime.fst encNat encNat).comp he1))
      (poly_nat_mem (hKeepV.comp hI1) ((ComputableInPolyTime.snd encNat encNat).comp he1))
  have hKeepL : ComputableInPolyTime
      (fun I : PrecoloringInstance =>
        let C := I.colors.dedup
        let keepV := ((approxModTreedepth d I.graph).1 ++
          peelUnprecolored d I (approxModTreedepth d I.graph).2 (approxModRem d I.graph)).filter
          fun v => !I.precoloring.any fun p => p.1 == v
        keepV.flatMap fun v =>
          (C.filter fun c =>
            !I.precoloring.any fun p =>
              decide (p.1 ∈ I.graph.vertices) && isAdjB I.graph v p.1 && (p.2 == c)).map
            fun c => (v, c))
      encPrecoloring (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hKeepV ?_
    let enc1 := encPair encPrecoloring encNat
    have hI1 := ComputableInPolyTime.fst encPrecoloring encNat
    have hv1 := ComputableInPolyTime.snd encPrecoloring encNat
    have hFiltC := poly_filterWithInput (hC.comp hI1) (by
      let enc2 := encPair enc1 encNat
      have hb2 := ComputableInPolyTime.fst enc1 encNat
      have hc2 := ComputableInPolyTime.snd enc1 encNat
      exact poly_bool_not (poly_anyWithInput (hPre.comp (hI1.comp hb2)) (by
        have h3 := ComputableInPolyTime.fst enc2 (encPair encNat encNat)
        have hp3 := ComputableInPolyTime.snd enc2 (encPair encNat encNat)
        have hp31 := (ComputableInPolyTime.fst encNat encNat).comp hp3
        have hp32 := (ComputableInPolyTime.snd encNat encNat).comp hp3
        exact poly_bool_and
          (poly_bool_and (poly_nat_mem (hV.comp (hI1.comp (hb2.comp h3))) hp31)
            (poly_isAdjB_apply (hG.comp (hI1.comp (hb2.comp h3)))
              (hv1.comp (hb2.comp h3)) hp31))
          (poly_binary_beq hp32 (hc2.comp h3)))))
    exact (ComputableInPolyTime.mapWithInput hFiltC
      ((hv1.comp (ComputableInPolyTime.fst enc1 encNat)).prod
        (ComputableInPolyTime.snd enc1 encNat))).of_enc_eq fun _ => rfl
  have hMain : ComputableInPolyTime
      (fun I : PrecoloringInstance =>
        let C := I.colors.dedup
        let keepV := ((approxModTreedepth d I.graph).1 ++
          peelUnprecolored d I (approxModTreedepth d I.graph).2 (approxModRem d I.graph)).filter
          fun v => !I.precoloring.any fun p => p.1 == v
        let keepE := I.graph.edges.filter fun e => decide (e.1 ∈ keepV) && decide (e.2 ∈ keepV)
        let keepL := keepV.flatMap fun v =>
          (C.filter fun c =>
            !I.precoloring.any fun p =>
              decide (p.1 ∈ I.graph.vertices) && isAdjB I.graph v p.1 && (p.2 == c)).map
            fun c => (v, c)
        (⟨⟨keepV, keepE⟩, keepL⟩ : ListColoringInstance))
      encPrecoloring encListColoring :=
    ((hKeepV.prod hKeepE).prod hKeepL).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.ite (poly_bool_not hValid)
    (ComputableInPolyTime.const (encOut := encListColoring) trivialNoLC) hMain).of_enc_eq
    fun I => congrArg encListColoring <| by
      simp only [precolPeelToListCol_eq]; rfl

end PolyPrecol

/-! ### Part 2: Generic FPT bounded-radix odometer search -/

section GenericOdomFPT

private abbrev OdomState := (PrecoloringInstance × List ℕ) × (Option Bool × List ℕ)

private def encOdomState : OdomState ↪ List Bool :=
  encPair (encPair encPrecoloring (encList encNat))
    (encPair (encOption encBool) (encList encNat))

private def odomInit (bases : PrecoloringInstance → List ℕ) (I : PrecoloringInstance) :
    Option OdomState :=
  let bs := bases I
  if bs.any (· == 0) then some ((I, bs), (some false, []))
  else some ((I, bs), (none, List.replicate bs.length 0))

private def odomStep (check : PrecoloringInstance × List ℕ → Bool) :
    Option OdomState → Option OdomState
  | none => none
  | some (_, (some _, _)) => none
  | some ((I, bs), (none, xs)) =>
    if check (I, xs) then some ((I, bs), (some true, xs))
    else match odomIncFlat bs xs with
      | some xs' => some ((I, bs), (none, xs'))
      | none => some ((I, bs), (some false, xs))

private def odomFin : Option OdomState → Bool
  | some (_, (some b, _)) => b
  | _ => false

private lemma odomValid_length_eq : ∀ {bs xs : List ℕ}, OdomValid bs xs → xs.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (odomValid_length_eq h)

private lemma odomValid_mem_lt : ∀ {bs xs : List ℕ}, OdomValid bs xs →
    ∀ x ∈ xs, ∃ b ∈ bs, x < b
  | [], [], _, _, hx => False.elim (List.not_mem_nil hx)
  | b :: bs, x :: xs, ⟨hxb, hv⟩, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact ⟨b, List.mem_cons_self, hxb⟩
    · obtain ⟨b', hb', hlt⟩ := odomValid_mem_lt hv y hy'
      exact ⟨b', List.mem_cons_of_mem _ hb', hlt⟩

public lemma encListNat_length_le {l : List ℕ} {B : ℕ} (hB : ∀ x ∈ l, x ≤ B) :
    (encList encNat l).length ≤ l.length * (2 * (B + 1) + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have hx : (encNat x).length ≤ B + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : x.size ≤ x := Nat.size_le_self x
      have h2 := hB x List.mem_cons_self
      omega
    have hxs := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
    have : (xs.length + 1) * (2 * (B + 1) + 1) =
        (2 * (B + 1) + 1) + xs.length * (2 * (B + 1) + 1) := by ring
    omega

public theorem odomSearch_computableInFPTTime
    {κ : PrecoloringInstance → ℕ}
    {bases : PrecoloringInstance → List ℕ}
    {check : PrecoloringInstance × List ℕ → Bool}
    (hbases_poly : ComputableInPolyTime bases encPrecoloring (encList encNat))
    (hcheck_poly : ComputableInPolyTime check (encPair encPrecoloring (encList encNat)) encBool)
    {F_len F_base : ℕ → ℕ}
    (hlen_le : ∀ I, (bases I).length ≤ F_len (κ I))
    (hbase_le : ∀ I, ∀ b ∈ bases I, b ≤ F_base (κ I))
    (hbase_size : ∀ I, (encList encNat (bases I)).length ≤ 10 * ((encPrecoloring I).length + 1) ^ 2)
    (hlen_in : ∀ I, (bases I).length ≤ (encPrecoloring I).length + 1)
    (hval_in : ∀ I, ∀ b ∈ bases I, b ≤ (encPrecoloring I).length + 1) :
    ∃ dec : PrecoloringInstance → Bool, ComputableInFPTTime dec encPrecoloring encBool κ ∧
      ∀ I, dec I = true ↔
        ∃ xs, OdomValid (bases I) xs ∧ check (I, xs) = true := by
  -- Step 1: Polytime for `odomInit`, `odomStep`, `odomFin`.
  have hinit_poly : ComputableInPolyTime (odomInit bases) encPrecoloring
      (encOption encOdomState) := by
    have hhas0 := poly_anyWithInput hbases_poly
      (poly_binary_beq (ComputableInPolyTime.snd encPrecoloring encNat)
        (ComputableInPolyTime.const 0))
    have hzeros : ComputableInPolyTime (fun I => List.replicate (bases I).length 0)
        encPrecoloring (encList encNat) := by
      have hrange := ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encNat).comp hbases_poly)
      have hmap0 := (ComputableInPolyTime.map
        (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) 0)).comp hrange
      refine hmap0.of_enc_eq fun I => congrArg (encList encNat) <| by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    have hfalseSt := (ComputableInPolyTime.optionSome encOdomState).comp
      ((ComputableInPolyTime.id'.prod hbases_poly).prod
        ((ComputableInPolyTime.const (encOut := encOption encBool) (some false)).prod
          (ComputableInPolyTime.const (encOut := encList encNat) [])))
    have hrunSt := (ComputableInPolyTime.optionSome encOdomState).comp
      ((ComputableInPolyTime.id'.prod hbases_poly).prod
        ((ComputableInPolyTime.const (encOut := encOption encBool) none).prod hzeros))
    exact (ComputableInPolyTime.ite hhas0 hfalseSt hrunSt).of_enc_eq fun I =>
      congrArg (encOption encOdomState) <| by unfold odomInit; rfl
  have hstep_poly : ComputableInPolyTime (odomStep check)
      (encOption encOdomState) (encOption encOdomState) := by
    let dummy : OdomState := ((⟨⟨[], []⟩, [], []⟩, []), (some false, []))
    have hid : ComputableInPolyTime (fun st : Option OdomState => st)
        (encOption encOdomState) (encOption encOdomState) := ComputableInPolyTime.id'
    have hisSome := ComputableInPolyTime.optionIsSome hid
    have hget := ComputableInPolyTime.optionGetDWithInput hid
      (ComputableInPolyTime.const (encOut := encOdomState) dummy)
    have hIbs := (ComputableInPolyTime.fst _ _).comp hget
    have hI := (ComputableInPolyTime.fst _ _).comp hIbs
    have hbs := (ComputableInPolyTime.snd _ _).comp hIbs
    have hrem := (ComputableInPolyTime.snd _ _).comp hget
    have hdone := (ComputableInPolyTime.fst _ _).comp hrem
    have hxs := (ComputableInPolyTime.snd _ _).comp hrem
    have hdoneSome := ComputableInPolyTime.optionIsSome hdone
    have hchk := hcheck_poly.comp (hI.prod hxs)
    have hinc := poly_odomIncFlat.comp (hbs.prod hxs)
    have hincSome := ComputableInPolyTime.optionIsSome hinc
    have hincVal := ComputableInPolyTime.optionGetDWithInput hinc
      (ComputableInPolyTime.const (encOut := encList encNat) [])
    have hnone := ComputableInPolyTime.const (encIn := encOption encOdomState)
      (encOut := encOption encOdomState) none
    have hhit := (ComputableInPolyTime.optionSome encOdomState).comp
      (hIbs.prod ((ComputableInPolyTime.const (encOut := encOption encBool) (some true)).prod hxs))
    have hnext := (ComputableInPolyTime.optionSome encOdomState).comp
      (hIbs.prod ((ComputableInPolyTime.const (encOut := encOption encBool) none).prod hincVal))
    have hfail := (ComputableInPolyTime.optionSome encOdomState).comp
      (hIbs.prod ((ComputableInPolyTime.const (encOut := encOption encBool) (some false)).prod hxs))
    have hbody := ComputableInPolyTime.ite hchk hhit
      (ComputableInPolyTime.ite hincSome hnext hfail)
    exact (ComputableInPolyTime.ite hisSome
      (ComputableInPolyTime.ite hdoneSome hnone hbody) hnone).of_enc_eq fun st =>
      congrArg (encOption encOdomState) <| by
        cases st with
        | none => rfl
        | some s =>
          rcases s with ⟨⟨I, bs⟩, ⟨done, xs⟩⟩
          cases done with
          | some b => rfl
          | none =>
            dsimp only [odomStep, Function.comp_apply, Option.isSome_some, Option.isSome_none,
              Option.getD_some, ↓reduceIte, Bool.false_eq_true]
            by_cases hc : check (I, xs) = true
            · simp [hc]
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              by_cases his : (odomIncFlat bs xs).isSome = true
              · obtain ⟨xs', hxs'⟩ := Option.isSome_iff_exists.1 his
                simp [hxs']
              · have hnone' : odomIncFlat bs xs = none := by
                  cases ho : odomIncFlat bs xs with
                  | none => rfl
                  | some _ => simp [ho] at his
                simp [hnone']
  have hfin_poly : ComputableInPolyTime odomFin (encOption encOdomState) encBool := by
    let dummy : OdomState := ((⟨⟨[], []⟩, [], []⟩, []), (some false, []))
    have hid : ComputableInPolyTime (fun st : Option OdomState => st)
        (encOption encOdomState) (encOption encOdomState) := ComputableInPolyTime.id'
    have hget := ComputableInPolyTime.optionGetDWithInput hid
      (ComputableInPolyTime.const (encOut := encOdomState) dummy)
    have hdone := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hget)
    exact (ComputableInPolyTime.optionGetDWithInput hdone
      (ComputableInPolyTime.const false)).of_enc_eq fun st =>
      congrArg encBool <| by
        cases st with
        | none => rfl
        | some s =>
          rcases s with ⟨_, ⟨done, _⟩⟩
          cases done <;> rfl
  -- Step 2: Termination & semantic correctness of iterating `odomStep check`.
  have hspec : ∀ I : PrecoloringInstance, ∃ r : ℕ, r ≤ (bases I).prod ∧
        (∀ n ≤ r, ∃ done xs,
          (odomStep check)^[n] (odomInit bases I) = some ((I, bases I), (done, xs)) ∧
          (done = none → OdomValid (bases I) xs) ∧
          (∀ x ∈ xs, x ≤ (encPrecoloring I).length + 1) ∧
          xs.length ≤ (bases I).length) ∧
        (∃ b xs, (odomStep check)^[r] (odomInit bases I) = some ((I, bases I), (some b, xs)) ∧
          (b = true ↔ ∃ xs', OdomValid (bases I) xs' ∧ check (I, xs') = true)) := by
    intro I
    set bs := bases I
    by_cases hzero : bs.any (· == 0) = true
    · obtain ⟨b0, hb0, h0⟩ := List.any_eq_true.1 hzero
      rw [beq_iff_eq] at h0; subst h0
      refine ⟨0, Nat.zero_le _, ?_, false, [], ?_, ?_⟩
      · intro n hn
        have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
        subst hn0
        exact ⟨some false, [], by simp [odomInit, bs, hzero], by simp, by simp, Nat.zero_le _⟩
      · simp [odomInit, bs, hzero]
      · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro xs hval _
        have hprod : bs.prod = 0 := List.prod_eq_zero hb0
        have hlt := odomVal_lt_prod hval
        omega
    · have hpos : ∀ b ∈ bs, 0 < b := fun b hb => by
        by_contra h0
        have hb0 : b = 0 := by omega
        subst hb0
        exact hzero (List.any_eq_true.2 ⟨0, hb, beq_self_eq_true 0⟩)
      have hprod_pos_aux : ∀ l : List ℕ, (∀ b ∈ l, 0 < b) → 0 < l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons b bs' ih =>
          rw [List.prod_cons]
          exact Nat.mul_pos (hl b List.mem_cons_self)
            (ih fun b' hb' => hl b' (List.mem_cons_of_mem _ hb'))
      have hprod_pos : 0 < bs.prod := hprod_pos_aux bs hpos
      have hvalid_bound : ∀ xs, OdomValid bs xs →
          (∀ x ∈ xs, x ≤ (encPrecoloring I).length + 1) ∧ xs.length ≤ bs.length := fun xs hv =>
        ⟨fun x hx => by
          obtain ⟨b, hb, hlt⟩ := odomValid_mem_lt hv x hx
          have := hval_in I b hb; omega, le_of_eq (odomValid_length_eq hv)⟩
      -- Orbit invariant up to hitting a solution or exhausting `bs.prod`.
      have horbit : ∀ k ≤ bs.prod, (∃ r ≤ k, ∃ xs,
            (odomStep check)^[r] (odomInit bases I) = some ((I, bs), (some true, xs)) ∧
            OdomValid bs xs ∧ check (I, xs) = true ∧
            ∀ n ≤ r, ∃ done ys,
              (odomStep check)^[n] (odomInit bases I) = some ((I, bs), (done, ys)) ∧
              (done = none → OdomValid bs ys) ∧
              (∀ x ∈ ys, x ≤ (encPrecoloring I).length + 1) ∧ ys.length ≤ bs.length) ∨
          ((∀ ys, OdomValid bs ys → odomVal bs ys < k → check (I, ys) = false) ∧
           (∀ n < k, ∃ ys, (odomStep check)^[n] (odomInit bases I) = some ((I, bs), (none, ys)) ∧
              OdomValid bs ys ∧ odomVal bs ys = n) ∧
           (k < bs.prod → ∃ ys,
              (odomStep check)^[k] (odomInit bases I) = some ((I, bs), (none, ys)) ∧
              OdomValid bs ys ∧ odomVal bs ys = k) ∧
           (k = bs.prod → ∃ ys,
              (odomStep check)^[k] (odomInit bases I) = some ((I, bs), (some false, ys)) ∧
              OdomValid bs ys)) := by
        intro k hk
        induction k with
        | zero =>
          right
          refine ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
            fun _ h => absurd h (Nat.not_lt_zero _),
            fun _ => ⟨List.replicate bs.length 0, by simp [odomInit, bs, hzero],
              odomValid_replicate_zero bs hpos, odomVal_replicate_zero bs⟩,
            fun h => absurd h (Nat.ne_of_lt hprod_pos)⟩
        | succ k ih =>
          rcases ih (by omega) with hfound | ⟨hnone_lt, hprev, hcur, _⟩
          · left
            obtain ⟨r, hr, xs, hst, hv, hchk, hall⟩ := hfound
            exact ⟨r, by omega, xs, hst, hv, hchk, hall⟩
          · obtain ⟨ys, hyst, hyv, hyval⟩ := hcur (by omega)
            by_cases hchk : check (I, ys) = true
            · left
              refine ⟨k + 1, le_rfl, ys, ?_, hyv, hchk, ?_⟩
              · rw [Function.iterate_succ_apply', hyst]
                simp [odomStep, hchk]
              · intro n hn
                rcases Nat.lt_or_eq_of_le hn with hlt | rfl
                · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hlt' | rfl
                  · obtain ⟨zs, hzst, hzv, _⟩ := hprev n hlt'
                    exact ⟨none, zs, hzst, fun _ => hzv, (hvalid_bound zs hzv).1,
                      (hvalid_bound zs hzv).2⟩
                  · exact ⟨none, ys, hyst, fun _ => hyv, (hvalid_bound ys hyv).1,
                      (hvalid_bound ys hyv).2⟩
                · refine ⟨some true, ys, ?_, by simp, (hvalid_bound ys hyv).1,
                    (hvalid_bound ys hyv).2⟩
                  rw [Function.iterate_succ_apply', hyst]; simp [odomStep, hchk]
            · right
              have hchkF : check (I, ys) = false := Bool.eq_false_iff.2 hchk
              have hnone_le : ∀ zs, OdomValid bs zs → odomVal bs zs < k + 1 →
                  check (I, zs) = false := fun zs hzv hzlt => by
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hzlt) with hlt' | heq
                · exact hnone_lt zs hzv hlt'
                · have hzeq : zs = ys := odomVal_inj hzv hyv (heq.trans hyval.symm)
                  exact hzeq ▸ hchkF
              have hprev' : ∀ n < k + 1, ∃ zs,
                  (odomStep check)^[n] (odomInit bases I) = some ((I, bs), (none, zs)) ∧
                  OdomValid bs zs ∧ odomVal bs zs = n := fun n hn => by
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hn) with hlt' | rfl
                · exact hprev n hlt'
                · exact ⟨ys, hyst, hyv, hyval⟩
              have hinc_eq : odomIncFlat bs ys = odomInc bs ys :=
                odomIncFlat_eq_of_length_eq (odomValid_length_eq hyv)
              cases hinc : odomInc bs ys with
              | some ys' =>
                obtain ⟨hyv', hyval'⟩ := odomInc_some hyv hinc
                have hlt_prod : k + 1 < bs.prod := by
                  have := odomVal_lt_prod hyv'; omega
                have hnext_st : (odomStep check)^[k + 1] (odomInit bases I) =
                    some ((I, bs), (none, ys')) := by
                  rw [Function.iterate_succ_apply', hyst]
                  simp [odomStep, hchkF, hinc_eq, hinc]
                exact ⟨hnone_le, hprev', fun _ => ⟨ys', hnext_st, hyv', by omega⟩,
                  fun heq => by omega⟩
              | none =>
                have heq_prod : k + 1 = bs.prod := by
                  have := odomInc_none hyv hinc; omega
                have hnext_st : (odomStep check)^[k + 1] (odomInit bases I) =
                    some ((I, bs), (some false, ys)) := by
                  rw [Function.iterate_succ_apply', hyst]
                  simp [odomStep, hchkF, hinc_eq, hinc]
                exact ⟨hnone_le, hprev', fun hlt => by omega, fun _ => ⟨ys, hnext_st, hyv⟩⟩
      rcases horbit bs.prod le_rfl with ⟨r, hr, xs, hst, hv, hchk, hall⟩ |
          ⟨hnone_all, hprev, _, hdone⟩
      · exact ⟨r, hr, hall, true, xs, hst, ⟨fun _ => ⟨xs, hv, hchk⟩, fun _ => rfl⟩⟩
      · obtain ⟨ys, hyst, hyv⟩ := hdone rfl
        refine ⟨bs.prod, le_rfl, ?_, false, ys, hyst, ?_⟩
        · intro n hn
          rcases Nat.lt_or_eq_of_le hn with hlt | rfl
          · obtain ⟨zs, hzst, hzv, _⟩ := hprev n hlt
            exact ⟨none, zs, hzst, fun _ => hzv, (hvalid_bound zs hzv).1, (hvalid_bound zs hzv).2⟩
          · exact ⟨some false, ys, hyst, by simp, (hvalid_bound ys hyv).1, (hvalid_bound ys hyv).2⟩
        · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro xs' hv' hchk'
          have hF := hnone_all xs' hv' (odomVal_lt_prod hv')
          rw [hchk'] at hF; cases hF
  -- Step 3: Apply `exists_computableInTimeAndSpace_iterateWhile`!
  classical
  let r : PrecoloringInstance → ℕ := fun I => (hspec I).choose
  let l : PrecoloringInstance → ℕ := fun I => 200 * ((encPrecoloring I).length + 1) ^ 2
  have hl : ∀ I, ∀ n ≤ r I,
      (encOption encOdomState ((odomStep check)^[n] (odomInit bases I))).length ≤ l I := by
    intro I n hn
    obtain ⟨_, hall, _⟩ := (hspec I).choose_spec
    obtain ⟨done, xs, hst, _, hxle, hxlen⟩ := hall n hn
    rw [hst, encOption_some, List.length_cons]
    dsimp only [encOdomState, l]
    simp only [length_encPair]
    have hbs_len := hbase_size I
    have hdone_len : (encOption encBool done).length ≤ 2 := by
      cases done <;> simp [encOption_none, encOption_some, encBool_apply]
    have hxs_len : (encList encNat xs).length ≤
        ((encPrecoloring I).length + 1) * (2 * ((encPrecoloring I).length + 2) + 1) := by
      have h1 := encListNat_length_le hxle
      have h2 : xs.length ≤ (encPrecoloring I).length + 1 := hxlen.trans (hlen_in I)
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    set M := (encPrecoloring I).length
    nlinarith
  have hne : ∀ I, ∀ n < r I,
      encOption encOdomState ((odomStep check)^[n + 1] (odomInit bases I)) ≠ [] := by
    intro I n hn
    dsimp only [r] at hn
    obtain ⟨_, hall, _⟩ := (hspec I).choose_spec
    obtain ⟨done, xs, hst, _⟩ := hall (n + 1) (by omega)
    rw [hst, encOption_some]; simp
  have hnil : ∀ I, encOption encOdomState ((odomStep check)^[r I + 1] (odomInit bases I)) = [] := by
    intro I
    obtain ⟨_, _, b, xs, hst, _⟩ := (hspec I).choose_spec
    rw [Function.iterate_succ_apply', hst]
    simp [odomStep, encOption_none]
  obtain ⟨c, exp, hcomp⟩ := exists_computableInTimeAndSpace_iterateWhile
    hinit_poly hstep_poly hfin_poly hl hne hnil
  let dec : PrecoloringInstance → Bool :=
    fun I => odomFin ((odomStep check)^[r I] (odomInit bases I))
  have hdec_iff : ∀ I, dec I = true ↔
      ∃ xs, OdomValid (bases I) xs ∧ check (I, xs) = true := fun I => by
    obtain ⟨_, _, b, xs, hst, hiff⟩ := (hspec I).choose_spec
    dsimp only [dec]; rw [hst]; simpa [odomFin] using hiff
  have hr_le : ∀ I, r I ≤ (F_base (κ I) + 1) ^ (F_len (κ I)) := fun I => by
    obtain ⟨hr, _, _⟩ := (hspec I).choose_spec
    refine hr.trans ?_
    have hprod_le : ∀ (ls : List ℕ) (B : ℕ), (∀ b ∈ ls, b ≤ B) → ls.prod ≤ B ^ ls.length := by
      intro ls B hB
      induction ls with
      | nil => simp
      | cons x xs ih =>
        rw [List.prod_cons, List.length_cons, pow_succ']
        exact Nat.mul_le_mul (hB x List.mem_cons_self)
          (ih fun y hy => hB y (List.mem_cons_of_mem _ hy))
    have h1 := hprod_le (bases I) (F_base (κ I) + 1)
      (fun b hb => Nat.le_succ_of_le (hbase_le I b hb))
    exact h1.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (hlen_le I))
  let F : ℕ → ℕ := fun k => c * ((F_base k + 1) ^ F_len k + 1) * 202 ^ exp
  refine ⟨dec, ?_, hdec_iff⟩
  refine (hcomp.mono (fun I => ?_) (fun _ => le_rfl)).computableInFPTTime
    (F := F) (c := 2 * exp)
  set M := (encPrecoloring I).length
  have hl_le : l I + M + 1 ≤ 202 * (M + 1) ^ 2 := by
    dsimp only [l]; nlinarith
  have hr1 : r I + 1 ≤ (F_base (κ I) + 1) ^ F_len (κ I) + 1 := Nat.add_le_add_right (hr_le I) 1
  calc c * (r I + 1) * (l I + M + 1) ^ exp
      ≤ c * ((F_base (κ I) + 1) ^ F_len (κ I) + 1) * (202 * (M + 1) ^ 2) ^ exp :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c hr1) (Nat.pow_le_pow_left hl_le exp)
    _ = F (κ I) * (M + 1) ^ (2 * exp) := by
        dsimp only [F]; rw [mul_pow, ← pow_mul]; ring

end GenericOdomFPT


end Papers.arxiv_2208_12543
