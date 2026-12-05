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

public import Papers.arxiv_2208_12543.XSLPLogicHard
public import Papers.arxiv_2208_12543.PLTools
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic Characterization of `XSLP`: Logspace Computability of `BinCSPTD → ForestFOMC sig₅`

Proves that `binCSPTDToForestFOMC` is computable in deterministic logarithmic space (hence in
parameterized logarithmic space `ComputableInPL`) with a computable polynomial parameter bound,
yielding `binCSPTD_plReducible_forestFOMC`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Helper lemmas for `find?` vs `filter` and index-based `elimDepthOf` -/

private theorem find?_getD_eq_filter_headD {α : Type} (p : α → Bool) (d : α) :
    ∀ l : List α, (l.find? p).getD d = (l.filter p).headD d
  | [] => rfl
  | x :: xs => by
    simp only [List.find?_cons, List.filter_cons]
    cases hpx : p x
    · exact find?_getD_eq_filter_headD p d xs
    · rfl

private theorem firstIdxOf_eq_filter_headD (V : List ℕ) (u : ℕ) :
    firstIdxOf V u =
      ((List.range V.length).filter fun j => decide (((V[j]?).getD 0) = u)).headD V.length := by
  simp only [firstIdxOf_eq]
  have hfn : (fun i => V.getD i 0 == u) = (fun i => decide (((V[i]?).getD 0) = u)) := by
    funext i
    rw [List.getD_eq_getElem?_getD]
    exact Bool.eq_iff_iff.2 (by simp)
  rw [hfn]
  have h := find?_getD_eq_filter_headD (fun i => decide (((V[i]?).getD 0) = u)) V.length
    (List.range V.length)
  cases hf : (List.range V.length).find? (fun i => decide (((V[i]?).getD 0) = u)) with
  | none => rw [hf] at h; exact h
  | some m => rw [hf] at h; exact h

private def elimDepthOfIdx (F : ElimForestData) (G : Cslib.Complexity.Graph) (idx : ℕ) : ℕ :=
  let L := G.vertices.length
  let k' := min F.depth L
  ((List.range k').filter fun m =>
    let v := (G.vertices[(parentIdxOf F G)^[min m L] (min idx L)]?).getD 0
    decide (F.parentOf v = v)).headD k'

private theorem iter_parentIdxOf_valid {F : ElimForestData} {G : Cslib.Complexity.Graph}
    (hF : F.IsValidFor G) {idx : ℕ} (hidx : idx < G.vertices.length) :
    ∀ m, (parentIdxOf F G)^[m] idx < G.vertices.length ∧
      (G.vertices[(parentIdxOf F G)^[m] idx]?).getD 0 =
        (F.parentOf)^[m] ((G.vertices[idx]?).getD 0) := by
  have hstep : ∀ {j : ℕ}, j < G.vertices.length →
      parentIdxOf F G j < G.vertices.length ∧
      (G.vertices[parentIdxOf F G j]?).getD 0 = F.parentOf ((G.vertices[j]?).getD 0) := by
    intro j hj
    have hv : (G.vertices[j]?).getD 0 ∈ G.vertices := by
      rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact List.getElem_mem hj
    have hp : F.parentOf ((G.vertices[j]?).getD 0) ∈ G.vertices := hF.1 _ hv
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hp
    set filt := (List.range G.vertices.length).filter fun i =>
      decide (((G.vertices[i]?).getD 0) = F.parentOf ((G.vertices[j]?).getD 0))
    have hrmem : r ∈ filt := by
      simp only [filt, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hr, by rw [List.getElem?_eq_getElem hr, Option.getD_some]; exact hget⟩
    cases hfl : filt with
    | nil => rw [hfl] at hrmem; exact False.elim (List.not_mem_nil hrmem)
    | cons hd tl =>
      have hhd : hd ∈ filt := by rw [hfl]; exact List.mem_cons_self
      simp only [filt, List.mem_filter, List.mem_range, decide_eq_true_eq] at hhd
      have heq : parentIdxOf F G j = hd := by
        simp only [parentIdxOf_eq]; change filt.headD _ = hd; rw [hfl]; rfl
      rw [heq]; exact hhd
  intro m
  induction m with
  | zero => exact ⟨hidx, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hstep h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h4, h2]
    exact ⟨h3, rfl⟩

private theorem elimDepthOfIdx_eq {F : ElimForestData} {G : Cslib.Complexity.Graph}
    (hF : F.IsValidFor G) {idx : ℕ} (hidx : idx < G.vertices.length) :
    elimDepthOfIdx F G idx = elimDepthOf F G (G.vertices.getD idx 0) := by
  unfold elimDepthOfIdx; simp only [elimDepthOf_eq]
  set L := G.vertices.length
  set k' := min F.depth L
  have h1 := find?_getD_eq_filter_headD
    (fun m => F.parentOf ((F.parentOf)^[m] (G.vertices.getD idx 0)) ==
      (F.parentOf)^[m] (G.vertices.getD idx 0)) k' (List.range k')
  have hmatch :
      (match (List.range k').find?
          (fun m => F.parentOf ((F.parentOf)^[m] (G.vertices.getD idx 0)) ==
            (F.parentOf)^[m] (G.vertices.getD idx 0)) with
        | some m => m | none => k') =
      ((List.range k').filter fun m =>
        F.parentOf ((F.parentOf)^[m] (G.vertices.getD idx 0)) ==
          (F.parentOf)^[m] (G.vertices.getD idx 0)).headD k' := by
    cases hf : (List.range k').find? _ with
    | none => rw [hf] at h1; exact h1
    | some m => rw [hf] at h1; exact h1
  refine Eq.trans ?_ hmatch.symm
  congr 1
  refine List.filter_congr fun m hm => ?_
  rw [List.mem_range] at hm
  have hmL : min m L = m := Nat.min_eq_left (by omega)
  have hiL : min idx L = idx := Nat.min_eq_left (by omega)
  rw [hmL, hiL, (iter_parentIdxOf_valid hF hidx m).2, ← List.getD_eq_getElem?_getD]
  exact Bool.eq_iff_iff.2 (by simp)

/-! ### `ComputableInLogSpace` builders for `binCSPTDToForestFOMC` -/

private theorem logSpace_cspOf :
    ComputableInLogSpace (fun I : BinCSPTDInstance => I.csp) encBinCSPTD encBinCSP := by
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ := ComputableInLogSpace.fst encBinCSP encElimForestData
  exact ⟨fun I => t (I.csp, I.forest), c, k, Q, hfin, tm, fun I => htm (I.csp, I.forest)⟩

private theorem logSpace_forestOf :
    ComputableInLogSpace (fun I : BinCSPTDInstance => I.forest) encBinCSPTD encElimForestData := by
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ := ComputableInLogSpace.snd encBinCSP encElimForestData
  exact ⟨fun I => t (I.csp, I.forest), c, k, Q, hfin, tm, fun I => htm (I.csp, I.forest)⟩

private theorem logSpace_getDNat {α : Type} {encA : α ↪ List Bool}
    {fl : α → List ℕ} {fi : α → ℕ}
    (hfl : ComputableInLogSpace fl encA (encList encNat))
    (hfi : ComputableInLogSpace fi encA encUnary) :
    ComputableInLogSpace (fun a => (fl a).getD (fi a) 0) encA encNat :=
  ((ComputableInLogSpace.optionGetD 0).comp
    ((ComputableInLogSpace.getElem? encNat).comp
      (ComputableInLogSpace.pair hfl hfi))).congr_fun fun a => by
    simp [List.getD_eq_getElem?_getD]

private theorem logSpace_getDPairNat {α : Type} {encA : α ↪ List Bool}
    {fl : α → List (ℕ × ℕ)} {fi : α → ℕ}
    (hfl : ComputableInLogSpace fl encA (encList (encPair encNat encNat)))
    (hfi : ComputableInLogSpace fi encA encUnary) :
    ComputableInLogSpace (fun a => (fl a).getD (fi a) (0, 0)) encA (encPair encNat encNat) :=
  ((ComputableInLogSpace.optionGetD (0, 0)).comp
    ((ComputableInLogSpace.getElem? (encPair encNat encNat)).comp
      (ComputableInLogSpace.pair hfl hfi))).congr_fun fun a => by
    simp [List.getD_eq_getElem?_getD]

private theorem logSpace_firstIdxOf :
    ComputableInLogSpace (fun p : List ℕ × ℕ => firstIdxOf p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
  let encA := encPair (encList encNat) encNat
  have hV := ComputableInLogSpace.fst (encList encNat) encNat
  have hu := ComputableInLogSpace.snd (encList encNat) encNat
  have hlen := ComputableInLogSpace.listLength.comp hV
  have hrange : ComputableInLogSpace (fun p : List ℕ × ℕ => List.range p.1.length)
      encA (encList encUnary) :=
    (ComputableInLogSpace.mapRangeUnary hlen (ComputableInLogSpace.fst encUnary encA)).congr_fun
      fun _ => (List.map_id _).symm
  have hpred : ComputableInLogSpace
      (fun q : (List ℕ × ℕ) × ℕ => decide (((q.1.1[q.2]?).getD 0) = q.1.2))
      (encPair encA encUnary) encBool := by
    have hqV := hV.comp (ComputableInLogSpace.fst encA encUnary)
    have hqu := hu.comp (ComputableInLogSpace.fst encA encUnary)
    have hqj := ComputableInLogSpace.snd encA encUnary
    have hget := (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hqV hqj))
    exact ComputableInLogSpace.equal hget hqu
  have hfilt := ComputableInLogSpace.listFilter hrange hpred
  have hhead : ComputableInLogSpace
      (fun p : List ℕ × ℕ =>
        let flt := (List.range p.1.length).filter fun j => decide (((p.1[j]?).getD 0) = p.2)
        if flt.isEmpty then p.1.length else flt.headD 0)
      encA encUnary :=
    ComputableInLogSpace.ite (logSpace_listIsEmpty.comp hfilt) hlen
      ((ComputableInLogSpace.listHeadD (encOut := encUnary) 0).comp hfilt)
  refine hhead.congr_fun fun ⟨V, u⟩ => ?_
  rw [firstIdxOf_eq_filter_headD]
  cases h : (List.range V.length).filter fun j => decide (((V[j]?).getD 0) = u) <;> rfl

private theorem logSpace_elimDepthOfIdx :
    ComputableInLogSpace
      (fun p : (ElimForestData × Cslib.Complexity.Graph) × ℕ => elimDepthOfIdx p.1.1 p.1.2 p.2)
      (encPair (encPair encElimForestData encGraph) encUnary) encUnary := by
  let encFG := encPair encElimForestData encGraph
  let encA := encPair encFG encUnary
  have hFG := ComputableInLogSpace.fst encFG encUnary
  have hF := (ComputableInLogSpace.fst encElimForestData encGraph).comp hFG
  have hG := (ComputableInLogSpace.snd encElimForestData encGraph).comp hFG
  have hidx := ComputableInLogSpace.snd encFG encUnary
  have hk' := logSpace_minDepthLen (logSpace_elimDepth.comp hF)
    (ComputableInLogSpace.listLength.comp (logSpace_graphVertices.comp hG))
  have hrange : ComputableInLogSpace
      (fun p : (ElimForestData × Cslib.Complexity.Graph) × ℕ =>
        List.range (min p.1.1.depth p.1.2.vertices.length))
      encA (encList encUnary) :=
    (ComputableInLogSpace.mapRangeUnary hk' (ComputableInLogSpace.fst encUnary encA)).congr_fun
      fun _ => (List.map_id _).symm
  have hpred : ComputableInLogSpace
      (fun q : ((ElimForestData × Cslib.Complexity.Graph) × ℕ) × ℕ =>
        let v := (q.1.1.2.vertices[(parentIdxOf q.1.1.1 q.1.1.2)^[
          min q.2 q.1.1.2.vertices.length] (min q.1.2 q.1.1.2.vertices.length)]?).getD 0
        decide (q.1.1.1.parentOf v = v))
      (encPair encA encUnary) encBool := by
    have hqA := ComputableInLogSpace.fst encA encUnary
    have hqm := ComputableInLogSpace.snd encA encUnary
    have hqFG := hFG.comp hqA
    have hqF := hF.comp hqA
    have hqG := hG.comp hqA
    have hqidx := hidx.comp hqA
    have hiter := logSpace_iterParentIdx.comp
      (ComputableInLogSpace.pair hqFG (ComputableInLogSpace.pair hqm hqidx))
    have hv := (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp
        (ComputableInLogSpace.pair (logSpace_graphVertices.comp hqG) hiter))
    have hpv := logSpace_parentOf.comp (ComputableInLogSpace.pair hqF hv)
    exact ComputableInLogSpace.equal hpv hv
  have hfilt := ComputableInLogSpace.listFilter hrange hpred
  have hhead := ComputableInLogSpace.ite (logSpace_listIsEmpty.comp hfilt) hk'
    ((ComputableInLogSpace.listHeadD (encOut := encUnary) 0).comp hfilt)
  refine hhead.congr_fun fun ⟨⟨F, G⟩, idx⟩ => ?_
  unfold elimDepthOfIdx
  dsimp only [Function.comp_apply]
  have hhd (l : List ℕ) (d : ℕ) : l.headD d = if l.isEmpty then d else l.headD 0 := by
    cases l <;> rfl
  exact hhd _ _

private theorem logSpace_allowsB :
    ComputableInLogSpace
      (fun p : BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        allowsB p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair encBinCSP (encPair (encPair encNat encNat) (encPair encNat encNat))) encBool := by
  let encQ := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encA := encPair encBinCSP encQ
  have hC := logSpace_binCSPConstraints.comp (ComputableInLogSpace.fst encBinCSP encQ)
  have hq := ComputableInLogSpace.snd encBinCSP encQ
  have hu := (ComputableInLogSpace.fst encNat encNat).comp
    ((ComputableInLogSpace.fst _ _).comp hq)
  have hv := (ComputableInLogSpace.snd encNat encNat).comp
    ((ComputableInLogSpace.fst _ _).comp hq)
  have ha := (ComputableInLogSpace.fst encNat encNat).comp
    ((ComputableInLogSpace.snd _ _).comp hq)
  have hb := (ComputableInLogSpace.snd encNat encNat).comp
    ((ComputableInLogSpace.snd _ _).comp hq)
  have hpred : ComputableInLogSpace
      (fun r : (BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        let c := r.2
        ((c.1.1 == r.1.2.1.1 && c.1.2 == r.1.2.1.2) &&
          (c.2.1 == r.1.2.2.1 && c.2.2 == r.1.2.2.2)) ||
        ((c.1.1 == r.1.2.1.2 && c.1.2 == r.1.2.1.1) &&
          (c.2.1 == r.1.2.2.2 && c.2.2 == r.1.2.2.1)))
      (encPair encA encQ) encBool := by
    have hrA := ComputableInLogSpace.fst encA encQ
    have hrc := ComputableInLogSpace.snd encA encQ
    have hc11 := (ComputableInLogSpace.fst encNat encNat).comp
      ((ComputableInLogSpace.fst _ _).comp hrc)
    have hc12 := (ComputableInLogSpace.snd encNat encNat).comp
      ((ComputableInLogSpace.fst _ _).comp hrc)
    have hc21 := (ComputableInLogSpace.fst encNat encNat).comp
      ((ComputableInLogSpace.snd _ _).comp hrc)
    have hc22 := (ComputableInLogSpace.snd encNat encNat).comp
      ((ComputableInLogSpace.snd _ _).comp hrc)
    have hru := hu.comp hrA; have hrv := hv.comp hrA
    have hra := ha.comp hrA; have hrb := hb.comp hrA
    have h1 := logSpace_boolAnd
      (logSpace_boolAnd (ComputableInLogSpace.equal hc11 hru)
        (ComputableInLogSpace.equal hc12 hrv))
      (logSpace_boolAnd (ComputableInLogSpace.equal hc21 hra)
        (ComputableInLogSpace.equal hc22 hrb))
    have h2 := logSpace_boolAnd
      (logSpace_boolAnd (ComputableInLogSpace.equal hc11 hrv)
        (ComputableInLogSpace.equal hc12 hru))
      (logSpace_boolAnd (ComputableInLogSpace.equal hc21 hrb)
        (ComputableInLogSpace.equal hc22 hra))
    refine (logSpace_boolOr h1 h2).congr_fun fun r => Bool.eq_iff_iff.2 (by simp)
  exact ComputableInLogSpace.listAny hC hpred

private theorem logSpace_qfTokenRel {α : Type} {encA : α ↪ List Bool}
    {fr : α → ℕ} {fxs : α → List ℕ}
    (hfr : ComputableInLogSpace fr encA encNat)
    (hfxs : ComputableInLogSpace fxs encA (encList encNat)) :
    ComputableInLogSpace (fun a => (Sum.inr (Sum.inr (fr a, fxs a)) : QFToken))
      encA encQFToken := by
  have h1 := ComputableInLogSpace.pair hfr hfxs
  have h2 : ComputableInLogSpace
      (fun p : ℕ × List ℕ => (Sum.inr p : (ℕ × ℕ) ⊕ (ℕ × List ℕ)))
      (encPair encNat (encList encNat))
      (encSum (encPair encNat encNat) (encPair encNat (encList encNat))) :=
    ComputableInLogSpace.of_cons_true fun _ => rfl
  have h3 : ComputableInLogSpace
      (fun s : (ℕ × ℕ) ⊕ (ℕ × List ℕ) => (Sum.inr s : QFToken))
      (encSum (encPair encNat encNat) (encPair encNat (encList encNat))) encQFToken :=
    ComputableInLogSpace.of_cons_true fun _ => rfl
  exact h3.comp (h2.comp h1)

private theorem logSpace_cspToGuidedSentence :
    ComputableInLogSpace cspToGuidedSentence encUnary encForallGuided := by
  -- Serialize `(cspToGuidedSentence k).matrix.toTokens` directly in `ComputableInLogSpace`.
  have hdmToks : ComputableInLogSpace
      (fun k : ℕ =>
        ((List.range k).flatMap fun i =>
          [Sum.inl 3, Sum.inr (Sum.inr (3, [2 * i, 2 * i + 1]))]) ++ [Sum.inl 0])
      encUnary (encList encQFToken) := by
    have hbody : ComputableInLogSpace
        (fun p : ℕ × ℕ => ([Sum.inl 3, Sum.inr (Sum.inr (3, [2 * p.1, 2 * p.1 + 1]))] :
          List QFToken))
        (encPair encUnary encUnary) (encList encQFToken) := by
      have hi := ComputableInLogSpace.fst encUnary encUnary
      have h2i := ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.unaryMulConst 2 hi)
      have h2i1 := ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMulConst 2 hi)
          (ComputableInLogSpace.const (encMid := encUnary) 1))
      have hargs := ComputableInLogSpace.listCons h2i
        (ComputableInLogSpace.listSingleton.comp h2i1)
      have hrel := logSpace_qfTokenRel (ComputableInLogSpace.const (encMid := encNat) 3) hargs
      refine (ComputableInLogSpace.listCons
        (ComputableInLogSpace.const (encMid := encQFToken) (Sum.inl 3))
        (ComputableInLogSpace.listSingleton.comp hrel)).congr_fun fun p => by
        simp [Nat.mul_comm]
    exact ComputableInLogSpace.listAppend
      (ComputableInLogSpace.flatMapRangeUnary ComputableInLogSpace.id hbody)
      (ComputableInLogSpace.const (encMid := encList encQFToken) [Sum.inl 0])
  have hforbToks : ComputableInLogSpace
      (fun k : ℕ =>
        ((List.range k).flatMap fun i =>
          (List.range k).flatMap fun j =>
            if i < j then
              [Sum.inl 3, Sum.inl 2, Sum.inr (Sum.inr (2, [2 * i + 1, 2 * j + 1]))]
            else []) ++ [Sum.inl 0])
      encUnary (encList encQFToken) := by
    have hinner : ComputableInLogSpace
        (fun q : ℕ × (ℕ × ℕ) =>
          if q.2.1 < q.1 then
            ([Sum.inl 3, Sum.inl 2, Sum.inr (Sum.inr (2, [2 * q.2.1 + 1, 2 * q.1 + 1]))] :
              List QFToken)
          else [])
        (encPair encUnary (encPair encUnary encUnary)) (encList encQFToken) := by
      have hj := ComputableInLogSpace.fst encUnary (encPair encUnary encUnary)
      have hi := (ComputableInLogSpace.fst encUnary encUnary).comp
        (ComputableInLogSpace.snd encUnary (encPair encUnary encUnary))
      have hlt := ComputableInLogSpace.unaryLt hi hj
      have h2i1 := ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMulConst 2 hi)
          (ComputableInLogSpace.const (encMid := encUnary) 1))
      have h2j1 := ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMulConst 2 hj)
          (ComputableInLogSpace.const (encMid := encUnary) 1))
      have hargs := ComputableInLogSpace.listCons h2i1
        (ComputableInLogSpace.listSingleton.comp h2j1)
      have hrel := logSpace_qfTokenRel (ComputableInLogSpace.const (encMid := encNat) 2) hargs
      have hthen := ComputableInLogSpace.listCons
        (ComputableInLogSpace.const (encMid := encQFToken) (Sum.inl 3))
        (ComputableInLogSpace.listCons
          (ComputableInLogSpace.const (encMid := encQFToken) (Sum.inl 2))
          (ComputableInLogSpace.listSingleton.comp hrel))
      refine (ComputableInLogSpace.ite hlt hthen
        (ComputableInLogSpace.const (encMid := encList encQFToken) [])).congr_fun fun q => by
        by_cases h : q.2.1 < q.1 <;> simp [h, Nat.mul_comm]
    have houter := ComputableInLogSpace.flatMapRangeUnary
      (ComputableInLogSpace.snd encUnary encUnary) hinner
    exact ComputableInLogSpace.listAppend
      (ComputableInLogSpace.flatMapRangeUnary ComputableInLogSpace.id houter)
      (ComputableInLogSpace.const (encMid := encList encQFToken) [Sum.inl 0])
  have hmatToks : ComputableInLogSpace (fun k : ℕ => (cspToGuidedSentence k).matrix.toTokens)
      encUnary (encList encQFToken) := by
    have hpre : ComputableInLogSpace
        (fun _ : ℕ => ([Sum.inl 4, Sum.inl 2, Sum.inr (Sum.inr (4, [0])), Sum.inl 3] :
          List QFToken))
        encUnary (encList encQFToken) :=
      ComputableInLogSpace.const _
    refine (ComputableInLogSpace.listAppend hpre
      (ComputableInLogSpace.listAppend hdmToks hforbToks)).congr_fun fun k => ?_
    simp only [cspToGuidedSentence_eq]
    simp only [QFFormula.toTokens_rel, QFFormula.toTokens_neg, QFFormula.toTokens_and,
      QFFormula.toTokens_or, QFFormula.toTokens_bigAnd, List.cons_append, List.nil_append,
      List.append_assoc, List.flatMap_map]
    congr 5
    congr 2
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun j _ => ?_
    split_ifs <;> rfl
  have hmat : ComputableInLogSpace (fun k : ℕ => (cspToGuidedSentence k).matrix)
      encUnary encQFFormula :=
    hmatToks.congr fun k => rfl
  exact (ComputableInLogSpace.pair ComputableInLogSpace.id hmat).congr fun k => rfl

/-! ### Modular `ComputableInLogSpace` components of `binCSPTDToForestFOMC` -/

private def cspUniqueIdx (I : BinCSPTDInstance) : List ℕ :=
  (List.range I.csp.graph.vertices.length).filter fun i =>
    firstIdxOf I.csp.graph.vertices (I.csp.graph.vertices.getD i 0) == i

private def cspPadPairs (I : BinCSPTDInstance) : List (ℕ × ℕ) :=
  (cspUniqueIdx I).flatMap fun i =>
    ((List.range (min I.forest.depth I.csp.graph.vertices.length)).filter fun d =>
      decide (elimDepthOfIdx I.forest I.csp.graph i < d)).map fun d => (i, d)

private def cspRealNodes (I : BinCSPTDInstance) : List ℕ :=
  (cspUniqueIdx I).map fun i => 4 * i

private def cspPadNodes (I : BinCSPTDInstance) : List ℕ :=
  (cspPadPairs I).map fun p => 4 * (p.1 * I.csp.graph.vertices.length + p.2) + 1

private def cspDomNodes (I : BinCSPTDInstance) : List ℕ :=
  (List.range I.csp.domains.length).map fun j => 4 * j + 2

private def cspDummyDomNodes (I : BinCSPTDInstance) : List ℕ :=
  (cspPadPairs I).map fun p => 4 * (p.1 * I.csp.graph.vertices.length + p.2) + 3

private def cspUniv (I : BinCSPTDInstance) : List ℕ :=
  cspRealNodes I ++ cspPadNodes I ++ cspDomNodes I ++ cspDummyDomNodes I

private def cspRelPr (I : BinCSPTDInstance) : List (List ℕ) :=
  let prReal := (cspUniqueIdx I).flatMap fun i =>
    let u := I.csp.graph.vertices.getD i 0
    let pu := I.forest.parentOf u
    if pu == u then [] else [[4 * firstIdxOf I.csp.graph.vertices pu, 4 * i]]
  let prPad := (cspPadPairs I).map fun p =>
    let dep := elimDepthOfIdx I.forest I.csp.graph p.1
    if p.2 == dep + 1 then [4 * p.1, 4 * (p.1 * I.csp.graph.vertices.length + p.2) + 1]
    else [4 * (p.1 * I.csp.graph.vertices.length + (p.2 - 1)) + 1,
      4 * (p.1 * I.csp.graph.vertices.length + p.2) + 1]
  prReal ++ prPad

private def cspRelRt (I : BinCSPTDInstance) : List (List ℕ) :=
  let rtReal := ((cspUniqueIdx I).filter fun i =>
    I.forest.parentOf (I.csp.graph.vertices.getD i 0) ==
      I.csp.graph.vertices.getD i 0).map fun i => [4 * i]
  rtReal ++ (cspDomNodes I).map (fun x => [x]) ++ (cspDummyDomNodes I).map (fun x => [x])

private def cspRelForb (I : BinCSPTDInstance) : List (List ℕ) :=
  let G := I.csp.graph; let V := G.vertices; let D := I.csp.domains
  (List.range D.length).flatMap fun j₁ =>
    (List.range D.length).flatMap fun j₂ =>
      let e₁ := D.getD j₁ (0, 0); let e₂ := D.getD j₂ (0, 0)
      if decide (e₁.1 ∈ V) && decide (e₂.1 ∈ V) &&
          isAdjB G e₁.1 e₂.1 && !allowsB I.csp e₁.1 e₂.1 e₁.2 e₂.2 then
        [[4 * j₁ + 2, 4 * j₂ + 2]]
      else []

private def cspRelDm (I : BinCSPTDInstance) : List (List ℕ) :=
  let V := I.csp.graph.vertices; let D := I.csp.domains
  let dmReal := (List.range D.length).flatMap fun j =>
    let e := D.getD j (0, 0)
    if decide (e.1 ∈ V) then [[4 * firstIdxOf V e.1, 4 * j + 2]] else []
  let dmPad := (cspPadPairs I).map fun p =>
    [4 * (p.1 * V.length + p.2) + 1, 4 * (p.1 * V.length + p.2) + 3]
  dmReal ++ dmPad

private def cspRelForest (I : BinCSPTDInstance) : List (List ℕ) :=
  (cspRealNodes I ++ cspPadNodes I).map fun x => [x]

private def binCSPTDToForestFOMC_alg (I : BinCSPTDInstance) : ForestFOMCInstance :=
  if !checkValidForest I.forest I.csp.graph then noForestFOMC
  else if min I.forest.depth I.csp.graph.vertices.length == 0 then yesForestFOMC
  else
    ⟨⟨cspUniv I, [cspRelPr I, cspRelRt I, cspRelForb I, cspRelDm I, cspRelForest I]⟩,
      cspToGuidedSentence (min I.forest.depth I.csp.graph.vertices.length)⟩

private theorem logSpace_cspUniqueIdx :
    ComputableInLogSpace cspUniqueIdx encBinCSPTD (encList encUnary) := by
  have hV := logSpace_graphVertices.comp (logSpace_binCSPGraph.comp logSpace_cspOf)
  have hn := ComputableInLogSpace.listLength.comp hV
  have hrangeN :
      ComputableInLogSpace (fun I : BinCSPTDInstance => List.range I.csp.graph.vertices.length)
        encBinCSPTD (encList encUnary) :=
    (ComputableInLogSpace.mapRangeUnary hn
      (ComputableInLogSpace.fst encUnary encBinCSPTD)).congr_fun
      fun _ => (List.map_id _).symm
  have hpred : ComputableInLogSpace
      (fun p : BinCSPTDInstance × ℕ =>
        firstIdxOf p.1.csp.graph.vertices (p.1.csp.graph.vertices.getD p.2 0) == p.2)
      (encPair encBinCSPTD encUnary) encBool := by
    have hpI := ComputableInLogSpace.fst encBinCSPTD encUnary
    have hpi := ComputableInLogSpace.snd encBinCSPTD encUnary
    have hpV := hV.comp hpI
    have hpu := logSpace_getDNat hpV hpi
    have hfi := logSpace_firstIdxOf.comp (ComputableInLogSpace.pair hpV hpu)
    refine (ComputableInLogSpace.unaryEq hfi hpi).congr_fun fun p => Bool.eq_iff_iff.2 (by simp)
  exact ComputableInLogSpace.listFilter hrangeN hpred

private theorem logSpace_cspPadPairs :
    ComputableInLogSpace cspPadPairs encBinCSPTD (encList (encPair encUnary encUnary)) := by
  let encIU := encPair encBinCSPTD encUnary
  have hG := logSpace_binCSPGraph.comp logSpace_cspOf
  have hn := ComputableInLogSpace.listLength.comp (logSpace_graphVertices.comp hG)
  have hk' := logSpace_minDepthLen (logSpace_elimDepth.comp logSpace_forestOf) hn
  have hinner : ComputableInLogSpace
      (fun p : BinCSPTDInstance × ℕ =>
        ((List.range (min p.1.forest.depth p.1.csp.graph.vertices.length)).filter fun d =>
          decide (elimDepthOfIdx p.1.forest p.1.csp.graph p.2 < d)).map fun d => (p.2, d))
      encIU (encList (encPair encUnary encUnary)) := by
    have hpI := ComputableInLogSpace.fst encBinCSPTD encUnary
    have hpi := ComputableInLogSpace.snd encBinCSPTD encUnary
    have hrangeK : ComputableInLogSpace
        (fun p : BinCSPTDInstance × ℕ =>
          List.range (min p.1.forest.depth p.1.csp.graph.vertices.length))
        encIU (encList encUnary) :=
      (ComputableInLogSpace.mapRangeUnary (hk'.comp hpI)
        (ComputableInLogSpace.fst encUnary encIU)).congr_fun fun _ => (List.map_id _).symm
    have hpred : ComputableInLogSpace
        (fun q : (BinCSPTDInstance × ℕ) × ℕ =>
          decide (elimDepthOfIdx q.1.1.forest q.1.1.csp.graph q.1.2 < q.2))
        (encPair encIU encUnary) encBool := by
      have hqP := ComputableInLogSpace.fst encIU encUnary
      have hqd := ComputableInLogSpace.snd encIU encUnary
      have hqI := hpI.comp hqP
      have hqi := hpi.comp hqP
      have hdep := logSpace_elimDepthOfIdx.comp
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair (logSpace_forestOf.comp hqI) (hG.comp hqI)) hqi)
      exact ComputableInLogSpace.unaryLt hdep hqd
    have hfilt := ComputableInLogSpace.listFilter hrangeK hpred
    exact ComputableInLogSpace.listMap hfilt
      (ComputableInLogSpace.pair (hpi.comp (ComputableInLogSpace.fst encIU encUnary))
        (ComputableInLogSpace.snd encIU encUnary))
  exact ComputableInLogSpace.listFlatMap logSpace_cspUniqueIdx hinner

private theorem logSpace_padCode (c : ℕ) :
    ComputableInLogSpace
      (fun q : BinCSPTDInstance × (ℕ × ℕ) =>
        4 * (q.2.1 * q.1.csp.graph.vertices.length + q.2.2) + c)
      (encPair encBinCSPTD (encPair encUnary encUnary)) encNat := by
  have hV := logSpace_graphVertices.comp (logSpace_binCSPGraph.comp logSpace_cspOf)
  have hn := ComputableInLogSpace.listLength.comp hV
  have hqI := ComputableInLogSpace.fst encBinCSPTD (encPair encUnary encUnary)
  have hqp := ComputableInLogSpace.snd encBinCSPTD (encPair encUnary encUnary)
  have hp1 := (ComputableInLogSpace.fst encUnary encUnary).comp hqp
  have hp2 := (ComputableInLogSpace.snd encUnary encUnary).comp hqp
  have hsum := ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMul hp1 (hn.comp hqI)) hp2
  have hmul4 := ComputableInLogSpace.unaryMulConst 4 hsum
  have haddc := ComputableInLogSpace.unaryAdd hmul4
    (ComputableInLogSpace.const (encMid := encUnary) c)
  exact (ComputableInLogSpace.unaryToBinary haddc).congr_fun fun q => by
    simp only [Function.comp_apply]; ring

private theorem logSpace_cspRealNodes :
    ComputableInLogSpace cspRealNodes encBinCSPTD (encList encNat) := by
  have h4i : ComputableInLogSpace (fun p : BinCSPTDInstance × ℕ => 4 * p.2)
      (encPair encBinCSPTD encUnary) encNat :=
    (ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryMulConst 4
        (ComputableInLogSpace.snd encBinCSPTD encUnary))).congr_fun fun p => by ring
  exact ComputableInLogSpace.listMap logSpace_cspUniqueIdx h4i

private theorem logSpace_cspPadNodes :
    ComputableInLogSpace cspPadNodes encBinCSPTD (encList encNat) :=
  ComputableInLogSpace.listMap logSpace_cspPadPairs (logSpace_padCode 1)

private theorem logSpace_cspDomNodes :
    ComputableInLogSpace cspDomNodes encBinCSPTD (encList encNat) := by
  have hDlen := ComputableInLogSpace.listLength.comp (logSpace_binCSPDomains.comp logSpace_cspOf)
  have hj := ComputableInLogSpace.fst encUnary encBinCSPTD
  have h4j2 : ComputableInLogSpace (fun p : ℕ × BinCSPTDInstance => 4 * p.1 + 2)
      (encPair encUnary encBinCSPTD) encNat :=
    (ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMulConst 4 hj)
        (ComputableInLogSpace.const (encMid := encUnary) 2))).congr_fun fun p => by
      ring
  exact ComputableInLogSpace.mapRangeUnary hDlen h4j2

private theorem logSpace_cspDummyDomNodes :
    ComputableInLogSpace cspDummyDomNodes encBinCSPTD (encList encNat) :=
  ComputableInLogSpace.listMap logSpace_cspPadPairs (logSpace_padCode 3)

private theorem logSpace_cspUniv :
    ComputableInLogSpace cspUniv encBinCSPTD (encList encNat) :=
  ComputableInLogSpace.listAppend
    (ComputableInLogSpace.listAppend
      (ComputableInLogSpace.listAppend logSpace_cspRealNodes logSpace_cspPadNodes)
      logSpace_cspDomNodes)
    logSpace_cspDummyDomNodes

private theorem logSpace_cspRelPr :
    ComputableInLogSpace cspRelPr encBinCSPTD (encList (encList encNat)) := by
  have hG := logSpace_binCSPGraph.comp logSpace_cspOf
  have hV := logSpace_graphVertices.comp hG
  have hn := ComputableInLogSpace.listLength.comp hV
  have hprReal : ComputableInLogSpace
      (fun I : BinCSPTDInstance =>
        (cspUniqueIdx I).flatMap fun i =>
          let u := I.csp.graph.vertices.getD i 0
          let pu := I.forest.parentOf u
          if pu == u then [] else [[4 * firstIdxOf I.csp.graph.vertices pu, 4 * i]])
      encBinCSPTD (encList (encList encNat)) := by
    have hbody : ComputableInLogSpace
        (fun p : BinCSPTDInstance × ℕ =>
          let u := p.1.csp.graph.vertices.getD p.2 0
          let pu := p.1.forest.parentOf u
          if pu == u then [] else [[4 * firstIdxOf p.1.csp.graph.vertices pu, 4 * p.2]])
        (encPair encBinCSPTD encUnary) (encList (encList encNat)) := by
      have hpI := ComputableInLogSpace.fst encBinCSPTD encUnary
      have hpi := ComputableInLogSpace.snd encBinCSPTD encUnary
      have hpV := hV.comp hpI
      have hpu := logSpace_getDNat hpV hpi
      have hppu := logSpace_parentOf.comp
        (ComputableInLogSpace.pair (logSpace_forestOf.comp hpI) hpu)
      have hcond := ComputableInLogSpace.equal hppu hpu
      have hfi := logSpace_firstIdxOf.comp (ComputableInLogSpace.pair hpV hppu)
      have h4fi : ComputableInLogSpace
          (fun p : BinCSPTDInstance × ℕ =>
            4 * firstIdxOf p.1.csp.graph.vertices
              (p.1.forest.parentOf (p.1.csp.graph.vertices.getD p.2 0)))
          (encPair encBinCSPTD encUnary) encNat :=
        (ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.unaryMulConst 4 hfi)).congr_fun fun p => by
          simp only [Function.comp_apply]; ring
      have h4i : ComputableInLogSpace (fun p : BinCSPTDInstance × ℕ => 4 * p.2)
          (encPair encBinCSPTD encUnary) encNat :=
        (ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.unaryMulConst 4 hpi)).congr_fun fun p => by ring
      have hpair := ComputableInLogSpace.listCons h4fi
        (ComputableInLogSpace.listSingleton.comp h4i)
      refine (ComputableInLogSpace.ite hcond
        (ComputableInLogSpace.const (encMid := encList (encList encNat)) [])
        (ComputableInLogSpace.listSingleton.comp hpair)).congr_fun fun p => by
        simp [beq_iff_eq]
    exact ComputableInLogSpace.listFlatMap logSpace_cspUniqueIdx hbody
  have hprPad : ComputableInLogSpace
      (fun I : BinCSPTDInstance =>
        (cspPadPairs I).map fun p =>
          let dep := elimDepthOfIdx I.forest I.csp.graph p.1
          if p.2 == dep + 1 then [4 * p.1, 4 * (p.1 * I.csp.graph.vertices.length + p.2) + 1]
          else [4 * (p.1 * I.csp.graph.vertices.length + (p.2 - 1)) + 1,
            4 * (p.1 * I.csp.graph.vertices.length + p.2) + 1])
      encBinCSPTD (encList (encList encNat)) := by
    have hbody : ComputableInLogSpace
        (fun q : BinCSPTDInstance × (ℕ × ℕ) =>
          let dep := elimDepthOfIdx q.1.forest q.1.csp.graph q.2.1
          if q.2.2 == dep + 1 then
            [4 * q.2.1, 4 * (q.2.1 * q.1.csp.graph.vertices.length + q.2.2) + 1]
          else [4 * (q.2.1 * q.1.csp.graph.vertices.length + (q.2.2 - 1)) + 1,
            4 * (q.2.1 * q.1.csp.graph.vertices.length + q.2.2) + 1])
        (encPair encBinCSPTD (encPair encUnary encUnary)) (encList encNat) := by
      have hqI := ComputableInLogSpace.fst encBinCSPTD (encPair encUnary encUnary)
      have hqp := ComputableInLogSpace.snd encBinCSPTD (encPair encUnary encUnary)
      have hp1 := (ComputableInLogSpace.fst encUnary encUnary).comp hqp
      have hp2 := (ComputableInLogSpace.snd encUnary encUnary).comp hqp
      have hdep := logSpace_elimDepthOfIdx.comp
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair (logSpace_forestOf.comp hqI) (hG.comp hqI)) hp1)
      have hdep1 := ComputableInLogSpace.unaryAdd hdep
        (ComputableInLogSpace.const (encMid := encUnary) 1)
      have hcond := ComputableInLogSpace.unaryEq hp2 hdep1
      have h4p1 : ComputableInLogSpace (fun q : BinCSPTDInstance × (ℕ × ℕ) => 4 * q.2.1)
          (encPair encBinCSPTD (encPair encUnary encUnary)) encNat :=
        (ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.unaryMulConst 4 hp1)).congr_fun fun q => by
          simp only [Function.comp_apply]; ring
      have hcur := logSpace_padCode 1
      have hp2m1 := ComputableInLogSpace.unarySub hp2
        (ComputableInLogSpace.const (encMid := encUnary) 1)
      have hprev : ComputableInLogSpace
          (fun q : BinCSPTDInstance × (ℕ × ℕ) =>
            4 * (q.2.1 * q.1.csp.graph.vertices.length + (q.2.2 - 1)) + 1)
          (encPair encBinCSPTD (encPair encUnary encUnary)) encNat :=
        (ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.unaryAdd
            (ComputableInLogSpace.unaryMulConst 4
              (ComputableInLogSpace.unaryAdd
                (ComputableInLogSpace.unaryMul hp1 (hn.comp hqI)) hp2m1))
            (ComputableInLogSpace.const (encMid := encUnary) 1))).congr_fun fun q => by
          simp only [Function.comp_apply]; ring
      have hthen := ComputableInLogSpace.listCons h4p1
        (ComputableInLogSpace.listSingleton.comp hcur)
      have helse := ComputableInLogSpace.listCons hprev
        (ComputableInLogSpace.listSingleton.comp hcur)
      refine (ComputableInLogSpace.ite hcond hthen helse).congr_fun fun q => by
        simp [beq_iff_eq]
    exact ComputableInLogSpace.listMap logSpace_cspPadPairs hbody
  exact ComputableInLogSpace.listAppend hprReal hprPad

private theorem logSpace_cspRelRt :
    ComputableInLogSpace cspRelRt encBinCSPTD (encList (encList encNat)) := by
  have hV := logSpace_graphVertices.comp (logSpace_binCSPGraph.comp logSpace_cspOf)
  have hpred : ComputableInLogSpace
      (fun p : BinCSPTDInstance × ℕ =>
        p.1.forest.parentOf (p.1.csp.graph.vertices.getD p.2 0) ==
          p.1.csp.graph.vertices.getD p.2 0)
      (encPair encBinCSPTD encUnary) encBool := by
    have hpI := ComputableInLogSpace.fst encBinCSPTD encUnary
    have hpi := ComputableInLogSpace.snd encBinCSPTD encUnary
    have hpu := logSpace_getDNat (hV.comp hpI) hpi
    have hppu := logSpace_parentOf.comp
      (ComputableInLogSpace.pair (logSpace_forestOf.comp hpI) hpu)
    refine (ComputableInLogSpace.equal hppu hpu).congr_fun fun p => Bool.eq_iff_iff.2 (by simp)
  have hfilt := ComputableInLogSpace.listFilter logSpace_cspUniqueIdx hpred
  have h4i : ComputableInLogSpace (fun p : BinCSPTDInstance × ℕ => 4 * p.2)
      (encPair encBinCSPTD encUnary) encNat :=
    (ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryMulConst 4
        (ComputableInLogSpace.snd encBinCSPTD encUnary))).congr_fun fun p => by ring
  have hrtReal := ComputableInLogSpace.listMap hfilt (ComputableInLogSpace.listSingleton.comp h4i)
  have hrtDom := ComputableInLogSpace.listMap logSpace_cspDomNodes
    (ComputableInLogSpace.listSingleton.comp (ComputableInLogSpace.snd encBinCSPTD encNat))
  have hrtDummy := ComputableInLogSpace.listMap logSpace_cspDummyDomNodes
    (ComputableInLogSpace.listSingleton.comp (ComputableInLogSpace.snd encBinCSPTD encNat))
  exact ComputableInLogSpace.listAppend
    (ComputableInLogSpace.listAppend hrtReal hrtDom) hrtDummy

private theorem logSpace_cspRelForb :
    ComputableInLogSpace cspRelForb encBinCSPTD (encList (encList encNat)) := by
  have hC := logSpace_cspOf
  have hG := logSpace_binCSPGraph.comp hC
  have hV := logSpace_graphVertices.comp hG
  have hD := logSpace_binCSPDomains.comp hC
  have hDlen := ComputableInLogSpace.listLength.comp hD
  let encInner := encPair encUnary (encPair encUnary encBinCSPTD)
  have hinner : ComputableInLogSpace
      (fun q : ℕ × (ℕ × BinCSPTDInstance) =>
        let e₁ := q.2.2.csp.domains.getD q.2.1 (0, 0)
        let e₂ := q.2.2.csp.domains.getD q.1 (0, 0)
        if decide (e₁.1 ∈ q.2.2.csp.graph.vertices) &&
            decide (e₂.1 ∈ q.2.2.csp.graph.vertices) &&
            isAdjB q.2.2.csp.graph e₁.1 e₂.1 &&
            !allowsB q.2.2.csp e₁.1 e₂.1 e₁.2 e₂.2 then
          [[4 * q.2.1 + 2, 4 * q.1 + 2]]
        else [])
      encInner (encList (encList encNat)) := by
    have hj₂ := ComputableInLogSpace.fst encUnary (encPair encUnary encBinCSPTD)
    have hrest := ComputableInLogSpace.snd encUnary (encPair encUnary encBinCSPTD)
    have hj₁ := (ComputableInLogSpace.fst encUnary encBinCSPTD).comp hrest
    have hqI := (ComputableInLogSpace.snd encUnary encBinCSPTD).comp hrest
    have hqD := hD.comp hqI; have hqV := hV.comp hqI
    have hqG := hG.comp hqI; have hqC := hC.comp hqI
    have he₁ := logSpace_getDPairNat hqD hj₁
    have he₂ := logSpace_getDPairNat hqD hj₂
    have he₁1 := (ComputableInLogSpace.fst encNat encNat).comp he₁
    have he₁2 := (ComputableInLogSpace.snd encNat encNat).comp he₁
    have he₂1 := (ComputableInLogSpace.fst encNat encNat).comp he₂
    have he₂2 := (ComputableInLogSpace.snd encNat encNat).comp he₂
    have hm1 := ComputableInLogSpace.listMem hqV he₁1
    have hm2 := ComputableInLogSpace.listMem hqV he₂1
    have hadj := computableInLogSpace_isAdjB.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.pair hqG he₁1) he₂1)
    have hall := logSpace_allowsB.comp
      (ComputableInLogSpace.pair hqC
        (ComputableInLogSpace.pair (ComputableInLogSpace.pair he₁1 he₂1)
          (ComputableInLogSpace.pair he₁2 he₂2)))
    have hcond := logSpace_boolAnd
      (logSpace_boolAnd (logSpace_boolAnd hm1 hm2) hadj) (logSpace_boolNot hall)
    have h4j1 : ComputableInLogSpace (fun q : ℕ × (ℕ × BinCSPTDInstance) => 4 * q.2.1 + 2)
        encInner encNat :=
      (ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMulConst 4 hj₁)
          (ComputableInLogSpace.const (encMid := encUnary) 2))).congr_fun fun q => by
        simp only [Function.comp_apply]; ring
    have h4j2 : ComputableInLogSpace (fun q : ℕ × (ℕ × BinCSPTDInstance) => 4 * q.1 + 2)
        encInner encNat :=
      (ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMulConst 4 hj₂)
          (ComputableInLogSpace.const (encMid := encUnary) 2))).congr_fun fun q => by
        ring
    have hpair := ComputableInLogSpace.listCons h4j1
      (ComputableInLogSpace.listSingleton.comp h4j2)
    exact ComputableInLogSpace.ite hcond
      (ComputableInLogSpace.listSingleton.comp hpair)
      (ComputableInLogSpace.const (encMid := encList (encList encNat)) [])
  have houter := ComputableInLogSpace.flatMapRangeUnary
    (hDlen.comp (ComputableInLogSpace.snd encUnary encBinCSPTD)) hinner
  exact ComputableInLogSpace.flatMapRangeUnary hDlen houter

private theorem logSpace_cspRelDm :
    ComputableInLogSpace cspRelDm encBinCSPTD (encList (encList encNat)) := by
  have hC := logSpace_cspOf
  have hV := logSpace_graphVertices.comp (logSpace_binCSPGraph.comp hC)
  have hD := logSpace_binCSPDomains.comp hC
  have hDlen := ComputableInLogSpace.listLength.comp hD
  have hdmReal : ComputableInLogSpace
      (fun I : BinCSPTDInstance =>
        (List.range I.csp.domains.length).flatMap fun j =>
          let e := I.csp.domains.getD j (0, 0)
          if decide (e.1 ∈ I.csp.graph.vertices) then
            [[4 * firstIdxOf I.csp.graph.vertices e.1, 4 * j + 2]]
          else [])
      encBinCSPTD (encList (encList encNat)) := by
    have hbody : ComputableInLogSpace
        (fun p : ℕ × BinCSPTDInstance =>
          let e := p.2.csp.domains.getD p.1 (0, 0)
          if decide (e.1 ∈ p.2.csp.graph.vertices) then
            [[4 * firstIdxOf p.2.csp.graph.vertices e.1, 4 * p.1 + 2]]
          else [])
        (encPair encUnary encBinCSPTD) (encList (encList encNat)) := by
      have hj := ComputableInLogSpace.fst encUnary encBinCSPTD
      have hpI := ComputableInLogSpace.snd encUnary encBinCSPTD
      have hpV := hV.comp hpI
      have he := logSpace_getDPairNat (hD.comp hpI) hj
      have he1 := (ComputableInLogSpace.fst encNat encNat).comp he
      have hcond := ComputableInLogSpace.listMem hpV he1
      have hfi := logSpace_firstIdxOf.comp (ComputableInLogSpace.pair hpV he1)
      have h4fi : ComputableInLogSpace
          (fun p : ℕ × BinCSPTDInstance =>
            4 * firstIdxOf p.2.csp.graph.vertices (p.2.csp.domains.getD p.1 (0, 0)).1)
          (encPair encUnary encBinCSPTD) encNat :=
        (ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.unaryMulConst 4 hfi)).congr_fun fun p => by
          simp only [Function.comp_apply]; ring
      have h4j2 : ComputableInLogSpace (fun p : ℕ × BinCSPTDInstance => 4 * p.1 + 2)
          (encPair encUnary encBinCSPTD) encNat :=
        (ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMulConst 4 hj)
            (ComputableInLogSpace.const (encMid := encUnary) 2))).congr_fun fun p => by
          ring
      have hpair := ComputableInLogSpace.listCons h4fi
        (ComputableInLogSpace.listSingleton.comp h4j2)
      exact ComputableInLogSpace.ite hcond
        (ComputableInLogSpace.listSingleton.comp hpair)
        (ComputableInLogSpace.const (encMid := encList (encList encNat)) [])
    exact ComputableInLogSpace.flatMapRangeUnary hDlen hbody
  have hdmPad := ComputableInLogSpace.listMap logSpace_cspPadPairs
    (ComputableInLogSpace.listCons (logSpace_padCode 1)
      (ComputableInLogSpace.listSingleton.comp (logSpace_padCode 3)))
  exact ComputableInLogSpace.listAppend hdmReal hdmPad

private theorem logSpace_cspRelForest :
    ComputableInLogSpace cspRelForest encBinCSPTD (encList (encList encNat)) :=
  ComputableInLogSpace.listMap
    (ComputableInLogSpace.listAppend logSpace_cspRealNodes logSpace_cspPadNodes)
    (ComputableInLogSpace.listSingleton.comp (ComputableInLogSpace.snd encBinCSPTD encNat))

private theorem binCSPTDToForestFOMC_alg_eq (I : BinCSPTDInstance) :
    binCSPTDToForestFOMC_alg I = binCSPTDToForestFOMC I := by
  unfold binCSPTDToForestFOMC_alg; simp only [binCSPTDToForestFOMC_eq]
  by_cases hval : checkValidForest I.forest I.csp.graph = true
  · have hF : I.forest.IsValidFor I.csp.graph := (checkValidForest_eq_true_iff _ _).1 hval
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hk0
    · rfl
    · have hpad_eq : cspPadPairs I =
          (cspUniqueIdx I).flatMap fun i =>
            ((List.range (min I.forest.depth I.csp.graph.vertices.length)).filter fun d =>
              decide (elimDepthOf I.forest I.csp.graph
                (I.csp.graph.vertices.getD i 0) < d)).map fun d => (i, d) := by
        unfold cspPadPairs
        refine List.flatMap_congr fun i hi => ?_
        unfold cspUniqueIdx at hi
        rw [List.mem_filter, List.mem_range] at hi
        congr 1; refine List.filter_congr fun d _ => ?_
        rw [elimDepthOfIdx_eq hF hi.1]
      have hprPad_eq :
          (cspPadPairs I).map (fun p =>
            let dep := elimDepthOfIdx I.forest I.csp.graph p.1
            if p.2 == dep + 1 then [4 * p.1, 4 * (p.1 * I.csp.graph.vertices.length + p.2) + 1]
            else [4 * (p.1 * I.csp.graph.vertices.length + (p.2 - 1)) + 1,
              4 * (p.1 * I.csp.graph.vertices.length + p.2) + 1]) =
          ((cspUniqueIdx I).flatMap fun i =>
            ((List.range (min I.forest.depth I.csp.graph.vertices.length)).filter fun d =>
              decide (elimDepthOf I.forest I.csp.graph
                (I.csp.graph.vertices.getD i 0) < d)).map fun d => (i, d)).map (fun p =>
            let dep := elimDepthOf I.forest I.csp.graph (I.csp.graph.vertices.getD p.1 0)
            if p.2 == dep + 1 then [4 * p.1, 4 * (p.1 * I.csp.graph.vertices.length + p.2) + 1]
            else [4 * (p.1 * I.csp.graph.vertices.length + (p.2 - 1)) + 1,
              4 * (p.1 * I.csp.graph.vertices.length + p.2) + 1]) := by
        rw [hpad_eq]
        refine List.map_congr_left fun p hp => ?_
        simp only [cspUniqueIdx, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range] at hp
        obtain ⟨i, ⟨hi, _⟩, d, _, rfl⟩ := hp
        dsimp only; rw [elimDepthOfIdx_eq hF hi]
      unfold cspUniv cspRelPr cspRelRt cspRelForb cspRelDm cspRelForest
        cspRealNodes cspPadNodes cspDomNodes cspDummyDomNodes
      congr 1; congr 1
      · simp only [hpad_eq, cspUniqueIdx]
      · rw [hprPad_eq]; simp only [hpad_eq, cspUniqueIdx]
  · simp [hval]

/-- `binCSPTDToForestFOMC` is computable in deterministic logarithmic space. -/
public theorem binCSPTDToForestFOMC_logSpace :
    ComputableInLogSpace binCSPTDToForestFOMC encBinCSPTD encForestFOMC := by
  have hG := logSpace_binCSPGraph.comp logSpace_cspOf
  have hn := ComputableInLogSpace.listLength.comp (logSpace_graphVertices.comp hG)
  have hk' := logSpace_minDepthLen (logSpace_elimDepth.comp logSpace_forestOf) hn
  have hnotValid := logSpace_boolNot
    (logSpace_checkValidForest.comp (ComputableInLogSpace.pair logSpace_forestOf hG))
  have hk'0 := ComputableInLogSpace.unaryEq hk'
    (ComputableInLogSpace.const (encMid := encUnary) 0)
  have hrels := ComputableInLogSpace.listCons logSpace_cspRelPr
    (ComputableInLogSpace.listCons logSpace_cspRelRt
      (ComputableInLogSpace.listCons logSpace_cspRelForb
        (ComputableInLogSpace.listCons logSpace_cspRelDm
          (ComputableInLogSpace.listSingleton.comp logSpace_cspRelForest))))
  have hmkStruct : ComputableInLogSpace
      (fun p : List ℕ × List (List (List ℕ)) => FinRelStruct.mk p.1 p.2)
      (encPair (encList encNat) (encList (encList (encList encNat)))) encFinRelStruct :=
    ComputableInLogSpace.id.congr fun _ => rfl
  have hstruct := hmkStruct.comp (ComputableInLogSpace.pair logSpace_cspUniv hrels)
  have hsent := logSpace_cspToGuidedSentence.comp hk'
  have hmkInst : ComputableInLogSpace
      (fun p : FinRelStruct × ForallGuidedSentence => ForestFOMCInstance.mk p.1 p.2)
      (encPair encFinRelStruct encForallGuided) encForestFOMC :=
    ComputableInLogSpace.id.congr fun _ => rfl
  have hmain := hmkInst.comp (ComputableInLogSpace.pair hstruct hsent)
  have hinnerIte := ComputableInLogSpace.ite hk'0
    (ComputableInLogSpace.const (encMid := encForestFOMC) yesForestFOMC) hmain
  have houterIte := ComputableInLogSpace.ite hnotValid
    (ComputableInLogSpace.const (encMid := encForestFOMC) noForestFOMC) hinnerIte
  refine houterIte.congr_fun fun I => ?_
  rw [← binCSPTDToForestFOMC_alg_eq]
  unfold binCSPTDToForestFOMC_alg
  dsimp only [Function.comp_apply]
  by_cases h1 : (!checkValidForest I.forest I.csp.graph) = true
  · simp only [h1, ↓reduceIte]
  · have h1f : (!checkValidForest I.forest I.csp.graph) = false := Bool.eq_false_iff.2 h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (min I.forest.depth I.csp.graph.vertices.length = 0)
    · simp only [h2, decide_true, beq_self_eq_true, ↓reduceIte]
    · have h2b : (min I.forest.depth I.csp.graph.vertices.length == 0) = false :=
        beq_eq_false_iff_ne.2 h2
      simp only [h2, decide_false, h2b, Bool.false_eq_true, ↓reduceIte]

/-! ### Parameter bound and `XSLP`-hardness of `ForestFOMC sig₅` -/

private theorem computableNat_pow_const (d : ℕ) {f : ℕ → ℕ} (hf : ComputableNat f) :
    ComputableNat (fun k => f k ^ d) := by
  induction d with
  | zero => exact (ComputableNat.const 1).congr fun _ => by simp
  | succ d ih => exact (ih.mul hf).congr fun k => by rw [pow_succ]

/-- The sentence encoding length produced by `binCSPTDToForestFOMC` is bounded by a computable
polynomial function of `I.param`. -/
public theorem binCSPTDToForestFOMC_param_le :
    ∃ h : ℕ → ℕ, ComputableNat h ∧ ∀ I : BinCSPTDInstance,
      (binCSPTDToForestFOMC I).param ≤ h I.param := by
  obtain ⟨C, d, hbound⟩ := logSpace_cspToGuidedSentence.polyBounded_length.exists_le
  set c₀ := (encForallGuided noForestFOMC.sentence).length +
    (encForallGuided yesForestFOMC.sentence).length
  refine ⟨fun k => c₀ + C * (k + 1) ^ d, (ComputableNat.const c₀).add
      ((ComputableNat.const C).mul
        (computableNat_pow_const d (ComputableNat.id.add (ComputableNat.const 1)))), fun I => ?_⟩
  simp only [binCSPTDToForestFOMC_eq, ForestFOMCInstance.param_unfold_eq]
  by_cases h1 : (!checkValidForest I.forest I.csp.graph) = true
  · simp only [h1, ↓reduceIte]; dsimp only [c₀]; omega
  · have h1f : (!checkValidForest I.forest I.csp.graph) = false := Bool.eq_false_iff.2 h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (min I.forest.depth I.csp.graph.vertices.length == 0) = true
    · simp only [h2, ↓reduceIte]; dsimp only [c₀]; omega
    · have h2f : (min I.forest.depth I.csp.graph.vertices.length == 0) = false :=
        Bool.eq_false_iff.2 h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      have hle : min I.forest.depth I.csp.graph.vertices.length ≤ I.param :=
        Nat.min_le_left _ _
      have hb := hbound (min I.forest.depth I.csp.graph.vertices.length)
      simp only [encUnary_apply, List.length_replicate] at hb
      have hpow : (min I.forest.depth I.csp.graph.vertices.length + 1) ^ d ≤ (I.param + 1) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      have hmul : C * (min I.forest.depth I.csp.graph.vertices.length + 1) ^ d ≤
          C * (I.param + 1) ^ d := Nat.mul_le_mul_left C hpow
      omega

/-- Direction `(1) ⇒ (2)` of Theorem `thm:logic-characterization`: `ForestFOMC sig₅` is
`XSLP`-hard under `pl`-reductions. -/
public theorem binCSPTD_plReducible_forestFOMC :
    XSLPHard encForestFOMC ForestFOMCInstance.param (ForestFOMC sig₅) := by
  obtain ⟨h, hh, hparam⟩ := binCSPTDToForestFOMC_param_le
  exact ⟨binCSPTDToForestFOMC, h, hh,
    ComputableInLogSpace.computableInPL binCSPTDToForestFOMC_logSpace,
    hparam, fun I => (binCSPTDToForestFOMC_mem_iff I).symm⟩

end Papers.arxiv_2208_12543
