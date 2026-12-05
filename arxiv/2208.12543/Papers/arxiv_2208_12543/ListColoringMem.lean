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

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.GraphParams
public import Papers.arxiv_2208_12543.NormalizedSAT
public import Papers.arxiv_2208_12543.DowneyFellows
public import Papers.arxiv_2208_12543.ListColoringMemCore
public import Papers.arxiv_2208_12543.ModulatorMem
public import Papers.arxiv_2208_12543.ListColoringMemSem
import Papers.arxiv_2208_12543.ModulatorFPT
import Papers.arxiv_2208_12543.VertexCoverW3
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Even-Level `W[2d]`-Membership for List Coloring (Appendix B)

This module completes the semantic equivalence and polynomial-time computability of
`listColToNormEven` and proves the Appendix B membership results of `arXiv:2208.12543`:

* `lem_listcol_vc_membership` (`lem:listcol_vc_membership`): `ListColoring` parameterized by
  vertex cover belongs to `W[2]`.
* `cor_listcol_even_membership_treedepth` and `cor_listcol_even_membership_depthForest`
  (`cor:listcol_even_membership`): for `d ≥ 2`, `ListColoring` parameterized by modulator to
  treedepth `d` (or depth-`d` forest) belongs to `W[2d]`.
* `thm_listcol_even` (`thm:listcol_even`): unified statement for all `d ≥ 1`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Polynomial-time computability of `listColToNormEven` -/

section PolyListColMem

private theorem poly_singleton' {α : Type} {enc : α ↪ List Bool} :
    ComputableInPolyTime (fun x : α => [x]) enc (encList enc) :=
  ComputableInPolyTime.cons' ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encList enc) [])

private theorem poly_padFrom2 : ∀ r : ℕ,
    ComputableInPolyTime (padFrom2 r) (encNormFormula 2) (encNormFormula (2 * r + 2))
  | 0 => ComputableInPolyTime.id'
  | r + 1 =>
    poly_singleton'.comp (poly_singleton'.comp (poly_padFrom2 r))

/-- Polynomial-time `BEq` on `List ℕ`. -/
private theorem poly_listNat_beq {γ : Type} {encγ : γ ↪ List Bool}
    {f g : γ → List ℕ}
    (hf : ComputableInPolyTime f encγ (encList encNat))
    (hg : ComputableInPolyTime g encγ (encList encNat)) :
    ComputableInPolyTime (fun x => f x == g x) encγ encBool := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hlen1 := (ComputableInPolyTime.length_list encNat).comp hf
  have hlen2 := (ComputableInPolyTime.length_list encNat).comp hg
  have hlenEq := poly_binary_beq (hb.comp hlen1) (hb.comp hlen2)
  have hrange := ComputableInPolyTime.range.comp hlen1
  have hall : ComputableInPolyTime
      (fun x => (List.range (f x).length).all fun i => (f x).getD i 0 == (g x).getD i 0)
      encγ encBool := by
    refine ComputableInPolyTime.allWithInput hrange ?_
    have hf1 := hf.comp (ComputableInPolyTime.fst encγ encUnary)
    have hg1 := hg.comp (ComputableInPolyTime.fst encγ encUnary)
    have hi1 := ComputableInPolyTime.snd encγ encUnary
    exact poly_binary_beq (ComputableInPolyTime.listGetDWithInput (fallback := 0) hf1 hi1)
      (ComputableInPolyTime.listGetDWithInput (fallback := 0) hg1 hi1)
  refine (poly_bool_and hlenEq hall).of_enc_eq fun x => congrArg encBool <| by
    dsimp only [Function.comp_apply]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    constructor
    · intro h
      refine ⟨congrArg List.length h, fun i hi => by rw [h]⟩
    · rintro ⟨hlen, hall⟩
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have h := hall i hi₁
      rwa [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at h

/-- `l.dedup` equals keeping every element that does not reappear strictly later. -/
private lemma list_dedup_eq_last_occ {α : Type*} [DecidableEq α] (a₀ : α) (l : List α) :
    ((List.range l.length).filter fun i =>
      !((List.range l.length).any fun j => decide (i < j) && (l.getD i a₀ == l.getD j a₀))).map
      (fun i => l.getD i a₀) = l.dedup := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hstep : ∀ i : ℕ, (x :: xs).getD (i + 1) a₀ = xs.getD i a₀ := fun _ => rfl
    have hrange : List.range (x :: xs).length = 0 :: (List.range xs.length).map Nat.succ := by
      rw [List.length_cons, List.range_succ_eq_map]
    rw [hrange, List.filter_cons]
    have h0 : (!((0 :: (List.range xs.length).map Nat.succ).any fun j =>
        decide (0 < j) && ((x :: xs).getD 0 a₀ == (x :: xs).getD j a₀))) =
        decide (x ∉ xs) := by
      apply Bool.eq_iff_iff.2
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_cons, Bool.or_eq_true,
        List.any_eq_true, List.mem_map, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, not_or, not_exists, not_and]
      constructor
      · rintro ⟨_, h2⟩ hmem
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hmem
        refine h2 (k + 1) ⟨k, hk, rfl⟩ (Nat.succ_pos k) ?_
        rw [List.getD_eq_getElem (x :: xs) a₀ (Nat.succ_lt_succ hk)]
        exact hkx.symm
      · intro hnot
        refine ⟨by omega, fun j ⟨k, hk, hjk⟩ _ heq => ?_⟩
        subst hjk
        rw [List.getD_eq_getElem (x :: xs) a₀ (Nat.succ_lt_succ hk)] at heq
        change x = xs[k] at heq
        exact hnot (heq ▸ List.getElem_mem hk)
    have htail :
        (((List.range xs.length).map Nat.succ).filter fun i =>
          !((0 :: (List.range xs.length).map Nat.succ).any fun j =>
            decide (i < j) && ((x :: xs).getD i a₀ == (x :: xs).getD j a₀))).map
          (fun i => (x :: xs).getD i a₀) = xs.dedup := by
      rw [List.filter_map, List.map_map, ← ih]
      congr 1
      apply List.filter_congr
      intro i _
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

/-- Generic polynomial-time `List.dedup` given a polynomial-time equality test. -/
private theorem poly_list_dedup {α γ : Type} [DecidableEq α] {encA : α ↪ List Bool}
    {encγ : γ ↪ List Bool} (a₀ : α)
    (hbeq : ComputableInPolyTime (fun p : α × α => p.1 == p.2) (encPair encA encA) encBool)
    {f : γ → List α} (hf : ComputableInPolyTime f encγ (encList encA)) :
    ComputableInPolyTime (fun x => (f x).dedup) encγ (encList encA) := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hlen := (ComputableInPolyTime.length_list encA).comp hf
  have hrange := ComputableInPolyTime.range.comp hlen
  have hfilt : ComputableInPolyTime
      (fun x => (List.range (f x).length).filter fun i =>
        !((List.range (f x).length).any fun j =>
          decide (i < j) && ((f x).getD i a₀ == (f x).getD j a₀)))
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
    have hgi := ComputableInPolyTime.listGetDWithInput (fallback := a₀) (hf.comp hx2) hi2
    have hgj := ComputableInPolyTime.listGetDWithInput (fallback := a₀) (hf.comp hx2) hj2
    have heq := hbeq.comp (hgi.prod hgj)
    exact (poly_bool_and hlt heq).of_enc_eq fun q => congrArg encBool <| by
      dsimp only [Function.comp_apply]
      have h1 : decide (q.1.2 + 1 ≤ q.2) = decide (q.1.2 < q.2) :=
        Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; omega)
      rw [h1]
  have hmap : ComputableInPolyTime
      (fun x => ((List.range (f x).length).filter fun i =>
        !((List.range (f x).length).any fun j =>
          decide (i < j) && ((f x).getD i a₀ == (f x).getD j a₀))).map
        fun i => (f x).getD i a₀) encγ (encList encA) :=
    ComputableInPolyTime.mapWithInput hfilt
      (ComputableInPolyTime.listGetDWithInput (fallback := a₀)
        (hf.comp (ComputableInPolyTime.fst encγ encUnary))
        (ComputableInPolyTime.snd encγ encUnary))
  exact hmap.of_enc_eq fun x => congrArg (encList encA) (list_dedup_eq_last_occ a₀ (f x)).symm

/-- `List.idxOf` equals the head of filtered matching indices (or `l.length` if absent). -/
private lemma list_idxOf_eq_headD {α : Type*} [BEq α] (a₀ : α) (l : List α) (a : α) :
    (((List.range l.length).filter fun i => l.getD i a₀ == a).headD l.length) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hrange : List.range (x :: xs).length = 0 :: (List.range xs.length).map Nat.succ := by
      rw [List.length_cons, List.range_succ_eq_map]
    rw [hrange, List.filter_cons, List.idxOf_cons]
    change (if (x == a) = true then 0 :: _ else _).headD (xs.length + 1) =
      if (x == a) = true then 0 else (xs.idxOf a) + 1
    by_cases hxa : (x == a) = true
    · simp [hxa]
    · simp only [hxa]
      have hfilt_eq :
          ((List.range xs.length).map Nat.succ).filter (fun i => (x :: xs).getD i a₀ == a) =
          ((List.range xs.length).filter fun i => xs.getD i a₀ == a).map Nat.succ := by
        rw [List.filter_map]; rfl
      rw [hfilt_eq]
      cases hfilt : (List.range xs.length).filter (fun i => xs.getD i a₀ == a) with
      | nil =>
        rw [hfilt] at ih
        simp only [List.headD_nil] at ih
        simp [List.headD, ih]
      | cons hd tl =>
        rw [hfilt] at ih
        simp only [List.headD_cons] at ih
        simp [List.headD, ih]

/-- Generic polynomial-time `List.idxOf` given a polynomial-time equality test. -/
private theorem poly_list_idxOf {α γ : Type} [BEq α] {encA : α ↪ List Bool}
    {encγ : γ ↪ List Bool} (a₀ : α)
    (hbeq : ComputableInPolyTime (fun p : α × α => p.1 == p.2) (encPair encA encA) encBool)
    {fl : γ → List α} {fa : γ → α}
    (hfl : ComputableInPolyTime fl encγ (encList encA))
    (hfa : ComputableInPolyTime fa encγ encA) :
    ComputableInPolyTime (fun x => (fl x).idxOf (fa x)) encγ encNat := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hlen := (ComputableInPolyTime.length_list encA).comp hfl
  have hrange := ComputableInPolyTime.range.comp hlen
  have hfilt : ComputableInPolyTime
      (fun x => (List.range (fl x).length).filter fun i => (fl x).getD i a₀ == fa x)
      encγ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrange ?_
    have hgi := ComputableInPolyTime.listGetDWithInput (fallback := a₀)
      (hfl.comp (ComputableInPolyTime.fst encγ encUnary))
      (ComputableInPolyTime.snd encγ encUnary)
    exact hbeq.comp (hgi.prod (hfa.comp (ComputableInPolyTime.fst encγ encUnary)))
  have hfiltB : ComputableInPolyTime
      (fun x => (List.range (fl x).length).filter fun i => (fl x).getD i a₀ == fa x)
      encγ (encList encNat) :=
    (ComputableInPolyTime.mapWithInput (f := fun _ m => m) hfilt
      (hb.comp (ComputableInPolyTime.snd encγ encUnary))).of_enc_eq
      fun _ => congrArg (encList encNat) (by simp)
  have hhead : ComputableInPolyTime
      (fun x => ((List.range (fl x).length).filter fun i => (fl x).getD i a₀ == fa x).getD 0 0)
      encγ encNat :=
    ComputableInPolyTime.listGetDWithInput (fallback := 0) hfiltB
      (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hisEmp := (ComputableInPolyTime.listIsEmpty' encNat).comp hfiltB
  refine (ComputableInPolyTime.ite' hisEmp (hb.comp hlen) hhead).of_enc_eq fun x =>
    congrArg encNat <| by
      dsimp only [Function.comp_apply]
      rw [← list_idxOf_eq_headD a₀ (fl x) (fa x)]
      have haux : ∀ l : List ℕ,
          l.headD (fl x).length = if l.isEmpty = true then (fl x).length else l.getD 0 0 := by
        intro l; cases l <;> rfl
      exact haux _

private abbrev LCState : Type :=
  (ListColoringInstance × List ℕ) ×
    (List (ℕ × ℕ) × (List (List ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ))))

private abbrev encLCState : LCState ↪ List Bool :=
  encPair (encPair encListColoring (encList encNat))
    (encPair (encList (encPair encNat encNat))
      (encPair (encList (encList encNat))
        (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))))

private theorem poly_lcCompatAnc {γ : Type} {encγ : γ ↪ List Bool}
    {fG : γ → Cslib.Complexity.Graph} {fu fc : γ → ℕ} {fanc : γ → List (ℕ × ℕ)}
    (hG : ComputableInPolyTime fG encγ encGraph)
    (hu : ComputableInPolyTime fu encγ encNat)
    (hc : ComputableInPolyTime fc encγ encNat)
    (hanc : ComputableInPolyTime fanc encγ (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x => lcCompatAnc (fG x) (fu x) (fc x) (fanc x)) encγ encBool := by
  simp only [lcCompatAnc_eq]
  refine ComputableInPolyTime.allWithInput hanc ?_
  let enc1 := encPair encγ (encPair encNat encNat)
  have hx1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.1) enc1 encγ :=
    ComputableInPolyTime.fst _ _
  have hp1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.1) enc1 encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hp2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2) enc1 encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hadj := computableInPolyTime_isAdjB.comp (((hG.comp hx1).prod (hu.comp hx1)).prod hp1)
  have heq := poly_binary_beq hp2 (hc.comp hx1)
  exact poly_bool_not (poly_bool_and hadj heq)

private theorem poly_lcNbhdIdx {γ : Type} {encγ : γ ↪ List Bool}
    {fG : γ → Cslib.Complexity.Graph} {fW : γ → List ℕ} {fv : γ → ℕ}
    (hG : ComputableInPolyTime fG encγ encGraph)
    (hW : ComputableInPolyTime fW encγ (encList encNat))
    (hv : ComputableInPolyTime fv encγ encNat) :
    ComputableInPolyTime (fun x => lcNbhdIdx (fG x) (fW x) (fv x)) encγ (encList encNat) := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hk := (ComputableInPolyTime.length_list encNat).comp hW
  have hrangeK := ComputableInPolyTime.range.comp hk
  have hfilt : ComputableInPolyTime
      (fun x => (List.range (fW x).length).filter fun i =>
        isAdjB (fG x) (fv x) ((fW x).getD i 0)) encγ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrangeK ?_
    let enc1 := encPair encγ encUnary
    have hx1 : ComputableInPolyTime (fun p : γ × ℕ => p.1) enc1 encγ :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun p : γ × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hw := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hW.comp hx1) hi1
    exact computableInPolyTime_isAdjB.comp (((hG.comp hx1).prod (hv.comp hx1)).prod hw)
  exact (ComputableInPolyTime.mapWithInput (f := fun _ i => i) hfilt
    (hb.comp (ComputableInPolyTime.snd encγ encUnary))).of_enc_eq
    fun x => congrArg (encList encNat) (by simp [lcNbhdIdx_eq])

private theorem poly_lcF5 :
    ComputableInPolyTime
      (fun p : LCState × (ℕ × ℕ) => lcF5 p.1.1.1.graph p.1.1.2 p.1.2.2.2 p.2.1 p.2.2)
      (encPair encLCState (encPair encNat encNat)) (encNormFormula 2) := by
  have hb := ComputableInPolyTime.unary_to_binary
  let enc0 := encPair encLCState (encPair encNat encNat)
  have hs0 : ComputableInPolyTime (fun p : LCState × (ℕ × ℕ) => p.1) enc0 encLCState :=
    ComputableInPolyTime.fst _ _
  have hI0 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hs0)
  have hG0 := computableInPolyTime_listColoringGraph hI0
  have hW0 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hs0)
  have hV0 := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hs0))
  have h20 : ComputableInPolyTime (fun p : LCState × (ℕ × ℕ) => p.2)
      enc0 (encPair encNat encNat) := ComputableInPolyTime.snd _ _
  have hv0 := (ComputableInPolyTime.fst encNat encNat).comp h20
  have hc0 := (ComputableInPolyTime.snd encNat encNat).comp h20
  have hVlen := (ComputableInPolyTime.length_list
    (encPair (encPair encNat encNat) (encPair encNat encNat))).comp hV0
  have hrangeV := ComputableInPolyTime.range.comp hVlen
  simp only [lcF5_eq]
  have hfilt : ComputableInPolyTime
      (fun p : LCState × (ℕ × ℕ) =>
        (List.range p.1.2.2.2.length).filter fun m =>
          let e := p.1.2.2.2.getD m ((0, 0), (0, 0))
          (e.1.1 == 0) && isAdjB p.1.1.1.graph p.2.1 (p.1.1.2.getD e.1.2 0) && (e.2.2 == p.2.2))
      enc0 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrangeV ?_
    let enc1 := encPair enc0 encUnary
    have hp1 : ComputableInPolyTime (fun q : (LCState × (ℕ × ℕ)) × ℕ => q.1) enc1 enc0 :=
      ComputableInPolyTime.fst _ _
    have hm1 : ComputableInPolyTime (fun q : (LCState × (ℕ × ℕ)) × ℕ => q.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have he := ComputableInPolyTime.listGetDWithInput (fallback := ((0, 0), (0, 0)))
      (hV0.comp hp1) hm1
    have he11 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp he)
    have he12 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp he)
    have he22 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
    have hk := (ComputableInPolyTime.length_list encNat).comp (hW0.comp hp1)
    have hidxU := ComputableInPolyTime.binary_min_unary' hk he12
    have hw : ComputableInPolyTime
        (fun q : (LCState × (ℕ × ℕ)) × ℕ =>
          q.1.1.1.2.getD ((q.1.1.2.2.2.getD q.2 ((0, 0), (0, 0))).1.2) 0) enc1 encNat :=
      (ComputableInPolyTime.listGetDWithInput (fallback := 0) (hW0.comp hp1) hidxU).of_enc_eq
        fun q => congrArg encNat <| by
          dsimp only [Function.comp_apply]
          by_cases hlt : (q.1.1.2.2.2.getD q.2 ((0, 0), (0, 0))).1.2 < q.1.1.1.2.length
          · rw [Nat.min_eq_right hlt.le]
          · have hge := Nat.le_of_not_lt hlt
            rw [Nat.min_eq_left hge, List.getD_eq_default _ _ le_rfl,
              List.getD_eq_default _ _ hge]
    have hadj := computableInPolyTime_isAdjB.comp
      ((((hG0.comp hp1).prod (hv0.comp hp1)).prod hw))
    exact poly_bool_and
      (poly_bool_and (poly_binary_beq he11 (ComputableInPolyTime.const 0)) hadj)
      (poly_binary_beq he22 (hc0.comp hp1))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact poly_singleton'.comp
    ((hb.comp (ComputableInPolyTime.snd enc0 encUnary)).prod (ComputableInPolyTime.const false))

private theorem poly_lcF3Clauses :
    ComputableInPolyTime
      (fun p : LCState × (List (ℕ × ℕ) × ℕ) =>
        lcF3Clauses p.1.1.1 p.1.1.2 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encPair encLCState (encPair (encList (encPair encNat encNat)) encNat))
      (encNormFormula 2) := by
  have hb := ComputableInPolyTime.unary_to_binary
  let enc0 := encPair encLCState (encPair (encList (encPair encNat encNat)) encNat)
  have hs0 : ComputableInPolyTime (fun p : LCState × (List (ℕ × ℕ) × ℕ) => p.1) enc0 encLCState :=
    ComputableInPolyTime.fst _ _
  have hI0 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hs0)
  have hG0 := computableInPolyTime_listColoringGraph hI0
  have hL0 := computableInPolyTime_listColoringLists hI0
  have hW0 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hs0)
  have hgs0 := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hs0))
  have hV0 := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hs0))
  have h20 : ComputableInPolyTime (fun p : LCState × (List (ℕ × ℕ) × ℕ) => p.2)
      enc0 (encPair (encList (encPair encNat encNat)) encNat) := ComputableInPolyTime.snd _ _
  have hanc0 := (ComputableInPolyTime.fst _ _).comp h20
  have hu0 := (ComputableInPolyTime.snd _ _).comp h20
  have hkb := hb.comp ((ComputableInPolyTime.length_list encNat).comp hW0)
  have hVlen := (ComputableInPolyTime.length_list
    (encPair (encPair encNat encNat) (encPair encNat encNat))).comp hV0
  have hrangeV := ComputableInPolyTime.range.comp hVlen
  have hS := poly_lcNbhdIdx hG0 hW0 hu0
  have hSem := (ComputableInPolyTime.listIsEmpty' encNat).comp hS
  have hSr := hb.comp ((ComputableInPolyTime.length_list encNat).comp hS)
  have hallowFilt : ComputableInPolyTime
      (fun p : LCState × (List (ℕ × ℕ) × ℕ) =>
        p.1.1.1.lists.filter fun q => q.1 == p.2.2 && lcCompatAnc p.1.1.1.graph p.2.2 q.2 p.2.1)
      enc0 (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hL0 ?_
    let enc1 := encPair enc0 (encPair encNat encNat)
    have hp1 : ComputableInPolyTime (fun r : _ × (ℕ × ℕ) => r.1) enc1 enc0 :=
      ComputableInPolyTime.fst _ _
    have hq1 : ComputableInPolyTime (fun r : _ × (ℕ × ℕ) => r.2.1) enc1 encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hq2 : ComputableInPolyTime (fun r : _ × (ℕ × ℕ) => r.2.2) enc1 encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact poly_bool_and (poly_binary_beq hq1 (hu0.comp hp1))
      (poly_lcCompatAnc (hG0.comp hp1) (hu0.comp hp1) hq2 (hanc0.comp hp1))
  have hallow : ComputableInPolyTime
      (fun p : LCState × (List (ℕ × ℕ) × ℕ) =>
        (p.1.1.1.lists.filter fun q =>
          q.1 == p.2.2 && lcCompatAnc p.1.1.1.graph p.2.2 q.2 p.2.1).map Prod.snd)
      enc0 (encList encNat) :=
    ComputableInPolyTime.mapWithInput hallowFilt
      ((ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd enc0 (encPair encNat encNat)))
  have halEm := (ComputableInPolyTime.listIsEmpty' encNat).comp hallow
  have hbranch1 : ComputableInPolyTime
      (fun p : LCState × (List (ℕ × ℕ) × ℕ) =>
        if ((p.1.1.1.lists.filter fun q =>
            q.1 == p.2.2 && lcCompatAnc p.1.1.1.graph p.2.2 q.2 p.2.1).map Prod.snd).isEmpty
        then ([[]] : NormFormula 2) else []) enc0 (encNormFormula 2) :=
    ComputableInPolyTime.ite' halEm
      (ComputableInPolyTime.const (encOut := encNormFormula 2) ([[]] : NormFormula 2))
      (ComputableInPolyTime.const (encOut := encNormFormula 2) ([] : NormFormula 2))
  have hgIdx : ComputableInPolyTime
      (fun p : LCState × (List (ℕ × ℕ) × ℕ) =>
        p.1.2.2.1.idxOf (lcNbhdIdx p.1.1.1.graph p.1.1.2 p.2.2)) enc0 encNat :=
    poly_list_idxOf ([] : List ℕ)
      (poly_listNat_beq (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)) hgs0 hS
  have hbranch2Filt : ComputableInPolyTime
      (fun p : LCState × (List (ℕ × ℕ) × ℕ) =>
        let S := lcNbhdIdx p.1.1.1.graph p.1.1.2 p.2.2
        let g := p.1.2.2.1.idxOf S
        let allowed := (p.1.1.1.lists.filter fun q =>
          q.1 == p.2.2 && lcCompatAnc p.1.1.1.graph p.2.2 q.2 p.2.1).map Prod.snd
        (List.range p.1.2.2.2.length).filter fun m =>
          let e := p.1.2.2.2.getD m ((0, 0), (0, 0))
          (e.1.1 == 2) && (e.1.2 / p.1.1.2.length == g) &&
          allowed.any fun c =>
            if e.1.2 % p.1.1.2.length + 1 < S.length then
              decide (e.2.1 < c && c < e.2.2)
            else
              decide (c < e.2.1 || e.2.2 < c)) enc0 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrangeV ?_
    let enc1 := encPair enc0 encUnary
    have hp1 : ComputableInPolyTime (fun q : _ × ℕ => q.1) enc1 enc0 :=
      ComputableInPolyTime.fst _ _
    have hm1 : ComputableInPolyTime (fun q : _ × ℕ => q.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have he := ComputableInPolyTime.listGetDWithInput (fallback := ((0, 0), (0, 0)))
      (hV0.comp hp1) hm1
    have he11 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp he)
    have he12 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp he)
    have he21 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
    have he22 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
    have hdiv := ComputableInPolyTime.binary_div' he12 (hkb.comp hp1)
    have hmod := ComputableInPolyTime.binary_mod' he12 (hkb.comp hp1)
    have hany : ComputableInPolyTime
        (fun q : (LCState × (List (ℕ × ℕ) × ℕ)) × ℕ =>
          let p := q.1
          let S := lcNbhdIdx p.1.1.1.graph p.1.1.2 p.2.2
          let allowed := (p.1.1.1.lists.filter fun r =>
            r.1 == p.2.2 && lcCompatAnc p.1.1.1.graph p.2.2 r.2 p.2.1).map Prod.snd
          let e := p.1.2.2.2.getD q.2 ((0, 0), (0, 0))
          allowed.any fun c =>
            if e.1.2 % p.1.1.2.length + 1 < S.length then
              decide (e.2.1 < c && c < e.2.2)
            else
              decide (c < e.2.1 || e.2.2 < c)) enc1 encBool := by
      refine ComputableInPolyTime.anyWithInput (hallow.comp hp1) ?_
      let enc2 := encPair enc1 encNat
      have hq2 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have hc2 : ComputableInPolyTime (fun z : _ × ℕ => z.2) enc2 encNat :=
        ComputableInPolyTime.snd _ _
      have hcond := poly_binary_le
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' (hmod.comp hq2) (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.const 1))
        ((hSr.comp hp1).comp hq2)
      have hlt1 := poly_binary_le
        (ComputableInPolyTime.binary_add' (he21.comp hq2) (ComputableInPolyTime.const 1)) hc2
      have hlt2 := poly_binary_le
        (ComputableInPolyTime.binary_add' hc2 (ComputableInPolyTime.const 1)) (he22.comp hq2)
      have hlt3 := poly_binary_le
        (ComputableInPolyTime.binary_add' hc2 (ComputableInPolyTime.const 1)) (he21.comp hq2)
      have hlt4 := poly_binary_le
        (ComputableInPolyTime.binary_add' (he22.comp hq2) (ComputableInPolyTime.const 1)) hc2
      have hthen := poly_bool_and hlt1 hlt2
      have helse := poly_bool_not (poly_bool_and (poly_bool_not hlt3) (poly_bool_not hlt4))
      refine (ComputableInPolyTime.ite' hcond hthen helse).of_enc_eq fun z => congrArg encBool <| by
        dsimp only [Function.comp_apply]
        have hlt_eq : ∀ a b : ℕ, decide (a + 1 ≤ b) = decide (a < b) := fun a b =>
          Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; omega)
        simp only [hlt_eq]
        by_cases hc : (z.1.1.1.2.2.2.getD z.1.2 ((0, 0), (0, 0))).1.2 %
            z.1.1.1.1.2.length + 1 <
            (lcNbhdIdx z.1.1.1.1.1.graph z.1.1.1.1.2 z.1.1.2.2).length
        · simp
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply Bool.eq_iff_iff.2
          simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
            Bool.or_eq_true, decide_eq_true_eq]
          omega
    exact poly_bool_and
      (poly_bool_and (poly_binary_beq he11 (ComputableInPolyTime.const 2))
        (poly_binary_beq hdiv (hgIdx.comp hp1))) hany
  have hbranch2Map : ComputableInPolyTime
      (fun p : LCState × (List (ℕ × ℕ) × ℕ) =>
        let S := lcNbhdIdx p.1.1.1.graph p.1.1.2 p.2.2
        let g := p.1.2.2.1.idxOf S
        let allowed := (p.1.1.1.lists.filter fun q =>
          q.1 == p.2.2 && lcCompatAnc p.1.1.1.graph p.2.2 q.2 p.2.1).map Prod.snd
        ((List.range p.1.2.2.2.length).filter fun m =>
          let e := p.1.2.2.2.getD m ((0, 0), (0, 0))
          (e.1.1 == 2) && (e.1.2 / p.1.1.2.length == g) &&
          allowed.any fun c =>
            if e.1.2 % p.1.1.2.length + 1 < S.length then
              decide (e.2.1 < c && c < e.2.2)
            else
              decide (c < e.2.1 || e.2.2 < c)).map fun m => (m, true))
      enc0 (encList (encPair encNat encBool)) :=
    ComputableInPolyTime.mapWithInput hbranch2Filt
      ((hb.comp (ComputableInPolyTime.snd enc0 encUnary)).prod
        (ComputableInPolyTime.const (encOut := encBool) true))
  have hbranch2 := poly_singleton'.comp hbranch2Map
  exact (ComputableInPolyTime.ite' hSem hbranch1 hbranch2).of_enc_eq fun _ =>
    congrArg (encNormFormula 2) rfl

private theorem poly_lcF6 : ∀ r : ℕ,
    ComputableInPolyTime
      (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) =>
        lcF6 r p.1.1.1 p.1.1.2 p.1.2.2.1 p.1.2.2.2 p.1.2.1 p.2.1.1 p.2.1.2 p.2.2)
      (encPair encLCState (encPair (encPair encNat encNat) (encList (encPair encNat encNat))))
      (encNormFormula (2 * r + 2))
  | 0 => by
    let enc0 :=
      encPair encLCState (encPair (encPair encNat encNat) (encList (encPair encNat encNat)))
    have hs0 : ComputableInPolyTime (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.1)
        enc0 encLCState := ComputableInPolyTime.fst _ _
    have htbl0 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hs0)
    have h20 : ComputableInPolyTime (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.2)
        enc0 (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) :=
      ComputableInPolyTime.snd _ _
    have hvc0 := (ComputableInPolyTime.fst _ _).comp h20
    have hv0 := (ComputableInPolyTime.fst _ _).comp hvc0
    have hanc0 := (ComputableInPolyTime.snd _ _).comp h20
    have hF5 := poly_lcF5.comp (hs0.prod hvc0)
    have hchFilt : ComputableInPolyTime
        (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) =>
          p.1.2.1.filter fun q => q.2 == p.2.1.1 && q.1 != p.2.1.1)
        enc0 (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.filterWithInput htbl0 ?_
      let enc1 := encPair enc0 (encPair encNat encNat)
      have hp1 : ComputableInPolyTime (fun z : _ × (ℕ × ℕ) => z.1) enc1 enc0 :=
        ComputableInPolyTime.fst _ _
      have hq0 : ComputableInPolyTime (fun z : _ × (ℕ × ℕ) => z.2) enc1 (encPair encNat encNat) :=
        ComputableInPolyTime.snd _ _
      have hq1 := (ComputableInPolyTime.fst _ _).comp hq0
      have hq2 := (ComputableInPolyTime.snd _ _).comp hq0
      exact poly_bool_and (poly_binary_beq hq2 (hv0.comp hp1))
        (poly_bool_not (poly_binary_beq hq1 (hv0.comp hp1)))
    have hch : ComputableInPolyTime
        (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) =>
          (p.1.2.1.filter fun q => q.2 == p.2.1.1 && q.1 != p.2.1.1).map Prod.fst)
        enc0 (encList encNat) :=
      ComputableInPolyTime.mapWithInput hchFilt
        ((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd enc0 (encPair encNat encNat)))
    have hanc' := ComputableInPolyTime.cons' hvc0 hanc0
    have hflat : ComputableInPolyTime
        (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) =>
          ((p.1.2.1.filter fun q => q.2 == p.2.1.1 && q.1 != p.2.1.1).map Prod.fst).flatMap
            (lcF3Clauses p.1.1.1 p.1.1.2 p.1.2.2.1 p.1.2.2.2 (p.2.1 :: p.2.2)))
        enc0 (encNormFormula 2) := by
      refine ComputableInPolyTime.flatMapWithInput hch ?_
      let enc1 := encPair enc0 encNat
      have hp1 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc1 enc0 :=
        ComputableInPolyTime.fst _ _
      have hu1 : ComputableInPolyTime (fun z : _ × ℕ => z.2) enc1 encNat :=
        ComputableInPolyTime.snd _ _
      exact poly_lcF3Clauses.comp ((hs0.comp hp1).prod ((hanc'.comp hp1).prod hu1))
    exact (hF5.listAppend' hflat).of_enc_eq fun _ => congrArg (encNormFormula 2) rfl
  | r + 1 => by
    let enc0 :=
      encPair encLCState (encPair (encPair encNat encNat) (encList (encPair encNat encNat)))
    have hs0 : ComputableInPolyTime (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.1)
        enc0 encLCState := ComputableInPolyTime.fst _ _
    have hI0 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hs0)
    have hG0 := computableInPolyTime_listColoringGraph hI0
    have hL0 := computableInPolyTime_listColoringLists hI0
    have htbl0 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hs0)
    have h20 : ComputableInPolyTime (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.2)
        enc0 (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) :=
      ComputableInPolyTime.snd _ _
    have hvc0 := (ComputableInPolyTime.fst _ _).comp h20
    have hv0 := (ComputableInPolyTime.fst _ _).comp hvc0
    have hanc0 := (ComputableInPolyTime.snd _ _).comp h20
    have hF5 := (poly_padFrom2 (r + 1)).comp (poly_lcF5.comp (hs0.prod hvc0))
    have hchFilt : ComputableInPolyTime
        (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) =>
          p.1.2.1.filter fun q => q.2 == p.2.1.1 && q.1 != p.2.1.1)
        enc0 (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.filterWithInput htbl0 ?_
      let enc1 := encPair enc0 (encPair encNat encNat)
      have hp1 : ComputableInPolyTime (fun z : _ × (ℕ × ℕ) => z.1) enc1 enc0 :=
        ComputableInPolyTime.fst _ _
      have hq0 : ComputableInPolyTime (fun z : _ × (ℕ × ℕ) => z.2) enc1 (encPair encNat encNat) :=
        ComputableInPolyTime.snd _ _
      have hq1 := (ComputableInPolyTime.fst _ _).comp hq0
      have hq2 := (ComputableInPolyTime.snd _ _).comp hq0
      exact poly_bool_and (poly_binary_beq hq2 (hv0.comp hp1))
        (poly_bool_not (poly_binary_beq hq1 (hv0.comp hp1)))
    have hch : ComputableInPolyTime
        (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) =>
          (p.1.2.1.filter fun q => q.2 == p.2.1.1 && q.1 != p.2.1.1).map Prod.fst)
        enc0 (encList encNat) :=
      ComputableInPolyTime.mapWithInput hchFilt
        ((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd enc0 (encPair encNat encNat)))
    have hanc' := ComputableInPolyTime.cons' hvc0 hanc0
    have hrec := poly_lcF6 r
    have hmap : ComputableInPolyTime
        (fun p : LCState × ((ℕ × ℕ) × List (ℕ × ℕ)) =>
          ((p.1.2.1.filter fun q => q.2 == p.2.1.1 && q.1 != p.2.1.1).map Prod.fst).map fun u =>
            ((p.1.1.1.lists.filter fun q =>
                q.1 == u && lcCompatAnc p.1.1.1.graph u q.2 (p.2.1 :: p.2.2)).map Prod.snd).map
              fun cu => lcF6 r p.1.1.1 p.1.1.2 p.1.2.2.1 p.1.2.2.2 p.1.2.1 u cu
                (p.2.1 :: p.2.2))
        enc0 (encNormFormula (2 * (r + 1) + 2)) := by
      refine ComputableInPolyTime.mapWithInput hch ?_
      let enc1 := encPair enc0 encNat
      have hp1 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc1 enc0 :=
        ComputableInPolyTime.fst _ _
      have hu1 : ComputableInPolyTime (fun z : _ × ℕ => z.2) enc1 encNat :=
        ComputableInPolyTime.snd _ _
      have hcuFilt : ComputableInPolyTime
          (fun z : (LCState × ((ℕ × ℕ) × List (ℕ × ℕ))) × ℕ =>
            z.1.1.1.1.lists.filter fun q =>
              q.1 == z.2 && lcCompatAnc z.1.1.1.1.graph z.2 q.2 (z.1.2.1 :: z.1.2.2))
          enc1 (encList (encPair encNat encNat)) := by
        refine ComputableInPolyTime.filterWithInput (hL0.comp hp1) ?_
        let enc2 := encPair enc1 (encPair encNat encNat)
        have hz2 : ComputableInPolyTime (fun w : _ × (ℕ × ℕ) => w.1) enc2 enc1 :=
          ComputableInPolyTime.fst _ _
        have hq0 : ComputableInPolyTime (fun w : _ × (ℕ × ℕ) => w.2) enc2 (encPair encNat encNat) :=
          ComputableInPolyTime.snd _ _
        have hq1 := (ComputableInPolyTime.fst encNat encNat).comp hq0
        have hq2 := (ComputableInPolyTime.snd encNat encNat).comp hq0
        exact poly_bool_and (poly_binary_beq hq1 (hu1.comp hz2))
          (poly_lcCompatAnc ((hG0.comp hp1).comp hz2) (hu1.comp hz2) hq2
            ((hanc'.comp hp1).comp hz2))
      have hcu : ComputableInPolyTime
          (fun z : (LCState × ((ℕ × ℕ) × List (ℕ × ℕ))) × ℕ =>
            (z.1.1.1.1.lists.filter fun q =>
              q.1 == z.2 && lcCompatAnc z.1.1.1.1.graph z.2 q.2 (z.1.2.1 :: z.1.2.2)).map
              Prod.snd)
          enc1 (encList encNat) :=
        ComputableInPolyTime.mapWithInput hcuFilt
          ((ComputableInPolyTime.snd encNat encNat).comp
            (ComputableInPolyTime.snd enc1 (encPair encNat encNat)))
      refine ComputableInPolyTime.mapWithInput hcu ?_
      let enc2 := encPair enc1 encNat
      have hz2 : ComputableInPolyTime (fun w : _ × ℕ => w.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have hcu2 : ComputableInPolyTime (fun w : _ × ℕ => w.2) enc2 encNat :=
        ComputableInPolyTime.snd _ _
      exact hrec.comp (((hs0.comp hp1).comp hz2).prod
        (((hu1.comp hz2).prod hcu2).prod ((hanc'.comp hp1).comp hz2)))
    exact (hF5.listAppend' hmap).of_enc_eq fun _ =>
      congrArg (encNormFormula (2 * (r + 1) + 2)) rfl

private theorem poly_lcF1F2 :
    ComputableInPolyTime
      (fun s : LCState =>
        let slots := lcSlots s.1.2.length s.2.2.1
        lcF1 slots s.2.2.2 ++ lcF2 s.1.1.graph s.1.2 s.2.2.1 s.2.2.2)
      encLCState (encNormFormula 2) := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hI : ComputableInPolyTime (fun s : LCState => s.1.1) encLCState encListColoring :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hG := computableInPolyTime_listColoringGraph hI
  have hW : ComputableInPolyTime (fun s : LCState => s.1.2) encLCState (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hgs : ComputableInPolyTime (fun s : LCState => s.2.2.1)
      encLCState (encList (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hV : ComputableInPolyTime (fun s : LCState => s.2.2.2)
      encLCState (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hk := (ComputableInPolyTime.length_list encNat).comp hW
  have hkb := hb.comp hk
  have hgsLen := (ComputableInPolyTime.length_list (encList encNat)).comp hgs
  have hVlen := (ComputableInPolyTime.length_list
    (encPair (encPair encNat encNat) (encPair encNat encNat))).comp hV
  have hrangeK := ComputableInPolyTime.range.comp hk
  have hrangeG := ComputableInPolyTime.range.comp hgsLen
  have hrangeV := ComputableInPolyTime.range.comp hVlen
  have hblock : ∀ tag : ℕ, ComputableInPolyTime
      (fun s : LCState =>
        (List.range s.2.2.1.length).flatMap fun g =>
          (List.range (s.2.2.1.getD g []).length).map fun t => (tag, g * s.1.2.length + t))
      encLCState (encList (encPair encNat encNat)) := fun tag => by
    refine ComputableInPolyTime.flatMapWithInput hrangeG ?_
    let enc1 := encPair encLCState encUnary
    have hs1 : ComputableInPolyTime (fun p : LCState × ℕ => p.1) enc1 encLCState :=
      ComputableInPolyTime.fst _ _
    have hg1 : ComputableInPolyTime (fun p : LCState × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hSg := ComputableInPolyTime.listGetDWithInput (fallback := ([] : List ℕ))
      (hgs.comp hs1) hg1
    have hrangeT := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp hSg)
    refine ComputableInPolyTime.mapWithInput hrangeT ?_
    let enc2 := encPair enc1 encUnary
    have hp2 : ComputableInPolyTime (fun q : (LCState × ℕ) × ℕ => q.1) enc2 enc1 :=
      ComputableInPolyTime.fst _ _
    have ht2 : ComputableInPolyTime (fun q : (LCState × ℕ) × ℕ => q.2) enc2 encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.const tag).prod
      (ComputableInPolyTime.binary_add'
        (poly_binary_mul (hb.comp (hg1.comp hp2)) ((hkb.comp hs1).comp hp2)) (hb.comp ht2))
  have hslots : ComputableInPolyTime (fun s : LCState => lcSlots s.1.2.length s.2.2.1)
      encLCState (encList (encPair encNat encNat)) := by
    have hb0 : ComputableInPolyTime
        (fun s : LCState => (List.range s.1.2.length).map fun i => (0, i))
        encLCState (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.mapWithInput hrangeK
        ((ComputableInPolyTime.const 0).prod (hb.comp (ComputableInPolyTime.snd _ _)))
    exact ((hb0.listAppend' (hblock 1)).listAppend' (hblock 2)).of_enc_eq fun _ => rfl
  have hF1 : ComputableInPolyTime
      (fun s : LCState => lcF1 (lcSlots s.1.2.length s.2.2.1) s.2.2.2)
      encLCState (encNormFormula 2) := by
    simp only [lcF1_eq]
    refine ComputableInPolyTime.mapWithInput hslots ?_
    let enc1 := encPair encLCState (encPair encNat encNat)
    have hs1 : ComputableInPolyTime (fun p : LCState × (ℕ × ℕ) => p.1) enc1 encLCState :=
      ComputableInPolyTime.fst _ _
    have hsl0 : ComputableInPolyTime (fun p : LCState × (ℕ × ℕ) => p.2) enc1
        (encPair encNat encNat) := ComputableInPolyTime.snd _ _
    have hsl1 := (ComputableInPolyTime.fst encNat encNat).comp hsl0
    have hsl2 := (ComputableInPolyTime.snd encNat encNat).comp hsl0
    have hfilt : ComputableInPolyTime
        (fun p : LCState × (ℕ × ℕ) =>
          (List.range p.1.2.2.2.length).filter fun m =>
            (p.1.2.2.2.getD m ((0, 0), (0, 0))).1 == p.2) enc1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrangeV.comp hs1) ?_
      let enc2 := encPair enc1 encUnary
      have hp2 : ComputableInPolyTime (fun q : _ × ℕ => q.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have hm2 : ComputableInPolyTime (fun q : _ × ℕ => q.2) enc2 encUnary :=
        ComputableInPolyTime.snd _ _
      have he := ComputableInPolyTime.listGetDWithInput (fallback := ((0, 0), (0, 0)))
        ((hV.comp hs1).comp hp2) hm2
      have he11 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp he)
      have he12 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp he)
      exact (poly_bool_and (poly_binary_beq he11 (hsl1.comp hp2))
        (poly_binary_beq he12 (hsl2.comp hp2))).of_enc_eq fun q => congrArg encBool <| by
          dsimp only [Function.comp_apply]
          apply Bool.eq_iff_iff.2
          simp only [Bool.and_eq_true, beq_iff_eq, Prod.ext_iff]
    exact ComputableInPolyTime.mapWithInput hfilt
      ((hb.comp (ComputableInPolyTime.snd enc1 encUnary)).prod (ComputableInPolyTime.const true))
  have hF2 : ComputableInPolyTime
      (fun s : LCState => lcF2 s.1.1.graph s.1.2 s.2.2.1 s.2.2.2)
      encLCState (encNormFormula 2) := by
    simp only [lcF2_eq]
    refine ComputableInPolyTime.flatMapWithInput hrangeV ?_
    let enc1 := encPair encLCState encUnary
    have hs1 : ComputableInPolyTime (fun p : LCState × ℕ => p.1) enc1 encLCState :=
      ComputableInPolyTime.fst _ _
    have hm1 : ComputableInPolyTime (fun p : LCState × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hfilt : ComputableInPolyTime
        (fun p : LCState × ℕ =>
          (List.range p.1.2.2.2.length).filter fun m₂ =>
            lcConflictB p.1.1.1.graph p.1.1.2 p.1.2.2.1
              (p.1.2.2.2.getD p.2 ((0, 0), (0, 0)))
              (p.1.2.2.2.getD m₂ ((0, 0), (0, 0)))) enc1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrangeV.comp hs1) ?_
      let enc2 := encPair enc1 encUnary
      have hp2 : ComputableInPolyTime (fun q : (LCState × ℕ) × ℕ => q.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have hs2 := hs1.comp hp2
      have hm12 := hm1.comp hp2
      have hm22 : ComputableInPolyTime (fun q : (LCState × ℕ) × ℕ => q.2) enc2 encUnary :=
        ComputableInPolyTime.snd _ _
      have he1 := ComputableInPolyTime.listGetDWithInput (fallback := ((0, 0), (0, 0)))
        (hV.comp hs2) hm12
      have he2 := ComputableInPolyTime.listGetDWithInput (fallback := ((0, 0), (0, 0)))
        (hV.comp hs2) hm22
      have h111 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp he1)
      have h112 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp he1)
      have h121 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp he1)
      have h122 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp he1)
      have h211 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp he2)
      have h212 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp he2)
      have h221 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp he2)
      have h222 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp he2)
      have hgetW : ∀ {fi : ((LCState × ℕ) × ℕ) → ℕ},
          ComputableInPolyTime fi enc2 encNat →
          ComputableInPolyTime (fun q => q.1.1.1.2.getD (fi q) 0) enc2 encNat :=
        fun {fi} hfi => by
          have hidxU := ComputableInPolyTime.binary_min_unary' (hk.comp hs2) hfi
          exact (ComputableInPolyTime.listGetDWithInput (fallback := 0)
            (hW.comp hs2) hidxU).of_enc_eq
            fun q => congrArg encNat <| by
              dsimp only [Function.comp_apply]
              by_cases hlt : fi q < q.1.1.1.2.length
              · rw [Nat.min_eq_right hlt.le]
              · have hge := Nat.le_of_not_lt hlt
                rw [Nat.min_eq_left hge, List.getD_eq_default _ _ le_rfl,
                  List.getD_eq_default _ _ hge]
      have hgetS : ∀ {fg : ((LCState × ℕ) × ℕ) → ℕ},
          ComputableInPolyTime fg enc2 encNat →
          ComputableInPolyTime (fun q => q.1.1.2.2.1.getD (fg q) []) enc2 (encList encNat) :=
        fun {fg} hfg => by
          have hidxU := ComputableInPolyTime.binary_min_unary' (hgsLen.comp hs2) hfg
          exact (ComputableInPolyTime.listGetDWithInput (fallback := ([] : List ℕ))
            (hgs.comp hs2) hidxU).of_enc_eq fun q => congrArg (encList encNat) <| by
              dsimp only [Function.comp_apply]
              by_cases hlt : fg q < q.1.1.2.2.1.length
              · rw [Nat.min_eq_right hlt.le]
              · have hge := Nat.le_of_not_lt hlt
                rw [Nat.min_eq_left hge, List.getD_eq_default _ _ le_rfl,
                  List.getD_eq_default _ _ hge]
      have hg1 := ComputableInPolyTime.binary_div' h112 (hkb.comp hs2)
      have ht1 := ComputableInPolyTime.binary_mod' h112 (hkb.comp hs2)
      have hg2 := ComputableInPolyTime.binary_div' h212 (hkb.comp hs2)
      have ht2 := ComputableInPolyTime.binary_mod' h212 (hkb.comp hs2)
      have hS1 := hgetS hg1
      have hS2 := hgetS hg2
      have hS2get : ComputableInPolyTime
          (fun q : (LCState × ℕ) × ℕ =>
            let e₂ := q.1.1.2.2.2.getD q.2 ((0, 0), (0, 0))
            (q.1.1.2.2.1.getD (e₂.1.2 / q.1.1.1.2.length) []).getD e₂.2.1 0) enc2 encNat := by
        have hlenS2 := (ComputableInPolyTime.length_list encNat).comp hS2
        have hidxU := ComputableInPolyTime.binary_min_unary' hlenS2 h221
        exact (ComputableInPolyTime.listGetDWithInput (fallback := 0) hS2 hidxU).of_enc_eq
          fun q => congrArg encNat <| by
            dsimp only [Function.comp_apply]
            set S2 := q.1.1.2.2.1.getD
              ((q.1.1.2.2.2.getD q.2 ((0, 0), (0, 0))).1.2 / q.1.1.1.2.length) []
            by_cases hlt : (q.1.1.2.2.2.getD q.2 ((0, 0), (0, 0))).2.1 < S2.length
            · rw [Nat.min_eq_right hlt.le]
            · have hge := Nat.le_of_not_lt hlt
              rw [Nat.min_eq_left hge, List.getD_eq_default _ _ le_rfl,
                List.getD_eq_default _ _ hge]
      have hr1 := hb.comp ((ComputableInPolyTime.length_list encNat).comp hS1)
      have hpoly_or : ∀ {a b : ((LCState × ℕ) × ℕ) → Bool},
          ComputableInPolyTime a enc2 encBool → ComputableInPolyTime b enc2 encBool →
          ComputableInPolyTime (fun q => a q || b q) enc2 encBool := fun {a b} ha hb' =>
        (poly_bool_not (poly_bool_and (poly_bool_not ha) (poly_bool_not hb'))).of_enc_eq
          fun q => congrArg encBool (by cases a q <;> cases b q <;> rfl)
      have hpoly_lt : ∀ {a b : ((LCState × ℕ) × ℕ) → ℕ},
          ComputableInPolyTime a enc2 encNat → ComputableInPolyTime b enc2 encNat →
          ComputableInPolyTime (fun q => decide (a q < b q)) enc2 encBool := fun {a b} ha hb' =>
        (poly_binary_le (ComputableInPolyTime.binary_add' ha (ComputableInPolyTime.const 1))
          hb').of_enc_eq fun q => congrArg encBool <|
            Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; omega)
      -- Branch 0,0
      have hc00 := poly_bool_and
        (poly_binary_beq h111 (ComputableInPolyTime.const 0))
        (poly_binary_beq h211 (ComputableInPolyTime.const 0))
      have hb00 := poly_bool_and
        (computableInPolyTime_isAdjB.comp (((hG.comp hs2).prod (hgetW h112)).prod (hgetW h212)))
        (poly_binary_beq h122 h222)
      -- Branch 0,1
      have hc01 := poly_bool_and
        (poly_binary_beq h111 (ComputableInPolyTime.const 0))
        (poly_binary_beq h211 (ComputableInPolyTime.const 1))
      have hb01 := poly_bool_and (poly_binary_beq hS2get h112)
        (poly_bool_not (poly_binary_beq h122 h222))
      -- Branch 1,1
      have hc11 := poly_bool_and
        (poly_binary_beq h111 (ComputableInPolyTime.const 1))
        (poly_binary_beq h211 (ComputableInPolyTime.const 1))
      have hb11 := poly_bool_and
        (poly_bool_and (poly_binary_beq hg1 hg2) (hpoly_lt ht1 ht2))
        (hpoly_or (poly_binary_beq h121 h221) (hpoly_lt h222 h122))
      -- Branch 1,2
      have hc12 := poly_bool_and
        (poly_binary_beq h111 (ComputableInPolyTime.const 1))
        (poly_binary_beq h211 (ComputableInPolyTime.const 2))
      have h12_then := hpoly_or
        (poly_bool_and (poly_binary_beq ht1 ht2) (poly_bool_not (poly_binary_beq h122 h221)))
        (poly_bool_and
          (poly_binary_beq ht1
            (ComputableInPolyTime.binary_add' ht2 (ComputableInPolyTime.const 1)))
          (poly_bool_not (poly_binary_beq h122 h222)))
      have h12_else := hpoly_or
        (poly_bool_and (poly_binary_beq ht1 (ComputableInPolyTime.const 0))
          (poly_bool_not (poly_binary_beq h122 h221)))
        (poly_bool_and
          (poly_binary_beq
            (ComputableInPolyTime.binary_add' ht1 (ComputableInPolyTime.const 1)) hr1)
          (poly_bool_not (poly_binary_beq h122 h222)))
      have h12_cond := hpoly_lt
        (ComputableInPolyTime.binary_add' ht2 (ComputableInPolyTime.const 1)) hr1
      have hb12 := poly_bool_and (poly_binary_beq hg1 hg2)
        (ComputableInPolyTime.ite' h12_cond h12_then h12_else)
      have hall := ComputableInPolyTime.ite' hc00 hb00
        (ComputableInPolyTime.ite' hc01 hb01
          (ComputableInPolyTime.ite' hc11 hb11
            (ComputableInPolyTime.ite' hc12 hb12 (ComputableInPolyTime.const false))))
      exact hall.of_enc_eq fun q => congrArg encBool <| by
        dsimp only [lcConflictB_eq, Function.comp_apply, bne]
        by_cases h1 : (q.1.1.2.2.2.getD q.1.2 ((0, 0), (0, 0))).1.1 == 0 &&
            (q.1.1.2.2.2.getD q.2 ((0, 0), (0, 0))).1.1 == 0
        · simp
        · by_cases h2 : (q.1.1.2.2.2.getD q.1.2 ((0, 0), (0, 0))).1.1 == 0 &&
              (q.1.1.2.2.2.getD q.2 ((0, 0), (0, 0))).1.1 == 1
          · simp
          · by_cases h3 : (q.1.1.2.2.2.getD q.1.2 ((0, 0), (0, 0))).1.1 == 1 &&
                (q.1.1.2.2.2.getD q.2 ((0, 0), (0, 0))).1.1 == 1
            · simp
            · by_cases h4 : (q.1.1.2.2.2.getD q.1.2 ((0, 0), (0, 0))).1.1 == 1 &&
                  (q.1.1.2.2.2.getD q.2 ((0, 0), (0, 0))).1.1 == 2
              · simp only [h1, h2, h3, h4, ↓reduceIte]
                congr 1
                by_cases h5 : (q.1.1.2.2.2.getD q.2 ((0, 0), (0, 0))).1.2 %
                    q.1.1.1.2.length + 1 <
                    (q.1.1.2.2.1.getD ((q.1.1.2.2.2.getD q.1.2 ((0, 0), (0, 0))).1.2 /
                      q.1.1.1.2.length) []).length
                · simp
                · simp
              · simp
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hl1 := (hb.comp (hm1.comp (ComputableInPolyTime.fst enc1 encUnary))).prod
      (ComputableInPolyTime.const (encOut := encBool) false)
    have hl2 := (hb.comp (ComputableInPolyTime.snd enc1 encUnary)).prod
      (ComputableInPolyTime.const (encOut := encBool) false)
    exact ComputableInPolyTime.cons' hl1 (poly_singleton'.comp hl2)
  exact hF1.listAppend' hF2

private theorem poly_lcState (m : ℕ) :
    ComputableInPolyTime
      (fun I : ListColoringInstance =>
        let res := approxModTreedepth (m + 1) I.graph
        let gs := lcGroups I.graph res.1 res.2
        ((I, res.1), (res.2, (gs, lcVars I res.1 gs))))
      encListColoring encLCState := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hI : ComputableInPolyTime (fun I : ListColoringInstance => I)
      encListColoring encListColoring := ComputableInPolyTime.id'
  have hG := computableInPolyTime_listColoringGraph hI
  have hL := computableInPolyTime_listColoringLists hI
  have hres := (computableInPolyTime_approxModTreedepth (m + 1)).comp hG
  have hW := (ComputableInPolyTime.fst _ _).comp hres
  have htbl := (ComputableInPolyTime.snd _ _).comp hres
  have hk := (ComputableInPolyTime.length_list encNat).comp hW
  have hkb := hb.comp hk
  have hrangeK := ComputableInPolyTime.range.comp hk
  have hgs : ComputableInPolyTime
      (fun I : ListColoringInstance =>
        let res := approxModTreedepth (m + 1) I.graph
        lcGroups I.graph res.1 res.2) encListColoring (encList (encList encNat)) := by
    simp only [lcGroups_eq]
    have hvs : ComputableInPolyTime
        (fun I : ListColoringInstance => (approxModTreedepth (m + 1) I.graph).2.map Prod.fst)
        encListColoring (encList encNat) :=
      ComputableInPolyTime.mapWithInput htbl
        ((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd encListColoring (encPair encNat encNat)))
    have hnbhds : ComputableInPolyTime
        (fun I : ListColoringInstance =>
          let res := approxModTreedepth (m + 1) I.graph
          (res.2.map Prod.fst).map fun v => lcNbhdIdx I.graph res.1 v)
        encListColoring (encList (encList encNat)) :=
      ComputableInPolyTime.mapWithInput hvs
        (poly_lcNbhdIdx (hG.comp (ComputableInPolyTime.fst encListColoring encNat))
          (hW.comp (ComputableInPolyTime.fst encListColoring encNat))
          (ComputableInPolyTime.snd encListColoring encNat))
    have hfilt : ComputableInPolyTime
        (fun I : ListColoringInstance =>
          let res := approxModTreedepth (m + 1) I.graph
          ((res.2.map Prod.fst).map fun v => lcNbhdIdx I.graph res.1 v).filter fun S => !S.isEmpty)
        encListColoring (encList (encList encNat)) :=
      ComputableInPolyTime.filterWithInput hnbhds
        (poly_bool_not ((ComputableInPolyTime.listIsEmpty' encNat).comp
          (ComputableInPolyTime.snd encListColoring (encList encNat))))
    exact poly_list_dedup ([] : List ℕ)
      ((poly_listNat_beq (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)).of_enc_eq
        fun p => congrArg encBool (Bool.eq_iff_iff.2 (by simp))) hfilt
  have hcols : ComputableInPolyTime lcColors encListColoring (encList encNat) := by
    rw [show lcColors = fun I : ListColoringInstance => (I.lists.map Prod.snd).dedup from
      funext lcColors_eq]
    have hmap : ComputableInPolyTime (fun I : ListColoringInstance => I.lists.map Prod.snd)
        encListColoring (encList encNat) :=
      ComputableInPolyTime.mapWithInput hL
        ((ComputableInPolyTime.snd encNat encNat).comp
          (ComputableInPolyTime.snd encListColoring (encPair encNat encNat)))
    exact poly_list_dedup 0
      (poly_binary_beq (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)) hmap
  have hvars : ComputableInPolyTime
      (fun I : ListColoringInstance =>
        let res := approxModTreedepth (m + 1) I.graph
        lcVars I res.1 (lcGroups I.graph res.1 res.2))
      encListColoring (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    -- Compute `lcVars` from `((I, W), (gs, cols))` to keep expressions compact
    let encS := encPair (encPair encListColoring (encList encNat))
      (encPair (encList (encList encNat)) (encList encNat))
    have haux : ComputableInPolyTime
        (fun s : (ListColoringInstance × List ℕ) × (List (List ℕ) × List ℕ) =>
          let I := s.1.1; let W := s.1.2; let gs := s.2.1; let cols := s.2.2; let k := W.length
          let vars0 := (List.range k).flatMap fun i =>
            let w := W.getD i 0
            ((I.lists.filter fun p => p.1 == w).map Prod.snd).map fun c => ((0, i), (0, c))
          let vars1 := (List.range gs.length).flatMap fun g =>
            let r := (gs.getD g []).length
            (List.range r).flatMap fun t =>
              (List.range r).flatMap fun q =>
                cols.map fun c => ((1, g * k + t), (q, c))
          let vars2 := (List.range gs.length).flatMap fun g =>
            let r := (gs.getD g []).length
            (List.range r).flatMap fun t =>
              cols.flatMap fun a =>
                (cols.filter fun b => decide (a ≤ b)).map fun b => ((2, g * k + t), (a, b))
          vars0 ++ vars1 ++ vars2)
        encS (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
      have hIs : ComputableInPolyTime (fun s : _ => s.1.1) encS encListColoring :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hLs := computableInPolyTime_listColoringLists hIs
      have hWs : ComputableInPolyTime (fun s : _ => s.1.2) encS (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hgss : ComputableInPolyTime (fun s : _ => s.2.1) encS (encList (encList encNat)) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hcs : ComputableInPolyTime (fun s : _ => s.2.2) encS (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hks := (ComputableInPolyTime.length_list encNat).comp hWs
      have hkbs := hb.comp hks
      have hrKs := ComputableInPolyTime.range.comp hks
      have hrGs := ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list (encList encNat)).comp hgss)
      have hv0 : ComputableInPolyTime
          (fun s : (ListColoringInstance × List ℕ) × (List (List ℕ) × List ℕ) =>
            (List.range s.1.2.length).flatMap fun i =>
              let w := s.1.2.getD i 0
              ((s.1.1.lists.filter fun p => p.1 == w).map Prod.snd).map fun c => ((0, i), (0, c)))
          encS (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
        refine ComputableInPolyTime.flatMapWithInput hrKs ?_
        let enc1 := encPair encS encUnary
        have hs1 : ComputableInPolyTime (fun p : _ × ℕ => p.1) enc1 encS :=
          ComputableInPolyTime.fst _ _
        have hi1 : ComputableInPolyTime (fun p : _ × ℕ => p.2) enc1 encUnary :=
          ComputableInPolyTime.snd _ _
        have hw1 := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hWs.comp hs1) hi1
        have hfl : ComputableInPolyTime
            (fun p : ((ListColoringInstance × List ℕ) × (List (List ℕ) × List ℕ)) × ℕ =>
              p.1.1.1.lists.filter fun q => q.1 == p.1.1.2.getD p.2 0)
            enc1 (encList (encPair encNat encNat)) :=
          ComputableInPolyTime.filterWithInput (hLs.comp hs1)
            (poly_binary_beq ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
              (hw1.comp (ComputableInPolyTime.fst _ _)))
        have hcl : ComputableInPolyTime
            (fun p : ((ListColoringInstance × List ℕ) × (List (List ℕ) × List ℕ)) × ℕ =>
              (p.1.1.1.lists.filter fun q => q.1 == p.1.1.2.getD p.2 0).map Prod.snd)
            enc1 (encList encNat) :=
          ComputableInPolyTime.mapWithInput hfl
            ((ComputableInPolyTime.snd encNat encNat).comp
              (ComputableInPolyTime.snd enc1 (encPair encNat encNat)))
        exact ComputableInPolyTime.mapWithInput hcl
          (((ComputableInPolyTime.const 0).prod
              (hb.comp (hi1.comp (ComputableInPolyTime.fst enc1 encNat)))).prod
            ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.snd enc1 encNat)))
      have hv1 : ComputableInPolyTime
          (fun s : (ListColoringInstance × List ℕ) × (List (List ℕ) × List ℕ) =>
            (List.range s.2.1.length).flatMap fun g =>
              let r := (s.2.1.getD g []).length
              (List.range r).flatMap fun t =>
                (List.range r).flatMap fun q =>
                  s.2.2.map fun c => ((1, g * s.1.2.length + t), (q, c)))
          encS (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
        refine ComputableInPolyTime.flatMapWithInput hrGs ?_
        let enc1 := encPair encS encUnary
        have hs1 : ComputableInPolyTime (fun p : _ × ℕ => p.1) enc1 encS :=
          ComputableInPolyTime.fst _ _
        have hg1 : ComputableInPolyTime (fun p : _ × ℕ => p.2) enc1 encUnary :=
          ComputableInPolyTime.snd _ _
        have hrR := ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length_list encNat).comp
            (ComputableInPolyTime.listGetDWithInput (fallback := ([] : List ℕ))
              (hgss.comp hs1) hg1))
        refine ComputableInPolyTime.flatMapWithInput hrR ?_
        let enc2 := encPair enc1 encUnary
        have hp2 : ComputableInPolyTime (fun q : _ × ℕ => q.1) enc2 enc1 :=
          ComputableInPolyTime.fst _ _
        have ht2 : ComputableInPolyTime (fun q : _ × ℕ => q.2) enc2 encUnary :=
          ComputableInPolyTime.snd _ _
        refine ComputableInPolyTime.flatMapWithInput (hrR.comp hp2) ?_
        let enc3 := encPair enc2 encUnary
        have hq3 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc3 enc2 :=
          ComputableInPolyTime.fst _ _
        have hidx3 : ComputableInPolyTime (fun z : _ × ℕ => z.2) enc3 encUnary :=
          ComputableInPolyTime.snd _ _
        refine ComputableInPolyTime.mapWithInput (((hcs.comp hs1).comp hp2).comp hq3) ?_
        let enc4 := encPair enc3 encNat
        have hz4 : ComputableInPolyTime (fun w : _ × ℕ => w.1) enc4 enc3 :=
          ComputableInPolyTime.fst _ _
        have hc4 : ComputableInPolyTime (fun w : _ × ℕ => w.2) enc4 encNat :=
          ComputableInPolyTime.snd _ _
        have hslot := ComputableInPolyTime.binary_add'
          (poly_binary_mul (hb.comp (((hg1.comp hp2).comp hq3).comp hz4))
            ((((hkbs.comp hs1).comp hp2).comp hq3).comp hz4))
          (hb.comp ((ht2.comp hq3).comp hz4))
        exact ((ComputableInPolyTime.const 1).prod hslot).prod
          ((hb.comp (hidx3.comp hz4)).prod hc4)
      have hv2 : ComputableInPolyTime
          (fun s : (ListColoringInstance × List ℕ) × (List (List ℕ) × List ℕ) =>
            (List.range s.2.1.length).flatMap fun g =>
              let r := (s.2.1.getD g []).length
              (List.range r).flatMap fun t =>
                s.2.2.flatMap fun a =>
                  (s.2.2.filter fun b => decide (a ≤ b)).map fun b =>
                    ((2, g * s.1.2.length + t), (a, b)))
          encS (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
        refine ComputableInPolyTime.flatMapWithInput hrGs ?_
        let enc1 := encPair encS encUnary
        have hs1 : ComputableInPolyTime (fun p : _ × ℕ => p.1) enc1 encS :=
          ComputableInPolyTime.fst _ _
        have hg1 : ComputableInPolyTime (fun p : _ × ℕ => p.2) enc1 encUnary :=
          ComputableInPolyTime.snd _ _
        have hrR := ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length_list encNat).comp
            (ComputableInPolyTime.listGetDWithInput (fallback := ([] : List ℕ))
              (hgss.comp hs1) hg1))
        refine ComputableInPolyTime.flatMapWithInput hrR ?_
        let enc2 := encPair enc1 encUnary
        have hp2 : ComputableInPolyTime (fun q : _ × ℕ => q.1) enc2 enc1 :=
          ComputableInPolyTime.fst _ _
        have ht2 : ComputableInPolyTime (fun q : _ × ℕ => q.2) enc2 encUnary :=
          ComputableInPolyTime.snd _ _
        refine ComputableInPolyTime.flatMapWithInput ((hcs.comp hs1).comp hp2) ?_
        let enc3 := encPair enc2 encNat
        have hq3 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc3 enc2 :=
          ComputableInPolyTime.fst _ _
        have ha3 : ComputableInPolyTime (fun z : _ × ℕ => z.2) enc3 encNat :=
          ComputableInPolyTime.snd _ _
        have hbFilt : ComputableInPolyTime
            (fun z => z.1.1.1.2.2.filter fun b => decide (z.2 ≤ b)) enc3 (encList encNat) :=
          ComputableInPolyTime.filterWithInput (((hcs.comp hs1).comp hp2).comp hq3)
            ((poly_binary_le (ha3.comp (ComputableInPolyTime.fst enc3 encNat))
              (ComputableInPolyTime.snd enc3 encNat)).of_enc_eq fun _ => rfl)
        refine ComputableInPolyTime.mapWithInput hbFilt ?_
        let enc4 := encPair enc3 encNat
        have hz4 : ComputableInPolyTime (fun w : _ × ℕ => w.1) enc4 enc3 :=
          ComputableInPolyTime.fst _ _
        have hb4 : ComputableInPolyTime (fun w : _ × ℕ => w.2) enc4 encNat :=
          ComputableInPolyTime.snd _ _
        have hslot := ComputableInPolyTime.binary_add'
          (poly_binary_mul (hb.comp (((hg1.comp hp2).comp hq3).comp hz4))
            ((((hkbs.comp hs1).comp hp2).comp hq3).comp hz4))
          (hb.comp ((ht2.comp hq3).comp hz4))
        exact ((ComputableInPolyTime.const 2).prod hslot).prod ((ha3.comp hz4).prod hb4)
      exact (hv0.listAppend' hv1).listAppend' hv2
    exact (haux.comp ((hI.prod hW).prod (hgs.prod hcols))).of_enc_eq fun _ => rfl
  exact ((hI.prod hW).prod (htbl.prod (hgs.prod hvars))).of_enc_eq fun _ => rfl


private theorem poly_lcSlots_len :
    ComputableInPolyTime (fun s : LCState => (lcSlots s.1.2.length s.2.2.1).length)
      encLCState encNat := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hW : ComputableInPolyTime (fun s : LCState => s.1.2) encLCState (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hgs : ComputableInPolyTime (fun s : LCState => s.2.2.1)
      encLCState (encList (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hk := (ComputableInPolyTime.length_list encNat).comp hW
  have hkb := hb.comp hk
  have hrangeK := ComputableInPolyTime.range.comp hk
  have hrangeG := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list (encList encNat)).comp hgs)
  have hblock : ∀ tag : ℕ, ComputableInPolyTime
      (fun s : LCState =>
        (List.range s.2.2.1.length).flatMap fun g =>
          (List.range (s.2.2.1.getD g []).length).map fun t => (tag, g * s.1.2.length + t))
      encLCState (encList (encPair encNat encNat)) := fun tag => by
    refine ComputableInPolyTime.flatMapWithInput hrangeG ?_
    let enc1 := encPair encLCState encUnary
    have hs1 : ComputableInPolyTime (fun p : LCState × ℕ => p.1) enc1 encLCState :=
      ComputableInPolyTime.fst _ _
    have hg1 : ComputableInPolyTime (fun p : LCState × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hSg := ComputableInPolyTime.listGetDWithInput (fallback := ([] : List ℕ))
      (hgs.comp hs1) hg1
    have hrangeT := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp hSg)
    refine ComputableInPolyTime.mapWithInput hrangeT ?_
    let enc2 := encPair enc1 encUnary
    have hp2 : ComputableInPolyTime (fun q : (LCState × ℕ) × ℕ => q.1) enc2 enc1 :=
      ComputableInPolyTime.fst _ _
    have ht2 : ComputableInPolyTime (fun q : (LCState × ℕ) × ℕ => q.2) enc2 encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.const tag).prod
      (ComputableInPolyTime.binary_add'
        (poly_binary_mul (hb.comp (hg1.comp hp2)) ((hkb.comp hs1).comp hp2)) (hb.comp ht2))
  have hb0 : ComputableInPolyTime
      (fun s : LCState => (List.range s.1.2.length).map fun i => (0, i))
      encLCState (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWithInput hrangeK
      ((ComputableInPolyTime.const 0).prod (hb.comp (ComputableInPolyTime.snd encLCState encUnary)))
  have hslots := (hb0.listAppend' (hblock 1)).listAppend' (hblock 2)
  exact hb.comp ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp hslots)

private theorem poly_listColToNormEvenFromState (m : ℕ) :
    ComputableInPolyTime
      (fun s : LCState =>
        let slots := lcSlots s.1.2.length s.2.2.1
        match m with
        | 0 =>
            let body : NormFormula 2 :=
              lcF1 slots s.2.2.2 ++ lcF2 s.1.1.graph s.1.2 s.2.2.1 s.2.2.2 ++
                (s.2.1.map Prod.fst).flatMap (lcF3Clauses s.1.1 s.1.2 s.2.2.1 s.2.2.2 [])
            (⟨s.2.2.2.length, body, slots.length⟩ : NormSATInstance (2 * (0 + 1)))
        | m + 1 =>
            let roots := (s.2.1.filter fun p => p.2 == p.1).map Prod.fst
            let base2 : NormFormula 2 :=
              lcF1 slots s.2.2.2 ++ lcF2 s.1.1.graph s.1.2 s.2.2.1 s.2.2.2
            let body : NormFormula (2 * (m + 1) + 2) :=
              padFrom2 (m + 1) base2 ++
                roots.map fun root =>
                  ((s.1.1.lists.filter fun p => p.1 == root).map Prod.snd).map fun c =>
                    lcF6 m s.1.1 s.1.2 s.2.2.1 s.2.2.2 s.2.1 root c []
            (⟨s.2.2.2.length, body, slots.length⟩ : NormSATInstance (2 * (m + 1 + 1))))
      encLCState (encNormSAT (2 * (m + 1))) := by
  have hI : ComputableInPolyTime (fun s : LCState => s.1.1) encLCState encListColoring :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hL := computableInPolyTime_listColoringLists hI
  have htbl : ComputableInPolyTime (fun s : LCState => s.2.1)
      encLCState (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hV : ComputableInPolyTime (fun s : LCState => s.2.2.2)
      encLCState (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hM := (ComputableInPolyTime.length_list
    (encPair (encPair encNat encNat) (encPair encNat encNat))).comp hV
  have hWlen := poly_lcSlots_len
  cases m with
  | zero =>
    have hvs : ComputableInPolyTime (fun s : LCState => s.2.1.map Prod.fst)
        encLCState (encList encNat) :=
      ComputableInPolyTime.mapWithInput htbl
        ((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd encLCState (encPair encNat encNat)))
    have hF3 : ComputableInPolyTime
        (fun s : LCState =>
          (s.2.1.map Prod.fst).flatMap (lcF3Clauses s.1.1 s.1.2 s.2.2.1 s.2.2.2 []))
        encLCState (encNormFormula 2) := by
      refine ComputableInPolyTime.flatMapWithInput hvs ?_
      exact poly_lcF3Clauses.comp
        ((ComputableInPolyTime.fst encLCState encNat).prod
          ((ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) []).prod
            (ComputableInPolyTime.snd encLCState encNat)))
    have hbody := poly_lcF1F2.listAppend' hF3
    exact (hM.prod (hbody.prod hWlen)).of_enc_eq fun _ => rfl
  | succ m =>
    have hbase := (poly_padFrom2 (m + 1)).comp poly_lcF1F2
    have hrootsFilt : ComputableInPolyTime
        (fun s : LCState => s.2.1.filter fun p => p.2 == p.1)
        encLCState (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.filterWithInput htbl
        (poly_binary_beq
          ((ComputableInPolyTime.snd encNat encNat).comp
            (ComputableInPolyTime.snd encLCState (encPair encNat encNat)))
          ((ComputableInPolyTime.fst encNat encNat).comp
            (ComputableInPolyTime.snd encLCState (encPair encNat encNat))))
    have hroots : ComputableInPolyTime
        (fun s : LCState => (s.2.1.filter fun p => p.2 == p.1).map Prod.fst)
        encLCState (encList encNat) :=
      ComputableInPolyTime.mapWithInput hrootsFilt
        ((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd encLCState (encPair encNat encNat)))
    have htree : ComputableInPolyTime
        (fun s : LCState =>
          ((s.2.1.filter fun p => p.2 == p.1).map Prod.fst).map fun root =>
            ((s.1.1.lists.filter fun p => p.1 == root).map Prod.snd).map fun c =>
              lcF6 m s.1.1 s.1.2 s.2.2.1 s.2.2.2 s.2.1 root c [])
        encLCState (encNormFormula (2 * (m + 1) + 2)) := by
      refine ComputableInPolyTime.mapWithInput hroots ?_
      let enc1 := encPair encLCState encNat
      have hs1 : ComputableInPolyTime (fun p : LCState × ℕ => p.1) enc1 encLCState :=
        ComputableInPolyTime.fst _ _
      have hr1 : ComputableInPolyTime (fun p : LCState × ℕ => p.2) enc1 encNat :=
        ComputableInPolyTime.snd _ _
      have hcFilt : ComputableInPolyTime
          (fun p : LCState × ℕ => p.1.1.1.lists.filter fun q => q.1 == p.2)
          enc1 (encList (encPair encNat encNat)) :=
        ComputableInPolyTime.filterWithInput (hL.comp hs1)
          (poly_binary_beq
            ((ComputableInPolyTime.fst encNat encNat).comp
              (ComputableInPolyTime.snd enc1 (encPair encNat encNat)))
            (hr1.comp (ComputableInPolyTime.fst enc1 (encPair encNat encNat))))
      have hcs : ComputableInPolyTime
          (fun p : LCState × ℕ => (p.1.1.1.lists.filter fun q => q.1 == p.2).map Prod.snd)
          enc1 (encList encNat) :=
        ComputableInPolyTime.mapWithInput hcFilt
          ((ComputableInPolyTime.snd encNat encNat).comp
            (ComputableInPolyTime.snd enc1 (encPair encNat encNat)))
      refine ComputableInPolyTime.mapWithInput hcs ?_
      let enc2 := encPair enc1 encNat
      have hp2 : ComputableInPolyTime (fun q : (LCState × ℕ) × ℕ => q.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have hc2 : ComputableInPolyTime (fun q : (LCState × ℕ) × ℕ => q.2) enc2 encNat :=
        ComputableInPolyTime.snd _ _
      exact (poly_lcF6 m).comp
        ((hs1.comp hp2).prod
          (((hr1.comp hp2).prod hc2).prod
            (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) [])))
    have hbody := hbase.listAppend' htree
    exact (hM.prod (hbody.prod hWlen)).of_enc_eq fun _ => rfl

public theorem computableInPolyTime_listColToNormEven (m : ℕ) :
    ComputableInPolyTime (listColToNormEven m) encListColoring (encNormSAT (2 * (m + 1))) := by
  refine ((poly_listColToNormEvenFromState m).comp (poly_lcState m)).of_enc_eq fun I => ?_
  cases m <;> rfl

end PolyListColMem

/-! ### Appendix B Theorems (`lem:listcol_vc_membership`, `cor:listcol_even_membership`,
`thm:listcol_even`) -/

public section

/-- **Lemma `lem:listcol_vc_membership`** (`arXiv:2208.12543` Appendix B):
`ListColoring` parameterized by vertex cover number belongs to `W[2]`. -/
theorem lem_listcol_vc_membership :
    ListColoring ∈ W 2 encListColoring (fun I => I.graph.vertexCoverNum) := by
  obtain ⟨t, ht⟩ := WeightedNormSAT_mem_W 2
  refine ⟨t, (FPTReducible.of_computableInPolyTime (computableInPolyTime_listColToNormEven 0)
    (h := fun k => let B := tdObstructionBound 1 * k; B + 2 * B * 2 ^ B)
    (fun I => by
      have hle := listColToNormEven_weight_le 0 I
      rwa [graphModToTreedepth_one_eq_vertexCoverNum] at hle)
    (fun I => (listColToNormEven_mem_iff 0 I).symm)).trans ht⟩

/-- **Corollary `cor:listcol_even_membership` (treedepth modulator)** (`arXiv:2208.12543`
Appendix B): for every `d ≥ 1`, `ListColoring` parameterized by modulator size to treedepth `d`
belongs to `W[2d]`. -/
theorem cor_listcol_even_membership_treedepth (d : ℕ) (hd : 1 ≤ d) :
    ListColoring ∈ W (2 * d) encListColoring (fun I => graphModToTreedepth d I.graph) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨t, ht⟩ := WeightedNormSAT_mem_W (2 * (m + 1))
  exact ⟨t, (FPTReducible.of_computableInPolyTime (computableInPolyTime_listColToNormEven m)
    (h := fun k => let B := tdObstructionBound (m + 1) * k; B + 2 * B * 2 ^ B)
    (listColToNormEven_weight_le m)
    (fun I => (listColToNormEven_mem_iff m I).symm)).trans ht⟩

/-- **Corollary `cor:listcol_even_membership` (depth-`d` forest modulator)** (`arXiv:2208.12543`
Appendix B): for every `d ≥ 1`, `ListColoring` parameterized by modulator size to a depth-`d`
forest belongs to `W[2d]`. -/
theorem cor_listcol_even_membership_depthForest (d : ℕ) (hd : 1 ≤ d) :
    ListColoring ∈ W (2 * d) encListColoring (fun I => graphModToDepthForest d I.graph) := by
  obtain ⟨t, ht⟩ := cor_listcol_even_membership_treedepth d hd
  exact ⟨t, (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id' (h := id)
    (fun I : ListColoringInstance => modToTreedepthNum_le_modToDepthForestNum d I.graph.induced)
    (fun _ => Iff.rfl)).trans ht⟩

/-- **Theorem `thm:listcol_even`** (`arXiv:2208.12543` Appendix B / Theorem 4):
for every `d ≥ 1`, `ListColoring` belongs to `W[2d]` when parameterized by modulator size to
treedepth `d` or to a forest of depth `d` (and at `d = 1`, vertex cover number). -/
theorem thm_listcol_even (d : ℕ) (hd : 1 ≤ d) :
    ListColoring ∈ W (2 * d) encListColoring (fun I => graphModToTreedepth d I.graph) ∧
    ListColoring ∈ W (2 * d) encListColoring (fun I => graphModToDepthForest d I.graph) :=
  ⟨cor_listcol_even_membership_treedepth d hd, cor_listcol_even_membership_depthForest d hd⟩

end

end Papers.arxiv_2208_12543
