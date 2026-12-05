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


public import Papers.arxiv_2203_09361.HornSROIQUpperNFA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith


/-!
# Poly-Time Role-NFA Table Construction and Horn-SROIQ Unfolding

Poly-time computability of `buildRoleNFATableP` and `unfoldSROIQFromTable`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Poly-Time Proof for `buildRoleNFATableP` and `unfoldSROIQFromTable` -/

/-- Encoding-length invariant for capped `RoleNFA`s. -/
private def NFABounded (roles : List ℕ) (P : ℕ) (A : RoleNFA) : Prop :=
  A.numStates ≤ max P 2 ∧ A.edges.length ≤ P ∧
  ∀ e ∈ A.edges, e.1 ≤ P ∧ e.2.2 ≤ P ∧
    match e.2.1 with | none => True | some r => r ∈ roles

private theorem capNFA_bounded (roles : List ℕ) (P : ℕ) (A : RoleNFA) :
    NFABounded roles P (capNFA roles P A) := by
  dsimp only [capNFA_def]
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨le_trans h.1.1 (le_max_left _ _), h.1.2, fun e he => ?_⟩
    have h' := h.2 e he
    refine ⟨h'.1.1, h'.1.2, ?_⟩
    cases hl : e.2.1 with
    | none => trivial
    | some r => rw [hl] at h'; exact List.contains_iff_mem.mp h'.2
  · exact ⟨le_max_right _ _, Nat.zero_le _, fun _ h => by cases h⟩

private theorem encRoleNFA_length_le_of_bounded {roles : List ℕ} {P : ℕ} {A : RoleNFA}
    (h : NFABounded roles P A) :
    (encRoleNFA A).length ≤
      2 * (P + 2) + 1 +
        P * (2 * (2 * P + 2 * ((encList encNat roles).length + 2) + 2 * P + 10) + 1) := by
  have hmem_len : ∀ l : List ℕ, ∀ r ∈ l, (encNat r).length ≤ (encList encNat l).length := by
    intro l
    induction l with
    | nil => intro _ hr; cases hr
    | cons a tl ih =>
      intro r hr
      simp only [encList_cons, List.length_append, length_frame]
      rcases List.mem_cons.mp hr with rfl | htl
      · omega
      · have := ih r htl; omega
  have he_len : ∀ e ∈ A.edges,
      (encPair encUnary (encPair (encOption encNat) encUnary) e).length ≤
        2 * P + 2 * ((encList encNat roles).length + 2) + 2 * P + 10 := by
    intro e he
    have ⟨h1, h2, h3⟩ := h.2.2 e he
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    cases hl : e.2.1 with
    | none => simp only [encOption_none, List.length_nil]; omega
    | some r =>
      rw [hl] at h3
      have hr := hmem_len roles r h3
      simp only [encOption_some, List.length_cons]; omega
  have hlist_le : ∀ l : List (ℕ × Option ℕ × ℕ),
      (∀ e ∈ l, (encPair encUnary (encPair (encOption encNat) encUnary) e).length ≤
        2 * P + 2 * ((encList encNat roles).length + 2) + 2 * P + 10) →
      (encList (encPair encUnary (encPair (encOption encNat) encUnary)) l).length ≤
        l.length * (2 * (2 * P + 2 * ((encList encNat roles).length + 2) + 2 * P + 10) + 1) := by
    intro l
    induction l with
    | nil => intro _; simp [encList_nil]
    | cons e tl ih =>
      intro hall
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      have h1 := hall e List.mem_cons_self
      have h2 := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
      nlinarith
  have h1 := hlist_le A.edges he_len
  have h2 := Nat.mul_le_mul_right
    (2 * (2 * P + 2 * ((encList encNat roles).length + 2) + 2 * P + 10) + 1) h.2.1
  have hn : A.numStates ≤ P + 2 := le_trans h.1 (max_le (by omega) (by omega))
  change (encPair encUnary (encList (encPair encUnary (encPair (encOption encNat) encUnary)))
    (A.numStates, A.edges)).length ≤ _
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

private theorem poly_revNFA : ComputableInPolyTime revNFA encRoleNFA encRoleNFA := by
  rw [show revNFA = fun A =>
      ⟨A.numStates, A.edges.map fun e => (swap01 e.2.2, e.2.1.map invRole, swap01 e.1)⟩ from
    funext revNFA_def]
  have hswap : ComputableInPolyTime swap01 encUnary encUnary :=
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq ComputableInPolyTime.id' (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.unary_beq ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const 0) ComputableInPolyTime.id')).of_enc_eq fun x => by
      congr 1; dsimp only [swap01_def]; split_ifs <;> simp_all
  let eE := encPair encUnary (encPair (encOption encNat) encUnary)
  have hmap := ComputableInPolyTime.mapWith (encP := encUnit) (encA := eE) (encB := eE)
    (by
      have he := ComputableInPolyTime.snd encUnit eE
      have h1 := (ComputableInPolyTime.fst _ _).comp he
      have hl := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
      have h2 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
      have hl' : ComputableInPolyTime
          (fun p : Unit × (ℕ × Option ℕ × ℕ) => Option.map invRole p.2.2.1)
          (encPair encUnit eE) (encOption encNat) :=
        (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hl)
          ((ComputableInPolyTime.optionSome encNat).comp
            (poly_invRole.comp (ComputableInPolyTime.optionGetDWithInput hl
              (ComputableInPolyTime.const (encOut := encNat) 0))))
          (ComputableInPolyTime.const (encOut := encOption encNat) none)).of_enc_eq fun p => by
          congr 1; rcases p with ⟨_, _, lbl, _⟩; cases lbl <;> rfl
      exact (hswap.comp h2).prod (hl'.prod (hswap.comp h1)))
    (ComputableInPolyTime.const ()) poly_nfa_edges
  exact poly_nfa_mk.comp (poly_nfa_numStates.prod hmap)

private theorem poly_shiftEdges :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × Option ℕ × ℕ) => shiftEdges p.1 p.2)
      (encPair encUnary (encList (encPair encUnary (encPair (encOption encNat) encUnary))))
      (encList (encPair encUnary (encPair (encOption encNat) encUnary))) := by
  dsimp only [shiftEdges_def]
  let eE := encPair encUnary (encPair (encOption encNat) encUnary)
  exact ComputableInPolyTime.mapWith (encP := encUnary) (encA := eE) (encB := eE)
    (by
      have hoff := ComputableInPolyTime.fst encUnary eE
      have he := ComputableInPolyTime.snd encUnary eE
      have h1 := (ComputableInPolyTime.fst _ _).comp he
      have hl := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
      have h2 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
      exact (ComputableInPolyTime.unary_add' h1 hoff).prod
        (hl.prod (ComputableInPolyTime.unary_add' h2 hoff)))
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

private theorem poly_glueNFA :
    ComputableInPolyTime (fun p : (RoleNFA × RoleNFA) × (ℕ × ℕ) => p.1.1.glue p.1.2 p.2.1 p.2.2)
      (encPair (encPair encRoleNFA encRoleNFA) (encPair encUnary encUnary)) encRoleNFA := by
  dsimp only [RoleNFA.glue_def]
  let eE := encPair encUnary (encPair (encOption encNat) encUnary)
  let eL := encPair encRoleNFA encRoleNFA
  let eR := encPair encUnary encUnary
  let eIn := encPair eL eR
  have ha := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eL eR)
  have hb := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eL eR)
  have hsrc := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd eL eR)
  have hdst := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd eL eR)
  have haN := poly_nfa_numStates.comp ha
  have hbN := poly_nfa_numStates.comp hb
  have hnum := ComputableInPolyTime.unary_add' haN hbN
  have hsh := poly_shiftEdges.comp (haN.prod (poly_nfa_edges.comp hb))
  have hnone := ComputableInPolyTime.const (encIn := eIn) (encOut := encOption encNat) none
  have he1 := hsrc.prod (hnone.prod haN)
  have he2 := (ComputableInPolyTime.unary_add' haN (ComputableInPolyTime.const 1)).prod
    (hnone.prod hdst)
  have hnil := ComputableInPolyTime.const (encIn := eIn) (encOut := encList eE) []
  have hmid := (ComputableInPolyTime.cons eE).comp
    (he1.prod ((ComputableInPolyTime.cons eE).comp (he2.prod hnil)))
  have hedges := (ComputableInPolyTime.listAppend eE).comp
    (((ComputableInPolyTime.listAppend eE).comp ((poly_nfa_edges.comp ha).prod hmid)).prod hsh)
  exact poly_nfa_mk.comp (hnum.prod hedges)

private theorem poly_glueSeqNFA :
    ComputableInPolyTime
      (fun p : (RoleNFA × (RoleNFA × RoleNFA)) × (ℕ × ℕ) =>
        p.1.1.glueSeq p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encRoleNFA (encPair encRoleNFA encRoleNFA)) (encPair encUnary encUnary))
      encRoleNFA := by
  dsimp only [RoleNFA.glueSeq_def]
  let eE := encPair encUnary (encPair (encOption encNat) encUnary)
  let eL := encPair encRoleNFA (encPair encRoleNFA encRoleNFA)
  let eR := encPair encUnary encUnary
  let eIn := encPair eL eR
  have ha := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eL eR)
  have hb1 := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eL eR))
  have hb2 := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eL eR))
  have hsrc := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd eL eR)
  have hdst := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd eL eR)
  have o1 := poly_nfa_numStates.comp ha
  have o2 := ComputableInPolyTime.unary_add' o1 (poly_nfa_numStates.comp hb1)
  have hnum := ComputableInPolyTime.unary_add' o2 (poly_nfa_numStates.comp hb2)
  have hsh1 := poly_shiftEdges.comp (o1.prod (poly_nfa_edges.comp hb1))
  have hsh2 := poly_shiftEdges.comp (o2.prod (poly_nfa_edges.comp hb2))
  have hnone := ComputableInPolyTime.const (encIn := eIn) (encOut := encOption encNat) none
  have he1 := hsrc.prod (hnone.prod o1)
  have he2 := (ComputableInPolyTime.unary_add' o1 (ComputableInPolyTime.const 1)).prod
    (hnone.prod o2)
  have he3 := (ComputableInPolyTime.unary_add' o2 (ComputableInPolyTime.const 1)).prod
    (hnone.prod hdst)
  have hnil := ComputableInPolyTime.const (encIn := eIn) (encOut := encList eE) []
  have hmid := (ComputableInPolyTime.cons eE).comp
    (he1.prod ((ComputableInPolyTime.cons eE).comp
      (he2.prod ((ComputableInPolyTime.cons eE).comp (he3.prod hnil)))))
  have hedges := (ComputableInPolyTime.listAppend eE).comp
    (((ComputableInPolyTime.listAppend eE).comp
      (((ComputableInPolyTime.listAppend eE).comp
        ((poly_nfa_edges.comp ha).prod hmid)).prod hsh1)).prod hsh2)
  exact poly_nfa_mk.comp (hnum.prod hedges)

private theorem poly_singleRoleNFA :
    ComputableInPolyTime singleRoleNFA encNat encRoleNFA := by
  rw [show singleRoleNFA = fun r => ⟨2, [(0, some r, 1)]⟩ from funext singleRoleNFA_def]
  let eE := encPair encUnary (encPair (encOption encNat) encUnary)
  have he := (ComputableInPolyTime.const (encIn := encNat) (encOut := encUnary) 0).prod
    (((ComputableInPolyTime.optionSome encNat).comp ComputableInPolyTime.id').prod
      (ComputableInPolyTime.const (encIn := encNat) (encOut := encUnary) 1))
  have hl := (ComputableInPolyTime.cons eE).comp
    (he.prod (ComputableInPolyTime.const (encIn := encNat) (encOut := encList eE) []))
  exact poly_nfa_mk.comp ((ComputableInPolyTime.const (encIn := encNat) (encOut := encUnary) 2).prod
    hl)

private theorem poly_capNFA :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × RoleNFA => capNFA p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encUnary) encRoleNFA) encRoleNFA := by
  dsimp only [capNFA_def]
  let ePar := encPair (encList encNat) encUnary
  let eIn := encPair ePar encRoleNFA
  let eE := encPair encUnary (encPair (encOption encNat) encUnary)
  have hroles := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst ePar encRoleNFA)
  have hP := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst ePar encRoleNFA)
  have hA := ComputableInPolyTime.snd ePar encRoleNFA
  have h1 := poly_unary_le' (poly_nfa_numStates.comp hA) hP
  have h2 := poly_unary_le' ((ComputableInPolyTime.length_list eE).comp (poly_nfa_edges.comp hA)) hP
  have h3 := ComputableInPolyTime.allWith (encP := ePar) (encA := eE)
    (by
      have hroles' := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst ePar eE)
      have hP' := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst ePar eE)
      have he' := ComputableInPolyTime.snd ePar eE
      have he1 := (ComputableInPolyTime.fst _ _).comp he'
      have hel := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp he')
      have he2 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp he')
      have hlbl : ComputableInPolyTime
          (fun q : (List ℕ × ℕ) × (ℕ × Option ℕ × ℕ) =>
            match q.2.2.1 with | none => true | some r => q.1.1.contains r)
          (encPair ePar eE) encBool :=
        (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hel)
          (poly_list_contains hroles'
            (ComputableInPolyTime.optionGetDWithInput hel
              (ComputableInPolyTime.const (encOut := encNat) 0)))
          (ComputableInPolyTime.const true)).of_enc_eq fun q => by
          congr 1; cases h : q.2.2.1 <;> simp [h]
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (poly_unary_le' he1 hP') (poly_unary_le' he2 hP')) hlbl)
    (ComputableInPolyTime.fst ePar encRoleNFA) (poly_nfa_edges.comp hA)
  exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' h1 h2) h3) hA
    (ComputableInPolyTime.const (encIn := eIn) (encOut := encRoleNFA) ⟨2, []⟩)

theorem poly_lookupNFA :
    ComputableInPolyTime (fun p : (List ℕ × List RoleNFA) × ℕ => lookupNFA p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encRoleNFA)) encNat) encRoleNFA := by
  dsimp only [lookupNFA_def]
  let ePar := encPair (encList encNat) (encList encRoleNFA)
  let eIn := encPair ePar encNat
  have hroles := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst ePar encNat)
  have htbl := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst ePar encNat)
  have hr := ComputableInPolyTime.snd ePar encNat
  have hidx := (poly_list_idxOf? encNat).comp (hroles.prod hr)
  have hisSome := ComputableInPolyTime.optionIsSome hidx
  have hi := ComputableInPolyTime.optionGetDWithInput hidx (ComputableInPolyTime.const 0)
  have hdef := poly_singleRoleNFA.comp hr
  have hget := ComputableInPolyTime.listGetDWithInput htbl hi ⟨2, []⟩
  have hlt := poly_unary_lt' hi ((ComputableInPolyTime.length_list encRoleNFA).comp htbl)
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.bool_and' hisSome hlt) hget hdef).of_enc_eq
    fun p => by
      congr 1
      rcases p with ⟨⟨roles, tbl⟩, r⟩
      cases h : roles.idxOf? r with
      | none => simp [h]
      | some i =>
        by_cases hi : i < tbl.length
        · simp [h, hi, List.getD_eq_getElem?_getD]
        · simp [h, hi, List.getD_eq_getElem?_getD]

/-- Helper: poly-time `foldl` whose accumulator is always `capNFA roles P`-bounded. -/
private theorem poly_foldl_capNFA {γ α π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool}
    {roles : γ → List ℕ} {P : γ → ℕ} {par : γ → π} {list : γ → List α}
    {init : γ → RoleNFA} {step : π → RoleNFA → α → RoleNFA}
    (hroles : ComputableInPolyTime roles encIn (encList encNat))
    (hP : ComputableInPolyTime P encIn encUnary)
    (hpar : ComputableInPolyTime par encIn encP)
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hinit : ComputableInPolyTime init encIn encRoleNFA)
    (hstep : ComputableInPolyTime (fun q : (π × RoleNFA) × α => step q.1.1 q.1.2 q.2)
      (encPair (encPair encP encRoleNFA) encA) encRoleNFA)
    (hinitB : ∀ x, NFABounded (roles x) (P x) (init x))
    (hstepB : ∀ x acc a, NFABounded (roles x) (P x) acc →
      NFABounded (roles x) (P x) (step (par x) acc a)) :
    ComputableInPolyTime (fun x => (list x).foldl (step (par x)) (init x)) encIn encRoleNFA := by
  have hsize : PolyBounded (fun x => (encIn x).length)
      (fun x => 2 * (P x + 2) + 1 +
        P x * (2 * (2 * P x + 2 * ((encList encNat (roles x)).length + 2) +
          2 * P x + 10) + 1)) := by
    obtain ⟨c1, d1, h1⟩ := hP.polyBounded.exists_le
    obtain ⟨c2, d2, h2⟩ := hroles.polyBounded_length.exists_le
    refine ⟨fun N =>
      2 * (c1 * (N + 1) ^ d1 + 2) + 1 +
        (c1 * (N + 1) ^ d1) *
          (2 * (2 * (c1 * (N + 1) ^ d1) + 2 * (c2 * (N + 1) ^ d2 + 2) +
            2 * (c1 * (N + 1) ^ d1) + 10) + 1), by fun_prop, fun x => ?_⟩
    have hx1 := h1 x
    have hx2 := h2 x
    have hm1 : 2 * (2 * P x + 2 * ((encList encNat (roles x)).length + 2) + 2 * P x + 10) + 1 ≤
        2 * (2 * (c1 * ((encIn x).length + 1) ^ d1) +
          2 * (c2 * ((encIn x).length + 1) ^ d2 + 2) +
          2 * (c1 * ((encIn x).length + 1) ^ d1) + 10) + 1 := by omega
    have hm2 := Nat.mul_le_mul hx1 hm1
    dsimp only; omega
  exact (ComputableInPolyTime.foldlWith_spec hpar hlist hinit hstep
    (invariant := fun x _ acc => NFABounded (roles x) (P x) acc)
    hinitB (fun x _ acc a _ hinv => hstepB x acc a hinv)
    hsize (fun x _ acc _ hinv => encRoleNFA_length_le_of_bounded hinv)).1

private theorem poly_buildBaseEvenNFAP :
    ComputableInPolyTime
      (fun p : ((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × (List RoleNFA × ℕ) =>
        buildBaseEvenNFAP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encHornSROIQTBox (encList encUnary)) (encPair encUnary encUnary))
        (encPair (encList encRoleNFA) encNat)) encRoleNFA := by
  let eL := encPair (encPair encHornSROIQTBox (encList encUnary)) (encPair encUnary encUnary)
  let eR := encPair (encList encRoleNFA) encNat
  let eIn := encPair eL eR
  have hT := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eL eR))
  have hV := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eL eR))
  have hP := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eL eR))
  have hk := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eL eR))
  have htbl := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd eL eR)
  have he := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd eL eR)
  have hroles := poly_alchoiq_roles.comp (poly_sroiq_base.comp hT)
  have hE := poly_evenRoles.comp hT
  have ha0 := poly_capNFA.comp ((hroles.prod hP).prod (poly_singleRoleNFA.comp he))
  -- Fold 1: over `T.base.axioms`
  let step1 : (((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × (List RoleNFA × ℕ)) → RoleNFA →
      HornALCHOIQAxiom → RoleNFA := fun p acc ax =>
    match ax with
    | .roleSub s t =>
        if t == p.2.2 && decide (rankFromVals p.1.1.1.evenRoles p.1.1.2 s < p.1.2.2) then
          capNFA p.1.1.1.base.roles p.1.2.1
            (acc.glue (lookupNFA p.1.1.1.base.roles p.2.1 s) 0 1)
        else if t == invRole p.2.2 &&
            decide (rankFromVals p.1.1.1.evenRoles p.1.1.2 s < p.1.2.2) then
          capNFA p.1.1.1.base.roles p.1.2.1
            (acc.glue (revNFA (lookupNFA p.1.1.1.base.roles p.2.1 s)) 0 1)
        else acc
    | _ => acc
  have hstep1 : ComputableInPolyTime
      (fun q : ((((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × (List RoleNFA × ℕ)) × RoleNFA) ×
          HornALCHOIQAxiom => step1 q.1.1 q.1.2 q.2)
      (encPair (encPair eIn encRoleNFA) encHornALCHOIQAxiom) encRoleNFA := by
    let eQ := encPair (encPair eIn encRoleNFA) encHornALCHOIQAxiom
    have hp := (ComputableInPolyTime.fst eIn encRoleNFA).comp
      (ComputableInPolyTime.fst (encPair eIn encRoleNFA) encHornALCHOIQAxiom)
    have hacc := (ComputableInPolyTime.snd eIn encRoleNFA).comp
      (ComputableInPolyTime.fst (encPair eIn encRoleNFA) encHornALCHOIQAxiom)
    have hax := ComputableInPolyTime.snd (encPair eIn encRoleNFA) encHornALCHOIQAxiom
    have hroles' := hroles.comp hp
    have hP' := hP.comp hp
    have hk' := hk.comp hp
    have htbl' := htbl.comp hp
    have he' := he.comp hp
    have hEV' := (hE.prod hV).comp hp
    have h5 := ComputableInPolyTime.unary_beq (poly_axTag.comp hax) (ComputableInPolyTime.const 5)
    have hs := poly_axArg1.comp hax
    have ht := poly_axArg2.comp hax
    have hrk := poly_rankFromVals.comp (hEV'.prod hs)
    have hlt := poly_unary_lt' hrk hk'
    have hprev := poly_lookupNFA.comp ((hroles'.prod htbl').prod hs)
    have h01 := ComputableInPolyTime.const (encIn := eQ)
      (encOut := encPair encUnary encUnary) (0, 1)
    have hg1 := poly_capNFA.comp
      ((hroles'.prod hP').prod (poly_glueNFA.comp ((hacc.prod hprev).prod h01)))
    have hg2 := poly_capNFA.comp
      ((hroles'.prod hP').prod (poly_glueNFA.comp ((hacc.prod (poly_revNFA.comp hprev)).prod h01)))
    have hc1 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq ht he') hlt
    have hc2 := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.beq ht (poly_invRole.comp he')) hlt
    exact (ComputableInPolyTime.ite h5
      (ComputableInPolyTime.ite hc1 hg1 (ComputableInPolyTime.ite hc2 hg2 hacc)) hacc).of_enc_eq
      fun q => by
        congr 1; rcases q with ⟨⟨p, acc⟩, ax⟩
        cases ax with
        | roleSub s t =>
          simp only [step1, axTag_eq6, axArg1_eq6, axArg2_eq6,
            Function.comp_apply, beq_self_eq_true,
            ↓reduceIte]
          by_cases h1 : t = p.2.2 <;> by_cases h2 : t = invRole p.2.2 <;>
          by_cases h3 : rankFromVals p.1.1.1.evenRoles p.1.1.2 s < p.1.2.2 <;>
            simp [h1, h2, h3]
        | _ => simp [step1, axTag_eq1, axTag_eq2, axTag_eq3, axTag_eq4, axTag_eq5, axTag_eq7]
  have ha1 : ComputableInPolyTime
      (fun p : ((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × (List RoleNFA × ℕ) =>
        p.1.1.1.base.axioms.foldl (step1 p)
          (capNFA p.1.1.1.base.roles p.1.2.1 (singleRoleNFA p.2.2)))
      eIn encRoleNFA :=
    poly_foldl_capNFA hroles hP ComputableInPolyTime.id'
      (poly_alchoiq_axioms.comp (poly_sroiq_base.comp hT)) ha0 hstep1
      (fun p => capNFA_bounded _ _ _)
      (fun p acc ax hacc => by
        cases ax with
        | roleSub s t =>
          dsimp only [step1]; split_ifs
          · exact capNFA_bounded _ _ _
          · exact capNFA_bounded _ _ _
          · exact hacc
        | _ => exact hacc)
  -- Fold 2: over `T.roleChains`
  let step2 : (((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × (List RoleNFA × ℕ)) → RoleNFA →
      (ℕ × ℕ × ℕ) → RoleNFA := fun p acc c =>
    let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
    let rank := rankFromVals p.1.1.1.evenRoles p.1.1.2
    let prev := lookupNFA p.1.1.1.base.roles p.2.1
    if t == p.2.2 && decide (rank r₁ < p.1.2.2) && decide (rank r₂ < p.1.2.2) then
      capNFA p.1.1.1.base.roles p.1.2.1 (acc.glueSeq (prev r₁) (prev r₂) 0 1)
    else if t == invRole p.2.2 && decide (rank r₁ < p.1.2.2) && decide (rank r₂ < p.1.2.2) then
      capNFA p.1.1.1.base.roles p.1.2.1 (acc.glueSeq (revNFA (prev r₂)) (revNFA (prev r₁)) 0 1)
    else acc
  have hstep2 : ComputableInPolyTime
      (fun q : ((((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × (List RoleNFA × ℕ)) × RoleNFA) ×
          (ℕ × ℕ × ℕ) => step2 q.1.1 q.1.2 q.2)
      (encPair (encPair eIn encRoleNFA) (encPair encNat (encPair encNat encNat))) encRoleNFA := by
    let eC := encPair encNat (encPair encNat encNat)
    let eQ := encPair (encPair eIn encRoleNFA) eC
    have hp := (ComputableInPolyTime.fst eIn encRoleNFA).comp
      (ComputableInPolyTime.fst (encPair eIn encRoleNFA) eC)
    have hacc := (ComputableInPolyTime.snd eIn encRoleNFA).comp
      (ComputableInPolyTime.fst (encPair eIn encRoleNFA) eC)
    have hc := ComputableInPolyTime.snd (encPair eIn encRoleNFA) eC
    have hroles' := hroles.comp hp
    have hP' := hP.comp hp
    have hk' := hk.comp hp
    have htbl' := htbl.comp hp
    have he' := he.comp hp
    have hEV' := (hE.prod hV).comp hp
    have hr1 := (ComputableInPolyTime.fst encNat _).comp hc
    have hr2 := (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.snd encNat _).comp hc)
    have ht := (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.snd encNat _).comp hc)
    have hlt1 := poly_unary_lt' (poly_rankFromVals.comp (hEV'.prod hr1)) hk'
    have hlt2 := poly_unary_lt' (poly_rankFromVals.comp (hEV'.prod hr2)) hk'
    have hp1 := poly_lookupNFA.comp ((hroles'.prod htbl').prod hr1)
    have hp2 := poly_lookupNFA.comp ((hroles'.prod htbl').prod hr2)
    have h01 := ComputableInPolyTime.const (encIn := eQ)
      (encOut := encPair encUnary encUnary) (0, 1)
    have hg1 := poly_capNFA.comp
      ((hroles'.prod hP').prod (poly_glueSeqNFA.comp ((hacc.prod (hp1.prod hp2)).prod h01)))
    have hg2 := poly_capNFA.comp
      ((hroles'.prod hP').prod (poly_glueSeqNFA.comp
        ((hacc.prod ((poly_revNFA.comp hp2).prod (poly_revNFA.comp hp1))).prod h01)))
    have hc1 := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq ht he') hlt1) hlt2
    have hc2 := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq ht (poly_invRole.comp he')) hlt1)
      hlt2
    exact ComputableInPolyTime.ite hc1 hg1 (ComputableInPolyTime.ite hc2 hg2 hacc)
  have ha1B : ∀ p : ((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × (List RoleNFA × ℕ),
      NFABounded p.1.1.1.base.roles p.1.2.1
        (p.1.1.1.base.axioms.foldl (step1 p)
          (capNFA p.1.1.1.base.roles p.1.2.1 (singleRoleNFA p.2.2))) := by
    intro p
    have hf : ∀ (l : List HornALCHOIQAxiom) (acc : RoleNFA),
        NFABounded p.1.1.1.base.roles p.1.2.1 acc →
        NFABounded p.1.1.1.base.roles p.1.2.1 (l.foldl (step1 p) acc) := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons ax tl ih =>
        intro acc h; apply ih
        cases ax with
        | roleSub s t =>
          dsimp only [step1]; split_ifs
          · exact capNFA_bounded _ _ _
          · exact capNFA_bounded _ _ _
          · exact h
        | _ => exact h
    exact hf _ _ (capNFA_bounded _ _ _)
  exact poly_foldl_capNFA hroles hP ComputableInPolyTime.id'
    (poly_sroiq_roleChains.comp hT) ha1 hstep2 ha1B
    (fun p acc c hacc => by
      dsimp only [step2]; split_ifs
      · exact capNFA_bounded _ _ _
      · exact capNFA_bounded _ _ _
      · exact hacc)

private theorem buildBaseEvenNFAP_bounded (T : HornSROIQTBox) (vals : List ℕ) (P k : ℕ)
    (tbl : List RoleNFA) (e : ℕ) :
    NFABounded T.base.roles P (buildBaseEvenNFAP T vals P k tbl e) := by
  have h1 : ∀ (l : List HornALCHOIQAxiom) (acc : RoleNFA), NFABounded T.base.roles P acc →
      NFABounded T.base.roles P (l.foldl (fun acc ax =>
        match ax with
        | .roleSub s t =>
            if t == e && decide (rankFromVals T.evenRoles vals s < k) then
              capNFA T.base.roles P (acc.glue (lookupNFA T.base.roles tbl s) 0 1)
            else if t == invRole e && decide (rankFromVals T.evenRoles vals s < k) then
              capNFA T.base.roles P (acc.glue (revNFA (lookupNFA T.base.roles tbl s)) 0 1)
            else acc
        | _ => acc) acc) := by
    intro l; induction l with
    | nil => intro _ h; exact h
    | cons ax tl ih =>
      intro acc h; apply ih
      cases ax with
      | roleSub s t =>
        dsimp only; split_ifs <;> first | exact capNFA_bounded _ _ _ | exact h
      | _ => exact h
  have h2 : ∀ (l : List (ℕ × ℕ × ℕ)) (acc : RoleNFA), NFABounded T.base.roles P acc →
      NFABounded T.base.roles P (l.foldl (fun acc c =>
        let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
        if t == e && decide (rankFromVals T.evenRoles vals r₁ < k) &&
            decide (rankFromVals T.evenRoles vals r₂ < k) then
          capNFA T.base.roles P
            (acc.glueSeq (lookupNFA T.base.roles tbl r₁) (lookupNFA T.base.roles tbl r₂) 0 1)
        else if t == invRole e && decide (rankFromVals T.evenRoles vals r₁ < k) &&
            decide (rankFromVals T.evenRoles vals r₂ < k) then
          capNFA T.base.roles P
            (acc.glueSeq (revNFA (lookupNFA T.base.roles tbl r₂))
              (revNFA (lookupNFA T.base.roles tbl r₁)) 0 1)
        else acc) acc) := by
    intro l; induction l with
    | nil => intro _ h; exact h
    | cons c tl ih =>
      intro acc h; apply ih
      dsimp only; split_ifs <;> first | exact capNFA_bounded _ _ _ | exact h
  exact h2 _ _ (h1 _ _ (capNFA_bounded _ _ _))

private theorem buildEvenNFAP_bounded (T : HornSROIQTBox) (vals : List ℕ) (P k : ℕ)
    (tbl : List RoleNFA) (e : ℕ) :
    NFABounded T.base.roles P (buildEvenNFAP T vals P k tbl e) := by
  dsimp only [buildEvenNFAP_def]
  have hb := buildBaseEvenNFAP_bounded T vals P k tbl e
  have hfold : ∀ (f : RoleNFA → ℕ × ℕ × ℕ → RoleNFA),
      (∀ acc c, NFABounded T.base.roles P acc → NFABounded T.base.roles P (f acc c)) →
      ∀ (l : List (ℕ × ℕ × ℕ)) acc, NFABounded T.base.roles P acc →
        NFABounded T.base.roles P (l.foldl f acc) := by
    intro f hf l; induction l with
    | nil => intro _ h; exact h
    | cons c tl ih => intro acc h; exact ih _ (hf acc c h)
  split_ifs <;> first
    | exact capNFA_bounded _ _ _
    | exact hfold _ (fun acc c h => by
        split_ifs <;> first | exact capNFA_bounded _ _ _ | exact h) _ _ hb

private theorem poly_buildEvenNFAP :
    ComputableInPolyTime
      (fun p : ((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × (List RoleNFA × ℕ) =>
        buildEvenNFAP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encHornSROIQTBox (encList encUnary)) (encPair encUnary encUnary))
        (encPair (encList encRoleNFA) encNat)) encRoleNFA := by
  dsimp only [buildEvenNFAP_def]
  let eL := encPair (encPair encHornSROIQTBox (encList encUnary)) (encPair encUnary encUnary)
  let eR := encPair (encList encRoleNFA) encNat
  let eIn := encPair eL eR
  let eC := encPair encNat (encPair encNat encNat)
  have hT := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eL eR))
  have hV := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eL eR))
  have hP := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eL eR))
  have hk := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eL eR))
  have htbl := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd eL eR)
  have he := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd eL eR)
  have hroles := poly_alchoiq_roles.comp (poly_sroiq_base.comp hT)
  have haxs := poly_alchoiq_axioms.comp (poly_sroiq_base.comp hT)
  have hchs := poly_sroiq_roleChains.comp hT
  have hE := poly_evenRoles.comp hT
  have hbase := poly_buildBaseEvenNFAP
  have hisSym := ComputableInPolyTime.bool_or'
    (poly_list_contains haxs (poly_ax_roleSub.comp ((poly_invRole.comp he).prod he)))
    (poly_list_contains haxs (poly_ax_roleSub.comp (he.prod (poly_invRole.comp he))))
  have hisTrans := ComputableInPolyTime.bool_or'
    (poly_list_contains hchs (he.prod (he.prod he)))
    (poly_list_contains hchs
      ((poly_invRole.comp he).prod ((poly_invRole.comp he).prod (poly_invRole.comp he))))
  have h01 := ComputableInPolyTime.const (encIn := eIn) (encOut := encPair encUnary encUnary) (0, 1)
  have ha1 := ComputableInPolyTime.ite hisSym
    (poly_capNFA.comp ((hroles.prod hP).prod
      (poly_glueNFA.comp ((hbase.prod (poly_revNFA.comp hbase)).prod h01))))
    hbase
  have ha1B : ∀ p : ((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × (List RoleNFA × ℕ),
      NFABounded p.1.1.1.base.roles p.1.2.1
        (if (p.1.1.1.base.axioms.contains (.roleSub (invRole p.2.2) p.2.2) ||
            p.1.1.1.base.axioms.contains (.roleSub p.2.2 (invRole p.2.2))) = true then
          capNFA p.1.1.1.base.roles p.1.2.1
            ((buildBaseEvenNFAP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2).glue
              (revNFA (buildBaseEvenNFAP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)) 0 1)
        else buildBaseEvenNFAP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := fun p => by
    split_ifs
    · exact capNFA_bounded _ _ _
    · exact buildBaseEvenNFAP_bounded _ _ _ _ _ _
  have hfoldDir : ∀ (b11 : Bool),
      ComputableInPolyTime
        (fun p : ((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × (List RoleNFA × ℕ) =>
          p.1.1.1.roleChains.foldl (fun acc c =>
            if b11 then
              if c.2.2 == p.2.2 && c.1 == p.2.2 &&
                  decide (rankFromVals p.1.1.1.evenRoles p.1.1.2 c.2.1 < p.1.2.2) then
                capNFA p.1.1.1.base.roles p.1.2.1
                  (acc.glue (lookupNFA p.1.1.1.base.roles p.2.1 c.2.1) 1 1)
              else if c.2.2 == invRole p.2.2 && c.2.1 == invRole p.2.2 &&
                  decide (rankFromVals p.1.1.1.evenRoles p.1.1.2 c.1 < p.1.2.2) then
                capNFA p.1.1.1.base.roles p.1.2.1
                  (acc.glue (revNFA (lookupNFA p.1.1.1.base.roles p.2.1 c.1)) 1 1)
              else acc
            else
              if c.2.2 == p.2.2 && c.2.1 == p.2.2 &&
                  decide (rankFromVals p.1.1.1.evenRoles p.1.1.2 c.1 < p.1.2.2) then
                capNFA p.1.1.1.base.roles p.1.2.1
                  (acc.glue (lookupNFA p.1.1.1.base.roles p.2.1 c.1) 0 0)
              else if c.2.2 == invRole p.2.2 && c.1 == invRole p.2.2 &&
                  decide (rankFromVals p.1.1.1.evenRoles p.1.1.2 c.2.1 < p.1.2.2) then
                capNFA p.1.1.1.base.roles p.1.2.1
                  (acc.glue (revNFA (lookupNFA p.1.1.1.base.roles p.2.1 c.2.1)) 0 0)
              else acc)
            (if (p.1.1.1.base.axioms.contains (.roleSub (invRole p.2.2) p.2.2) ||
                p.1.1.1.base.axioms.contains (.roleSub p.2.2 (invRole p.2.2))) = true then
              capNFA p.1.1.1.base.roles p.1.2.1
                ((buildBaseEvenNFAP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2).glue
                  (revNFA (buildBaseEvenNFAP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)) 0 1)
            else buildBaseEvenNFAP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2))
        eIn encRoleNFA := by
    intro b11
    refine poly_foldl_capNFA hroles hP ComputableInPolyTime.id' hchs ha1 ?_ ha1B
      (fun p acc c hacc => by
        cases b11 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> first | exact capNFA_bounded _ _ _ | exact hacc)
    let eQ := encPair (encPair eIn encRoleNFA) eC
    have hp := (ComputableInPolyTime.fst eIn encRoleNFA).comp
      (ComputableInPolyTime.fst (encPair eIn encRoleNFA) eC)
    have hacc := (ComputableInPolyTime.snd eIn encRoleNFA).comp
      (ComputableInPolyTime.fst (encPair eIn encRoleNFA) eC)
    have hc := ComputableInPolyTime.snd (encPair eIn encRoleNFA) eC
    have hroles' := hroles.comp hp
    have hP' := hP.comp hp
    have hk' := hk.comp hp
    have htbl' := htbl.comp hp
    have he' := he.comp hp
    have hEV' := (hE.prod hV).comp hp
    have hr1 := (ComputableInPolyTime.fst encNat _).comp hc
    have hr2 := (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.snd encNat _).comp hc)
    have ht := (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.snd encNat _).comp hc)
    have hlt1 := poly_unary_lt' (poly_rankFromVals.comp (hEV'.prod hr1)) hk'
    have hlt2 := poly_unary_lt' (poly_rankFromVals.comp (hEV'.prod hr2)) hk'
    have hp1 := poly_lookupNFA.comp ((hroles'.prod htbl').prod hr1)
    have hp2 := poly_lookupNFA.comp ((hroles'.prod htbl').prod hr2)
    cases b11 with
    | true =>
      simp only [↓reduceIte]
      have h11 := ComputableInPolyTime.const (encIn := eQ)
        (encOut := encPair encUnary encUnary) (1, 1)
      have hc1 := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq ht he')
          (ComputableInPolyTime.beq hr1 he')) hlt2
      have hc2 := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq ht (poly_invRole.comp he'))
          (ComputableInPolyTime.beq hr2 (poly_invRole.comp he'))) hlt1
      have hg1 := poly_capNFA.comp
        ((hroles'.prod hP').prod (poly_glueNFA.comp ((hacc.prod hp2).prod h11)))
      have hg2 := poly_capNFA.comp
        ((hroles'.prod hP').prod (poly_glueNFA.comp ((hacc.prod (poly_revNFA.comp hp1)).prod h11)))
      exact ComputableInPolyTime.ite hc1 hg1 (ComputableInPolyTime.ite hc2 hg2 hacc)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h00 := ComputableInPolyTime.const (encIn := eQ)
        (encOut := encPair encUnary encUnary) (0, 0)
      have hc1 := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq ht he')
          (ComputableInPolyTime.beq hr2 he')) hlt1
      have hc2 := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq ht (poly_invRole.comp he'))
          (ComputableInPolyTime.beq hr1 (poly_invRole.comp he'))) hlt2
      have hg1 := poly_capNFA.comp
        ((hroles'.prod hP').prod (poly_glueNFA.comp ((hacc.prod hp1).prod h00)))
      have hg2 := poly_capNFA.comp
        ((hroles'.prod hP').prod (poly_glueNFA.comp ((hacc.prod (poly_revNFA.comp hp2)).prod h00)))
      exact ComputableInPolyTime.ite hc1 hg1 (ComputableInPolyTime.ite hc2 hg2 hacc)
  have ha2 := ComputableInPolyTime.ite hisSym ha1
    (ComputableInPolyTime.ite (poly_dirFromVals.comp ((hE.prod hV).prod he))
      ((hfoldDir true).of_enc_eq fun _ => rfl)
      ((hfoldDir false).of_enc_eq fun _ => rfl))
  let eE := encPair encUnary (encPair (encOption encNat) encUnary)
  have htrEdge := ComputableInPolyTime.const (encIn := eIn) (encOut := eE) (1, none, 0)
  have htr := poly_capNFA.comp ((hroles.prod hP).prod
    (poly_nfa_mk.comp ((poly_nfa_numStates.comp ha2).prod
      ((ComputableInPolyTime.cons eE).comp (htrEdge.prod (poly_nfa_edges.comp ha2))))))
  exact ComputableInPolyTime.ite hisTrans htr ha2

theorem poly_buildRoleNFATableP :
    ComputableInPolyTime
      (fun p : (HornSROIQTBox × List ℕ) × (ℕ × ℕ) =>
        buildRoleNFATableP p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encHornSROIQTBox (encList encUnary)) (encPair encUnary encUnary))
      (encList encRoleNFA) := by
  dsimp only [buildRoleNFATableP_def]
  let eL := encPair encHornSROIQTBox (encList encUnary)
  let eR := encPair encUnary encUnary
  let eIn := encPair eL eR
  have hT := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eL eR)
  have hV := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eL eR)
  have hB := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd eL eR)
  have hP := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd eL eR)
  have hroles := poly_alchoiq_roles.comp (poly_sroiq_base.comp hT)
  have hinit : ComputableInPolyTime
      (fun p : (HornSROIQTBox × List ℕ) × (ℕ × ℕ) =>
        p.1.1.base.roles.map fun r => capNFA p.1.1.base.roles p.2.2 (singleRoleNFA r))
      eIn (encList encRoleNFA) :=
    ComputableInPolyTime.mapWith
      (encP := encPair (encList encNat) encUnary) (encA := encNat) (encB := encRoleNFA)
      (poly_capNFA.comp ((ComputableInPolyTime.fst _ _).prod
        (poly_singleRoleNFA.comp (ComputableInPolyTime.snd _ _))))
      (hroles.prod hP) hroles
  have hstep : ComputableInPolyTime
      (fun q : (((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × List RoleNFA) × ℕ =>
        buildRoleNFATableStepP q.1.1.1.1 q.1.1.1.2 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair eIn (encList encRoleNFA)) encUnary) (encList encRoleNFA) := by
    let eQ1 := encPair eIn (encList encRoleNFA)
    let eQ := encPair eQ1 encUnary
    have hp := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eQ1 encUnary)
    have htbl := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eQ1 encUnary)
    have hk := ComputableInPolyTime.snd eQ1 encUnary
    have hT' := hT.comp hp
    have hV' := hV.comp hp
    have hP' := hP.comp hp
    have hroles' := hroles.comp hp
    have hbody : ComputableInPolyTime
        (fun u : (((HornSROIQTBox × List ℕ) × (ℕ × ℕ)) × List RoleNFA) × ℕ =>
          let T := u.1.1.1.1; let vals := u.1.1.1.2; let P := u.1.1.2.1; let k := u.1.1.2.2
          let tbl := u.1.2; let r := u.2
          if rankFromVals T.evenRoles vals r < k then
            capNFA T.base.roles P (lookupNFA T.base.roles tbl r)
          else if rankFromVals T.evenRoles vals r = k then
            if r % 2 = 0 then buildEvenNFAP T vals P k tbl r
            else capNFA T.base.roles P (revNFA (buildEvenNFAP T vals P k tbl (invRole r)))
          else capNFA T.base.roles P (singleRoleNFA r))
        (encPair (encPair (encPair (encPair encHornSROIQTBox (encList encUnary))
          (encPair encUnary encUnary)) (encList encRoleNFA)) encNat) encRoleNFA := by
      let eP1 := encPair (encPair encHornSROIQTBox (encList encUnary)) (encPair encUnary encUnary)
      let eU1 := encPair eP1 (encList encRoleNFA)
      let eU := encPair eU1 encNat
      have hu1 := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eU1 encNat)
      have hTu := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hu1)
      have hVu := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hu1)
      have hPu := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hu1)
      have hku := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hu1)
      have htblu := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eU1 encNat)
      have hru := ComputableInPolyTime.snd eU1 encNat
      have hrolesu := poly_alchoiq_roles.comp (poly_sroiq_base.comp hTu)
      have hrk := poly_rankFromVals.comp (((poly_evenRoles.comp hTu).prod hVu).prod hru)
      have hlt := poly_unary_lt' hrk hku
      have heq := ComputableInPolyTime.unary_beq hrk hku
      have hisOdd := ComputableInPolyTime.bitsGetDWithInput
        (ComputableInPolyTime.natBits.comp hru) (ComputableInPolyTime.const 0) false
      have h1 := poly_capNFA.comp ((hrolesu.prod hPu).prod
        (poly_lookupNFA.comp ((hrolesu.prod htblu).prod hru)))
      have h2a := poly_buildEvenNFAP.comp (hu1.prod (htblu.prod hru))
      have h2b := poly_capNFA.comp ((hrolesu.prod hPu).prod
        (poly_revNFA.comp
          (poly_buildEvenNFAP.comp (hu1.prod (htblu.prod (poly_invRole.comp hru))))))
      have h3 := poly_capNFA.comp ((hrolesu.prod hPu).prod (poly_singleRoleNFA.comp hru))
      exact (ComputableInPolyTime.ite hlt h1
        (ComputableInPolyTime.ite heq (ComputableInPolyTime.ite hisOdd h2b h2a) h3)).of_enc_eq
        fun u => by
          congr 1
          rcases u with ⟨⟨⟨⟨T, vals⟩, ⟨P, k⟩⟩, tbl⟩, r⟩
          have hbit : r.bits.getD 0 false = decide (r % 2 ≠ 0) := by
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
          simp only [Function.comp_apply]
          rw [hbit]
          by_cases h1' : rankFromVals T.evenRoles vals r < k <;>
          by_cases h2' : rankFromVals T.evenRoles vals r = k <;>
          by_cases h3' : r % 2 = 0 <;> simp [h1', h2', h3']
    exact (ComputableInPolyTime.mapWith hbody (((hT'.prod hV').prod (hP'.prod hk)).prod htbl)
      hroles').of_enc_eq fun _ => rfl
  have hsize : PolyBounded (fun p : (HornSROIQTBox × List ℕ) × (ℕ × ℕ) => (eIn p).length)
      (fun p => p.1.1.base.roles.length *
        (2 * (2 * (p.2.2 + 2) + 1 +
          p.2.2 * (2 * (2 * p.2.2 + 2 * ((encList encNat p.1.1.base.roles).length + 2) +
            2 * p.2.2 + 10) + 1)) + 1)) := by
    obtain ⟨c1, d1, h1⟩ :=
      ((ComputableInPolyTime.length_list encNat).comp hroles).polyBounded.exists_le
    obtain ⟨c2, d2, h2⟩ := hP.polyBounded.exists_le
    obtain ⟨c3, d3, h3⟩ := hroles.polyBounded_length.exists_le
    refine ⟨fun N => (c1 * (N + 1) ^ d1) *
      (2 * (2 * (c2 * (N + 1) ^ d2 + 2) + 1 +
        (c2 * (N + 1) ^ d2) *
          (2 * (2 * (c2 * (N + 1) ^ d2) + 2 * (c3 * (N + 1) ^ d3 + 2) +
            2 * (c2 * (N + 1) ^ d2) + 10) + 1)) + 1), by fun_prop, fun p => ?_⟩
    have hx1 := h1 p; have hx2 := h2 p; have hx3 := h3 p
    simp only [Function.comp_apply] at hx1 hx2 hx3
    dsimp only [eIn] at hx1 hx2 hx3 ⊢
    have hm1 : 2 * (2 * p.2.2 + 2 * ((encList encNat p.1.1.base.roles).length + 2) +
        2 * p.2.2 + 10) + 1 ≤
        2 * (2 * (c2 * ((encPair eL eR p).length + 1) ^ d2) +
          2 * (c3 * ((encPair eL eR p).length + 1) ^ d3 + 2) +
          2 * (c2 * ((encPair eL eR p).length + 1) ^ d2) + 10) + 1 := by omega
    have hm2 := Nat.mul_le_mul hx2 hm1
    exact Nat.mul_le_mul hx1 (by omega)
  exact (ComputableInPolyTime.foldlWith_spec ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hB) hinit hstep
    (invariant := fun p _ tbl =>
      tbl.length = p.1.1.base.roles.length ∧ ∀ A ∈ tbl, NFABounded p.1.1.base.roles p.2.2 A)
    (fun p => ⟨List.length_map _, fun A hA => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hA; exact capNFA_bounded _ _ _⟩)
    (fun p _ tbl k _ _ => ⟨List.length_map _, fun A hA => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hA
      split_ifs
      · exact capNFA_bounded _ _ _
      · exact buildEvenNFAP_bounded _ _ _ _ _ _
      · exact capNFA_bounded _ _ _
      · exact capNFA_bounded _ _ _⟩)
    hsize
    (fun p _ tbl _ ⟨hlen, hbnd⟩ => by
      have hlist_le : ∀ l : List RoleNFA, (∀ A ∈ l, NFABounded p.1.1.base.roles p.2.2 A) →
          (encList encRoleNFA l).length ≤
            l.length * (2 * (2 * (p.2.2 + 2) + 1 +
              p.2.2 * (2 * (2 * p.2.2 + 2 * ((encList encNat p.1.1.base.roles).length + 2) +
                2 * p.2.2 + 10) + 1)) + 1) := by
        intro l; induction l with
        | nil => intro _; simp [encList_nil]
        | cons A tl ih =>
          intro hall
          simp only [encList_cons, List.length_append, length_frame, List.length_cons]
          have hA := encRoleNFA_length_le_of_bounded (hall A List.mem_cons_self)
          have htl := ih fun B hB => hall B (List.mem_cons_of_mem _ hB)
          nlinarith
      rw [← hlen]; exact hlist_le tbl hbnd)).1

/-! ### Unfolding `HornSROIQTBox` from a Precomputed Role-NFA Table -/

/-- Unfold a single `HornALCHOIQAxiom` using a precomputed role-NFA table `tbl`. -/
@[expose]
def unfoldSROIQAxFromTable (roles : List ℕ) (tbl : List RoleNFA) (freshBase maxQ idx : ℕ) :
    HornALCHOIQAxiom → List HornALCHOIQAxiom
  | .exL r c d =>
    let A := lookupNFA roles tbl r
    [ .conj [c] (some (sroiqAuxC freshBase maxQ idx 1)),
      .conj [sroiqAuxC freshBase maxQ idx 0] (some d) ] ++
    A.edges.map fun e =>
      match e.2.1 with
      | none => .conj [sroiqAuxC freshBase maxQ idx e.2.2]
          (some (sroiqAuxC freshBase maxQ idx e.1))
      | some s => .exL s (sroiqAuxC freshBase maxQ idx e.2.2)
          (sroiqAuxC freshBase maxQ idx e.1)
  | ax => [ax]

/-- Unfold a `HornSROIQTBox` using a precomputed role-NFA table `tbl`. -/
@[expose]
def unfoldSROIQFromTable (T : HornSROIQTBox) (tbl : List RoleNFA) (freshBase : ℕ) :
    HornALCHOIQTBox :=
  let maxQ := T.base.roles.foldl (fun m r => max m (lookupNFA T.base.roles tbl r).numStates) 2
  let auxConcepts :=
    (List.range T.base.axioms.length).flatMap fun idx =>
      (List.range maxQ).map fun q => sroiqAuxC freshBase maxQ idx q
  let axioms :=
    (List.range T.base.axioms.length).flatMap fun idx =>
      match T.base.axioms[idx]? with
      | some ax => unfoldSROIQAxFromTable T.base.roles tbl freshBase maxQ idx ax
      | none => []
  { concepts := T.base.concepts ++ auxConcepts
    roles := T.base.roles
    inds := T.base.inds
    axioms := axioms }

theorem unfoldSROIQFromTable_eq {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ} {tbl : List RoleNFA}
    (htbl : ∀ r ∈ T.base.roles, lookupNFA T.base.roles tbl r = buildRoleNFAs T rank dir B r) :
    unfoldSROIQFromTable T tbl freshBase = unfoldSROIQ T rank dir B freshBase := by
  have hmax : T.base.roles.foldl (fun m r => max m (lookupNFA T.base.roles tbl r).numStates) 2 =
      sroiqMaxQ T rank dir B := by
    dsimp only [sroiqMaxQ_def]
    have hgen : ∀ (l : List ℕ) (m : ℕ), (∀ r ∈ l, lookupNFA T.base.roles tbl r =
        buildRoleNFAs T rank dir B r) →
        l.foldl (fun acc r => max acc (lookupNFA T.base.roles tbl r).numStates) m =
        l.foldl (fun acc r => max acc (buildRoleNFAs T rank dir B r).numStates) m := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons r tl ih =>
        intro m h
        simp only [List.foldl_cons, h r List.mem_cons_self]
        exact ih _ fun s hs => h s (List.mem_cons_of_mem _ hs)
    exact hgen T.base.roles 2 htbl
  dsimp only [unfoldSROIQFromTable, unfoldSROIQ_def]
  rw [hmax]
  congr 1
  refine List.flatMap_congr fun idx hidx => ?_
  have hlt : idx < T.base.axioms.length := List.mem_range.mp hidx
  simp only [List.getElem?_eq_getElem hlt]
  have haxMem : T.base.axioms[idx] ∈ T.base.axioms := List.getElem_mem hlt
  have hwfAx := hwf.1.2.2.2 _ haxMem
  cases hax : T.base.axioms[idx] with
  | exL r c d =>
    rw [hax] at hwfAx
    simp only [unfoldSROIQAxFromTable, unfoldSROIQAx_eq1, htbl r hwfAx.1]; rfl
  | _ => rfl

theorem poly_unfoldSROIQFromTable :
    ComputableInPolyTime
      (fun p : (HornSROIQTBox × List RoleNFA) × ℕ => unfoldSROIQFromTable p.1.1 p.1.2 p.2)
      (encPair (encPair encHornSROIQTBox (encList encRoleNFA)) encNat) encHornALCHOIQTBox := by
  unfold unfoldSROIQFromTable
  let eL := encPair encHornSROIQTBox (encList encRoleNFA)
  let eIn := encPair eL encNat
  have hT := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eL encNat)
  have htbl := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eL encNat)
  have hfb := ComputableInPolyTime.snd eL encNat
  have hroles := poly_alchoiq_roles.comp (poly_sroiq_base.comp hT)
  have haxs := poly_alchoiq_axioms.comp (poly_sroiq_base.comp hT)
  have hcs := poly_alchoiq_concepts.comp (poly_sroiq_base.comp hT)
  have hinds := poly_alchoiq_inds.comp (poly_sroiq_base.comp hT)
  have hmaxQ : ComputableInPolyTime
      (fun p : (HornSROIQTBox × List RoleNFA) × ℕ =>
        p.1.1.base.roles.foldl
          (fun m r => max m (lookupNFA p.1.1.base.roles p.1.2 r).numStates) 2) eIn encUnary := by
    have hstep : ComputableInPolyTime
        (fun q : ((List ℕ × List RoleNFA) × ℕ) × ℕ =>
          max q.1.2 (lookupNFA q.1.1.1 q.1.1.2 q.2).numStates)
        (encPair (encPair (encPair (encList encNat) (encList encRoleNFA)) encUnary) encNat)
        encUnary :=
      ComputableInPolyTime.unary_max.comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (poly_nfa_numStates.comp (poly_lookupNFA.comp
            (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
              (ComputableInPolyTime.snd _ _)))))
    have hbound : ∀ (p : (HornSROIQTBox × List RoleNFA) × ℕ) (r : ℕ),
        (lookupNFA p.1.1.base.roles p.1.2 r).numStates ≤ (encList encRoleNFA p.1.2).length + 2 := by
      intro p r
      dsimp only [lookupNFA_def]
      cases p.1.1.base.roles.idxOf? r with
      | none => simp [singleRoleNFA_def]
      | some i =>
        dsimp only
        by_cases hi : i < p.1.2.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          have hmem : p.1.2[i] ∈ p.1.2 := List.getElem_mem hi
          have hle : ∀ l : List RoleNFA, ∀ A ∈ l, A.numStates ≤ (encList encRoleNFA l).length := by
            intro l; induction l with
            | nil => intro _ h; cases h
            | cons B tl ih =>
              intro A hA
              simp only [encList_cons, List.length_append, length_frame]
              rcases List.mem_cons.mp hA with rfl | htl
              · have hlenA : A.numStates ≤ (encRoleNFA A).length := by
                  change A.numStates ≤ (encPair encUnary
                    (encList (encPair encUnary (encPair (encOption encNat) encUnary)))
                    (A.numStates, A.edges)).length
                  simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
                omega
              · have := ih A htl; omega
          have := hle p.1.2 _ hmem; omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            Option.getD_none]; simp [singleRoleNFA_def]
    exact (ComputableInPolyTime.foldlWith_spec
      (step := fun (p : List ℕ × List RoleNFA) (acc r : ℕ) =>
        max acc (lookupNFA p.1 p.2 r).numStates)
      (hroles.prod htbl) hroles
      (ComputableInPolyTime.const 2) hstep
      (invariant := fun p _ acc => acc ≤ (encList encRoleNFA p.1.2).length + 2)
      (fun _ => by omega)
      (fun p _ acc r _ hinv => max_le hinv (hbound p r))
      (size := fun p => (encList encRoleNFA p.1.2).length + 2)
      (by
        obtain ⟨c, d, hc⟩ := htbl.polyBounded_length.exists_le
        exact ⟨fun N => c * (N + 1) ^ d + 2, by fun_prop, fun p => by
          dsimp only; have := hc p; simp only [Function.comp_apply] at this; omega⟩)
      (fun p _ acc _ hinv => by
        rw [encUnary_apply, List.length_replicate]; exact hinv)).1
  have hauxC : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => sroiqAuxC q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encNat encUnary) encUnary) encUnary) encNat := by
    dsimp only [sroiqAuxC_def]
    let eA1 := encPair (encPair encNat encUnary) encUnary
    have hfb' := (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eA1 encUnary))
    have hmq' := poly_unary_to_binary.comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eA1 encUnary)))
    have hidx' := poly_unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eA1 encUnary))
    have hq' := poly_unary_to_binary.comp (ComputableInPolyTime.snd eA1 encUnary)
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hfb'
        (ComputableInPolyTime.binary_mul.comp (hidx'.prod hmq')))
      hq'
  have hauxConcepts : ComputableInPolyTime
      (fun p : (HornSROIQTBox × List RoleNFA) × ℕ =>
        (List.range p.1.1.base.axioms.length).flatMap fun idx =>
          (List.range (p.1.1.base.roles.foldl
            (fun m r => max m (lookupNFA p.1.1.base.roles p.1.2 r).numStates) 2)).map fun q =>
              sroiqAuxC p.2 (p.1.1.base.roles.foldl
                (fun m r => max m (lookupNFA p.1.1.base.roles p.1.2 r).numStates) 2) idx q)
      eIn (encList encNat) :=
    ComputableInPolyTime.flatMapWith
      (encP := encPair encNat encUnary) (encA := encUnary) (encB := encNat)
      (ComputableInPolyTime.mapWith hauxC ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp ((ComputableInPolyTime.snd _ _).comp
          (ComputableInPolyTime.fst _ _))))
      (hfb.prod hmaxQ)
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list _).comp haxs))
  have hunfoldAx : ComputableInPolyTime
      (fun q : ((List ℕ × List RoleNFA) × (ℕ × ℕ)) × (ℕ × HornALCHOIQAxiom) =>
        unfoldSROIQAxFromTable q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encPair (encPair (encPair (encList encNat) (encList encRoleNFA)) (encPair encNat encUnary))
        (encPair encUnary encHornALCHOIQAxiom))
      (encList encHornALCHOIQAxiom) := by
    let eQL := encPair (encPair (encList encNat) (encList encRoleNFA)) (encPair encNat encUnary)
    let eQR := encPair encUnary encHornALCHOIQAxiom
    let eQ := encPair eQL eQR
    have hrt := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eQL eQR)
    have hfm := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eQL eQR)
    have hidx := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd eQL eQR)
    have hax := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd eQL eQR)
    have h2 := ComputableInPolyTime.unary_beq (poly_axTag.comp hax) (ComputableInPolyTime.const 2)
    have hr := poly_axArg1.comp hax
    have hc := poly_axArg2.comp hax
    have hd := poly_axArg3.comp hax
    have hA := poly_lookupNFA.comp (hrt.prod hr)
    have hnilN := ComputableInPolyTime.const (encIn := eQ) (encOut := encList encNat) []
    have hnilA := ComputableInPolyTime.const (encIn := eQ)
      (encOut := encList encHornALCHOIQAxiom) []
    have hsing := (ComputableInPolyTime.cons encHornALCHOIQAxiom).comp (hax.prod hnilA)
    have hax1 := poly_ax_conj.comp
      (((ComputableInPolyTime.cons encNat).comp (hc.prod hnilN)).prod
        ((ComputableInPolyTime.optionSome encNat).comp
          (hauxC.comp ((hfm.prod hidx).prod (ComputableInPolyTime.const 1)))))
    have hax2 := poly_ax_conj.comp
      (((ComputableInPolyTime.cons encNat).comp
          ((hauxC.comp ((hfm.prod hidx).prod (ComputableInPolyTime.const 0))).prod hnilN)).prod
        ((ComputableInPolyTime.optionSome encNat).comp hd))
    have hhd := (ComputableInPolyTime.cons encHornALCHOIQAxiom).comp
      (hax1.prod ((ComputableInPolyTime.cons encHornALCHOIQAxiom).comp (hax2.prod hnilA)))
    let eE := encPair encUnary (encPair (encOption encNat) encUnary)
    have hmapEBody : ComputableInPolyTime
        (fun u : ((ℕ × ℕ) × ℕ) × (ℕ × Option ℕ × ℕ) =>
          match u.2.2.1 with
          | none => .conj [sroiqAuxC u.1.1.1 u.1.1.2 u.1.2 u.2.2.2]
              (some (sroiqAuxC u.1.1.1 u.1.1.2 u.1.2 u.2.1))
          | some s => .exL s (sroiqAuxC u.1.1.1 u.1.1.2 u.1.2 u.2.2.2)
              (sroiqAuxC u.1.1.1 u.1.1.2 u.1.2 u.2.1))
        (encPair (encPair (encPair encNat encUnary) encUnary) eE) encHornALCHOIQAxiom := by
      let eP := encPair (encPair encNat encUnary) encUnary
      let eU := encPair eP eE
      have hp := ComputableInPolyTime.fst eP eE
      have he := ComputableInPolyTime.snd eP eE
      have he1 := (ComputableInPolyTime.fst _ _).comp he
      have hel := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
      have he2 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
      have hc1 := hauxC.comp (hp.prod he1)
      have hc2 := hauxC.comp (hp.prod he2)
      have hnilU := ComputableInPolyTime.const (encIn := eU) (encOut := encList encNat) []
      have hnoneAx := poly_ax_conj.comp
        (((ComputableInPolyTime.cons encNat).comp (hc2.prod hnilU)).prod
          ((ComputableInPolyTime.optionSome encNat).comp hc1))
      have hsomeAx := poly_ax_exL.comp
        ((ComputableInPolyTime.optionGetDWithInput hel
          (ComputableInPolyTime.const (encOut := encNat) 0)).prod (hc2.prod hc1))
      exact (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hel)
        hsomeAx hnoneAx).of_enc_eq fun u => by
          congr 1; rcases u with ⟨⟨⟨fb, mq⟩, idx⟩, ⟨q1, lbl, q2⟩⟩; cases lbl <;> rfl
    have hmapE := ComputableInPolyTime.mapWith hmapEBody (hfm.prod hidx) (poly_nfa_edges.comp hA)
    have hexL := (ComputableInPolyTime.listAppend encHornALCHOIQAxiom).comp (hhd.prod hmapE)
    exact (ComputableInPolyTime.ite h2 hexL hsing).of_enc_eq fun q => by
      congr 1; rcases q with ⟨⟨⟨roles, tbl⟩, ⟨fb, mq⟩⟩, ⟨idx, ax⟩⟩
      cases ax <;> rfl
  have haxIdxBody : ComputableInPolyTime
      (fun u : (((List ℕ × List RoleNFA) × (ℕ × ℕ)) × List HornALCHOIQAxiom) × ℕ =>
        match u.1.2[u.2]? with
        | some ax => unfoldSROIQAxFromTable u.1.1.1.1 u.1.1.1.2 u.1.1.2.1 u.1.1.2.2 u.2 ax
        | none => [])
      (encPair (encPair (encPair (encPair (encList encNat) (encList encRoleNFA))
        (encPair encNat encUnary)) (encList encHornALCHOIQAxiom)) encUnary)
      (encList encHornALCHOIQAxiom) := by
    let ePar := encPair (encPair (encPair (encList encNat) (encList encRoleNFA))
      (encPair encNat encUnary)) (encList encHornALCHOIQAxiom)
    let eU := encPair ePar encUnary
    have h1 := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst ePar encUnary)
    have haxs' := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst ePar encUnary)
    have hidx := ComputableInPolyTime.snd ePar encUnary
    have hlt := poly_unary_lt' hidx ((ComputableInPolyTime.length_list _).comp haxs')
    have hax := ComputableInPolyTime.listGetDWithInput haxs' hidx (.conj [] none)
    have hres := hunfoldAx.comp (h1.prod (hidx.prod hax))
    exact (ComputableInPolyTime.ite hlt hres
      (ComputableInPolyTime.const (encIn := eU) (encOut := encList encHornALCHOIQAxiom)
        [])).of_enc_eq fun u => by
      congr 1
      rcases u with ⟨⟨⟨⟨roles, tbl⟩, ⟨fb, mq⟩⟩, axs⟩, idx⟩
      simp only [Function.comp_apply]
      by_cases hi : idx < axs.length
      · simp [hi, List.getD_eq_getElem?_getD]
      · simp [hi]
  have haxioms : ComputableInPolyTime
      (fun p : (HornSROIQTBox × List RoleNFA) × ℕ =>
        (List.range p.1.1.base.axioms.length).flatMap fun idx =>
          match p.1.1.base.axioms[idx]? with
          | some ax =>
              unfoldSROIQAxFromTable p.1.1.base.roles p.1.2 p.2
                (p.1.1.base.roles.foldl
                  (fun m r => max m (lookupNFA p.1.1.base.roles p.1.2 r).numStates) 2) idx ax
          | none => [])
      eIn (encList encHornALCHOIQAxiom) :=
    ComputableInPolyTime.flatMapWith haxIdxBody
      (((hroles.prod htbl).prod (hfb.prod hmaxQ)).prod haxs)
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list _).comp haxs))
  have hallC := (ComputableInPolyTime.listAppend encNat).comp (hcs.prod hauxConcepts)
  exact poly_alchoiq_mk.comp (hallC.prod (hroles.prod (hinds.prod haxioms)))

end Papers.arxiv_2203_09361
