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

public import Papers.arxiv_2208_12543.XSLPLogicMem
public import Papers.arxiv_2208_12543.PLTools
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic Characterization of `XSLP`: Logspace Building Blocks for `ForestFOMC sig → BinCSPTD`

Proves deterministic logspace computability of the structural checkers and graph/forest
constructors used in `forestFOMCToBinCSPTD`:
* `logSpace_sumElim`, `logSpace_natLtUnary`, `logSpace_iterIdx`;
* `parentStructIdx`, `depthInStructIdx`, `logSpace_checkValidStruct`, `logSpace_checkForestShaped`,
  `logSpace_checkGuidedValid`;
* `logSpace_uniqueVIdx`, `logSpace_uniqueV`, `logSpace_parents`, `logSpace_edges`,
  `logSpace_eqUnivAt`, `logSpace_holdsAt2`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Generic `ComputableInLogSpace` combinators -/

/-- Branch on a sum encoding `encSum encA encB` in deterministic logspace. -/
public theorem logSpace_sumElim {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encOut : γ ↪ List Bool} {f : α → γ} {g : β → γ}
    (hf : ComputableInLogSpace f encA encOut) (hg : ComputableInLogSpace g encB encOut) :
    ComputableInLogSpace (Sum.elim f g) (encSum encA encB) encOut := by
  have hisRight : ComputableInLogSpace (fun s : α ⊕ β => s.isRight) (encSum encA encB) encBool :=
    ComputableInLogSpace.of_take_one fun s => by cases s <;> rfl
  have hdropL : ComputableInLogSpace
      (fun x : {s : α ⊕ β // s.isRight = false} =>
        match x with
        | ⟨Sum.inl a, _⟩ => a
        | ⟨Sum.inr _, h⟩ => False.elim (by simp at h))
      ((Function.Embedding.subtype fun s : α ⊕ β => s.isRight = false).trans (encSum encA encB))
      encA :=
    ComputableInLogSpace.of_drop 1 fun ⟨s, hs⟩ => by
      cases s with
      | inl a => simp [encSum_inl]
      | inr b => simp at hs
  have hdropR : ComputableInLogSpace
      (fun x : {s : α ⊕ β // s.isRight = true} =>
        match x with
        | ⟨Sum.inl _, h⟩ => False.elim (by simp at h)
        | ⟨Sum.inr b, _⟩ => b)
      ((Function.Embedding.subtype fun s : α ⊕ β => s.isRight = true).trans (encSum encA encB))
      encB :=
    ComputableInLogSpace.of_drop 1 fun ⟨s, hs⟩ => by
      cases s with
      | inl a => simp at hs
      | inr b => simp [encSum_inr]
  have hR : ComputableInLogSpace ((Sum.elim f g) ∘ Subtype.val)
      ((Function.Embedding.subtype fun s : α ⊕ β => s.isRight = true).trans (encSum encA encB))
      encOut :=
    (hg.comp hdropR).congr_fun fun ⟨s, hs⟩ => by
      cases s with
      | inl a => simp at hs
      | inr b => rfl
  have hL : ComputableInLogSpace ((Sum.elim f g) ∘ Subtype.val)
      ((Function.Embedding.subtype fun s : α ⊕ β => s.isRight = false).trans (encSum encA encB))
      encOut :=
    (hf.comp hdropL).congr_fun fun ⟨s, hs⟩ => by
      cases s with
      | inl a => rfl
      | inr b => simp at hs
  exact (ComputableInLogSpace.ite_subtype hisRight hR hL).congr_fun fun s => by
    cases s <;> rfl

/-- Compare a binary natural number `<` a unary natural number in deterministic logspace. -/
public theorem logSpace_natLtUnary {α : Type} {encA : α ↪ List Bool}
    {fv fm : α → ℕ} (hfv : ComputableInLogSpace fv encA encNat)
    (hfm : ComputableInLogSpace fm encA encUnary) :
    ComputableInLogSpace (fun a => decide (fv a < fm a)) encA encBool := by
  have hmin := logSpace_minDepthLen hfv hfm
  refine (ComputableInLogSpace.unaryLt hmin hfm).congr_fun fun a => Bool.eq_iff_iff.2 ?_
  simp only [decide_eq_true_eq]
  omega

/-- Generic bounded index iteration in `ComputableInLogSpace`: iterating `step (a, ·)` (bounded by
`L a ≤ (encA a).length`) for `min m (L a)` steps from `min idx (L a)` runs in logspace. -/
public theorem logSpace_iterIdx {α : Type} {encA : α ↪ List Bool}
    {L : α → ℕ} {step : α × ℕ → ℕ}
    (hL : ComputableInLogSpace L encA encUnary)
    (hstep : ComputableInLogSpace step (encPair encA encUnary) encUnary)
    (hL_le : ∀ a, L a ≤ (encA a).length)
    (hstep_le : ∀ a i, i ≤ L a → step (a, i) ≤ L a) :
    ComputableInLogSpace
      (fun p : α × (ℕ × ℕ) => (fun j => step (p.1, j))^[min p.2.1 (L p.1)] (min p.2.2 (L p.1)))
      (encPair encA (encPair encUnary encUnary)) encUnary := by
  let A := α × (ℕ × ℕ)
  let encP0 : A ↪ List Bool := encPair encA (encPair encUnary encUnary)
  let encR := encPair encNat encNat
  let encP := encPair encR encP0
  have ha0 : ComputableInLogSpace (fun p : A => p.1) encP0 encA := ComputableInLogSpace.fst _ _
  have hL0 := hL.comp ha0
  have hm0 := ComputableInLogSpace.unaryMin
    ((ComputableInLogSpace.fst encUnary encUnary).comp (ComputableInLogSpace.snd encA _)) hL0
  have hi0 := ComputableInLogSpace.unaryMin
    ((ComputableInLogSpace.snd encUnary encUnary).comp (ComputableInLogSpace.snd encA _)) hL0
  have hL_le_P0 (a : A) : L a.1 ≤ (encP0 a).length := by
    have h1 := hL_le a.1
    have h2 : (encA a.1).length ≤ (encP0 a).length := by
      change (encA a.1).length ≤ (encPair encA (encPair encUnary encUnary) a).length
      rw [length_encPair]; omega
    omega
  have hlen_le_log {j N : ℕ} (hj : j ≤ N) : (encNat j).length ≤ Nat.log2 N + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact lt_of_le_of_lt hj Nat.lt_log2_self
  have hlog_add_le (x y : ℕ) : Nat.log2 (x + y) ≤ Nat.log2 x + Nat.log2 y + 1 := by
    rcases Nat.eq_zero_or_pos (x + y) with h0 | hpos
    · rw [h0]; simp
    · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').2 ?_)
      have hx : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
      have hy : y < 2 ^ (Nat.log2 y + 1) := Nat.lt_log2_self
      have h1 : 2 ^ (Nat.log2 x + 1) ≤ 2 ^ (Nat.log2 x + Nat.log2 y + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (Nat.log2 y + 1) ≤ 2 ^ (Nat.log2 x + Nat.log2 y + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (Nat.log2 x + Nat.log2 y + 1 + 1) =
          2 ^ (Nat.log2 x + Nat.log2 y + 1) + 2 ^ (Nat.log2 x + Nat.log2 y + 1) := by
        rw [pow_succ]; omega
      omega
  let init : A → ℕ × ℕ := fun a => (0, min a.2.2 (L a.1))
  have hinit_sp : ComputableInSpace init encP0 encR fun a => Nat.log2 (encP0 a).length := by
    have hlog := ComputableInLogSpace.pair
      (ComputableInLogSpace.const (encIn := encP0) (encMid := encNat) 0)
      (ComputableInLogSpace.unaryToBinary hi0)
    obtain ⟨t, c, htm⟩ := hlog
    refine ⟨t, c + 4, htm.mono (fun _ => le_rfl) fun a => by nlinarith, fun a => ?_⟩
    dsimp only [init, encR]
    simp only [length_encPair]
    have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
    have h1 := hlen_le_log ((Nat.min_le_right a.2.2 _).trans (hL_le_P0 a))
    nlinarith
  let T (p : (ℕ × ℕ) × A) : ℕ := (encR p.1).length + Nat.log2 (encP0 p.2).length
  have hlogP_le (p : (ℕ × ℕ) × A) : Nat.log2 (encP p).length + 1 ≤ 3 * (T p + 1) := by
    have h1 : (encP p).length = 2 * (encR p.1).length + 1 + (encP0 p.2).length := by simp [encP]
    rw [h1]
    have h2 := hlog_add_le (2 * (encR p.1).length + 1) (encP0 p.2).length
    have h3 : Nat.log2 (2 * (encR p.1).length + 1) ≤ 2 * (encR p.1).length + 1 :=
      Nat.log2_le_self _
    dsimp only [T]; omega
  let stepFn (p : (ℕ × ℕ) × A) : Option (ℕ × ℕ) :=
    if p.1.1 < min p.2.2.1 (L p.2.1) then
      some (p.1.1 + 1, step (p.2.1, min p.1.2 (L p.2.1)))
    else none
  have hstep_sp : ComputableInSpace stepFn encP (encOption encR) T := by
    have hr1 : ComputableInSpace (fun p : (ℕ × ℕ) × A => p.1.1) encP encNat T := by
      obtain ⟨t, c, htm⟩ := (ComputableInLogSpace.fst encNat encNat).comp
        (ComputableInLogSpace.fst encR encP0)
      refine ⟨t, 3 * c + 1, htm.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
      · have := hlogP_le p; nlinarith
      · have : (encNat p.1.1).length ≤ (encR p.1).length := by simp [encR]; omega
        dsimp only [T]; nlinarith
    have hlim : ComputableInSpace
        (fun p : (ℕ × ℕ) × A => min p.2.2.1 (L p.2.1)) encP encNat T := by
      obtain ⟨t, c, htm⟩ := (ComputableInLogSpace.unaryToBinary hm0).comp
        (ComputableInLogSpace.snd encR encP0)
      refine ⟨t, 3 * c + 1, htm.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
      · have := hlogP_le p; nlinarith
      · have h1 := hlen_le_log ((Nat.min_le_right p.2.2.1 _).trans (hL_le_P0 p.2))
        dsimp only [T]; nlinarith
    have hnxt : ComputableInSpace
        (fun p : (ℕ × ℕ) × A => step (p.2.1, min p.1.2 (L p.2.1))) encP encNat T := by
      have hmin_u : ComputableInLogSpace
          (fun p : (ℕ × ℕ) × A => min p.1.2 (L p.2.1)) encP encUnary :=
        logSpace_minDepthLen
          ((ComputableInLogSpace.snd encNat encNat).comp (ComputableInLogSpace.fst encR encP0))
          (hL0.comp (ComputableInLogSpace.snd encR encP0))
      have hst_ls : ComputableInLogSpace
          (fun p : (ℕ × ℕ) × A => step (p.2.1, min p.1.2 (L p.2.1))) encP encNat :=
        ComputableInLogSpace.unaryToBinary
          (hstep.comp (ComputableInLogSpace.pair
            (ha0.comp (ComputableInLogSpace.snd encR encP0)) hmin_u))
      obtain ⟨t, c, htm⟩ := hst_ls
      refine ⟨t, 3 * c + 1, htm.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
      · have := hlogP_le p; nlinarith
      · have hle := hstep_le p.2.1 (min p.1.2 (L p.2.1)) (Nat.min_le_right _ _)
        have h1 := hlen_le_log (hle.trans (hL_le_P0 p.2))
        dsimp only [T]; nlinarith
    have hlt := ComputableInSpace.budget_natLt hr1 hlim
    have hnext := ComputableInSpace.budget_optionSome
      (ComputableInSpace.budget_prod (ComputableInSpace.budget_natSucc hr1) hnxt)
    exact (ComputableInSpace.budget_ite hlt hnext (ComputableInSpace.budget_const none)).of_enc_eq
      fun p => by
        by_cases h : p.1.1 < min p.2.2.1 (L p.2.1)
        · simp only [stepFn, h, decide_true, ↓reduceIte, encR]
        · simp only [stepFn, h, decide_false, Bool.false_eq_true, ↓reduceIte, encR]
  let Inv (a : A) (m : ℕ) (r : ℕ × ℕ) : Prop :=
    r.1 ≤ min a.2.1 (L a.1) ∧
    m = min a.2.1 (L a.1) - r.1 ∧
    r.2 = (fun j => step (a.1, j))^[r.1] (min a.2.2 (L a.1)) ∧
    r.2 ≤ L a.1
  let B (a : A) : ℕ := 4 * Nat.log2 (encP0 a).length + 4
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := fun a : A =>
      (min a.2.1 (L a.1),
        (fun j => step (a.1, j))^[min a.2.1 (L a.1)] (min a.2.2 (L a.1))))
    Inv hinit_sp hstep_sp
    (fun a => ⟨min a.2.1 (L a.1), by
      dsimp only [Inv, init]
      exact ⟨Nat.zero_le _, by omega, rfl, Nat.min_le_right _ _⟩⟩)
    (fun a m r r' ⟨h1, h2, h3, h4⟩ hst => by
      dsimp only [stepFn] at hst
      split_ifs at hst with hlt
      injection hst with hr'
      subst hr'
      refine ⟨min a.2.1 (L a.1) - (r.1 + 1), by omega, by omega, rfl, ?_,
        hstep_le a.1 _ (Nat.min_le_right _ _)⟩
      dsimp only
      rw [Nat.min_eq_left h4, Function.iterate_succ_apply', h3])
    (fun a m r ⟨h1, _, h3, _⟩ hst => by
      dsimp only [stepFn] at hst
      split_ifs at hst with hlt
      have hreq : r.1 = min a.2.1 (L a.1) := by omega
      ext <;> simp [hreq, h3])
    (B := B)
    (fun a m r ⟨h1, _, _, h4⟩ => by
      dsimp only [T, B, encR]
      simp only [length_encPair]
      have hl1 := hlen_le_log ((h1.trans (Nat.min_le_right _ _)).trans (hL_le_P0 a))
      have hl2 := hlen_le_log (h4.trans (hL_le_P0 a))
      omega)
  have hres_nat : ComputableInLogSpace
      (fun a : A => (fun j => step (a.1, j))^[min a.2.1 (L a.1)] (min a.2.2 (L a.1)))
      encP0 encNat := by
    obtain ⟨t, c, htm, _⟩ := ComputableInSpace.snd' hloop
    exact ⟨t, 6 * c, htm.mono (fun _ => le_rfl) fun a => by dsimp only [B]; nlinarith⟩
  have hle : ∀ a : A,
      (fun j => step (a.1, j))^[min a.2.1 (L a.1)] (min a.2.2 (L a.1)) ≤ L a.1 := by
    intro a
    suffices ∀ k, (fun j => step (a.1, j))^[k] (min a.2.2 (L a.1)) ≤ L a.1 from this _
    intro k
    induction k with
    | zero => exact Nat.min_le_right _ _
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_le a.1 _ ih
  exact (logSpace_minDepthLen hres_nat hL0).congr_fun fun a => (Nat.min_eq_left (hle a)).symm

/-! ### Basic projections on `FinRelStruct`, `ForallGuidedSentence`, `ForestFOMCInstance` -/

public theorem logSpace_structUniv :
    ComputableInLogSpace (fun A : FinRelStruct => A.univ) encFinRelStruct (encList encNat) := by
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ :=
    ComputableInLogSpace.fst (encList encNat) (encList (encList (encList encNat)))
  exact ⟨fun A => t (A.univ, A.rels), c, k, Q, hfin, tm, fun A => htm (A.univ, A.rels)⟩

public theorem logSpace_structRels :
    ComputableInLogSpace (fun A : FinRelStruct => A.rels) encFinRelStruct
      (encList (encList (encList encNat))) := by
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ :=
    ComputableInLogSpace.snd (encList encNat) (encList (encList (encList encNat)))
  exact ⟨fun A => t (A.univ, A.rels), c, k, Q, hfin, tm, fun A => htm (A.univ, A.rels)⟩

public theorem logSpace_instStruct :
    ComputableInLogSpace (fun I : ForestFOMCInstance => I.struct)
      encForestFOMC encFinRelStruct := by
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ :=
    ComputableInLogSpace.fst encFinRelStruct encForallGuided
  exact ⟨fun I => t (I.struct, I.sentence), c, k, Q, hfin, tm, fun I => htm (I.struct, I.sentence)⟩

public theorem logSpace_instSent :
    ComputableInLogSpace (fun I : ForestFOMCInstance => I.sentence)
      encForestFOMC encForallGuided := by
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ :=
    ComputableInLogSpace.snd encFinRelStruct encForallGuided
  exact ⟨fun I => t (I.struct, I.sentence), c, k, Q, hfin, tm, fun I => htm (I.struct, I.sentence)⟩

public theorem logSpace_sentBlocks :
    ComputableInLogSpace (fun φ : ForallGuidedSentence => φ.blocks) encForallGuided encUnary := by
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ := ComputableInLogSpace.fst encUnary encQFFormula
  exact ⟨fun φ => t (φ.blocks, φ.matrix), c, k, Q, hfin, tm, fun φ => htm (φ.blocks, φ.matrix)⟩

public theorem logSpace_sentToks :
    ComputableInLogSpace (fun φ : ForallGuidedSentence => φ.matrix.toTokens)
      encForallGuided (encList encQFToken) := by
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ := ComputableInLogSpace.snd encUnary encQFFormula
  exact ⟨fun φ => t (φ.blocks, φ.matrix), c, k, Q, hfin, tm, fun φ => htm (φ.blocks, φ.matrix)⟩

private theorem logSpace_getD {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {fl : α → List β} {fi : α → ℕ}
    (hfl : ComputableInLogSpace fl encA (encList encB))
    (hfi : ComputableInLogSpace fi encA encUnary) (d : β) :
    ComputableInLogSpace (fun a => (fl a).getD (fi a) d) encA encB :=
  ((ComputableInLogSpace.optionGetD d).comp
    ((ComputableInLogSpace.getElem? encB).comp (ComputableInLogSpace.pair hfl hfi))).congr_fun
    fun a => by simp [List.getD_eq_getElem?_getD]

/-! ### Index-based parent and depth in `FinRelStruct` -/

/-- Index-based parent step in `A.univ` via relation `0` (`pr`). Returns `min i A.univ.length`
when no parent exists, so always `≤ A.univ.length`. -/
@[expose] public def parentStructIdx (A : FinRelStruct) (i : ℕ) : ℕ :=
  ((List.range A.univ.length).filter fun j =>
    decide ([A.univ.getD j 0, A.univ.getD i 0] ∈ A.rels.getD 0 [])).headD (min i A.univ.length)

public theorem parentStructIdx_eq (A : FinRelStruct) (i : ℕ) :
    parentStructIdx A i = (
  ((List.range A.univ.length).filter fun j =>
    decide ([A.univ.getD j 0, A.univ.getD i 0] ∈ A.rels.getD 0 [])).headD (min i A.univ.length)
    ) := rfl

private theorem parentStructIdx_le (A : FinRelStruct) (i : ℕ) :
    parentStructIdx A i ≤ A.univ.length := by
  unfold parentStructIdx
  set flt := (List.range A.univ.length).filter fun j =>
    decide ([A.univ.getD j 0, A.univ.getD i 0] ∈ A.rels.getD 0 [])
  cases h : flt with
  | nil => exact Nat.min_le_right _ _
  | cons hd tl =>
    have hmem : hd ∈ flt := by rw [h]; exact List.mem_cons_self
    simp only [flt, List.mem_filter, List.mem_range] at hmem
    exact Nat.le_of_lt hmem.1

private theorem find?_eq_filter_headD_nat (p : ℕ → Bool) (d : ℕ) :
    ∀ l : List ℕ, (l.find? p).getD d = (l.filter p).headD d
  | [] => rfl
  | x :: xs => by
    simp only [List.find?_cons, List.filter_cons]
    cases p x
    · exact find?_eq_filter_headD_nat p d xs
    · rfl

/-- For ANY `FinRelStruct` `A` and `i < A.univ.length`, iterating `parentStructIdx A` tracks
`parentInStruct A` exactly. -/
public theorem iterParentStructIdx_valid (A : FinRelStruct) {i : ℕ} (hi : i < A.univ.length) :
    ∀ m, (parentStructIdx A)^[m] i < A.univ.length ∧
      A.univ.getD ((parentStructIdx A)^[m] i) 0 =
        (parentInStruct A)^[m] (A.univ.getD i 0) := by
  have hstep : ∀ {j : ℕ}, j < A.univ.length →
      parentStructIdx A j < A.univ.length ∧
      A.univ.getD (parentStructIdx A j) 0 = parentInStruct A (A.univ.getD j 0) := by
    intro j hj
    set u := A.univ.getD j 0
    set P : ℕ → Bool := fun x => decide ([x, u] ∈ A.rels.getD 0 [])
    set flt := (List.range A.univ.length).filter fun r => P (A.univ.getD r 0)
    have hpi : parentStructIdx A j = flt.headD j := by
      unfold parentStructIdx; rw [Nat.min_eq_left (Nat.le_of_lt hj)]
    rw [hpi]
    cases hf : A.univ.find? P with
    | none =>
      have hnil : flt = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        rw [List.mem_range] at hr
        have hmem : A.univ.getD r 0 ∈ A.univ := by
          rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
        exact List.find?_eq_none.1 hf _ hmem
      rw [hnil]
      refine ⟨hj, ?_⟩
      simp only [parentInStruct_eq]; rw [hf]; rfl
    | some p =>
      obtain ⟨hPp, r, hr, hget, hbef⟩ := List.find?_eq_some_iff_getElem.1 hf
      have hflt_head : ∃ tl, flt = r :: tl := by
        have hrmem : r ∈ flt := by
          simp only [flt, List.mem_filter, List.mem_range]
          exact ⟨hr, by rw [List.getD_eq_getElem _ _ hr, hget]; exact hPp⟩
        cases hfl : flt with
        | nil => rw [hfl] at hrmem; exact False.elim (List.not_mem_nil hrmem)
        | cons hd tl =>
          have hhd := List.mem_filter.1 (hfl ▸ List.mem_cons_self)
          rw [List.mem_range] at hhd
          have hhd_le : hd ≤ r := by
            by_contra hgt
            have hsub : ∀ l : List ℕ, l.Pairwise (· < ·) → ∀ a b, a ∈ l →
                (l.filter fun x => P (A.univ.getD x 0)).head? = some b →
                P (A.univ.getD a 0) = true → b ≤ a := by
              intro l hpw; induction l with
              | nil => intro _ _ h; exact False.elim (List.not_mem_nil h)
              | cons x xs ih =>
                rw [List.pairwise_cons] at hpw
                intro a b ha hb hPa
                simp only [List.filter_cons] at hb
                cases hPx : P (A.univ.getD x 0)
                · simp only [hPx, Bool.false_eq_true, ↓reduceIte] at hb
                  rcases List.mem_cons.1 ha with rfl | haxs
                  · rw [hPx] at hPa; exact absurd hPa (by decide)
                  · exact ih hpw.2 a b haxs hb hPa
                · simp only [hPx, ↓reduceIte, List.head?_cons, Option.some.injEq] at hb
                  subst hb
                  rcases List.mem_cons.1 ha with rfl | haxs
                  · exact le_rfl
                  · exact Nat.le_of_lt (hpw.1 a haxs)
            have hle := hsub (List.range A.univ.length) List.pairwise_lt_range r hd
              (List.mem_range.2 hr) (by change flt.head? = some hd; rw [hfl]; rfl)
              (by rw [List.getD_eq_getElem _ _ hr, hget]; exact hPp)
            omega
          have hr_le : r ≤ hd := by
            by_contra hlt
            have hlt' : hd < r := by omega
            have hb := hbef hd hlt'
            have hP_hd := hhd.2
            rw [List.getD_eq_getElem _ _ hhd.1] at hP_hd
            rw [hP_hd] at hb; simp at hb
          have heq : hd = r := by omega
          subst heq; exact ⟨tl, rfl⟩
      obtain ⟨tl, hfl⟩ := hflt_head
      rw [hfl]
      refine ⟨hr, ?_⟩
      simp only [List.headD_cons, List.getD_eq_getElem _ _ hr, hget]
      simp only [parentInStruct_eq]
      rw [hf]
  intro m
  induction m with
  | zero => exact ⟨hi, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hstep h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h4, h2]
    exact ⟨h3, rfl⟩

/-- Index-based depth in `A.univ` (matches `depthInStruct A (A.univ.getD i 0)` for `i < |U|`). -/
@[expose] public def depthInStructIdx (A : FinRelStruct) (i : ℕ) : ℕ :=
  ((List.range A.univ.length).filter fun m =>
    decide ([A.univ.getD ((parentStructIdx A)^[min m A.univ.length] (min i A.univ.length)) 0] ∈
      A.rels.getD 1 [])).headD A.univ.length

public theorem depthInStructIdx_unfold_eq (A : FinRelStruct) (i : ℕ) :
    depthInStructIdx A i = (
  ((List.range A.univ.length).filter fun m =>
    decide ([A.univ.getD ((parentStructIdx A)^[min m A.univ.length] (min i A.univ.length)) 0] ∈
      A.rels.getD 1 [])).headD A.univ.length
    ) := rfl

public theorem depthInStructIdx_eq (A : FinRelStruct) {i : ℕ} (hi : i < A.univ.length) :
    depthInStructIdx A i = depthInStruct A (A.univ.getD i 0) := by
  unfold depthInStructIdx; simp only [depthInStruct_eq]
  have h1 := find?_eq_filter_headD_nat
    (fun m => decide ([(parentInStruct A)^[m] (A.univ.getD i 0)] ∈ A.rels.getD 1 []))
    A.univ.length (List.range A.univ.length)
  have hmatch :
      (match (List.range A.univ.length).find?
          (fun m => decide ([(parentInStruct A)^[m] (A.univ.getD i 0)] ∈ A.rels.getD 1 [])) with
        | some m => m | none => A.univ.length) =
      ((List.range A.univ.length).filter fun m =>
        decide ([(parentInStruct A)^[m] (A.univ.getD i 0)] ∈ A.rels.getD 1 [])).headD
        A.univ.length := by
    cases hf : (List.range A.univ.length).find? _ with
    | none => rw [hf] at h1; exact h1
    | some m => rw [hf] at h1; exact h1
  refine Eq.trans ?_ hmatch.symm
  congr 1
  refine List.filter_congr fun m hm => ?_
  rw [List.mem_range] at hm
  rw [Nat.min_eq_left (Nat.le_of_lt hm), Nat.min_eq_left (Nat.le_of_lt hi),
    (iterParentStructIdx_valid A hi m).2]

public theorem logSpace_parentStructIdx :
    ComputableInLogSpace (fun p : FinRelStruct × ℕ => parentStructIdx p.1 p.2)
      (encPair encFinRelStruct encUnary) encUnary := by
  let encA := encPair encFinRelStruct encUnary
  have hA := ComputableInLogSpace.fst encFinRelStruct encUnary
  have hi := ComputableInLogSpace.snd encFinRelStruct encUnary
  have hU := logSpace_structUniv.comp hA
  have hn := ComputableInLogSpace.listLength.comp hU
  have hR0 := logSpace_getD (logSpace_structRels.comp hA)
    (ComputableInLogSpace.const (encMid := encUnary) 0) []
  have hrange : ComputableInLogSpace (fun p : FinRelStruct × ℕ => List.range p.1.univ.length)
      encA (encList encUnary) :=
    (ComputableInLogSpace.mapRangeUnary hn (ComputableInLogSpace.fst encUnary encA)).congr_fun
      fun _ => (List.map_id _).symm
  have hpred : ComputableInLogSpace
      (fun q : (FinRelStruct × ℕ) × ℕ =>
        decide ([q.1.1.univ.getD q.2 0, q.1.1.univ.getD q.1.2 0] ∈ q.1.1.rels.getD 0 []))
      (encPair encA encUnary) encBool := by
    have hqP := ComputableInLogSpace.fst encA encUnary
    have hqj := ComputableInLogSpace.snd encA encUnary
    have hqU := hU.comp hqP
    have hqR0 := hR0.comp hqP
    have hqi := hi.comp hqP
    have hvj := logSpace_getD hqU hqj 0
    have hvi := logSpace_getD hqU hqi 0
    have htup := ComputableInLogSpace.listCons hvj
      (ComputableInLogSpace.listSingleton.comp hvi)
    exact (ComputableInLogSpace.listMem hqR0 htup).congr_fun fun _ =>
      Bool.eq_iff_iff.2 (by simp)
  have hfilt := ComputableInLogSpace.listFilter hrange hpred
  have hmin := ComputableInLogSpace.unaryMin hi hn
  have hhead := ComputableInLogSpace.ite (logSpace_listIsEmpty.comp hfilt) hmin
    ((ComputableInLogSpace.listHeadD (encOut := encUnary) 0).comp hfilt)
  refine hhead.congr_fun fun ⟨A, i⟩ => ?_
  unfold parentStructIdx
  dsimp only [Function.comp_apply]
  have hhd (l : List ℕ) (d : ℕ) : l.headD d = if l.isEmpty then d else l.headD 0 := by
    cases l <;> rfl
  exact hhd _ _

public theorem logSpace_iterParentStructIdx :
    ComputableInLogSpace
      (fun p : FinRelStruct × (ℕ × ℕ) =>
        (parentStructIdx p.1)^[min p.2.1 p.1.univ.length] (min p.2.2 p.1.univ.length))
      (encPair encFinRelStruct (encPair encUnary encUnary)) encUnary := by
  have hL : ComputableInLogSpace (fun A : FinRelStruct => A.univ.length)
      encFinRelStruct encUnary :=
    ComputableInLogSpace.listLength.comp logSpace_structUniv
  have hL_le : ∀ A : FinRelStruct, A.univ.length ≤ (encFinRelStruct A).length := fun A => by
    have h1 : ∀ l : List ℕ, l.length ≤ (encList encNat l).length := fun l => by
      induction l with
      | nil => simp [encList]
      | cons x xs ih => rw [encList_cons, List.length_append, length_frame]; simp; omega
    have h2 := h1 A.univ
    have h3 : (encList encNat A.univ).length ≤ (encFinRelStruct A).length := by
      simp [encFinRelStruct_eq]; omega
    omega
  exact logSpace_iterIdx hL logSpace_parentStructIdx hL_le fun A i _ => parentStructIdx_le A i

public theorem logSpace_depthInStructIdx :
    ComputableInLogSpace (fun p : FinRelStruct × ℕ => depthInStructIdx p.1 p.2)
      (encPair encFinRelStruct encUnary) encUnary := by
  let encA := encPair encFinRelStruct encUnary
  have hA := ComputableInLogSpace.fst encFinRelStruct encUnary
  have hi := ComputableInLogSpace.snd encFinRelStruct encUnary
  have hU := logSpace_structUniv.comp hA
  have hn := ComputableInLogSpace.listLength.comp hU
  have hR1 := logSpace_getD (logSpace_structRels.comp hA)
    (ComputableInLogSpace.const (encMid := encUnary) 1) []
  have hrange : ComputableInLogSpace (fun p : FinRelStruct × ℕ => List.range p.1.univ.length)
      encA (encList encUnary) :=
    (ComputableInLogSpace.mapRangeUnary hn (ComputableInLogSpace.fst encUnary encA)).congr_fun
      fun _ => (List.map_id _).symm
  have hpred : ComputableInLogSpace
      (fun q : (FinRelStruct × ℕ) × ℕ =>
        decide ([q.1.1.univ.getD
          ((parentStructIdx q.1.1)^[min q.2 q.1.1.univ.length] (min q.1.2 q.1.1.univ.length)) 0] ∈
          q.1.1.rels.getD 1 []))
      (encPair encA encUnary) encBool := by
    have hqP := ComputableInLogSpace.fst encA encUnary
    have hqm := ComputableInLogSpace.snd encA encUnary
    have hqA := hA.comp hqP
    have hqi := hi.comp hqP
    have hiter := logSpace_iterParentStructIdx.comp
      (ComputableInLogSpace.pair hqA (ComputableInLogSpace.pair hqm hqi))
    have hv := logSpace_getD (hU.comp hqP) hiter 0
    exact (ComputableInLogSpace.listMem (hR1.comp hqP)
      (ComputableInLogSpace.listSingleton.comp hv)).congr_fun fun _ =>
      Bool.eq_iff_iff.2 (by simp)
  have hfilt := ComputableInLogSpace.listFilter hrange hpred
  have hhead := ComputableInLogSpace.ite (logSpace_listIsEmpty.comp hfilt) hn
    ((ComputableInLogSpace.listHeadD (encOut := encUnary) 0).comp hfilt)
  refine hhead.congr_fun fun ⟨A, i⟩ => ?_
  unfold depthInStructIdx
  dsimp only [Function.comp_apply]
  have hhd (l : List ℕ) (d : ℕ) : l.headD d = if l.isEmpty then d else l.headD 0 := by
    cases l <;> rfl
  exact hhd _ _

/-! ### Logspace checkers `checkValidStruct`, `checkForestShaped`, `checkGuidedValid` -/

public theorem logSpace_checkValidStruct (sig : RelSig) :
    ComputableInLogSpace (checkValidStruct sig) encFinRelStruct encBool := by
  have hU := logSpace_structUniv
  have hR := logSpace_structRels
  have hlenEq := ComputableInLogSpace.unaryEq
    (ComputableInLogSpace.listLength.comp hR)
    (ComputableInLogSpace.const (encMid := encUnary) sig.length)
  have hrelCheck : ComputableInLogSpace
      (fun p : ℕ × FinRelStruct =>
        (p.2.rels.getD p.1 []).all fun tup =>
          (tup.length == sig.getD p.1 0) && tup.all fun x => decide (x ∈ p.2.univ))
      (encPair encUnary encFinRelStruct) encBool := by
    let encP := encPair encUnary encFinRelStruct
    have hr := ComputableInLogSpace.fst encUnary encFinRelStruct
    have hA := ComputableInLogSpace.snd encUnary encFinRelStruct
    have hRr := logSpace_getD (hR.comp hA) hr []
    have htupPred : ComputableInLogSpace
        (fun q : (ℕ × FinRelStruct) × List ℕ =>
          (q.2.length == sig.getD q.1.1 0) && q.2.all fun x => decide (x ∈ q.1.2.univ))
        (encPair encP (encList encNat)) encBool := by
      have hqP := ComputableInLogSpace.fst encP (encList encNat)
      have hqtup := ComputableInLogSpace.snd encP (encList encNat)
      have hqr := hr.comp hqP
      have hqU := (hU.comp hA).comp hqP
      have hsigR : ComputableInLogSpace (fun q : (ℕ × FinRelStruct) × List ℕ => sig.getD q.1.1 0)
          (encPair encP (encList encNat)) encUnary := by
        have hbm := (ComputableInLogSpace.unaryBoundedMap (encOut := encUnary) sig.length
          (fun r => sig.getD r 0)).comp hqr
        refine hbm.congr_fun fun q => ?_
        dsimp only [Function.comp_apply]
        by_cases h : q.1.1 < sig.length
        · rw [Nat.min_eq_left (Nat.le_of_lt h)]
        · rw [Nat.min_eq_right (Nat.le_of_not_lt h), List.getD_eq_default sig 0 le_rfl,
            List.getD_eq_default sig 0 (Nat.le_of_not_lt h)]
      have hlenT := ComputableInLogSpace.unaryEq
        (ComputableInLogSpace.listLength.comp hqtup) hsigR
      have hmemAll := ComputableInLogSpace.listAll hqtup
        (ComputableInLogSpace.listMem
          (hqU.comp (ComputableInLogSpace.fst (encPair encP (encList encNat)) encNat))
          (ComputableInLogSpace.snd (encPair encP (encList encNat)) encNat))
      refine (logSpace_boolAnd hlenT hmemAll).congr_fun fun q => Bool.eq_iff_iff.2 (by simp)
    exact ComputableInLogSpace.listAll hRr htupPred
  have hallR := ComputableInLogSpace.allRangeUnary
    (ComputableInLogSpace.const (encMid := encUnary) sig.length) hrelCheck
  refine (logSpace_boolAnd hlenEq hallR).congr_fun fun A => ?_
  simp only [checkValidStruct_eq]
  exact Bool.eq_iff_iff.2 (by simp)

public theorem logSpace_checkForestShaped (sig : RelSig) :
    ComputableInLogSpace (checkForestShaped sig) encFinRelStruct encBool := by
  have hU := logSpace_structUniv
  have hn := ComputableInLogSpace.listLength.comp hU
  have hR0 := logSpace_getD logSpace_structRels
    (ComputableInLogSpace.const (encMid := encUnary) 0) []
  have hR1 := logSpace_getD logSpace_structRels
    (ComputableInLogSpace.const (encMid := encUnary) 1) []
  have hvertCheck : ComputableInLogSpace
      (fun p : ℕ × FinRelStruct =>
        let A := p.2
        let u := A.univ.getD p.1 0
        let isRt := decide ([u] ∈ A.rels.getD 1 [])
        let pars := A.univ.filter fun q => decide ([q, u] ∈ A.rels.getD 0 [])
        (if isRt then pars.isEmpty
         else !pars.isEmpty && pars.all fun p' => p' == pars.getD 0 0) &&
        (List.range A.univ.length).any fun m =>
          decide ([A.univ.getD ((parentStructIdx A)^[min m A.univ.length]
            (min p.1 A.univ.length)) 0] ∈ A.rels.getD 1 []))
      (encPair encUnary encFinRelStruct) encBool := by
    let encP := encPair encUnary encFinRelStruct
    have hi := ComputableInLogSpace.fst encUnary encFinRelStruct
    have hA := ComputableInLogSpace.snd encUnary encFinRelStruct
    have hPU := hU.comp hA
    have hPR0 := hR0.comp hA
    have hPR1 := hR1.comp hA
    have hu := logSpace_getD hPU hi 0
    have hisRt : ComputableInLogSpace
        (fun p : ℕ × FinRelStruct => decide ([p.2.univ.getD p.1 0] ∈ p.2.rels.getD 1 []))
        encP encBool :=
      (ComputableInLogSpace.listMem hPR1
        (ComputableInLogSpace.listSingleton.comp hu)).congr_fun fun _ =>
        Bool.eq_iff_iff.2 (by simp)
    have hpars : ComputableInLogSpace
        (fun p : ℕ × FinRelStruct =>
          p.2.univ.filter fun q => decide ([q, p.2.univ.getD p.1 0] ∈ p.2.rels.getD 0 []))
        encP (encList encNat) := by
      have hpred : ComputableInLogSpace
          (fun q : (ℕ × FinRelStruct) × ℕ =>
            decide ([q.2, q.1.2.univ.getD q.1.1 0] ∈ q.1.2.rels.getD 0 []))
          (encPair encP encNat) encBool :=
        (ComputableInLogSpace.listMem
          (hPR0.comp (ComputableInLogSpace.fst encP encNat))
          (ComputableInLogSpace.listCons (ComputableInLogSpace.snd encP encNat)
            (ComputableInLogSpace.listSingleton.comp
              (hu.comp (ComputableInLogSpace.fst encP encNat))))).congr_fun fun _ =>
          Bool.eq_iff_iff.2 (by simp)
      exact ComputableInLogSpace.listFilter hPU hpred
    have hpEmpty := logSpace_listIsEmpty.comp hpars
    have hp0 := logSpace_getD hpars (ComputableInLogSpace.const (encMid := encUnary) 0) 0
    have hpAllEq : ComputableInLogSpace
        (fun p : ℕ × FinRelStruct =>
          let pars := p.2.univ.filter fun q =>
            decide ([q, p.2.univ.getD p.1 0] ∈ p.2.rels.getD 0 [])
          pars.all fun p' => p' == pars.getD 0 0)
        encP encBool := by
      have hpred : ComputableInLogSpace
          (fun q : (ℕ × FinRelStruct) × ℕ =>
            q.2 == (q.1.2.univ.filter fun r =>
              decide ([r, q.1.2.univ.getD q.1.1 0] ∈ q.1.2.rels.getD 0 [])).getD 0 0)
          (encPair encP encNat) encBool :=
        (ComputableInLogSpace.equal (ComputableInLogSpace.snd encP encNat)
          (hp0.comp (ComputableInLogSpace.fst encP encNat))).congr_fun fun q =>
          Bool.eq_iff_iff.2 (by simp)
      exact ComputableInLogSpace.listAll hpars hpred
    have hloc := ComputableInLogSpace.ite hisRt hpEmpty
      (logSpace_boolAnd (logSpace_boolNot hpEmpty) hpAllEq)
    have hreach : ComputableInLogSpace
        (fun p : ℕ × FinRelStruct =>
          (List.range p.2.univ.length).any fun m =>
            decide ([p.2.univ.getD ((parentStructIdx p.2)^[min m p.2.univ.length]
              (min p.1 p.2.univ.length)) 0] ∈ p.2.rels.getD 1 []))
        encP encBool := by
      have hbody : ComputableInLogSpace
          (fun q : ℕ × (ℕ × FinRelStruct) =>
            decide ([q.2.2.univ.getD ((parentStructIdx q.2.2)^[min q.1 q.2.2.univ.length]
              (min q.2.1 q.2.2.univ.length)) 0] ∈ q.2.2.rels.getD 1 []))
          (encPair encUnary encP) encBool := by
        have hm := ComputableInLogSpace.fst encUnary encP
        have hqP := ComputableInLogSpace.snd encUnary encP
        have hqA := hA.comp hqP
        have hqi := hi.comp hqP
        have hiter := logSpace_iterParentStructIdx.comp
          (ComputableInLogSpace.pair hqA (ComputableInLogSpace.pair hm hqi))
        have hv := logSpace_getD (hPU.comp hqP) hiter 0
        exact (ComputableInLogSpace.listMem (hPR1.comp hqP)
          (ComputableInLogSpace.listSingleton.comp hv)).congr_fun fun _ =>
          Bool.eq_iff_iff.2 (by simp)
      exact ComputableInLogSpace.anyRangeUnary (hn.comp hA) hbody
    exact logSpace_boolAnd hloc hreach
  have hallV := ComputableInLogSpace.allRangeUnary hn hvertCheck
  refine (logSpace_boolAnd (logSpace_checkValidStruct sig) hallV).congr_fun fun A => ?_
  simp only [checkForestShaped_eq]
  refine congrArg (checkValidStruct sig A && ·) (Bool.eq_iff_iff.2 ?_)
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h i hi
    have hu : A.univ.getD i 0 ∈ A.univ := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    obtain ⟨h1, m, hm, h2⟩ := h _ hu
    refine ⟨h1, m, hm, ?_⟩
    change i < A.univ.length at hi
    rw [Nat.min_eq_left (Nat.le_of_lt hm), Nat.min_eq_left (Nat.le_of_lt hi),
      (iterParentStructIdx_valid A hi m).2]
    exact h2
  · intro h u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨h1, m, hm, h2⟩ := h i hi
    rw [List.getD_eq_getElem _ _ hi] at h1
    refine ⟨h1, m, hm, ?_⟩
    change i < A.univ.length at hi
    rw [Nat.min_eq_left (Nat.le_of_lt hm), Nat.min_eq_left (Nat.le_of_lt hi),
      (iterParentStructIdx_valid A hi m).2, List.getD_eq_getElem _ _ hi] at h2
    exact h2

public theorem logSpace_checkGuidedValid (sig : RelSig) :
    ComputableInLogSpace (checkGuidedValid sig) encForallGuided encBool := by
  have hk := logSpace_sentBlocks
  have h2k := ComputableInLogSpace.unaryMulConst 2 hk
  have htoks := logSpace_sentToks
  have hpred : ComputableInLogSpace
      (fun p : ForallGuidedSentence × QFToken =>
        match p.2 with
        | Sum.inl _ => true
        | Sum.inr (Sum.inl (x, y)) => decide (x < 2 * p.1.blocks) && decide (y < 2 * p.1.blocks)
        | Sum.inr (Sum.inr (r, xs)) =>
          decide (r < sig.length) && (xs.length == sig.getD r 0) &&
            xs.all fun v => decide (v < 2 * p.1.blocks))
      (encPair encForallGuided encQFToken) encBool := by
    have hisEq : ComputableInLogSpace
        (fun tok : QFToken => match tok with | Sum.inr (Sum.inl _) => true | _ => false)
        encQFToken encBool :=
      (logSpace_sumElim (ComputableInLogSpace.const false)
        (logSpace_sumElim (ComputableInLogSpace.const true)
          (ComputableInLogSpace.const false))).congr_fun fun tok => by
        cases tok with | inl _ => rfl | inr s => cases s <;> rfl
    have hisRel : ComputableInLogSpace
        (fun tok : QFToken => match tok with | Sum.inr (Sum.inr _) => true | _ => false)
        encQFToken encBool :=
      (logSpace_sumElim (ComputableInLogSpace.const false)
        (logSpace_sumElim (ComputableInLogSpace.const false)
          (ComputableInLogSpace.const true))).congr_fun fun tok => by
        cases tok with | inl _ => rfl | inr s => cases s <;> rfl
    have hgetEq : ComputableInLogSpace
        (fun tok : QFToken => match tok with | Sum.inr (Sum.inl xy) => xy | _ => (0, 0))
        encQFToken (encPair encNat encNat) :=
      (logSpace_sumElim (ComputableInLogSpace.const (0, 0))
        (logSpace_sumElim ComputableInLogSpace.id
          (ComputableInLogSpace.const (0, 0)))).congr_fun fun tok => by
        cases tok with | inl _ => rfl | inr s => cases s <;> rfl
    have hgetRel : ComputableInLogSpace
        (fun tok : QFToken => match tok with | Sum.inr (Sum.inr rxs) => rxs | _ => (0, []))
        encQFToken (encPair encNat (encList encNat)) :=
      (logSpace_sumElim (ComputableInLogSpace.const (0, []))
        (logSpace_sumElim (ComputableInLogSpace.const (0, []))
          ComputableInLogSpace.id)).congr_fun fun tok => by
        cases tok with | inl _ => rfl | inr s => cases s <;> rfl
    have hp1 := ComputableInLogSpace.fst encForallGuided encQFToken
    have hp2 := ComputableInLogSpace.snd encForallGuided encQFToken
    have hp2k : ComputableInLogSpace (fun p : ForallGuidedSentence × QFToken => 2 * p.1.blocks)
        (encPair encForallGuided encQFToken) encUnary :=
      (h2k.comp hp1).congr_fun fun p => by simp [Function.comp_apply]; ring
    have heqPair := hgetEq.comp hp2
    have heqOk := logSpace_boolAnd
      (logSpace_natLtUnary ((ComputableInLogSpace.fst encNat encNat).comp heqPair) hp2k)
      (logSpace_natLtUnary ((ComputableInLogSpace.snd encNat encNat).comp heqPair) hp2k)
    have hrelPair := hgetRel.comp hp2
    have hr := (ComputableInLogSpace.fst encNat (encList encNat)).comp hrelPair
    have hxs := (ComputableInLogSpace.snd encNat (encList encNat)).comp hrelPair
    have hrLt := logSpace_natLtUnary hr
      (ComputableInLogSpace.const (encMid := encUnary) sig.length)
    have hsigR : ComputableInLogSpace
        (fun p : ForallGuidedSentence × QFToken =>
          sig.getD (match p.2 with | Sum.inr (Sum.inr rxs) => rxs.1 | _ => 0) 0)
        (encPair encForallGuided encQFToken) encUnary := by
      have hminR := logSpace_minDepthLen hr
        (ComputableInLogSpace.const (encMid := encUnary) sig.length)
      have hbm := (ComputableInLogSpace.unaryBoundedMap (encOut := encUnary) sig.length
        (fun r => sig.getD r 0)).comp hminR
      refine hbm.congr_fun fun p => ?_
      dsimp only [Function.comp_apply]
      set r := match p.2 with | Sum.inr (Sum.inr rxs) => rxs.1 | _ => 0
      have hr_eq : (match p.2 with | Sum.inr (Sum.inr rxs) => rxs | _ => (0, [])).1 = r := by
        cases h2 : p.2 with | inl _ => simp [r, h2] | inr s => cases s <;> simp [r, h2]
      rw [hr_eq]
      by_cases h : r < sig.length
      · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.min_eq_left (Nat.le_of_lt h)]
      · rw [Nat.min_eq_right (Nat.le_of_not_lt h), Nat.min_eq_right le_rfl,
          List.getD_eq_default sig 0 le_rfl, List.getD_eq_default sig 0 (Nat.le_of_not_lt h)]
    have hlenOk := ComputableInLogSpace.unaryEq (ComputableInLogSpace.listLength.comp hxs) hsigR
    have hvarsOk := ComputableInLogSpace.listAll hxs
      (logSpace_natLtUnary (ComputableInLogSpace.snd _ encNat)
        (hp2k.comp (ComputableInLogSpace.fst _ encNat)))
    have hrelOk := logSpace_boolAnd (logSpace_boolAnd hrLt hlenOk) hvarsOk
    have hres := ComputableInLogSpace.ite (hisEq.comp hp2) heqOk
      (ComputableInLogSpace.ite (hisRel.comp hp2) hrelOk (ComputableInLogSpace.const true))
    refine hres.congr_fun fun ⟨φ, tok⟩ => ?_
    cases tok with
    | inl _ => rfl
    | inr s =>
      cases s with
      | inl xy => rfl
      | inr rxs =>
        dsimp only [Function.comp_apply]
        exact Bool.eq_iff_iff.2 (by simp)
  exact ComputableInLogSpace.listAll htoks hpred

/-! ### Logspace `uniqueV`, `parents`, `edges`, and index-only structure oracles -/

/-- Indices `i < I.struct.univ.length` of unique vertices at depth `< I.sentence.blocks`. -/
@[expose] public def fomcUniqueVIdx (I : ForestFOMCInstance) : List ℕ :=
  (List.range I.struct.univ.length).filter fun i =>
    firstIdxOf I.struct.univ (I.struct.univ.getD i 0) == i &&
      decide (depthInStructIdx I.struct i < I.sentence.blocks)

public theorem fomcUniqueVIdx_eq (I : ForestFOMCInstance) :
    fomcUniqueVIdx I = (
  (List.range I.struct.univ.length).filter fun i =>
    firstIdxOf I.struct.univ (I.struct.univ.getD i 0) == i &&
      decide (depthInStructIdx I.struct i < I.sentence.blocks)
    ) := rfl

public theorem fomcUniqueVIdx_map_eq (I : ForestFOMCInstance) :
    (fomcUniqueVIdx I).map (fun i => I.struct.univ.getD i 0) =
      ((List.range I.struct.univ.length).filter fun i =>
        firstIdxOf I.struct.univ (I.struct.univ.getD i 0) == i &&
          decide (depthInStruct I.struct (I.struct.univ.getD i 0) < I.sentence.blocks)).map
        fun i => I.struct.univ.getD i 0 := by
  unfold fomcUniqueVIdx
  congr 1
  refine List.filter_congr fun i hi => ?_
  rw [List.mem_range] at hi
  rw [depthInStructIdx_eq I.struct hi]

private theorem logSpace_firstIdxOfList :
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
      (fun q : (List ℕ × ℕ) × ℕ => decide (q.1.1.getD q.2 0 = q.1.2))
      (encPair encA encUnary) encBool :=
    ComputableInLogSpace.equal
      (logSpace_getD (hV.comp (ComputableInLogSpace.fst encA encUnary))
        (ComputableInLogSpace.snd encA encUnary) 0)
      (hu.comp (ComputableInLogSpace.fst encA encUnary))
  have hfilt := ComputableInLogSpace.listFilter hrange hpred
  have hhead := ComputableInLogSpace.ite (logSpace_listIsEmpty.comp hfilt) hlen
    ((ComputableInLogSpace.listHeadD (encOut := encUnary) 0).comp hfilt)
  refine hhead.congr_fun fun ⟨V, u⟩ => ?_
  simp only [firstIdxOf_eq]
  have hfn : (fun i => V.getD i 0 == u) = (fun i => decide (V.getD i 0 = u)) := by
    funext i; exact Bool.eq_iff_iff.2 (by simp)
  rw [hfn]
  have h1 := find?_eq_filter_headD_nat (fun i => decide (V.getD i 0 = u)) V.length
    (List.range V.length)
  have hm : (match (List.range V.length).find? (fun i => decide (V.getD i 0 = u)) with
      | some i => i | none => V.length) =
      ((List.range V.length).filter fun i => decide (V.getD i 0 = u)).headD V.length := by
    cases hf : (List.range V.length).find? _ with
    | none => rw [hf] at h1; exact h1
    | some m => rw [hf] at h1; exact h1
  dsimp only [Function.comp_apply]
  have hhd (l : List ℕ) (d : ℕ) : l.headD d = if l.isEmpty then d else l.headD 0 := by
    cases l <;> rfl
  exact hm.trans (hhd _ _)

public theorem logSpace_fomcUniqueVIdx :
    ComputableInLogSpace fomcUniqueVIdx encForestFOMC (encList encUnary) := by
  have hA := logSpace_instStruct
  have hU := logSpace_structUniv.comp hA
  have hn := ComputableInLogSpace.listLength.comp hU
  have hk := logSpace_sentBlocks.comp logSpace_instSent
  have hrange : ComputableInLogSpace (fun I : ForestFOMCInstance => List.range I.struct.univ.length)
      encForestFOMC (encList encUnary) :=
    (ComputableInLogSpace.mapRangeUnary hn
      (ComputableInLogSpace.fst encUnary encForestFOMC)).congr_fun fun _ => (List.map_id _).symm
  have hpred : ComputableInLogSpace
      (fun p : ForestFOMCInstance × ℕ =>
        firstIdxOf p.1.struct.univ (p.1.struct.univ.getD p.2 0) == p.2 &&
          decide (depthInStructIdx p.1.struct p.2 < p.1.sentence.blocks))
      (encPair encForestFOMC encUnary) encBool := by
    have hpI := ComputableInLogSpace.fst encForestFOMC encUnary
    have hpi := ComputableInLogSpace.snd encForestFOMC encUnary
    have hpU := hU.comp hpI
    have hpu := logSpace_getD hpU hpi 0
    have hfi := logSpace_firstIdxOfList.comp (ComputableInLogSpace.pair hpU hpu)
    have hdep := logSpace_depthInStructIdx.comp (ComputableInLogSpace.pair (hA.comp hpI) hpi)
    refine (logSpace_boolAnd (ComputableInLogSpace.unaryEq hfi hpi)
      (ComputableInLogSpace.unaryLt hdep (hk.comp hpI))).congr_fun fun p =>
      Bool.eq_iff_iff.2 (by simp)
  exact ComputableInLogSpace.listFilter hrange hpred

public theorem logSpace_fomcUniqueV :
    ComputableInLogSpace
      (fun I : ForestFOMCInstance => (fomcUniqueVIdx I).map fun i => I.struct.univ.getD i 0)
      encForestFOMC (encList encNat) :=
  ComputableInLogSpace.listMap logSpace_fomcUniqueVIdx
    (logSpace_getD
      ((logSpace_structUniv.comp logSpace_instStruct).comp
        (ComputableInLogSpace.fst encForestFOMC encUnary))
      (ComputableInLogSpace.snd encForestFOMC encUnary) 0)

public theorem logSpace_fomcParents :
    ComputableInLogSpace
      (fun I : ForestFOMCInstance =>
        (fomcUniqueVIdx I).map fun i =>
          (I.struct.univ.getD i 0, I.struct.univ.getD (parentStructIdx I.struct i) 0))
      encForestFOMC (encList (encPair encNat encNat)) := by
  have hpI := ComputableInLogSpace.fst encForestFOMC encUnary
  have hpi := ComputableInLogSpace.snd encForestFOMC encUnary
  have hpA := logSpace_instStruct.comp hpI
  have hpU := logSpace_structUniv.comp hpA
  have hpu := logSpace_getD hpU hpi 0
  have hparIdx := logSpace_parentStructIdx.comp (ComputableInLogSpace.pair hpA hpi)
  have hppu := logSpace_getD hpU hparIdx 0
  exact ComputableInLogSpace.listMap logSpace_fomcUniqueVIdx (ComputableInLogSpace.pair hpu hppu)

public theorem logSpace_fomcEdges :
    ComputableInLogSpace
      (fun I : ForestFOMCInstance =>
        (fomcUniqueVIdx I).flatMap fun i =>
          (List.range (depthInStructIdx I.struct i)).map fun step =>
            (I.struct.univ.getD
              ((parentStructIdx I.struct)^[min (step + 1) I.struct.univ.length]
                (min i I.struct.univ.length)) 0,
              I.struct.univ.getD i 0))
      encForestFOMC (encList (encPair encNat encNat)) := by
  let encIU := encPair encForestFOMC encUnary
  have hbody : ComputableInLogSpace
      (fun p : ForestFOMCInstance × ℕ =>
        (List.range (depthInStructIdx p.1.struct p.2)).map fun step =>
          (p.1.struct.univ.getD
            ((parentStructIdx p.1.struct)^[min (step + 1) p.1.struct.univ.length]
              (min p.2 p.1.struct.univ.length)) 0,
            p.1.struct.univ.getD p.2 0))
      encIU (encList (encPair encNat encNat)) := by
    have hpI := ComputableInLogSpace.fst encForestFOMC encUnary
    have hpi := ComputableInLogSpace.snd encForestFOMC encUnary
    have hdep := logSpace_depthInStructIdx.comp
      (ComputableInLogSpace.pair (logSpace_instStruct.comp hpI) hpi)
    have hstepMap : ComputableInLogSpace
        (fun q : ℕ × (ForestFOMCInstance × ℕ) =>
          (q.2.1.struct.univ.getD
            ((parentStructIdx q.2.1.struct)^[min (q.1 + 1) q.2.1.struct.univ.length]
              (min q.2.2 q.2.1.struct.univ.length)) 0,
            q.2.1.struct.univ.getD q.2.2 0))
        (encPair encUnary encIU) (encPair encNat encNat) := by
      have hst := ComputableInLogSpace.fst encUnary encIU
      have hst1 := ComputableInLogSpace.unaryAdd hst
        (ComputableInLogSpace.const (encMid := encUnary) 1)
      have hqP := ComputableInLogSpace.snd encUnary encIU
      have hqA := (logSpace_instStruct.comp hpI).comp hqP
      have hqU := logSpace_structUniv.comp hqA
      have hqi := hpi.comp hqP
      have hiter := logSpace_iterParentStructIdx.comp
        (ComputableInLogSpace.pair hqA (ComputableInLogSpace.pair hst1 hqi))
      exact ComputableInLogSpace.pair (logSpace_getD hqU hiter 0) (logSpace_getD hqU hqi 0)
    exact ComputableInLogSpace.mapRangeUnary hdep hstepMap
  exact ComputableInLogSpace.listFlatMap logSpace_fomcUniqueVIdx hbody

/-- Index-only equality oracle on `A.univ`: checks `A.univ.getD i₁ 0 = A.univ.getD i₂ 0` in
deterministic logspace. -/
public theorem logSpace_eqUnivAt :
    ComputableInLogSpace
      (fun p : FinRelStruct × (ℕ × ℕ) => decide (p.1.univ.getD p.2.1 0 = p.1.univ.getD p.2.2 0))
      (encPair encFinRelStruct (encPair encUnary encUnary)) encBool := by
  have hU := logSpace_structUniv.comp
    (ComputableInLogSpace.fst encFinRelStruct (encPair encUnary encUnary))
  have hi1 := (ComputableInLogSpace.fst encUnary encUnary).comp
    (ComputableInLogSpace.snd encFinRelStruct (encPair encUnary encUnary))
  have hi2 := (ComputableInLogSpace.snd encUnary encUnary).comp
    (ComputableInLogSpace.snd encFinRelStruct (encPair encUnary encUnary))
  exact ComputableInLogSpace.equal (logSpace_getD hU hi1 0) (logSpace_getD hU hi2 0)

/-- Index-only relational oracle on `A` for arities `0, 1, 2` (binary signatures): given
`(A, r, arity, i₁, i₂)` in unary, decides whether the tuple of length `arity` formed from
`A.univ.getD i₁ 0`, `A.univ.getD i₂ 0` belongs to `A.rels.getD r []`. -/
public theorem logSpace_holdsAt2 :
    ComputableInLogSpace
      (fun p : FinRelStruct × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        let A := p.1; let r := p.2.1.1; let ar := p.2.1.2
        let i₁ := p.2.2.1; let i₂ := p.2.2.2
        if ar = 0 then decide ([] ∈ A.rels.getD r [])
        else if ar = 1 then decide ([A.univ.getD i₁ 0] ∈ A.rels.getD r [])
        else decide ([A.univ.getD i₁ 0, A.univ.getD i₂ 0] ∈ A.rels.getD r []))
      (encPair encFinRelStruct (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
      encBool := by
  let encQ := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hA := ComputableInLogSpace.fst encFinRelStruct encQ
  have hQ := ComputableInLogSpace.snd encFinRelStruct encQ
  have hr := (ComputableInLogSpace.fst encUnary encUnary).comp
    ((ComputableInLogSpace.fst _ _).comp hQ)
  have har := (ComputableInLogSpace.snd encUnary encUnary).comp
    ((ComputableInLogSpace.fst _ _).comp hQ)
  have hi1 := (ComputableInLogSpace.fst encUnary encUnary).comp
    ((ComputableInLogSpace.snd _ _).comp hQ)
  have hi2 := (ComputableInLogSpace.snd encUnary encUnary).comp
    ((ComputableInLogSpace.snd _ _).comp hQ)
  have hU := logSpace_structUniv.comp hA
  have hRr := logSpace_getD (logSpace_structRels.comp hA) hr []
  have hv1 := logSpace_getD hU hi1 0
  have hv2 := logSpace_getD hU hi2 0
  have h0 := ComputableInLogSpace.listMem hRr
    (ComputableInLogSpace.const (encMid := encList encNat) [])
  have h1 := ComputableInLogSpace.listMem hRr (ComputableInLogSpace.listSingleton.comp hv1)
  have h2 := ComputableInLogSpace.listMem hRr
    (ComputableInLogSpace.listCons hv1 (ComputableInLogSpace.listSingleton.comp hv2))
  have har0 := ComputableInLogSpace.unaryEq har (ComputableInLogSpace.const (encMid := encUnary) 0)
  have har1 := ComputableInLogSpace.unaryEq har (ComputableInLogSpace.const (encMid := encUnary) 1)
  refine (ComputableInLogSpace.ite har0 h0 (ComputableInLogSpace.ite har1 h1 h2)).congr_fun
    fun p => ?_
  dsimp only [Function.comp_apply]
  by_cases h0' : p.2.1.2 = 0
  · simp [h0']
  · by_cases h1' : p.2.1.2 = 1
    · simp [h1']
    · simp [h0', h1']

end Papers.arxiv_2208_12543
