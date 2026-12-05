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

public import Papers.arxiv_2208_12543.XSLPMachineRedDefs
public import Papers.arxiv_2208_12543.XSLPMachineBlockGenSpace2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `ComputableInPL` Certificate for Lemma `lem:regular-reduction`

Proves that the reduction `redMap` constructed in `XSLPMachineRedDefs.lean` is computable in
parameterized logarithmic space (`ComputableInPL`), using `ComputableInPL.emitRange` together with
the `ComputableInSpace` certificates from `XSLPMachineDyckSpace`, `XSLPMachineCompactSpace`,
`XSLPMachineBlockGenSpace`, and `XSLPMachineBlockGenSpace2`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-! ### Reduction function definitions -/

/-- The `BinCSPTDInstance` built from a tree-input pair `(T₀, a)` for a regular AROSM `M` with
resource parameters `(f, d)`. -/
@[expose] public noncomputable def redOfPair {k : ℕ} {State α : Type} [Fintype State]
    (M : AROSM k State) (enc : α ↪ List Bool) (κ : α → ℕ) (f : ℕ → ℕ) (d : ℕ)
    (p : OrderedTree × α) : BinCSPTDInstance :=
  let input := enc p.2
  let L := Nat.log2 input.length + 1
  let S := f (κ p.2) + d * L
  let B := S
  let ADom := f (κ p.2) * L
  let K := max (f (κ p.2)) 1
  let Alt := f (κ p.2)
  redBuildBinCSPTD M input S B L K ADom Alt p.1

public theorem redOfPair_eq {k : ℕ} {State α : Type} [Fintype State] (M : AROSM k State)
    (enc : α ↪ List Bool) (κ : α → ℕ) (f : ℕ → ℕ) (d : ℕ) (p : OrderedTree × α) :
    redOfPair M enc κ f d p = (
  let input := enc p.2
  let L := Nat.log2 input.length + 1
  let S := f (κ p.2) + d * L
  let B := S
  let ADom := f (κ p.2) * L
  let K := max (f (κ p.2)) 1
  let Alt := f (κ p.2)
  redBuildBinCSPTD M input S B L K ADom Alt p.1
    ) := rfl

/-- The full reduction `redMap : α → BinCSPTDInstance` for Lemma `lem:regular-reduction`. -/
@[expose] public noncomputable def redMap {k : ℕ} {State α : Type} [Fintype State]
    (M : AROSM k State) (enc : α ↪ List Bool) (κ : α → ℕ)
    (Tfam : ℕ × ℕ → OrderedTree) (f : ℕ → ℕ) (d : ℕ) (a : α) : BinCSPTDInstance :=
  redOfPair M enc κ f d (Tfam ((enc a).length, κ a), a)

public theorem redMap_eq {k : ℕ} {State α : Type} [Fintype State] (M : AROSM k State)
    (enc : α ↪ List Bool) (κ : α → ℕ) (Tfam : ℕ × ℕ → OrderedTree) (f : ℕ → ℕ) (d : ℕ) (a : α) :
    redMap M enc κ Tfam f d a = (redOfPair M enc κ f d (Tfam ((enc a).length, κ a), a)) := rfl

/-! ### Small space and streaming helpers -/

private theorem filterMap_flatMap_eq_map_flatten {ι β : Type} (l : List ι)
    (cond : ι → Bool) (val : ι → β) (f : β → List Bool) :
    (l.filterMap fun i => if cond i then some (val i) else none).flatMap f =
      (l.map fun i => if cond i then f (val i) else []).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : cond x <;> simp [h, ih]

private theorem filter_eq_filterMap {ι : Type} (l : List ι) (p : ι → Bool) :
    l.filter p = l.filterMap fun i => if p i then some i else none := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

private theorem rs_boolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  (budget_ite ha hb (budget_const (encB := encBool) false)).of_enc_eq fun x =>
    congrArg encBool (by cases a x <;> rfl)

private theorem rs_boolOr {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x || b x) encIn encBool Bs :=
  (budget_ite ha (budget_const (encB := encBool) true) hb).of_enc_eq fun x =>
    congrArg encBool (by cases a x <;> rfl)

private theorem rs_natLe {α : Type} {encIn : α ↪ List Bool} {Bs a b : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => decide (a x ≤ b x)) encIn encBool Bs :=
  (budget_natLt ha (budget_natSucc hb)).of_enc_eq fun x =>
    congrArg encBool (by by_cases h : a x ≤ b x <;> simp [h])

private theorem rs_natNe {α : Type} {encIn : α ↪ List Bool} {Bs a b : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => decide (a x ≠ b x)) encIn encBool Bs :=
  (budget_ite (budget_natEq ha hb) (budget_const (encB := encBool) false)
    (budget_const (encB := encBool) true)).of_enc_eq fun x =>
    congrArg encBool (by by_cases h : a x = b x <;> simp [h])

private theorem rs_natMax {α : Type} {encIn : α ↪ List Bool} {Bs a b : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => max (a x) (b x)) encIn encNat Bs :=
  (budget_ite (rs_natLe ha hb) hb ha).of_enc_eq fun x =>
    congrArg encNat (by
      by_cases h : a x ≤ b x
      · simp only [decide_eq_true_eq, h, ↓reduceIte, max_eq_right h]
      · simp only [decide_eq_true_eq, h, ↓reduceIte, max_eq_left (le_of_not_ge h)])

private theorem rs_domTupleEq {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {q1 q2 : α → DomTuple}
    (h1 : ComputableInSpace q1 encIn encDomTuple Bs)
    (h2 : ComputableInSpace q2 encIn encDomTuple Bs) :
    ComputableInSpace (fun x => decide (q1 x = q2 x)) encIn encBool Bs :=
  (rs_boolAnd (rs_boolAnd (rs_boolAnd (rs_boolAnd (rs_boolAnd (rs_boolAnd
    (budget_natEq (budget_domCfg h1) (budget_domCfg h2))
    (budget_natEq (budget_domPush h1) (budget_domPush h2)))
    (budget_natEq (budget_domNE h1) (budget_domNE h2)))
    (budget_natEq (budget_domNU h1) (budget_domNU h2)))
    (budget_natEq (budget_domStackLen h1) (budget_domStackLen h2)))
    (budget_natEq (budget_domAlt h1) (budget_domAlt h2)))
    (budget_natEq (budget_domPol h1) (budget_domPol h2))).of_enc_eq fun x =>
    congrArg encBool (by
      apply Bool.eq_iff_iff.mpr
      cases q1 x; cases q2 x
      simp [DomTuple.mk.injEq, and_assoc])

private theorem rs_optionEqSomeNat {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {o : α → Option ℕ} {v : α → ℕ}
    (ho : ComputableInSpace o encIn (encOption encNat) Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace (fun x => decide (o x = some (v x))) encIn encBool Bs :=
  (bg_optionMatch 0 ho (budget_const (encB := encBool) false)
    (budget_natEq (bg_optionGetD 0 ho) hv)).of_enc_eq fun x =>
    congrArg encBool (by cases o x <;> simp)

private theorem rs_optionEqSomeDom {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {o : α → Option DomTuple} {v : α → DomTuple}
    (ho : ComputableInSpace o encIn (encOption encDomTuple) Bs)
    (hv : ComputableInSpace v encIn encDomTuple Bs) :
    ComputableInSpace (fun x => decide (o x = some (v x))) encIn encBool Bs :=
  let d0 : DomTuple := ⟨0, 0, 0, 0, 0, 0, 0⟩
  (bg_optionMatch d0 ho (budget_const (encB := encBool) false)
    (rs_domTupleEq (bg_optionGetD d0 ho) hv)).of_enc_eq fun x =>
    congrArg encBool (by cases o x <;> simp)

private theorem rs_logSpace_to_pl {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κ : α → ℕ} {f : α → β} (hf : ComputableInLogSpace f encA encB) :
    ComputableInPL f encA encB κ := by
  obtain ⟨t, c, h⟩ := hf
  exact ⟨t, fun _ => 0, c, ComputableNat.const 0, h.mono (fun _ => le_rfl) fun a => by simp⟩

private theorem rs_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · simp
  · exact Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').mpr (lt_of_le_of_lt h Nat.lt_log2_self))

private theorem rs_log2_pair_le (rLen inLen : ℕ) :
    Nat.log2 (2 * rLen + 1 + inLen) ≤ rLen + Nat.log2 inLen + 3 := by
  rcases Nat.eq_zero_or_pos (2 * rLen + 1 + inLen) with h0 | hpos
  · omega
  · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').mpr ?_)
    have hr : rLen < 2 ^ rLen := Nat.lt_two_pow_self
    have hi : inLen < 2 ^ (Nat.log2 inLen + 1) := Nat.lt_log2_self
    have hA : 2 * rLen + 1 ≤ 2 ^ (rLen + 2) := by rw [pow_succ, pow_succ]; omega
    have hB := Nat.pow_le_pow_right (n := 2) (by norm_num)
      (show rLen + 2 ≤ rLen + Nat.log2 inLen + 3 by omega)
    have hC := Nat.pow_le_pow_right (n := 2) (by norm_num)
      (show Nat.log2 inLen + 1 ≤ rLen + Nat.log2 inLen + 3 by omega)
    have hD : 2 ^ (rLen + Nat.log2 inLen + 4) = 2 * 2 ^ (rLen + Nat.log2 inLen + 3) := by
      rw [pow_succ, mul_comm]
    omega

private theorem redSwap_logSpace {α : Type} (enc : α ↪ List Bool) :
    ComputableInLogSpace
      (fun s : ℕ × (OrderedTree × α) => (encOrderedTree s.2.1, (s.1, s.2.2)))
      (encPair encNat (encPair encOrderedTree enc))
      (encPair encBits (encPair encNat enc)) := by
  let encP := encPair encOrderedTree enc
  have h1 : ComputableInLogSpace (fun s : ℕ × (OrderedTree × α) => encOrderedTree s.2.1)
      (encPair encNat encP) encBits := by
    have hf := (ComputableInLogSpace.fst encOrderedTree enc).comp
      (ComputableInLogSpace.snd encNat encP)
    obtain ⟨t, c, h⟩ := hf
    exact ⟨t, c, h⟩
  have h2 : ComputableInLogSpace (fun s : ℕ × (OrderedTree × α) => s.1)
      (encPair encNat encP) encNat := ComputableInLogSpace.fst encNat encP
  have h3 : ComputableInLogSpace (fun s : ℕ × (OrderedTree × α) => s.2.2)
      (encPair encNat encP) enc :=
    (ComputableInLogSpace.snd encOrderedTree enc).comp (ComputableInLogSpace.snd encNat encP)
  exact ComputableInLogSpace.pair h1 (ComputableInLogSpace.pair h2 h3)

/-- Streaming `filterMap` over `List.range (m p)` on `p : OrderedTree × α`, where the condition and
emitted value are computed in space `BsQ` on the swapped input `(encOrderedTree p.1, (i, p.2))`. -/
private theorem computableInPL_filterMap_swapped {α β : Type}
    {enc : α ↪ List Bool} {encB : β ↪ List Bool} {κ : α → ℕ}
    {F : ℕ → ℕ} {c : ℕ} {m : OrderedTree × α → ℕ}
    {cond : List Bool × (ℕ × α) → Bool} {val : List Bool × (ℕ × α) → β}
    (hF : ComputableNat F) (hc : 1 ≤ c)
    (hm : ComputableInSpace m (encPair encOrderedTree enc) encNat
      fun p => F (κ p.2) + c * (Nat.log2 (encPair encOrderedTree enc p).length + 1))
    (hcond : ComputableInSpace cond (encPair encBits (encPair encNat enc)) encBool
      fun q => (encNat q.2.1).length + F (κ q.2.2) +
        c * (Nat.log2 (encPair encBits (encPair encNat enc) q).length + 1))
    (hval : ComputableInSpace val (encPair encBits (encPair encNat enc)) encB
      fun q => (encNat q.2.1).length + F (κ q.2.2) +
        c * (Nat.log2 (encPair encBits (encPair encNat enc) q).length + 1)) :
    ComputableInPL
      (fun p : OrderedTree × α =>
        (List.range (m p)).filterMap fun i =>
          if cond (encOrderedTree p.1, (i, p.2)) then some (val (encOrderedTree p.1, (i, p.2)))
          else none)
      (encPair encOrderedTree enc) (encList encB) (fun p => κ p.2) := by
  let encP := encPair encOrderedTree enc
  let encQ := encPair encBits (encPair encNat enc)
  let BsQ (q : List Bool × (ℕ × α)) : ℕ :=
    (encNat q.2.1).length + F (κ q.2.2) + c * (Nat.log2 (encQ q).length + 1)
  have hfr : ComputableInSpace (fun q => Turing.MultiTapeTM.frame (encB (val q))) encQ encBits
      BsQ :=
    budget_comp_linear (ComputableInSpace.frame encBits) (hval.of_enc_eq fun _ => rfl)
  have hgemit : ComputableInSpace
      (fun q => if cond q then Turing.MultiTapeTM.frame (encB (val q)) else []) encQ encBits BsQ :=
    budget_ite hcond hfr (budget_const (encB := encBits) [])
  have hcomp := hgemit.comp_logSpace (redSwap_logSpace enc)
  obtain ⟨tg, cg, htg, _⟩ := hcomp
  have htg' : ComputableInTimeAndSpace
      (fun s : ℕ × (OrderedTree × α) =>
        if cond (encOrderedTree s.2.1, (s.1, s.2.2)) then
          Turing.MultiTapeTM.frame (encB (val (encOrderedTree s.2.1, (s.1, s.2.2))))
        else [])
      (encPair encNat encP) encBits tg
      (fun s => (cg * (5 * c + 10)) *
        ((encNat s.1).length + (F (κ s.2.2) + c * (Nat.log2 (encP s.2).length + 1)) + 1)) := by
    refine htg.mono (fun _ => le_rfl) fun s => ?_
    have hqlen : (encQ (encOrderedTree s.2.1, (s.1, s.2.2))).length =
        2 * (encNat s.1).length + 1 + (encP s.2).length := by
      simp only [encQ, encP, length_encPair, encBits_apply]
      omega
    have hlogQ : Nat.log2 (encQ (encOrderedTree s.2.1, (s.1, s.2.2))).length ≤
        (encNat s.1).length + Nat.log2 (encP s.2).length + 3 := by
      rw [hqlen]; exact rs_log2_pair_le (encNat s.1).length (encP s.2).length
    have hlogS : Nat.log2 (encPair encNat encP s).length ≤
        (encNat s.1).length + Nat.log2 (encP s.2).length + 3 := by
      have hlen : (encPair encNat encP s).length =
          2 * (encNat s.1).length + 1 + (encP s.2).length := by simp
      rw [hlen]; exact rs_log2_pair_le (encNat s.1).length (encP s.2).length
    dsimp only [BsQ]
    have hmulQ : c * (Nat.log2 (encQ (encOrderedTree s.2.1, (s.1, s.2.2))).length + 1) ≤
        c * (encNat s.1).length + c * (Nat.log2 (encP s.2).length + 1) + 3 * c := by
      calc c * (Nat.log2 (encQ (encOrderedTree s.2.1, (s.1, s.2.2))).length + 1)
          ≤ c * ((encNat s.1).length + (Nat.log2 (encP s.2).length + 1) + 3) :=
            Nat.mul_le_mul_left c (by omega)
        _ = c * (encNat s.1).length + c * (Nat.log2 (encP s.2).length + 1) + 3 * c := by ring
    have hlogP_le : Nat.log2 (encP s.2).length ≤ c * (Nat.log2 (encP s.2).length + 1) := by
      have : Nat.log2 (encP s.2).length + 1 ≤ c * (Nat.log2 (encP s.2).length + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h1 : (encNat s.1).length + F (κ s.2.2) +
          c * (Nat.log2 (encQ (encOrderedTree s.2.1, (s.1, s.2.2))).length + 1) +
          Nat.log2 (encPair encNat encP s).length + 1 ≤
        (5 * c + 10) *
          ((encNat s.1).length + (F (κ s.2.2) + c * (Nat.log2 (encP s.2).length + 1)) + 1) := by
      nlinarith
    have h2 := Nat.mul_le_mul_left cg h1
    exact h2.trans_eq (by ring)
  refine (ComputableInPL.emitRange (κ := fun p : OrderedTree × α => κ p.2)
    hF hm htg').congr fun p => ?_
  change ((List.range (m p)).filterMap fun i =>
    if cond (encOrderedTree p.1, (i, p.2)) then some (val (encOrderedTree p.1, (i, p.2)))
    else none).flatMap (Turing.MultiTapeTM.frame ∘ encB) = _
  rw [filterMap_flatMap_eq_map_flatten]
  rfl

/-! ### Component `ComputableInSpace` lemmas on `List Bool × β` -/

private theorem computableInSpace_redIsVertex {β : Type} {encB : β ↪ List Bool}
    {Bs K u : List Bool × β → ℕ}
    (hK : ComputableInSpace K (encPair encBits encB) encNat Bs)
    (hu : ComputableInSpace u (encPair encBits encB) encNat Bs)
    (hlog : ∀ q, Nat.log2 (encPair encBits encB q).length ≤ Bs q) :
    ComputableInSpace (fun q : List Bool × β => redIsVertex q.1 (K q) (u q))
      (encPair encBits encB) encBool Bs := by
  have hw_ls : ComputableInLogSpace (fun q : List Bool × β => q.1)
      (encPair encBits encB) encBits := ComputableInLogSpace.fst encBits encB
  have hw_len : ∀ q : List Bool × β, q.1.length ≤ (encPair encBits encB q).length := fun q => by
    simp only [length_encPair, encBits_apply]; omega
  have hwLen := computableInSpace_bitsLen_of_logSpace hw_ls hw_len hlog
  have hSlot := budget_natSucc (budget_natMul (budget_const 3) hK)
  have hV := budget_natMul hwLen hSlot
  have hv := budget_natDiv hu hSlot
  have hs := budget_natMod hu hSlot
  have hnd : ComputableInSpace (fun q => dyckIsNode q.1 (redVNode (K q) (u q)))
      (encPair encBits encB) encBool Bs :=
    (computableInSpace_dyckIsNode_of hv).weaken
      (.of_le_linear 2 0 fun q => by have := hlog q; omega)
  exact rs_boolAnd (rs_boolAnd (budget_natLt hu hV) hnd)
    (rs_boolOr (rs_natNe hv (budget_const 0)) (budget_natEq hs (budget_const 0)))

private theorem computableInSpace_redParent {β : Type} {encB : β ↪ List Bool}
    {Bs K u : List Bool × β → ℕ}
    (hK : ComputableInSpace K (encPair encBits encB) encNat Bs)
    (hu : ComputableInSpace u (encPair encBits encB) encNat Bs)
    (hlog : ∀ q, Nat.log2 (encPair encBits encB q).length ≤ Bs q) :
    ComputableInSpace (fun q : List Bool × β => redParent q.1 (K q) (u q))
      (encPair encBits encB) encNat Bs := by
  have hSlot := budget_natSucc (budget_natMul (budget_const 3) hK)
  have hv := budget_natDiv hu hSlot
  have hs := budget_natMod hu hSlot
  have hpar : ComputableInSpace (fun q => dyckParent q.1 (redVNode (K q) (u q)))
      (encPair encBits encB) encNat Bs :=
    (computableInSpace_dyckParent_of hv).weaken
      (.of_le_linear 2 0 fun q => by have := hlog q; omega)
  have mkId := fun {a b : List Bool × β → ℕ}
      (ha : ComputableInSpace a (encPair encBits encB) encNat Bs)
      (hb : ComputableInSpace b (encPair encBits encB) encNat Bs) =>
    budget_natAdd (budget_natMul ha hSlot) hb
  exact (budget_ite (budget_natEq hv (budget_const 0)) (budget_const 0)
    (budget_ite (budget_natEq hs (budget_const 0))
      (mkId hv (budget_natMul (budget_const 3) hK))
      (budget_ite (budget_natEq hs (budget_const 1))
        (mkId hpar (budget_const 0))
        (mkId hv (budget_natPred hs))))).of_enc_eq fun q => congrArg encNat (by
          simp [redParent_eq, redVId_eq, redVNode_eq, redVSlot_eq, redSlotCount_eq])

private theorem computableInSpace_redHasEdge {β : Type} {encB : β ↪ List Bool}
    {Bs K u1 u2 : List Bool × β → ℕ}
    (hK : ComputableInSpace K (encPair encBits encB) encNat Bs)
    (hu1 : ComputableInSpace u1 (encPair encBits encB) encNat Bs)
    (hu2 : ComputableInSpace u2 (encPair encBits encB) encNat Bs)
    (hlog : ∀ q, Nat.log2 (encPair encBits encB q).length ≤ Bs q) :
    ComputableInSpace (fun q : List Bool × β => redIsConondetEdge q.1 (K q) (u1 q) (u2 q))
      (encPair encBits encB) encBool Bs ∧
    ComputableInSpace (fun q : List Bool × β => redIsNondetEdge (K q) (u1 q) (u2 q))
      (encPair encBits encB) encBool Bs ∧
    ComputableInSpace (fun q : List Bool × β => redIsAccEdge q.1 (K q) (u1 q) (u2 q))
      (encPair encBits encB) encBool Bs ∧
    ComputableInSpace (fun q : List Bool × β => redHasEdge q.1 (K q) (u1 q) (u2 q))
      (encPair encBits encB) encBool Bs := by
  have hSlot := budget_natSucc (budget_natMul (budget_const 3) hK)
  have hv1 := budget_natDiv hu1 hSlot; have hs1 := budget_natMod hu1 hSlot
  have hv2 := budget_natDiv hu2 hSlot; have hs2 := budget_natMod hu2 hSlot
  have hpar2 : ComputableInSpace (fun q => dyckParent q.1 (redVNode (K q) (u2 q)))
      (encPair encBits encB) encNat Bs :=
    (computableInSpace_dyckParent_of hv2).weaken
      (.of_le_linear 2 0 fun q => by have := hlog q; omega)
  have hco : ComputableInSpace (fun q => redIsConondetEdge q.1 (K q) (u1 q) (u2 q))
      (encPair encBits encB) encBool Bs :=
    rs_boolAnd (rs_boolAnd (rs_boolAnd (rs_boolAnd
      (budget_natEq hs1 (budget_const 0)) (rs_natLe (budget_const 1) hs2)) (rs_natLe hs2 hK))
      (rs_natNe hv2 (budget_const 0))) (budget_natEq hpar2 hv1)
  have h3K := budget_natMul (budget_const 3) hK
  have hnd : ComputableInSpace (fun q => redIsNondetEdge (K q) (u1 q) (u2 q))
      (encPair encBits encB) encBool Bs :=
    rs_boolAnd (rs_boolAnd (budget_natEq hv2 hv1) (rs_natNe hv1 (budget_const 0)))
      (rs_boolOr
        (rs_boolAnd (rs_boolAnd (rs_natLe hK hs1) (budget_natLt hs1 h3K))
          (budget_natEq hs2 (budget_natSucc hs1)))
        (rs_boolAnd (budget_natEq hs1 h3K) (budget_natEq hs2 (budget_const 0))))
  have hlf : ComputableInSpace (fun q => dyckIsLeaf q.1 (redVNode (K q) (u2 q)))
      (encPair encBits encB) encBool Bs :=
    (computableInSpace_dyckIsLeaf_of hv2).weaken
      (.of_le_linear 2 0 fun q => by have := hlog q; omega)
  have hanc : ComputableInSpace
      (fun q => dyckIsProperAnc q.1 (redVNode (K q) (u1 q)) (redVNode (K q) (u2 q)))
      (encPair encBits encB) encBool Bs :=
    (computableInSpace_dyckIsProperAnc_of hv1 hv2).weaken
      (.of_le_linear 2 0 fun q => by have := hlog q; omega)
  have hacc : ComputableInSpace (fun q => redIsAccEdge q.1 (K q) (u1 q) (u2 q))
      (encPair encBits encB) encBool Bs :=
    rs_boolAnd (rs_boolAnd (budget_natEq hs2 (budget_const 0)) hlf)
      (rs_boolOr (rs_boolAnd (budget_natEq hv1 hv2) (rs_natLe (budget_const 1) hs1)) hanc)
  have hhas : ComputableInSpace (fun q => redHasEdge q.1 (K q) (u1 q) (u2 q))
      (encPair encBits encB) encBool Bs :=
    rs_boolAnd (rs_boolAnd (computableInSpace_redIsVertex hK hu1 hlog)
      (computableInSpace_redIsVertex hK hu2 hlog))
      (rs_boolOr (rs_boolOr hco hnd) hacc)
  exact ⟨hco, hnd, hacc, hhas⟩

private theorem computableInSpace_redInDom {k : ℕ} {State β : Type} [Fintype State]
    {encB : β ↪ List Bool} {inp : List Bool × β → List Bool}
    {Bs S B Ncfg L ADom AUb Alt K u code : List Bool × β → ℕ}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp (encPair encBits encB) encBits)
    (hinp_len : ∀ q, (inp q).length ≤ (encPair encBits encB q).length)
    (hS : ComputableInSpace S (encPair encBits encB) encNat Bs)
    (hB : ComputableInSpace B (encPair encBits encB) encNat Bs)
    (hN : ComputableInSpace Ncfg (encPair encBits encB) encNat Bs)
    (hL : ComputableInSpace L (encPair encBits encB) encNat Bs)
    (hADom : ComputableInSpace ADom (encPair encBits encB) encNat Bs)
    (hAUb : ComputableInSpace AUb (encPair encBits encB) encNat Bs)
    (hAlt : ComputableInSpace Alt (encPair encBits encB) encNat Bs)
    (hK : ComputableInSpace K (encPair encBits encB) encNat Bs)
    (hu : ComputableInSpace u (encPair encBits encB) encNat Bs)
    (hc : ComputableInSpace code (encPair encBits encB) encNat Bs)
    (hSle : ∃ cs, ∀ q, S q ≤ cs * (Bs q + 1))
    (hLle : ∃ cL, ∀ q, L q ≤ cL * (Bs q + 1))
    (hlog : ∀ q, Nat.log2 (encPair encBits encB q).length ≤ Bs q) :
    ComputableInSpace
      (fun q : List Bool × β =>
        redInDom M (inp q).length (S q) (B q) (Ncfg q) (L q) (ADom q) (AUb q) (Alt q)
          q.1 (K q) (u q) (code q))
      (encPair encBits encB) encBool Bs := by
  have hD := computableInSpace_domCount hN hL hAUb hB hAlt hLle hlog
  have hq := computableInSpace_unpackDom hN hL hAUb hB hAlt hc hLle hlog
  have hSlot := budget_natSucc (budget_natMul (budget_const 3) hK)
  have hv := budget_natDiv hu hSlot; have hs := budget_natMod hu hSlot
  have hInit := budget_mkDomTuple (computableInSpace_compactInitCfg M hinp hinp_len hS hSle hlog)
    (budget_const 1) (budget_const 0) (budget_const 0) (budget_const 0)
    (budget_const 0) (budget_const 0)
  have hbase := rs_boolAnd (rs_boolAnd (rs_boolAnd
    (rs_natLe (budget_const 1) (budget_domPush hq))
    (rs_natLe (computableInSpace_pushLen (budget_domPush hq)) (budget_domStackLen hq)))
    (rs_natLe (budget_domStackLen hq) hADom))
    (rs_natLe (budget_domNE hq) hADom)
  have hroot := budget_ite
    (rs_boolAnd (budget_natEq hv (budget_const 0)) (budget_natEq hs (budget_const 0)))
    (rs_domTupleEq hq hInit) (budget_const (encB := encBool) true)
  have hlf : ComputableInSpace (fun q => dyckIsLeaf q.1 (redVNode (K q) (u q)))
      (encPair encBits encB) encBool Bs :=
    (computableInSpace_dyckIsLeaf_of hv).weaken
      (.of_le_linear 2 0 fun q => by have := hlog q; omega)
  have hleaf := budget_ite (rs_boolAnd (budget_natEq hs (budget_const 0)) hlf)
    (rs_boolAnd (rs_boolAnd
      (budget_natEq (computableInSpace_compactStateKind M (budget_domCfg hq)) (budget_const 0))
      (budget_natLt
        (computableInSpace_compactFinalIndex (Fintype.card State) hinp hinp_len hS
          (budget_domCfg hq) hSle hlog)
        (budget_domStackLen hq)))
      (computableInSpace_relF (Fintype.card State) hinp hinp_len hS hq hq hSle hlog))
    (budget_const (encB := encBool) true)
  exact (budget_ite (budget_natLt hc hD) (rs_boolAnd (rs_boolAnd hbase hroot) hleaf)
    (budget_const (encB := encBool) false)).of_enc_eq fun q => congrArg encBool (by
      rw [redInDom_eq]
      by_cases h1 : code q < domCount (Ncfg q) (L q) (AUb q) (B q) (Alt q)
      · simp only [h1, decide_true, ↓reduceIte]
        congr 1
        · congr 1
          by_cases h2 : redVNode (K q) (u q) = 0 <;> by_cases h3 : redVSlot (K q) (u q) = 0
          · have h2' : u q / (3 * K q + 1) = 0 := h2
            have h3' : u q % (3 * K q + 1) = 0 := h3
            simp only [h2, h3, h2', h3', and_self, decide_true, Bool.and_self, ↓reduceIte]; rfl
          · have h3' : u q % (3 * K q + 1) ≠ 0 := h3; simp [h3, h3']
          · have h2' : u q / (3 * K q + 1) ≠ 0 := h2; simp [h2, h2']
          · have h2' : u q / (3 * K q + 1) ≠ 0 := h2; simp [h2, h2']
        · by_cases h3 : redVSlot (K q) (u q) = 0 <;>
            by_cases h4 : dyckIsLeaf q.1 (redVNode (K q) (u q)) = true
          · have h3' : u q % (3 * K q + 1) = 0 := h3; simp [h3, h3', h4]
          · simp [h4]
          · have h3' : u q % (3 * K q + 1) ≠ 0 := h3; simp [h3, h3']
          · simp [h4]
      · simp [h1])

private theorem computableInSpace_redEdgeAllows {k : ℕ} {State β : Type} [Fintype State]
    {encB : β ↪ List Bool} {inp : List Bool × β → List Bool}
    {Bs S B Ncfg L ADom AUb Alt K u1 u2 c1 c2 : List Bool × β → ℕ}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp (encPair encBits encB) encBits)
    (hinp_len : ∀ q, (inp q).length ≤ (encPair encBits encB q).length)
    (hS : ComputableInSpace S (encPair encBits encB) encNat Bs)
    (hB : ComputableInSpace B (encPair encBits encB) encNat Bs)
    (hN : ComputableInSpace Ncfg (encPair encBits encB) encNat Bs)
    (hL : ComputableInSpace L (encPair encBits encB) encNat Bs)
    (hADom : ComputableInSpace ADom (encPair encBits encB) encNat Bs)
    (hAUb : ComputableInSpace AUb (encPair encBits encB) encNat Bs)
    (hAlt : ComputableInSpace Alt (encPair encBits encB) encNat Bs)
    (hK : ComputableInSpace K (encPair encBits encB) encNat Bs)
    (hu1 : ComputableInSpace u1 (encPair encBits encB) encNat Bs)
    (hu2 : ComputableInSpace u2 (encPair encBits encB) encNat Bs)
    (hc1 : ComputableInSpace c1 (encPair encBits encB) encNat Bs)
    (hc2 : ComputableInSpace c2 (encPair encBits encB) encNat Bs)
    (hSle : ∃ cs, ∀ q, S q ≤ cs * (Bs q + 1))
    (hBle : ∃ cb, ∀ q, B q ≤ cb * (Bs q + 1))
    (hLle : ∃ cL, ∀ q, L q ≤ cL * (Bs q + 1))
    (hlog : ∀ q, Nat.log2 (encPair encBits encB q).length ≤ Bs q) :
    ComputableInSpace
      (fun q : List Bool × β =>
        redEdgeAllows M (inp q) (S q) (B q) (Ncfg q) (L q) (ADom q) (AUb q) (Alt q)
          q.1 (K q) (u1 q) (u2 q) (c1 q) (c2 q))
      (encPair encBits encB) encBool Bs := by
  obtain ⟨hco_e, hnd_e, hacc_e, hhas_e⟩ := computableInSpace_redHasEdge hK hu1 hu2 hlog
  have hin1 := computableInSpace_redInDom M hinp hinp_len hS hB hN hL hADom hAUb hAlt hK hu1 hc1
    hSle hLle hlog
  have hin2 := computableInSpace_redInDom M hinp hinp_len hS hB hN hL hADom hAUb hAlt hK hu2 hc2
    hSle hLle hlog
  have hpre := rs_boolAnd (rs_boolAnd hhas_e hin1) hin2
  have hq1 := computableInSpace_unpackDom hN hL hAUb hB hAlt hc1 hLle hlog
  have hq2 := computableInSpace_unpackDom hN hL hAUb hB hAlt hc2 hLle hlog
  have hSlot := budget_natSucc (budget_natMul (budget_const 3) hK)
  have hv1 := budget_natDiv hu1 hSlot; have hv2 := budget_natDiv hu2 hSlot
  have hs2 := budget_natMod hu2 hSlot
  have hdeg : ComputableInSpace (fun q => dyckDegree q.1 (redVNode (K q) (u1 q)))
      (encPair encBits encB) encNat Bs :=
    (computableInSpace_dyckDegree_of hv1).weaken
      (.of_le_linear 2 0 fun q => by have := hlog q; omega)
  have hcidx : ComputableInSpace (fun q => dyckChildIdx q.1 (redVNode (K q) (u2 q)))
      (encPair encBits encB) encNat Bs :=
    (computableInSpace_dyckChildIdx_of hv2).weaken
      (.of_le_linear 2 0 fun q => by have := hlog q; omega)
  have hcnt := computableInSpace_univBlockLeafCount M hinp hinp_len hS hB hN
    (budget_domCfg hq1) hSle hBle hlog
  have hge := computableInSpace_guidedEntry M hinp hinp_len hS hB hN hL hAUb hAlt hq1
    hcidx hs2 hSle hBle hLle hlog
  have hco := budget_ite hco_e
    (rs_boolAnd (rs_optionEqSomeNat hcnt hdeg) (rs_optionEqSomeDom hge hq2))
    (budget_const (encB := encBool) true)
  have hnd := budget_ite hnd_e
    (computableInSpace_relE M hinp hinp_len hS hN hL hAUb hB hAlt hq1 hq2 hSle hLle hlog)
    (budget_const (encB := encBool) true)
  have hacc := budget_ite hacc_e
    (computableInSpace_relF (Fintype.card State) hinp hinp_len hS hq1 hq2 hSle hlog)
    (budget_const (encB := encBool) true)
  exact (budget_ite hpre (rs_boolAnd (rs_boolAnd hco hnd) hacc)
    (budget_const (encB := encBool) false)).of_enc_eq fun q => congrArg encBool (by
      simp only [redEdgeAllows_eq]; rfl)

/-! ### Main `ComputableInPL` theorems for `redOfPair` and `redMap` -/

/-- `redOfPair` is computable in parameterized logspace (`ComputableInPL`) in `κ p.2`. -/
public theorem computableInPL_redOfPair {k : ℕ} {State α : Type} [Fintype State]
    (M : AROSM k State) {enc : α ↪ List Bool} {κ : α → ℕ} {f : ℕ → ℕ} {d : ℕ}
    (hf : ComputableNat f) (hκ : ComputableInLogSpace κ enc encNat) :
    ComputableInPL (redOfPair M enc κ f d)
      (encPair encOrderedTree enc) encBinCSPTD (fun p => κ p.2) := by
  let encP := encPair encOrderedTree enc
  let encQ := encPair encBits (encPair encNat enc)
  obtain ⟨F0, hF0_comp, hf_sp⟩ := ComputableNat.exists_inSpace_computable hf
  let F : ℕ → ℕ := fun m => F0 m + f m
  have hF_comp : ComputableNat F := hF0_comp.add hf
  let c : ℕ := d + 8
  have hc_pos : 1 ≤ c := by dsimp only [c]; omega
  let BsP (p : OrderedTree × α) : ℕ := F (κ p.2) + c * (Nat.log2 (encP p).length + 1)
  let BsQ (q : List Bool × (ℕ × α)) : ℕ :=
    (encNat q.2.1).length + F (κ q.2.2) + c * (Nat.log2 (encQ q).length + 1)
  have hlogP : ∀ p, Nat.log2 (encP p).length ≤ BsP p := fun p => by dsimp only [BsP, c]; nlinarith
  have hlogQ : ∀ q, Nat.log2 (encQ q).length ≤ BsQ q := fun q => by dsimp only [BsQ, c]; nlinarith
  -- Part A: Basic quantities on `p : OrderedTree × α` in space `BsP`
  have hwP_ls : ComputableInLogSpace (fun p : OrderedTree × α => encOrderedTree p.1)
      encP encBits := by
    obtain ⟨t, ct, h⟩ := ComputableInLogSpace.fst encOrderedTree enc
    exact ⟨t, ct, h⟩
  have hinpP : ComputableInLogSpace (fun p : OrderedTree × α => enc p.2) encP encBits :=
    ComputableInLogSpace.snd encOrderedTree enc
  have hwP_len : ∀ p, (encOrderedTree p.1).length ≤ (encP p).length := fun p => by
    simp only [encP, length_encPair]; omega
  have hinpP_len : ∀ p, (enc p.2).length ≤ (encP p).length := fun p => by
    simp only [encP, length_encPair]; omega
  have hκP : ComputableInLogSpace (fun p : OrderedTree × α => κ p.2) encP encNat :=
    hκ.comp (ComputableInLogSpace.snd encOrderedTree enc)
  have hfκP : ComputableInSpace (fun p : OrderedTree × α => f (κ p.2)) encP encNat BsP :=
    (hf_sp.comp_logSpace hκP).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [BsP, F, c]; nlinarith)
  have hLP : ComputableInSpace (fun p : OrderedTree × α => Nat.log2 (enc p.2).length + 1)
      encP encNat BsP :=
    budget_natSucc (computableInSpace_pushLen
      (computableInSpace_bitsLen_of_logSpace hinpP hinpP_len hlogP))
  have hSP : ComputableInSpace
      (fun p : OrderedTree × α => f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1))
      encP encNat BsP :=
    budget_natAdd hfκP (budget_natMul (budget_const d) hLP)
  have hKP : ComputableInSpace (fun p : OrderedTree × α => max (f (κ p.2)) 1) encP encNat BsP :=
    rs_natMax hfκP (budget_const 1)
  have hAUbP : ComputableInSpace
      (fun p : OrderedTree × α => max (f (κ p.2)) 1 * (Nat.log2 (enc p.2).length + 1))
      encP encNat BsP := budget_natMul hKP hLP
  have hSP_le : ∃ cs, ∀ p, f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1) ≤ cs * (BsP p + 1) :=
    ⟨1, fun p => by
      have h1 : f (κ p.2) ≤ F (κ p.2) := Nat.le_add_left _ _
      have h2 := rs_log2_mono (hinpP_len p)
      dsimp only [BsP, c]; nlinarith⟩
  have hLP_le : ∃ cL, ∀ p, Nat.log2 (enc p.2).length + 1 ≤ cL * (BsP p + 1) :=
    ⟨1, fun p => by have h2 := rs_log2_mono (hinpP_len p); dsimp only [BsP, c]; nlinarith⟩
  have hNP := computableInSpace_cfgCount (Fintype.card State) k hinpP hinpP_len hSP hSP_le hlogP
  have hDP := computableInSpace_domCount hNP hLP hAUbP hSP hfκP hLP_le hlogP
  have hwLenP := computableInSpace_bitsLen_of_logSpace hwP_ls hwP_len hlogP
  have hVP : ComputableInSpace
      (fun p : OrderedTree × α => redMaxV (encOrderedTree p.1) (max (f (κ p.2)) 1))
      encP encNat BsP :=
    budget_natMul hwLenP (budget_natSucc (budget_natMul (budget_const 3) hKP))
  have hVV_P := budget_natMul hVP hVP
  have hVD_P := budget_natMul hVP hDP
  have hVVDD_P := budget_natMul (budget_natMul hVV_P hDP) hDP
  -- Part B: Basic quantities on `q : List Bool × (ℕ × α)` in space `BsQ`
  have hidxQ : ComputableInSpace (fun q : List Bool × (ℕ × α) => q.2.1) encQ encNat BsQ := by
    have hls : ComputableInLogSpace (fun q : List Bool × (ℕ × α) => q.2.1) encQ encNat :=
      (ComputableInLogSpace.fst encNat enc).comp
        (ComputableInLogSpace.snd encBits (encPair encNat enc))
    obtain ⟨t, ct, ht⟩ := hls
    refine ⟨t, ct + 1, ht.mono (fun _ => le_rfl) fun q => ?_, fun q => ?_⟩
    · have := hlogQ q; nlinarith
    · have hle : (encNat q.2.1).length ≤ BsQ q := by dsimp only [BsQ]; omega
      calc (encNat q.2.1).length ≤ 1 * (BsQ q + 1) := by omega
        _ ≤ (ct + 1) * (BsQ q + 1) := Nat.mul_le_mul_right _ (Nat.le_add_left 1 ct)
  have hwQ_ls : ComputableInLogSpace (fun q : List Bool × (ℕ × α) => q.1) encQ encBits :=
    ComputableInLogSpace.fst encBits (encPair encNat enc)
  have hinpQ : ComputableInLogSpace (fun q : List Bool × (ℕ × α) => enc q.2.2) encQ encBits :=
    (ComputableInLogSpace.snd encNat enc).comp
      (ComputableInLogSpace.snd encBits (encPair encNat enc))
  have hwQ_len : ∀ q, q.1.length ≤ (encQ q).length := fun q => by
    simp only [encQ, length_encPair, encBits_apply]; omega
  have hinpQ_len : ∀ q, (enc q.2.2).length ≤ (encQ q).length := fun q => by
    simp only [encQ, length_encPair, encBits_apply]; omega
  have hκQ : ComputableInLogSpace (fun q : List Bool × (ℕ × α) => κ q.2.2) encQ encNat :=
    hκ.comp ((ComputableInLogSpace.snd encNat enc).comp
      (ComputableInLogSpace.snd encBits (encPair encNat enc)))
  have hfκQ : ComputableInSpace (fun q : List Bool × (ℕ × α) => f (κ q.2.2)) encQ encNat BsQ :=
    (hf_sp.comp_logSpace hκQ).weaken
      (.of_le_linear 1 0 fun q => by dsimp only [BsQ, F, c]; nlinarith)
  have hLQ : ComputableInSpace (fun q : List Bool × (ℕ × α) => Nat.log2 (enc q.2.2).length + 1)
      encQ encNat BsQ :=
    budget_natSucc (computableInSpace_pushLen
      (computableInSpace_bitsLen_of_logSpace hinpQ hinpQ_len hlogQ))
  have hSQ : ComputableInSpace
      (fun q : List Bool × (ℕ × α) => f (κ q.2.2) + d * (Nat.log2 (enc q.2.2).length + 1))
      encQ encNat BsQ :=
    budget_natAdd hfκQ (budget_natMul (budget_const d) hLQ)
  have hKQ : ComputableInSpace (fun q : List Bool × (ℕ × α) => max (f (κ q.2.2)) 1)
      encQ encNat BsQ := rs_natMax hfκQ (budget_const 1)
  have hADomQ : ComputableInSpace
      (fun q : List Bool × (ℕ × α) => f (κ q.2.2) * (Nat.log2 (enc q.2.2).length + 1))
      encQ encNat BsQ := budget_natMul hfκQ hLQ
  have hAUbQ : ComputableInSpace
      (fun q : List Bool × (ℕ × α) => max (f (κ q.2.2)) 1 * (Nat.log2 (enc q.2.2).length + 1))
      encQ encNat BsQ := budget_natMul hKQ hLQ
  have hSQ_le : ∃ cs, ∀ q, f (κ q.2.2) + d * (Nat.log2 (enc q.2.2).length + 1) ≤
      cs * (BsQ q + 1) :=
    ⟨1, fun q => by
      have h1 : f (κ q.2.2) ≤ F (κ q.2.2) := Nat.le_add_left _ _
      have h2 := rs_log2_mono (hinpQ_len q)
      dsimp only [BsQ, c]; nlinarith⟩
  have hLQ_le : ∃ cL, ∀ q, Nat.log2 (enc q.2.2).length + 1 ≤ cL * (BsQ q + 1) :=
    ⟨1, fun q => by have h2 := rs_log2_mono (hinpQ_len q); dsimp only [BsQ, c]; nlinarith⟩
  have hNQ := computableInSpace_cfgCount (Fintype.card State) k hinpQ hinpQ_len hSQ hSQ_le hlogQ
  have hDQ := computableInSpace_domCount hNQ hLQ hAUbQ hSQ hfκQ hLQ_le hlogQ
  have hwLenQ := computableInSpace_bitsLen_of_logSpace hwQ_ls hwQ_len hlogQ
  have hSlotQ : ComputableInSpace
      (fun q : List Bool × (ℕ × α) => redSlotCount (max (f (κ q.2.2)) 1)) encQ encNat BsQ :=
    budget_natSucc (budget_natMul (budget_const 3) hKQ)
  have hVQ : ComputableInSpace
      (fun q : List Bool × (ℕ × α) => redMaxV q.1 (max (f (κ q.2.2)) 1)) encQ encNat BsQ :=
    budget_natMul hwLenQ hSlotQ
  -- Part C: Stream all 5 lists + forest.depth into `ComputableInPL`
  have hVerts : ComputableInPL (fun p => (redOfPair M enc κ f d p).csp.graph.vertices)
      encP (encList encNat) (fun p => κ p.2) :=
    (computableInPL_filterMap_swapped hF_comp hc_pos hVP
      (computableInSpace_redIsVertex hKQ hidxQ hlogQ) hidxQ).congr_fun fun p => by
        unfold redOfPair; simp only [redBuildBinCSPTD_eq]
        exact filter_eq_filterMap _ _
  have hu1E := budget_natDiv hidxQ hVQ
  have hu2E := budget_natMod hidxQ hVQ
  have hEdges : ComputableInPL (fun p => (redOfPair M enc κ f d p).csp.graph.edges)
      encP (encList (encPair encNat encNat)) (fun p => κ p.2) :=
    (computableInPL_filterMap_swapped hF_comp hc_pos hVV_P
      (computableInSpace_redHasEdge hKQ hu1E hu2E hlogQ).2.2.2
      (budget_prod hu1E hu2E)).congr_fun fun p => by
        unfold redOfPair; simp only [redBuildBinCSPTD_eq]
  have huD := budget_natDiv hidxQ hDQ
  have hcD := budget_natMod hidxQ hDQ
  have hDoms : ComputableInPL (fun p => (redOfPair M enc κ f d p).csp.domains)
      encP (encList (encPair encNat encNat)) (fun p => κ p.2) :=
    (computableInPL_filterMap_swapped hF_comp hc_pos hVD_P
      (rs_boolAnd (computableInSpace_redIsVertex hKQ huD hlogQ)
        (computableInSpace_redInDom M hinpQ hinpQ_len hSQ hSQ hNQ hLQ hADomQ hAUbQ hfκQ hKQ
          huD hcD hSQ_le hLQ_le hlogQ))
      (budget_prod huD hcD)).congr_fun fun p => by
        unfold redOfPair; simp only [redBuildBinCSPTD_eq]
  have hr1C := budget_natDiv hidxQ hDQ
  have hc2C := budget_natMod hidxQ hDQ
  have hr2C := budget_natDiv hr1C hDQ
  have hc1C := budget_natMod hr1C hDQ
  have hu1C := budget_natDiv hr2C hVQ
  have hu2C := budget_natMod hr2C hVQ
  have hCons : ComputableInPL (fun p => (redOfPair M enc κ f d p).csp.constraints)
      encP (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) (fun p => κ p.2) :=
    (computableInPL_filterMap_swapped hF_comp hc_pos hVVDD_P
      (computableInSpace_redEdgeAllows M hinpQ hinpQ_len hSQ hSQ hNQ hLQ hADomQ hAUbQ hfκQ hKQ
        hu1C hu2C hc1C hc2C hSQ_le hSQ_le hLQ_le hlogQ)
      (budget_prod (budget_prod hu1C hu2C) (budget_prod hc1C hc2C))).congr_fun fun p => by
        unfold redOfPair; simp only [redBuildBinCSPTD_eq]
  have hPars : ComputableInPL (fun p => (redOfPair M enc κ f d p).forest.parents)
      encP (encList (encPair encNat encNat)) (fun p => κ p.2) :=
    (computableInPL_filterMap_swapped hF_comp hc_pos hVP
      (computableInSpace_redIsVertex hKQ hidxQ hlogQ)
      (budget_prod hidxQ (computableInSpace_redParent hKQ hidxQ hlogQ))).congr_fun fun p => by
        unfold redOfPair; simp only [redBuildBinCSPTD_eq]
  have hDepth : ComputableInPL (fun p => (redOfPair M enc κ f d p).forest.depth)
      encP encNat (fun p => κ p.2) := by
    have hsp : ComputableInSpace
        (fun p : OrderedTree × α => 3 * (max (f (κ p.2)) 1) ^ 2 + max (f (κ p.2)) 1)
        encP encNat BsP :=
      (budget_natAdd (budget_natMul (budget_const 3) (budget_natMul hKP hKP)) hKP).of_enc_eq
        fun p => congrArg encNat (by ring)
    exact (ComputableInPL.of_inSpace (κ := fun p : OrderedTree × α => κ p.2) hF_comp hsp).congr_fun
      fun p => by unfold redOfPair; simp only [redBuildBinCSPTD_eq]
  have hGraph : ComputableInPL (fun p => (redOfPair M enc κ f d p).csp.graph)
      encP encGraph (fun p => κ p.2) :=
    (hVerts.pair hEdges).congr fun _ => rfl
  have hCSP : ComputableInPL (fun p => (redOfPair M enc κ f d p).csp)
      encP encBinCSP (fun p => κ p.2) :=
    (hGraph.pair (hDoms.pair hCons)).congr fun _ => rfl
  have hForest : ComputableInPL (fun p => (redOfPair M enc κ f d p).forest)
      encP encElimForestData (fun p => κ p.2) :=
    (hPars.pair hDepth).congr fun _ => rfl
  exact (hCSP.pair hForest).congr fun _ => rfl

/-- Full `ComputableInPL` certificate for `redMap` in Lemma `lem:regular-reduction`. -/
public theorem computableInPL_redMap {k : ℕ} {State α : Type} [Fintype State]
    (M : AROSM k State) {enc : α ↪ List Bool} {κ : α → ℕ}
    {Tfam : ℕ × ℕ → OrderedTree} {f : ℕ → ℕ} {d : ℕ}
    (hf : ComputableNat f) (hκ : ComputableInLogSpace κ enc encNat)
    (hTfam : ComputableInPL Tfam (encPair encUnary encNat) encOrderedTree Prod.snd) :
    ComputableInPL (redMap M enc κ Tfam f d) enc encBinCSPTD κ := by
  have hbits : ComputableInLogSpace (fun a : α => enc a) enc encBits := by
    obtain ⟨t, c, h⟩ := ComputableInLogSpace.id (encIn := enc)
    exact ⟨t, c, h⟩
  have hlenU : ComputableInLogSpace (fun a : α => (enc a).length) enc encUnary :=
    ComputableInLogSpace.bitsLength.comp hbits
  have harg : ComputableInPL (fun a : α => ((enc a).length, κ a))
      enc (encPair encUnary encNat) κ :=
    (rs_logSpace_to_pl hlenU).pair (rs_logSpace_to_pl hκ)
  have htree : ComputableInPL (fun a : α => Tfam ((enc a).length, κ a)) enc encOrderedTree κ :=
    hTfam.comp harg ComputableNat.id (fun _ => le_rfl)
  have hpair : ComputableInPL (fun a : α => (Tfam ((enc a).length, κ a), a))
      enc (encPair encOrderedTree enc) κ :=
    htree.pair ComputableInPL.id
  exact (computableInPL_redOfPair M hf hκ).comp hpair ComputableNat.id (fun _ => le_rfl)

end Papers.arxiv_2208_12543
