module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v1),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Halting
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Turing Machine Computation Histories and Context-Free Step Grammars
Constructs a fixed finite Post-Turing machine (`TM0`) with undecidable halting problem and encodes
its forward and reversed single-step configuration transitions as context-free productions over a
finite terminal alphabet, providing the step-grammar foundation for Section 6.2 of Tim S. Lyon
(`arXiv:2210.17139v1`), following Fariñas del Cerro and Penttonen (*Grammar Logics*, 1988,
Theorem 3.1), under standard Lean axioms.
## Source correspondence
* Section 6.2 context-free computation-history grammar (`body-6.tex:96, 480-486`,
  `[CerPen88, Theorem 3.1]`) -> `incBinaryBits`, `UndecCfg`, `undecCfgStep`,
  `undec_even_cfgStep_undecidable`, `UndecTermSym`, `UndecSym`, `undecProds`, `UndecDerives`,
  `undecDerives_evenTop_iff`, `undecDerives_oddTop_iff`
-/

public section
namespace Papers.arxiv_2210_17139
/-- Little-endian binary successor on `Bool` bit-lists for Turing machine input encodings. -/
def incBinaryBits : List Bool → List Bool
  | [] => [true] | false :: bs => true :: bs | true :: bs => false :: incBinaryBits bs
/-- Binary successor of `[]` is `[true]`. -/
@[simp] theorem incBinaryBits_nil : incBinaryBits [] = [true] := by rfl
/-- Binary successor flips a leading `false` to `true`. -/
@[simp] theorem incBinaryBits_false (bs : List Bool) : incBinaryBits (false :: bs) = true :: bs :=
  by rfl
/-- Binary successor carries past a leading `true`. -/
@[simp] theorem incBinaryBits_true (bs : List Bool) :
    incBinaryBits (true :: bs) = false :: incBinaryBits bs := by rfl
/-- Finite tape-cell alphabet for the Post-Turing machine reduction. -/
structure UndecTapeSym where
  /-- Head-return marker bit from the multi-stack reduction. -/
  mark : Bool
  /-- Contents of the four simulated stacks at the current cell. -/
  cells : Fin 4 → Option (Fin 4)
/-- Default blank tape cell with `false` marker and empty stack entries. -/
instance instInhabitedUndecTapeSym : Inhabited UndecTapeSym := ⟨⟨false, fun _ => none⟩⟩
/-- Finite enumeration of `UndecTapeSym`. -/
instance instFintypeUndecTapeSym : Fintype UndecTapeSym :=
  Fintype.ofEquiv (Bool × (Fin 4 → Option (Fin 4)))
    ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.1, x.2), fun _ => rfl, fun _ => rfl⟩

section FiniteTM0
private def haltPartFun (e : ℕ) : Part ℕ := (Denumerable.ofNat Nat.Partrec.Code e).eval 0
private theorem haltPartFun_partrec : Partrec haltPartFun :=
  Nat.Partrec.Code.eval_part.comp (Primrec.ofNat Nat.Partrec.Code).to_comp (Computable.const 0)
private theorem haltPartFun_undecidable : ¬ ComputablePred (fun e : ℕ => (haltPartFun e).Dom)
    := by
  intro ⟨hdec, hcomp⟩
  have hp : ComputablePred (fun c : Nat.Partrec.Code => (haltPartFun (Encodable.encode c)).Dom) :=
    ⟨fun c => hdec (Encodable.encode c), hcomp.comp Primrec.encode.to_comp⟩
  exact ComputablePred.halting_problem 0 (hp.of_eq fun c => by simp [haltPartFun])
private noncomputable def uCode : Turing.ToPartrec.Code := Classical.choose
    (Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr haltPartFun_partrec))
private theorem uCode_eval_dom (e : ℕ) : (uCode.eval [e]).Dom ↔ (haltPartFun e).Dom := by
  have hev : uCode.eval [e] = pure <$> haltPartFun e := Classical.choose_spec
    (Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr haltPartFun_partrec))
    (e ::ᵥ List.Vector.nil)
  rw [hev]; simp
private def k2Equiv : Turing.PartrecToTM2.K' ≃ Fin 4 where
  toFun | .main => 0 | .rev => 1 | .aux => 2 | .stack => 3
  invFun | 0 => .main | 1 => .rev | 2 => .aux | 3 => .stack
  left_inv x := by cases x <;> rfl
  right_inv | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
private def g2Equiv : Turing.PartrecToTM2.Γ' ≃ Fin 4 where
  toFun | .consₗ => 0 | .cons => 1 | .bit0 => 2 | .bit1 => 3
  invFun | 0 => .consₗ | 1 => .cons | 2 => .bit0 | 3 => .bit1
  left_inv x := by cases x <;> rfl
  right_inv | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
private abbrev Γ₁Raw := Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ => Turing.PartrecToTM2.Γ')
private def tapeMapFwd : Turing.PointedMap Γ₁Raw UndecTapeSym where
  f x := ⟨x.1, fun i => (x.2 (k2Equiv.symm i)).map g2Equiv⟩
  map_pt' := rfl
private def tapeMapBwd : Turing.PointedMap UndecTapeSym Γ₁Raw where
  f x := (x.mark, fun k => (x.cells (k2Equiv k)).map g2Equiv.symm)
  map_pt' := rfl
private theorem tapeMap_rightInv : Function.RightInverse tapeMapFwd tapeMapBwd := by
  rintro ⟨b, s⟩; refine Prod.ext rfl (funext fun k => ?_)
  change (Option.map g2Equiv (s (k2Equiv.symm (k2Equiv k)))).map g2Equiv.symm = s k
  rw [Equiv.symm_apply_apply]; cases s k with | none => rfl | some _ => simp
@[instance_reducible]
private noncomputable def inhΛ₂ : Inhabited Turing.PartrecToTM2.Λ' :=
  ⟨Turing.PartrecToTM2.trNormal uCode .halt⟩
private noncomputable instance instInhΛ₁ :
    Inhabited (Turing.TM2to1.Λ' Turing.PartrecToTM2.K' (fun _ => Turing.PartrecToTM2.Γ')
      Turing.PartrecToTM2.Λ' (Option Turing.PartrecToTM2.Γ')) :=
  @Turing.TM2to1.Λ'.inhabited _ _ _ _ inhΛ₂
private noncomputable def rawM₁ :=
  Turing.TM2to1.tr (K := Turing.PartrecToTM2.K') (Γ := fun _ => Turing.PartrecToTM2.Γ')
    (Λ := Turing.PartrecToTM2.Λ') (σ := Option Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.tr
private noncomputable def rawS₁ :=
  Turing.TM2to1.trSupp Turing.PartrecToTM2.tr (Turing.PartrecToTM2.codeSupp uCode .halt)
private theorem rawM₁_supports : Turing.TM1.Supports rawM₁ rawS₁ :=
  @Turing.TM2to1.tr_supports _ _ _ _ _ Turing.PartrecToTM2.tr inhΛ₂ _
    (Turing.PartrecToTM2.tr_supports uCode .halt)
private noncomputable def rawM₀ : Turing.TM0.Machine Γ₁Raw (Turing.TM1to0.Λ' rawM₁) :=
  Turing.TM1to0.tr rawM₁
private noncomputable def rawS₀ : Finset (Turing.TM1to0.Λ' rawM₁) :=
  Turing.TM1to0.trStmts rawM₁ rawS₁
private theorem rawM₀_supports : Turing.TM0.Supports rawM₀ ↑rawS₀ :=
  Turing.TM1to0.tr_supports rawM₁ rawM₁_supports
/-- Predecessor of the state-set cardinality of the fixed universal `TM0` machine. -/
noncomputable def undecNumStatesPred : ℕ := rawS₀.card - 1
private theorem rawS₀_card_eq : Fintype.card { q // q ∈ rawS₀ } = undecNumStatesPred + 1 := by
  rw [Fintype.card_coe]
  exact (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨_, rawM₀_supports.1⟩)).symm
/-- Finite control-state type of the fixed universal `TM0` machine. -/
abbrev UndecStateSym := Fin (undecNumStatesPred + 1)
private noncomputable def stateEquiv : { q // q ∈ rawS₀ } ≃ UndecStateSym := by
  classical
  let e₀ := (Fintype.equivFin { q // q ∈ rawS₀ }).trans (finCongr rawS₀_card_eq)
  exact e₀.trans (Equiv.swap (e₀ ⟨default, rawM₀_supports.1⟩) 0)
private noncomputable def stateMapFwd :
    Turing.PointedMap (Turing.TM1to0.Λ' rawM₁) UndecStateSym where
  f q := by classical exact if h : q ∈ rawS₀ then stateEquiv ⟨q, h⟩ else 0
  map_pt' := by classical simp [stateEquiv]
private noncomputable def stateMapBwd (s : UndecStateSym) : Turing.TM1to0.Λ' rawM₁ :=
  (stateEquiv.symm s).1
private theorem stateMap_leftInv :
    ∀ q ∈ (rawS₀ : Set (Turing.TM1to0.Λ' rawM₁)), stateMapBwd (stateMapFwd q) = q := by
  classical intro q hq; have hq' : q ∈ rawS₀ := hq; simp [stateMapFwd, stateMapBwd, hq']
private noncomputable def uTM : Turing.TM0.Machine UndecTapeSym UndecStateSym :=
  rawM₀.map tapeMapFwd tapeMapBwd stateMapFwd stateMapBwd
private def uInp (e : ℕ) : List UndecTapeSym :=
  (Turing.TM2to1.trInit (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
    (Turing.PartrecToTM2.trList [e])).map tapeMapFwd
private theorem uTM_eval_dom (e : ℕ) :
    (Turing.TM0.eval uTM (uInp e)).Dom ↔ (haltPartFun e).Dom := by
  let l₁ := Turing.TM2to1.trInit (Γ := fun _ => Turing.PartrecToTM2.Γ')
    Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList [e])
  have hresp := rawM₀.map_respects tapeMapFwd tapeMapBwd stateMapFwd stateMapBwd
    rawM₀_supports tapeMap_rightInv stateMap_leftInv
  have hinit : (Turing.TM0.init l₁ : Turing.TM0.Cfg Γ₁Raw (Turing.TM1to0.Λ' rawM₁)).q ∈
      (rawS₀ : Set _) ∧ Turing.TM0.Cfg.map tapeMapFwd stateMapFwd
        (Turing.TM0.init l₁ : Turing.TM0.Cfg Γ₁Raw (Turing.TM1to0.Λ' rawM₁)) =
      Turing.TM0.init (uInp e) :=
    ⟨rawM₀_supports.1, Turing.TM0.map_init tapeMapFwd stateMapFwd l₁⟩
  have hdom0 : (Turing.TM0.eval uTM (uInp e)).Dom ↔ (Turing.TM0.eval rawM₀ l₁).Dom := by
    simp only [Turing.TM0.eval, Part.map_Dom]; exact StateTransition.tr_eval_dom hresp hinit
  have hdom1 : (Turing.TM0.eval rawM₀ l₁).Dom ↔ (Turing.TM1.eval rawM₁ l₁).Dom := by
    rw [rawM₀, Turing.TM1to0.tr_eval rawM₁ l₁]
  have hdom2 := @Turing.TM2to1.tr_eval_dom _ _ _ _ _ Turing.PartrecToTM2.tr inhΛ₂ _
    Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList [e])
  have hinit2 : @Turing.TM2.init _ (fun _ => Turing.PartrecToTM2.Γ') _
      (Option Turing.PartrecToTM2.Γ') inhΛ₂ _ _ Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList [e]) = Turing.PartrecToTM2.init uCode [e] := by
    unfold Turing.TM2.init Turing.PartrecToTM2.init; congr 1; funext k; cases k <;> rfl
  have hdom3 : (@Turing.TM2.eval _ (fun _ => Turing.PartrecToTM2.Γ') _
      (Option Turing.PartrecToTM2.Γ') inhΛ₂ _ _ Turing.PartrecToTM2.tr
      Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList [e])).Dom ↔
      (uCode.eval [e]).Dom := by
    unfold Turing.TM2.eval; rw [hinit2, Turing.PartrecToTM2.tr_eval]; exact Iff.rfl
  exact hdom0.trans (hdom1.trans (hdom2.trans (hdom3.trans (uCode_eval_dom e))))
private def bitToΓ₂ (b : Bool) : Turing.PartrecToTM2.Γ' := cond b .bit1 .bit0
private def incΓ₂ : List Turing.PartrecToTM2.Γ' → List Turing.PartrecToTM2.Γ'
  | [] => [.bit1] | .bit0 :: gs => .bit1 :: gs | .bit1 :: gs => .bit0 :: incΓ₂ gs
  | g :: gs => g :: gs
private theorem map_incBinaryBits (bs : List Bool) :
    (incBinaryBits bs).map bitToΓ₂ = incΓ₂ (bs.map bitToΓ₂) := by
  induction bs with
  | nil => rfl
  | cons b _ ih => cases b <;> simp [incBinaryBits, bitToΓ₂, incΓ₂, ih]
private theorem trPosNum_succ (p : PosNum) :
    Turing.PartrecToTM2.trPosNum p.succ = incΓ₂ (Turing.PartrecToTM2.trPosNum p) := by
  induction p with
  | one | bit0 _ => rfl
  | bit1 _ ih => simp [PosNum.succ, Turing.PartrecToTM2.trPosNum, incΓ₂, ih]
private theorem trNat_eq_incBinaryBits (e : ℕ) :
    Turing.PartrecToTM2.trNat e = (incBinaryBits^[e] []).map bitToΓ₂ := by
  induction e with
  | zero => simp [Turing.PartrecToTM2.trNat_zero]
  | succ e ih =>
    rw [Function.iterate_succ_apply', map_incBinaryBits, ← ih]
    simp only [Turing.PartrecToTM2.trNat, Nat.cast_succ, Num.add_one, Num.succ]
    cases (e : Num) with | zero => rfl | pos p => exact trPosNum_succ p
private def uInpHead : UndecTapeSym :=
  tapeMapFwd.f (true, Function.update (fun _ => none) Turing.PartrecToTM2.K'.main (some .cons))
private def uInpElem (b : Bool) : UndecTapeSym :=
  tapeMapFwd.f (false, Function.update (fun _ => none) Turing.PartrecToTM2.K'.main
    (some (bitToΓ₂ b)))
private theorem trInit_map_snoc_cons (gs : List Turing.PartrecToTM2.Γ') :
    (Turing.TM2to1.trInit (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
      (gs ++ [Turing.PartrecToTM2.Γ'.cons])).map tapeMapFwd =
      uInpHead :: (gs.reverse.map fun a =>
        tapeMapFwd.f (false, Function.update (fun _ => none) Turing.PartrecToTM2.K'.main
          (some a))) := by
  let mkE : Turing.PartrecToTM2.Γ' →
      Bool × ((k : Turing.PartrecToTM2.K') → Option ((fun _ => Turing.PartrecToTM2.Γ') k)) :=
    fun a => (false, Function.update (fun _ => none) Turing.PartrecToTM2.K'.main (some a))
  change List.map tapeMapFwd.f (let L' := (gs ++ [Turing.PartrecToTM2.Γ'.cons]).reverse.map mkE
    (true, L'.headI.2) :: L'.tail) = _
  rw [List.reverse_append]; erw [List.map_cons, List.map_map]; rfl
private theorem uInp_eq (e : ℕ) :
    uInp e = uInpHead :: ((incBinaryBits^[e] []).reverse.map uInpElem) := by
  change (Turing.TM2to1.trInit (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
    (Turing.PartrecToTM2.trNat e ++ [Turing.PartrecToTM2.Γ'.cons])).map tapeMapFwd = _
  rw [trInit_map_snoc_cons, trNat_eq_incBinaryBits, ← List.map_reverse, List.map_map]; rfl
/-- Explicit finite-window configuration of the universal `TM0` machine, allowing blank cells on
either side and recording halting via `state = none`. -/
structure UndecCfg where
  /-- Reversed tape prefix to the left of the head. -/
  left : List UndecTapeSym
  /-- Active control state, or `none` once halted. -/
  state : Option UndecStateSym
  /-- Symbol currently scanned under the head. -/
  head : UndecTapeSym
  /-- Tape suffix to the right of the head. -/
  right : List UndecTapeSym
private def UndecCfg.toTape (C : UndecCfg) : Turing.Tape UndecTapeSym :=
  ⟨C.head, Turing.ListBlank.mk C.left, Turing.ListBlank.mk C.right⟩
/-- Initial explicit configuration of the universal `TM0` machine on input `e`. -/
noncomputable def undecInitCfg (e : ℕ) : UndecCfg :=
  ⟨[], some default, (uInp e).headI, (uInp e).tail⟩
/-- Total single-step transition of `UndecCfg`, stuttering once `state = none`. -/
noncomputable def undecCfgStep (C : UndecCfg) : UndecCfg := match C.state with
  | none => C
  | some q => match uTM q C.head with
    | none => ⟨C.left, none, C.head, C.right⟩
    | some (q', .write b) => ⟨C.left, some q', b, C.right⟩
    | some (q', .move .left) => ⟨C.left.tail, some q', C.left.headI, C.head :: C.right⟩
    | some (q', .move .right) => ⟨C.head :: C.left, some q', C.right.headI, C.right.tail⟩
private theorem cfgStep_iterate_none {C : UndecCfg} (h : C.state = none) :
    ∀ m : ℕ, (undecCfgStep^[m] C).state = none
  | 0 => h
  | m + 1 => by
    have hc : undecCfgStep C = C := by cases C; cases h; rfl
    rw [Function.iterate_succ_apply, hc]; exact cfgStep_iterate_none h m
private theorem tm0_step_none (L : List UndecTapeSym) (q : UndecStateSym) (a : UndecTapeSym)
    (R : List UndecTapeSym) (hm : uTM q a = none) :
    Turing.TM0.step uTM ⟨q, (UndecCfg.mk L (some q) a R).toTape⟩ = none ∧
    (undecCfgStep ⟨L, some q, a, R⟩).state = none := by
  simp [Turing.TM0.step, UndecCfg.toTape, undecCfgStep, hm]
private theorem tm0_step_some (L : List UndecTapeSym) (q q' : UndecStateSym) (a : UndecTapeSym)
    (R : List UndecTapeSym) (s : Turing.TM0.Stmt UndecTapeSym) (hm : uTM q a = some (q', s)) :
    Turing.TM0.step uTM ⟨q, (UndecCfg.mk L (some q) a R).toTape⟩ =
    some ⟨q', (undecCfgStep ⟨L, some q, a, R⟩).toTape⟩ ∧
    (undecCfgStep ⟨L, some q, a, R⟩).state = some q' := by
  rcases s with d | b
  · cases d <;> simp [Turing.TM0.step, UndecCfg.toTape, undecCfgStep, hm, Turing.Tape.move]
  · simp [Turing.TM0.step, UndecCfg.toTape, undecCfgStep, hm, Turing.Tape.write]
private theorem reaches_to_cfgStep {c₁ c₂ : Turing.TM0.Cfg UndecTapeSym UndecStateSym}
    (hr : StateTransition.Reaches (Turing.TM0.step uTM) c₁ c₂)
    (hnone : Turing.TM0.step uTM c₂ = none) :
    ∀ (C : UndecCfg), c₁ = ⟨c₁.q, C.toTape⟩ → C.state = some c₁.q →
    ∃ n ≥ 1, (undecCfgStep^[n] C).state = none := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rintro ⟨L, _, a, R⟩ hcfg rfl
    rcases hm : uTM c₂.q a with _ | ⟨q', s⟩
    · exact ⟨1, le_rfl, (tm0_step_none L c₂.q a R hm).2⟩
    · have h1 := (tm0_step_some L c₂.q q' a R s hm).1; rw [← hcfg, hnone] at h1; cases h1
  | @head x y hxy _ ih =>
    rintro ⟨L, _, a, R⟩ hcfg rfl; have hxy' : Turing.TM0.step uTM x = some y := hxy
    rcases hm : uTM x.q a with _ | ⟨q', s⟩
    · have h1 := (tm0_step_none L x.q a R hm).1; rw [← hcfg, hxy'] at h1; cases h1
    · obtain ⟨h1, h2⟩ := tm0_step_some L x.q q' a R s hm
      rw [← hcfg, hxy'] at h1; cases Option.some.inj h1
      rcases ih (undecCfgStep ⟨L, some x.q, a, R⟩) rfl h2 with ⟨n, _, hfin⟩
      exact ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply]⟩
private theorem cfgStep_to_evalDom :
    ∀ (n : ℕ) (C : UndecCfg) (q : UndecStateSym), C.state = some q →
      (undecCfgStep^[n] C).state = none →
      (StateTransition.eval (Turing.TM0.step uTM) ⟨q, C.toTape⟩).Dom
  | 0, C, _, hst, hnone => by rw [Function.iterate_zero_apply, hst] at hnone; cases hnone
  | n + 1, ⟨L, _, a, R⟩, q, rfl, hnone => by
    rcases hm : uTM q a with _ | ⟨q', s⟩
    · exact Part.dom_iff_mem.mpr
        ⟨_, StateTransition.mem_eval.mpr ⟨.refl, (tm0_step_none L q a R hm).1⟩⟩
    · obtain ⟨h1, h2⟩ := tm0_step_some L q q' a R s hm
      rw [Function.iterate_succ_apply] at hnone
      rw [StateTransition.reaches_eval (Relation.ReflTransGen.single h1)]
      exact cfgStep_to_evalDom n (undecCfgStep ⟨L, some q, a, R⟩) q' h2 hnone
/-- Reaching a halted configuration from `undecInitCfg e` in an even positive number of steps is
undecidable over `e : ℕ`. -/
theorem undec_even_cfgStep_undecidable : ¬ ComputablePred
      (fun e : ℕ => ∃ k ≥ 1, (undecCfgStep^[2 * k] (undecInitCfg e)).state = none) := by
  refine fun h => haltPartFun_undecidable (h.of_eq fun e => ?_)
  rw [← uTM_eval_dom]; simp only [Turing.TM0.eval, Part.map_Dom]
  have hinit : (Turing.TM0.init (uInp e) : Turing.TM0.Cfg UndecTapeSym UndecStateSym) =
      ⟨default, (undecInitCfg e).toTape⟩ := rfl
  rw [hinit]; refine ⟨fun ⟨k, _, hk⟩ => cfgStep_to_evalDom (2 * k) (undecInitCfg e) default rfl hk,
    fun hdom => ?_⟩
  rcases Part.dom_iff_mem.mp hdom with ⟨_, hmem⟩
  rcases StateTransition.mem_eval.mp hmem with ⟨hr, hnone⟩
  rcases reaches_to_cfgStep hr hnone (undecInitCfg e) rfl rfl with ⟨n, hn, hst⟩
  exact ⟨n, hn, by rw [Nat.two_mul n, Function.iterate_add_apply]; exact cfgStep_iterate_none hst n⟩

/-- Structural decomposition of `undecInitCfg e` in terms of `incBinaryBits` and fixed tape
symbols. -/
theorem undecInitCfg_decomp : ∃ (h₀ b₀ b₁ : UndecTapeSym), ∀ e : ℕ, undecInitCfg e =
      ⟨[], some default, h₀, (incBinaryBits^[e] []).reverse.map fun b => cond b b₁ b₀⟩ := by
  refine ⟨uInpHead, uInpElem false, uInpElem true, fun e => ?_⟩
  simp only [undecInitCfg, uInp_eq, List.headI_cons, List.tail_cons]
  congr 1; apply List.map_congr_left; intro b _; cases b <;> rfl

end FiniteTM0

section ComputationHistoryCFG
/-- Terminal alphabet for computation-history words: tape cells, head-state pairs, and block
separators. -/
inductive UndecTermSym
  | cell (a : UndecTapeSym) | head (q : Option UndecStateSym) (a : UndecTapeSym) | sep
/-- Finite enumeration of `UndecTermSym`. -/
noncomputable instance instFintypeUndecTermSym : Fintype UndecTermSym :=
  Fintype.ofEquiv (UndecTapeSym ⊕ (Option UndecStateSym × UndecTapeSym) ⊕ Unit)
    { toFun := fun | .inl a => .cell a | .inr (.inl (q, a)) => .head q a | .inr (.inr ()) => .sep
      invFun := fun | .cell a => .inl a | .head q a => .inr (.inl (q, a)) | .sep => .inr (.inr ())
      left_inv := fun s => by rcases s with a | ⟨q, a⟩ | ⟨⟩ <;> rfl
      right_inv := fun t => by cases t <;> rfl }
/-- Combined terminal and nonterminal symbol alphabet of the two computation-history context-free
grammars together with the universal terminal-closure nonterminal `uUniv`. -/
inductive UndecSym
  | term (t : UndecTermSym) | uUniv | pCenter | pEvenInner | pEvenTop | pOddInner | pOddTop
  | haltTail | haltBlock | s1 | s2
/-- Finite enumeration of `UndecSym`. -/
noncomputable instance instFintypeUndecSym : Fintype UndecSym :=
  Fintype.ofEquiv (UndecTermSym ⊕ Fin 10)
    { toFun := fun
        | .inl t => .term t | .inr 0 => .uUniv | .inr 1 => .pCenter | .inr 2 => .pEvenInner
        | .inr 3 => .pEvenTop | .inr 4 => .pOddInner | .inr 5 => .pOddTop | .inr 6 => .haltTail
        | .inr 7 => .haltBlock | .inr 8 => .s1 | .inr 9 => .s2
      invFun := fun
        | .term t => .inl t | .uUniv => .inr 0 | .pCenter => .inr 1 | .pEvenInner => .inr 2
        | .pEvenTop => .inr 3 | .pOddInner => .inr 4 | .pOddTop => .inr 5 | .haltTail => .inr 6
        | .haltBlock => .inr 7 | .s1 => .inr 8 | .s2 => .inr 9
      left_inv := fun x => by
        (rcases x with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> try rfl); omega
      right_inv := fun s => by cases s <;> rfl }
/-- Injective natural-number index of each grammar symbol for modal action naming. -/
noncomputable def undecEncSym (s : UndecSym) : ℕ := (Fintype.equivFin UndecSym s).1
/-- `undecEncSym` is injective. -/
theorem undecEncSym_inj : Function.Injective undecEncSym :=
  fun _ _ h => (Fintype.equivFin UndecSym).injective (Fin.ext h)
/-- Terminal-word encoding of a single machine configuration `C`. -/
noncomputable def undecEncCfg (C : UndecCfg) : List UndecTermSym :=
  (C.left.reverse.map .cell) ++ [.head C.state C.head] ++ (C.right.map .cell)
/-- Definitional expansion of `undecEncCfg`. -/
theorem undecEncCfg_def (C : UndecCfg) :
    undecEncCfg C = (C.left.reverse.map .cell) ++ [.head C.state C.head] ++ (C.right.map .cell) :=
  by rfl
private noncomputable def allTape : List UndecTapeSym := Finset.univ.toList
private noncomputable def allState : List UndecStateSym := Finset.univ.toList
private noncomputable def allTerms : List UndecTermSym := Finset.univ.toList
private noncomputable def allSyms : List UndecSym := Finset.univ.toList
@[simp] private theorem mem_allTape (a : UndecTapeSym) : a ∈ allTape :=
  Finset.mem_toList.mpr (Finset.mem_univ a)
@[simp] private theorem mem_allState (q : UndecStateSym) : q ∈ allState :=
  Finset.mem_toList.mpr (Finset.mem_univ q)
@[simp] private theorem mem_allTerms (t : UndecTermSym) : t ∈ allTerms :=
  Finset.mem_toList.mpr (Finset.mem_univ t)
@[simp] private theorem mem_allSyms (s : UndecSym) : s ∈ allSyms :=
  Finset.mem_toList.mpr (Finset.mem_univ s)
private noncomputable def dirInnerStep (swapDir : Bool) (q : UndecStateSym)
    (a : UndecTapeSym) : List (List UndecSym) :=
  match uTM q a with
  | none => [[.term (.head (some q) a), .pCenter, .term (.head none a)]]
  | some (q', .write b) => [[.term (.head (some q) a), .pCenter, .term (.head (some q') b)]]
  | some (q', .move d) =>
    if (d == .left) != swapDir then
      allTape.map fun b => [.term (.cell b), .term (.head (some q) a), .pCenter,
        .term (.cell a), .term (.head (some q') b)]
    else
      [.term (.head (some q) a), .term .sep, .term (.head (some q') default), .term (.cell a)] ::
      allTape.map fun b => [.term (.head (some q) a), .term (.cell b), .pCenter,
        .term (.head (some q') b), .term (.cell a)]
private noncomputable def dirTopStep (swapDir : Bool) (q : UndecStateSym)
    (a : UndecTapeSym) : List (List UndecSym) :=
  match uTM q a with
  | some (q', .move d) => if (d == .left) != swapDir then
      [[.term (.head (some q) a), .pCenter, .term (.cell a), .term (.head (some q') default)]]
    else []
  | _ => []
/-- Right-hand sides of the context-free production rules for each grammar symbol. -/
noncomputable def undecRulesFor : UndecSym → List (List UndecSym)
  | .term _ => []
  | .uUniv => [.uUniv, .uUniv] :: allTerms.map fun t => [.term t]
  | .pCenter => [.term .sep] :: allTape.map fun c => [.term (.cell c), .pCenter, .term (.cell c)]
  | .pEvenInner => (allTape.map fun c => [.term (.cell c), .pEvenInner, .term (.cell c)]) ++
    (allTape.map fun a => [.term (.head none a), .pCenter, .term (.head none a)]) ++
    (allState.flatMap fun q => allTape.flatMap fun a => dirInnerStep false q a)
  | .pEvenTop => [.pEvenInner] ::
      (allState.flatMap fun q => allTape.flatMap fun a => dirTopStep false q a)
  | .pOddInner => (allTape.map fun c => [.term (.cell c), .pOddInner, .term (.cell c)]) ++
    (allTape.map fun a => [.term (.head none a), .pCenter, .term (.head none a)]) ++
    (allState.flatMap fun q => allTape.flatMap fun a => dirInnerStep true q a)
  | .pOddTop => [.pOddInner] ::
      (allState.flatMap fun q => allTape.flatMap fun a => dirTopStep true q a)
  | .haltTail => [.term .sep] :: allTape.map fun c => [.term (.cell c), .haltTail]
  | .haltBlock => (allTape.map fun a => [.term (.head none a), .haltTail]) ++
      (allTape.map fun c => [.term (.cell c), .haltBlock])
  | .s1 => [[.pEvenTop, .term .sep, .haltBlock], [.pEvenTop, .term .sep, .s1]]
  | .s2 => [[.pOddTop, .term .sep], [.pOddTop, .term .sep, .s2]]
/-- Complete finite list of context-free productions `(lhs, rhs)` of the reduction grammar. -/
noncomputable def undecProds : List (UndecSym × List UndecSym) :=
  allSyms.flatMap fun s => (undecRulesFor s).map fun rhs => (s, rhs)
/-- Membership in `undecProds` agrees with `undecRulesFor`. -/
@[simp] theorem mem_undecProds_iff {lhs : UndecSym} {rhs : List UndecSym} :
    (lhs, rhs) ∈ undecProds ↔ rhs ∈ undecRulesFor lhs := by simp [undecProds]
/-- Terminal symbols have no production rules. -/
@[simp] theorem undecRulesFor_term (t : UndecTermSym) : undecRulesFor (.term t) = [] := by rfl
/-- Every terminal symbol `t` has the unit production `uUniv → [term t]`. -/
theorem undecRulesFor_term_mem (t : UndecTermSym) : [.term t] ∈ undecRulesFor .uUniv := by
  simp [undecRulesFor]
/-- The transitive closure production `uUniv → [uUniv, uUniv]` belongs to `undecRulesFor
  .uUniv`. -/
theorem undecRulesFor_uUniv_pair : [.uUniv, .uUniv] ∈ undecRulesFor .uUniv := by
  simp [undecRulesFor]
/-- Characterization of productions from `.haltTail`. -/
@[simp] theorem mem_undecRulesFor_haltTail {rhs : List UndecSym} : rhs ∈ undecRulesFor .haltTail ↔
    rhs = [.term .sep] ∨ ∃ c : UndecTapeSym, rhs = [.term (.cell c), .haltTail] := by
  simp [undecRulesFor, eq_comm]
/-- Characterization of productions from `.haltBlock`. -/
@[simp] theorem mem_undecRulesFor_haltBlock {rhs : List UndecSym} :
    rhs ∈ undecRulesFor .haltBlock ↔
    (∃ a : UndecTapeSym, rhs = [.term (.head none a), .haltTail]) ∨
    (∃ c : UndecTapeSym, rhs = [.term (.cell c), .haltBlock]) := by
  simp [undecRulesFor, eq_comm]
/-- Productions from `.s1`. -/
@[simp] theorem undecRulesFor_s1 :
    undecRulesFor .s1 = [[.pEvenTop, .term .sep, .haltBlock], [.pEvenTop, .term .sep, .s1]] :=
      by rfl
/-- Productions from `.s2`. -/
@[simp] theorem undecRulesFor_s2 :
    undecRulesFor .s2 = [[.pOddTop, .term .sep], [.pOddTop, .term .sep, .s2]] := by rfl
/-- Context-free derivation of a terminal word `w` from a symbol sequence `ss` under
`undecRulesFor`. -/
inductive UndecDerives : List UndecSym → List UndecTermSym → Prop
  | nil : UndecDerives [] []
  | term (t : UndecTermSym) {ss : List UndecSym} {w : List UndecTermSym} :
      UndecDerives ss w → UndecDerives (.term t :: ss) (t :: w)
  | rule {lhs : UndecSym} {rhs ss : List UndecSym} {w₁ w₂ : List UndecTermSym} :
      rhs ∈ undecRulesFor lhs → UndecDerives rhs w₁ → UndecDerives ss w₂ →
      UndecDerives (lhs :: ss) (w₁ ++ w₂)
/-- The empty symbol list derives only the empty terminal word. -/
theorem undecDerives_nil_iff (w : List UndecTermSym) : UndecDerives [] w ↔ w = [] :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩
/-- Inversion for leading terminal symbol `.term t`. -/
theorem undecDerives_term_cons_iff (t : UndecTermSym) (ss : List UndecSym)
    (w : List UndecTermSym) :
    UndecDerives (.term t :: ss) w ↔ ∃ w', UndecDerives ss w' ∧ w = t :: w' := by
  refine ⟨fun h => ?_, fun ⟨w', hs, hw⟩ => hw ▸ .term t hs⟩
  cases h with | term _ hs => exact ⟨_, hs, rfl⟩ | rule hm _ _ => simp [undecRulesFor] at hm
/-- A pure terminal sequence derives only itself. -/
theorem undecDerives_terms_only :
    ∀ (ts w : List UndecTermSym), UndecDerives (ts.map .term) w ↔ w = ts
  | [], w => undecDerives_nil_iff w
  | t :: ts, w => by rw [List.map_cons, undecDerives_term_cons_iff]; simp
    [undecDerives_terms_only]
/-- Single-nonterminal derivation step from `lhs → rhs`. -/
theorem undecDerives_single_rule {lhs : UndecSym} {rhs : List UndecSym} {w : List UndecTermSym}
    (hm : rhs ∈ undecRulesFor lhs) (hd : UndecDerives rhs w) : UndecDerives [lhs] w := by
  simpa using UndecDerives.rule hm hd .nil
/-- Context-free derivations concatenate across symbol lists. -/
theorem undecDerives_append {s₁ s₂ : List UndecSym} {w₁ w₂ : List UndecTermSym}
    (h₁ : UndecDerives s₁ w₁) (h₂ : UndecDerives s₂ w₂) : UndecDerives (s₁ ++ s₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | term t _ ih => exact .term t ih
  | @rule lhs rhs ss u₁ u₂ hm hr _ _ ih => exact List.append_assoc u₁ u₂ w₂ ▸ .rule hm hr ih
/-- Inversion of derivation across symbol-list concatenation. -/
theorem undecDerives_append_inv :
    ∀ (s₁ s₂ : List UndecSym) {w : List UndecTermSym}, UndecDerives (s₁ ++ s₂) w →
      ∃ w₁ w₂, UndecDerives s₁ w₁ ∧ UndecDerives s₂ w₂ ∧ w = w₁ ++ w₂
  | [], _, _, h => ⟨[], _, .nil, h, rfl⟩
  | _ :: s₁, s₂, _, h => by
    cases h with
    | term t hs =>
      rcases undecDerives_append_inv s₁ s₂ hs with ⟨w₁, w₂, h₁, h₂, rfl⟩
      exact ⟨t :: w₁, w₂, .term t h₁, h₂, rfl⟩
    | rule hm hr hs =>
      rcases undecDerives_append_inv s₁ s₂ hs with ⟨_, w₂, h₁, h₂, rfl⟩
      exact ⟨_, w₂, .rule hm hr h₁, h₂, by simp [List.append_assoc]⟩
/-- Characterization of derivations from `[s]` wrapped between terminal prefixes and suffixes. -/
theorem undecDerives_wrap_iff (pre post : List UndecTermSym) (s : UndecSym)
    (w : List UndecTermSym) : UndecDerives ((pre.map .term) ++ [s] ++ (post.map .term)) w ↔
    ∃ m, UndecDerives [s] m ∧ w = pre ++ m ++ post := by
  refine ⟨fun h => ?_, fun ⟨m, hm, hw⟩ => hw ▸
    undecDerives_append (undecDerives_append ((undecDerives_terms_only pre pre).mpr rfl) hm)
      ((undecDerives_terms_only post post).mpr rfl)⟩
  rcases undecDerives_append_inv ((pre.map .term) ++ [s]) (post.map .term) h with
    ⟨w₁, w₂, h₁, h₂, rfl⟩
  rcases undecDerives_append_inv (pre.map .term) [s] h₁ with ⟨u₁, m, hu₁, hm, rfl⟩
  rw [(undecDerives_terms_only pre u₁).mp hu₁, (undecDerives_terms_only post w₂).mp h₂]
  exact ⟨m, hm, rfl⟩
/-- Inversion of derivation from a single nonterminal `[lhs]`. -/
theorem undecDerives_single_nonterm {lhs : UndecSym} (hnt : ∀ t, lhs ≠ .term t)
    (w : List UndecTermSym) :
    UndecDerives [lhs] w ↔ ∃ rhs ∈ undecRulesFor lhs, UndecDerives rhs w := by
  refine ⟨fun h => ?_, fun ⟨rhs, hm, hd⟩ => undecDerives_single_rule hm hd⟩
  cases h with
  | term t => exact False.elim (hnt t rfl)
  | rule hm h₁ h₂ => rw [(undecDerives_nil_iff _).mp h₂, List.append_nil]; exact ⟨_, hm, h₁⟩
private theorem sld_pCenter_fwd : ∀ (w : List UndecTermSym), UndecDerives [.pCenter] w →
      ∃ R : List UndecTapeSym, w = (R.map .cell) ++ [.sep] ++ (R.reverse.map .cell) :=
  fun w hd => by
  rcases (undecDerives_single_nonterm (by intro _ h; cases h) w).mp hd with ⟨rhs, hm, hr⟩
  simp only [undecRulesFor, List.mem_cons, List.mem_map, mem_allTape, true_and] at hm
  rcases hm with rfl | ⟨c, rfl⟩
  · rw [(undecDerives_terms_only [.sep] w).mp hr]; exact ⟨[], rfl⟩
  · rcases (undecDerives_wrap_iff [.cell c] [.cell c] .pCenter w).mp hr with ⟨m, hm', rfl⟩
    have hlt : m.length < ([UndecTermSym.cell c] ++ m ++ [UndecTermSym.cell c]).length := by
      simp; omega
    rcases sld_pCenter_fwd m hm' with ⟨R, rfl⟩; exact ⟨c :: R, by simp [List.append_assoc]⟩
termination_by w => w.length
private theorem sld_pCenter_bwd : ∀ (R : List UndecTapeSym),
      UndecDerives [.pCenter] ((R.map .cell) ++ [.sep] ++ (R.reverse.map .cell))
  | [] => undecDerives_single_rule (by simp [undecRulesFor]) (.term .sep .nil)
  | c :: R => undecDerives_single_rule (by simp [undecRulesFor])
      ((undecDerives_wrap_iff [.cell c] [.cell c] .pCenter _).mpr
        ⟨_, sld_pCenter_bwd R, by simp [List.append_assoc]⟩)
private theorem sld_pCenter_iff (w : List UndecTermSym) : UndecDerives [.pCenter] w ↔
      ∃ R : List UndecTapeSym, w = (R.map .cell) ++ [.sep] ++ (R.reverse.map .cell) :=
  ⟨sld_pCenter_fwd w, fun ⟨R, hR⟩ => hR ▸ sld_pCenter_bwd R⟩
private def flipCfg (swapDir : Bool) (C : UndecCfg) : UndecCfg :=
  if swapDir then ⟨C.right, C.state, C.head, C.left⟩ else C
private noncomputable def encPairDir (swapDir : Bool) (C D : UndecCfg) : List UndecTermSym :=
  if swapDir then (undecEncCfg C).reverse ++ [.sep] ++ undecEncCfg D
  else undecEncCfg C ++ [.sep] ++ (undecEncCfg D).reverse
private theorem encPairDir_eq_flip (swapDir : Bool) (C D : UndecCfg) : encPairDir swapDir C D =
    undecEncCfg (flipCfg swapDir C) ++ [.sep] ++ (undecEncCfg (flipCfg swapDir D)).reverse := by
  cases swapDir <;> simp [encPairDir, flipCfg, undecEncCfg, List.append_assoc]
private def DirInnerOk (swapDir : Bool) (C : UndecCfg) : Prop :=
  ∀ q q' d, C.state = some q → uTM q C.head = some (q', .move d) →
    ((d == .left) != swapDir) = true → (flipCfg swapDir C).left ≠ []
private theorem dirInnerOk_of_no_match (swapDir : Bool) (q : UndecStateSym) (a : UndecTapeSym)
    (R : List UndecTapeSym) (hno : ∀ q' d, uTM q a = some (q', .move d) →
    ((d == .left) != swapDir) = false) :
    DirInnerOk swapDir (flipCfg swapDir ⟨[], some q, a, R⟩) := by
  intro q₁ q' d hq₁ hm₁ hd₁
  have hq : q₁ = q := by cases swapDir <;> exact (Option.some.inj hq₁).symm
  have ha : (flipCfg swapDir ⟨[], some q, a, R⟩).head = a := by cases swapDir <;> rfl
  rw [hq, ha] at hm₁; rw [hno q' d hm₁] at hd₁; cases hd₁
private theorem cfgStep_snoc_outer {swapDir : Bool} {C : UndecCfg} (hok : DirInnerOk swapDir C)
    (c : UndecTapeSym) :
    let C' := if swapDir then ⟨C.left, C.state, C.head, C.right ++ [c]⟩
      else ⟨C.left ++ [c], C.state, C.head, C.right⟩
    flipCfg swapDir (undecCfgStep C') =
      ⟨(flipCfg swapDir (undecCfgStep C)).left ++ [c], (undecCfgStep C).state,
        (undecCfgStep C).head, (flipCfg swapDir (undecCfgStep C)).right⟩ := by
  rcases C with ⟨L, _ | q, a, R⟩
  · cases swapDir <;> rfl
  · rcases hm : uTM q a with _ | ⟨q', d | b⟩
    · cases swapDir <;> simp [undecCfgStep, hm, flipCfg]
    · cases swapDir <;> cases d
      · rcases L with _ | ⟨_, _⟩
        · exact False.elim (hok q q' .left rfl hm rfl rfl)
        · simp [undecCfgStep, hm, flipCfg]
      · simp [undecCfgStep, hm, flipCfg]
      · simp [undecCfgStep, hm, flipCfg]
      · rcases R with _ | ⟨_, _⟩
        · exact False.elim (hok q q' .right rfl hm rfl rfl)
        · simp [undecCfgStep, hm, flipCfg]
    · cases swapDir <;> simp [undecCfgStep, hm, flipCfg]
private def innerSym (swapDir : Bool) : UndecSym := if swapDir then .pOddInner else .pEvenInner
private def topSym (swapDir : Bool) : UndecSym := if swapDir then .pOddTop else .pEvenTop
private theorem rulesFor_innerSym (swapDir : Bool) : undecRulesFor (innerSym swapDir) =
    (allTape.map fun c => [.term (.cell c), innerSym swapDir, .term (.cell c)]) ++
    (allTape.map fun a => [.term (.head none a), .pCenter, .term (.head none a)]) ++
    (allState.flatMap fun q => allTape.flatMap fun a => dirInnerStep swapDir q a) := by
  cases swapDir <;> rfl
private theorem mem_rulesFor_dirInner (swapDir : Bool) (q : UndecStateSym) (a : UndecTapeSym)
    {rhs : List UndecSym} (h : rhs ∈ dirInnerStep swapDir q a) :
    rhs ∈ undecRulesFor (innerSym swapDir) := by
  rw [rulesFor_innerSym]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, mem_allState q,
    List.mem_flatMap.mpr ⟨a, mem_allTape a, h⟩⟩)
private theorem sld_dirInner_fwd (swapDir : Bool) :
    ∀ (w : List UndecTermSym), UndecDerives [innerSym swapDir] w →
      ∃ C : UndecCfg, DirInnerOk swapDir C ∧ w = encPairDir swapDir C (undecCfgStep C) :=
  fun w hd => by
  have hnt : ∀ t, innerSym swapDir ≠ .term t := by cases swapDir <;> intro _ h <;> cases h
  rcases (undecDerives_single_nonterm hnt w).mp hd with ⟨rhs, hm, hr⟩
  rw [rulesFor_innerSym] at hm
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, mem_allTape, mem_allState,
    true_and] at hm
  rcases hm with (⟨c, rfl⟩ | ⟨a, rfl⟩) | ⟨q, a, hm⟩
  · rcases (undecDerives_wrap_iff [.cell c] [.cell c] (innerSym swapDir) w).mp hr with ⟨m, hm',
    rfl⟩
    have hlt : m.length < ([UndecTermSym.cell c] ++ m ++ [UndecTermSym.cell c]).length := by
      simp; omega
    rcases sld_dirInner_fwd swapDir m hm' with ⟨C₀, hok₀, hEq₀⟩
    let C₁ : UndecCfg := if swapDir then ⟨C₀.left, C₀.state, C₀.head, C₀.right ++ [c]⟩
      else ⟨C₀.left ++ [c], C₀.state, C₀.head, C₀.right⟩
    refine ⟨C₁, fun _ _ _ _ _ _ => by cases swapDir <;> simp [C₁, flipCfg], ?_⟩
    rw [hEq₀, encPairDir_eq_flip swapDir C₀, encPairDir_eq_flip swapDir C₁,
      cfgStep_snoc_outer hok₀ c]
    cases swapDir <;> simp [C₁, flipCfg, undecEncCfg, List.append_assoc]
  · rcases (undecDerives_wrap_iff [.head none a] [.head none a] .pCenter w).mp hr with ⟨m, hm',
    rfl⟩
    rcases (sld_pCenter_iff m).mp hm' with ⟨R, rfl⟩
    refine ⟨flipCfg swapDir ⟨[], none, a, R⟩, ?_, ?_⟩
    · intro _ _ _ h; cases swapDir <;> cases h
    · cases swapDir <;> simp [flipCfg, undecCfgStep, encPairDir, undecEncCfg, List.append_assoc]
  · unfold dirInnerStep at hm
    rcases hu : uTM q a with _ | ⟨q', d | b⟩ <;> rw [hu] at hm
    · simp only [List.mem_singleton] at hm; subst hm
      rcases (undecDerives_wrap_iff [.head (some q) a] [.head none a] .pCenter w).mp hr with
        ⟨m, hm', rfl⟩
      rcases (sld_pCenter_iff m).mp hm' with ⟨R, rfl⟩
      refine ⟨flipCfg swapDir ⟨[], some q, a, R⟩,
        dirInnerOk_of_no_match swapDir q a R (by intro _ _ h; rw [hu] at h; cases h), ?_⟩
      cases swapDir <;> simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg,
        List.append_assoc]
    · by_cases hdir : ((d == .left) != swapDir) = true
      · simp only [hdir, ↓reduceIte, List.mem_map, mem_allTape, true_and] at hm
        rcases hm with ⟨b, rfl⟩
        rcases (undecDerives_wrap_iff [.cell b, .head (some q) a] [.cell a, .head (some q') b]
          .pCenter w).mp hr with ⟨m, hm', rfl⟩
        rcases (sld_pCenter_iff m).mp hm' with ⟨R, rfl⟩
        refine ⟨flipCfg swapDir ⟨[b], some q, a, R⟩,
          fun _ _ _ _ _ _ => by cases swapDir <;> simp [flipCfg], ?_⟩
        cases swapDir <;> cases d <;> simp at hdir <;>
          simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg, List.append_assoc]
      · simp only [Bool.not_eq_true] at hdir
        simp only [hdir, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_map,
          mem_allTape, true_and] at hm
        have hno : ∀ q₁ d₁, uTM q a = some (q₁, .move d₁) → ((d₁ == .left) != swapDir) = false
          := by
          intro _ _ h; rw [hu] at h; cases Option.some.inj h; exact hdir
        rcases hm with rfl | ⟨b, rfl⟩
        · rw [(undecDerives_terms_only [.head (some q) a, .sep, .head (some q') default, .cell a]
            w).mp hr]
          refine ⟨flipCfg swapDir ⟨[], some q, a, []⟩, dirInnerOk_of_no_match swapDir q a [] hno,
            ?_⟩
          cases swapDir <;> cases d <;> simp at hdir <;>
            simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg]
        · rcases (undecDerives_wrap_iff [.head (some q) a, .cell b] [.head (some q') b, .cell a]
            .pCenter w).mp hr with ⟨m, hm', rfl⟩
          rcases (sld_pCenter_iff m).mp hm' with ⟨R, rfl⟩
          refine ⟨flipCfg swapDir ⟨[], some q, a, b :: R⟩,
            dirInnerOk_of_no_match swapDir q a (b :: R) hno, ?_⟩
          cases swapDir <;> cases d <;> simp at hdir <;>
            simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg, List.append_assoc]
    · simp only [List.mem_singleton] at hm; subst hm
      rcases (undecDerives_wrap_iff [.head (some q) a] [.head (some q') b] .pCenter w).mp hr with
        ⟨m, hm', rfl⟩
      rcases (sld_pCenter_iff m).mp hm' with ⟨R, rfl⟩
      refine ⟨flipCfg swapDir ⟨[], some q, a, R⟩,
        dirInnerOk_of_no_match swapDir q a R (by intro _ _ h; rw [hu] at h; cases h), ?_⟩
      cases swapDir <;> simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg,
        List.append_assoc]
termination_by w => w.length
private theorem sld_dirInner_bwd_base (swapDir : Bool) (st : Option UndecStateSym)
    (a : UndecTapeSym) (R : List UndecTapeSym)
    (hok : DirInnerOk swapDir (flipCfg swapDir ⟨[], st, a, R⟩)) : UndecDerives [innerSym swapDir]
    (encPairDir swapDir (flipCfg swapDir ⟨[], st, a, R⟩)
    (undecCfgStep (flipCfg swapDir ⟨[], st, a, R⟩))) := by
  have hpc := sld_pCenter_bwd R
  rcases st with _ | q
  · refine undecDerives_single_rule (by rw [rulesFor_innerSym]; simp)
      ((undecDerives_wrap_iff [.head none a] [.head none a] .pCenter _).mpr ⟨_, hpc, ?_⟩)
    cases swapDir <;> simp [flipCfg, undecCfgStep, encPairDir, undecEncCfg, List.append_assoc]
  · rcases hu : uTM q a with _ | ⟨q', d | b⟩
    · refine undecDerives_single_rule
        (mem_rulesFor_dirInner swapDir q a (by simp [dirInnerStep, hu]))
        ((undecDerives_wrap_iff [.head (some q) a] [.head none a] .pCenter _).mpr ⟨_, hpc, ?_⟩)
      cases swapDir <;> simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg,
        List.append_assoc]
    · have hdir : ((d == .left) != swapDir) = false := by
        by_contra htr; simp only [Bool.not_eq_false] at htr
        have hne := hok q q' d (by cases swapDir <;> rfl) (by cases swapDir <;> exact hu) htr
        cases swapDir <;> exact hne rfl
      rcases R with _ | ⟨b, R'⟩
      · refine undecDerives_single_rule
          (mem_rulesFor_dirInner swapDir q a (by simp [dirInnerStep, hu, hdir]))
          ((undecDerives_terms_only [.head (some q) a, .sep, .head (some q') default, .cell a]
            _).mpr ?_)
        cases swapDir <;> cases d <;> simp at hdir <;>
          simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg]
      · refine undecDerives_single_rule
          (mem_rulesFor_dirInner swapDir q a (by simp [dirInnerStep, hu, hdir]))
          ((undecDerives_wrap_iff [.head (some q) a, .cell b] [.head (some q') b, .cell a]
            .pCenter _).mpr ⟨_, sld_pCenter_bwd R', ?_⟩)
        cases swapDir <;> cases d <;> simp at hdir <;>
          simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg, List.append_assoc]
    · refine undecDerives_single_rule
        (mem_rulesFor_dirInner swapDir q a (by simp [dirInnerStep, hu]))
        ((undecDerives_wrap_iff [.head (some q) a] [.head (some q') b] .pCenter _).mpr ⟨_, hpc,
          ?_⟩)
      cases swapDir <;> simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg,
        List.append_assoc]
private theorem sld_dirInner_peel (swapDir : Bool) (v : List UndecTapeSym)
    (st : Option UndecStateSym) (a : UndecTapeSym) (R : List UndecTapeSym)
    (hok₀ : DirInnerOk swapDir (flipCfg swapDir ⟨v, st, a, R⟩)) (c : UndecTapeSym)
    (hd₀ : UndecDerives [innerSym swapDir] (encPairDir swapDir (flipCfg swapDir ⟨v, st, a, R⟩)
    (undecCfgStep (flipCfg swapDir ⟨v, st, a, R⟩)))) : UndecDerives [innerSym swapDir]
    (encPairDir swapDir (flipCfg swapDir ⟨v ++ [c], st, a, R⟩)
    (undecCfgStep (flipCfg swapDir ⟨v ++ [c], st, a, R⟩))) := by
  refine undecDerives_single_rule (by rw [rulesFor_innerSym]; simp)
    ((undecDerives_wrap_iff [.cell c] [.cell c] (innerSym swapDir) _).mpr ⟨_, hd₀, ?_⟩)
  have hfl : flipCfg swapDir ⟨v ++ [c], st, a, R⟩ =
      if swapDir then ⟨(flipCfg swapDir ⟨v, st, a, R⟩).left, (flipCfg swapDir ⟨v, st, a,
        R⟩).state,
        (flipCfg swapDir ⟨v, st, a, R⟩).head, (flipCfg swapDir ⟨v, st, a, R⟩).right ++ [c]⟩
      else ⟨(flipCfg swapDir ⟨v, st, a, R⟩).left ++ [c], (flipCfg swapDir ⟨v, st, a, R⟩).state,
        (flipCfg swapDir ⟨v, st, a, R⟩).head, (flipCfg swapDir ⟨v, st, a, R⟩).right⟩ := by
    cases swapDir <;> rfl
  rw [encPairDir_eq_flip swapDir (flipCfg swapDir ⟨v ++ [c], st, a, R⟩),
    encPairDir_eq_flip swapDir (flipCfg swapDir ⟨v, st, a, R⟩), hfl, cfgStep_snoc_outer hok₀ c]
  cases swapDir <;> simp [flipCfg, undecEncCfg, List.append_assoc]
private theorem sld_dirInner_bwd_aux (swapDir : Bool) :
    ∀ (u : List UndecTapeSym) (st : Option UndecStateSym) (a : UndecTapeSym)
      (R : List UndecTapeSym),
      DirInnerOk swapDir (flipCfg swapDir ⟨u.reverse, st, a, R⟩) →
      UndecDerives [innerSym swapDir] (encPairDir swapDir (flipCfg swapDir ⟨u.reverse, st, a, R⟩)
          (undecCfgStep (flipCfg swapDir ⟨u.reverse, st, a, R⟩)))
  | [], st, a, R, hok => sld_dirInner_bwd_base swapDir st a R hok
  | [b], st, a, R, _ => by
    by_cases hmov : ∃ q q' d, st = some q ∧ uTM q a = some (q', .move d) ∧
        ((d == .left) != swapDir) = true
    · rcases hmov with ⟨q, q', d, rfl, hu, hdir⟩
      refine undecDerives_single_rule
        (mem_rulesFor_dirInner swapDir q a (by simp [dirInnerStep, hu, hdir]))
        ((undecDerives_wrap_iff [.cell b, .head (some q) a] [.cell a, .head (some q') b]
          .pCenter _).mpr ⟨_, sld_pCenter_bwd R, ?_⟩)
      cases swapDir <;> cases d <;> simp at hdir <;>
        simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg, List.append_assoc]
    · have hok₀ : DirInnerOk swapDir (flipCfg swapDir ⟨[], st, a, R⟩) := fun q q' d hq hu hd => by
        have hst : st = some q := by cases swapDir <;> exact hq
        have ha : (flipCfg swapDir ⟨[], st, a, R⟩).head = a := by cases swapDir <;> rfl
        rw [ha] at hu; exact False.elim (hmov ⟨q, q', d, hst, hu, hd⟩)
      exact sld_dirInner_peel swapDir [] st a R hok₀ b (sld_dirInner_bwd_base swapDir st a R hok₀)
  | c :: c' :: u, st, a, R, _ => by
    have hok₀ : DirInnerOk swapDir (flipCfg swapDir ⟨(c' :: u).reverse, st, a, R⟩) :=
      fun _ _ _ _ _ _ => by cases swapDir <;> simp [flipCfg]
    simpa only [List.reverse_cons] using sld_dirInner_peel swapDir (c' :: u).reverse st a R hok₀ c
      (sld_dirInner_bwd_aux swapDir (c' :: u) st a R hok₀)
private theorem sld_dirTop_iff (swapDir : Bool) (w : List UndecTermSym) :
    UndecDerives [topSym swapDir] w ↔ ∃ C, w = encPairDir swapDir C (undecCfgStep C) := by
  have hnt : ∀ t, topSym swapDir ≠ .term t := by cases swapDir <;> intro _ h <;> cases h
  have hrules : undecRulesFor (topSym swapDir) = [innerSym swapDir] ::
      (allState.flatMap fun q => allTape.flatMap fun a => dirTopStep swapDir q a) := by
    cases swapDir <;> rfl
  rw [undecDerives_single_nonterm hnt, hrules]; refine ⟨fun ⟨rhs, hm, hr⟩ => ?_, fun ⟨C, hC⟩ => ?_⟩
  · simp only [List.mem_cons, List.mem_flatMap, mem_allState, mem_allTape, true_and] at hm
    rcases hm with rfl | ⟨q, a, hm⟩
    · rcases sld_dirInner_fwd swapDir w hr with ⟨C, _, hEq⟩; exact ⟨C, hEq⟩
    · unfold dirTopStep at hm; rcases hu : uTM q a with _ | ⟨q', d | b⟩ <;> rw [hu] at hm
      · cases hm
      · by_cases hdir : ((d == .left) != swapDir) = true
        · simp only [hdir, ↓reduceIte, List.mem_singleton] at hm; subst hm
          rcases (undecDerives_wrap_iff [.head (some q) a] [.cell a, .head (some q') default]
            .pCenter w).mp hr with ⟨m, hm', rfl⟩
          rcases (sld_pCenter_iff m).mp hm' with ⟨R, rfl⟩
          refine ⟨flipCfg swapDir ⟨[], some q, a, R⟩, ?_⟩
          cases swapDir <;> cases d <;> simp at hdir <;>
            simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg, List.append_assoc]
        · simp [hdir] at hm
      · cases hm
  · subst hC; by_cases hok : DirInnerOk swapDir C
    · refine ⟨[innerSym swapDir], List.mem_cons_self, ?_⟩; let Cf := flipCfg swapDir C
      have hff : flipCfg swapDir ⟨Cf.left.reverse.reverse, Cf.state, Cf.head, Cf.right⟩ = C := by
        cases swapDir <;> cases C <;> simp [Cf, flipCfg]
      rw [← hff] at hok ⊢
      exact sld_dirInner_bwd_aux swapDir Cf.left.reverse Cf.state Cf.head Cf.right hok
    · simp only [DirInnerOk, not_forall] at hok; rcases hok with ⟨q, q', d, hst, hu, hdir, hnil⟩
      have hL0 : (flipCfg swapDir C).left = [] := List.eq_nil_iff_forall_not_mem.mpr
        fun x hx => hnil (by intro h0; rw [h0] at hx; cases hx)
      let R := (flipCfg swapDir C).right
      have hCeq : C = flipCfg swapDir ⟨[], some q, C.head, R⟩ := by
        cases swapDir <;> cases C <;> simp_all [flipCfg, R]
      refine ⟨[.term (.head (some q) C.head), .pCenter, .term (.cell C.head),
        .term (.head (some q') default)], List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨q, mem_allState q, List.mem_flatMap.mpr
            ⟨C.head, mem_allTape C.head, by simp [dirTopStep, hu, hdir]⟩⟩), ?_⟩
      refine (undecDerives_wrap_iff [.head (some q) C.head]
        [.cell C.head, .head (some q') default] .pCenter _).mpr ⟨_, sld_pCenter_bwd R, ?_⟩
      rw [hCeq]; cases swapDir <;> cases d <;> simp at hdir <;>
        simp [flipCfg, undecCfgStep, hu, encPairDir, undecEncCfg, List.append_assoc]
/-- `.pEvenTop` derives exactly the forward-reversed transition pairs `C # C'^R`. -/
theorem undecDerives_evenTop_iff (w : List UndecTermSym) : UndecDerives [.pEvenTop] w ↔
      ∃ C : UndecCfg, w = undecEncCfg C ++ [.sep] ++ (undecEncCfg (undecCfgStep C)).reverse :=
  sld_dirTop_iff false w
/-- `.pOddTop` derives exactly the reversed-forward transition pairs `C^R # C'`. -/
theorem undecDerives_oddTop_iff (w : List UndecTermSym) : UndecDerives [.pOddTop] w ↔
      ∃ C : UndecCfg, w = (undecEncCfg C).reverse ++ [.sep] ++ undecEncCfg (undecCfgStep C) :=
  sld_dirTop_iff true w

end ComputationHistoryCFG
end Papers.arxiv_2210_17139
