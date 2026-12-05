module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14729.ComplexityShared
public import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Deterministic `O(n log n)` Word-RAM and `O(n (log n)^2)` RAM Simulation of `nrDFAwtl`

This module formalizes **Theorem 18** (`ThmCompl`, `main.tex:1145-1147`): for every finite-state
deterministic non-returning automaton with translucent letters (`nrDFAwtl`), the membership problem
is decidable in `O(n log n)` instructions on an additive-fragment `Cslib.WordRAM` at word width
`log₂ n + O(1)`, and hence in `O(n (log n)^2)` logarithmic time on a deterministic Cook–Reckhow
`Cslib.RAM` via `Cslib.WordRAM.ToRAM.haltsWithResultInTime_prepared`.

## Main definitions

* `simNrDFAwtlCode`: fixed additive-fragment `Code .standard 28` simulator for a loop-free
  `nrDFAwtl` `B` over enumerated states `eQ : Q' ≃ Fin mQ` and alphabet `eα : α ≃ Fin k`.

## Main results

* `codeIsAdditive_simNrDFAwtl`: `simNrDFAwtlCode` belongs to the additive fragment.
* `thmCompl`: **Theorem 18** (`main.tex:1145-1147`), giving both the `O(n log n)` additive
  `Cslib.WordRAM` decision bound and the `O(n (log n)^2)` Cook–Reckhow logarithmic-cost
  `Cslib.RAM` decision bound.
-/

public section

namespace Papers.arxiv_2208_14729

open Cslib.WordRAM

/-! ## Deterministic Transition Extraction -/

/-- Classical choice of the unique successor state on letter `a`, or `none` if `B.delta q a = ∅`. -/
noncomputable def detNextLetter {Q' α : Type*} {mQ : ℕ} (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ)
    (q : Q') (a : α) : Option (Fin mQ) := by
  classical
  exact if h : (B.delta q a).Nonempty then some (eQ h.choose) else none

/-- Classical extraction of the end-of-tape action of a deterministic `NrNFAwtl`:
`.inl true` for accept, `.inl false` for reject (`.cont ∅`), `.inr qi` for restart in `qi`. -/
noncomputable def detNextEnd {Q' α : Type*} {mQ : ℕ} (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ)
    (q : Q') : Bool ⊕ Fin mQ := by
  classical
  exact match B.deltaEnd q with
    | .accept => .inl true
    | .cont S => if h : S.Nonempty then .inr (eQ h.choose) else .inl false

private theorem detNextLetter_eq_some {Q' α : Type*} {mQ : ℕ} {B : NrNFAwtl Q' α}
    (hdet : B.IsDet) (eQ : Q' ≃ Fin mQ) (q : Q') (a : α) {qi : Fin mQ}
    (h : detNextLetter B eQ q a = some qi) :
    eQ.symm qi ∈ B.delta q a ∧ ∀ r ∈ B.delta q a, r = eQ.symm qi := by
  unfold detNextLetter at h
  split_ifs at h with hne
  cases h
  have hmem : hne.choose ∈ B.delta q a := hne.choose_spec
  rw [eQ.symm_apply_apply]
  exact ⟨hmem, fun r hr => (NrNFAwtl.isDet_iff.mp hdet).2.1 q a hr hmem⟩

private theorem detNextLetter_eq_none {Q' α : Type*} {mQ : ℕ} {B : NrNFAwtl Q' α}
    (eQ : Q' ≃ Fin mQ) (q : Q') (a : α) (h : detNextLetter B eQ q a = none) :
    B.delta q a = ∅ := by
  unfold detNextLetter at h
  split_ifs at h with hne
  exact Set.not_nonempty_iff_eq_empty.mp hne

private theorem detNextEnd_spec {Q' α : Type*} {mQ : ℕ} {B : NrNFAwtl Q' α}
    (hdet : B.IsDet) (eQ : Q' ≃ Fin mQ) (q : Q') :
    match detNextEnd B eQ q with
    | .inl true => B.deltaEnd q = .accept
    | .inl false => B.deltaEnd q = .cont ∅
    | .inr qi => ∃ S, B.deltaEnd q = .cont S ∧ eQ.symm qi ∈ S ∧ ∀ r ∈ S, r = eQ.symm qi := by
  unfold detNextEnd
  cases hEnd : B.deltaEnd q with
  | accept => rfl
  | cont S =>
    dsimp only
    split_ifs with hne
    · refine ⟨S, rfl, ?_, ?_⟩
      · rw [eQ.symm_apply_apply]; exact hne.choose_spec
      · intro r hr
        rw [eQ.symm_apply_apply]
        exact (NrNFAwtl.isDet_iff.mp hdet).2.2 q S hEnd hr hne.choose_spec
    · exact congrArg EndAction.cont (Set.not_nonempty_iff_eq_empty.mp hne)

/-! ## Deterministic Step and Full Simulator Code -/

/-- Additive code executing one deterministic automaton step from fixed state `q`. -/
noncomputable def stepDetStateCode {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k) (q : Q') : Code .standard 28 :=
  let onFound : Code .standard 28 := ram[
    ⟪deleteAtBestCode k⟫;
    ⟪dispatchAux sBestLet sTmp2
      (fun c =>
        if hc : c < k then
          match detNextLetter B eQ q (eα.symm ⟨c, hc⟩) with
          | some qi => ram[sState ← #qi.val; sHead ← sBestPos + sOne]
          | none => ram[sDone ← #1; sResult ← #0]
        else ram[sDone ← #1; sResult ← #0])
      ram[sDone ← #1; sResult ← #0] k⟫
  ]
  let onEnd : Code .standard 28 :=
    match detNextEnd B eQ q with
    | .inl true => ram[sDone ← #1; sResult ← #1]
    | .inl false => ram[sDone ← #1; sResult ← #0]
    | .inr qi => ram[sState ← #qi.val; sHead ← #0]
  ram[
    ⟪queryNonTransAux k (nonTransBool B eα q) k⟫;
    if sBestPos < sM then [⟪onFound⟫] else [⟪onEnd⟫]
  ]

/-- `stepDetStateCode` is additive. -/
theorem codeIsAdditive_stepDetState {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k) (q : Q') :
    codeIsAdditive (stepDetStateCode B eQ eα q) := by
  unfold stepDetStateCode
  dsimp only
  refine ⟨codeIsAdditive_queryNonTransAux k _ k,
    ⟨codeIsAdditive_deleteAtBest k, codeIsAdditive_dispatchAux _ _ _ _ k (fun c hc => ?_)
      ⟨trivial, trivial⟩⟩, ?_⟩
  · simp only [dite_eq_left hc]
    cases detNextLetter B eQ q (eα.symm ⟨c, hc⟩) with
    | none => exact ⟨trivial, trivial⟩
    | some _ => exact ⟨trivial, codeIsAdditive_add _ _ _⟩
  · cases detNextEnd B eQ q with
    | inl b => cases b <;> exact ⟨trivial, trivial⟩
    | inr _ => exact ⟨trivial, trivial⟩

/-- Complete deterministic `nrDFAwtl` simulator on `Fin 28`, assuming input `encodeWord eα w` is
placed via `Data.init`. Leaves the acceptance bit in `sResult`. -/
noncomputable def simNrDFAwtlCode {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k) (q₀ : Q') : Code .standard 28 :=
  let stepBody : Code .standard 28 := ram[
    ⟪dispatchAux sState sTmp2
      (fun qi =>
        if hqi : qi < mQ then stepDetStateCode B eQ eα (eQ.symm ⟨qi, hqi⟩)
        else ram[sDone ← #1; sResult ← #0])
      ram[sDone ← #1; sResult ← #0] mQ⟫;
    sCertPtr ← sCertPtr + sOne
  ]
  ram[
    sN ← *sZero;
    sTmp1 ← #2;
    sPowBase ← sN + sTmp1;
    ⟪buildPow2Code.rename segEmb⟫;
    sTreeStride ← sM + sM;
    sTmp1 ← #2;
    sTreeBase ← sPowBase + sM;
    sTreeBase ← sTreeBase + sTmp1;
    ⟪initTreesLoopCode k 1⟫;
    sState ← #(eQ q₀).val;
    sHead ← #0;
    sDone ← #0;
    sResult ← #0;
    sCertPtr ← #0;
    while sDone = sZero do [⟪stepBody⟫]
  ]

/-- `simNrDFAwtlCode` is additive. -/
theorem codeIsAdditive_simNrDFAwtl {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k) (q₀ : Q') :
    codeIsAdditive (simNrDFAwtlCode B eQ eα q₀) := by
  unfold simNrDFAwtlCode
  dsimp only
  refine ⟨trivial, trivial, codeIsAdditive_add _ _ _,
    codeIsAdditive_rename buildPow2Code_isAdditive _,
    codeIsAdditive_add _ _ _, trivial, codeIsAdditive_add _ _ _,
    codeIsAdditive_add _ _ _, codeIsAdditive_initTreesLoop k 1,
    trivial, trivial, trivial, trivial, trivial,
    ⟨codeIsAdditive_dispatchAux _ _ _ _ mQ (fun qi hqi => ?_) ⟨trivial, trivial⟩,
      codeIsAdditive_add _ _ _⟩⟩
  simp only [dite_eq_left hqi]
  exact codeIsAdditive_stepDetState B eQ eα _

/-! ## Correctness of One Deterministic Step -/

/-- Helper: on a deterministic `NrNFAwtl`, acceptance is preserved along every single step and
refuted upon reaching `.reject`. -/
private theorem det_steps_accept_iff_of_step {Q' α : Type*} {B : NrNFAwtl Q' α}
    (hdet : B.IsDet) {c₁ c₂ : NrNFAwtl.Config Q' α} (hstep : B.Step c₁ c₂) :
    B.Steps c₁ .accept ↔ B.Steps c₂ .accept := by
  constructor
  · intro hacc
    cases hacc using Relation.ReflTransGen.head_induction_on with
    | refl => exact False.elim (NrNFAwtl.not_step_accept hstep)
    | head hs hrest =>
      have heq := hstep.det hdet hs
      rw [heq]
      exact hrest
  · intro hacc
    exact .head hstep hacc

private theorem det_steps_accept_iff_of_steps {Q' α : Type*} {B : NrNFAwtl Q' α}
    (hdet : B.IsDet) {c₁ c₂ : NrNFAwtl.Config Q' α} (hsteps : B.Steps c₁ c₂) :
    B.Steps c₁ .accept ↔ B.Steps c₂ .accept := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact Iff.rfl
  | head hst _ ih => exact (det_steps_accept_iff_of_step hdet hst).trans ih

/-- Correctness of one execution of `stepDetStateCode` from a valid running configuration. -/
private theorem execWithin_stepDetState {Q' α : Type*} {w mQ k powBase treeBase h head : ℕ}
    {B : NrNFAwtl Q' α} (hdet : B.IsDet) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k)
    (word : List α) (alive : ℕ → Bool) (q : Q') {x : Data 28}
    (hw : 1 ≤ w)
    (hhead : head ≤ word.length)
    (hM : word.length ≤ 2 ^ h)
    (hdisj : powBase + h ≤ treeBase)
    (hfit_k : Fits w k)
    (hfit_mQ : Fits w mQ)
    (hfit_mem : Fits w (treeBase + k * (2 * 2 ^ h)))
    (hfit_n : Fits w (word.length + 1))
    (hrZero : x.regs sZero = 0) (hrOne : x.regs sOne = 1)
    (hrN : x.regs sN = word.length) (hrH : x.regs sH = h) (hrM : x.regs sM = 2 ^ h)
    (hrPB : x.regs sPowBase = powBase)
    (hrHead : x.regs sHead = head)
    (hrTB : x.regs sTreeBase = treeBase) (hrTS : x.regs sTreeStride = 2 * 2 ^ h)
    (hrDone : x.regs sDone = 0)
    (hPow : Pow2Rep x.mem powBase h)
    (hTrees : AllTreesRep x.mem treeBase h word alive eα) :
    ∃ y, ExecWithin w (stepDetStateCode B eQ eα q) x y
        (k * (28 * h + k + 30) + 15 * h + 9 * k + 22) ∧
      y.regs sZero = 0 ∧ y.regs sOne = 1 ∧ y.regs sN = word.length ∧
      y.regs sH = h ∧ y.regs sM = 2 ^ h ∧ y.regs sPowBase = powBase ∧
      y.regs sTreeBase = treeBase ∧ y.regs sTreeStride = 2 * 2 ^ h ∧
      y.regs sCertPtr = x.regs sCertPtr ∧
      Pow2Rep y.mem powBase h ∧
      ((y.regs sDone = 0 ∧ ∃ alive' head' q',
          head' ≤ word.length ∧
          y.regs sHead = head' ∧ y.regs sState = (eQ q').val ∧
          AllTreesRep y.mem treeBase h word alive' eα ∧
          B.Step (maskConfig word alive head q) (maskConfig word alive' head' q')) ∨
       (y.regs sDone = 1 ∧ y.regs sResult ≤ 1 ∧
          (y.regs sResult = 1 ↔ B.Steps (maskConfig word alive head q) .accept))) := by
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := Fits.mono (by decide : Fits 1 1) hw
  obtain ⟨y₁, hy₁_exec, hy₁_mem, hy₁_pres, hy₁_bp, hy₁_bl⟩ :=
    execWithin_queryNonTransAux (x := x) word alive eα (nonTransBool B eα q)
      hw le_rfl hdisj hfit_k hfit_mem hrZero hrOne hrH hrM hrPB hrHead hrTB hrTS hPow hTrees
  have hZ₁ : y₁.regs sZero = 0 := (hy₁_pres sZero (by simp)).trans hrZero
  have hOne₁ : y₁.regs sOne = 1 := (hy₁_pres sOne (by simp)).trans hrOne
  have hN₁ : y₁.regs sN = word.length := (hy₁_pres sN (by simp)).trans hrN
  have hH₁ : y₁.regs sH = h := (hy₁_pres sH (by simp)).trans hrH
  have hM₁ : y₁.regs sM = 2 ^ h := (hy₁_pres sM (by simp)).trans hrM
  have hPB₁ : y₁.regs sPowBase = powBase := (hy₁_pres sPowBase (by simp)).trans hrPB
  have hTB₁ : y₁.regs sTreeBase = treeBase := (hy₁_pres sTreeBase (by simp)).trans hrTB
  have hTS₁ : y₁.regs sTreeStride = 2 * 2 ^ h := (hy₁_pres sTreeStride (by simp)).trans hrTS
  have hCP₁ : y₁.regs sCertPtr = x.regs sCertPtr := hy₁_pres sCertPtr (by simp)
  have hcases := minNextGe_letterAct_cases B eα word alive (M := 2 ^ h) (head := head) q hM
  dsimp only at hcases
  rcases hcases with ⟨hEqM, hall⟩ | ⟨hj, hp1, hp2, halive, hw_p, hnt, hpre⟩
  · -- Case 1: no non-translucent active letter found (`sBestPos = 2 ^ h`); take `else` branch.
    have hnotlt : ¬ (Cond.lt sBestPos sM).Holds y₁ := by
      simp [Cond.holds_lt, hy₁_bp, hEqM, hM₁]
    have hend_spec := detNextEnd_spec hdet eQ q
    cases hde : detNextEnd B eQ q with
    | inl b =>
      rw [hde] at hend_spec
      cases b
      · -- Reject at `◁` (`B.deltaEnd q = .cont ∅`)
        let y := (y₁.set sDone 1).set sResult 0
        have hbr : ExecWithin (B := .standard) w
            ram[sDone ← #1; sResult ← #0] y₁ y 2 :=
          (ExecWithin.const hfit1).seq (ExecWithin.const hfit0)
        have htot : ExecWithin w (stepDetStateCode B eQ eα q) x y
            (k * (28 * h + k + 30) + 15 * h + 9 * k + 22) := by
          unfold stepDetStateCode
          dsimp only
          rw [hde]
          exact (hy₁_exec.seq (ExecWithin.branch_neg hnotlt hbr)).mono (by omega)
        refine ⟨y, htot, by wram_simp [y, hZ₁], by wram_simp [y, hOne₁],
          by wram_simp [y, hN₁], by wram_simp [y, hH₁], by wram_simp [y, hM₁],
          by wram_simp [y, hPB₁], by wram_simp [y, hTB₁], by wram_simp [y, hTS₁],
          by wram_simp [y, hCP₁], by simpa [y, hy₁_mem] using hPow, Or.inr ⟨by wram_simp [y],
            by wram_simp [y], ?_⟩⟩
        have hstep_rej : B.Step (maskConfig word alive head q) .reject :=
          (maskConfig_step_end_iff B word alive q hhead hall .reject).mpr
            (Or.inr (Or.inl ⟨hend_spec, rfl⟩))
        rw [det_steps_accept_iff_of_step hdet hstep_rej]
        have hno : ¬ B.Steps .reject .accept := by
          intro hacc
          cases hacc using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact NrNFAwtl.not_step_reject hbad
        wram_simp [y]
        simp [hno]
      · -- Accept at `◁` (`B.deltaEnd q = .accept`)
        let y := (y₁.set sDone 1).set sResult 1
        have hbr : ExecWithin (B := .standard) w
            ram[sDone ← #1; sResult ← #1] y₁ y 2 :=
          (ExecWithin.const hfit1).seq (ExecWithin.const hfit1)
        have htot : ExecWithin w (stepDetStateCode B eQ eα q) x y
            (k * (28 * h + k + 30) + 15 * h + 9 * k + 22) := by
          unfold stepDetStateCode
          dsimp only
          rw [hde]
          exact (hy₁_exec.seq (ExecWithin.branch_neg hnotlt hbr)).mono (by omega)
        refine ⟨y, htot, by wram_simp [y, hZ₁], by wram_simp [y, hOne₁],
          by wram_simp [y, hN₁], by wram_simp [y, hH₁], by wram_simp [y, hM₁],
          by wram_simp [y, hPB₁], by wram_simp [y, hTB₁], by wram_simp [y, hTS₁],
          by wram_simp [y, hCP₁], by simpa [y, hy₁_mem] using hPow, Or.inr ⟨by wram_simp [y],
            by wram_simp [y], ?_⟩⟩
        have hstep_acc : B.Step (maskConfig word alive head q) .accept :=
          (maskConfig_step_end_iff B word alive q hhead hall .accept).mpr
            (Or.inl ⟨hend_spec, rfl⟩)
        wram_simp [y]
        simp [Relation.ReflTransGen.head hstep_acc .refl]
    | inr qi =>
      rw [hde] at hend_spec
      obtain ⟨S, hEnd, hmemS, _⟩ := hend_spec
      let y := (y₁.set sState qi.val).set sHead 0
      have hbr : ExecWithin (B := .standard) w
          ram[sState ← #qi.val; sHead ← #0] y₁ y 2 :=
        (ExecWithin.const (hfit_mQ.of_le (by have := qi.isLt; omega))).seq (ExecWithin.const hfit0)
      have htot : ExecWithin w (stepDetStateCode B eQ eα q) x y
          (k * (28 * h + k + 30) + 15 * h + 9 * k + 22) := by
        unfold stepDetStateCode
        dsimp only
        rw [hde]
        exact (hy₁_exec.seq (ExecWithin.branch_neg hnotlt hbr)).mono (by omega)
      have hDone₁ : y₁.regs sDone = 0 := (hy₁_pres sDone (by simp)).trans hrDone
      have hstep_res : B.Step (maskConfig word alive head q)
          (maskConfig word alive 0 (eQ.symm qi)) :=
        (maskConfig_step_end_iff B word alive q hhead hall _).mpr
          (Or.inr (Or.inr ⟨S, hEnd, eQ.symm qi, hmemS, rfl⟩))
      refine ⟨y, htot, by wram_simp [y, hZ₁], by wram_simp [y, hOne₁],
        by wram_simp [y, hN₁], by wram_simp [y, hH₁], by wram_simp [y, hM₁],
        by wram_simp [y, hPB₁], by wram_simp [y, hTB₁], by wram_simp [y, hTS₁],
        by wram_simp [y, hCP₁], by simpa [y, hy₁_mem] using hPow,
        Or.inl ⟨by wram_simp [y, hDone₁], alive, 0, eQ.symm qi, Nat.zero_le _,
          by wram_simp [y], by wram_simp [y, eQ.apply_symm_apply],
          by simpa [y, hy₁_mem] using hTrees, hstep_res⟩⟩
  · -- Case 2: found first non-translucent active letter at `p < word.length ≤ 2 ^ h`.
    set p := (minNextGe (letterAct word alive eα) (2 ^ h) head (nonTransBool B eα q) k).1
    set j := (minNextGe (letterAct word alive eα) (2 ^ h) head (nonTransBool B eα q) k).2
    let c₀ : Fin k := ⟨j, hj⟩
    have hltM : (Cond.lt sBestPos sM).Holds y₁ := by
      simp [Cond.holds_lt, hy₁_bp, hM₁]; omega
    obtain ⟨y₂, hy₂_exec, hy₂_pres, hy₂_pow, hy₂_trees, _⟩ :=
      execWithin_deleteAtBest (x := y₁) (c₀ := c₀) word alive eα hw (by omega) halive hw_p
        hdisj hfit_k hfit_mem hZ₁ hOne₁ hH₁ hM₁ hPB₁ hy₁_bp hy₁_bl hTB₁ hTS₁
        (hy₁_mem ▸ hPow) (hy₁_mem ▸ hTrees)
    have hZ₂ : y₂.regs sZero = 0 := (hy₂_pres sZero (by simp)).trans hZ₁
    have hOne₂ : y₂.regs sOne = 1 := (hy₂_pres sOne (by simp)).trans hOne₁
    have hN₂ : y₂.regs sN = word.length := (hy₂_pres sN (by simp)).trans hN₁
    have hH₂ : y₂.regs sH = h := (hy₂_pres sH (by simp)).trans hH₁
    have hM₂ : y₂.regs sM = 2 ^ h := (hy₂_pres sM (by simp)).trans hM₁
    have hPB₂ : y₂.regs sPowBase = powBase := (hy₂_pres sPowBase (by simp)).trans hPB₁
    have hTB₂ : y₂.regs sTreeBase = treeBase := (hy₂_pres sTreeBase (by decide)).trans hTB₁
    have hTS₂ : y₂.regs sTreeStride = 2 * 2 ^ h := (hy₂_pres sTreeStride (by decide)).trans hTS₁
    have hCP₂ : y₂.regs sCertPtr = x.regs sCertPtr := (hy₂_pres sCertPtr (by decide)).trans hCP₁
    have hDone₂ : y₂.regs sDone = 0 :=
      (hy₂_pres sDone (by decide)).trans ((hy₁_pres sDone (by simp)).trans hrDone)
    have hBP₂ : y₂.regs sBestPos = p := (hy₂_pres sBestPos (by decide)).trans hy₁_bp
    have hBL₂ : y₂.regs sBestLet = j := (hy₂_pres sBestLet (by decide)).trans hy₁_bl
    let branches : ℕ → Code .standard 28 := fun c =>
      if hc : c < k then
        match detNextLetter B eQ q (eα.symm ⟨c, hc⟩) with
        | some qi => ram[sState ← #qi.val; sHead ← sBestPos + sOne]
        | none => ram[sDone ← #1; sResult ← #0]
      else ram[sDone ← #1; sResult ← #0]
    let Post : Data 28 → Prop := fun y =>
      y.regs sZero = 0 ∧ y.regs sOne = 1 ∧ y.regs sN = word.length ∧
      y.regs sH = h ∧ y.regs sM = 2 ^ h ∧ y.regs sPowBase = powBase ∧
      y.regs sTreeBase = treeBase ∧ y.regs sTreeStride = 2 * 2 ^ h ∧
      y.regs sCertPtr = x.regs sCertPtr ∧
      Pow2Rep y.mem powBase h ∧
      ((y.regs sDone = 0 ∧ ∃ alive' head' q',
          head' ≤ word.length ∧
          y.regs sHead = head' ∧ y.regs sState = (eQ q').val ∧
          AllTreesRep y.mem treeBase h word alive' eα ∧
          B.Step (maskConfig word alive head q) (maskConfig word alive' head' q')) ∨
       (y.regs sDone = 1 ∧ y.regs sResult ≤ 1 ∧
          (y.regs sResult = 1 ↔ B.Steps (maskConfig word alive head q) .accept)))
    obtain ⟨y, hy_disp, hy_post⟩ :=
      execWithin_dispatchAux_hit (w := w) (m := k) (j := j) (T := 2)
        (rIdx := sBestLet) (rCmp := sTmp2) (by decide) hj hfit_k
        (branches := branches) (fallback := ram[sDone ← #1; sResult ← #0])
        (x := y₂) hBL₂ (P := Post) (by
          intro y₂' hregs hmem
          have hbr_eq : branches j =
              match detNextLetter B eQ q (eα.symm c₀) with
              | some qi => ram[sState ← #qi.val; sHead ← sBestPos + sOne]
              | none => ram[sDone ← #1; sResult ← #0] := by
            simp only [branches, dite_eq_left hj, c₀]
          rw [hbr_eq]
          cases hdl : detNextLetter B eQ q (eα.symm c₀) with
          | none =>
            have hemp := detNextLetter_eq_none eQ q (eα.symm c₀) hdl
            let y := (y₂'.set sDone 1).set sResult 0
            have hex : ExecWithin (B := .standard) w ram[sDone ← #1; sResult ← #0] y₂' y 2 :=
              (ExecWithin.const hfit1).seq (ExecWithin.const hfit0)
            have hstep_rej : B.Step (maskConfig word alive head q) .reject :=
              (maskConfig_step_read_iff B word alive q hp1 hp2 halive hw_p hnt hpre .reject).mpr
                (Or.inr ⟨hemp, rfl⟩)
            refine ⟨y, hex,
              by wram_simp [y]; exact (hregs sZero (by decide)).trans hZ₂,
              by wram_simp [y]; exact (hregs sOne (by decide)).trans hOne₂,
              by wram_simp [y]; exact (hregs sN (by decide)).trans hN₂,
              by wram_simp [y]; exact (hregs sH (by decide)).trans hH₂,
              by wram_simp [y]; exact (hregs sM (by decide)).trans hM₂,
              by wram_simp [y]; exact (hregs sPowBase (by decide)).trans hPB₂,
              by wram_simp [y]; exact (hregs sTreeBase (by decide)).trans hTB₂,
              by wram_simp [y]; exact (hregs sTreeStride (by decide)).trans hTS₂,
              by wram_simp [y]; exact (hregs sCertPtr (by decide)).trans hCP₂,
              by simpa [y, hmem] using hy₂_pow,
              Or.inr ⟨by wram_simp [y], by wram_simp [y], ?_⟩⟩
            rw [det_steps_accept_iff_of_step hdet hstep_rej]
            have hno : ¬ B.Steps .reject .accept := by
              intro hacc
              cases hacc using Relation.ReflTransGen.head_induction_on with
              | head hbad _ => exact NrNFAwtl.not_step_reject hbad
            wram_simp [y]
            simp [hno]
          | some qi =>
            obtain ⟨hqmem, _⟩ := detNextLetter_eq_some hdet eQ q (eα.symm c₀) hdl
            let y := (y₂'.set sState qi.val).set sHead (p + 1)
            have h1 : ExecWithin (B := .standard) w ram[sState ← #qi.val] y₂'
                (y₂'.set sState qi.val) 1 :=
              ExecWithin.const (hfit_mQ.of_le (by have := qi.isLt; omega))
            have h2 : ExecWithin (B := .standard) w ram[sHead ← sBestPos + sOne]
                (y₂'.set sState qi.val) y 1 := by
              have hBP' : (y₂'.set sState qi.val).regs sBestPos = p := by
                wram_simp; exact (hregs sBestPos (by decide)).trans hBP₂
              have hOne' : (y₂'.set sState qi.val).regs sOne = 1 := by
                wram_simp; exact (hregs sOne (by decide)).trans hOne₂
              simpa [y, BinOp.eval, hBP', hOne'] using
                ExecWithin.bin (w := w) (f := .add) (d := sHead) (i := sBestPos) (j := sOne)
                  (x := y₂'.set sState qi.val)
                  (by simpa [BinOp.eval, hBP', hOne'] using hfit_n.of_le (by omega))
            have hstep_read : B.Step (maskConfig word alive head q)
                (maskConfig word (Function.update alive p false) (p + 1) (eQ.symm qi)) :=
              (maskConfig_step_read_iff B word alive q hp1 hp2 halive hw_p hnt hpre _).mpr
                (Or.inl ⟨eQ.symm qi, hqmem, rfl⟩)
            refine ⟨y, (h1.seq h2).mono (by omega),
              by wram_simp [y]; exact (hregs sZero (by decide)).trans hZ₂,
              by wram_simp [y]; exact (hregs sOne (by decide)).trans hOne₂,
              by wram_simp [y]; exact (hregs sN (by decide)).trans hN₂,
              by wram_simp [y]; exact (hregs sH (by decide)).trans hH₂,
              by wram_simp [y]; exact (hregs sM (by decide)).trans hM₂,
              by wram_simp [y]; exact (hregs sPowBase (by decide)).trans hPB₂,
              by wram_simp [y]; exact (hregs sTreeBase (by decide)).trans hTB₂,
              by wram_simp [y]; exact (hregs sTreeStride (by decide)).trans hTS₂,
              by wram_simp [y]; exact (hregs sCertPtr (by decide)).trans hCP₂,
              by simpa [y, hmem] using hy₂_pow,
              Or.inl ⟨by wram_simp [y]; exact (hregs sDone (by decide)).trans hDone₂,
                Function.update alive p false, p + 1, eQ.symm qi, by omega,
                by wram_simp [y], by wram_simp [y, eQ.apply_symm_apply],
                by simpa [y, hmem] using hy₂_trees, hstep_read⟩⟩)
    have htot : ExecWithin w (stepDetStateCode B eQ eα q) x y
        (k * (28 * h + k + 30) + 15 * h + 9 * k + 22) := by
      unfold stepDetStateCode
      exact (hy₁_exec.seq (ExecWithin.branch_pos hltM (hy₂_exec.seq hy_disp))).mono (by omega)
    exact ⟨y, htot, hy_post⟩

/-! ## Full Simulation Correctness and Theorem 18 -/

/-- End-to-end execution bound for `simNrDFAwtlCode` on `A.noLoop`. -/
private theorem execWithin_simNrDFAwtl {Q α : Type*} [Finite Q] {mQ k : ℕ}
    (A : NrNFAwtl Q α) (hdet : A.IsDet) (eQ : (Q × Set Q) ≃ Fin mQ) (eα : α ≃ Fin k)
    {q₀ : Q} (hq₀ : q₀ ∈ A.init)
    (word : List α) {w : ℕ}
    (hw : 1 ≤ w)
    (hfit_k : Fits w k)
    (hfit_mQ : Fits w mQ)
    (hfit_mem : Fits w (word.length + 2 + 2 ^ segHeight word.length + 2 +
      (k + 1) * (2 * 2 ^ segHeight word.length)))
    (hfit_steps : Fits w ((word.length + 1) * (Nat.card Q + 1) + 1)) :
    let B := A.noLoop
    let h := segHeight word.length
    let stepT := k * (28 * h + k + 30) + 15 * h + 9 * k + 4 * mQ + 25
    let totalT := 6 * h + word.length * (15 * h + 5 * k + 18) +
      ((word.length + 1) * (Nat.card Q + 1) + 1) * (stepT + 2) + 25
    ∃ y, ExecWithin w (simNrDFAwtlCode B eQ eα (q₀, ∅)) (.init (encodeWord eα word)) y totalT ∧
      y.regs sResult ≤ 1 ∧ (y.regs sResult = 1 ↔ word ∈ A.language) := by
  let B := A.noLoop
  have hBdet : B.IsDet := A.noLoop_isDet hdet
  have hBlang : B.language = A.language := A.noLoop_language
  have hq₀_init : (q₀, ∅) ∈ B.init := NrNFAwtl.mem_noLoop_init_iff.mpr ⟨hq₀, rfl⟩
  have hq₀_uniq : ∀ qs ∈ B.init, qs = (q₀, ∅) := by
    intro qs hqs
    obtain ⟨r, hr, huniq⟩ := (NrNFAwtl.isDet_iff.mp hBdet).1
    exact (huniq qs hqs).trans (huniq (q₀, ∅) hq₀_init).symm
  have hacc_iff : word ∈ A.language ↔ B.Steps (.running [] (q₀, ∅) word) .accept := by
    rw [← hBlang, NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff]
    constructor
    · rintro ⟨qs, hqs, hst⟩; rw [hq₀_uniq qs hqs] at hst; exact hst
    · intro hst; exact ⟨(q₀, ∅), hq₀_init, hst⟩
  set n := word.length
  set h := segHeight n
  set M := 2 ^ h
  set powBase := n + 2
  set treeBase := powBase + M + 2
  have hn_le_M : n ≤ M := le_two_pow_segHeight n
  have hh_lt_M : h < M := lt_two_pow_self h
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := Fits.mono (by decide : Fits 1 1) hw
  have hfit2 : Fits w 2 := hfit_mem.of_le (by omega)
  have hfit_pb : Fits w powBase := hfit_mem.of_le (by omega)
  have hfit_M : Fits w M := hfit_mem.of_le (by omega)
  have hfit_mem_k : Fits w (treeBase + k * (2 * M)) := hfit_mem.of_le (by
    dsimp only [treeBase, powBase]; nlinarith)
  have hfit_2M : Fits w (2 * M) := hfit_mem.of_le (by nlinarith)
  have hfit_tb : Fits w treeBase := hfit_mem_k.of_le (by omega)
  have hfit_pbm : Fits w (powBase + M) := hfit_mem_k.of_le (by omega)
  have hfit_pbh : Fits w (powBase + h) := hfit_mem_k.of_le (by omega)
  -- Phase 1: load `n`, compute `powBase = n + 2`, run `buildPow2Code`.
  let x₀ : Data 28 := .init (encodeWord eα word)
  let x₁ := x₀.set sN n
  let x₂ := x₁.set sTmp1 2
  let x₃ := x₂.set sPowBase powBase
  have hp1 : ExecWithin (B := .standard) w ram[sN ← *sZero] x₀ x₁ 1 := by
    have h0 : x₀.regs sZero = 0 := rfl
    have hm0 : x₀.mem 0 = n := by simp [x₀, encodeWord_length, n]
    simpa [x₁, h0, hm0] using
      ExecWithin.load (B := .standard) (w := w) (x := x₀) (d := sN) (a := sZero)
  have hp2 : ExecWithin (B := .standard) w ram[sTmp1 ← #2] x₁ x₂ 1 := ExecWithin.const hfit2
  have hp3 : ExecWithin (B := .standard) w ram[sPowBase ← sN + sTmp1] x₂ x₃ 1 := by
    have hN2 : x₂.regs sN = n := by wram_simp [x₂, x₁]
    have hT2 : x₂.regs sTmp1 = 2 := by wram_simp [x₂]
    simpa [x₃, BinOp.eval, hN2, hT2, powBase] using
      ExecWithin.bin (w := w) (f := .add) (d := sPowBase) (i := sN) (j := sTmp1) (x := x₂)
        (by simpa [BinOp.eval, hN2, hT2, powBase] using hfit_pb)
  obtain ⟨x₄, hx₄_exec, hZ₄, hOne₄, hN₄, hPB₄, hH₄, hM₄, _, hPow₄, hFr₄⟩ :=
    execWithin_buildPow2_emb (x := x₃) hw hfit_M hfit_pbh
      (by wram_simp [x₃, x₂, x₁]) (by wram_simp [x₃])
  -- Phase 2: compute `treeStride = 2 * M`, `treeBase = powBase + M + 2`, run `initTreesLoopCode`.
  let x₅ := x₄.set sTreeStride (2 * M)
  let x₆ := x₅.set sTmp1 2
  let x₇ := x₆.set sTreeBase (powBase + M)
  let x₈ := x₇.set sTreeBase treeBase
  have hp5 : ExecWithin (B := .standard) w ram[sTreeStride ← sM + sM] x₄ x₅ 1 := by
    simpa [x₅, BinOp.eval, hM₄, ← two_mul] using
      ExecWithin.bin (w := w) (f := .add) (d := sTreeStride) (i := sM) (j := sM) (x := x₄)
        (by simpa [BinOp.eval, hM₄, ← two_mul] using hfit_2M)
  have hp6 : ExecWithin (B := .standard) w ram[sTmp1 ← #2] x₅ x₆ 1 := ExecWithin.const hfit2
  have hp7 : ExecWithin (B := .standard) w ram[sTreeBase ← sPowBase + sM] x₆ x₇ 1 := by
    have hPB6 : x₆.regs sPowBase = powBase := by wram_simp [x₆, x₅, hPB₄]
    have hM6 : x₆.regs sM = M := by wram_simp [x₆, x₅, hM₄]; rfl
    simpa [x₇, BinOp.eval, hPB6, hM6] using
      ExecWithin.bin (w := w) (f := .add) (d := sTreeBase) (i := sPowBase) (j := sM) (x := x₆)
        (by simpa [BinOp.eval, hPB6, hM6] using hfit_pbm)
  have hp8 : ExecWithin (B := .standard) w ram[sTreeBase ← sTreeBase + sTmp1] x₇ x₈ 1 := by
    have hTB7 : x₇.regs sTreeBase = powBase + M := by wram_simp [x₇]
    have hT7 : x₇.regs sTmp1 = 2 := by wram_simp [x₇, x₆]
    simpa [x₈, BinOp.eval, hTB7, hT7, treeBase] using
      ExecWithin.bin (w := w) (f := .add) (d := sTreeBase) (i := sTreeBase) (j := sTmp1) (x := x₇)
        (by simpa [BinOp.eval, hTB7, hT7, treeBase] using hfit_tb)
  have hx₈_mem : x₈.mem = x₄.mem := by wram_simp [x₈, x₇, x₆, x₅]
  have hWord₈ : ∀ i, i < n → x₈.mem (i + 1) = (encodeWord eα word).getD i 0 := by
    intro i hi
    rw [hx₈_mem, hFr₄ (i + 1) (Or.inl (by omega))]
    simp [x₃, x₂, x₁, x₀]
  have hTrees₈ : AllTreesRep x₈.mem treeBase h word (fun _ => false) eα := by
    refine allTreesRep_of_zero word eα fun a ha1 _ => ?_
    rw [hx₈_mem, hFr₄ a (Or.inr (by omega))]
    simp only [x₃, x₂, x₁, x₀, Data.set_mem, Data.init]
    have hne0 : a ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by rw [encodeWord_length]; omega)]
    rfl
  obtain ⟨x₉, hx₉_exec, hx₉_pres, hx₉_pow, hx₉_trees, _⟩ :=
    execWithin_initTreesLoop (x := x₈) (wordOffset := 1) word eα hw hn_le_M (by omega) (by omega)
      hfit_k hfit_mem_k (hfit_mem_k.of_le (by omega))
      (by wram_simp [x₈, x₇, x₆, x₅, hZ₄]) (by wram_simp [x₈, x₇, x₆, x₅, hOne₄])
      (by wram_simp [x₈, x₇, x₆, x₅, hN₄]; rfl) (by wram_simp [x₈, x₇, x₆, x₅, hH₄]; rfl)
      (by wram_simp [x₈, x₇, x₆, x₅, hM₄]; rfl) (by wram_simp [x₈, x₇, x₆, x₅, hPB₄])
      (by wram_simp [x₈]) (by wram_simp [x₈, x₇, x₆, x₅]; rfl)
      hWord₈ (hx₈_mem ▸ hPow₄) hTrees₈
  -- Phase 3: initialize simulation registers and run the main loop.
  let x₁₀ := ((((x₉.set sState (eQ (q₀, ∅)).val).set sHead 0).set sDone 0).set sResult 0).set
    sCertPtr 0
  have hq0_fit : Fits w (eQ (q₀, ∅)).val := hfit_mQ.of_le (by have := (eQ (q₀, ∅)).isLt; omega)
  have hZ₉ : x₉.regs sZero = 0 :=
    (hx₉_pres sZero (by simp)).trans (by wram_simp [x₈, x₇, x₆, x₅, hZ₄])
  have hOne₉ : x₉.regs sOne = 1 :=
    (hx₉_pres sOne (by simp)).trans (by wram_simp [x₈, x₇, x₆, x₅, hOne₄])
  have hN₉ : x₉.regs sN = n :=
    (hx₉_pres sN (by simp)).trans (by wram_simp [x₈, x₇, x₆, x₅, hN₄])
  have hH₉ : x₉.regs sH = h :=
    (hx₉_pres sH (by simp)).trans (by wram_simp [x₈, x₇, x₆, x₅, hH₄]; rfl)
  have hM₉ : x₉.regs sM = M :=
    (hx₉_pres sM (by simp)).trans (by wram_simp [x₈, x₇, x₆, x₅, hM₄]; rfl)
  have hPB₉ : x₉.regs sPowBase = powBase :=
    (hx₉_pres sPowBase (by simp)).trans (by wram_simp [x₈, x₇, x₆, x₅, hPB₄])
  have hTB₉ : x₉.regs sTreeBase = treeBase :=
    (hx₉_pres sTreeBase (by decide)).trans (by wram_simp [x₈])
  have hTS₉ : x₉.regs sTreeStride = 2 * M :=
    (hx₉_pres sTreeStride (by decide)).trans (by wram_simp [x₈, x₇, x₆, x₅])
  set maxSteps := (n + 1) * (Nat.card Q + 1)
  set stepT := k * (28 * h + k + 30) + 15 * h + 9 * k + 4 * mQ + 25
  let stepBody : Code .standard 28 := ram[
    ⟪dispatchAux sState sTmp2
      (fun qi =>
        if hqi : qi < mQ then stepDetStateCode B eQ eα (eQ.symm ⟨qi, hqi⟩)
        else ram[sDone ← #1; sResult ← #0])
      ram[sDone ← #1; sResult ← #0] mQ⟫;
    sCertPtr ← sCertPtr + sOne
  ]
  let I : Data 28 → Prop := fun s =>
    s.regs sZero = 0 ∧ s.regs sOne = 1 ∧ s.regs sN = n ∧
    s.regs sH = h ∧ s.regs sM = M ∧ s.regs sPowBase = powBase ∧
    s.regs sTreeBase = treeBase ∧ s.regs sTreeStride = 2 * M ∧
    Pow2Rep s.mem powBase h ∧
    ((s.regs sDone = 0 ∧ s.regs sCertPtr ≤ maxSteps ∧
        ∃ alive head q,
          head ≤ n ∧ s.regs sHead = head ∧ s.regs sState = (eQ q).val ∧
          AllTreesRep s.mem treeBase h word alive eα ∧
          B.StepsN (s.regs sCertPtr) (.running [] (q₀, ∅) word) (maskConfig word alive head q)) ∨
     (s.regs sDone = 1 ∧ s.regs sCertPtr ≤ maxSteps + 1 ∧ s.regs sResult ≤ 1 ∧
        (s.regs sResult = 1 ↔ word ∈ A.language)))
  have hx₁₀_I : I x₁₀ := by
    refine ⟨by wram_simp [x₁₀, hZ₉], by wram_simp [x₁₀, hOne₉], by wram_simp [x₁₀, hN₉],
      by wram_simp [x₁₀, hH₉], by wram_simp [x₁₀, hM₉], by wram_simp [x₁₀, hPB₉],
      by wram_simp [x₁₀, hTB₉], by wram_simp [x₁₀, hTS₉], by simpa [x₁₀] using hx₉_pow,
      Or.inl ⟨by wram_simp [x₁₀], by wram_simp [x₁₀]; omega,
        fun i => decide (i < n), 0, (q₀, ∅), Nat.zero_le _, by wram_simp [x₁₀],
        by wram_simp [x₁₀], by simpa [x₁₀] using hx₉_trees, ?_⟩⟩
    have hcp0 : x₁₀.regs sCertPtr = 0 := by wram_simp [x₁₀]
    rw [hcp0, maskConfig_init]
    exact .zero
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .eq sDone sZero) (body := stepBody)
    I (fun s => maxSteps + 1 - s.regs sCertPtr) (T := stepT) (by
    intro s hIs hcond
    rcases hIs with ⟨hZ, hOne, hN', hH', hM', hPB', hTB', hTS', hPow', hstate⟩
    have hDone0 : s.regs sDone = 0 := by simpa [Cond.holds_eq, hZ] using hcond
    rcases hstate with ⟨_, hCP_le, alive, head, q, hhead, hrHead, hrState, hTrees, hStepsN⟩ |
      ⟨hDone1, _⟩
    · have hSteps_reach : B.Steps (.running [] (q₀, ∅) word) (maskConfig word alive head q) :=
        NrNFAwtl.steps_iff_exists_stepsN.mpr ⟨s.regs sCertPtr, hStepsN⟩
      let brs : ℕ → Code .standard 28 := fun qi =>
        if hqi : qi < mQ then stepDetStateCode B eQ eα (eQ.symm ⟨qi, hqi⟩)
        else ram[sDone ← #1; sResult ← #0]
      let P1 : Data 28 → Prop := fun y =>
        y.regs sZero = 0 ∧ y.regs sOne = 1 ∧ y.regs sN = n ∧
        y.regs sH = h ∧ y.regs sM = M ∧ y.regs sPowBase = powBase ∧
        y.regs sTreeBase = treeBase ∧ y.regs sTreeStride = 2 * M ∧
        y.regs sCertPtr = s.regs sCertPtr ∧
        Pow2Rep y.mem powBase h ∧
        ((y.regs sDone = 0 ∧ ∃ alive' head' q',
            head' ≤ n ∧ y.regs sHead = head' ∧ y.regs sState = (eQ q').val ∧
            AllTreesRep y.mem treeBase h word alive' eα ∧
            B.Step (maskConfig word alive head q) (maskConfig word alive' head' q')) ∨
         (y.regs sDone = 1 ∧ y.regs sResult ≤ 1 ∧
            (y.regs sResult = 1 ↔ B.Steps (maskConfig word alive head q) .accept)))
      obtain ⟨y₁, hy₁_disp, hy₁_Z, hy₁_One, hy₁_N, hy₁_H, hy₁_M, hy₁_PB, hy₁_TB, hy₁_TS,
        hy₁_CP, hy₁_pow, hy₁_case⟩ :=
        execWithin_dispatchAux_hit (w := w) (m := mQ) (j := (eQ q).val)
          (T := k * (28 * h + k + 30) + 15 * h + 9 * k + 22)
          (rIdx := sState) (rCmp := sTmp2) (by decide) (eQ q).isLt hfit_mQ
          (branches := brs) (fallback := ram[sDone ← #1; sResult ← #0])
          (x := s) hrState (P := P1) (by
            intro s' hregs hmem
            have hbr_eq : brs (eQ q).val = stepDetStateCode B eQ eα q := by
              simp only [brs, dite_eq_left (eQ q).isLt, Fin.eta, eQ.symm_apply_apply]
            rw [hbr_eq]
            obtain ⟨y, hy_exec, hy_rest⟩ :=
              execWithin_stepDetState (x := s') hBdet eQ eα word alive q hw hhead hn_le_M
                (by omega) hfit_k hfit_mQ hfit_mem_k (hfit_mem_k.of_le (by omega))
                ((hregs sZero (by decide)).trans hZ) ((hregs sOne (by decide)).trans hOne)
                ((hregs sN (by decide)).trans hN') ((hregs sH (by decide)).trans hH')
                ((hregs sM (by decide)).trans hM') ((hregs sPowBase (by decide)).trans hPB')
                ((hregs sHead (by decide)).trans hrHead)
                ((hregs sTreeBase (by decide)).trans hTB')
                ((hregs sTreeStride (by decide)).trans hTS')
                ((hregs sDone (by decide)).trans hDone0)
                (hmem ▸ hPow') (hmem ▸ hTrees)
            refine ⟨y, hy_exec, hy_rest.1, hy_rest.2.1, hy_rest.2.2.1, hy_rest.2.2.2.1,
              hy_rest.2.2.2.2.1, hy_rest.2.2.2.2.2.1, hy_rest.2.2.2.2.2.2.1,
              hy_rest.2.2.2.2.2.2.2.1,
              hy_rest.2.2.2.2.2.2.2.2.1.trans (hregs sCertPtr (by decide)),
              hy_rest.2.2.2.2.2.2.2.2.2.1, hy_rest.2.2.2.2.2.2.2.2.2.2⟩)
      let y₂ := y₁.set sCertPtr (s.regs sCertPtr + 1)
      have hinc : ExecWithin (B := .standard) w ram[sCertPtr ← sCertPtr + sOne] y₁ y₂ 1 := by
        simpa [y₂, BinOp.eval, hy₁_CP, hy₁_One] using
          ExecWithin.bin (w := w) (f := .add) (d := sCertPtr) (i := sCertPtr) (j := sOne) (x := y₁)
            (by simpa [BinOp.eval, hy₁_CP, hy₁_One] using hfit_steps.of_le (by omega))
      refine ⟨y₂, (hy₁_disp.seq hinc).mono (by omega),
        ⟨by wram_simp [y₂, hy₁_Z], by wram_simp [y₂, hy₁_One], by wram_simp [y₂, hy₁_N],
         by wram_simp [y₂, hy₁_H], by wram_simp [y₂, hy₁_M], by wram_simp [y₂, hy₁_PB],
         by wram_simp [y₂, hy₁_TB], by wram_simp [y₂, hy₁_TS], by simpa [y₂] using hy₁_pow, ?_⟩,
        by wram_simp [y₂]; omega⟩
      rcases hy₁_case with ⟨hD0', alive', head', q', hhead', hH_eq, hS_eq, hTr', hstep⟩ |
        ⟨hD1', hRes_le, hRes_iff⟩
      · left
        have hStepsN' : B.StepsN (s.regs sCertPtr + 1) (.running [] (q₀, ∅) word)
            (maskConfig word alive' head' q') := by
          have hsn_append : ∀ {m : ℕ} {c₁ c₂ c₃ : NrNFAwtl.Config (Q × Set Q) α},
              B.StepsN m c₁ c₂ → B.Step c₂ c₃ → B.StepsN (m + 1) c₁ c₃ := by
            intro m c₁ c₂ c₃ hs hst
            induction hs with
            | zero => exact .succ hst .zero
            | succ hs1 _ ih => exact .succ hs1 (ih hst)
          exact hsn_append hStepsN hstep
        have hle_max : s.regs sCertPtr + 1 ≤ maxSteps := A.noLoop_stepsN_le hStepsN'
        exact ⟨by wram_simp [y₂, hD0'], by wram_simp [y₂]; exact hle_max,
          alive', head', q', hhead', by wram_simp [y₂, hH_eq], by wram_simp [y₂, hS_eq],
          by simpa [y₂] using hTr', by wram_simp [y₂]; exact hStepsN'⟩
      · right
        have hreach_iff : B.Steps (.running [] (q₀, ∅) word) .accept ↔
            B.Steps (maskConfig word alive head q) .accept :=
          det_steps_accept_iff_of_steps hBdet hSteps_reach
        exact ⟨by wram_simp [y₂, hD1'], by wram_simp [y₂]; omega,
          by wram_simp [y₂]; exact hRes_le,
          by wram_simp [y₂]; exact hRes_iff.trans (hreach_iff.symm.trans hacc_iff.symm)⟩
    · omega)
    hx₁₀_I
  obtain ⟨y, hy_exec, ⟨hZ, _, _, _, _, _, _, _, _, hfinal⟩, hstop⟩ := hloop
  have hDone_ne : y.regs sDone ≠ 0 := by simpa [Cond.holds_eq, hZ] using hstop
  rcases hfinal with ⟨hD0, _⟩ | ⟨_, _, hRes_le, hRes_iff⟩
  · exact False.elim (hDone_ne hD0)
  · have hx10_cp : x₁₀.regs sCertPtr = 0 := by wram_simp [x₁₀]
    have hfull : ExecWithin w (simNrDFAwtlCode B eQ eα (q₀, ∅)) x₀ y
        (6 * h + n * (15 * h + 5 * k + 18) + (maxSteps + 1) * (stepT + 2) + 25) := by
      unfold simNrDFAwtlCode
      have hseq := hp1.seq (hp2.seq (hp3.seq (hx₄_exec.seq (hp5.seq (hp6.seq (hp7.seq
        (hp8.seq (hx₉_exec.seq ((ExecWithin.const hq0_fit).seq ((ExecWithin.const hfit0).seq
          ((ExecWithin.const hfit0).seq ((ExecWithin.const hfit0).seq
            ((ExecWithin.const hfit0).seq hy_exec)))))))))))))
      exact hseq.mono (by rw [hx10_cp, Nat.sub_zero]; dsimp only [n, h]; omega)
    exact ⟨y, hfull, hRes_le, hRes_iff⟩

private theorem ram_time_bound_arith {C_ram C₀ C₁ t L n w b : ℕ}
    (htL : t + L + 1 ≤ (C₁ + 2) * (n + 1) * b)
    (hw : w + 1 ≤ (C₀ + 2) * b) :
    C_ram * (t + L + 1) * (w + 1) ≤ (C_ram * (C₁ + 2) * (C₀ + 2)) * (n + 1) * b ^ 2 := by
  calc C_ram * (t + L + 1) * (w + 1)
      ≤ C_ram * ((C₁ + 2) * (n + 1) * b) * ((C₀ + 2) * b) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C_ram htL) hw
    _ = (C_ram * (C₁ + 2) * (C₀ + 2)) * (n + 1) * b ^ 2 := by ring

/-- **Theorem 18 (`ThmCompl`, `main.tex:1145-1147`)**:
For every finite-state `nrDFAwtl` `A` over a finite alphabet `α` enumerated by `eα : α ≃ Fin k`,
the membership problem `w ∈ A.language` is decidable:
1. on a deterministic additive-fragment `Cslib.WordRAM` program `p : Program .standard 28` in
   `O((w.length + 1) * (Nat.log 2 (w.length + 1) + 1))` instructions at word width
   `Nat.log 2 (w.length + 1) + C₀`; and
2. on a deterministic Cook–Reckhow logarithmic-cost `Cslib.RAM.Program` (`ToRAM.preparedProgram p`)
   on input `RAM.Input.encode 5 (encodeWord eα w)` in
   `O((w.length + 1) * (Nat.log 2 (w.length + 1) + 1) ^ 2)` logarithmic time. -/
theorem thmCompl {Q α : Type*} [Finite Q] {k : ℕ}
    (A : NrNFAwtl Q α) (hdet : A.IsDet) (eα : α ≃ Fin k) :
    ∃ (p : Cslib.WordRAM.Program .standard 28) (C₀ C₁ C₂ : ℕ),
      p.IsAdditive ∧
      ∀ w : List α,
        let n := w.length
        let b := Nat.log 2 (n + 1) + 1
        ∃ out : ℕ, out ≤ 1 ∧ (out = 1 ↔ w ∈ A.language) ∧
          (∃ t ≤ C₁ * (n + 1) * b,
            Cslib.WordRAM.Executes (Nat.log 2 (n + 1) + C₀) p
              (Cslib.WordRAM.State.init (encodeWord eα w)) out t) ∧
          Cslib.RAM.HaltsWithResultInTime Cslib.RAM.logCost
            (Cslib.WordRAM.ToRAM.preparedProgram p)
            (Cslib.RAM.Input.encode 5 (encodeWord eα w))
            out (C₂ * (n + 1) * b ^ 2) := by
  classical
  obtain ⟨q₀, hq₀, _⟩ := (NrNFAwtl.isDet_iff.mp hdet).1
  obtain ⟨mQ, ⟨eQ⟩⟩ := Finite.exists_equiv_fin (Q × Set Q)
  let B := A.noLoop
  let c := simNrDFAwtlCode B eQ eα (q₀, ∅)
  let p := c.program sResult
  have hp_add : p.IsAdditive :=
    codeIsAdditive_program (codeIsAdditive_simNrDFAwtl B eQ eα _) sResult
  set K := max (max k mQ) ((4 * k + 8) + (Nat.card Q + 1) + 10)
  let C₀ := Nat.log 2 (K + 1) + 4
  let stepC := k * (28 + k + 30) + 15 + 9 * k + 4 * mQ + 27
  let C₁ := 6 + (15 + 5 * k + 18) + (Nat.card Q + 2) * stepC + 30
  let R := Cslib.WordRAM.ToRAM.memoryBase 28
  let C_ram := (24 + R) * (Cslib.RAM.bitLength (R + 5) + 2) + 8 * (Cslib.RAM.bitLength R + 1)
  let C₂ := C_ram * (C₁ + 2) * (C₀ + 2)
  refine ⟨p, C₀, C₁, C₂, hp_add, fun word => ?_⟩
  set n := word.length
  set b := Nat.log 2 (n + 1) + 1
  set w := Nat.log 2 (n + 1) + C₀
  have hw1 : 1 ≤ w := by omega
  -- Establish word-width fitting bounds `v < 2 ^ w`.
  have h2pow_n : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  have h2pow_K : K + 1 < 2 ^ (Nat.log 2 (K + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (K + 1)
  have h2w : 4 * (n + 1) * (K + 1) < 2 ^ w := by
    have hmul : (n + 1) * (K + 1) <
        2 ^ (Nat.log 2 (n + 1) + 1) * 2 ^ (Nat.log 2 (K + 1) + 1) :=
      Nat.mul_lt_mul'' h2pow_n h2pow_K
    rw [← pow_add] at hmul
    have h4 : 4 * 2 ^ (Nat.log 2 (n + 1) + 1 + (Nat.log 2 (K + 1) + 1)) ≤ 2 ^ w := by
      have : 4 = 2 ^ 2 := by decide
      rw [this, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  have hk_le_K : k ≤ K := le_trans (le_max_left k mQ) (le_max_left _ _)
  have hmQ_le_K : mQ ≤ K := le_trans (le_max_right k mQ) (le_max_left _ _)
  have hfit_k : Fits w k := by rw [fits_iff]; nlinarith
  have hfit_mQ : Fits w mQ := by rw [fits_iff]; nlinarith
  have hM_le : 2 ^ segHeight n ≤ 2 * n + 1 := two_pow_segHeight_le n
  have hK_ge : (4 * k + 8) + (Nat.card Q + 1) + 10 ≤ K := le_max_right _ _
  have hfit_mem : Fits w (n + 2 + 2 ^ segHeight n + 2 + (k + 1) * (2 * 2 ^ segHeight n)) := by
    rw [fits_iff]
    have hbound : n + 2 + 2 ^ segHeight n + 2 + (k + 1) * (2 * 2 ^ segHeight n) ≤
        (n + 1) * (4 * k + 8) + (2 * k + 7) := by nlinarith
    nlinarith
  have hfit_steps : Fits w ((n + 1) * (Nat.card Q + 1) + 1) := by
    rw [fits_iff]; nlinarith
  have hInputFits : InputFits w (encodeWord eα word) := by
    refine ⟨?_, fun v hv => hfit_k.of_le (Nat.le_of_lt (encodeWord_lt eα word v hv))⟩
    rw [encodeWord_length, fits_iff]; nlinarith
  obtain ⟨y, ⟨t₀, ht₀_le, hy_exec⟩, hy_le, hy_iff⟩ :=
    execWithin_simNrDFAwtl A hdet eQ eα hq₀ word hw1 hfit_k hfit_mQ hfit_mem hfit_steps
  have hh_le : segHeight n ≤ b := segHeight_le_log n
  have hb_ge1 : 1 ≤ b := by omega
  have ht_bound : t₀ + 1 ≤ C₁ * (n + 1) * b := by
    have hstep_le : k * (28 * segHeight n + k + 30) + 15 * segHeight n + 9 * k + 4 * mQ + 27 ≤
        stepC * b := by
      have h1 : 28 * segHeight n + k + 30 ≤ (28 + k + 30) * b := by nlinarith
      have h2 := Nat.mul_le_mul_left k h1
      dsimp only [stepC]
      nlinarith
    have hmul1 : ((n + 1) * (Nat.card Q + 1) + 1) *
        (k * (28 * segHeight n + k + 30) + 15 * segHeight n + 9 * k + 4 * mQ + 27) ≤
        (Nat.card Q + 2) * stepC * (n + 1) * b := by
      have hle1 : (n + 1) * (Nat.card Q + 1) + 1 ≤ (Nat.card Q + 2) * (n + 1) := by nlinarith
      calc ((n + 1) * (Nat.card Q + 1) + 1) * _
          ≤ ((Nat.card Q + 2) * (n + 1)) * (stepC * b) := Nat.mul_le_mul hle1 hstep_le
        _ = (Nat.card Q + 2) * stepC * (n + 1) * b := by ring
    have hmul2 : n * (15 * segHeight n + 5 * k + 18) ≤ (15 + 5 * k + 18) * (n + 1) * b := by
      have : 15 * segHeight n + 5 * k + 18 ≤ (15 + 5 * k + 18) * b := by nlinarith
      nlinarith
    dsimp only [C₁]
    nlinarith
  have hexec : Executes w p (.init (encodeWord eα word)) (y.regs sResult) (t₀ + 1) := by
    simpa [p, c, B, State.init] using hy_exec.executes sResult
  refine ⟨y.regs sResult, hy_le, hy_iff, ⟨t₀ + 1, ht_bound, hexec⟩, ?_⟩
  have hram := Cslib.WordRAM.ToRAM.haltsWithResultInTime_prepared hp_add hInputFits hexec
  refine hram.mono ?_
  have hw_le : w + 1 ≤ (C₀ + 2) * b := by dsimp only [w, b]; nlinarith
  have htn_le : (t₀ + 1) + (encodeWord eα word).length + 1 ≤ (C₁ + 2) * (n + 1) * b := by
    rw [encodeWord_length]; nlinarith
  exact ram_time_bound_arith (C_ram := C_ram) (C₀ := C₀) (C₁ := C₁) htn_le hw_le

end Papers.arxiv_2208_14729
