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

public import Papers.arxiv_2208_14729.ComplexityDet
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Additive Word-RAM Certificate Verifier Core for `nrNFAwtl`

This module defines the certificate encoding `encodeWordCert`, the pure certificate validity
predicates `IsValidCert` and `IsValidStartCert` (with soundness and completeness against
`A.noLoop`), and the additive-fragment `Code .standard 28` verifier `verifyNrNFAwtlCode` along
with single-step correctness (`execWithin_stepVerState`).
-/

public section

namespace Papers.arxiv_2208_14729

open Cslib.WordRAM

/-! ## Word + Certificate Encoding and Pure Certificate Semantics -/

/-- Length-prefixed encoding of a word `w` together with a state-sequence certificate `cert`. -/
def encodeWordCert {α : Type*} {k : ℕ} (eα : α ≃ Fin k) (w : List α) (cert : List ℕ) : List ℕ :=
  w.length :: (encodeWord eα w ++ cert)

/-- Length of `encodeWordCert`. -/
theorem encodeWordCert_length {α : Type*} {k : ℕ} (eα : α ≃ Fin k) (w : List α) (cert : List ℕ) :
    (encodeWordCert eα w cert).length = 1 + w.length + cert.length := by
  simp only [encodeWordCert, List.length_cons, List.length_append, encodeWord_length]
  omega

/-- Relationship between `encodeWordCert` and length-prefixed `encodeWord ++ cert`. -/
theorem encodeWordCert_eq_cons_append {α : Type*} {k : ℕ} (eα : α ≃ Fin k) (w : List α)
    (cert : List ℕ) :
    encodeWordCert eα w cert = (encodeWord eα w).length :: (encodeWord eα w ++ cert) := by
  rw [encodeWord_length]; rfl

/-- Membership characterization for `encodeWordCert`. -/
theorem mem_encodeWordCert_iff {α : Type*} {k : ℕ} (eα : α ≃ Fin k) (w : List α)
    (cert : List ℕ) (v : ℕ) :
    v ∈ encodeWordCert eα w cert ↔ v = w.length ∨ v ∈ encodeWord eα w ∨ v ∈ cert := by
  simp [encodeWordCert]

/-- Pure recursive validity of a remaining state-sequence certificate `rest` from configuration
`maskConfig word alive head q`. -/
noncomputable def IsValidCert {Q' α : Type*} {mQ k : ℕ} (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ)
    (eα : α ≃ Fin k) (M : ℕ) (word : List α) (alive : ℕ → Bool) (head : ℕ) (q : Q')
    (rest : List ℕ) : Prop :=
  let res := minNextGe (letterAct word alive eα) M head (nonTransBool B eα q) k
  if res.1 < M then
    match rest with
    | [] => False
    | qi :: rest' =>
      ∃ (hqi : qi < mQ) (hj : res.2 < k),
        eQ.symm ⟨qi, hqi⟩ ∈ B.delta q (eα.symm ⟨res.2, hj⟩) ∧
        IsValidCert B eQ eα M word (Function.update alive res.1 false) (res.1 + 1)
          (eQ.symm ⟨qi, hqi⟩) rest'
  else
    match B.deltaEnd q with
    | .accept => True
    | .cont S =>
      match rest with
      | [] => False
      | qi :: rest' =>
        ∃ hqi : qi < mQ, eQ.symm ⟨qi, hqi⟩ ∈ S ∧
          IsValidCert B eQ eα M word alive 0 (eQ.symm ⟨qi, hqi⟩) rest'
termination_by rest.length

/-- Full certificate validity starting from an initial state of `B`. -/
def IsValidStartCert {Q' α : Type*} {mQ k : ℕ} (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ)
    (eα : α ≃ Fin k) (M : ℕ) (word : List α) (cert : List ℕ) : Prop :=
  match cert with
  | [] => False
  | qi :: rest =>
    ∃ hqi : qi < mQ, eQ.symm ⟨qi, hqi⟩ ∈ B.init ∧
      IsValidCert B eQ eα M word (fun i => decide (i < word.length)) 0 (eQ.symm ⟨qi, hqi⟩) rest

/-- Unfolding lemma for `IsValidStartCert` on `[]`. -/
theorem isValidStartCert_nil {Q' α : Type*} {mQ k : ℕ} (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ)
    (eα : α ≃ Fin k) (M : ℕ) (word : List α) :
    IsValidStartCert B eQ eα M word [] ↔ False := Iff.rfl

/-- Unfolding lemma for `IsValidStartCert` on `qi :: rest`. -/
theorem isValidStartCert_cons {Q' α : Type*} {mQ k : ℕ} (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ)
    (eα : α ≃ Fin k) (M : ℕ) (word : List α) (qi : ℕ) (rest : List ℕ) :
    IsValidStartCert B eQ eα M word (qi :: rest) ↔
      ∃ hqi : qi < mQ, eQ.symm ⟨qi, hqi⟩ ∈ B.init ∧
        IsValidCert B eQ eα M word (fun i => decide (i < word.length)) 0 (eQ.symm ⟨qi, hqi⟩) rest :=
  Iff.rfl

/-- Soundness of `IsValidCert`: any valid certificate witnesses an accepting `B`-computation. -/
theorem isValidCert_sound {Q' α : Type*} {mQ k M : ℕ} {B : NrNFAwtl Q' α}
    {eQ : Q' ≃ Fin mQ} {eα : α ≃ Fin k} {word : List α} (hM : word.length ≤ M) :
    ∀ {rest : List ℕ} {alive : ℕ → Bool} {head : ℕ} {q : Q'},
      head ≤ word.length →
      IsValidCert B eQ eα M word alive head q rest →
      B.Steps (maskConfig word alive head q) .accept := by
  intro rest
  induction rest with
  | nil =>
    intro alive head q hhead hval
    unfold IsValidCert at hval
    dsimp only at hval
    have hcases := minNextGe_letterAct_cases B eα word alive (M := M) (head := head) q hM
    dsimp only at hcases
    rcases hcases with ⟨hEqM, hall⟩ | ⟨_, _, hp2, _, _, _, _⟩
    · rw [ite_eq_right (by omega)] at hval
      cases hEnd : B.deltaEnd q with
      | accept =>
        exact .head ((maskConfig_step_end_iff B word alive q hhead hall .accept).mpr
          (Or.inl ⟨hEnd, rfl⟩)) .refl
      | cont S => rw [hEnd] at hval; exact False.elim hval
    · rw [ite_eq_left (by omega)] at hval; exact False.elim hval
  | cons qi rest' ih =>
    intro alive head q hhead hval
    unfold IsValidCert at hval
    dsimp only at hval
    have hcases := minNextGe_letterAct_cases B eα word alive (M := M) (head := head) q hM
    dsimp only at hcases
    rcases hcases with ⟨hEqM, hall⟩ | ⟨hj, hp1, hp2, halive, hw_p, hnt, hpre⟩
    · rw [ite_eq_right (by omega)] at hval
      cases hEnd : B.deltaEnd q with
      | accept =>
        exact .head ((maskConfig_step_end_iff B word alive q hhead hall .accept).mpr
          (Or.inl ⟨hEnd, rfl⟩)) .refl
      | cont S =>
        rw [hEnd] at hval
        obtain ⟨hqi, hmemS, hnext⟩ := hval
        have hst := (maskConfig_step_end_iff B word alive q hhead hall
          (maskConfig word alive 0 (eQ.symm ⟨qi, hqi⟩))).mpr
          (Or.inr (Or.inr ⟨S, hEnd, eQ.symm ⟨qi, hqi⟩, hmemS, rfl⟩))
        exact .head hst (ih (Nat.zero_le _) hnext)
    · rw [ite_eq_left (by omega)] at hval
      obtain ⟨hqi, _, hmemD, hnext⟩ := hval
      have hst := (maskConfig_step_read_iff B word alive q hp1 hp2 halive hw_p hnt hpre
        (maskConfig word (Function.update alive _ false) (_ + 1) (eQ.symm ⟨qi, hqi⟩))).mpr
        (Or.inl ⟨eQ.symm ⟨qi, hqi⟩, hmemD, rfl⟩)
      exact .head hst (ih (by omega) hnext)

/-- Soundness of `IsValidStartCert`: a valid start certificate proves `word ∈ B.language`. -/
theorem isValidStartCert_sound {Q' α : Type*} {mQ k M : ℕ} {B : NrNFAwtl Q' α}
    {eQ : Q' ≃ Fin mQ} {eα : α ≃ Fin k} {word : List α} {cert : List ℕ}
    (hM : word.length ≤ M) (hval : IsValidStartCert B eQ eα M word cert) :
    word ∈ B.language := by
  cases cert with
  | nil => exact False.elim hval
  | cons qi rest =>
    obtain ⟨hqi, hinit, hvc⟩ := hval
    rw [NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff]
    refine ⟨eQ.symm ⟨qi, hqi⟩, hinit, ?_⟩
    rw [← maskConfig_init word (eQ.symm ⟨qi, hqi⟩)]
    exact isValidCert_sound hM (Nat.zero_le _) hvc

private theorem maskConfig_ne_accept {Q' α : Type*} (word : List α) (alive : ℕ → Bool)
    {head : ℕ} (q : Q') (hhead : head ≤ word.length) :
    maskConfig word alive head q ≠ .accept := by
  intro heq
  let T : NrNFAwtl Q' α :=
    { tau := fun _ => Set.univ
      init := Set.univ
      delta := fun _ _ => ∅
      deltaEnd := fun _ => .accept
      translucent_delta := fun _ _ _ => rfl }
  have hstep : T.Step (maskConfig word alive head q) .accept :=
    (maskConfig_step_end_iff T word alive q hhead (fun _ _ => trivial) .accept).mpr
      (Or.inl ⟨rfl, rfl⟩)
  rw [heq] at hstep
  cases hstep

private theorem exists_isValidCert_of_stepsN {Q' α : Type*} {mQ k M : ℕ} {B : NrNFAwtl Q' α}
    {eQ : Q' ≃ Fin mQ} {eα : α ≃ Fin k} {word : List α} (hM : word.length ≤ M) :
    ∀ {d : ℕ} {alive : ℕ → Bool} {head : ℕ} {q : Q'},
      head ≤ word.length →
      B.StepsN (d + 1) (maskConfig word alive head q) .accept →
      ∃ rest : List ℕ, rest.length ≤ d ∧ (∀ v ∈ rest, v < mQ) ∧
        IsValidCert B eQ eα M word alive head q rest := by
  intro d
  induction d with
  | zero =>
    intro alive head q hhead hsn
    cases hsn with
    | succ hst hrest =>
      cases hrest with
      | zero =>
        have hcases := minNextGe_letterAct_cases B eα word alive (M := M) (head := head) q hM
        dsimp only at hcases
        rcases hcases with ⟨hEqM, hall⟩ | ⟨_, hp1, hp2, halive, hw_p, hnt, hpre⟩
        · have hiff := (maskConfig_step_end_iff B word alive q hhead hall .accept).mp hst
          rcases hiff with ⟨hEnd, _⟩ | ⟨_, hbad⟩ | ⟨_, _, q', _, hbad⟩
          · refine ⟨[], le_rfl, by simp, ?_⟩
            unfold IsValidCert; dsimp only
            rw [ite_eq_right (by omega), hEnd]
            trivial
          · cases hbad
          · exact False.elim (maskConfig_ne_accept word alive q' (Nat.zero_le _) hbad.symm)
        · have hiff := (maskConfig_step_read_iff B word alive q hp1 hp2 halive hw_p hnt hpre
            .accept).mp hst
          rcases hiff with ⟨q', _, hbad⟩ | ⟨_, hbad⟩
          · exact False.elim (maskConfig_ne_accept word _ q' (by omega) hbad.symm)
          · cases hbad
  | succ d ih =>
    intro alive head q hhead hsn
    cases hsn with
    | @succ _ _ c₂ _ hst hrest =>
      have hcases := minNextGe_letterAct_cases B eα word alive (M := M) (head := head) q hM
      dsimp only at hcases
      rcases hcases with ⟨hEqM, hall⟩ | ⟨hj, hp1, hp2, halive, hw_p, hnt, hpre⟩
      · have hiff := (maskConfig_step_end_iff B word alive q hhead hall c₂).mp hst
        rcases hiff with ⟨hEnd, rfl⟩ | ⟨_, rfl⟩ | ⟨S, hEnd, q', hq'S, rfl⟩
        · refine ⟨[], Nat.zero_le _, by simp, ?_⟩
          unfold IsValidCert; dsimp only
          rw [ite_eq_right (by omega), hEnd]
          trivial
        · cases hrest with
          | succ hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
        · obtain ⟨rest', hlen', hlt', hval'⟩ := ih (Nat.zero_le _) hrest
          refine ⟨(eQ q').val :: rest', by simp; omega, ?_, ?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact (eQ q').isLt
            · exact hlt' v hv'
          · unfold IsValidCert; dsimp only
            rw [ite_eq_right (by omega), hEnd]
            exact ⟨(eQ q').isLt, by simpa using hq'S, by simpa using hval'⟩
      · have hiff := (maskConfig_step_read_iff B word alive q hp1 hp2 halive hw_p hnt hpre c₂).mp
          hst
        rcases hiff with ⟨q', hq'D, rfl⟩ | ⟨_, rfl⟩
        · obtain ⟨rest', hlen', hlt', hval'⟩ := ih (by omega) hrest
          refine ⟨(eQ q').val :: rest', by simp; omega, ?_, ?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact (eQ q').isLt
            · exact hlt' v hv'
          · unfold IsValidCert; dsimp only
            rw [ite_eq_left (by omega)]
            exact ⟨(eQ q').isLt, hj, by simpa using hq'D, by simpa using hval'⟩
        · cases hrest with
          | succ hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)

/-- Completeness of `IsValidStartCert` for `A.noLoop`: every accepted word has a valid certificate
of length `≤ (word.length + 1) * (Nat.card Q + 1)` with entries `< mQ`. -/
theorem exists_isValidStartCert_of_mem {Q α : Type*} [Finite Q] {mQ k M : ℕ}
    (A : NrNFAwtl Q α) (eQ : (Q × Set Q) ≃ Fin mQ) (eα : α ≃ Fin k)
    {word : List α} (hM : word.length ≤ M) (hmem : word ∈ A.language) :
    ∃ cert : List ℕ, cert.length ≤ (word.length + 1) * (Nat.card Q + 1) ∧
      (∀ v ∈ cert, v < mQ) ∧ IsValidStartCert A.noLoop eQ eα M word cert := by
  rw [← A.noLoop_language, NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff] at hmem
  obtain ⟨qs, hqs, hsteps⟩ := hmem
  obtain ⟨d, hsn⟩ := NrNFAwtl.steps_iff_exists_stepsN.mp hsteps
  obtain ⟨hq0, hS0⟩ := NrNFAwtl.mem_noLoop_init_iff.mp hqs
  cases qs with
  | mk q₀ S₀ =>
    dsimp only at hq0 hS0
    subst hS0
    have hd_le : d ≤ (word.length + 1) * (Nat.card Q + 1) := A.noLoop_stepsN_le hsn
    cases d with
    | zero => cases hsn
    | succ d' =>
      rw [← maskConfig_init word (q₀, ∅)] at hsn
      obtain ⟨rest, hlen, hlt, hvc⟩ := exists_isValidCert_of_stepsN hM (Nat.zero_le _) hsn
      refine ⟨(eQ (q₀, ∅)).val :: rest, by simp; omega, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact (eQ (q₀, ∅)).isLt
        · exact hlt v hv'
      · exact ⟨(eQ (q₀, ∅)).isLt, by simpa using hqs, by simpa using hvc⟩

/-! ## Deterministic Additive Word-RAM Certificate Verifier Code -/

/-- Decidable indicator of membership in `S : Set Q'` on `Fin mQ`. -/
noncomputable def memSetBool {Q' : Type*} {mQ : ℕ} (S : Set Q') (eQ : Q' ≃ Fin mQ)
    (q : Fin mQ) : Bool := by
  classical
  exact decide (eQ.symm q ∈ S)

/-- Characterization of `memSetBool`. -/
theorem memSetBool_eq_true_iff {Q' : Type*} {mQ : ℕ} (S : Set Q') (eQ : Q' ≃ Fin mQ)
    (q : Fin mQ) : memSetBool S eQ q = true ↔ eQ.symm q ∈ S := by
  unfold memSetBool; simp

/-- Additive code testing `sTmp1 < m ∧ p ⟨sTmp1, _⟩ = true` and executing `onYes` or `onNo`. -/
def checkBoolCode (m : ℕ) (p : Fin m → Bool) (onYes onNo : Code .standard 28) :
    Code .standard 28 :=
  dispatchAux sTmp1 sTmp2
    (fun j => if hj : j < m then if p ⟨j, hj⟩ then onYes else onNo else onNo) onNo m

/-- `checkBoolCode` is additive whenever `onYes` and `onNo` are additive. -/
theorem codeIsAdditive_checkBool (m : ℕ) (p : Fin m → Bool)
    {onYes onNo : Code .standard 28} (hy : codeIsAdditive onYes) (hn : codeIsAdditive onNo) :
    codeIsAdditive (checkBoolCode m p onYes onNo) := by
  refine codeIsAdditive_dispatchAux _ _ _ _ m (fun j hj => ?_) hn
  simp only [dite_eq_left hj]
  split_ifs <;> assumption

/-- Execution of `checkBoolCode` on a positive membership check. -/
theorem execWithin_checkBool_yes {w m v T : ℕ} {p : Fin m → Bool}
    {onYes onNo : Code .standard 28} {x : Data 28} {P : Data 28 → Prop}
    (hfit_m : Fits w m) (hr : x.regs sTmp1 = v) (hv : v < m) (hp : p ⟨v, hv⟩ = true)
    (hyes : ∀ x' : Data 28, (∀ i, i ≠ sTmp2 → x'.regs i = x.regs i) → x'.mem = x.mem →
      ∃ y, ExecWithin w onYes x' y T ∧ P y) :
    ∃ y, ExecWithin w (checkBoolCode m p onYes onNo) x y (T + 4 * m) ∧ P y := by
  refine execWithin_dispatchAux_hit (w := w) (m := m) (j := v) (T := T)
    (rIdx := sTmp1) (rCmp := sTmp2) (by decide) hv hfit_m hr ?_
  intro x' hregs hmem
  simp only [dite_eq_left hv, hp, ↓reduceIte]
  exact hyes x' hregs hmem

/-- Execution of `checkBoolCode` on a negative or out-of-range check. -/
theorem execWithin_checkBool_no {w m v T : ℕ} {p : Fin m → Bool}
    {onYes onNo : Code .standard 28} {x : Data 28} {P : Data 28 → Prop}
    (hfit_m : Fits w m) (hr : x.regs sTmp1 = v)
    (hno_cond : ∀ hv : v < m, p ⟨v, hv⟩ = false)
    (hno : ∀ x' : Data 28, (∀ i, i ≠ sTmp2 → x'.regs i = x.regs i) → x'.mem = x.mem →
      ∃ y, ExecWithin w onNo x' y T ∧ P y) :
    ∃ y, ExecWithin w (checkBoolCode m p onYes onNo) x y (T + 4 * m) ∧ P y := by
  by_cases hv : v < m
  · refine execWithin_dispatchAux_hit (w := w) (m := m) (j := v) (T := T)
      (rIdx := sTmp1) (rCmp := sTmp2) (by decide) hv hfit_m hr ?_
    intro x' hregs hmem
    simp only [dite_eq_left hv, hno_cond hv, Bool.false_eq_true, ↓reduceIte]
    exact hno x' hregs hmem
  · exact execWithin_dispatchAux_miss (w := w) (m := m) (T := T)
      (rIdx := sTmp1) (rCmp := sTmp2) (by decide) hfit_m (by omega) hno

/-- Additive code verifying one automaton step from fixed state `q` using `*sCertPtr`. -/
noncomputable def stepVerStateCode {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k) (q : Q') : Code .standard 28 :=
  let onFound : Code .standard 28 := ram[
    ⟪deleteAtBestCode k⟫;
    if sCertPtr < sCertEnd then [
      sTmp1 ← *sCertPtr;
      sCertPtr ← sCertPtr + sOne;
      ⟪dispatchAux sBestLet sTmp2
        (fun c =>
          if hc : c < k then
            checkBoolCode mQ (memSetBool (B.delta q (eα.symm ⟨c, hc⟩)) eQ)
              ram[sState ← sTmp1; sHead ← sBestPos + sOne]
              ram[sDone ← #1; sResult ← #0]
          else ram[sDone ← #1; sResult ← #0])
        ram[sDone ← #1; sResult ← #0] k⟫
    ] else [
      sDone ← #1;
      sResult ← #0
    ]
  ]
  let onEnd : Code .standard 28 :=
    match B.deltaEnd q with
    | .accept => ram[sDone ← #1; sResult ← #1]
    | .cont S => ram[
        if sCertPtr < sCertEnd then [
          sTmp1 ← *sCertPtr;
          sCertPtr ← sCertPtr + sOne;
          ⟪checkBoolCode mQ (memSetBool S eQ)
            ram[sState ← sTmp1; sHead ← #0]
            ram[sDone ← #1; sResult ← #0]⟫
        ] else [
          sDone ← #1;
          sResult ← #0
        ]
      ]
  ram[
    ⟪queryNonTransAux k (nonTransBool B eα q) k⟫;
    if sBestPos < sM then [⟪onFound⟫] else [⟪onEnd⟫]
  ]

/-- `stepVerStateCode` is additive. -/
theorem codeIsAdditive_stepVerState {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k) (q : Q') :
    codeIsAdditive (stepVerStateCode B eQ eα q) := by
  unfold stepVerStateCode
  dsimp only
  refine ⟨codeIsAdditive_queryNonTransAux k _ k, ⟨codeIsAdditive_deleteAtBest k,
    ⟨trivial, codeIsAdditive_add _ _ _,
      codeIsAdditive_dispatchAux _ _ _ _ k (fun c hc => ?_) ⟨trivial, trivial⟩⟩,
    ⟨trivial, trivial⟩⟩, ?_⟩
  · simp only [dite_eq_left hc]
    exact codeIsAdditive_checkBool mQ _ ⟨trivial, codeIsAdditive_add _ _ _⟩
      ⟨trivial, trivial⟩
  · cases B.deltaEnd q with
    | accept => exact ⟨trivial, trivial⟩
    | cont S =>
      exact ⟨⟨trivial, codeIsAdditive_add _ _ _,
        codeIsAdditive_checkBool mQ _ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩⟩,
        ⟨trivial, trivial⟩⟩

/-- Initialization phase of `verifyNrNFAwtlCode` (tree setup + initial-state check). -/
noncomputable def verifyInitCode {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) : Code .standard 28 := ram[
  sOne ← #1;
  sTmp1 ← *sZero;
  sCertEnd ← sTmp1 + sOne;
  sN ← *sOne;
  sTmp1 ← #2;
  sCertPtr ← sN + sTmp1;
  sPowBase ← sCertEnd + sTmp1;
  ⟪buildPow2Code.rename segEmb⟫;
  sTreeStride ← sM + sM;
  sTmp1 ← #2;
  sTreeBase ← sPowBase + sM;
  sTreeBase ← sTreeBase + sTmp1;
  ⟪initTreesLoopCode k 2⟫;
  sHead ← #0;
  sDone ← #0;
  sResult ← #0;
  if sCertPtr < sCertEnd then [
    sTmp1 ← *sCertPtr;
    sCertPtr ← sCertPtr + sOne;
    ⟪checkBoolCode mQ (memSetBool B.init eQ)
      ram[sState ← sTmp1]
      ram[sDone ← #1; sResult ← #0]⟫
  ] else [
    sDone ← #1;
    sResult ← #0
  ]
]

/-- Loop body of `verifyNrNFAwtlCode`. -/
noncomputable def verifyStepBody {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k) : Code .standard 28 :=
  dispatchAux sState sTmp2
    (fun qi =>
      if hqi : qi < mQ then stepVerStateCode B eQ eα (eQ.symm ⟨qi, hqi⟩)
      else ram[sDone ← #1; sResult ← #0])
    ram[sDone ← #1; sResult ← #0] mQ

/-- Complete deterministic additive Word-RAM certificate verifier for `B` on `Fin 28`, taking
`Data.init (encodeWordCert eα word cert)`. Leaves `1` in `sResult` iff `cert` is a valid accepting
computation certificate for `word`. -/
noncomputable def verifyNrNFAwtlCode {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k) : Code .standard 28 := ram[
  ⟪verifyInitCode (k := k) B eQ⟫;
  while sDone = sZero do [⟪verifyStepBody B eQ eα⟫]
]

/-- `verifyNrNFAwtlCode` is additive. -/
theorem codeIsAdditive_verifyNrNFAwtl {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k) :
    codeIsAdditive (verifyNrNFAwtlCode B eQ eα) := by
  refine ⟨⟨trivial, trivial, codeIsAdditive_add _ _ _, trivial, trivial,
    codeIsAdditive_add _ _ _, codeIsAdditive_add _ _ _,
    codeIsAdditive_rename buildPow2Code_isAdditive _,
    codeIsAdditive_add _ _ _, trivial, codeIsAdditive_add _ _ _,
    codeIsAdditive_add _ _ _, codeIsAdditive_initTreesLoop k 2,
    trivial, trivial, trivial,
    ⟨⟨trivial, codeIsAdditive_add _ _ _,
      codeIsAdditive_checkBool mQ _ trivial ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩⟩, ?_⟩
  refine codeIsAdditive_dispatchAux _ _ _ _ mQ (fun qi hqi => ?_) ⟨trivial, trivial⟩
  simp only [dite_eq_left hqi]
  exact codeIsAdditive_stepVerState B eQ eα _

/-! ## Single-Step Verifier Correctness (`execWithin_stepVerState`) -/

/-- Shared constant-register and certificate-memory frame invariant for the verifier. -/
def VerFrame (s : Data 28) (n h powBase treeBase : ℕ) (cert : List ℕ) : Prop :=
  s.regs sZero = 0 ∧ s.regs sOne = 1 ∧ s.regs sN = n ∧
  s.regs sH = h ∧ s.regs sM = 2 ^ h ∧ s.regs sPowBase = powBase ∧
  s.regs sTreeBase = treeBase ∧ s.regs sTreeStride = 2 * 2 ^ h ∧
  s.regs sCertEnd = 2 + n + cert.length ∧
  (∀ t < cert.length, s.mem (2 + n + t) = cert.getD t 0) ∧
  Pow2Rep s.mem powBase h

/-- Framing helper for `VerFrame`: modifying registers outside the frame and keeping memory equal
on certificate + `pow2` regions preserves `VerFrame`. -/
theorem VerFrame.of_regs_mem {s₁ s₂ : Data 28} {n h powBase treeBase : ℕ} {cert : List ℕ}
    (hf : VerFrame s₁ n h powBase treeBase cert)
    (hregs : ∀ r : Fin 28,
      r = sZero ∨ r = sOne ∨ r = sN ∨ r = sH ∨ r = sM ∨ r = sPowBase ∨
        r = sTreeBase ∨ r = sTreeStride ∨ r = sCertEnd → s₂.regs r = s₁.regs r)
    (hmem : s₂.mem = s₁.mem) :
    VerFrame s₂ n h powBase treeBase cert :=
  ⟨(hregs sZero (by simp)).trans hf.1,
   (hregs sOne (by simp)).trans hf.2.1,
   (hregs sN (by simp)).trans hf.2.2.1,
   (hregs sH (by simp)).trans hf.2.2.2.1,
   (hregs sM (by simp)).trans hf.2.2.2.2.1,
   (hregs sPowBase (by simp)).trans hf.2.2.2.2.2.1,
   (hregs sTreeBase (by simp)).trans hf.2.2.2.2.2.2.1,
   (hregs sTreeStride (by simp)).trans hf.2.2.2.2.2.2.2.1,
   (hregs sCertEnd (by simp)).trans hf.2.2.2.2.2.2.2.2.1,
   fun t ht => by rw [hmem]; exact hf.2.2.2.2.2.2.2.2.2.1 t ht,
   hmem ▸ hf.2.2.2.2.2.2.2.2.2.2⟩

/-- Correctness of one execution of `stepVerStateCode`. -/
theorem execWithin_stepVerState {Q' α : Type*} {w mQ k powBase treeBase h head cp : ℕ}
    {B : NrNFAwtl Q' α} (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k)
    (word : List α) (cert : List ℕ) (alive : ℕ → Bool) (q : Q') {x : Data 28}
    (hw : 1 ≤ w)
    (hM : word.length ≤ 2 ^ h)
    (hcp_lo : 2 + word.length ≤ cp)
    (hcp_hi : cp ≤ 2 + word.length + cert.length)
    (hdisj_cert : 2 + word.length + cert.length + 2 ≤ powBase)
    (hdisj_pow : powBase + h ≤ treeBase)
    (hfit_k : Fits w k)
    (hfit_mQ : Fits w mQ)
    (hfit_mem : Fits w (treeBase + k * (2 * 2 ^ h)))
    (hfit_ce : Fits w (2 + word.length + cert.length))
    (hFrame : VerFrame x word.length h powBase treeBase cert)
    (hrHead : x.regs sHead = head)
    (hrDone : x.regs sDone = 0)
    (hrCP : x.regs sCertPtr = cp)
    (hTrees : AllTreesRep x.mem treeBase h word alive eα) :
    ∃ y, ExecWithin w (stepVerStateCode B eQ eα q) x y
        (k * (28 * h + k + 30) + 15 * h + 9 * k + 4 * mQ + 26) ∧
      VerFrame y word.length h powBase treeBase cert ∧
      cp ≤ y.regs sCertPtr ∧ y.regs sCertPtr ≤ 2 + word.length + cert.length ∧
      ((y.regs sDone = 0 ∧ y.regs sCertPtr = cp + 1 ∧ ∃ alive' head' q',
          head' ≤ word.length ∧ y.regs sHead = head' ∧ y.regs sState = (eQ q').val ∧
          AllTreesRep y.mem treeBase h word alive' eα ∧
          (IsValidCert B eQ eα (2 ^ h) word alive' head' q'
              (cert.drop (cp + 1 - (2 + word.length))) ↔
            IsValidCert B eQ eα (2 ^ h) word alive head q
              (cert.drop (cp - (2 + word.length))))) ∨
       (y.regs sDone = 1 ∧ y.regs sResult ≤ 1 ∧
          (y.regs sResult = 1 ↔
            IsValidCert B eQ eα (2 ^ h) word alive head q
              (cert.drop (cp - (2 + word.length)))))) := by
  rcases hFrame with ⟨hrZero, hrOne, hrN, hrH, hrM, hrPB, hrTB, hrTS, hrCE, hCertMem, hPow⟩
  have hFrame' : VerFrame x word.length h powBase treeBase cert :=
    ⟨hrZero, hrOne, hrN, hrH, hrM, hrPB, hrTB, hrTS, hrCE, hCertMem, hPow⟩
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := Fits.mono (by decide : Fits 1 1) hw
  set ce := 2 + word.length + cert.length
  set idx := cp - (2 + word.length)
  obtain ⟨y₁, hy₁_exec, hy₁_mem, hy₁_pres, hy₁_bp, hy₁_bl⟩ :=
    execWithin_queryNonTransAux (x := x) word alive eα (nonTransBool B eα q)
      hw le_rfl hdisj_pow hfit_k hfit_mem hrZero hrOne hrH hrM hrPB hrHead hrTB hrTS hPow hTrees
  have hFrame₁ : VerFrame y₁ word.length h powBase treeBase cert :=
    hFrame'.of_regs_mem (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hy₁_pres _ (by simp)) hy₁_mem
  have hOne₁ : y₁.regs sOne = 1 := hFrame₁.2.1
  have hM₁ : y₁.regs sM = 2 ^ h := hFrame₁.2.2.2.2.1
  have hDone₁ : y₁.regs sDone = 0 := (hy₁_pres sDone (by simp)).trans hrDone
  have hCP₁ : y₁.regs sCertPtr = cp := (hy₁_pres sCertPtr (by simp)).trans hrCP
  have hCE₁ : y₁.regs sCertEnd = ce := hFrame₁.2.2.2.2.2.2.2.2.1
  have hcases := minNextGe_letterAct_cases B eα word alive (M := 2 ^ h) (head := head) q hM
  dsimp only at hcases
  rcases hcases with ⟨hEqM, _⟩ | ⟨hj, _, hp2, halive, hw_p, _, _⟩
  · -- End of sweep: `sBestPos = 2 ^ h`.
    have hnotlt : ¬ (Cond.lt sBestPos sM).Holds y₁ := by
      simp [Cond.holds_lt, hy₁_bp, hEqM, hM₁]
    have hvc_unfold : IsValidCert B eQ eα (2 ^ h) word alive head q (cert.drop idx) ↔
        match B.deltaEnd q with
        | .accept => True
        | .cont S =>
          match cert.drop idx with
          | [] => False
          | qi :: rest' =>
            ∃ hqi : qi < mQ, eQ.symm ⟨qi, hqi⟩ ∈ S ∧
              IsValidCert B eQ eα (2 ^ h) word alive 0 (eQ.symm ⟨qi, hqi⟩) rest' := by
      conv_lhs => unfold IsValidCert
      dsimp only
      rw [ite_eq_right (by omega)]
    cases hEnd : B.deltaEnd q with
    | accept =>
      let y := (y₁.set sDone 1).set sResult 1
      have hbr : ExecWithin (B := .standard) w ram[sDone ← #1; sResult ← #1] y₁ y 2 :=
        (ExecWithin.const hfit1).seq (ExecWithin.const hfit1)
      have htot : ExecWithin w (stepVerStateCode B eQ eα q) x y
          (k * (28 * h + k + 30) + 15 * h + 9 * k + 4 * mQ + 26) := by
        unfold stepVerStateCode; dsimp only; rw [hEnd]
        exact (hy₁_exec.seq (ExecWithin.branch_neg hnotlt hbr)).mono (by omega)
      refine ⟨y, htot,
        hFrame₁.of_regs_mem (fun r hr => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp [y])
          (by wram_simp [y]),
        by wram_simp [y, hCP₁]; exact le_rfl, by wram_simp [y, hCP₁]; omega,
        Or.inr ⟨by wram_simp [y], by wram_simp [y], ?_⟩⟩
      rw [hvc_unfold, hEnd]; wram_simp [y]
    | cont S =>
      by_cases hlt_ce : cp < ce
      · have hidx_lt : idx < cert.length := by omega
        have hdrop : cert.drop idx = cert[idx] :: cert.drop (idx + 1) :=
          List.drop_eq_getElem_cons hidx_lt
        have hdrop_eq : cp + 1 - (2 + word.length) = idx + 1 := by omega
        have hmem_cp : y₁.mem cp = cert[idx] := by
          rw [hy₁_mem, show cp = 2 + word.length + idx by omega, hCertMem idx hidx_lt,
            List.getD_eq_getElem _ _ hidx_lt]
        let y₂ := y₁.set sTmp1 cert[idx]
        let y₃ := y₂.set sCertPtr (cp + 1)
        have hload : ExecWithin (B := .standard) w ram[sTmp1 ← *sCertPtr] y₁ y₂ 1 := by
          simpa [y₂, hCP₁, hmem_cp] using
            ExecWithin.load (B := .standard) (w := w) (x := y₁) (d := sTmp1) (a := sCertPtr)
        have hinc : ExecWithin (B := .standard) w ram[sCertPtr ← sCertPtr + sOne] y₂ y₃ 1 := by
          have h2CP : y₂.regs sCertPtr = cp := by wram_simp [y₂, hCP₁]
          have h2One : y₂.regs sOne = 1 := by wram_simp [y₂, hOne₁]
          simpa [y₃, BinOp.eval, h2CP, h2One] using
            ExecWithin.bin (w := w) (f := .add) (d := sCertPtr) (i := sCertPtr) (j := sOne)
              (x := y₂) (by simpa [BinOp.eval, h2CP, h2One] using hfit_ce.of_le (by omega))
        have hFrame₃ : VerFrame y₃ word.length h powBase treeBase cert :=
          hFrame₁.of_regs_mem (fun r hr => by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              wram_simp [y₃, y₂]) (by wram_simp [y₃, y₂])
        let Ppost : Data 28 → Prop := fun y =>
          VerFrame y word.length h powBase treeBase cert ∧
          cp ≤ y.regs sCertPtr ∧ y.regs sCertPtr ≤ ce ∧
          ((y.regs sDone = 0 ∧ y.regs sCertPtr = cp + 1 ∧ ∃ alive' head' q',
              head' ≤ word.length ∧ y.regs sHead = head' ∧ y.regs sState = (eQ q').val ∧
              AllTreesRep y.mem treeBase h word alive' eα ∧
              (IsValidCert B eQ eα (2 ^ h) word alive' head' q'
                  (cert.drop (cp + 1 - (2 + word.length))) ↔
                IsValidCert B eQ eα (2 ^ h) word alive head q (cert.drop idx))) ∨
           (y.regs sDone = 1 ∧ y.regs sResult ≤ 1 ∧
              (y.regs sResult = 1 ↔
                IsValidCert B eQ eα (2 ^ h) word alive head q (cert.drop idx))))
        have hchk : ∃ y, ExecWithin w
            (checkBoolCode mQ (memSetBool S eQ)
              ram[sState ← sTmp1; sHead ← #0] ram[sDone ← #1; sResult ← #0])
            y₃ y (2 + 4 * mQ) ∧ Ppost y := by
          by_cases hgood : ∃ hqi : cert[idx] < mQ, eQ.symm ⟨cert[idx], hqi⟩ ∈ S
          · obtain ⟨hqi, hmemS⟩ := hgood
            refine execWithin_checkBool_yes (x := y₃) hfit_mQ (by wram_simp [y₃, y₂]) hqi
              ((memSetBool_eq_true_iff S eQ _).mpr hmemS) fun y₃' hregs hmem => ?_
            let y := (y₃'.set sState cert[idx]).set sHead 0
            have hst1 : ExecWithin (B := .standard) w ram[sState ← sTmp1] y₃'
                (y₃'.set sState cert[idx]) 1 := by
              have hT1 : y₃'.regs sTmp1 = cert[idx] :=
                (hregs sTmp1 (by decide)).trans (by wram_simp [y₃, y₂])
              simpa [hT1] using
                ExecWithin.copy (B := .standard) (w := w) (x := y₃') (d := sState) (s := sTmp1)
            have hst2 : ExecWithin (B := .standard) w ram[sHead ← #0]
                (y₃'.set sState cert[idx]) y 1 := ExecWithin.const hfit0
            have hDone_y : y.regs sDone = 0 := by
              wram_simp [y]
              exact (hregs sDone (by decide)).trans (by wram_simp [y₃, y₂, hDone₁])
            have hCP_y : y.regs sCertPtr = cp + 1 := by
              wram_simp [y]; rw [hregs sCertPtr (by decide)]; wram_simp [y₃]
            refine ⟨y, hst1.seq hst2,
              hFrame₃.of_regs_mem (fun r hr => by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (wram_simp [y]; exact hregs _ (by decide))) (by simpa [y] using hmem),
              by omega, by omega,
              Or.inl ⟨hDone_y, hCP_y, alive, 0, eQ.symm ⟨cert[idx], hqi⟩, Nat.zero_le _,
                by wram_simp [y], by wram_simp [y, eQ.apply_symm_apply],
                by simpa [y, hmem, y₃, y₂, hy₁_mem] using hTrees, ?_⟩⟩
            rw [hvc_unfold, hEnd, hdrop, hdrop_eq]
            exact ⟨fun h => ⟨hqi, hmemS, h⟩, fun ⟨_, _, h⟩ => h⟩
          · refine execWithin_checkBool_no (x := y₃) (v := cert[idx]) hfit_mQ
              (by wram_simp [y₃, y₂])
              (fun hqi => by
                rw [Bool.eq_false_iff]
                intro hmem
                exact hgood ⟨hqi, (memSetBool_eq_true_iff S eQ _).mp hmem⟩)
              fun y₃' hregs hmem => ?_
            let y := (y₃'.set sDone 1).set sResult 0
            have hCP_y : y.regs sCertPtr = cp + 1 := by
              wram_simp [y]; rw [hregs sCertPtr (by decide)]; wram_simp [y₃]
            refine ⟨y, (ExecWithin.const hfit1).seq (ExecWithin.const hfit0),
              hFrame₃.of_regs_mem (fun r hr => by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (wram_simp [y]; exact hregs _ (by decide))) (by simpa [y] using hmem),
              by omega, by omega,
              Or.inr ⟨by wram_simp [y], by wram_simp [y], ?_⟩⟩
            rw [hvc_unfold, hEnd, hdrop]; wram_simp [y]
            simp only [false_iff]
            rintro ⟨hqi, hmemS, _⟩
            exact hgood ⟨hqi, hmemS⟩
        obtain ⟨y, hy_chk, hy_post⟩ := hchk
        have htot : ExecWithin w (stepVerStateCode B eQ eα q) x y
            (k * (28 * h + k + 30) + 15 * h + 9 * k + 4 * mQ + 26) := by
          unfold stepVerStateCode; dsimp only; rw [hEnd]
          have hcond : (Cond.lt sCertPtr sCertEnd).Holds y₁ := by
            simp [Cond.holds_lt, hCP₁, hCE₁, hlt_ce]
          exact (hy₁_exec.seq (ExecWithin.branch_neg hnotlt
            (ExecWithin.branch_pos hcond (hload.seq (hinc.seq hy_chk))))).mono (by omega)
        exact ⟨y, htot, hy_post⟩
      · -- Certificate exhausted at `.cont S`
        have hdrop_nil : cert.drop idx = [] := List.drop_eq_nil_of_le (by omega)
        let y := (y₁.set sDone 1).set sResult 0
        have hcond : ¬(Cond.lt sCertPtr sCertEnd).Holds y₁ := by
          simp [Cond.holds_lt, hCP₁, hCE₁, hlt_ce]
        have htot : ExecWithin w (stepVerStateCode B eQ eα q) x y
            (k * (28 * h + k + 30) + 15 * h + 9 * k + 4 * mQ + 26) := by
          unfold stepVerStateCode; dsimp only; rw [hEnd]
          exact (hy₁_exec.seq (ExecWithin.branch_neg hnotlt
            (ExecWithin.branch_neg hcond
              ((ExecWithin.const hfit1).seq (ExecWithin.const hfit0))))).mono (by omega)
        refine ⟨y, htot,
          hFrame₁.of_regs_mem (fun r hr => by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp [y])
            (by wram_simp [y]),
          by wram_simp [y, hCP₁]; exact le_rfl, by wram_simp [y, hCP₁]; omega,
          Or.inr ⟨by wram_simp [y], by wram_simp [y], ?_⟩⟩
        rw [hvc_unfold, hEnd, hdrop_nil]; wram_simp [y]
  · -- Letter read: `p = sBestPos < word.length ≤ 2 ^ h`.
    set p := (minNextGe (letterAct word alive eα) (2 ^ h) head (nonTransBool B eα q) k).1
    set j := (minNextGe (letterAct word alive eα) (2 ^ h) head (nonTransBool B eα q) k).2
    let c₀ : Fin k := ⟨j, hj⟩
    have hltM : (Cond.lt sBestPos sM).Holds y₁ := by
      simp [Cond.holds_lt, hy₁_bp, hM₁]; omega
    have hvc_unfold : IsValidCert B eQ eα (2 ^ h) word alive head q (cert.drop idx) ↔
        match cert.drop idx with
        | [] => False
        | qi :: rest' =>
          ∃ (hqi : qi < mQ) (hj' : j < k),
            eQ.symm ⟨qi, hqi⟩ ∈ B.delta q (eα.symm ⟨j, hj'⟩) ∧
            IsValidCert B eQ eα (2 ^ h) word (Function.update alive p false) (p + 1)
              (eQ.symm ⟨qi, hqi⟩) rest' := by
      conv_lhs => unfold IsValidCert
      dsimp only
      rw [ite_eq_left (by omega)]
    obtain ⟨y₂, hy₂_exec, hy₂_pres, hy₂_pow, hy₂_trees, hy₂_fr⟩ :=
      execWithin_deleteAtBest (x := y₁) (c₀ := c₀) word alive eα hw (by omega) halive hw_p
        hdisj_pow hfit_k hfit_mem hFrame₁.1 hOne₁ hFrame₁.2.2.2.1 hM₁ hFrame₁.2.2.2.2.2.1
        hy₁_bp hy₁_bl hFrame₁.2.2.2.2.2.2.1 hFrame₁.2.2.2.2.2.2.2.1
        (hy₁_mem ▸ hPow) (hy₁_mem ▸ hTrees)
    have hCert₂ : ∀ t < cert.length, y₂.mem (2 + word.length + t) = cert.getD t 0 := by
      intro t ht
      rw [hy₂_fr _ (Or.inl (by omega)), hy₁_mem]
      exact hCertMem t ht
    have hFrame₂ : VerFrame y₂ word.length h powBase treeBase cert :=
      ⟨(hy₂_pres sZero (by simp)).trans hFrame₁.1,
       (hy₂_pres sOne (by simp)).trans hOne₁,
       (hy₂_pres sN (by simp)).trans hFrame₁.2.2.1,
       (hy₂_pres sH (by simp)).trans hFrame₁.2.2.2.1,
       (hy₂_pres sM (by simp)).trans hM₁,
       (hy₂_pres sPowBase (by simp)).trans hFrame₁.2.2.2.2.2.1,
       (hy₂_pres sTreeBase (by decide)).trans hFrame₁.2.2.2.2.2.2.1,
       (hy₂_pres sTreeStride (by decide)).trans hFrame₁.2.2.2.2.2.2.2.1,
       (hy₂_pres sCertEnd (by decide)).trans hCE₁,
       hCert₂, hy₂_pow⟩
    have hOne₂ : y₂.regs sOne = 1 := hFrame₂.2.1
    have hDone₂ : y₂.regs sDone = 0 := (hy₂_pres sDone (by decide)).trans hDone₁
    have hCP₂ : y₂.regs sCertPtr = cp := (hy₂_pres sCertPtr (by decide)).trans hCP₁
    have hCE₂ : y₂.regs sCertEnd = ce := hFrame₂.2.2.2.2.2.2.2.2.1
    have hBP₂ : y₂.regs sBestPos = p := (hy₂_pres sBestPos (by decide)).trans hy₁_bp
    have hBL₂ : y₂.regs sBestLet = j := (hy₂_pres sBestLet (by decide)).trans hy₁_bl
    by_cases hlt_ce : cp < ce
    · have hidx_lt : idx < cert.length := by omega
      have hdrop : cert.drop idx = cert[idx] :: cert.drop (idx + 1) :=
        List.drop_eq_getElem_cons hidx_lt
      have hdrop_eq : cp + 1 - (2 + word.length) = idx + 1 := by omega
      have hmem_cp : y₂.mem cp = cert[idx] := by
        rw [show cp = 2 + word.length + idx by omega, hCert₂ idx hidx_lt,
          List.getD_eq_getElem _ _ hidx_lt]
      let y₃ := y₂.set sTmp1 cert[idx]
      let y₄ := y₃.set sCertPtr (cp + 1)
      have hload : ExecWithin (B := .standard) w ram[sTmp1 ← *sCertPtr] y₂ y₃ 1 := by
        simpa [y₃, hCP₂, hmem_cp] using
          ExecWithin.load (B := .standard) (w := w) (x := y₂) (d := sTmp1) (a := sCertPtr)
      have hinc : ExecWithin (B := .standard) w ram[sCertPtr ← sCertPtr + sOne] y₃ y₄ 1 := by
        have h3CP : y₃.regs sCertPtr = cp := by wram_simp [y₃, hCP₂]
        have h3One : y₃.regs sOne = 1 := by wram_simp [y₃, hOne₂]
        simpa [y₄, BinOp.eval, h3CP, h3One] using
          ExecWithin.bin (w := w) (f := .add) (d := sCertPtr) (i := sCertPtr) (j := sOne)
            (x := y₃) (by simpa [BinOp.eval, h3CP, h3One] using hfit_ce.of_le (by omega))
      have hFrame₄ : VerFrame y₄ word.length h powBase treeBase cert :=
        hFrame₂.of_regs_mem (fun r hr => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            wram_simp [y₄, y₃]) (by wram_simp [y₄, y₃])
      let brs : ℕ → Code .standard 28 := fun c =>
        if hc : c < k then
          checkBoolCode mQ (memSetBool (B.delta q (eα.symm ⟨c, hc⟩)) eQ)
            ram[sState ← sTmp1; sHead ← sBestPos + sOne] ram[sDone ← #1; sResult ← #0]
        else ram[sDone ← #1; sResult ← #0]
      let Ppost : Data 28 → Prop := fun y =>
        VerFrame y word.length h powBase treeBase cert ∧
        cp ≤ y.regs sCertPtr ∧ y.regs sCertPtr ≤ ce ∧
        ((y.regs sDone = 0 ∧ y.regs sCertPtr = cp + 1 ∧ ∃ alive' head' q',
            head' ≤ word.length ∧ y.regs sHead = head' ∧ y.regs sState = (eQ q').val ∧
            AllTreesRep y.mem treeBase h word alive' eα ∧
            (IsValidCert B eQ eα (2 ^ h) word alive' head' q'
                (cert.drop (cp + 1 - (2 + word.length))) ↔
              IsValidCert B eQ eα (2 ^ h) word alive head q (cert.drop idx))) ∨
         (y.regs sDone = 1 ∧ y.regs sResult ≤ 1 ∧
            (y.regs sResult = 1 ↔
              IsValidCert B eQ eα (2 ^ h) word alive head q (cert.drop idx))))
      obtain ⟨y, hy_disp, hy_post⟩ :=
        execWithin_dispatchAux_hit (w := w) (m := k) (j := j) (T := 2 + 4 * mQ)
          (rIdx := sBestLet) (rCmp := sTmp2) (by decide) hj hfit_k
          (branches := brs) (fallback := ram[sDone ← #1; sResult ← #0])
          (x := y₄) (by wram_simp [y₄, y₃, hBL₂]) (P := Ppost) (by
            intro y₄' hregs4 hmem4
            have hbr_eq : brs j = checkBoolCode mQ (memSetBool (B.delta q (eα.symm c₀)) eQ)
                ram[sState ← sTmp1; sHead ← sBestPos + sOne] ram[sDone ← #1; sResult ← #0] := by
              simp only [brs, dite_eq_left hj, c₀]
            rw [hbr_eq]
            have hT1_4' : y₄'.regs sTmp1 = cert[idx] :=
              (hregs4 sTmp1 (by decide)).trans (by wram_simp [y₄, y₃])
            by_cases hgood : ∃ hqi : cert[idx] < mQ,
                eQ.symm ⟨cert[idx], hqi⟩ ∈ B.delta q (eα.symm c₀)
            · obtain ⟨hqi, hmemD⟩ := hgood
              refine execWithin_checkBool_yes (x := y₄') hfit_mQ hT1_4' hqi
                ((memSetBool_eq_true_iff _ eQ _).mpr hmemD) fun y₅ hregs5 hmem5 => ?_
              have hreg : ∀ r : Fin 28, r ≠ sTmp2 → y₅.regs r = y₄.regs r :=
                fun r hr => (hregs5 r hr).trans (hregs4 r hr)
              have hmem : y₅.mem = y₄.mem := hmem5.trans hmem4
              have hmem2 : y₅.mem = y₂.mem := hmem.trans (by wram_simp [y₄, y₃])
              let y := (y₅.set sState cert[idx]).set sHead (p + 1)
              have hst1 : ExecWithin (B := .standard) w ram[sState ← sTmp1] y₅
                  (y₅.set sState cert[idx]) 1 := by
                have hT1 : y₅.regs sTmp1 = cert[idx] :=
                  (hreg sTmp1 (by decide)).trans (by wram_simp [y₄, y₃])
                simpa [hT1] using
                  ExecWithin.copy (B := .standard) (w := w) (x := y₅) (d := sState) (s := sTmp1)
              have hst2 : ExecWithin (B := .standard) w ram[sHead ← sBestPos + sOne]
                  (y₅.set sState cert[idx]) y 1 := by
                have hBP' : (y₅.set sState cert[idx]).regs sBestPos = p := by
                  wram_simp; exact (hreg sBestPos (by decide)).trans (by wram_simp [y₄, y₃, hBP₂])
                have hOne' : (y₅.set sState cert[idx]).regs sOne = 1 := by
                  wram_simp; exact (hreg sOne (by decide)).trans (by wram_simp [y₄, y₃, hOne₂])
                simpa [y, BinOp.eval, hBP', hOne'] using
                  ExecWithin.bin (w := w) (f := .add) (d := sHead) (i := sBestPos) (j := sOne)
                    (x := y₅.set sState cert[idx])
                    (by simpa [BinOp.eval, hBP', hOne'] using hfit_ce.of_le (by omega))
              have hDone_y : y.regs sDone = 0 := by
                wram_simp [y]
                exact (hreg sDone (by decide)).trans (by wram_simp [y₄, y₃, hDone₂])
              have hCP_y : y.regs sCertPtr = cp + 1 := by
                wram_simp [y]; rw [hreg sCertPtr (by decide)]; wram_simp [y₄]
              refine ⟨y, hst1.seq hst2,
                hFrame₄.of_regs_mem (fun r hr => by
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (wram_simp [y]; exact hreg _ (by decide))) (by simpa [y] using hmem),
                by omega, by omega,
                Or.inl ⟨hDone_y, hCP_y,
                  Function.update alive p false, p + 1, eQ.symm ⟨cert[idx], hqi⟩, by omega,
                  by wram_simp [y], by wram_simp [y, eQ.apply_symm_apply],
                  by simpa [y, hmem2] using hy₂_trees, ?_⟩⟩
              rw [hvc_unfold, hdrop, hdrop_eq]
              exact ⟨fun h => ⟨hqi, hj, hmemD, h⟩, fun ⟨_, _, _, h⟩ => h⟩
            · refine execWithin_checkBool_no (x := y₄') (v := cert[idx]) hfit_mQ hT1_4'
                (fun hqi => by
                  rw [Bool.eq_false_iff]
                  intro hmem
                  exact hgood ⟨hqi, (memSetBool_eq_true_iff _ _ _).mp hmem⟩)
                fun y₅ hregs5 hmem5 => ?_
              have hreg : ∀ r : Fin 28, r ≠ sTmp2 → y₅.regs r = y₄.regs r :=
                fun r hr => (hregs5 r hr).trans (hregs4 r hr)
              have hmem : y₅.mem = y₄.mem := hmem5.trans hmem4
              let y := (y₅.set sDone 1).set sResult 0
              have hCP_y : y.regs sCertPtr = cp + 1 := by
                wram_simp [y]; rw [hreg sCertPtr (by decide)]; wram_simp [y₄]
              refine ⟨y, (ExecWithin.const hfit1).seq (ExecWithin.const hfit0),
                hFrame₄.of_regs_mem (fun r hr => by
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (wram_simp [y]; exact hreg _ (by decide))) (by simpa [y] using hmem),
                by omega, by omega,
                Or.inr ⟨by wram_simp [y], by wram_simp [y], ?_⟩⟩
              rw [hvc_unfold, hdrop]; wram_simp [y]
              simp only [false_iff]
              rintro ⟨hqi, _, hmemD, _⟩
              exact hgood ⟨hqi, hmemD⟩)
      have htot : ExecWithin w (stepVerStateCode B eQ eα q) x y
          (k * (28 * h + k + 30) + 15 * h + 9 * k + 4 * mQ + 26) := by
        unfold stepVerStateCode
        have hcond : (Cond.lt sCertPtr sCertEnd).Holds y₂ := by
          simp [Cond.holds_lt, hCP₂, hCE₂, hlt_ce]
        exact (hy₁_exec.seq (ExecWithin.branch_pos hltM
          (hy₂_exec.seq (ExecWithin.branch_pos hcond
            (hload.seq (hinc.seq hy_disp)))))).mono (by omega)
      exact ⟨y, htot, hy_post⟩
    · -- Certificate exhausted at letter read
      have hdrop_nil : cert.drop idx = [] := List.drop_eq_nil_of_le (by omega)
      let y := (y₂.set sDone 1).set sResult 0
      have hcond : ¬(Cond.lt sCertPtr sCertEnd).Holds y₂ := by
        simp [Cond.holds_lt, hCP₂, hCE₂, hlt_ce]
      have htot : ExecWithin w (stepVerStateCode B eQ eα q) x y
          (k * (28 * h + k + 30) + 15 * h + 9 * k + 4 * mQ + 26) := by
        unfold stepVerStateCode
        exact (hy₁_exec.seq (ExecWithin.branch_pos hltM
          (hy₂_exec.seq (ExecWithin.branch_neg hcond
            ((ExecWithin.const hfit1).seq (ExecWithin.const hfit0)))))).mono (by omega)
      refine ⟨y, htot,
        hFrame₂.of_regs_mem (fun r hr => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp [y])
          (by wram_simp [y]),
        by wram_simp [y, hCP₂]; exact le_rfl, by wram_simp [y, hCP₂]; omega,
        Or.inr ⟨by wram_simp [y], by wram_simp [y], ?_⟩⟩
      rw [hvc_unfold, hdrop_nil]; wram_simp [y]

/-! ## Verifier Initialization and Loop Correctness -/

private def VerInv {Q' α : Type*} {mQ k : ℕ} (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ)
    (eα : α ≃ Fin k) (word : List α) (cert : List ℕ) (h powBase treeBase : ℕ)
    (s : Data 28) : Prop :=
  VerFrame s word.length h powBase treeBase cert ∧
  2 + word.length ≤ s.regs sCertPtr ∧
  s.regs sCertPtr ≤ 2 + word.length + cert.length ∧
  ((s.regs sDone = 0 ∧ ∃ alive head q,
      head ≤ word.length ∧ s.regs sHead = head ∧ s.regs sState = (eQ q).val ∧
      AllTreesRep s.mem treeBase h word alive eα ∧
      (IsValidCert B eQ eα (2 ^ h) word alive head q
          (cert.drop (s.regs sCertPtr - (2 + word.length))) ↔
        IsValidStartCert B eQ eα (2 ^ h) word cert)) ∨
   (s.regs sDone = 1 ∧ s.regs sResult ≤ 1 ∧
      (s.regs sResult = 1 ↔ IsValidStartCert B eQ eα (2 ^ h) word cert)))

private theorem execWithin_verifyInit {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k)
    (word : List α) (cert : List ℕ) {w : ℕ}
    (hw : 1 ≤ w)
    (hfit_k : Fits w k)
    (hfit_mQ : Fits w mQ)
    (hfit_mem : Fits w (2 + word.length + cert.length + 2 + 2 ^ segHeight word.length + 2 +
      (k + 1) * (2 * 2 ^ segHeight word.length))) :
    let n := word.length
    let h := segHeight n
    let powBase := 2 + n + cert.length + 2
    let treeBase := powBase + 2 ^ h + 2
    ∃ x₁₅, ExecWithin w (verifyInitCode (k := k) B eQ)
        (.init (encodeWordCert eα word cert)) x₁₅
        (6 * h + n * (15 * h + 5 * k + 18) + 4 * mQ + 31) ∧
      VerInv B eQ eα word cert h powBase treeBase x₁₅ := by
  set n := word.length
  set h := segHeight n
  set M := 2 ^ h
  set ce := 2 + n + cert.length
  set powBase := ce + 2
  set treeBase := powBase + M + 2
  have hn_le_M : n ≤ M := le_two_pow_segHeight n
  have hh_lt_M : h < M := lt_two_pow_self h
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := Fits.mono (by decide : Fits 1 1) hw
  have hfit_mem_k : Fits w (treeBase + k * (2 * M)) := hfit_mem.of_le (by
    dsimp only [treeBase, powBase, ce]; nlinarith)
  have hfit2 : Fits w 2 := hfit_mem_k.of_le (by omega)
  have hfit_ce : Fits w ce := hfit_mem_k.of_le (by omega)
  have hfit_pb : Fits w powBase := hfit_mem_k.of_le (by omega)
  have hfit_M : Fits w M := hfit_mem_k.of_le (by omega)
  have hfit_2M : Fits w (2 * M) := hfit_mem.of_le (by nlinarith)
  have hfit_tb : Fits w treeBase := hfit_mem_k.of_le (by omega)
  have hfit_pbm : Fits w (powBase + M) := hfit_mem_k.of_le (by omega)
  have hfit_pbh : Fits w (powBase + h) := hfit_mem_k.of_le (by omega)
  let x₀ : Data 28 := .init (encodeWordCert eα word cert)
  let x₁ := x₀.set sOne 1
  let x₂ := x₁.set sTmp1 (1 + n + cert.length)
  let x₃ := x₂.set sCertEnd ce
  let x₄ := x₃.set sN n
  let x₅ := x₄.set sTmp1 2
  let x₆ := x₅.set sCertPtr (2 + n)
  let x₇ := x₆.set sPowBase powBase
  have hp1 : ExecWithin (B := .standard) w ram[sOne ← #1] x₀ x₁ 1 := ExecWithin.const hfit1
  have hp2 : ExecWithin (B := .standard) w ram[sTmp1 ← *sZero] x₁ x₂ 1 := by
    have hZ : x₁.regs sZero = 0 := by wram_simp [x₁]; rfl
    have hm0 : x₁.mem 0 = 1 + n + cert.length := by
      simp [x₁, x₀, encodeWordCert_length, n]
    simpa [x₂, hZ, hm0] using
      ExecWithin.load (B := .standard) (w := w) (x := x₁) (d := sTmp1) (a := sZero)
  have hp3 : ExecWithin (B := .standard) w ram[sCertEnd ← sTmp1 + sOne] x₂ x₃ 1 := by
    have hT : x₂.regs sTmp1 = 1 + n + cert.length := by wram_simp [x₂]
    have h1 : x₂.regs sOne = 1 := by wram_simp [x₂, x₁]
    simpa [x₃, BinOp.eval, hT, h1, ce, show 1 + n + cert.length + 1 = 2 + n + cert.length by omega]
      using ExecWithin.bin (w := w) (f := .add) (d := sCertEnd) (i := sTmp1) (j := sOne) (x := x₂)
        (by simpa [BinOp.eval, hT, h1, show 1 + n + cert.length + 1 = ce by omega] using hfit_ce)
  have hp4 : ExecWithin (B := .standard) w ram[sN ← *sOne] x₃ x₄ 1 := by
    have h1 : x₃.regs sOne = 1 := by wram_simp [x₃, x₂, x₁]
    have hm1 : x₃.mem 1 = n := by simp [x₃, x₂, x₁, x₀, encodeWordCert, n]
    simpa [x₄, h1, hm1] using
      ExecWithin.load (B := .standard) (w := w) (x := x₃) (d := sN) (a := sOne)
  have hp5 : ExecWithin (B := .standard) w ram[sTmp1 ← #2] x₄ x₅ 1 := ExecWithin.const hfit2
  have hp6 : ExecWithin (B := .standard) w ram[sCertPtr ← sN + sTmp1] x₅ x₆ 1 := by
    have hN5 : x₅.regs sN = n := by wram_simp [x₅, x₄]
    have hT5 : x₅.regs sTmp1 = 2 := by wram_simp [x₅]
    simpa [x₆, BinOp.eval, hN5, hT5, show n + 2 = 2 + n by omega] using
      ExecWithin.bin (w := w) (f := .add) (d := sCertPtr) (i := sN) (j := sTmp1) (x := x₅)
        (by simpa [BinOp.eval, hN5, hT5] using hfit_ce.of_le (by omega))
  have hp7 : ExecWithin (B := .standard) w ram[sPowBase ← sCertEnd + sTmp1] x₆ x₇ 1 := by
    have hCE6 : x₆.regs sCertEnd = ce := by wram_simp [x₆, x₅, x₄, x₃]
    have hT6 : x₆.regs sTmp1 = 2 := by wram_simp [x₆, x₅]
    simpa [x₇, BinOp.eval, hCE6, hT6, powBase] using
      ExecWithin.bin (w := w) (f := .add) (d := sPowBase) (i := sCertEnd) (j := sTmp1) (x := x₆)
        (by simpa [BinOp.eval, hCE6, hT6, powBase] using hfit_pb)
  obtain ⟨x₈, hx₈_exec, hZ₈, hOne₈, hN₈, hPB₈, hH₈, hM₈, hHigh₈, hPow₈, hFr₈⟩ :=
    execWithin_buildPow2_emb (x := x₇) hw hfit_M hfit_pbh
      (by wram_simp [x₇, x₆, x₅, x₄]) (by wram_simp [x₇])
  have hCP₈ : x₈.regs sCertPtr = 2 + n :=
    (hHigh₈ sCertPtr (by decide)).trans (by wram_simp [x₇, x₆])
  have hCE₈ : x₈.regs sCertEnd = ce :=
    (hHigh₈ sCertEnd (by decide)).trans (by wram_simp [x₇, x₆, x₅, x₄, x₃])
  let x₉ := x₈.set sTreeStride (2 * M)
  let x₁₀ := x₉.set sTmp1 2
  let x₁₁ := x₁₀.set sTreeBase (powBase + M)
  let x₁₂ := x₁₁.set sTreeBase treeBase
  have hp9 : ExecWithin (B := .standard) w ram[sTreeStride ← sM + sM] x₈ x₉ 1 := by
    simpa [x₉, BinOp.eval, hM₈, ← two_mul] using
      ExecWithin.bin (w := w) (f := .add) (d := sTreeStride) (i := sM) (j := sM) (x := x₈)
        (by simpa [BinOp.eval, hM₈, ← two_mul] using hfit_2M)
  have hp10 : ExecWithin (B := .standard) w ram[sTmp1 ← #2] x₉ x₁₀ 1 := ExecWithin.const hfit2
  have hp11 : ExecWithin (B := .standard) w ram[sTreeBase ← sPowBase + sM] x₁₀ x₁₁ 1 := by
    have hPB10 : x₁₀.regs sPowBase = powBase := by wram_simp [x₁₀, x₉, hPB₈]
    have hM10 : x₁₀.regs sM = M := by wram_simp [x₁₀, x₉, hM₈]; rfl
    simpa [x₁₁, BinOp.eval, hPB10, hM10] using
      ExecWithin.bin (w := w) (f := .add) (d := sTreeBase) (i := sPowBase) (j := sM) (x := x₁₀)
        (by simpa [BinOp.eval, hPB10, hM10] using hfit_pbm)
  have hp12 : ExecWithin (B := .standard) w ram[sTreeBase ← sTreeBase + sTmp1] x₁₁ x₁₂ 1 := by
    have hTB11 : x₁₁.regs sTreeBase = powBase + M := by wram_simp [x₁₁]
    have hT11 : x₁₁.regs sTmp1 = 2 := by wram_simp [x₁₁, x₁₀]
    simpa [x₁₂, BinOp.eval, hTB11, hT11, treeBase] using
      ExecWithin.bin (w := w) (f := .add) (d := sTreeBase) (i := sTreeBase) (j := sTmp1) (x := x₁₁)
        (by simpa [BinOp.eval, hTB11, hT11, treeBase] using hfit_tb)
  have hx₁₂_mem : x₁₂.mem = x₈.mem := by wram_simp [x₁₂, x₁₁, x₁₀, x₉]
  have hWord₁₂ : ∀ i < n, x₁₂.mem (i + 2) = (encodeWord eα word).getD i 0 := by
    intro i hi
    rw [hx₁₂_mem, hFr₈ (i + 2) (Or.inl (by omega))]
    simp only [x₇, x₆, x₅, x₄, x₃, x₂, x₁, x₀, Data.set_mem, Data.init,
      show i + 2 ≠ 0 by omega, ↓reduceIte, show i + 2 - 1 = i + 1 by omega, encodeWordCert,
      List.getD_cons_succ]
    rw [List.getD_append _ _ _ _ (by rw [encodeWord_length]; exact hi)]
  have hCert₁₂ : ∀ t < cert.length, x₁₂.mem (2 + n + t) = cert.getD t 0 := by
    intro t ht
    rw [hx₁₂_mem, hFr₈ (2 + n + t) (Or.inl (by omega))]
    simp only [x₇, x₆, x₅, x₄, x₃, x₂, x₁, x₀, Data.set_mem, Data.init,
      show 2 + n + t ≠ 0 by omega, ↓reduceIte, show 2 + n + t - 1 = (n + t) + 1 by omega,
      encodeWordCert, List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by rw [encodeWord_length]; omega),
      encodeWord_length, Nat.add_sub_cancel_left]
  have hTrees₁₂ : AllTreesRep x₁₂.mem treeBase h word (fun _ => false) eα := by
    refine allTreesRep_of_zero word eα fun a ha1 _ => ?_
    rw [hx₁₂_mem, hFr₈ a (Or.inr (by omega))]
    simp only [x₇, x₆, x₅, x₄, x₃, x₂, x₁, x₀, Data.set_mem, Data.init,
      show a ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by rw [encodeWordCert_length]; omega)]
    rfl
  obtain ⟨x₁₃, hx₁₃_exec, hx₁₃_pres, hx₁₃_pow, hx₁₃_trees, hx₁₃_fr⟩ :=
    execWithin_initTreesLoop (x := x₁₂) (wordOffset := 2) word eα hw hn_le_M (by omega) (by omega)
      hfit_k hfit_mem_k (hfit_mem_k.of_le (by omega))
      (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hZ₈]) (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hOne₈])
      (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hN₈]; rfl) (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hH₈]; rfl)
      (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hM₈]; rfl) (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hPB₈])
      (by wram_simp [x₁₂]) (by wram_simp [x₁₂, x₁₁, x₁₀, x₉]; rfl)
      hWord₁₂ (hx₁₂_mem ▸ hPow₈) hTrees₁₂
  have hCert₁₃ : ∀ t < cert.length, x₁₃.mem (2 + n + t) = cert.getD t 0 := by
    intro t ht
    rw [hx₁₃_fr _ (Or.inl (by omega))]
    exact hCert₁₂ t ht
  have hFrame₁₃ : VerFrame x₁₃ n h powBase treeBase cert :=
    ⟨(hx₁₃_pres sZero (by simp)).trans (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hZ₈]),
     (hx₁₃_pres sOne (by simp)).trans (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hOne₈]),
     (hx₁₃_pres sN (by simp)).trans (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hN₈]),
     (hx₁₃_pres sH (by simp)).trans (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hH₈]; rfl),
     (hx₁₃_pres sM (by simp)).trans (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hM₈]; rfl),
     (hx₁₃_pres sPowBase (by simp)).trans (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hPB₈]),
     (hx₁₃_pres sTreeBase (by decide)).trans (by wram_simp [x₁₂]),
     (hx₁₃_pres sTreeStride (by decide)).trans (by wram_simp [x₁₂, x₁₁, x₁₀, x₉]; rfl),
     (hx₁₃_pres sCertEnd (by decide)).trans (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hCE₈]; rfl),
     hCert₁₃, hx₁₃_pow⟩
  have hCP₁₃ : x₁₃.regs sCertPtr = 2 + n :=
    (hx₁₃_pres sCertPtr (by decide)).trans (by wram_simp [x₁₂, x₁₁, x₁₀, x₉, hCP₈])
  let x₁₄ := ((x₁₃.set sHead 0).set sDone 0).set sResult 0
  have hFrame₁₄ : VerFrame x₁₄ n h powBase treeBase cert :=
    hFrame₁₃.of_regs_mem (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp [x₁₄])
      (by wram_simp [x₁₄])
  have hCP₁₄ : x₁₄.regs sCertPtr = 2 + n := by wram_simp [x₁₄, hCP₁₃]
  have hCE₁₄ : x₁₄.regs sCertEnd = ce := hFrame₁₄.2.2.2.2.2.2.2.2.1
  have hInitChk : ∃ x₁₅, ExecWithin w
      ram[if sCertPtr < sCertEnd then [
            sTmp1 ← *sCertPtr;
            sCertPtr ← sCertPtr + sOne;
            ⟪checkBoolCode mQ (memSetBool B.init eQ)
              ram[sState ← sTmp1] ram[sDone ← #1; sResult ← #0]⟫
          ] else [sDone ← #1; sResult ← #0]]
      x₁₄ x₁₅ (4 * mQ + 7) ∧ VerInv B eQ eα word cert h powBase treeBase x₁₅ := by
    by_cases hnil : cert = []
    · let x₁₅ := (x₁₄.set sDone 1).set sResult 0
      have hnotlt : ¬ (Cond.lt sCertPtr sCertEnd).Holds x₁₄ := by
        simp [Cond.holds_lt, hCP₁₄, hCE₁₄, ce, hnil]
      refine ⟨x₁₅, (ExecWithin.branch_neg hnotlt
          ((ExecWithin.const hfit1).seq (ExecWithin.const hfit0))).mono (by omega),
        hFrame₁₄.of_regs_mem (fun r hr => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            wram_simp [x₁₅]) (by wram_simp [x₁₅]),
        by wram_simp [x₁₅, hCP₁₄]; exact le_rfl, by wram_simp [x₁₅, hCP₁₄, hnil]; omega,
        Or.inr ⟨by wram_simp [x₁₅], by wram_simp [x₁₅], by
          rw [hnil, isValidStartCert_nil]; wram_simp [x₁₅]⟩⟩
    · obtain ⟨qi, rest, hcert⟩ := List.exists_cons_of_ne_nil hnil
      have hce_cons : ce = 2 + n + (rest.length + 1) := by simp [ce, hcert]
      have hlt_ce : (Cond.lt sCertPtr sCertEnd).Holds x₁₄ := by
        simp [Cond.holds_lt, hCP₁₄, hCE₁₄, hce_cons]
      have hmem0 : x₁₄.mem (2 + n) = qi := by
        have h0 := hCert₁₃ 0 (by simp [hcert])
        simpa [x₁₄, hcert] using h0
      let y₁ := x₁₄.set sTmp1 qi
      let y₂ := y₁.set sCertPtr (2 + n + 1)
      have hld : ExecWithin (B := .standard) w ram[sTmp1 ← *sCertPtr] x₁₄ y₁ 1 := by
        simpa [y₁, hCP₁₄, hmem0] using
          ExecWithin.load (B := .standard) (w := w) (x := x₁₄) (d := sTmp1) (a := sCertPtr)
      have hinc : ExecWithin (B := .standard) w ram[sCertPtr ← sCertPtr + sOne] y₁ y₂ 1 := by
        have h1CP : y₁.regs sCertPtr = 2 + n := by wram_simp [y₁, hCP₁₄]
        have h1One : y₁.regs sOne = 1 := by wram_simp [y₁, hFrame₁₄.2.1]
        simpa [y₂, BinOp.eval, h1CP, h1One] using
          ExecWithin.bin (w := w) (f := .add) (d := sCertPtr) (i := sCertPtr) (j := sOne)
            (x := y₁) (by simpa [BinOp.eval, h1CP, h1One] using hfit_ce.of_le (by omega))
      have hFrame₂ : VerFrame y₂ n h powBase treeBase cert :=
        hFrame₁₄.of_regs_mem (fun r hr => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            wram_simp [y₂, y₁]) (by wram_simp [y₂, y₁])
      have hchk : ∃ x₁₅, ExecWithin w
          (checkBoolCode mQ (memSetBool B.init eQ)
            ram[sState ← sTmp1] ram[sDone ← #1; sResult ← #0]) y₂ x₁₅ (2 + 4 * mQ) ∧
          VerInv B eQ eα word cert h powBase treeBase x₁₅ := by
        by_cases hgood : ∃ hqi : qi < mQ, eQ.symm ⟨qi, hqi⟩ ∈ B.init
        · obtain ⟨hqi, hmemI⟩ := hgood
          refine execWithin_checkBool_yes (x := y₂) hfit_mQ (by wram_simp [y₂, y₁]) hqi
            ((memSetBool_eq_true_iff B.init eQ _).mpr hmemI) fun y₂' hregs hmem => ?_
          let x₁₅ := y₂'.set sState qi
          have hcp : ExecWithin (B := .standard) w ram[sState ← sTmp1] y₂' x₁₅ 1 := by
            have hT1 : y₂'.regs sTmp1 = qi :=
              (hregs sTmp1 (by decide)).trans (by wram_simp [y₂, y₁])
            simpa [x₁₅, hT1] using
              ExecWithin.copy (B := .standard) (w := w) (x := y₂') (d := sState) (s := sTmp1)
          have hCP₁₅ : x₁₅.regs sCertPtr = 2 + n + 1 := by
            wram_simp [x₁₅]; rw [hregs sCertPtr (by decide)]; wram_simp [y₂]
          have hDone₁₅ : x₁₅.regs sDone = 0 := by
            wram_simp [x₁₅]; exact (hregs sDone (by decide)).trans (by wram_simp [y₂, y₁, x₁₄])
          have hHead₁₅ : x₁₅.regs sHead = 0 := by
            wram_simp [x₁₅]; exact (hregs sHead (by decide)).trans (by wram_simp [y₂, y₁, x₁₄])
          refine ⟨x₁₅, hcp.mono (by omega),
            hFrame₂.of_regs_mem (fun r hr => by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (wram_simp [x₁₅]; exact hregs _ (by decide))) (by simpa [x₁₅] using hmem),
            by omega, by rw [hcert]; simp; omega,
            Or.inl ⟨hDone₁₅, fun i => decide (i < n), 0, eQ.symm ⟨qi, hqi⟩, Nat.zero_le _,
              hHead₁₅, by wram_simp [x₁₅, eQ.apply_symm_apply],
              by simpa [x₁₅, hmem, y₂, y₁, x₁₄] using hx₁₃_trees, ?_⟩⟩
          rw [hCP₁₅, show 2 + n + 1 - (2 + n) = 1 by omega, hcert, isValidStartCert_cons]
          simp only [List.drop_succ_cons, List.drop_zero]
          exact ⟨fun h => ⟨hqi, hmemI, h⟩, fun ⟨_, _, h⟩ => h⟩
        · refine execWithin_checkBool_no (x := y₂) (v := qi) hfit_mQ (by wram_simp [y₂, y₁])
            (fun hqi => by
              rw [Bool.eq_false_iff]
              intro hmem
              exact hgood ⟨hqi, (memSetBool_eq_true_iff B.init eQ _).mp hmem⟩)
            fun y₂' hregs hmem => ?_
          let x₁₅ := (y₂'.set sDone 1).set sResult 0
          have hCP₁₅ : x₁₅.regs sCertPtr = 2 + n + 1 := by
            wram_simp [x₁₅]; rw [hregs sCertPtr (by decide)]; wram_simp [y₂]
          refine ⟨x₁₅, (ExecWithin.const hfit1).seq (ExecWithin.const hfit0),
            hFrame₂.of_regs_mem (fun r hr => by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (wram_simp [x₁₅]; exact hregs _ (by decide))) (by simpa [x₁₅] using hmem),
            by omega, by rw [hcert]; simp; omega,
            Or.inr ⟨by wram_simp [x₁₅], by wram_simp [x₁₅], ?_⟩⟩
          rw [hcert, isValidStartCert_cons]; wram_simp [x₁₅]
          simp only [false_iff]
          rintro ⟨hqi, hmemI, _⟩
          exact hgood ⟨hqi, hmemI⟩
      obtain ⟨x₁₅, hx₁₅_chk, hx₁₅_I⟩ := hchk
      exact ⟨x₁₅, (ExecWithin.branch_pos hlt_ce (hld.seq (hinc.seq hx₁₅_chk))).mono (by omega),
        hx₁₅_I⟩
  obtain ⟨x₁₅, hx₁₅_exec, hx₁₅_I⟩ := hInitChk
  have hfull : ExecWithin w (verifyInitCode (k := k) B eQ) x₀ x₁₅
      (6 * h + n * (15 * h + 5 * k + 18) + 4 * mQ + 31) := by
    unfold verifyInitCode
    have hseq := hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq (hx₈_exec.seq
      (hp9.seq (hp10.seq (hp11.seq (hp12.seq (hx₁₃_exec.seq ((ExecWithin.const hfit0).seq
        ((ExecWithin.const hfit0).seq ((ExecWithin.const hfit0).seq hx₁₅_exec)))))))))))))))
    exact hseq.mono (by dsimp only [n, h]; omega)
  exact ⟨x₁₅, hfull, hx₁₅_I⟩

/-- Full correctness and running-time bound for `verifyNrNFAwtlCode` on `encodeWordCert`. -/
theorem execWithin_verifyNrNFAwtl {Q' α : Type*} {mQ k : ℕ}
    (B : NrNFAwtl Q' α) (eQ : Q' ≃ Fin mQ) (eα : α ≃ Fin k)
    (word : List α) (cert : List ℕ) {w : ℕ}
    (hw : 1 ≤ w)
    (hfit_k : Fits w k)
    (hfit_mQ : Fits w mQ)
    (hfit_mem : Fits w (2 + word.length + cert.length + 2 + 2 ^ segHeight word.length + 2 +
      (k + 1) * (2 * 2 ^ segHeight word.length))) :
    let h := segHeight word.length
    let stepT := k * (28 * h + k + 30) + 15 * h + 9 * k + 8 * mQ + 26
    let totalT := 6 * h + word.length * (15 * h + 5 * k + 18) +
      (cert.length + 1) * (stepT + 2) + 4 * mQ + 35
    ∃ y, ExecWithin w (verifyNrNFAwtlCode B eQ eα) (.init (encodeWordCert eα word cert)) y totalT ∧
      y.regs sResult ≤ 1 ∧
      (y.regs sResult = 1 ↔ IsValidStartCert B eQ eα (2 ^ h) word cert) := by
  set n := word.length
  set h := segHeight n
  set ce := 2 + n + cert.length
  set powBase := ce + 2
  set treeBase := powBase + 2 ^ h + 2
  have hn_le_M : n ≤ 2 ^ h := le_two_pow_segHeight n
  have hh_lt_M : h < 2 ^ h := lt_two_pow_self h
  have hfit_mem_k : Fits w (treeBase + k * (2 * 2 ^ h)) := hfit_mem.of_le (by
    dsimp only [treeBase, powBase, ce]; nlinarith)
  have hfit_ce : Fits w ce := hfit_mem_k.of_le (by omega)
  obtain ⟨x₁₅, hx₁₅_exec, hx₁₅_I⟩ :=
    execWithin_verifyInit B eQ eα word cert hw hfit_k hfit_mQ hfit_mem
  set stepT := k * (28 * h + k + 30) + 15 * h + 9 * k + 8 * mQ + 26
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .eq sDone sZero)
    (body := verifyStepBody B eQ eα) (VerInv B eQ eα word cert h powBase treeBase)
    (fun s => (ce - s.regs sCertPtr) + (1 - s.regs sDone)) (T := stepT) (by
    intro s hIs hcond
    rcases hIs with ⟨hFrame, hCP_lo, hCP_hi, hstate⟩
    have hDone0 : s.regs sDone = 0 := by simpa [Cond.holds_eq, hFrame.1] using hcond
    rcases hstate with ⟨_, alive, head, q, _, hrHead, hrState, hTrees, hIff⟩ | ⟨hD1, _⟩
    · let brs : ℕ → Code .standard 28 := fun qi =>
        if hqi : qi < mQ then stepVerStateCode B eQ eα (eQ.symm ⟨qi, hqi⟩)
        else ram[sDone ← #1; sResult ← #0]
      let Pstep : Data 28 → Prop := fun y =>
        VerInv B eQ eα word cert h powBase treeBase y ∧
        (ce - y.regs sCertPtr) + (1 - y.regs sDone) <
          (ce - s.regs sCertPtr) + (1 - s.regs sDone)
      obtain ⟨y, hy_disp, hy_I, hy_dec⟩ :=
        execWithin_dispatchAux_hit (w := w) (m := mQ) (j := (eQ q).val)
          (T := k * (28 * h + k + 30) + 15 * h + 9 * k + 4 * mQ + 26)
          (rIdx := sState) (rCmp := sTmp2) (by decide) (eQ q).isLt hfit_mQ
          (branches := brs) (fallback := ram[sDone ← #1; sResult ← #0])
          (x := s) hrState (P := Pstep) (by
            intro s' hregs hmem
            have hbr_eq : brs (eQ q).val = stepVerStateCode B eQ eα q := by
              simp only [brs, dite_eq_left (eQ q).isLt, Fin.eta, eQ.symm_apply_apply]
            rw [hbr_eq]
            have hFrame' : VerFrame s' n h powBase treeBase cert :=
              hFrame.of_regs_mem (fun r hr => by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact hregs _ (by decide)) hmem
            obtain ⟨y, hy_exec, hFy, hCPge, hCPle, hcase⟩ :=
              execWithin_stepVerState (x := s') (cp := s.regs sCertPtr) eQ eα word cert alive q hw
                hn_le_M hCP_lo hCP_hi (by omega) (by omega) hfit_k hfit_mQ hfit_mem_k
                hfit_ce hFrame'
                ((hregs sHead (by decide)).trans hrHead)
                ((hregs sDone (by decide)).trans hDone0)
                (hregs sCertPtr (by decide)) (hmem ▸ hTrees)
            refine ⟨y, hy_exec, ⟨hFy, by omega, hCPle, ?_⟩, ?_⟩
            · rcases hcase with ⟨hD0y, hCPy, alive', head', q', hh', hHy', hSy', hTry', hIffy'⟩ |
                ⟨hD1y, hResLe, hResIff⟩
              · left
                refine ⟨hD0y, alive', head', q', hh', hHy', hSy', hTry', ?_⟩
                rw [hCPy]; exact hIffy'.trans hIff
              · right; exact ⟨hD1y, hResLe, hResIff.trans hIff⟩
            · rcases hcase with ⟨hD0y, hCPy, _⟩ | ⟨hD1y, _⟩ <;> omega)
      have hbody : ExecWithin w (verifyStepBody B eQ eα) s y stepT := by
        unfold verifyStepBody
        exact hy_disp.mono (by dsimp only [stepT]; omega)
      exact ⟨y, hbody, hy_I, hy_dec⟩
    · omega)
    hx₁₅_I
  obtain ⟨y, hy_exec, ⟨hFy, _, _, hfinal⟩, hstop⟩ := hloop
  have hDone_ne : y.regs sDone ≠ 0 := by simpa [Cond.holds_eq, hFy.1] using hstop
  rcases hfinal with ⟨hD0, _⟩ | ⟨_, hRes_le, hRes_iff⟩
  · exact False.elim (hDone_ne hD0)
  · have hm_le : (ce - x₁₅.regs sCertPtr) + (1 - x₁₅.regs sDone) ≤ cert.length + 1 := by
      have h15_lo := hx₁₅_I.2.1
      omega
    have hmul : ((ce - x₁₅.regs sCertPtr) + (1 - x₁₅.regs sDone)) * (stepT + 2) ≤
        (cert.length + 1) * (stepT + 2) := Nat.mul_le_mul_right _ hm_le
    refine ⟨y, ?_, hRes_le, hRes_iff⟩
    unfold verifyNrNFAwtlCode
    exact (hx₁₅_exec.seq hy_exec).mono (by dsimp only [n, h, stepT] at hmul ⊢; omega)

end Papers.arxiv_2208_14729
