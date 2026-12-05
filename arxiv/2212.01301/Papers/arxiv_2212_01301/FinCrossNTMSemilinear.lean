module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.FinCrossNTM

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Semilinearity of One-Way Finite-Crossing NTMs

This module proves that every language accepted by a one-way read-only input nondeterministic
Turing machine with a two-way finite-crossing worktape (`FinCrossNTM`) is semilinear, via a
crossing-sequence `εNA.FinAcc` letter-equivalent to `M.lang` (Harju–Ibarra–Karhumäki–Salomaa 2002,
cited in Section 3, `main.tex:460, 468`).

## Main results

- `Papers.arxiv_2212_01301.isSemilinear_of_finCrossNTM`: every `FinCrossNTM` language is
  semilinear.
- `Papers.arxiv_2212_01301.isSemilinearFamily_finCrossNTMFamily`: `finCrossNTMFamily` is a
  semilinear language family.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

section Semilinearity

/-- Crossing sequence across one boundary `(i, i + 1)`: length `m ≤ B` together with the arriving
state `q` after each crossing (even indices are right crossings `i → i + 1`, odd indices are left
crossings `i + 1 → i`). -/
private abbrev CrossSeq (Q : Type) (B : ℕ) := Σ m : Fin (B + 1), Fin m.1 → Q

/-- Left boundary interface for a cell: `none` denotes cell `0` (virtual entry once in `M.start`,
no left exit), while `some cs` denotes cell `i > 0` with crossing sequence `cs` across
`(i - 1, i)`. -/
private def leftLen {Q : Type} {B : ℕ} : Option (CrossSeq Q B) → ℕ
  | none => 1
  | some cs => cs.1.1

private def leftState {Q : Type} {B : ℕ} (q₀ : Q) :
    (csL : Option (CrossSeq Q B)) → (k : ℕ) → k < leftLen csL → Q
  | none, _, _ => q₀
  | some cs, k, hk => cs.2 ⟨k, hk⟩

/-- Local cell simulation mode inside the crossing-sequence `εNA.FinAcc`. -/
private inductive CellMode (Q : Type) : Type
  | outsideLeft
  | inside (q : Q)
  | finished
  deriving DecidableEq

private instance instFiniteCellMode {Q : Type} [Finite Q] : Finite (CellMode Q) := by
  let f : CellMode Q → Bool ⊕ Q
    | .outsideLeft => Sum.inl false
    | .finished => Sum.inl true
    | .inside q => Sum.inr q
  have hinj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp [f] at h <;> simp_all
  exact Finite.of_injective f hinj

/-- State of the crossing-sequence `εNA.FinAcc` sweeping worktape cells `i = 0, 1, ..., R`
left-to-right. -/
private inductive CrossState (Q Γ : Type) (B : ℕ) : Type
  | cell (csL : Option (CrossSeq Q B)) (csR : CrossSeq Q B)
      (idxL : Fin (max B 1 + 1)) (idxR : Fin (B + 1)) (γ : Γ) (mode : CellMode Q)
  | done

private instance instFiniteCrossState {Q Γ : Type} {B : ℕ} [Finite Q] [Finite Γ] :
    Finite (CrossState Q Γ B) := by
  let f : CrossState Q Γ B →
      (Option (CrossSeq Q B) × CrossSeq Q B × Fin (max B 1 + 1) × Fin (B + 1) × Γ × CellMode Q) ⊕
      Unit
    | .cell csL csR idxL idxR γ mode => Sum.inl (csL, csR, idxL, idxR, γ, mode)
    | .done => Sum.inr ()
  have hinj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp [f] at h <;> simp_all
  exact Finite.of_injective f hinj

/-- Local configuration within a single worktape cell during the crossing-sequence sweep. -/
private abbrev CellCfg (Q Γ : Type) (B : ℕ) :=
  Fin (max B 1 + 1) × Fin (B + 1) × Γ × CellMode Q

/-- Single within-cell transition of the crossing-sequence automaton. -/
private inductive CellStep {Q Γ α : Type} (M : FinCrossNTM Q Γ α)
    (csL : Option (CrossSeq Q M.crossBound)) (csR : CrossSeq Q M.crossBound) :
    CellCfg Q Γ M.crossBound → Option α → CellCfg Q Γ M.crossBound → Prop
  | enterLeft {idxL idxL' idxR γ} (hk : idxL.1 < leftLen csL) :
      Even idxL.1 → idxL'.1 = idxL.1 + 1 →
      CellStep M csL csR (idxL, idxR, γ, .outsideLeft) none
        (idxL', idxR, γ, .inside (leftState M.start csL idxL.1 hk))
  | stay {idxL idxR γ γ' q q' aOpt} :
      (q', γ', .stay) ∈ M.trans q aOpt γ →
      CellStep M csL csR (idxL, idxR, γ, .inside q) aOpt (idxL, idxR, γ', .inside q')
  | exitLeft {idxL idxL' idxR γ γ' q aOpt} (hk : idxL.1 < leftLen csL) :
      Odd idxL.1 → idxL'.1 = idxL.1 + 1 →
      (leftState M.start csL idxL.1 hk, γ', .left) ∈ M.trans q aOpt γ →
      CellStep M csL csR (idxL, idxR, γ, .inside q) aOpt (idxL', idxR, γ', .outsideLeft)
  | bounceRight {idxL idxR idxR' γ γ' q aOpt}
      (hk1 : idxR.1 < csR.1.1) (hk2 : idxR.1 + 1 < csR.1.1) :
      Even idxR.1 → idxR'.1 = idxR.1 + 2 →
      (csR.2 ⟨idxR.1, hk1⟩, γ', .right) ∈ M.trans q aOpt γ →
      CellStep M csL csR (idxL, idxR, γ, .inside q) aOpt
        (idxL, idxR', γ', .inside (csR.2 ⟨idxR.1 + 1, hk2⟩))
  | exitRightFinal {idxL idxR idxR' γ γ' q aOpt} (hk : idxR.1 < csR.1.1) :
      idxL.1 = leftLen csL → Even idxR.1 → idxR.1 + 1 = csR.1.1 → idxR'.1 = idxR.1 + 1 →
      (csR.2 ⟨idxR.1, hk⟩, γ', .right) ∈ M.trans q aOpt γ →
      CellStep M csL csR (idxL, idxR, γ, .inside q) aOpt (idxL, idxR', γ', .finished)
  | acceptHere {idxL idxR γ q} :
      idxL.1 = leftLen csL → idxR.1 = csR.1.1 → q ∈ M.accept →
      CellStep M csL csR (idxL, idxR, γ, .inside q) none (idxL, idxR, γ, .finished)

/-- Multi-step within-cell simulation trace. -/
private inductive CellSteps {Q Γ α : Type} (M : FinCrossNTM Q Γ α)
    (csL : Option (CrossSeq Q M.crossBound)) (csR : CrossSeq Q M.crossBound) :
    CellCfg Q Γ M.crossBound → List (Option α) → CellCfg Q Γ M.crossBound → Prop
  | refl (c) : CellSteps M csL csR c [] c
  | step {c₁ c₂ c₃ aOpt μ} :
      CellStep M csL csR c₁ aOpt c₂ → CellSteps M csL csR c₂ μ c₃ →
      CellSteps M csL csR c₁ (aOpt :: μ) c₃

/-- Transition relation of the crossing-sequence `εNA.FinAcc` for `M`. -/
private inductive CrossTr {Q Γ α : Type} (M : FinCrossNTM Q Γ α) :
    CrossState Q Γ M.crossBound → Option α → CrossState Q Γ M.crossBound → Prop
  | localStep {csL csR c₁ c₂ aOpt} :
      CellStep M csL csR c₁ aOpt c₂ →
      CrossTr M (.cell csL csR c₁.1 c₁.2.1 c₁.2.2.1 c₁.2.2.2) aOpt
        (.cell csL csR c₂.1 c₂.2.1 c₂.2.2.1 c₂.2.2.2)
  | nextCell {csL csR csR' idxL idxR γ mode} :
      (mode = .outsideLeft ∨ mode = .finished) →
      idxL.1 = leftLen csL → idxR.1 = csR.1.1 →
      CrossTr M (.cell csL csR idxL idxR γ mode) none
        (.cell (some csR) csR' ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ M.blank
          .outsideLeft)
  | finish {csL csR idxL idxR γ mode} :
      (mode = .outsideLeft ∨ mode = .finished) →
      idxL.1 = leftLen csL → idxR.1 = csR.1.1 → csR.1.1 = 0 →
      CrossTr M (.cell csL csR idxL idxR γ mode) none .done

private def crossNFA {Q Γ α : Type} (M : FinCrossNTM Q Γ α) :
    εNA.FinAcc (CrossState Q Γ M.crossBound) α where
  Tr := CrossTr M
  start := { s | ∃ csR : CrossSeq Q M.crossBound,
    s = .cell none csR ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ M.blank .outsideLeft }
  accept := {.done}

/-- A tape `T` agrees with `M.blank` on all cells `≥ i`. -/
private def BlankFrom {Γ : Type} (blank : Γ) (i : ℕ) (T : ℕ → Γ) : Prop :=
  ∀ j ≥ i, T j = blank

/-- A run segment of `M` staying strictly on cells `≥ i`, never touching any cell `< i` and never
crossing any boundary `< i`. -/
private inductive StayGe {Q Γ α : Type} (M : FinCrossNTM Q Γ α) (i : ℕ) :
    (Q × ℕ × (ℕ → Γ)) → List α → (ℕ → ℕ) → (Q × ℕ × (ℕ → Γ)) → Prop
  | refl (c : Q × ℕ × (ℕ → Γ)) : i ≤ c.2.1 → StayGe M i c [] (fun _ => 0) c
  | stepEps {q₁ p₁ T₁ q₂ p₂ T₂ c₃ bOpt w cr} :
      i ≤ p₁ → i ≤ p₂ → (∀ b, bOpt = some b → i ≤ b) →
      M.Step (q₁, p₁, T₁) none bOpt (q₂, p₂, T₂) →
      StayGe M i (q₂, p₂, T₂) w cr c₃ →
      StayGe M i (q₁, p₁, T₁) w (bumpCross bOpt cr) c₃
  | stepChar {q₁ p₁ T₁ q₂ p₂ T₂ c₃ bOpt a w cr} :
      i ≤ p₁ → i ≤ p₂ → (∀ b, bOpt = some b → i ≤ b) →
      M.Step (q₁, p₁, T₁) (some a) bOpt (q₂, p₂, T₂) →
      StayGe M i (q₂, p₂, T₂) w cr c₃ →
      StayGe M i (q₁, p₁, T₁) (a :: w) (bumpCross bOpt cr) c₃

private lemma stayGe_mono {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {i j : ℕ} (hij : i ≤ j)
    {c₁ c₂ w cr} (h : StayGe M j c₁ w cr c₂) : StayGe M i c₁ w cr c₂ := by
  induction h with
  | refl c hp => exact StayGe.refl c (le_trans hij hp)
  | stepEps hp1 hp2 hb hs _ ih =>
    exact StayGe.stepEps (le_trans hij hp1) (le_trans hij hp2)
      (fun b h => le_trans hij (hb b h)) hs ih
  | stepChar hp1 hp2 hb hs _ ih =>
    exact StayGe.stepChar (le_trans hij hp1) (le_trans hij hp2)
      (fun b h => le_trans hij (hb b h)) hs ih

private lemma stayGe_trans {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {i : ℕ}
    {c₁ c₂ c₃ w₁ w₂ cr₁ cr₂} (h₁ : StayGe M i c₁ w₁ cr₁ c₂) (h₂ : StayGe M i c₂ w₂ cr₂ c₃) :
    StayGe M i c₁ (w₁ ++ w₂) (fun j => cr₁ j + cr₂ j) c₃ := by
  induction h₁ with
  | refl _ _ => simpa using h₂
  | stepEps hp1 hp2 hb hs _ ih =>
    rw [← bumpCross_add]; exact StayGe.stepEps hp1 hp2 hb hs (ih h₂)
  | stepChar hp1 hp2 hb hs _ ih =>
    rw [← bumpCross_add]; exact StayGe.stepChar hp1 hp2 hb hs (ih h₂)

private lemma stayGe_toRun {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {i : ℕ}
    {c₁ c₂ w cr} (h : StayGe M i c₁ w cr c₂) : M.Run c₁ w cr c₂ := by
  induction h with
  | refl c _ => exact FinCrossNTM.Run.refl c
  | stepEps _ _ _ hs _ ih => exact FinCrossNTM.Run.stepEps hs ih
  | stepChar _ _ _ hs _ ih => exact FinCrossNTM.Run.stepChar hs ih

private lemma stayGe_cross_zero_lt {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {i : ℕ}
    {c₁ c₂ w cr} (h : StayGe M i c₁ w cr c₂) : ∀ j < i, cr j = 0 := by
  induction h with
  | refl _ _ => intro _ _; rfl
  | @stepEps _ _ _ _ _ _ _ bOpt _ _ _ _ hb _ _ ih =>
    intro j hj
    cases bOpt with
    | none => rw [bumpCross_none]; exact ih j hj
    | some b =>
      have hjb : j ≠ b := Nat.ne_of_lt (lt_of_lt_of_le hj (hb b rfl))
      rw [bumpCross_some_ne hjb]; exact ih j hj
  | @stepChar _ _ _ _ _ _ _ bOpt _ _ _ _ _ hb _ _ ih =>
    intro j hj
    cases bOpt with
    | none => rw [bumpCross_none]; exact ih j hj
    | some b =>
      have hjb : j ≠ b := Nat.ne_of_lt (lt_of_lt_of_le hj (hb b rfl))
      rw [bumpCross_some_ne hjb]; exact ih j hj

private lemma step_rebind_lt {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {i : ℕ}
    {q₁ p₁ T₁ q₂ p₂ T₂ aOpt bOpt} (hp1 : i ≤ p₁)
    (hs : M.Step (q₁, p₁, T₁) aOpt bOpt (q₂, p₂, T₂))
    (T₁' : ℕ → Γ) (heq : ∀ j ≥ i, T₁' j = T₁ j) :
    ∃ T₂', (∀ j ≥ i, T₂' j = T₂ j) ∧ (∀ j < i, T₂' j = T₁' j) ∧
      M.Step (q₁, p₁, T₁') aOpt bOpt (q₂, p₂, T₂') := by
  cases hs with
  | @stay _ q' _ _ _ γ' htr =>
    refine ⟨Function.update T₁' p₁ γ', fun j hj => ?_, fun j hj => ?_,
      FinCrossNTM.Step.stay ((heq p₁ hp1).symm ▸ htr)⟩
    · by_cases hjp : j = p₁
      · subst hjp; simp
      · simp [hjp, heq j hj]
    · exact Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hj hp1)) γ' T₁'
  | @right _ q' _ _ _ γ' htr =>
    refine ⟨Function.update T₁' p₁ γ', fun j hj => ?_, fun j hj => ?_,
      FinCrossNTM.Step.right ((heq p₁ hp1).symm ▸ htr)⟩
    · by_cases hjp : j = p₁
      · subst hjp; simp
      · simp [hjp, heq j hj]
    · exact Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hj hp1)) γ' T₁'
  | @left _ q' _ _ _ γ' htr =>
    refine ⟨Function.update T₁' (p₂ + 1) γ', fun j hj => ?_, fun j hj => ?_,
      FinCrossNTM.Step.left ((heq (p₂ + 1) hp1).symm ▸ htr)⟩
    · by_cases hjp : j = p₂ + 1
      · subst hjp; simp
      · simp [hjp, heq j hj]
    · exact Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hj hp1)) γ' T₁'

private lemma stayGe_rebind_lt {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {i : ℕ}
    {q₁ p₁ T₁ q₂ p₂ T₂ w cr} (h : StayGe M i (q₁, p₁, T₁) w cr (q₂, p₂, T₂))
    (T₁' : ℕ → Γ) (heq : ∀ j ≥ i, T₁' j = T₁ j) :
    ∃ T₂', (∀ j ≥ i, T₂' j = T₂ j) ∧ (∀ j < i, T₂' j = T₁' j) ∧
      StayGe M i (q₁, p₁, T₁') w cr (q₂, p₂, T₂') := by
  generalize hc1 : (q₁, p₁, T₁) = c₁ at h
  generalize hc2 : (q₂, p₂, T₂) = c₂ at h
  induction h generalizing q₁ p₁ T₁ T₁' with
  | refl _ hp =>
    subst hc1
    injection hc2 with hq h2; injection h2 with hp2 hT; subst hq; subst hp2; subst hT
    exact ⟨T₁', heq, fun _ _ => rfl, StayGe.refl _ hp⟩
  | stepEps hp1 hp2 hb hs _ ih =>
    injection hc1 with hq h2; injection h2 with hp hT; subst hq; subst hp; subst hT
    obtain ⟨Tmid', hgeM, hltM, hs'⟩ := step_rebind_lt hp1 hs T₁' heq
    obtain ⟨T₂', hge, hlt, hr⟩ := ih Tmid' hgeM rfl hc2
    exact ⟨T₂', hge, fun j hj => (hlt j hj).trans (hltM j hj),
      StayGe.stepEps hp1 hp2 hb hs' hr⟩
  | stepChar hp1 hp2 hb hs _ ih =>
    injection hc1 with hq h2; injection h2 with hp hT; subst hq; subst hp; subst hT
    obtain ⟨Tmid', hgeM, hltM, hs'⟩ := step_rebind_lt hp1 hs T₁' heq
    obtain ⟨T₂', hge, hlt, hr⟩ := ih Tmid' hgeM rfl hc2
    exact ⟨T₂', hge, fun j hj => (hlt j hj).trans (hltM j hj),
      StayGe.stepChar hp1 hp2 hb hs' hr⟩

private def optList {α : Type} : Option α → List α
  | none => []
  | some a => [a]

private lemma stayGe_stepOpt {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {i : ℕ}
    {q₁ p₁ T₁ q₂ p₂ T₂ c₃ aOpt bOpt w cr}
    (hp1 : i ≤ p₁) (hp2 : i ≤ p₂) (hb : ∀ b, bOpt = some b → i ≤ b)
    (hs : M.Step (q₁, p₁, T₁) aOpt bOpt (q₂, p₂, T₂))
    (hr : StayGe M i (q₂, p₂, T₂) w cr c₃) :
    StayGe M i (q₁, p₁, T₁) (optList aOpt ++ w) (bumpCross bOpt cr) c₃ := by
  cases aOpt with
  | none => exact StayGe.stepEps hp1 hp2 hb hs hr
  | some a => exact StayGe.stepChar hp1 hp2 hb hs hr

/-- Multi-segment realization of a crossing sequence `cs` on the right half-tape `≥ i + 1`
starting from tape `T_start` at even crossing index `idx`. -/
private inductive RightSegments {Q Γ α : Type} (M : FinCrossNTM Q Γ α) (i : ℕ)
    (cs : CrossSeq Q M.crossBound) :
    ℕ → (ℕ → Γ) → (α → ℕ) → (ℕ → ℕ) → Prop
  | nil (T : ℕ → Γ) :
      RightSegments M i cs cs.1.1 T 0 (fun _ => 0)
  | finalAccept {idx : ℕ} {T T_end : ℕ → Γ} {q_acc : Q} {p_acc : ℕ} {w : List α} {cr : ℕ → ℕ}
      (hk : idx < cs.1.1) :
      idx + 1 = cs.1.1 → q_acc ∈ M.accept →
      StayGe M (i + 1) (cs.2 ⟨idx, hk⟩, i + 1, T) w cr (q_acc, p_acc, T_end) →
      RightSegments M i cs idx T (parikh w) cr
  | visit {idx : ℕ} {T T_mid T_after : ℕ → Γ} {q_exit : Q} {w₁ : List α} {v₂ : α → ℕ}
      {cr₁ cr₂ : ℕ → ℕ} {aOpt : Option α} {γ' : Γ}
      (hk₁ : idx < cs.1.1) (hk₂ : idx + 1 < cs.1.1) :
      StayGe M (i + 1) (cs.2 ⟨idx, hk₁⟩, i + 1, T) w₁ cr₁ (q_exit, i + 1, T_mid) →
      (cs.2 ⟨idx + 1, hk₂⟩, γ', .left) ∈ M.trans q_exit aOpt (T_mid (i + 1)) →
      T_after = Function.update T_mid (i + 1) γ' →
      RightSegments M i cs (idx + 2) T_after v₂ cr₂ →
      RightSegments M i cs idx T
        (parikh w₁ + parikh (optList aOpt) + v₂) (fun j => cr₁ j + cr₂ j)

private lemma rightSegments_rebind_le {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {i : ℕ}
    {cs : CrossSeq Q M.crossBound} {idx T v cr} (h : RightSegments M i cs idx T v cr) :
    ∀ T' : ℕ → Γ, (∀ j ≥ i + 1, T' j = T j) → RightSegments M i cs idx T' v cr := by
  induction h with
  | nil _ => intro T' _; exact RightSegments.nil T'
  | finalAccept hk hlast hacc hs =>
    intro T' heq
    obtain ⟨T_end', _, _, hs'⟩ := stayGe_rebind_lt hs T' heq
    exact RightSegments.finalAccept hk hlast hacc hs'
  | visit hk1 hk2 hs htr hupd _ ih =>
    intro T' heq
    obtain ⟨T_mid', hge, _, hs'⟩ := stayGe_rebind_lt hs T' heq
    have hTmid : T_mid' (i + 1) = _ := hge (i + 1) le_rfl
    refine RightSegments.visit hk1 hk2 hs' (hTmid.symm ▸ htr) rfl (ih _ fun j hj => ?_)
    rw [hupd]
    by_cases hji : j = i + 1
    · subst hji; simp
    · simp [hji, hge j hj]

/-- Multi-segment realization for `csL` on cells `≥ i`: for `i = 0, csL = none`, a single accepting
run from `(M.start, 0, T)`; for `i = i₀ + 1, csL = some cs`, a `RightSegments M i₀ cs idx`. -/
private def LeftSegments {Q Γ α : Type} (M : FinCrossNTM Q Γ α) :
    (i : ℕ) → (csL : Option (CrossSeq Q M.crossBound)) →
    ℕ → (ℕ → Γ) → (α → ℕ) → (ℕ → ℕ) → Prop
  | 0, none, 0, T, v, cr =>
      ∃ q_acc ∈ M.accept, ∃ p_acc T_end w,
        parikh w = v ∧ StayGe M 0 (M.start, 0, T) w cr (q_acc, p_acc, T_end)
  | i + 1, some cs, idx, T, v, cr => RightSegments M i cs idx T v cr
  | _, _, _, _, _, _ => False

private lemma cellSteps_from_finished {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {csL csR idxL idxR γ μ c}
    (h : CellSteps M csL csR (idxL, idxR, γ, .finished) μ c) :
    μ = [] ∧ c = (idxL, idxR, γ, .finished) := by
  cases h with
  | refl _ => exact ⟨rfl, rfl⟩
  | step hs _ => cases hs

private lemma parikh_reduceOption_cons {α : Type} (aOpt : Option α) (μ : List (Option α)) :
    parikh (aOpt :: μ).reduceOption = parikh (optList aOpt) + parikh μ.reduceOption := by
  cases aOpt with
  | none =>
    rw [List.reduceOption_cons_of_none, optList, parikh_nil, zero_add]
  | some a =>
    rw [List.reduceOption_cons_of_some, optList, parikh_cons a μ.reduceOption]

/-- Splice one cell-`i` `CellSteps` trace together with `RightSegments` on cells `≥ i + 1` to
produce `LeftSegments` on cells `≥ i`, tracking exact boundary crossing counts. -/
private lemma splice_cell {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {csL : Option (CrossSeq Q M.crossBound)} {csR : CrossSeq Q M.crossBound}
    {c₁ c_end : CellCfg Q Γ M.crossBound} {μ : List (Option α)}
    (h : CellSteps M csL csR c₁ μ c_end)
    (hmode_end : c_end.2.2.2 = .outsideLeft ∨ c_end.2.2.2 = .finished)
    (hL_end : c_end.1.1 = leftLen csL) (hR_end : c_end.2.1.1 = csR.1.1)
    {i : ℕ} (hi0 : i = 0 ↔ csL = none) :
    ∀ {T : ℕ → Γ} {vR : α → ℕ} {crR : ℕ → ℕ},
      T i = c₁.2.2.1 → RightSegments M i csR c₁.2.1.1 T vR crR →
      match c₁.2.2.2 with
      | .outsideLeft =>
          Even c₁.1.1 → Even c₁.2.1.1 →
          ∃ cr, LeftSegments M i csL c₁.1.1 T (parikh μ.reduceOption + vR) cr ∧
            cr i = csR.1.1 - c₁.2.1.1 ∧ ∀ j ≥ i + 1, cr j = crR j
      | .inside q =>
          Odd c₁.1.1 → Even c₁.2.1.1 →
          (∀ hk : c₁.1.1 < leftLen csL,
            ∃ q_exit T_mid w₁ cr₁ cr₂ aOpt γ_out v₂,
              StayGe M i (q, i, T) w₁ cr₁ (q_exit, i, T_mid) ∧
              (leftState M.start csL c₁.1.1 hk, γ_out, .left) ∈ M.trans q_exit aOpt (T_mid i) ∧
              LeftSegments M i csL (c₁.1.1 + 1) (Function.update T_mid i γ_out) v₂ cr₂ ∧
              parikh μ.reduceOption + vR = parikh w₁ + parikh (optList aOpt) + v₂ ∧
              cr₁ i + cr₂ i = csR.1.1 - c₁.2.1.1 ∧ ∀ j ≥ i + 1, cr₁ j + cr₂ j = crR j) ∧
          (c₁.1.1 = leftLen csL →
            ∃ q_acc ∈ M.accept, ∃ p_acc T_end w cr,
              parikh w = parikh μ.reduceOption + vR ∧
              StayGe M i (q, i, T) w cr (q_acc, p_acc, T_end) ∧
              cr i = csR.1.1 - c₁.2.1.1 ∧ ∀ j ≥ i + 1, cr j = crR j)
      | .finished => True := by
  induction h with
  | refl c =>
    intro T vR crR _ hRS
    rcases c with ⟨idxL, idxR, γ, mode⟩
    dsimp only at hmode_end hL_end hR_end hRS ⊢
    cases mode with
    | finished => trivial
    | inside q => rcases hmode_end with h | h <;> cases h
    | outsideLeft =>
      intro hEvenL _
      rw [hR_end] at hRS ⊢
      cases hRS with
      | nil _ =>
        refine ⟨fun _ => 0, ?_, by simp, fun _ _ => rfl⟩
        cases i with
        | zero =>
          have hcs : csL = none := hi0.mp rfl
          subst hcs
          simp only [leftLen] at hL_end
          rw [hL_end] at hEvenL
          exact absurd hEvenL (by decide)
        | succ i₀ =>
          cases csL with
          | none => exact absurd (hi0.mpr rfl) (Nat.succ_ne_zero i₀)
          | some cs =>
            simp only [LeftSegments, leftLen] at hL_end ⊢
            rw [hL_end]
            simpa using RightSegments.nil (M := M) (i := i₀) (cs := cs) T
      | finalAccept hk hlast _ _ => omega
      | visit hk1 _ _ _ _ _ => omega
  | @step c₁ c₂ c₃ aOpt μ hs hrest ih =>
    intro T vR crR hTi hRS
    cases hs with
    | @enterLeft idxL idxL' idxR γ hk hEvenL hidxL' =>
      dsimp only at hTi hRS ih ⊢
      intro _ hEvenR
      have hOddL' : Odd idxL'.1 := by rw [hidxL']; exact hEvenL.add_one
      obtain ⟨hLt, hEq⟩ := ih hmode_end hL_end hR_end hTi hRS hOddL' hEvenR
      by_cases hlt : idxL'.1 < leftLen csL
      · obtain ⟨q_exit, T_mid, w₁, cr₁, cr₂, aExit, γ_out, v₂,
          hStay, hLeft, hLS, hPar, hcrI, hcrGt⟩ := hLt hlt
        cases i with
        | zero =>
          have hcs : csL = none := hi0.mp rfl
          subst hcs; simp only [leftLen] at hk hlt; omega
        | succ i₀ =>
          cases csL with
          | none => exact absurd (hi0.mpr rfl) (Nat.succ_ne_zero i₀)
          | some cs =>
            have hk2 : idxL.1 + 1 < cs.1.1 := by simpa [leftLen, hidxL'] using hlt
            refine ⟨fun j => cr₁ j + cr₂ j, ?_, hcrI, hcrGt⟩
            simp only [LeftSegments] at hLS ⊢
            have hLS' : RightSegments M i₀ cs (idxL.1 + 2)
                (Function.update T_mid (i₀ + 1) γ_out) v₂ cr₂ := by
              have h2 : idxL'.1 + 1 = idxL.1 + 2 := by omega
              rwa [h2] at hLS
            have hLeft' : (cs.2 ⟨idxL.1 + 1, hk2⟩, γ_out, .left) ∈
                M.trans q_exit aExit (T_mid (i₀ + 1)) := by
              simpa [leftState, hidxL'] using hLeft
            have hStay' : StayGe M (i₀ + 1) (cs.2 ⟨idxL.1, hk⟩, i₀ + 1, T) w₁ cr₁
                (q_exit, i₀ + 1, T_mid) := by
              simpa [leftState] using hStay
            have hPar' : parikh (none :: μ).reduceOption + vR =
                parikh w₁ + parikh (optList aExit) + v₂ := by simpa using hPar
            rw [hPar']
            exact RightSegments.visit hk hk2 hStay' hLeft' rfl hLS'
      · have heqL : idxL'.1 = leftLen csL := by omega
        obtain ⟨q_acc, hacc, p_acc, T_end, w, cr, hPar, hStay, hcrI, hcrGt⟩ := hEq heqL
        refine ⟨cr, ?_, hcrI, hcrGt⟩
        cases i with
        | zero =>
          have hcs : csL = none := hi0.mp rfl
          subst hcs
          have hidx0 : idxL.1 = 0 := by simp only [leftLen] at hk; omega
          rw [hidx0]
          exact ⟨q_acc, hacc, p_acc, T_end, w, by simpa using hPar,
            by simpa [leftState] using hStay⟩
        | succ i₀ =>
          cases csL with
          | none => exact absurd (hi0.mpr rfl) (Nat.succ_ne_zero i₀)
          | some cs =>
            simp only [LeftSegments]
            have hlast : idxL.1 + 1 = cs.1.1 := by simpa [leftLen, hidxL'] using heqL
            have hPar' : parikh w = parikh (none :: μ).reduceOption + vR := by simpa using hPar
            rw [← hPar']
            exact RightSegments.finalAccept hk hlast hacc (by simpa [leftState] using hStay)
    | @stay idxL idxR γ γ' q q' aOpt htr =>
      dsimp only at hTi hRS ih ⊢
      intro hOddL hEvenR
      let T' := Function.update T i γ'
      have hRS' : RightSegments M i csR idxR.1 T' vR crR :=
        rightSegments_rebind_le hRS T' fun j hj =>
          Function.update_of_ne (by omega) γ' T
      have hTi' : T' i = γ' := by simp [T']
      obtain ⟨hLt, hEq⟩ := ih hmode_end hL_end hR_end hTi' hRS' hOddL hEvenR
      have hstep : M.Step (q, i, T) aOpt none (q', i, T') :=
        FinCrossNTM.Step.stay (by simpa [hTi] using htr)
      constructor
      · intro hk
        obtain ⟨q_exit, T_mid, w₁, cr₁, cr₂, aExit, γ_out, v₂,
          hStay, hLeft, hLS, hPar, hcrI, hcrGt⟩ := hLt hk
        have hS := stayGe_stepOpt le_rfl le_rfl (fun _ h => by cases h) hstep hStay
        rw [bumpCross_none] at hS
        refine ⟨q_exit, T_mid, optList aOpt ++ w₁, cr₁, cr₂, aExit, γ_out, v₂,
          hS, hLeft, hLS, ?_, hcrI, hcrGt⟩
        rw [parikh_reduceOption_cons, add_assoc, hPar, parikh_append]
        abel
      · intro heqL
        obtain ⟨q_acc, hacc, p_acc, T_end, w, cr, hPar, hStay, hcrI, hcrGt⟩ := hEq heqL
        have hS := stayGe_stepOpt le_rfl le_rfl (fun _ h => by cases h) hstep hStay
        rw [bumpCross_none] at hS
        refine ⟨q_acc, hacc, p_acc, T_end, optList aOpt ++ w, cr, ?_, hS, hcrI, hcrGt⟩
        rw [parikh_append, hPar, parikh_reduceOption_cons, add_assoc]
    | @exitLeft idxL idxL' idxR γ γ' q aOpt hk hOddL hidxL' htr =>
      dsimp only at hTi hRS ih ⊢
      intro _ hEvenR
      constructor
      · intro _
        let T' := Function.update T i γ'
        have hRS' : RightSegments M i csR idxR.1 T' vR crR :=
          rightSegments_rebind_le hRS T' fun j hj => Function.update_of_ne (by omega) γ' T
        have hEvenL' : Even idxL'.1 := by rw [hidxL']; exact hOddL.add_one
        obtain ⟨cr₂, hLS, hcrI, hcrGt⟩ :=
          ih hmode_end hL_end hR_end (by simp [T']) hRS' hEvenL' hEvenR
        refine ⟨q, T, [], fun _ => 0, cr₂, aOpt, γ', parikh μ.reduceOption + vR,
          StayGe.refl (q, i, T) le_rfl, by simpa [hTi] using htr,
          by simpa [hidxL'] using hLS, ?_, by simpa using hcrI, by simpa using hcrGt⟩
        rw [parikh_reduceOption_cons, parikh_nil, zero_add, add_assoc]
      · intro heqL; omega
    | @bounceRight idxL idxR idxR' γ γ' q aOpt hk1 hk2 hEvenR hidxR' htr =>
      dsimp only at hTi hRS ih ⊢
      intro hOddL _
      generalize hidx_eq : idxR.1 = k at hRS
      cases hRS with
      | nil _ => omega
      | finalAccept _ hlast _ _ => omega
      | @visit _ _ T_mid T_after q_r w_r vR₂ cr_r1 cr_r2 a_r γ_r _ _
          hStayR hLeftR hUpdR hRS_next =>
        let T₁ := Function.update T i γ'
        obtain ⟨T_mid', hgeM, hltM, hStayR'⟩ := stayGe_rebind_lt hStayR T₁ fun j hj =>
          Function.update_of_ne (by omega) γ' T
        let T₂ := Function.update T_mid' (i + 1) γ_r
        have hTmid_eq : T_mid' (i + 1) = T_mid (i + 1) := hgeM (i + 1) le_rfl
        have hStepR : M.Step (q, i, T) aOpt (some i) (csR.2 ⟨idxR.1, hk1⟩, i + 1, T₁) :=
          FinCrossNTM.Step.right (by simpa [hTi] using htr)
        have hStepL : M.Step (q_r, i + 1, T_mid') a_r (some i)
            (csR.2 ⟨idxR.1 + 1, hk2⟩, i, T₂) :=
          FinCrossNTM.Step.left (by simpa [hidx_eq, hTmid_eq] using hLeftR)
        have hExcur : StayGe M i (q, i, T) (optList aOpt ++ (w_r ++ optList a_r))
            (bumpCross (some i) (fun j => cr_r1 j + bumpCross (some i) (fun _ => 0) j))
            (csR.2 ⟨idxR.1 + 1, hk2⟩, i, T₂) := by
          have h1 : StayGe M i (csR.2 ⟨idxR.1, hk1⟩, i + 1, T₁) w_r cr_r1 (q_r, i + 1, T_mid') :=
            by simpa [hidx_eq] using stayGe_mono (Nat.le_succ i) hStayR'
          have h2 : StayGe M i (q_r, i + 1, T_mid') (optList a_r)
              (bumpCross (some i) (fun _ => 0)) (csR.2 ⟨idxR.1 + 1, hk2⟩, i, T₂) := by
            have := stayGe_stepOpt (Nat.le_succ i) le_rfl
              (fun b hb => by injection hb with hb; subst hb; exact le_rfl)
              hStepL (StayGe.refl (csR.2 ⟨idxR.1 + 1, hk2⟩, i, T₂) le_rfl)
            simpa using this
          exact stayGe_stepOpt le_rfl (Nat.le_succ i)
            (fun b hb => by injection hb with hb; subst hb; exact le_rfl)
            hStepR (stayGe_trans h1 h2)
        have hT2i : T₂ i = γ' := by
          have h1 : T₂ i = T_mid' i := Function.update_of_ne (by omega) γ_r T_mid'
          rw [h1, hltM i (Nat.lt_succ_self i)]
          simp [T₁]
        have hRS_next' : RightSegments M i csR idxR'.1 T₂ vR₂ cr_r2 := by
          have h2 : idxR'.1 = k + 2 := by omega
          rw [h2]
          exact rightSegments_rebind_le hRS_next T₂ fun j hj => by
            rw [hUpdR]
            by_cases hji : j = i + 1
            · subst hji; simp [T₂]
            · simp [T₂, hji, hgeM j hj]
        have hEvenR' : Even idxR'.1 := by rw [hidxR']; exact hEvenR.add (by decide)
        obtain ⟨hLt, hEq⟩ := ih hmode_end hL_end hR_end hT2i hRS_next' hOddL hEvenR'
        have hcr_r1_i : cr_r1 i = 0 := stayGe_cross_zero_lt hStayR i (Nat.lt_succ_self i)
        let cr_exc := bumpCross (some i) (fun j => cr_r1 j + bumpCross (some i) (fun _ => 0) j)
        have hcrexc_i : cr_exc i = 2 := by simp [cr_exc, hcr_r1_i]
        have hcrexc_gt : ∀ j ≥ i + 1, cr_exc j = cr_r1 j := fun j hj => by
          have hne : j ≠ i := by omega
          simp [cr_exc, hne]
        constructor
        · intro hk
          obtain ⟨q_exit, T_mid2, w₁, cr₁, cr₂, aExit, γ_out, v₂,
            hStay2, hLeft2, hLS2, hPar2, hcrI2, hcrGt2⟩ := hLt hk
          refine ⟨q_exit, T_mid2, (optList aOpt ++ (w_r ++ optList a_r)) ++ w₁,
            fun j => cr_exc j + cr₁ j, cr₂, aExit, γ_out, v₂,
            stayGe_trans hExcur hStay2, hLeft2, hLS2, ?_, ?_, ?_⟩
          · rw [parikh_reduceOption_cons, parikh_append, parikh_append, parikh_append]
            have hrearr :
                parikh (optList aOpt) + parikh μ.reduceOption +
                  (parikh w_r + parikh (optList a_r) + vR₂) =
                parikh (optList aOpt) + (parikh w_r + parikh (optList a_r)) +
                  (parikh μ.reduceOption + vR₂) := by abel
            rw [hrearr, hPar2]; abel
          · dsimp only; rw [hcrexc_i]; rw [hidxR'] at hcrI2; omega
          · intro j hj; dsimp only; rw [hcrexc_gt j hj, add_assoc, hcrGt2 j hj]
        · intro heqL
          obtain ⟨q_acc, hacc, p_acc, T_end, w, cr, hPar2, hStay2, hcrI2, hcrGt2⟩ := hEq heqL
          refine ⟨q_acc, hacc, p_acc, T_end, (optList aOpt ++ (w_r ++ optList a_r)) ++ w,
            fun j => cr_exc j + cr j, ?_, stayGe_trans hExcur hStay2, ?_, ?_⟩
          · rw [parikh_append, parikh_append, parikh_append, hPar2, parikh_reduceOption_cons]
            abel
          · dsimp only; rw [hcrexc_i]; rw [hidxR'] at hcrI2; omega
          · intro j hj; dsimp only; rw [hcrexc_gt j hj, hcrGt2 j hj]
    | @exitRightFinal idxL idxR idxR' γ γ' q aOpt hk heqL hEvenR hlast hidxR' htr =>
      dsimp only at hTi hRS ⊢
      intro _ _
      obtain ⟨rfl, _⟩ := cellSteps_from_finished hrest
      constructor
      · intro hkL; omega
      · intro _
        generalize hidx_eq : idxR.1 = k at hRS
        cases hRS with
        | nil _ => omega
        | visit _ hk2 _ _ _ _ => omega
        | finalAccept _ _ hacc hStayR =>
          let T' := Function.update T i γ'
          obtain ⟨T_end', _, _, hStayR'⟩ := stayGe_rebind_lt hStayR T' fun j hj =>
            Function.update_of_ne (by omega) γ' T
          have hStepR : M.Step (q, i, T) aOpt (some i) (csR.2 ⟨idxR.1, hk⟩, i + 1, T') :=
            FinCrossNTM.Step.right (by simpa [hTi] using htr)
          have hFull : StayGe M i (q, i, T) (optList aOpt ++ _) (bumpCross (some i) crR)
              (_, _, T_end') :=
            stayGe_stepOpt le_rfl (Nat.le_succ i)
              (fun b hb => by injection hb with hb; subst hb; exact le_rfl)
              hStepR (by simpa [hidx_eq] using stayGe_mono (Nat.le_succ i) hStayR')
          have hcr_r_i : crR i = 0 := stayGe_cross_zero_lt hStayR i (Nat.lt_succ_self i)
          refine ⟨_, hacc, _, T_end', optList aOpt ++ _, bumpCross (some i) crR,
            ?_, hFull, ?_, ?_⟩
          · rw [parikh_append, parikh_reduceOption_cons]; simp
          · simp [hcr_r_i]; omega
          · intro j hj; exact bumpCross_some_ne (by omega) crR
    | @acceptHere idxL idxR γ q heqL heqR hacc =>
      dsimp only at hTi hRS ⊢
      intro _ _
      obtain ⟨rfl, _⟩ := cellSteps_from_finished hrest
      constructor
      · intro hkL; omega
      · intro _
        rw [heqR] at hRS
        cases hRS with
        | nil _ =>
          refine ⟨q, hacc, i, T, [], fun _ => 0, by simp, StayGe.refl (q, i, T) le_rfl,
            by dsimp; omega, fun _ _ => rfl⟩
        | finalAccept _ _ _ _ => omega
        | visit _ _ _ _ _ _ => omega

/-- Cell-by-cell decomposition of an accepting trace of `crossNFA M`. -/
private inductive SweepTrace {Q Γ α : Type} (M : FinCrossNTM Q Γ α) :
    Option (CrossSeq Q M.crossBound) → List (Option α) → Prop
  | last {csL csR idxL idxR γ mode μ} :
      CellSteps M csL csR
        (⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, M.blank, .outsideLeft)
        μ (idxL, idxR, γ, mode) →
      (mode = .outsideLeft ∨ mode = .finished) →
      idxL.1 = leftLen csL → idxR.1 = csR.1.1 → csR.1.1 = 0 →
      SweepTrace M csL (μ ++ [none])
  | cons {csL csR idxL idxR γ mode μ₁ μ₂} :
      CellSteps M csL csR
        (⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, M.blank, .outsideLeft)
        μ₁ (idxL, idxR, γ, mode) →
      (mode = .outsideLeft ∨ mode = .finished) →
      idxL.1 = leftLen csL → idxR.1 = csR.1.1 →
      SweepTrace M (some csR) μ₂ →
      SweepTrace M csL (μ₁ ++ none :: μ₂)

private lemma crossNFA_mtr_done {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {μ : List (Option α)} (h : (crossNFA M).MTr .done μ .done) : μ = [] := by
  cases h with
  | refl => rfl
  | stepL htr _ => cases htr

private lemma crossNFA_mtr_decompose {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {s₁ s₂ : CrossState Q Γ M.crossBound} {μ : List (Option α)}
    (h : (crossNFA M).MTr s₁ μ s₂) (hs2 : s₂ = .done) :
    ∀ {csL csR idxL idxR γ mode},
      s₁ = .cell csL csR idxL idxR γ mode →
      ∃ μ₁ c_end, CellSteps M csL csR (idxL, idxR, γ, mode) μ₁ c_end ∧
        (c_end.2.2.2 = .outsideLeft ∨ c_end.2.2.2 = .finished) ∧
        c_end.1.1 = leftLen csL ∧ c_end.2.1.1 = csR.1.1 ∧
        ((μ = μ₁ ++ [none] ∧ csR.1.1 = 0) ∨
          (∃ μ₂, μ = μ₁ ++ none :: μ₂ ∧ SweepTrace M (some csR) μ₂)) := by
  induction h with
  | refl =>
    intro csL csR idxL idxR γ mode hs1
    rw [hs2] at hs1; cases hs1
  | @stepL s₁ aOpt s₂ μ' s₃ htr hrest ih =>
    intro csL csR idxL idxR γ mode hs1
    subst hs1
    cases htr with
    | localStep hcs =>
      obtain ⟨μ₁, c_end, hcells, hmode, hL, hR, htail⟩ := ih hs2 rfl
      refine ⟨aOpt :: μ₁, c_end, CellSteps.step hcs hcells, hmode, hL, hR, ?_⟩
      rcases htail with ⟨rfl, h0⟩ | ⟨μ₂, rfl, hsw⟩
      · exact Or.inl ⟨rfl, h0⟩
      · exact Or.inr ⟨μ₂, rfl, hsw⟩
    | nextCell hmode hL hR =>
      obtain ⟨μ₁, c_end, hcells, hmode', hL', hR', htail⟩ := ih hs2 rfl
      refine ⟨[], (idxL, idxR, γ, mode), CellSteps.refl _, hmode, hL, hR, Or.inr ⟨μ', rfl, ?_⟩⟩
      rcases htail with ⟨rfl, h0⟩ | ⟨μ₂, rfl, hsw⟩
      · exact SweepTrace.last hcells hmode' hL' hR' h0
      · exact SweepTrace.cons hcells hmode' hL' hR' hsw
    | finish hmode hL hR h0 =>
      subst hs2
      have hnil := crossNFA_mtr_done hrest
      subst hnil
      exact ⟨[], (idxL, idxR, γ, mode), CellSteps.refl _, hmode, hL, hR, Or.inl ⟨rfl, h0⟩⟩

private lemma sweep_sound {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {csL : Option (CrossSeq Q M.crossBound)} {μs : List (Option α)}
    (h : SweepTrace M csL μs) :
    ∀ (i : ℕ), (i = 0 ↔ csL = none) →
      ∀ (T : ℕ → Γ), BlankFrom M.blank i T →
        ∃ cr, LeftSegments M i csL 0 T (parikh μs.reduceOption) cr ∧
          ∀ j ≥ i, cr j ≤ M.crossBound := by
  induction h with
  | @last csL csR idxL idxR γ mode μ hcells hmode hL hR h0 =>
    intro i hi0 T hbl
    have hRS : RightSegments M i csR 0 T 0 (fun _ => 0) := by
      have := RightSegments.nil (M := M) (i := i) (cs := csR) T
      rwa [h0] at this
    obtain ⟨cr, hLS, hcrI, hcrGt⟩ :=
      splice_cell hcells hmode hL hR hi0 (hbl i le_rfl) hRS Even.zero Even.zero
    refine ⟨cr, ?_, ?_⟩
    · rw [List.reduceOption_append, List.reduceOption_cons_of_none, List.reduceOption_nil,
        List.append_nil]
      simpa using hLS
    · intro j hj
      by_cases hji : j = i
      · subst hji; omega
      · rw [hcrGt j (by omega)]; exact Nat.zero_le _
  | @cons csL csR idxL idxR γ mode μ₁ μ₂ hcells hmode hL hR _ ih =>
    intro i hi0 T hbl
    obtain ⟨crR, hRS, hcrR⟩ :=
      ih (i + 1) (by simp) T fun j hj => hbl j (Nat.le_of_succ_le hj)
    obtain ⟨cr, hLS, hcrI, hcrGt⟩ :=
      splice_cell hcells hmode hL hR hi0 (hbl i le_rfl) hRS Even.zero Even.zero
    refine ⟨cr, ?_, ?_⟩
    · have hpar : parikh (μ₁ ++ none :: μ₂).reduceOption =
          parikh μ₁.reduceOption + parikh μ₂.reduceOption := by
        rw [List.reduceOption_append, List.reduceOption_cons_of_none, parikh_append]
      rwa [hpar]
    · intro j hj
      by_cases hji : j = i
      · subst hji; have hle := Nat.le_of_lt_succ csR.1.2; omega
      · rw [hcrGt j (by omega)]; exact hcrR j (by omega)

private lemma crossNFA_sound {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {w' : List α}
    (hw' : w' ∈ Acceptor.language (crossNFA M)) :
    ∃ w ∈ M.lang, parikh w = parikh w' := by
  rw [εNA.FinAcc.mem_language_iff] at hw'
  rcases hw' with ⟨s₀, ⟨csR, rfl⟩, q_f, hqf, μs, hred, hmtr⟩
  simp only [crossNFA, Set.mem_singleton_iff] at hqf
  obtain ⟨μ₁, c_end, hcells, hmode, hL, hR, htail⟩ := crossNFA_mtr_decompose hmtr hqf rfl
  have hsw : SweepTrace M none μs := by
    rcases htail with ⟨rfl, h0⟩ | ⟨μ₂, rfl, hsw⟩
    · exact SweepTrace.last hcells hmode hL hR h0
    · exact SweepTrace.cons hcells hmode hL hR hsw
  obtain ⟨cr, hLS, hcr⟩ := sweep_sound hsw 0 (by simp) (fun _ => M.blank) (fun _ _ => rfl)
  rcases hLS with ⟨q_acc, hacc, p_acc, T_end, w, hpar, hstay⟩
  refine ⟨w, FinCrossNTM.mem_lang.mpr ⟨q_acc, hacc, p_acc, T_end, cr, stayGe_toRun hstay,
    fun j => hcr j (Nat.zero_le _)⟩, ?_⟩
  rw [hpar, hred]

/-! #### Completeness of `crossNFA` -/

/-- Type-valued run witness used to extract boundary crossing sequences and per-cell words. -/
private inductive RunData {Q Γ α : Type} (M : FinCrossNTM Q Γ α) :
    (Q × ℕ × (ℕ → Γ)) → List α → (ℕ → ℕ) → (Q × ℕ × (ℕ → Γ)) → Type
  | refl (c : Q × ℕ × (ℕ → Γ)) : RunData M c [] (fun _ => 0) c
  | stepOpt {q₁ p₁ T₁ q₂ p₂ T₂ c₃ aOpt bOpt w cr} :
      M.Step (q₁, p₁, T₁) aOpt bOpt (q₂, p₂, T₂) →
      RunData M (q₂, p₂, T₂) w cr c₃ →
      RunData M (q₁, p₁, T₁) (optList aOpt ++ w) (bumpCross bOpt cr) c₃

private lemma runData_of_run {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {c₁ c₂ w cr} (h : M.Run c₁ w cr c₂) : Nonempty (RunData M c₁ w cr c₂) := by
  induction h with
  | refl c => exact ⟨RunData.refl c⟩
  | stepEps hs _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨RunData.stepOpt (aOpt := none) hs d⟩
  | stepChar hs _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨RunData.stepOpt (aOpt := some _) hs d⟩

private def RunData.maxPos {Q Γ α : Type} {M : FinCrossNTM Q Γ α} :
    ∀ {c₁ c₂ w cr}, RunData M c₁ w cr c₂ → ℕ
  | (_, p, _), _, _, _, .refl _ => p
  | (_, p, _), _, _, _, .stepOpt _ d => max p d.maxPos

private def RunData.crossList {Q Γ α : Type} {M : FinCrossNTM Q Γ α} :
    ∀ {c₁ c₂ w cr}, RunData M c₁ w cr c₂ → ℕ → List Q
  | _, _, _, _, .refl _, _ => []
  | _, _, _, _, @RunData.stepOpt _ _ _ _ _ _ _ q₂ _ _ _ _ bOpt _ _ _ d, b =>
      if bOpt = some b then q₂ :: d.crossList b else d.crossList b

private def RunData.wordsAtCell {Q Γ α : Type} {M : FinCrossNTM Q Γ α} :
    ∀ {c₁ c₂ w cr}, RunData M c₁ w cr c₂ → ℕ → List α
  | _, _, _, _, .refl _, _ => []
  | _, _, _, _, @RunData.stepOpt _ _ _ _ _ p₁ _ _ _ _ _ aOpt _ _ _ _ d, i =>
      if p₁ = i then optList aOpt ++ d.wordsAtCell i else d.wordsAtCell i

private lemma RunData.length_crossList {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {c₁ c₂ w cr} (d : RunData M c₁ w cr c₂) (b : ℕ) : (d.crossList b).length = cr b := by
  induction d with
  | refl _ => rfl
  | @stepOpt _ _ _ _ _ _ _ _ bOpt _ _ _ _ ih =>
    simp only [RunData.crossList]
    cases bOpt with
    | none => simp [ih]
    | some b' =>
      by_cases h : b' = b
      · subst h; simp [ih]
      · have hne : b ≠ b' := Ne.symm h
        simp [h, bumpCross_some_ne hne, ih]

private lemma RunData.crossList_eq_nil_of_ge_maxPos {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {c₁ c₂ w cr} (d : RunData M c₁ w cr c₂) {b : ℕ} (hb : d.maxPos ≤ b) :
    d.crossList b = [] := by
  induction d with
  | refl _ => rfl
  | @stepOpt _ p₁ _ _ p₂ _ _ _ bOpt _ _ hs d' ih =>
    simp only [RunData.maxPos, max_le_iff] at hb
    have hne : bOpt ≠ some b := by
      cases hs with
      | stay _ => simp
      | right _ =>
        have hp2 : p₁ + 1 ≤ d'.maxPos := by cases d' <;> simp [RunData.maxPos]
        intro h; injection h with h; omega
      | left _ => intro h; injection h with h; omega
    simp [RunData.crossList, hne, ih hb.2]

private lemma RunData.sum_parikh_wordsAtCell {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {c₁ c₂ w cr} (d : RunData M c₁ w cr c₂) {R : ℕ} (hR : d.maxPos ≤ R) :
    (∑ i ∈ Finset.range (R + 1), parikh (d.wordsAtCell i)) = parikh w := by
  induction d with
  | refl _ => simp [RunData.wordsAtCell]
  | @stepOpt _ p₁ _ _ _ _ _ aOpt _ _ _ hs d' ih =>
    simp only [RunData.maxPos, max_le_iff] at hR
    have hpR : p₁ ∈ Finset.range (R + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hR.1)
    have hsplit : (∑ i ∈ Finset.range (R + 1), parikh ((RunData.stepOpt hs d').wordsAtCell i)) =
        (∑ i ∈ Finset.range (R + 1),
          ((if p₁ = i then parikh (optList aOpt) else 0) + parikh (d'.wordsAtCell i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RunData.wordsAtCell]
      split_ifs <;> simp [parikh_append]
    rw [hsplit, Finset.sum_add_distrib, ih hR.2, parikh_append]
    congr 1
    simp [hpR]

private lemma RunData.no_return_right {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {q₁ p₁ T₁ c₂ w cr} (d : RunData M (q₁, p₁, T₁) w cr c₂) {i : ℕ}
    (hp : i < p₁) (hcross : d.crossList i = []) :
    d.wordsAtCell i = [] ∧ ∀ j < i, d.crossList j = [] := by
  generalize hc : (q₁, p₁, T₁) = c₁ at d
  induction d generalizing q₁ p₁ T₁ with
  | refl _ => exact ⟨rfl, fun _ _ => rfl⟩
  | @stepOpt q₁' p₁' T₁' q₂ p₂ T₂ _ aOpt bOpt _ _ hs d' ih =>
    injection hc with hq h2; injection h2 with hp' hT; subst hq; subst hp'; subst hT
    have hneI : p₁ ≠ i := by omega
    have hbI : bOpt ≠ some i := by
      intro h; simp [RunData.crossList, h] at hcross
    have hp2 : i < p₂ := by
      cases hs with
      | stay _ => exact hp
      | right _ => omega
      | left _ =>
        by_cases hEq : p₂ = i
        · subst hEq; exact absurd rfl hbI
        · omega
    have hcross' : d'.crossList i = [] := by simpa [RunData.crossList, hbI] using hcross
    obtain ⟨hw', hc'⟩ := ih hp2 rfl hcross'
    refine ⟨by simp [RunData.wordsAtCell, hneI, hw'], fun j hj => ?_⟩
    have hbj : bOpt ≠ some j := by
      cases hs with
      | stay _ => simp
      | right _ => intro h; injection h with h; omega
      | left _ => intro h; injection h with h; omega
    simp [RunData.crossList, hbj, hc' j hj]

/-- `L` equals the suffix of sequence `(len, f)` starting at index `idx`. -/
private def MatchesSuffix {Q : Type} (len : ℕ) (f : (k : ℕ) → k < len → Q)
    (idx : ℕ) (L : List Q) : Prop :=
  ∃ hlen : idx + L.length = len, ∀ (j : ℕ) (hj : j < L.length), f (idx + j) (by omega) = L[j]

private lemma matchesSuffix_nil {Q : Type} {len idx : ℕ} {f : (k : ℕ) → k < len → Q}
    (h : MatchesSuffix len f idx []) : idx = len := by simpa [MatchesSuffix] using h.1

private lemma matchesSuffix_cons {Q : Type} {len idx : ℕ} {f : (k : ℕ) → k < len → Q}
    {q : Q} {rest : List Q} (h : MatchesSuffix len f idx (q :: rest)) :
    ∃ hk : idx < len, f idx hk = q ∧ MatchesSuffix len f (idx + 1) rest := by
  rcases h with ⟨hlen, hf⟩
  have hk : idx < len := by simp at hlen; omega
  refine ⟨hk, ?_, by simp at hlen; omega, ?_⟩
  · simpa using hf 0 (Nat.zero_lt_succ _)
  · intro j hj
    have h2 := hf (j + 1) (Nat.succ_lt_succ hj)
    have heq : idx + 1 + j = idx + (j + 1) := by omega
    simpa [heq] using h2

private def leftCrossList {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {c₁ c₂ w cr} (d : RunData M c₁ w cr c₂) : ℕ → List Q
  | 0 => []
  | i + 1 => d.crossList i

/-- Extract a single-cell `CellSteps` trace from a concrete run `d` of `M`, emitting the exact word
`d.wordsAtCell i`. -/
private lemma cellSteps_of_runData {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {q_acc : Q} {p_acc : ℕ} {T_acc : ℕ → Γ} (hacc : q_acc ∈ M.accept)
    {i : ℕ} {csL : Option (CrossSeq Q M.crossBound)} {csR : CrossSeq Q M.crossBound}
    {q₁ : Q} {p₁ : ℕ} {T₁ : ℕ → Γ} {w : List α} {cr : ℕ → ℕ}
    (d : RunData M (q₁, p₁, T₁) w cr (q_acc, p_acc, T_acc)) :
    ∀ {idxL : Fin (max M.crossBound 1 + 1)} {idxR : Fin (M.crossBound + 1)},
      MatchesSuffix (leftLen csL) (leftState M.start csL) idxL.1 (leftCrossList d i) →
      MatchesSuffix csR.1.1 (fun k hk => csR.2 ⟨k, hk⟩) idxR.1 (d.crossList i) →
      (p₁ < i → Even idxL.1 → Even idxR.1 →
        ∃ μ c_end, CellSteps M csL csR (idxL, idxR, T₁ i, .outsideLeft) μ c_end ∧
          μ.reduceOption = d.wordsAtCell i ∧
          (c_end.2.2.2 = .outsideLeft ∨ c_end.2.2.2 = .finished) ∧
          c_end.1.1 = leftLen csL ∧ c_end.2.1.1 = csR.1.1) ∧
      (p₁ = i → Odd idxL.1 → Even idxR.1 →
        ∃ μ c_end, CellSteps M csL csR (idxL, idxR, T₁ i, .inside q₁) μ c_end ∧
          μ.reduceOption = d.wordsAtCell i ∧
          (c_end.2.2.2 = .outsideLeft ∨ c_end.2.2.2 = .finished) ∧
          c_end.1.1 = leftLen csL ∧ c_end.2.1.1 = csR.1.1) ∧
      (i < p₁ → Odd idxL.1 → Odd idxR.1 →
        ∀ q_ret rest, d.crossList i = q_ret :: rest →
        ∃ idxR' : Fin (M.crossBound + 1), idxR'.1 = idxR.1 + 1 ∧
        ∃ μ c_end, CellSteps M csL csR (idxL, idxR', T₁ i, .inside q_ret) μ c_end ∧
          μ.reduceOption = d.wordsAtCell i ∧
          (c_end.2.2.2 = .outsideLeft ∨ c_end.2.2.2 = .finished) ∧
          c_end.1.1 = leftLen csL ∧ c_end.2.1.1 = csR.1.1) := by
  generalize hc1 : (q₁, p₁, T₁) = c₁ at d
  generalize hc2 : (q_acc, p_acc, T_acc) = c₂ at d
  induction d generalizing q₁ p₁ T₁ with
  | refl _ =>
    subst hc1
    injection hc2 with hq h2; injection h2 with hp hT; subst hq; subst hp; subst hT
    intro idxL idxR hML hMR
    have hLnil : leftCrossList (RunData.refl (M := M) (q_acc, p_acc, T_acc)) i = [] := by
      cases i <;> rfl
    rw [hLnil] at hML
    have hLeq := matchesSuffix_nil hML
    have hReq := matchesSuffix_nil hMR
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _
      exact ⟨[], (idxL, idxR, T_acc i, .outsideLeft), CellSteps.refl _, rfl,
        Or.inl rfl, hLeq, hReq⟩
    · intro _ _ _
      exact ⟨[none], (idxL, idxR, T_acc i, .finished),
        CellSteps.step (CellStep.acceptHere hLeq hReq hacc) (CellSteps.refl _),
        rfl, Or.inr rfl, hLeq, hReq⟩
    · intro _ _ _ _ _ h; cases h
  | @stepOpt q₁' p₁' T₁' q₂ p₂ T₂ _ aOpt bOpt _ _ hs d' ih =>
    injection hc1 with hq h2; injection h2 with hp hT; subst hq; subst hp; subst hT
    intro idxL idxR hML hMR
    have hcsR_le : csR.1.1 ≤ M.crossBound := Nat.le_of_lt_succ csR.1.2
    have hcsL_le : leftLen csL ≤ max M.crossBound 1 := by
      cases csL with
      | none => simp [leftLen]
      | some cs => have := Nat.le_of_lt_succ cs.1.2; simp [leftLen]; omega
    refine ⟨?_, ?_, ?_⟩
    · -- Case `p₁ < i`
      intro hlt hEvenL hEvenR
      have hneI : p₁ ≠ i := by omega
      have hbI : bOpt ≠ some i := by
        cases hs with
        | stay _ => simp
        | right _ => intro h; injection h with h; omega
        | left _ => intro h; injection h with h; omega
      have hMR' : MatchesSuffix csR.1.1 (fun k hk => csR.2 ⟨k, hk⟩) idxR.1 (d'.crossList i) := by
        simpa [RunData.crossList, hbI] using hMR
      have hTi_eq : T₂ i = T₁ i := by
        cases hs with
        | stay _ => exact Function.update_of_ne (by omega) _ T₁
        | right _ => exact Function.update_of_ne (by omega) _ T₁
        | left _ => exact Function.update_of_ne (by omega) _ T₁
      by_cases hcrossL : p₂ = i
      · -- Crossed `(i - 1, i)` rightward into cell `i`
        cases i with
        | zero => omega
        | succ i₀ =>
          have hb_eq : bOpt = some i₀ := by
            cases hs with
            | stay _ => omega
            | right _ => congr; omega
            | left _ => omega
          have hMLcons : leftCrossList (RunData.stepOpt hs d') (i₀ + 1) =
              q₂ :: leftCrossList d' (i₀ + 1) := by
            simp [leftCrossList, RunData.crossList, hb_eq]
          rw [hMLcons] at hML
          obtain ⟨hkL, hq2, hML'⟩ := matchesSuffix_cons hML
          let idxL' : Fin (max M.crossBound 1 + 1) := ⟨idxL.1 + 1, by omega⟩
          have hOddL' : Odd idxL'.1 := hEvenL.add_one
          obtain ⟨_, hIn, _⟩ := ih rfl hc2 (idxL := idxL') (idxR := idxR) hML' hMR'
          obtain ⟨μ, c_end, hcells, hred, hmode, hL, hR⟩ := hIn hcrossL hOddL' hEvenR
          refine ⟨none :: μ, c_end, ?_, by simpa [RunData.wordsAtCell, hneI] using hred,
            hmode, hL, hR⟩
          have hstep : CellStep M csL csR (idxL, idxR, T₁ (i₀ + 1), .outsideLeft) none
              (idxL', idxR, T₁ (i₀ + 1), .inside q₂) := by
            rw [← hq2]
            exact CellStep.enterLeft hkL hEvenL rfl
          exact CellSteps.step hstep (hTi_eq ▸ hcells)
      · -- Stays `< i`
        have hp2_lt : p₂ < i := by
          cases hs with
          | stay _ => exact hlt
          | right _ => omega
          | left _ => omega
        have hML' : MatchesSuffix (leftLen csL) (leftState M.start csL) idxL.1
            (leftCrossList d' i) := by
          cases i with
          | zero => omega
          | succ i₀ =>
            have hb_ne : bOpt ≠ some i₀ := by
              cases hs with
              | stay _ => simp
              | right _ => intro h; injection h with h; omega
              | left _ => intro h; injection h with h; omega
            simpa [leftCrossList, RunData.crossList, hb_ne] using hML
        obtain ⟨hLt, _, _⟩ := ih rfl hc2 (idxL := idxL) (idxR := idxR) hML' hMR'
        obtain ⟨μ, c_end, hcells, hred, hmode, hL, hR⟩ := hLt hp2_lt hEvenL hEvenR
        exact ⟨μ, c_end, hTi_eq ▸ hcells, by simpa [RunData.wordsAtCell, hneI] using hred,
          hmode, hL, hR⟩
    · -- Case `p₁ = i`
      intro heq hOddL hEvenR
      cases hs with
      | @stay _ _ _ _ _ γ' htr =>
        subst heq
        have hML' : MatchesSuffix (leftLen csL) (leftState M.start csL) idxL.1
            (leftCrossList d' p₂) := by
          cases p₂ <;> simpa [leftCrossList, RunData.crossList] using hML
        have hMR' : MatchesSuffix csR.1.1 (fun k hk => csR.2 ⟨k, hk⟩) idxR.1
            (d'.crossList p₂) := by
          simpa [RunData.crossList] using hMR
        obtain ⟨_, hIn, _⟩ := ih rfl hc2 (idxL := idxL) (idxR := idxR) hML' hMR'
        obtain ⟨μ, c_end, hcells, hred, hmode, hL, hR⟩ := hIn rfl hOddL hEvenR
        refine ⟨aOpt :: μ, c_end, CellSteps.step (CellStep.stay htr) (by simpa using hcells),
          ?_, hmode, hL, hR⟩
        cases aOpt <;> simp [RunData.wordsAtCell, optList, hred]
      | @left _ _ _ _ _ γ' htr =>
        subst heq
        have hMLcons : leftCrossList (RunData.stepOpt (FinCrossNTM.Step.left htr) d') (p₂ + 1) =
            q₂ :: leftCrossList d' (p₂ + 1) := by
          simp [leftCrossList, RunData.crossList]
        rw [hMLcons] at hML
        obtain ⟨hkL, hq2, hML'⟩ := matchesSuffix_cons hML
        have hMR' : MatchesSuffix csR.1.1 (fun k hk => csR.2 ⟨k, hk⟩) idxR.1
            (d'.crossList (p₂ + 1)) := by
          have hne : some p₂ ≠ some (p₂ + 1) := by simp
          simpa [RunData.crossList, hne] using hMR
        let idxL' : Fin (max M.crossBound 1 + 1) := ⟨idxL.1 + 1, by omega⟩
        have hEvenL' : Even idxL'.1 := hOddL.add_one
        obtain ⟨hLt, _, _⟩ := ih rfl hc2 (idxL := idxL') (idxR := idxR) hML' hMR'
        obtain ⟨μ, c_end, hcells, hred, hmode, hL, hR⟩ := hLt (Nat.lt_succ_self p₂) hEvenL' hEvenR
        have hstep : CellStep M csL csR (idxL, idxR, T₁ (p₂ + 1), .inside q₁) aOpt
            (idxL', idxR, γ', .outsideLeft) :=
          CellStep.exitLeft hkL hOddL rfl (by rwa [hq2])
        refine ⟨aOpt :: μ, c_end, CellSteps.step hstep (by simpa using hcells), ?_, hmode, hL, hR⟩
        cases aOpt <;> simp [RunData.wordsAtCell, optList, hred]
      | @right _ _ _ _ _ γ' htr =>
        subst heq
        have hML' : MatchesSuffix (leftLen csL) (leftState M.start csL) idxL.1
            (leftCrossList d' p₁) := by
          cases p₁ with
          | zero => simpa [leftCrossList] using hML
          | succ p₀ =>
            have hne : some (p₀ + 1) ≠ some p₀ := by simp
            simpa [leftCrossList, RunData.crossList, hne] using hML
        have hMRcons : (RunData.stepOpt (FinCrossNTM.Step.right htr) d').crossList p₁ =
            q₂ :: d'.crossList p₁ := by simp [RunData.crossList]
        rw [hMRcons] at hMR
        obtain ⟨hk1, hq2, hMR'⟩ := matchesSuffix_cons hMR
        cases hrestR : d'.crossList p₁ with
        | nil =>
          rw [hrestR] at hMR'
          have hlast : idxR.1 + 1 = csR.1.1 := matchesSuffix_nil hMR'
          obtain ⟨hw_nil, hcl_nil⟩ := d'.no_return_right (Nat.lt_succ_self p₁) hrestR
          have hLnil : leftCrossList d' p₁ = [] := by
            cases p₁ with
            | zero => rfl
            | succ p₀ => exact hcl_nil p₀ (Nat.lt_succ_self p₀)
          rw [hLnil] at hML'
          have hLeq := matchesSuffix_nil hML'
          let idxR' : Fin (M.crossBound + 1) := ⟨idxR.1 + 1, by omega⟩
          have hstep : CellStep M csL csR (idxL, idxR, T₁ p₁, .inside q₁) aOpt
              (idxL, idxR', γ', .finished) :=
            CellStep.exitRightFinal hk1 hLeq hEvenR hlast rfl (by rwa [hq2])
          refine ⟨[aOpt], (idxL, idxR', γ', .finished),
            CellSteps.step hstep (CellSteps.refl _), ?_, Or.inr rfl, hLeq, hlast⟩
          cases aOpt <;> simp [RunData.wordsAtCell, optList, hw_nil]
        | cons q_ret rest =>
          rw [hrestR] at hMR'
          obtain ⟨hk2, hq_ret, _⟩ := matchesSuffix_cons hMR'
          let idxR1 : Fin (M.crossBound + 1) := ⟨idxR.1 + 1, by omega⟩
          have hOddR1 : Odd idxR1.1 := hEvenR.add_one
          have hMR1 : MatchesSuffix csR.1.1 (fun k hk => csR.2 ⟨k, hk⟩) idxR1.1
              (d'.crossList p₁) := by rwa [hrestR]
          obtain ⟨_, _, hGt⟩ := ih rfl hc2 (idxL := idxL) (idxR := idxR1) hML' hMR1
          obtain ⟨idxR2, hidxR2, μ, c_end, hcells, hred, hmode, hL, hR⟩ :=
            hGt (Nat.lt_succ_self p₁) hOddL hOddR1 q_ret rest hrestR
          have hstep : CellStep M csL csR (idxL, idxR, T₁ p₁, .inside q₁) aOpt
              (idxL, idxR2, γ', .inside q_ret) := by
            rw [← hq_ret]
            exact CellStep.bounceRight hk1 hk2 hEvenR (by simp [idxR1] at hidxR2; omega)
              (by rwa [hq2])
          refine ⟨aOpt :: μ, c_end, CellSteps.step hstep (by simpa using hcells), ?_,
            hmode, hL, hR⟩
          cases aOpt <;> simp [RunData.wordsAtCell, optList, hred]
    · -- Case `i < p₁`
      intro hgt hOddL hOddR q_ret rest hcl
      have hneI : p₁ ≠ i := by omega
      have hTi_eq : T₂ i = T₁ i := by
        cases hs with
        | stay _ => exact Function.update_of_ne (by omega) _ T₁
        | right _ => exact Function.update_of_ne (by omega) _ T₁
        | left _ => exact Function.update_of_ne (by omega) _ T₁
      have hML' : MatchesSuffix (leftLen csL) (leftState M.start csL) idxL.1
          (leftCrossList d' i) := by
        cases i with
        | zero => simpa [leftCrossList] using hML
        | succ i₀ =>
          have hne : bOpt ≠ some i₀ := by
            cases hs with
            | stay _ => simp
            | right _ => intro h; injection h with h; omega
            | left _ => intro h; injection h with h; omega
          simpa [leftCrossList, RunData.crossList, hne] using hML
      rw [hcl] at hMR
      obtain ⟨hk1, _, hMR_tail⟩ := matchesSuffix_cons hMR
      let idxR' : Fin (M.crossBound + 1) := ⟨idxR.1 + 1, by omega⟩
      have hEvenR' : Even idxR'.1 := hOddR.add_one
      by_cases hcrossR : p₂ = i
      · have hb_eq : bOpt = some i := by
          cases hs with
          | stay _ => omega
          | right _ => omega
          | left _ => congr
        have hcons : q₂ :: d'.crossList i = q_ret :: rest := by
          simpa [RunData.crossList, hb_eq] using hcl
        injection hcons with hq2 hrest
        subst hq2
        have hMR' : MatchesSuffix csR.1.1 (fun k hk => csR.2 ⟨k, hk⟩) idxR'.1
            (d'.crossList i) := by rwa [hrest]
        obtain ⟨_, hIn, _⟩ := ih rfl hc2 (idxL := idxL) (idxR := idxR') hML' hMR'
        obtain ⟨μ, c_end, hcells, hred, hmode, hL, hR⟩ := hIn hcrossR hOddL hEvenR'
        exact ⟨idxR', rfl, μ, c_end, hTi_eq ▸ hcells,
          by simpa [RunData.wordsAtCell, hneI] using hred, hmode, hL, hR⟩
      · have hp2_gt : i < p₂ := by
          cases hs with
          | stay _ => exact hgt
          | right _ => omega
          | left _ => omega
        have hb_ne : bOpt ≠ some i := by
          cases hs with
          | stay _ => simp
          | right _ => intro h; injection h with h; omega
          | left _ => intro h; injection h with h; omega
        have hcl' : d'.crossList i = q_ret :: rest := by
          simpa [RunData.crossList, hb_ne] using hcl
        have hMR' : MatchesSuffix csR.1.1 (fun k hk => csR.2 ⟨k, hk⟩) idxR.1
            (d'.crossList i) := by rwa [hcl']
        obtain ⟨_, _, hGt⟩ := ih rfl hc2 (idxL := idxL) (idxR := idxR) hML' hMR'
        obtain ⟨idxR2, hidxR2, μ, c_end, hcells, hred, hmode, hL, hR⟩ :=
          hGt hp2_gt hOddL hOddR q_ret rest hcl'
        exact ⟨idxR2, hidxR2, μ, c_end, hTi_eq ▸ hcells,
          by simpa [RunData.wordsAtCell, hneI] using hred, hmode, hL, hR⟩

private lemma mtr_trans {S L : Type} {lts : LTS S L} {s₁ s₂ s₃ : S} {μ₁ μ₂ : List L}
    (h₁ : lts.MTr s₁ μ₁ s₂) (h₂ : lts.MTr s₂ μ₂ s₃) : lts.MTr s₁ (μ₁ ++ μ₂) s₃ := by
  induction h₁ with
  | refl => exact h₂
  | stepL htr _ ih => exact LTS.MTr.stepL htr (ih h₂)

private lemma cellSteps_to_mtr {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {csL csR c₁ c₂ μ} (h : CellSteps M csL csR c₁ μ c₂) :
    (crossNFA M).MTr (.cell csL csR c₁.1 c₁.2.1 c₁.2.2.1 c₁.2.2.2) μ
      (.cell csL csR c₂.1 c₂.2.1 c₂.2.2.1 c₂.2.2.2) := by
  induction h with
  | refl _ => exact LTS.MTr.refl
  | step hs _ ih => exact LTS.MTr.stepL (CrossTr.localStep hs) ih

private def mkCrossSeq {Q : Type} {B : ℕ} (L : List Q) (hL : L.length ≤ B) : CrossSeq Q B :=
  ⟨⟨L.length, Nat.lt_succ_of_le hL⟩, fun j => L[j.1]'(j.2)⟩

private lemma matchesSuffix_mkCrossSeq {Q : Type} {B : ℕ} (L : List Q) (hL : L.length ≤ B) :
    MatchesSuffix (mkCrossSeq L hL).1.1 (fun k hk => (mkCrossSeq L hL).2 ⟨k, hk⟩) 0 L :=
  ⟨by simp [mkCrossSeq], fun j hj => by simp [mkCrossSeq]⟩

private lemma crossNFA_complete {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {w : List α}
    (hw : w ∈ M.lang) : ∃ w' ∈ Acceptor.language (crossNFA M), parikh w' = parikh w := by
  obtain ⟨q_acc, hacc, p_acc, T_acc, cr, hrun, hcr⟩ := FinCrossNTM.mem_lang.mp hw
  obtain ⟨d⟩ := runData_of_run hrun
  let R := d.maxPos
  let cs : ℕ → CrossSeq Q M.crossBound := fun b =>
    mkCrossSeq (d.crossList b) (by rw [d.length_crossList]; exact hcr b)
  have hcell : ∀ i ≤ R,
      let csL : Option (CrossSeq Q M.crossBound) := if i = 0 then none else some (cs (i - 1))
      ∃ μ c_end,
        CellSteps M csL (cs i)
          (⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, M.blank, .outsideLeft) μ c_end ∧
        μ.reduceOption = d.wordsAtCell i ∧
        (c_end.2.2.2 = .outsideLeft ∨ c_end.2.2.2 = .finished) ∧
        c_end.1.1 = leftLen csL ∧ c_end.2.1.1 = (cs i).1.1 := by
    intro i _
    cases i with
    | zero =>
      simp only [↓reduceIte]
      have hML : MatchesSuffix (leftLen (none : Option (CrossSeq Q M.crossBound)))
          (leftState M.start none) 1 (leftCrossList d 0) :=
        ⟨by simp [leftLen, leftCrossList], fun _ hj => by simp [leftCrossList] at hj⟩
      have hMR : MatchesSuffix (cs 0).1.1 (fun k hk => (cs 0).2 ⟨k, hk⟩) 0 (d.crossList 0) :=
        matchesSuffix_mkCrossSeq _ _
      obtain ⟨_, hIn, _⟩ := cellSteps_of_runData hacc (i := 0) (csL := none) (csR := cs 0)
        d (idxL := ⟨1, by omega⟩) (idxR := ⟨0, Nat.zero_lt_succ _⟩) hML hMR
      obtain ⟨μ, c_end, hcells, hred, hmode, hL, hR⟩ := hIn rfl ⟨0, rfl⟩ Even.zero
      have hEnter : CellStep M none (cs 0)
          (⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, M.blank, .outsideLeft) none
          (⟨1, by omega⟩, ⟨0, Nat.zero_lt_succ _⟩, M.blank, .inside M.start) :=
        CellStep.enterLeft (by simp [leftLen]) Even.zero rfl
      exact ⟨none :: μ, c_end, CellSteps.step hEnter hcells, hred, hmode, hL, hR⟩
    | succ i₀ =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hML : MatchesSuffix (leftLen (some (cs i₀))) (leftState M.start (some (cs i₀))) 0
          (leftCrossList d (i₀ + 1)) := by
        change MatchesSuffix (cs i₀).1.1 (fun k hk => (cs i₀).2 ⟨k, hk⟩) 0 (d.crossList i₀)
        exact matchesSuffix_mkCrossSeq _ _
      have hMR : MatchesSuffix (cs (i₀ + 1)).1.1 (fun k hk => (cs (i₀ + 1)).2 ⟨k, hk⟩) 0
          (d.crossList (i₀ + 1)) := matchesSuffix_mkCrossSeq _ _
      obtain ⟨hLt, _, _⟩ := cellSteps_of_runData hacc (i := i₀ + 1) (csL := some (cs i₀))
        (csR := cs (i₀ + 1)) d (idxL := ⟨0, Nat.zero_lt_succ _⟩)
        (idxR := ⟨0, Nat.zero_lt_succ _⟩) hML hMR
      exact hLt (Nat.zero_lt_succ i₀) Even.zero Even.zero
  have hchain : ∀ k ≤ R,
      let csL : Option (CrossSeq Q M.crossBound) := if k = 0 then none else some (cs (k - 1))
      ∃ μ, (crossNFA M).MTr
        (.cell csL (cs k) ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ M.blank .outsideLeft)
        μ .done ∧
        parikh μ.reduceOption =
          ∑ i ∈ Finset.Ico k (R + 1), parikh (d.wordsAtCell i) := by
    intro k hk
    induction m : R - k generalizing k with
    | zero =>
      have hkR : k = R := by omega
      subst hkR
      obtain ⟨μ, c_end, hcells, hred, hmode, hL, hR⟩ := hcell R le_rfl
      have h0 : (cs R).1.1 = 0 := by
        change (d.crossList R).length = 0
        rw [d.crossList_eq_nil_of_ge_maxPos le_rfl]; rfl
      have hm1 := cellSteps_to_mtr hcells
      have hm2 : (crossNFA M).MTr
          (.cell (if R = 0 then none else some (cs (R - 1))) (cs R)
            c_end.1 c_end.2.1 c_end.2.2.1 c_end.2.2.2) [none] .done :=
        LTS.MTr.stepL (CrossTr.finish hmode hL hR h0) LTS.MTr.refl
      refine ⟨μ ++ [none], mtr_trans hm1 hm2, ?_⟩
      rw [List.reduceOption_append, List.reduceOption_cons_of_none, List.reduceOption_nil,
        List.append_nil, hred, Nat.Ico_succ_singleton, Finset.sum_singleton]
    | succ m' ih =>
      have hk_lt : k < R := by omega
      obtain ⟨μ₁, c_end, hcells, hred, hmode, hL, hR⟩ := hcell k hk
      obtain ⟨μ₂, hm_rest, hpar_rest⟩ := ih (k + 1) (by omega) (by omega)
      have hcsL_next : (if k + 1 = 0 then none else some (cs (k + 1 - 1))) = some (cs k) := by
        simp
      rw [hcsL_next] at hm_rest
      have hm1 := cellSteps_to_mtr hcells
      have hm_step : (crossNFA M).MTr
          (.cell (if k = 0 then none else some (cs (k - 1))) (cs k)
            c_end.1 c_end.2.1 c_end.2.2.1 c_end.2.2.2) (none :: μ₂) .done :=
        LTS.MTr.stepL (CrossTr.nextCell hmode hL hR) hm_rest
      refine ⟨μ₁ ++ none :: μ₂, mtr_trans hm1 hm_step, ?_⟩
      rw [List.reduceOption_append, List.reduceOption_cons_of_none, parikh_append, hred, hpar_rest]
      exact (Finset.sum_eq_sum_Ico_succ_bot (by omega : k < R + 1)
        (f := fun i => parikh (d.wordsAtCell i))).symm
  obtain ⟨μ, hmtr, hpar⟩ := hchain 0 (Nat.zero_le R)
  simp only [↓reduceIte] at hmtr
  refine ⟨μ.reduceOption, ?_, ?_⟩
  · rw [εNA.FinAcc.mem_language_iff]
    exact ⟨_, ⟨cs 0, rfl⟩, .done, rfl, μ, rfl, hmtr⟩
  · rw [hpar, ← Finset.range_eq_Ico, d.sum_parikh_wordsAtCell le_rfl]

/-- Every language accepted by a finite-crossing NTM is semilinear (Harju–Ibarra–Karhumäki–Salomaa
2002, cited in `main.tex:460, 468`). -/
theorem isSemilinear_of_finCrossNTM {Q Γ α : Type} [Finite Q] [Finite Γ] [Finite α]
    (M : FinCrossNTM Q Γ α) : IsSemilinear M.lang := by
  have hreg : (Acceptor.language (crossNFA M)).IsRegular :=
    Cslib.Language.IsRegular.iff_epsilon_nfa.mpr
      ⟨CrossState Q Γ M.crossBound, inferInstance, crossNFA M, rfl⟩
  have hpeq : LetterEquivalent M.lang (Acceptor.language (crossNFA M)) := by
    rw [letterEquivalent_iff]
    ext v
    simp only [mem_parikhImage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨w', hw', hpar⟩ := crossNFA_complete hw
      exact ⟨w', hw', hpar⟩
    · rintro ⟨w', hw', rfl⟩
      obtain ⟨w, hw, hpar⟩ := crossNFA_sound hw'
      exact ⟨w, hw, hpar⟩
  exact isSemilinear_iff_exists_regular_letterEquivalent.mpr
    ⟨Acceptor.language (crossNFA M), hreg, hpeq⟩

/-- `finCrossNTMFamily` is a semilinear family of languages (cited in `main.tex:460, 468`). -/
theorem isSemilinearFamily_finCrossNTMFamily : IsSemilinearFamily finCrossNTMFamily := by
  rw [isSemilinearFamily_iff]
  intro α _ L hL
  rcases mem_finCrossNTMFamily_iff.mp hL with ⟨Q, Γ, _, _, M, rfl⟩
  exact isSemilinear_of_finCrossNTM M

end Semilinearity

end Papers.arxiv_2212_01301
