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

public import Papers.arxiv_2208_12543.XSLPMachineCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Push-Word Encoding, Domain Tuples, Universal Block Primitives, and `E`/`F` Relations

This module builds the core finite-arithmetic primitives and existential/acceptance correspondence
underlying **Claim `cl:generate-block`** and **Lemma `lem:regular-reduction`**
(`arXiv:2208.12543`, Section 4.1, lines 598–724):

1. **1-prefix binary push-word encoding (`encPushWord`, `decPush`, `pushLen`, `pushBit`,
   `pushAppend`)**: bijection between binary strings of length `≤ L` and `[1, 2 ^ (L + 1))`.
2. **Flat mixed-radix CSP domain tuples (`DomTuple`, `domCount`, `packDom`, `unpackDom`)**:
   7-tuples `(cfg, push, nE, nU, stackLen, alt, pol)` bijectively packed into `ℕ < domCount`.
3. **Dyadic-jump universal block scanner & guided sequence definitions**:
   `univLeafStep`, `univBranchLeaf`, `univScanStep`, `univScanRun`, `univBlockLeafCount`,
   `univBlockIthBranch`, `guidedStep`, `guidedEntry`.
4. **Nondeterministic-block relation `relE` and acceptance relation `relF`**:
   exact forward and backward correspondence with `ForallCompTree.collectFromExistBlock`,
   greedy chunk splitting (`ExistChainBounded.split_chunks`), and stack acceptance
   (`relF_chunks_iff`).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

public section

/-! ### Part 1: 1-Prefix Binary Push-Word Encoding -/

/-- Tail-recursive helper for 1-prefix binary encoding of a bit list. -/
@[expose] def encPushAux (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: bs => encPushAux (2 * acc + if b then 1 else 0) bs

/-- 1-prefix binary encoding of a bit list: `[] ↦ 1`, `bs ++ [b] ↦ 2 * encPushWord bs + b`. -/
@[expose] def encPushWord (bs : List Bool) : ℕ := encPushAux 1 bs

/-- Appends the optional bit encoded by `pushCode = symCode o` to a 1-prefix push word `p`. -/
@[expose] def pushAppend (p pushCode : ℕ) : ℕ :=
  if pushCode = 0 then p else if pushCode = 1 then 2 * p else 2 * p + 1

theorem pushAppend_eq (p pushCode : ℕ) :
    pushAppend p pushCode =
      (if pushCode = 0 then p else if pushCode = 1 then 2 * p else 2 * p + 1) := rfl

/-- Length of the bit list encoded by a 1-prefix code `p ≥ 1`. -/
@[expose] def pushLen (p : ℕ) : ℕ := Nat.log2 p

theorem pushLen_eq (p : ℕ) :
    pushLen p = (Nat.log2 p) := rfl

/-- `j`-th bit (0-indexed from the left / MSB) of a 1-prefix code `p ≥ 1`. -/
@[expose] def pushBit (p j : ℕ) : Bool :=
  ((p / 2 ^ (Nat.log2 p - 1 - j)) % 2) == 1

theorem pushBit_eq (p j : ℕ) :
    pushBit p j = (((p / 2 ^ (Nat.log2 p - 1 - j)) % 2) == 1) := rfl

/-- Decodes a 1-prefix code `p ≥ 1` back to its `List Bool`. -/
@[expose] def decPush (p : ℕ) : List Bool :=
  List.ofFn fun i : Fin (pushLen p) => pushBit p i.1

theorem decPush_eq (p : ℕ) :
    decPush p = (List.ofFn fun i : Fin (pushLen p) => pushBit p i.1) := rfl

theorem encPushAux_append (acc : ℕ) (xs ys : List Bool) :
    encPushAux acc (xs ++ ys) = encPushAux (encPushAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih _

theorem encPush_nil : encPushWord [] = 1 := rfl

theorem encPush_append_bit (bs : List Bool) (b : Bool) :
    encPushWord (bs ++ [b]) = 2 * encPushWord bs + if b then 1 else 0 := by
  unfold encPushWord; rw [encPushAux_append]; rfl

theorem encPush_append_option (bs : List Bool) (o : Option Bool) :
    encPushWord (bs ++ o.toList) = pushAppend (encPushWord bs) (symCode o) := by
  cases o with
  | none => simp [pushAppend, symCode_none]
  | some b =>
    cases b <;> simp [Option.toList, encPush_append_bit, pushAppend, symCode_false,
      symCode_true]

theorem encPush_bounds (bs : List Bool) :
    2 ^ bs.length ≤ encPushWord bs ∧ encPushWord bs < 2 ^ (bs.length + 1) := by
  induction bs using List.reverseRecOn with
  | nil => simp [encPushWord, encPushAux]
  | append_singleton bs b ih =>
    rw [encPush_append_bit, List.length_append, List.length_singleton]
    have h1 : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [pow_succ, mul_comm]
    have h2 : 2 ^ (bs.length + 1 + 1) = 2 * 2 ^ (bs.length + 1) := by rw [pow_succ, mul_comm]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem one_le_encPush (bs : List Bool) : 1 ≤ encPushWord bs :=
  (Nat.one_le_pow bs.length 2 (by norm_num)).trans (encPush_bounds bs).1

theorem encPush_lt_two_pow {bs : List Bool} {L : ℕ} (h : bs.length ≤ L) :
    encPushWord bs < 2 ^ (L + 1) :=
  (encPush_bounds bs).2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem pushLen_encPush (bs : List Bool) : pushLen (encPushWord bs) = bs.length := by
  unfold pushLen
  obtain ⟨hlo, hhi⟩ := encPush_bounds bs
  have hne : encPushWord bs ≠ 0 := by have := one_le_encPush bs; omega
  have hge : bs.length ≤ Nat.log2 (encPushWord bs) := (Nat.le_log2 hne).mpr hlo
  have hlt : Nat.log2 (encPushWord bs) < bs.length + 1 := (Nat.log2_lt hne).mpr hhi
  omega

theorem pushBit_encPush (bs : List Bool) {j : ℕ} (hj : j < bs.length) :
    pushBit (encPushWord bs) j = bs[j] := by
  induction bs using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton bs b ih =>
    unfold pushBit
    have hlog : Nat.log2 (encPushWord (bs ++ [b])) = bs.length + 1 := by
      have := pushLen_encPush (bs ++ [b])
      simpa [pushLen] using this
    rw [hlog, encPush_append_bit]
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · have hexp : bs.length + 1 - 1 - j = (bs.length - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv2 : (2 * encPushWord bs + if b then 1 else 0) / 2 = encPushWord bs := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]; omega
      rw [hdiv2]
      have hih := ih hlt
      unfold pushBit at hih
      have hlog' : Nat.log2 (encPushWord bs) = bs.length := pushLen_encPush bs
      rw [hlog'] at hih
      rw [hih, List.getElem_append_left hlt]
    · have hexp : bs.length + 1 - 1 - bs.length = 0 := by omega
      rw [hexp, pow_zero, Nat.div_one, List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      cases b <;> simp

theorem decPush_encPush (bs : List Bool) : decPush (encPushWord bs) = bs := by
  apply List.ext_getElem
  · simp [decPush, pushLen_encPush]
  · intro i h1 h2
    simp only [decPush, List.getElem_ofFn]
    exact pushBit_encPush bs h2

theorem decPush_length (p : ℕ) : (decPush p).length = pushLen p := by
  simp [decPush]

theorem encPush_decPush {p : ℕ} (hp : 1 ≤ p) : encPushWord (decPush p) = p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hp1 : p = 1
    · subst hp1; decide
    · have hp2 : 2 ≤ p := by omega
      have hhalf_ge : 1 ≤ p / 2 := by omega
      have hhalf_lt : p / 2 < p := Nat.div_lt_self (by omega) (by norm_num)
      have hlog : Nat.log2 p = Nat.log2 (p / 2) + 1 := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base]
        have : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) (by omega)
        omega
      have hdec : decPush p = decPush (p / 2) ++ [(p % 2) == 1] := by
        apply List.ext_getElem
        · simp [decPush, pushLen, hlog]
        · intro i h1 h2
          simp only [decPush, List.length_ofFn, pushLen, hlog] at h1
          simp only [decPush, List.getElem_ofFn]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | rfl
          · rw [List.getElem_append_left (by simp only [List.length_ofFn, pushLen]; exact hlt)]
            simp only [List.getElem_ofFn, pushBit, hlog]
            have hexp : Nat.log2 (p / 2) + 1 - 1 - i = (Nat.log2 (p / 2) - 1 - i) + 1 := by omega
            rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul]
          · rw [List.getElem_append_right (by simp only [List.length_ofFn, pushLen]; exact le_rfl)]
            simp only [List.length_ofFn, pushLen, Nat.sub_self, List.getElem_cons_zero,
              pushBit, hlog]
            have hexp : Nat.log2 (p / 2) + 1 - 1 - Nat.log2 (p / 2) = 0 := by omega
            rw [hexp, pow_zero, Nat.div_one]
      rw [hdec, encPush_append_bit, ih (p / 2) hhalf_lt hhalf_ge]
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

theorem pushLen_pushAppend {p : ℕ} (hp : 1 ≤ p) (o : Option Bool) :
    pushLen (pushAppend p (symCode o)) = pushLen p + o.toList.length := by
  rw [← encPush_decPush hp, ← encPush_append_option, pushLen_encPush, pushLen_encPush,
    List.length_append]

theorem decPush_pushAppend {p : ℕ} (hp : 1 ≤ p) (o : Option Bool) :
    decPush (pushAppend p (symCode o)) = decPush p ++ o.toList := by
  conv_lhs => rw [← encPush_decPush hp]
  rw [← encPush_append_option, decPush_encPush]

theorem one_le_pushAppend {p : ℕ} (hp : 1 ≤ p) (pc : ℕ) : 1 ≤ pushAppend p pc := by
  unfold pushAppend; split_ifs <;> omega

theorem pushLen_lt_of_lt_two_pow {p L : ℕ} (hp : 1 ≤ p) (hlt : p < 2 ^ (L + 1)) :
    pushLen p ≤ L := by
  unfold pushLen
  have hlt' : Nat.log2 p < L + 1 := (Nat.log2_lt (by omega)).mpr hlt
  omega

/-! ### Part 2: Flat Mixed-Radix Domain Tuples (`DomTuple`) -/

/-- Domain tuple `(cfg, push, nE, nU, stackLen, alt, pol)` attached to each vertex of the
subdivided elimination tree in Lemma `lem:regular-reduction`. -/
@[ext]
structure DomTuple where
  /-- Compact stackless configuration code `< cfgCount Q k n S`. -/
  cfg : ℕ
  /-- 1-prefix binary code of the chunk pushed on the incoming segment
  (`1 ≤ push < 2 ^ (L + 1)`). -/
  push : ℕ
  /-- Cumulative existential steps used so far (`≤ A_bd`). -/
  nE : ℕ
  /-- Cumulative universal steps used so far (`≤ B_bd`). -/
  nU : ℕ
  /-- Cumulative stack length so far (`≤ A_bd`). -/
  stackLen : ℕ
  /-- Cumulative alternation count so far (`≤ Alt_bd`). -/
  alt : ℕ
  /-- Last branching polarity (`0 = none`, `1 = some false`, `2 = some true`). -/
  pol : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Converts polarity code (`0 = none, 1 = some false, 2 = some true`) to `Option Bool`. -/
@[expose] def domPolToOption : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

theorem domPolToOption_zero : domPolToOption 0 = none := rfl
theorem domPolToOption_one : domPolToOption 1 = some false := rfl
theorem domPolToOption_succ_succ (n : ℕ) : domPolToOption (n + 2) = some true := rfl

/-- Total cardinality of the mixed-radix domain `D` for dimensions `(Ncfg, L, A, B, Alt)`. -/
@[expose] def domCount (Ncfg L A B Alt : ℕ) : ℕ :=
  Ncfg * 2 ^ (L + 1) * (A + 1) * (B + 1) * (A + 1) * (Alt + 1) * 3

/-- Valid range predicate for a `DomTuple` within dimensions `(Ncfg, L, A, B, Alt)`. -/
@[expose] def DomTuple.InRange (Ncfg L A B Alt : ℕ) (q : DomTuple) : Prop :=
  q.cfg < Ncfg ∧ q.push < 2 ^ (L + 1) ∧ q.nE ≤ A ∧ q.nU ≤ B ∧ q.stackLen ≤ A ∧
    q.alt ≤ Alt ∧ q.pol < 3

/-- Valid domain membership predicate (adding `1 ≤ push` and `pushLen push ≤ stackLen`). -/
@[expose] def DomTuple.IsValid (Ncfg L A B Alt : ℕ) (q : DomTuple) : Prop :=
  q.InRange Ncfg L A B Alt ∧ 1 ≤ q.push ∧ pushLen q.push ≤ q.stackLen

/-- Packs a `DomTuple` into `ℕ < domCount Ncfg L A B Alt` in mixed radix. -/
@[expose] def packDom (Ncfg L A B Alt : ℕ) (q : DomTuple) : ℕ :=
  let P := 2 ^ (L + 1)
  q.cfg + Ncfg * (q.push + P * (q.nE + (A + 1) * (q.nU + (B + 1) *
    (q.stackLen + (A + 1) * (q.alt + (Alt + 1) * q.pol)))))

/-- Unpacks a natural number `code < domCount Ncfg L A B Alt` to a `DomTuple`. -/
@[expose] def unpackDom (Ncfg L A B Alt code : ℕ) : DomTuple :=
  let P := 2 ^ (L + 1); let cfg := code % Ncfg; let r1 := code / Ncfg
  let push := r1 % P; let r2 := r1 / P; let nE := r2 % (A + 1); let r3 := r2 / (A + 1)
  let nU := r3 % (B + 1); let r4 := r3 / (B + 1); let stackLen := r4 % (A + 1)
  let r5 := r4 / (A + 1); let alt := r5 % (Alt + 1); let pol := r5 / (Alt + 1)
  { cfg, push, nE, nU, stackLen, alt, pol }

theorem packDom_lt {Ncfg L A B Alt : ℕ} {q : DomTuple} (h : q.InRange Ncfg L A B Alt) :
    packDom Ncfg L A B Alt q < domCount Ncfg L A B Alt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold packDom domCount; set P := 2 ^ (L + 1)
  have s1 : q.alt + (Alt + 1) * q.pol < (Alt + 1) * 3 := by nlinarith
  have s2 : q.stackLen + (A + 1) * (q.alt + (Alt + 1) * q.pol) < (A + 1) * ((Alt + 1) * 3) := by
    nlinarith
  have s3 : q.nU + (B + 1) * (q.stackLen + (A + 1) * (q.alt + (Alt + 1) * q.pol)) <
      (B + 1) * ((A + 1) * ((Alt + 1) * 3)) := by nlinarith
  have s4 : q.nE + (A + 1) * (q.nU + (B + 1) * (q.stackLen + (A + 1) *
      (q.alt + (Alt + 1) * q.pol))) < (A + 1) * ((B + 1) * ((A + 1) * ((Alt + 1) * 3))) := by
    nlinarith
  have s5 : q.push + P * (q.nE + (A + 1) * (q.nU + (B + 1) * (q.stackLen + (A + 1) *
      (q.alt + (Alt + 1) * q.pol)))) <
      P * ((A + 1) * ((B + 1) * ((A + 1) * ((Alt + 1) * 3)))) := by nlinarith
  have s6 : q.cfg + Ncfg * (q.push + P * (q.nE + (A + 1) * (q.nU + (B + 1) *
      (q.stackLen + (A + 1) * (q.alt + (Alt + 1) * q.pol))))) <
      Ncfg * (P * ((A + 1) * ((B + 1) * ((A + 1) * ((Alt + 1) * 3))))) := by nlinarith
  calc _ < Ncfg * (P * ((A + 1) * ((B + 1) * ((A + 1) * ((Alt + 1) * 3))))) := s6
    _ = Ncfg * P * (A + 1) * (B + 1) * (A + 1) * (Alt + 1) * 3 := by ring

theorem unpackDom_packDom {Ncfg L A B Alt : ℕ} {q : DomTuple} (h : q.InRange Ncfg L A B Alt) :
    unpackDom Ncfg L A B Alt (packDom Ncfg L A B Alt q) = q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hN : 0 < Ncfg := by omega
  have hP : 0 < 2 ^ (L + 1) := Nat.two_pow_pos (L + 1)
  have hE : q.nE < A + 1 := by omega
  have hU : q.nU < B + 1 := by omega
  have hS : q.stackLen < A + 1 := by omega
  have hAl : q.alt < Alt + 1 := by omega
  unfold unpackDom packDom; dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _ hN,
    Nat.div_eq_of_lt h1, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2,
    Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt h2, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hE, Nat.add_mul_div_left _ _ (Nat.succ_pos A), Nat.div_eq_of_lt hE, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hU, Nat.add_mul_div_left _ _ (Nat.succ_pos B),
    Nat.div_eq_of_lt hU, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hS,
    Nat.add_mul_div_left _ _ (Nat.succ_pos A), Nat.div_eq_of_lt hS, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hAl, Nat.add_mul_div_left _ _ (Nat.succ_pos Alt),
    Nat.div_eq_of_lt hAl, zero_add]

theorem packDom_unpackDom {Ncfg L A B Alt code : ℕ} :
    packDom Ncfg L A B Alt (unpackDom Ncfg L A B Alt code) = code := by
  unfold packDom unpackDom; dsimp only
  rw [Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div,
    Nat.mod_add_div]

theorem unpackDom_inRange {Ncfg L A B Alt code : ℕ} (hN : 0 < Ncfg)
    (hcode : code < domCount Ncfg L A B Alt) :
    (unpackDom Ncfg L A B Alt code).InRange Ncfg L A B Alt := by
  have hP : 0 < 2 ^ (L + 1) := Nat.two_pow_pos (L + 1)
  unfold unpackDom DomTuple.InRange
  dsimp only
  refine ⟨Nat.mod_lt _ hN, Nat.mod_lt _ hP, Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos A)),
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos B)),
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos A)),
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos Alt)), ?_⟩
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc code < domCount Ncfg L A B Alt := hcode
    _ = _ := by unfold domCount; ring

/-! ### Part 3: Universal Block Dyadic-Jump Scanner & Guided Sequence Definitions -/

/-- Single step of a universal-block branch simulation starting from a stackless configuration
along branch bits `r` (MSB-first among `B` bits). State is `(cfg, detCnt, uCnt, done, ok)`. -/
@[expose] noncomputable def univLeafStep {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg r : ℕ)
    (s : ℕ × (ℕ × (ℕ × (Bool × Bool)))) : ℕ × (ℕ × (ℕ × (Bool × Bool))) :=
  let cfg := s.1; let detCnt := s.2.1; let uCnt := s.2.2.1
  let done := s.2.2.2.1; let ok := s.2.2.2.2
  if !ok || done then s
  else
    let kd := compactStateKind M cfg
    if kd = 0 ∨ kd = 2 then (cfg, (detCnt, (uCnt, (true, true))))
    else if kd = 1 then
      if detCnt + 1 < Ncfg then
        match compactStep M input S cfg false with
        | some (cfg', _) => (cfg', (detCnt + 1, (uCnt, (false, true))))
        | none => (cfg, (detCnt, (uCnt, (false, false))))
      else (cfg, (detCnt, (uCnt, (false, false))))
    else
      if uCnt < B then
        let bit : Bool := ((r / 2 ^ (B - 1 - uCnt)) % 2) == 1
        match compactStep M input S cfg bit with
        | some (cfg', _) => (cfg', (0, (uCnt + 1, (false, true))))
        | none => (cfg, (detCnt, (uCnt, (false, false))))
      else (cfg, (detCnt, (uCnt, (false, false))))

theorem univLeafStep_eq {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg r : ℕ)
    (s : ℕ × (ℕ × (ℕ × (Bool × Bool)))) :
    univLeafStep M input S B Ncfg r s =
      (let cfg := s.1; let detCnt := s.2.1; let uCnt := s.2.2.1
       let done := s.2.2.2.1; let ok := s.2.2.2.2
       if !ok || done then s
       else
         let kd := compactStateKind M cfg
         if kd = 0 ∨ kd = 2 then (cfg, (detCnt, (uCnt, (true, true))))
         else if kd = 1 then
           if detCnt + 1 < Ncfg then
             match compactStep M input S cfg false with
             | some (cfg', _) => (cfg', (detCnt + 1, (uCnt, (false, true))))
             | none => (cfg, (detCnt, (uCnt, (false, false))))
           else (cfg, (detCnt, (uCnt, (false, false))))
         else if uCnt < B then
           let bit : Bool := ((r / 2 ^ (B - 1 - uCnt)) % 2) == 1
           match compactStep M input S cfg bit with
           | some (cfg', _) => (cfg', (0, (uCnt + 1, (false, true))))
           | none => (cfg, (detCnt, (uCnt, (false, false))))
         else (cfg, (detCnt, (uCnt, (false, false))))) := rfl

/-- Runs branch `r` of the universal block `U(c₀)` within space `S` and universal-step budget `B`,
returning `some (leafCfg, uCnt)` iff it reaches a final or existential configuration cleanly. -/
@[expose] noncomputable def univBranchLeaf {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ r : ℕ) : Option (ℕ × ℕ) :=
  let res := (univLeafStep M input S B Ncfg r)^[(B + 1) * Ncfg] (c₀, (0, (0, (false, true))))
  if res.2.2.2.1 && res.2.2.2.2 then some (res.1, res.2.2.1) else none

theorem univBranchLeaf_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (input : List Bool) (S B Ncfg c₀ r : ℕ) :
    univBranchLeaf M input S B Ncfg c₀ r = (
  let res := (univLeafStep M input S B Ncfg r)^[(B + 1) * Ncfg] (c₀, (0, (0, (false, true))))
  if res.2.2.2.1 && res.2.2.2.2 then some (res.1, res.2.2.1) else none
    ) := rfl

/-- Single dyadic-jump step scanning the leaves of `U(c₀)` in left-to-right order.
State is `(r, leafCnt, ok)`. Stops (`none`) when `!ok ∨ r ≥ 2 ^ B`. -/
@[expose] noncomputable def univScanStep {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ)
    (s : ℕ × (ℕ × Bool)) : Option (ℕ × (ℕ × Bool)) :=
  let r := s.1; let cnt := s.2.1; let ok := s.2.2
  if !ok || decide (2 ^ B ≤ r) then none
  else
    match univBranchLeaf M input S B Ncfg c₀ r with
    | none => some (r, (cnt, false))
    | some (_, uCnt) => some (r + 2 ^ (B - uCnt), (cnt + 1, true))

theorem univScanStep_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (input : List Bool) (S B Ncfg c₀ : ℕ) (s : ℕ × (ℕ × Bool)) :
    univScanStep M input S B Ncfg c₀ s = (
  let r := s.1; let cnt := s.2.1; let ok := s.2.2
  if !ok || decide (2 ^ B ≤ r) then none
  else
    match univBranchLeaf M input S B Ncfg c₀ r with
    | none => some (r, (cnt, false))
    | some (_, uCnt) => some (r + 2 ^ (B - uCnt), (cnt + 1, true))
    ) := rfl

/-- Runs the dyadic-jump scanner for `steps` steps from `(r, cnt, ok)`. -/
@[expose] noncomputable def univScanRun {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ) :
    ℕ → ℕ × (ℕ × Bool) → ℕ × (ℕ × Bool)
  | 0, s => s
  | n + 1, s =>
    match univScanStep M input S B Ncfg c₀ s with
    | none => s
    | some s' => univScanRun M input S B Ncfg c₀ n s'

theorem univScanRun_zero {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ) (s : ℕ × (ℕ × Bool)) :
    univScanRun M input S B Ncfg c₀ 0 s = s := rfl
theorem univScanRun_succ {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ n : ℕ) (s : ℕ × (ℕ × Bool)) :
    univScanRun M input S B Ncfg c₀ (n + 1) s =
      match univScanStep M input S B Ncfg c₀ s with
      | none => s | some s' => univScanRun M input S B Ncfg c₀ n s' := rfl

/-- Number of leaves of the universal block `U(c₀)` within space `S` and budget `B`, returning
`none` if any branch exceeds space `S`, exceeds `B` universal steps, or loops deterministically. -/
@[expose] noncomputable def univBlockLeafCount {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ : ℕ) : Option ℕ :=
  let res := univScanRun M input S B Ncfg c₀ (2 ^ B + 1) (0, (0, true))
  if res.2.2 && decide (res.1 = 2 ^ B) then some res.2.1 else none

theorem univBlockLeafCount_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (input : List Bool) (S B Ncfg c₀ : ℕ) :
    univBlockLeafCount M input S B Ncfg c₀ = (
  let res := univScanRun M input S B Ncfg c₀ (2 ^ B + 1) (0, (0, true))
  if res.2.2 && decide (res.1 = 2 ^ B) then some res.2.1 else none
    ) := rfl

/-- Returns the canonical dyadic branch index `r < 2 ^ B` of the `i`-th leaf (0-indexed) of
`U(c₀)`, or `none` if `U(c₀)` is invalid or has `≤ i` leaves. -/
@[expose] noncomputable def univBlockIthBranch {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg c₀ i : ℕ) : Option ℕ :=
  let res := univScanRun M input S B Ncfg c₀ i (0, (0, true))
  if res.2.2 && decide (res.1 < 2 ^ B) && decide (res.2.1 = i) then some res.1 else none

theorem univBlockIthBranch_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (input : List Bool) (S B Ncfg c₀ i : ℕ) :
    univBlockIthBranch M input S B Ncfg c₀ i = (
  let res := univScanRun M input S B Ncfg c₀ i (0, (0, true))
  if res.2.2 && decide (res.1 < 2 ^ B) && decide (res.2.1 = i) then some res.1 else none
    ) := rfl

/-- State of the single-pass `(q, i)`-guided branch simulator:
`((cfg, detCnt, uCnt, totPush, alt, pol), (snapCfg, snapPush, snapNU, snapD, snapAlt, snapPol),
  (done, ok))`. -/
abbrev GuidedState : Type :=
  (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) ×
  ((ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) × (Bool × Bool))

/-- Single step of the `(q, i)`-guided forward pass extracting chunk `j` (`1 ≤ j ≤ K`). -/
@[expose] noncomputable def guidedStep {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg L j nU0 d0 r : ℕ)
    (s : GuidedState) : GuidedState :=
  let cur := s.1
  let snap := s.2.1
  let done := s.2.2.1; let ok := s.2.2.2
  let cfg := cur.1; let detCnt := cur.2.1; let uCnt := cur.2.2.1
  let totPush := cur.2.2.2.1; let alt := cur.2.2.2.2.1; let pol := cur.2.2.2.2.2
  if !ok || done then s
  else
    let kd := compactStateKind M cfg
    if kd = 0 ∨ kd = 2 then (cur, (snap, (true, true)))
    else if kd = 1 then
      if detCnt + 1 < Ncfg then
        match compactStep M input S cfg false with
        | some (cfg', pc) =>
          let totPush' := totPush + if pc = 0 then 0 else 1
          let snap' :=
            if totPush' ≤ j * L then
              let sp' := if pc ≠ 0 ∧ (j - 1) * L < totPush'
                then pushAppend snap.2.1 pc else snap.2.1
              (cfg', (sp', (nU0 + uCnt, (d0 + totPush', (alt, pol)))))
            else snap
          ((cfg', (detCnt + 1, (uCnt, (totPush', (alt, pol))))), (snap', (false, true)))
        | none => (cur, (snap, (false, false)))
      else (cur, (snap, (false, false)))
    else
      if uCnt < B then
        let bit : Bool := ((r / 2 ^ (B - 1 - uCnt)) % 2) == 1
        match compactStep M input S cfg bit with
        | some (cfg', pc) =>
          let totPush' := totPush + if pc = 0 then 0 else 1
          let uCnt' := uCnt + 1
          let alt' := alt + if pol = 2 then 0 else 1
          let pol' := 2
          let snap' :=
            if totPush' ≤ j * L then
              let sp' := if pc ≠ 0 ∧ (j - 1) * L < totPush'
                then pushAppend snap.2.1 pc else snap.2.1
              (cfg', (sp', (nU0 + uCnt', (d0 + totPush', (alt', pol')))))
            else snap
          ((cfg', (0, (uCnt', (totPush', (alt', pol'))))), (snap', (false, true)))
        | none => (cur, (snap, (false, false)))
      else (cur, (snap, (false, false)))

theorem guidedStep_eq {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg L j nU0 d0 r : ℕ) (s : GuidedState) :
    guidedStep M input S B Ncfg L j nU0 d0 r s =
      (let cur := s.1; let snap := s.2.1; let done := s.2.2.1; let ok := s.2.2.2
       let cfg := cur.1; let detCnt := cur.2.1; let uCnt := cur.2.2.1
       let totPush := cur.2.2.2.1; let alt := cur.2.2.2.2.1; let pol := cur.2.2.2.2.2
       if !ok || done then s
       else
         let kd := compactStateKind M cfg
         if kd = 0 ∨ kd = 2 then (cur, (snap, (true, true)))
         else if kd = 1 then
           if detCnt + 1 < Ncfg then
             match compactStep M input S cfg false with
             | some (cfg', pc) =>
               let totPush' := totPush + if pc = 0 then 0 else 1
               let snap' := if totPush' ≤ j * L then
                 let sp' := if pc ≠ 0 ∧ (j - 1) * L < totPush'
                   then pushAppend snap.2.1 pc else snap.2.1
                 (cfg', (sp', (nU0 + uCnt, (d0 + totPush', (alt, pol))))) else snap
               ((cfg', (detCnt + 1, (uCnt, (totPush', (alt, pol))))), (snap', (false, true)))
             | none => (cur, (snap, (false, false)))
           else (cur, (snap, (false, false)))
         else if uCnt < B then
           let bit : Bool := ((r / 2 ^ (B - 1 - uCnt)) % 2) == 1
           match compactStep M input S cfg bit with
           | some (cfg', pc) =>
             let totPush' := totPush + if pc = 0 then 0 else 1; let uCnt' := uCnt + 1
             let alt' := alt + if pol = 2 then 0 else 1; let pol' := 2
             let snap' := if totPush' ≤ j * L then
               let sp' := if pc ≠ 0 ∧ (j - 1) * L < totPush'
                 then pushAppend snap.2.1 pc else snap.2.1
               (cfg', (sp', (nU0 + uCnt', (d0 + totPush', (alt', pol'))))) else snap
             ((cfg', (0, (uCnt', (totPush', (alt', pol'))))), (snap', (false, true)))
           | none => (cur, (snap, (false, false)))
         else (cur, (snap, (false, false)))) := rfl

/-- Computes the `j`-th entry (`1 ≤ j ≤ K`) of the `(q, i)`-guided sequence along the `i`-th
branch of `U(q.cfg)`. Returns `none` if `i` is out of range or any resource bound is violated. -/
@[expose] noncomputable def guidedEntry {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg L A Alt : ℕ)
    (q : DomTuple) (i j : ℕ) : Option DomTuple :=
  match univBlockIthBranch M input S B Ncfg q.cfg i with
  | none => none
  | some r =>
    let init : GuidedState :=
      ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
       ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))
    let res := (guidedStep M input S B Ncfg L j q.nU q.stackLen r)^[(B + 1) * Ncfg] init
    let cur := res.1; let snap := res.2.1; let done := res.2.2.1; let ok := res.2.2.2
    let totPush := cur.2.2.2.1; let uCnt := cur.2.2.1; let altEnd := cur.2.2.2.2.1
    if ok && done && decide (q.nU + uCnt ≤ B) && decide (q.stackLen + totPush ≤ A) &&
        decide (altEnd ≤ Alt) then
      some ⟨snap.1, snap.2.1, q.nE, snap.2.2.1, snap.2.2.2.1, snap.2.2.2.2.1, snap.2.2.2.2.2⟩
    else none

theorem guidedEntry_eq {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg L A Alt : ℕ)
    (q : DomTuple) (i j : ℕ) :
    guidedEntry M input S B Ncfg L A Alt q i j =
      (match univBlockIthBranch M input S B Ncfg q.cfg i with
       | none => none
       | some r =>
         let init : GuidedState :=
           ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
            ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))
         let res := (guidedStep M input S B Ncfg L j q.nU q.stackLen r)^[(B + 1) * Ncfg] init
         let cur := res.1; let snap := res.2.1; let done := res.2.2.1; let ok := res.2.2.2
         let totPush := cur.2.2.2.1; let uCnt := cur.2.2.1; let altEnd := cur.2.2.2.2.1
         if ok && done && decide (q.nU + uCnt ≤ B) && decide (q.stackLen + totPush ≤ A) &&
             decide (altEnd ≤ Alt) then
           some ⟨snap.1, snap.2.1, q.nE, snap.2.2.1, snap.2.2.2.1, snap.2.2.2.2.1, snap.2.2.2.2.2⟩
         else none) := rfl

/-- State of a single nondeterministic-block branch check:
`(cfg, push, eCnt, alt, pol, detCnt, found, alive)`. -/
abbrev ExistBranchState : Type :=
  ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (Bool × Bool))))))

/-- Single step checking whether nondeterministic choices `r` (`a` bits) lead from `q` to `q'`
using only `.det` and `.exist` steps before reaching `q'`, pushing `q'.push` (length `≤ L`). -/
@[expose] noncomputable def existBranchStep {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S Ncfg L : ℕ) (q' : DomTuple) (a r : ℕ)
    (s : ExistBranchState) : ExistBranchState :=
  let cfg := s.1; let push := s.2.1; let eCnt := s.2.2.1
  let alt := s.2.2.2.1; let pol := s.2.2.2.2.1; let detCnt := s.2.2.2.2.2.1
  let found := s.2.2.2.2.2.2.1; let alive := s.2.2.2.2.2.2.2
  if found || !alive then s
  else if cfg = q'.cfg ∧ eCnt = a ∧ push = q'.push ∧ alt = q'.alt ∧ pol = q'.pol then
    (cfg, (push, (eCnt, (alt, (pol, (detCnt, (true, true)))))))
  else
    let kd := compactStateKind M cfg
    if kd = 1 then
      if detCnt + 1 < Ncfg then
        match compactStep M input S cfg false with
        | some (cfg', pc) =>
          if pc ≠ 0 ∧ L ≤ pushLen push then
            (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
          else
            (cfg', (pushAppend push pc, (eCnt, (alt, (pol, (detCnt + 1, (false, true)))))))
        | none => (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
      else (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
    else if kd = 2 then
      if eCnt < a then
        let bit : Bool := ((r / 2 ^ (a - 1 - eCnt)) % 2) == 1
        match compactStep M input S cfg bit with
        | some (cfg', pc) =>
          if pc ≠ 0 ∧ L ≤ pushLen push then
            (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
          else
            let alt' := alt + if pol = 1 then 0 else 1
            (cfg', (pushAppend push pc, (eCnt + 1, (alt', (1, (0, (false, true)))))))
        | none => (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
      else (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
    else (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))

theorem existBranchStep_eq {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S Ncfg L : ℕ) (q' : DomTuple) (a r : ℕ)
    (s : ExistBranchState) :
    existBranchStep M input S Ncfg L q' a r s =
      (let cfg := s.1; let push := s.2.1; let eCnt := s.2.2.1
       let alt := s.2.2.2.1; let pol := s.2.2.2.2.1; let detCnt := s.2.2.2.2.2.1
       let found := s.2.2.2.2.2.2.1; let alive := s.2.2.2.2.2.2.2
       if found || !alive then s
       else if cfg = q'.cfg ∧ eCnt = a ∧ push = q'.push ∧ alt = q'.alt ∧ pol = q'.pol then
         (cfg, (push, (eCnt, (alt, (pol, (detCnt, (true, true)))))))
       else
         let kd := compactStateKind M cfg
         if kd = 1 then
           if detCnt + 1 < Ncfg then
             match compactStep M input S cfg false with
             | some (cfg', pc) =>
               if pc ≠ 0 ∧ L ≤ pushLen push then
                 (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
               else (cfg', (pushAppend push pc, (eCnt, (alt, (pol, (detCnt + 1, (false, true)))))))
             | none => (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
           else (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
         else if kd = 2 then
           if eCnt < a then
             let bit : Bool := ((r / 2 ^ (a - 1 - eCnt)) % 2) == 1
             match compactStep M input S cfg bit with
             | some (cfg', pc) =>
               if pc ≠ 0 ∧ L ≤ pushLen push then
                 (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
               else
                 let alt' := alt + if pol = 1 then 0 else 1
                 (cfg', (pushAppend push pc, (eCnt + 1, (alt', (1, (0, (false, true)))))))
             | none => (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
           else (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))
         else (cfg, (push, (eCnt, (alt, (pol, (detCnt, (false, false)))))))) := rfl

/-- Checks whether the fixed existential choice string `r < 2 ^ a` witnesses `relE q q'`. -/
@[expose] noncomputable def existBranchCheck {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S Ncfg L : ℕ) (q q' : DomTuple) (a r : ℕ) : Bool :=
  let init : ExistBranchState := (q.cfg, (1, (0, (q.alt, (q.pol, (0, (false, true)))))))
  ((existBranchStep M input S Ncfg L q' a r)^[(a + 1) * Ncfg + 1] init).2.2.2.2.2.2.1

/-- Nondeterministic-block relation `E ⊆ D × D` (`arXiv:2208.12543`, lines 702–708). -/
@[expose] noncomputable def relE {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S Ncfg L A B Alt : ℕ)
    (q q' : DomTuple) : Bool :=
  let a := q'.nE - q.nE
  if q.nE ≤ q'.nE ∧ a ≤ L ∧ q'.nU = q.nU ∧ 1 ≤ q'.push ∧ pushLen q'.push ≤ L ∧
      q'.stackLen = q.stackLen + pushLen q'.push ∧
      q'.nE ≤ A ∧ q'.nU ≤ B ∧ q'.stackLen ≤ A ∧ q'.alt ≤ Alt ∧ q'.pol < 3 then
    (List.range (2 ^ a)).any fun r => existBranchCheck M input S Ncfg L q q' a r
  else false

theorem relE_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State) (input : List Bool)
    (S Ncfg L A B Alt : ℕ) (q q' : DomTuple) :
    relE M input S Ncfg L A B Alt q q' = (
  let a := q'.nE - q.nE
  if q.nE ≤ q'.nE ∧ a ≤ L ∧ q'.nU = q.nU ∧ 1 ≤ q'.push ∧ pushLen q'.push ≤ L ∧
      q'.stackLen = q.stackLen + pushLen q'.push ∧
      q'.nE ≤ A ∧ q'.nU ≤ B ∧ q'.stackLen ≤ A ∧ q'.alt ≤ Alt ∧ q'.pol < 3 then
    (List.range (2 ^ a)).any fun r => existBranchCheck M input S Ncfg L q q' a r
  else false
    ) := rfl

/-- Acceptance relation `F ⊆ D × D` (`arXiv:2208.12543`, lines 713–718): checks that if the
0-based stack index `p = compactFinalIndex Q n S ql.cfg` falls in `qw`'s pushed interval
`[qw.stackLen - |qw.push|, qw.stackLen)`, then the corresponding bit of `qw.push` is `true`. -/
@[expose] def relF (Q n S : ℕ) (qw ql : DomTuple) : Bool :=
  let p := compactFinalIndex Q n S ql.cfg
  let len := pushLen qw.push
  if qw.stackLen - len ≤ p ∧ p < qw.stackLen then
    pushBit qw.push (p - (qw.stackLen - len))
  else true

theorem relF_eq (Q n S : ℕ) (qw ql : DomTuple) :
    relF Q n S qw ql = (
  let p := compactFinalIndex Q n S ql.cfg
  let len := pushLen qw.push
  if qw.stackLen - len ≤ p ∧ p < qw.stackLen then
    pushBit qw.push (p - (qw.stackLen - len))
  else true
    ) := rfl

/-! ### Part 4: Stack Chunk Acceptance (`relF_chunks_iff`) -/

/-- Exact equivalence for `relF`: if `p < (pre ++ chunks.flatten).length`, then bit `p` of
`pre ++ chunks.flatten` is `true` iff it holds in `pre` (when `p < pre.length`) and in every chunk
whose cumulative interval `[d_end - ch.length, d_end)` contains `p`. -/
theorem relF_chunks_iff (p : ℕ) :
    ∀ (pre : List Bool) (chunks : List (List Bool)),
      p < (pre ++ chunks.flatten).length →
      ((pre ++ chunks.flatten).getD p false = true ↔
        (p < pre.length → pre.getD p false = true) ∧
        ∀ idx (hi : idx < chunks.length),
          let d_end := pre.length + (chunks.take (idx + 1)).flatten.length
          let ch := chunks[idx]
          d_end - ch.length ≤ p → p < d_end → ch[p - (d_end - ch.length)]? = some true) := by
  intro pre chunks
  induction chunks generalizing pre with
  | nil =>
    intro hp
    simp only [List.flatten_nil, List.append_nil, List.length_nil] at hp ⊢
    constructor
    · intro h; exact ⟨fun _ => h, fun _ hi => by omega⟩
    · intro ⟨h, _⟩; exact h hp
  | cons ch rest ih =>
    intro hp
    have hrew : pre ++ (ch :: rest).flatten = (pre ++ ch) ++ rest.flatten := by
      simp [List.flatten_cons, List.append_assoc]
    rw [hrew] at hp ⊢
    rw [ih (pre ++ ch) hp]
    constructor
    · intro ⟨hpre_ch, hrest⟩
      refine ⟨fun hp_pre => ?_, fun idx hi => ?_⟩
      · have h1 := hpre_ch (by simp; omega)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hp_pre] at h1 ⊢
        exact h1
      · cases idx with
        | zero =>
          dsimp only
          intro hlo hhi
          have ht0 : (ch :: rest).take 1 = [ch] := rfl
          rw [ht0, List.flatten_singleton] at hlo hhi ⊢
          rw [List.getElem_cons_zero] at hlo ⊢
          have h1 := hpre_ch (by simp; omega)
          have hge : pre.length ≤ p := by omega
          have hlt : p - pre.length < ch.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
            List.getElem?_eq_getElem hlt, Option.getD_some] at h1
          rw [show pre.length + ch.length - ch.length = pre.length by omega,
            List.getElem?_eq_getElem hlt, h1]
        | succ idx' =>
          have h2 := hrest idx' (by simpa using hi)
          simpa [List.take_succ_cons, List.flatten_cons, List.length_append, Nat.add_assoc] using h2
    · intro ⟨hpre, hall⟩
      refine ⟨fun hp_pch => ?_, fun idx' hi' => ?_⟩
      · by_cases hlt : p < pre.length
        · have h1 := hpre hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at h1 ⊢
          exact h1
        · have h0 := hall 0 (Nat.succ_pos _)
          have ht0 : (ch :: rest).take 1 = [ch] := rfl
          rw [ht0, List.flatten_singleton, List.getElem_cons_zero] at h0
          have hge : pre.length ≤ p := by omega
          have hp_lt : p < pre.length + ch.length := by simpa using hp_pch
          have hch := h0 (by omega) hp_lt
          rw [show pre.length + ch.length - ch.length = pre.length by omega] at hch
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hch,
            Option.getD_some]
      · have h2 := hall (idx' + 1) (Nat.succ_lt_succ hi')
        simpa [List.take_succ_cons, List.flatten_cons, List.length_append, Nat.add_assoc] using h2

/-! ### Part 5: `ExistChainBounded` and Exact Correspondence with `relE` -/

/-- A space-bounded chain of `0` or more `.det`/`.exist` steps in `M` whose consecutive `.det`
runs all stay strictly below `Ncfg`, tracking `(detCur, existCount, pushedBits, alt, pol)`. -/
inductive ExistChainBounded {k : ℕ} {State : Type} (M : AROSM k State) (input : List Bool)
    (S Ncfg : ℕ) :
    M.Config input → M.Config input → ℕ → ℕ → List Bool → ℕ → ℕ → ℕ → ℕ → Prop
  | refl (c : M.Config input) (detCur alt pol : ℕ)
      (hsupp : SupportedIn S c) (hdet : detCur < Ncfg) :
      ExistChainBounded M input S Ncfg c c detCur 0 [] alt pol alt pol
  | det {c cEnd : M.Config input} {q : State} {detCur a alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
      (hsupp : SupportedIn S c) (hq : c.state = some q) (hk : M.kind q = .det)
      (hdet : detCur + 1 < Ncfg)
      (hsp : AROSM.cfgSpace (M.stepDet q c) ≤ S)
      (hrest : ExistChainBounded M input S Ncfg (M.stepDet q c) cEnd (detCur + 1) a ps
        alt0 pol0 alt1 pol1) :
      ExistChainBounded M input S Ncfg c cEnd detCur a
        ((M.trDet q c.inputSymbol c.workTapeSymbols).output.toList ++ ps) alt0 pol0 alt1 pol1
  | exist {c cEnd : M.Config input} {q : State} {detCur a alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
      (hsupp : SupportedIn S c) (hq : c.state = some q) (hk : M.kind q = .exist) (b : Bool)
      (hdet : detCur < Ncfg)
      (hsp : AROSM.cfgSpace (M.stepBranch q b c) ≤ S)
      (hrest : ExistChainBounded M input S Ncfg (M.stepBranch q b c) cEnd 0 a ps
        (alt0 + if pol0 = 1 then 0 else 1) 1 alt1 pol1) :
      ExistChainBounded M input S Ncfg c cEnd detCur (a + 1)
        ((M.trBranch q b c.inputSymbol c.workTapeSymbols).output.toList ++ ps) alt0 pol0 alt1 pol1

theorem ExistChainBounded.mono_detCur {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S Ncfg : ℕ} {c cEnd : M.Config input}
    {detCur detCur' a alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
    (h : ExistChainBounded M input S Ncfg c cEnd detCur a ps alt0 pol0 alt1 pol1)
    (hle : detCur' ≤ detCur) :
    ExistChainBounded M input S Ncfg c cEnd detCur' a ps alt0 pol0 alt1 pol1 := by
  induction h generalizing detCur' with
  | refl c detCur alt pol hs hd => exact .refl c detCur' alt pol hs (by omega)
  | det hs hq hk hd hsp _ ih =>
    exact .det hs hq hk (by omega) hsp (ih (by omega))
  | exist hs hq hk b hd hsp hrest _ =>
    exact .exist hs hq hk b (by omega) hsp hrest

theorem ExistChainBounded.output_eq {k : ℕ} {State : Type} {M : AROSM k State} {input : List Bool}
    {S Ncfg : ℕ} {c cEnd : M.Config input} {detCur a alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
    (h : ExistChainBounded M input S Ncfg c cEnd detCur a ps alt0 pol0 alt1 pol1) :
    cEnd.output = c.output ++ ps := by
  induction h with
  | refl => simp
  | det _ _ _ _ _ _ ih => rw [ih]; simp [AROSM.stepDet_eq, Action.apply_output, List.append_assoc]
  | exist _ _ _ _ _ _ _ ih =>
    rw [ih]; simp [AROSM.stepBranch_eq, Action.apply_output, List.append_assoc]

theorem ExistChainBounded.supported_end {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S Ncfg : ℕ} {c cEnd : M.Config input} {detCur a alt0 pol0 alt1 pol1 : ℕ}
    {ps : List Bool}
    (h : ExistChainBounded M input S Ncfg c cEnd detCur a ps alt0 pol0 alt1 pol1) :
    SupportedIn S cEnd := by
  induction h with
  | refl _ _ _ _ hs _ => exact hs
  | det _ _ _ _ _ _ ih => exact ih
  | exist _ _ _ _ _ _ _ ih => exact ih

theorem ExistChainBounded.pol_lt {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S Ncfg : ℕ} {c cEnd : M.Config input} {detCur a alt0 pol0 alt1 pol1 : ℕ}
    {ps : List Bool}
    (h : ExistChainBounded M input S Ncfg c cEnd detCur a ps alt0 pol0 alt1 pol1)
    (hp : pol0 < 3) : pol1 < 3 := by
  induction h with
  | refl => exact hp
  | det _ _ _ _ _ _ ih => exact ih hp
  | exist _ _ _ _ _ _ _ ih => exact ih (by omega)

private theorem forallCompTree_output_le_stackSize {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {c : M.Config input} (T : ForallCompTree M input c) :
    c.output.length ≤ T.stackSize := by
  induction T with
  | leaf _ => simp [ForallCompTree.stackSize_leaf]
  | det _ _ _ _ => simp only [ForallCompTree.stackSize_det]; exact le_max_left _ _
  | exist _ _ _ _ _ => simp only [ForallCompTree.stackSize_exist]; exact le_max_left _ _
  | univ _ _ _ _ _ _ => simp only [ForallCompTree.stackSize_univ]; exact le_max_left _ _

/-- Prepends an `ExistChainBounded` onto a `ForallCompTree` at `cEnd`. -/
theorem ExistChainBounded.prepend_tree {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S Ncfg : ℕ} {c cEnd : M.Config input}
    {detCur a alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
    (hch : ExistChainBounded M input S Ncfg c cEnd detCur a ps alt0 pol0 alt1 pol1)
    (T : ForallCompTree M input cEnd) (hpol0 : pol0 < 3) :
    ∃ T' : ForallCompTree M input c,
      T'.collectFromExistBlock = T.collectFromExistBlock ∧
      (T.Accepting → T'.Accepting) ∧
      (T.workingSpace ≤ S → T'.workingSpace ≤ S) ∧
      T'.stackSize = T.stackSize ∧
      T'.nondeterminism = a + T.nondeterminism ∧
      T'.conondeterminism = T.conondeterminism ∧
      alt0 + T'.alternationAux (domPolToOption pol0) =
        alt1 + T.alternationAux (domPolToOption pol1) := by
  induction hch with
  | refl c _ alt pol _ _ => exact ⟨T, rfl, id, id, rfl, by simp, rfl, rfl⟩
  | @det c cEnd q detCur a alt0 pol0 alt1 pol1 ps hs hq hk _ _ hrest ih =>
    obtain ⟨T', hcol, hacc, hw, hst, hnd, hco, halt⟩ := ih T hpol0
    have hle_stk : c.output.length ≤ T'.stackSize := by
      have h1 : c.output.length ≤ (M.stepDet q c).output.length := by
        simp [AROSM.stepDet_eq, Action.apply_output]
      exact h1.trans (forallCompTree_output_le_stackSize T')
    refine ⟨.det hq hk T',
      by simpa [ForallCompTree.collectFromExistBlock_det] using hcol,
      fun ha => hacc ha, fun hws => max_le hs.cfgSpace_le (hw hws),
      by rw [ForallCompTree.stackSize_det, max_eq_right hle_stk, hst],
      by simp [ForallCompTree.nondeterminism_det, hnd],
      by simp [ForallCompTree.conondeterminism_det, hco],
      by simpa [ForallCompTree.alternationAux_det] using halt⟩
  | @exist c cEnd q detCur a alt0 pol0 alt1 pol1 ps hs hq hk b _ _ hrest ih =>
    obtain ⟨T', hcol, hacc, hw, hst, hnd, hco, halt⟩ := ih T (by omega)
    have hle_stk : c.output.length ≤ T'.stackSize := by
      have h1 : c.output.length ≤ (M.stepBranch q b c).output.length := by
        simp [AROSM.stepBranch_eq, Action.apply_output]
      exact h1.trans (forallCompTree_output_le_stackSize T')
    refine ⟨.exist hq hk b T',
      by simpa [ForallCompTree.collectFromExistBlock_exist] using hcol,
      fun ha => hacc ha, fun hws => max_le hs.cfgSpace_le (hw hws),
      by rw [ForallCompTree.stackSize_exist, max_eq_right hle_stk, hst],
      by simp [ForallCompTree.nondeterminism_exist, hnd]; omega,
      by simp [ForallCompTree.conondeterminism_exist, hco], ?_⟩
    simp only [ForallCompTree.alternationAux_exist]
    have hpol_eq : (if domPolToOption pol0 = some false then 0 else 1) =
        (if pol0 = 1 then 0 else 1) := by
      match pol0 with | 0 => rfl | 1 => rfl | 2 => rfl | n + 3 => omega
    have hpol1 : domPolToOption 1 = some false := rfl
    rw [hpol_eq]; rw [hpol1] at halt; omega

/-- Extracts the leading existential block (`.det`/`.exist` chain down to the first `.leaf` or
`.univ` node) from any `ForallCompTree`, automatically satisfying the `Ncfg` det-run bound! -/
theorem extractExistBlock_of_forallCompTree {k : ℕ} {State : Type} [Fintype State]
    {M : AROSM k State} {input : List Bool} {S : ℕ} :
    ∀ {c : M.Config input} (T : ForallCompTree M input c),
      SupportedIn S c → T.workingSpace ≤ S →
      ∀ (detCur alt0 pol0 : ℕ),
      detCur + T.detPrefixLen < cfgCount (Fintype.card State) k input.length S →
      pol0 < 3 →
      ∃ (cEnd : M.Config input) (TEnd : ForallCompTree M input cEnd)
        (a alt1 pol1 : ℕ) (ps : List Bool),
        pol1 < 3 ∧
        (cEnd.state = none ∨ ∃ st, cEnd.state = some st ∧ M.kind st = .univ) ∧
        TEnd.collectFromExistBlock = T.collectFromExistBlock ∧
        (T.Accepting → TEnd.Accepting) ∧
        TEnd.workingSpace ≤ S ∧
        TEnd.stackSize = T.stackSize ∧
        a + TEnd.nondeterminism = T.nondeterminism ∧
        TEnd.conondeterminism = T.conondeterminism ∧
        alt1 + TEnd.alternationAux (domPolToOption pol1) =
          alt0 + T.alternationAux (domPolToOption pol0) ∧
        ExistChainBounded M input S (cfgCount (Fintype.card State) k input.length S)
          c cEnd detCur a ps alt0 pol0 alt1 pol1 := by
  intro c T
  induction T with
  | @leaf c h =>
    intro hsupp hsp detCur alt0 pol0 hdet hpol0
    exact ⟨c, .leaf h, 0, alt0, pol0, [], hpol0, Or.inl h, rfl, id, hsp, rfl, by simp, rfl, rfl,
      .refl c detCur alt0 pol0 hsupp (by simp [ForallCompTree.detPrefixLen_leaf] at hdet; omega)⟩
  | @univ c q hq hk l r _ _ =>
    intro hsupp hsp detCur alt0 pol0 hdet hpol0
    exact ⟨c, .univ hq hk l r, 0, alt0, pol0, [], hpol0, Or.inr ⟨q, hq, hk⟩, rfl, id, hsp, rfl,
      by simp, rfl, rfl,
      .refl c detCur alt0 pol0 hsupp (by simp [ForallCompTree.detPrefixLen_univ] at hdet; omega)⟩
  | @det c q hq hk ch ih =>
    intro hsupp hsp detCur alt0 pol0 hdet hpol0
    simp only [ForallCompTree.workingSpace_det, max_le_iff] at hsp
    have hsp_next : AROSM.cfgSpace (M.stepDet q c) ≤ S := by
      cases ch with
      | leaf _ => simp only [ForallCompTree.workingSpace_leaf] at hsp; exact hsp.2
      | det _ _ _ => simp only [ForallCompTree.workingSpace_det, max_le_iff] at hsp; exact hsp.2.1
      | exist _ _ _ _ =>
        simp only [ForallCompTree.workingSpace_exist, max_le_iff] at hsp; exact hsp.2.1
      | univ _ _ _ _ =>
        simp only [ForallCompTree.workingSpace_univ, max_le_iff] at hsp; exact hsp.2.1
    have hsupp' := hsupp.step_of_cfgSpace_le _ hsp_next
    simp only [ForallCompTree.detPrefixLen_det] at hdet
    obtain ⟨cEnd, TEnd, a, alt1, pol1, ps, hp1, hst_end, hcol, hacc, hw, hst, hnd, hco, halt,
      hch⟩ := ih hsupp' hsp.2 (detCur + 1) alt0 pol0 (by omega) hpol0
    have hle_stk : c.output.length ≤ ch.stackSize := by
      have h1 : c.output.length ≤ (M.stepDet q c).output.length := by
        simp [AROSM.stepDet_eq, Action.apply_output]
      exact h1.trans (forallCompTree_output_le_stackSize ch)
    refine ⟨cEnd, TEnd, a, alt1, pol1,
      (M.trDet q c.inputSymbol c.workTapeSymbols).output.toList ++ ps, hp1, hst_end,
      by simpa [ForallCompTree.collectFromExistBlock_det] using hcol,
      fun ha => hacc ha, hw, by simp only [ForallCompTree.stackSize_det, max_eq_right hle_stk, hst],
      by simpa [ForallCompTree.nondeterminism_det] using hnd,
      by simpa [ForallCompTree.conondeterminism_det] using hco,
      by simpa [ForallCompTree.alternationAux_det] using halt,
      .det hsupp hq hk (by omega) hsp_next hch⟩
  | @exist c q hq hk b ch ih =>
    intro hsupp hsp detCur alt0 pol0 hdet hpol0
    simp only [ForallCompTree.workingSpace_exist, max_le_iff] at hsp
    have hsp_next : AROSM.cfgSpace (M.stepBranch q b c) ≤ S := by
      cases ch with
      | leaf _ => simp only [ForallCompTree.workingSpace_leaf] at hsp; exact hsp.2
      | det _ _ _ => simp only [ForallCompTree.workingSpace_det, max_le_iff] at hsp; exact hsp.2.1
      | exist _ _ _ _ =>
        simp only [ForallCompTree.workingSpace_exist, max_le_iff] at hsp; exact hsp.2.1
      | univ _ _ _ _ =>
        simp only [ForallCompTree.workingSpace_univ, max_le_iff] at hsp; exact hsp.2.1
    have hsupp' := hsupp.step_of_cfgSpace_le _ hsp_next
    have hdet_ch : 0 + ch.detPrefixLen < cfgCount (Fintype.card State) k input.length S := by
      simpa using ch.detPrefixLen_lt_cfgCount hsupp' hsp.2
    obtain ⟨cEnd, TEnd, a, alt1, pol1, ps, hp1, hst_end, hcol, hacc, hw, hst, hnd, hco, halt,
      hch⟩ := ih hsupp' hsp.2 0 (alt0 + if pol0 = 1 then 0 else 1) 1 hdet_ch (by omega)
    have hle_stk : c.output.length ≤ ch.stackSize := by
      have h1 : c.output.length ≤ (M.stepBranch q b c).output.length := by
        simp [AROSM.stepBranch_eq, Action.apply_output]
      exact h1.trans (forallCompTree_output_le_stackSize ch)
    refine ⟨cEnd, TEnd, a + 1, alt1, pol1,
      (M.trBranch q b c.inputSymbol c.workTapeSymbols).output.toList ++ ps, hp1, hst_end,
      by simpa [ForallCompTree.collectFromExistBlock_exist] using hcol,
      fun ha => hacc ha, hw,
      by simp only [ForallCompTree.stackSize_exist, max_eq_right hle_stk, hst],
      by simp [ForallCompTree.nondeterminism_exist]; omega,
      by simpa [ForallCompTree.conondeterminism_exist] using hco, ?_,
      .exist hsupp hq hk b (by simp [ForallCompTree.detPrefixLen_exist] at hdet; omega)
        hsp_next hch⟩
    simp only [ForallCompTree.alternationAux_exist]
    have hpol_eq : (if domPolToOption pol0 = some false then 0 else 1) =
        (if pol0 = 1 then 0 else 1) := by
      match pol0 with | 0 => rfl | 1 => rfl | 2 => rfl | n + 3 => omega
    have hpol1 : domPolToOption 1 = some false := rfl
    rw [hpol_eq]; rw [hpol1] at halt; omega

/-- Budgeted prefix extraction for `ExistChainBounded`: whenever `bA < a ∨ bP < ps.length`, splits
off a prefix with `a₁ ≤ bA`, `ps₁.length ≤ bP`, and `a₁ = bA ∨ ps₁.length = bP`. -/
private theorem existChainBounded_take_budget {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S Ncfg : ℕ} :
    ∀ {c cEnd : M.Config input} {detCur a alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool},
      ExistChainBounded M input S Ncfg c cEnd detCur a ps alt0 pol0 alt1 pol1 →
      ∀ (bA bP : ℕ), bA < a ∨ bP < ps.length →
      ∃ (cMid : M.Config input) (a₁ a₂ altM polM : ℕ) (ps₁ ps₂ : List Bool),
        (pol0 < 3 → polM < 3) ∧
        a = a₁ + a₂ ∧ ps = ps₁ ++ ps₂ ∧
        a₁ ≤ bA ∧ ps₁.length ≤ bP ∧ (a₁ = bA ∨ ps₁.length = bP) ∧
        ExistChainBounded M input S Ncfg c cMid detCur a₁ ps₁ alt0 pol0 altM polM ∧
        ExistChainBounded M input S Ncfg cMid cEnd 0 a₂ ps₂ altM polM alt1 pol1 := by
  intro c cEnd detCur a alt0 pol0 alt1 pol1 ps hch
  induction hch with
  | refl _ _ _ _ _ _ => intro _ _ h; simp at h
  | @det c cEnd q detCur a alt0 pol0 alt1 pol1 ps hs hq hk hd hsp hrest ih =>
    intro bA bP hovf
    set o := (M.trDet q c.inputSymbol c.workTapeSymbols).output.toList
    have ho_le : o.length ≤ 1 := by
      cases (M.trDet q c.inputSymbol c.workTapeSymbols).output <;> simp [o]
    by_cases hpo : bP < o.length
    · exact ⟨c, 0, a, alt0, pol0, [], o ++ ps, id, by omega, rfl, Nat.zero_le _, Nat.zero_le _,
        Or.inr (by simp; omega), .refl c detCur alt0 pol0 hs (by omega),
        (ExistChainBounded.det hs hq hk hd hsp hrest).mono_detCur (Nat.zero_le _)⟩
    · simp only [List.length_append] at hovf
      obtain ⟨cMid, a₁, a₂, altM, polM, ps₁, ps₂, hpM, ha, hps, ha1, hp1, hhit, h1, h2⟩ :=
        ih bA (bP - o.length) (by omega)
      refine ⟨cMid, a₁, a₂, altM, polM, o ++ ps₁, ps₂, hpM, ha, by simp [hps, List.append_assoc],
        ha1, by simp; omega, ?_, .det hs hq hk hd hsp h1, h2⟩
      rcases hhit with rfl | hhit
      · exact Or.inl rfl
      · exact Or.inr (by simp; omega)
  | @exist c cEnd q detCur a alt0 pol0 alt1 pol1 ps hs hq hk b hd hsp hrest ih =>
    intro bA bP hovf
    set o := (M.trBranch q b c.inputSymbol c.workTapeSymbols).output.toList
    have ho_le : o.length ≤ 1 := by
      cases (M.trBranch q b c.inputSymbol c.workTapeSymbols).output <;> simp [o]
    by_cases hstop : bA = 0 ∨ bP < o.length
    · refine ⟨c, 0, a + 1, alt0, pol0, [], o ++ ps, id, by omega, rfl, Nat.zero_le _, Nat.zero_le _,
        ?_, .refl c detCur alt0 pol0 hs hd,
        (ExistChainBounded.exist hs hq hk b hd hsp hrest).mono_detCur (Nat.zero_le _)⟩
      rcases hstop with rfl | hpo
      · exact Or.inl rfl
      · exact Or.inr (by simp; omega)
    · simp only [List.length_append] at hovf
      obtain ⟨cMid, a₁, a₂, altM, polM, ps₁, ps₂, hpM, ha, hps, ha1, hp1, hhit, h1, h2⟩ :=
        ih (bA - 1) (bP - o.length) (by omega)
      refine ⟨cMid, a₁ + 1, a₂, altM, polM, o ++ ps₁, ps₂, fun _ => hpM (by omega), by omega,
        by simp [hps, List.append_assoc], by omega, by simp; omega, ?_,
        .exist hs hq hk b hd hsp h1, h2⟩
      rcases hhit with hhit | hhit
      · exact Or.inl (by omega)
      · exact Or.inr (by simp; omega)

/-- Greedy chunk-splitting theorem: any `ExistChainBounded` with `a + ps.length ≤ (m - 1) * L`
(`m ≥ 1`, `L ≥ 1`) splits into `m` consecutive chunks, each with `≤ L` existential steps and `≤ L`
pushed bits! -/
theorem ExistChainBounded.split_chunks {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S Ncfg L : ℕ} (hN : 0 < Ncfg) :
    ∀ (m : ℕ), 1 ≤ m →
    ∀ {c cEnd : M.Config input} {a alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool},
      ExistChainBounded M input S Ncfg c cEnd 0 a ps alt0 pol0 alt1 pol1 →
      pol0 < 3 →
      a + ps.length ≤ (m - 1) * L →
      ∃ (cs : Fin (m + 1) → M.Config input)
        (as_c alts pols : Fin (m + 1) → ℕ)
        (pss : Fin m → List Bool),
        cs 0 = c ∧ cs (Fin.last m) = cEnd ∧
        alts 0 = alt0 ∧ pols 0 = pol0 ∧
        alts (Fin.last m) = alt1 ∧ pols (Fin.last m) = pol1 ∧
        (∀ i, pols i < 3) ∧
        (∑ i : Fin m, as_c i.castSucc) = a ∧
        (List.ofFn pss).flatten = ps ∧
        ∀ i : Fin m,
          as_c i.castSucc ≤ L ∧ (pss i).length ≤ L ∧
          ExistChainBounded M input S Ncfg (cs i.castSucc) (cs i.succ)
            0 (as_c i.castSucc) (pss i) (alts i.castSucc) (pols i.castSucc)
            (alts i.succ) (pols i.succ) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ c cEnd a alt0 pol0 alt1 pol1 ps hch hpol0 hsum
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.add_sub_cancel, zero_mul, Nat.le_zero, Nat.add_eq_zero_iff] at hsum
      have ha0 : a = 0 := hsum.1
      have hp0 : ps.length = 0 := hsum.2
      refine ⟨fun i => if i.1 = 0 then c else cEnd,
        fun i => if i.1 = 0 then a else 0,
        fun i => if i.1 = 0 then alt0 else alt1,
        fun i => if i.1 = 0 then pol0 else pol1,
        fun _ => ps, rfl, by simp, rfl, rfl, by simp, by simp,
        fun i => by
          by_cases h0 : i.1 = 0
          · simp [h0, hpol0]
          · simp only [h0, ↓reduceIte]; exact hch.pol_lt hpol0,
        by simp, by simp, fun i => by
          have hi : i.1 = 0 := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hi, ↓reduceIte, Nat.add_eq_zero_iff,
            one_ne_zero, and_false]
          exact ⟨by omega, by omega, hch⟩⟩
    · have hm1 : 1 ≤ m := by omega
      have hpol1 : pol1 < 3 := hch.pol_lt hpol0
      by_cases hfit : a ≤ L ∧ ps.length ≤ L
      · let cs : Fin (m + 2) → M.Config input := fun i => if i.1 = 0 then c else cEnd
        let as_c : Fin (m + 2) → ℕ := fun i => if i.1 = 0 then a else 0
        let alts : Fin (m + 2) → ℕ := fun i => if i.1 = 0 then alt0 else alt1
        let pols : Fin (m + 2) → ℕ := fun i => if i.1 = 0 then pol0 else pol1
        let pss : Fin (m + 1) → List Bool := fun i => if i.1 = 0 then ps else []
        refine ⟨cs, as_c, alts, pols, pss, rfl, by simp [cs], rfl, rfl, by simp [alts],
          by simp [pols], fun i => by dsimp only [pols]; split_ifs <;> assumption, ?_, ?_, ?_⟩
        · rw [Fin.sum_univ_succ]
          simp [as_c]
        · rw [List.ofFn_succ, List.flatten_cons]
          have hnil : (List.ofFn fun i : Fin m => pss i.succ).flatten = [] := by
            have : (fun i : Fin m => pss i.succ) = fun _ => [] := by
              funext i; simp [pss]
            rw [this, List.ofFn_const, List.flatten_replicate_nil]
          simp only [pss, Fin.val_zero, ↓reduceIte, hnil, List.append_nil]
        · intro i
          by_cases hi : i.1 = 0
          · simp only [cs, as_c, alts, pols, pss, Fin.val_castSucc, Fin.val_succ, hi, ↓reduceIte,
              Nat.add_eq_zero_iff, one_ne_zero, and_false]
            exact ⟨hfit.1, hfit.2, hch⟩
          · simp only [cs, as_c, alts, pols, pss, Fin.val_castSucc, Fin.val_succ, hi, ↓reduceIte,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, List.length_nil, Nat.zero_le, true_and]
            exact .refl cEnd 0 alt1 pol1 hch.supported_end hN
      · obtain ⟨cMid, a₁, a₂, altM, polM, ps₁, ps₂, hpM, ha, hps, ha1, hp1, hhit, h1, h2⟩ :=
          existChainBounded_take_budget hch L L (by omega)
        have hrem : a₂ + ps₂.length ≤ (m - 1) * L := by
          have h1L : L ≤ a₁ + ps₁.length := by rcases hhit with rfl | hhit <;> omega
          have hlen : ps.length = ps₁.length + ps₂.length := by rw [hps, List.length_append]
          have hmul : m * L = (m - 1) * L + L := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [Nat.add_mul, one_mul]
          simp only [Nat.add_sub_cancel] at hsum
          omega
        obtain ⟨cs', as', alts', pols', pss', hcs0, hcsL, hal0, hpo0, halL, hpoL, hpols',
          hsum_a, hflat, hstep⟩ := ih hm1 h2 (hpM hpol0) hrem
        let cs : Fin (m + 2) → M.Config input := Fin.cons c cs'
        let as_c : Fin (m + 2) → ℕ := Fin.cons a₁ as'
        let alts : Fin (m + 2) → ℕ := Fin.cons alt0 alts'
        let pols : Fin (m + 2) → ℕ := Fin.cons pol0 pols'
        let pss : Fin (m + 1) → List Bool := Fin.cons ps₁ pss'
        have hlast_eq : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := by
          ext; simp [Fin.last]
        refine ⟨cs, as_c, alts, pols, pss, rfl,
          by rw [hlast_eq]; simp only [cs, Fin.cons_succ]; exact hcsL,
          rfl, rfl,
          by rw [hlast_eq]; simp only [alts, Fin.cons_succ]; exact halL,
          by rw [hlast_eq]; simp only [pols, Fin.cons_succ]; exact hpoL,
          fun i => by refine Fin.cases hpol0 hpols' i, ?_, ?_, ?_⟩
        · rw [Fin.sum_univ_succ]
          simp only [as_c, Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]
          rw [hsum_a, ha]
        · rw [List.ofFn_succ, List.flatten_cons]
          simp only [pss, Fin.cons_zero, Fin.cons_succ, hflat, hps]
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [cs, as_c, alts, pols, pss, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
              hcs0, hal0, hpo0]
            exact ⟨ha1, hp1, h1⟩
          · simp only [cs, as_c, alts, pols, pss, Fin.castSucc_succ, Fin.cons_succ]
            exact hstep j

private theorem existBranchStep_fixed {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S Ncfg L : ℕ) (q' : DomTuple) (a r : ℕ)
    (s : ExistBranchState) (h : (s.2.2.2.2.2.2.1 || !s.2.2.2.2.2.2.2) = true) :
    ∀ m, (existBranchStep M input S Ncfg L q' a r)^[m] s = s := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 : existBranchStep M input S Ncfg L q' a r s = s := by
      unfold existBranchStep; simp only [h, ↓reduceIte]
    rw [h1]; exact ih

/-- Forward soundness of `relE`: any `ExistChainBounded` with `a ≤ L` and `ps.length ≤ L`
satisfies `relE = true`. -/
theorem relE_of_existChainBounded {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S L A B Alt : ℕ}
    {c cEnd : M.Config input} {a alt0 pol0 alt1 pol1 : ℕ} {ps : List Bool}
    (hch : ExistChainBounded M input S (cfgCount (Fintype.card State) k input.length S)
      c cEnd 0 a ps alt0 pol0 alt1 pol1)
    {q q' : DomTuple}
    (hq_cfg : q.cfg = encodeCfg M S c) (hq'_cfg : q'.cfg = encodeCfg M S cEnd)
    (hq'_push : q'.push = encPushWord ps)
    (hq'_nE : q'.nE = q.nE + a) (hq'_nU : q'.nU = q.nU)
    (hq'_stk : q'.stackLen = q.stackLen + ps.length)
    (hq_alt : q.alt = alt0) (hq_pol : q.pol = pol0)
    (hq'_alt : q'.alt = alt1) (hq'_pol : q'.pol = pol1)
    (haL : a ≤ L) (hpsL : ps.length ≤ L)
    (hnE_A : q'.nE ≤ A) (hnU_B : q'.nU ≤ B) (hstk_A : q'.stackLen ≤ A)
    (halt_A : q'.alt ≤ Alt) (hpol_lt : q'.pol < 3) :
    relE M input S (cfgCount (Fintype.card State) k input.length S) L A B Alt q q' = true := by
  set Ncfg := cfgCount (Fintype.card State) k input.length S
  have ha_eq : q'.nE - q.nE = a := by omega
  have hcond : q.nE ≤ q'.nE ∧ q'.nE - q.nE ≤ L ∧ q'.nU = q.nU ∧ 1 ≤ q'.push ∧
      pushLen q'.push ≤ L ∧ q'.stackLen = q.stackLen + pushLen q'.push ∧
      q'.nE ≤ A ∧ q'.nU ≤ B ∧ q'.stackLen ≤ A ∧ q'.alt ≤ Alt ∧ q'.pol < 3 := by
    rw [hq'_push, pushLen_encPush]
    exact ⟨by omega, by omega, hq'_nU, one_le_encPush ps, hpsL, hq'_stk,
      hnE_A, hnU_B, hstk_A, halt_A, hpol_lt⟩
  unfold relE
  dsimp only
  rw [ite_eq_left_iff.mpr fun h => absurd hcond h, ha_eq, List.any_eq_true]
  suffices hex : ∀ {c0 c1 : M.Config input} {detCur aRem altC polC altE polE : ℕ}
      {psRem : List Bool},
      ExistChainBounded M input S Ncfg c0 c1 detCur aRem psRem altC polC altE polE →
      q'.cfg = encodeCfg M S c1 → q'.alt = altE → q'.pol = polE →
      ∀ (aPre : ℕ) (psPre : List Bool),
        aPre + aRem = a →
        psPre ++ psRem = ps →
        ∃ r < 2 ^ aRem,
          ∀ (rPre : ℕ) (steps : ℕ),
            (aRem + 1) * Ncfg - detCur + 1 ≤ steps →
            let rFull := rPre * 2 ^ aRem + r
            ((existBranchStep M input S Ncfg L q' a rFull)^[steps]
              (encodeCfg M S c0, (encPushWord psPre, (aPre, (altC, (polC, (detCur, (false,
                true)))))))).2.2.2.2.2.2.1 =
              true by
    obtain ⟨r, hr, hrun⟩ := hex hch hq'_cfg hq'_alt hq'_pol 0 [] (by omega) rfl
    refine ⟨r, List.mem_range.mpr hr, ?_⟩
    unfold existBranchCheck
    have h1 := hrun 0 ((a + 1) * Ncfg + 1) (by omega)
    simpa [hq_cfg, hq_alt, hq_pol, encPush_nil] using h1
  intro c0 c1 detCur aRem altC polC altE polE psRem hchain
  induction hchain with
  | refl c0 detCur altC polC hs hd =>
    intro hc1 halt1 hpol1 aPre psPre haEq hpsEq
    refine ⟨0, by simp, fun rPre steps hsteps => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    have hps_eq : psPre = ps := by simpa using hpsEq
    have hhit : encodeCfg M S c0 = q'.cfg ∧ aPre = a ∧ encPushWord psPre = q'.push ∧
        altC = q'.alt ∧ polC = q'.pol :=
      ⟨hc1.symm, by omega, by rw [hps_eq, hq'_push], halt1.symm, hpol1.symm⟩
    have hst : existBranchStep M input S Ncfg L q' a (rPre * 2 ^ 0 + 0)
        (encodeCfg M S c0, (encPushWord psPre, (aPre, (altC, (polC, (detCur, (false, true))))))) =
        (encodeCfg M S c0, (encPushWord psPre, (aPre, (altC, (polC, (detCur, (true,
          true))))))) := by
      unfold existBranchStep; simp [hhit]
    rw [hst, existBranchStep_fixed _ _ _ _ _ _ _ _ _ (by simp) m]
  | @det c0 c1 st detCur aRem altC polC altE polE psRem hs hq hk hd hsp hrest ih =>
    intro hc1 halt1 hpol1 aPre psPre haEq hpsEq
    set o := (M.trDet st c0.inputSymbol c0.workTapeSymbols).output
    obtain ⟨r, hr, hrun⟩ :=
      ih hc1 halt1 hpol1 aPre (psPre ++ o.toList) haEq (by simpa [List.append_assoc] using hpsEq)
    refine ⟨r, hr, fun rPre steps hsteps => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    by_cases hhit : encodeCfg M S c0 = q'.cfg ∧ aPre = a ∧ encPushWord psPre = q'.push ∧
        altC = q'.alt ∧ polC = q'.pol
    · have hst : existBranchStep M input S Ncfg L q' a (rPre * 2 ^ aRem + r)
          (encodeCfg M S c0, (encPushWord psPre, (aPre, (altC, (polC, (detCur, (false, true))))))) =
          (encodeCfg M S c0, (encPushWord psPre, (aPre, (altC, (polC, (detCur, (true,
            true))))))) := by
        unfold existBranchStep; simp [hhit]
      rw [hst, existBranchStep_fixed _ _ _ _ _ _ _ _ _ (by simp) m]
    · have hkd : compactStateKind M (encodeCfg M S c0) = 1 := by
        simp only [compactStateKind_encodeCfg, hq, hk]
      have hcs := compactStep_encodeCfg_det M hs hq hk false
      simp only [hsp, ↓reduceIte] at hcs
      have hno_ovf : ¬ (symCode o ≠ 0 ∧ L ≤ pushLen (encPushWord psPre)) := by
        rintro ⟨hne0, hgeL⟩
        rw [pushLen_encPush] at hgeL
        have ho1 : o.toList.length = 1 := by
          cases ho : o with
          | none => simp [ho, symCode_none] at hne0
          | some _ => simp
        have hlen := congrArg List.length hpsEq
        simp only [List.length_append] at hlen
        omega
      have hst : existBranchStep M input S Ncfg L q' a (rPre * 2 ^ aRem + r)
          (encodeCfg M S c0, (encPushWord psPre, (aPre, (altC, (polC, (detCur, (false, true))))))) =
          (encodeCfg M S (M.stepDet st c0),
            (encPushWord (psPre ++ o.toList), (aPre, (altC, (polC, (detCur +
              1, (false, true))))))) := by
        unfold existBranchStep
        simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hhit, hkd, hd,
          hcs, o, hno_ovf, encPush_append_option]
      rw [hst]
      have hle_mul : Ncfg ≤ (aRem + 1) * Ncfg := Nat.le_mul_of_pos_left Ncfg (Nat.succ_pos _)
      exact hrun rPre m (by omega)
  | @exist c0 c1 st detCur aRem altC polC altE polE psRem hs hq hk b hd hsp hrest ih =>
    intro hc1 halt1 hpol1 aPre psPre haEq hpsEq
    set o := (M.trBranch st b c0.inputSymbol c0.workTapeSymbols).output
    obtain ⟨r', hr', hrun⟩ := ih hc1 halt1 hpol1 (aPre + 1) (psPre ++ o.toList) (by omega)
      (by simpa [List.append_assoc] using hpsEq)
    let r : ℕ := (if b then 1 else 0) * 2 ^ aRem + r'
    have hr : r < 2 ^ (aRem + 1) := by
      dsimp only [r]; rw [pow_succ, mul_comm]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega
    refine ⟨r, hr, fun rPre steps hsteps => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    dsimp only
    rw [Function.iterate_succ_apply]
    by_cases hhit : encodeCfg M S c0 = q'.cfg ∧ aPre = a ∧ encPushWord psPre = q'.push ∧
        altC = q'.alt ∧ polC = q'.pol
    · have hst : existBranchStep M input S Ncfg L q' a (rPre * 2 ^ (aRem + 1) + r)
          (encodeCfg M S c0, (encPushWord psPre, (aPre, (altC, (polC, (detCur, (false, true))))))) =
          (encodeCfg M S c0, (encPushWord psPre, (aPre, (altC, (polC, (detCur, (true,
            true))))))) := by
        unfold existBranchStep; simp [hhit]
      rw [hst, existBranchStep_fixed _ _ _ _ _ _ _ _ _ (by simp) m]
    · have hkd : compactStateKind M (encodeCfg M S c0) = 2 := by
        simp only [compactStateKind_encodeCfg, hq, hk]
      have hbit : (((rPre * 2 ^ (aRem + 1) + r) / 2 ^ (a - 1 - aPre)) % 2 == 1) = b := by
        rw [show a - 1 - aPre = aRem by omega]
        have hpos : 0 < 2 ^ aRem := Nat.two_pow_pos aRem
        have hrew : rPre * 2 ^ (aRem + 1) + r =
            r' + 2 ^ aRem * (2 * rPre + if b then 1 else 0) := by
          dsimp only [r]; rw [pow_succ]; ring
        rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr', zero_add, Nat.mul_add_mod]
        cases b <;> rfl
      have hcs := compactStep_encodeCfg_branch M hs hq (Or.inl hk) b
      simp only [hsp, ↓reduceIte] at hcs
      have hno_ovf : ¬ (symCode o ≠ 0 ∧ L ≤ pushLen (encPushWord psPre)) := by
        rintro ⟨hne0, hgeL⟩
        rw [pushLen_encPush] at hgeL
        have ho1 : o.toList.length = 1 := by
          cases ho : o with
          | none => simp [ho, symCode_none] at hne0
          | some _ => simp
        have hlen := congrArg List.length hpsEq
        simp only [List.length_append] at hlen
        omega
      have hst : existBranchStep M input S Ncfg L q' a (rPre * 2 ^ (aRem + 1) + r)
          (encodeCfg M S c0, (encPushWord psPre, (aPre, (altC, (polC, (detCur, (false, true))))))) =
          (encodeCfg M S (M.stepBranch st b c0),
            (encPushWord (psPre ++ o.toList),
              (aPre + 1, (altC + if polC = 1 then 0 else 1, (1, (0, (false, true))))))) := by
        unfold existBranchStep
        simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hhit, hkd,
          show aPre < a by omega, hbit, hcs, o, hno_ovf, encPush_append_option,
          Nat.reduceEqDiff]
      rw [hst]
      have hrFull : rPre * 2 ^ (aRem + 1) + r =
        (2 * rPre + if b then 1 else 0) * 2 ^ aRem + r' := by
        dsimp only [r]; rw [pow_succ]; ring
      rw [hrFull]
      have hm_ge : (aRem + 1) * Ncfg - 0 + 1 ≤ m := by
        have hrew : (aRem + 1 + 1) * Ncfg = (aRem + 1) * Ncfg + Ncfg := by
          rw [Nat.add_mul, one_mul]
        omega
      exact hrun (2 * rPre + if b then 1 else 0) m hm_ge

/-- Backward soundness of `relE`: if `relE M input S Ncfg L A B Alt q q' = true` and `c` is a
`SupportedIn S` configuration encoding `q.cfg`, then there exists an `ExistChainBounded` from `c`
to a configuration `c'` encoding `q'.cfg` with `q'.nE - q.nE` existential steps, pushed word
`decPush q'.push`, and updated `(q'.alt, q'.pol)`. -/
theorem existChainBounded_of_relE {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S L A B Alt : ℕ}
    {q q' : DomTuple} {c : M.Config input}
    (hsupp : SupportedIn S c) (hcfg : encodeCfg M S c = q.cfg)
    (hrel : relE M input S (cfgCount (Fintype.card State) k input.length S) L A B Alt q q' = true) :
    ∃ c' : M.Config input,
      encodeCfg M S c' = q'.cfg ∧
      ExistChainBounded M input S (cfgCount (Fintype.card State) k input.length S)
        c c' 0 (q'.nE - q.nE) (decPush q'.push) q.alt q.pol q'.alt q'.pol := by
  set Ncfg := cfgCount (Fintype.card State) k input.length S
  unfold relE at hrel
  dsimp only at hrel
  split_ifs at hrel with hcond
  obtain ⟨hnE, haL, hnU, hp1, hplen, hstk, _, _, _, _, _⟩ := hcond
  rw [List.any_eq_true] at hrel
  obtain ⟨r, _, hchk⟩ := hrel
  unfold existBranchCheck at hchk
  suffices haux : ∀ (m : ℕ) (c0 : M.Config input) (push0 eCnt0 alt0 pol0 detCnt0 : ℕ),
      SupportedIn S c0 → 1 ≤ push0 → detCnt0 < Ncfg →
      ((existBranchStep M input S Ncfg L q' (q'.nE - q.nE) r)^[m]
        (encodeCfg M S c0, (push0, (eCnt0, (alt0, (pol0, (detCnt0, (false,
          true)))))))).2.2.2.2.2.2.1 = true →
      ∃ (c' : M.Config input) (ps : List Bool),
        encodeCfg M S c' = q'.cfg ∧
        encPushWord (decPush push0 ++ ps) = q'.push ∧
        eCnt0 ≤ q'.nE - q.nE ∧
        ExistChainBounded M input S Ncfg c0 c' detCnt0 ((q'.nE - q.nE) - eCnt0) ps
          alt0 pol0 q'.alt q'.pol by
    obtain ⟨c', ps, hc', hps, _, hch⟩ := haux ((q'.nE - q.nE + 1) * Ncfg + 1) c 1 0 q.alt q.pol 0
      hsupp le_rfl (cfgCount_pos _ _ _ _) (by simpa [hcfg] using hchk)
    have hdec1 : decPush 1 = [] := by decide
    rw [hdec1, List.nil_append] at hps
    have hps_eq : ps = decPush q'.push := by rw [← hps, decPush_encPush]
    subst hps_eq
    exact ⟨c', hc', by simpa using hch⟩
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp at h
  | succ m ih =>
    intro c0 push0 eCnt0 alt0 pol0 detCnt0 hs0 hp0 hdet0 hrun
    rw [Function.iterate_succ_apply] at hrun
    set s1 := existBranchStep M input S Ncfg L q' (q'.nE - q.nE) r
      (encodeCfg M S c0, (push0, (eCnt0, (alt0, (pol0, (detCnt0, (false, true))))))) with hs1_def
    have hdead {P : Prop} (h : s1 = (encodeCfg M S c0,
        (push0, (eCnt0, (alt0, (pol0, (detCnt0, (false, false)))))))) : P := by
      rw [h, existBranchStep_fixed _ _ _ _ _ _ _ _ _ (by simp) m] at hrun; simp at hrun
    unfold existBranchStep at hs1_def
    simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hs1_def
    by_cases hhit : encodeCfg M S c0 = q'.cfg ∧ eCnt0 = q'.nE - q.nE ∧ push0 = q'.push ∧
        alt0 = q'.alt ∧ pol0 = q'.pol
    · obtain ⟨hc0, he0, hp_eq, halt0, hpol0⟩ := hhit
      exact ⟨c0, [], hc0, by simpa [hp_eq] using encPush_decPush hp0, by omega,
        by rw [← he0, Nat.sub_self, halt0, hpol0]; exact .refl c0 detCnt0 q'.alt q'.pol hs0 hdet0⟩
    · simp only [hhit, ↓reduceIte] at hs1_def
      cases hc_st : c0.state with
      | none =>
        have hkd : compactStateKind M (encodeCfg M S c0) = 0 := by
          simp only [compactStateKind_encodeCfg, hc_st]
        simp only [hkd, Nat.reduceEqDiff, ↓reduceIte] at hs1_def; exact hdead hs1_def
      | some st =>
        cases hmk : M.kind st with
        | univ =>
          have hkd : compactStateKind M (encodeCfg M S c0) = 3 := by
            simp only [compactStateKind_encodeCfg, hc_st, hmk]
          simp only [hkd, Nat.reduceEqDiff, ↓reduceIte] at hs1_def; exact hdead hs1_def
        | det =>
          have hkd : compactStateKind M (encodeCfg M S c0) = 1 := by
            simp only [compactStateKind_encodeCfg, hc_st, hmk]
          simp only [hkd, ↓reduceIte] at hs1_def
          by_cases hdet_lt : detCnt0 + 1 < Ncfg
          · simp only [hdet_lt, ↓reduceIte] at hs1_def
            rw [compactStep_encodeCfg_det M hs0 hc_st hmk false] at hs1_def
            by_cases hsp_next : AROSM.cfgSpace (M.stepDet st c0) ≤ S
            · simp only [hsp_next, ↓reduceIte] at hs1_def
              by_cases hpush_ovf :
                  symCode (M.trDet st c0.inputSymbol c0.workTapeSymbols).output ≠ 0 ∧
                    L ≤ pushLen push0
              · rw [ite_eq_left_iff.mpr fun h => absurd hpush_ovf h] at hs1_def
                exact hdead hs1_def
              · simp only [hpush_ovf, ↓reduceIte] at hs1_def; rw [hs1_def] at hrun
                have hs1 := hs0.step_of_cfgSpace_le _ hsp_next
                have hp1 := one_le_pushAppend hp0
                  (symCode (M.trDet st c0.inputSymbol c0.workTapeSymbols).output)
                obtain ⟨c', ps, hc', hps, he_le, hch⟩ :=
                  ih (M.stepDet st c0) _ eCnt0 alt0 pol0 (detCnt0 + 1) hs1 hp1 hdet_lt hrun
                refine ⟨c', (M.trDet st c0.inputSymbol c0.workTapeSymbols).output.toList ++ ps,
                  hc', ?_, he_le, .det hs0 hc_st hmk hdet_lt hsp_next hch⟩
                rwa [decPush_pushAppend hp0, List.append_assoc] at hps
            · simp only [hsp_next, ↓reduceIte] at hs1_def; exact hdead hs1_def
          · simp only [hdet_lt, ↓reduceIte] at hs1_def; exact hdead hs1_def
        | exist =>
          have hkd : compactStateKind M (encodeCfg M S c0) = 2 := by
            simp only [compactStateKind_encodeCfg, hc_st, hmk]
          simp only [hkd, Nat.reduceEqDiff, ↓reduceIte] at hs1_def
          by_cases he_lt : eCnt0 < q'.nE - q.nE
          · simp only [he_lt, ↓reduceIte] at hs1_def
            set b : Bool := ((r / 2 ^ (q'.nE - q.nE - 1 - eCnt0)) % 2) == 1
            rw [compactStep_encodeCfg_branch M hs0 hc_st (Or.inl hmk) b] at hs1_def
            by_cases hsp_next : AROSM.cfgSpace (M.stepBranch st b c0) ≤ S
            · simp only [hsp_next, ↓reduceIte] at hs1_def
              by_cases hpush_ovf :
                  symCode (M.trBranch st b c0.inputSymbol c0.workTapeSymbols).output ≠ 0 ∧
                    L ≤ pushLen push0
              · rw [ite_eq_left_iff.mpr fun h => absurd hpush_ovf h] at hs1_def
                exact hdead hs1_def
              · simp only [hpush_ovf, ↓reduceIte] at hs1_def; rw [hs1_def] at hrun
                have hs1 := hs0.step_of_cfgSpace_le _ hsp_next
                have hp1 := one_le_pushAppend hp0
                  (symCode (M.trBranch st b c0.inputSymbol c0.workTapeSymbols).output)
                obtain ⟨c', ps, hc', hps, he_le, hch⟩ :=
                  ih (M.stepBranch st b c0) _ (eCnt0 + 1) (alt0 + if pol0 = 1 then 0 else 1) 1 0
                    hs1 hp1 (cfgCount_pos _ _ _ _) hrun
                refine ⟨c', (M.trBranch st b c0.inputSymbol c0.workTapeSymbols).output.toList ++ ps,
                  hc', ?_, by omega, ?_⟩
                · rwa [decPush_pushAppend hp0, List.append_assoc] at hps
                · rw [show q'.nE - q.nE - eCnt0 = (q'.nE - q.nE - (eCnt0 + 1)) + 1 by omega]
                  exact .exist hs0 hc_st hmk b hdet0 hsp_next hch
            · simp only [hsp_next, ↓reduceIte] at hs1_def; exact hdead hs1_def
          · simp only [he_lt, ↓reduceIte] at hs1_def; exact hdead hs1_def

end

end Papers.arxiv_2208_12543
