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

public import Papers.arxiv_2208_12543.XSLPLogicSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic Characterization of `XSLP`: Index-Only Binary Evaluators in `ComputableInSpace`

Defines index-only binary-signature evaluators `tokMaxLevel2`, `tokMinLevel2`, `evalAtom2Idx`,
`domMaskOkIdx`, and `pairMaskOkIdx`, proves their exact equivalence with `domMaskOk` and
`pairMaskOk` on valid forest-binary instances, and establishes `inSpace_domMaskOkIdx` and
`inSpace_pairMaskOkIdx`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

public section

/-! ### Index-only evaluators for binary signatures -/

/-- Maximum quantifier-block level referenced by variables in token `tok` (binary signature). -/
@[expose] def tokMaxLevel2 (tok : QFToken) : ℕ :=
  let ar := tokArity tok
  if ar = 0 then 0
  else if ar = 1 then tokVar0 tok / 2
  else max (tokVar0 tok / 2) (tokVar1 tok / 2)

/-- Minimum quantifier-block level referenced by variables in token `tok` (binary signature). -/
@[expose] def tokMinLevel2 (tok : QFToken) : ℕ :=
  let ar := tokArity tok
  if ar = 0 then 0
  else if ar = 1 then tokVar0 tok / 2
  else min (tokVar0 tok / 2) (tokVar1 tok / 2)

/-- Evaluate an atomic `QFToken` using universe indices for block `i` and a second block `j`. -/
@[expose] def evalAtom2Idx (A : FinRelStruct) (tok : QFToken)
    (i xiIdx yiIdx xjIdx yjIdx : ℕ) : Bool :=
  let tag := tokTag tok
  let ar := tokArity tok
  let r := tokRel tok
  let a0 := lookupVar2 i xiIdx yiIdx xjIdx yjIdx (tokVar0 tok)
  let a1 := lookupVar2 i xiIdx yiIdx xjIdx yjIdx (tokVar1 tok)
  if tag = 6 then decide (A.univ.getD a0 0 = A.univ.getD a1 0)
  else if tag = 7 then
    if ar = 0 then decide ([] ∈ A.rels.getD r [])
    else if ar = 1 then decide ([A.univ.getD a0 0] ∈ A.rels.getD r [])
    else decide ([A.univ.getD a0 0, A.univ.getD a1 0] ∈ A.rels.getD r [])
  else false

/-- Index-based domain validity check for a truth-value bitmask `mask` at block level `j`. -/
@[expose] def domMaskOkIdx (A : FinRelStruct) (toks : List QFToken)
    (k j uIdx yIdx mask : ℕ) : Bool :=
  (List.range toks.length).all (fun t =>
    let tok := toks.getD t (Sum.inl 0)
    let tag := tokTag tok
    if tag < 6 then !mask.testBit t
    else
      let ar := tokArity tok
      let ml := tokMaxLevel2 tok
      let mn := tokMinLevel2 tok
      if ml > j then !mask.testBit t
      else if ar == 0 && j == 0 then
        mask.testBit t == evalAtom2Idx A tok 0 uIdx yIdx uIdx yIdx
      else if ar != 0 && ml == j && mn == j then
        mask.testBit t == evalAtom2Idx A tok j uIdx yIdx uIdx yIdx
      else true) &&
  (if j + 1 == k then evalToksRev toks mask else true)

/-- Index-based pairwise compatibility check between bitmasks `maski` (level `i`) and `maskj`
(level `j`). -/
@[expose] def pairMaskOkIdx (A : FinRelStruct) (toks : List QFToken)
    (i uiIdx yiIdx maski j ujIdx yjIdx maskj : ℕ) : Bool :=
  (List.range toks.length).all fun t =>
    let tok := toks.getD t (Sum.inl 0)
    let tag := tokTag tok
    if tag < 6 then true
    else
      let ar := tokArity tok
      let ml := tokMaxLevel2 tok
      let mn := tokMinLevel2 tok
      if ml ≤ i then maskj.testBit t == maski.testBit t
      else if ar != 0 && mn == i && ml == j then
        maskj.testBit t == evalAtom2Idx A tok i uiIdx yiIdx ujIdx yjIdx
      else true

private theorem lookupVar2_getD (U : List ℕ) (i xi yi xj yj v : ℕ) :
    lookupVar2 i (U.getD xi 0) (U.getD yi 0) (U.getD xj 0) (U.getD yj 0) v =
      U.getD (lookupVar2 i xi yi xj yj v) 0 := by
  simp only [lookupVar2_eq]
  split_ifs <;> rfl

private theorem tokTag_lt_six_iff (tok : QFToken) :
    tokTag tok < 6 ↔ ∃ n, tok = Sum.inl n := by
  cases tok with
  | inl n =>
    constructor
    · intro _; exact ⟨n, rfl⟩
    · intro _
      cases n with | zero => decide | succ n => cases n with | zero => decide | succ n =>
      cases n with | zero => decide | succ n => cases n with | zero => decide | succ n =>
      cases n with | zero => decide | succ n => exact Nat.lt_succ_self 5
  | inr s =>
    cases s with
    | inl p => simp [tokTag_eq]
    | inr p => simp [tokTag_rel]

private theorem tokMaxLevel2_eq {tok : QFToken} (hlen : (tokVars tok).length ≤ 2) :
    tokMaxLevel2 tok = tokMaxLevel tok := by
  unfold tokMaxLevel2; simp only [tokMaxLevel_eq, tokArity_eq, tokVar0_eq, tokVar1_eq]
  suffices ∀ (vs : List ℕ), vs.length ≤ 2 →
      (if vs.length = 0 then 0 else if vs.length = 1 then vs.getD 0 0 / 2
       else max (vs.getD 0 0 / 2) (vs.getD 1 0 / 2)) =
        vs.foldl (fun acc v => max acc (v / 2)) 0 from this (tokVars tok) hlen
  intro vs hvs
  rcases vs with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨_, _⟩⟩⟩ <;> simp at hvs ⊢

private theorem tokMinLevel2_eq {tok : QFToken} (hlen : (tokVars tok).length ≤ 2) :
    tokMinLevel2 tok = tokMinLevel tok := by
  unfold tokMinLevel2; simp only [tokMinLevel_eq, tokArity_eq, tokVar0_eq, tokVar1_eq]
  suffices ∀ (vs : List ℕ), vs.length ≤ 2 →
      (if vs.length = 0 then 0 else if vs.length = 1 then vs.getD 0 0 / 2
       else min (vs.getD 0 0 / 2) (vs.getD 1 0 / 2)) =
        match vs with | [] => 0 | v :: rest => rest.foldl (fun acc w => min acc (w / 2)) (v / 2)
    from this (tokVars tok) hlen
  intro vs hvs
  rcases vs with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨_, _⟩⟩⟩ <;> simp at hvs ⊢

private theorem evalAtom2Idx_eq (A : FinRelStruct) {tok : QFToken}
    (hlen : (tokVars tok).length ≤ 2) (i xi yi xj yj : ℕ) :
    evalAtom2Idx A tok i xi yi xj yj =
      evalAtom2 A tok i (A.univ.getD xi 0) (A.univ.getD yi 0)
        (A.univ.getD xj 0) (A.univ.getD yj 0) := by
  unfold evalAtom2Idx; simp only [evalAtom2_eq]
  cases tok with
  | inl n =>
    have hlt : tokTag (.inl n) < 6 := (tokTag_lt_six_iff _).2 ⟨n, rfl⟩
    have hne6 : tokTag (.inl n) ≠ 6 := by omega
    have hne7 : tokTag (.inl n) ≠ 7 := by omega
    simp [hne6, hne7]
  | inr s =>
    cases s with
    | inl xy =>
      rcases xy with ⟨x, y⟩
      simp only [tokTag_eq, tokVar0_eq, tokVar1_eq, tokVars_eq, ↓reduceIte, lookupVar2_getD]
      exact Bool.eq_iff_iff.2 (by simp)
    | inr rxs =>
      rcases rxs with ⟨r, xs⟩
      simp only [tokTag_rel, tokArity_eq, tokRel_rel, tokVar0_eq, tokVar1_eq, tokVars_rel] at hlen ⊢
      have hne : (7 : ℕ) ≠ 6 := by decide
      simp only [hne, ↓reduceIte]
      cases xs with
      | nil => simp
      | cons v₀ vs =>
        cases vs with
        | nil =>
          simp only [List.length_cons, List.length_nil, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, List.getD_cons_zero, List.map_cons, List.map_nil,
            lookupVar2_getD]
        | cons v₁ vs' =>
          cases vs' with
          | nil =>
            simp only [List.length_cons, List.length_nil, Nat.reduceAdd, OfNat.ofNat_ne_zero,
              ↓reduceIte, OfNat.ofNat_ne_one, List.getD_cons_zero, List.getD_cons_succ,
              List.map_cons, List.map_nil, lookupVar2_getD]
          | cons _ _ => simp at hlen

theorem valid_toks_arity_le_two {sig : RelSig} (hsig : IsForestBinarySig sig)
    {φ : ForallGuidedSentence} (hgv : checkGuidedValid sig φ = true) :
    ∀ tok ∈ φ.matrix.toTokens, (tokVars tok).length ≤ 2 := by
  intro tok hmem
  have hcheck := (List.all_eq_true.1 hgv) tok hmem
  cases tok with
  | inl _ => simp [tokVars_inl]
  | inr s =>
    cases s with
    | inl xy =>
      rcases xy with ⟨x, y⟩
      simp [tokVars_eq]
    | inr rxs =>
      rcases rxs with ⟨r, xs⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
      have hrmem : sig.getD r 0 ∈ sig := by
        rw [List.getD_eq_getElem _ _ hcheck.1.1]; exact List.getElem_mem hcheck.1.1
      have hle := hsig.1 _ hrmem
      simp only [tokVars_rel]
      omega

theorem domMaskOkIdx_eq (A : FinRelStruct) {toks : List QFToken}
    (har : ∀ tok ∈ toks, (tokVars tok).length ≤ 2) (k j uIdx yIdx mask : ℕ) :
    domMaskOkIdx A toks k j uIdx yIdx mask =
      domMaskOk A toks k j (A.univ.getD uIdx 0) (A.univ.getD yIdx 0) mask := by
  unfold domMaskOkIdx; simp only [domMaskOk_eq]
  congr 1
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun t => imp_congr_right fun ht => ?_
  have hmem : toks.getD t (Sum.inl 0) ∈ toks := by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  have hlen := har _ hmem
  cases htok : toks.getD t (Sum.inl 0) with
  | inl n =>
    have hlt : tokTag (.inl n) < 6 := (tokTag_lt_six_iff _).2 ⟨n, rfl⟩
    simp [hlt]
  | inr s =>
    rw [htok] at hlen
    have hge : ¬ tokTag (.inr s) < 6 := by cases s <;> simp [tokTag_eq, tokTag_rel]
    have hml := tokMaxLevel2_eq hlen
    have hmn := tokMinLevel2_eq hlen
    have hev0 := evalAtom2Idx_eq A hlen 0 uIdx yIdx uIdx yIdx
    have hevj := evalAtom2Idx_eq A hlen j uIdx yIdx uIdx yIdx
    have hemp : (tokArity (.inr s) == 0) = (tokVars (.inr s)).isEmpty := by
      simp only [tokArity_eq]; cases tokVars (.inr s) <;> rfl
    have hne : (tokArity (.inr s) != 0) = !(tokVars (.inr s)).isEmpty := by
      simp only [tokArity_eq]; cases tokVars (.inr s) <;> rfl
    simp only [hge, ↓reduceIte, hml, hmn, hev0, hevj, hemp, hne]

theorem pairMaskOkIdx_eq (A : FinRelStruct) {toks : List QFToken}
    (har : ∀ tok ∈ toks, (tokVars tok).length ≤ 2)
    (i uiIdx yiIdx maski j ujIdx yjIdx maskj : ℕ) :
    pairMaskOkIdx A toks i uiIdx yiIdx maski j ujIdx yjIdx maskj =
      pairMaskOk A toks i (A.univ.getD uiIdx 0) (A.univ.getD yiIdx 0) maski
        j (A.univ.getD ujIdx 0) (A.univ.getD yjIdx 0) maskj := by
  unfold pairMaskOkIdx; simp only [pairMaskOk_eq]
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun t => imp_congr_right fun ht => ?_
  have hmem : toks.getD t (Sum.inl 0) ∈ toks := by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  have hlen := har _ hmem
  cases htok : toks.getD t (Sum.inl 0) with
  | inl n =>
    have hlt : tokTag (.inl n) < 6 := (tokTag_lt_six_iff _).2 ⟨n, rfl⟩
    simp [hlt]
  | inr s =>
    rw [htok] at hlen
    have hge : ¬ tokTag (.inr s) < 6 := by cases s <;> simp [tokTag_eq, tokTag_rel]
    have hml := tokMaxLevel2_eq hlen
    have hmn := tokMinLevel2_eq hlen
    have hev := evalAtom2Idx_eq A hlen i uiIdx yiIdx ujIdx yjIdx
    have hne : (tokArity (.inr s) != 0) = !(tokVars (.inr s)).isEmpty := by
      simp only [tokArity_eq]; cases tokVars (.inr s) <;> rfl
    simp only [hge, ↓reduceIte, hml, hmn, hev, hne]

/-! ### Encoding length and logarithmic helpers -/

theorem log2_add_le_l (x y : ℕ) : Nat.log2 (x + y) ≤ Nat.log2 x + Nat.log2 y + 1 := by
  rcases Nat.eq_zero_or_pos (x + y) with h0 | hpos
  · rw [h0]; simp
  · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').2 ?_)
    have hx : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
    have hy : y < 2 ^ (Nat.log2 y + 1) := Nat.lt_log2_self
    have h1 : 2 ^ (Nat.log2 x + 1) ≤ 2 ^ (Nat.log2 x + Nat.log2 y + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (Nat.log2 y + 1) ≤ 2 ^ (Nat.log2 x + Nat.log2 y + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (Nat.log2 x + Nat.log2 y + 1) + 2 ^ (Nat.log2 x + Nat.log2 y + 1) =
        2 ^ (Nat.log2 x + Nat.log2 y + 1 + 1) := by rw [pow_succ]; ring
    omega

theorem log2_mul_le_l (x y : ℕ) : Nat.log2 (x * y) ≤ Nat.log2 x + Nat.log2 y + 2 := by
  rcases Nat.eq_zero_or_pos (x * y) with h0 | hpos
  · rw [h0]; simp
  · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').2 ?_)
    have hx : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
    have hy : y < 2 ^ (Nat.log2 y + 1) := Nat.lt_log2_self
    have h1 : x * y < 2 ^ (Nat.log2 x + 1) * 2 ^ (Nat.log2 y + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hx hy
    rw [← pow_add] at h1
    have h2 : 2 ^ (Nat.log2 x + 1 + (Nat.log2 y + 1)) ≤ 2 ^ (Nat.log2 x + Nat.log2 y + 2 + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem log2_pair_bound_l (n m : ℕ) : Nat.log2 (2 * n + 1 + m) ≤ n + Nat.log2 m + 3 := by
  have h1 := log2_add_le_l (2 * n + 1) m
  have h3_all : ∀ k : ℕ, 2 * k + 1 < 2 ^ (k + 2) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) * 2 := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
      have h2le : 4 ≤ 2 ^ (k + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      omega
  have h2 : Nat.log2 (2 * n + 1) ≤ n + 2 :=
    Nat.le_of_lt ((Nat.log2_lt (by omega : 2 * n + 1 ≠ 0)).2 (h3_all n))
  omega

theorem encNat_len_le_self_l (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

theorem blocks_le_param (I : ForestFOMCInstance) : I.sentence.blocks ≤ I.param := by
  change I.sentence.blocks ≤ (encPair encUnary encQFFormula
    (I.sentence.blocks, I.sentence.matrix)).length
  rw [length_encPair, encUnary_apply, List.length_replicate]
  omega

theorem structUniv_len_le_enc (I : ForestFOMCInstance) :
    I.struct.univ.length ≤ (encForestFOMC I).length := by
  have h1 : I.struct.univ.length ≤ (encList encNat I.struct.univ).length := by
    induction I.struct.univ with
    | nil => simp
    | cons x xs ih =>
      rw [encList_cons, List.length_append, length_frame]; simp only [List.length_cons]; omega
  have h2 : (encList encNat I.struct.univ).length ≤ (encFinRelStruct I.struct).length := by
    change _ ≤ (encPair (encList encNat) (encList (encList (encList encNat)))
      (I.struct.univ, I.struct.rels)).length
    rw [length_encPair]; dsimp only; omega
  have h3 : (encFinRelStruct I.struct).length ≤ (encForestFOMC I).length := by
    change _ ≤ (encPair encFinRelStruct encForallGuided (I.struct, I.sentence)).length
    rw [length_encPair]; dsimp only; omega
  omega

theorem univ_elem_len_le_enc (I : ForestFOMCInstance) (i : ℕ) :
    (encNat (I.struct.univ.getD i 0)).length ≤ (encForestFOMC I).length := by
  have hmem_le : ∀ (l : List ℕ) (x : ℕ), x ∈ l → (encNat x).length ≤ (encList encNat l).length := by
    intro l x hx
    induction l with
    | nil => exact False.elim (List.not_mem_nil hx)
    | cons a as ih =>
      rw [encList_cons, List.length_append, length_frame]
      rcases List.mem_cons.1 hx with rfl | htl
      · omega
      · have := ih htl; omega
  have h1 : (encNat (I.struct.univ.getD i 0)).length ≤ (encList encNat I.struct.univ).length := by
    by_cases hi : i < I.struct.univ.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hmem_le _ _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp [encNat_apply]
  have h2 : (encList encNat I.struct.univ).length ≤ (encFinRelStruct I.struct).length := by
    change _ ≤ (encPair (encList encNat) (encList (encList (encList encNat)))
      (I.struct.univ, I.struct.rels)).length
    rw [length_encPair]; dsimp only; omega
  have h3 : (encFinRelStruct I.struct).length ≤ (encForestFOMC I).length := by
    change _ ≤ (encPair encFinRelStruct encForallGuided (I.struct, I.sentence)).length
    rw [length_encPair]; dsimp only; omega
  omega

theorem encNat_le_log2_enc (I : ForestFOMCInstance) {x : ℕ}
    (hx : x ≤ (encForestFOMC I).length) :
    (encNat x).length ≤ Nat.log2 (encForestFOMC I).length + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have h1 : (encForestFOMC I).length < 2 ^ (Nat.log2 (encForestFOMC I).length + 1) :=
    Nat.lt_log2_self
  omega

theorem depthInStructIdx_le (A : FinRelStruct) (i : ℕ) :
    depthInStructIdx A i ≤ A.univ.length := by
  simp only [depthInStructIdx_unfold_eq]
  cases h : (List.range A.univ.length).filter _ with
  | nil => exact le_rfl
  | cons a tl =>
    have ha : a ∈ (List.range A.univ.length).filter _ := h ▸ List.mem_cons_self
    exact Nat.le_of_lt (List.mem_range.1 (List.mem_filter.1 ha).1)

theorem iter_parentStructIdx_le (A : FinRelStruct) (m i : ℕ) :
    (parentStructIdx A)^[m] (min i A.univ.length) ≤ A.univ.length := by
  induction m with
  | zero => exact Nat.min_le_right _ _
  | succ m _ =>
    rw [Function.iterate_succ_apply']
    simp only [parentStructIdx_eq]
    cases h : (List.range A.univ.length).filter _ with
    | nil => exact Nat.min_le_right _ _
    | cons a tl =>
      have ha : a ∈ (List.range A.univ.length).filter _ := h ▸ List.mem_cons_self
      exact Nat.le_of_lt (List.mem_range.1 (List.mem_filter.1 ha).1)

/-! ### `ComputableInSpace` lemmas for `domMaskOkIdx` and `pairMaskOkIdx` -/

theorem budget_natMax {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => max (a x) (b x)) encIn encNat Bs :=
  (ComputableInSpace.budget_ite (budget_natLe ha hb) hb ha).of_enc_eq fun x => by
    by_cases h : a x ≤ b x
    · simp only [h, decide_true, ↓reduceIte, Nat.max_eq_right h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.max_eq_left (Nat.le_of_not_ge h)]

theorem budget_natMin {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => min (a x) (b x)) encIn encNat Bs :=
  (ComputableInSpace.budget_ite (budget_natLe ha hb) ha hb).of_enc_eq fun x => by
    by_cases h : a x ≤ b x
    · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.min_eq_right (Nat.le_of_not_ge h)]

private theorem budget_lookupVar2 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {fi fxi fyi fxj fyj fv : α → ℕ}
    (hi : ComputableInSpace fi encIn encNat Bs)
    (hxi : ComputableInSpace fxi encIn encNat Bs)
    (hyi : ComputableInSpace fyi encIn encNat Bs)
    (hxj : ComputableInSpace fxj encIn encNat Bs)
    (hyj : ComputableInSpace fyj encIn encNat Bs)
    (hv : ComputableInSpace fv encIn encNat Bs) :
    ComputableInSpace (fun x => lookupVar2 (fi x) (fxi x) (fyi x) (fxj x) (fyj x) (fv x))
      encIn encNat Bs := by
  have h2 := ComputableInSpace.budget_const (encIn := encIn) (encB := encNat) (Bs := Bs) 2
  have h0 := ComputableInSpace.budget_const (encIn := encIn) (encB := encNat) (Bs := Bs) 0
  have hdiv := ComputableInSpace.budget_natDiv hv h2
  have hmod := ComputableInSpace.budget_natMod hv h2
  have heqi := ComputableInSpace.budget_natEq hdiv hi
  have heq0 := ComputableInSpace.budget_natEq hmod h0
  exact (ComputableInSpace.budget_ite heqi
    (ComputableInSpace.budget_ite heq0 hxi hyi)
    (ComputableInSpace.budget_ite heq0 hxj hyj)).of_enc_eq fun x => by
      simp only [lookupVar2_eq]
      by_cases h1 : fv x / 2 = fi x <;> by_cases h2' : fv x % 2 = 0 <;> simp [h1, h2']

private theorem inSpace_evalAtom2Idx {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {fI : α → ForestFOMCInstance} {ft fi fxi fyi fxj fyj : α → ℕ} {cB : ℕ}
    (hI : ComputableInLogSpace fI encIn encForestFOMC)
    (ht : ComputableInSpace ft encIn encNat Bs)
    (hi : ComputableInSpace fi encIn encNat Bs)
    (hxi : ComputableInSpace fxi encIn encNat Bs)
    (hyi : ComputableInSpace fyi encIn encNat Bs)
    (hxj : ComputableInSpace fxj encIn encNat Bs)
    (hyj : ComputableInSpace fyj encIn encNat Bs)
    (hparam : ∀ x, (fI x).param ≤ cB * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ cB * (Bs x + 1)) :
    ComputableInSpace
      (fun x => evalAtom2Idx (fI x).struct
        ((fI x).sentence.matrix.toTokens.getD (ft x) (Sum.inl 0))
        (fi x) (fxi x) (fyi x) (fxj x) (fyj x))
      encIn encBool Bs := by
  have harg1 := ComputableInLogSpace.pair (ComputableInLogSpace.fst encUnary encIn)
    (hI.comp (ComputableInLogSpace.snd encUnary encIn))
  have htag := inSpace_of_logSpace1 ht (logSpace_instTokTag.comp harg1) hlog (cout := 3) fun x => by
    have := (tok_fields_len_le (fI x) (ft x)).1; dsimp only [Function.comp_apply]; omega
  have har := inSpace_of_logSpace1 ht (logSpace_instTokArity.comp harg1) hlog
    (cout := cB + 5) fun x => by
      have h1 := (tok_fields_len_le (fI x) (ft x)).2.1
      have h2 := hparam x
      dsimp only [Function.comp_apply]
      have : (cB + 5) * (Bs x + 1) = cB * (Bs x + 1) + 5 * Bs x + 5 := by ring
      omega
  have hrel := inSpace_of_logSpace1 ht (logSpace_instTokRel.comp harg1) hlog
    (cout := cB + 5) fun x => by
      have h1 := (tok_fields_len_le (fI x) (ft x)).2.2.1
      have h2 := hparam x
      dsimp only [Function.comp_apply]
      have : (cB + 5) * (Bs x + 1) = cB * (Bs x + 1) + 5 * Bs x + 5 := by ring
      omega
  have hv0 := inSpace_of_logSpace1 ht (logSpace_instTokVar0.comp harg1) hlog
    (cout := cB + 5) fun x => by
      have h1 := (tok_fields_len_le (fI x) (ft x)).2.2.2.1
      have h2 := hparam x
      dsimp only [Function.comp_apply]
      have : (cB + 5) * (Bs x + 1) = cB * (Bs x + 1) + 5 * Bs x + 5 := by ring
      omega
  have hv1 := inSpace_of_logSpace1 ht (logSpace_instTokVar1.comp harg1) hlog
    (cout := cB + 5) fun x => by
      have h1 := (tok_fields_len_le (fI x) (ft x)).2.2.2.2
      have h2 := hparam x
      dsimp only [Function.comp_apply]
      have : (cB + 5) * (Bs x + 1) = cB * (Bs x + 1) + 5 * Bs x + 5 := by ring
      omega
  have ha0 := budget_lookupVar2 hi hxi hyi hxj hyj hv0
  have ha1 := budget_lookupVar2 hi hxi hyi hxj hyj hv1
  have harg2 : ComputableInLogSpace
      (fun q : ℕ × (ℕ × α) => (q.1, (q.2.1, fI q.2.2)))
      (encPair encUnary (encPair encUnary encIn))
      (encPair encUnary (encPair encUnary encForestFOMC)) :=
    ComputableInLogSpace.pair (ComputableInLogSpace.fst encUnary (encPair encUnary encIn))
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encUnary encIn).comp
          (ComputableInLogSpace.snd encUnary (encPair encUnary encIn)))
        (hI.comp ((ComputableInLogSpace.snd encUnary encIn).comp
          (ComputableInLogSpace.snd encUnary (encPair encUnary encIn)))))
  have heq_sp := inSpace_of_logSpace2 ha0 ha1 (logSpace_instEqUnivAt.comp harg2) hlog
    (cout := 1) fun _ => by simp [encBool_apply]
  have harg4 : ComputableInLogSpace
      (fun q : ℕ × (ℕ × (ℕ × (ℕ × α))) => (q.1, (q.2.1, (q.2.2.1, (q.2.2.2.1, fI q.2.2.2.2)))))
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encIn))))
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encForestFOMC)))) :=
    let e1 := encPair encUnary encIn
    let e2 := encPair encUnary e1
    let e3 := encPair encUnary e2
    ComputableInLogSpace.pair (ComputableInLogSpace.fst encUnary e3)
      (ComputableInLogSpace.pair ((ComputableInLogSpace.fst encUnary e2).comp
          (ComputableInLogSpace.snd encUnary e3))
        (ComputableInLogSpace.pair ((ComputableInLogSpace.fst encUnary e1).comp
            ((ComputableInLogSpace.snd encUnary e2).comp (ComputableInLogSpace.snd encUnary e3)))
          (ComputableInLogSpace.pair ((ComputableInLogSpace.fst encUnary encIn).comp
              ((ComputableInLogSpace.snd encUnary e1).comp
                ((ComputableInLogSpace.snd encUnary e2).comp
                  (ComputableInLogSpace.snd encUnary e3))))
            (hI.comp ((ComputableInLogSpace.snd encUnary encIn).comp
              ((ComputableInLogSpace.snd encUnary e1).comp
                ((ComputableInLogSpace.snd encUnary e2).comp
                  (ComputableInLogSpace.snd encUnary e3))))))))
  have hrel_sp := inSpace_of_logSpace4 hrel har ha0 ha1 (logSpace_instHoldsAt2.comp harg4) hlog
    (cout := 1) fun _ => by simp [encBool_apply]
  exact (ComputableInSpace.budget_ite
    (ComputableInSpace.budget_natEq htag (ComputableInSpace.budget_const 6))
    heq_sp
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natEq htag (ComputableInSpace.budget_const 7))
      hrel_sp (ComputableInSpace.budget_const false))).of_enc_eq fun x => by
    unfold evalAtom2Idx
    dsimp only [Function.comp_apply]
    by_cases h6 : tokTag ((fI x).sentence.matrix.toTokens.getD (ft x) (Sum.inl 0)) = 6
    · simp only [h6, decide_true, ↓reduceIte]
    · by_cases h7 : tokTag ((fI x).sentence.matrix.toTokens.getD (ft x) (Sum.inl 0)) = 7
      · simp
      · simp only [h6, h7, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem lift_snd_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {f : α → ℕ}
    {cB : ℕ} (hf : ComputableInSpace f encIn encNat Bs)
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ cB * (Bs x + 1)) :
    ComputableInSpace (fun q : ℕ × α => f q.2) (encPair encNat encIn) encNat
      fun q => (encNat q.1).length + Bs q.2 + 1 :=
  inSpace_comp_logSpace (ComputableInLogSpace.snd encNat encIn) hf (cB := cB + 3)
    (fun q => by
      have h1 := log2_pair_bound_l (encNat q.1).length (encIn q.2).length
      have h2 := hlog q.2
      simp only [length_encPair]
      have : (cB + 3) * ((encNat q.1).length + Bs q.2 + 1 + 1) =
          cB * (Bs q.2 + 1) + cB * (encNat q.1).length + cB +
          3 * (encNat q.1).length + 3 * Bs q.2 + 6 := by ring
      omega)
    (fun q => by
      have h2 := hlog q.2
      have : (cB + 3) * ((encNat q.1).length + Bs q.2 + 1 + 1) =
          cB * (Bs q.2 + 1) + cB * (encNat q.1).length + cB +
          3 * (encNat q.1).length + 3 * Bs q.2 + 6 := by ring
      omega)
    (fun q => by
      have : (cB + 3) * ((encNat q.1).length + Bs q.2 + 1 + 1) =
          cB * (encNat q.1).length + cB * Bs q.2 + 2 * cB +
          3 * (encNat q.1).length + 3 * Bs q.2 + 6 := by ring
      omega)

theorem inSpace_domMaskOkIdx {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {fI : α → ForestFOMCInstance} {fj fuIdx fyIdx fmask : α → ℕ} {cB : ℕ}
    (hI : ComputableInLogSpace fI encIn encForestFOMC)
    (hj : ComputableInSpace fj encIn encNat Bs)
    (hu : ComputableInSpace fuIdx encIn encNat Bs)
    (hy : ComputableInSpace fyIdx encIn encNat Bs)
    (hmask : ComputableInSpace fmask encIn encNat Bs)
    (hparam : ∀ x, (fI x).param ≤ cB * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ cB * (Bs x + 1)) :
    ComputableInSpace
      (fun x => domMaskOkIdx (fI x).struct (fI x).sentence.matrix.toTokens
        (fI x).sentence.blocks (fj x) (fuIdx x) (fyIdx x) (fmask x))
      encIn encBool Bs := by
  have hm_sp : ComputableInSpace (fun x => (fI x).sentence.matrix.toTokens.length)
      encIn encNat Bs :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary
        ((ComputableInLogSpace.listLength.comp (logSpace_sentToks.comp logSpace_instSent)).comp hI))
      hlog (cout := cB) fun x => by
        have h1 := toks_length_le_param (fI x)
        have h2 := encNat_len_le_self_l (fI x).sentence.matrix.toTokens.length
        have h3 := hparam x
        omega
  have hk_sp : ComputableInSpace (fun x => (fI x).sentence.blocks) encIn encNat Bs :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary ((logSpace_sentBlocks.comp logSpace_instSent).comp hI))
      hlog (cout := cB) fun x => by
        have h1 := blocks_le_param (fI x)
        have h2 := encNat_len_le_self_l (fI x).sentence.blocks
        have h3 := hparam x
        omega
  let encQ := encPair encNat encIn
  let Bq : ℕ × α → ℕ := fun q => (encNat q.1).length + Bs q.2 + 1
  have hlogQ : ∀ q, Nat.log2 (encQ q).length ≤ (cB + 3) * (Bq q + 1) := by
    intro q
    have h1 := log2_pair_bound_l (encNat q.1).length (encIn q.2).length
    have h2 := hlog q.2
    simp only [encQ, length_encPair, Bq]
    have : (cB + 3) * ((encNat q.1).length + Bs q.2 + 1 + 1) =
        cB * (Bs q.2 + 1) + cB * (encNat q.1).length + cB +
        3 * (encNat q.1).length + 3 * Bs q.2 + 6 := by ring
    omega
  have hparamQ : ∀ q : ℕ × α, (fI q.2).param ≤ (cB + 3) * (Bq q + 1) := by
    intro q; have := hparam q.2; dsimp only [Bq]
    have : (cB + 3) * ((encNat q.1).length + Bs q.2 + 1 + 1) =
        cB * (Bs q.2 + 1) + cB * (encNat q.1).length + cB +
        3 * (encNat q.1).length + 3 * Bs q.2 + 6 := by ring
    omega
  have hIQ := hI.comp (ComputableInLogSpace.snd encNat encIn)
  have htQ : ComputableInSpace (fun q : ℕ × α => q.1) encQ encNat Bq :=
    inSpace_of_logSpace (ComputableInLogSpace.fst encNat encIn) hlogQ (cout := 1) fun q => by
      dsimp only [Bq]; omega
  have hjQ := lift_snd_inSpace hj hlog
  have huQ := lift_snd_inSpace hu hlog
  have hyQ := lift_snd_inSpace hy hlog
  have hmaskQ := lift_snd_inSpace hmask hlog
  have harg1 := ComputableInLogSpace.pair (ComputableInLogSpace.fst encUnary encQ)
    (hIQ.comp (ComputableInLogSpace.snd encUnary encQ))
  have htag : ComputableInSpace
      (fun q : ℕ × α => tokTag ((fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)))
      encQ encNat Bq :=
    inSpace_of_logSpace1 htQ (logSpace_instTokTag.comp harg1) hlogQ (cout := 3) fun q => by
      have := (tok_fields_len_le (fI q.2) q.1).1; dsimp only [Function.comp_apply]; omega
  have har : ComputableInSpace
      (fun q : ℕ × α => tokArity ((fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)))
      encQ encNat Bq :=
    inSpace_of_logSpace1 htQ (logSpace_instTokArity.comp harg1) hlogQ
      (cout := cB + 8) fun q => by
        have h1 := (tok_fields_len_le (fI q.2) q.1).2.1; have h2 := hparamQ q
        dsimp only [Function.comp_apply]
        have : (cB + 8) * (Bq q + 1) = (cB + 3) * (Bq q + 1) + 5 * Bq q + 5 := by ring
        omega
  have hv0 := inSpace_of_logSpace1 htQ (logSpace_instTokVar0.comp harg1) hlogQ
    (cout := cB + 8) fun q => by
      have h1 := (tok_fields_len_le (fI q.2) q.1).2.2.2.1; have h2 := hparamQ q
      dsimp only [Function.comp_apply]
      have : (cB + 8) * (Bq q + 1) = (cB + 3) * (Bq q + 1) + 5 * Bq q + 5 := by ring
      omega
  have hv1 := inSpace_of_logSpace1 htQ (logSpace_instTokVar1.comp harg1) hlogQ
    (cout := cB + 8) fun q => by
      have h1 := (tok_fields_len_le (fI q.2) q.1).2.2.2.2; have h2 := hparamQ q
      dsimp only [Function.comp_apply]
      have : (cB + 8) * (Bq q + 1) = (cB + 3) * (Bq q + 1) + 5 * Bq q + 5 := by ring
      omega
  have h2c := ComputableInSpace.budget_const (encIn := encQ) (encB := encNat) (Bs := Bq) 2
  have hv0d := ComputableInSpace.budget_natDiv hv0 h2c
  have hv1d := ComputableInSpace.budget_natDiv hv1 h2c
  have hml : ComputableInSpace
      (fun q : ℕ × α => tokMaxLevel2 ((fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)))
      encQ encNat Bq :=
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natEq har (ComputableInSpace.budget_const 0))
      (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq har (ComputableInSpace.budget_const 1))
        hv0d (budget_natMax hv0d hv1d))).of_enc_eq fun q => by
      unfold tokMaxLevel2; dsimp only [Function.comp_apply]
      split_ifs <;> simp_all
  have hmn : ComputableInSpace
      (fun q : ℕ × α => tokMinLevel2 ((fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)))
      encQ encNat Bq :=
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natEq har (ComputableInSpace.budget_const 0))
      (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq har (ComputableInSpace.budget_const 1))
        hv0d (budget_natMin hv0d hv1d))).of_enc_eq fun q => by
      unfold tokMinLevel2; dsimp only [Function.comp_apply]
      split_ifs <;> simp_all
  have hbit := budget_testBit hmaskQ htQ
  have hev0 := inSpace_evalAtom2Idx hIQ htQ (ComputableInSpace.budget_const 0)
    huQ hyQ huQ hyQ hparamQ hlogQ
  have hevj := inSpace_evalAtom2Idx hIQ htQ hjQ huQ hyQ huQ hyQ hparamQ hlogQ
  have hbody : ComputableInSpace
      (fun q : ℕ × α =>
        let tok := (fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)
        let tag := tokTag tok
        if tag < 6 then !(fmask q.2).testBit q.1
        else
          let ar := tokArity tok
          let ml := tokMaxLevel2 tok
          let mn := tokMinLevel2 tok
          if ml > fj q.2 then !(fmask q.2).testBit q.1
          else if ar == 0 && fj q.2 == 0 then
            (fmask q.2).testBit q.1 == evalAtom2Idx (fI q.2).struct tok 0 (fuIdx q.2) (fyIdx q.2)
              (fuIdx q.2) (fyIdx q.2)
          else if ar != 0 && ml == fj q.2 && mn == fj q.2 then
            (fmask q.2).testBit q.1 == evalAtom2Idx (fI q.2).struct tok (fj q.2) (fuIdx q.2)
              (fyIdx q.2) (fuIdx q.2) (fyIdx q.2)
          else true)
      encQ encBool Bq := by
    have har0 := ComputableInSpace.budget_natEq har (ComputableInSpace.budget_const 0)
    have hj0 := ComputableInSpace.budget_natEq hjQ (ComputableInSpace.budget_const 0)
    exact (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natLt htag (ComputableInSpace.budget_const 6))
      (budget_boolNot hbit)
      (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hjQ hml)
        (budget_boolNot hbit)
        (ComputableInSpace.budget_ite (budget_boolAnd har0 hj0)
          (budget_boolEq hbit hev0)
          (ComputableInSpace.budget_ite
            (budget_boolAnd (budget_boolAnd (budget_boolNot har0)
              (ComputableInSpace.budget_natEq hml hjQ))
              (ComputableInSpace.budget_natEq hmn hjQ))
            (budget_boolEq hbit hevj)
            (ComputableInSpace.budget_const true))))).of_enc_eq fun q => by
      simp only [Function.comp_apply]
      set tok := (fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)
      by_cases h1 : tokTag tok < 6
      · simp only [h1, decide_true, ↓reduceIte]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : fj q.2 < tokMaxLevel2 tok
        · simp only [h2, decide_true, ↓reduceIte]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : tokArity tok = 0 ∧ fj q.2 = 0
          · simp [h3.1, h3.2]
          · have h3b : (decide (tokArity tok = 0) && decide (fj q.2 = 0)) = false := by
              simp; omega
            have h3b' : ((tokArity tok == 0) && (fj q.2 == 0)) = false := by
              simp; omega
            simp only [h3b, h3b', Bool.false_eq_true, ↓reduceIte]
            have h4eq : ((!decide (tokArity tok = 0) && decide (tokMaxLevel2 tok = fj q.2)) &&
                  decide (tokMinLevel2 tok = fj q.2)) =
                (((tokArity tok != 0) && (tokMaxLevel2 tok == fj q.2)) &&
                  (tokMinLevel2 tok == fj q.2)) :=
              Bool.eq_iff_iff.2 (by simp)
            rw [h4eq]
  have hall := inSpace_allRange hm_sp hbody hlog
  have hev := inSpace_evalToksRev hI hmask hparam hlog
  have hmat := ComputableInSpace.budget_ite
    (ComputableInSpace.budget_natEq (ComputableInSpace.budget_natSucc hj) hk_sp)
    hev (ComputableInSpace.budget_const true)
  refine (budget_boolAnd hall hmat).of_enc_eq fun x => congrArg encBool ?_
  unfold domMaskOkIdx
  by_cases h : fj x + 1 = (fI x).sentence.blocks <;> simp [h]

theorem inSpace_pairMaskOkIdx {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {fI : α → ForestFOMCInstance}
    {fi fui fyi fmaski fj fuj fyj fmaskj : α → ℕ} {cB : ℕ}
    (hI : ComputableInLogSpace fI encIn encForestFOMC)
    (hi : ComputableInSpace fi encIn encNat Bs)
    (hui : ComputableInSpace fui encIn encNat Bs)
    (hyi : ComputableInSpace fyi encIn encNat Bs)
    (hmaski : ComputableInSpace fmaski encIn encNat Bs)
    (hj : ComputableInSpace fj encIn encNat Bs)
    (huj : ComputableInSpace fuj encIn encNat Bs)
    (hyj : ComputableInSpace fyj encIn encNat Bs)
    (hmaskj : ComputableInSpace fmaskj encIn encNat Bs)
    (hparam : ∀ x, (fI x).param ≤ cB * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ cB * (Bs x + 1)) :
    ComputableInSpace
      (fun x => pairMaskOkIdx (fI x).struct (fI x).sentence.matrix.toTokens
        (fi x) (fui x) (fyi x) (fmaski x) (fj x) (fuj x) (fyj x) (fmaskj x))
      encIn encBool Bs := by
  have hm_sp : ComputableInSpace (fun x => (fI x).sentence.matrix.toTokens.length)
      encIn encNat Bs :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary
        ((ComputableInLogSpace.listLength.comp (logSpace_sentToks.comp logSpace_instSent)).comp hI))
      hlog (cout := cB) fun x => by
        have h1 := toks_length_le_param (fI x)
        have h2 := encNat_len_le_self_l (fI x).sentence.matrix.toTokens.length
        have h3 := hparam x
        omega
  let encQ := encPair encNat encIn
  let Bq : ℕ × α → ℕ := fun q => (encNat q.1).length + Bs q.2 + 1
  have hlogQ : ∀ q, Nat.log2 (encQ q).length ≤ (cB + 3) * (Bq q + 1) := by
    intro q
    have h1 := log2_pair_bound_l (encNat q.1).length (encIn q.2).length
    have h2 := hlog q.2
    simp only [encQ, length_encPair, Bq]
    have : (cB + 3) * ((encNat q.1).length + Bs q.2 + 1 + 1) =
        cB * (Bs q.2 + 1) + cB * (encNat q.1).length + cB +
        3 * (encNat q.1).length + 3 * Bs q.2 + 6 := by ring
    omega
  have hparamQ : ∀ q : ℕ × α, (fI q.2).param ≤ (cB + 3) * (Bq q + 1) := by
    intro q; have := hparam q.2; dsimp only [Bq]
    have : (cB + 3) * ((encNat q.1).length + Bs q.2 + 1 + 1) =
        cB * (Bs q.2 + 1) + cB * (encNat q.1).length + cB +
        3 * (encNat q.1).length + 3 * Bs q.2 + 6 := by ring
    omega
  have hIQ := hI.comp (ComputableInLogSpace.snd encNat encIn)
  have htQ : ComputableInSpace (fun q : ℕ × α => q.1) encQ encNat Bq :=
    inSpace_of_logSpace (ComputableInLogSpace.fst encNat encIn) hlogQ (cout := 1) fun q => by
      dsimp only [Bq]; omega
  have hiQ := lift_snd_inSpace hi hlog
  have huiQ := lift_snd_inSpace hui hlog
  have hyiQ := lift_snd_inSpace hyi hlog
  have hmiQ := lift_snd_inSpace hmaski hlog
  have hjQ := lift_snd_inSpace hj hlog
  have hujQ := lift_snd_inSpace huj hlog
  have hyjQ := lift_snd_inSpace hyj hlog
  have hmjQ := lift_snd_inSpace hmaskj hlog
  have harg1 := ComputableInLogSpace.pair (ComputableInLogSpace.fst encUnary encQ)
    (hIQ.comp (ComputableInLogSpace.snd encUnary encQ))
  have htag : ComputableInSpace
      (fun q : ℕ × α => tokTag ((fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)))
      encQ encNat Bq :=
    inSpace_of_logSpace1 htQ (logSpace_instTokTag.comp harg1) hlogQ (cout := 3) fun q => by
      have := (tok_fields_len_le (fI q.2) q.1).1; dsimp only [Function.comp_apply]; omega
  have har : ComputableInSpace
      (fun q : ℕ × α => tokArity ((fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)))
      encQ encNat Bq :=
    inSpace_of_logSpace1 htQ (logSpace_instTokArity.comp harg1) hlogQ
      (cout := cB + 8) fun q => by
        have h1 := (tok_fields_len_le (fI q.2) q.1).2.1; have h2 := hparamQ q
        dsimp only [Function.comp_apply]
        have : (cB + 8) * (Bq q + 1) = (cB + 3) * (Bq q + 1) + 5 * Bq q + 5 := by ring
        omega
  have hv0 := inSpace_of_logSpace1 htQ (logSpace_instTokVar0.comp harg1) hlogQ
    (cout := cB + 8) fun q => by
      have h1 := (tok_fields_len_le (fI q.2) q.1).2.2.2.1; have h2 := hparamQ q
      dsimp only [Function.comp_apply]
      have : (cB + 8) * (Bq q + 1) = (cB + 3) * (Bq q + 1) + 5 * Bq q + 5 := by ring
      omega
  have hv1 := inSpace_of_logSpace1 htQ (logSpace_instTokVar1.comp harg1) hlogQ
    (cout := cB + 8) fun q => by
      have h1 := (tok_fields_len_le (fI q.2) q.1).2.2.2.2; have h2 := hparamQ q
      dsimp only [Function.comp_apply]
      have : (cB + 8) * (Bq q + 1) = (cB + 3) * (Bq q + 1) + 5 * Bq q + 5 := by ring
      omega
  have h2c := ComputableInSpace.budget_const (encIn := encQ) (encB := encNat) (Bs := Bq) 2
  have hv0d := ComputableInSpace.budget_natDiv hv0 h2c
  have hv1d := ComputableInSpace.budget_natDiv hv1 h2c
  have hml : ComputableInSpace
      (fun q : ℕ × α => tokMaxLevel2 ((fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)))
      encQ encNat Bq :=
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natEq har (ComputableInSpace.budget_const 0))
      (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq har (ComputableInSpace.budget_const 1))
        hv0d (budget_natMax hv0d hv1d))).of_enc_eq fun q => by
      unfold tokMaxLevel2; dsimp only [Function.comp_apply]
      split_ifs <;> simp_all
  have hmn : ComputableInSpace
      (fun q : ℕ × α => tokMinLevel2 ((fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)))
      encQ encNat Bq :=
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natEq har (ComputableInSpace.budget_const 0))
      (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq har (ComputableInSpace.budget_const 1))
        hv0d (budget_natMin hv0d hv1d))).of_enc_eq fun q => by
      unfold tokMinLevel2; dsimp only [Function.comp_apply]
      split_ifs <;> simp_all
  have hbi := budget_testBit hmiQ htQ
  have hbj := budget_testBit hmjQ htQ
  have hev := inSpace_evalAtom2Idx hIQ htQ hiQ huiQ hyiQ hujQ hyjQ hparamQ hlogQ
  have har0 := ComputableInSpace.budget_natEq har (ComputableInSpace.budget_const 0)
  have hbody : ComputableInSpace
      (fun q : ℕ × α =>
        let tok := (fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)
        let tag := tokTag tok
        if tag < 6 then true
        else
          let ar := tokArity tok
          let ml := tokMaxLevel2 tok
          let mn := tokMinLevel2 tok
          if ml ≤ fi q.2 then (fmaskj q.2).testBit q.1 == (fmaski q.2).testBit q.1
          else if ar != 0 && mn == fi q.2 && ml == fj q.2 then
            (fmaskj q.2).testBit q.1 ==
              evalAtom2Idx (fI q.2).struct tok (fi q.2) (fui q.2) (fyi q.2) (fuj q.2) (fyj q.2)
          else true)
      encQ encBool Bq :=
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natLt htag (ComputableInSpace.budget_const 6))
      (ComputableInSpace.budget_const true)
      (ComputableInSpace.budget_ite (budget_natLe hml hiQ)
        (budget_boolEq hbj hbi)
        (ComputableInSpace.budget_ite
          (budget_boolAnd (budget_boolAnd (budget_boolNot har0)
            (ComputableInSpace.budget_natEq hmn hiQ))
            (ComputableInSpace.budget_natEq hml hjQ))
          (budget_boolEq hbj hev)
          (ComputableInSpace.budget_const true)))).of_enc_eq fun q => by
      simp only [Function.comp_apply]
      set tok := (fI q.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)
      by_cases h1 : tokTag tok < 6
      · simp only [h1, decide_true, ↓reduceIte]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : tokMaxLevel2 tok ≤ fi q.2
        · simp only [h2, decide_true, ↓reduceIte]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h3eq : ((!decide (tokArity tok = 0) && decide (tokMinLevel2 tok = fi q.2)) &&
                decide (tokMaxLevel2 tok = fj q.2)) =
              (((tokArity tok != 0) && (tokMinLevel2 tok == fi q.2)) &&
                (tokMaxLevel2 tok == fj q.2)) :=
            Bool.eq_iff_iff.2 (by simp)
          rw [h3eq]
  exact inSpace_allRange hm_sp hbody hlog

end

end Papers.arxiv_2208_12543
