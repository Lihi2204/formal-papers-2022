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

public import Papers.arxiv_2208_14729.NormalForm
public import Papers.arxiv_2208_14729.SegmentTreeRAM

/-!
# Mask-Based Tape Representation for `NrNFAwtl` Segment-Tree Simulation

This module bridges the list-based configuration semantics of `NrNFAwtl` (`Defs.lean`) with the
boolean-mask / per-letter successor-query semantics (`SegmentTreeRAM.lean`) used by the
`O(n log n)` word-RAM and `O(n (log n)^2)` logarithmic-cost RAM simulators in `ComplexityDet.lean`
and `Complexity.lean`.

## Main definitions

* `encodeWord`: encodes a word `w : List α` over an enumerated finite alphabet `eα : α ≃ Fin k` as
  a `List ℕ` of letter codes `< k`.
* `maskRange`: extracts the subword of active positions in `[lo, lo + len)` for a boolean mask
  `alive : ℕ → Bool`.
* `letterAct`: per-letter active-position indicator array for letter `c : Fin k`.
* `minNextGe`: iterative minimum of `nextGeSpec` over all non-translucent letters `c : Fin k`.
* `maskConfig`: the `NrNFAwtl.Config` represented by `(w, alive, head, q)`.

## Main results

* `minNextGe_eq_M_iff` and `minNextGe_lt_M`: exact characterization of the first non-translucent
  active position at or to the right of `head`.
* `maskConfig_step_read_iff` and `maskConfig_step_end_iff`: exact one-step correspondence between
  `NrNFAwtl.Step` and mask deletion / head advancement / sweep restart.
-/

public section

namespace Papers.arxiv_2208_14729

/-! ## Word Encoding and Active-Bit Subwords -/

/-- Encode a word over an enumerated alphabet `eα : α ≃ Fin k` as a list of naturals `< k`. -/
def encodeWord {α : Type*} {k : ℕ} (eα : α ≃ Fin k) (w : List α) : List ℕ :=
  w.map fun a => (eα a).val

/-- `encodeWord` preserves length. -/
theorem encodeWord_length {α : Type*} {k : ℕ} (eα : α ≃ Fin k) (w : List α) :
    (encodeWord eα w).length = w.length :=
  List.length_map _

/-- Every entry of `encodeWord eα w` is strictly below `k`. -/
theorem encodeWord_lt {α : Type*} {k : ℕ} (eα : α ≃ Fin k) (w : List α) :
    ∀ v ∈ encodeWord eα w, v < k := by
  intro v hv
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  exact (eα a).isLt

/-- Indexing into `encodeWord eα w`. -/
theorem encodeWord_getElem? {α : Type*} {k : ℕ} (eα : α ≃ Fin k) (w : List α) (i : ℕ) :
    (encodeWord eα w)[i]? = w[i]?.map (fun a => (eα a).val) :=
  List.getElem?_map

/-- `getD` into `encodeWord eα w` at an in-bounds index `i < w.length`. -/
theorem encodeWord_getD {α : Type*} {k : ℕ} (eα : α ≃ Fin k) (w : List α) {i : ℕ}
    (hi : i < w.length) :
    (encodeWord eα w).getD i 0 = (eα w[i]).val := by
  rw [List.getD_eq_getElem?_getD, encodeWord_getElem?, List.getElem?_eq_getElem hi]
  rfl

/-- Extract the subword of `w` at indices `i ∈ [lo, lo + len)` where `alive i = true`. -/
def maskRange {α : Type*} (w : List α) (alive : ℕ → Bool) (lo : ℕ) : ℕ → List α
  | 0 => []
  | len + 1 =>
    (match w[lo]? with
     | some a => if alive lo then [a] else []
     | none => []) ++ maskRange w alive (lo + 1) len

/-- `maskRange` of length `0` is empty. -/
theorem maskRange_zero {α : Type*} (w : List α) (alive : ℕ → Bool) (lo : ℕ) :
    maskRange w alive lo 0 = [] := by rfl

/-- `maskRange` of length `1`. -/
theorem maskRange_one {α : Type*} (w : List α) (alive : ℕ → Bool) (lo : ℕ) :
    maskRange w alive lo 1 =
      match w[lo]? with
      | some a => if alive lo then [a] else []
      | none => [] := by
  rw [maskRange, maskRange_zero, List.append_nil]
  cases w[lo]? <;> rfl

/-- Splitting `maskRange` across adjacent intervals. -/
theorem maskRange_add {α : Type*} (w : List α) (alive : ℕ → Bool) (lo len₁ len₂ : ℕ) :
    maskRange w alive lo (len₁ + len₂) =
      maskRange w alive lo len₁ ++ maskRange w alive (lo + len₁) len₂ := by
  induction len₁ generalizing lo with
  | zero => simp [maskRange]
  | succ len₁ ih =>
    rw [show len₁ + 1 + len₂ = (len₁ + len₂) + 1 by omega]
    simp only [maskRange, List.append_assoc]
    congr 1
    rw [ih (lo + 1), show lo + 1 + len₁ = lo + (len₁ + 1) by omega]

/-- `maskRange` agrees when two masks agree on `[lo, lo + len)`. -/
theorem maskRange_congr {α : Type*} (w : List α) {a₁ a₂ : ℕ → Bool} {lo len : ℕ}
    (h : ∀ i, lo ≤ i → i < lo + len → a₁ i = a₂ i) :
    maskRange w a₁ lo len = maskRange w a₂ lo len := by
  induction len generalizing lo with
  | zero => rfl
  | succ len ih =>
    simp only [maskRange, h lo le_rfl (by omega)]
    congr 1
    exact ih (fun i h1 h2 => h i (by omega) (by omega))

/-- Updating `alive` outside `[lo, lo + len)` preserves `maskRange`. -/
theorem maskRange_update_of_not_mem {α : Type*} (w : List α) (alive : ℕ → Bool)
    (lo len pos : ℕ) (b : Bool) (h : pos < lo ∨ lo + len ≤ pos) :
    maskRange w (Function.update alive pos b) lo len = maskRange w alive lo len :=
  maskRange_congr w fun i h1 h2 => Function.update_of_ne (by omega) b alive

/-- All positions `< w.length` active yields the full word `w`. -/
theorem maskRange_true_all {α : Type*} (w : List α) :
    maskRange w (fun _ => true) 0 w.length = w := by
  suffices ∀ (k : ℕ) (u v : List α), w = u ++ v → u.length = k →
      maskRange w (fun _ => true) k v.length = v by
    exact this 0 [] w rfl rfl
  intro k u v hw hu
  induction v generalizing k u with
  | nil => rfl
  | cons a rest ih =>
    have hget : w[k]? = some a := by
      rw [hw, ← hu, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    simp only [List.length_cons, maskRange, hget, ↓reduceIte, List.singleton_append]
    congr 1
    exact ih (k + 1) (u ++ [a]) (by rw [hw]; simp) (by simp [hu])

/-- The initial mask `fun i => decide (i < w.length)` also represents `w`. -/
theorem maskRange_init_all {α : Type*} (w : List α) :
    maskRange w (fun i => decide (i < w.length)) 0 w.length = w := by
  rw [maskRange_congr w (a₂ := fun _ => true) (fun i _ h2 => by simpa using h2)]
  exact maskRange_true_all w

/-- Membership characterization for `maskRange`. -/
theorem mem_maskRange_iff {α : Type*} (w : List α) (alive : ℕ → Bool) (lo len : ℕ) (a : α) :
    a ∈ maskRange w alive lo len ↔
      ∃ i, lo ≤ i ∧ i < lo + len ∧ alive i = true ∧ w[i]? = some a := by
  induction len generalizing lo with
  | zero =>
    simp only [maskRange, List.not_mem_nil, false_iff, not_exists, not_and]
    intro i h1 h2; omega
  | succ len ih =>
    simp only [maskRange, List.mem_append, ih (lo + 1)]
    constructor
    · rintro (hhead | ⟨i, h1, h2, h3, h4⟩)
      · cases hw : w[lo]? with
        | none => simp [hw] at hhead
        | some b =>
          rw [hw] at hhead
          cases ha : alive lo with
          | false => simp [ha] at hhead
          | true =>
            simp only [ha, ↓reduceIte, List.mem_singleton] at hhead
            subst hhead
            exact ⟨lo, le_rfl, by omega, ha, hw⟩
      · exact ⟨i, by omega, by omega, h3, h4⟩
    · rintro ⟨i, h1, h2, h3, h4⟩
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · left; simp [h4, h3]
      · right; exact ⟨i, by omega, by omega, h3, h4⟩

/-- Splitting `maskRange` at an active index `p ∈ [lo, lo + len)`. -/
theorem maskRange_split_at {α : Type*} (w : List α) (alive : ℕ → Bool)
    {lo len p : ℕ} {a : α} (hp1 : lo ≤ p) (hp2 : p < lo + len)
    (halive : alive p = true) (hw : w[p]? = some a) :
    maskRange w alive lo len =
      maskRange w alive lo (p - lo) ++ a :: maskRange w alive (p + 1) (lo + len - (p + 1)) := by
  have hlen : len = (p - lo) + (1 + (lo + len - (p + 1))) := by omega
  conv_lhs => rw [hlen, maskRange_add, maskRange_add]
  have hp_eq : lo + (p - lo) = p := by omega
  rw [hp_eq, maskRange_one, hw, halive]
  simp

/-- Updating `alive` to `false` at `p` merges `[0, head)` and `[head, p)` into `[0, p + 1)`. -/
theorem maskRange_prefix_after_delete {α : Type*} (w : List α) (alive : ℕ → Bool)
    {head p : ℕ} (hp : head ≤ p) :
    maskRange w (Function.update alive p false) 0 (p + 1) =
      maskRange w alive 0 head ++ maskRange w alive head (p - head) := by
  rw [show p + 1 = p + 1 from rfl, maskRange_add, Nat.zero_add, maskRange_one]
  rw [maskRange_update_of_not_mem w alive 0 p p false (Or.inr (by omega))]
  simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
  cases w[p]? <;> simp only [List.append_nil]
  · conv_lhs => rw [show p = head + (p - head) by omega, maskRange_add, Nat.zero_add]
  · conv_lhs => rw [show p = head + (p - head) by omega, maskRange_add, Nat.zero_add]

/-! ## Per-Letter Active Indicator Arrays and Minimum Successor Query -/

/-- Boolean indicator of active occurrences of letter `c : Fin k` in `w` under mask `alive`. -/
def letterAct {α : Type*} {k : ℕ} (w : List α) (alive : ℕ → Bool) (eα : α ≃ Fin k)
    (c : Fin k) (i : ℕ) : Bool :=
  match w[i]? with
  | some a => alive i && (eα a == c)
  | none => false

/-- `letterAct` is `true` at `i` iff `alive i = true` and `w[i]? = some (eα.symm c)`. -/
theorem letterAct_eq_true_iff {α : Type*} {k : ℕ} (w : List α) (alive : ℕ → Bool)
    (eα : α ≃ Fin k) (c : Fin k) (i : ℕ) :
    letterAct w alive eα c i = true ↔ alive i = true ∧ w[i]? = some (eα.symm c) := by
  unfold letterAct
  cases hw : w[i]? with
  | none => simp
  | some a =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq]
    constructor
    · rintro ⟨ha, hEq⟩
      exact ⟨ha, by rw [← hEq, eα.symm_apply_apply]⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨ha, eα.apply_symm_apply c⟩

/-- `letterAct` is `false` at `i ≥ w.length`. -/
theorem letterAct_of_ge_len {α : Type*} {k : ℕ} (w : List α) (alive : ℕ → Bool)
    (eα : α ≃ Fin k) (c : Fin k) {i : ℕ} (hi : w.length ≤ i) :
    letterAct w alive eα c i = false := by
  simp [letterAct, List.getElem?_eq_none hi]

/-- `letterAct` of the all-false mask is all-false. -/
theorem letterAct_false {α : Type*} {k : ℕ} (w : List α) (eα : α ≃ Fin k) (c : Fin k) :
    letterAct w (fun _ => false) eα c = fun _ => false := by
  funext i
  unfold letterAct
  cases w[i]? <;> rfl

/-- Updating `alive` at `pos` updates only the tree of letter `w[pos]`. -/
theorem letterAct_update_same {α : Type*} {k : ℕ} (w : List α) (alive : ℕ → Bool)
    (eα : α ≃ Fin k) {pos : ℕ} {c : Fin k} (hw : w[pos]? = some (eα.symm c)) (b : Bool) :
    letterAct w (Function.update alive pos b) eα c =
      Function.update (letterAct w alive eα c) pos b := by
  funext i
  by_cases hi : i = pos
  · subst hi
    simp [letterAct, hw]
  · simp [letterAct, Function.update_of_ne hi]

/-- Updating `alive` at `pos` leaves `letterAct` unchanged for every letter `c ≠ eα w[pos]`. -/
theorem letterAct_update_ne {α : Type*} {k : ℕ} (w : List α) (alive : ℕ → Bool)
    (eα : α ≃ Fin k) {pos : ℕ} {c c₀ : Fin k} (hw : w[pos]? = some (eα.symm c₀))
    (hne : c ≠ c₀) (b : Bool) :
    letterAct w (Function.update alive pos b) eα c = letterAct w alive eα c := by
  funext i
  by_cases hi : i = pos
  · subst hi
    have hbeq : (c₀ == c) = false := beq_eq_false_iff_ne.mpr hne.symm
    simp [letterAct, hw, hbeq]
  · simp [letterAct, Function.update_of_ne hi]

/-- Iterative minimum of `nextGeSpec (acts c) M head` over the first `m` letters `c` satisfying
`isNonTrans c = true`. Returns `(bestPos, bestLet)` with `(M, k)` when none is active. -/
noncomputable def minNextGe {k : ℕ} (acts : Fin k → ℕ → Bool) (M head : ℕ)
    (isNonTrans : Fin k → Bool) : ℕ → ℕ × ℕ
  | 0 => (M, k)
  | j + 1 =>
    let prev := minNextGe acts M head isNonTrans j
    if hj : j < k then
      if isNonTrans ⟨j, hj⟩ then
        let cand := nextGeSpec (acts ⟨j, hj⟩) M head
        if cand < prev.1 then (cand, j) else prev
      else prev
    else prev

/-- `minNextGe` always returns a position `≤ M`. -/
theorem minNextGe_fst_le {k : ℕ} (acts : Fin k → ℕ → Bool) (M head : ℕ)
    (isNonTrans : Fin k → Bool) (m : ℕ) :
    (minNextGe acts M head isNonTrans m).1 ≤ M := by
  induction m with
  | zero => exact le_rfl
  | succ j ih =>
    unfold minNextGe
    dsimp only
    split_ifs <;> omega

/-- `minNextGe` always returns a letter code `≤ k`. -/
theorem minNextGe_snd_le {k : ℕ} (acts : Fin k → ℕ → Bool) (M head : ℕ)
    (isNonTrans : Fin k → Bool) (m : ℕ) :
    (minNextGe acts M head isNonTrans m).2 ≤ k := by
  induction m with
  | zero => exact le_rfl
  | succ j ih =>
    unfold minNextGe
    dsimp only
    split_ifs <;> omega

/-- Base case of `minNextGe`. -/
theorem minNextGe_zero {k : ℕ} (acts : Fin k → ℕ → Bool) (M head : ℕ)
    (isNonTrans : Fin k → Bool) :
    minNextGe acts M head isNonTrans 0 = (M, k) := by rfl

/-- Unfolding lemma for `minNextGe` at `j + 1` when `j < k`. -/
theorem minNextGe_succ_of_lt {k : ℕ} (acts : Fin k → ℕ → Bool) (M head : ℕ)
    (isNonTrans : Fin k → Bool) {j : ℕ} (hj : j < k) :
    minNextGe acts M head isNonTrans (j + 1) =
      let prev := minNextGe acts M head isNonTrans j
      if isNonTrans ⟨j, hj⟩ then
        let cand := nextGeSpec (acts ⟨j, hj⟩) M head
        if cand < prev.1 then (cand, j) else prev
      else prev := by
  conv_lhs => unfold minNextGe
  dsimp only
  simp only [dite_eq_left hj]

/-- Exact prefix invariant of `minNextGe` over letters `0 .. m - 1`. -/
theorem minNextGe_spec_aux {k : ℕ} (acts : Fin k → ℕ → Bool) (M head : ℕ)
    (isNonTrans : Fin k → Bool) (m : ℕ) (hm : m ≤ k) :
    let res := minNextGe acts M head isNonTrans m
    (res.1 = M ∧ ∀ (c : Fin k), c.val < m → isNonTrans c = true →
      ∀ i, head ≤ i → i < M → acts c i = false) ∨
    (∃ hj : res.2 < k, res.2 < m ∧ head ≤ res.1 ∧ res.1 < M ∧
      isNonTrans ⟨res.2, hj⟩ = true ∧ acts ⟨res.2, hj⟩ res.1 = true ∧
      ∀ (c : Fin k), c.val < m → isNonTrans c = true →
        ∀ i, head ≤ i → i < res.1 → acts c i = false) := by
  induction m with
  | zero =>
    left
    refine ⟨rfl, fun c hc => by omega⟩
  | succ j ih =>
    have hj : j < k := by omega
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [minNextGe_succ_of_lt acts M head isNonTrans hj]
    dsimp only
    cases hnt : isNonTrans ⟨j, hj⟩ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hprev with ⟨hM, hnone⟩ | ⟨hjk, hjm, h1, h2, h3, h4, hmin⟩
      · left
        refine ⟨hM, fun c hc hc_nt i hi1 hi2 => ?_⟩
        by_cases hcj : c.val = j
        · have hcEq : c = ⟨j, hj⟩ := Fin.ext hcj
          rw [hcEq, hnt] at hc_nt; cases hc_nt
        · exact hnone c (by omega) hc_nt i hi1 hi2
      · right
        refine ⟨hjk, by omega, h1, h2, h3, h4, fun c hc hc_nt i hi1 hi2 => ?_⟩
        by_cases hcj : c.val = j
        · have hcEq : c = ⟨j, hj⟩ := Fin.ext hcj
          rw [hcEq, hnt] at hc_nt; cases hc_nt
        · exact hmin c (by omega) hc_nt i hi1 hi2
    | true =>
      simp only [↓reduceIte]
      set cand := nextGeSpec (acts ⟨j, hj⟩) M head
      have hcand_cases := nextGeSpec_cases (acts ⟨j, hj⟩) M head
      change (cand = M ∧ ∀ i, head ≤ i → i < M → acts ⟨j, hj⟩ i = false) ∨
          (head ≤ cand ∧ cand < M ∧ acts ⟨j, hj⟩ cand = true ∧
            ∀ i, head ≤ i → i < cand → acts ⟨j, hj⟩ i = false) at hcand_cases
      split_ifs with hlt
      · -- `cand < prev.1`: so `cand < M` and `cand` beats `prev`
        have hprev_le := minNextGe_fst_le acts M head isNonTrans j
        rcases hcand_cases with ⟨hcM, _⟩ | ⟨hc1, hc2, hc3, hcmin⟩
        · omega
        · right
          refine ⟨hj, Nat.lt_succ_self j, hc1, hc2, hnt, hc3, fun c hc hc_nt i hi1 hi2 => ?_⟩
          by_cases hcj : c.val = j
          · have hcEq : c = ⟨j, hj⟩ := Fin.ext hcj
            rw [hcEq]; exact hcmin i hi1 hi2
          · rcases hprev with ⟨hM, hnone⟩ | ⟨_, _, _, _, _, _, hmin⟩
            · exact hnone c (by omega) hc_nt i hi1 (by omega)
            · exact hmin c (by omega) hc_nt i hi1 (by omega)
      · -- `prev.1 ≤ cand`
        rcases hprev with ⟨hM, hnone⟩ | ⟨hjk, hjm, h1, h2, h3, h4, hmin⟩
        · rcases hcand_cases with ⟨_, hcnone⟩ | ⟨_, hc2, _, _⟩
          · left
            refine ⟨hM, fun c hc hc_nt i hi1 hi2 => ?_⟩
            by_cases hcj : c.val = j
            · have hcEq : c = ⟨j, hj⟩ := Fin.ext hcj
              rw [hcEq]; exact hcnone i hi1 hi2
            · exact hnone c (by omega) hc_nt i hi1 hi2
          · omega
        · right
          refine ⟨hjk, by omega, h1, h2, h3, h4, fun c hc hc_nt i hi1 hi2 => ?_⟩
          by_cases hcj : c.val = j
          · have hcEq : c = ⟨j, hj⟩ := Fin.ext hcj
            rw [hcEq]
            rcases hcand_cases with ⟨_, hcnone⟩ | ⟨_, _, _, hcmin⟩
            · exact hcnone i hi1 (by omega)
            · exact hcmin i hi1 (by omega)
          · exact hmin c (by omega) hc_nt i hi1 hi2

/-! ## Bridge Between `minNextGe` and `NrNFAwtl.Step` -/

/-- Decidable indicator of whether letter `c : Fin k` is non-translucent in state `q`. -/
noncomputable def nonTransBool {Q α : Type*} {k : ℕ} (A : NrNFAwtl Q α) (eα : α ≃ Fin k)
    (q : Q) (c : Fin k) : Bool := by
  classical
  exact decide (eα.symm c ∉ A.tau q)

/-- `nonTransBool A eα q c = true` iff `eα.symm c ∉ A.tau q`. -/
theorem nonTransBool_eq_true_iff {Q α : Type*} {k : ℕ} (A : NrNFAwtl Q α) (eα : α ≃ Fin k)
    (q : Q) (c : Fin k) :
    nonTransBool A eα q c = true ↔ eα.symm c ∉ A.tau q := by
  unfold nonTransBool
  simp

/-- `nonTransBool A eα q c = false` iff `eα.symm c ∈ A.tau q`. -/
theorem nonTransBool_eq_false_iff {Q α : Type*} {k : ℕ} (A : NrNFAwtl Q α) (eα : α ≃ Fin k)
    (q : Q) (c : Fin k) :
    nonTransBool A eα q c = false ↔ eα.symm c ∈ A.tau q := by
  unfold nonTransBool
  simp

/-- The `NrNFAwtl.Config` represented by word `w`, active mask `alive`, head `head`, state `q`. -/
def maskConfig {Q α : Type*} (w : List α) (alive : ℕ → Bool) (head : ℕ) (q : Q) :
    NrNFAwtl.Config Q α :=
  .running (maskRange w alive 0 head) q (maskRange w alive head (w.length - head))

/-- Initial configuration equals `maskConfig` with all positions `< w.length` active and
head `0`. -/
theorem maskConfig_init {Q α : Type*} (w : List α) (q : Q) :
    maskConfig w (fun i => decide (i < w.length)) 0 q = .running [] q w := by
  simp [maskConfig, maskRange_zero, maskRange_init_all]

/-- Exact characterization of `minNextGe` on `letterAct` when `w.length ≤ M`. -/
theorem minNextGe_letterAct_cases {Q α : Type*} {k : ℕ} (A : NrNFAwtl Q α) (eα : α ≃ Fin k)
    (w : List α) (alive : ℕ → Bool) {M head : ℕ} (q : Q) (hM : w.length ≤ M) :
    let res := minNextGe (letterAct w alive eα) M head (nonTransBool A eα q) k
    (res.1 = M ∧ ∀ a ∈ maskRange w alive head (w.length - head), a ∈ A.tau q) ∨
    (∃ hj : res.2 < k, head ≤ res.1 ∧ res.1 < w.length ∧
      alive res.1 = true ∧ w[res.1]? = some (eα.symm ⟨res.2, hj⟩) ∧
      eα.symm ⟨res.2, hj⟩ ∉ A.tau q ∧
      ∀ a ∈ maskRange w alive head (res.1 - head), a ∈ A.tau q) := by
  have hspec := minNextGe_spec_aux (letterAct w alive eα) M head (nonTransBool A eα q) k le_rfl
  dsimp only at hspec ⊢
  rcases hspec with ⟨hEq, hnone⟩ | ⟨hj, _, hp1, hp2, hnt, hact, hmin⟩
  · left
    refine ⟨hEq, fun a ha => ?_⟩
    rw [mem_maskRange_iff] at ha
    obtain ⟨i, hi1, hi2, halive, hw⟩ := ha
    by_contra hnot
    have hc_nt : nonTransBool A eα q (eα a) = true := by
      rw [nonTransBool_eq_true_iff, eα.symm_apply_apply]; exact hnot
    have hact_i : letterAct w alive eα (eα a) i = true := by
      rw [letterAct_eq_true_iff, eα.symm_apply_apply]; exact ⟨halive, hw⟩
    have hf := hnone (eα a) (eα a).isLt hc_nt i hi1 (by omega)
    rw [hf] at hact_i; cases hact_i
  · right
    rw [letterAct_eq_true_iff] at hact
    rw [nonTransBool_eq_true_iff] at hnt
    have hlt_len : (minNextGe (letterAct w alive eα) M head (nonTransBool A eα q) k).1 <
        w.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hact
      cases hact.2
    refine ⟨hj, hp1, hlt_len, hact.1, hact.2, hnt, fun a ha => ?_⟩
    rw [mem_maskRange_iff] at ha
    obtain ⟨i, hi1, hi2, halive, hw⟩ := ha
    by_contra hnot
    have hc_nt : nonTransBool A eα q (eα a) = true := by
      rw [nonTransBool_eq_true_iff, eα.symm_apply_apply]; exact hnot
    have hact_i : letterAct w alive eα (eα a) i = true := by
      rw [letterAct_eq_true_iff, eα.symm_apply_apply]; exact ⟨halive, hw⟩
    have hf := hmin (eα a) (eα a).isLt hc_nt i hi1 (by omega)
    rw [hf] at hact_i; cases hact_i

/-- Uniqueness of splitting a word at its first letter outside `S`. -/
private theorem split_first_not_mem_unique {α : Type*} {S : Set α}
    {u₁ u₂ v₁ v₂ : List α} {a₁ a₂ : α}
    (heq : u₁ ++ a₁ :: v₁ = u₂ ++ a₂ :: v₂)
    (hu₁ : ∀ x ∈ u₁, x ∈ S) (ha₁ : a₁ ∉ S)
    (hu₂ : ∀ x ∈ u₂, x ∈ S) (ha₂ : a₂ ∉ S) :
    u₁ = u₂ ∧ a₁ = a₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.1, heq.2⟩
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      exact False.elim (ha₁ (hu₂ a₁ List.mem_cons_self))
  | cons b bs ih =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      exact False.elim (ha₂ (hu₁ b List.mem_cons_self))
    | cons c cs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨rfl, rfl, rfl⟩ := ih htail
        (fun x hx => hu₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx => hu₂ x (List.mem_cons_of_mem _ hx))
      exact ⟨rfl, rfl, rfl⟩

/-- Exact one-step transitions from `maskConfig` when a non-translucent active letter `a` is found
at the first position `p ≥ head`. -/
theorem maskConfig_step_read_iff {Q α : Type*} (A : NrNFAwtl Q α)
    (w : List α) (alive : ℕ → Bool) {head p : ℕ} (q : Q) {a : α}
    (hp1 : head ≤ p) (hp2 : p < w.length)
    (halive : alive p = true) (hw : w[p]? = some a)
    (hnt : a ∉ A.tau q) (hpre : ∀ b ∈ maskRange w alive head (p - head), b ∈ A.tau q)
    (c' : NrNFAwtl.Config Q α) :
    A.Step (maskConfig w alive head q) c' ↔
      (∃ q' ∈ A.delta q a, c' = maskConfig w (Function.update alive p false) (p + 1) q') ∨
      (A.delta q a = ∅ ∧ c' = .reject) := by
  have hsplit : maskRange w alive head (w.length - head) =
      maskRange w alive head (p - head) ++ a :: maskRange w alive (p + 1) (w.length - (p + 1)) := by
    simpa [show head + (w.length - head) = w.length by omega] using
      maskRange_split_at w alive (lo := head) (len := w.length - head)
        hp1 (by omega) halive hw
  have hleft_eq : maskRange w (Function.update alive p false) 0 (p + 1) =
      maskRange w alive 0 head ++ maskRange w alive head (p - head) :=
    maskRange_prefix_after_delete w alive hp1
  have hright_eq : maskRange w (Function.update alive p false) (p + 1) (w.length - (p + 1)) =
      maskRange w alive (p + 1) (w.length - (p + 1)) :=
    maskRange_update_of_not_mem w alive (p + 1) (w.length - (p + 1)) p false (Or.inl (by omega))
  constructor
  · intro hstep
    rcases hstep.cases_running with
      ⟨q', u, v, b, heq, hu, hb, hq', rfl⟩ |
      ⟨u, v, b, heq, hu, hb, hemp, rfl⟩ |
      ⟨q', S, hall, _, _, _⟩ |
      ⟨hall, _, _⟩ | ⟨hall, _, _⟩
    · rw [hsplit] at heq
      obtain ⟨rfl, rfl, rfl⟩ := split_first_not_mem_unique heq hpre hnt hu hb
      left
      refine ⟨q', hq', ?_⟩
      simp only [maskConfig, hleft_eq, hright_eq]
    · rw [hsplit] at heq
      obtain ⟨rfl, rfl, rfl⟩ := split_first_not_mem_unique heq hpre hnt hu hb
      exact Or.inr ⟨hemp, rfl⟩
    · exact False.elim (hnt (hall a (by rw [hsplit]; simp)))
    · exact False.elim (hnt (hall a (by rw [hsplit]; simp)))
    · exact False.elim (hnt (hall a (by rw [hsplit]; simp)))
  · rintro (⟨q', hq', rfl⟩ | ⟨hemp, rfl⟩)
    · simp only [maskConfig, hsplit, hleft_eq, hright_eq]
      exact .read hpre hnt hq'
    · simp only [maskConfig, hsplit]
      exact .rejectLetter hpre hnt hemp

/-- Exact one-step transitions from `maskConfig` when every active letter to the right of `head`
is translucent in state `q`. -/
theorem maskConfig_step_end_iff {Q α : Type*} (A : NrNFAwtl Q α)
    (w : List α) (alive : ℕ → Bool) {head : ℕ} (q : Q)
    (hhead : head ≤ w.length)
    (hall : ∀ b ∈ maskRange w alive head (w.length - head), b ∈ A.tau q)
    (c' : NrNFAwtl.Config Q α) :
    A.Step (maskConfig w alive head q) c' ↔
      (A.deltaEnd q = .accept ∧ c' = .accept) ∨
      (A.deltaEnd q = .cont ∅ ∧ c' = .reject) ∨
      (∃ S, A.deltaEnd q = .cont S ∧ ∃ q' ∈ S, c' = maskConfig w alive 0 q') := by
  have hmerge : maskRange w alive 0 head ++ maskRange w alive head (w.length - head) =
      maskRange w alive 0 w.length := by
    have := maskRange_add w alive 0 head (w.length - head)
    simpa [Nat.zero_add, show head + (w.length - head) = w.length by omega] using this.symm
  constructor
  · intro hstep
    rcases hstep.cases_running with
      ⟨_, u, v, b, heq, _, hb, _, _⟩ |
      ⟨u, v, b, heq, _, hb, _, _⟩ |
      ⟨q', S, _, hEnd, hq', rfl⟩ |
      ⟨_, hEnd, rfl⟩ | ⟨_, hEnd, rfl⟩
    · exact False.elim (hb (hall b (by rw [heq]; simp)))
    · exact False.elim (hb (hall b (by rw [heq]; simp)))
    · right; right
      refine ⟨S, hEnd, q', hq', ?_⟩
      simp only [maskConfig, maskRange_zero, Nat.sub_zero, hmerge]
    · left; exact ⟨hEnd, rfl⟩
    · right; left; exact ⟨hEnd, rfl⟩
  · rintro (⟨hEnd, rfl⟩ | ⟨hEnd, rfl⟩ | ⟨S, hEnd, q', hq', rfl⟩)
    · exact .acceptEnd hall hEnd
    · exact .rejectEnd hall hEnd
    · simp only [maskConfig, maskRange_zero, Nat.sub_zero, ← hmerge]
      exact .restart hall hEnd hq'

end Papers.arxiv_2208_14729
