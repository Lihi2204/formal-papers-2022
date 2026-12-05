module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02168.GlueabilityPPP

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Glueability implies `UEOPL^{dt} ⊆ FP^{dt}` (Section 7.3, Lemma `lem:ueopl-fp`)

Formalizes the `UEOPL` half of Section 7.3 of Göös et al. (`arXiv:2205.02168`,
`main.tex:1723-1743`):
- Pointer-level `UEoPL_m` formulations (`UEoPLPtrFormulation`, `ofUEoPLFormulation`).
- Same-row inconsistency claim (`claim_ueopl_row_inconsistent`, `main.tex:1733-1735`): two
  non-witnessing active leaves on the same row of a `k`-glueable `UEoPL_m` formulation cannot be
  consistent unless they belong to the same vertex and leaf.
- **Lemma `lem:ueopl-fp` (`lemma_ueopl_glueable_implies_fp`, `main.tex:1727-1742`)**: if
  `R ∈ UEOPL^{dt}` and `R` is glueable, then `R ∈ FP^{dt}`.
-/

namespace Papers.arxiv_2205_02168

open Cslib

public section

/-! ## Pointer-level `UEoPL_m` formulations and activity decision trees -/

/-- Pointer-level `UEoPL_m` formulation of a total search problem `R`. -/
public structure UEoPLPtrFormulation {ι O : Type*} (R : TotalSearchProblem ι O)
    (m : ℕ) [NeZero m] where
  /-- Decision tree computing the optional successor pointer of each grid node. -/
  succ : Fin m × Fin m → DecisionTree ι (Option (Fin m))
  /-- Decision tree computing the optional predecessor pointer of each grid node. -/
  pred : Fin m × Fin m → DecisionTree ι (Option (Fin m))
  /-- Decision tree extracting an `R`-solution from a `UEoPL` witness. -/
  sol : UEoPLOut m → DecisionTree ι O
  /-- Soundness: every `UEoPL` witness maps to a valid `R`-solution. -/
  correct : ∀ (x : ι → Bool) (o : UEoPLOut m),
    let y : GridVar m → Bool := fun
      | (false, v, t) => encodeOpt m (ptrBits m) ((succ v).eval x) t
      | (true, v, t) => encodeOpt m (ptrBits m) ((pred v).eval x) t
    ueoplRel y o → R.rel x ((sol o).eval x)

/-- Depth bound for a pointer-level `UEoPL_m` formulation. -/
@[expose] public def UEoPLPtrFormulation.HasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {m : ℕ} [NeZero m] (F : UEoPLPtrFormulation R m) (d : ℕ) : Prop :=
  (∀ v, (F.succ v).depth ≤ d) ∧ (∀ v, (F.pred v).depth ≤ d) ∧ (∀ o, (F.sol o).depth ≤ d)

/-- Convert a bit-level `UEoPL_m` formulation into a pointer-level one. -/
public def ofUEoPLFormulation {ι O : Type*} {R : TotalSearchProblem ι O} {m : ℕ} [NeZero m]
    (F : Formulation R (ueoplProblem m)) : UEoPLPtrFormulation R m where
  succ v := (dtCombineBits fun t => F.f (false, v, t)).map (decodeOpt m)
  pred v := (dtCombineBits fun t => F.f (true, v, t)).map (decodeOpt m)
  sol := F.g
  correct x o ho := by
    let y : GridVar m → Bool := fun
      | (false, v, t) => encodeOpt m (ptrBits m)
          (((dtCombineBits fun t' => F.f (false, v, t')).map (decodeOpt m)).eval x) t
      | (true, v, t) => encodeOpt m (ptrBits m)
          (((dtCombineBits fun t' => F.f (true, v, t')).map (decodeOpt m)).eval x) t
    let z : GridVar m → Bool := fun j => (F.f j).eval x
    have hsucc : ∀ v, gridSucc y v = gridSucc z v := fun v => by
      simp only [gridSucc_eq_decodeOpt]
      rw [show (fun t => y (false, v, t)) =
          fun t => encodeOpt m (ptrBits m) (decodeOpt m fun t' => (F.f (false, v, t')).eval x) t
        from funext fun t => by simp [y, DecisionTree.eval_map, eval_dtCombineBits]]
      rw [decodeOpt_encodeOpt (lt_two_pow_ptrBits m)]
    have hpred : ∀ v, gridPred y v = gridPred z v := fun v => by
      simp only [gridPred_eq_decodeOpt]
      rw [show (fun t => y (true, v, t)) =
          fun t => encodeOpt m (ptrBits m) (decodeOpt m fun t' => (F.f (true, v, t')).eval x) t
        from funext fun t => by simp [y, DecisionTree.eval_map, eval_dtCombineBits]]
      rw [decodeOpt_encodeOpt (lt_two_pow_ptrBits m)]
    have hact : ∀ v, gridActive y v ↔ gridActive z v := fun v => by
      simp only [gridActive_iff]; simp only [hsucc, hpred]
    have hhp : ∀ v, gridHasPred y v ↔ gridHasPred z v := fun v => by
      simp only [gridHasPred_iff]; simp only [hsucc, hpred]
    apply F.correct x o
    change ueoplRel y o at ho
    change ueoplRel z o
    cases o with
    | inl u =>
      simp only [ueoplRel_inl, eoplRel_iff, soplRel_iff, gridProperSink_iff,
        gridProperSource_iff] at ho ⊢
      simpa only [hact, hhp] using ho
    | inr tr =>
      rcases tr with ⟨i, j, j'⟩
      simp only [ueoplRel_inr] at ho ⊢
      simpa only [hact] using ho

public theorem ofUEoPLFormulation_hasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {m d : ℕ} [NeZero m] (F : Formulation R (ueoplProblem m)) (hd : F.HasDepth d) :
    (ofUEoPLFormulation F).HasDepth (max d (ptrBits m * d)) := by
  refine ⟨fun v => ?_, fun v => ?_, fun o => le_trans (hd.2 o) (le_max_left _ _)⟩
  · unfold ofUEoPLFormulation; dsimp only; rw [DecisionTree.depth_map]
    exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (false, v, t)) (le_max_right _ _)
  · unfold ofUEoPLFormulation; dsimp only; rw [DecisionTree.depth_map]
    exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (true, v, t)) (le_max_right _ _)

/-- Decision tree testing whether vertex `v : Fin m × Fin m` is active in a `UEoPL_m` pointer
formulation (depth `≤ 2 * d`). -/
@[expose] public def ueoplActTree {ι : Type*} {m : ℕ}
    (succ pred : Fin m × Fin m → DecisionTree ι (Option (Fin m)))
    (v : Fin m × Fin m) : DecisionTree ι Bool :=
  (succ v).bind fun opt =>
    match opt with
    | none => DecisionTree.leaf false
    | some k =>
      if h : v.1.val + 1 < m then
        (pred (⟨v.1.val + 1, h⟩, k)).map fun p => decide (p = some v.2)
      else DecisionTree.leaf true

public theorem depth_ueoplActTree_le {ι : Type*} {m d : ℕ}
    {succ pred : Fin m × Fin m → DecisionTree ι (Option (Fin m))}
    (hs : ∀ v, (succ v).depth ≤ d) (hp : ∀ v, (pred v).depth ≤ d) (v : Fin m × Fin m) :
    (ueoplActTree succ pred v).depth ≤ 2 * d := by
  unfold ueoplActTree
  refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun opt => ?_)
    (by have := hs v; omega)
  cases opt with
  | none => simp [DecisionTree.depth_leaf]
  | some k =>
    split_ifs
    · rw [DecisionTree.depth_map]; exact hp _
    · simp [DecisionTree.depth_leaf]

public theorem eval_ueoplActTree_iff {ι : Type*} {m : ℕ}
    (succ pred : Fin m × Fin m → DecisionTree ι (Option (Fin m)))
    (v : Fin m × Fin m) (x : ι → Bool) :
    (ueoplActTree succ pred v).eval x = true ↔
      gridActive (fun
        | (false, w, t) => encodeOpt m (ptrBits m) ((succ w).eval x) t
        | (true, w, t) => encodeOpt m (ptrBits m) ((pred w).eval x) t) v := by
  let y : GridVar m → Bool := fun
    | (false, w, t) => encodeOpt m (ptrBits m) ((succ w).eval x) t
    | (true, w, t) => encodeOpt m (ptrBits m) ((pred w).eval x) t
  have hgs : ∀ w, gridSucc y w = (succ w).eval x := fun w =>
    decodeOpt_encodeOpt (lt_two_pow_ptrBits m) _
  have hgp : ∀ w, gridPred y w = (pred w).eval x := fun w =>
    decodeOpt_encodeOpt (lt_two_pow_ptrBits m) _
  simp only [ueoplActTree, gridActive_iff]
  rw [DecisionTree.eval_bind]
  change _ ↔ (if h : v.1.val + 1 < m then
      ∃ k : Fin m, gridSucc y v = some k ∧ gridPred y (⟨v.1.val + 1, h⟩, k) = some v.2
    else (gridSucc y v).isSome = true)
  simp only [hgs, hgp]
  cases hs : (succ v).eval x with
  | none =>
    simp only [DecisionTree.eval_leaf, Bool.false_eq_true, false_iff]
    split_ifs <;> simp
  | some k =>
    dsimp only
    by_cases hlt : v.1.val + 1 < m
    · rw [dite_eq_left hlt, dite_eq_left hlt, DecisionTree.eval_map]
      simp [decide_eq_true_eq]
    · rw [dite_eq_right hlt, dite_eq_right hlt, DecisionTree.eval_leaf]
      simp

/-! ## Same-row inconsistency claim (`main.tex:1733-1735`) -/

/-- **Claim (`main.tex:1733-1735`)**: For any completed activity trees `T'_v` of a `UEoPL_m`
pointer formulation `F` whose leaves are `k`-glueable and whose `F.sol` trees have depth `≤ k`,
two non-witnessing active leaves `(p₁, true) ∈ leaves(T'_{(r, c₁)})` and
`(p₂, true) ∈ leaves(T'_{(r, c₂)})` on the same row `r` cannot be consistent unless `c₁ = c₂` and
`p₁ = p₂`. -/
public theorem claim_ueopl_row_inconsistent {ι O : Type*} [DecidableEq ι]
    {R : TotalSearchProblem ι O} {m k : ℕ} [NeZero m]
    (F : UEoPLPtrFormulation R m) (hsol_d : ∀ o, (F.sol o).depth ≤ k)
    (T' : Fin m × Fin m → DecisionTree ι Bool)
    (hT'_eval : ∀ v x, (T' v).eval x = (ueoplActTree F.succ F.pred v).eval x)
    (hglue : IsKGlueable R k
      { p | ∃ (v : Fin m × Fin m) (b : Bool), (p, b) ∈ dtPartialLeaves (T' v) })
    {r c₁ c₂ : Fin m} {p₁ p₂ : PartialAssign ι}
    (hp₁ : (p₁, true) ∈ dtPartialLeaves (T' (r, c₁)))
    (hp₂ : (p₂, true) ∈ dtPartialLeaves (T' (r, c₂)))
    (hnw₁ : ¬ p₁.Witnessing R) (hnw₂ : ¬ p₂.Witnessing R)
    (hcons : p₁.Consistent p₂) :
    c₁ = c₂ ∧ p₁ = p₂ := by
  by_cases hc : c₁ = c₂
  · subst hc
    exact ⟨rfl, (dtPartialLeavesAux_unique (T' (r, c₁)) _ hp₁ hp₂ hcons).1⟩
  · exfalso
    have hgt := (hglue p₁ ⟨(r, c₁), true, hp₁⟩ p₂ ⟨(r, c₂), true, hp₂⟩ hnw₁ hnw₂ hcons).2
      (F.sol (Sum.inr (r, c₁, c₂)))
      (fun x hx => by
        obtain ⟨hx₁, hx₂⟩ := (PartialAssign.extends_union_iff hcons x).mp hx
        have hev₁ : (ueoplActTree F.succ F.pred (r, c₁)).eval x = true := by
          rw [← hT'_eval]; exact dtPartialLeaves_eval (T' (r, c₁)) hp₁ x hx₁
        have hev₂ : (ueoplActTree F.succ F.pred (r, c₂)).eval x = true := by
          rw [← hT'_eval]; exact dtPartialLeaves_eval (T' (r, c₂)) hp₂ x hx₂
        exact F.correct x (Sum.inr (r, c₁, c₂))
          ⟨hc, (eval_ueoplActTree_iff F.succ F.pred (r, c₁) x).mp hev₁,
            (eval_ueoplActTree_iff F.succ F.pred (r, c₂) x).mp hev₂⟩)
    have hle := hsol_d (Sum.inr (r, c₁, c₂))
    omega

/-! ## Binary search over rows and Lemma `lem:ueopl-fp` (`main.tex:1727-1742`) -/

/-- Witness-outputting traversal of a decision tree (same as in `GlueabilityPPP`). -/
private noncomputable def dtWitnessAtLeaf {ι O β : Type*} [DecidableEq ι]
    (R : TotalSearchProblem ι O) (fallback : O) (acc : PartialAssign ι) :
    DecisionTree ι β → DecisionTree ι O
  | DecisionTree.leaf _ =>
    let _ := Classical.propDecidable (acc.Witnessing R)
    if hw : acc.Witnessing R then DecisionTree.leaf (Classical.choose hw)
    else DecisionTree.leaf fallback
  | DecisionTree.node i l r =>
    match acc i with
    | some false => dtWitnessAtLeaf R fallback acc l
    | some true => dtWitnessAtLeaf R fallback acc r
    | none =>
      DecisionTree.node i
        (dtWitnessAtLeaf R fallback (Function.update acc i (some false)) l)
        (dtWitnessAtLeaf R fallback (Function.update acc i (some true)) r)

private theorem depth_dtWitnessAtLeaf_le {ι O β : Type*} [DecidableEq ι]
    (R : TotalSearchProblem ι O) (fallback : O) :
    ∀ (T : DecisionTree ι β) (acc : PartialAssign ι),
      (dtWitnessAtLeaf R fallback acc T).depth ≤ T.depth
  | DecisionTree.leaf _, acc => by
    unfold dtWitnessAtLeaf; split_ifs <;> simp [DecisionTree.depth_leaf]
  | DecisionTree.node i l r, acc => by
    unfold dtWitnessAtLeaf; rw [DecisionTree.depth_node]
    cases haci : acc i with
    | some c =>
      cases c with
      | false =>
        dsimp only
        have := depth_dtWitnessAtLeaf_le R fallback l acc
        have := le_max_left l.depth r.depth; omega
      | true =>
        dsimp only
        have := depth_dtWitnessAtLeaf_le R fallback r acc
        have := le_max_right l.depth r.depth; omega
    | none =>
      rw [DecisionTree.depth_node]
      have hl := depth_dtWitnessAtLeaf_le R fallback l (Function.update acc i (some false))
      have hr := depth_dtWitnessAtLeaf_le R fallback r (Function.update acc i (some true))
      omega

private theorem eval_dtWitnessAtLeaf_rel {ι O β : Type*} [DecidableEq ι]
    (R : TotalSearchProblem ι O) (fallback : O) :
    ∀ (T : DecisionTree ι β) (acc : PartialAssign ι) (x : ι → Bool),
      acc.Extends x →
      (∀ p b, (p, b) ∈ dtPartialLeavesAux acc T → p.Extends x → p.Witnessing R) →
      R.rel x ((dtWitnessAtLeaf R fallback acc T).eval x)
  | DecisionTree.leaf b, acc, x, hacc, hwit => by
    unfold dtWitnessAtLeaf
    have hw : acc.Witnessing R := hwit acc b (by simp [dtPartialLeavesAux_leaf]) hacc
    rw [dite_eq_left hw, DecisionTree.eval_leaf]
    exact Classical.choose_spec hw x hacc
  | DecisionTree.node i l r, acc, x, hacc, hwit => by
    unfold dtWitnessAtLeaf
    cases haci : acc i with
    | some c =>
      cases c with
      | false =>
        exact eval_dtWitnessAtLeaf_rel R fallback l acc x hacc (fun p b hp =>
          hwit p b (by simpa [dtPartialLeavesAux_node, haci] using hp))
      | true =>
        exact eval_dtWitnessAtLeaf_rel R fallback r acc x hacc (fun p b hp =>
          hwit p b (by simpa [dtPartialLeavesAux_node, haci] using hp))
    | none =>
      rw [DecisionTree.eval_node]
      cases hxi : x i with
      | false =>
        refine eval_dtWitnessAtLeaf_rel R fallback l _ x (fun j b hj => ?_) (fun p b hp =>
          hwit p b (by simp only [dtPartialLeavesAux_node, haci, List.mem_append]; exact Or.inl hp))
        by_cases hji : j = i
        · subst hji; rw [Function.update_self] at hj; rw [← Option.some.inj hj, hxi]
        · rw [Function.update_of_ne hji] at hj; exact hacc j b hj
      | true =>
        refine eval_dtWitnessAtLeaf_rel R fallback r _ x (fun j b hj => ?_) (fun p b hp =>
          hwit p b (by simp only [dtPartialLeavesAux_node, haci, List.mem_append]; exact Or.inr hp))
        by_cases hji : j = i
        · subst hji; rw [Function.update_self] at hj; rw [← Option.some.inj hj, hxi]
        · rw [Function.update_of_ne hji] at hj; exact hacc j b hj

/-- Binary search decision tree over rows `[lo, hi)` using row-finders `A_r`. -/
private def dtBinSearch {ι O : Type*} {m : ℕ}
    (A : Fin m → DecisionTree ι (Option (Fin m)))
    (finish : Fin m → Fin m → DecisionTree ι O) :
    ℕ → ∀ (lo hi : ℕ) (_hlo : lo < m) (_hhi : hi ≤ m) (_hlt : lo < hi),
      Fin m → DecisionTree ι O
  | 0, lo, _, hlo, _, _, c_lo => finish ⟨lo, hlo⟩ c_lo
  | steps + 1, lo, hi, hlo, hhi, hlt, c_lo =>
    if _h1 : lo + 1 = hi then finish ⟨lo, hlo⟩ c_lo
    else
      let mid := (lo + hi) / 2
      (A ⟨mid, by omega⟩).bind fun opt =>
        match opt with
        | some c_mid => dtBinSearch A finish steps mid hi (by omega) hhi (by omega) c_mid
        | none => dtBinSearch A finish steps lo mid hlo (by omega) (by omega) c_lo

private theorem depth_dtBinSearch_le {ι O : Type*} {m dA dF : ℕ}
    (A : Fin m → DecisionTree ι (Option (Fin m)))
    (finish : Fin m → Fin m → DecisionTree ι O)
    (hA : ∀ r, (A r).depth ≤ dA) (hF : ∀ r c, (finish r c).depth ≤ dF) :
    ∀ (steps lo hi : ℕ) (hlo : lo < m) (hhi : hi ≤ m) (hlt : lo < hi) (c_lo : Fin m),
      (dtBinSearch A finish steps lo hi hlo hhi hlt c_lo).depth ≤ steps * dA + dF
  | 0, lo, _, hlo, _, _, c_lo => by
    simp only [dtBinSearch, zero_mul, zero_add]; exact hF ⟨lo, hlo⟩ c_lo
  | steps + 1, lo, hi, hlo, hhi, hlt, c_lo => by
    unfold dtBinSearch
    by_cases h1 : lo + 1 = hi
    · rw [dite_eq_left h1]
      exact le_trans (hF ⟨lo, hlo⟩ c_lo) (Nat.le_add_left _ _)
    · rw [dite_eq_right h1]
      refine le_trans (DecisionTree.depth_bind_le _ _ (d := steps * dA + dF) fun opt => ?_) ?_
      · cases opt with
        | some c_mid => exact depth_dtBinSearch_le A finish hA hF steps _ hi _ hhi _ c_mid
        | none => exact depth_dtBinSearch_le A finish hA hF steps lo _ hlo _ _ c_lo
      · have hAd := hA ⟨(lo + hi) / 2, by omega⟩
        have hmul : (steps + 1) * dA = steps * dA + dA := Nat.succ_mul steps dA
        omega

private theorem eval_dtBinSearch_spec {ι O : Type*} {m : ℕ}
    (A : Fin m → DecisionTree ι (Option (Fin m)))
    (finish : Fin m → Fin m → DecisionTree ι O) (x : ι → Bool) :
    ∀ (steps lo hi : ℕ) (hlo : lo < m) (hhi : hi ≤ m) (hlt : lo < hi) (c_lo : Fin m),
      hi - lo ≤ 2 ^ steps →
      (A ⟨lo, hlo⟩).eval x = some c_lo →
      (hi = m ∨ ∀ h : hi < m, (A ⟨hi, h⟩).eval x = none) →
      ∃ (r : Fin m) (c_r : Fin m),
        (A r).eval x = some c_r ∧
        (r.val + 1 = m ∨ ∀ h : r.val + 1 < m, (A ⟨r.val + 1, h⟩).eval x = none) ∧
        (dtBinSearch A finish steps lo hi hlo hhi hlt c_lo).eval x = (finish r c_r).eval x
  | 0, lo, hi, hlo, hhi, hlt, c_lo, hspan, hAlo, hAhi => by
    have h1 : lo + 1 = hi := by simp only [pow_zero] at hspan; omega
    refine ⟨⟨lo, hlo⟩, c_lo, hAlo, ?_, rfl⟩
    simpa [h1] using hAhi
  | steps + 1, lo, hi, hlo, hhi, hlt, c_lo, hspan, hAlo, hAhi => by
    unfold dtBinSearch
    by_cases h1 : lo + 1 = hi
    · rw [dite_eq_left h1]
      refine ⟨⟨lo, hlo⟩, c_lo, hAlo, ?_, rfl⟩
      simpa [h1] using hAhi
    · rw [dite_eq_right h1, DecisionTree.eval_bind]
      let mid := (lo + hi) / 2
      have hpow : 2 ^ (steps + 1) = 2 * 2 ^ steps := pow_succ' 2 steps
      cases hmid : (A ⟨mid, by omega⟩).eval x with
      | some c_mid =>
        exact eval_dtBinSearch_spec A finish x steps mid hi (by omega) hhi (by omega) c_mid
          (by omega) hmid hAhi
      | none =>
        exact eval_dtBinSearch_spec A finish x steps lo mid hlo (by omega) (by omega) c_lo
          (by omega) hAlo (Or.inr fun _ => hmid)

private theorem ueopl_fp_depth_arith
    {C_u e_u C_g e_g B m k tDepth : ℕ}
    (hB1 : 1 ≤ B)
    (hk_le : k ≤ (4 * (C_u + 1) ^ 2 + 1) * B ^ (2 * e_u + 1))
    (hlogm_le : Nat.clog 2 m ≤ C_u * B ^ e_u)
    (hd : tDepth ≤ (Nat.clog 2 m + 1) * ((k + C_g * k ^ e_g) * (k + C_g * k ^ e_g)) +
        2 * (k + C_g * k ^ e_g) + 2 * k) :
    let C_k := 4 * (C_u + 1) ^ 2 + 1
    let e_k := 2 * e_u + 1
    let A_d := C_k + C_g * C_k ^ e_g
    let E_d := e_k * e_g + e_k
    let C_main := (C_u + 4) * (A_d + 1) ^ 2 + 4 * A_d + 4 * C_k + 4
    let E_main := 2 * E_d + e_u + e_k + 1
    tDepth ≤ C_main * B ^ E_main := by
  intro C_k e_k A_d E_d C_main E_main
  let d' := k + C_g * k ^ e_g
  have hB_pow1 : 1 ≤ B ^ E_main := Nat.one_le_pow _ _ hB1
  have hd'_B : d' ≤ A_d * B ^ E_d := by
    have hk_pow : k ^ e_g ≤ C_k ^ e_g * B ^ (e_k * e_g) := by
      calc k ^ e_g ≤ (C_k * B ^ e_k) ^ e_g := Nat.pow_le_pow_left hk_le e_g
        _ = C_k ^ e_g * (B ^ e_k) ^ e_g := mul_pow _ _ _
        _ = C_k ^ e_g * B ^ (e_k * e_g) := by rw [← pow_mul]
    have h1 : B ^ e_k ≤ B ^ E_d := Nat.pow_le_pow_right hB1 (by dsimp [E_d]; omega)
    have h2 : B ^ (e_k * e_g) ≤ B ^ E_d := Nat.pow_le_pow_right hB1 (by dsimp [E_d]; omega)
    have hm1 : k ≤ C_k * B ^ E_d := le_trans hk_le (Nat.mul_le_mul_left _ h1)
    have hm2 : C_g * k ^ e_g ≤ C_g * C_k ^ e_g * B ^ E_d := by
      calc C_g * k ^ e_g ≤ C_g * (C_k ^ e_g * B ^ (e_k * e_g)) :=
            Nat.mul_le_mul_left _ hk_pow
        _ = C_g * C_k ^ e_g * B ^ (e_k * e_g) := by ring
        _ ≤ C_g * C_k ^ e_g * B ^ E_d := Nat.mul_le_mul_left _ h2
    calc d' = k + C_g * k ^ e_g := rfl
      _ ≤ C_k * B ^ E_d + C_g * C_k ^ e_g * B ^ E_d := Nat.add_le_add hm1 hm2
      _ = A_d * B ^ E_d := by dsimp [A_d]; ring
  have hsq : d' * d' ≤ (A_d + 1) ^ 2 * B ^ (2 * E_d) := by
    have hAd_sq : A_d ^ 2 ≤ (A_d + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ A_d) 2
    calc d' * d' ≤ (A_d * B ^ E_d) * (A_d * B ^ E_d) := Nat.mul_le_mul hd'_B hd'_B
      _ = A_d ^ 2 * B ^ (2 * E_d) := by rw [two_mul, pow_add, sq]; ring
      _ ≤ (A_d + 1) ^ 2 * B ^ (2 * E_d) := Nat.mul_le_mul_right _ hAd_sq
  have hlogm_B : Nat.clog 2 m + 1 ≤ (C_u + 1) * B ^ e_u := by
    have hBe : 1 ≤ B ^ e_u := Nat.one_le_pow e_u B hB1
    calc Nat.clog 2 m + 1 ≤ C_u * B ^ e_u + B ^ e_u := Nat.add_le_add hlogm_le hBe
      _ = (C_u + 1) * B ^ e_u := by ring
  have hprod : (Nat.clog 2 m + 1) * (d' * d') ≤ (C_u + 1) * (A_d + 1) ^ 2 * B ^ E_main := by
    have h1 : (Nat.clog 2 m + 1) * (d' * d') ≤
        ((C_u + 1) * B ^ e_u) * ((A_d + 1) ^ 2 * B ^ (2 * E_d)) :=
      Nat.mul_le_mul hlogm_B hsq
    have h2 : ((C_u + 1) * B ^ e_u) * ((A_d + 1) ^ 2 * B ^ (2 * E_d)) =
        (C_u + 1) * (A_d + 1) ^ 2 * B ^ (2 * E_d + e_u) := by rw [pow_add]; ring
    have h3 : B ^ (2 * E_d + e_u) ≤ B ^ E_main :=
      Nat.pow_le_pow_right hB1 (by dsimp [E_main]; omega)
    exact le_trans h1 (le_trans (le_of_eq h2) (Nat.mul_le_mul_left _ h3))
  have hd'_main : d' ≤ A_d * B ^ E_main :=
    le_trans hd'_B (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by dsimp [E_main]; omega)))
  have hk_main : k ≤ C_k * B ^ E_main :=
    le_trans hk_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by dsimp [E_main]; omega)))
  have h2d : 2 * d' ≤ 2 * A_d * B ^ E_main := by
    calc 2 * d' ≤ 2 * (A_d * B ^ E_main) := Nat.mul_le_mul_left 2 hd'_main
      _ = 2 * A_d * B ^ E_main := by ring
  have h2k : 2 * k ≤ 2 * C_k * B ^ E_main := by
    calc 2 * k ≤ 2 * (C_k * B ^ E_main) := Nat.mul_le_mul_left 2 hk_main
      _ = 2 * C_k * B ^ E_main := by ring
  calc tDepth ≤ (Nat.clog 2 m + 1) * (d' * d') + 2 * d' + 2 * k := hd
    _ ≤ (C_u + 1) * (A_d + 1) ^ 2 * B ^ E_main + 2 * A_d * B ^ E_main + 2 * C_k * B ^ E_main :=
          Nat.add_le_add (Nat.add_le_add hprod h2d) h2k
    _ = ((C_u + 1) * (A_d + 1) ^ 2 + 2 * A_d + 2 * C_k) * B ^ E_main := by ring
    _ ≤ C_main * B ^ E_main := by
          refine Nat.mul_le_mul_right _ ?_
          dsimp only [C_main]
          have hsq1 : (C_u + 1) * (A_d + 1) ^ 2 ≤ (C_u + 4) * (A_d + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
          omega

/-- **Lemma `lem:ueopl-fp` (`main.tex:1727-1742`)**: If `R ∈ UEOPL^{dt}` and `R` is glueable, then
`R ∈ FP^{dt}`. -/
public theorem lemma_ueopl_glueable_implies_fp {R : QuerySearchProblemSeq}
    (hueopl : UEOPLdt R) (hglue : IsGlueable R) : InFPdt R := by
  classical
  rcases hueopl with ⟨hTFNP, C_u, e_u, hcomp⟩
  rcases hglue with ⟨C_g, e_g, hfg⟩
  let C_k : ℕ := 4 * (C_u + 1) ^ 2 + 1
  let e_k : ℕ := 2 * e_u + 1
  obtain ⟨N₀, hN₀⟩ := hfg C_k e_k
  let A_d : ℕ := C_k + C_g * C_k ^ e_g
  let E_d : ℕ := e_k * e_g + e_k
  let C_main : ℕ := (C_u + 4) * (A_d + 1) ^ 2 + 4 * A_d + 4 * C_k + 4
  let E_main : ℕ := 2 * E_d + e_u + e_k + 1
  -- Trivial brute-force solver for finitely many indices `n < N₀`.
  let M₀ : ℕ := (Finset.range N₀).sup fun i => R.inputLen i
  refine ⟨hTFNP, C_main + M₀, E_main, fun n => ?_⟩
  set B := Nat.clog 2 (R.inputLen n + 2)
  have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
  have hB_pow1 : 1 ≤ B ^ E_main := Nat.one_le_pow _ _ hB1
  by_cases hn : n < N₀
  · let T0 : DecisionTree (Fin (R.inputLen n)) (R.Output n) :=
      DecisionTree.queryAll (fun x => Classical.choose ((R.problem n).total x))
        Finset.univ.toList (fun _ => false)
    refine ⟨T0, ?_, fun x => ?_⟩
    · have h1 : T0.depth ≤ R.inputLen n :=
        le_trans (DecisionTree.depth_queryAll_le _ _ _) (by simp)
      have h2 : R.inputLen n ≤ M₀ :=
        Finset.le_sup (f := fun i => R.inputLen i) (Finset.mem_range.mpr hn)
      nlinarith
    · have hfun : (fun j : Fin (R.inputLen n) =>
          if j ∈ (Finset.univ : Finset (Fin (R.inputLen n))).toList then x j else false) = x := by
        funext j; simp
      rw [DecisionTree.eval_queryAll, hfun]
      exact Classical.choose_spec ((R.problem n).total x)
  · have hge : N₀ ≤ n := Nat.le_of_not_lt hn
    obtain ⟨m_idx, F_bit, hFc⟩ := exists_formulation_of_dtComplexity_le (hcomp n)
    let m : ℕ := m_idx + 1
    have : NeZero m := ⟨by dsimp [m]; omega⟩
    let F_raw : Formulation (R.problem n) (ueoplProblem m) :=
      F_bit.comp ((ueoplProblem m).ofReindexFormulation (Fintype.equivFin (GridVar m)).symm)
    have hF_raw_d : F_raw.HasDepth (2 * F_bit.depth) := by
      have h1 : F_bit.HasDepth F_bit.depth := F_bit.depth_le_iff.mp le_rfl
      have h2 : ((ueoplProblem m).ofReindexFormulation
          (Fintype.equivFin (GridVar m)).symm).HasDepth 1 :=
        ⟨fun _ => by simp [TotalSearchProblem.ofReindexFormulation_f,
            DecisionTree.depth_node, DecisionTree.depth_leaf],
         fun _ => by simp [TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
      simpa [Nat.one_mul, two_mul] using Formulation.comp_hasDepth h1 h2
    let F_ptr := ofUEoPLFormulation F_raw
    have hF_ptr_d := ofUEoPLFormulation_hasDepth F_raw hF_raw_d
    set d₀ := max (2 * F_bit.depth) (ptrBits m * (2 * F_bit.depth))
    have hcard_grid : Fintype.card (Fin (ueoplSeq.inputLen m_idx)) = 2 * m * m * ptrBits m := by
      simp [ueoplSeq_inputLen, m, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have hpb_ge1 : 1 ≤ ptrBits m := Nat.clog_pos (by decide) (by dsimp [m]; omega)
    have hFd_le : F_bit.depth ≤ F_bit.complexity := by
      simp only [Formulation.complexity_eq_add_depth]; omega
    have hpb_le : ptrBits m ≤ F_bit.complexity := by
      have hm1 : m + 1 ≤ 2 * m * m * ptrBits m := by
        have hmpos : 1 ≤ m := by dsimp [m]; omega
        have h1 : m + 1 ≤ 2 * m := by omega
        have h2 : 2 * m ≤ 2 * m * m := Nat.le_mul_of_pos_right _ hmpos
        have h3 : 2 * m * m ≤ 2 * m * m * ptrBits m := Nat.le_mul_of_pos_right _ hpb_ge1
        omega
      have h1 : ptrBits m ≤ Nat.clog 2 (2 * m * m * ptrBits m) := Nat.clog_mono_right 2 hm1
      simp only [Formulation.complexity_eq_add_depth] at hFc ⊢
      rw [hcard_grid] at hFc ⊢; omega
    have hlogm_le : Nat.clog 2 m ≤ F_bit.complexity :=
      le_trans (Nat.clog_mono_right 2 (by omega : m ≤ m + 1)) hpb_le
    have hBk_le : B ^ e_u ≤ B ^ (2 * e_u) := Nat.pow_le_pow_right hB1 (by omega)
    have hB2k_le : B ^ (2 * e_u) ≤ B ^ e_k := Nat.pow_le_pow_right hB1 (by dsimp [e_k]; omega)
    have hd₀_le : 2 * d₀ ≤ 4 * (C_u + 1) ^ 2 * B ^ (2 * e_u) := by
      have h1 : F_bit.complexity ≤ (C_u + 1) * B ^ e_u := by nlinarith [Nat.one_le_pow e_u B hB1]
      have hsq : ((C_u + 1) * B ^ e_u) * ((C_u + 1) * B ^ e_u) =
          (C_u + 1) ^ 2 * B ^ (2 * e_u) := by
        rw [two_mul, pow_add, sq]; ring
      have hd₀' : d₀ ≤ 2 * (C_u + 1) ^ 2 * B ^ (2 * e_u) := by
        dsimp only [d₀]
        apply max_le
        · have : 2 * F_bit.depth ≤ 2 * ((C_u + 1) * B ^ e_u) := by omega
          have hc : C_u + 1 ≤ (C_u + 1) ^ 2 := by nlinarith
          nlinarith [Nat.mul_le_mul hc hBk_le]
        · calc ptrBits m * (2 * F_bit.depth)
              ≤ ((C_u + 1) * B ^ e_u) * (2 * ((C_u + 1) * B ^ e_u)) :=
                Nat.mul_le_mul (le_trans hpb_le h1) (Nat.mul_le_mul_left 2 (le_trans hFd_le h1))
            _ = 2 * (((C_u + 1) * B ^ e_u) * ((C_u + 1) * B ^ e_u)) := by ring
            _ = 2 * (C_u + 1) ^ 2 * B ^ (2 * e_u) := by rw [hsq]; ring
      calc 2 * d₀ ≤ 2 * (2 * (C_u + 1) ^ 2 * B ^ (2 * e_u)) := Nat.mul_le_mul_left 2 hd₀'
        _ = 4 * (C_u + 1) ^ 2 * B ^ (2 * e_u) := by ring
    let k : ℕ := max (2 * d₀) B
    have hk_ge : B ≤ k := le_max_right _ _
    have hk_le : k ≤ C_k * B ^ e_k := by
      dsimp only [k, C_k]
      apply max_le
      · have h1 := Nat.mul_le_mul_left (4 * (C_u + 1) ^ 2) hB2k_le
        nlinarith
      · have hB_ek : B ≤ B ^ e_k := by
          simpa [pow_one] using Nat.pow_le_pow_right hB1 (show 1 ≤ e_k by dsimp [e_k]; omega)
        nlinarith
    -- Apply glueability to the leaf set of all `ueoplActTree F_ptr.succ F_ptr.pred v`.
    let actT (v : Fin m × Fin m) := ueoplActTree F_ptr.succ F_ptr.pred v
    let P : Set (PartialAssign (Fin (R.inputLen n))) :=
      { p | ∃ (v : Fin m × Fin m) (b : Bool), (p, b) ∈ dtPartialLeaves (actT v) }
    have hP_sz : ∀ p ∈ P, p.size ≤ k := by
      rintro p ⟨v, b, hp⟩
      exact le_trans (dtPartialLeaves_size_le (actT v) hp)
        (le_trans (depth_ueoplActTree_le hF_ptr_d.1 hF_ptr_d.2.1 v) (le_max_left _ _))
    obtain ⟨C, hC_d, hC_glue⟩ := hN₀ n hge k hk_ge hk_le P hP_sz
    let T' (v : Fin m × Fin m) : DecisionTree (Fin (R.inputLen n)) Bool :=
      dtCompleteLeaves C (actT v)
    let d' : ℕ := k + C_g * k ^ e_g
    have hT'_d : ∀ v, (T' v).depth ≤ d' := fun v =>
      le_trans (depth_dtCompleteLeaves_le C (actT v) (C_g * k ^ e_g) fun p b hp =>
        hC_d p ⟨v, b, hp⟩)
        (Nat.add_le_add_right
          (le_trans (depth_ueoplActTree_le hF_ptr_d.1 hF_ptr_d.2.1 v) (le_max_left _ _)) _)
    have hT'_eval : ∀ v x, (T' v).eval x = (actT v).eval x := fun v x =>
      eval_dtCompleteLeaves C (actT v) x
    have hF_sol_d : ∀ o, (F_ptr.sol o).depth ≤ k := fun o =>
      le_trans (hF_ptr_d.2.2 o) (le_trans (by omega : d₀ ≤ 2 * d₀) (le_max_left _ _))
    have hT'_sub : { q | ∃ (v : Fin m × Fin m) (b : Bool), (q, b) ∈ dtPartialLeaves (T' v) } ⊆
        ⋃ p ∈ P, completionSet (C p) p := by
      rintro q ⟨v, b, hq⟩
      obtain ⟨p, hp, hcomp_q⟩ := dtPartialLeaves_dtCompleteLeaves_mem C (actT v) hq
      exact Set.mem_biUnion ⟨v, b, hp⟩ hcomp_q
    have hT'_glue : IsKGlueable (R.problem n) k
        { q | ∃ (v : Fin m × Fin m) (b : Bool), (q, b) ∈ dtPartialLeaves (T' v) } :=
      fun q₁ hq₁ q₂ hq₂ hnw₁ hnw₂ hcons =>
        hC_glue q₁ (hT'_sub hq₁) q₂ (hT'_sub hq₂) hnw₁ hnw₂ hcons
    -- Build row-finders `A_r` of depth `≤ d' * d'` via `exists_dt_find_pairwise_inconsistent`!
    have hA_ex : ∀ r : Fin m,
        ∃ T : DecisionTree (Fin (R.inputLen n)) (Option (Fin m)),
          T.depth ≤ d' * d' ∧
          ∀ x : Fin (R.inputLen n) → Bool,
            (∀ (c : Fin m) (q : PartialAssign (Fin (R.inputLen n))),
              (q, true) ∈ dtPartialLeaves (T' (r, c)) → ¬ q.Witnessing (R.problem n) →
              q.Extends x → T.eval x = some c) ∧
            (∀ c : Fin m, T.eval x = some c → (actT (r, c)).eval x = true) := by
      intro r
      let L_r : List (PartialAssign (Fin (R.inputLen n)) × Fin m) :=
        (List.finRange m).flatMap fun c =>
          ((dtPartialLeaves (T' (r, c))).filter fun pb =>
            decide (pb.2 = true ∧ ¬ pb.1.Witnessing (R.problem n))).map fun pb => (pb.1, c)
      have hmem_Lr : ∀ q c, (q, c) ∈ L_r ↔
          (q, true) ∈ dtPartialLeaves (T' (r, c)) ∧ ¬ q.Witnessing (R.problem n) := by
        intro q c
        simp only [L_r, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
          List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨c', ⟨q', b'⟩, ⟨hq', rfl, hnw⟩, rfl, rfl⟩; exact ⟨hq', hnw⟩
        · rintro ⟨hq, hnw⟩; exact ⟨c, (q, true), ⟨hq, rfl, hnw⟩, rfl, rfl⟩
      obtain ⟨T, hTd, hTspec⟩ := exists_dt_find_pairwise_inconsistent d' L_r
        (fun q c hmem => by
          obtain ⟨hq, _⟩ := (hmem_Lr q c).mp hmem
          exact le_trans (dtPartialLeaves_size_le (T' (r, c)) hq) (hT'_d (r, c)))
        (fun q₁ c₁ q₂ c₂ h1 h2 hcons => by
          obtain ⟨hq₁, hnw₁⟩ := (hmem_Lr q₁ c₁).mp h1
          obtain ⟨hq₂, hnw₂⟩ := (hmem_Lr q₂ c₂).mp h2
          have := claim_ueopl_row_inconsistent F_ptr hF_sol_d T' hT'_eval hT'_glue
            hq₁ hq₂ hnw₁ hnw₂ hcons
          exact ⟨this.2, this.1⟩)
      refine ⟨T, hTd, fun x => ⟨fun c q hq hnw hqx =>
        (hTspec x).1 q c ((hmem_Lr q c).mpr ⟨hq, hnw⟩) hqx, fun c hc => ?_⟩⟩
      by_contra hnot
      have hex : ∃ q c', (q, c') ∈ L_r ∧ q.Extends x := by
        by_contra hall
        push Not at hall
        have hnone := (hTspec x).2 hall
        rw [hc] at hnone; cases hnone
      rcases hex with ⟨q, c', hm, hqx⟩
      have heq := (hTspec x).1 q c' hm hqx
      rw [hc, Option.some.injEq] at heq; subst heq
      obtain ⟨hq, _⟩ := (hmem_Lr q c).mp hm
      have hev := dtPartialLeaves_eval (T' (r, c)) hq x hqx
      rw [hT'_eval] at hev
      exact hnot hev
    let A : Fin m → DecisionTree (Fin (R.inputLen n)) (Option (Fin m)) :=
      fun r => Classical.choose (hA_ex r)
    let fallback : R.Output n := Classical.choose ((R.problem n).total fun _ => false)
    let finish (r : Fin m) (c_r : Fin m) : DecisionTree (Fin (R.inputLen n)) (R.Output n) :=
      if hlt : r.val + 1 < m then
        (F_ptr.succ (r, c_r)).bind fun opt =>
          match opt with
          | none => F_ptr.sol (Sum.inl (r, c_r))
          | some k_col =>
            let nxt : Fin m × Fin m := (⟨r.val + 1, hlt⟩, k_col)
            (T' nxt).bind fun isAct =>
              if isAct then dtWitnessAtLeaf (R.problem n) fallback (PartialAssign.empty _) (T' nxt)
              else F_ptr.sol (Sum.inl nxt)
      else F_ptr.sol (Sum.inl (r, c_r))
    let zm : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    let T_solve : DecisionTree (Fin (R.inputLen n)) (R.Output n) :=
      (A zm).bind fun opt =>
        match opt with
        | some c₀ =>
          dtBinSearch A finish (Nat.clog 2 m) 0 m (Nat.pos_of_ne_zero (NeZero.ne m)) le_rfl
            (Nat.pos_of_ne_zero (NeZero.ne m)) c₀
        | none =>
          (T' (zm, zm)).bind fun isAct =>
            if isAct then
              dtWitnessAtLeaf (R.problem n) fallback (PartialAssign.empty _) (T' (zm, zm))
            else F_ptr.sol (Sum.inl (zm, zm))
    refine ⟨T_solve, ?_, fun x => ?_⟩
    · -- Depth bound `≤ C_main * B ^ E_main`.
      have hfin_d : ∀ r c_r, (finish r c_r).depth ≤ k + 2 * d' + k := fun r c_r => by
        unfold finish
        by_cases hlt : r.val + 1 < m
        · rw [dite_eq_left hlt]
          refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * d' + k) fun opt => ?_) ?_
          · cases opt with
            | none => exact le_trans (hF_sol_d _) (by omega)
            | some k_col =>
              refine le_trans (DecisionTree.depth_bind_le _ _ (d := max d' k) fun isAct => ?_) ?_
              · cases isAct
                · exact le_trans (hF_sol_d _) (le_max_right _ _)
                · exact le_trans (depth_dtWitnessAtLeaf_le _ _ _ _)
                    (le_trans (hT'_d _) (le_max_left _ _))
              · have := hT'_d (⟨r.val + 1, hlt⟩, k_col)
                have : max d' k ≤ d' + k := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
                omega
          · have hsd : (F_ptr.succ (r, c_r)).depth ≤ d₀ := hF_ptr_d.1 (r, c_r)
            have hd0k : d₀ ≤ k := le_trans (by omega) (le_max_left _ _)
            omega
        · rw [dite_eq_right hlt]; exact le_trans (hF_sol_d _) (by omega)
      have hTs_d : T_solve.depth ≤ (Nat.clog 2 m + 1) * (d' * d') + 2 * d' + 2 * k := by
        unfold T_solve
        refine le_trans (DecisionTree.depth_bind_le _ _
          (d := Nat.clog 2 m * (d' * d') + (k + 2 * d' + k)) fun opt => ?_) ?_
        · cases opt with
          | some c₀ =>
            exact depth_dtBinSearch_le A finish
              (fun r => (Classical.choose_spec (hA_ex r)).1) hfin_d
              (Nat.clog 2 m) 0 m _ _ _ c₀
          | none =>
            refine le_trans (DecisionTree.depth_bind_le _ _ (d := max d' k) fun isAct => ?_) ?_
            · cases isAct
              · exact le_trans (hF_sol_d _) (le_max_right _ _)
              · exact le_trans (depth_dtWitnessAtLeaf_le _ _ _ _)
                  (le_trans (hT'_d _) (le_max_left _ _))
            · have := hT'_d (zm, zm)
              have : max d' k ≤ d' + k := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
              omega
        · have hA0 : (A zm).depth ≤ d' * d' := (Classical.choose_spec (hA_ex zm)).1
          have hmul : (Nat.clog 2 m + 1) * (d' * d') = Nat.clog 2 m * (d' * d') + d' * d' :=
            Nat.succ_mul _ _
          omega
      have hTs_main : T_solve.depth ≤ C_main * B ^ E_main :=
        ueopl_fp_depth_arith hB1 hk_le (le_trans hlogm_le hFc) hTs_d
      exact le_trans hTs_main (Nat.mul_le_mul_right _ (Nat.le_add_right C_main M₀))
    · -- Correctness of `T_solve` on input `x`!
      let y : GridVar m → Bool := fun
        | (false, v, t) => encodeOpt m (ptrBits m) ((F_ptr.succ v).eval x) t
        | (true, v, t) => encodeOpt m (ptrBits m) ((F_ptr.pred v).eval x) t
      have hgs : ∀ v, gridSucc y v = (F_ptr.succ v).eval x := fun v =>
        decodeOpt_encodeOpt (lt_two_pow_ptrBits m) _
      have hgp : ∀ v, gridPred y v = (F_ptr.pred v).eval x := fun v =>
        decodeOpt_encodeOpt (lt_two_pow_ptrBits m) _
      have hact_iff : ∀ v, (actT v).eval x = true ↔ gridActive y v := fun v =>
        eval_ueoplActTree_iff F_ptr.succ F_ptr.pred v x
      unfold T_solve
      rw [DecisionTree.eval_bind]
      cases hA0 : (A zm).eval x with
      | none =>
        dsimp only
        rw [DecisionTree.eval_bind]
        cases hT0 : (T' (zm, zm)).eval x with
        | false =>
          refine F_ptr.correct x (Sum.inl (zm, zm)) (Or.inl (Or.inl ⟨rfl, rfl, ?_⟩))
          rw [← hact_iff, ← hT'_eval, hT0]; simp
        | true =>
          refine eval_dtWitnessAtLeaf_rel (R.problem n) fallback (T' (zm, zm))
            (PartialAssign.empty _) x (PartialAssign.extends_empty x) (fun q b hq hqx => ?_)
          have hb : b = true := by
            have := dtPartialLeaves_eval (T' (zm, zm)) hq x hqx
            rw [hT0] at this; exact this.symm
          subst hb
          by_contra hnw
          have hsome := (Classical.choose_spec (hA_ex zm)).2 x |>.1 zm q hq hnw hqx
          rw [hA0] at hsome; cases hsome
      | some c₀ =>
        dsimp only
        have hspan : m - 0 ≤ 2 ^ Nat.clog 2 m := by
          simpa using Nat.le_pow_clog (b := 2) (by decide) m
        obtain ⟨r, c_r, hAr, hAnxt, hev_bs⟩ :=
          eval_dtBinSearch_spec A finish x (Nat.clog 2 m) 0 m
            (Nat.pos_of_ne_zero (NeZero.ne m)) le_rfl (Nat.pos_of_ne_zero (NeZero.ne m))
            c₀ hspan hA0 (Or.inl rfl)
        rw [hev_bs]
        have hact_r : gridActive y (r, c_r) :=
          (hact_iff (r, c_r)).mp (((Classical.choose_spec (hA_ex r)).2 x).2 c_r hAr)
        unfold finish
        by_cases hlt : r.val + 1 < m
        · rw [dite_eq_left hlt, DecisionTree.eval_bind]
          have hAnxt_none : (A ⟨r.val + 1, hlt⟩).eval x = none := by
            rcases hAnxt with hlast | hnone
            · omega
            · exact hnone hlt
          simp only [gridActive_iff] at hact_r
          rw [dite_eq_left hlt] at hact_r
          rcases hact_r with ⟨k_col, hsk, hpk⟩
          rw [hgs] at hsk
          rw [hsk]
          dsimp only
          rw [DecisionTree.eval_bind]
          let nxt : Fin m × Fin m := (⟨r.val + 1, hlt⟩, k_col)
          cases hTnxt : (T' nxt).eval x with
          | false =>
            refine F_ptr.correct x (Sum.inl nxt) (Or.inl (Or.inr (Or.inr ⟨?_, ?_⟩)))
            · rw [← hact_iff, ← hT'_eval, hTnxt]; simp
            · refine ⟨Nat.succ_pos r.val, c_r, hpk, ?_⟩
              have hr_eq : (⟨r.val + 1 - 1, by omega⟩ : Fin m) = r := Fin.ext (by simp)
              rw [hr_eq, hgs]; exact hsk
          | true =>
            refine eval_dtWitnessAtLeaf_rel (R.problem n) fallback (T' nxt)
              (PartialAssign.empty _) x (PartialAssign.extends_empty x) (fun q b hq hqx => ?_)
            have hb : b = true := by
              have := dtPartialLeaves_eval (T' nxt) hq x hqx
              rw [hTnxt] at this; exact this.symm
            subst hb
            by_contra hnw
            have hsome :=
              ((Classical.choose_spec (hA_ex ⟨r.val + 1, hlt⟩)).2 x).1 k_col q hq hnw hqx
            rw [hAnxt_none] at hsome; cases hsome
        · rw [dite_eq_right hlt]
          have hlast : r.val + 1 = m := by have := r.isLt; omega
          exact F_ptr.correct x (Sum.inl (r, c_r)) (Or.inl (Or.inr (Or.inl ⟨hlast, hact_r⟩)))

end

end Papers.arxiv_2205_02168
