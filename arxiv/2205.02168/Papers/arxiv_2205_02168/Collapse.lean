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

public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.CollapseSOPL
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.RevResToGrid

import Papers.arxiv_2205_02168.CollapseEoPLBase

/-!
# Black-Box Collapse Theorems (`SOPL ∩ PPAD ⊆ EOPL`, `PLS ∩ PPAD ⊆ EOPL`, Section 8)

Formalizes the second black-box collapse theorem of Section 8 (`main.tex:1807-1811`):
- `theorem_collapse_sopl_eol`: a depth-`d₁` `SoPL_{L₁}` pointer formulation and a depth-`d₂`
  `EoL_{s₂}` pointer formulation combine into a depth-`O(d₁ + d₂)` `EoPL_L` pointer formulation.
- `theorem_collapse_sod_eol`: combining `theorem_collapse_sod_sol` and `theorem_collapse_sopl_eol`
  yields a depth-`O(d)` `EoPL_{s^{O(1)}}` pointer formulation from `SoD_{s₁}` and `EoL_{s₂}`.
-/

namespace Papers.arxiv_2205_02168

open Cslib

public section

/-! ## Black-box collapse 2: `SoPL_{L₁} + EoL_{s₂} → EoPL_L` and `SoD_{s₁} + EoL_{s₂} → EoPL` -/

/-- **Black-box `SOPL ∩ PPAD ⊆ EOPL`**: Given a depth-`d₁` `SoPL_{L₁}` pointer formulation and a
depth-`d₂` `EoL_{s₂}` pointer formulation of `R`, there is a depth-`(4 * d₁ + 4 * d₂)` `EoPL_L`
pointer formulation of `R` with `L = 1 + s₂ * L₁ * (L₁ + 2)`. -/
public theorem theorem_collapse_sopl_eol {ι O : Type*} {R : TotalSearchProblem ι O}
    {L₁ s₂ d₁ d₂ : ℕ} [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (hd₁ : F₁.HasDepth d₁) (hd₂ : F₂.HasDepth d₂) :
    let L := 1 + s₂ * L₁ * (L₁ + 2)
    have : NeZero L := ⟨by omega⟩
    ∃ F : GridPtrFormulation R L true, F.HasDepth (4 * d₁ + 4 * d₂) := by
  intro L
  have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hs₂_pos : 0 < s₂ := Nat.pos_of_ne_zero (NeZero.ne s₂)
  have : NeZero L := ⟨by omega⟩
  -- Degenerate case `L₁ = 1`: `(0, 0)` is unconditionally a `SoPL_1` solution.
  by_cases hL₁1 : L₁ = 1
  · refine ⟨{
      succ := fun _ => DecisionTree.leaf none
      pred := fun _ => DecisionTree.leaf none
      sol := fun _ => F₁.sol (⟨0, hL₁_pos⟩, ⟨0, hL₁_pos⟩)
      correct := fun x _ _ => by
        refine F₁.correct x (⟨0, hL₁_pos⟩, ⟨0, hL₁_pos⟩) ?_
        let y₁ : GridVar L₁ → Bool := fun
          | (false, v, t) => encodeOpt L₁ (ptrBits L₁) ((F₁.succ v).eval x) t
          | (true, v, t) => encodeOpt L₁ (ptrBits L₁) ((F₁.pred v).eval x) t
        change soplRel y₁ (⟨0, hL₁_pos⟩, ⟨0, hL₁_pos⟩)
        by_cases hact : gridActive y₁ (⟨0, hL₁_pos⟩, ⟨0, hL₁_pos⟩)
        · exact Or.inr (Or.inl ⟨by dsimp; omega, hact⟩)
        · exact Or.inl ⟨rfl, rfl, hact⟩
    }, ?_⟩
    exact ⟨fun _ => by simp [DecisionTree.depth_leaf],
      fun _ => by simp [DecisionTree.depth_leaf],
      fun _ => le_trans (hd₁.2.2 _) (by omega)⟩
  -- Degenerate case `s₂ = 1`: `0` is unconditionally an `EoL_1` solution.
  by_cases hs₂1 : s₂ = 1
  · refine ⟨{
      succ := fun _ => DecisionTree.leaf none
      pred := fun _ => DecisionTree.leaf none
      sol := fun _ => F₂.sol ⟨0, hs₂_pos⟩
      correct := fun x _ _ => by
        refine F₂.correct x ⟨0, hs₂_pos⟩ ?_
        left; left
        refine ⟨rfl, fun ⟨hne, _⟩ => hne (by
          have hlt := (lineSucc (fun
            | (false, u, t) => bitOfNat (finBits s₂) ((F₂.succ u).eval x).val t
            | (true, u, t) => bitOfNat (finBits s₂) ((F₂.pred u).eval x).val t)
            ⟨0, hs₂_pos⟩).isLt
          omega)⟩
    }, ?_⟩
    exact ⟨fun _ => by simp [DecisionTree.depth_leaf],
      fun _ => by simp [DecisionTree.depth_leaf],
      fun _ => le_trans (hd₂.2.2 _) (by omega)⟩
  -- Main case: `2 ≤ L₁` and `2 ≤ s₂`.
  have hL₁2 : 2 ≤ L₁ := by omega
  have hs₂2 : 2 ≤ s₂ := by omega
  refine ⟨⟨collapseSuccDT F₁ F₂, collapsePredDT F₁ F₂, collapseSolDT F₁ F₂, ?_⟩,
    collapse_depth_bounds F₁ F₂ hd₁ hd₂⟩
  intro x u y hu
  let y₁ : GridVar L₁ → Bool := fun
    | (false, v, t) => encodeOpt L₁ (ptrBits L₁) ((F₁.succ v).eval x) t
    | (true, v, t) => encodeOpt L₁ (ptrBits L₁) ((F₁.pred v).eval x) t
  let y₂ : LineVar s₂ → Bool := fun
    | (false, v, t) => bitOfNat (finBits s₂) ((F₂.succ v).eval x).val t
    | (true, v, t) => bitOfNat (finBits s₂) ((F₂.pred v).eval x).val t
  have hy₁_succ : ∀ v, gridSucc y₁ v = (F₁.succ v).eval x := fun v =>
    decodeOpt_encodeOpt (lt_two_pow_ptrBits L₁) _
  have hy₁_pred : ∀ v, gridPred y₁ v = (F₁.pred v).eval x := fun v =>
    decodeOpt_encodeOpt (lt_two_pow_ptrBits L₁) _
  have hy₂_succ : ∀ v, lineSucc y₂ v = (F₂.succ v).eval x := fun v => by
    simp only [lineSucc_eq_decodeFin, decodeFin_eq_dite]
    have hlt : ((F₂.succ v).eval x).val < 2 ^ finBits s₂ :=
      lt_of_lt_of_le ((F₂.succ v).eval x).isLt (le_two_pow_finBits s₂)
    simp [y₂, decodeNat_bitOfNat hlt, ((F₂.succ v).eval x).isLt]
  have hy₂_pred : ∀ v, linePred y₂ v = (F₂.pred v).eval x := fun v => by
    simp only [linePred_eq_decodeFin, decodeFin_eq_dite]
    have hlt : ((F₂.pred v).eval x).val < 2 ^ finBits s₂ :=
      lt_of_lt_of_le ((F₂.pred v).eval x).isLt (le_two_pow_finBits s₂)
    simp [y₂, decodeNat_bitOfNat hlt, ((F₂.pred v).eval x).isLt]
  have hgy_succ : ∀ v, gridSucc y v = (collapseSuccDT F₁ F₂ v).eval x := fun v =>
    decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
  have hgy_pred : ∀ v, gridPred y v = (collapsePredDT F₁ F₂ v).eval x := fun v =>
    decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
  have hact₁_iff : ∀ v : Fin L₁ × Fin L₁,
      gridActive y₁ v ↔ ((dtGridAct F₁.succ F₁.pred v).eval x).isSome = true := by
    intro v; simp only [gridActive_iff]
    by_cases hv : v.1.val + 1 < L₁
    · simp only [hv, ↓reduceDIte, hy₁_succ, hy₁_pred]
      constructor
      · rintro ⟨k, hs, hp⟩
        have hsome : (dtGridAct F₁.succ F₁.pred v).eval x = some k :=
          (eval_dtGridAct_eq_some x v k).mpr ⟨hs, fun _ => hp⟩
        simp [hsome]
      · intro his
        cases h : (dtGridAct F₁.succ F₁.pred v).eval x with
        | none => simp [h] at his
        | some k =>
          obtain ⟨hs, hp⟩ := (eval_dtGridAct_eq_some x v k).mp h
          exact ⟨k, hs, hp hv⟩
    · simp only [hv, ↓reduceDIte, hy₁_succ]
      constructor
      · intro his
        cases hs : (F₁.succ v).eval x with
        | none => simp [hs] at his
        | some k =>
          have hsome : (dtGridAct F₁.succ F₁.pred v).eval x = some k :=
            (eval_dtGridAct_eq_some x v k).mpr ⟨hs, fun h => (hv h).elim⟩
          simp [hsome]
      · intro his
        cases h : (dtGridAct F₁.succ F₁.pred v).eval x with
        | none => simp [h] at his
        | some k =>
          obtain ⟨hs, _⟩ := (eval_dtGridAct_eq_some x v k).mp h
          simp [hs]
  have hpred₁_iff : ∀ v : Fin L₁ × Fin L₁,
      gridHasPred y₁ v ↔ ((dtGridPredAct F₁.succ F₁.pred v).eval x).isSome = true := by
    intro v; simp only [gridHasPred_iff]
    simp only [hy₁_succ, hy₁_pred]
    constructor
    · rintro ⟨hpos, a, hp, hs⟩
      have hsome : (dtGridPredAct F₁.succ F₁.pred v).eval x = some a :=
        (eval_dtGridPredAct_eq_some x v a).mpr ⟨hpos, hp, hs⟩
      simp [hsome]
    · intro his
      cases h : (dtGridPredAct F₁.succ F₁.pred v).eval x with
      | none => simp [h] at his
      | some a =>
        obtain ⟨hpos, hp, hs⟩ := (eval_dtGridPredAct_eq_some x v a).mp h
        exact ⟨hpos, a, hp, hs⟩
  have hout₂_iff : ∀ v : Fin s₂,
      lineHasOut y₂ v ↔ ((dtLineOut F₂.succ F₂.pred v).eval x).isSome = true := by
    intro v; simp only [lineHasOut_iff]; simp only [hy₂_succ, hy₂_pred]
    constructor
    · rintro ⟨hne, hp⟩
      have hsome : (dtLineOut F₂.succ F₂.pred v).eval x = some ((F₂.succ v).eval x) :=
        (eval_dtLineOut_eq_some x v _).mpr ⟨rfl, hne, hp⟩
      simp [hsome]
    · intro his
      cases h : (dtLineOut F₂.succ F₂.pred v).eval x with
      | none => simp [h] at his
      | some w =>
        obtain ⟨rfl, hne, hp⟩ := (eval_dtLineOut_eq_some x v w).mp h
        exact ⟨hne, hp⟩
  have hin₂_iff : ∀ v : Fin s₂,
      lineHasIn y₂ v ↔ ((dtLineIn F₂.succ F₂.pred v).eval x).isSome = true := by
    intro v; simp only [lineHasIn_iff]; simp only [hy₂_succ, hy₂_pred]
    constructor
    · rintro ⟨hne, hs⟩
      have hsome : (dtLineIn F₂.succ F₂.pred v).eval x = some ((F₂.pred v).eval x) :=
        (eval_dtLineIn_eq_some x v _).mpr ⟨hne, rfl, hs⟩
      simp [hsome]
    · intro his
      cases h : (dtLineIn F₂.succ F₂.pred v).eval x with
      | none => simp [h] at his
      | some w =>
        obtain ⟨hne, rfl, hs⟩ := (eval_dtLineIn_eq_some x v w).mp h
        exact ⟨hne, hs⟩
  have hsol₁ : ∀ v, soplRel y₁ v → R.rel x ((F₁.sol v).eval x) := fun v hv => F₁.correct x v hv
  have hsol₂ : ∀ v, eolRel y₂ v → R.rel x ((F₂.sol v).eval x) := fun v hv => by
    refine F₂.correct x v ?_
    change eolRel _ v
    convert hv using 1
    funext ⟨b, w, t⟩; cases b <;> rfl
  have hact_y : ∀ v : Fin L × Fin L,
      gridActive y v ↔ ((collapseSuccDT F₁ F₂ v).eval x).isSome = true := by
    intro v
    constructor
    · intro ha; simp only [gridActive_iff] at ha
      by_cases h : v.1.val + 1 < L
      · simp only [h, ↓reduceDIte, hgy_succ] at ha
        rcases ha with ⟨k, hs, _⟩; simp [hs]
      · simp only [h, ↓reduceDIte, hgy_succ] at ha; exact ha
    · intro his
      cases hs : (collapseSuccDT F₁ F₂ v).eval x with
      | none => simp [hs] at his
      | some c' =>
        obtain ⟨hlt, hp⟩ := collapse_succ_matched hL₁2 hs₂2 F₁ F₂ x v c' hs
        have hlt' : v.1.val + 1 < L := hlt
        simp only [gridActive_iff]
        simp only [hlt', ↓reduceDIte, hgy_succ, hgy_pred]
        exact ⟨c', hs, hp⟩
  have hpred_y : ∀ v : Fin L × Fin L,
      gridHasPred y v ↔ ((collapsePredDT F₁ F₂ v).eval x).isSome = true := by
    intro v
    constructor
    · rintro ⟨_, a, hp, _⟩; rw [hgy_pred] at hp; simp [hp]
    · intro his
      cases hp : (collapsePredDT F₁ F₂ v).eval x with
      | none => simp [hp] at his
      | some a =>
        obtain ⟨hpos, hs⟩ := collapse_pred_matched hL₁2 hs₂2 F₁ F₂ x v a hp
        exact ⟨hpos, a, by rw [hgy_pred]; exact hp, by rw [hgy_succ]; exact hs⟩
  -- Analyze all 4 `eoplRel y u` solution cases.
  rcases hu with (⟨hu1, hu2, hna⟩ | ⟨hulast, hact⟩ | ⟨hna, hp⟩) | ⟨hne00, hact, hnp⟩
  · -- Type 1: `(0, 0)` inactive — impossible since `L₁ ≥ 2` and `(0, 0) → (1, 0)` is active.
    exfalso; apply hna; rw [hact_y]
    rw [collapseSuccDT_col0 F₁ F₂ u hu2, ite_eq_left (by omega : u.1.val + 1 < L₁),
      DecisionTree.eval_leaf]
    rfl
  · -- Type 2: last row `u.1 = L - 1` active — impossible since `2 * L₁ < L`.
    exfalso
    rw [hact_y] at hact
    cases hs : (collapseSuccDT F₁ F₂ u).eval x with
    | none => simp [hs] at hact
    | some c' =>
      obtain ⟨hlt, _⟩ := collapse_succ_matched hL₁2 hs₂2 F₁ F₂ x u c' hs
      have hlt' : u.1.val + 1 < L := hlt
      omega
  · -- Type 3: proper sink (`¬ gridActive y u`, `gridHasPred y u`).
    rw [hact_y] at hna; rw [hpred_y] at hp
    by_cases hc0 : u.2.val = 0
    · rw [collapseSolDT_col0 F₁ F₂ u hc0]
      have hr_lt : 0 < u.1.val ∧ u.1.val < L₁ := by
        by_contra hnot
        rw [collapsePredDT_col0 F₁ F₂ u hc0, ite_eq_right hnot, DecisionTree.eval_leaf] at hp
        simp at hp
      have hr_last : u.1.val = L₁ - 1 := by
        by_contra hne
        apply hna
        rw [collapseSuccDT_col0 F₁ F₂ u hc0, ite_eq_left (by omega : u.1.val + 1 < L₁),
          DecisionTree.eval_leaf]
        rfl
      refine hsol₂ ⟨0, hs₂_pos⟩ (Or.inl (Or.inl ⟨rfl, ?_⟩))
      rw [hout₂_iff]
      intro hout
      apply hna
      rw [collapseSuccDT_col0 F₁ F₂ u hc0, ite_eq_right (by omega : ¬ (u.1.val + 1 < L₁)),
        ite_eq_left hr_last, DecisionTree.eval_map]
      cases h : (dtLineOut F₂.succ F₂.pred ⟨0, hs₂_pos⟩).eval x with
      | none => rw [h] at hout; simp at hout
      | some _ => rfl
    · rw [collapsePredDT_ne_col0 F₁ F₂ u hc0] at hp
      rw [collapseSuccDT_ne_col0 F₁ F₂ u hc0] at hna
      set idx := u.2.val - 1
      set yv := idx / collapseBlockSz L₁
      set rem := idx % collapseBlockSz L₁
      set tag := rem / L₁
      set cv := rem % L₁
      have hy : yv < s₂ := by
        by_contra hnot
        rw [dite_eq_right hnot, DecisionTree.eval_leaf] at hp; simp at hp
      have hy0 : yv ≠ 0 := by
        intro h0
        rw [dite_eq_left hy, ite_eq_left h0, DecisionTree.eval_leaf] at hp; simp at hp
      rw [dite_eq_left hy, ite_eq_right hy0] at hp hna
      let yF : Fin s₂ := ⟨yv, hy⟩
      let cF : Fin L₁ := ⟨cv, Nat.mod_lt rem hL₁_pos⟩
      by_cases htag0 : tag = 0
      · rw [ite_eq_left htag0] at hp hna
        have hr : 0 < u.1.val ∧ u.1.val < L₁ := by
          by_contra hnot
          rw [dite_eq_right hnot, DecisionTree.eval_leaf] at hp; simp at hp
        rw [dite_eq_left hr, DecisionTree.eval_map] at hp
        rw [dite_eq_left hr.2] at hna
        let pF : Fin L₁ := ⟨L₁ - 1 - u.1.val, by omega⟩
        have hact1 : ((dtGridAct F₁.succ F₁.pred (pF, cF)).eval x).isSome = true := by
          cases h : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
          | none => rw [h] at hp; simp at hp
          | some _ => rfl
        have hp0c0 : pF.val = 0 ∧ cF.val = 0 := by
          by_contra hne
          apply hna
          rw [ite_eq_right hne, DecisionTree.eval_bind]
          cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
          | some _ => simp [DecisionTree.eval_leaf]
          | none =>
            dsimp only; rw [DecisionTree.eval_map]
            cases h : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
            | none => rw [h] at hact1; simp at hact1
            | some _ => dsimp only; split_ifs <;> rfl
        rw [collapseSolDT_ne_col0 F₁ F₂ u hc0]
        change R.rel x ((if hy' : yv < s₂ then _ else F₁.sol (⟨0, hL₁_pos⟩, ⟨0, hL₁_pos⟩)).eval x)
        rw [dite_eq_left hy, ite_eq_left htag0, dite_eq_left hr.2, ite_eq_left hp0c0,
          DecisionTree.eval_bind]
        cases ha : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
        | none => rw [ha] at hact1; simp at hact1
        | some _ =>
          dsimp only
          rw [ite_eq_left hp0c0, DecisionTree.eval_bind] at hna
          refine hsol₂ yF (Or.inl (Or.inr ⟨hy0, ?_, ?_⟩))
          · rw [hin₂_iff]
            by_contra hni
            apply hna
            cases ho : (dtLineOut F₂.succ F₂.pred yF).eval x with
            | some _ => simp [DecisionTree.eval_leaf]
            | none =>
              dsimp only; rw [DecisionTree.eval_map]
              cases hi : (dtLineIn F₂.succ F₂.pred yF).eval x with
              | some _ => rw [hi] at hni; exact (hni rfl).elim
              | none => rfl
          · rw [hout₂_iff]; intro ho; apply hna
            cases h : (dtLineOut F₂.succ F₂.pred yF).eval x with
            | none => rw [h] at ho; simp at ho
            | some _ => simp [DecisionTree.eval_leaf]
      · rw [ite_eq_right htag0] at hp hna
        by_cases htag1 : tag = 1
        · rw [ite_eq_left htag1] at hp hna
          have hr1 : L₁ ≤ u.1.val ∧ u.1.val < 2 * L₁ := by
            by_contra hnot
            rw [dite_eq_right hnot, DecisionTree.eval_leaf] at hp; simp at hp
          rw [dite_eq_left hr1] at hp
          let pF : Fin L₁ := ⟨u.1.val - L₁, by omega⟩
          rw [collapseSolDT_ne_col0 F₁ F₂ u hc0]
          change R.rel x ((if hy' : yv < s₂ then _ else F₁.sol (⟨0, hL₁_pos⟩, ⟨0, hL₁_pos⟩)).eval x)
          rw [dite_eq_left hy, ite_eq_right htag0, ite_eq_left htag1, dite_eq_left hr1]
          by_cases hp0c0 : pF.val = 0 ∧ cF.val = 0
          · rw [ite_eq_left hp0c0, DecisionTree.eval_bind]
            have hnot_act1 : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x = none := by
              cases h : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
              | none => rfl
              | some _ =>
                exfalso; apply hna
                have hr_lt : L₁ ≤ u.1.val ∧ u.1.val + 1 < 2 * L₁ :=
                  ⟨hr1.1, by dsimp [pF] at hp0c0; omega⟩
                rw [dite_eq_left hr_lt, DecisionTree.eval_map, h]; rfl
            rw [hnot_act1]
            dsimp only
            refine hsol₁ (pF, cF) (Or.inl ⟨hp0c0.1, hp0c0.2, ?_⟩)
            rw [hact₁_iff, hnot_act1]; simp
          · rw [ite_eq_right hp0c0]
            rw [ite_eq_right hp0c0, DecisionTree.eval_bind] at hp
            refine hsol₁ (pF, cF) ?_
            by_cases hlast1 : pF.val + 1 = L₁
            · by_cases ha1 : gridActive y₁ (pF, cF)
              · exact Or.inr (Or.inl ⟨hlast1, ha1⟩)
              · refine Or.inr (Or.inr ⟨ha1, ?_⟩)
                rw [hpred₁_iff]
                cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
                | some _ => rfl
                | none =>
                  rw [hpr] at hp; dsimp only at hp; rw [DecisionTree.eval_map] at hp
                  rw [hact₁_iff] at ha1
                  cases ha : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
                  | none => rw [ha] at hp; simp at hp
                  | some _ => exact (ha1 (by rw [ha]; rfl)).elim
            · have hr_lt : L₁ ≤ u.1.val ∧ u.1.val + 1 < 2 * L₁ :=
                ⟨hr1.1, by dsimp [pF] at hlast1; omega⟩
              have hnot_act1 : ¬ gridActive y₁ (pF, cF) := by
                rw [hact₁_iff]; intro ha1; apply hna
                rw [dite_eq_left hr_lt, DecisionTree.eval_map]
                cases h : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
                | none => rw [h] at ha1; simp at ha1
                | some _ => rfl
              refine Or.inr (Or.inr ⟨hnot_act1, ?_⟩)
              rw [hpred₁_iff]
              cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
              | some _ => rfl
              | none =>
                rw [hpr] at hp; dsimp only at hp; rw [DecisionTree.eval_map] at hp
                rw [hact₁_iff] at hnot_act1
                cases ha : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
                | none => rw [ha] at hp; simp at hp
                | some _ => exact (hnot_act1 (by rw [ha]; rfl)).elim
        · -- Bridge wire node: impossible to be a proper sink.
          exfalso
          rw [ite_eq_right htag1] at hp hna
          have htagW : 3 ≤ tag ∧ tag < L₁ + 2 := by
            by_contra hnot
            rw [dite_eq_right hnot, DecisionTree.eval_leaf] at hp; simp at hp
          rw [dite_eq_left htagW] at hp hna
          let pF : Fin L₁ := ⟨tag - 2, by omega⟩
          have hrW : L₁ - pF.val ≤ u.1.val ∧ u.1.val ≤ L₁ + pF.val - 1 := by
            by_contra hnot
            rw [ite_eq_right hnot, DecisionTree.eval_leaf] at hp; simp at hp
          rw [ite_eq_left hrW, DecisionTree.eval_bind] at hp hna
          apply hna
          cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
          | some _ => rw [hpr] at hp; simp [DecisionTree.eval_leaf] at hp
          | none =>
            rw [hpr] at hp; dsimp only at hp ⊢; rw [DecisionTree.eval_map] at hp ⊢
            cases ha : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
            | none => rw [ha] at hp; simp at hp
            | some _ => dsimp only; split_ifs <;> rfl
  · -- Type 4: proper source (`u ≠ (0, 0)`, `gridActive y u`, `¬ gridHasPred y u`).
    rw [hact_y] at hact; rw [hpred_y] at hnp
    by_cases hc0 : u.2.val = 0
    · exfalso
      have hu1_pos : 0 < u.1.val := by
        rcases hne00 with h | h
        · exact Nat.pos_of_ne_zero h
        · exact (h hc0).elim
      have hr_lt : u.1.val < L₁ := by
        by_contra hge
        rw [collapseSuccDT_col0 F₁ F₂ u hc0, ite_eq_right (by omega : ¬ (u.1.val + 1 < L₁)),
          ite_eq_right (by omega : ¬ (u.1.val = L₁ - 1)), DecisionTree.eval_leaf] at hact
        simp at hact
      apply hnp
      rw [collapsePredDT_col0 F₁ F₂ u hc0, ite_eq_left ⟨hu1_pos, hr_lt⟩, DecisionTree.eval_leaf]
      rfl
    · rw [collapseSuccDT_ne_col0 F₁ F₂ u hc0] at hact
      rw [collapsePredDT_ne_col0 F₁ F₂ u hc0] at hnp
      set idx := u.2.val - 1
      set yv := idx / collapseBlockSz L₁
      set rem := idx % collapseBlockSz L₁
      set tag := rem / L₁
      set cv := rem % L₁
      have hy : yv < s₂ := by
        by_contra hnot
        rw [dite_eq_right hnot, DecisionTree.eval_leaf] at hact; simp at hact
      have hy0 : yv ≠ 0 := by
        intro h0
        rw [dite_eq_left hy, ite_eq_left h0, DecisionTree.eval_leaf] at hact; simp at hact
      rw [dite_eq_left hy, ite_eq_right hy0] at hact hnp
      let yF : Fin s₂ := ⟨yv, hy⟩
      let cF : Fin L₁ := ⟨cv, Nat.mod_lt rem hL₁_pos⟩
      by_cases htag0 : tag = 0
      · rw [ite_eq_left htag0] at hact hnp
        have hr : u.1.val < L₁ := by
          by_contra hnot
          rw [dite_eq_right hnot, DecisionTree.eval_leaf] at hact; simp at hact
        rw [dite_eq_left hr] at hact
        let pF : Fin L₁ := ⟨L₁ - 1 - u.1.val, by omega⟩
        rw [collapseSolDT_ne_col0 F₁ F₂ u hc0]
        change R.rel x ((if hy' : yv < s₂ then _ else F₁.sol (⟨0, hL₁_pos⟩, ⟨0, hL₁_pos⟩)).eval x)
        rw [dite_eq_left hy, ite_eq_left htag0, dite_eq_left hr]
        by_cases hp0c0 : pF.val = 0 ∧ cF.val = 0
        · rw [ite_eq_left hp0c0, DecisionTree.eval_bind]
          have hr_pos : 0 < u.1.val := by dsimp [pF] at hp0c0; omega
          have hnot_act1 : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x = none := by
            cases h : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
            | none => rfl
            | some _ =>
              exfalso; apply hnp
              rw [dite_eq_left ⟨hr_pos, hr⟩, DecisionTree.eval_map, h]; rfl
          rw [hnot_act1]
          dsimp only
          refine hsol₁ (pF, cF) (Or.inl ⟨hp0c0.1, hp0c0.2, ?_⟩)
          rw [hact₁_iff, hnot_act1]; simp
        · rw [ite_eq_right hp0c0]
          rw [ite_eq_right hp0c0, DecisionTree.eval_bind] at hact
          refine hsol₁ (pF, cF) ?_
          by_cases hu0 : u.1.val = 0
          · have hlast1 : pF.val + 1 = L₁ := by dsimp [pF]; omega
            by_cases ha1 : gridActive y₁ (pF, cF)
            · exact Or.inr (Or.inl ⟨hlast1, ha1⟩)
            · refine Or.inr (Or.inr ⟨ha1, ?_⟩)
              rw [hpred₁_iff]
              cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
              | some _ => rfl
              | none =>
                rw [hpr] at hact; dsimp only at hact; rw [DecisionTree.eval_map] at hact
                rw [hact₁_iff] at ha1
                cases ha : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
                | none => rw [ha] at hact; simp at hact
                | some _ => exact (ha1 (by rw [ha]; rfl)).elim
          · have hr_pos : 0 < u.1.val := Nat.pos_of_ne_zero hu0
            have hnot_act1 : ¬ gridActive y₁ (pF, cF) := by
              rw [hact₁_iff]; intro ha1; apply hnp
              rw [dite_eq_left ⟨hr_pos, hr⟩, DecisionTree.eval_map]
              cases h : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
              | none => rw [h] at ha1; simp at ha1
              | some _ => rfl
            refine Or.inr (Or.inr ⟨hnot_act1, ?_⟩)
            rw [hpred₁_iff]
            cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
            | some _ => rfl
            | none =>
              rw [hpr] at hact; dsimp only at hact; rw [DecisionTree.eval_map] at hact
              rw [hact₁_iff] at hnot_act1
              cases ha : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
              | none => rw [ha] at hact; simp at hact
              | some _ => exact (hnot_act1 (by rw [ha]; rfl)).elim
      · rw [ite_eq_right htag0] at hact hnp
        by_cases htag1 : tag = 1
        · rw [ite_eq_left htag1] at hact hnp
          have hr1 : L₁ ≤ u.1.val ∧ u.1.val + 1 < 2 * L₁ := by
            by_contra hnot
            rw [dite_eq_right hnot, DecisionTree.eval_leaf] at hact; simp at hact
          have hr1' : L₁ ≤ u.1.val ∧ u.1.val < 2 * L₁ := ⟨hr1.1, by omega⟩
          rw [dite_eq_left hr1, DecisionTree.eval_map] at hact
          rw [dite_eq_left hr1'] at hnp
          let pF : Fin L₁ := ⟨u.1.val - L₁, by omega⟩
          have hact1 : ((dtGridAct F₁.succ F₁.pred (pF, cF)).eval x).isSome = true := by
            cases h : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
            | none => rw [h] at hact; simp at hact
            | some _ => rfl
          have hp0c0 : pF.val = 0 ∧ cF.val = 0 := by
            by_contra hne
            apply hnp
            rw [ite_eq_right hne, DecisionTree.eval_bind]
            cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
            | some _ => simp [DecisionTree.eval_leaf]
            | none =>
              dsimp only; rw [DecisionTree.eval_map]
              cases ha : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
              | none => rw [ha] at hact1; simp at hact1
              | some _ => dsimp only; split_ifs <;> rfl
          rw [collapseSolDT_ne_col0 F₁ F₂ u hc0]
          change R.rel x ((if hy' : yv < s₂ then _ else F₁.sol (⟨0, hL₁_pos⟩, ⟨0, hL₁_pos⟩)).eval x)
          rw [dite_eq_left hy, ite_eq_right htag0, ite_eq_left htag1, dite_eq_left hr1',
            ite_eq_left hp0c0, DecisionTree.eval_bind]
          cases ha : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
          | none => rw [ha] at hact1; simp at hact1
          | some _ =>
            dsimp only
            rw [ite_eq_left hp0c0, DecisionTree.eval_bind] at hnp
            refine hsol₂ yF (Or.inr ⟨hy0, ?_, ?_⟩)
            · rw [hin₂_iff]; intro hi; apply hnp
              cases h : (dtLineIn F₂.succ F₂.pred yF).eval x with
              | none => rw [h] at hi; simp at hi
              | some _ => simp [DecisionTree.eval_leaf]
            · rw [hout₂_iff]
              by_contra hno
              apply hnp
              cases hi : (dtLineIn F₂.succ F₂.pred yF).eval x with
              | some _ => simp [DecisionTree.eval_leaf]
              | none =>
                dsimp only; rw [DecisionTree.eval_map]
                cases ho : (dtLineOut F₂.succ F₂.pred yF).eval x with
                | some _ => rw [ho] at hno; exact (hno rfl).elim
                | none => rfl
        · -- Bridge wire node: impossible to be a proper source.
          exfalso
          rw [ite_eq_right htag1] at hact hnp
          have htagW : 3 ≤ tag ∧ tag < L₁ + 2 := by
            by_contra hnot
            rw [dite_eq_right hnot, DecisionTree.eval_leaf] at hact; simp at hact
          rw [dite_eq_left htagW] at hact hnp
          let pF : Fin L₁ := ⟨tag - 2, by omega⟩
          have hrW : L₁ - pF.val ≤ u.1.val ∧ u.1.val ≤ L₁ + pF.val - 1 := by
            by_contra hnot
            rw [ite_eq_right hnot, DecisionTree.eval_leaf] at hact; simp at hact
          rw [ite_eq_left hrW, DecisionTree.eval_bind] at hact hnp
          apply hnp
          cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
          | some _ => rw [hpr] at hact; simp [DecisionTree.eval_leaf] at hact
          | none =>
            rw [hpr] at hact; dsimp only at hact ⊢; rw [DecisionTree.eval_map] at hact ⊢
            cases ha : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
            | none => rw [ha] at hact; simp at hact
            | some _ => dsimp only; split_ifs <;> rfl

/-- **Black-box `PLS ∩ PPAD ⊆ EOPL` (`main.tex:1807-1810`)**: Given a depth-`d₁` `SoD_{s₁}`
pointer formulation and a depth-`d₂` `EoL_{s₂}` pointer formulation of `R`, there is a
depth-`(28 * max d₁ d₂)` `EoPL_L` pointer formulation of `R` with polynomial grid size
`L = 1 + s₂ * s^3 * (s^3 + 2)` (`s = max s₁ s₂`). -/
public theorem theorem_collapse_sod_eol {ι O : Type*} {R : TotalSearchProblem ι O}
    {s₁ s₂ d₁ d₂ : ℕ} [NeZero s₁] [NeZero s₂]
    (F₁ : SoDPtrFormulation R s₁) (F₂ : LinePtrFormulation R s₂ true)
    (hd₁ : F₁.HasDepth d₁) (hd₂ : F₂.HasDepth d₂) :
    let s := max s₁ s₂
    let L := 1 + s₂ * s ^ 3 * (s ^ 3 + 2)
    have : NeZero L := ⟨by omega⟩
    ∃ F : GridPtrFormulation R L true, F.HasDepth (28 * max d₁ d₂) := by
  intro s L
  have hs₁_pos : 0 < s₁ := Nat.pos_of_ne_zero (NeZero.ne s₁)
  have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos (le_max_left s₁ s₂)
  have : NeZero (s ^ 3) := ⟨Nat.ne_of_gt (pow_pos hs_pos 3)⟩
  let F₂_sol : LinePtrFormulation R s₂ false := {
    succ := F₂.succ
    pred := F₂.pred
    sol := F₂.sol
    correct := fun x v hv => F₂.correct x v (Or.inl hv)
  }
  have hd₂_sol : F₂_sol.HasDepth d₂ := hd₂
  obtain ⟨F_sopl, hF_sopl⟩ := theorem_collapse_sod_sol F₁ F₂_sol hd₁ hd₂_sol
  obtain ⟨F_eopl, hF_eopl⟩ := theorem_collapse_sopl_eol F_sopl F₂ hF_sopl hd₂
  refine ⟨F_eopl, ?_⟩
  have hd₂_le : d₂ ≤ max d₁ d₂ := le_max_right d₁ d₂
  exact ⟨fun u => le_trans (hF_eopl.1 u) (by omega),
    fun u => le_trans (hF_eopl.2.1 u) (by omega),
    fun u => le_trans (hF_eopl.2.2 u) (by omega)⟩

end

end Papers.arxiv_2205_02168
