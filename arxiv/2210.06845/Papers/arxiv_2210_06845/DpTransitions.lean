/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.GridVM

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Live-Label DP Predicate and Transition Soundness (`arXiv:2210.06845`, Section 3)

Defines `dpGridPred` and proves soundness and completeness of the `.empty`, `.vertex`, `.union`,
`.join`, and `.relabel` GridVM macro transitions.
-/

public section

open Cslib.Complexity Function PaperLib PaperLib.Computability PaperLib.SimpleGraph Set

namespace Papers.arxiv_2210_06845

/-! ### 1. Live-Label DP Specification and Transition Soundness (`2 ≤ B`) -/

theorem nonempty_of_two_le_signatureNumber {W : Type}
    {H : _root_.SimpleGraph W} (h2 : 2 ≤ signatureNumber H) : Nonempty W := by
  by_contra hne
  have : IsEmpty W := not_nonempty_iff.mp hne
  have : IsEmpty (SignatureSets H) := ⟨fun ⟨_, ⟨w, _⟩, _⟩ ↦ isEmptyElim w⟩
  simp [signatureNumber_eq_card] at h2

/-- Whether active label slot `j` occurs in `e : CwExpr k`. -/
@[expose]
def hasActLabel {k : ℕ} (act : List ℕ) (e : _root_.SimpleGraph.CwExpr k)
    (j : Fin act.length) : Prop :=
  ∃ x : e.Vertex, (e.label x).1 = act[j.1]

theorem hasActLabel_iff {k : ℕ} {act : List ℕ} {e : _root_.SimpleGraph.CwExpr k}
    {j : Fin act.length} :
    hasActLabel act e j ↔ ∃ x : e.Vertex, (e.label x).1 = act[j.1] :=
  Iff.rfl

/-- Live-label dynamic programming predicate `dpGridPred` at subexpression `e` under outer join
demand `N : List Bool`: dead coordinates must be `0`, while live coordinates `j` (`hasActLabel` and
`N[j] = true`) satisfy `(sigEquiv (p j)).1 ⊆ S_H(h(V^{act[j]}_e))` for a common homomorphism
`h : e.graph →g H`. -/
noncomputable def dpGridPred {W : Type} [Fintype W] {H : _root_.SimpleGraph W} {B k : ℕ}
    (sigEquiv : Fin B ≃ SignatureSets H) (act : List ℕ)
    (e : _root_.SimpleGraph.CwExpr k) (N : List Bool) (p : Fin act.length → Fin B) : Bool := by
  classical
  exact decide (
    (∀ j : Fin act.length, ¬ (hasActLabel act e j ∧ N.getD j.1 false = true) → (p j).1 = 0) ∧
    ∃ h : e.graph →g H,
      ∀ j : Fin act.length, (hasActLabel act e j ∧ N.getD j.1 false = true) →
        (sigEquiv (p j)).1 ⊆ sigSet H (h '' {x : e.Vertex | (e.label x).1 = act[j.1]}))

private lemma dpGridPred_eq_true_iff {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B k : ℕ} (sigEquiv : Fin B ≃ SignatureSets H) (act : List ℕ)
    (e : _root_.SimpleGraph.CwExpr k) (N : List Bool) (p : Fin act.length → Fin B) :
    dpGridPred sigEquiv act e N p = true ↔
      (∀ j : Fin act.length, ¬ (hasActLabel act e j ∧ N.getD j.1 false = true) → (p j).1 = 0) ∧
      ∃ h : e.graph →g H,
        ∀ j : Fin act.length, (hasActLabel act e j ∧ N.getD j.1 false = true) →
          (sigEquiv (p j)).1 ⊆ sigSet H (h '' {x : e.Vertex | (e.label x).1 = act[j.1]}) := by
  classical
  unfold dpGridPred
  simp only [decide_eq_true_eq]

theorem dpGridPred_root {W : Type} [Fintype W] {H : _root_.SimpleGraph W} {B k : ℕ}
    (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H) (act : List ℕ)
    (e : _root_.SimpleGraph.CwExpr k) :
    (encodeGrid B act.length
      (dpGridPred sigEquiv act e (List.replicate act.length false))).headD false =
      @decide (Nonempty (e.graph →g H)) (Classical.propDecidable _) := by
  classical
  have hBpos : 0 < B := by omega
  rw [headD_encodeGrid hBpos]
  unfold dpGridPred
  apply decide_eq_decide.mpr
  have hdead : ∀ j : Fin act.length,
      ¬ (hasActLabel act e j ∧ (List.replicate act.length false).getD j.1 false = true) := by
    intro j ⟨_, hN⟩
    simp [List.getD_eq_getElem?_getD, j.isLt] at hN
  exact ⟨fun ⟨_, h, _⟩ ↦ ⟨h⟩, fun ⟨h⟩ ↦ ⟨fun _ _ ↦ rfl, h, fun j hj ↦ (hdead j hj).elim⟩⟩

/-- Commands for `.union` lifting coordinates live in only one child before `andTop2Cmds`. -/
@[expose]
def unionLiftCmds (m : ℕ) (P₁ P₂ N : List Bool) : List ℕ :=
  ((List.range m).flatMap fun j ↦
    if N.getD j false && !P₁.getD j false && P₂.getD j false then onSecondCoordCmds m j 1
    else if N.getD j false && P₁.getD j false && !P₂.getD j false then onCoordCmds m j 1
    else []) ++ andTop2Cmds m

/-- Commands for active `.join` (`P'[ia] && P'[ib]`). -/
@[expose]
def joinStepCmds (B m ia ib : ℕ) (na nb : Bool) : List ℕ :=
  sumOverFinBCmds B m
    (fun c ↦ onCoordCmds m ib (4 + B + c.1) ++ onCoordCmds m ia (4 + 2 * B + c.1)) ++
  onCoordCmds m ia (if na then 2 else 3) ++
  onCoordCmds m ib (if nb then 2 else 3)

/-- Commands for `.relabel` (`a → b`). -/
@[expose]
def relabelStepCmds (B m ia ib : ℕ) (pa pb nb : Bool) : List ℕ :=
  if !pa || !nb then []
  else if !pb then
    sumOverFinBCmds B m (fun c ↦ onCoordCmds m ia (4 + c.1) ++ onCoordCmds m ib (4 + 3 * B + c.1))
  else
    sumOverFinBCmds B m (fun c ↦ onCoordCmds m ib (4 + B + c.1) ++ onCoordCmds m ia (4 + c.1))

theorem safeMacro_unionLiftCmds {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (m : ℕ) (P₁ P₂ N : List Bool) :
    SafeMacro hB sigEquiv m (unionLiftCmds m P₁ P₂ N) := by
  unfold unionLiftCmds
  have hfl : ∀ l : List ℕ, SafeMacro hB sigEquiv m
      (l.flatMap fun j ↦
        if N.getD j false && !P₁.getD j false && P₂.getD j false then
          onSecondCoordCmds m j 1
        else if N.getD j false && P₁.getD j false && !P₂.getD j false then
          onCoordCmds m j 1
        else []) := by
    intro l; induction l with
    | nil => exact SafeMacro.nil hB sigEquiv m
    | cons j tl ihl =>
        simp only [List.flatMap_cons]
        refine SafeMacro.append ?_ ihl
        split_ifs
        · exact safeMacro_onSecondCoordCmds hB sigEquiv m j 1
        · exact safeMacro_onCoordCmds hB sigEquiv m j 1
        · exact SafeMacro.nil hB sigEquiv m
  exact (hfl (List.range m)).append (safeMacro_andTop2Cmds hB sigEquiv m)

theorem safeMacro_joinStepCmds {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (m ia ib : ℕ) (na nb : Bool) :
    SafeMacro hB sigEquiv m (joinStepCmds B m ia ib na nb) := by
  unfold joinStepCmds
  exact ((safeMacro_sumOverFinBCmds hB sigEquiv m _ fun c ↦
      (safeMacro_onCoordCmds hB sigEquiv m ib _).append
        (safeMacro_onCoordCmds hB sigEquiv m ia _)).append
    (safeMacro_onCoordCmds hB sigEquiv m ia _)).append
    (safeMacro_onCoordCmds hB sigEquiv m ib _)

theorem safeMacro_relabelStepCmds {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (m ia ib : ℕ) (pa pb nb : Bool) :
    SafeMacro hB sigEquiv m (relabelStepCmds B m ia ib pa pb nb) := by
  unfold relabelStepCmds
  split_ifs
  · exact SafeMacro.nil hB sigEquiv m
  · exact safeMacro_sumOverFinBCmds hB sigEquiv m _ fun c ↦
      (safeMacro_onCoordCmds hB sigEquiv m ia _).append
        (safeMacro_onCoordCmds hB sigEquiv m ib _)
  · exact safeMacro_sumOverFinBCmds hB sigEquiv m _ fun c ↦
      (safeMacro_onCoordCmds hB sigEquiv m ib _).append
        (safeMacro_onCoordCmds hB sigEquiv m ia _)

private theorem sumOverFinBCmds_bounds {B m : ℕ} {br : Fin B → List ℕ}
    (hbr : ∀ i : Fin B, (br i).length ≤ 2 * m + 4 ∧ ∀ c ∈ br i, c ≤ 14 + 4 * B) :
    (sumOverFinBCmds B m br).length ≤ B * (3 * m + 8) ∧
      ∀ c ∈ sumOverFinBCmds B m br, c ≤ 14 + 4 * B := by
  have hcs : ∀ cs : List (Fin B),
      (sumBranchesCmds m (cs.map br)).length ≤ cs.length * (3 * m + 8) ∧
        ∀ c ∈ sumBranchesCmds m (cs.map br), c ≤ 14 + 4 * B := by
    intro cs; induction cs with
    | nil => simp
    | cons x tl ih =>
        cases tl with
        | nil =>
            simp only [List.map_cons, List.map_nil, sumBranchesCmds_singleton,
              List.length_singleton, one_mul]
            exact ⟨(hbr x).1.trans (by omega), (hbr x).2⟩
        | cons x' tl' =>
            refine ⟨?_, fun c hc ↦ ?_⟩
            · have h1 := (hbr x).1
              have h2 := ih.1
              have hlen_eq : (sumBranchesCmds m ((x :: x' :: tl').map br)).length =
                  1 + (br x).length + 1 + (sumBranchesCmds m ((x' :: tl').map br)).length +
                    (m + 2) := by
                simp only [List.map_cons, sumBranchesCmds_cons_cons, List.length_append,
                  List.length_singleton, length_orTop2Cmds]
              have hmul_eq : (x :: x' :: tl').length * (3 * m + 8) =
                  (x' :: tl').length * (3 * m + 8) + (3 * m + 8) := by
                simp only [List.length_cons]; ring
              rw [hlen_eq, hmul_eq]; omega
            · simp only [List.map_cons, sumBranchesCmds_cons_cons, List.mem_append,
                List.mem_singleton] at hc
              rcases hc with (((rfl | hbx) | rfl) | htl) | hor
              · omega
              · exact (hbr x).2 c hbx
              · omega
              · exact ih.2 c htl
              · have := le_of_mem_orTop2Cmds hor; omega
  simpa [sumOverFinBCmds_eq_sumBranchesCmds] using hcs (List.finRange B)

theorem unionLiftCmds_bounds (B m : ℕ) (P₁ P₂ N : List Bool) :
    (unionLiftCmds m P₁ P₂ N).length ≤ (m + 1) * (m + 4) ∧
      ∀ c ∈ unionLiftCmds m P₁ P₂ N, c ≤ 14 + 4 * B := by
  unfold unionLiftCmds
  have hfl : ∀ l : List ℕ, (∀ j ∈ l, j ≤ m) →
      (l.flatMap fun j ↦
        if N.getD j false && !P₁.getD j false && P₂.getD j false then onSecondCoordCmds m j 1
        else if N.getD j false && P₁.getD j false && !P₂.getD j false then onCoordCmds m j 1
        else []).length ≤ l.length * (m + 4) ∧
      ∀ c ∈ (l.flatMap fun j ↦
        if N.getD j false && !P₁.getD j false && P₂.getD j false then onSecondCoordCmds m j 1
        else if N.getD j false && P₁.getD j false && !P₂.getD j false then onCoordCmds m j 1
        else []), c ≤ 14 + 4 * B := by
    intro l; induction l with
    | nil => intro _; simp
    | cons j tl ih =>
        intro hjl
        have hj_le : j ≤ m := hjl j List.mem_cons_self
        obtain ⟨ihl, ihm⟩ := ih fun x hx ↦ hjl x (List.mem_cons_of_mem _ hx)
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        refine ⟨?_, fun c hc ↦ ?_⟩
        · rw [Nat.add_one_mul]
          split_ifs
          · have := length_onSecondCoordCmds_le 1 hj_le; omega
          · have := length_onCoordCmds_le 1 hj_le; omega
          · simp only [List.length_nil, zero_add]; exact ihl.trans (Nat.le_add_right _ _)
        · rcases List.mem_append.mp hc with h1 | h2
          · split_ifs at h1
            · have := le_of_mem_onSecondCoordCmds h1; omega
            · have := le_of_mem_onCoordCmds h1; omega
            · cases h1
          · exact ihm c h2
  obtain ⟨hl, hm_c⟩ := hfl (List.range m) fun j hj ↦ (List.mem_range.mp hj).le
  simp only [List.length_range] at hl
  refine ⟨by simp only [List.length_append, length_andTop2Cmds]; nlinarith, fun c hc ↦ ?_⟩
  rcases List.mem_append.mp hc with h1 | h2
  · exact hm_c c h1
  · have := le_of_mem_andTop2Cmds h2; omega

theorem joinStepCmds_bounds {B m ia ib : ℕ} (na nb : Bool) (hia : ia ≤ m) (hib : ib ≤ m) :
    (joinStepCmds B m ia ib na nb).length ≤ (3 * B + m + 8) * (m + 8) ∧
      ∀ c ∈ joinStepCmds B m ia ib na nb, c ≤ 14 + 4 * B := by
  unfold joinStepCmds
  obtain ⟨hsl, hsm⟩ := sumOverFinBCmds_bounds (B := B) (m := m)
      (br := fun c ↦ onCoordCmds m ib (4 + B + c.1) ++ onCoordCmds m ia (4 + 2 * B + c.1))
      fun c0 ↦ by
    have l1 := length_onCoordCmds_le (4 + B + c0.1) hib
    have l2 := length_onCoordCmds_le (4 + 2 * B + c0.1) hia
    refine ⟨by rw [List.length_append]; omega, fun x hx ↦ ?_⟩
    rcases List.mem_append.mp hx with hx1 | hx2
    · have := le_of_mem_onCoordCmds hx1; have := c0.isLt; omega
    · have := le_of_mem_onCoordCmds hx2; have := c0.isLt; omega
  have la := length_onCoordCmds_le (if na then 2 else 3) hia
  have lb := length_onCoordCmds_le (if nb then 2 else 3) hib
  refine ⟨by simp only [List.length_append]; nlinarith, fun x hx ↦ ?_⟩
  rcases List.mem_append.mp hx with h12 | hb'
  · rcases List.mem_append.mp h12 with h1 | ha'
    · exact hsm x h1
    · have := le_of_mem_onCoordCmds ha'; split_ifs at this <;> omega
  · have := le_of_mem_onCoordCmds hb'; split_ifs at this <;> omega

theorem relabelStepCmds_bounds {B m ia ib : ℕ} (pa pb nb : Bool) (hia : ia ≤ m) (hib : ib ≤ m) :
    (relabelStepCmds B m ia ib pa pb nb).length ≤ (3 * B + m + 8) * (m + 8) ∧
      ∀ c ∈ relabelStepCmds B m ia ib pa pb nb, c ≤ 14 + 4 * B := by
  unfold relabelStepCmds
  split_ifs
  · exact ⟨by simp, fun _ h ↦ (List.not_mem_nil h).elim⟩
  · obtain ⟨hsl, hsm⟩ := sumOverFinBCmds_bounds (B := B) (m := m)
        (br := fun c ↦ onCoordCmds m ia (4 + c.1) ++ onCoordCmds m ib (4 + 3 * B + c.1))
        fun c0 ↦ by
      have l1 := length_onCoordCmds_le (4 + c0.1) hia
      have l2 := length_onCoordCmds_le (4 + 3 * B + c0.1) hib
      refine ⟨by rw [List.length_append]; omega, fun x hx ↦ ?_⟩
      rcases List.mem_append.mp hx with hx1 | hx2
      · have := le_of_mem_onCoordCmds hx1; have := c0.isLt; omega
      · have := le_of_mem_onCoordCmds hx2; have := c0.isLt; omega
    exact ⟨hsl.trans (by nlinarith), hsm⟩
  · obtain ⟨hsl, hsm⟩ := sumOverFinBCmds_bounds (B := B) (m := m)
        (br := fun c ↦ onCoordCmds m ib (4 + B + c.1) ++ onCoordCmds m ia (4 + c.1))
        fun c0 ↦ by
      have l1 := length_onCoordCmds_le (4 + B + c0.1) hib
      have l2 := length_onCoordCmds_le (4 + c0.1) hia
      refine ⟨by rw [List.length_append]; omega, fun x hx ↦ ?_⟩
      rcases List.mem_append.mp hx with hx1 | hx2
      · have := le_of_mem_onCoordCmds hx1; have := c0.isLt; omega
      · have := le_of_mem_onCoordCmds hx2; have := c0.isLt; omega
    exact ⟨hsl.trans (by nlinarith), hsm⟩

theorem dp_empty_sound {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B k : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (act : List ℕ) (N : List Bool)
    (stk : List (List Bool)) :
    execGridOps hB sigEquiv (pushScalarTrueCmds act.length) stk =
      encodeGrid B act.length (dpGridPred sigEquiv act (.empty : _root_.SimpleGraph.CwExpr k) N) ::
        stk := by
  classical
  rw [execGridOps_pushScalarTrueCmds hB sigEquiv]
  congr 2; funext p
  unfold dpGridPred
  apply decide_eq_decide.mpr
  have hno : ∀ j : Fin act.length, ¬ hasActLabel act (.empty : _root_.SimpleGraph.CwExpr k) j :=
    fun _ ⟨x, _⟩ ↦ x.elim
  exact ⟨fun hz ↦ ⟨fun j _ ↦ hz j, ⟨Empty.elim, fun {x} ↦ x.elim⟩,
      fun j hj ↦ (hno j hj.1).elim⟩,
    fun ⟨hz, _⟩ j ↦ hz j fun hj ↦ hno j hj.1⟩

theorem dp_vertex_sound {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} (hneW : Nonempty W) {B k : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) {act : List ℕ} (hnd : act.Nodup)
    {a : ℕ} (hak : a < k) (ha_in : a ∈ act) (N : List Bool) (stk : List (List Bool)) :
    let ia := act.idxOf a
    let cmds :=
      if N.getD ia false then pushScalarTrueCmds act.length ++ onCoordCmds act.length ia 0
      else pushScalarTrueCmds act.length
    execGridOps hB sigEquiv cmds stk =
      encodeGrid B act.length (dpGridPred sigEquiv act (.vertex ⟨a, hak⟩) N) :: stk := by
  classical
  obtain ⟨w₀⟩ := hneW
  have hBpos : 0 < B := by omega
  let ia_nat := act.idxOf a
  have hia_lt : ia_nat < act.length := List.idxOf_lt_length_iff.mpr ha_in
  let ia : Fin act.length := ⟨ia_nat, hia_lt⟩
  have hact_ia : act[ia.1] = a := List.getElem_idxOf hia_lt
  have hhas : ∀ j : Fin act.length,
      hasActLabel act (.vertex ⟨a, hak⟩) j ↔ j = ia := fun j ↦ by
    unfold hasActLabel
    constructor
    · rintro ⟨⟨⟩, hj⟩
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hj.symm.trans hact_ia.symm))
    · rintro rfl; exact ⟨(), hact_ia.symm⟩
  dsimp only
  split_ifs with hNia
  · rw [execGridOps_append, execGridOps_pushScalarTrueCmds hB sigEquiv]
    change execGridOps hB sigEquiv (onCoordCmds act.length ia.1 0) _ = _
    rw [execGridOps_onCoordCmds hB sigEquiv ia (by omega)]
    congr 2; funext p
    apply Bool.eq_iff_iff.mpr
    rw [coordFn_zero_eq_true_iff]
    unfold dpGridPred
    simp only [decide_eq_true_eq, hhas]
    constructor
    · rintro ⟨hz, u, hu⟩
      let hV : (_root_.SimpleGraph.CwExpr.vertex ⟨a, hak⟩).graph →g H :=
        ⟨fun _ ↦ u, fun {_ _} hadj ↦ False.elim hadj⟩
      refine ⟨fun j hj ↦ ?_, hV, fun j hj ↦ ?_⟩
      · have hjne : j ≠ ia := fun h ↦ hj ⟨h, h ▸ hNia⟩
        simpa [Function.update_of_ne hjne] using hz j
      · rcases hj with ⟨rfl, _⟩
        have himg : hV '' {x : Unit |
            ((_root_.SimpleGraph.CwExpr.vertex ⟨a, hak⟩).label x).1 = act[ia.1]} = {u} := by
          ext w
          simp only [Set.mem_image, Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_vertex,
            hact_ia, true_and, Set.mem_singleton_iff, hV]
          exact ⟨fun ⟨_, hw⟩ ↦ hw.symm, fun hw ↦ ⟨(), hw.symm⟩⟩
        have hsig1 : sigSet H {u} = H.neighborSet u := by ext w; simp [mem_sigSet]
        rw [himg, hsig1]
        exact hu
    · rintro ⟨hz, h, hlive⟩
      refine ⟨fun j ↦ ?_, h (), ?_⟩
      · by_cases hjeq : j = ia
        · subst hjeq; simp
        · rw [Function.update_of_ne hjeq]
          exact hz j fun ⟨heq, _⟩ ↦ hjeq heq
      · have hsub := hlive ia ⟨rfl, hNia⟩
        have himg : h '' {x : Unit |
            ((_root_.SimpleGraph.CwExpr.vertex ⟨a, hak⟩).label x).1 = act[ia.1]} = {h ()} := by
          ext w
          simp only [Set.mem_image, Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_vertex,
            hact_ia, true_and, Set.mem_singleton_iff]
          exact ⟨fun ⟨y, hy⟩ ↦ by cases y; exact hy.symm, fun hw ↦ ⟨(), hw.symm⟩⟩
        have hsig1 : sigSet H {h ()} = H.neighborSet (h ()) := by ext w; simp [mem_sigSet]
        rwa [himg, hsig1] at hsub
  · rw [execGridOps_pushScalarTrueCmds hB sigEquiv]
    congr 2; funext p
    unfold dpGridPred
    apply decide_eq_decide.mpr
    simp only [hhas]
    have hdead : ∀ j : Fin act.length, ¬ (j = ia ∧ N.getD j.1 false = true) := by
      rintro j ⟨rfl, hN⟩; exact hNia hN
    exact ⟨fun hz ↦ ⟨fun j _ ↦ hz j, ⟨fun _ ↦ w₀, fun {_ _} hadj ↦ False.elim hadj⟩,
        fun j hj ↦ (hdead j hj).elim⟩,
      fun ⟨hz, _⟩ j ↦ hz j (hdead j)⟩

theorem dp_union_sound {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B k : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (act : List ℕ)
    {e₁ e₂ : _root_.SimpleGraph.CwExpr k} {P₁ P₂ : List Bool}
    (hP₁ : ∀ j : Fin act.length, P₁.getD j.1 false = true ↔ hasActLabel act e₁ j)
    (hP₂ : ∀ j : Fin act.length, P₂.getD j.1 false = true ↔ hasActLabel act e₂ j)
    (N : List Bool) (stk : List (List Bool)) :
    execGridOps hB sigEquiv (unionLiftCmds act.length P₁ P₂ N)
      (encodeGrid B act.length (dpGridPred sigEquiv act e₂ N) ::
        encodeGrid B act.length (dpGridPred sigEquiv act e₁ N) :: stk) =
      encodeGrid B act.length (dpGridPred sigEquiv act (.union e₁ e₂) N) :: stk := by
  classical
  have hBpos : 0 < B := by omega
  let m := act.length
  let g₁ := dpGridPred sigEquiv act e₁ N
  let g₂ := dpGridPred sigEquiv act e₂ N
  let msk₁ (j : ℕ) : Bool := N.getD j false && !P₁.getD j false && P₂.getD j false
  let msk₂ (j : ℕ) : Bool := N.getD j false && P₁.getD j false && !P₂.getD j false
  let zeroBelow (msk : ℕ → Bool) (r : ℕ) (x : Fin m → Fin B) : Fin m → Fin B :=
    fun i ↦ if i.1 < r ∧ msk i.1 = true then ⟨0, hBpos⟩ else x i
  have hloop : ∀ r ≤ m,
      execGridOps hB sigEquiv
        ((List.range r).flatMap fun j ↦
          if msk₁ j then onSecondCoordCmds m j 1
          else if msk₂ j then onCoordCmds m j 1 else [])
        (encodeGrid B m g₂ :: encodeGrid B m g₁ :: stk) =
      encodeGrid B m (fun x ↦ g₂ (zeroBelow msk₂ r x)) ::
        encodeGrid B m (fun x ↦ g₁ (zeroBelow msk₁ r x)) :: stk := by
    intro r
    induction r with
    | zero =>
        intro _
        simp only [List.range_zero, List.flatMap_nil, execGridOps_nil, List.cons.injEq, and_true]
        exact ⟨by congr 1, by congr 1⟩
    | succ r ih =>
        intro hr
        rw [List.range_succ, List.flatMap_append, execGridOps_append, ih (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        let pr : Fin m := ⟨r, hr⟩
        have hupd : ∀ (msk : ℕ → Bool) (hm : msk r = true) (x : Fin m → Fin B),
            zeroBelow msk r (Function.update x pr ⟨0, hBpos⟩) = zeroBelow msk (r + 1) x := by
          intro msk hm x; funext i; dsimp [zeroBelow]
          by_cases hir : i = pr
          · subst hir
            simp [pr, hm]
          · have hne_val : i.1 ≠ r := fun h ↦ hir (Fin.ext h)
            have hlt_iff : i.1 < r ↔ i.1 < r + 1 := by omega
            rw [Function.update_of_ne hir]
            simp only [hlt_iff]
        have hnoop : ∀ (msk : ℕ → Bool) (hm : msk r = false) (x : Fin m → Fin B),
            zeroBelow msk r x = zeroBelow msk (r + 1) x := by
          intro msk hm x; funext i; dsimp [zeroBelow]
          by_cases hir : i.1 = r
          · simp [hir, hm]
          · have hlt_iff : i.1 < r ↔ i.1 < r + 1 := by omega
            simp only [hlt_iff]
        by_cases hm1 : msk₁ r = true
        · have hm2 : msk₂ r = false := by
            dsimp [msk₁, msk₂] at hm1 ⊢
            cases P₁.getD r false <;> simp_all
          simp only [hm1, ↓reduceIte]
          change execGridOps hB sigEquiv (onSecondCoordCmds m pr.1 1) _ = _
          rw [execGridOps_onSecondCoordCmds hB sigEquiv pr (by omega)]
          simp only [coordFn_one, hupd msk₁ hm1, hnoop msk₂ hm2]
        · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
          have hm1f : msk₁ r = false := Bool.eq_false_iff.mpr hm1
          by_cases hm2 : msk₂ r = true
          · simp only [hm2, ↓reduceIte]
            change execGridOps hB sigEquiv (onCoordCmds m pr.1 1) _ = _
            rw [execGridOps_onCoordCmds hB sigEquiv pr (by omega)]
            simp only [coordFn_one, hupd msk₂ hm2, hnoop msk₁ hm1f]
          · have hm2f : msk₂ r = false := Bool.eq_false_iff.mpr hm2
            simp only [hm2, Bool.false_eq_true, ↓reduceIte, execGridOps_nil,
              hnoop msk₁ hm1f, hnoop msk₂ hm2f]
  unfold unionLiftCmds
  rw [execGridOps_append]
  change execGridOps hB sigEquiv (andTop2Cmds m)
    (execGridOps hB sigEquiv
      ((List.range m).flatMap fun j ↦
        if msk₁ j then onSecondCoordCmds m j 1
        else if msk₂ j then onCoordCmds m j 1 else [])
      (encodeGrid B m g₂ :: encodeGrid B m g₁ :: stk)) = _
  rw [hloop m le_rfl, execGridOps_andTop2Cmds hB sigEquiv]
  congr 2; funext p
  have hz1 : zeroBelow msk₁ m p = fun i ↦ if msk₁ i.1 then ⟨0, hBpos⟩ else p i := by
    funext i; simp [zeroBelow, i.isLt]
  have hz2 : zeroBelow msk₂ m p = fun i ↦ if msk₂ i.1 then ⟨0, hBpos⟩ else p i := by
    funext i; simp [zeroBelow, i.isLt]
  rw [hz1, hz2]
  dsimp only [g₁, g₂]
  unfold dpGridPred
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hhasU : ∀ j : Fin m,
      hasActLabel act (.union e₁ e₂) j ↔ hasActLabel act e₁ j ∨ hasActLabel act e₂ j := by
    intro j; unfold hasActLabel
    exact ⟨fun ⟨x, hx⟩ ↦ match x with | .inl x₁ => Or.inl ⟨x₁, hx⟩ | .inr x₂ => Or.inr ⟨x₂, hx⟩,
      fun h ↦ h.elim (fun ⟨x₁, hx⟩ ↦ ⟨.inl x₁, hx⟩) (fun ⟨x₂, hx⟩ ↦ ⟨.inr x₂, hx⟩)⟩
  constructor
  · rintro ⟨⟨hz_1, h₁, hl_1⟩, ⟨hz_2, h₂, hl_2⟩⟩
    let hU : (_root_.SimpleGraph.CwExpr.union e₁ e₂).graph →g H :=
      { toFun := Sum.elim h₁ h₂
        map_rel' := fun {x y} hxy ↦ by
          rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
          · exact h₁.map_adj (by simpa using hxy)
          · simp [_root_.SimpleGraph.CwExpr.graph_union] at hxy
          · simp [_root_.SimpleGraph.CwExpr.graph_union] at hxy
          · exact h₂.map_adj (by simpa using hxy) }
    refine ⟨fun j hdead ↦ ?_, hU, fun j ⟨hu_has, hNj⟩ ↦ ?_⟩
    · rw [hhasU] at hdead
      by_cases hNj : N.getD j.1 false = true
      · have hn1 : ¬ hasActLabel act e₁ j := fun h ↦ hdead ⟨Or.inl h, hNj⟩
        have hn2 : ¬ hasActLabel act e₂ j := fun h ↦ hdead ⟨Or.inr h, hNj⟩
        have hm1f : msk₁ j.1 = false := by
          dsimp [msk₁]; rw [Bool.eq_false_iff.mpr (mt (hP₂ j).mp hn2)]; simp
        have := hz_1 j (fun ⟨h, _⟩ ↦ hn1 h)
        simpa [hm1f] using this
      · have hm1f : msk₁ j.1 = false := by
          dsimp [msk₁]; rw [Bool.eq_false_iff.mpr hNj]; simp
        have := hz_1 j (fun ⟨_, h⟩ ↦ hNj h)
        simpa [hm1f] using this
    · have himg : (hU '' {x : e₁.Vertex ⊕ e₂.Vertex |
          ((_root_.SimpleGraph.CwExpr.union e₁ e₂).label x).1 = act[j.1]}) =
          (h₁ '' {x : e₁.Vertex | (e₁.label x).1 = act[j.1]}) ∪
          (h₂ '' {x : e₂.Vertex | (e₂.label x).1 = act[j.1]}) := by
        ext w; constructor
        · rintro ⟨x₁ | x₂, hx, rfl⟩
          · exact Or.inl ⟨x₁, hx, rfl⟩
          · exact Or.inr ⟨x₂, hx, rfl⟩
        · rintro (⟨x₁, hx, rfl⟩ | ⟨x₂, hx, rfl⟩)
          · exact ⟨.inl x₁, hx, rfl⟩
          · exact ⟨.inr x₂, hx, rfl⟩
      rw [himg, sigSet_union, Set.subset_inter_iff]
      refine ⟨?_, ?_⟩
      · by_cases hp1 : hasActLabel act e₁ j
        · have hm1f : msk₁ j.1 = false := by
            dsimp [msk₁]; rw [(hP₁ j).mpr hp1]; simp
          have := hl_1 j ⟨hp1, hNj⟩
          simpa [hm1f] using this
        · intro w _
          rw [mem_sigSet]
          rintro _ ⟨x, hx, rfl⟩
          exact (hp1 ⟨x, hx⟩).elim
      · by_cases hp2 : hasActLabel act e₂ j
        · have hm2f : msk₂ j.1 = false := by
            dsimp [msk₂]; rw [(hP₂ j).mpr hp2]; simp
          have := hl_2 j ⟨hp2, hNj⟩
          simpa [hm2f] using this
        · intro w _
          rw [mem_sigSet]
          rintro _ ⟨x, hx, rfl⟩
          exact (hp2 ⟨x, hx⟩).elim
  · rintro ⟨hz, hU, hlive⟩
    let h₁ : e₁.graph →g H :=
      ⟨fun x ↦ hU (.inl x), fun hadj ↦ hU.map_adj (by
        simp [_root_.SimpleGraph.CwExpr.graph_union, hadj])⟩
    let h₂ : e₂.graph →g H :=
      ⟨fun x ↦ hU (.inr x), fun hadj ↦ hU.map_adj (by
        simp [_root_.SimpleGraph.CwExpr.graph_union, hadj])⟩
    refine ⟨⟨fun j hd1 ↦ ?_, h₁, fun j ⟨hp1, hNj⟩ ↦ ?_⟩,
      ⟨fun j hd2 ↦ ?_, h₂, fun j ⟨hp2, hNj⟩ ↦ ?_⟩⟩
    · by_cases hm1 : msk₁ j.1 = true
      · simp [hm1]
      · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
        refine hz j fun ⟨hu, hNj⟩ ↦ ?_
        rw [hhasU] at hu
        rcases hu with hp1 | hp2
        · exact hd1 ⟨hp1, hNj⟩
        · have hp1f : P₁.getD j.1 false = false :=
            Bool.eq_false_iff.mpr (mt (hP₁ j).mp fun hp1 ↦ hd1 ⟨hp1, hNj⟩)
          dsimp [msk₁] at hm1
          rw [hNj, hp1f, (hP₂ j).mpr hp2] at hm1
          exact hm1 rfl
    · have hm1f : msk₁ j.1 = false := by dsimp [msk₁]; rw [(hP₁ j).mpr hp1]; simp
      simp only [hm1f, Bool.false_eq_true, ↓reduceIte]
      refine (hlive j ⟨(hhasU j).mpr (Or.inl hp1), hNj⟩).trans (sigSet_anti ?_)
      rintro _ ⟨x, hx, rfl⟩; exact ⟨.inl x, hx, rfl⟩
    · by_cases hm2 : msk₂ j.1 = true
      · simp [hm2]
      · simp only [hm2, Bool.false_eq_true, ↓reduceIte]
        refine hz j fun ⟨hu, hNj⟩ ↦ ?_
        rw [hhasU] at hu
        rcases hu with hp1 | hp2
        · have hp2f : P₂.getD j.1 false = false :=
            Bool.eq_false_iff.mpr (mt (hP₂ j).mp fun hp2 ↦ hd2 ⟨hp2, hNj⟩)
          dsimp [msk₂] at hm2
          rw [hNj, (hP₁ j).mpr hp1, hp2f] at hm2
          exact hm2 rfl
        · exact hd2 ⟨hp2, hNj⟩
    · have hm2f : msk₂ j.1 = false := by dsimp [msk₂]; rw [(hP₂ j).mpr hp2]; simp
      simp only [hm2f, Bool.false_eq_true, ↓reduceIte]
      refine (hlive j ⟨(hhasU j).mpr (Or.inr hp2), hNj⟩).trans (sigSet_anti ?_)
      rintro _ ⟨x, hx, rfl⟩; exact ⟨.inr x, hx, rfl⟩

theorem dp_join_sound {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B k : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) {act : List ℕ} (_hnd : act.Nodup)
    {a b : ℕ} (hak : a < k) (hbk : b < k) (hne : (⟨a, hak⟩ : Fin k) ≠ ⟨b, hbk⟩)
    (ha_in : a ∈ act) (hb_in : b ∈ act)
    {e : _root_.SimpleGraph.CwExpr k} {P : List Bool}
    (hP : ∀ j : Fin act.length, P.getD j.1 false = true ↔ hasActLabel act e j)
    (N : List Bool) (stk : List (List Bool)) :
    let m := act.length
    let ia_n := act.idxOf a
    let ib_n := act.idxOf b
    let both := P.getD ia_n false && P.getD ib_n false
    let N' := if both then setBitAt m ib_n true (setBitAt m ia_n true N) else N
    let cmds := if both then joinStepCmds B m ia_n ib_n (N.getD ia_n false) (N.getD ib_n false)
                else []
    execGridOps hB sigEquiv cmds
      (encodeGrid B m (dpGridPred sigEquiv act e N') :: stk) =
      encodeGrid B m (dpGridPred sigEquiv act (.join ⟨a, hak⟩ ⟨b, hbk⟩ hne e) N) :: stk := by
  classical
  have hBpos : 0 < B := by omega
  let m := act.length
  let ia_n := act.idxOf a
  let ib_n := act.idxOf b
  have hia_lt : ia_n < m := List.idxOf_lt_length_iff.mpr ha_in
  have hib_lt : ib_n < m := List.idxOf_lt_length_iff.mpr hb_in
  let ia : Fin m := ⟨ia_n, hia_lt⟩
  let ib : Fin m := ⟨ib_n, hib_lt⟩
  have hact_ia : act[ia.1] = a := List.getElem_idxOf hia_lt
  have hact_ib : act[ib.1] = b := List.getElem_idxOf hib_lt
  have hne_ab : a ≠ b := fun h ↦ hne (Fin.ext h)
  have hne_idx : ia ≠ ib := fun h ↦
    hne_ab (by rw [← hact_ia, ← hact_ib]; simp [h])
  dsimp only
  split_ifs with hboth
  · classical
    rw [Bool.and_eq_true] at hboth
    have hhas_a : hasActLabel act e ia := (hP ia).mp hboth.1
    have hhas_b : hasActLabel act e ib := (hP ib).mp hboth.2
    let N' := setBitAt m ib_n true (setBitAt m ia_n true N)
    let g' := dpGridPred sigEquiv act e N'
    unfold joinStepCmds
    rw [execGridOps_append, execGridOps_append]
    -- Step 1: filter `sigSet H (sigEquiv (x ib)).1 ⊆ (sigEquiv (x ia)).1`
    have hstep1 : execGridOps hB sigEquiv
        (sumOverFinBCmds B m
          (fun c ↦ onCoordCmds m ib.1 (4 + B + c.1) ++ onCoordCmds m ia.1 (4 + 2 * B + c.1)))
        (encodeGrid B m g' :: stk) =
        encodeGrid B m
          (fun x ↦ decide (sigSet H (sigEquiv (x ib)).1 ⊆ (sigEquiv (x ia)).1) && g' x) :: stk := by
      rw [execGridOps_sumOverFinBCmds hB sigEquiv m _ g'
        (fun c x ↦ decide (sigSet H (sigEquiv c).1 ⊆ (sigEquiv (x ia)).1) &&
          (decide (x ib = c) && g' x))]
      · congr 2; funext x
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        exact ⟨fun ⟨c, hsub, hxc, hg⟩ ↦ ⟨hxc ▸ hsub, hg⟩, fun ⟨hsub, hg⟩ ↦ ⟨x ib, hsub, rfl, hg⟩⟩
      · intro c s
        rw [execGridOps_append, execGridOps_onCoordCmds hB sigEquiv ib (by omega),
          execGridOps_onCoordCmds hB sigEquiv ia (by omega)]
        congr 2; funext x
        apply Bool.eq_iff_iff.mpr
        rw [coordFn_band2_eq_true_iff]
        simp only [coordFn_band1, Function.update_eq_self, Bool.and_eq_true, decide_eq_true_eq]
    change execGridOps hB sigEquiv (onCoordCmds m ib.1 _)
      (execGridOps hB sigEquiv (onCoordCmds m ia.1 _)
        (execGridOps hB sigEquiv
          (sumOverFinBCmds B m
            (fun c ↦ onCoordCmds m ib.1 (4 + B + c.1) ++ onCoordCmds m ia.1 (4 + 2 * B + c.1)))
          (encodeGrid B m g' :: stk))) = _
    rw [hstep1,
      execGridOps_onCoordCmds hB sigEquiv ia (by split_ifs <;> omega),
      execGridOps_onCoordCmds hB sigEquiv ib (by split_ifs <;> omega)]
    congr 2; funext p
    -- Evaluate the two closing steps on `ia` and `ib`
    have hclose : ∀ (na : Bool) (fn : Fin B → Bool) (v : Fin B),
        coordFn hB sigEquiv (if na then 2 else 3) fn v =
        decide (∃ c : Fin B, (if na then (sigEquiv v).1 ⊆ (sigEquiv c).1 else v.1 = 0) ∧
          fn c = true) := by
      intro na fn v
      apply Bool.eq_iff_iff.mpr
      cases na
      · simp only [Bool.false_eq_true, ↓reduceIte, coordFn_three_eq_true_iff, decide_eq_true_eq]
        exact ⟨fun ⟨h0, c, hc⟩ ↦ ⟨c, h0, hc⟩, fun ⟨c, h0, hc⟩ ↦ ⟨h0, c, hc⟩⟩
      · simp only [↓reduceIte, coordFn_two_eq_true_iff, decide_eq_true_eq]
    simp only [hclose]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.and_eq_true, g', dpGridPred_eq_true_iff]
    have hN'_ia : N'.getD ia.1 false = true := by
      dsimp [N', ia]
      rw [getD_setBitAt m ib_n true _ ia_n hia_lt, getD_setBitAt m ia_n true _ ia_n hia_lt]
      have : ia_n ≠ ib_n := fun h ↦ hne_idx (Fin.ext h)
      simp [this]
    have hN'_ib : N'.getD ib.1 false = true := by
      dsimp [N', ib]
      rw [getD_setBitAt m ib_n true _ ib_n hib_lt]; simp
    have hN'_other : ∀ j : Fin m, j ≠ ia → j ≠ ib → N'.getD j.1 false = N.getD j.1 false := by
      intro j hja hjb
      dsimp [N']
      rw [getD_setBitAt m ib_n true _ j.1 j.isLt, getD_setBitAt m ia_n true _ j.1 j.isLt]
      have h1 : j.1 ≠ ib_n := fun h ↦ hjb (Fin.ext h)
      have h2 : j.1 ≠ ia_n := fun h ↦ hja (Fin.ext h)
      simp [h1, h2]
    constructor
    · rintro ⟨b', hb'_cond, a', ha'_cond, hsig_ba, ⟨hz', h, hl'⟩⟩
      let q := Function.update (Function.update p ib b') ia a'
      have hq_ia : q ia = a' := by simp [q]
      have hq_ib : q ib = b' := by simp [q, hne_idx.symm]
      have hq_other : ∀ j : Fin m, j ≠ ia → j ≠ ib → q j = p j := fun j hja hjb ↦ by
        simp [q, Function.update_of_ne hja, Function.update_of_ne hjb]
      have hsig_ba' : sigSet H (sigEquiv b').1 ⊆ (sigEquiv a').1 := by
        rwa [Function.update_of_ne hne_idx.symm, Function.update_self,
          Function.update_self] at hsig_ba
      have hsub_a : (sigEquiv a').1 ⊆ sigSet H (h '' {x | (e.label x).1 = act[ia.1]}) := by
        have h1 := hl' ia ⟨hhas_a, hN'_ia⟩
        rwa [Function.update_self] at h1
      have hsub_b : (sigEquiv b').1 ⊆ sigSet H (h '' {x | (e.label x).1 = act[ib.1]}) := by
        have h1 := hl' ib ⟨hhas_b, hN'_ib⟩
        rwa [Function.update_of_ne hne_idx.symm, Function.update_self] at h1
      -- Prove `h` is a homomorphism on `(.join a b hne e).graph`
      let hJ : (_root_.SimpleGraph.CwExpr.join ⟨a, hak⟩ ⟨b, hbk⟩ hne e).graph →g H :=
        { toFun := h
          map_rel' := fun {x y} hxy ↦ by
            rcases hxy with hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
            · exact h.map_adj hxy
            · have hx_mem : h x ∈ h '' {z | (e.label z).1 = act[ia.1]} :=
                ⟨x, (congrArg Fin.val hxa).trans hact_ia.symm, rfl⟩
              have hy_mem : h y ∈ h '' {z | (e.label z).1 = act[ib.1]} :=
                ⟨y, (congrArg Fin.val hyb).trans hact_ib.symm, rfl⟩
              have hy_in_sig : h y ∈ sigSet H (h '' {z | (e.label z).1 = act[ia.1]}) :=
                hsub_a (hsig_ba' (sigSet_anti hsub_b (subset_sigSet_sigSet H _ hy_mem)))
              exact mem_sigSet.mp hy_in_sig (h x) hx_mem
            · have hx_mem : h x ∈ h '' {z | (e.label z).1 = act[ib.1]} :=
                ⟨x, (congrArg Fin.val hxb).trans hact_ib.symm, rfl⟩
              have hy_mem : h y ∈ h '' {z | (e.label z).1 = act[ia.1]} :=
                ⟨y, (congrArg Fin.val hya).trans hact_ia.symm, rfl⟩
              have hx_in_sig : h x ∈ sigSet H (h '' {z | (e.label z).1 = act[ia.1]}) :=
                hsub_a (hsig_ba' (sigSet_anti hsub_b (subset_sigSet_sigSet H _ hx_mem)))
              exact (mem_sigSet.mp hx_in_sig (h y) hy_mem).symm }
      refine ⟨fun j hdead ↦ ?_, hJ, fun j ⟨hj_has, hNj⟩ ↦ ?_⟩
      · by_cases hja : j = ia
        · subst hja
          have hNaf : N.getD ia_n false = false :=
            Bool.eq_false_iff.mpr fun hN ↦ hdead ⟨hhas_a, hN⟩
          have ha' := ha'_cond
          rw [hNaf, Function.update_of_ne hne_idx] at ha'
          simp only [Bool.false_eq_true, ↓reduceIte] at ha'
          exact ha'
        · by_cases hjb : j = ib
          · subst hjb
            have hNbf : N.getD ib_n false = false :=
              Bool.eq_false_iff.mpr fun hN ↦ hdead ⟨hhas_b, hN⟩
            have hb' := hb'_cond
            rw [hNbf] at hb'
            simp only [Bool.false_eq_true, ↓reduceIte] at hb'
            exact hb'
          · rw [← hq_other j hja hjb]
            exact hz' j (by rw [hN'_other j hja hjb]; exact hdead)
      · by_cases hja : j = ia
        · subst hja
          have hNj' : N.getD ia_n false = true := hNj
          have ha' := ha'_cond
          rw [hNj', Function.update_of_ne hne_idx] at ha'
          simp only [↓reduceIte] at ha'
          exact ha'.trans hsub_a
        · by_cases hjb : j = ib
          · subst hjb
            have hNj' : N.getD ib_n false = true := hNj
            have hb' := hb'_cond
            rw [hNj'] at hb'
            simp only [↓reduceIte] at hb'
            exact hb'.trans hsub_b
          · have hj' := hl' j ⟨hj_has, by rwa [hN'_other j hja hjb]⟩
            rwa [Function.update_of_ne hja, Function.update_of_ne hjb] at hj'
    · rintro ⟨hz, hJ, hlive⟩
      let h : e.graph →g H := ⟨hJ, fun hadj ↦ hJ.map_adj (Or.inl hadj)⟩
      obtain ⟨xa, hxa⟩ := id hhas_a
      obtain ⟨xb, hxb⟩ := id hhas_b
      have hxa_fin : e.label xa = ⟨a, hak⟩ := Fin.ext (hxa.trans hact_ia)
      have hxb_fin : e.label xb = ⟨b, hbk⟩ := Fin.ext (hxb.trans hact_ib)
      have hadj_ab : ∀ x y : e.Vertex,
          (e.label x).1 = act[ia.1] → (e.label y).1 = act[ib.1] → H.Adj (h x) (h y) := by
        intro x y hx hy
        exact hJ.map_adj (Or.inr (Or.inl
          ⟨Fin.ext (hx.trans hact_ia), Fin.ext (hy.trans hact_ib)⟩))
      let A_set := sigSet H (h '' {x | (e.label x).1 = act[ia.1]})
      let B_set := sigSet H (h '' {x | (e.label x).1 = act[ib.1]})
      have hxb_in_A : h xb ∈ A_set :=
        mem_sigSet.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hadj_ab x xb hx hxb)
      have hxa_in_B : h xa ∈ B_set :=
        mem_sigSet.mpr (by rintro _ ⟨y, hy, rfl⟩; exact (hadj_ab xa y hxa hy).symm)
      have hA_sig : A_set ∈ SignatureSets H :=
        ⟨⟨h xb, hxb_in_A⟩, h '' {x | (e.label x).1 = act[ia.1]}, ⟨h xa, xa, hxa, rfl⟩, rfl⟩
      have hB_sig : B_set ∈ SignatureSets H :=
        ⟨⟨h xa, hxa_in_B⟩, h '' {x | (e.label x).1 = act[ib.1]}, ⟨h xb, xb, hxb, rfl⟩, rfl⟩
      let a₀ : Fin B := sigEquiv.symm ⟨A_set, hA_sig⟩
      let b₀ : Fin B := sigEquiv.symm ⟨B_set, hB_sig⟩
      have ha₀_eq : (sigEquiv a₀).1 = A_set := congrArg Subtype.val (sigEquiv.apply_symm_apply _)
      have hb₀_eq : (sigEquiv b₀).1 = B_set := congrArg Subtype.val (sigEquiv.apply_symm_apply _)
      have hsig_ba : sigSet H (sigEquiv b₀).1 ⊆ (sigEquiv a₀).1 := by
        rw [ha₀_eq, hb₀_eq]
        have himg_sub : h '' {y | (e.label y).1 = act[ib.1]} ⊆ A_set := by
          rintro _ ⟨y, hy, rfl⟩
          exact mem_sigSet.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hadj_ab x y hx hy)
        have hsub_BA : sigSet H A_set ⊆ B_set := sigSet_anti himg_sub
        intro w hw
        have := sigSet_anti hsub_BA hw
        rwa [sigSet_sigSet_eq hA_sig] at this
      refine ⟨b₀, ?_, a₀, ?_, ?_, ?_⟩
      · by_cases hNb : N.getD ib_n false = true
        · rw [hNb]; simp only [↓reduceIte, hb₀_eq]
          exact hlive ib ⟨hhas_b, hNb⟩
        · have hNbf : N.getD ib_n false = false := Bool.eq_false_iff.mpr hNb
          rw [hNbf]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact hz ib fun ⟨_, hN⟩ ↦ hNb hN
      · by_cases hNa : N.getD ia_n false = true
        · rw [hNa, Function.update_of_ne hne_idx]; simp only [↓reduceIte, ha₀_eq]
          exact hlive ia ⟨hhas_a, hNa⟩
        · have hNaf : N.getD ia_n false = false := Bool.eq_false_iff.mpr hNa
          rw [hNaf, Function.update_of_ne hne_idx]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact hz ia fun ⟨_, hN⟩ ↦ hNa hN
      · rwa [Function.update_of_ne hne_idx.symm, Function.update_self, Function.update_self]
      · let q := Function.update (Function.update p ib b₀) ia a₀
        have hq_ia : q ia = a₀ := by simp [q]
        have hq_ib : q ib = b₀ := by simp [q, hne_idx.symm]
        have hq_other : ∀ j : Fin m, j ≠ ia → j ≠ ib → q j = p j := fun j hja hjb ↦ by
          simp [q, Function.update_of_ne hja, Function.update_of_ne hjb]
        refine ⟨fun j hd' ↦ ?_, h, fun j ⟨hj_has, hNj'⟩ ↦ ?_⟩
        · by_cases hja : j = ia
          · subst hja; exact (hd' ⟨hhas_a, hN'_ia⟩).elim
          · by_cases hjb : j = ib
            · subst hjb; exact (hd' ⟨hhas_b, hN'_ib⟩).elim
            · change (q j).1 = 0
              rw [hq_other j hja hjb]
              exact hz j (by rwa [hN'_other j hja hjb] at hd')
        · change (sigEquiv (q j)).1 ⊆ _
          by_cases hja : j = ia
          · subst hja; rw [hq_ia, ha₀_eq]
          · by_cases hjb : j = ib
            · subst hjb; rw [hq_ib, hb₀_eq]
            · rw [hq_other j hja hjb]
              exact hlive j ⟨hj_has, by rwa [← hN'_other j hja hjb]⟩
  · -- Non-interacting `.join`: no edges added!
    rw [execGridOps_nil]
    congr 2; funext p
    unfold dpGridPred
    apply decide_eq_decide.mpr
    have hno_cross : ∀ x y : e.Vertex,
        ¬ ((e.label x = ⟨a, hak⟩ ∧ e.label y = ⟨b, hbk⟩) ∨
           (e.label x = ⟨b, hbk⟩ ∧ e.label y = ⟨a, hak⟩)) := by
      rintro x y (⟨hxa, hyb⟩ | ⟨hxb, hya⟩)
      · have pa : P.getD ia_n false = true :=
          (hP ia).mpr ⟨x, (congrArg Fin.val hxa).trans hact_ia.symm⟩
        have pb : P.getD ib_n false = true :=
          (hP ib).mpr ⟨y, (congrArg Fin.val hyb).trans hact_ib.symm⟩
        exact hboth (by simp [ia_n, ib_n] at pa pb; simp [pa, pb])
      · have pa : P.getD ia_n false = true :=
          (hP ia).mpr ⟨y, (congrArg Fin.val hya).trans hact_ia.symm⟩
        have pb : P.getD ib_n false = true :=
          (hP ib).mpr ⟨x, (congrArg Fin.val hxb).trans hact_ib.symm⟩
        exact hboth (by simp [ia_n, ib_n] at pa pb; simp [pa, pb])
    have hadj_iff : ∀ x y : e.Vertex,
        (_root_.SimpleGraph.CwExpr.join ⟨a, hak⟩ ⟨b, hbk⟩ hne e).graph.Adj x y ↔
          e.graph.Adj x y :=
      fun x y ↦ ⟨fun hxy ↦ hxy.elim id fun hc ↦ (hno_cross x y hc).elim, fun hxy ↦ Or.inl hxy⟩
    constructor
    · rintro ⟨hz, h, hl⟩
      exact ⟨hz, ⟨h, fun hxy ↦ h.map_adj ((hadj_iff _ _).mp hxy)⟩, fun j hj ↦ hl j hj⟩
    · rintro ⟨hz, h, hl⟩
      exact ⟨hz, ⟨h, fun hxy ↦ h.map_adj ((hadj_iff _ _).mpr hxy)⟩, fun j hj ↦ hl j hj⟩

theorem dp_relabel_sound {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B k : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) {act : List ℕ} (hnd : act.Nodup)
    {a b : ℕ} (hak : a < k) (hbk : b < k) (hne : (⟨a, hak⟩ : Fin k) ≠ ⟨b, hbk⟩)
    (ha_in : a ∈ act) (hb_in : b ∈ act)
    {e : _root_.SimpleGraph.CwExpr k} {P : List Bool}
    (hP : ∀ j : Fin act.length, P.getD j.1 false = true ↔ hasActLabel act e j)
    (N : List Bool) (stk : List (List Bool)) :
    let m := act.length
    let ia_n := act.idxOf a
    let ib_n := act.idxOf b
    let N' := setBitAt m ia_n (N.getD ib_n false) N
    let cmds := relabelStepCmds B m ia_n ib_n
      (P.getD ia_n false) (P.getD ib_n false) (N.getD ib_n false)
    execGridOps hB sigEquiv cmds
      (encodeGrid B m (dpGridPred sigEquiv act e N') :: stk) =
      encodeGrid B m (dpGridPred sigEquiv act (.relabel ⟨a, hak⟩ ⟨b, hbk⟩ hne e) N) :: stk := by
  classical
  have hBpos : 0 < B := by omega
  let m := act.length
  let ia_n := act.idxOf a
  let ib_n := act.idxOf b
  have hia_lt : ia_n < m := List.idxOf_lt_length_iff.mpr ha_in
  have hib_lt : ib_n < m := List.idxOf_lt_length_iff.mpr hb_in
  let ia : Fin m := ⟨ia_n, hia_lt⟩
  let ib : Fin m := ⟨ib_n, hib_lt⟩
  have hact_ia : act[ia.1] = a := List.getElem_idxOf hia_lt
  have hact_ib : act[ib.1] = b := List.getElem_idxOf hib_lt
  have hne_ab : a ≠ b := fun h ↦ hne (Fin.ext h)
  have hne_idx : ia ≠ ib := fun h ↦
    hne_ab (by rw [← hact_ia, ← hact_ib]; simp [h])
  let N' := setBitAt m ia_n (N.getD ib_n false) N
  let g' := dpGridPred sigEquiv act e N'
  let eR := _root_.SimpleGraph.CwExpr.relabel ⟨a, hak⟩ ⟨b, hbk⟩ hne e
  have hno_a_eR : ¬ hasActLabel act eR ia := by
    rintro ⟨x, hx⟩
    simp only [eR, _root_.SimpleGraph.CwExpr.label_relabel] at hx
    split_ifs at hx with hxa
    · exact hne_ab (hact_ia.symm.trans hx.symm)
    · exact hxa (Fin.ext (hx.trans hact_ia))
  have hset_ib : {x : e.Vertex | (eR.label x).1 = act[ib.1]} =
      {x : e.Vertex | (e.label x).1 = act[ia.1]} ∪
      {x : e.Vertex | (e.label x).1 = act[ib.1]} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, eR, _root_.SimpleGraph.CwExpr.label_relabel]
    split_ifs with hxa
    · exact ⟨fun _ ↦ Or.inl ((congrArg Fin.val hxa).trans hact_ia.symm), fun _ ↦ hact_ib.symm⟩
    · constructor
      · intro hx; exact Or.inr hx
      · rintro (h1 | h2)
        · exact (hxa (Fin.ext (h1.trans hact_ia))).elim
        · exact h2
  have hset_other : ∀ j : Fin m, j ≠ ia → j ≠ ib →
      {x : e.Vertex | (eR.label x).1 = act[j.1]} =
        {x : e.Vertex | (e.label x).1 = act[j.1]} := by
    intro j hja hjb
    have hne_ja : act[j.1] ≠ a := fun h ↦
      hja (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (h.trans hact_ia.symm)))
    have hne_jb : act[j.1] ≠ b := fun h ↦
      hjb (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (h.trans hact_ib.symm)))
    ext x
    simp only [Set.mem_ofPred_eq, eR, _root_.SimpleGraph.CwExpr.label_relabel]
    split_ifs with hxa
    · exact ⟨fun h ↦ absurd h.symm hne_jb,
        fun h ↦ absurd ((congrArg Fin.val hxa).symm.trans h) hne_ja.symm⟩
    · rfl
  have hhas_other : ∀ j : Fin m, j ≠ ia → j ≠ ib →
      (hasActLabel act eR j ↔ hasActLabel act e j) := fun j hja hjb ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Set.ext_iff.mp (hset_other j hja hjb) x).mp hx⟩,
     fun ⟨x, hx⟩ ↦ ⟨x, (Set.ext_iff.mp (hset_other j hja hjb) x).mpr hx⟩⟩
  have hN'_ia : N'.getD ia.1 false = N.getD ib.1 false := by
    dsimp [N', ia, ib]; rw [getD_setBitAt m ia_n _ N ia_n hia_lt]; simp
  have hN'_not_ia : ∀ j : Fin m, j ≠ ia → N'.getD j.1 false = N.getD j.1 false := by
    intro j hja; dsimp [N']
    rw [getD_setBitAt m ia_n _ N j.1 j.isLt]
    have : j.1 ≠ ia_n := fun h ↦ hja (Fin.ext h)
    simp [this]
  dsimp only [relabelStepCmds]
  split_ifs with htriv hnpb
  · rw [execGridOps_nil]
    congr 2; funext p
    unfold dpGridPred
    apply decide_eq_decide.mpr
    have hno_a_of_Nb : N.getD ib.1 false = true → ¬ hasActLabel act e ia := by
      intro hNb hh
      have hpa : P.getD (act.idxOf a) false = true := (hP ia).mpr hh
      have hNb' : N.getD (act.idxOf b) false = true := hNb
      rw [hpa, hNb'] at htriv
      cases htriv
    have hlive_iff : ∀ j : Fin m,
        (hasActLabel act e j ∧ N'.getD j.1 false = true) ↔
        (hasActLabel act eR j ∧ N.getD j.1 false = true) := by
      intro j
      by_cases hja : j = ia
      · subst hja
        simp only [hno_a_eR, false_and, iff_false, not_and, hN'_ia]
        exact fun hh hNb ↦ hno_a_of_Nb hNb hh
      · rw [hN'_not_ia j hja]
        by_cases hjb : j = ib
        · subst hjb
          by_cases hNb : N.getD ib.1 false = true
          · have hno_a := hno_a_of_Nb hNb
            have hempty_a : {x : e.Vertex | (e.label x).1 = act[ia.1]} = ∅ := by
              ext x; exact ⟨fun hx ↦ hno_a ⟨x, hx⟩, False.elim⟩
            have hhas_eq : hasActLabel act e ib ↔ hasActLabel act eR ib := by
              have hset' : {x : e.Vertex | (eR.label x).1 = act[ib.1]} =
                  {x : e.Vertex | (e.label x).1 = act[ib.1]} := by
                rw [hset_ib, hempty_a, Set.empty_union]
              exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Set.ext_iff.mp hset' x).mpr hx⟩,
                fun ⟨x, hx⟩ ↦ ⟨x, (Set.ext_iff.mp hset' x).mp hx⟩⟩
            rw [hhas_eq]
          · exact ⟨fun ⟨_, h⟩ ↦ (hNb h).elim, fun ⟨_, h⟩ ↦ (hNb h).elim⟩
        · rw [hhas_other j hja hjb]
    constructor
    · rintro ⟨hz, h, hl⟩
      refine ⟨fun j hd ↦ hz j (mt (hlive_iff j).mp hd), h, fun j hj ↦ ?_⟩
      have hj' := (hlive_iff j).mpr hj
      by_cases hja : j = ia
      · subst hja; exact (hno_a_eR hj.1).elim
      · by_cases hjb : j = ib
        · subst hjb
          have hno_a := hno_a_of_Nb hj.2
          have hempty_a : {x : e.Vertex | (e.label x).1 = act[ia.1]} = ∅ := by
            ext x; exact ⟨fun hx ↦ hno_a ⟨x, hx⟩, False.elim⟩
          rw [hset_ib, hempty_a, Set.empty_union]
          exact hl ib hj'
        · rw [hset_other j hja hjb]; exact hl j hj'
    · rintro ⟨hz, h, hl⟩
      refine ⟨fun j hd ↦ hz j (mt (hlive_iff j).mpr hd), h, fun j hj' ↦ ?_⟩
      have hj := (hlive_iff j).mp hj'
      by_cases hja : j = ia
      · subst hja; exact (hno_a_eR hj.1).elim
      · by_cases hjb : j = ib
        · subst hjb
          have hno_a := hno_a_of_Nb hj.2
          have hempty_a : {x : e.Vertex | (e.label x).1 = act[ia.1]} = ∅ := by
            ext x; exact ⟨fun hx ↦ hno_a ⟨x, hx⟩, False.elim⟩
          have := hl ib hj
          rwa [hset_ib, hempty_a, Set.empty_union] at this
        · have := hl j hj
          rwa [hset_other j hja hjb] at this
  · -- Move coordinate `ia` to `ib` (`!P[ib]`)
    have hpa : P.getD ia_n false = true := by
      change P.getD (act.idxOf a) false = true
      cases h : P.getD (act.idxOf a) false
      · exfalso; apply htriv; rw [h]; rfl
      · rfl
    have hNb : N.getD ib_n false = true := by
      change N.getD (act.idxOf b) false = true
      cases h : N.getD (act.idxOf b) false
      · exfalso; apply htriv; rw [h, Bool.not_false, Bool.or_true]
      · rfl
    have hhas_a : hasActLabel act e ia := (hP ia).mp hpa
    have hhas_b_eR : hasActLabel act eR ib := by
      obtain ⟨x, hx⟩ := hhas_a
      exact ⟨x, (Set.ext_iff.mp hset_ib x).mpr (Or.inl hx)⟩
    have hno_b : ¬ hasActLabel act e ib := by
      intro hh
      have hpb_t : P.getD (act.idxOf b) false = true := (hP ib).mpr hh
      rw [hpb_t] at hnpb
      cases hnpb
    have hempty_b : {x : e.Vertex | (e.label x).1 = act[ib.1]} = ∅ := by
      ext x; exact ⟨fun hx ↦ hno_b ⟨x, hx⟩, False.elim⟩
    rw [execGridOps_sumOverFinBCmds hB sigEquiv m _ g'
      (fun c x ↦ decide (x ib = c) &&
        (decide ((x ia).1 = 0) && g' (Function.update (Function.update x ib ⟨0, hBpos⟩) ia c)))]
    · congr 2; funext p
      have hsum_eq : decide (∃ c : Fin B,
          (decide (p ib = c) && (decide ((p ia).1 = 0) &&
            g' (Function.update (Function.update p ib ⟨0, hBpos⟩) ia c))) = true) =
          (decide ((p ia).1 = 0) &&
            g' (Function.update (Function.update p ib ⟨0, hBpos⟩) ia (p ib))) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        exact ⟨fun ⟨c, hxc, h0, hg⟩ ↦ ⟨h0, hxc ▸ hg⟩, fun ⟨h0, hg⟩ ↦ ⟨p ib, rfl, h0, hg⟩⟩
      rw [hsum_eq]
      dsimp only [g']
      unfold dpGridPred
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      let q := Function.update (Function.update p ib ⟨0, hBpos⟩) ia (p ib)
      have hq_ia : q ia = p ib := by simp [q]
      have hq_ib : q ib = ⟨0, hBpos⟩ := by simp [q, hne_idx.symm]
      have hq_other : ∀ j : Fin m, j ≠ ia → j ≠ ib → q j = p j := fun j hja hjb ↦ by
        simp [q, Function.update_of_ne hja, Function.update_of_ne hjb]
      constructor
      · rintro ⟨hp_ia0, hz', h, hl'⟩
        refine ⟨fun j hd ↦ ?_, h, fun j ⟨hj_has, hNj⟩ ↦ ?_⟩
        · by_cases hja : j = ia
          · exact hja ▸ hp_ia0
          · by_cases hjb : j = ib
            · subst hjb; exact (hd ⟨hhas_b_eR, hNb⟩).elim
            · rw [← hq_other j hja hjb]
              exact hz' j (by
                rw [hN'_not_ia j hja]
                exact fun ⟨hh, hn⟩ ↦ hd ⟨(hhas_other j hja hjb).mpr hh, hn⟩)
        · by_cases hja : j = ia
          · subst hja; exact (hno_a_eR hj_has).elim
          · by_cases hjb : j = ib
            · subst hjb
              rw [hset_ib, hempty_b, Set.union_empty]
              have h1 := hl' ia ⟨hhas_a, by rw [hN'_ia]; exact hNb⟩
              rwa [Function.update_self] at h1
            · rw [hset_other j hja hjb]
              have h1 := hl' j ⟨(hhas_other j hja hjb).mp hj_has, by rwa [hN'_not_ia j hja]⟩
              rwa [Function.update_of_ne hja, Function.update_of_ne hjb] at h1
      · rintro ⟨hz, h, hl⟩
        refine ⟨hz ia fun ⟨hh, _⟩ ↦ hno_a_eR hh, fun j hd' ↦ ?_, h, fun j ⟨hj_has, hNj'⟩ ↦ ?_⟩
        · change (q j).1 = 0
          by_cases hja : j = ia
          · subst hja; exact (hd' ⟨hhas_a, by rw [hN'_ia]; exact hNb⟩).elim
          · by_cases hjb : j = ib
            · subst hjb; simp [hq_ib]
            · rw [hq_other j hja hjb]
              exact hz j fun ⟨hh, hn⟩ ↦ hd' ⟨(hhas_other j hja hjb).mp hh,
                by rwa [hN'_not_ia j hja]⟩
        · change (sigEquiv (q j)).1 ⊆ _
          by_cases hja : j = ia
          · subst hja
            rw [hq_ia]
            have := hl ib ⟨hhas_b_eR, hNb⟩
            rwa [hset_ib, hempty_b, Set.union_empty] at this
          · by_cases hjb : j = ib
            · subst hjb; exact (hno_b hj_has).elim
            · rw [hq_other j hja hjb, ← hset_other j hja hjb]
              exact hl j ⟨(hhas_other j hja hjb).mpr hj_has, by rwa [← hN'_not_ia j hja]⟩
    · intro c s
      change execGridOps hB sigEquiv
          (onCoordCmds m ia.1 (4 + c.1) ++ onCoordCmds m ib.1 (4 + 3 * B + c.1)) _ = _
      rw [execGridOps_append, execGridOps_onCoordCmds hB sigEquiv ia (by have := c.isLt; omega),
        execGridOps_onCoordCmds hB sigEquiv ib (by have := c.isLt; omega)]
      congr 2; funext x
      simp only [coordFn_band3, coordFn_band0, Function.update_of_ne hne_idx]
  · -- Merge coordinates `ia` and `ib` (`P[ia] && P[ib] && N[ib]`)
    have hpa : P.getD ia_n false = true := by
      change P.getD (act.idxOf a) false = true
      cases h : P.getD (act.idxOf a) false
      · exfalso; apply htriv; rw [h]; rfl
      · rfl
    have hNb : N.getD ib_n false = true := by
      change N.getD (act.idxOf b) false = true
      cases h : N.getD (act.idxOf b) false
      · exfalso; apply htriv; rw [h, Bool.not_false, Bool.or_true]
      · rfl
    have hpb : P.getD ib_n false = true := by
      change P.getD (act.idxOf b) false = true
      cases h : P.getD (act.idxOf b) false
      · exfalso; apply hnpb; rw [h]; rfl
      · rfl
    have hhas_a : hasActLabel act e ia := (hP ia).mp hpa
    have hhas_b_eR : hasActLabel act eR ib := by
      obtain ⟨x, hx⟩ := hhas_a
      exact ⟨x, (Set.ext_iff.mp hset_ib x).mpr (Or.inl hx)⟩
    have hhas_b : hasActLabel act e ib := (hP ib).mp hpb
    rw [execGridOps_sumOverFinBCmds hB sigEquiv m _ g'
      (fun c x ↦ decide ((x ia).1 = 0) && (decide (x ib = c) && g' (Function.update x ia c)))]
    · congr 2; funext p
      have hsum_eq : decide (∃ c : Fin B,
          (decide ((p ia).1 = 0) && (decide (p ib = c) && g' (Function.update p ia c))) = true) =
          (decide ((p ia).1 = 0) && g' (Function.update p ia (p ib))) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        exact ⟨fun ⟨c, h0, hxc, hg⟩ ↦ ⟨h0, hxc ▸ hg⟩, fun ⟨h0, hg⟩ ↦ ⟨p ib, h0, rfl, hg⟩⟩
      rw [hsum_eq]
      dsimp only [g']
      unfold dpGridPred
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      let q := Function.update p ia (p ib)
      have hq_ia : q ia = p ib := by simp [q]
      have hq_not_ia : ∀ j : Fin m, j ≠ ia → q j = p j := fun j hja ↦ by
        simp [q, Function.update_of_ne hja]
      constructor
      · rintro ⟨hp_ia0, hz', h, hl'⟩
        refine ⟨fun j hd ↦ ?_, h, fun j ⟨hj_has, hNj⟩ ↦ ?_⟩
        · by_cases hja : j = ia
          · exact hja ▸ hp_ia0
          · by_cases hjb : j = ib
            · subst hjb; exact (hd ⟨hhas_b_eR, hNb⟩).elim
            · rw [← hq_not_ia j hja]
              exact hz' j (by
                rw [hN'_not_ia j hja]
                exact fun ⟨hh, hn⟩ ↦ hd ⟨(hhas_other j hja hjb).mpr hh, hn⟩)
        · by_cases hja : j = ia
          · subst hja; exact (hno_a_eR hj_has).elim
          · by_cases hjb : j = ib
            · subst hjb
              rw [hset_ib, Set.image_union, sigSet_union, Set.subset_inter_iff]
              have h1 := hl' ia ⟨hhas_a, by rw [hN'_ia]; exact hNb⟩
              have h2 := hl' ib ⟨hhas_b, by rw [hN'_not_ia ib hne_idx.symm]; exact hNb⟩
              rw [Function.update_self] at h1
              rw [Function.update_of_ne hne_idx.symm] at h2
              exact ⟨h1, h2⟩
            · rw [hset_other j hja hjb]
              have h1 := hl' j ⟨(hhas_other j hja hjb).mp hj_has, by rwa [hN'_not_ia j hja]⟩
              rwa [Function.update_of_ne hja] at h1
      · rintro ⟨hz, h, hl⟩
        have hb_sub := hl ib ⟨hhas_b_eR, hNb⟩
        rw [hset_ib, Set.image_union, sigSet_union, Set.subset_inter_iff] at hb_sub
        refine ⟨hz ia fun ⟨hh, _⟩ ↦ hno_a_eR hh, fun j hd' ↦ ?_, h, fun j ⟨hj_has, hNj'⟩ ↦ ?_⟩
        · change (q j).1 = 0
          by_cases hja : j = ia
          · subst hja; exact (hd' ⟨hhas_a, by rw [hN'_ia]; exact hNb⟩).elim
          · by_cases hjb : j = ib
            · subst hjb; exact (hd' ⟨hhas_b, by rw [hN'_not_ia ib hne_idx.symm]; exact hNb⟩).elim
            · rw [hq_not_ia j hja]
              exact hz j fun ⟨hh, hn⟩ ↦ hd' ⟨(hhas_other j hja hjb).mp hh,
                by rwa [hN'_not_ia j hja]⟩
        · change (sigEquiv (q j)).1 ⊆ _
          by_cases hja : j = ia
          · subst hja; rw [hq_ia]; exact hb_sub.1
          · by_cases hjb : j = ib
            · subst hjb; rw [hq_not_ia ib hne_idx.symm]; exact hb_sub.2
            · rw [hq_not_ia j hja, ← hset_other j hja hjb]
              exact hl j ⟨(hhas_other j hja hjb).mpr hj_has, by rwa [← hN'_not_ia j hja]⟩
    · intro c s
      change execGridOps hB sigEquiv
          (onCoordCmds m ib.1 (4 + B + c.1) ++ onCoordCmds m ia.1 (4 + c.1)) _ = _
      rw [execGridOps_append, execGridOps_onCoordCmds hB sigEquiv ib (by have := c.isLt; omega),
        execGridOps_onCoordCmds hB sigEquiv ia (by have := c.isLt; omega)]
      congr 2; funext x
      have hupd_eq : Function.update (Function.update x ia c) ib (x ib) =
          Function.update x ia c := by
        funext j
        by_cases h : j = ib <;> simp [h, hne_idx.symm]
      simp only [coordFn_band0, coordFn_band1, Function.update_of_ne hne_idx.symm, hupd_eq]

end Papers.arxiv_2210_06845
