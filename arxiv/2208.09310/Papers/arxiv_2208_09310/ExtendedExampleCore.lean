module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09310.MainTheorem

import Mathlib.Tactic.Linarith

/-!
# §6.3 Extended Example (Core, Census, and Statistic Distributions)

Formalizes the computable `ofRowLens` helpers and the first half of §6.3 (`L2460–2539`) of Eve
Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`), under standard
Lean axioms.

## Main declarations

- `extRowF`, `extColF`, `extCellsList`: computable row-length, column-length, and cell-list
  helpers for `ofRowLens` partitions, with `rowLen_ofRowLens_eq_ext`, `colLen_ofRowLens_eq_ext`,
  `cells_ofRowLens_eq_toFinset`, `armLength_ofRowLens_eq_ext`, `legLength_ofRowLens_eq_ext`,
  `hookLength_ofRowLens_eq_ext`, and `le_rskDiagram_of_all`.
- `extMu`, `extPart61`, `extPart43`, `extPart4111`, `extPart2221`, `extPart211111`: the `2`-core
  `(2, 1)` and the five partitions of size `7` in $\mathrm{Par}^2_{(2,1)}(7)$.
- `extMu_isCore`, `parCoreFinset_two_extMu_seven`: proof that `(2, 1)` is a `2`-core and that
  $\mathrm{Par}^2_{(2,1)}(7)$ equals `{(6,1), (4,3), (4,1,1,1), (2,2,2,1), (2,1,1,1,1,1)}`.
- `extEx_shaded_cells`, `extEx_critical_rationals`: exact sets of even-hook boxes (Figure `extex`)
  and critical rationals $\{0, 1/3, 1, 3, \infty\}$.
- `extEx_values_and_distribution`, `extEx_hPlus_four_eq_three`, `extEx_distribution_four_three`:
  values and equidistribution of $h^+_{4,2}$, $h^\pm_{3,2}$, $h^\pm_{1,2}$, $h^\pm_{1/3,2}$, and
  $h^+_{0,2} = \lambda^{2*}_\square$.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §6.3)

- `L2461` & Fig. `extex` (`L2462–2529`): `parCoreFinset_two_extMu_seven`, `extEx_shaded_cells`.
- `L2531–2539`: `extEx_critical_rationals`, `extEx_values_and_distribution`,
  `extEx_hPlus_four_eq_three`.

-/

public section
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### 1. Computable `ofRowLens` cell, arm, leg, and hook formulas -/

/-- Computable row-length function for a partition specified by row lengths `rows : List ℕ`. -/
@[expose] def extRowF (rows : List ℕ) (y : ℕ) : ℕ := rows.getD y 0

theorem extRowF_def (rows : List ℕ) (y : ℕ) : extRowF rows y = rows.getD y 0 := by rfl

/-- Computable column-length function for a partition specified by row lengths `rows : List ℕ`. -/
@[expose] def extColF (rows : List ℕ) (x : ℕ) : ℕ := rows.countP (fun r ↦ decide (x < r))

/-- Computable list of cells `(y, x)` of a partition specified by row lengths `rows : List ℕ`. -/
@[expose] def extCellsList (rows : List ℕ) : List (ℕ × ℕ) :=
  (List.range rows.length).flatMap fun y ↦
    (List.range (rows.getD y 0)).map fun x ↦ (y, x)

theorem rowLen_ofRowLens_eq_ext {w : List ℕ} {hw : w.SortedGE} (y : ℕ) :
    (ofRowLens w hw).rowLen y = extRowF w y := by
  rw [extRowF]
  by_cases hy : y < w.length
  · rw [List.getD_eq_getElem _ _ hy]; exact rowLen_ofRowLens ⟨y, hy⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp hy)]
    by_contra h0
    have hm : (y, 0) ∈ ofRowLens w hw := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0)
    rw [mem_ofRowLens] at hm; exact hy hm.1

private theorem mem_ofRowLens_iff_lt_countP_ext :
    ∀ (w : List ℕ) (_ : w.SortedGE) (x y : ℕ),
      (y, x) ∈ ofRowLens w ‹_› ↔ y < w.countP (fun r ↦ decide (x < r))
  | [], _, x, y => by simp [mem_ofRowLens]
  | a :: ws, hw, x, y => by
    obtain ⟨ha_ge, hws_pw⟩ := List.pairwise_cons.mp hw.pairwise
    have hws_sorted : ws.SortedGE := List.sortedGE_iff_pairwise.mpr hws_pw
    rw [mem_ofRowLens, List.countP_cons]
    by_cases hxa : x < a
    · simp only [decide_eq_true hxa, ite_true]
      cases y with
      | zero => simp [hxa]
      | succ y' =>
        have ih := mem_ofRowLens_iff_lt_countP_ext ws hws_sorted x y'
        rw [mem_ofRowLens] at ih
        simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
        simpa [Nat.add_comm] using ih
    · have hno : ws.countP (fun r ↦ decide (x < r)) = 0 :=
        List.countP_eq_zero.mpr fun r hr ↦ by
          have hra : r ≤ a := ha_ge r hr
          simp [show ¬ x < r by omega]
      simp only [decide_eq_false hxa, hno]
      refine ⟨fun ⟨hy, hlt⟩ ↦ ?_, fun hlt ↦ absurd hlt (by simp)⟩
      cases y with
      | zero => exact absurd hlt hxa
      | succ y' =>
        have hmem : (a :: ws)[y' + 1] ∈ ws := List.getElem_mem _
        have hra : (a :: ws)[y' + 1] ≤ a := ha_ge _ hmem
        omega

theorem colLen_ofRowLens_eq_ext {w : List ℕ} (hw : w.SortedGE) (x : ℕ) :
    (ofRowLens w hw).colLen x = extColF w x := by
  rw [extColF]
  have hiff : ∀ y, y < (ofRowLens w hw).colLen x ↔ y < w.countP (fun r ↦ decide (x < r)) :=
    fun y ↦ mem_iff_lt_colLen.symm.trans (mem_ofRowLens_iff_lt_countP_ext w hw x y)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact lt_irrefl _ ((hiff _).mpr h1)
  · exact lt_irrefl _ ((hiff _).mp h2)

theorem cells_ofRowLens_eq_toFinset {w : List ℕ} (hw : w.SortedGE) :
    (ofRowLens w hw).cells = (extCellsList w).toFinset := by
  ext ⟨y, x⟩
  rw [mem_cells, mem_ofRowLens, List.mem_toFinset, extCellsList, List.mem_flatMap]
  simp only [List.mem_range, List.mem_map, Prod.mk.injEq]
  refine ⟨fun ⟨hy, hx⟩ ↦ ⟨y, hy, x, by rwa [List.getD_eq_getElem _ _ hy], rfl, rfl⟩, ?_⟩
  rintro ⟨y', hy', x', hx', rfl, rfl⟩
  rw [List.getD_eq_getElem _ _ hy'] at hx'
  exact ⟨hy', hx'⟩

theorem armLength_ofRowLens_eq_ext {w : List ℕ} (hw : w.SortedGE) (b : ℕ × ℕ) :
    (ofRowLens w hw).armLength b = extRowF w b.1 - b.2 - 1 := by
  rw [armLength_def, rowLen_ofRowLens_eq_ext]

theorem legLength_ofRowLens_eq_ext {w : List ℕ} (hw : w.SortedGE) (b : ℕ × ℕ) :
    (ofRowLens w hw).legLength b = extColF w b.2 - b.1 - 1 := by
  rw [legLength_def, colLen_ofRowLens_eq_ext hw]

theorem hookLength_ofRowLens_eq_ext {w : List ℕ} (hw : w.SortedGE) (b : ℕ × ℕ) :
    (ofRowLens w hw).hookLength b =
      (extRowF w b.1 - b.2 - 1) + (extColF w b.2 - b.1 - 1) + 1 := by
  rw [hookLength_def, armLength_ofRowLens_eq_ext, legLength_ofRowLens_eq_ext]

theorem le_rskDiagram_of_all {r s k : ℕ} (hr : 0 < r) (hs : 0 < s)
    {rows : List ℕ} (hsort : rows.SortedGE)
    (hall : ∀ y ∈ List.range rows.length, ∀ x ∈ List.range (rows.getD y 0),
      s * (x + 1) + r * (y + 1) ≤ k) :
    ofRowLens rows hsort ≤ rskDiagram r s k := by
  intro ⟨y, x⟩ hmem
  rw [mem_ofRowLens] at hmem
  obtain ⟨hy, hx⟩ := hmem
  rw [mem_rskDiagram_iff hr hs]
  exact hall y (List.mem_range.mpr hy) x
    (List.mem_range.mpr (by rw [List.getD_eq_getElem _ _ hy]; exact hx))

/-! ### 2. The `2`-core `(2, 1)` and $\mathrm{Par}^2_{(2,1)}(7)$ (`L2461`) -/

/-- The `2`-core partition $\mu = (2, 1)$ in §6.3. -/
def extMu : YoungDiagram := ofRowLens [2, 1] (by decide)
/-- Partition $(6, 1) \in \mathrm{Par}^2_{(2,1)}(7)$. -/
def extPart61 : YoungDiagram := ofRowLens [6, 1] (by decide)
/-- Partition $(4, 3) \in \mathrm{Par}^2_{(2,1)}(7)$. -/
def extPart43 : YoungDiagram := ofRowLens [4, 3] (by decide)
/-- Partition $(4, 1, 1, 1) \in \mathrm{Par}^2_{(2,1)}(7)$. -/
def extPart4111 : YoungDiagram := ofRowLens [4, 1, 1, 1] (by decide)
/-- Partition $(2, 2, 2, 1) \in \mathrm{Par}^2_{(2,1)}(7)$. -/
def extPart2221 : YoungDiagram := ofRowLens [2, 2, 2, 1] (by decide)
/-- Partition $(2, 1, 1, 1, 1, 1) \in \mathrm{Par}^2_{(2,1)}(7)$. -/
def extPart211111 : YoungDiagram := ofRowLens [2, 1, 1, 1, 1, 1] (by decide)

theorem extMu_def : extMu = ofRowLens [2, 1] (by decide) := by unfold extMu; rfl
theorem extPart61_def : extPart61 = ofRowLens [6, 1] (by decide) := by unfold extPart61; rfl
theorem extPart43_def : extPart43 = ofRowLens [4, 3] (by decide) := by unfold extPart43; rfl
theorem extPart4111_def : extPart4111 = ofRowLens [4, 1, 1, 1] (by decide) := by
  unfold extPart4111; rfl
theorem extPart2221_def : extPart2221 = ofRowLens [2, 2, 2, 1] (by decide) := by
  unfold extPart2221; rfl
theorem extPart211111_def : extPart211111 = ofRowLens [2, 1, 1, 1, 1, 1] (by decide) := by
  unfold extPart211111; rfl

private theorem card_ofRowLens_eq_sum {w : List ℕ} (hw : w.SortedGE) :
    (ofRowLens w hw).card = w.sum := by
  have hdisj : ∀ y₁ y₂ : ℕ, y₁ ≠ y₂ → Disjoint
      ((List.range (w.getD y₁ 0)).map (fun x ↦ (y₁, x))).toFinset
      ((List.range (w.getD y₂ 0)).map (fun x ↦ (y₂, x))).toFinset := by
    intro y₁ y₂ hne; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁; obtain ⟨_, _, h⟩ := hp₂
    exact hne (Prod.mk.inj h).1.symm
  rw [YoungDiagram.card, cells_ofRowLens_eq_toFinset hw, extCellsList]
  have hsum_row : ∀ l : List ℕ, ∀ f : ℕ → List (ℕ × ℕ),
      (∀ i j, i ∈ l → j ∈ l → i ≠ j → Disjoint (f i).toFinset (f j).toFinset) →
      l.Nodup → (l.flatMap f).toFinset.card = (l.map fun i ↦ (f i).toFinset.card).sum := by
    intro l f; induction l with
    | nil => intros; simp
    | cons a tl ih =>
      intro hd hnd
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, List.toFinset_append, Finset.card_union_of_disjoint,
        ih (fun i j hi hj ↦ hd i j (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hj))
          htl_nd,
        List.map_cons, List.sum_cons]
      rw [Finset.disjoint_left]
      intro x hxa hxtl
      rw [List.mem_toFinset, List.mem_flatMap] at hxtl
      obtain ⟨b, hbtl, hxb⟩ := hxtl
      have hne : a ≠ b := fun h ↦ ha_not (h ▸ hbtl)
      exact Finset.disjoint_left.mp (hd a b List.mem_cons_self (List.mem_cons_of_mem _ hbtl) hne)
        hxa (List.mem_toFinset.mpr hxb)
  rw [hsum_row (List.range w.length) (fun y ↦ (List.range (w.getD y 0)).map (fun x ↦ (y, x)))
    (fun i j _ _ hne ↦ hdisj i j hne) List.nodup_range]
  have hlen : ∀ y, ((List.range (w.getD y 0)).map (fun x ↦ (y, x))).toFinset.card = w.getD y 0 := by
    intro y
    rw [List.toFinset_card_of_nodup ((List.nodup_range).map fun _ _ h ↦ (Prod.mk.inj h).2),
      List.length_map, List.length_range]
  simp_rw [hlen]
  clear hdisj hsum_row hlen
  induction w with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.getD_cons_zero, List.map_map]
    simp only [List.sum_cons, Nat.add_left_cancel_iff]
    simpa [Function.comp_def, List.getD_cons_succ] using
      ih (List.sortedGE_iff_pairwise.mpr (List.pairwise_cons.mp hw.pairwise).2)

/-- The base partition `extMu = (2, 1)` is a `2`-core. -/
theorem extMu_isCore : extMu.IsCore 2 := by
  rw [extMu_def, ← not_exists_isRimHook_iff_isCore, not_exists_isRimHook_iff_forall_hookLength_ne]
  intro b hb
  rw [← mem_cells, cells_ofRowLens_eq_toFinset] at hb
  rw [hookLength_ofRowLens_eq_ext]
  revert b hb
  decide

private theorem cCore_two_eq_of_step (w₁ w₂ : List ℕ) (hw₁ : w₁.SortedGE) (hw₂ : w₂.SortedGE)
    (row col : ℕ)
    (hmem : (row, col) ∈ extCellsList w₁)
    (hhook : (extRowF w₁ row - col - 1) + (extColF w₁ col - row - 1) + 1 = 2)
    (hrow : ∀ y ∈ List.range (w₁.length + 1),
      (if y < row then extRowF w₁ y
        else if y + 1 < extColF w₁ col then extRowF w₁ (y + 1) - 1
        else if y = extColF w₁ col - 1 then col else extRowF w₁ y) = extRowF w₂ y)
    (hw₂_len : w₂.length ≤ w₁.length) :
    cCore 2 (ofRowLens w₁ hw₁) = cCore 2 (ofRowLens w₂ hw₂) := by
  have hmem' : (row, col) ∈ ofRowLens w₁ hw₁ := by
    rw [← mem_cells, cells_ofRowLens_eq_toFinset]; exact List.mem_toFinset.mpr hmem
  have hhook' : (ofRowLens w₁ hw₁).hookLength (row, col) = 2 := by
    rw [hookLength_ofRowLens_eq_ext]; exact hhook
  have hcol_le : extColF w₁ col ≤ w₁.length := by
    rw [extColF]; exact List.countP_le_length
  have hrow0 : ∀ y, w₁.length ≤ y → extRowF w₁ y = 0 := fun y hy ↦ by
    rw [extRowF, List.getD_eq_default _ _ hy]
  have hrow0' : ∀ y, w₁.length ≤ y → extRowF w₂ y = 0 := fun y hy ↦ by
    rw [extRowF, List.getD_eq_default _ _ (hw₂_len.trans hy)]
  have hrow_all : ∀ y, ((ofRowLens w₁ hw₁).removeRimHook (row, col)).rowLen y =
      (ofRowLens w₂ hw₂).rowLen y := fun y ↦ by
    have hcol_pos : 0 < extColF w₁ col := by
      rw [← colLen_ofRowLens_eq_ext hw₁]; exact mem_iff_lt_colLen.mp hmem' |> fun h ↦ by omega
    rw [rowLen_removeRimHook hmem', removeRimHookRowLen_def]
    dsimp only
    simp_rw [rowLen_ofRowLens_eq_ext (hw := hw₂), rowLen_ofRowLens_eq_ext (hw := hw₁),
      colLen_ofRowLens_eq_ext hw₁]
    by_cases hy : y < w₁.length + 1
    · simp only [show (y + 1 = extColF w₁ col) ↔ y = extColF w₁ col - 1 from by omega]
      exact hrow y (List.mem_range.mpr hy)
    · have hy_ge : w₁.length + 1 ≤ y := not_lt.mp hy
      have hnot1 : ¬ y < row := by
        rw [extCellsList, List.mem_flatMap] at hmem
        obtain ⟨y', hy', hmem_y⟩ := hmem
        rw [List.mem_map] at hmem_y
        obtain ⟨x', _, heq⟩ := hmem_y
        have := (Prod.mk.inj heq).1; rw [List.mem_range] at hy'; omega
      have hnot2 : ¬ y + 1 < extColF w₁ col := by omega
      have hnot3 : y + 1 ≠ extColF w₁ col := by omega
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3,
        hrow0 y (by omega), hrow0' y (by omega)]
  have hrem_eq : (ofRowLens w₁ hw₁).removeRimHook (row, col) = ofRowLens w₂ hw₂ := by
    ext ⟨y, x⟩
    simp only [mem_cells, mem_iff_lt_rowLen, hrow_all]
  have hrim := isRimHook_removeRimHook hmem'
  have hcard :
      (ofRowLens w₁ hw₁).card - ((ofRowLens w₁ hw₁).removeRimHook (row, col)).card = 2 := by
    have := card_removeRimHook_add_hookLength hmem'; omega
  have hch := sameAbacusCharge_of_isRimHook hrim hcard
  rw [hrem_eq] at hch
  exact (sameAbacusCharge_iff_cCore_eq (by decide)).mp hch

private theorem youngDiagram_card_le_two_mem {ξ : YoungDiagram} (hξ : ξ.card ≤ 2) :
    ξ = ⊥ ∨ ξ = ofRowLens [1] (by decide) ∨ ξ = ofRowLens [2] (by decide) ∨
      ξ = ofRowLens [1, 1] (by decide) := by
  by_cases h00 : (0, 0) ∈ ξ
  · by_cases h01 : (0, 1) ∈ ξ
    · have h02 : (0, 2) ∉ ξ := fun h02 ↦ by
        have hsub : ({(0, 0), (0, 1), (0, 2)} : Finset (ℕ × ℕ)) ⊆ ξ.cells := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> exact (mem_cells _).mpr ‹_›
        have hcard3 : ({(0, 0), (0, 1), (0, 2)} : Finset (ℕ × ℕ)).card ≤ ξ.card :=
          Finset.card_le_card hsub
        have : ({(0, 0), (0, 1), (0, 2)} : Finset (ℕ × ℕ)).card = 3 := by decide
        omega
      have h10 : (1, 0) ∉ ξ := fun h10 ↦ by
        have hsub : ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)) ⊆ ξ.cells := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> exact (mem_cells _).mpr ‹_›
        have hcard3 : ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)).card ≤ ξ.card :=
          Finset.card_le_card hsub
        have : ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)).card = 3 := by decide
        omega
      refine Or.inr (Or.inr (Or.inl ?_))
      ext ⟨y, x⟩; simp only [mem_cells]; rw [mem_ofRowLens]
      constructor
      · intro hmem
        have hy0 : y = 0 := by
          by_contra hy; exact h10 (ξ.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) hmem)
        subst hy0
        have hx2 : x < 2 := by
          by_contra hx; exact h02 (ξ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, by omega⟩) hmem)
        exact ⟨by simp, by rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp⟩
      · rintro ⟨hy, hx⟩
        simp only [List.length_cons, List.length_nil, Nat.zero_add] at hy
        have hy0 : y = 0 := by omega
        subst hy0
        simp only [List.getElem_cons_zero] at hx
        rcases x with _ | _ | _ <;> [exact h00; exact h01; omega]
    · by_cases h10 : (1, 0) ∈ ξ
      · have h20 : (2, 0) ∉ ξ := fun h20 ↦ by
          have hsub : ({(0, 0), (1, 0), (2, 0)} : Finset (ℕ × ℕ)) ⊆ ξ.cells := by
            intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl <;> exact (mem_cells _).mpr ‹_›
          have hcard3 : ({(0, 0), (1, 0), (2, 0)} : Finset (ℕ × ℕ)).card ≤ ξ.card :=
            Finset.card_le_card hsub
          have : ({(0, 0), (1, 0), (2, 0)} : Finset (ℕ × ℕ)).card = 3 := by decide
          omega
        refine Or.inr (Or.inr (Or.inr ?_))
        ext ⟨y, x⟩; simp only [mem_cells]; rw [mem_ofRowLens]
        constructor
        · intro hmem
          have hx0 : x = 0 := by
            by_contra hx; exact h01 (ξ.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) hmem)
          subst hx0
          have hy2 : y < 2 := by
            by_contra hy; exact h20 (ξ.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, le_rfl⟩) hmem)
          exact ⟨hy2, by
            cases y with
            | zero => simp
            | succ y' => cases y' with | zero => simp | succ _ => omega⟩
        · rintro ⟨hy, hx⟩
          cases y with
          | zero =>
            simp only [List.getElem_cons_zero] at hx
            have hx0 : x = 0 := by omega
            subst hx0; exact h00
          | succ y' =>
            cases y' with
            | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hx
              have hx0 : x = 0 := by omega
              subst hx0; exact h10
            | succ _ => simp at hy
      · refine Or.inr (Or.inl ?_)
        ext ⟨y, x⟩; simp only [mem_cells]; rw [mem_ofRowLens]
        constructor
        · intro hmem
          have hy0 : y = 0 := by
            by_contra hy; exact h10 (ξ.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) hmem)
          have hx0 : x = 0 := by
            by_contra hx; exact h01 (ξ.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) hmem)
          subst hy0 hx0; exact ⟨by decide, by decide⟩
        · rintro ⟨hy, hx⟩
          simp only [List.length_cons, List.length_nil, Nat.zero_add] at hy
          have hy0 : y = 0 := by omega
          subst hy0
          simp only [List.getElem_cons_zero] at hx
          have hx0 : x = 0 := by omega
          subst hx0; exact h00
  · refine Or.inl ?_
    ext ⟨y, x⟩
    simp only [mem_cells, YoungDiagram.cells_bot, Finset.notMem_empty, iff_false]
    exact fun hmem ↦ h00 (ξ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩) hmem)

/-- Exact enumeration of $\mathrm{Par}^2_{(2,1)}(7)$ (`L2461`):
$\mathrm{Par}^2_{(2,1)}(7) = \{(6,1), (4,3), (4,1,1,1), (2,2,2,1), (2,1,1,1,1,1)\}$. -/
theorem parCoreFinset_two_extMu_seven (lam : YoungDiagram) :
    lam ∈ parCoreFinset 2 extMu 7 ↔
      lam = extPart61 ∨ lam = extPart43 ∨ lam = extPart4111 ∨
        lam = extPart2221 ∨ lam = extPart211111 := by
  classical
  have h41_core : cCore 2 (ofRowLens [4, 1] (by decide)) = extMu :=
    (cCore_two_eq_of_step [4, 1] [2, 1] (by decide) (by decide) 0 2 (by decide) (by decide)
      (by decide) (by decide)).trans (by rw [← extMu_def, cCore_eq_self_of_isCore extMu_isCore])
  have h2111_core : cCore 2 (ofRowLens [2, 1, 1, 1] (by decide)) = extMu :=
    (cCore_two_eq_of_step [2, 1, 1, 1] [2, 1] (by decide) (by decide) 2 0 (by decide)
      (by decide) (by decide) (by decide)).trans
      (by rw [← extMu_def, cCore_eq_self_of_isCore extMu_isCore])
  have hmem61 : extPart61 ∈ parCoreFinset 2 extMu 7 := by
    rw [mem_parCoreFinset_iff, extPart61_def, card_ofRowLens_eq_sum, isCCoreOf_iff_eq_cCore]
    exact ⟨by decide, (cCore_two_eq_of_step [6, 1] [4, 1] (by decide) (by decide) 0 4 (by decide)
      (by decide) (by decide) (by decide)).trans h41_core |>.symm⟩
  have hmem43 : extPart43 ∈ parCoreFinset 2 extMu 7 := by
    rw [mem_parCoreFinset_iff, extPart43_def, card_ofRowLens_eq_sum, isCCoreOf_iff_eq_cCore]
    exact ⟨by decide, (cCore_two_eq_of_step [4, 3] [4, 1] (by decide) (by decide) 1 1 (by decide)
      (by decide) (by decide) (by decide)).trans h41_core |>.symm⟩
  have hmem4111 : extPart4111 ∈ parCoreFinset 2 extMu 7 := by
    rw [mem_parCoreFinset_iff, extPart4111_def, card_ofRowLens_eq_sum, isCCoreOf_iff_eq_cCore]
    exact ⟨by decide, (cCore_two_eq_of_step [4, 1, 1, 1] [4, 1] (by decide) (by decide) 2 0
      (by decide) (by decide) (by decide) (by decide)).trans h41_core |>.symm⟩
  have hmem2221 : extPart2221 ∈ parCoreFinset 2 extMu 7 := by
    rw [mem_parCoreFinset_iff, extPart2221_def, card_ofRowLens_eq_sum, isCCoreOf_iff_eq_cCore]
    exact ⟨by decide, (cCore_two_eq_of_step [2, 2, 2, 1] [2, 1, 1, 1] (by decide) (by decide) 1 1
      (by decide) (by decide) (by decide) (by decide)).trans h2111_core |>.symm⟩
  have hmem211111 : extPart211111 ∈ parCoreFinset 2 extMu 7 := by
    rw [mem_parCoreFinset_iff, extPart211111_def, card_ofRowLens_eq_sum, isCCoreOf_iff_eq_cCore]
    exact ⟨by decide, (cCore_two_eq_of_step [2, 1, 1, 1, 1, 1] [2, 1, 1, 1] (by decide)
      (by decide) 4 0 (by decide) (by decide) (by decide) (by decide)).trans h2111_core |>.symm⟩
  have hsub : {extPart61, extPart43, extPart4111, extPart2221, extPart211111} ⊆
      parCoreFinset 2 extMu 7 := by
    intro lam hlam
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard_rhs : ({extPart61, extPart43, extPart4111, extPart2221, extPart211111} :
      Finset YoungDiagram).card = 5 := by
    have hnd : ∀ {w₁ w₂ : List ℕ} {hw₁ : w₁.SortedGE} {hw₂ : w₂.SortedGE} (y : ℕ),
        w₁.getD y 0 ≠ w₂.getD y 0 → ofRowLens w₁ hw₁ ≠ ofRowLens w₂ hw₂ := by
      intro w₁ w₂ hw₁ hw₂ y hne h
      have := congrArg (fun ξ : YoungDiagram ↦ ξ.rowLen y) h
      rw [rowLen_ofRowLens_eq_ext, rowLen_ofRowLens_eq_ext, extRowF, extRowF] at this
      exact hne this
    rw [extPart61_def, extPart43_def, extPart4111_def, extPart2221_def, extPart211111_def]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact fun h ↦ by simp only [Finset.mem_singleton] at h; exact hnd 2 (by decide) h
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h <;> exact hnd 0 (by decide) h
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hnd 1 (by decide) h
      · exact hnd 0 (by decide) h
      · exact hnd 0 (by decide) h
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact hnd 0 (by decide) h
      · exact hnd 0 (by decide) h
      · exact hnd 0 (by decide) h
      · exact hnd 0 (by decide) h
  have hcard_lhs : (parCoreFinset 2 extMu 7).card ≤ 5 := by
    let d1 := ofRowLens [1] (by decide)
    let d2 := ofRowLens [2] (by decide)
    let d11 := ofRowLens [1, 1] (by decide)
    let S : Finset (YoungDiagram × YoungDiagram) :=
      {(d2, ⊥), (d11, ⊥), (d1, d1), (⊥, d2), (⊥, d11)}
    have hS_card : S.card ≤ 5 := Finset.card_le_five
    have hcard_le2 : ∀ {ξ : YoungDiagram}, ξ.card ≤ 2 →
        (ξ = ⊥ ∧ ξ.card = 0) ∨ (ξ = d1 ∧ ξ.card = 1) ∨
          (ξ = d2 ∧ ξ.card = 2) ∨ (ξ = d11 ∧ ξ.card = 2) := fun hξ ↦ by
      rcases youngDiagram_card_le_two_mem hξ with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, by simp⟩
      · exact Or.inr (Or.inl ⟨rfl, by rw [card_ofRowLens_eq_sum]; decide⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [card_ofRowLens_eq_sum]; decide⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rw [card_ofRowLens_eq_sum]; decide⟩))
    let f : YoungDiagram → YoungDiagram × YoungDiagram := fun lam ↦
      (cQuotient 2 Nat.zero_lt_two lam 0, cQuotient 2 Nat.zero_lt_two lam 1)
    have hmaps : ∀ lam ∈ parCoreFinset 2 extMu 7, f lam ∈ S := by
      intro lam hlam
      obtain ⟨hcard, hcore⟩ := mem_parCoreFinset_iff.mp hlam
      have hcard_sum := card_eq_card_core_add_mul_sum_cQuotient Nat.zero_lt_two hcore
      have hmu3 : extMu.card = 3 := by rw [extMu_def, card_ofRowLens_eq_sum]; decide
      rw [hcard, hmu3, Fin.sum_univ_two] at hcard_sum
      have hsum2 : (cQuotient 2 Nat.zero_lt_two lam 0).card +
          (cQuotient 2 Nat.zero_lt_two lam 1).card = 2 := by omega
      have h0 := hcard_le2 (by omega : (cQuotient 2 Nat.zero_lt_two lam 0).card ≤ 2)
      have h1 := hcard_le2 (by omega : (cQuotient 2 Nat.zero_lt_two lam 1).card ≤ 2)
      dsimp only [f]
      rcases h0 with ⟨h0, hc0⟩ | ⟨h0, hc0⟩ | ⟨h0, hc0⟩ | ⟨h0, hc0⟩ <;>
        rcases h1 with ⟨h1, hc1⟩ | ⟨h1, hc1⟩ | ⟨h1, hc1⟩ | ⟨h1, hc1⟩
      all_goals try (omega)
      all_goals (rw [h0, h1]; simp [S])
    have hinj : ∀ lam₁ ∈ parCoreFinset 2 extMu 7, ∀ lam₂ ∈ parCoreFinset 2 extMu 7,
        f lam₁ = f lam₂ → lam₁ = lam₂ := by
      intro lam₁ h₁ lam₂ h₂ heq
      have hc₁ := (mem_parCoreFinset_iff.mp h₁).2
      have hc₂ := (mem_parCoreFinset_iff.mp h₂).2
      have hfun : cQuotient 2 Nat.zero_lt_two lam₁ = cQuotient 2 Nat.zero_lt_two lam₂ := by
        funext i; fin_cases i
        · exact congrArg Prod.fst heq
        · exact congrArg Prod.snd heq
      have hsub_eq : cQuotientEquiv Nat.zero_lt_two extMu extMu_isCore ⟨lam₁, hc₁⟩ =
          cQuotientEquiv Nat.zero_lt_two extMu extMu_isCore ⟨lam₂, hc₂⟩ := by
        rw [cQuotientEquiv_apply, cQuotientEquiv_apply]; exact hfun
      exact congrArg Subtype.val ((cQuotientEquiv Nat.zero_lt_two extMu extMu_isCore).injective
        hsub_eq)
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hS_card
  have hEq : parCoreFinset 2 extMu 7 =
      {extPart61, extPart43, extPart4111, extPart2221, extPart211111} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rw [hEq]
  simp

/-! ### 3. Shaded cells (Figure `extex`), critical rationals, and $h^\pm$ distributions -/

/-- Exact yellow-shaded cells `{b ∈ lam.cells | 2 ∣ lam.hookLength b}` from Figure `extex`
(`L2462–2529`) for all five partitions in $\mathrm{Par}^2_{(2,1)}(7)$. -/
theorem extEx_shaded_cells :
    ({b ∈ extPart61.cells | 2 ∣ extPart61.hookLength b} = ({(0, 2), (0, 4)} : Finset (ℕ × ℕ))) ∧
    ({b ∈ extPart43.cells | 2 ∣ extPart43.hookLength b} = ({(0, 1), (1, 1)} : Finset (ℕ × ℕ))) ∧
    ({b ∈ extPart4111.cells | 2 ∣ extPart4111.hookLength b} =
      ({(0, 2), (2, 0)} : Finset (ℕ × ℕ))) ∧
    ({b ∈ extPart2221.cells | 2 ∣ extPart2221.hookLength b} =
      ({(1, 0), (1, 1)} : Finset (ℕ × ℕ))) ∧
    ({b ∈ extPart211111.cells | 2 ∣ extPart211111.hookLength b} =
      ({(2, 0), (4, 0)} : Finset (ℕ × ℕ))) := by
  simp only [extPart61_def, extPart43_def, extPart4111_def, extPart2221_def, extPart211111_def,
    cells_ofRowLens_eq_toFinset, hookLength_ofRowLens_eq_ext]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

private def extHPlusBool (r s c : ℕ) (rows : List ℕ) (b : ℕ × ℕ) : Bool :=
  decide (c ∣ (extRowF rows b.1 - b.2 - 1) + (extColF rows b.2 - b.1 - 1) + 1) &&
    decide (s * (extRowF rows b.1 - b.2 - 1) ≤ r * (extColF rows b.2 - b.1 - 1 + 1)) &&
    decide (r * (extColF rows b.2 - b.1 - 1) < s * (extRowF rows b.1 - b.2 - 1 + 1))

private def extHMinusBool (r s c : ℕ) (rows : List ℕ) (b : ℕ × ℕ) : Bool :=
  decide (c ∣ (extRowF rows b.1 - b.2 - 1) + (extColF rows b.2 - b.1 - 1) + 1) &&
    decide (s * (extRowF rows b.1 - b.2 - 1) < r * (extColF rows b.2 - b.1 - 1 + 1)) &&
    decide (r * (extColF rows b.2 - b.1 - 1) ≤ s * (extRowF rows b.1 - b.2 - 1 + 1))

private theorem hPlus_div_ofRowLens_eq {r s c : ℕ} (hs : 0 < s) {rows : List ℕ}
    (hw : rows.SortedGE) :
    hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c (ofRowLens rows hw) =
      ((extCellsList rows).toFinset.filter (fun b ↦ extHPlusBool r s c rows b = true)).card := by
  rw [hPlus_div_eq_card_filter hs, cells_ofRowLens_eq_toFinset hw]
  refine congrArg Finset.card (Finset.filter_congr fun b _ ↦ ?_)
  rw [hookLength_ofRowLens_eq_ext, armLength_ofRowLens_eq_ext, legLength_ofRowLens_eq_ext]
  simp [extHPlusBool, and_assoc]

private theorem hMinus_div_ofRowLens_eq {r s c : ℕ} (hs : 0 < s) {rows : List ℕ}
    (hw : rows.SortedGE) :
    hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c (ofRowLens rows hw) =
      ((extCellsList rows).toFinset.filter (fun b ↦ extHMinusBool r s c rows b = true)).card := by
  rw [hMinus_div_eq_card_filter hs, cells_ofRowLens_eq_toFinset hw]
  refine congrArg Finset.card (Finset.filter_congr fun b _ ↦ ?_)
  rw [hookLength_ofRowLens_eq_ext, armLength_ofRowLens_eq_ext, legLength_ofRowLens_eq_ext]
  simp [extHMinusBool, and_assoc]

private theorem extPart_arm_leg_list :
    [ (extPart61.armLength (0, 2), extPart61.legLength (0, 2)),
      (extPart61.armLength (0, 4), extPart61.legLength (0, 4)),
      (extPart43.armLength (0, 1), extPart43.legLength (0, 1)),
      (extPart43.armLength (1, 1), extPart43.legLength (1, 1)),
      (extPart4111.armLength (0, 2), extPart4111.legLength (0, 2)),
      (extPart4111.armLength (2, 0), extPart4111.legLength (2, 0)),
      (extPart2221.armLength (1, 0), extPart2221.legLength (1, 0)),
      (extPart2221.armLength (1, 1), extPart2221.legLength (1, 1)),
      (extPart211111.armLength (2, 0), extPart211111.legLength (2, 0)),
      (extPart211111.armLength (4, 0), extPart211111.legLength (4, 0)) ] =
    [(3, 0), (1, 0), (2, 1), (1, 0), (1, 0), (0, 1), (1, 2), (0, 1), (0, 3), (0, 1)] := by
  simp only [extPart61_def, extPart43_def, extPart4111_def, extPart2221_def, extPart211111_def,
    armLength_ofRowLens_eq_ext, legLength_ofRowLens_eq_ext]
  decide

private theorem mem_parCoreTwoExtMuSeven_shaded_arm_leg {lam : YoungDiagram}
    (hlam : lam ∈ parCoreFinset 2 extMu 7) {b : ℕ × ℕ} (hb : b ∈ lam.cells)
    (hdvd : 2 ∣ lam.hookLength b) :
    (lam.armLength b, lam.legLength b) ∈
      ([(3, 0), (1, 0), (2, 1), (0, 1), (1, 2), (0, 3)] : List (ℕ × ℕ)) := by
  classical
  rw [parCoreFinset_two_extMu_seven] at hlam
  have hb_mem : b ∈ {b ∈ lam.cells | 2 ∣ lam.hookLength b} := Finset.mem_filter.mpr ⟨hb, hdvd⟩
  obtain ⟨h61, h43, h4111, h2221, h211111⟩ := extEx_shaded_cells
  have hal := extPart_arm_leg_list
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hal
  rcases hal with ⟨⟨ha1, hl1⟩, ⟨ha2, hl2⟩, ⟨ha3, hl3⟩, ⟨ha4, hl4⟩, ⟨ha5, hl5⟩,
    ⟨ha6, hl6⟩, ⟨ha7, hl7⟩, ⟨ha8, hl8⟩, ⟨ha9, hl9⟩, ha10, hl10⟩
  rcases hlam with rfl | rfl | rfl | rfl | rfl
  · rw [h61] at hb_mem
    rcases (by simpa using hb_mem : b = (0, 2) ∨ b = (0, 4)) with rfl | rfl
    · rw [ha1, hl1]; decide
    · rw [ha2, hl2]; decide
  · rw [h43] at hb_mem
    rcases (by simpa using hb_mem : b = (0, 1) ∨ b = (1, 1)) with rfl | rfl
    · rw [ha3, hl3]; decide
    · rw [ha4, hl4]; decide
  · rw [h4111] at hb_mem
    rcases (by simpa using hb_mem : b = (0, 2) ∨ b = (2, 0)) with rfl | rfl
    · rw [ha5, hl5]; decide
    · rw [ha6, hl6]; decide
  · rw [h2221] at hb_mem
    rcases (by simpa using hb_mem : b = (1, 0) ∨ b = (1, 1)) with rfl | rfl
    · rw [ha7, hl7]; decide
    · rw [ha8, hl8]; decide
  · rw [h211111] at hb_mem
    rcases (by simpa using hb_mem : b = (2, 0) ∨ b = (4, 0)) with rfl | rfl
    · rw [ha9, hl9]; decide
    · rw [ha10, hl10]; decide

/-- Critical-rational computation (`L2531`): across the even-hook boxes of all partitions in
$\mathrm{Par}^2_{(2,1)}(7)$, the values of $\frac{a(\square)}{l(\square)+1}$ form
$\{0, 1/3, 1, 3\}$, the values of $\frac{a(\square)+1}{l(\square)}$ form $\{1/3, 1, 3, \infty\}$,
and the critical rationals are $\{0, 1/3, 1, 3, \infty\}$. -/
theorem extEx_critical_rationals :
    (∀ z : ℝ≥0∞, (∃ lam ∈ parCoreFinset 2 extMu 7, ∃ b ∈ lam.cells,
        2 ∣ lam.hookLength b ∧
        z = ((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞)) ↔
      z = 0 ∨ z = (1 : ℝ≥0∞) / 3 ∨ z = 1 ∨ z = 3) ∧
    (∀ z : ℝ≥0∞, (∃ lam ∈ parCoreFinset 2 extMu 7, ∃ b ∈ lam.cells,
        2 ∣ lam.hookLength b ∧
        z = ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞)) ↔
      z = (1 : ℝ≥0∞) / 3 ∨ z = 1 ∨ z = 3 ∨ z = ⊤) := by
  classical
  have hal := extPart_arm_leg_list
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hal
  obtain ⟨⟨ha1, hl1⟩, ⟨ha2, hl2⟩, ⟨ha3, hl3⟩, _, _, ⟨ha6, hl6⟩, ⟨ha7, hl7⟩, _,
    ⟨ha9, hl9⟩, _⟩ := hal
  obtain ⟨h61, h43, h4111, h2221, h211111⟩ := extEx_shaded_cells
  have hmem61 : extPart61 ∈ parCoreFinset 2 extMu 7 := by
    rw [parCoreFinset_two_extMu_seven]; simp
  have hmem43 : extPart43 ∈ parCoreFinset 2 extMu 7 := by
    rw [parCoreFinset_two_extMu_seven]; simp
  have hmem4111 : extPart4111 ∈ parCoreFinset 2 extMu 7 := by
    rw [parCoreFinset_two_extMu_seven]; simp
  have hmem2221 : extPart2221 ∈ parCoreFinset 2 extMu 7 := by
    rw [parCoreFinset_two_extMu_seven]; simp
  have hmem211111 : extPart211111 ∈ parCoreFinset 2 extMu 7 := by
    rw [parCoreFinset_two_extMu_seven]; simp
  have hbox : ∀ {lam : YoungDiagram} {b : ℕ × ℕ},
      b ∈ {b ∈ lam.cells | 2 ∣ lam.hookLength b} → b ∈ lam.cells ∧ 2 ∣ lam.hookLength b :=
    fun hb ↦ Finset.mem_filter.mp hb
  have h2div2 : (2 : ℝ≥0∞) / 2 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  have h4div0 : (4 : ℝ≥0∞) / 0 = ⊤ := ENNReal.div_zero (by norm_num)
  have h2div0 : (2 : ℝ≥0∞) / 0 = ⊤ := ENNReal.div_zero (by norm_num)
  constructor
  · intro z; constructor
    · rintro ⟨lam, hlam, b, hb, hdvd, rfl⟩
      have hpair := mem_parCoreTwoExtMuSeven_shaded_arm_leg hlam hb hdvd
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hpair
      rcases hpair with ⟨ha, hl⟩ | ⟨ha, hl⟩ | ⟨ha, hl⟩ | ⟨ha, hl⟩ | ⟨ha, hl⟩ | ⟨ha, hl⟩ <;>
        rw [ha, hl]
      · right; right; right; norm_num
      · right; right; left; norm_num
      · right; right; left; norm_num; exact h2div2
      · left; norm_num
      · right; left; norm_num
      · left; norm_num
    · rintro (rfl | rfl | rfl | rfl)
      · obtain ⟨hb, hd⟩ := hbox (by rw [h4111]; decide :
            (2, 0) ∈ {b ∈ extPart4111.cells | 2 ∣ extPart4111.hookLength b})
        exact ⟨extPart4111, hmem4111, (2, 0), hb, hd, by rw [ha6, hl6]; norm_num⟩
      · obtain ⟨hb, hd⟩ := hbox (by rw [h2221]; decide :
            (1, 0) ∈ {b ∈ extPart2221.cells | 2 ∣ extPart2221.hookLength b})
        exact ⟨extPart2221, hmem2221, (1, 0), hb, hd, by rw [ha7, hl7]; norm_num⟩
      · obtain ⟨hb, hd⟩ := hbox (by rw [h61]; decide :
            (0, 4) ∈ {b ∈ extPart61.cells | 2 ∣ extPart61.hookLength b})
        exact ⟨extPart61, hmem61, (0, 4), hb, hd, by rw [ha2, hl2]; norm_num⟩
      · obtain ⟨hb, hd⟩ := hbox (by rw [h61]; decide :
            (0, 2) ∈ {b ∈ extPart61.cells | 2 ∣ extPart61.hookLength b})
        exact ⟨extPart61, hmem61, (0, 2), hb, hd, by rw [ha1, hl1]; norm_num⟩
  · intro z; constructor
    · rintro ⟨lam, hlam, b, hb, hdvd, rfl⟩
      have hpair := mem_parCoreTwoExtMuSeven_shaded_arm_leg hlam hb hdvd
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hpair
      rcases hpair with ⟨ha, hl⟩ | ⟨ha, hl⟩ | ⟨ha, hl⟩ | ⟨ha, hl⟩ | ⟨ha, hl⟩ | ⟨ha, hl⟩ <;>
        rw [ha, hl]
      · right; right; right; norm_num; exact h4div0
      · right; right; right; norm_num; exact h2div0
      · right; right; left; norm_num
      · right; left; norm_num
      · right; left; norm_num; exact h2div2
      · left; norm_num
    · rintro (rfl | rfl | rfl | rfl)
      · obtain ⟨hb, hd⟩ := hbox (by rw [h211111]; decide :
            (2, 0) ∈ {b ∈ extPart211111.cells | 2 ∣ extPart211111.hookLength b})
        exact ⟨extPart211111, hmem211111, (2, 0), hb, hd, by rw [ha9, hl9]; norm_num⟩
      · obtain ⟨hb, hd⟩ := hbox (by rw [h4111]; decide :
            (2, 0) ∈ {b ∈ extPart4111.cells | 2 ∣ extPart4111.hookLength b})
        exact ⟨extPart4111, hmem4111, (2, 0), hb, hd, by rw [ha6, hl6]; norm_num⟩
      · obtain ⟨hb, hd⟩ := hbox (by rw [h43]; decide :
            (0, 1) ∈ {b ∈ extPart43.cells | 2 ∣ extPart43.hookLength b})
        exact ⟨extPart43, hmem43, (0, 1), hb, hd, by rw [ha3, hl3]; norm_num⟩
      · obtain ⟨hb, hd⟩ := hbox (by rw [h61]; decide :
            (0, 2) ∈ {b ∈ extPart61.cells | 2 ∣ extPart61.hookLength b})
        exact ⟨extPart61, hmem61, (0, 2), hb, hd, by rw [ha1, hl1]; norm_num; exact h4div0.symm⟩

/-- Exact values of `hPlus` and `hMinus` at `{4, 3, 1, 1/3, 0}` and `divCParts 2` on all five
partitions in $\mathrm{Par}^2_{(2,1)}(7)$, together with `L2533`, `L2537`, and `L2539`. -/
theorem extEx_values_and_distribution :
    (∀ lam ∈ parCoreFinset 2 extMu 7, hPlus 4 2 lam = hPlus 3 2 lam) ∧
    (hPlus 4 2 extPart61 = 2 ∧ hPlus 4 2 extPart43 = 1 ∧ hPlus 4 2 extPart4111 = 1 ∧
      hPlus 4 2 extPart2221 = 0 ∧ hPlus 4 2 extPart211111 = 0) ∧
    (hMinus 3 2 extPart61 = 1 ∧ hMinus 3 2 extPart43 = 2 ∧ hMinus 3 2 extPart4111 = 1 ∧
      hMinus 3 2 extPart2221 = 0 ∧ hMinus 3 2 extPart211111 = 0) ∧
    (hPlus 1 2 extPart61 = 1 ∧ hPlus 1 2 extPart43 = 2 ∧ hPlus 1 2 extPart4111 = 1 ∧
      hPlus 1 2 extPart2221 = 0 ∧ hPlus 1 2 extPart211111 = 0) ∧
    (hMinus 1 2 extPart61 = 0 ∧ hMinus 1 2 extPart43 = 0 ∧ hMinus 1 2 extPart4111 = 1 ∧
      hMinus 1 2 extPart2221 = 2 ∧ hMinus 1 2 extPart211111 = 1) ∧
    (hPlus ((1 : ℝ≥0∞) / 3) 2 extPart61 = 0 ∧ hPlus ((1 : ℝ≥0∞) / 3) 2 extPart43 = 0 ∧
      hPlus ((1 : ℝ≥0∞) / 3) 2 extPart4111 = 1 ∧ hPlus ((1 : ℝ≥0∞) / 3) 2 extPart2221 = 2 ∧
      hPlus ((1 : ℝ≥0∞) / 3) 2 extPart211111 = 1) ∧
    (hMinus ((1 : ℝ≥0∞) / 3) 2 extPart61 = 0 ∧ hMinus ((1 : ℝ≥0∞) / 3) 2 extPart43 = 0 ∧
      hMinus ((1 : ℝ≥0∞) / 3) 2 extPart4111 = 1 ∧ hMinus ((1 : ℝ≥0∞) / 3) 2 extPart2221 = 1 ∧
      hMinus ((1 : ℝ≥0∞) / 3) 2 extPart211111 = 2) ∧
    (divCParts 2 extPart61 = 0 ∧ divCParts 2 extPart43 = 0 ∧ divCParts 2 extPart4111 = 1 ∧
      divCParts 2 extPart2221 = 1 ∧ divCParts 2 extPart211111 = 2) := by
  classical
  have hp4 : ∀ {lam rows hw}, lam = ofRowLens rows hw →
      hPlus 4 2 lam =
        ((extCellsList rows).toFinset.filter (fun b ↦ extHPlusBool 4 1 2 rows b = true)).card := by
    intro lam rows hw rfl
    simpa using hPlus_div_ofRowLens_eq (r := 4) (s := 1) (c := 2) Nat.one_pos hw
  have hp3 : ∀ {lam rows hw}, lam = ofRowLens rows hw →
      hPlus 3 2 lam =
        ((extCellsList rows).toFinset.filter (fun b ↦ extHPlusBool 3 1 2 rows b = true)).card := by
    intro lam rows hw rfl
    simpa using hPlus_div_ofRowLens_eq (r := 3) (s := 1) (c := 2) Nat.one_pos hw
  have hm3 : ∀ {lam rows hw}, lam = ofRowLens rows hw →
      hMinus 3 2 lam =
        ((extCellsList rows).toFinset.filter (fun b ↦ extHMinusBool 3 1 2 rows b = true)).card := by
    intro lam rows hw rfl
    simpa using hMinus_div_ofRowLens_eq (r := 3) (s := 1) (c := 2) Nat.one_pos hw
  have hp1 : ∀ {lam rows hw}, lam = ofRowLens rows hw →
      hPlus 1 2 lam =
        ((extCellsList rows).toFinset.filter (fun b ↦ extHPlusBool 1 1 2 rows b = true)).card := by
    intro lam rows hw rfl
    simpa using hPlus_div_ofRowLens_eq (r := 1) (s := 1) (c := 2) Nat.one_pos hw
  have hm1 : ∀ {lam rows hw}, lam = ofRowLens rows hw →
      hMinus 1 2 lam =
        ((extCellsList rows).toFinset.filter (fun b ↦ extHMinusBool 1 1 2 rows b = true)).card := by
    intro lam rows hw rfl
    simpa using hMinus_div_ofRowLens_eq (r := 1) (s := 1) (c := 2) Nat.one_pos hw
  have hp13 : ∀ {lam rows hw}, lam = ofRowLens rows hw →
      hPlus ((1 : ℝ≥0∞) / 3) 2 lam =
        ((extCellsList rows).toFinset.filter (fun b ↦ extHPlusBool 1 3 2 rows b = true)).card := by
    intro lam rows hw rfl
    simpa using hPlus_div_ofRowLens_eq (r := 1) (s := 3) (c := 2) (by decide) hw
  have hm13 : ∀ {lam rows hw}, lam = ofRowLens rows hw →
      hMinus ((1 : ℝ≥0∞) / 3) 2 lam =
        ((extCellsList rows).toFinset.filter (fun b ↦ extHMinusBool 1 3 2 rows b = true)).card := by
    intro lam rows hw rfl
    simpa using hMinus_div_ofRowLens_eq (r := 1) (s := 3) (c := 2) (by decide) hw
  have hp0 : ∀ {lam rows hw}, lam = ofRowLens rows hw →
      divCParts 2 lam =
        ((extCellsList rows).toFinset.filter (fun b ↦ extHPlusBool 0 1 2 rows b = true)).card := by
    intro lam rows hw rfl
    rw [← hPlus_zero_eq_divCParts]
    simpa using hPlus_div_ofRowLens_eq (r := 0) (s := 1) (c := 2) Nat.one_pos hw
  have hv4 : hPlus 4 2 extPart61 = 2 ∧ hPlus 4 2 extPart43 = 1 ∧ hPlus 4 2 extPart4111 = 1 ∧
      hPlus 4 2 extPart2221 = 0 ∧ hPlus 4 2 extPart211111 = 0 :=
    ⟨by rw [hp4 extPart61_def]; decide, by rw [hp4 extPart43_def]; decide,
     by rw [hp4 extPart4111_def]; decide, by rw [hp4 extPart2221_def]; decide,
     by rw [hp4 extPart211111_def]; decide⟩
  have hv3 : hPlus 3 2 extPart61 = 2 ∧ hPlus 3 2 extPart43 = 1 ∧ hPlus 3 2 extPart4111 = 1 ∧
      hPlus 3 2 extPart2221 = 0 ∧ hPlus 3 2 extPart211111 = 0 :=
    ⟨by rw [hp3 extPart61_def]; decide, by rw [hp3 extPart43_def]; decide,
     by rw [hp3 extPart4111_def]; decide, by rw [hp3 extPart2221_def]; decide,
     by rw [hp3 extPart211111_def]; decide⟩
  have hvm3 : hMinus 3 2 extPart61 = 1 ∧ hMinus 3 2 extPart43 = 2 ∧
      hMinus 3 2 extPart4111 = 1 ∧ hMinus 3 2 extPart2221 = 0 ∧
      hMinus 3 2 extPart211111 = 0 :=
    ⟨by rw [hm3 extPart61_def]; decide, by rw [hm3 extPart43_def]; decide,
     by rw [hm3 extPart4111_def]; decide, by rw [hm3 extPart2221_def]; decide,
     by rw [hm3 extPart211111_def]; decide⟩
  have hv1 : hPlus 1 2 extPart61 = 1 ∧ hPlus 1 2 extPart43 = 2 ∧ hPlus 1 2 extPart4111 = 1 ∧
      hPlus 1 2 extPart2221 = 0 ∧ hPlus 1 2 extPart211111 = 0 :=
    ⟨by rw [hp1 extPart61_def]; decide, by rw [hp1 extPart43_def]; decide,
     by rw [hp1 extPart4111_def]; decide, by rw [hp1 extPart2221_def]; decide,
     by rw [hp1 extPart211111_def]; decide⟩
  have hvm1 : hMinus 1 2 extPart61 = 0 ∧ hMinus 1 2 extPart43 = 0 ∧
      hMinus 1 2 extPart4111 = 1 ∧ hMinus 1 2 extPart2221 = 2 ∧
      hMinus 1 2 extPart211111 = 1 :=
    ⟨by rw [hm1 extPart61_def]; decide, by rw [hm1 extPart43_def]; decide,
     by rw [hm1 extPart4111_def]; decide, by rw [hm1 extPart2221_def]; decide,
     by rw [hm1 extPart211111_def]; decide⟩
  have hv13 : hPlus ((1 : ℝ≥0∞) / 3) 2 extPart61 = 0 ∧
      hPlus ((1 : ℝ≥0∞) / 3) 2 extPart43 = 0 ∧ hPlus ((1 : ℝ≥0∞) / 3) 2 extPart4111 = 1 ∧
      hPlus ((1 : ℝ≥0∞) / 3) 2 extPart2221 = 2 ∧ hPlus ((1 : ℝ≥0∞) / 3) 2 extPart211111 = 1 :=
    ⟨by rw [hp13 extPart61_def]; decide, by rw [hp13 extPart43_def]; decide,
     by rw [hp13 extPart4111_def]; decide, by rw [hp13 extPart2221_def]; decide,
     by rw [hp13 extPart211111_def]; decide⟩
  have hvm13 : hMinus ((1 : ℝ≥0∞) / 3) 2 extPart61 = 0 ∧
      hMinus ((1 : ℝ≥0∞) / 3) 2 extPart43 = 0 ∧ hMinus ((1 : ℝ≥0∞) / 3) 2 extPart4111 = 1 ∧
      hMinus ((1 : ℝ≥0∞) / 3) 2 extPart2221 = 1 ∧ hMinus ((1 : ℝ≥0∞) / 3) 2 extPart211111 = 2 :=
    ⟨by rw [hm13 extPart61_def]; decide, by rw [hm13 extPart43_def]; decide,
     by rw [hm13 extPart4111_def]; decide, by rw [hm13 extPart2221_def]; decide,
     by rw [hm13 extPart211111_def]; decide⟩
  have hvd : divCParts 2 extPart61 = 0 ∧ divCParts 2 extPart43 = 0 ∧
      divCParts 2 extPart4111 = 1 ∧ divCParts 2 extPart2221 = 1 ∧
      divCParts 2 extPart211111 = 2 :=
    ⟨by rw [hp0 extPart61_def]; decide, by rw [hp0 extPart43_def]; decide,
     by rw [hp0 extPart4111_def]; decide, by rw [hp0 extPart2221_def]; decide,
     by rw [hp0 extPart211111_def]; decide⟩
  have h4eq3 : ∀ lam ∈ parCoreFinset 2 extMu 7, hPlus 4 2 lam = hPlus 3 2 lam := by
    intro lam hlam
    rw [parCoreFinset_two_extMu_seven] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨h4eq3, hv4, hvm3, hv1, hvm1, hv13, hvm13, hvd⟩

/-- On $\mathrm{Par}^2_{(2,1)}(7)$, `hPlus 4 2` equals `hPlus 3 2` (`L2533`). -/
theorem extEx_hPlus_four_eq_three :
    ∀ lam ∈ parCoreFinset 2 extMu 7, hPlus 4 2 lam = hPlus 3 2 lam :=
  extEx_values_and_distribution.1

/-- Distribution identities at slopes `4`, `3`, and `0` (`L2533`, `L2537`, `L2539`). -/
theorem extEx_distribution_four_three {S : Type*} [CommSemiring S] (t : S) :
    (∑ lam ∈ parCoreFinset 2 extMu 7, t ^ hPlus 4 2 lam =
        ∑ lam ∈ parCoreFinset 2 extMu 7, t ^ divCParts 2 lam) ∧
      (∑ lam ∈ parCoreFinset 2 extMu 7, t ^ hPlus 3 2 lam =
        ∑ lam ∈ parCoreFinset 2 extMu 7, t ^ hMinus 3 2 lam) := by
  classical
  obtain ⟨h4eq3, hv4, hvm3, _, _, _, _, hvd⟩ := extEx_values_and_distribution
  have hsum_fn : ∀ g : YoungDiagram → ℕ,
      ∑ lam ∈ parCoreFinset 2 extMu 7, t ^ g lam =
        t ^ g extPart61 + t ^ g extPart43 + t ^ g extPart4111 +
          t ^ g extPart2221 + t ^ g extPart211111 := by
    intro g
    rw [show parCoreFinset 2 extMu 7 =
        {extPart61, extPart43, extPart4111, extPart2221, extPart211111} from
      Finset.ext fun ξ ↦ by simpa using parCoreFinset_two_extMu_seven ξ]
    have hnd : ∀ {w₁ w₂ : List ℕ} {hw₁ : w₁.SortedGE} {hw₂ : w₂.SortedGE} (y : ℕ),
        w₁.getD y 0 ≠ w₂.getD y 0 → ofRowLens w₁ hw₁ ≠ ofRowLens w₂ hw₂ := by
      intro w₁ w₂ hw₁ hw₂ y hne h
      have := congrArg (fun ξ : YoungDiagram ↦ ξ.rowLen y) h
      rw [rowLen_ofRowLens_eq_ext, rowLen_ofRowLens_eq_ext, extRowF, extRowF] at this
      exact hne this
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]
    · ring
    · rw [extPart2221_def, extPart211111_def]
      exact fun h ↦ hnd 2 (by decide) (Finset.mem_singleton.mp h)
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rw [extPart4111_def, extPart2221_def, extPart211111_def] at h
      rcases h with h | h <;> exact hnd 0 (by decide) h
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rw [extPart43_def, extPart4111_def, extPart2221_def, extPart211111_def] at h
      rcases h with h | h | h
      · exact hnd 1 (by decide) h
      · exact hnd 0 (by decide) h
      · exact hnd 0 (by decide) h
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rw [extPart61_def, extPart43_def, extPart4111_def, extPart2221_def, extPart211111_def] at h
      rcases h with h | h | h | h <;> exact hnd 0 (by decide) h
  constructor
  · rw [hsum_fn (hPlus 4 2), hsum_fn (divCParts 2),
      hv4.1, hv4.2.1, hv4.2.2.1, hv4.2.2.2.1, hv4.2.2.2.2,
      hvd.1, hvd.2.1, hvd.2.2.1, hvd.2.2.2.1, hvd.2.2.2.2]
    ring
  · have hsum43 : ∑ lam ∈ parCoreFinset 2 extMu 7, t ^ hPlus 3 2 lam =
        ∑ lam ∈ parCoreFinset 2 extMu 7, t ^ hPlus 4 2 lam :=
      Finset.sum_congr rfl fun lam hlam ↦ congrArg (t ^ ·) (h4eq3 lam hlam).symm
    rw [hsum43, hsum_fn (hPlus 4 2), hsum_fn (hMinus 3 2),
      hv4.1, hv4.2.1, hv4.2.2.1, hv4.2.2.2.1, hv4.2.2.2.2,
      hvm3.1, hvm3.2.1, hvm3.2.2.1, hvm3.2.2.2.1, hvm3.2.2.2.2]
    ring

end Papers.arxiv_2208_09310
end
