module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro,
   "Resolution of Yan's conjecture on entropy of graphs", arXiv:2205.03357,
   https://arxiv.org/abs/2205.03357. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03357.SmallSizeC1
public import Papers.arxiv_2205_03357.SmallSizeCGe2

import Mathlib.Tactic.Linarith

/-!
# Extremal Graphs for Shifted Degree Entropy (`thr:main_extr_h_c`) and Table 1 Constructors

Unconditional proof of Theorem `thr:main_extr_h_c` (`shiftedDegreeLogSum 1` for all `m` and
`shiftedDegreeLogSum c` for all `2 ≤ c` and `m < n`), together with structural decompositions,
connectedness, edge counts, descending degree lists, threshold-graph property, and minimum
entropy evaluations for the canonical Table 1 graphs (`yanExtremalStarGraph`, `yanExtremalK3Graph`,
`yanExtremalDiamondGraph`, `yanExtremalK4Graph`) in `namespace Papers.arxiv_2205_03357`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2205_03357

universe u v

section MinDegreeHelpers

private lemma exists_minNonzeroDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : 0 < #G.edgeFinset) :
    ∃ v : V, 0 < G.degree v ∧ (∀ w : V, 0 < G.degree w → G.degree v ≤ G.degree w) ∧
      (G.degree v + 1).choose 2 ≤ #G.edgeFinset := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  induction e using Sym2.ind with | _ a b =>
  let S : Finset V := Finset.univ.filter fun w ↦ 0 < G.degree w
  have hS : S.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ((G.mem_edgeFinset).mp he).degree_pos_left⟩⟩
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S (fun w ↦ G.degree w) hS
  rw [Finset.mem_filter] at hvS
  have hmin : ∀ w : V, 0 < G.degree w → G.degree v ≤ G.degree w :=
    fun w hw ↦ hvmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
  exact ⟨v, hvS.2, hmin, choose_add_one_le_card_edgeFinset_of_minNonzeroDegree hmin⟩

private lemma two_mul_choose_add_one {b : ℕ} (hb : 1 ≤ b) :
    2 * (b + 1).choose 2 = b * (b - 1) + 2 * b := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (b + 1) b,
    Nat.mul_div_cancel' (Nat.even_mul_succ_self b).two_dvd,
    ← show b - 1 + 2 = b + 1 by omega, Nat.mul_add]
  ring

private lemma seven_le_sub_of_eleven_le_of_choose {m b : ℕ} (hm : 11 ≤ m) (hb : 1 ≤ b)
    (hch : (b + 1).choose 2 ≤ m) : 7 ≤ m - b := by
  by_cases hb4 : b ≤ 4
  · omega
  · have hprod : 5 * 4 ≤ b * (b - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2c := two_mul_choose_add_one hb; omega

private lemma four_le_sub_of_seven_le_of_choose {m b : ℕ} (hm : 7 ≤ m) (hb : 1 ≤ b)
    (hch : (b + 1).choose 2 ≤ m) : 4 ≤ m - b := by
  by_cases hb3 : b ≤ 3
  · omega
  · have hprod : 4 * 3 ≤ b * (b - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2c := two_mul_choose_add_one hb; omega

end MinDegreeHelpers

section MainTheoremC1

variable {V : Type*}

private lemma c1_all_aux :
    ∀ m : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      #H.edgeFinset = m → shiftedDegreeLogSum 1 H ≤ extremalH1Val m ∧
        (shiftedDegreeLogSum 1 H = extremalH1Val m ↔ IsExtremalC1 m H) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih_rec =>
    intro W _ H _ hcard; classical
    by_cases hm10 : m ≤ 10
    · have hle := shiftedDegreeLogSum_one_le_extremalH1Val_of_le_ten (G := H) (hcard.symm ▸ hm10)
      have heq :=
        shiftedDegreeLogSum_one_eq_extremalH1Val_iff_of_le_ten (G := H) (hcard.symm ▸ hm10)
      rw [hcard] at hle heq; exact ⟨hle, heq⟩
    · have hm11 : 11 ≤ m := by omega
      obtain ⟨v, hv_pos, _, hch⟩ := exists_minNonzeroDegree (G := H) (by rw [hcard]; omega)
      rw [hcard] at hch; let b : ℕ := H.degree v
      have hmb7 : 7 ≤ m - b := seven_le_sub_of_eleven_le_of_choose hm11 hv_pos hch
      let H' : SimpleGraph W := H.deleteIncidenceSet v
      have hcard' : #H'.edgeFinset = m - b := by rw [H.card_edgeFinset_deleteIncidenceSet v, hcard]
      have ih := ih_rec (m - b) (by omega) H' hcard'
      rcases Nat.eq_or_lt_of_le (show 1 ≤ b from hv_pos) with hb1 | hb2
      · have hb1' : H.degree v = 1 := hb1.symm
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
        have hmb_k : k + 1 - b = k := by change k + 1 - H.degree v = k; rw [hb1']; omega
        rw [hmb_k, extremalH1Val_def, isExtremalC1_iff_of_pos (by omega)] at ih
        simp only [show k ≠ 3 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega, ↓reduceIte] at ih
        have hstep := shiftedDegreeLogSum_one_le_star_of_degree_one_step hcard hb1'
          ih.1 (fun _ _ h ↦ ih.2.mp h)
        rw [extremalH1Val_def, isExtremalC1_iff_of_pos (by omega)]
        simp only [show k + 1 ≠ 3 by omega, show k + 1 ≠ 5 by omega,
          show k + 1 ≠ 6 by omega, ↓reduceIte]
        exact hstep
      · have hlhs := shiftedDegreeLogSum_sub_deleteIncidenceSet_le_lhsBound H le_rfl hv_pos
        rw [hcard] at hlhs
        have hlt := lhsBound_lt_rhsBound (b := b) (m := m) (c := 1) hb2 hch (Or.inl ⟨rfl, by omega⟩)
        have hsub := extremalH1Val_sub_eq (m := m) (b := b)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [rhsBound_def] at hlt; rw [deltaShiftedMulLog_def, sub_self] at hsub
        have hstrict : shiftedDegreeLogSum 1 H < extremalH1Val m := by linarith [ih.1]
        exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne,
          fun hExt ↦ absurd (isExtremalC1_shiftedDegreeLogSum_one_eq hExt) hstrict.ne⟩⟩

/-- Every finite simple graph `G` satisfies
`shiftedDegreeLogSum 1 G ≤ extremalH1Val #G.edgeFinset` (`Theorem thr:main_extr_h_c`, `c = 1`). -/
theorem shiftedDegreeLogSum_one_le_extremalH1Val [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : shiftedDegreeLogSum 1 G ≤ extremalH1Val #G.edgeFinset :=
  (c1_all_aux #G.edgeFinset G rfl).1

/-- A finite simple graph `G` achieves `shiftedDegreeLogSum 1 G = extremalH1Val #G.edgeFinset`
if and only if `IsExtremalC1 #G.edgeFinset G` (`Theorem thr:main_extr_h_c`, `c = 1`). -/
theorem shiftedDegreeLogSum_one_eq_extremalH1Val_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    shiftedDegreeLogSum 1 G = extremalH1Val #G.edgeFinset ↔ IsExtremalC1 #G.edgeFinset G :=
  (c1_all_aux #G.edgeFinset G rfl).2

private lemma exists_isExtremalC1_witness (m : ℕ) :
    ∃ (k : ℕ) (E : SimpleGraph (Fin k)), IsExtremalC1 m E := by
  by_cases hm3 : m = 3
  · subst hm3; exact ⟨3, ⊤, isExtremalC1_top_fin_three⟩
  · by_cases hm6 : m = 6
    · subst hm6; exact ⟨4, ⊤, isExtremalC1_top_fin_four⟩
    · exact ⟨m + 1, starGraph (0 : Fin (m + 1)), isExtremalC1_starGraph hm3 hm6⟩

/-- Among all finite simple graphs with `m` edges, `G` maximizes `shiftedDegreeLogSum 1` if and
only if `IsExtremalC1 m G` (`Theorem thr:main_extr_h_c`, `c = 1`). -/
theorem maximizes_shiftedDegreeLogSum_one_iff_isExtremalC1 {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : #G.edgeFinset = m) :
    (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      #H.edgeFinset = m → shiftedDegreeLogSum 1 H ≤ shiftedDegreeLogSum 1 G) ↔
      IsExtremalC1 m G := by
  constructor
  · intro hmax; obtain ⟨k, E, hE⟩ := exists_isExtremalC1_witness m; classical
    let EU : SimpleGraph (ULift.{v} (Fin k)) := E.comap Equiv.ulift
    have eIso : EU ≃g E := { toEquiv := Equiv.ulift, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have hEU : IsExtremalC1 m EU := (iso_isExtremalC1_iff eIso m).mpr hE
    have hle := hmax EU (isExtremalC1_card_edgeFinset_eq hEU)
    rw [isExtremalC1_shiftedDegreeLogSum_one_eq hEU] at hle
    have hupper := shiftedDegreeLogSum_one_le_extremalH1Val G
    have heq := shiftedDegreeLogSum_one_eq_extremalH1Val_iff G
    rw [hm] at hupper heq; exact heq.mp (le_antisymm hupper hle)
  · intro hExt W _ H _ hH; rw [isExtremalC1_shiftedDegreeLogSum_one_eq hExt]
    have hupper := shiftedDegreeLogSum_one_le_extremalH1Val H; rwa [hH] at hupper

end MainTheoremC1

section MainTheoremCGe2

variable {V : Type*}

private lemma cge2_all_aux {c : ℝ} (hc : 2 ≤ c) (n : ℕ) :
    ∀ m : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → #H.edgeFinset = m → m < n →
        shiftedDegreeLogSum c H ≤ extremalHCVal c n m ∧
          (shiftedDegreeLogSum c H = extremalHCVal c n m ↔ IsExtremalCGe2 n m H) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih_rec =>
    intro W _ H _ hWn hcard hmn; classical
    by_cases hm6 : m ≤ 6
    · exact ⟨shiftedDegreeLogSum_le_extremalHCVal_of_le_six hc hWn hcard hm6 hmn,
        shiftedDegreeLogSum_eq_extremalHCVal_iff_of_le_six hc hWn hcard hm6 hmn⟩
    · have hm7 : 7 ≤ m := by omega
      have hc1 : 1 ≤ c := by linarith
      obtain ⟨v, hv_pos, _, hch⟩ := exists_minNonzeroDegree (G := H) (by rw [hcard]; omega)
      rw [hcard] at hch; let b : ℕ := H.degree v
      have hmb4 : 4 ≤ m - b := four_le_sub_of_seven_le_of_choose hm7 hv_pos hch
      let H' : SimpleGraph W := H.deleteIncidenceSet v
      have hcard' : #H'.edgeFinset = m - b := by rw [H.card_edgeFinset_deleteIncidenceSet v, hcard]
      have ih := ih_rec (m - b) (by omega) H' hWn hcard' (by omega)
      rcases Nat.eq_or_lt_of_le (show 1 ≤ b from hv_pos) with hb1 | hb2
      · have hb1' : H.degree v = 1 := hb1.symm
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
        have hmb_k : k + 1 - b = k := by change k + 1 - H.degree v = k; rw [hb1']; omega
        rw [hmb_k, extremalHCVal_def, isExtremalCGe2_def] at ih
        simp only [show k ≠ 3 by omega, ↓reduceIte] at ih; rw [← hWn] at ih
        have hstep := shiftedDegreeLogSum_le_star_of_degree_one_step hc1 (k := k)
          (hWn ▸ hmn) hcard hb1' ih.1 fun _ heq' ↦
            iso_induce_support_of_sum_bot (support_eq_univ_starGraph (m := k) (by omega))
              (ih.2.mp heq')
        rw [hWn] at hstep; rw [extremalHCVal_def, isExtremalCGe2_def]
        simp only [show k + 1 ≠ 3 by omega, ↓reduceIte]; exact hstep
      · have hlhs := shiftedDegreeLogSum_sub_deleteIncidenceSet_le_lhsBound H hc1 hv_pos
        rw [hcard] at hlhs
        have hlt := lhsBound_lt_rhsBound (b := b) (m := m) (c := c) hb2 hch (Or.inr ⟨hc, by omega⟩)
        have hsub := extremalHCVal_sub_eq c (n := n) (m := m) (b := b)
          (by omega) (by omega) (by omega) hmn
        rw [rhsBound_def] at hlt; rw [deltaShiftedMulLog_def, sub_self] at hsub
        have hstrict : shiftedDegreeLogSum c H < extremalHCVal c n m := by linarith [ih.1]
        exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne,
          fun hExt ↦ absurd (isExtremalCGe2_shiftedDegreeLogSum_eq hExt c) hstrict.ne⟩⟩

/-- For `2 ≤ c`, any `n`-vertex `m`-edge finite simple graph with `m < n` satisfies
`shiftedDegreeLogSum c G ≤ extremalHCVal c n m` (`Theorem thr:main_extr_h_c`, `c ≥ 2`). -/
theorem shiftedDegreeLogSum_le_extremalHCVal [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : ℝ} (hc : 2 ≤ c) {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (hmn : m < n) : shiftedDegreeLogSum c G ≤ extremalHCVal c n m :=
  (cge2_all_aux hc n m G hn hm hmn).1

/-- For `2 ≤ c`, an `n`-vertex `m`-edge finite simple graph with `m < n` achieves
`shiftedDegreeLogSum c G = extremalHCVal c n m` if and only if `IsExtremalCGe2 n m G`
(`Theorem thr:main_extr_h_c`, `c ≥ 2`). -/
theorem shiftedDegreeLogSum_eq_extremalHCVal_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : ℝ} (hc : 2 ≤ c) {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (hmn : m < n) :
    shiftedDegreeLogSum c G = extremalHCVal c n m ↔ IsExtremalCGe2 n m G :=
  (cge2_all_aux hc n m G hn hm hmn).2

private lemma exists_isExtremalCGe2_witness (n m : ℕ) (hmn : m < n) :
    ∃ E : SimpleGraph (Fin n), IsExtremalCGe2 n m E := by
  by_cases hm3 : m = 3
  · subst hm3
    have hc : Fintype.card (Fin 3 ⊕ Fin (n - 3)) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    let e := Fintype.equivFinOfCardEq hc
    refine ⟨((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n - 3)))).comap e.symm, ?_⟩
    rw [isExtremalCGe2_def]; simp only [↓reduceIte]
    exact ⟨{ toEquiv := e.symm, map_rel_iff' := fun {_ _} ↦ Iff.rfl }⟩
  · have hc : Fintype.card (Fin (m + 1) ⊕ Fin (n - (m + 1))) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    let e := Fintype.equivFinOfCardEq hc
    refine ⟨(starGraph (0 : Fin (m + 1)) ⊕g (⊥ : SimpleGraph (Fin (n - (m + 1))))).comap e.symm, ?_⟩
    rw [isExtremalCGe2_def]; simp only [hm3, ↓reduceIte]
    exact ⟨{ toEquiv := e.symm, map_rel_iff' := fun {_ _} ↦ Iff.rfl }⟩

/-- Among all `n`-vertex `m`-edge finite simple graphs (`m < n`), `G` maximizes
`shiftedDegreeLogSum c` (`2 ≤ c`) if and only if `IsExtremalCGe2 n m G`
(`Theorem thr:main_extr_h_c`, `c ≥ 2`). -/
theorem maximizes_shiftedDegreeLogSum_iff_isExtremalCGe2 {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 2 ≤ c) {n m : ℕ}
    (hn : Fintype.card V = n) (hm : #G.edgeFinset = m) (hmn : m < n) :
    (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → #H.edgeFinset = m →
        shiftedDegreeLogSum c H ≤ shiftedDegreeLogSum c G) ↔
      IsExtremalCGe2 n m G := by
  constructor
  · intro hmax; obtain ⟨E, hE⟩ := exists_isExtremalCGe2_witness n m hmn; classical
    let EU : SimpleGraph (ULift.{v} (Fin n)) := E.comap Equiv.ulift
    have eIso : EU ≃g E := { toEquiv := Equiv.ulift, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have hEU : IsExtremalCGe2 n m EU := (iso_isExtremalCGe2_iff eIso n m).mpr hE
    have hle := hmax EU (by simp)
      (isExtremalCGe2_card_edgeFinset_eq hEU)
    rw [isExtremalCGe2_shiftedDegreeLogSum_eq hEU c] at hle
    have hupper := shiftedDegreeLogSum_le_extremalHCVal hc hn hm hmn
    exact (shiftedDegreeLogSum_eq_extremalHCVal_iff hc hn hm hmn).mp (le_antisymm hupper hle)
  · intro hExt W _ H _ hWn hHm; rw [isExtremalCGe2_shiftedDegreeLogSum_eq hExt c]
    exact shiftedDegreeLogSum_le_extremalHCVal hc hWn hHm hmn

end MainTheoremCGe2

section Table1Properties

variable {V : Type*}

/-- For `1 ≤ n` and `n ≤ m`, `extremalEntropyVal n m` uses `m - n + 1` in place of
`m - (n - 1)`. -/
theorem extremalEntropyVal_eq_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    extremalEntropyVal n m =
      Real.log (2 * m) -
        (shiftedMulLog 0 ((n - 1 : ℕ) : ℝ) + extremalH1Val (m - n + 1)) / (2 * m) := by
  rw [extremalEntropyVal_def, show m - (n - 1) = m - n + 1 by omega]

private def finEquivUnitSum (n k r : ℕ) (h : 1 + (k + r) = n) :
    Fin n ≃ Unit ⊕ (Fin k ⊕ Fin r) where
  toFun x := if h0 : x.val = 0 then .inl () else if hk : x.val < 1 + k then
    .inr (.inl ⟨x.val - 1, by omega⟩) else .inr (.inr ⟨x.val - (1 + k), by omega⟩)
  invFun
    | .inl () => ⟨0, by omega⟩
    | .inr (.inl i) => ⟨1 + i.val, by omega⟩
    | .inr (.inr j) => ⟨1 + k + j.val, by omega⟩
  left_inv x := by
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
    · by_cases hk : x.val < 1 + k <;> simp only [h0, hk, ↓reduceDIte] <;>
        exact Fin.ext (by dsimp; omega)
  right_inv
    | .inl () => by simp
    | .inr (.inl i) => by simp [show 1 + i.val < 1 + k by omega]
    | .inr (.inr j) => by simp [show ¬ 1 + k + j.val < 1 + k by omega]

private def finJoinSumBotIso {n k r : ℕ} (h : 1 + (k + r) = n)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (h0 : ∀ x y : Fin n, x.val = 0 ∨ y.val = 0 → (G.Adj x y ↔ x ≠ y))
    (hk : ∀ i j : Fin k, G.Adj ⟨1 + i.val, by omega⟩ ⟨1 + j.val, by omega⟩ ↔ H.Adj i j)
    (h_out : ∀ x y : Fin n, x.val ≠ 0 → y.val ≠ 0 →
      ¬ (x.val < 1 + k ∧ y.val < 1 + k) → ¬ G.Adj x y) :
    G ≃g (⊤ : SimpleGraph Unit).join (H ⊕g (⊥ : SimpleGraph (Fin r))) :=
  Iso.symm
    { toEquiv := (finEquivUnitSum n k r h).symm
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨⟩ | (i | j) <;> rcases b with ⟨⟩ | (i' | j') <;>
          simp only [Equiv.coe_fn_symm_mk, finEquivUnitSum, join_adj_inl, join_adj_inr,
            join_adj_inl_inr, join_adj_inr_inl, top_adj, sum_adj,
            bot_adj, ne_eq, not_true_eq_false]
        · simp
        · simpa using (h0 ⟨0, by omega⟩ ⟨1 + i'.val, by omega⟩ (Or.inl rfl)).mpr
            (Fin.ne_of_val_ne (by dsimp; omega))
        · simpa using (h0 ⟨0, by omega⟩ ⟨1 + k + j'.val, by omega⟩ (Or.inl rfl)).mpr
            (Fin.ne_of_val_ne (by dsimp; omega))
        · simpa using (h0 ⟨1 + i.val, by omega⟩ ⟨0, by omega⟩ (Or.inr rfl)).mpr
            (Fin.ne_of_val_ne (by dsimp; omega))
        · simpa using hk i i'
        · simpa using h_out ⟨1 + i.val, by omega⟩ ⟨1 + k + j'.val, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        · simpa using (h0 ⟨1 + k + j.val, by omega⟩ ⟨0, by omega⟩ (Or.inr rfl)).mpr
            (Fin.ne_of_val_ne (by dsimp; omega))
        · simpa using h_out ⟨1 + k + j.val, by omega⟩ ⟨1 + i'.val, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        · simpa using h_out ⟨1 + k + j.val, by omega⟩ ⟨1 + k + j'.val, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) }

/-- Canonical join-sum decomposition of `yanExtremalStarGraph`. -/
def yanExtremalStarGraphIso (n m : ℕ) (hn : n - 1 ≤ m) (hm : m + 3 ≤ 2 * n) :
    yanExtremalStarGraph n m ≃g
      (⊤ : SimpleGraph Unit).join (starGraph (0 : Fin (m - (n - 1) + 1)) ⊕g
        (⊥ : SimpleGraph (Fin (2 * n - m - 3)))) := by
  refine finJoinSumBotIso (by omega) (yanExtremalStarGraph n m)
    (starGraph (0 : Fin (m - (n - 1) + 1))) ?_ ?_ ?_
  · intro x y hxy; rw [yanExtremalStarGraph_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases hxy with h0 | h0 <;> simp [h0]⟩⟩
  · intro i j; rw [yanExtremalStarGraph_adj, starGraph_adj]
    constructor
    · rintro ⟨hne, hcond⟩
      refine ⟨fun h ↦ hne (Fin.ext (by subst h; rfl)), ?_⟩
      rcases hcond with h | h | ⟨hi, _, _⟩ | ⟨hj, _, _⟩
      · simp at h
      · simp at h
      · have hi' : 1 + i.val = 1 := hi
        exact Or.inl (Fin.ext (by rw [Fin.val_zero]; omega))
      · have hj' : 1 + j.val = 1 := hj
        exact Or.inr (Fin.ext (by rw [Fin.val_zero]; omega))
    · rintro ⟨hne, hi0 | hj0⟩
      · have hi0' : i.val = 0 := congrArg Fin.val hi0
        have hj0' : j.val ≠ 0 := fun h ↦ hne (Fin.ext (hi0'.trans h.symm))
        have hjlt := j.isLt
        refine ⟨Fin.ne_of_val_ne (show 1 + i.val ≠ 1 + j.val by omega),
          Or.inr (Or.inr (Or.inl ⟨by simp [hi0'], by simp; omega, by simp; omega⟩))⟩
      · have hj0' : j.val = 0 := congrArg Fin.val hj0
        have hi0' : i.val ≠ 0 := fun h ↦ hne (Fin.ext (h.trans hj0'.symm))
        have hilt := i.isLt
        refine ⟨Fin.ne_of_val_ne (show 1 + i.val ≠ 1 + j.val by omega),
          Or.inr (Or.inr (Or.inr ⟨by simp [hj0'], by simp; omega, by simp; omega⟩))⟩
  · intro x y hx hy _ hadj
    rw [yanExtremalStarGraph_adj] at hadj
    rcases hadj.2 with h | h | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Canonical join-sum decomposition of `yanExtremalK3Graph`. -/
def yanExtremalK3GraphIso (n : ℕ) (hn : 5 ≤ n) :
    yanExtremalK3Graph n ≃g
      (⊤ : SimpleGraph Unit).join ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n -
        4)))) := by
  refine finJoinSumBotIso (by omega) (yanExtremalK3Graph n) (⊤ : SimpleGraph (Fin 3)) ?_ ?_ ?_
  · intro x y hxy; rw [yanExtremalK3Graph_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases hxy with h0 | h0 <;> simp [h0]⟩⟩
  · intro i j; rw [yanExtremalK3Graph_adj, top_adj]
    refine ⟨fun h h' ↦ h.1 (Fin.ext (by subst h'; rfl)), fun h ↦ ⟨fun h' ↦ h (Fin.ext ?_), ?_⟩⟩
    · have := congrArg Fin.val h'; dsimp at this; omega
    · exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
  · intro x y hx hy _ hadj
    rw [yanExtremalK3Graph_adj] at hadj; rcases hadj.2 with h | h | ⟨_, _, _, _⟩ <;> omega

/-- Canonical join-sum decomposition of `yanExtremalK4Graph`. -/
def yanExtremalK4GraphIso (n : ℕ) (hn : 8 ≤ n) :
    yanExtremalK4Graph n ≃g
      (⊤ : SimpleGraph Unit).join ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊥ : SimpleGraph (Fin (n -
        5)))) := by
  refine finJoinSumBotIso (by omega) (yanExtremalK4Graph n) (⊤ : SimpleGraph (Fin 4)) ?_ ?_ ?_
  · intro x y hxy; rw [yanExtremalK4Graph_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases hxy with h0 | h0 <;> simp [h0]⟩⟩
  · intro i j; rw [yanExtremalK4Graph_adj, top_adj]
    refine ⟨fun h h' ↦ h.1 (Fin.ext (by subst h'; rfl)), fun h ↦ ⟨fun h' ↦ h (Fin.ext ?_), ?_⟩⟩
    · have := congrArg Fin.val h'; dsimp at this; omega
    · exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
  · intro x y hx hy _ hadj
    rw [yanExtremalK4Graph_adj] at hadj; rcases hadj.2 with h | h | ⟨_, _, _, _⟩ <;> omega

/-- Canonical join-sum decomposition of `yanExtremalDiamondGraph`. -/
def yanExtremalDiamondGraphIso (n : ℕ) (hn : 7 ≤ n) :
    yanExtremalDiamondGraph n ≃g
      (⊤ : SimpleGraph Unit).join (diamondGraph ⊕g (⊥ : SimpleGraph (Fin (n - 5)))) := by
  refine finJoinSumBotIso (by omega) (yanExtremalDiamondGraph n) diamondGraph ?_ ?_ ?_
  · intro x y hxy; rw [yanExtremalDiamondGraph_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases hxy with h0 | h0 <;> simp [h0]⟩⟩
  · intro i j; rw [yanExtremalDiamondGraph_adj, diamondGraph_adj]
    constructor
    · rintro ⟨hne, hcond⟩
      refine ⟨fun h ↦ hne (Fin.ext (by subst h; rfl)), ?_⟩
      rcases hcond with h | h | ⟨_, _, _, _, hnot⟩
      · simp at h
      · simp at h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp at hnot
    · rintro ⟨hne, hnot⟩
      refine ⟨fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
        Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩)⟩
      rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · exact hnot (Or.inl ⟨Fin.ext (by dsimp at hi; omega), Fin.ext (by dsimp at hj; omega)⟩)
      · exact hnot (Or.inr ⟨Fin.ext (by dsimp at hi; omega), Fin.ext (by dsimp at hj; omega)⟩)
  · intro x y hx hy _ hadj
    rw [yanExtremalDiamondGraph_adj] at hadj; rcases hadj.2 with h | h | ⟨_, _, _, _, _⟩ <;> omega

lemma degreeList_congr_dec [Fintype V] (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @degreeList V G _ d₁ = @degreeList V G _ d₂ := by
  simp only [degreeList_def]
  congr 1; exact Multiset.map_congr rfl fun v _ ↦ congr_arg (@degree V G v) (Subsingleton.elim _ _)

lemma degreeLogSum_congr_dec [Fintype V] (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @degreeLogSum V G _ d₁ = @degreeLogSum V G _ d₂ := by
  simp only [degreeLogSum_def, shiftedDegreeLogSum_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [congr_arg (@degree V G v) (Subsingleton.elim _ _)]

lemma degreeList_eq_of_perm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List ℕ) (hs : List.Pairwise (· ≥ ·) l)
    (hperm : (l : Multiset ℕ) = Finset.univ.val.map fun v ↦ G.degree v) : degreeList G = l := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1) ?_ hs ?_
  · rw [degreeList_def]; exact Multiset.pairwise_sort _ _
  · rw [← Multiset.coe_eq_coe, coe_degreeList, hperm]

lemma degreeList_sum_bot [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    degreeList (G ⊕g (⊥ : SimpleGraph (Fin r))) = degreeList G ++ List.replicate r 0 := by
  have hdisj : Disjoint (Finset.univ.map Function.Embedding.inl : Finset (V ⊕ Fin r))
      (Finset.univ.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2; exact Sum.inr_ne_inl h
  have huniv : (Finset.univ : Finset (V ⊕ Fin r)) =
      (Finset.univ.map Function.Embedding.inl).disjUnion
        (Finset.univ.map Function.Embedding.inr) hdisj := by
    ext x; rcases x with v | j <;> simp
  have hval : (Finset.univ : Finset (V ⊕ Fin r)).val =
      (Finset.univ : Finset V).val.map Sum.inl +
        (Finset.univ : Finset (Fin r)).val.map Sum.inr := by
    rw [huniv, Finset.disjUnion_val, Finset.map_val, Finset.map_val]; rfl
  have hdeg_inr : ∀ j : Fin r, (G ⊕g (⊥ : SimpleGraph (Fin r))).degree (.inr j) = 0 := by
    intro j; rw [degree_eq_zero]; rintro (v | j') h <;> simp at h
  have hperm : ((degreeList G ++ List.replicate r 0 : List ℕ) : Multiset ℕ) =
      (Finset.univ : Finset (V ⊕ Fin r)).val.map
        fun x ↦ (G ⊕g (⊥ : SimpleGraph (Fin r))).degree x := by
    rw [← Multiset.coe_add, coe_degreeList, hval, Multiset.map_add, Multiset.map_map,
      Multiset.map_map]
    congr 1
    · exact Multiset.map_congr rfl fun v _ ↦ (degree_sum_inl v).symm
    · have hconst :
          (Finset.univ : Finset (Fin r)).val.map (fun _ ↦ 0) = Multiset.replicate r 0 := by
        rw [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
      rw [Multiset.coe_replicate, ← hconst]
      exact Multiset.map_congr rfl fun j _ ↦ (hdeg_inr j).symm
  have hpair : List.Pairwise (· ≥ ·) (degreeList G ++ List.replicate r 0) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, fun _ _ _ hb ↦ by rw [(List.mem_replicate.mp hb).2]; exact Nat.zero_le _⟩
    · rw [degreeList_def]; exact Multiset.pairwise_sort _ _
    · rw [List.pairwise_replicate]; exact Or.inr le_rfl
  exact degreeList_eq_of_perm _ _ hpair hperm

lemma degreeList_starGraph_of_zero {k : ℕ} (hk : k = 0) :
    degreeList (starGraph (0 : Fin (k + 1))) = [0] := by
  subst hk
  have hdeg : (starGraph (0 : Fin 1)).degree 0 = 0 := by
    rw [degree_starGraph_center, Fintype.card_fin]
  have hperm : (([0] : List ℕ) : Multiset ℕ) =
      (Finset.univ : Finset (Fin 1)).val.map fun v ↦ (starGraph (0 : Fin 1)).degree v := by
    have hu : (Finset.univ : Finset (Fin 1)) = {0} := by ext x; fin_cases x; simp
    rw [hu, Finset.singleton_val, Multiset.map_singleton, hdeg]; rfl
  exact degreeList_eq_of_perm (starGraph (0 : Fin 1)) [0] (by simp) hperm

lemma degreeList_starGraph_pos {a : ℕ} (ha : 1 ≤ a) :
    degreeList (starGraph (0 : Fin (a + 1))) = a :: List.replicate a 1 := by
  have hu : (Finset.univ : Finset (Fin (a + 1))).val =
      0 ::ₘ (Finset.univ.erase (0 : Fin (a + 1))).val := by
    have h1 := Finset.insert_val_of_notMem (Finset.notMem_erase (0 : Fin (a + 1)) Finset.univ)
    rw [Finset.insert_erase (Finset.mem_univ _)] at h1; exact h1
  have hperm : ((a :: List.replicate a 1 : List ℕ) : Multiset ℕ) =
      (Finset.univ : Finset (Fin (a + 1))).val.map
        fun v ↦ (starGraph (0 : Fin (a + 1))).degree v := by
    rw [hu, Multiset.map_cons, degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel]
    change a ::ₘ ((List.replicate a 1 : List ℕ) : Multiset ℕ) = _; congr 1
    have hmap : (Finset.univ.erase (0 : Fin (a + 1))).val.map
        (fun v ↦ (starGraph (0 : Fin (a + 1))).degree v) =
        (Finset.univ.erase (0 : Fin (a + 1))).val.map (fun _ ↦ 1) :=
      Multiset.map_congr rfl fun v hv ↦
        degree_starGraph_of_ne_center (Finset.mem_erase.mp (Finset.mem_val.mp hv)).1
    rw [hmap, Multiset.map_const', Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Multiset.coe_replicate]
  have hpair : List.Pairwise (· ≥ ·) (a :: List.replicate a 1) := by
    rw [List.pairwise_cons]; refine ⟨fun b hb ↦ ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
    rw [(List.mem_replicate.mp hb).2]; exact ha
  exact degreeList_eq_of_perm (starGraph (0 : Fin (a + 1))) _ hpair hperm

lemma degreeList_top_fin (k : ℕ) :
    degreeList (⊤ : SimpleGraph (Fin k)) = List.replicate k (k - 1) := by
  have hdeg : ∀ v : Fin k, (⊤ : SimpleGraph (Fin k)).degree v = k - 1 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
      Fintype.card_fin, Finset.card_singleton]
  have hperm : ((List.replicate k (k - 1) : List ℕ) : Multiset ℕ) =
      (Finset.univ : Finset (Fin k)).val.map fun v ↦ (⊤ : SimpleGraph (Fin k)).degree v := by
    simp_rw [hdeg]; rw [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Multiset.coe_replicate]
  exact degreeList_eq_of_perm (⊤ : SimpleGraph (Fin k)) _
    (List.pairwise_replicate.mpr (Or.inr le_rfl)) hperm

lemma degreeList_diamondGraph : degreeList diamondGraph = [3, 3, 2, 2] := by
  have hu : (Finset.univ : Finset (Fin 4)).val = {0, 1, 2, 3} := by
    have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by ext x; fin_cases x <;> simp
    rw [h]; rfl
  have hd : ∀ (v : Fin 4) (S : Finset (Fin 4)),
      diamondGraph.neighborFinset v = S → diamondGraph.degree v = #S := fun v S h ↦ by
    rw [← card_neighborFinset_eq_degree, h]
  have h0 := hd 0 {1, 2} (by ext x; fin_cases x <;> simp [mem_neighborFinset, diamondGraph_adj])
  have h1 := hd 1 {0, 2, 3} (by ext x; fin_cases x <;> simp [mem_neighborFinset, diamondGraph_adj])
  have h2 := hd 2 {0, 1, 3} (by ext x; fin_cases x <;> simp [mem_neighborFinset, diamondGraph_adj])
  have h3 := hd 3 {1, 2} (by ext x; fin_cases x <;> simp [mem_neighborFinset, diamondGraph_adj])
  have hperm : (([3, 3, 2, 2] : List ℕ) : Multiset ℕ) =
      (Finset.univ : Finset (Fin 4)).val.map fun v ↦ diamondGraph.degree v := by
    rw [hu]; simp only [Multiset.insert_eq_cons, Multiset.map_cons, h0, h1, h2]
    exact Multiset.coe_eq_coe.mpr (by decide)
  exact degreeList_eq_of_perm diamondGraph [3, 3, 2, 2] (by decide) hperm

lemma card_edgeFinset_of_iso_join_sum_bot {n k r : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    (e : G ≃g (⊤ : SimpleGraph Unit).join (H ⊕g (⊥ : SimpleGraph (Fin r)))) :
    #G.edgeFinset = #H.edgeFinset + (k + r) := by
  classical
  rw [e.card_edgeFinset_eq, card_edgeFinset_join_top_unit, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]; congr 1
  rw [← card_edgeSet,
    Fintype.card_congr (edgeSetSumEquiv (G := H) (H := (⊥ : SimpleGraph (Fin r)))),
    Fintype.card_sum, card_edgeSet, card_edgeSet, edgeFinset_bot, Finset.card_empty, add_zero]

lemma degreeList_of_iso_join_sum_bot {n k r : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    (e : G ≃g (⊤ : SimpleGraph Unit).join (H ⊕g (⊥ : SimpleGraph (Fin r)))) :
    degreeList G = (k + r) :: (degreeList H ++ List.replicate r 0).map (· + 1) := by
  classical
  rw [iso_degreeList_eq e, degreeList_join_top_unit, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  congr 2
  rw [degreeList_congr_dec _ _ (TauCeti.instDecidableRelSumAdj H _), degreeList_sum_bot H r]

lemma firstDegreeEntropy_of_iso_join_sum_bot {n m k r : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    (e : G ≃g (⊤ : SimpleGraph Unit).join (H ⊕g (⊥ : SimpleGraph (Fin r)))) (hkr : k + r = n - 1)
    (hm : #G.edgeFinset = m) (hm_pos : 0 < m)
    (hH : shiftedDegreeLogSum 1 H = extremalH1Val (m - (n - 1))) :
    firstDegreeEntropy G = extremalEntropyVal n m := by
  classical
  have hmG : 0 < #G.edgeFinset := hm.symm ▸ hm_pos
  rw [firstDegreeEntropy_eq_log_sub G hmG, hm, extremalEntropyVal_def]
  rw [iso_degreeLogSum_eq e, degreeLogSum_def, shiftedDegreeLogSum_join_top_unit, zero_add,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hkr, shiftedDegreeLogSum_sum_bot,
    Fintype.card_fin, shiftedMulLog_one_zero, mul_zero, add_zero, hH]

/-- `yanExtremalStarGraph n m` is connected. -/
theorem connected_yanExtremalStarGraph (n m : ℕ) (hn : n - 1 ≤ m) (hm : m + 3 ≤ 2 * n) :
    (yanExtremalStarGraph n m).Connected :=
  (yanExtremalStarGraphIso n m hn hm).connected_iff.mpr (connected_join_top_unit _)

/-- `yanExtremalStarGraph n m` has `m` edges. -/
theorem card_edgeFinset_yanExtremalStarGraph (n m : ℕ) (hn : n - 1 ≤ m) (hm : m + 3 ≤ 2 * n) :
    #(yanExtremalStarGraph n m).edgeFinset = m := by
  rw [card_edgeFinset_of_iso_join_sum_bot (yanExtremalStarGraphIso n m hn hm),
    SimpleGraph.card_edgeFinset_starGraph (0 : Fin (m - (n - 1) + 1)), Fintype.card_fin]
  omega

/-- Descending degree list of `yanExtremalStarGraph n m`. -/
theorem degreeList_yanExtremalStarGraph (n m : ℕ) (hn : n - 1 ≤ m) (hm : m + 3 ≤ 2 * n) :
    degreeList (yanExtremalStarGraph n m) =
      if m = n - 1 then (n - 1) :: List.replicate (n - 1) 1
      else (n - 1) :: (m - n + 2) :: List.replicate (m - n + 1) 2 ++
        List.replicate (2 * n - m - 3) 1 := by
  rw [degreeList_of_iso_join_sum_bot (yanExtremalStarGraphIso n m hn hm),
    show m - (n - 1) + 1 + (2 * n - m - 3) = n - 1 by omega]
  by_cases htree : m = n - 1
  · subst htree; simp only [↓reduceIte]
    rw [degreeList_starGraph_of_zero (show n - 1 - (n - 1) = 0 by omega)]
    simp only [List.singleton_append, List.map_cons, List.map_replicate, zero_add]
    rw [show 2 * n - (n - 1) - 3 = n - 2 by omega]
    congr 1; rw [← List.replicate_succ, show n - 2 + 1 = n - 1 by omega]
  · simp only [htree, ↓reduceIte]; have ha : 1 ≤ m - (n - 1) := by omega
    rw [degreeList_starGraph_pos ha, List.cons_append, List.map_cons, List.map_append,
      List.map_replicate, List.map_replicate, show m - (n - 1) + 1 = m - n + 2 by omega,
      show m - (n - 1) = m - n + 1 by omega]; rfl

/-- For `m ∉ {n + 2, n + 5}`, `yanExtremalStarGraph n m` satisfies
`IsExtremalEntropyDegreeList`. -/
theorem isExtremalEntropyDegreeList_yanExtremalStarGraph (n m : ℕ) (hn : n - 1 ≤ m)
    (hm : m + 3 ≤ 2 * n) (hm2 : m ≠ n + 2) (hm5 : m ≠ n + 5) :
    IsExtremalEntropyDegreeList n m (degreeList (yanExtremalStarGraph n m)) := by
  rw [degreeList_yanExtremalStarGraph n m hn hm, isExtremalEntropyDegreeList_def]
  by_cases htree : m = n - 1
  · simp [htree]
  · by_cases hm4 : m = n + 4
    · subst hm4
      simp only [show n + 4 ≠ n - 1 by omega, show n + 4 ≠ n + 2 by omega, ↓reduceIte]
      right; rw [show n + 4 - n + 2 = 6 by omega, show n + 4 - n + 1 = 5 by omega,
        show 2 * n - (n + 4) - 3 = n - 7 by omega]
    · simp [htree, hm2, hm4, hm5]

/-- For `m ∉ {n + 2, n + 5}`, `yanExtremalStarGraph n m` attains `extremalEntropyVal n m`. -/
theorem firstDegreeEntropy_yanExtremalStarGraph (n m : ℕ) (hn : n - 1 ≤ m)
    (hm : m + 3 ≤ 2 * n) (hm2 : m ≠ n + 2) (hm5 : m ≠ n + 5) :
    firstDegreeEntropy (yanExtremalStarGraph n m) = extremalEntropyVal n m :=
  firstDegreeEntropy_of_iso_join_sum_bot (yanExtremalStarGraphIso n m hn hm)
    (by omega) (card_edgeFinset_yanExtremalStarGraph n m hn hm) (by omega)
    (isExtremalC1_shiftedDegreeLogSum_one_eq (isExtremalC1_starGraph (by omega) (by omega)))

/-- `yanExtremalK3Graph n` is connected (`5 ≤ n`). -/
theorem connected_yanExtremalK3Graph (n : ℕ) (hn : 5 ≤ n) : (yanExtremalK3Graph n).Connected :=
  (yanExtremalK3GraphIso n hn).connected_iff.mpr (connected_join_top_unit _)

/-- `yanExtremalK3Graph n` has `n + 2` edges (`5 ≤ n`). -/
theorem card_edgeFinset_yanExtremalK3Graph (n : ℕ) (hn : 5 ≤ n) :
    #(yanExtremalK3Graph n).edgeFinset = n + 2 := by
  rw [card_edgeFinset_of_iso_join_sum_bot (yanExtremalK3GraphIso n hn),
    card_edgeFinset_top_fin_three]; omega

/-- Descending degree list of `yanExtremalK3Graph n` (`5 ≤ n`). -/
theorem degreeList_yanExtremalK3Graph (n : ℕ) (hn : 5 ≤ n) :
    degreeList (yanExtremalK3Graph n) =
      (n - 1) :: List.replicate 3 3 ++ List.replicate (n - 4) 1 := by
  rw [degreeList_of_iso_join_sum_bot (yanExtremalK3GraphIso n hn),
    degreeList_top_fin 3, show 3 + (n - 4) = n - 1 by omega]; simp [List.replicate_succ]

/-- `yanExtremalK3Graph n` satisfies `IsExtremalEntropyDegreeList n (n + 2)` (`5 ≤ n`). -/
theorem isExtremalEntropyDegreeList_yanExtremalK3Graph (n : ℕ) (hn : 5 ≤ n) :
    IsExtremalEntropyDegreeList n (n + 2) (degreeList (yanExtremalK3Graph n)) := by
  rw [degreeList_yanExtremalK3Graph n hn, isExtremalEntropyDegreeList_def]
  simp [show n + 2 ≠ n - 1 by omega]

/-- `yanExtremalK3Graph n` attains `extremalEntropyVal n (n + 2)` (`5 ≤ n`). -/
theorem firstDegreeEntropy_yanExtremalK3Graph (n : ℕ) (hn : 5 ≤ n) :
    firstDegreeEntropy (yanExtremalK3Graph n) = extremalEntropyVal n (n + 2) :=
  firstDegreeEntropy_of_iso_join_sum_bot (yanExtremalK3GraphIso n hn) (by omega)
    (card_edgeFinset_yanExtremalK3Graph n hn) (by omega)
    (by rw [show n + 2 - (n - 1) = 3 by omega]
        exact isExtremalC1_shiftedDegreeLogSum_one_eq isExtremalC1_top_fin_three)

/-- `yanExtremalDiamondGraph n` is connected (`7 ≤ n`). -/
theorem connected_yanExtremalDiamondGraph (n : ℕ) (hn : 7 ≤ n) :
    (yanExtremalDiamondGraph n).Connected :=
  (yanExtremalDiamondGraphIso n hn).connected_iff.mpr (connected_join_top_unit _)

/-- `yanExtremalDiamondGraph n` has `n + 4` edges (`7 ≤ n`). -/
theorem card_edgeFinset_yanExtremalDiamondGraph (n : ℕ) (hn : 7 ≤ n) :
    #(yanExtremalDiamondGraph n).edgeFinset = n + 4 := by
  rw [card_edgeFinset_of_iso_join_sum_bot (yanExtremalDiamondGraphIso n hn),
    card_edgeFinset_diamondGraph]; omega

/-- Descending degree list of `yanExtremalDiamondGraph n` (`7 ≤ n`). -/
theorem degreeList_yanExtremalDiamondGraph (n : ℕ) (hn : 7 ≤ n) :
    degreeList (yanExtremalDiamondGraph n) =
      (n - 1) :: 4 :: 4 :: 3 :: 3 :: List.replicate (n - 5) 1 := by
  rw [degreeList_of_iso_join_sum_bot (yanExtremalDiamondGraphIso n hn),
    degreeList_diamondGraph, show 4 + (n - 5) = n - 1 by omega]; simp

/-- `yanExtremalDiamondGraph n` satisfies `IsExtremalEntropyDegreeList n (n + 4)` (`7 ≤ n`). -/
theorem isExtremalEntropyDegreeList_yanExtremalDiamondGraph (n : ℕ) (hn : 7 ≤ n) :
    IsExtremalEntropyDegreeList n (n + 4) (degreeList (yanExtremalDiamondGraph n)) := by
  rw [degreeList_yanExtremalDiamondGraph n hn, isExtremalEntropyDegreeList_def]
  simp [show n + 4 ≠ n - 1 by omega]

/-- `yanExtremalDiamondGraph n` attains `extremalEntropyVal n (n + 4)` (`7 ≤ n`). -/
theorem firstDegreeEntropy_yanExtremalDiamondGraph (n : ℕ) (hn : 7 ≤ n) :
    firstDegreeEntropy (yanExtremalDiamondGraph n) = extremalEntropyVal n (n + 4) :=
  firstDegreeEntropy_of_iso_join_sum_bot (yanExtremalDiamondGraphIso n hn)
    (by omega) (card_edgeFinset_yanExtremalDiamondGraph n hn) (by omega)
    (by rw [show n + 4 - (n - 1) = 5 by omega]
        exact isExtremalC1_shiftedDegreeLogSum_one_eq isExtremalC1_diamondGraph)

/-- `yanExtremalK4Graph n` is connected (`8 ≤ n`). -/
theorem connected_yanExtremalK4Graph (n : ℕ) (hn : 8 ≤ n) : (yanExtremalK4Graph n).Connected :=
  (yanExtremalK4GraphIso n hn).connected_iff.mpr (connected_join_top_unit _)

/-- `yanExtremalK4Graph n` has `n + 5` edges (`8 ≤ n`). -/
theorem card_edgeFinset_yanExtremalK4Graph (n : ℕ) (hn : 8 ≤ n) :
    #(yanExtremalK4Graph n).edgeFinset = n + 5 := by
  rw [card_edgeFinset_of_iso_join_sum_bot (yanExtremalK4GraphIso n hn),
    card_edgeFinset_top_fin_four]; omega

/-- Descending degree list of `yanExtremalK4Graph n` (`8 ≤ n`). -/
theorem degreeList_yanExtremalK4Graph (n : ℕ) (hn : 8 ≤ n) :
    degreeList (yanExtremalK4Graph n) =
      (n - 1) :: List.replicate 4 4 ++ List.replicate (n - 5) 1 := by
  rw [degreeList_of_iso_join_sum_bot (yanExtremalK4GraphIso n hn),
    degreeList_top_fin 4, show 4 + (n - 5) = n - 1 by omega]; simp [List.replicate_succ]

/-- `yanExtremalK4Graph n` satisfies `IsExtremalEntropyDegreeList n (n + 5)` (`8 ≤ n`). -/
theorem isExtremalEntropyDegreeList_yanExtremalK4Graph (n : ℕ) (hn : 8 ≤ n) :
    IsExtremalEntropyDegreeList n (n + 5) (degreeList (yanExtremalK4Graph n)) := by
  rw [degreeList_yanExtremalK4Graph n hn, isExtremalEntropyDegreeList_def]
  simp [show n + 5 ≠ n - 1 by omega]

/-- `yanExtremalK4Graph n` attains `extremalEntropyVal n (n + 5)` (`8 ≤ n`). -/
theorem firstDegreeEntropy_yanExtremalK4Graph (n : ℕ) (hn : 8 ≤ n) :
    firstDegreeEntropy (yanExtremalK4Graph n) = extremalEntropyVal n (n + 5) :=
  firstDegreeEntropy_of_iso_join_sum_bot (yanExtremalK4GraphIso n hn) (by omega)
    (card_edgeFinset_yanExtremalK4Graph n hn) (by omega)
    (by rw [show n + 5 - (n - 1) = 6 by omega]
        exact isExtremalC1_shiftedDegreeLogSum_one_eq isExtremalC1_top_fin_four)

end Table1Properties

end Papers.arxiv_2205_03357
