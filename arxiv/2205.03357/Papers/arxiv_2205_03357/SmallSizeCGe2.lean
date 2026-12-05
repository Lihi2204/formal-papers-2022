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

public import Papers.arxiv_2205_03357.SmallSizeHelpers

import Mathlib.Tactic.Linarith

/-!
# Small-Size Base Cases for `c ≥ 2` (`m ≤ 6`)

Unconditional formalization of Lemma `lem:cge2_basecases` (`shiftedDegreeLogSum c` for `2 ≤ c`,
`m ≤ 6`, `m < n`) and the `m = 3` runner-up bound away from `K_3 ⊕g ⊥` in
`namespace Papers.arxiv_2205_03357`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2205_03357

universe u v

section SmallSizeCGe2

variable {V : Type*}

private lemma cge2_le_iff_of_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} {n m : ℕ} (hstrict : shiftedDegreeLogSum c G < extremalHCVal c n m) :
    shiftedDegreeLogSum c G ≤ extremalHCVal c n m ∧
      (shiftedDegreeLogSum c G = extremalHCVal c n m ↔ IsExtremalCGe2 n m G) :=
  ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne,
    fun hIso ↦ absurd (isExtremalCGe2_shiftedDegreeLogSum_eq hIso c) hstrict.ne⟩⟩

private lemma cge2_m0_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : Fintype.card V = n) (hcard : #G.edgeFinset = 0) (h0n : 0 < n) (c : ℝ) :
    shiftedDegreeLogSum c G = extremalHCVal c n 0 ∧ IsExtremalCGe2 n 0 G := by
  classical
  have hbot : G = ⊥ := by rw [← G.edgeFinset_eq_empty]; exact Finset.card_eq_zero.mp hcard
  have hbot_star : starGraph (0 : Fin 1) = (⊥ : SimpleGraph (Fin 1)) := by
    ext x y; simp [Subsingleton.elim x y]
  have hcs : Fintype.card (Fin 1 ⊕ Fin (n - 1)) = Fintype.card V := by
    rw [hn, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  let eIso : G ≃g starGraph (0 : Fin 1) ⊕g (⊥ : SimpleGraph (Fin (n - 1))) :=
    { toEquiv := (Fintype.equivFin V).trans (Fintype.equivFinOfCardEq hcs).symm
      map_rel_iff' := fun {a b} ↦ by rw [hbot, hbot_star, TauCeti.SimpleGraph.sum_bot_bot]; simp }
  have hExt : IsExtremalCGe2 n 0 G := by
    rw [isExtremalCGe2_def]; simp only [OfNat.zero_ne_ofNat, ↓reduceIte]; exact ⟨eIso⟩
  exact ⟨isExtremalCGe2_shiftedDegreeLogSum_eq hExt c, hExt⟩

private lemma cge2_m1_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : Fintype.card V = n) (hcard : #G.edgeFinset = 1) (c : ℝ) :
    shiftedDegreeLogSum c G = extremalHCVal c n 1 ∧ IsExtremalCGe2 n 1 G := by
  obtain ⟨e_sup⟩ := exists_iso_starGraph_two_of_card_edgeFinset_one hcard
  obtain ⟨e⟩ := exists_iso_sum_bot_of_card_verts_ge ⟨e_sup⟩; rw [hn, Fintype.card_fin] at e
  have hExt : IsExtremalCGe2 n 1 G := by
    rw [isExtremalCGe2_def]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact ⟨e⟩
  exact ⟨isExtremalCGe2_shiftedDegreeLogSum_eq hExt c, hExt⟩

private lemma cge2_m2_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : Fintype.card V = n) (hcard : #G.edgeFinset = 2)
    (h2n : 2 < n) :
    shiftedDegreeLogSum c G ≤ extremalHCVal c n 2 ∧
      (shiftedDegreeLogSum c G = extremalHCVal c n 2 ↔ IsExtremalCGe2 n 2 G) := by
  classical
  obtain ⟨v, _, hlt2, _, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hcard]; omega) 2 (by rw [hcard]; decide)
  have hb1 : G.degree v = 1 := by omega
  have hcard' : #(G.deleteIncidenceSet v).edgeFinset = 1 := by
    rw [G.card_edgeFinset_deleteIncidenceSet v, hcard, hb1]
  obtain ⟨hval1, _⟩ := cge2_m1_eq hn hcard' c
  rw [extremalHCVal_def] at hval1
  simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_one, one_mul] at hval1; rw [← hn] at hval1
  have hstep := shiftedDegreeLogSum_le_star_of_degree_one_step hc (k := 1) (hn ▸ h2n) hcard hb1
    (by norm_num [-shiftedMulLog_zero_right]; exact hval1.le)
    (fun _ _ ↦ exists_iso_starGraph_two_of_card_edgeFinset_one hcard')
  rw [hn] at hstep; rw [extremalHCVal_def, isExtremalCGe2_def]
  norm_num [-shiftedMulLog_zero_right] at hstep ⊢; exact hstep

/-- Runner-up bound for `1 ≤ c` and `m = 3`: any `3`-edge graph on `n > 3` vertices not isomorphic
to `K₃ ⊕g ⊥` satisfies
`shiftedDegreeLogSum c G ≤ shiftedDegreeLogSum c (starGraph (0 : Fin 4) ⊕g ⊥)`,
with equality iff `G ≃g starGraph (0 : Fin 4) ⊕g ⊥`. -/
theorem shiftedDegreeLogSum_le_star_three_sum_bot_of_not_iso [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 1 ≤ c) {n : ℕ}
    (hn : Fintype.card V = n) (hcard : #G.edgeFinset = 3) (h3n : 3 < n)
    (hnot : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n - 3))))) :
    shiftedDegreeLogSum c G ≤
        shiftedDegreeLogSum c (starGraph (0 : Fin 4) ⊕g (⊥ : SimpleGraph (Fin (n - 4)))) ∧
      (shiftedDegreeLogSum c G =
        shiftedDegreeLogSum c (starGraph (0 : Fin 4) ⊕g (⊥ : SimpleGraph (Fin (n - 4)))) ↔
          Nonempty (G ≃g starGraph (0 : Fin 4) ⊕g (⊥ : SimpleGraph (Fin (n - 4))))) := by
  classical
  have hnot_sup : ¬ Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 3))) := fun hiso ↦ by
    obtain ⟨e⟩ := exists_iso_sum_bot_of_card_verts_ge hiso
    rw [hn, Fintype.card_fin] at e; exact hnot ⟨e⟩
  obtain ⟨v, _, hlt3, hv_min, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hcard]; omega) 3 (by rw [hcard]; decide)
  have hb1 : G.degree v = 1 := by
    by_contra hne; exact hnot_sup (iso_top_of_min_degree_complete (k := 3) (by omega)
      (by rw [hcard]; decide) (fun w hw ↦ by have := hv_min w hw; omega))
  have hcard' : #(G.deleteIncidenceSet v).edgeFinset = 2 := by
    rw [G.card_edgeFinset_deleteIncidenceSet v, hcard, hb1]
  have hm2 := cge2_m2_le hc hn hcard' (by omega)
  rw [extremalHCVal_def, isExtremalCGe2_def] at hm2
  simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat] at hm2; rw [← hn] at hm2
  have hstep := shiftedDegreeLogSum_le_star_of_degree_one_step hc (k := 2) (hn ▸ h3n) hcard hb1
    (by norm_num [-shiftedMulLog_zero_right]; exact hm2.1)
    fun _ heq' ↦ iso_induce_support_of_sum_bot (support_eq_univ_starGraph (m := 2) (by omega))
      (hm2.2.mp (by norm_num [-shiftedMulLog_zero_right] at heq' ⊢; exact heq'))
  rw [shiftedDegreeLogSum_sum_bot, shiftedDegreeLogSum_starGraph, Fintype.card_fin]
  norm_num [-shiftedMulLog_zero_right] at hstep ⊢; rw [hn] at hstep; exact hstep

private lemma cast_sub_eq_add {n a d : ℕ} (h : a + d ≤ n) :
    ((n - a : ℕ) : ℝ) = ((n - (a + d) : ℕ) : ℝ) + (d : ℝ) := by
  rw [Nat.cast_sub (by omega : a ≤ n), Nat.cast_sub h]; push_cast; ring

private lemma cge2_m3_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : Fintype.card V = n) (hcard : #G.edgeFinset = 3)
    (h3n : 3 < n) :
    shiftedDegreeLogSum c G ≤ extremalHCVal c n 3 ∧
      (shiftedDegreeLogSum c G = extremalHCVal c n 3 ↔ IsExtremalCGe2 n 3 G) := by
  rw [extremalHCVal_def, isExtremalCGe2_def]; simp only [↓reduceIte]
  by_cases htop : Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n - 3))))
  · obtain ⟨e⟩ := htop
    have hval : shiftedDegreeLogSum c G = 3 * shiftedMulLog c 2 +
        ((n - 3 : ℕ) : ℝ) * shiftedMulLog c 0 := by
      rw [iso_shiftedDegreeLogSum_eq e c, shiftedDegreeLogSum_sum_bot,
        shiftedDegreeLogSum_top_fin_three, Fintype.card_fin]
    exact ⟨hval.le, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ hval⟩⟩
  · obtain ⟨hle, _⟩ := shiftedDegreeLogSum_le_star_three_sum_bot_of_not_iso hc hn hcard h3n htop
    rw [shiftedDegreeLogSum_sum_bot, shiftedDegreeLogSum_starGraph, Fintype.card_fin] at hle
    have hdelta := deltaShiftedMulLog_three_add_one_lt_two_mul_two hc
    simp only [deltaShiftedMulLog_def] at hdelta
    have hn_cast := cast_sub_eq_add (n := n) (a := 3) (d := 1) h3n
    norm_num [-shiftedMulLog_zero_right] at hn_cast
    have hstrict : shiftedDegreeLogSum c G < 3 * shiftedMulLog c 2 +
        ((n - 3 : ℕ) : ℝ) * shiftedMulLog c 0 := by
      rw [hn_cast]; norm_num [-shiftedMulLog_zero_right] at hdelta hle ⊢; linarith
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne, fun h ↦ (htop h).elim⟩⟩

private lemma cge2_lhs_gap_of_b2 {c : ℝ} (hc : 2 ≤ c) {n m : ℕ} (hm4 : 4 ≤ m)
    (hm3 : m ≠ 3) (hm5 : m - 2 ≠ 3) (hmn : m < n) :
    extremalHCVal c n (m - 2) + lhsBound m 2 c < extremalHCVal c n m := by
  have h3 : (2 + 1).choose 2 = 3 := by decide
  have hlt := lhsBound_lt_rhsBound (b := 2) (m := m) (c := c)
    le_rfl (by omega) (Or.inr ⟨hc, hm4⟩)
  have hsub := extremalHCVal_sub_eq c hm3 hm5 (by omega) hmn
  rw [rhsBound_def] at hlt
  rw [deltaShiftedMulLog_def, sub_self] at hsub
  norm_num [-shiftedMulLog_zero_right] at hlt hsub; linarith

private lemma cge2_m4_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} (hc : 2 ≤ c) {n : ℕ} (hn : Fintype.card V = n) (hcard : #G.edgeFinset = 4)
    (h4n : 4 < n) :
    shiftedDegreeLogSum c G ≤ extremalHCVal c n 4 ∧
      (shiftedDegreeLogSum c G = extremalHCVal c n 4 ↔ IsExtremalCGe2 n 4 G) := by
  classical
  have hc1 : 1 ≤ c := by linarith
  obtain ⟨v, hv_pos, hlt3, _, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hcard]; omega) 3 (by rw [hcard]; decide)
  let G' := G.deleteIncidenceSet v
  rcases Nat.eq_or_lt_of_le (show 1 ≤ G.degree v from hv_pos) with hb1 | hb_gt1
  · have hb1' : G.degree v = 1 := hb1.symm
    have hcard' : #G'.edgeFinset = 3 := by rw [G.card_edgeFinset_deleteIncidenceSet v, hcard, hb1']
    by_cases htop : Nonempty (G' ≃g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n - 3))))
    · have hpaw := paw_upper_bound_of_delete_leaf_top3 (G := G) hc1 hb1'
        (iso_induce_support_of_sum_bot support_eq_univ_top_fin_three htop)
      have hdelta := two_mul_delta_two_lt_delta_add_one hc (m := 4) le_rfl
      simp only [deltaShiftedMulLog_def] at hdelta
      have hn_cast := cast_sub_eq_add (n := n) (a := 4) (d := 1) h4n
      norm_num [-shiftedMulLog_zero_right] at hn_cast
      rw [hn, hn_cast] at hpaw; norm_num [-shiftedMulLog_zero_right] at hdelta
      exact cge2_le_iff_of_lt (by
        rw [extremalHCVal_def]; simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]; linarith)
    · obtain ⟨hle', heq'⟩ := shiftedDegreeLogSum_le_star_three_sum_bot_of_not_iso hc1 hn hcard'
        (by omega) htop
      rw [shiftedDegreeLogSum_sum_bot, shiftedDegreeLogSum_starGraph, Fintype.card_fin] at hle' heq'
      rw [← hn] at hle' heq'
      have hstep := shiftedDegreeLogSum_le_star_of_degree_one_step hc1 (k := 3) (hn ▸ h4n) hcard
        hb1' (by norm_num [-shiftedMulLog_zero_right]; exact hle') fun _ h ↦
          iso_induce_support_of_sum_bot (support_eq_univ_starGraph (m := 3) (by omega))
            (heq'.mp (by norm_num [-shiftedMulLog_zero_right] at h ⊢; exact h))
      rw [hn] at hstep; rw [extremalHCVal_def, isExtremalCGe2_def]
      norm_num [-shiftedMulLog_zero_right] at hstep ⊢; exact hstep
  · have hb2 : G.degree v = 2 := by omega
    have hcard' : #G'.edgeFinset = 2 := by rw [G.card_edgeFinset_deleteIncidenceSet v, hcard, hb2]
    have hm2 := cge2_m2_le hc1 hn hcard' (by omega)
    have hlhs := shiftedDegreeLogSum_sub_deleteIncidenceSet_le_lhsBound G hc1 hv_pos
    rw [hcard, hb2] at hlhs
    have hgap := cge2_lhs_gap_of_b2 hc (m := 4) le_rfl (by omega) (by omega) h4n
    norm_num [-shiftedMulLog_zero_right] at hgap hlhs
    exact cge2_le_iff_of_lt (by linarith)

private lemma cge2_m5_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} (hc : 2 ≤ c) {n : ℕ} (hn : Fintype.card V = n) (hcard : #G.edgeFinset = 5)
    (h5n : 5 < n) :
    shiftedDegreeLogSum c G ≤ extremalHCVal c n 5 ∧
      (shiftedDegreeLogSum c G = extremalHCVal c n 5 ↔ IsExtremalCGe2 n 5 G) := by
  classical
  have hc1 : 1 ≤ c := by linarith
  obtain ⟨v, hv_pos, hlt3, hv_min, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hcard]; omega) 3 (by rw [hcard]; decide)
  rcases Nat.eq_or_lt_of_le (show 1 ≤ G.degree v from hv_pos) with hb1 | hb_gt1
  · have hb1' : G.degree v = 1 := hb1.symm
    have hcard' : #(G.deleteIncidenceSet v).edgeFinset = 4 := by
      rw [G.card_edgeFinset_deleteIncidenceSet v, hcard, hb1']
    have hm4 := cge2_m4_le hc hn hcard' (by omega)
    rw [extremalHCVal_def, isExtremalCGe2_def] at hm4
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat] at hm4; rw [← hn] at hm4
    have hstep := shiftedDegreeLogSum_le_star_of_degree_one_step hc1 (k := 4) (hn ▸ h5n) hcard
      hb1' (by norm_num [-shiftedMulLog_zero_right]; exact hm4.1) fun _ h ↦
        iso_induce_support_of_sum_bot (support_eq_univ_starGraph (m := 4) (by omega))
          (hm4.2.mp (by norm_num [-shiftedMulLog_zero_right] at h ⊢; exact h))
    rw [hn] at hstep; rw [extremalHCVal_def, isExtremalCGe2_def]
    norm_num [-shiftedMulLog_zero_right] at hstep ⊢; exact hstep
  · have hmin2 : ∀ w : V, 0 < G.degree w → 2 ≤ G.degree w :=
      fun w hw ↦ by have := hv_min w hw; omega
    rcases m5_min_deg_two_cases hcard hmin2 with ⟨_, hval⟩ | h_diam
    · have hvalc := hval c
      have hdelta := two_mul_delta_two_lt_delta_add_one hc (m := 4) le_rfl
      have hsm := strictMonoOn_deltaShiftedMulLog_nonneg hc1
      have hd23 := hsm (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by norm_num))
        (by norm_num : (2 : ℝ) < 3)
      have hd25 := hsm (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by norm_num))
        (by norm_num : (2 : ℝ) < 5)
      simp only [deltaShiftedMulLog_def] at hdelta hd23 hd25
      have hn_cast := cast_sub_eq_add (n := n) (a := 5) (d := 1) h5n
      norm_num [-shiftedMulLog_zero_right] at hn_cast
      rw [hn, hn_cast] at hvalc
      norm_num [-shiftedMulLog_zero_right] at hdelta hd23 hd25
      exact cge2_le_iff_of_lt (by
        rw [extremalHCVal_def]; simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]; linarith)
    · obtain ⟨e⟩ := h_diam
      have hsup4 : Fintype.card G.support = 4 := by simpa using e.card_eq
      have hval : shiftedDegreeLogSum c G = 2 * shiftedMulLog c 3 +
          2 * shiftedMulLog c 2 + ((n - 4 : ℕ) : ℝ) * shiftedMulLog c 0 := by
        rw [shiftedDegreeLogSum_eq_induce_support_add_bot G c, hsup4, hn,
          iso_shiftedDegreeLogSum_eq e c, shiftedDegreeLogSum_diamondGraph c]
      have hdelta := delta_three_add_three_two_lt_five hc (m := 5) le_rfl
      simp only [deltaShiftedMulLog_def] at hdelta
      have hn_cast := cast_sub_eq_add (n := n) (a := 4) (d := 2) h5n
      norm_num [-shiftedMulLog_zero_right] at hn_cast
      rw [hn_cast] at hval; norm_num [-shiftedMulLog_zero_right] at hdelta
      exact cge2_le_iff_of_lt (by
        rw [extremalHCVal_def]; simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]; linarith)

private lemma cge2_m6_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} (hc : 2 ≤ c) {n : ℕ} (hn : Fintype.card V = n) (hcard : #G.edgeFinset = 6)
    (h6n : 6 < n) :
    shiftedDegreeLogSum c G ≤ extremalHCVal c n 6 ∧
      (shiftedDegreeLogSum c G = extremalHCVal c n 6 ↔ IsExtremalCGe2 n 6 G) := by
  classical
  have hc1 : 1 ≤ c := by linarith
  obtain ⟨v, hv_pos, hlt4, hv_min, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hcard]; omega) 4 (by rw [hcard]; decide)
  rcases (show G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 by omega) with hb1 | hb2 | hb3
  · have hcard' : #(G.deleteIncidenceSet v).edgeFinset = 5 := by
      rw [G.card_edgeFinset_deleteIncidenceSet v, hcard, hb1]
    have hm5 := cge2_m5_le hc hn hcard' (by omega)
    rw [extremalHCVal_def, isExtremalCGe2_def] at hm5
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat] at hm5; rw [← hn] at hm5
    have hstep := shiftedDegreeLogSum_le_star_of_degree_one_step hc1 (k := 5) (hn ▸ h6n) hcard
      hb1 (by norm_num [-shiftedMulLog_zero_right]; exact hm5.1) fun _ h ↦
        iso_induce_support_of_sum_bot (support_eq_univ_starGraph (m := 5) (by omega))
          (hm5.2.mp (by norm_num [-shiftedMulLog_zero_right] at h ⊢; exact h))
    rw [hn] at hstep; rw [extremalHCVal_def, isExtremalCGe2_def]
    norm_num [-shiftedMulLog_zero_right] at hstep ⊢; exact hstep
  · have hcard' : #(G.deleteIncidenceSet v).edgeFinset = 4 := by
      rw [G.card_edgeFinset_deleteIncidenceSet v, hcard, hb2]
    have hm4 := cge2_m4_le hc hn hcard' (by omega)
    have hlhs := shiftedDegreeLogSum_sub_deleteIncidenceSet_le_lhsBound G hc1 hv_pos
    rw [hcard, hb2] at hlhs
    have hgap := cge2_lhs_gap_of_b2 hc (m := 6) (by omega) (by omega) (by omega) h6n
    norm_num [-shiftedMulLog_zero_right] at hgap hlhs
    exact cge2_le_iff_of_lt (by linarith)
  · obtain ⟨e_sup⟩ := iso_top_of_min_degree_complete (k := 4) (by omega) (by rw [hcard]; decide)
      (fun w hw ↦ by have := hv_min w hw; omega)
    have hval : shiftedDegreeLogSum c G = 4 * shiftedMulLog c 3 +
        ((n - 4 : ℕ) : ℝ) * shiftedMulLog c 0 := by
      rw [shiftedDegreeLogSum_eq_induce_support_add_bot G c, Fintype.card_congr e_sup.toEquiv,
        Fintype.card_fin, hn, iso_shiftedDegreeLogSum_eq e_sup c, shiftedDegreeLogSum_top_fin_four]
    have hdelta := three_delta_three_add_two_lt_six hc
    simp only [deltaShiftedMulLog_def] at hdelta
    have hn_cast := cast_sub_eq_add (n := n) (a := 4) (d := 3) h6n
    norm_num [-shiftedMulLog_zero_right] at hn_cast
    rw [hn_cast] at hval; norm_num [-shiftedMulLog_zero_right] at hdelta
    exact cge2_le_iff_of_lt (by
      rw [extremalHCVal_def]; simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]; linarith)

private lemma cge2_of_le_six [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} (hc : 2 ≤ c) {n m : ℕ} (hn : Fintype.card V = n) (hcard : #G.edgeFinset = m)
    (hm : m ≤ 6) (hmn : m < n) :
    shiftedDegreeLogSum c G ≤ extremalHCVal c n m ∧
      (shiftedDegreeLogSum c G = extremalHCVal c n m ↔ IsExtremalCGe2 n m G) := by
  have hc1 : 1 ≤ c := by linarith
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := cge2_m0_eq hn hcard hmn c; exact ⟨h0.1.le, ⟨fun _ ↦ h0.2, fun _ ↦ h0.1⟩⟩
  · have h1 := cge2_m1_eq hn hcard c; exact ⟨h1.1.le, ⟨fun _ ↦ h1.2, fun _ ↦ h1.1⟩⟩
  · exact cge2_m2_le hc1 hn hcard hmn
  · exact cge2_m3_le hc1 hn hcard hmn
  · exact cge2_m4_le hc hn hcard hmn
  · exact cge2_m5_le hc hn hcard hmn
  · exact cge2_m6_le hc hn hcard hmn

/-- Upper bound on `shiftedDegreeLogSum c G` for `2 ≤ c`, `m ≤ 6`, and `m < n`
(`Lemma lem:cge2_basecases`). -/
theorem shiftedDegreeLogSum_le_extremalHCVal_of_le_six [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 2 ≤ c) {n m : ℕ}
    (hn : Fintype.card V = n) (hcard : #G.edgeFinset = m) (hm : m ≤ 6) (hmn : m < n) :
    shiftedDegreeLogSum c G ≤ extremalHCVal c n m := (cge2_of_le_six hc hn hcard hm hmn).1

/-- Equality characterization for `shiftedDegreeLogSum c G = extremalHCVal c n m` when `2 ≤ c`,
`m ≤ 6`, and `m < n` (`Lemma lem:cge2_basecases`). -/
theorem shiftedDegreeLogSum_eq_extremalHCVal_iff_of_le_six [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 2 ≤ c) {n m : ℕ}
    (hn : Fintype.card V = n) (hcard : #G.edgeFinset = m) (hm : m ≤ 6) (hmn : m < n) :
    shiftedDegreeLogSum c G = extremalHCVal c n m ↔ IsExtremalCGe2 n m G :=
  (cge2_of_le_six hc hn hcard hm hmn).2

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
    refine ⟨(starGraph (0 : Fin (m + 1)) ⊕g (⊥ : SimpleGraph (Fin (n - (m + 1))))).comap e.symm,
      ?_⟩
    rw [isExtremalCGe2_def]; simp only [hm3, ↓reduceIte]
    exact ⟨{ toEquiv := e.symm, map_rel_iff' := fun {_ _} ↦ Iff.rfl }⟩

/-- Among all `n`-vertex `m`-edge finite simple graphs with `m ≤ 6` and `m < n`, `G` maximizes
`shiftedDegreeLogSum c` (`2 ≤ c`) iff `IsExtremalCGe2 n m G` (`Lemma lem:cge2_basecases`). -/
theorem maximizes_shiftedDegreeLogSum_iff_isExtremalCGe2_of_le_six {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 2 ≤ c) {n m : ℕ}
    (hn : Fintype.card V = n) (hcard : #G.edgeFinset = m) (hm : m ≤ 6) (hmn : m < n) :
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
    have hupper := shiftedDegreeLogSum_le_extremalHCVal_of_le_six hc hn hcard hm hmn
    exact (shiftedDegreeLogSum_eq_extremalHCVal_iff_of_le_six hc hn hcard hm hmn).mp
      (le_antisymm hupper hle)
  · intro hExt W _ H _ hWn hHm; rw [isExtremalCGe2_shiftedDegreeLogSum_eq hExt c]
    exact shiftedDegreeLogSum_le_extremalHCVal_of_le_six hc hWn hHm hm hmn

end SmallSizeCGe2

end Papers.arxiv_2205_03357
