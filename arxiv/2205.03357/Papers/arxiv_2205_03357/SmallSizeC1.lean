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
# Small-Size Base Cases for `c = 1` (`m ≤ 10`) and Errata Witnesses

Unconditional formalization of Lemma `lem:c=1_basecases` (`shiftedDegreeLogSum 1` for `m ≤ 10`),
runner-up star bounds away from `K_3` and `K_4`, and compiling statement-discrepancy witnesses
at `m = 4` and `m = 5` in `namespace Papers.arxiv_2205_03357`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2205_03357

universe u v

section SmallSizeC1

variable {V : Type*}

private lemma shiftedMulLog_k14_add_lhs_6_2_lt_k16 : shiftedMulLog 1 4 + 4 * shiftedMulLog 1 1 +
    lhsBound 6 2 1 < shiftedMulLog 1 6 + 6 * shiftedMulLog 1 1 := by
  rw [lhsBound_def, deltaShiftedMulLog_def]; simp only [shiftedMulLog_def]
  rw [show ((6 : ℝ) + 2 * (2 - 1) / 2) / 2 + 1 = 9 / 2 by norm_num,
    show ((6 : ℝ) + 2 * (2 - 1) / 2) / 2 - 1 + 1 = 7 / 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  norm_num [Real.log_one, log_four_eq, log_nine_eq]
  have hlt := log_linear_lt (a3 := 21) (a5 := 5) (b2 := 6) (b7 := 14) (h := by norm_num)
  norm_num at hlt; linarith

private lemma c1_star_le_iff_of_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hstrict : shiftedDegreeLogSum 1 G < shiftedMulLog 1 m + (m : ℝ) * shiftedMulLog 1 1) :
    shiftedDegreeLogSum 1 G ≤ shiftedMulLog 1 m + (m : ℝ) * shiftedMulLog 1 1 ∧
      (shiftedDegreeLogSum 1 G = shiftedMulLog 1 m + (m : ℝ) * shiftedMulLog 1 1 ↔
        Nonempty (G.induce G.support ≃g starGraph (0 : Fin (m + 1)))) := by
  refine ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne, fun ⟨e⟩ ↦ ?_⟩⟩
  rw [← shiftedDegreeLogSum_induce_support_one G, iso_shiftedDegreeLogSum_eq e 1,
    shiftedDegreeLogSum_starGraph] at hstrict
  exact absurd rfl hstrict.ne

private lemma c1_le_iff_of_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hstrict : shiftedDegreeLogSum 1 G < extremalH1Val m) :
    shiftedDegreeLogSum 1 G ≤ extremalH1Val m ∧
      (shiftedDegreeLogSum 1 G = extremalH1Val m ↔ IsExtremalC1 m G) :=
  ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne,
    fun hIso ↦ absurd (isExtremalC1_shiftedDegreeLogSum_one_eq hIso) hstrict.ne⟩⟩

private lemma c1_m1_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : #G.edgeFinset = 1) :
    shiftedDegreeLogSum 1 G = 2 * shiftedMulLog 1 1 ∧
      Nonempty (G.induce G.support ≃g starGraph (0 : Fin 2)) := by
  obtain ⟨e⟩ := exists_iso_starGraph_two_of_card_edgeFinset_one hcard
  refine ⟨?_, ⟨e⟩⟩
  rw [← shiftedDegreeLogSum_induce_support_one G, iso_shiftedDegreeLogSum_eq e 1,
    shiftedDegreeLogSum_starGraph]; norm_num; ring

private lemma c1_m2_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : #G.edgeFinset = 2) :
    shiftedDegreeLogSum 1 G ≤ shiftedMulLog 1 2 + (2 : ℝ) * shiftedMulLog 1 1 ∧
      (shiftedDegreeLogSum 1 G = shiftedMulLog 1 2 + (2 : ℝ) * shiftedMulLog 1 1 ↔
        Nonempty (G.induce G.support ≃g starGraph (0 : Fin 3))) := by
  classical
  obtain ⟨v, _, hlt2, _, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hcard]; omega) 2 (by rw [hcard]; decide)
  have hb1 : G.degree v = 1 := by omega
  have hcard' : #(G.deleteIncidenceSet v).edgeFinset = 1 := by
    rw [G.card_edgeFinset_deleteIncidenceSet v, hcard, hb1]
  have hm1 := c1_m1_eq hcard'
  have hstep := shiftedDegreeLogSum_one_le_star_of_degree_one_step (k := 1) hcard hb1
    (by norm_num; linarith [hm1.1]) (fun _ _ _ ↦ hm1.2)
  norm_num at hstep ⊢; exact hstep

/-- Runner-up bound for `c = 1` and `m = 3`: any `3`-edge graph whose non-isolated support is not
isomorphic to `K₃` satisfies
`shiftedDegreeLogSum 1 G ≤ shiftedDegreeLogSum 1 (starGraph (0 : Fin 4))`,
with equality iff `G.induce G.support ≃g starGraph (0 : Fin 4)`. -/
theorem shiftedDegreeLogSum_one_le_star_three_of_not_iso_top [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm : #G.edgeFinset = 3)
    (hnot : ¬ Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 3)))) :
    shiftedDegreeLogSum 1 G ≤ shiftedDegreeLogSum 1 (starGraph (0 : Fin 4)) ∧
      (shiftedDegreeLogSum 1 G = shiftedDegreeLogSum 1 (starGraph (0 : Fin 4)) ↔
        Nonempty (G.induce G.support ≃g starGraph (0 : Fin 4))) := by
  classical
  obtain ⟨v, _, hlt3, hv_min, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hm]; omega) 3 (by rw [hm]; decide)
  have hb1 : G.degree v = 1 := by
    by_contra hne; exact hnot (iso_top_of_min_degree_complete (k := 3) (by omega)
      (by rw [hm]; decide) (fun w hw ↦ by have := hv_min w hw; omega))
  have hcard' : #(G.deleteIncidenceSet v).edgeFinset = 2 := by
    rw [G.card_edgeFinset_deleteIncidenceSet v, hm, hb1]
  have hm2 := c1_m2_le hcard'; rw [shiftedDegreeLogSum_starGraph 1 3]
  have hstep := shiftedDegreeLogSum_one_le_star_of_degree_one_step (k := 2) hm hb1
    (by norm_num; exact hm2.1) (fun _ _ h ↦ hm2.2.mp (by norm_num at h ⊢; exact h))
  norm_num at hstep ⊢; exact hstep

private lemma c1_m3_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : #G.edgeFinset = 3) :
    shiftedDegreeLogSum 1 G ≤ extremalH1Val 3 ∧
      (shiftedDegreeLogSum 1 G = extremalH1Val 3 ↔ IsExtremalC1 3 G) := by
  rw [extremalH1Val_def, isExtremalC1_def]; simp only [↓reduceIte]
  by_cases htop : Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 3)))
  · obtain ⟨e⟩ := htop
    have hval : shiftedDegreeLogSum 1 G = 3 * shiftedMulLog 1 2 := by
      rw [← shiftedDegreeLogSum_induce_support_one G, iso_shiftedDegreeLogSum_eq e 1,
        shiftedDegreeLogSum_top_fin_three 1]
    exact ⟨hval.le, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ hval⟩⟩
  · obtain ⟨hle, _⟩ := shiftedDegreeLogSum_one_le_star_three_of_not_iso_top hcard htop
    rw [shiftedDegreeLogSum_starGraph 1 3] at hle
    have hlt := shiftedMulLog_k13_lt_k3
    norm_num at hle hlt ⊢; exact ⟨by linarith, ⟨fun heq ↦ by linarith, fun h ↦ (htop h).elim⟩⟩

private lemma c1_m4_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : #G.edgeFinset = 4) :
    shiftedDegreeLogSum 1 G ≤ shiftedMulLog 1 4 + (4 : ℝ) * shiftedMulLog 1 1 ∧
      (shiftedDegreeLogSum 1 G = shiftedMulLog 1 4 + (4 : ℝ) * shiftedMulLog 1 1 ↔
        Nonempty (G.induce G.support ≃g starGraph (0 : Fin 5))) := by
  classical
  obtain ⟨v, hv_pos, hlt3, hv_min, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hcard]; omega) 3 (by rw [hcard]; decide)
  rcases Nat.eq_or_lt_of_le (show 1 ≤ G.degree v from hv_pos) with hb1 | hb_gt1
  · have hb1' : G.degree v = 1 := hb1.symm; let G' := G.deleteIncidenceSet v
    have hcard' : #G'.edgeFinset = 3 := by rw [G.card_edgeFinset_deleteIncidenceSet v, hcard, hb1']
    by_cases htop : Nonempty (G'.induce G'.support ≃g (⊤ : SimpleGraph (Fin 3)))
    · have hpaw := paw_upper_bound_of_delete_leaf_top3 (G := G) le_rfl hb1' htop
      rw [shiftedMulLog_one_zero, mul_zero, add_zero] at hpaw
      have hlt := shiftedMulLog_m4_branch_lt
      exact c1_star_le_iff_of_lt (by norm_num at hpaw hlt ⊢; linarith)
    · obtain ⟨hle', heq'⟩ := shiftedDegreeLogSum_one_le_star_three_of_not_iso_top hcard' htop
      rw [shiftedDegreeLogSum_starGraph 1 3] at hle' heq'
      have hstep := shiftedDegreeLogSum_one_le_star_of_degree_one_step (k := 3) hcard hb1'
        (by norm_num; exact hle') (fun _ _ h ↦ heq'.mp (by norm_num at h ⊢; exact h))
      norm_num at hstep ⊢; exact hstep
  · have hmin2 : ∀ w : V, 0 < G.degree w → 2 ≤ G.degree w :=
      fun w hw ↦ by have := hv_min w hw; omega
    obtain ⟨hge4, hle4⟩ := card_support_bounds_of_min_two le_rfl hcard hmin2
    have hsup4 : Fintype.card G.support = 4 := le_antisymm hle4 hge4
    have hval := regular_induce_support_shiftedDegreeLogSum hsup4
      (regular_support_of_mul_card_eq hsup4 hmin2 (by rw [hcard])) 1
    rw [shiftedMulLog_one_zero, mul_zero, add_zero] at hval
    have hlt := shiftedMulLog_c4_lt_k14
    exact c1_star_le_iff_of_lt (by norm_num at hval hlt ⊢; linarith)

private lemma c1_m5_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : #G.edgeFinset = 5) :
    shiftedDegreeLogSum 1 G ≤ extremalH1Val 5 ∧
      (shiftedDegreeLogSum 1 G = extremalH1Val 5 ↔ IsExtremalC1 5 G) := by
  classical
  obtain ⟨v, hv_pos, hlt3, hv_min, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hcard]; omega) 3 (by rw [hcard]; decide)
  rcases Nat.eq_or_lt_of_le (show 1 ≤ G.degree v from hv_pos) with hb1 | hb_gt1
  · have hb1' : G.degree v = 1 := hb1.symm
    have hcard' : #(G.deleteIncidenceSet v).edgeFinset = 4 := by
      rw [G.card_edgeFinset_deleteIncidenceSet v, hcard, hb1']
    have hm4 := c1_m4_le hcard'
    have hstep := shiftedDegreeLogSum_one_le_star_of_degree_one_step (k := 4) hcard hb1'
      (by norm_num; exact hm4.1) (fun _ _ h ↦ hm4.2.mp (by norm_num at h ⊢; exact h))
    rw [extremalH1Val_def]; simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]
    norm_num at hstep
    refine ⟨hstep.1, ⟨fun heq ↦ ?_, fun h ↦ (isExtremalC1_shiftedDegreeLogSum_one_eq h).trans
      (by rw [extremalH1Val_def]; simp)⟩⟩
    rw [isExtremalC1_def]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact Or.inr (hstep.2.mp heq)
  · have hmin2 : ∀ w : V, 0 < G.degree w → 2 ≤ G.degree w :=
      fun w hw ↦ by have := hv_min w hw; omega
    rcases m5_min_deg_two_cases hcard hmin2 with ⟨_, hval⟩ | h_diam
    · have hval1 := hval 1
      rw [shiftedMulLog_one_zero, mul_zero, add_zero] at hval1
      have hlt := shiftedMulLog_c5_lt_k15
      exact c1_le_iff_of_lt (by
        rw [extremalH1Val_def]; simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]; linarith)
    · have hExt : IsExtremalC1 5 G := by
        rw [isExtremalC1_def]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact Or.inl h_diam
      exact ⟨(isExtremalC1_shiftedDegreeLogSum_one_eq hExt).le,
        ⟨fun _ ↦ hExt, fun h ↦ isExtremalC1_shiftedDegreeLogSum_one_eq h⟩⟩

/-- Runner-up bound for `c = 1` and `m = 6`: any `6`-edge graph whose non-isolated support is not
isomorphic to `K₄` satisfies
`shiftedDegreeLogSum 1 G ≤ shiftedDegreeLogSum 1 (starGraph (0 : Fin 7))`,
with equality iff `G.induce G.support ≃g starGraph (0 : Fin 7)`. -/
theorem shiftedDegreeLogSum_one_le_star_six_of_not_iso_top [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm : #G.edgeFinset = 6)
    (hnot : ¬ Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 4)))) :
    shiftedDegreeLogSum 1 G ≤ shiftedDegreeLogSum 1 (starGraph (0 : Fin 7)) ∧
      (shiftedDegreeLogSum 1 G = shiftedDegreeLogSum 1 (starGraph (0 : Fin 7)) ↔
        Nonempty (G.induce G.support ≃g starGraph (0 : Fin 7))) := by
  classical
  obtain ⟨v, hv_pos, hlt4, hv_min, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hm]; omega) 4 (by rw [hm]; decide)
  have hb_lt3 : G.degree v ≤ 2 := by
    by_contra! hgt; exact hnot (iso_top_of_min_degree_complete (k := 4) (by omega)
      (by rw [hm]; decide) (fun w hw ↦ by have := hv_min w hw; omega))
  rw [shiftedDegreeLogSum_starGraph 1 6]
  rcases Nat.eq_or_lt_of_le (show 1 ≤ G.degree v from hv_pos) with hb1 | hb_gt1
  · have hb1' : G.degree v = 1 := hb1.symm; let G' := G.deleteIncidenceSet v
    have hcard' : #G'.edgeFinset = 5 := by rw [G.card_edgeFinset_deleteIncidenceSet v, hm, hb1']
    have hm5 := c1_m5_le hcard'
    rw [extremalH1Val_def] at hm5; simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat] at hm5
    have hstep := shiftedDegreeLogSum_one_le_star_of_degree_one_step (k := 5) hm hb1'
      (by norm_num; exact hm5.1) fun _ ⟨u, _, hdeg_u⟩ heq' ↦ by
        have hiso5 := hm5.2.mp (by norm_num at heq' ⊢; exact heq')
        rw [isExtremalC1_def] at hiso5; simp only [Nat.reduceEqDiff, ↓reduceIte] at hiso5
        rcases hiso5 with h_diam | h_star
        · obtain ⟨e_diam⟩ := h_diam
          have hdeg_le : G'.degree u ≤ 3 := by
            by_cases hu : u ∈ G'.support
            · rw [← G'.degree_induce_support ⟨u, hu⟩]
              have := (G'.induce G'.support).degree_lt_card_verts ⟨u, hu⟩
              have hc4 : Fintype.card G'.support = 4 := by simpa using e_diam.card_eq
              omega
            · rw [(G'.degree_eq_zero_iff_notMem_support u).mpr hu]; omega
          change (G.deleteIncidenceSet v).degree u ≤ 3 at hdeg_le; omega
        · exact h_star
    norm_num at hstep ⊢; exact hstep
  · have hb2 : G.degree v = 2 := by omega
    have hcard' : #(G.deleteIncidenceSet v).edgeFinset = 4 := by
      rw [G.card_edgeFinset_deleteIncidenceSet v, hm, hb2]
    have hm4 := c1_m4_le hcard'
    have hlhs := shiftedDegreeLogSum_sub_deleteIncidenceSet_le_lhsBound G le_rfl hv_pos
    rw [hm, hb2] at hlhs; have hlt := shiftedMulLog_k14_add_lhs_6_2_lt_k16
    exact c1_star_le_iff_of_lt (by norm_num at hlhs hlt hm4 ⊢; linarith)

private lemma c1_m6_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : #G.edgeFinset = 6) :
    shiftedDegreeLogSum 1 G ≤ extremalH1Val 6 ∧
      (shiftedDegreeLogSum 1 G = extremalH1Val 6 ↔ IsExtremalC1 6 G) := by
  rw [extremalH1Val_def, isExtremalC1_def]; simp only [Nat.reduceEqDiff, ↓reduceIte]
  by_cases htop : Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 4)))
  · obtain ⟨e⟩ := htop
    have hval : shiftedDegreeLogSum 1 G = 4 * shiftedMulLog 1 3 := by
      rw [← shiftedDegreeLogSum_induce_support_one G, iso_shiftedDegreeLogSum_eq e 1,
        shiftedDegreeLogSum_top_fin_four 1]
    exact ⟨hval.le, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ hval⟩⟩
  · obtain ⟨hle, _⟩ := shiftedDegreeLogSum_one_le_star_six_of_not_iso_top hcard htop
    rw [shiftedDegreeLogSum_starGraph 1 6] at hle
    have hlt := shiftedMulLog_k16_lt_k4
    norm_num at hle hlt ⊢; exact ⟨by linarith, ⟨fun heq ↦ by linarith, fun h ↦ (htop h).elim⟩⟩

private lemma c1_of_le_six [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : #G.edgeFinset ≤ 6) :
    shiftedDegreeLogSum 1 G ≤ extremalH1Val #G.edgeFinset ∧
      (shiftedDegreeLogSum 1 G = extremalH1Val #G.edgeFinset ↔ IsExtremalC1 #G.edgeFinset G) := by
  rcases Nat.eq_zero_or_pos #G.edgeFinset with hm0 | hm_pos
  · have hbot : G = ⊥ := by rw [← G.edgeFinset_eq_empty]; exact Finset.card_eq_zero.mp hm0
    have hsupp : G.support = ∅ := hbot ▸ support_bot
    have hstar : (starGraph (0 : Fin 1)).support = ∅ := by
      rw [support_eq_bot_iff]; ext x y; simp [Subsingleton.elim x y]
    have hE1 : IsEmpty G.support := ⟨fun x ↦ Set.eq_empty_iff_forall_notMem.mp hsupp x.1 x.2⟩
    have hE2 : IsEmpty (starGraph (0 : Fin 1)).support :=
      ⟨fun x ↦ Set.eq_empty_iff_forall_notMem.mp hstar x.1 x.2⟩
    have hval : shiftedDegreeLogSum 1 G = extremalH1Val 0 := by
      rw [← shiftedDegreeLogSum_induce_support_one G, extremalH1Val_def]
      simp [shiftedDegreeLogSum_def]
    have heq_iso : IsExtremalC1 0 G := by
      rw [isExtremalC1_def]; simp only [OfNat.zero_ne_ofNat, ↓reduceIte]
      exact ⟨{ toEquiv := Equiv.equivOfIsEmpty G.support (starGraph (0 : Fin 1)).support
               map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩
    rw [hm0]; exact ⟨hval.le, ⟨fun _ ↦ heq_iso, fun _ ↦ hval⟩⟩
  · rcases (show #G.edgeFinset = 1 ∨ #G.edgeFinset = 2 ∨ #G.edgeFinset = 3 ∨
        #G.edgeFinset = 4 ∨ #G.edgeFinset = 5 ∨ #G.edgeFinset = 6 by omega) with
      h1 | h2 | h3 | h4 | h5 | h6
    · rw [h1, extremalH1Val_def, isExtremalC1_iff_of_pos (by omega)]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_one, one_mul]
      have hm1 := c1_m1_eq h1
      exact ⟨by linarith [hm1.1], ⟨fun _ ↦ hm1.2, fun _ ↦ by linarith [hm1.1]⟩⟩
    · rw [h2, extremalH1Val_def, isExtremalC1_iff_of_pos (by omega)]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]; exact c1_m2_le h2
    · rw [h3]; exact c1_m3_le h3
    · rw [h4, extremalH1Val_def, isExtremalC1_iff_of_pos (by omega)]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]; exact c1_m4_le h4
    · rw [h5]; exact c1_m5_le h5
    · rw [h6]; exact c1_m6_le h6

private lemma c1_m7_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : #G.edgeFinset = 7) :
    shiftedDegreeLogSum 1 G ≤ extremalH1Val 7 ∧
      (shiftedDegreeLogSum 1 G = extremalH1Val 7 ↔ IsExtremalC1 7 G) := by
  classical
  obtain ⟨v, hv_pos, hlt4, _, _⟩ :=
    exists_minNonzeroDegree_le (G := G) (by rw [hcard]; omega) 4 (by rw [hcard]; decide)
  let G' := G.deleteIncidenceSet v
  have hcard' : #G'.edgeFinset = 7 - G.degree v := by
    rw [G.card_edgeFinset_deleteIncidenceSet v, hcard]
  rcases (show G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 by omega) with hb1 | hb2 | hb3
  · rw [hb1] at hcard'; rw [extremalH1Val_def, isExtremalC1_iff_of_pos (by omega)]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]
    by_cases htop : Nonempty (G'.induce G'.support ≃g (⊤ : SimpleGraph (Fin 4)))
    · obtain ⟨u, hadj⟩ := exists_adj_of_degree_one hb1; obtain ⟨e'⟩ := htop
      have hG'_val : shiftedDegreeLogSum 1 G' = 4 * shiftedMulLog 1 3 := by
        rw [← shiftedDegreeLogSum_induce_support_one G', iso_shiftedDegreeLogSum_eq e' 1,
          shiftedDegreeLogSum_top_fin_four 1]
      have hdeg_u : G'.degree u ≤ 3 := by
        by_cases hu : u ∈ G'.support
        · rw [← G'.degree_induce_support ⟨u, hu⟩]
          have := (G'.induce G'.support).degree_lt_card_verts ⟨u, hu⟩
          have hc4 : Fintype.card G'.support = 4 := by simpa using e'.card_eq
          omega
        · rw [(G'.degree_eq_zero_iff_notMem_support u).mpr hu]; omega
      have hdiff := shiftedDegreeLogSum_sub_deleteIncidenceSet_of_degree_one G hb1 hadj 1
      have hmono := (strictMonoOn_deltaShiftedMulLog_nonneg le_rfl).monotoneOn
        (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ (G'.degree u : ℝ) + 1))
        (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 4))
        (by exact_mod_cast Nat.add_le_add_right hdeg_u 1 : (G'.degree u : ℝ) + 1 ≤ 4)
      have hlt := shiftedMulLog_k4_pendant_lt_k17
      rw [hG'_val, shiftedMulLog_one_zero] at hdiff
      exact c1_star_le_iff_of_lt (by norm_num at hlt ⊢; linarith)
    · obtain ⟨hle', heq'⟩ := shiftedDegreeLogSum_one_le_star_six_of_not_iso_top hcard' htop
      rw [shiftedDegreeLogSum_starGraph 1 6] at hle' heq'
      have hstep := shiftedDegreeLogSum_one_le_star_of_degree_one_step (k := 6) hcard hb1
        (by norm_num; exact hle') (fun _ _ h ↦ heq'.mp (by norm_num at h ⊢; exact h))
      norm_num at hstep ⊢; exact hstep
  · rw [hb2] at hcard'; have hm5 := c1_m5_le hcard'
    rw [extremalH1Val_def] at hm5; simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat] at hm5
    have hlhs := shiftedDegreeLogSum_sub_deleteIncidenceSet_le_lhsBound G le_rfl hv_pos
    rw [hcard, hb2] at hlhs; have hlt := shiftedMulLog_k4minus_add_lhs_7_2_lt_k17
    rw [shiftedMulLog_k4minus_eq_k15] at hlt
    exact c1_le_iff_of_lt (by rw [extremalH1Val_def]; norm_num at hlhs hlt hm5 ⊢; linarith)
  · rw [hb3] at hcard'; have hm4 := c1_m4_le hcard'
    have hlhs := shiftedDegreeLogSum_sub_deleteIncidenceSet_le_lhsBound G le_rfl hv_pos
    rw [hcard, hb3] at hlhs; have hlt := shiftedMulLog_k14_add_lhs_7_3_lt_k17
    exact c1_le_iff_of_lt (by rw [extremalH1Val_def]; norm_num at hlhs hlt hm4 ⊢; linarith)

private lemma c1_lhs_gap_of_rhs {m b : ℕ} (hm3 : m ≠ 3) (hm6 : m ≠ 6)
    (hmb3 : m - b ≠ 3) (hmb6 : m - b ≠ 6) (hb : 2 ≤ b) (hch : (b + 1).choose 2 ≤ m)
    (hm7 : 7 ≤ m) :
    extremalH1Val (m - b) + lhsBound m b 1 < extremalH1Val m := by
  have hlt := lhsBound_lt_rhsBound hb hch (Or.inl ⟨rfl, hm7⟩)
  have hbm : b ≤ m := by
    have : b ≤ (b + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  have hsub := extremalH1Val_sub_eq hm3 hm6 hmb3 hmb6 hbm
  rw [rhsBound_def] at hlt
  rw [deltaShiftedMulLog_def, sub_self] at hsub; linarith

private lemma b_le_three_of_choose_le_nine {b : ℕ} (h : (b + 1).choose 2 ≤ 9) : b ≤ 3 := by
  by_contra! hgt
  have h5 := Nat.choose_le_choose 2 (by omega : 5 ≤ b + 1)
  have h5v : Nat.choose 5 2 = 10 := by decide
  omega

private lemma c1_lhs_gap_eight_to_ten {m b : ℕ} (hm8 : 8 ≤ m) (hm10 : m ≤ 10)
    (hb : 2 ≤ b) (hch : (b + 1).choose 2 ≤ m) :
    extremalH1Val (m - b) + lhsBound m b 1 < extremalH1Val m := by
  have hb_le : b ≤ 4 := by
    by_contra! hgt
    have h6 := Nat.choose_le_choose 2 (by omega : 6 ≤ b + 1)
    have h6v : Nat.choose 6 2 = 15 := by decide
    omega
  rcases (show m = 8 ∨ m = 9 ∨ m = 10 by omega) with rfl | rfl | rfl
  · have hb_le3 := b_le_three_of_choose_le_nine (hch.trans (by decide : 8 ≤ 9))
    rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
    · simp only [extremalH1Val_def]; norm_num
      exact shiftedMulLog_k4_add_lhs_8_2_lt_k18
    · simp only [extremalH1Val_def]; norm_num; rw [← shiftedMulLog_k4minus_eq_k15]
      exact shiftedMulLog_k4minus_add_lhs_8_3_lt_k18
  · have hb_le3 := b_le_three_of_choose_le_nine hch
    rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
    · exact c1_lhs_gap_of_rhs (by omega) (by omega) (by omega) (by omega) hb hch (by omega)
    · simp only [extremalH1Val_def]; norm_num
      exact shiftedMulLog_k4_add_lhs_9_3_lt_k19
  · rcases (show b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl | rfl | rfl
    · exact c1_lhs_gap_of_rhs (by omega) (by omega) (by omega) (by omega) hb hch (by omega)
    · exact c1_lhs_gap_of_rhs (by omega) (by omega) (by omega) (by omega) hb hch (by omega)
    · simp only [extremalH1Val_def]; norm_num
      exact shiftedMulLog_k4_add_lhs_10_4_lt_k110

private lemma c1_step_of_ge_eight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hm8 : 8 ≤ m) (hm10 : m ≤ 10) (hcard : #G.edgeFinset = m)
    (hIH : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], #H.edgeFinset < m →
      shiftedDegreeLogSum 1 H ≤ extremalH1Val #H.edgeFinset ∧
        (shiftedDegreeLogSum 1 H = extremalH1Val #H.edgeFinset ↔ IsExtremalC1 #H.edgeFinset H)) :
    shiftedDegreeLogSum 1 G ≤ extremalH1Val m ∧
      (shiftedDegreeLogSum 1 G = extremalH1Val m ↔ IsExtremalC1 m G) := by
  classical
  have h15_val : (5 + 1).choose 2 = 15 := by decide
  obtain ⟨v, hv_pos, _, _, hch⟩ := exists_minNonzeroDegree_le (G := G) (by omega) 5 (by omega)
  let G' := G.deleteIncidenceSet v
  have hcard' : #G'.edgeFinset = m - G.degree v := by
    rw [G.card_edgeFinset_deleteIncidenceSet v, hcard]
  have ih' := hIH G' (by omega)
  rcases Nat.eq_or_lt_of_le (show 1 ≤ G.degree v from hv_pos) with hb1 | hb2
  · have hb1' : G.degree v = 1 := hb1.symm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩; subst hk
    rw [hcard', hb1', Nat.add_sub_cancel, extremalH1Val_def] at ih'
    simp only [show k ≠ 3 by omega, show k ≠ 6 by omega, ↓reduceIte] at ih'
    rw [isExtremalC1_iff_of_pos (by omega)] at ih'
    simp only [show k ≠ 3 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega, ↓reduceIte] at ih'
    have hstep := shiftedDegreeLogSum_one_le_star_of_degree_one_step hcard hb1'
      ih'.1 (fun _ _ h ↦ ih'.2.mp h)
    rw [extremalH1Val_def, isExtremalC1_iff_of_pos (by omega)]
    simp only [show k + 1 ≠ 3 by omega, show k + 1 ≠ 5 by omega,
      show k + 1 ≠ 6 by omega, ↓reduceIte]; exact hstep
  · have hlhs := shiftedDegreeLogSum_sub_deleteIncidenceSet_le_lhsBound G le_rfl hv_pos
    rw [hcard] at hlhs hch; have hgap := c1_lhs_gap_eight_to_ten hm8 hm10 hb2 hch
    rw [hcard'] at ih'; exact c1_le_iff_of_lt (by linarith)

private lemma c1_of_le_ten_aux :
    ∀ m : ℕ, m ≤ 10 → ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      #H.edgeFinset = m → shiftedDegreeLogSum 1 H ≤ extremalH1Val m ∧
          (shiftedDegreeLogSum 1 H = extremalH1Val m ↔ IsExtremalC1 m H)
  | m, hm, W, _, H, _, hcard => by
    by_cases hm6 : m ≤ 6
    · subst hcard; exact c1_of_le_six hm6
    · by_cases hm7 : m = 7
      · subst hm7; exact c1_m7_le hcard
      · exact c1_step_of_ge_eight (by omega) hm hcard
          (fun K _ hlt ↦ c1_of_le_ten_aux #K.edgeFinset (by omega) K rfl)

/-- Upper bound on `shiftedDegreeLogSum 1 G` for every finite simple graph with
`#G.edgeFinset ≤ 10` (`Lemma lem:c=1_basecases`). -/
theorem shiftedDegreeLogSum_one_le_extremalH1Val_of_le_ten [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm : #G.edgeFinset ≤ 10) :
    shiftedDegreeLogSum 1 G ≤ extremalH1Val #G.edgeFinset :=
  (c1_of_le_ten_aux #G.edgeFinset hm G rfl).1

/-- Equality characterization for `shiftedDegreeLogSum 1 G = extremalH1Val #G.edgeFinset` when
`#G.edgeFinset ≤ 10` (`Lemma lem:c=1_basecases`). -/
theorem shiftedDegreeLogSum_one_eq_extremalH1Val_iff_of_le_ten [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm : #G.edgeFinset ≤ 10) :
    shiftedDegreeLogSum 1 G = extremalH1Val #G.edgeFinset ↔ IsExtremalC1 #G.edgeFinset G :=
  (c1_of_le_ten_aux #G.edgeFinset hm G rfl).2

private lemma exists_isExtremalC1_witness (m : ℕ) :
    ∃ (k : ℕ) (E : SimpleGraph (Fin k)), IsExtremalC1 m E := by
  by_cases hm3 : m = 3
  · subst hm3; exact ⟨3, ⊤, isExtremalC1_top_fin_three⟩
  · by_cases hm6 : m = 6
    · subst hm6; exact ⟨4, ⊤, isExtremalC1_top_fin_four⟩
    · exact ⟨m + 1, starGraph (0 : Fin (m + 1)), isExtremalC1_starGraph hm3 hm6⟩

/-- Among all finite simple graphs with `m ≤ 10` edges, `G` maximizes `shiftedDegreeLogSum 1` iff
`IsExtremalC1 m G` (`Lemma lem:c=1_basecases`). -/
theorem maximizes_shiftedDegreeLogSum_one_iff_isExtremalC1_of_le_ten {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : m ≤ 10) (hG : #G.edgeFinset = m) :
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
    have hupper := shiftedDegreeLogSum_one_le_extremalH1Val_of_le_ten (G := G) (hG.symm ▸ hm)
    have heq := shiftedDegreeLogSum_one_eq_extremalH1Val_iff_of_le_ten (G := G) (hG.symm ▸ hm)
    rw [hG] at hupper heq; exact heq.mp (le_antisymm hupper hle)
  · intro hExt W _ H _ hH; rw [isExtremalC1_shiftedDegreeLogSum_one_eq hExt]
    have hupper := shiftedDegreeLogSum_one_le_extremalH1Val_of_le_ten (G := H) (hH.symm ▸ hm)
    rwa [hH] at hupper

end SmallSizeC1

section ErrataWitnesses

/-- Compiling discrepancy witness at `m = 4`: `#(starGraph (0 : Fin 5)).edgeFinset = 4` and
`4 ∈ ({3, 4, 6} : Set ℕ)`, yet `starGraph (0 : Fin 5)` uniquely maximizes `shiftedDegreeLogSum 1`
among all finite graphs with `4` edges. -/
theorem erratum_four_edges_starGraph_maximizes :
    #(starGraph (0 : Fin 5)).edgeFinset = 4 ∧ (4 : ℕ) ∈ ({3, 4, 6} : Set ℕ) ∧
      (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj], #H.edgeFinset = 4 →
        shiftedDegreeLogSum 1 H ≤ shiftedDegreeLogSum 1 (starGraph (0 : Fin 5)) ∧
          (shiftedDegreeLogSum 1 H = shiftedDegreeLogSum 1 (starGraph (0 : Fin 5)) ↔
            Nonempty (H.induce H.support ≃g starGraph (0 : Fin 5)))) := by
  refine ⟨isExtremalC1_card_edgeFinset_eq (isExtremalC1_starGraph (m := 4) (by omega) (by omega)),
    by simp, fun H _ hH ↦ ?_⟩
  have hstar : shiftedDegreeLogSum 1 (starGraph (0 : Fin 5)) = extremalH1Val 4 :=
    isExtremalC1_shiftedDegreeLogSum_one_eq (isExtremalC1_starGraph (m := 4) (by omega) (by omega))
  rw [hstar]
  have hle := shiftedDegreeLogSum_one_le_extremalH1Val_of_le_ten (G := H) (by rw [hH]; omega)
  have heq := shiftedDegreeLogSum_one_eq_extremalH1Val_iff_of_le_ten (G := H) (by rw [hH]; omega)
  rw [hH, isExtremalC1_iff_of_pos (m := 4) (by omega)] at heq
  simp only [Nat.reduceEqDiff, ↓reduceIte] at heq; rw [hH] at hle; exact ⟨hle, heq⟩

/-- Compiling discrepancy witness at `m = 5`: `diamondGraph` and `starGraph (0 : Fin 6)` both have
`5` edges, `5 ∉ ({3, 4, 6} : Set ℕ)`, and both achieve the same `shiftedDegreeLogSum 1` while
having non-isomorphic supports. -/
theorem erratum_five_edges_diamondGraph_ties_starGraph :
    #diamondGraph.edgeFinset = 5 ∧ #(starGraph (0 : Fin 6)).edgeFinset = 5 ∧
      (5 : ℕ) ∉ ({3, 4, 6} : Set ℕ) ∧
      shiftedDegreeLogSum 1 diamondGraph = shiftedDegreeLogSum 1 (starGraph (0 : Fin 6)) ∧
      ¬ Nonempty (diamondGraph.induce diamondGraph.support ≃g starGraph (0 : Fin 6)) := by
  refine ⟨card_edgeFinset_diamondGraph,
    isExtremalC1_card_edgeFinset_eq isExtremalC1_starGraph_six, by simp, ?_,
    not_iso_diamondGraph_starGraph⟩
  rw [isExtremalC1_shiftedDegreeLogSum_one_eq isExtremalC1_diamondGraph,
    isExtremalC1_shiftedDegreeLogSum_one_eq isExtremalC1_starGraph_six]

end ErrataWitnesses

end Papers.arxiv_2205_03357
