module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.WeakFourFaceHelpers

/-!
# `(4, 4, 4, 4)`-Face Cases `(a)` and `(b)` of Lemma 4.8

Configuration exclusion lemmas `lemma48_ttt` (Figure 9 `(a)`) and `lemma48_tft` (Figure 9 `(b)`)
used in the proof of Lemma 4.8 of Zhou–Zhu under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.lemma48_ttt`: rules out three consecutive `(4, 3, 5, 3)` light faces
  via Figure 9 `(a)`.
* `Papers.arxiv_2201_12028.lemma48_tft`: rules out `(4, 3, 5, 3)`–light–`(4, 3, 5, 3)` via
  Figure 9 `(b)`.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Lemma 4.8: lines 789–820 and Figures `1.png` `(a)`, `(b)`.

## Formalization notes

See `Papers/arxiv_2201_12028/WeakFourFaceErratum.lean` and `Papers/arxiv_2201_12028/README.md`
(`## Formalization Notes`) for allowed chords omitted by the unqualified induced-subgraph claim
at line 808.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph Equiv

section CasesAB

private lemma sub_mul_three_sub_ge_two {a b d : ℕ} (hd : 1 ≤ d) :
    a - 2 * b ≤ a - b * (3 - d) := by
  refine Nat.sub_le_sub_left ?_ a
  rw [mul_comm 2 b]
  exact Nat.mul_le_mul_left b (by omega)

private lemma sub_mul_three_sub_ge_one {a b d : ℕ} (hd : 2 ≤ d) :
    a - b ≤ a - b * (3 - d) := by
  refine Nat.sub_le_sub_left ?_ a
  simpa using Nat.mul_le_mul_left b (by omega : 3 - d ≤ 1)

private lemma sub_mul_four_sub_ge_two {a b d : ℕ} (hd : 2 ≤ d) :
    a - 2 * b ≤ a - b * (4 - d) := by
  refine Nat.sub_le_sub_left ?_ a
  rw [mul_comm 2 b]
  exact Nat.mul_le_mul_left b (by omega)

private lemma sub_mul_four_sub_ge_one {a b d : ℕ} (hd : 3 ≤ d) :
    a - b ≤ a - b * (4 - d) := by
  refine Nat.sub_le_sub_left ?_ a
  simpa using Nat.mul_le_mul_left b (by omega : 4 - d ≤ 1)

/-- Lemma 4.8 case `(a)`: rules out three consecutive `(4, 3, 5, 3)` light faces on a
`(4, 4, 4, 4)`-face via Figure 9 `(a)`. -/
theorem lemma48_ttt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {lp lq lr : RotationFace G ρ}
    (hlp_deg : rotationFaceDegree G ρ lp = 4)
    (hlq_deg : rotationFaceDegree G ρ lq = 4) (hlr_deg : rotationFaceDegree G ρ lr = 4)
    (hlpq : lp ≠ lq) (hlqr : lq ≠ lr) (hlpr : lp ≠ lr)
    {p q r s : V} (hnd : [p, q, r, s].Nodup) (epq : G.Adj p q) (eqr : G.Adj q r)
    (ers : G.Adj r s) (esp : G.Adj s p) (dp : G.degree p = 4) (dq : G.degree q = 4)
    (dr : G.degree r = 4) (ds : G.degree s = 4) (hlp_inc : FaceIncident G ρ p lp)
    (hlq_inc : FaceIncident G ρ q lq) (hlr_inc : FaceIncident G ρ r lr)
    (hlpT : IsFourThreeFiveThreeFace G ρ lp) (hlqT : IsFourThreeFiveThreeFace G ρ lq)
    (hlrT : IsFourThreeFiveThreeFace G ρ lr) : False := by
  classical
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨ap, _, bp, hndp, epa, _, _, epb, dap, _, dbp, hiap, hibp, _, _⟩ :=
    typeT_cycle_at hρ hmin2 dp hlpT hlp_inc
  obtain ⟨aq, _, bq, hndq, eqa, _, _, eqb, daq, _, dbq, hiaq, hibq, _, _⟩ :=
    typeT_cycle_at hρ hmin2 dq hlqT hlq_inc
  obtain ⟨ar, cr, br, hndr, era, erac, ecrb, erb, dar, dcr, dbr, hiar, hibr, _, _⟩ :=
    typeT_cycle_at hρ hmin2 dr hlrT hlr_inc
  obtain ⟨hpq, hpr, hps, hqr, hqs, hrs⟩ := nodup4_pts hnd
  have hap_ne_bp : ap ≠ bp := (nodup4_pts hndp).2.2.2.2.1
  have haq_ne_bq : aq ≠ bq := (nodup4_pts hndq).2.2.2.2.1
  have har_ne_br : ar ≠ br := (nodup4_pts hndr).2.2.2.2.1
  have hdisj : ∀ (x y : V) (lx ly : RotationFace G ρ), lx ≠ ly →
      rotationFaceDegree G ρ lx = 4 → rotationFaceDegree G ρ ly = 4 →
      G.degree x = 3 → FaceIncident G ρ x lx → FaceIncident G ρ y ly → x ≠ y :=
    fun _ _ lx ly hne hx hy dx hix hiy ↦ three_ne_of_diff_fourFace h hρ hne hx hy dx hix hiy
  have hap_ar := hdisj ap ar lp lr hlpr hlp_deg hlr_deg dap hiap hiar
  have hap_br := hdisj ap br lp lr hlpr hlp_deg hlr_deg dap hiap hibr
  have hbp_ar := hdisj bp ar lp lr hlpr hlp_deg hlr_deg dbp hibp hiar
  have hbp_br := hdisj bp br lp lr hlpr hlp_deg hlr_deg dbp hibp hibr
  have hap_aq := hdisj ap aq lp lq hlpq hlp_deg hlq_deg dap hiap hiaq
  have hap_bq := hdisj ap bq lp lq hlpq hlp_deg hlq_deg dap hiap hibq
  have hbp_aq := hdisj bp aq lp lq hlpq hlp_deg hlq_deg dbp hibp hiaq
  have hbp_bq := hdisj bp bq lp lq hlpq hlp_deg hlq_deg dbp hibp hibq
  have har_aq := hdisj ar aq lr lq hlqr.symm hlr_deg hlq_deg dar hiar hiaq
  have har_bq := hdisj ar bq lr lq hlqr.symm hlr_deg hlq_deg dar hiar hibq
  have hbr_aq := hdisj br aq lr lq hlqr.symm hlr_deg hlq_deg dbr hibr hiaq
  have hbr_bq := hdisj br bq lr lq hlqr.symm hlr_deg hlq_deg dbr hibr hibq
  let l : List V := [ap, p, bp, ar, r, br, aq, bq, q]
  let φ : Fin 9 → V := fun i ↦ l[i.1]
  have hnd9 : l.Nodup := by
    simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    repeat' constructor
    all_goals first
      | assumption
      | (apply Ne.symm; assumption)
      | exact ne_of_deg_ne_wf (G := G) (by omega)
  have hinj : Function.Injective φ := fin_inj_of_nodup_fi hnd9 rfl
  let H : SimpleGraph (Fin 9) := G.comap φ
  have hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ H.Adj i j := fun _ _ ↦ Iff.rfl
  have hsub : fig9aBaseGraph ≤ H :=
    fig9aBaseGraph_le_of epa.symm epb epq era.symm erb eqr.symm eqa.symm eqb
  have hndp4 : [q, s, ap, bp].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    repeat' constructor
    all_goals first
      | assumption
      | exact ne_of_deg_ne_wf (G := G) (by omega)
  have hndr4 : [q, s, ar, br].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    repeat' constructor
    all_goals first
      | assumption
      | exact ne_of_deg_ne_wf (G := G) (by omega)
  have hndq4 : [p, r, aq, bq].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    repeat' constructor
    all_goals first
      | assumption
      | exact ne_of_deg_ne_wf (G := G) (by omega)
  have hp_no : ∀ z ∈ ({ar, br, aq, bq} : Set V), ¬ G.Adj p z := fun z hz ↦
    not_adj_of_four_nbrs dp hndp4 epq esp.symm epa epb.symm
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> (apply Ne.symm; assumption))
      (by rcases hz with rfl | rfl | rfl | rfl <;> (apply Ne.symm; assumption))
  have hr_no : ∀ z ∈ ({ap, bp, aq, bq} : Set V), ¬ G.Adj r z := fun z hz ↦
    not_adj_of_four_nbrs dr hndr4 eqr.symm ers era erb.symm
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
      (by rcases hz with rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
  have hq_no : ∀ z ∈ ({ap, bp, ar, br} : Set V), ¬ G.Adj q z := fun z hz ↦
    not_adj_of_four_nbrs dq hndq4 epq.symm eqr eqa eqb.symm
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> assumption)
      (by rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  have hno_p_q : ∀ x ∈ ({ap, bp} : Set V), ∀ y ∈ ({aq, bq} : Set V), ¬ G.Adj x y :=
    fun x hx y hy hadj' ↦
      normAdjFourCycle_nodup6_contra_wf h.hasNoNormAdjFourCycle (by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          repeat' constructor
          all_goals first
            | assumption
            | (apply Ne.symm; assumption)
            | exact ne_of_deg_ne_wf (G := G) (by omega)))
        epq eqr ers esp
        (by rcases hy with rfl | rfl; exacts [eqa, eqb.symm]) hadj'.symm
        (by rcases hx with rfl | rfl; exacts [epa.symm, epb])
  have hno_r_q : ∀ x ∈ ({ar, br} : Set V), ∀ y ∈ ({aq, bq} : Set V), ¬ G.Adj x y :=
    fun x hx y hy hadj' ↦
      normAdjFourCycle_nodup6_contra_wf h.hasNoNormAdjFourCycle (by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          repeat' constructor
          all_goals first
            | assumption
            | (apply Ne.symm; assumption)
            | exact ne_of_deg_ne_wf (G := G) (by omega)))
        eqr.symm epq.symm esp.symm ers.symm
        (by rcases hy with rfl | rfl; exacts [eqa, eqb.symm]) hadj'.symm
        (by rcases hx with rfl | rfl; exacts [era.symm, erb])
  have hp_ar : ¬ G.Adj p ar := hp_no _ (by simp)
  have hp_br : ¬ G.Adj p br := hp_no _ (by simp)
  have hp_aq : ¬ G.Adj p aq := hp_no _ (by simp)
  have hp_bq : ¬ G.Adj p bq := hp_no _ (by simp)
  have hr_ap : ¬ G.Adj r ap := hr_no _ (by simp)
  have hr_bp : ¬ G.Adj r bp := hr_no _ (by simp)
  have hr_aq : ¬ G.Adj r aq := hr_no _ (by simp)
  have hr_bq : ¬ G.Adj r bq := hr_no _ (by simp)
  have hq_ap : ¬ G.Adj q ap := hq_no _ (by simp)
  have hq_bp : ¬ G.Adj q bp := hq_no _ (by simp)
  have hq_ar : ¬ G.Adj q ar := hq_no _ (by simp)
  have hq_br : ¬ G.Adj q br := hq_no _ (by simp)
  have hpq00 : ¬ G.Adj ap aq := hno_p_q _ (by simp) _ (by simp)
  have hpq01 : ¬ G.Adj ap bq := hno_p_q _ (by simp) _ (by simp)
  have hpq10 : ¬ G.Adj bp aq := hno_p_q _ (by simp) _ (by simp)
  have hpq11 : ¬ G.Adj bp bq := hno_p_q _ (by simp) _ (by simp)
  have hrq00 : ¬ G.Adj ar aq := hno_r_q _ (by simp) _ (by simp)
  have hrq01 : ¬ G.Adj ar bq := hno_r_q _ (by simp) _ (by simp)
  have hrq10 : ¬ G.Adj br aq := hno_r_q _ (by simp) _ (by simp)
  have hrq11 : ¬ G.Adj br bq := hno_r_q _ (by simp) _ (by simp)
  have hpr_n : ¬ G.Adj p r := not_adj_of_cliqueFree_fi h.cliqueFree epq eqr
  have hapbp_n : ¬ G.Adj ap bp := not_adj_of_cliqueFree_fi h.cliqueFree epa.symm epb.symm
  have haqbq_n : ¬ G.Adj aq bq := not_adj_of_cliqueFree_fi h.cliqueFree eqa.symm eqb.symm
  have harbr_n : ¬ G.Adj ar br := not_adj_of_cliqueFree_fi h.cliqueFree era.symm erb.symm
  have hchord : ∀ u v : Fin 9, H.Adj u v → fig9aBaseGraph.Adj u v ∨
      (u ∈ ({0, 2} : Finset (Fin 9)) ∧ v ∈ ({3, 5} : Finset (Fin 9))) ∨
      (v ∈ ({0, 2} : Finset (Fin 9)) ∧ u ∈ ({3, 5} : Finset (Fin 9))) := by
    refine symm_adj_imp_wf (fun u v hP ↦ ?_) (fun u v hlt huv ↦ ?_)
    · rcases hP with h1 | h2 | h3
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h3)
    · change G.Adj (φ u) (φ v) at huv
      fin_cases u <;> fin_cases v
      all_goals try (exfalso; revert hlt; decide)
      all_goals dsimp [φ, l] at huv
      all_goals first
        | (refine Or.inl ?_; decide)
        | (refine Or.inr (Or.inl ?_); decide)
        | (exfalso; exact hpr_n huv) | (exfalso; exact hapbp_n huv)
        | (exfalso; exact haqbq_n huv) | (exfalso; exact harbr_n huv)
        | (exfalso; exact hp_ar huv) | (exfalso; exact hp_br huv)
        | (exfalso; exact hp_aq huv) | (exfalso; exact hp_bq huv)
        | (exfalso; exact hr_ap huv.symm) | (exfalso; exact hr_bp huv.symm)
        | (exfalso; exact hr_aq huv) | (exfalso; exact hr_bq huv)
        | (exfalso; exact hq_ap huv.symm) | (exfalso; exact hq_bp huv.symm)
        | (exfalso; exact hq_ar huv.symm) | (exfalso; exact hq_br huv.symm)
        | (exfalso; exact hpq00 huv) | (exfalso; exact hpq01 huv)
        | (exfalso; exact hpq10 huv) | (exfalso; exact hpq11 huv)
        | (exfalso; exact hrq00 huv) | (exfalso; exact hrq01 huv)
        | (exfalso; exact hrq10 huv) | (exfalso; exact hrq11 huv)
  have hdeg35 : ∀ v ∈ ({3, 5} : Finset (Fin 9)),
      (Finset.univ.filter fun u : Fin 9 ↦ u ∈ ({0, 2} : Finset (Fin 9)) ∧ H.Adj u v).card ≤ 1 := by
    intro v hv
    rcases by simpa using hv with rfl | rfl
    · exact card_filter_le_one_of_two_ext_nbrs hinj hadj {0, 2} (i := 3) dar
        (ne_of_deg_ne_wf (G := G) (by omega)) era.symm erac
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
    · exact card_filter_le_one_of_two_ext_nbrs hinj hadj {0, 2} (i := 5) dbr
        (ne_of_deg_ne_wf (G := G) (by omega)) erb ecrb.symm
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
  let e := buildFinIsoFi φ hinj hadj
  let f' : Fin 9 → ℕ := fun i ↦ a - b * (G.degree (φ i) - H.degree i)
  have h1 : a - b ≤ f' 1 := by
    have hd : 3 ≤ H.degree 1 := three_le_deg_of_adj_wf (v := 1) (u₁ := 0) (u₂ := 2) (u₃ := 8)
      (by decide) (by decide) (by decide)
      (hsub (by decide)) (hsub (by decide)) (hsub (by decide))
    dsimp [f']; rw [show φ 1 = p from rfl, dp]; exact sub_mul_four_sub_ge_one hd
  have h4 : a - b ≤ f' 4 := by
    have hd : 3 ≤ H.degree 4 := three_le_deg_of_adj_wf (v := 4) (u₁ := 3) (u₂ := 5) (u₃ := 8)
      (by decide) (by decide) (by decide)
      (hsub (by decide)) (hsub (by decide)) (hsub (by decide))
    dsimp [f']; rw [show φ 4 = r from rfl, dr]; exact sub_mul_four_sub_ge_one hd
  have h8 : a ≤ f' 8 := by
    have hd : 4 ≤ H.degree 8 := four_le_deg_of_adj_wf (v := 8) (u₁ := 1) (u₂ := 4) (u₃ := 6)
      (u₄ := 7) (by decide : [(1 : Fin 9), 4, 6, 7].Nodup)
      (hsub (by decide)) (hsub (by decide)) (hsub (by decide)) (hsub (by decide))
    dsimp [f']; rw [show φ 8 = q from rfl, dq]
    have h0 : 4 - H.degree 8 = 0 := by omega
    rw [h0, mul_zero, Nat.sub_zero]
  have hlo : ∀ i, a - 2 * b ≤ f' i := fun i ↦ by
    fin_cases i
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9aBaseGraph.Adj 0 1))
      dsimp [f']; rw [show φ 0 = ap from rfl, dap]; exact sub_mul_three_sub_ge_two hd
    · exact (Nat.sub_le_sub_left (by omega : b ≤ 2 * b) a).trans h1
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9aBaseGraph.Adj 2 1))
      dsimp [f']; rw [show φ 2 = bp from rfl, dbp]; exact sub_mul_three_sub_ge_two hd
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9aBaseGraph.Adj 3 4))
      dsimp [f']; rw [show φ 3 = ar from rfl, dar]; exact sub_mul_three_sub_ge_two hd
    · exact (Nat.sub_le_sub_left (by omega : b ≤ 2 * b) a).trans h4
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9aBaseGraph.Adj 5 4))
      dsimp [f']; rw [show φ 5 = br from rfl, dbr]; exact sub_mul_three_sub_ge_two hd
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9aBaseGraph.Adj 6 8))
      dsimp [f']; rw [show φ 6 = aq from rfl, daq]; exact sub_mul_three_sub_ge_two hd
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9aBaseGraph.Adj 7 8))
      dsimp [f']; rw [show φ 7 = bq from rfl, dbq]; exact sub_mul_three_sub_ge_two hd
    · exact (Nat.sub_le a (2 * b)).trans h8
  have h35 : ∀ v ∈ ({3, 5} : Finset (Fin 9)),
      (∃ u ∈ ({0, 2} : Finset (Fin 9)), H.Adj u v) → a - b ≤ f' v := fun v hv ⟨u, hu, huv⟩ ↦ by
    rcases by simpa using hv with rfl | rfl
    · have hne : (4 : Fin 9) ≠ u := by rcases by simpa using hu with rfl | rfl <;> decide
      have hd := two_le_deg_of_adj_wf (v := 3) (u₁ := 4) (u₂ := u) hne
        (hsub (by decide : fig9aBaseGraph.Adj 3 4)) huv.symm
      dsimp [f']; rw [show φ 3 = ar from rfl, dar]; exact sub_mul_three_sub_ge_one hd
    · have hne : (4 : Fin 9) ≠ u := by rcases by simpa using hu with rfl | rfl <;> decide
      have hd := two_le_deg_of_adj_wf (v := 5) (u₁ := 4) (u₂ := u) hne
        (hsub (by decide : fig9aBaseGraph.Adj 5 4)) huv.symm
      dsimp [f']; rw [show φ 5 = br from rfl, dbr]; exact sub_mul_three_sub_ge_one hd
  exact h.not_isReducible (S := Set.range φ) ⟨ap, 0, rfl⟩
    (isReducible_of_iso_colorable e
      (fun i ↦ (reducedListSize_buildFinIsoFi φ hinj hadj i).ge)
      (isMultiDpColorable_fig9a hsub hchord hdeg35 h.seven_mul_le h1 h4 h8 hlo h35))

/-- Lemma 4.8 case `(b)`: rules out `(4, 3, 5, 3)`–light–`(4, 3, 5, 3)` on a `(4, 4, 4, 4)`-face
via Figure 9 `(b)`. -/
theorem lemma48_tft {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f lp lq lr : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (hlp_deg : rotationFaceDegree G ρ lp = 4)
    (hlq_deg : rotationFaceDegree G ρ lq = 4) (hlr_deg : rotationFaceDegree G ρ lr = 4)
    (hlq_ne : lq ≠ f) (hlpq : lp ≠ lq) (hlqr : lq ≠ lr) (hlpr : lp ≠ lr)
    {p q r s : V} (hnd : [p, q, r, s].Nodup) (epq : G.Adj p q) (eqr : G.Adj q r)
    (ers : G.Adj r s) (esp : G.Adj s p) (espq : s(p, q) ∈ rotationFaceEdges G ρ f)
    (esqr : s(q, r) ∈ rotationFaceEdges G ρ f) (dp : G.degree p = 4) (dq : G.degree q = 4)
    (dr : G.degree r = 4) (ds : G.degree s = 4) (hlp_inc : FaceIncident G ρ p lp)
    (hlq_inc : FaceIncident G ρ q lq) (hlr_inc : FaceIncident G ρ r lr)
    (hlpT : IsFourThreeFiveThreeFace G ρ lp) (hlqL : IsLightFourFace G ρ lq)
    (hlqF : ¬ IsFourThreeFiveThreeFace G ρ lq) (hlrT : IsFourThreeFiveThreeFace G ρ lr) :
    False := by
  classical
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨ap, cp, bp, hndp, epa, epac, ecpb, epb, dap, dcp, dbp, hiap, hibp, _, _⟩ :=
    typeT_cycle_at hρ hmin2 dp hlpT hlp_inc
  obtain ⟨yq, v10, v9, hndq, eqy, ey10, e109, e9q, dyq, dv10, dv9, _, hiv10, hiv9, esqy, _⟩ :=
    typeF_cycle_at hρ hmin2 dq hlqL hlqF hlq_inc
  obtain ⟨ar, cr, br, hndr, era, erac, ecrb, erb, dar, dcr, dbr, hiar, hibr, _, _⟩ :=
    typeT_cycle_at hρ hmin2 dr hlrT hlr_inc
  obtain ⟨hpq, hpr, hps, hqr, hqs, hrs⟩ := nodup4_pts hnd
  have hap_ne_bp : ap ≠ bp := (nodup4_pts hndp).2.2.2.2.1
  have har_ne_br : ar ≠ br := (nodup4_pts hndr).2.2.2.2.1
  have hyq_out := typeF_y_not_on_4444 h hρ hf hlq_deg hlq_ne
    (nodup4_pts hndq).1 eqr ers esqr (by rw [Sym2.eq_swap]; exact espq) eqy esqy
  have hv10_ne_v9 : v10 ≠ v9 := (nodup4_pts hndq).2.2.2.2.2
  have hdisj : ∀ (x y : V) (lx ly : RotationFace G ρ), lx ≠ ly →
      rotationFaceDegree G ρ lx = 4 → rotationFaceDegree G ρ ly = 4 →
      G.degree x = 3 → FaceIncident G ρ x lx → FaceIncident G ρ y ly → x ≠ y :=
    fun _ _ lx ly hne hx hy dx hix hiy ↦ three_ne_of_diff_fourFace h hρ hne hx hy dx hix hiy
  have hap_ar := hdisj ap ar lp lr hlpr hlp_deg hlr_deg dap hiap hiar
  have hap_br := hdisj ap br lp lr hlpr hlp_deg hlr_deg dap hiap hibr
  have hbp_ar := hdisj bp ar lp lr hlpr hlp_deg hlr_deg dbp hibp hiar
  have hbp_br := hdisj bp br lp lr hlpr hlp_deg hlr_deg dbp hibp hibr
  have hap_v9 := hdisj ap v9 lp lq hlpq hlp_deg hlq_deg dap hiap hiv9
  have hap_v10 := hdisj ap v10 lp lq hlpq hlp_deg hlq_deg dap hiap hiv10
  have hbp_v9 := hdisj bp v9 lp lq hlpq hlp_deg hlq_deg dbp hibp hiv9
  have hbp_v10 := hdisj bp v10 lp lq hlpq hlp_deg hlq_deg dbp hibp hiv10
  have har_v9 := hdisj ar v9 lr lq hlqr.symm hlr_deg hlq_deg dar hiar hiv9
  have har_v10 := hdisj ar v10 lr lq hlqr.symm hlr_deg hlq_deg dar hiar hiv10
  have hbr_v9 := hdisj br v9 lr lq hlqr.symm hlr_deg hlq_deg dbr hibr hiv9
  have hbr_v10 := hdisj br v10 lr lq hlqr.symm hlr_deg hlq_deg dbr hibr hiv10
  let l : List V := [s, ap, bp, p, ar, r, br, q, v9, v10]
  let φ : Fin 10 → V := fun i ↦ l[i.1]
  have hnd10 : l.Nodup := by
    simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    repeat' constructor
    all_goals first
      | assumption
      | (apply Ne.symm; assumption)
      | exact ne_of_deg_ne_wf (G := G) (by omega)
  have hinj : Function.Injective φ := fin_inj_of_nodup_fi hnd10 rfl
  let H : SimpleGraph (Fin 10) := G.comap φ
  have hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ H.Adj i j := fun _ _ ↦ Iff.rfl
  have hsub : fig9bBaseGraph ≤ H :=
    fig9bBaseGraph_le_of esp ers.symm epq eqr.symm epa
      (show G.Adj p bp from epb.symm) (show G.Adj r ar from era) (show G.Adj r br from erb.symm)
      (show G.Adj q v9 from e9q.symm) (show G.Adj v9 v10 from e109.symm)
  have hndp4 : [s, q, ap, bp].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    repeat' constructor
    all_goals first
      | assumption
      | (apply Ne.symm; assumption)
      | exact ne_of_deg_ne_wf (G := G) (by omega)
  have hndr4 : [s, q, ar, br].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    repeat' constructor
    all_goals first
      | assumption
      | (apply Ne.symm; assumption)
      | exact ne_of_deg_ne_wf (G := G) (by omega)
  have hndq4 : [p, r, v9, yq].Nodup := by
    have h1 := hyq_out.2.2.2; have h2 := hyq_out.2.1; have h3 := (nodup4_pts hndq).2.2.2.2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    repeat' constructor
    all_goals first
      | assumption
      | (apply Ne.symm; assumption)
      | exact ne_of_deg_ne_wf (G := G) (by omega)
  have hp_no : ∀ z ∈ ({ar, r, br, v9, v10} : Set V), ¬ G.Adj p z := fun z hz ↦
    not_adj_of_four_nbrs dp hndp4 esp.symm epq epa epb.symm
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> first
        | assumption | exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> first
        | (apply Ne.symm; assumption) | exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> first
        | (apply Ne.symm; assumption) | exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> first
        | (apply Ne.symm; assumption) | exact ne_of_deg_ne_wf (G := G) (by omega))
  have hr_no : ∀ z ∈ ({ap, bp, v9, v10} : Set V), ¬ G.Adj r z := fun z hz ↦
    not_adj_of_four_nbrs dr hndr4 ers eqr.symm era erb.symm
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
      (by rcases hz with rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
  have hq_no : ∀ z ∈ ({s, ap, bp, ar, br, v10} : Set V), ¬ G.Adj q z := fun z hz ↦
    not_adj_of_four_nbrs dq hndq4 epq.symm eqr e9q.symm eqy
      (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | (apply Ne.symm; assumption) | exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | (apply Ne.symm; assumption) | exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | assumption | exact ne_of_deg_ne_wf (G := G) (by omega))
      (by
        have hys := hyq_out.2.2.1.symm; have hyv10 := (nodup4_pts hndq).2.2.2.1
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | assumption
            | (apply Ne.symm; assumption)
            | exact ne_of_deg_ne_wf (G := G) (by omega))
  have hno_s_v9 : ¬ G.Adj s v9 := fun hadj' ↦
    normAdjFourCycle_nodup6_contra_wf h.hasNoNormAdjFourCycle (by
      have hys := hyq_out.2.2.1.symm; have hyp := hyq_out.2.2.2.symm
      have hqy := (nodup4_pts hndq).1; have hqv10 := (nodup4_pts hndq).2.1
      have hqv9 := (nodup4_pts hndq).2.2.1; have hyv10 := (nodup4_pts hndq).2.2.2.1
      have hyv9 := (nodup4_pts hndq).2.2.2.2.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      repeat' constructor
      all_goals first
        | assumption
        | (apply Ne.symm; assumption)
        | exact ne_of_deg_ne_wf (G := G) (by omega))
      e9q.symm e109.symm ey10.symm eqy.symm hadj'.symm esp epq
  have hp_ar : ¬ G.Adj p ar := hp_no _ (by simp)
  have hp_r : ¬ G.Adj p r := hp_no _ (by simp)
  have hp_br : ¬ G.Adj p br := hp_no _ (by simp)
  have hp_v9 : ¬ G.Adj p v9 := hp_no _ (by simp)
  have hp_v10 : ¬ G.Adj p v10 := hp_no _ (by simp)
  have hr_ap : ¬ G.Adj r ap := hr_no _ (by simp)
  have hr_bp : ¬ G.Adj r bp := hr_no _ (by simp)
  have hr_v9 : ¬ G.Adj r v9 := hr_no _ (by simp)
  have hr_v10 : ¬ G.Adj r v10 := hr_no _ (by simp)
  have hq_s : ¬ G.Adj q s := hq_no _ (by simp)
  have hq_ap : ¬ G.Adj q ap := hq_no _ (by simp)
  have hq_bp : ¬ G.Adj q bp := hq_no _ (by simp)
  have hq_ar : ¬ G.Adj q ar := hq_no _ (by simp)
  have hq_br : ¬ G.Adj q br := hq_no _ (by simp)
  have hq_v10 : ¬ G.Adj q v10 := hq_no _ (by simp)
  have hsap := not_adj_of_cliqueFree_fi h.cliqueFree esp epa
  have hsbp := not_adj_of_cliqueFree_fi h.cliqueFree esp epb.symm
  have hsar := not_adj_of_cliqueFree_fi h.cliqueFree ers.symm era
  have hsbr := not_adj_of_cliqueFree_fi h.cliqueFree ers.symm erb.symm
  have hapbp := not_adj_of_cliqueFree_fi h.cliqueFree epa.symm epb.symm
  have harbr := not_adj_of_cliqueFree_fi h.cliqueFree era.symm erb.symm
  have hchord : ∀ u v : Fin 10, H.Adj u v → fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) ∨
      (u ∈ ({1, 2} : Finset (Fin 10)) ∧ v ∈ ({4, 6} : Finset (Fin 10))) ∨
      (v ∈ ({1, 2} : Finset (Fin 10)) ∧ u ∈ ({4, 6} : Finset (Fin 10))) := by
    refine symm_adj_imp_wf (fun u v hP ↦ ?_) (fun u v hlt huv ↦ ?_)
    · rcases hP with h1 | h2 | h3 | h4
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl (by rw [Sym2.eq_swap]; exact h2))
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))
    · change G.Adj (φ u) (φ v) at huv
      fin_cases u <;> fin_cases v
      all_goals try (exfalso; revert hlt; decide)
      all_goals dsimp [φ, l] at huv
      all_goals first
        | (refine Or.inl ?_; decide)
        | (refine Or.inr (Or.inl ?_); decide)
        | (refine Or.inr (Or.inr (Or.inl ?_)); decide)
        | (exfalso; exact hsap huv) | (exfalso; exact hsbp huv)
        | (exfalso; exact hsar huv) | (exfalso; exact hsbr huv)
        | (exfalso; exact hapbp huv) | (exfalso; exact harbr huv)
        | (exfalso; exact hno_s_v9 huv)
        | (exfalso; exact hp_ar huv) | (exfalso; exact hp_r huv)
        | (exfalso; exact hp_br huv) | (exfalso; exact hp_v9 huv)
        | (exfalso; exact hp_v10 huv)
        | (exfalso; exact hr_ap huv.symm) | (exfalso; exact hr_bp huv.symm)
        | (exfalso; exact hr_v9 huv) | (exfalso; exact hr_v10 huv)
        | (exfalso; exact hq_s huv.symm) | (exfalso; exact hq_ap huv.symm)
        | (exfalso; exact hq_bp huv.symm) | (exfalso; exact hq_ar huv.symm)
        | (exfalso; exact hq_br huv.symm) | (exfalso; exact hq_v10 huv)
        | (exfalso; exact h.no_333_path hap_v10 huv e109.symm dap dv9 dv10)
        | (exfalso; exact h.no_333_path hap_v9 huv e109 dap dv10 dv9)
        | (exfalso; exact h.no_333_path hbp_v10 huv e109.symm dbp dv9 dv10)
        | (exfalso; exact h.no_333_path hbp_v9 huv e109 dbp dv10 dv9)
        | (exfalso; exact h.no_333_path har_v10 huv e109.symm dar dv9 dv10)
        | (exfalso; exact h.no_333_path har_v9 huv e109 dar dv10 dv9)
        | (exfalso; exact h.no_333_path hbr_v10 huv e109.symm dbr dv9 dv10)
        | (exfalso; exact h.no_333_path hbr_v9 huv e109 dbr dv10 dv9)
  have hdeg12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (Finset.univ.filter fun v : Fin 10 ↦
        v ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj u v).card ≤ 1 := by
    intro u hu
    rcases by simpa using hu with rfl | rfl
    · simpa only [adj_comm] using card_filter_le_one_of_two_ext_nbrs hinj hadj {4, 6} (i := 1)
        dap (ne_of_deg_ne_wf (G := G) (by omega)) epa.symm epac
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
    · simpa only [adj_comm] using card_filter_le_one_of_two_ext_nbrs hinj hadj {4, 6} (i := 2)
        dbp (ne_of_deg_ne_wf (G := G) (by omega)) epb ecpb.symm
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
  have hdeg46 : ∀ v ∈ ({4, 6} : Finset (Fin 10)),
      (Finset.univ.filter fun u : Fin 10 ↦
        u ∈ ({1, 2} : Finset (Fin 10)) ∧ H.Adj u v).card ≤ 1 := by
    intro v hv
    rcases by simpa using hv with rfl | rfl
    · exact card_filter_le_one_of_two_ext_nbrs hinj hadj {1, 2} (i := 4) dar
        (ne_of_deg_ne_wf (G := G) (by omega)) era.symm erac
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
    · exact card_filter_le_one_of_two_ext_nbrs hinj hadj {1, 2} (i := 6) dbr
        (ne_of_deg_ne_wf (G := G) (by omega)) erb ecrb.symm
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
        (fun t ht ↦ by
          rcases by simpa using ht with rfl | rfl <;>
            exact ne_of_deg_ne_wf (G := G) (by dsimp [φ, l]; omega))
  let e := buildFinIsoFi φ hinj hadj
  let f' : Fin 10 → ℕ := fun i ↦ a - b * (G.degree (φ i) - H.degree i)
  have hf3 : a ≤ f' 3 := by
    have hd := four_le_deg_of_adj_wf (v := 3) (u₁ := 0) (u₂ := 1) (u₃ := 2) (u₄ := 7)
      (by decide : [(0 : Fin 10), 1, 2, 7].Nodup)
      (hsub (by decide)) (hsub (by decide)) (hsub (by decide)) (hsub (by decide))
    dsimp [f']; rw [show φ 3 = p from rfl, dp]
    have h0 : 4 - H.degree 3 = 0 := by omega
    rw [h0, mul_zero, Nat.sub_zero]
  have hf5 : a ≤ f' 5 := by
    have hd := four_le_deg_of_adj_wf (v := 5) (u₁ := 0) (u₂ := 4) (u₃ := 6) (u₄ := 7)
      (by decide : [(0 : Fin 10), 4, 6, 7].Nodup)
      (hsub (by decide)) (hsub (by decide)) (hsub (by decide)) (hsub (by decide))
    dsimp [f']; rw [show φ 5 = r from rfl, dr]
    have h0 : 4 - H.degree 5 = 0 := by omega
    rw [h0, mul_zero, Nat.sub_zero]
  have hf7 : a - b ≤ f' 7 := by
    have hd := three_le_deg_of_adj_wf (v := 7) (u₁ := 3) (u₂ := 5) (u₃ := 8)
      (by decide) (by decide) (by decide)
      (hsub (by decide : fig9bBaseGraph.Adj 7 3))
      (hsub (by decide : fig9bBaseGraph.Adj 7 5))
      (hsub (by decide : fig9bBaseGraph.Adj 7 8))
    dsimp [f']; rw [show φ 7 = q from rfl, dq]; exact sub_mul_four_sub_ge_one hd
  have hf8 : a - b ≤ f' 8 := by
    have hd := two_le_deg_of_adj_wf (v := 8) (u₁ := 7) (u₂ := 9) (by decide)
      (hsub (by decide : fig9bBaseGraph.Adj 8 7))
      (hsub (by decide : fig9bBaseGraph.Adj 8 9))
    dsimp [f']; rw [show φ 8 = v9 from rfl, dv9]; exact sub_mul_three_sub_ge_one hd
  have hflo : ∀ i, a - 2 * b ≤ f' i := fun i ↦ by
    fin_cases i
    · have hd := two_le_deg_of_adj_wf (v := 0) (u₁ := 3) (u₂ := 5) (by decide)
        (hsub (by decide : fig9bBaseGraph.Adj 0 3))
        (hsub (by decide : fig9bBaseGraph.Adj 0 5))
      dsimp [f']; rw [show φ 0 = s from rfl, ds]; exact sub_mul_four_sub_ge_two hd
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9bBaseGraph.Adj 1 3))
      dsimp [f']; rw [show φ 1 = ap from rfl, dap]; exact sub_mul_three_sub_ge_two hd
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9bBaseGraph.Adj 2 3))
      dsimp [f']; rw [show φ 2 = bp from rfl, dbp]; exact sub_mul_three_sub_ge_two hd
    · exact (Nat.sub_le a (2 * b)).trans hf3
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9bBaseGraph.Adj 4 5))
      dsimp [f']; rw [show φ 4 = ar from rfl, dar]; exact sub_mul_three_sub_ge_two hd
    · exact (Nat.sub_le a (2 * b)).trans hf5
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9bBaseGraph.Adj 6 5))
      dsimp [f']; rw [show φ 6 = br from rfl, dbr]; exact sub_mul_three_sub_ge_two hd
    · exact (Nat.sub_le_sub_left (by omega : b ≤ 2 * b) a).trans hf7
    · exact (Nat.sub_le_sub_left (by omega : b ≤ 2 * b) a).trans hf8
    · have hd := one_le_deg_of_adj_wf (hsub (by decide : fig9bBaseGraph.Adj 9 8))
      dsimp [f']; rw [show φ 9 = v10 from rfl, dv10]; exact sub_mul_three_sub_ge_two hd
  have hf09 : H.Adj 0 9 → a - b ≤ f' 0 ∧ a - b ≤ f' 9 := fun h09 ↦ by
    refine ⟨?_, ?_⟩
    · have hd := three_le_deg_of_adj_wf (v := 0) (u₁ := 3) (u₂ := 5) (u₃ := 9)
        (by decide) (by decide) (by decide)
        (hsub (by decide : fig9bBaseGraph.Adj 0 3))
        (hsub (by decide : fig9bBaseGraph.Adj 0 5)) h09
      dsimp [f']; rw [show φ 0 = s from rfl, ds]; exact sub_mul_four_sub_ge_one hd
    · have hd := two_le_deg_of_adj_wf (v := 9) (u₁ := 8) (u₂ := 0) (by decide)
        (hsub (by decide : fig9bBaseGraph.Adj 9 8)) h09.symm
      dsimp [f']; rw [show φ 9 = v10 from rfl, dv10]; exact sub_mul_three_sub_ge_one hd
  have hf12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (∃ v ∈ ({4, 6} : Finset (Fin 10)), H.Adj u v) → a - b ≤ f' u := fun u hu ⟨v, hv, huv⟩ ↦ by
    rcases by simpa using hu with rfl | rfl
    · have hne : (3 : Fin 10) ≠ v := by rcases by simpa using hv with rfl | rfl <;> decide
      have hd := two_le_deg_of_adj_wf (v := 1) (u₁ := 3) (u₂ := v) hne
        (hsub (by decide : fig9bBaseGraph.Adj 1 3)) huv
      dsimp [f']; rw [show φ 1 = ap from rfl, dap]; exact sub_mul_three_sub_ge_one hd
    · have hne : (3 : Fin 10) ≠ v := by rcases by simpa using hv with rfl | rfl <;> decide
      have hd := two_le_deg_of_adj_wf (v := 2) (u₁ := 3) (u₂ := v) hne
        (hsub (by decide : fig9bBaseGraph.Adj 2 3)) huv
      dsimp [f']; rw [show φ 2 = bp from rfl, dbp]; exact sub_mul_three_sub_ge_one hd
  have hf46 : ∀ v ∈ ({4, 6} : Finset (Fin 10)),
      (∃ u ∈ ({1, 2} : Finset (Fin 10)), H.Adj u v) → a - b ≤ f' v := fun v hv ⟨u, hu, huv⟩ ↦ by
    rcases by simpa using hv with rfl | rfl
    · have hne : (5 : Fin 10) ≠ u := by rcases by simpa using hu with rfl | rfl <;> decide
      have hd := two_le_deg_of_adj_wf (v := 4) (u₁ := 5) (u₂ := u) hne
        (hsub (by decide : fig9bBaseGraph.Adj 4 5)) huv.symm
      dsimp [f']; rw [show φ 4 = ar from rfl, dar]; exact sub_mul_three_sub_ge_one hd
    · have hne : (5 : Fin 10) ≠ u := by rcases by simpa using hu with rfl | rfl <;> decide
      have hd := two_le_deg_of_adj_wf (v := 6) (u₁ := 5) (u₂ := u) hne
        (hsub (by decide : fig9bBaseGraph.Adj 6 5)) huv.symm
      dsimp [f']; rw [show φ 6 = br from rfl, dbr]; exact sub_mul_three_sub_ge_one hd
  exact h.not_isReducible (S := Set.range φ) ⟨s, 0, rfl⟩
    (isReducible_of_iso_colorable e
      (fun i ↦ (reducedListSize_buildFinIsoFi φ hinj hadj i).ge)
      (isMultiDpColorable_fig9b hsub hchord hdeg12 hdeg46 h.seven_mul_le hf3 hf5 hf7 hf8 hflo
        hf09 hf12 hf46))

end CasesAB

end Papers.arxiv_2201_12028
