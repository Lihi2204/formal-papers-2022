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

public import Papers.arxiv_2201_12028.WeakFourFaceCases

/-!
# `(4, 4, 4, 4)`-Faces with Weak `4`-Vertices (Lemma 4.8)

Completion of Lemma 4.8 of Zhou–Zhu under standard Lean axioms:
cases `(c)`, `(d)`, `(e)` (`Figure 9`) and the main theorem
`IsMinimalCounterexample.at_most_two_weakFourVertex_on_4444_face`.

## Main declarations

* `Papers.arxiv_2201_12028.IsMinimalCounterexample.at_most_two_weakFourVertex_on_4444_face`:
  if a `(4, 4, 4, 4)`-face contains a weak `4`-vertex incident to a `(4, 3, 5, 3)`-face, then it
  contains at most two weak `4`-vertices (Lemma 4.8).

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Lemma 4.8: lines 789–825 and Figures `2.png` `(c)`, `3.png` `(d)`,
  `(e)`.

## Formalization notes

See `Papers/arxiv_2201_12028/WeakFourFaceErratum.lean` and `Papers/arxiv_2201_12028/README.md`
(`## Formalization Notes`) for the counterexample to the unqualified induced-subgraph claim at
line 808 (`fig9d` allows the chord `v₄–v₇`).
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph Equiv

section CasesCDE

private lemma nodup4_two4_two3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) (da : G.degree a = 4) (db : G.degree b = 4)
    (dc : G.degree c = 3) (dd : G.degree d = 3) : [a, b, c, d].Nodup := by
  have hac : a ≠ c := ne_of_deg_ne_wf (G := G) (by omega)
  have had : a ≠ d := ne_of_deg_ne_wf (G := G) (by omega)
  have hbc : b ≠ c := ne_of_deg_ne_wf (G := G) (by omega)
  have hbd : b ≠ d := ne_of_deg_ne_wf (G := G) (by omega)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩

private lemma nodup4_two4_three_fourPlus {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) (had : a ≠ d) (hbd : b ≠ d)
    (da : G.degree a = 4) (db : G.degree b = 4) (dc : G.degree c = 3) : [a, b, c, d].Nodup := by
  have hac : a ≠ c := ne_of_deg_ne_wf (G := G) (by omega)
  have hbc : b ≠ c := ne_of_deg_ne_wf (G := G) (by omega)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩

private lemma lemma48_ftt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f lp lq lr : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (hlp_deg : rotationFaceDegree G ρ lp = 4)
    (hlq_deg : rotationFaceDegree G ρ lq = 4) (hlr_deg : rotationFaceDegree G ρ lr = 4)
    (hlp_ne : lp ≠ f) (hlpq : lp ≠ lq) (hlqr : lq ≠ lr) (hlpr : lp ≠ lr)
    {p q r s : V} (hnd : [p, q, r, s].Nodup) (epq : G.Adj p q) (eqr : G.Adj q r)
    (ers : G.Adj r s) (esp : G.Adj s p) (espq : s(p, q) ∈ rotationFaceEdges G ρ f)
    (esps : s(p, s) ∈ rotationFaceEdges G ρ f) (dp : G.degree p = 4) (dq : G.degree q = 4)
    (dr : G.degree r = 4) (ds : G.degree s = 4) (hlp_inc : FaceIncident G ρ p lp)
    (hlq_inc : FaceIncident G ρ q lq) (hlr_inc : FaceIncident G ρ r lr)
    (hlpL : IsLightFourFace G ρ lp) (hlpF : ¬ IsFourThreeFiveThreeFace G ρ lp)
    (hlqT : IsFourThreeFiveThreeFace G ρ lq) (hlrT : IsFourThreeFiveThreeFace G ρ lr) : False := by
  classical
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨yp, v1, v2, hndp, epy, ey1, e12, e2p, dyp, dv1, dv2, _, hiv1, hiv2, espy, _⟩ :=
    typeF_cycle_at hρ hmin2 dp hlpL hlpF hlp_inc
  obtain ⟨v6, cq, v7, hndq, eq6, e6c, ec7, e7q, dv6, dcq, dv7, hiv6, hiv7, _, _⟩ :=
    typeT_cycle_at hρ hmin2 dq hlqT hlq_inc
  obtain ⟨v9, cr, v10, hndr, er9, e9c, ec10, e10r, dv9, dcr, dv10, hiv9, hiv10, _, _⟩ :=
    typeT_cycle_at hρ hmin2 dr hlrT hlr_inc
  obtain ⟨hpq, hpr, hps, hqr, hqs, hrs⟩ := nodup4_pts hnd
  have hyp_out := typeF_y_not_on_4444 h hρ hf hlp_deg hlp_ne
    (nodup4_pts hndp).1 epq eqr espq esps epy espy
  have hv1_ne_v2 : v1 ≠ v2 := (nodup4_pts hndp).2.2.2.2.2
  have hv6_ne_v7 : v6 ≠ v7 := (nodup4_pts hndq).2.2.2.2.1
  have hv9_ne_v10 : v9 ≠ v10 := (nodup4_pts hndr).2.2.2.2.1
  have hdisj : ∀ (x y : V) (lx ly : RotationFace G ρ), lx ≠ ly →
      rotationFaceDegree G ρ lx = 4 → rotationFaceDegree G ρ ly = 4 →
      G.degree x = 3 → FaceIncident G ρ x lx → FaceIncident G ρ y ly → x ≠ y :=
    fun _ _ lx ly hne hx hy dx hix hiy ↦ three_ne_of_diff_fourFace h hρ hne hx hy dx hix hiy
  have hv1_v6 := hdisj v1 v6 lp lq hlpq hlp_deg hlq_deg dv1 hiv1 hiv6
  have hv1_v7 := hdisj v1 v7 lp lq hlpq hlp_deg hlq_deg dv1 hiv1 hiv7
  have hv2_v6 := hdisj v2 v6 lp lq hlpq hlp_deg hlq_deg dv2 hiv2 hiv6
  have hv2_v7 := hdisj v2 v7 lp lq hlpq hlp_deg hlq_deg dv2 hiv2 hiv7
  have hv1_v9 := hdisj v1 v9 lp lr hlpr hlp_deg hlr_deg dv1 hiv1 hiv9
  have hv1_v10 := hdisj v1 v10 lp lr hlpr hlp_deg hlr_deg dv1 hiv1 hiv10
  have hv2_v9 := hdisj v2 v9 lp lr hlpr hlp_deg hlr_deg dv2 hiv2 hiv9
  have hv2_v10 := hdisj v2 v10 lp lr hlpr hlp_deg hlr_deg dv2 hiv2 hiv10
  have hv6_v9 := hdisj v6 v9 lq lr hlqr hlq_deg hlr_deg dv6 hiv6 hiv9
  have hv6_v10 := hdisj v6 v10 lq lr hlqr hlq_deg hlr_deg dv6 hiv6 hiv10
  have hv7_v9 := hdisj v7 v9 lq lr hlqr hlq_deg hlr_deg dv7 hiv7 hiv9
  have hv7_v10 := hdisj v7 v10 lq lr hlqr hlq_deg hlr_deg dv7 hiv7 hiv10
  let l : List V := [v1, v2, p, s, q, v6, v7, r, v9, v10]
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
  have hndp4 := nodup4_two4_three_fourPlus hqs (nodup4_pts hndp).2.2.2.2.1.symm
    hyp_out.2.1.symm hyp_out.2.2.2.symm dq ds dv2
  have hndq4 := nodup4_two4_two3 hpr hv6_ne_v7 dp dr dv6 dv7
  have hndr4 := nodup4_two4_two3 hqs hv9_ne_v10 dq ds dv9 dv10
  have hp_no : ∀ z ∈ ({v1, v6, v7, v9, v10} : Set V), ¬ G.Adj p z := fun z hz ↦
    not_adj_of_four_nbrs dp hndp4 epq esp.symm e2p.symm epy
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
      (by
        have hy1 := (nodup4_pts hndp).2.2.2.1.symm
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
          first
            | assumption
            | exact ne_of_deg_ne_wf (G := G) (by omega))
  have hq_no : ∀ z ∈ ({v1, v2, v9, v10} : Set V), ¬ G.Adj q z := fun z hz ↦
    not_adj_of_four_nbrs dq hndq4 epq.symm eqr eq6 e7q.symm
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
      (by rcases hz with rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
  have hr_no : ∀ z ∈ ({v1, v2, v6, v7} : Set V), ¬ G.Adj r z := fun z hz ↦
    not_adj_of_four_nbrs dr hndr4 eqr.symm ers er9 e10r.symm
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> assumption)
      (by rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  have hno_s_v1 : ¬ G.Adj s v1 := fun hadj' ↦
    normAdjFourCycle_nodup6_contra_wf h.hasNoNormAdjFourCycle (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      repeat' constructor
      all_goals first
        | assumption
        | (apply Ne.symm; assumption)
        | exact ne_of_deg_ne_wf (G := G) (by omega))
      esp epq eqr ers e2p.symm e12.symm hadj'.symm
  have hno_s_v6 : ¬ G.Adj s v6 := fun hadj' ↦
    normAdjFourCycle_nodup6_contra_wf h.hasNoNormAdjFourCycle (by
      have hqv6 := (nodup4_pts hndq).1; have hqc := (nodup4_pts hndq).2.1
      have hqv7 := (nodup4_pts hndq).2.2.1; have hv6c := (nodup4_pts hndq).2.2.2.1
      have hcv7 := (nodup4_pts hndq).2.2.2.2.2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      repeat' constructor
      all_goals first
        | assumption
        | (apply Ne.symm; assumption)
        | exact ne_of_deg_ne_wf (G := G) (by omega))
      eq6 e6c ec7 e7q hadj'.symm esp epq
  have hno_s_v7 : ¬ G.Adj s v7 := fun hadj' ↦
    normAdjFourCycle_nodup6_contra_wf h.hasNoNormAdjFourCycle (by
      have hqv6 := (nodup4_pts hndq).1; have hqc := (nodup4_pts hndq).2.1
      have hqv7 := (nodup4_pts hndq).2.2.1; have hv6c := (nodup4_pts hndq).2.2.2.1
      have hcv7 := (nodup4_pts hndq).2.2.2.2.2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      repeat' constructor
      all_goals first
        | assumption
        | (apply Ne.symm; assumption)
        | exact ne_of_deg_ne_wf (G := G) (by omega))
      e7q.symm ec7.symm e6c.symm eq6.symm hadj'.symm esp epq
  have hno_qr_ext : ∀ x ∈ ({v6, v7} : Set V), ∀ y ∈ ({v9, v10} : Set V), ¬ G.Adj x y :=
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
        eqr ers esp epq (by rcases hy with rfl | rfl; exacts [er9, e10r.symm]) hadj'.symm
        (by rcases hx with rfl | rfl; exacts [eq6.symm, e7q])
  have hp_v1 : ¬ G.Adj v1 p := not_symm_fi (hp_no _ (by simp))
  have hp_v6 : ¬ G.Adj p v6 := hp_no _ (by simp)
  have hp_v7 : ¬ G.Adj p v7 := hp_no _ (by simp)
  have hp_v9 : ¬ G.Adj p v9 := hp_no _ (by simp)
  have hp_v10 : ¬ G.Adj p v10 := hp_no _ (by simp)
  have hq_v1 : ¬ G.Adj v1 q := not_symm_fi (hq_no _ (by simp))
  have hq_v2 : ¬ G.Adj v2 q := not_symm_fi (hq_no _ (by simp))
  have hq_v9 : ¬ G.Adj q v9 := hq_no _ (by simp)
  have hq_v10 : ¬ G.Adj q v10 := hq_no _ (by simp)
  have hr_v1 : ¬ G.Adj v1 r := not_symm_fi (hr_no _ (by simp))
  have hr_v2 : ¬ G.Adj v2 r := not_symm_fi (hr_no _ (by simp))
  have hr_v6 : ¬ G.Adj v6 r := not_symm_fi (hr_no _ (by simp))
  have hr_v7 : ¬ G.Adj v7 r := not_symm_fi (hr_no _ (by simp))
  have h69 : ¬ G.Adj v6 v9 := hno_qr_ext _ (by simp) _ (by simp)
  have h610 : ¬ G.Adj v6 v10 := hno_qr_ext _ (by simp) _ (by simp)
  have h79 : ¬ G.Adj v7 v9 := hno_qr_ext _ (by simp) _ (by simp)
  have h710 : ¬ G.Adj v7 v10 := hno_qr_ext _ (by simp) _ (by simp)
  have hpr_n : ¬ G.Adj p r := not_adj_of_cliqueFree_fi h.cliqueFree epq eqr
  have hsq_n : ¬ G.Adj s q := not_adj_of_cliqueFree_fi h.cliqueFree esp epq
  have hsv2_n : ¬ G.Adj s v2 := not_adj_of_cliqueFree_fi h.cliqueFree esp e2p.symm
  have hsv9_n : ¬ G.Adj s v9 := not_adj_of_cliqueFree_fi h.cliqueFree ers.symm er9
  have hsv10_n : ¬ G.Adj s v10 := not_adj_of_cliqueFree_fi h.cliqueFree ers.symm e10r.symm
  have hv67_n : ¬ G.Adj v6 v7 := not_adj_of_cliqueFree_fi h.cliqueFree eq6.symm e7q.symm
  have hv910_n : ¬ G.Adj v9 v10 := not_adj_of_cliqueFree_fi h.cliqueFree er9.symm e10r.symm
  have hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ cor4p3p3pRightGraph.Adj i j := by
    refine adj_iff_of_lt_wf fun i j hlt ↦ ?_
    fin_cases i <;> fin_cases j
    all_goals try (exfalso; revert hlt; decide)
    all_goals dsimp [φ, l]
    all_goals first
      | (apply iff_of_true; swap; decide; first
          | exact e12 | exact e2p | exact esp.symm | exact epq | exact ers.symm
          | exact eq6 | exact e7q.symm | exact eqr | exact er9 | exact e10r.symm)
      | (apply iff_of_false; swap; decide)
    all_goals first
      | exact hpr_n | exact hsq_n | exact not_symm_fi hno_s_v1 | exact hno_s_v6 | exact hno_s_v7
      | exact not_symm_fi hsv2_n | exact hsv9_n | exact hsv10_n | exact hv67_n | exact hv910_n
      | exact hp_v1 | exact hp_v6 | exact hp_v7 | exact hp_v9 | exact hp_v10
      | exact hq_v1 | exact hq_v2 | exact hq_v9 | exact hq_v10
      | exact hr_v1 | exact hr_v2 | exact hr_v6 | exact hr_v7
      | exact h69 | exact h610 | exact h79 | exact h710
      | exact fun x ↦ h.no_333_path hv2_v6.symm x.symm e12 dv6 dv1 dv2
      | exact fun x ↦ h.no_333_path hv2_v7.symm x.symm e12 dv7 dv1 dv2
      | exact fun x ↦ h.no_333_path hv2_v9.symm x.symm e12 dv9 dv1 dv2
      | exact fun x ↦ h.no_333_path hv2_v10.symm x.symm e12 dv10 dv1 dv2
      | exact fun x ↦ h.no_333_path hv1_v6.symm x.symm e12.symm dv6 dv2 dv1
      | exact fun x ↦ h.no_333_path hv1_v7.symm x.symm e12.symm dv7 dv2 dv1
      | exact fun x ↦ h.no_333_path hv1_v9.symm x.symm e12.symm dv9 dv2 dv1
      | exact fun x ↦ h.no_333_path hv1_v10.symm x.symm e12.symm dv10 dv2 dv1
  let e := buildFinIsoFi φ hinj hadj
  have hf' : ∀ i : Fin 10,
      ![a - 2 * b, a - b, a - b, a - 2 * b, a, a - 2 * b, a - 2 * b, a, a - 2 * b, a - 2 * b] i ≤
        reducedListSize G a b (Set.range φ) (e i) := fun i ↦ by
    rw [show e = buildFinIsoFi φ hinj hadj from rfl, reducedListSize_buildFinIsoFi φ hinj hadj i]
    have hdeg : ∀ j : Fin 10, cor4p3p3pRightGraph.degree j = ![1, 2, 3, 2, 4, 1, 1, 4, 1, 1] j := by
      decide
    rw [hdeg i]
    fin_cases i <;> simp [φ, l, dv1, dv2, dp, ds, dq, dv6, dv7, dr, dv9, dv10] <;> omega
  exact h.not_isReducible (S := Set.range φ) ⟨v1, 0, rfl⟩
    (isReducible_of_iso_colorable e hf'
      (isMultiDpColorable_fig9c h.seven_mul_le fun _ ↦ le_rfl))

private lemma lemma48_fft {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f lp lq lr : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (hlp_deg : rotationFaceDegree G ρ lp = 4)
    (hlq_deg : rotationFaceDegree G ρ lq = 4) (hlr_deg : rotationFaceDegree G ρ lr = 4)
    (hlp_ne : lp ≠ f) (hlq_ne : lq ≠ f) (hlpq : lp ≠ lq) (hlqr : lq ≠ lr) (hlpr : lp ≠ lr)
    {p q r s : V} (hnd : [p, q, r, s].Nodup) (epq : G.Adj p q) (eqr : G.Adj q r)
    (ers : G.Adj r s) (esp : G.Adj s p) (espq : s(p, q) ∈ rotationFaceEdges G ρ f)
    (esqr : s(q, r) ∈ rotationFaceEdges G ρ f) (esps : s(p, s) ∈ rotationFaceEdges G ρ f)
    (dp : G.degree p = 4) (dq : G.degree q = 4) (dr : G.degree r = 4) (ds : G.degree s = 4)
    (hlp_inc : FaceIncident G ρ p lp) (hlq_inc : FaceIncident G ρ q lq)
    (hlr_inc : FaceIncident G ρ r lr) (hlpL : IsLightFourFace G ρ lp)
    (hlpF : ¬ IsFourThreeFiveThreeFace G ρ lp) (hlqL : IsLightFourFace G ρ lq)
    (hlqF : ¬ IsFourThreeFiveThreeFace G ρ lq) (hlrT : IsFourThreeFiveThreeFace G ρ lr) :
    False := by
  classical
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨yp, v1, v2, hndp, epy, ey1, e12, e2p, dyp, dv1, dv2, _, hiv1, hiv2, espy, _⟩ :=
    typeF_cycle_at hρ hmin2 dp hlpL hlpF hlp_inc
  obtain ⟨yq, v7, v6, hndq, eqy, ey7, e76, e6q, dyq, dv7, dv6, _, hiv7, hiv6, esqy, _⟩ :=
    typeF_cycle_at hρ hmin2 dq hlqL hlqF hlq_inc
  obtain ⟨v9, _, v10, hndr, er9, _, _, e10r, dv9, _, dv10, hiv9, hiv10, _, _⟩ :=
    typeT_cycle_at hρ hmin2 dr hlrT hlr_inc
  obtain ⟨hpq, hpr, hps, hqr, hqs, hrs⟩ := nodup4_pts hnd
  have hyp_out := typeF_y_not_on_4444 h hρ hf hlp_deg hlp_ne
    (nodup4_pts hndp).1 epq eqr espq esps epy espy
  have hyq_out := typeF_y_not_on_4444 h hρ hf hlq_deg hlq_ne
    (nodup4_pts hndq).1 eqr ers esqr (by rw [Sym2.eq_swap]; exact espq) eqy esqy
  have hv1_ne_v2 : v1 ≠ v2 := (nodup4_pts hndp).2.2.2.2.2
  have hv7_ne_v6 : v7 ≠ v6 := (nodup4_pts hndq).2.2.2.2.2
  have hv9_ne_v10 : v9 ≠ v10 := (nodup4_pts hndr).2.2.2.2.1
  have hdisj : ∀ (x y : V) (lx ly : RotationFace G ρ), lx ≠ ly →
      rotationFaceDegree G ρ lx = 4 → rotationFaceDegree G ρ ly = 4 →
      G.degree x = 3 → FaceIncident G ρ x lx → FaceIncident G ρ y ly → x ≠ y :=
    fun _ _ lx ly hne hx hy dx hix hiy ↦ three_ne_of_diff_fourFace h hρ hne hx hy dx hix hiy
  have hv1_v6 := hdisj v1 v6 lp lq hlpq hlp_deg hlq_deg dv1 hiv1 hiv6
  have hv1_v7 := hdisj v1 v7 lp lq hlpq hlp_deg hlq_deg dv1 hiv1 hiv7
  have hv2_v6 := hdisj v2 v6 lp lq hlpq hlp_deg hlq_deg dv2 hiv2 hiv6
  have hv2_v7 := hdisj v2 v7 lp lq hlpq hlp_deg hlq_deg dv2 hiv2 hiv7
  have hv1_v9 := hdisj v1 v9 lp lr hlpr hlp_deg hlr_deg dv1 hiv1 hiv9
  have hv1_v10 := hdisj v1 v10 lp lr hlpr hlp_deg hlr_deg dv1 hiv1 hiv10
  have hv2_v9 := hdisj v2 v9 lp lr hlpr hlp_deg hlr_deg dv2 hiv2 hiv9
  have hv2_v10 := hdisj v2 v10 lp lr hlpr hlp_deg hlr_deg dv2 hiv2 hiv10
  have hv6_v9 := hdisj v6 v9 lq lr hlqr hlq_deg hlr_deg dv6 hiv6 hiv9
  have hv6_v10 := hdisj v6 v10 lq lr hlqr hlq_deg hlr_deg dv6 hiv6 hiv10
  have hv7_v9 := hdisj v7 v9 lq lr hlqr hlq_deg hlr_deg dv7 hiv7 hiv9
  have hv7_v10 := hdisj v7 v10 lq lr hlqr hlq_deg hlr_deg dv7 hiv7 hiv10
  let l : List V := [v1, v2, p, s, q, v6, v7, r, v9, v10]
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
  have hndp4 := nodup4_two4_three_fourPlus hqs (nodup4_pts hndp).2.2.2.2.1.symm
    hyp_out.2.1.symm hyp_out.2.2.2.symm dq ds dv2
  have hndq4 := nodup4_two4_three_fourPlus hpr (nodup4_pts hndq).2.2.2.2.1.symm
    hyq_out.2.2.2.symm hyq_out.2.1.symm dp dr dv6
  have hndr4 := nodup4_two4_two3 hqs hv9_ne_v10 dq ds dv9 dv10
  have hp_no : ∀ z ∈ ({v1, v6, v7, v9, v10} : Set V), ¬ G.Adj p z := fun z hz ↦
    not_adj_of_four_nbrs dp hndp4 epq esp.symm e2p.symm epy
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
      (by
        have hy1 := (nodup4_pts hndp).2.2.2.1.symm
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
          first
            | assumption
            | exact ne_of_deg_ne_wf (G := G) (by omega))
  have hq_no : ∀ z ∈ ({v1, v2, v7, v9, v10} : Set V), ¬ G.Adj q z := fun z hz ↦
    not_adj_of_four_nbrs dq hndq4 epq.symm eqr e6q.symm eqy
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
      (by
        have hy7 := (nodup4_pts hndq).2.2.2.1.symm
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
          first
            | assumption
            | exact ne_of_deg_ne_wf (G := G) (by omega))
  have hr_no : ∀ z ∈ ({v1, v2, v6, v7} : Set V), ¬ G.Adj r z := fun z hz ↦
    not_adj_of_four_nbrs dr hndr4 eqr.symm ers er9 e10r.symm
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> assumption)
      (by rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  have hno_s_v1 : ¬ G.Adj s v1 := fun hadj' ↦
    normAdjFourCycle_nodup6_contra_wf h.hasNoNormAdjFourCycle (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      repeat' constructor
      all_goals first
        | assumption
        | (apply Ne.symm; assumption)
        | exact ne_of_deg_ne_wf (G := G) (by omega))
      esp epq eqr ers e2p.symm e12.symm hadj'.symm
  have hno_s_v6 : ¬ G.Adj s v6 := fun hadj' ↦
    normAdjFourCycle_nodup6_contra_wf h.hasNoNormAdjFourCycle (by
      have hqv6 := (nodup4_pts hndq).2.2.1; have hqv7 := (nodup4_pts hndq).2.1
      have hqy := (nodup4_pts hndq).1; have hyv7 := (nodup4_pts hndq).2.2.2.1
      have hyv6 := (nodup4_pts hndq).2.2.2.2.1; have hys := hyq_out.2.2.1.symm
      have hyp := hyq_out.2.2.2.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      repeat' constructor
      all_goals first
        | assumption
        | (apply Ne.symm; assumption)
        | exact ne_of_deg_ne_wf (G := G) (by omega))
      e6q.symm e76.symm ey7.symm eqy.symm hadj'.symm esp epq
  have hp_v1 : ¬ G.Adj v1 p := not_symm_fi (hp_no _ (by simp))
  have hp_v6 : ¬ G.Adj p v6 := hp_no _ (by simp)
  have hp_v7 : ¬ G.Adj p v7 := hp_no _ (by simp)
  have hp_v9 : ¬ G.Adj p v9 := hp_no _ (by simp)
  have hp_v10 : ¬ G.Adj p v10 := hp_no _ (by simp)
  have hq_v1 : ¬ G.Adj v1 q := not_symm_fi (hq_no _ (by simp))
  have hq_v2 : ¬ G.Adj v2 q := not_symm_fi (hq_no _ (by simp))
  have hq_v7 : ¬ G.Adj q v7 := hq_no _ (by simp)
  have hq_v9 : ¬ G.Adj q v9 := hq_no _ (by simp)
  have hq_v10 : ¬ G.Adj q v10 := hq_no _ (by simp)
  have hr_v1 : ¬ G.Adj v1 r := not_symm_fi (hr_no _ (by simp))
  have hr_v2 : ¬ G.Adj v2 r := not_symm_fi (hr_no _ (by simp))
  have hr_v6 : ¬ G.Adj v6 r := not_symm_fi (hr_no _ (by simp))
  have hr_v7 : ¬ G.Adj v7 r := not_symm_fi (hr_no _ (by simp))
  have hpr_n : ¬ G.Adj p r := not_adj_of_cliqueFree_fi h.cliqueFree epq eqr
  have hsq_n : ¬ G.Adj s q := not_adj_of_cliqueFree_fi h.cliqueFree esp epq
  have hsv2_n : ¬ G.Adj s v2 := not_adj_of_cliqueFree_fi h.cliqueFree esp e2p.symm
  have hsv9_n : ¬ G.Adj s v9 := not_adj_of_cliqueFree_fi h.cliqueFree ers.symm er9
  have hsv10_n : ¬ G.Adj s v10 := not_adj_of_cliqueFree_fi h.cliqueFree ers.symm e10r.symm
  have hv910_n : ¬ G.Adj v9 v10 := not_adj_of_cliqueFree_fi h.cliqueFree er9.symm e10r.symm
  have hadj_base : ∀ i j : Fin 10, s(i, j) ≠ s(3, 6) →
      (G.Adj (φ i) (φ j) ↔ cor4p3p3pLeftGraph.Adj i j) := by
    intro i j hne36
    have hsub' : ∀ u v : Fin 10, u < v → s(u, v) ≠ s(3, 6) →
        (G.Adj (φ u) (φ v) ↔ cor4p3p3pLeftGraph.Adj u v) := by
      intro u v hlt hne'
      fin_cases u <;> fin_cases v
      all_goals try (exfalso; revert hlt; decide)
      all_goals try (exfalso; exact hne' rfl)
      all_goals dsimp [φ, l]
      all_goals first
        | (apply iff_of_true; swap; decide; first
            | exact e12 | exact e2p | exact esp.symm | exact epq | exact ers.symm
            | exact e6q.symm | exact e76.symm | exact eqr | exact er9 | exact e10r.symm)
        | (apply iff_of_false; swap; decide)
      all_goals first
        | exact hpr_n | exact hsq_n | exact not_symm_fi hno_s_v1 | exact hno_s_v6
        | exact not_symm_fi hsv2_n | exact hsv9_n | exact hsv10_n | exact hv910_n
        | exact hp_v1 | exact hp_v6 | exact hp_v7 | exact hp_v9 | exact hp_v10
        | exact hq_v1 | exact hq_v2 | exact hq_v7 | exact hq_v9 | exact hq_v10
        | exact hr_v1 | exact hr_v2 | exact hr_v6 | exact hr_v7
        | exact fun x ↦ h.no_333_path hv2_v6.symm x.symm e12 dv6 dv1 dv2
        | exact fun x ↦ h.no_333_path hv2_v7.symm x.symm e12 dv7 dv1 dv2
        | exact fun x ↦ h.no_333_path hv2_v9.symm x.symm e12 dv9 dv1 dv2
        | exact fun x ↦ h.no_333_path hv2_v10.symm x.symm e12 dv10 dv1 dv2
        | exact fun x ↦ h.no_333_path hv1_v6.symm x.symm e12.symm dv6 dv2 dv1
        | exact fun x ↦ h.no_333_path hv1_v7.symm x.symm e12.symm dv7 dv2 dv1
        | exact fun x ↦ h.no_333_path hv1_v9.symm x.symm e12.symm dv9 dv2 dv1
        | exact fun x ↦ h.no_333_path hv1_v10.symm x.symm e12.symm dv10 dv2 dv1
        | exact fun x ↦ h.no_333_path hv7_v9 e76 x dv7 dv6 dv9
        | exact fun x ↦ h.no_333_path hv7_v10 e76 x dv7 dv6 dv10
        | exact fun x ↦ h.no_333_path hv6_v9 e76.symm x dv6 dv7 dv9
        | exact fun x ↦ h.no_333_path hv6_v10 e76.symm x dv6 dv7 dv10
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hsub' i j hij hne36
    · simp
    · simpa only [adj_comm] using hsub' j i hij (by rw [Sym2.eq_swap]; exact hne36)
  by_cases h36 : G.Adj s v7
  · have hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ fig9dChordGraph.Adj i j := fun i j ↦ by
      by_cases hne36 : s(i, j) = s(3, 6)
      · rcases Sym2.eq_iff.mp hne36 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact iff_of_true h36 (by decide)
        · exact iff_of_true h36.symm (by decide)
      · simp only [fig9dChordGraph_adj, hne36, or_false]; exact hadj_base i j hne36
    let e := buildFinIsoFi φ hinj hadj
    have hf' : ∀ i : Fin 10,
        ![a - 2 * b, a - b, a - b, a - b, a - b, a - b, a - b, a, a - 2 * b, a - 2 * b] i ≤
          reducedListSize G a b (Set.range φ) (e i) := fun i ↦ by
      rw [show e = buildFinIsoFi φ hinj hadj from rfl, reducedListSize_buildFinIsoFi φ hinj hadj i]
      have hdeg : ∀ j : Fin 10, fig9dChordGraph.degree j = ![1, 2, 3, 3, 3, 2, 2, 4, 1, 1] j := by
        decide
      rw [hdeg i]
      fin_cases i <;> simp [φ, l, dv1, dv2, dp, ds, dq, dv6, dv7, dr, dv9, dv10] <;> omega
    exact h.not_isReducible (S := Set.range φ) ⟨v1, 0, rfl⟩
      (isReducible_of_iso_colorable e hf'
        (isMultiDpColorable_fig9d_chord h.seven_mul_le fun _ ↦ le_rfl))
  · have hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ cor4p3p3pLeftGraph.Adj i j := fun i j ↦ by
      by_cases hne36 : s(i, j) = s(3, 6)
      · rcases Sym2.eq_iff.mp hne36 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact iff_of_false (by simpa [φ, l] using h36) (by decide)
        · exact iff_of_false (by simpa [φ, l] using not_symm_fi h36) (by decide)
      · exact hadj_base i j hne36
    let e := buildFinIsoFi φ hinj hadj
    have hf' : ∀ i : Fin 10,
        ![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - b, a - 2 * b, a, a - 2 * b, a - 2 * b] i ≤
          reducedListSize G a b (Set.range φ) (e i) := fun i ↦ by
      rw [show e = buildFinIsoFi φ hinj hadj from rfl, reducedListSize_buildFinIsoFi φ hinj hadj i]
      have hdeg : ∀ j : Fin 10,
          cor4p3p3pLeftGraph.degree j = ![1, 2, 3, 2, 3, 2, 1, 4, 1, 1] j := by decide
      rw [hdeg i]
      fin_cases i <;> simp [φ, l, dv1, dv2, dp, ds, dq, dv6, dv7, dr, dv9, dv10] <;> omega
    exact h.not_isReducible (S := Set.range φ) ⟨v1, 0, rfl⟩
      (isReducible_of_iso_colorable e hf'
        (isMultiDpColorable_fig9d_no_chord h.seven_mul_le fun _ ↦ le_rfl))

private lemma lemma48_ftf {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f lp lq lr : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (hlp_deg : rotationFaceDegree G ρ lp = 4)
    (hlq_deg : rotationFaceDegree G ρ lq = 4) (hlr_deg : rotationFaceDegree G ρ lr = 4)
    (hlp_ne : lp ≠ f) (hlr_ne : lr ≠ f) (hlpq : lp ≠ lq) (hlqr : lq ≠ lr) (hlpr : lp ≠ lr)
    {p q r s : V} (hnd : [p, q, r, s].Nodup) (epq : G.Adj p q) (eqr : G.Adj q r)
    (ers : G.Adj r s) (esp : G.Adj s p) (espq : s(p, q) ∈ rotationFaceEdges G ρ f)
    (esqr : s(q, r) ∈ rotationFaceEdges G ρ f) (esrs : s(r, s) ∈ rotationFaceEdges G ρ f)
    (esps : s(p, s) ∈ rotationFaceEdges G ρ f) (dp : G.degree p = 4) (dq : G.degree q = 4)
    (dr : G.degree r = 4) (ds : G.degree s = 4) (hlp_inc : FaceIncident G ρ p lp)
    (hlq_inc : FaceIncident G ρ q lq) (hlr_inc : FaceIncident G ρ r lr)
    (hlpL : IsLightFourFace G ρ lp) (hlpF : ¬ IsFourThreeFiveThreeFace G ρ lp)
    (hlqT : IsFourThreeFiveThreeFace G ρ lq) (hlrL : IsLightFourFace G ρ lr)
    (hlrF : ¬ IsFourThreeFiveThreeFace G ρ lr) : False := by
  classical
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨yp, v7, v6, hndp, epy, ey7, e76, e6p, dyp, dv7, dv6, _, hiv7, hiv6, espy, _⟩ :=
    typeF_cycle_at hρ hmin2 dp hlpL hlpF hlp_inc
  obtain ⟨v3, _, v4, hndq, eq3, _, _, e4q, dv3, _, dv4, hiv3, hiv4, _, _⟩ :=
    typeT_cycle_at hρ hmin2 dq hlqT hlq_inc
  obtain ⟨yr, v9, v8, hndr, ery, ey9, e98, e8r, dyr, dv9, dv8, _, hiv9, hiv8, esry, _⟩ :=
    typeF_cycle_at hρ hmin2 dr hlrL hlrF hlr_inc
  obtain ⟨hpq, hpr, hps, hqr, hqs, hrs⟩ := nodup4_pts hnd
  have hyp_out := typeF_y_not_on_4444 h hρ hf hlp_deg hlp_ne
    (nodup4_pts hndp).1 epq eqr espq esps epy espy
  have hyr_out := typeF_y_not_on_4444 h hρ hf hlr_deg hlr_ne
    (nodup4_pts hndr).1 ers esp esrs (by rw [Sym2.eq_swap]; exact esqr) ery esry
  have hv7_ne_v6 : v7 ≠ v6 := (nodup4_pts hndp).2.2.2.2.2
  have hv3_ne_v4 : v3 ≠ v4 := (nodup4_pts hndq).2.2.2.2.1
  have hv9_ne_v8 : v9 ≠ v8 := (nodup4_pts hndr).2.2.2.2.2
  have hdisj : ∀ (x y : V) (lx ly : RotationFace G ρ), lx ≠ ly →
      rotationFaceDegree G ρ lx = 4 → rotationFaceDegree G ρ ly = 4 →
      G.degree x = 3 → FaceIncident G ρ x lx → FaceIncident G ρ y ly → x ≠ y :=
    fun _ _ lx ly hne hx hy dx hix hiy ↦ three_ne_of_diff_fourFace h hρ hne hx hy dx hix hiy
  have hv6_v3 := hdisj v6 v3 lp lq hlpq hlp_deg hlq_deg dv6 hiv6 hiv3
  have hv6_v4 := hdisj v6 v4 lp lq hlpq hlp_deg hlq_deg dv6 hiv6 hiv4
  have hv7_v3 := hdisj v7 v3 lp lq hlpq hlp_deg hlq_deg dv7 hiv7 hiv3
  have hv7_v4 := hdisj v7 v4 lp lq hlpq hlp_deg hlq_deg dv7 hiv7 hiv4
  have hv6_v8 := hdisj v6 v8 lp lr hlpr hlp_deg hlr_deg dv6 hiv6 hiv8
  have hv6_v9 := hdisj v6 v9 lp lr hlpr hlp_deg hlr_deg dv6 hiv6 hiv9
  have hv7_v8 := hdisj v7 v8 lp lr hlpr hlp_deg hlr_deg dv7 hiv7 hiv8
  have hv7_v9 := hdisj v7 v9 lp lr hlpr hlp_deg hlr_deg dv7 hiv7 hiv9
  have hv3_v8 := hdisj v3 v8 lq lr hlqr hlq_deg hlr_deg dv3 hiv3 hiv8
  have hv3_v9 := hdisj v3 v9 lq lr hlqr hlq_deg hlr_deg dv3 hiv3 hiv9
  have hv4_v8 := hdisj v4 v8 lq lr hlqr hlq_deg hlr_deg dv4 hiv4 hiv8
  have hv4_v9 := hdisj v4 v9 lq lr hlqr hlq_deg hlr_deg dv4 hiv4 hiv9
  let l : List V := [p, r, v3, v4, q, v6, v7, v8, v9]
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
  have hndp4 := nodup4_two4_three_fourPlus hqs (nodup4_pts hndp).2.2.2.2.1.symm
    hyp_out.2.1.symm hyp_out.2.2.2.symm dq ds dv6
  have hndr4 := nodup4_two4_three_fourPlus hqs (nodup4_pts hndr).2.2.2.2.1.symm
    hyr_out.2.2.2.symm hyr_out.2.1.symm dq ds dv8
  have hndq4 := nodup4_two4_two3 hpr hv3_ne_v4 dp dr dv3 dv4
  have hp_no : ∀ z ∈ ({v3, v4, v7, v8, v9} : Set V), ¬ G.Adj p z := fun z hz ↦
    not_adj_of_four_nbrs dp hndp4 epq esp.symm e6p.symm epy
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
      (by
        have hy7 := (nodup4_pts hndp).2.2.2.1.symm
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
          first
            | assumption
            | exact ne_of_deg_ne_wf (G := G) (by omega))
  have hr_no : ∀ z ∈ ({v3, v4, v6, v7, v9} : Set V), ¬ G.Adj r z := fun z hz ↦
    not_adj_of_four_nbrs dr hndr4 eqr.symm ers e8r.symm ery
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        have hy9 := (nodup4_pts hndr).2.2.2.1.symm
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
          first
            | assumption
            | exact ne_of_deg_ne_wf (G := G) (by omega))
  have hq_no : ∀ z ∈ ({v6, v7, v8, v9} : Set V), ¬ G.Adj q z := fun z hz ↦
    not_adj_of_four_nbrs dq hndq4 epq.symm eqr eq3 e4q.symm
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;> exact ne_of_deg_ne_wf (G := G) (by omega))
      (by rcases hz with rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
      (by rcases hz with rfl | rfl | rfl | rfl <;>
        first | assumption | (apply Ne.symm; assumption))
  have hp_v3 : ¬ G.Adj p v3 := hp_no _ (by simp)
  have hp_v4 : ¬ G.Adj p v4 := hp_no _ (by simp)
  have hp_v7 : ¬ G.Adj p v7 := hp_no _ (by simp)
  have hp_v8 : ¬ G.Adj p v8 := hp_no _ (by simp)
  have hp_v9 : ¬ G.Adj p v9 := hp_no _ (by simp)
  have hr_v3 : ¬ G.Adj r v3 := hr_no _ (by simp)
  have hr_v4 : ¬ G.Adj r v4 := hr_no _ (by simp)
  have hr_v6 : ¬ G.Adj r v6 := hr_no _ (by simp)
  have hr_v7 : ¬ G.Adj r v7 := hr_no _ (by simp)
  have hr_v9 : ¬ G.Adj r v9 := hr_no _ (by simp)
  have hq_v6 : ¬ G.Adj q v6 := hq_no _ (by simp)
  have hq_v7 : ¬ G.Adj q v7 := hq_no _ (by simp)
  have hq_v8 : ¬ G.Adj q v8 := hq_no _ (by simp)
  have hq_v9 : ¬ G.Adj q v9 := hq_no _ (by simp)
  have hpr_n : ¬ G.Adj p r := not_adj_of_cliqueFree_fi h.cliqueFree epq eqr
  have hv34_n : ¬ G.Adj v3 v4 := not_adj_of_cliqueFree_fi h.cliqueFree eq3.symm e4q.symm
  have hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ fig9eGraph.Adj i j := by
    refine adj_iff_of_lt_wf fun i j hlt ↦ ?_
    fin_cases i <;> fin_cases j
    all_goals try (exfalso; revert hlt; decide)
    all_goals dsimp [φ, l]
    all_goals first
      | (apply iff_of_true; swap; decide; first
          | exact epq | exact eqr.symm | exact eq3.symm | exact e4q
          | exact e6p.symm | exact e76.symm | exact e8r.symm | exact e98.symm)
      | (apply iff_of_false; swap; decide)
    all_goals first
      | exact hpr_n | exact hv34_n
      | exact hp_v3 | exact hp_v4 | exact hp_v7 | exact hp_v8 | exact hp_v9
      | exact hr_v3 | exact hr_v4 | exact hr_v6 | exact hr_v7 | exact hr_v9
      | exact hq_v6 | exact hq_v7 | exact hq_v8 | exact hq_v9
      | exact fun x ↦ h.no_333_path hv7_v3 e76 x.symm dv7 dv6 dv3
      | exact fun x ↦ h.no_333_path hv7_v4 e76 x.symm dv7 dv6 dv4
      | exact fun x ↦ h.no_333_path hv6_v3 e76.symm x.symm dv6 dv7 dv3
      | exact fun x ↦ h.no_333_path hv6_v4 e76.symm x.symm dv6 dv7 dv4
      | exact fun x ↦ h.no_333_path hv7_v8 e76 x dv7 dv6 dv8
      | exact fun x ↦ h.no_333_path hv7_v9 e76 x dv7 dv6 dv9
      | exact fun x ↦ h.no_333_path hv6_v8 e76.symm x dv6 dv7 dv8
      | exact fun x ↦ h.no_333_path hv6_v9 e76.symm x dv6 dv7 dv9
      | exact fun x ↦ h.no_333_path hv3_v9.symm e98 x.symm dv9 dv8 dv3
      | exact fun x ↦ h.no_333_path hv4_v9.symm e98 x.symm dv9 dv8 dv4
      | exact fun x ↦ h.no_333_path hv3_v8.symm e98.symm x.symm dv8 dv9 dv3
      | exact fun x ↦ h.no_333_path hv4_v8.symm e98.symm x.symm dv8 dv9 dv4
  let e := buildFinIsoFi φ hinj hadj
  have hf' : ∀ i : Fin 9,
      ![a - 2 * b, a - 2 * b, a - 2 * b, a - 2 * b, a, a - b, a - 2 * b, a - b, a - 2 * b] i ≤
        reducedListSize G a b (Set.range φ) (e i) := fun i ↦ by
    rw [show e = buildFinIsoFi φ hinj hadj from rfl, reducedListSize_buildFinIsoFi φ hinj hadj i]
    have hdeg : ∀ j : Fin 9, fig9eGraph.degree j = ![2, 2, 1, 1, 4, 2, 1, 2, 1] j := by decide
    rw [hdeg i]
    fin_cases i <;> simp [φ, l, dp, dr, dv3, dv4, dq, dv6, dv7, dv8, dv9] <;> omega
  exact h.not_isReducible (S := Set.range φ) ⟨p, 0, rfl⟩
    (isReducible_of_iso_colorable e hf'
      (isMultiDpColorable_fig9e h.seven_mul_le fun _ ↦ le_rfl))

end CasesCDE

section MainLemma48

private lemma ordered_weak_triple_on_4444 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) [DecidablePred (IsWeakFourVertex G ρ)]
    (hcard : 3 ≤ ((rotationFaceDarts G ρ f).filter
      fun d : G.Dart ↦ IsWeakFourVertex G ρ d.fst).card)
    {w₀ : V} (hw₀_inc : FaceIncident G ρ w₀ f) (hw₀_wk : IsWeakFourVertex G ρ w₀)
    (hw₀_4353 : ∃ l : RotationFace G ρ, FaceIncident G ρ w₀ l ∧ IsFourThreeFiveThreeFace G ρ l) :
    ∃ p q r s : V,
      [p, q, r, s].Nodup ∧
      G.Adj p q ∧ G.Adj q r ∧ G.Adj r s ∧ G.Adj s p ∧
      s(p, q) ∈ rotationFaceEdges G ρ f ∧ s(q, r) ∈ rotationFaceEdges G ρ f ∧
      s(r, s) ∈ rotationFaceEdges G ρ f ∧ s(p, s) ∈ rotationFaceEdges G ρ f ∧
      IsWeakFourVertex G ρ p ∧ IsWeakFourVertex G ρ q ∧ IsWeakFourVertex G ρ r ∧
      ((∃ l : RotationFace G ρ, FaceIncident G ρ p l ∧ IsFourThreeFiveThreeFace G ρ l) ∨
        (∃ l : RotationFace G ρ, FaceIncident G ρ q l ∧ IsFourThreeFiveThreeFace G ρ l) ∨
        (∃ l : RotationFace G ρ, FaceIncident G ρ r l ∧ IsFourThreeFiveThreeFace G ρ l)) := by
  classical
  obtain ⟨d₀, hd₀, rfl⟩ := faceIncident_iff.mp hw₀_inc
  obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  obtain ⟨hcl, h01, h12, h23, h30, n01, n02, n03, n12, n13, n23, hdarts⟩ :=
    fourFace_spec hρ hmin2 hf
  let d₁ := rotationFacePerm G ρ d₀
  let d₂ := rotationFacePerm G ρ d₁
  let d₃ := rotationFacePerm G ρ d₂
  let v₀ := d₀.fst; let v₁ := d₁.fst; let v₂ := d₂.fst; let v₃ := d₃.fst
  have e01 : G.Adj v₀ v₁ := by dsimp only [v₀, v₁, d₁]; rw [← h01]; exact d₀.adj
  have e12 : G.Adj v₁ v₂ := by dsimp only [v₁, v₂, d₁, d₂]; rw [← h12]; exact d₁.adj
  have e23 : G.Adj v₂ v₃ := by dsimp only [v₂, v₃, d₂, d₃]; rw [← h23]; exact d₂.adj
  have e30 : G.Adj v₃ v₀ := by dsimp only [v₃, v₀, d₃]; rw [← h30]; exact d₃.adj
  have es01 : s(v₀, v₁) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) :=
    (mem_rotationFaceEdges_iff G ρ).mpr ⟨d₀, hd₀, by dsimp only [v₀, v₁, d₁]; rw [← h01]⟩
  have es12 : s(v₁, v₂) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) :=
    (mem_rotationFaceEdges_iff G ρ).mpr
      ⟨d₁, by rw [hdarts]; simp [d₁], by dsimp only [v₁, v₂, d₁, d₂]; rw [← h12]⟩
  have es23 : s(v₂, v₃) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) :=
    (mem_rotationFaceEdges_iff G ρ).mpr
      ⟨d₂, by rw [hdarts]; simp [d₁, d₂], by dsimp only [v₂, v₃, d₂, d₃]; rw [← h23]⟩
  have es30 : s(v₃, v₀) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) :=
    (mem_rotationFaceEdges_iff G ρ).mpr
      ⟨d₃, by rw [hdarts]; simp [d₁, d₂, d₃], by dsimp only [v₃, v₀, d₃]; rw [← h30]⟩
  have hcnt : ((rotationFaceDarts G ρ (rotationFaceOf G ρ d₀)).filter
      fun d ↦ IsWeakFourVertex G ρ d.fst).card =
      (if IsWeakFourVertex G ρ v₀ then 1 else 0) +
      (if IsWeakFourVertex G ρ v₁ then 1 else 0) +
      (if IsWeakFourVertex G ρ v₂ then 1 else 0) +
      (if IsWeakFourVertex G ρ v₃ then 1 else 0) := by
    rw [hdarts]
    exact card_four_distinct_filter_fi (fun d : G.Dart ↦ IsWeakFourVertex G ρ d.fst)
      (fun x ↦ n01 (congrArg (fun d : G.Dart ↦ d.fst) x))
      (fun x ↦ n02 (congrArg (fun d : G.Dart ↦ d.fst) x))
      (fun x ↦ n03 (congrArg (fun d : G.Dart ↦ d.fst) x))
      (fun x ↦ n12 (congrArg (fun d : G.Dart ↦ d.fst) x))
      (fun x ↦ n13 (congrArg (fun d : G.Dart ↦ d.fst) x))
      (fun x ↦ n23 (congrArg (fun d : G.Dart ↦ d.fst) x))
  rw [hcnt] at hcard
  have h02' : v₀ ≠ v₂ := n02
  have h13' : v₁ ≠ v₃ := n13
  by_cases w1 : IsWeakFourVertex G ρ v₁ <;> by_cases w2 : IsWeakFourVertex G ρ v₂ <;>
    by_cases w3 : IsWeakFourVertex G ρ v₃
  all_goals simp only [v₀, hw₀_wk, w1, w2, w3, ↓reduceIte] at hcard
  · exact ⟨v₀, v₁, v₂, v₃, by simp [e01.ne, h02', e30.ne.symm, e12.ne, h13', e23.ne],
      e01, e12, e23, e30, es01, es12, es23, by rw [Sym2.eq_swap]; exact es30,
      hw₀_wk, w1, w2, Or.inl hw₀_4353⟩
  · exact ⟨v₀, v₁, v₂, v₃, by simp [e01.ne, h02', e30.ne.symm, e12.ne, h13', e23.ne],
      e01, e12, e23, e30, es01, es12, es23, by rw [Sym2.eq_swap]; exact es30,
      hw₀_wk, w1, w2, Or.inl hw₀_4353⟩
  · exact ⟨v₃, v₀, v₁, v₂, by simp [e30.ne, h13'.symm, e23.ne.symm, e01.ne, h02', e12.ne],
      e30, e01, e12, e23, es30, es01, es12, by rw [Sym2.eq_swap]; exact es23,
      w3, hw₀_wk, w1, Or.inr (Or.inl hw₀_4353)⟩
  · omega
  · exact ⟨v₂, v₃, v₀, v₁, by simp [e23.ne, h02'.symm, e12.ne.symm, e30.ne, h13'.symm, e01.ne],
      e23, e30, e01, e12, es23, es30, es01, by rw [Sym2.eq_swap]; exact es12,
      w2, w3, hw₀_wk, Or.inr (Or.inr hw₀_4353)⟩
  all_goals omega

private lemma degree_eq_four_of_4444_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {f : RotationFace G ρ}
    (hf4444 : IsFourFourFourFourFace G ρ f) {p q r s : V} (hp : FaceIncident G ρ p f)
    (hq : FaceIncident G ρ q f) (hr : FaceIncident G ρ r f) (hs : FaceIncident G ρ s f) :
    G.degree p = 4 ∧ G.degree q = 4 ∧ G.degree r = 4 ∧ G.degree s = 4 := by
  have hall : ∀ u : V, FaceIncident G ρ u f → G.degree u = 4 := fun u hinc ↦ by
    obtain ⟨du, hdu, hfst⟩ := faceIncident_iff.mp hinc
    obtain ⟨hf4, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourFourFace_iff.mp hf4444)
    obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
    rw [(fourFace_spec hρ hmin2 hf4).2.2.2.2.2.2.2.2.2.2.2] at hdu
    rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using hdu with
      rfl | rfl | rfl | rfl <;>
    · rw [← hfst]; rcases hdeg with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> assumption
  exact ⟨hall p hp, hall q hq, hall r hr, hall s hs⟩

/-- Lemma 4.8: if a `(4, 4, 4, 4)`-face contains a weak `4`-vertex
incident to a `(4, 3, 5, 3)`-face, then it contains at most two weak `4`-vertices. -/
theorem IsMinimalCounterexample.at_most_two_weakFourVertex_on_4444_face {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {f : RotationFace G ρ} (hf4444 : IsFourFourFourFourFace G ρ f)
    {w₀ : V} (hw₀_inc : FaceIncident G ρ w₀ f) (hw₀_wk : IsWeakFourVertex G ρ w₀)
    {l₀ : RotationFace G ρ} (hl₀_inc : FaceIncident G ρ w₀ l₀)
    (hl₀_4353 : IsFourThreeFiveThreeFace G ρ l₀)
    [DecidablePred (IsWeakFourVertex G ρ)] :
    ((rotationFaceDarts G ρ f).filter fun d : G.Dart ↦ IsWeakFourVertex G ρ d.fst).card ≤ 2 := by
  classical
  by_contra hgt
  have hcard3 : 3 ≤ ((rotationFaceDarts G ρ f).filter
      fun d : G.Dart ↦ IsWeakFourVertex G ρ d.fst).card := by omega
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  have hf := (isFourFaceDeg_iff.mp (isFourFourFourFourFace_iff.mp hf4444)).1
  have h3_zero : faceThreeVertexCount G ρ f = 0 := by
    obtain ⟨_, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourFourFace_iff.mp hf4444)
    rw [faceThreeVertexCount_fourFace_eq_fi hρ hmin2 hf hd₀]
    rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;> (rw [k0, k1, k2, k3]; decide)
  obtain ⟨p, q, r, s, hnd, epq, eqr, ers, esp, espq, esqr, esrs, esps, hwp, hwq, hwr, hT⟩ :=
    ordered_weak_triple_on_4444 hρ hmin2 hf hcard3 hw₀_inc hw₀_wk ⟨l₀, hl₀_inc, hl₀_4353⟩
  have edge_inc : ∀ {u w : V}, s(u, w) ∈ rotationFaceEdges G ρ f → FaceIncident G ρ u f := by
    intro u w he
    obtain ⟨d, hd, hsym⟩ := (mem_rotationFaceEdges_iff G ρ).mp he
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact faceIncident_iff.mpr ⟨d, hd, rfl⟩
    · exact faceIncident_iff.mpr ⟨rotationFacePerm G ρ d,
        (mem_rotationFaceDarts_iff G ρ).mpr
          ((rotationFaceOf_facePerm G ρ d).trans ((mem_rotationFaceDarts_iff G ρ).mp hd)),
        rotationFacePerm_fst hρ d⟩
  obtain ⟨dp, dq, dr, ds⟩ := degree_eq_four_of_4444_cycle hρ hmin2 hf4444
    (edge_inc espq) (edge_inc esqr) (edge_inc esrs)
    (edge_inc (by rw [Sym2.eq_swap]; exact esps))
  obtain ⟨lp, hlp_ne, hlp_deg, hlp_inc, hlp⟩ := weak_light_face_info h hρ h3_zero hwp
  obtain ⟨lq, hlq_ne, hlq_deg, hlq_inc, hlq⟩ := weak_light_face_info h hρ h3_zero hwq
  obtain ⟨lr, hlr_ne, hlr_deg, hlr_inc, hlr⟩ := weak_light_face_info h hρ h3_zero hwr
  obtain ⟨hlpq, hlqr, hlpr⟩ := light_faces_ne_on_4444 h hρ hf hnd epq eqr espq esqr dp dq dr
    hlp_ne hlq_ne hlp_inc hlq_inc hlr_inc hlp hlq
  have hT_light : (∃ l : RotationFace G ρ, FaceIncident G ρ p l ∧ IsFourThreeFiveThreeFace G ρ l) →
      IsFourThreeFiveThreeFace G ρ lp := fun ⟨l, hinc, hlT⟩ ↦ by
    have heq := h.eq_of_isLightFourFace_at_fourVertex hρ dp hlp_inc hinc hlp
      (isLightFourFace_iff.mpr (Or.inr (Or.inr hlT)))
    exact heq ▸ hlT
  have hTq_light : (∃ l : RotationFace G ρ, FaceIncident G ρ q l ∧ IsFourThreeFiveThreeFace G ρ l) →
      IsFourThreeFiveThreeFace G ρ lq := fun ⟨l, hinc, hlT⟩ ↦ by
    have heq := h.eq_of_isLightFourFace_at_fourVertex hρ dq hlq_inc hinc hlq
      (isLightFourFace_iff.mpr (Or.inr (Or.inr hlT)))
    exact heq ▸ hlT
  have hTr_light : (∃ l : RotationFace G ρ, FaceIncident G ρ r l ∧ IsFourThreeFiveThreeFace G ρ l) →
      IsFourThreeFiveThreeFace G ρ lr := fun ⟨l, hinc, hlT⟩ ↦ by
    have heq := h.eq_of_isLightFourFace_at_fourVertex hρ dr hlr_inc hinc hlr
      (isLightFourFace_iff.mpr (Or.inr (Or.inr hlT)))
    exact heq ▸ hlT
  have hnd_rev : [r, q, p, s].Nodup := by
    obtain ⟨hpq', hpr', hps', hqr', hqs', hrs'⟩ := nodup4_pts hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hqr'.symm, hpr'.symm, hrs'⟩, ⟨hpq'.symm, hqs'⟩, hps'⟩
  by_cases hqT : IsFourThreeFiveThreeFace G ρ lq
  · by_cases hpT : IsFourThreeFiveThreeFace G ρ lp
    · by_cases hrT : IsFourThreeFiveThreeFace G ρ lr
      · exact lemma48_ttt h hρ hlp_deg hlq_deg hlr_deg hlpq hlqr hlpr
          hnd epq eqr ers esp dp dq dr ds hlp_inc hlq_inc hlr_inc hpT hqT hrT
      · exact lemma48_ftt h hρ hf hlr_deg hlq_deg hlp_deg hlr_ne hlqr.symm hlpq.symm hlpr.symm
          hnd_rev eqr.symm epq.symm esp.symm ers.symm
          (by rw [Sym2.eq_swap]; exact esqr) esrs
          dr dq dp ds hlr_inc hlq_inc hlp_inc hlr hrT hqT hpT
    · by_cases hrT : IsFourThreeFiveThreeFace G ρ lr
      · exact lemma48_ftt h hρ hf hlp_deg hlq_deg hlr_deg hlp_ne hlpq hlqr hlpr
          hnd epq eqr ers esp espq esps dp dq dr ds hlp_inc hlq_inc hlr_inc hlp hpT hqT hrT
      · exact lemma48_ftf h hρ hf hlp_deg hlq_deg hlr_deg hlp_ne hlr_ne hlpq hlqr hlpr
          hnd epq eqr ers esp espq esqr esrs esps dp dq dr ds hlp_inc hlq_inc hlr_inc
          hlp hpT hqT hlr hrT
  · have hpr_T : IsFourThreeFiveThreeFace G ρ lp ∨ IsFourThreeFiveThreeFace G ρ lr := by
      rcases hT with hp_ex | hq_ex | hr_ex
      · exact Or.inl (hT_light hp_ex)
      · exact absurd (hTq_light hq_ex) hqT
      · exact Or.inr (hTr_light hr_ex)
    rcases hpr_T with hpT | hrT
    · by_cases hrT : IsFourThreeFiveThreeFace G ρ lr
      · exact lemma48_tft h hρ hf hlp_deg hlq_deg hlr_deg hlq_ne hlpq hlqr hlpr
          hnd epq eqr ers esp espq esqr dp dq dr ds hlp_inc hlq_inc hlr_inc hpT hlq hqT hrT
      · exact lemma48_fft h hρ hf hlr_deg hlq_deg hlp_deg hlr_ne hlq_ne hlqr.symm hlpq.symm
          hlpr.symm hnd_rev eqr.symm epq.symm esp.symm ers.symm
          (by rw [Sym2.eq_swap]; exact esqr) (by rw [Sym2.eq_swap]; exact espq) esrs
          dr dq dp ds hlr_inc hlq_inc hlp_inc hlr hrT hlq hqT hpT
    · by_cases hpT : IsFourThreeFiveThreeFace G ρ lp
      · exact lemma48_tft h hρ hf hlp_deg hlq_deg hlr_deg hlq_ne hlpq hlqr hlpr
          hnd epq eqr ers esp espq esqr dp dq dr ds hlp_inc hlq_inc hlr_inc hpT hlq hqT hrT
      · exact lemma48_fft h hρ hf hlp_deg hlq_deg hlr_deg hlp_ne hlq_ne hlpq hlqr hlpr
          hnd epq eqr ers esp espq esqr esps dp dq dr ds hlp_inc hlq_inc hlr_inc
          hlp hpT hlq hqT hrT

end MainLemma48

end Papers.arxiv_2201_12028
