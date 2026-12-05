module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2206_07525.BorsukCap
public import Papers.arxiv_2206_07525.PiecewiseSlerp

import PaperLib.Geometry.Sphere.Slerp
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Discrete Simple Connectedness of Borsuk Graph Approximations

Formalization under standard Lean axioms of Maya Sankar, *Homotopy and the Homomorphism
Threshold of Odd Cycles* (`arXiv:2206.07525v1`), §5 (`\label{prop:approx-simp-conn}`, lines
805–866): for `n ≥ 2` and `0 < δ < ε / 3`, every `δ`-approximation to `BG(n, ε)` is discretely
simply connected (`isBorsukApprox_isSimplyConnected`).

## Source correspondence

* `main.tex`, Section 5, Proposition 5.6
  (`\label{prop:approx-simp-conn}`, lines 817–866): `isBorsukApprox_isSimplyConnected`.
-/

public section

namespace Papers.arxiv_2206_07525

open SimpleGraph
open scoped unitInterval

noncomputable section
private lemma borsukApproxWalk_subwalk_homotopic {n : ℕ} {ε : ℝ} {V : Set (Sphere n)}
    (hV : ∀ v ∈ V, -v ∈ V) (hε : ε ≤ Real.pi)
    {k t : ℕ} (v : Fin (k + 1) → V)
    (hv : ∀ i : Fin k, sphereAngle (v i.castSucc).1 (v i.succ).1 < ε)
    (w : Fin (t + 1) → V) (hw : ∀ j : Fin t, sphereAngle (w j.castSucc).1 (w j.succ).1 < ε)
    (jk : Fin (k + 1) → Fin (t + 1)) (hjk0 : jk 0 = 0) (hjkl : jk (Fin.last k) = Fin.last t)
    (hjk_mod : ∀ i : Fin (k + 1), (jk i).1 % 2 = i.1 % 2) (hjk_mono : Monotone jk)
    (hjk_eq : ∀ i : Fin (k + 1), w (jk i) = v i)
    (hclose : ∀ (i : Fin k) (h : Fin (t + 1)), jk i.castSucc ≤ h → h ≤ jk i.succ →
      sphereAngle (v i.castSucc).1 (w h).1 < ε) :
    Homotopic (borsukApproxWalkOfAngle hV hε v hv)
      ((borsukApproxWalkOfAngle hV hε w hw).copy (by rw [← hjk_eq 0, hjk0]) (by
        rw [← hjk_eq (Fin.last k), hjkl]; exact Subtype.ext (by
          simp only [coe_borsukAltSub]
          exact borsukAlt_eq_of_mod_eq (by simpa [hjkl] using hjk_mod (Fin.last k)) _))) := by
  let G := (borsukGraph n ε).induce V
  let P := borsukApproxWalkOfAngle hV hε v hv; let Q := borsukApproxWalkOfAngle hV hε w hw
  have hP_len : P.length = k := borsukApproxWalkOfAngle_length hV
  have hQ_len : Q.length = t := borsukApproxWalkOfAngle_length hV
  have hP_get : ∀ {r : ℕ} (hr : r ≤ k),
      P.getVert r = borsukAltSub hV r (v ⟨r, Nat.lt_succ_of_le hr⟩) :=
    fun hr ↦ borsukApproxWalkOfAngle_getVert hV hε hr
  have hQ_get : ∀ {m : ℕ} (hm : m ≤ t),
      Q.getVert m = borsukAltSub hV m (w ⟨m, Nat.lt_succ_of_le hm⟩) :=
    fun hm ↦ borsukApproxWalkOfAngle_getVert hV hε hm
  let pref : ∀ {a b : V} (W : G.Walk a b) (m : ℕ), m ≤ W.length → G.Walk a (W.getVert m) :=
    fun W m hm ↦ (walkOfFn m (fun i : Fin (m + 1) ↦ W.getVert i.1)
      (fun i ↦ W.adj_getVert_succ (Nat.lt_of_lt_of_le i.isLt hm))).copy (by simp) rfl
  have hpref_len : ∀ {a b : V} (W : G.Walk a b) (m : ℕ) (hm : m ≤ W.length),
      (pref W m hm).length = m :=
    fun W m hm ↦ (Walk.length_copy _ _ _).trans (walkOfFn_length m _ _)
  have hpref_get : ∀ {a b : V} (W : G.Walk a b) (m : ℕ) (hm : m ≤ W.length) {i : ℕ} (hi : i ≤ m),
      (pref W m hm).getVert i = W.getVert i := by
    intro _ _ W m hm _ hi; exact (Walk.getVert_copy _ _ _ _).trans (walkOfFn_getVert m _ _ hi)
  suffices hpref : ∀ (r : ℕ) (hr : r ≤ k),
      ∃ h1 h2, Homotopic ((pref P r (hP_len.symm ▸ hr)).copy h1 h2)
        (pref Q (jk ⟨r, Nat.lt_succ_of_le hr⟩).1 (hQ_len.symm ▸ Nat.le_of_lt_succ (jk _).isLt)) by
    obtain ⟨h1, h2, hfull⟩ := hpref k le_rfl; have hk_le_P : k ≤ P.length := hP_len.symm ▸ le_rfl
    have hjk_last_le : (jk (Fin.last k)).1 ≤ Q.length :=
      hQ_len.symm ▸ Nat.le_of_lt_succ (jk (Fin.last k)).isLt
    have hw0_eq : w 0 = v 0 := by rw [← hjk_eq 0, hjk0]
    have hq_end : Q.getVert (jk (Fin.last k)).1 = borsukAltSub hV k (v (Fin.last k)) :=
      h2.symm.trans (hP_get le_rfl)
    have hfull' := hfull.copy hw0_eq hq_end
    have hLHS : ((pref P k hk_le_P).copy h1 h2).copy hw0_eq hq_end = P :=
      walk_eq_of_length_eq_of_getVert_eq (by simp [hpref_len, hP_len]) fun i hi ↦ by
        rw [Walk.length_copy, Walk.length_copy, hpref_len P k hk_le_P] at hi
        rw [Walk.getVert_copy, Walk.getVert_copy, hpref_get P k hk_le_P hi]
    have hRHS : (pref Q (jk (Fin.last k)).1 hjk_last_le).copy hw0_eq hq_end =
        Q.copy hw0_eq (by
          rw [← hjk_eq (Fin.last k), hjkl]; exact Subtype.ext (by
            simp only [coe_borsukAltSub]
            exact borsukAlt_eq_of_mod_eq (by simpa [hjkl] using hjk_mod (Fin.last k)) _)) :=
      walk_eq_of_length_eq_of_getVert_eq
        (by rw [Walk.length_copy, hpref_len Q _ hjk_last_le, Walk.length_copy, hQ_len, hjkl,
          Fin.val_last]) fun i hi ↦ by
          rw [Walk.length_copy, hpref_len Q _ hjk_last_le] at hi
          rw [Walk.getVert_copy, hpref_get Q _ hjk_last_le hi, Walk.getVert_copy]
    rw [hLHS] at hfull'
    change Homotopic P ((pref Q (jk (Fin.last k)).1 hjk_last_le).copy hw0_eq hq_end) at hfull'
    rwa [hRHS] at hfull'
  intro r hr; have hv0 : v 0 = w 0 := by rw [← hjk_eq 0, hjk0]
  have hv_end : P.getVert r = Q.getVert (jk ⟨r, Nat.lt_succ_of_le hr⟩).1 := by
    rw [hP_get hr, hQ_get (Nat.le_of_lt_succ (jk _).isLt), hjk_eq ⟨r, Nat.lt_succ_of_le hr⟩]
    exact Subtype.ext (by
      simp only [coe_borsukAltSub]
      exact (borsukAlt_eq_of_mod_eq (hjk_mod ⟨r, Nat.lt_succ_of_le hr⟩) _).symm)
  refine ⟨hv0, hv_end, ?_⟩
  induction r with
  | zero =>
    have hj0 : (jk ⟨0, Nat.succ_pos k⟩).1 = 0 := congrArg Fin.val hjk0
    have h0_le_P : 0 ≤ P.length := hP_len.symm ▸ hr
    have h0_le_Q : (jk ⟨0, Nat.succ_pos k⟩).1 ≤ Q.length :=
      hQ_len.symm ▸ Nat.le_of_lt_succ (jk ⟨0, Nat.succ_pos k⟩).isLt
    have h0_eq : (pref P 0 h0_le_P).copy hv0 hv_end = pref Q (jk ⟨0, Nat.succ_pos k⟩).1 h0_le_Q :=
      walk_eq_of_length_eq_of_getVert_eq
        (by rw [Walk.length_copy, hpref_len P 0 h0_le_P, hpref_len Q _ h0_le_Q, hj0]) fun i hi ↦ by
          rw [Walk.length_copy, hpref_len P 0 h0_le_P] at hi
          obtain rfl := Nat.eq_zero_of_le_zero hi
          rw [Walk.getVert_copy, hpref_get P 0 h0_le_P le_rfl,
            hpref_get Q _ h0_le_Q (Nat.zero_le _), Walk.getVert_zero, Walk.getVert_zero,
            ← hjk_eq 0, hjk0]
    rw [h0_eq]
  | succ r ih =>
    have hrk : r ≤ k := Nat.le_of_succ_le hr
    set j₀ := jk ⟨r, Nat.lt_succ_of_le hrk⟩; set j₁ := jk ⟨r + 1, Nat.lt_succ_of_le hr⟩
    have hj₀_le : j₀.1 ≤ j₁.1 := hjk_mono (Fin.mk_le_mk.mpr (Nat.le_succ r))
    have hj₁_le : j₁.1 ≤ t := Nat.le_of_lt_succ j₁.isLt
    have hj₀_t : j₀.1 ≤ t := hj₀_le.trans hj₁_le
    let d := j₁.1 - j₀.1; have hj₁_eq : j₀.1 + d = j₁.1 := Nat.add_sub_of_le hj₀_le
    let u₀ : V := borsukAltSub hV r (v ⟨r, Nat.lt_succ_of_le hrk⟩)
    let u₁ : V := borsukAltSub hV (r + 1) (v ⟨r + 1, Nat.lt_succ_of_le hr⟩)
    have hadj_u : G.Adj u₀ u₁ := by
      dsimp [u₀, u₁]; rw [SimpleGraph.induce_adj, coe_borsukAltSub, coe_borsukAltSub,
        borsukGraph_adj_iff_of_le_pi hε, borsukAlt_succ, neg_neg, sphereAngle_borsukAlt_borsukAlt]
      exact hv ⟨r, hr⟩
    have hadj_Q : G.Adj (Q.getVert j₀.1) (Q.getVert j₁.1) := by
      have ha : Q.getVert j₀.1 = u₀ := Subtype.ext (by
        rw [hQ_get hj₀_t, hjk_eq _]; dsimp [u₀]; rw [coe_borsukAltSub, coe_borsukAltSub]
        exact borsukAlt_eq_of_mod_eq (hjk_mod ⟨r, Nat.lt_succ_of_le hrk⟩) _)
      have hb : Q.getVert j₁.1 = u₁ := Subtype.ext (by
        rw [hQ_get hj₁_le, hjk_eq _]; dsimp [u₁]; rw [coe_borsukAltSub, coe_borsukAltSub]
        exact borsukAlt_eq_of_mod_eq (hjk_mod ⟨r + 1, Nat.lt_succ_of_le hr⟩) _)
      rw [ha, hb]; exact hadj_u
    obtain ⟨s, hs⟩ : Odd d := Nat.odd_iff.mpr (by
      have hm0 := hjk_mod ⟨r, Nat.lt_succ_of_le hrk⟩
      have hm1 := hjk_mod ⟨r + 1, Nat.lt_succ_of_le hr⟩; dsimp only at hm0 hm1; dsimp [d]; omega)
    let S : G.Walk (Q.getVert j₀.1) (Q.getVert j₁.1) :=
      (walkOfFn d (fun h : Fin (d + 1) ↦ Q.getVert (j₀.1 + h.1))
        (fun h ↦ Q.adj_getVert_succ (by rw [hQ_len]; dsimp [d]; omega))).copy
        (by simp) (by simp [hj₁_eq])
    let sfn : Fin (d + 1) → V := fun h ↦
      if h.1 < d then borsukAltSub hV h.1 (Q.getVert j₀.1) else Q.getVert j₁.1
    have hsfn_adj : ∀ h : Fin d, G.Adj (sfn h.castSucc) (sfn h.succ) := fun h ↦ by
      simp only [sfn, Fin.val_castSucc, Fin.val_succ, h.isLt, ↓reduceIte]; split_ifs with hlt
      · rw [SimpleGraph.induce_adj, coe_borsukAltSub, coe_borsukAltSub,
          borsukGraph_adj_iff_of_le_pi hε, borsukAlt_succ, neg_neg,
          sphereAngle_borsukAlt_borsukAlt, sphereAngle_self]
        exact (sphereAngle_nonneg _ _).trans_lt (hv ⟨r, hr⟩)
      · have h2s : h.1 = 2 * s := by omega
        have heq0 : borsukAltSub hV h.1 (Q.getVert j₀.1) = Q.getVert j₀.1 :=
          Subtype.ext (by rw [coe_borsukAltSub, h2s, borsukAlt_even ⟨s, by omega⟩])
        rw [heq0]; exact hadj_Q
    let S' : G.Walk (Q.getVert j₀.1) (Q.getVert j₁.1) :=
      (walkOfFn d sfn hsfn_adj).copy (by simp [sfn, show 0 < d by omega]) (by simp [sfn])
    have hS_len : S.length = d := (Walk.length_copy _ _ _).trans (walkOfFn_length d _ _)
    have hS'_len : S'.length = d := (Walk.length_copy _ _ _).trans (walkOfFn_length d _ _)
    have hS_S' : Homotopic S S' := by
      refine walk_homotopic_of_getVert_cross S S' (hS_len.trans hS'_len.symm) fun h hh0 hhd ↦ ?_
      have hhd' : h < d := hS_len ▸ hhd
      have hle_j1 : j₀.1 + (h + 1) ≤ j₁.1 := by omega
      have hle_t : j₀.1 + (h + 1) ≤ t := hle_j1.trans hj₁_le
      rw [Walk.getVert_copy, walkOfFn_getVert d _ _ hhd'.le]
      simp only [sfn, hhd', ↓reduceIte]
      rw [Walk.getVert_copy, walkOfFn_getVert d _ _ (by omega), hQ_get hj₀_t, hQ_get hle_t,
        hjk_eq _, SimpleGraph.induce_adj, coe_borsukAltSub, coe_borsukAltSub,
        borsukGraph_adj_iff_of_le_pi hε, ← borsukAlt_add, show h + j₀.1 = j₀.1 + h by omega]
      have hneg_alt : -borsukAlt (j₀.1 + (h + 1)) (w ⟨j₀.1 + (h + 1), Nat.lt_succ_of_le hle_t⟩).1 =
          borsukAlt (j₀.1 + h) (w ⟨j₀.1 + (h + 1), Nat.lt_succ_of_le hle_t⟩).1 := by
        generalize (w ⟨j₀.1 + (h + 1), Nat.lt_succ_of_le hle_t⟩).1 = z
        rw [show j₀.1 + (h + 1) = (j₀.1 + h) + 1 by omega, borsukAlt_succ, neg_neg]
      rw [coe_borsukAltSub, hneg_alt, sphereAngle_borsukAlt_borsukAlt]
      have hcs : (⟨r, hr⟩ : Fin k).castSucc = ⟨r, Nat.lt_succ_of_le hrk⟩ := rfl
      exact hclose ⟨r, hr⟩ ⟨j₀.1 + (h + 1), Nat.lt_succ_of_le hle_t⟩
        (by rw [hcs]; exact Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr hle_j1)
    have hS'_edge : Homotopic S' (Walk.cons hadj_Q Walk.nil) :=
      borsukApproxWalk_contract_odd hV (u₀ := Q.getVert j₀.1) s S' hadj_Q
        (hS'_len.trans hs) fun h hh ↦ by
          have hhd : h < d := hs.symm ▸ hh
          rw [Walk.getVert_copy, walkOfFn_getVert d _ _ hhd.le]; simp [sfn, hhd]
    have hv_end_r : P.getVert r = Q.getVert j₀.1 := by
      rw [hP_get hrk, hQ_get hj₀_t, hjk_eq ⟨r, Nat.lt_succ_of_le hrk⟩]; apply Subtype.ext
      rw [coe_borsukAltSub, coe_borsukAltSub]
      exact (borsukAlt_eq_of_mod_eq (hjk_mod ⟨r, Nat.lt_succ_of_le hrk⟩) _).symm
    have hr1_len : r + 1 ≤ P.length := hP_len.symm ▸ hr
    have hr_len : r ≤ P.length := hP_len.symm ▸ hrk
    have hj1_len : j₁.1 ≤ Q.length := hQ_len.symm ▸ hj₁_le
    have hj0_len : j₀.1 ≤ Q.length := hQ_len.symm ▸ hj₀_t
    have hP_split : (pref P (r + 1) hr1_len).copy hv0 hv_end =
        ((pref P r hr_len).copy hv0 hv_end_r).append (Walk.cons hadj_Q Walk.nil) := by
      apply walk_eq_of_length_eq_of_getVert_eq (by simp [hpref_len])
      intro i hi; have hir : i ≤ r + 1 := by simpa [hpref_len] using hi
      rw [Walk.getVert_copy, hpref_get P (r + 1) hr1_len hir,
        Walk.getVert_append', Walk.length_copy, hpref_len P r hr_len]
      split_ifs with hle
      · rw [Walk.getVert_copy, hpref_get P r hr_len hle]
      · obtain rfl : i = r + 1 := by omega
        rw [Nat.add_sub_cancel_left]; exact hv_end
    have hQ_split : pref Q j₁.1 hj1_len = (pref Q j₀.1 hj0_len).append S := by
      apply walk_eq_of_length_eq_of_getVert_eq (by simp [hpref_len, hS_len, hj₁_eq])
      intro i hi; have hij : i ≤ j₁.1 := by simpa [hpref_len] using hi
      rw [hpref_get Q j₁.1 hj1_len hij, Walk.getVert_append', hpref_len Q j₀.1 hj0_len]
      split_ifs with hle
      · rw [hpref_get Q j₀.1 hj0_len hle]
      · have hidx : i - j₀.1 ≤ d := by omega
        simp only [S, Walk.getVert_copy, walkOfFn_getVert d _ _ hidx]; congr 1; omega
    change Homotopic ((pref P (r + 1) hr1_len).copy hv0 hv_end) (pref Q j₁.1 hj1_len)
    rw [hP_split, hQ_split]; exact (ih hrk hv_end_r).append (hS_S'.trans hS'_edge).symm

/-- Discrete simple connectedness of `δ`-approximations: for `n ≥ 2` and `0 < δ < ε / 3`, every
`δ`-approximation to `BG(n, ε)` is discretely simply connected. -/
theorem isBorsukApprox_isSimplyConnected {n : ℕ} {δ ε : ℝ} {V : Set (Sphere n)}
    (hn : 2 ≤ n) (hδε : δ < ε / 3) (hV : IsBorsukApproxSet n δ ε V) :
    IsSimplyConnected ((borsukGraph n ε).induce V) := by
  classical
  have _ : Nonempty V := hV.nonempty.to_subtype
  rcases lt_or_ge Real.pi ε with hpi | hε
  · have htop : (borsukGraph n ε).induce V = ⊤ := by
      ext u v; simp [borsukGraph_eq_top_of_pi_lt hpi, Subtype.ext_iff]
    rw [htop]; have _ : Fintype V := hV.finite.fintype
    have heven : Even (Fintype.card V) := by
      rw [← Finset.card_univ]
      exact even_card_of_involutive_ne Finset.univ (fun x : V ↦ ⟨-x.1, hV.neg_mem x.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ Subtype.ext (neg_neg x.1))
        (fun x _ h ↦ Metric.unitSphere_ne_neg_self x.1 (congrArg Subtype.val h).symm)
    exact isSimplyConnected_top_of_even_card heven
  · have _ : SimplyConnectedSpace (Sphere n) :=
      TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
    rw [isSimplyConnected_def]; refine ⟨⟨fun u₀ u₁ ↦ ?_⟩, fun u₀ u₁ P P' hmod ↦ ?_⟩
    · obtain ⟨γ⟩ := PathConnectedSpace.joined u₀.1 u₁.1
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp γ.continuous))
        (δ / (Real.pi / 2)) (div_pos hV.delta_pos (by positivity))
      obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hρ_pos
      set m : ℕ := 2 * (M₀ + 1); have hm_pos : 0 < m := by omega
      let t_pt : Fin (m + 1) → I := fun j ↦ ⟨(j.1 : ℝ) / m, by positivity,
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
      let w : Fin (m + 1) → V := fun j ↦ nearestApproxVertex hV (γ (t_pt j))
      have hw_step : ∀ j : Fin m, sphereAngle (w j.castSucc).1 (w j.succ).1 < ε := fun j ↦ by
        have h1 := nearestApproxVertex_lt hV (γ (t_pt j.castSucc))
        have h2 : sphereAngle (γ (t_pt j.succ)) (w j.succ).1 < δ := by
          rw [sphereAngle_comm]; exact nearestApproxVertex_lt hV (γ (t_pt j.succ))
        have hdist_t : dist (t_pt j.castSucc) (t_pt j.succ) < ρ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by
            dsimp [t_pt]; rw [sub_nonpos]
            exact div_le_div_of_nonneg_right (by simp) (by positivity))]
          have hsub : ((j.succ.1 : ℝ) / m) - ((j.castSucc.1 : ℝ) / m) = 1 / (m : ℝ) := by
            simp [Fin.val_succ, Fin.val_castSucc]; ring
          have hm_le : (1 : ℝ) / m ≤ 1 / ((M₀ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by dsimp [m]; push_cast; linarith)
          dsimp [t_pt] at *; linarith
        have hnorm_lt : ‖(γ (t_pt j.castSucc) : EuclideanSpace ℝ (Fin (n + 1))) -
            (γ (t_pt j.succ) : EuclideanSpace ℝ (Fin (n + 1)))‖ < δ / (Real.pi / 2) := by
          rw [← dist_eq_norm]; exact hρ hdist_t
        have hang_γ : sphereAngle (γ (t_pt j.castSucc)) (γ (t_pt j.succ)) < δ := by
          have hle := sphereAngle_le_pi_div_two_mul_norm_sub (γ (t_pt j.castSucc)) (γ (t_pt j.succ))
          have hlt := mul_lt_mul_of_pos_left hnorm_lt (by positivity : (0 : ℝ) < Real.pi / 2)
          rw [mul_div_cancel₀ _ (by positivity : (Real.pi / 2) ≠ 0)] at hlt; exact hle.trans_lt hlt
        have := sphereAngle_triangle (w j.castSucc).1 (γ (t_pt j.castSucc)) (w j.succ).1
        have := sphereAngle_triangle (γ (t_pt j.castSucc)) (γ (t_pt j.succ)) (w j.succ).1; linarith
      have hw0 : w 0 = u₀ := by
        dsimp [w]; rw [show t_pt 0 = 0 from Subtype.ext (by simp [t_pt]), γ.source,
          nearestApproxVertex_eq_of_mem hV u₀.2]
      have hwm : borsukAltSub (fun _ hv ↦ hV.neg_mem hv) m (w (Fin.last m)) = u₁ := by
        apply Subtype.ext; rw [coe_borsukAltSub, borsukAlt_even ⟨M₀ + 1, by omega⟩]; dsimp [w]
        rw [show t_pt (Fin.last m) = 1 from Subtype.ext (by simp [t_pt]),
          γ.target, nearestApproxVertex_eq_of_mem hV u₁.2]
      exact ⟨(borsukApproxWalkOfAngle (fun _ hv ↦ hV.neg_mem hv) hε w hw_step).copy hw0 hwm⟩
    · set k := P.length; set ℓ := P'.length; let hneg : ∀ x ∈ V, -x ∈ V := fun _ hx ↦ hV.neg_mem hx
      let v := unflipWalk hneg P; let v' := unflipWalk hneg P'
      have hv0 : v 0 = u₀ := unflipWalk_zero hneg P
      have hv'0 : v' 0 = u₀ := unflipWalk_zero hneg P'
      have hv_last : borsukAlt k (v (Fin.last k)).1 = u₁.1 := borsukAlt_unflipWalk_last hneg P
      have hv'_last : borsukAlt ℓ (v' (Fin.last ℓ)).1 = u₁.1 := borsukAlt_unflipWalk_last hneg P'
      have hv_step : ∀ i : Fin k, sphereAngle (v i.castSucc).1 (v i.succ).1 < ε :=
        fun i ↦ (unflipWalk_step_prop hneg P i).2
      have hv'_step : ∀ i : Fin ℓ, sphereAngle (v' i.castSucc).1 (v' i.succ).1 < ε :=
        fun i ↦ (unflipWalk_step_prop hneg P' i).2
      have vlast_eq : v (Fin.last k) = v' (Fin.last ℓ) := by
        apply Subtype.ext; have h1 := hv_last; have h2 := hv'_last
        rw [borsukAlt_def] at h1; rw [borsukAlt_def, ← hmod] at h2
        by_cases hk2 : k % 2 = 0 <;> simp only [hk2, ↓reduceIte] at h1 h2
        · exact h1.trans h2.symm
        · exact neg_inj.mp (h1.trans h2.symm)
      let f : Path (v 0).1 (v (Fin.last k)).1 :=
        piecewiseSlerp k (fun i ↦ (v i).1) fun i ↦ (hv_step i).trans_le hε
      let f' : Path (v 0).1 (v (Fin.last k)).1 :=
        (piecewiseSlerp ℓ (fun i ↦ (v' i).1) fun i ↦ (hv'_step i).trans_le hε).cast
          (congrArg Subtype.val (hv0.trans hv'0.symm)) (congrArg Subtype.val vlast_eq)
      obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic f f'
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp F.continuous))
        (δ / (Real.pi / 2)) (div_pos hV.delta_pos (by positivity))
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hρ_pos
      set s : ℕ := N₀ + 1; have hs_pos : 0 < s := Nat.succ_pos N₀
      have hs_lt : 1 / (s : ℝ) < ρ := by simpa [s] using hN₀
      obtain ⟨t, y, jk, jl, ht_mod, hy_mono, hy0, hyt, hy_step,
        hjk0, hjkl, hjk_mod, hjk_mono, hjk_val, hjl0, hjll, hjl_mod, hjl_mono, hjl_val⟩ :=
        exists_refined_unitInterval_grid k ℓ hρ_pos hmod
      let x : Fin (s + 1) → I := fun i ↦ ⟨(i.1 : ℝ) / s, by positivity,
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
      let w : Fin (s + 1) → Fin (t + 1) → V := fun i j ↦ nearestApproxVertex hV (F (x i, y j))
      have hx_close : ∀ {i₁ i₂ : Fin (s + 1)},
          (i₁.1 ≤ i₂.1 ∧ i₂.1 ≤ i₁.1 + 1 ∨ i₂.1 ≤ i₁.1 ∧ i₁.1 ≤ i₂.1 + 1) →
          dist (x i₁) (x i₂) < ρ := by
        have haux : ∀ {a b : Fin (s + 1)}, a.1 ≤ b.1 → b.1 ≤ a.1 + 1 → dist (x a) (x b) < ρ := by
          intro a b h1 h2; rw [Subtype.dist_eq, Real.dist_eq]
          rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right
            (Nat.cast_le.mpr h1) (by positivity)))]
          have hba : (b.1 : ℝ) - (a.1 : ℝ) ≤ 1 := by
            have : (b.1 : ℝ) ≤ (a.1 : ℝ) + 1 := by exact_mod_cast h2
            linarith
          have hsub : -((x a : ℝ) - (x b : ℝ)) = ((b.1 : ℝ) - (a.1 : ℝ)) / s := by dsimp [x]; ring
          have hle : ((b.1 : ℝ) - (a.1 : ℝ)) / s ≤ 1 / (s : ℝ) :=
            div_le_div_of_nonneg_right hba (by positivity)
          linarith
        intro i₁ i₂ hi; rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact haux h1 h2
        · rw [PseudoMetricSpace.dist_comm]; exact haux h1 h2
      have hy_close : ∀ {j₁ j₂ : Fin (t + 1)},
          (j₁.1 ≤ j₂.1 ∧ j₂.1 ≤ j₁.1 + 1 ∨ j₂.1 ≤ j₁.1 ∧ j₁.1 ≤ j₂.1 + 1) →
          dist (y j₁) (y j₂) < ρ := by
        have haux : ∀ {a b : Fin (t + 1)}, a.1 ≤ b.1 → b.1 ≤ a.1 + 1 → dist (y a) (y b) < ρ := by
          intro a b h1 h2; rcases eq_or_lt_of_le h1 with heq | hlt
          · obtain rfl : a = b := Fin.ext heq; simp [hρ_pos]
          · have hb : b.1 = a.1 + 1 := by omega
            have hstep := hy_step ⟨a.1, by omega⟩
            rw [show (⟨a.1, by omega⟩ : Fin t).castSucc = a from Fin.ext rfl,
              show (⟨a.1, by omega⟩ : Fin t).succ = b from Fin.ext (by simp [hb])] at hstep
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr
              (hy_mono (Fin.mk_le_mk.mpr h1)))), neg_sub]
            exact hstep
        intro j₁ j₂ hj; rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact haux h1 h2
        · rw [PseudoMetricSpace.dist_comm]; exact haux h1 h2
      have hw_adj : ∀ {i₁ i₂ : Fin (s + 1)} {j₁ j₂ : Fin (t + 1)},
          (i₁.1 ≤ i₂.1 ∧ i₂.1 ≤ i₁.1 + 1 ∨ i₂.1 ≤ i₁.1 ∧ i₁.1 ≤ i₂.1 + 1) →
          (j₁.1 ≤ j₂.1 ∧ j₂.1 ≤ j₁.1 + 1 ∨ j₂.1 ≤ j₁.1 ∧ j₁.1 ≤ j₂.1 + 1) →
          sphereAngle (w i₁ j₁).1 (w i₂ j₂).1 < ε := fun {i₁ i₂ j₁ j₂} hi hj ↦ by
        have h1 := nearestApproxVertex_lt hV (F (x i₁, y j₁))
        have h2 : sphereAngle (F (x i₂, y j₂)) (w i₂ j₂).1 < δ := by
          rw [sphereAngle_comm]; exact nearestApproxVertex_lt hV (F (x i₂, y j₂))
        have hnorm_lt : ‖(F (x i₁, y j₁) : EuclideanSpace ℝ (Fin (n + 1))) -
            (F (x i₂, y j₂) : EuclideanSpace ℝ (Fin (n + 1)))‖ < δ / (Real.pi / 2) := by
          rw [← dist_eq_norm]; exact hρ (max_lt (hx_close hi) (hy_close hj))
        have hang_F : sphereAngle (F (x i₁, y j₁)) (F (x i₂, y j₂)) < δ := by
          have hle := sphereAngle_le_pi_div_two_mul_norm_sub (F (x i₁, y j₁)) (F (x i₂, y j₂))
          have hlt := mul_lt_mul_of_pos_left hnorm_lt (by positivity : (0 : ℝ) < Real.pi / 2)
          rw [mul_div_cancel₀ _ (by positivity : (Real.pi / 2) ≠ 0)] at hlt; exact hle.trans_lt hlt
        have := sphereAngle_triangle (w i₁ j₁).1 (F (x i₁, y j₁)) (w i₂ j₂).1
        have := sphereAngle_triangle (F (x i₁, y j₁)) (F (x i₂, y j₂)) (w i₂ j₂).1; linarith
      have hw_i0 : ∀ i : Fin (s + 1), w i 0 = u₀ := fun i ↦ by
        dsimp [w]; rw [hy0, F.source, hv0, nearestApproxVertex_eq_of_mem hV u₀.2]
      have hw_it : ∀ i : Fin (s + 1), borsukAltSub hneg t (w i (Fin.last t)) = u₁ := fun i ↦ by
        apply Subtype.ext; rw [coe_borsukAltSub]
        dsimp [w]; rw [hyt, F.target, nearestApproxVertex_eq_of_mem hV (v (Fin.last k)).2]
        exact (borsukAlt_eq_of_mod_eq ht_mod _).trans hv_last
      let Q : Fin (s + 1) → ((borsukGraph n ε).induce V).Walk u₀ u₁ := fun i ↦
        (borsukApproxWalkOfAngle hneg hε (w i) fun j ↦
          hw_adj (Or.inl ⟨le_rfl, Nat.le_succ _⟩) (Or.inl ⟨Nat.le_succ _, by simp⟩)).copy
          (hw_i0 i) (hw_it i)
      have hQ_step : ∀ i : Fin s, Homotopic (Q i.castSucc) (Q i.succ) := fun i ↦ by
        refine walk_homotopic_of_getVert_cross (Q i.castSucc) (Q i.succ) (by simp [Q])
          fun j hj0 hjt ↦ ?_
        have hjt' : j < t := by simpa [Q] using hjt
        simp only [Q, Walk.getVert_copy]
        rw [borsukApproxWalkOfAngle_getVert hneg hε (by omega),
          borsukApproxWalkOfAngle_getVert hneg hε (by omega), SimpleGraph.induce_adj,
          borsukGraph_adj_iff_of_le_pi hε, coe_borsukAltSub, coe_borsukAltSub,
          borsukAlt_succ, neg_neg, sphereAngle_borsukAlt_borsukAlt]
        exact hw_adj (Or.inr ⟨Nat.le_succ _, by simp⟩) (Or.inl ⟨Nat.le_succ _, by simp⟩)
      have hQ_chain : Homotopic (Q 0) (Q (Fin.last s)) := by
        suffices ∀ (m : ℕ) (hm : m ≤ s), Homotopic (Q 0) (Q ⟨m, Nat.lt_succ_of_le hm⟩) from
          this s le_rfl
        intro m hm; induction m with
        | zero => exact Homotopic.refl _
        | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (hQ_step ⟨m, hm⟩)
      have hx0 : x 0 = 0 := Subtype.ext (by simp [x])
      have hxs : x (Fin.last s) = 1 :=
        Subtype.ext (by dsimp [x]; exact div_self (Nat.cast_ne_zero.mpr hs_pos.ne'))
      have hside : ∀ (W : ((borsukGraph n ε).induce V).Walk u₀ u₁) (ib : Fin (s + 1))
          (xb : I) (hxb : x ib = xb)
          (jm : Fin (W.length + 1) → Fin (t + 1)) (g : Path (unflipWalk hneg W 0).1
            (unflipWalk hneg W (Fin.last W.length)).1),
          W.length % 2 = t % 2 → jm 0 = 0 → (0 < W.length → jm (Fin.last W.length) = Fin.last t) →
          (∀ i : Fin (W.length + 1), (jm i).1 % 2 = i.1 % 2) → Monotone jm →
          (∀ i : Fin (W.length + 1), (y (jm i) : ℝ) = (i.1 : ℝ) / (max W.length 1 : ℕ)) →
          (∀ i : Fin (W.length + 1), g (y (jm i)) = (unflipWalk hneg W i).1) →
          (∀ (i : Fin W.length) (h : Fin (t + 1)), jm i.castSucc ≤ h → h ≤ jm i.succ →
            sphereAngle (unflipWalk hneg W i.castSucc).1 (g (y h)) +
              sphereAngle (g (y h)) (unflipWalk hneg W i.succ).1 =
            sphereAngle (unflipWalk hneg W i.castSucc).1 (unflipWalk hneg W i.succ).1) →
          (W.length = 0 → ∀ z : I, g z = (unflipWalk hneg W 0).1) →
          (∀ z : I, F (xb, z) = g z) → Homotopic W (Q ib) := by
        intro W ib xb hxb jm g hWmod hjm0 hjml hjm_mod hjm_mono hjm_val hg_eval hg_add hg0 hF_bdry
        let m := W.length; let vw := unflipWalk hneg W
        have hvw0 : vw 0 = u₀ := unflipWalk_zero hneg W
        have hvw_last : borsukAlt m (vw (Fin.last m)).1 = u₁.1 := borsukAlt_unflipWalk_last hneg W
        have hvw_step : ∀ i : Fin m, sphereAngle (vw i.castSucc).1 (vw i.succ).1 < ε :=
          fun i ↦ (unflipWalk_step_prop hneg W i).2
        rcases eq_or_ne m 0 with hm0 | hm_ne
        · obtain ⟨q, hq⟩ : Even t := Nat.even_iff.mpr (by omega)
          have hW_nil : HEq W (Walk.nil : ((borsukGraph n ε).induce V).Walk u₀ u₀) := by
            cases W with | nil => exact HEq.rfl | cons _ _ => simp [m] at hm0
          have hu_eq : u₁ = u₀ := by
            have hlast : (vw (Fin.last m)).1 = u₁.1 := by
              have := hvw_last; simp only [borsukAlt_def, hm0, Nat.zero_mod, ↓reduceIte] at this
              exact this
            have h0 : (vw (Fin.last m)).1 = u₀.1 := by
              rw [show Fin.last m = (0 : Fin (m + 1)) from Fin.ext (by simp [hm0])]
              exact congrArg Subtype.val hvw0
            exact Subtype.ext (hlast.symm.trans h0)
          subst hu_eq
          have hQ_nil : Homotopic (Q ib) Walk.nil :=
            borsukApproxWalk_contract_even hneg q (Q ib) (by simp [Q, hq, two_mul]) fun h hh ↦ by
              simp only [Q, Walk.getVert_copy]
              rw [borsukApproxWalkOfAngle_getVert hneg hε (by omega)]
              congr 1; dsimp [w]
              rw [hxb, hF_bdry, hg0 hm0, nearestApproxVertex_eq_of_mem hV (vw 0).2]
          exact (eq_of_heq hW_nil).symm ▸ hQ_nil.symm
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
          have hsub := borsukApproxWalk_subwalk_homotopic hneg hε vw hvw_step (w ib)
            (fun j ↦ hw_adj (Or.inl ⟨le_rfl, Nat.le_succ _⟩) (Or.inl ⟨Nat.le_succ _, by simp⟩))
            jm hjm0 (hjml hm_pos) hjm_mod hjm_mono
            (fun i ↦ by
              dsimp [w]; rw [hxb, hF_bdry, hg_eval i, nearestApproxVertex_eq_of_mem hV (vw i).2])
            (fun i h hlo hhi ↦ by
              have hadd := hg_add i h hlo hhi
              change sphereAngle (vw i.castSucc).1 (g (y h)) +
                  sphereAngle (g (y h)) (vw i.succ).1 =
                sphereAngle (vw i.castSucc).1 (vw i.succ).1 at hadd
              rw [sphereAngle_comm (g (y h)) (vw i.succ).1] at hadd
              have hF_eq : F (x ib, y h) = g (y h) := by rw [hxb, hF_bdry]
              have hnear : sphereAngle (w ib h).1 (F (x ib, y h)) ≤
                  sphereAngle (vw i.succ).1 (F (x ib, y h)) :=
                nearestApproxVertex_le hV (F (x ib, y h)) (vw i.succ).2
              have htri := sphereAngle_triangle (vw i.castSucc).1 (F (x ib, y h)) (w ib h).1
              rw [sphereAngle_comm (F (x ib, y h)) (w ib h).1] at htri
              rw [hF_eq] at htri hnear; linarith [hvw_step i])
          have hwalk_eq : borsukApproxWalkOfAngle hneg hε vw hvw_step =
              borsukApproxWalk hneg (unflipWalk hneg W) (unflipWalk_adj hneg W) :=
            walk_eq_of_length_eq_of_getVert_eq (by simp) fun i hi ↦ by
              have hi' : i ≤ W.length := by simpa using hi
              rw [borsukApproxWalkOfAngle_getVert hneg hε hi', borsukApproxWalk_getVert hneg hi']
          have hW_eq : W = (borsukApproxWalkOfAngle hneg hε vw hvw_step).copy
              hvw0 (borsukAltSub_unflipWalk_last hneg W) := by
            rw [hwalk_eq]; exact (borsukApproxWalk_unflipWalk_copy hneg W).symm
          have hsub' := hsub.copy hvw0 (borsukAltSub_unflipWalk_last hneg W)
          simp only [Walk.copy_copy] at hsub'; rw [hW_eq]; exact hsub'
      have hP_Q0 : Homotopic P (Q 0) :=
        hside P 0 0 hx0 jk f ht_mod.symm hjk0 hjkl hjk_mod hjk_mono hjk_val
          (fun i ↦ piecewiseSlerp_eval k (fun i ↦ (v i).1)
            (fun i ↦ (hv_step i).trans_le hε) i (y (jk i)) (hjk_val i))
          (fun i h hlo hhi ↦ by
            have hk_pos : 0 < k := Nat.zero_lt_of_lt i.isLt
            have h1 : (y (jk i.castSucc) : ℝ) ≤ (y h : ℝ) := hy_mono hlo
            have h2 : (y h : ℝ) ≤ (y (jk i.succ) : ℝ) := hy_mono hhi
            rw [hjk_val i.castSucc, max_eq_left hk_pos] at h1
            rw [hjk_val i.succ, max_eq_left hk_pos] at h2
            exact sphereAngle_piecewiseSlerp_add hk_pos (fun i ↦ (v i).1)
              (fun i ↦ (hv_step i).trans_le hε) i
              ⟨h1, by simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using h2⟩)
          (fun hk0 z ↦ piecewiseSlerp_eq_of_eq_zero hk0 _ _ z)
          (fun z ↦ F.apply_zero z)
      have hQs_P' : Homotopic (Q (Fin.last s)) P' :=
        (hside P' (Fin.last s) 1 hxs jl
          (f'.cast (congrArg Subtype.val (hv'0.trans hv0.symm))
            (congrArg Subtype.val vlast_eq.symm))
          (hmod.symm.trans ht_mod.symm) hjl0 hjll hjl_mod hjl_mono hjl_val
          (fun i ↦ piecewiseSlerp_eval ℓ (fun i ↦ (v' i).1)
            (fun i ↦ (hv'_step i).trans_le hε) i (y (jl i)) (hjl_val i))
          (fun i h hlo hhi ↦ by
            have hl_pos : 0 < ℓ := Nat.zero_lt_of_lt i.isLt
            have h1 : (y (jl i.castSucc) : ℝ) ≤ (y h : ℝ) := hy_mono hlo
            have h2 : (y h : ℝ) ≤ (y (jl i.succ) : ℝ) := hy_mono hhi
            rw [hjl_val i.castSucc, max_eq_left hl_pos] at h1
            rw [hjl_val i.succ, max_eq_left hl_pos] at h2
            exact sphereAngle_piecewiseSlerp_add hl_pos (fun i ↦ (v' i).1)
              (fun i ↦ (hv'_step i).trans_le hε) i
              ⟨h1, by simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using h2⟩)
          (fun hl0 z ↦ by
            simp only [f', Path.cast_coe]; exact piecewiseSlerp_eq_of_eq_zero hl0 _ _ z)
          (fun z ↦ F.apply_one z)).symm
      exact hP_Q0.trans (hQ_chain.trans hQs_P')
end
end Papers.arxiv_2206_07525
