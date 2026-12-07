module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.StabilityBounds

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Stability Characterization of Positively Invariant Sets

This module formalizes the main stability characterizations of Section 6
of `arXiv:2202.00223v2` (`arXiv:2202.00223`): the sufficiency direction and the sharp repaired
necessary and sufficient stability characterizations (`th_stability`, `cor_stability`), proved
under standard Lean axioms.

## Main declarations

* `th_stability`: sharp repaired necessary and sufficient stability characterization for a
  positively invariant set $\mathcal{I}_{p,q,q',p'}$.
* `cor_stability`: simplified stability characterization when $\mathcal{I}_{p,q,q',p'}$ has at
  least one $\mathtt{A}$-fixed and at least one $\mathtt{B}$-fixed type.

## Source correspondence

* Section 6, `Proposition \ref{th_stability}`: `th_stability`.
* Section 6, `Theorem \ref{cor_stability}`: `cor_stability`.

## Formalization Notes

* Condition (4) of `Proposition \ref{th_stability}` and condition (1) of
  `Theorem \ref{cor_stability}` in `arXiv:2202.00223v2` omit the boundary configuration
  $p = 0, p' = 1, q = b + 1, n'_1 = 1, A(\mathbf{z}) = 1$ with $\mathcal{L}(\mathbf{z}) =
  \emptyset$, and conditions (2)–(3) of `Theorem \ref{cor_stability}` require the uniform
  benchmarks `vAUniform` and `wBUniform` when $z_{\mathcal{W}} \in \{0, n_{\mathcal{W}}\}$.
-/

public section

namespace Papers.arxiv_2202_00223

section StabilityCharacterization

variable {P : Population}

private lemma inter_Ioc_eq_empty_iff {p u : ℕ} {S : Finset ℕ} :
    S ∩ Finset.Ioc p u = ∅ ↔ ∀ i ∈ S, ¬ (p < i ∧ i ≤ u) := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [Finset.mem_inter, Finset.mem_Ioc, not_and]

private lemma inter_Ico_eq_empty_iff {u q : ℕ} {S : Finset ℕ} :
    S ∩ Finset.Ico u q = ∅ ↔ ∀ i ∈ S, ¬ (u ≤ i ∧ i < q) := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [Finset.mem_inter, Finset.mem_Ico, not_and]

private lemma l1Dist_subAnti_subAnti_eq {x z : State P} (i : Fin P.b)
    (heq : x.xAnti i = z.xAnti i) (hx : 0 < x.xAnti i) (hz : 0 < z.xAnti i) :
    l1Dist (x.subAnti i hx) (z.subAnti i hz) = l1Dist x z := by
  rw [l1Dist_def, l1Dist_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = i
  · subst hk; simp [heq]
  · simp [hk]

private lemma l1Dist_addAnti_addAnti_eq {x z : State P} (i : Fin P.b)
    (heq : x.xAnti i = z.xAnti i) (hx : x.xAnti i < P.nAnti i) (hz : z.xAnti i < P.nAnti i) :
    l1Dist (x.addAnti i hx) (z.addAnti i hz) = l1Dist x z := by
  rw [l1Dist_def, l1Dist_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = i
  · subst hk; simp [heq]
  · simp [hk]

private lemma l1Dist_subCoord_subCoord_eq {x z : State P} (j : Fin P.b')
    (heq : x.xCoord j = z.xCoord j) (hx : 0 < x.xCoord j) (hz : 0 < z.xCoord j) :
    l1Dist (x.subCoord j hx) (z.subCoord j hz) = l1Dist x z := by
  rw [l1Dist_def, l1Dist_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = j
  · subst hk; simp [heq]
  · simp [hk]

private lemma l1Dist_addCoord_addCoord_eq {x z : State P} (j : Fin P.b')
    (heq : x.xCoord j = z.xCoord j) (hx : x.xCoord j < P.nCoord j) (hz : z.xCoord j < P.nCoord j) :
    l1Dist (x.addCoord j hx) (z.addCoord j hz) = l1Dist x z := by
  rw [l1Dist_def, l1Dist_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = j
  · subst hk; simp [heq]
  · simp [hk]

private lemma inter_prod_eq_zero_of_subset {R L : Finset ℕ} {a1 a2 b1 b2 : ℕ}
    (hprod : (R ∩ Finset.Ico a1 b1).card * (L ∩ Finset.Ioc a1 b1).card = 0)
    (ha : a1 ≤ a2) (hb : b2 ≤ b1) :
    (R ∩ Finset.Ico a2 b2).card * (L ∩ Finset.Ioc a2 b2).card = 0 := by
  rcases Nat.mul_eq_zero.mp hprod with hR0 | hL0
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hR0
    have hE : R ∩ Finset.Ico a2 b2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      hR0 i (by
        simp only [Finset.mem_inter, Finset.mem_Ico] at hi ⊢
        exact ⟨hi.1, le_trans ha hi.2.1, lt_of_lt_of_le hi.2.2 hb⟩)
    simp [hE]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hL0
    have hE : L ∩ Finset.Ioc a2 b2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      hL0 i (by
        simp only [Finset.mem_inter, Finset.mem_Ioc] at hi ⊢
        exact ⟨hi.1, lt_of_le_of_lt ha hi.2.1, le_trans hi.2.2 hb⟩)
    simp [hE]

private lemma distToSet_wand_subCoord {p q q' p' s : ℕ} {z x : State P}
    (hz : z ∈ ISet P p q q' p') (hsb : s - 1 < P.b)
    (hxAnti_ne : ∀ i : Fin P.b, i ≠ ⟨s - 1, hsb⟩ → x.xAnti i = z.xAnti i)
    (hxAnti_same : Int.natAbs ((x.xAnti ⟨s - 1, hsb⟩ : ℤ) - z.xAnti ⟨s - 1, hsb⟩) = 1)
    (hxCoord : x.xCoord = z.xCoord) {jv : Fin P.b'} (hjv : 0 < x.xCoord jv)
    (hjp' : ¬ jv.val + 1 ≤ p') (hjq' : jv.val + 1 < q') :
    distToSet (x.subCoord jv hjv) (ISet P p q q' p') ≤ 1 := by
  have hjv' : 0 < z.xCoord jv := by rwa [← hxCoord]
  refine (distToSet_le_one_iff _ _).mpr ⟨z.subCoord jv hjv',
    subCoord_mem_ISet_of_wandering hz jv (by omega) hjq' hjv', (l1Dist_eq_one_of_anti_diff
      ⟨s - 1, hsb⟩ (fun j ↦ by
        have hxc : x.xCoord j = z.xCoord j := congrFun hxCoord j
        by_cases hj : j = jv
        · subst hj; simp [hxc]
        · simp [hj, hxc])
      (fun i hi ↦ by rw [State.subCoord_xAnti, State.subCoord_xAnti]; exact hxAnti_ne i hi)
      (by rw [State.subCoord_xAnti, State.subCoord_xAnti]; exact hxAnti_same)).le⟩

private lemma distToSet_wand_addCoord {p q q' p' s : ℕ} {z x : State P}
    (hz : z ∈ ISet P p q q' p') (hsb : s - 1 < P.b)
    (hxAnti_ne : ∀ i : Fin P.b, i ≠ ⟨s - 1, hsb⟩ → x.xAnti i = z.xAnti i)
    (hxAnti_same : Int.natAbs ((x.xAnti ⟨s - 1, hsb⟩ : ℤ) - z.xAnti ⟨s - 1, hsb⟩) = 1)
    (hxCoord : x.xCoord = z.xCoord) {jv : Fin P.b'} (hjv : x.xCoord jv < P.nCoord jv)
    (hjp' : ¬ jv.val + 1 ≤ p') (hjq' : jv.val + 1 < q') :
    distToSet (x.addCoord jv hjv) (ISet P p q q' p') ≤ 1 := by
  have hjv' : z.xCoord jv < P.nCoord jv := by rwa [← hxCoord]
  refine (distToSet_le_one_iff _ _).mpr ⟨z.addCoord jv hjv',
    addCoord_mem_ISet_of_wandering hz jv (by omega) hjq' hjv', (l1Dist_eq_one_of_anti_diff
      ⟨s - 1, hsb⟩ (fun j ↦ by
        have hxc : x.xCoord j = z.xCoord j := congrFun hxCoord j
        by_cases hj : j = jv
        · subst hj; simp [hxc]
        · simp [hj, hxc])
      (fun i hi ↦ by rw [State.addCoord_xAnti, State.addCoord_xAnti]; exact hxAnti_ne i hi)
      (by rw [State.addCoord_xAnti, State.addCoord_xAnti]; exact hxAnti_same)).le⟩

private lemma suff_addWand {p q q' p' s : ℕ}
    (hquad : IsQuadruple P p q q' p')
    (hinv : IsPosInvariant (ISet P p q q' p')) {z y : State P} (hz : z ∈ ISet P p q q' p')
    (hps : p < s) (hsq : s < q) (hsb : s - 1 < P.b)
    (hs : z.xAnti ⟨s - 1, hsb⟩ < P.nAnti ⟨s - 1, hsb⟩)
    (hxI : z.addOneAnti s (by have := hquad.2.2.1; omega) hs ∉ ISet P p q q' p')
    (h1 : ((z.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt q'⌉ - 1) →
      LSet P p q p' z ∩ Finset.Ioc p (benchE P p q z) = ∅)
    (h5a : zW P p q z < nW P p q →
      (RSet P p q q' z ∩ Finset.Ico (wB P p q z) (benchE P p q z)).card *
        (LSet P p q p' z ∩ Finset.Ioc (wB P p q z) (benchE P p q z)).card = 0)
    (h6 : (zW P p q z < nW P p q - 1 ∨ q + q' ≤ P.b + P.b' + 1) →
      LSet P p q p' z ∩ Finset.Ioc p (wA P p q z) = ∅)
    (hstep : IsStep (z.addOneAnti s (by have := hquad.2.2.1; omega) hs) y) :
    distToSet y (ISet P p q q' p') ≤ 1 := by
  have ⟨hpb, _, hqb, hp'b, _, _⟩ := hquad
  set x := z.addOneAnti s (by omega) hs; have hs1 : 1 ≤ s ∧ s ≤ P.b := ⟨by omega, by omega⟩
  have hzW : zW P p q z < nW P p q :=
    (zW_lt_nW_iff z).mpr ⟨s, Finset.mem_Ico.mpr ⟨by omega, hsq⟩, hsb, hs⟩
  have hsE : s ≤ benchE P p q z := le_benchE_of_lt hps hsq hsb hs
  have hLne := mt (addOneAnti_mem_ISet_iff hquad hz hps hsq hsb hs).mpr hxI
  have hxnum : (x.numA : ℝ) = z.numA + 1 := by
    rw [State.numA_addOneAnti z s hs1 hs, Nat.cast_add, Nat.cast_one]
  rcases isStep_cases hstep with rfl | ⟨iv, hiv, hlt, rfl⟩ | ⟨iv, hiv, hle, rfl⟩ |
      ⟨jv, hjv, hlt, rfl⟩ | ⟨jv, hjv, hle, rfl⟩
  · exact (distToSet_le_one_iff _ _).mpr ⟨z, hz, by rw [l1Dist_comm]; simp [x]⟩
  · by_cases hvp : iv.val + 1 ≤ p
    · have := tauAntiExt_le_of_lt p hpb iv (by omega)
      have hfl : ⌊P.tauAntiExt p⌋ < (z.numA : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast (by linarith : P.tauAntiExt p < z.numA))
      have := numA_le_floor_tauAntiExt_add_one_of_isPosInvariant hquad hinv hz
      have hLe := h1 (Or.inl (by omega)); rw [inter_Ioc_eq_empty_iff] at hLe
      exact absurd (fun i hi ⟨hpi, his⟩ ↦ hLe i hi ⟨hpi, le_trans his hsE⟩) hLne
    · by_cases hvq : iv.val + 1 < q
      · by_cases hsv : s ≤ iv.val + 1
        · by_cases hEq : s = iv.val + 1
          · have hiv_eq : iv = ⟨s - 1, hsb⟩ := Fin.ext (by dsimp; omega)
            subst hiv_eq; change distToSet ((z.addOneAnti s hs1 hs).subOneAnti s hs1 hiv) _ ≤ 1
            rw [addOneAnti_subOneAnti_cancel z hs1 hs hiv, (distToSet_eq_zero_iff _ _).mpr hz]
            exact zero_le_one
          · have hiv' : 0 < z.xAnti iv := by
              rwa [State.addOneAnti_xAnti_ne z hs1 hs (by omega)] at hiv
            have hyI : x.subAnti iv hiv ∈ ISet P p q q' p' := by
              change (z.addOneAnti s hs1 hs).subOneAnti (iv.val + 1) ⟨by omega, by omega⟩ hiv ∈ _
              exact lem_stability4 hquad hz hps (by omega) hvq hs (by simpa using hiv')
            rw [(distToSet_eq_zero_iff _ _).mpr hyI]; exact zero_le_one
        · have hiv' : 0 < z.xAnti iv := by
            rwa [State.addOneAnti_xAnti_ne z hs1 hs (by omega)] at hiv
          have hwv : wB P p q z ≤ iv.val + 1 := by
            rw [wB_eq_wBUniform_of_lt hzW]
            exact wBUniform_le_of_mem (v := iv.val + 1) (by omega) hvq iv.isLt hiv'
              (by simpa using (by linarith : P.tauAnti iv < z.numA))
          have hdist := (lem_stability hquad hz (s := s) (v := iv.val + 1) (by omega)
            (by omega) hsq hs (by simpa using hiv')).1.mp
            (inter_prod_eq_zero_of_subset (h5a hzW) hwv hsE)
          exact hdist
      · have := hz.1.2.1 iv (by omega)
        rw [State.addOneAnti_xAnti_ne z hs1 hs (by omega), this] at hiv; omega
  · by_cases hvp : iv.val + 1 ≤ p
    · have := hz.1.1 iv (by omega)
      rw [State.addOneAnti_xAnti_ne z hs1 hs (by omega), this] at hiv; omega
    · by_cases hvq : iv.val + 1 < q
      · have hsv : s = iv.val + 1 → z.xAnti ⟨s - 1, hsb⟩ + 2 ≤ P.nAnti ⟨s - 1, hsb⟩ :=
          fun hEq ↦ by
            have hiv_eq : iv = ⟨s - 1, hsb⟩ := Fin.ext (by dsimp; omega)
            rw [hiv_eq, State.addOneAnti_xAnti_same] at hiv; omega
        have hiv' : z.xAnti iv < P.nAnti iv := by
          by_cases hEq : s = iv.val + 1
          · have hiv_eq : iv = ⟨s - 1, hsb⟩ := Fin.ext (by dsimp; omega); rw [hiv_eq]; exact hs
          · rwa [State.addOneAnti_xAnti_ne z hs1 hs (by omega)] at hiv
        have hvw : iv.val + 1 ≤ wA P p q z := le_wA_of_mem (v := iv.val + 1) (by omega) hvq
          iv.isLt hiv' (by simpa using (by linarith : (z.numA : ℝ) ≤ P.tauAnti iv - 1))
        have hzWx : zW P p q x < nW P p q := (zW_lt_nW_iff x).mpr
          ⟨iv.val + 1, Finset.mem_Ico.mpr ⟨by omega, hvq⟩, iv.isLt, hiv⟩
        have hzWsum : zW P p q x = zW P p q z + 1 :=
          sumXAntiIcc_addOneAnti_of_mem (a := p + 1) (b := q - 1) z hs1 hs (by omega) (by omega)
        have hLe := h6 (Or.inl (by omega)); rw [inter_Ioc_eq_empty_iff] at hLe
        have hdist := (lem_stability2 hquad hz (s := s) (v := iv.val + 1) hps hsq (by omega) hvq
          hsv hs (by simpa using hiv')).mp
          (fun i hi ⟨hpi, him⟩ ↦ hLe i hi ⟨hpi, le_trans him (le_trans (min_le_left _ _) hvw)⟩)
        exact hdist
      · have := tauAntiExt_lt_numA_of_isPosInvariant hquad hinv hz
        have := tauAnti_le_of_ge q (by omega) iv (by omega); linarith
  · by_cases hjp' : jv.val + 1 ≤ p'
    · have := tauCoordExt_add_one_le_numA_of_isPosInvariant hquad hinv hz
      have := tauCoord_le_of_lt p' hp'b jv (by omega); linarith
    · by_cases hjq' : jv.val + 1 < q'
      · exact distToSet_wand_subCoord hz hsb (fun i hi ↦ State.addOneAnti_xAnti_ne z hs1 hs
          (fun h ↦ hi (Fin.ext (by change i.val = s - 1; omega))))
          (by rw [State.addOneAnti_xAnti_same z s hs1 hs]; omega) rfl hjv hjp' hjq'
      · have := hz.1.2.2.2 jv (by omega); change 0 < z.xCoord jv at hjv; omega
  · by_cases hjp' : jv.val + 1 ≤ p'
    · have := hz.1.2.2.1 jv (by omega); change z.xCoord jv = P.nCoord jv at this
      change z.xCoord jv < P.nCoord jv at hjv; omega
    · by_cases hjq' : jv.val + 1 < q'
      · exact distToSet_wand_addCoord hz hsb (fun i hi ↦ State.addOneAnti_xAnti_ne z hs1 hs
          (fun h ↦ hi (Fin.ext (by change i.val = s - 1; omega))))
          (by rw [State.addOneAnti_xAnti_same z s hs1 hs]; omega) rfl hjv hjp' hjq'
      · have := tauCoordExt_le_of_ge q' (by omega) jv (by omega)
        have hcl : ⌈P.tauCoordExt q'⌉ ≤ (x.numA : ℤ) := Int.ceil_le.mpr (by push_cast; linarith)
        have := numA_le_ceil_tauCoordExt_sub_one_of_isPosInvariant hquad hinv hz
        have hLe := h1 (Or.inr (by
          have : (x.numA : ℤ) = z.numA + 1 := by exact_mod_cast State.numA_addOneAnti z s hs1 hs
          omega))
        rw [inter_Ioc_eq_empty_iff] at hLe
        exact False.elim (hLne fun i hi ⟨hpi, his⟩ ↦ hLe i hi ⟨hpi, le_trans his hsE⟩)

private lemma suff_subWand {p q q' p' s : ℕ}
    (hquad : IsQuadruple P p q q' p')
    (hinv : IsPosInvariant (ISet P p q q' p')) {z y : State P} (hz : z ∈ ISet P p q q' p')
    (hps : p < s) (hsq : s < q) (hsb : s - 1 < P.b) (hs : 0 < z.xAnti ⟨s - 1, hsb⟩)
    (hxI : z.subOneAnti s (by have := hquad.2.2.1; omega) hs ∉ ISet P p q q' p')
    (h2 : ((z.numA : ℤ) = ⌊P.tauAntiExt q⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt p'⌉ + 1) →
      RSet P p q q' z ∩ Finset.Ico (benchF P p q z) q = ∅)
    (h5b : 0 < zW P p q z →
      (RSet P p q q' z ∩ Finset.Ico (benchF P p q z) (vA P p q z)).card *
        (LSet P p q p' z ∩ Finset.Ioc (benchF P p q z) (vA P p q z)).card = 0)
    (h7 : (1 < zW P p q z ∨ 1 ≤ p + p') → RSet P p q q' z ∩ Finset.Ico (vB P p q z) q = ∅)
    (hstep : IsStep (z.subOneAnti s (by have := hquad.2.2.1; omega) hs) y) :
    distToSet y (ISet P p q q' p') ≤ 1 := by
  have ⟨hpb, _, hqb, hp'b, _, _⟩ := hquad
  set x := z.subOneAnti s (by omega) hs; have hs1 : 1 ≤ s ∧ s ≤ P.b := ⟨by omega, by omega⟩
  have hzW : 0 < zW P p q z :=
    (zero_lt_zW_iff z).mpr ⟨s, Finset.mem_Ico.mpr ⟨by omega, hsq⟩, hsb, hs⟩
  have hFs : benchF P p q z ≤ s := benchF_le_of_pos hps hsq hsb hs
  have hRne := mt (subOneAnti_mem_ISet_iff hquad hz hps hsq hsb hs).mpr hxI
  have hz1 : 1 ≤ z.numA := one_le_numA_of_xAnti_pos hs
  have hxnumZ : x.numA + 1 = z.numA := by rw [State.numA_subOneAnti]; omega
  have hxnum : (x.numA : ℝ) + 1 = z.numA := by exact_mod_cast hxnumZ
  rcases isStep_cases hstep with rfl | ⟨iv, hiv, hlt, rfl⟩ | ⟨iv, hiv, hle, rfl⟩ |
      ⟨jv, hjv, hlt, rfl⟩ | ⟨jv, hjv, hle, rfl⟩
  · exact (distToSet_le_one_iff _ _).mpr ⟨z, hz, by rw [l1Dist_comm]; simp [x]⟩
  · by_cases hvp : iv.val + 1 ≤ p
    · have := numA_le_tauAntiExt_add_one_of_isPosInvariant hquad hinv hz
      have := tauAntiExt_le_of_lt p hpb iv (by omega); linarith
    · by_cases hvq : iv.val + 1 < q
      · have hsv : s = iv.val + 1 → 2 ≤ z.xAnti ⟨s - 1, hsb⟩ := fun hEq ↦ by
          have hiv_eq : iv = ⟨s - 1, hsb⟩ := Fin.ext (by dsimp; omega)
          rw [hiv_eq, State.subOneAnti_xAnti_same] at hiv; omega
        have hiv' : 0 < z.xAnti iv := by
          by_cases hEq : s = iv.val + 1
          · have hiv_eq : iv = ⟨s - 1, hsb⟩ := Fin.ext (by dsimp; omega); rw [hiv_eq]; exact hs
          · rwa [State.subOneAnti_xAnti_ne z hs1 hs (by omega)] at hiv
        have hvv : vB P p q z ≤ iv.val + 1 := vB_le_of_mem (v := iv.val + 1) (by omega) hvq
          iv.isLt hiv' (by simpa using (by linarith : P.tauAnti iv + 2 < z.numA))
        have hzWx : 0 < zW P p q x := (zero_lt_zW_iff x).mpr
          ⟨iv.val + 1, Finset.mem_Ico.mpr ⟨by omega, hvq⟩, iv.isLt, hiv⟩
        have hzWsum :=
          sumXAntiIcc_subOneAnti_of_mem (a := p + 1) (b := q - 1) z hs1 hs (by omega) (by omega)
        change 1 ≤ zW P p q z ∧ zW P p q x = zW P p q z - 1 at hzWsum
        have hRe := h7 (Or.inl (by omega)); rw [inter_Ico_eq_empty_iff] at hRe
        have hdist := (lem_stability2_sub hquad hz (s := s) (v := iv.val + 1) hps hsq (by omega)
          hvq hsv hs (by simpa using hiv')).mp
          (fun i hi ⟨hmax, hiq⟩ ↦ hRe i hi ⟨le_trans hvv (le_trans (le_max_left _ _) hmax), hiq⟩)
        exact hdist
      · have := hz.1.2.1 iv (by omega)
        rw [State.subOneAnti_xAnti_ne z hs1 hs (by omega), this] at hiv; omega
  · by_cases hvp : iv.val + 1 ≤ p
    · have := hz.1.1 iv (by omega)
      rw [State.subOneAnti_xAnti_ne z hs1 hs (by omega), this] at hiv; omega
    · by_cases hvq : iv.val + 1 < q
      · by_cases hvs : iv.val + 1 ≤ s
        · by_cases hEq : iv.val + 1 = s
          · have hiv_eq : iv = ⟨s - 1, hsb⟩ := Fin.ext (by dsimp; omega)
            subst hiv_eq; change distToSet ((z.subOneAnti s hs1 hs).addOneAnti s hs1 hiv) _ ≤ 1
            rw [subOneAnti_addOneAnti_cancel z hs1 hs hiv, (distToSet_eq_zero_iff _ _).mpr hz]
            exact zero_le_one
          · have hiv' : z.xAnti iv < P.nAnti iv := by
              rwa [State.subOneAnti_xAnti_ne z hs1 hs (by omega)] at hiv
            have hyI : x.addAnti iv hiv ∈ ISet P p q q' p' := by
              change (z.subOneAnti s hs1 hs).addOneAnti (iv.val + 1) ⟨by omega, iv.isLt⟩ hiv ∈ _
              rw [← addOneAnti_subOneAnti_comm z ⟨by omega, by omega⟩ hs1 hEq
                (by simpa using hiv') hs]
              exact lem_stability4 hquad hz (s := iv.val + 1) (v := s) (by omega) (by omega) hsq
                (by simpa using hiv') hs
            rw [(distToSet_eq_zero_iff _ _).mpr hyI]; exact zero_le_one
        · have hsv : s < iv.val + 1 := by omega
          have hiv' : z.xAnti iv < P.nAnti iv := by
            rwa [State.subOneAnti_xAnti_ne z hs1 hs (by omega)] at hiv
          have hvw : iv.val + 1 ≤ vA P p q z := by
            rw [vA_eq_vAUniform_of_pos hzW]
            exact le_vAUniform_of_mem (v := iv.val + 1) (by omega) hvq iv.isLt hiv'
              (by simpa using (by linarith : (z.numA : ℝ) ≤ P.tauAnti iv + 1))
          have hdist := (lem_stability hquad hz (v := s) (s := iv.val + 1) hps hsv hvq
            (by simpa using hiv') hs).1.mp
            (inter_prod_eq_zero_of_subset (h5b hzW) hFs hvw)
          rw [addOneAnti_subOneAnti_comm z ⟨by omega, by omega⟩ hs1 hsv.ne'
            (by simpa using hiv') hs] at hdist
          exact hdist
      · have := tauAnti_le_of_ge q (by omega) iv (by omega)
        have hfl : (z.numA : ℤ) - 1 ≤ ⌊P.tauAntiExt q⌋ := Int.le_floor.mpr (by push_cast; linarith)
        have := floor_tauAntiExt_add_one_le_numA_of_isPosInvariant hquad hinv hz
        have hRe := h2 (Or.inl (by omega)); rw [inter_Ico_eq_empty_iff] at hRe
        exact False.elim (hRne fun i hi ⟨hsi, hiq⟩ ↦ hRe i hi ⟨le_trans hFs hsi, hiq⟩)
  · by_cases hjp' : jv.val + 1 ≤ p'
    · have := tauCoord_le_of_lt p' hp'b jv (by omega); have := Int.le_ceil (P.tauCoordExt p')
      have hlt_z : (z.numA : ℤ) < ⌈P.tauCoordExt p'⌉ + 2 :=
        by exact_mod_cast (by linarith : (z.numA : ℝ) < (⌈P.tauCoordExt p'⌉ : ℝ) + 2)
      have := ceil_tauCoordExt_add_one_le_numA_of_isPosInvariant hquad hinv hz
      have hRe := h2 (Or.inr (by omega)); rw [inter_Ico_eq_empty_iff] at hRe
      exact False.elim (hRne fun i hi ⟨hsi, hiq⟩ ↦ hRe i hi ⟨le_trans hFs hsi, hiq⟩)
    · by_cases hjq' : jv.val + 1 < q'
      · exact distToSet_wand_subCoord hz hsb (fun i hi ↦ State.subOneAnti_xAnti_ne z hs1 hs
          (fun h ↦ hi (Fin.ext (by change i.val = s - 1; omega))))
          (by rw [State.subOneAnti_xAnti_same z s hs1 hs]; omega) rfl hjv hjp' hjq'
      · have := hz.1.2.2.2 jv (by omega); change 0 < z.xCoord jv at hjv; omega
  · by_cases hjp' : jv.val + 1 ≤ p'
    · have := hz.1.2.2.1 jv (by omega); change z.xCoord jv = P.nCoord jv at this
      change z.xCoord jv < P.nCoord jv at hjv; omega
    · by_cases hjq' : jv.val + 1 < q'
      · exact distToSet_wand_addCoord hz hsb (fun i hi ↦ State.subOneAnti_xAnti_ne z hs1 hs
          (fun h ↦ hi (Fin.ext (by change i.val = s - 1; omega))))
          (by rw [State.subOneAnti_xAnti_same z s hs1 hs]; omega) rfl hjv hjp' hjq'
      · have := numA_lt_tauCoordExt_of_isPosInvariant hquad hinv hz
        have := tauCoordExt_le_of_ge q' (by omega) jv (by omega); linarith

private lemma suff_addFixed {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    {z x y : State P} (hz : z ∈ ISet P p q q' p')
    (hqsum : q + q' ≤ P.b + P.b' + 1) (hnumZ : x.numA = z.numA + 1) (hl1 : l1Dist x z = 1)
    (hAlt : ∀ i : Fin P.b, i.val + 1 < q → x.xAnti i = z.xAnti i)
    (hClt : ∀ j : Fin P.b', j.val + 1 < q' → x.xCoord j = z.xCoord j)
    (hAge : ∀ i : Fin P.b, q ≤ i.val + 1 → ∀ hi : 0 < x.xAnti i, x.subAnti i hi = z)
    (hCge : ∀ j : Fin P.b', q' ≤ j.val + 1 → ∀ hj : 0 < x.xCoord j, x.subCoord j hj = z)
    (h3 : q + q' ≤ P.b + P.b' + 1 →
      (z.numA : ℤ) ≤ min ⌊P.tauAntiExt p⌋ (⌈P.tauCoordExt q'⌉ - 2) ∧
      RSet P p q q' z ∩ Finset.Ico (wBUniform P p q z) q = ∅)
    (h6 : (zW P p q z < nW P p q - 1 ∨ q + q' ≤ P.b + P.b' + 1) →
      LSet P p q p' z ∩ Finset.Ioc p (wA P p q z) = ∅)
    (hstep : IsStep x y) : distToSet y (ISet P p q q' p') ≤ 1 := by
  have ⟨hpb, _, _, hp'b, _, _⟩ := hquad
  have hnum : (x.numA : ℝ) = z.numA + 1 := by exact_mod_cast hnumZ
  rcases isStep_cases hstep with rfl | ⟨iv, hiv, hlt, rfl⟩ | ⟨iv, hiv, hle, rfl⟩ |
      ⟨jv, hjv, hlt, rfl⟩ | ⟨jv, hjv, hle, rfl⟩
  · exact (distToSet_le_one_iff _ _).mpr ⟨z, hz, hl1.le⟩
  · by_cases hvq : iv.val + 1 < q
    · have hiv' : 0 < z.xAnti iv := by rw [← hAlt iv hvq]; exact hiv
      by_cases hvp : iv.val + 1 ≤ p
      · have := tauAntiExt_le_of_lt p hpb iv (by omega)
        have hfl : ⌊P.tauAntiExt p⌋ < (z.numA : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast (by linarith : P.tauAntiExt p < z.numA))
        have h3a := le_trans (h3 hqsum).1 (min_le_left _ _); omega
      · have hwv : wBUniform P p q z ≤ iv.val + 1 := wBUniform_le_of_mem (v := iv.val + 1)
          (by omega) hvq iv.isLt hiv' (by simpa using (by linarith : P.tauAnti iv < z.numA))
        have hRe := (h3 hqsum).2; rw [inter_Ico_eq_empty_iff] at hRe
        exact (distToSet_le_one_iff _ _).mpr ⟨z.subAnti iv hiv',
          (subOneAnti_mem_ISet_iff hquad hz (by omega) hvq iv.isLt (by simpa using hiv')).mpr
            (fun i hi ⟨hvi, hiq⟩ ↦ hRe i hi ⟨le_trans hwv hvi, hiq⟩),
          by rw [l1Dist_subAnti_subAnti_eq iv (hAlt iv hvq) hiv hiv']; exact hl1.le⟩
    · rw [hAge iv (by omega) hiv, (distToSet_eq_zero_iff _ _).mpr hz]; exact zero_le_one
  · by_cases hvp : iv.val + 1 ≤ p
    · rw [hAlt iv (by omega), hz.1.1 iv (by omega)] at hiv; omega
    · by_cases hvq : iv.val + 1 < q
      · have hiv' : z.xAnti iv < P.nAnti iv := by rw [← hAlt iv hvq]; exact hiv
        have hvw : iv.val + 1 ≤ wA P p q z := le_wA_of_mem (v := iv.val + 1) (by omega) hvq
          iv.isLt hiv' (by simpa using (by linarith : (z.numA : ℝ) ≤ P.tauAnti iv - 1))
        have hLe := h6 (Or.inr hqsum); rw [inter_Ioc_eq_empty_iff] at hLe
        exact (distToSet_le_one_iff _ _).mpr ⟨z.addAnti iv hiv',
          (addOneAnti_mem_ISet_iff hquad hz (by omega) hvq iv.isLt (by simpa using hiv')).mpr
            (fun i hi ⟨hpi, hiv_le⟩ ↦ hLe i hi ⟨hpi, le_trans hiv_le hvw⟩),
          by rw [l1Dist_addAnti_addAnti_eq iv (hAlt iv hvq) hiv hiv']; exact hl1.le⟩
      · have := tauAntiExt_lt_numA_of_isPosInvariant hquad hinv hz
        have := tauAnti_le_of_ge q (by omega) iv (by omega); linarith
  · by_cases hjq' : jv.val + 1 < q'
    · have hjv' : 0 < z.xCoord jv := by rw [← hClt jv hjq']; exact hjv
      by_cases hjp' : jv.val + 1 ≤ p'
      · have := tauCoordExt_add_one_le_numA_of_isPosInvariant hquad hinv hz
        have := tauCoord_le_of_lt p' hp'b jv (by omega); linarith
      · exact (distToSet_le_one_iff _ _).mpr
          ⟨z.subCoord jv hjv', subCoord_mem_ISet_of_wandering hz jv (by omega) hjq' hjv',
            by rw [l1Dist_subCoord_subCoord_eq jv (hClt jv hjq') hjv hjv']; exact hl1.le⟩
    · rw [hCge jv (by omega) hjv, (distToSet_eq_zero_iff _ _).mpr hz]; exact zero_le_one
  · by_cases hjp' : jv.val + 1 ≤ p'
    · rw [hClt jv (by omega), hz.1.2.2.1 jv (by omega)] at hjv; omega
    · by_cases hjq' : jv.val + 1 < q'
      · have hjv' : z.xCoord jv < P.nCoord jv := by rw [← hClt jv hjq']; exact hjv
        exact (distToSet_le_one_iff _ _).mpr
          ⟨z.addCoord jv hjv', addCoord_mem_ISet_of_wandering hz jv (by omega) hjq' hjv',
            by rw [l1Dist_addCoord_addCoord_eq jv (hClt jv hjq') hjv hjv']; exact hl1.le⟩
      · have := tauCoordExt_le_of_ge q' (by omega) jv (by omega)
        have hcl : ⌈P.tauCoordExt q'⌉ ≤ (x.numA : ℤ) := Int.ceil_le.mpr (by push_cast; linarith)
        have h3b := le_trans (h3 hqsum).1 (min_le_right _ _); omega

private lemma suff_subFixed {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p'))
    {z x y : State P} (hz : z ∈ ISet P p q q' p')
    (hpsum : 1 ≤ p + p') (hnumZ : x.numA + 1 = z.numA) (hl1 : l1Dist x z = 1)
    (hAgt : ∀ i : Fin P.b, p ≤ i.val → x.xAnti i = z.xAnti i)
    (hCgt : ∀ j : Fin P.b', p' ≤ j.val → x.xCoord j = z.xCoord j)
    (hAle : ∀ i : Fin P.b, i.val < p → ∀ hi : x.xAnti i < P.nAnti i, x.addAnti i hi = z)
    (hCle : ∀ j : Fin P.b', j.val < p' → ∀ hj : x.xCoord j < P.nCoord j, x.addCoord j hj = z)
    (hno_bd : ∀ j : Fin P.b', j.val < p' → 0 < x.xCoord j →
      ¬ (p = 0 ∧ p' = 1 ∧ P.nCoord ⟨0, P.hb'⟩ = 1))
    (h4 : 1 ≤ p + p' →
      ⌊P.tauAntiExt q⌋ + 2 ≤ (z.numA : ℤ) ∧
      (⌈P.tauCoordExt p'⌉ + 2 ≤ (z.numA : ℤ) ∨
        p = 0 ∧ p' = 1 ∧ q = P.b + 1 ∧ P.nCoord ⟨0, P.hb'⟩ = 1 ∧
          z.numA = 1 ∧ LSet P p q p' z = ∅) ∧
      LSet P p q p' z ∩ Finset.Ioc p (vAUniform P p q z) = ∅)
    (h7 : (1 < zW P p q z ∨ 1 ≤ p + p') → RSet P p q q' z ∩ Finset.Ico (vB P p q z) q = ∅)
    (hstep : IsStep x y) : distToSet y (ISet P p q q' p') ≤ 1 := by
  have ⟨hpb, _, _, hp'b, _, _⟩ := hquad
  have hnum : (x.numA : ℝ) + 1 = z.numA := by exact_mod_cast hnumZ
  rcases isStep_cases hstep with rfl | ⟨iv, hiv, hlt, rfl⟩ | ⟨iv, hiv, hle, rfl⟩ |
      ⟨jv, hjv, hlt, rfl⟩ | ⟨jv, hjv, hle, rfl⟩
  · exact (distToSet_le_one_iff _ _).mpr ⟨z, hz, hl1.le⟩
  · by_cases hvp : iv.val + 1 ≤ p
    · have := numA_le_tauAntiExt_add_one_of_isPosInvariant hquad hinv hz
      have := tauAntiExt_le_of_lt p hpb iv (by omega); linarith
    · by_cases hvq : iv.val + 1 < q
      · have hiv' : 0 < z.xAnti iv := by rw [← hAgt iv (by omega)]; exact hiv
        have hvv : vB P p q z ≤ iv.val + 1 := vB_le_of_mem (v := iv.val + 1) (by omega) hvq
          iv.isLt hiv' (by simpa using (by linarith : P.tauAnti iv + 2 < z.numA))
        have hRe := h7 (Or.inr hpsum); rw [inter_Ico_eq_empty_iff] at hRe
        exact (distToSet_le_one_iff _ _).mpr ⟨z.subAnti iv hiv',
          (subOneAnti_mem_ISet_iff hquad hz (by omega) hvq iv.isLt (by simpa using hiv')).mpr
            (fun i hi ⟨hvi, hiq⟩ ↦ hRe i hi ⟨le_trans hvv hvi, hiq⟩),
          by rw [l1Dist_subAnti_subAnti_eq iv (hAgt iv (by omega)) hiv hiv']; exact hl1.le⟩
      · rw [hAgt iv (by omega), hz.1.2.1 iv (by omega)] at hiv; omega
  · by_cases hvp : iv.val + 1 ≤ p
    · rw [hAle iv (by omega) hiv, (distToSet_eq_zero_iff _ _).mpr hz]; exact zero_le_one
    · by_cases hvq : iv.val + 1 < q
      · have hiv' : z.xAnti iv < P.nAnti iv := by rw [← hAgt iv (by omega)]; exact hiv
        have hvw : iv.val + 1 ≤ vAUniform P p q z := le_vAUniform_of_mem (v := iv.val + 1)
          (by omega) hvq iv.isLt hiv'
          (by simpa using (by linarith : (z.numA : ℝ) ≤ P.tauAnti iv + 1))
        have hLe := (h4 hpsum).2.2; rw [inter_Ioc_eq_empty_iff] at hLe
        exact (distToSet_le_one_iff _ _).mpr ⟨z.addAnti iv hiv',
          (addOneAnti_mem_ISet_iff hquad hz (by omega) hvq iv.isLt (by simpa using hiv')).mpr
            (fun i hi ⟨hpi, hiv_le⟩ ↦ hLe i hi ⟨hpi, le_trans hiv_le hvw⟩),
          by rw [l1Dist_addAnti_addAnti_eq iv (hAgt iv (by omega)) hiv hiv']; exact hl1.le⟩
      · have := tauAnti_le_of_ge q (by omega) iv (by omega)
        have hfl : (z.numA : ℤ) - 1 ≤ ⌊P.tauAntiExt q⌋ := Int.le_floor.mpr (by push_cast; linarith)
        have := (h4 hpsum).1; omega
  · by_cases hjp' : jv.val + 1 ≤ p'
    · have := tauCoord_le_of_lt p' hp'b jv (by omega); have := Int.le_ceil (P.tauCoordExt p')
      have hlt_z : (z.numA : ℤ) < ⌈P.tauCoordExt p'⌉ + 2 :=
        by exact_mod_cast (by linarith : (z.numA : ℝ) < (⌈P.tauCoordExt p'⌉ : ℝ) + 2)
      rcases (h4 hpsum).2.1 with hge | ⟨hp0, hp'1, _, hn1, _, _⟩
      · omega
      · exact False.elim (hno_bd jv (by omega) hjv ⟨hp0, hp'1, hn1⟩)
    · by_cases hjq' : jv.val + 1 < q'
      · have hjv' : 0 < z.xCoord jv := by rw [← hCgt jv (by omega)]; exact hjv
        exact (distToSet_le_one_iff _ _).mpr
          ⟨z.subCoord jv hjv', subCoord_mem_ISet_of_wandering hz jv (by omega) hjq' hjv',
            by rw [l1Dist_subCoord_subCoord_eq jv (hCgt jv (by omega)) hjv hjv']; exact hl1.le⟩
      · rw [hCgt jv (by omega), hz.1.2.2.2 jv (by omega)] at hjv; omega
  · by_cases hjp' : jv.val + 1 ≤ p'
    · rw [hCle jv (by omega) hjv, (distToSet_eq_zero_iff _ _).mpr hz]; exact zero_le_one
    · by_cases hjq' : jv.val + 1 < q'
      · have hjv' : z.xCoord jv < P.nCoord jv := by rw [← hCgt jv (by omega)]; exact hjv
        exact (distToSet_le_one_iff _ _).mpr
          ⟨z.addCoord jv hjv', addCoord_mem_ISet_of_wandering hz jv (by omega) hjq' hjv',
            by rw [l1Dist_addCoord_addCoord_eq jv (hCgt jv (by omega)) hjv hjv']; exact hl1.le⟩
      · have := numA_lt_tauCoordExt_of_isPosInvariant hquad hinv hz
        have := tauCoordExt_le_of_ge q' (by omega) jv (by omega); linarith

private lemma addAnti_subAnti_cancel' (z : State P) (i : Fin P.b) (hi : z.xAnti i < P.nAnti i)
    (hpos : 0 < (z.addAnti i hi).xAnti i) : (z.addAnti i hi).subAnti i hpos = z := by
  ext k
  · by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · rfl

private lemma subAnti_addAnti_cancel' (z : State P) (i : Fin P.b) (hi : 0 < z.xAnti i)
    (hlt : (z.subAnti i hi).xAnti i < P.nAnti i) : (z.subAnti i hi).addAnti i hlt = z := by
  ext k
  · by_cases hk : k = i
    · subst hk; rw [State.addAnti_xAnti_same, State.subAnti_xAnti_same]; omega
    · simp [hk]
  · rfl

private lemma addCoord_subCoord_cancel' (z : State P) (j : Fin P.b') (hj : z.xCoord j < P.nCoord j)
    (hpos : 0 < (z.addCoord j hj).xCoord j) : (z.addCoord j hj).subCoord j hpos = z := by
  ext k
  · rfl
  · by_cases hk : k = j
    · subst hk; simp
    · simp [hk]

private lemma subCoord_addCoord_cancel' (z : State P) (j : Fin P.b') (hj : 0 < z.xCoord j)
    (hlt : (z.subCoord j hj).xCoord j < P.nCoord j) : (z.subCoord j hj).addCoord j hlt = z := by
  ext k
  · rfl
  · by_cases hk : k = j
    · subst hk; rw [State.addCoord_xCoord_same, State.subCoord_xCoord_same]; omega
    · simp [hk]

private lemma th_stability_sufficiency {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p')
    (hinv : IsPosInvariant (ISet P p q q' p'))
    (hcond : ∀ z ∈ ISet P p q q' p',
      (((z.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt q'⌉ - 1) →
        LSet P p q p' z ∩ Finset.Ioc p (benchE P p q z) = ∅) ∧
      (((z.numA : ℤ) = ⌊P.tauAntiExt q⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt p'⌉ + 1) →
        RSet P p q q' z ∩ Finset.Ico (benchF P p q z) q = ∅) ∧
      (q + q' ≤ P.b + P.b' + 1 →
        (z.numA : ℤ) ≤ min ⌊P.tauAntiExt p⌋ (⌈P.tauCoordExt q'⌉ - 2) ∧
        RSet P p q q' z ∩ Finset.Ico (wBUniform P p q z) q = ∅) ∧
      (1 ≤ p + p' →
        ⌊P.tauAntiExt q⌋ + 2 ≤ (z.numA : ℤ) ∧
        (⌈P.tauCoordExt p'⌉ + 2 ≤ (z.numA : ℤ) ∨
          p = 0 ∧ p' = 1 ∧ q = P.b + 1 ∧ P.nCoord ⟨0, P.hb'⟩ = 1 ∧
            z.numA = 1 ∧ LSet P p q p' z = ∅) ∧
        LSet P p q p' z ∩ Finset.Ioc p (vAUniform P p q z) = ∅) ∧
      ((zW P p q z < nW P p q →
          (RSet P p q q' z ∩ Finset.Ico (wB P p q z) (benchE P p q z)).card *
            (LSet P p q p' z ∩ Finset.Ioc (wB P p q z) (benchE P p q z)).card = 0) ∧
        (0 < zW P p q z →
          (RSet P p q q' z ∩ Finset.Ico (benchF P p q z) (vA P p q z)).card *
            (LSet P p q p' z ∩ Finset.Ioc (benchF P p q z) (vA P p q z)).card = 0)) ∧
      ((zW P p q z < nW P p q - 1 ∨ q + q' ≤ P.b + P.b' + 1) →
        LSet P p q p' z ∩ Finset.Ioc p (wA P p q z) = ∅) ∧
      ((1 < zW P p q z ∨ 1 ≤ p + p') → RSet P p q q' z ∩ Finset.Ico (vB P p q z) q = ∅)) :
    IsStable (ISet P p q q' p') := by
  have ⟨_, _, hqb, _, _, hq'b⟩ := hquad
  refine (lem_stabilityDefinition hinv).mpr fun {x y} hx1 hstep ↦ ?_
  obtain ⟨hxI, z, hz, hxz1⟩ := (distToSet_eq_one_iff x _).mp hx1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcond z hz; rw [l1Dist_comm] at hxz1
  rcases (l1Dist_eq_one_iff z x).mp hxz1 with
      ⟨is, his, hxeq⟩ | ⟨is, his, hxeq⟩ | ⟨js, hjs, hxeq⟩ | ⟨js, hjs, hxeq⟩
  · subst hxeq; by_cases hsp : is.val + 1 ≤ p
    · have := hz.1.1 is (by omega); omega
    · by_cases hsq : is.val + 1 < q
      · exact suff_addWand hquad hinv hz (by omega) hsq is.isLt his hxI h1 h5.1 h6 hstep
      · exact suff_addFixed hquad hinv hz (by have := is.isLt; omega) (State.numA_addAnti z is his)
          (by rw [l1Dist_comm]; exact l1Dist_addAnti z is his)
          (fun i hi ↦ State.addAnti_xAnti_ne z his (Fin.ne_of_val_ne (by omega)))
          (fun j _ ↦ congrFun (State.addAnti_xCoord z is his) j)
          (fun i hi1 hi2 ↦ by
            have heq : i = is := by
              by_contra hne; have := hz.1.2.1 i hi1
              rw [State.addAnti_xAnti_ne z his hne] at hi2; omega
            subst i; exact addAnti_subAnti_cancel' z is his hi2)
          (fun j hj hjpos ↦ by
            have := hz.1.2.2.2 j hj; rw [State.addAnti_xCoord] at hjpos; omega)
          h3 h6 hstep
  · subst hxeq; by_cases hsp : is.val + 1 ≤ p
    · have hz1 := one_le_numA_of_xAnti_pos his
      exact suff_subFixed hquad hinv hz (by omega) (by rw [State.numA_subAnti]; omega)
        (by rw [l1Dist_comm]; exact l1Dist_subAnti z is his)
        (fun i hi ↦ State.subAnti_xAnti_ne z his (Fin.ne_of_val_ne (by omega)))
        (fun j _ ↦ congrFun (State.subAnti_xCoord z is his) j)
        (fun i hi1 hi2 ↦ by
          have heq : i = is := by
            by_contra hne; have := hz.1.1 i hi1
            rw [State.subAnti_xAnti_ne z his hne] at hi2; omega
          subst i; exact subAnti_addAnti_cancel' z is his hi2)
        (fun j hj hjlt ↦ by have := hz.1.2.2.1 j hj; rw [State.subAnti_xCoord] at hjlt; omega)
        (fun _ _ _ ⟨hp0, _⟩ ↦ by omega) h4 h7 hstep
    · by_cases hsq : is.val + 1 < q
      · exact suff_subWand hquad hinv hz (by omega) hsq is.isLt his hxI h2 h5.2 h7 hstep
      · have := hz.1.2.1 is (by omega); omega
  · subst hxeq; by_cases hsp' : js.val + 1 ≤ p'
    · have := hz.1.2.2.1 js (by omega); omega
    · by_cases hsq' : js.val + 1 < q'
      · exact absurd (addCoord_mem_ISet_of_wandering hz js (by omega) hsq' hjs) hxI
      · exact suff_addFixed hquad hinv hz (by have := js.isLt; omega)
          (State.numA_addCoord z js hjs) (by rw [l1Dist_comm]; exact l1Dist_addCoord z js hjs)
          (fun i _ ↦ congrFun (State.addCoord_xAnti z js hjs) i)
          (fun j hj ↦ State.addCoord_xCoord_ne z hjs (Fin.ne_of_val_ne (by omega)))
          (fun i hi hipos ↦ by have := hz.1.2.1 i hi; rw [State.addCoord_xAnti] at hipos; omega)
          (fun j hj1 hj2 ↦ by
            have heq : j = js := by
              by_contra hne; have := hz.1.2.2.2 j hj1
              rw [State.addCoord_xCoord_ne z hjs hne] at hj2; omega
            subst j; exact addCoord_subCoord_cancel' z js hjs hj2)
          h3 h6 hstep
  · subst hxeq; by_cases hsp' : js.val + 1 ≤ p'
    · have hz1 := one_le_numA_of_xCoord_pos hjs
      exact suff_subFixed hquad hinv hz (by omega) (by rw [State.numA_subCoord]; omega)
        (by rw [l1Dist_comm]; exact l1Dist_subCoord z js hjs)
        (fun i _ ↦ congrFun (State.subCoord_xAnti z js hjs) i)
        (fun j hj ↦ State.subCoord_xCoord_ne z hjs (Fin.ne_of_val_ne (by omega)))
        (fun i hi hilt ↦ by have := hz.1.1 i hi; rw [State.subCoord_xAnti] at hilt; omega)
        (fun j hj1 hj2 ↦ by
          have heq : j = js := by
            by_contra hne; have := hz.1.2.2.1 j hj1
            rw [State.subCoord_xCoord_ne z hjs hne] at hj2; omega
          subst j; exact subCoord_addCoord_cancel' z js hjs hj2)
        (fun j hj hjpos ⟨_, hp'1, hn1⟩ ↦ by
          have hj_eq : j = js := Fin.ext (by omega)
          have hjs0 : js = ⟨0, P.hb'⟩ := Fin.ext (by change js.val = 0; omega)
          subst j
          rw [State.subCoord_xCoord_same, hz.1.2.2.1 js (by omega), hjs0, hn1] at hjpos; omega)
        h4 h7 hstep
    · by_cases hsq' : js.val + 1 < q'
      · exact absurd (subCoord_mem_ISet_of_wandering hz js (by omega) hsq' hjs) hxI
      · have := hz.1.2.2.2 js (by omega); omega

/-- Necessary and sufficient characterization of stability for a positively invariant set
$\mathcal{I}_{p,q,q',p'}$, including the boundary disjunct in the lower coordinator bound when
$p = 0, p' = 1, q = b + 1, n'_1 = 1, A(\mathbf{z}) = 1$ (holds without `TauFloorStrictAnti P`,
generalizing `\eqref{assumption_tauOrdering}`). -/
theorem th_stability {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hinv : IsPosInvariant (ISet P p q q' p')) :
    IsStable (ISet P p q q' p') ↔ ∀ z ∈ ISet P p q q' p',
      (((z.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 1 ∨
          (z.numA : ℤ) = ⌈P.tauCoordExt q'⌉ - 1) →
        LSet P p q p' z ∩ Finset.Ioc p (benchE P p q z) = ∅) ∧
      (((z.numA : ℤ) = ⌊P.tauAntiExt q⌋ + 1 ∨
          (z.numA : ℤ) = ⌈P.tauCoordExt p'⌉ + 1) →
        RSet P p q q' z ∩ Finset.Ico (benchF P p q z) q = ∅) ∧
      (q + q' ≤ P.b + P.b' + 1 →
        (z.numA : ℤ) ≤ min ⌊P.tauAntiExt p⌋ (⌈P.tauCoordExt q'⌉ - 2) ∧
        RSet P p q q' z ∩ Finset.Ico (wBUniform P p q z) q = ∅) ∧
      (1 ≤ p + p' →
        ⌊P.tauAntiExt q⌋ + 2 ≤ (z.numA : ℤ) ∧
        (⌈P.tauCoordExt p'⌉ + 2 ≤ (z.numA : ℤ) ∨
          p = 0 ∧ p' = 1 ∧ q = P.b + 1 ∧ P.nCoord ⟨0, P.hb'⟩ = 1 ∧
            z.numA = 1 ∧ LSet P p q p' z = ∅) ∧
        LSet P p q p' z ∩ Finset.Ioc p (vAUniform P p q z) = ∅) ∧
      ((zW P p q z < nW P p q →
          (RSet P p q q' z ∩ Finset.Ico (wB P p q z) (benchE P p q z)).card *
            (LSet P p q p' z ∩ Finset.Ioc (wB P p q z) (benchE P p q z)).card = 0) ∧
        (0 < zW P p q z →
          (RSet P p q q' z ∩ Finset.Ico (benchF P p q z) (vA P p q z)).card *
            (LSet P p q p' z ∩ Finset.Ioc (benchF P p q z) (vA P p q z)).card = 0)) ∧
      ((zW P p q z < nW P p q - 1 ∨ q + q' ≤ P.b + P.b' + 1) →
        LSet P p q p' z ∩ Finset.Ioc p (wA P p q z) = ∅) ∧
      ((1 < zW P p q z ∨ 1 ≤ p + p') →
        RSet P p q q' z ∩ Finset.Ico (vB P p q z) q = ∅) :=
  ⟨fun hS _ hz ↦ th_stability_necessity hquad hinv hS hz,
    th_stability_sufficiency hquad hinv⟩

/-- Simplified stability characterization when $\mathcal{I}_{p,q,q',p'}$ has at least one
$\mathtt{A}$-fixed and one $\mathtt{B}$-fixed type, incorporating the
$p=0, p'=1, q=b+1, n'_1=1, A(\mathbf{z})=1$ boundary disjunct and uniform wandering benchmarks
(holds without `TauFloorStrictAnti P`, generalizing `\eqref{assumption_tauOrdering}`). -/
theorem cor_stability {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hpsum : 1 ≤ p + p') (hqsum : q + q' ≤ P.b + P.b' + 1)
    (hinv : IsPosInvariant (ISet P p q q' p')) :
    IsStable (ISet P p q q' p') ↔ ∀ z ∈ ISet P p q q' p',
      (⌊P.tauAntiExt q⌋ + 2 ≤ (z.numA : ℤ) ∧
        (⌈P.tauCoordExt p'⌉ + 2 ≤ (z.numA : ℤ) ∨
          p = 0 ∧ p' = 1 ∧ q = P.b + 1 ∧ P.nCoord ⟨0, P.hb'⟩ = 1 ∧
            z.numA = 1 ∧ LSet P p q p' z = ∅) ∧
        (z.numA : ℤ) ≤ min ⌊P.tauAntiExt p⌋ (⌈P.tauCoordExt q'⌉ - 2)) ∧
      LSet P p q p' z ∩ Finset.Ioc p (vAUniform P p q z) = ∅ ∧
      RSet P p q q' z ∩ Finset.Ico (wBUniform P p q z) q = ∅ := by
  have ⟨_, hpq, _, _, _, _⟩ := hquad
  constructor
  · intro hS z hz
    have ⟨_, _, h3, h4, _⟩ := th_stability_necessity hquad hinv hS hz
    exact ⟨⟨(h4 hpsum).1, (h4 hpsum).2.1, (h3 hqsum).1⟩, (h4 hpsum).2.2, (h3 hqsum).2⟩
  · intro hcond
    refine (th_stability hquad hinv).mpr fun z hz ↦ ?_
    obtain ⟨⟨hlowA, hlowC, hup⟩, hL, hR⟩ := hcond z hz
    have hup1 := le_trans hup (min_le_left _ _); have hup2 := le_trans hup (min_le_right _ _)
    refine ⟨fun hnum ↦ by rcases hnum with h | h <;> omega, fun hnum ↦ ?_, fun _ ↦ ⟨hup, hR⟩,
      fun _ ↦ ⟨hlowA, hlowC, hL⟩, ⟨fun hzW ↦ ?_, fun hzW ↦ ?_⟩,
      fun _ ↦ LSet_inter_Ioc_wA_eq_empty hquad hz.1,
      fun _ ↦ RSet_inter_Ico_vB_eq_empty hquad hz.1⟩
    · rcases hnum with hnumA | hnumC
      · omega
      · rcases hlowC with hge | ⟨_, hp'1, _, hn1, hznum1, _⟩
        · omega
        · have hzW0 : zW P p q z = 0 := by
            have h1 := hz.1.2.2.1 ⟨0, P.hb'⟩ (by change 0 < p'; omega)
            have hle : zW P p q z + z.xCoord ⟨0, P.hb'⟩ ≤ z.numA := by
              change (∑ i ∈ Finset.univ.filter
                (fun i : Fin P.b ↦ p + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ q - 1), z.xAnti i) +
                z.xCoord ⟨0, P.hb'⟩ ≤ z.numA
              rw [State.numA_def]
              have hA := Finset.sum_le_sum_of_subset
                (s := Finset.univ.filter (fun i : Fin P.b ↦ p + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ q - 1))
                (f := z.xAnti) (Finset.subset_univ _)
              have hC := Finset.single_le_sum (f := z.xCoord) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ ⟨0, P.hb'⟩)
              omega
            rw [h1, hn1, hznum1] at hle; omega
          have hFq : benchF P p q z = q := (benchF_eq_q_iff z).mpr hzW0
          rw [hFq, Finset.Ico_self, Finset.inter_empty]
    · rw [inter_Ico_eq_empty_iff] at hR
      have hRe : RSet P p q q' z ∩ Finset.Ico (wB P p q z) (benchE P p q z) = ∅ := by
        rw [inter_Ico_eq_empty_iff]
        intro i hi ⟨hwi, hie⟩
        exact hR i hi ⟨by rwa [wB_eq_wBUniform_of_lt hzW] at hwi, lt_trans hie (benchE_lt hpq z)⟩
      simp [hRe]
    · rw [inter_Ioc_eq_empty_iff] at hL
      have hLe : LSet P p q p' z ∩ Finset.Ioc (benchF P p q z) (vA P p q z) = ∅ := by
        rw [inter_Ioc_eq_empty_iff]
        intro i hi ⟨hfi, hiv⟩
        exact hL i hi ⟨lt_trans (p_lt_benchF hpq z) hfi, by rwa [vA_eq_vAUniform_of_pos hzW] at hiv⟩
      simp [hLe]

end StabilityCharacterization

end Papers.arxiv_2202_00223
