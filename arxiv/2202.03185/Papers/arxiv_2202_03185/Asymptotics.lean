module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Escoffier, Olivier Spanjaard,
   Magdaléna Tydrichová, "Euclidean preferences in the plane under $\ell_1$, $\ell_2$ and
   $\ell_\infty$ norms", arXiv:2202.03185 (v2), https://arxiv.org/abs/2202.03185. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2202_03185.FourCandidatesL1
public import Papers.arxiv_2202_03185.AppendixBConstruction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Asymptotic Maximum Size of Planar $\ell_1$-Euclidean Profiles

Formalization of Footnote 1 (line 127), Section 6 (, lines 1658–1678), and
Appendix B.1 (, lines 2383–2440) of `arXiv:2202.03185v2` under standard Lean
axioms:
* Contrast in last-ranked candidates in the plane: at most 4 candidates can be ranked last in any
  planar $\ell_1$- or $\ell_\infty$-Euclidean profile, whereas for every candidate set `C` there is
  a planar $\ell_2$-Euclidean profile in which every candidate is ranked last at least once,
  realized by placing candidates on the unit circle with perturbed antipodal voters.
* Maximum profile cardinality functions `maxCardProfilePlaneL1` and `maxCardProfilePlaneLInf`,
  attainability (`isGreatest_maxCardProfilePlaneL1`), equality between $\ell_1$ and $\ell_\infty$,
  and specialization `maxCardProfilePlaneL1 4 = 19`.
* Explicit $O(m^4)$ upper bound `(4 * m ^ 2 + 1) ^ 2` via planar affine sign-pattern counting.
* Recursive candidate construction `appendixBCandidate`, horizontal and vertical hypersurface
  counts `horizCount` and `vertCount`, closed-form formulas, and the exact lower bound
  `(horizCount m + 1) * (vertCount m + 1) ≤ maxCardProfilePlaneL1 m` for `m ≥ 2`.
* Asymptotic $\Theta(m^4)$ characterization (`maxCardProfilePlaneL1_isTheta_pow_four` and
  `maxCardProfilePlaneLInf_isTheta_pow_four`).

## Main declarations

- `Papers.arxiv_2202_03185.card_lastRankedCandidates_planeL1_le_four`,
  `Papers.arxiv_2202_03185.card_lastRankedCandidates_planeLInf_le_four`,
  `Papers.arxiv_2202_03185.circleCandidate`,
  `Papers.arxiv_2202_03185.exists_isEuclideanProfile_planeL2_fin_card_lastRanked_eq`,
  `Papers.arxiv_2202_03185.exists_isEuclideanProfile_planeL2_card_lastRanked_eq`.
- `Papers.arxiv_2202_03185.maxCardProfilePlaneL1`,
  `Papers.arxiv_2202_03185.maxCardProfilePlaneLInf`,
  `Papers.arxiv_2202_03185.isGreatest_maxCardProfilePlaneL1`,
  `Papers.arxiv_2202_03185.maxCardProfilePlaneL1_eq_maxCardProfilePlaneLInf`,
  `Papers.arxiv_2202_03185.maxCardProfilePlaneL1_four`.
- `Papers.arxiv_2202_03185.card_le_of_isEuclideanProfile_planeL1`,
  `Papers.arxiv_2202_03185.maxCardProfilePlaneL1_le`.
- `Papers.arxiv_2202_03185.appendixBCandidate`,
  `Papers.arxiv_2202_03185.horizCount`,
  `Papers.arxiv_2202_03185.vertCount`,
  `Papers.arxiv_2202_03185.horizCount_eq_sq_div_two`,
  `Papers.arxiv_2202_03185.vertCount_eq_mul_div_two`,
  `Papers.arxiv_2202_03185.le_maxCardProfilePlaneL1_of_two_le`.
- `Papers.arxiv_2202_03185.horizCount_isTheta_pow_two`,
  `Papers.arxiv_2202_03185.vertCount_isTheta_pow_two`,
  `Papers.arxiv_2202_03185.maxCardProfilePlaneL1_isTheta_pow_four`,
  `Papers.arxiv_2202_03185.maxCardProfilePlaneLInf_isTheta_pow_four`.

## Source correspondence

- `main.tex`:
  - Footnote 1 (line 127) and  (lines 1660–1662):
    `card_lastRankedCandidates_planeL1_le_four`, `card_lastRankedCandidates_planeLInf_le_four`,
    `circleCandidate`, `exists_isEuclideanProfile_planeL2_fin_card_lastRanked_eq`,
    `exists_isEuclideanProfile_planeL2_card_lastRanked_eq`.
  -  (lines 1667–1677): `maxCardProfilePlaneL1`, `maxCardProfilePlaneLInf`,
    `card_le_of_isEuclideanProfile_planeL1`, `maxCardProfilePlaneL1_le`,
    `maxCardProfilePlaneL1_isTheta_pow_four`, `maxCardProfilePlaneLInf_isTheta_pow_four`.
  -  (lines 2385–2439): `appendixBCandidate`,
    `isHorizontalPair_appendixBCandidate_of_odd`, `isVerticalPair_appendixBCandidate_of_even`,
    `horizCount`, `vertCount`, `horizCount_eq_card_horizontalPairs`,
    `vertCount_eq_card_verticalPairs`, `exists_isCandidateRep_appendixB_card_ge`,
    `le_maxCardProfilePlaneL1_of_two_le`, `horizCount_isTheta_pow_two`,
    `vertCount_isTheta_pow_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03185

open Asymptotics

/-! ### Planar Last-Ranked Bounds and the Unit-Circle $\ell_2$ Construction -/

/-- In any planar $\ell_1$-Euclidean profile, at most 4 candidates are ranked last by some ranking.
-/
theorem card_lastRankedCandidates_planeL1_le_four {C : Type*} [Fintype C]
    (R : Finset (StrictRanking C)) (hR : IsEuclideanProfile PlaneL1 R) :
    (lastRankedCandidates R).card ≤ 4 :=
  card_lastRankedCandidates_l1_le (d := 2) R hR

/-- Voter-indexed planar $\ell_1$ bound: at most 4 candidates are ranked last by some voter. -/
theorem card_voterLastRankedCandidates_planeL1_le_four {V C : Type*} [Fintype V] [Fintype C]
    (P : V → StrictRanking C) (hP : IsVoterEuclidean PlaneL1 P) :
    (voterLastRankedCandidates P).card ≤ 4 :=
  card_voterLastRankedCandidates_l1_le (d := 2) P hP

/-- In any planar $\ell_\infty$-Euclidean profile, at most 4 candidates are ranked last by some
ranking. -/
theorem card_lastRankedCandidates_planeLInf_le_four {C : Type*} [Fintype C]
    (R : Finset (StrictRanking C)) (hR : IsEuclideanProfile PlaneLInf R) :
    (lastRankedCandidates R).card ≤ 4 :=
  card_lastRankedCandidates_lInf_le (d := 2) (by decide) R hR

/-- Voter-indexed planar $\ell_\infty$ bound: at most 4 candidates are ranked last by some voter.
-/
theorem card_voterLastRankedCandidates_planeLInf_le_four {V C : Type*} [Fintype V] [Fintype C]
    (P : V → StrictRanking C) (hP : IsVoterEuclidean PlaneLInf P) :
    (voterLastRankedCandidates P).card ≤ 4 :=
  card_voterLastRankedCandidates_lInf_le (d := 2) (by decide) P hP

/-- Unit-circle placement of `m` candidates in `PlaneL2` at angles `2 * π * k / m`. -/
noncomputable def circleCandidate (m : ℕ) (k : Fin m) : PlaneL2 :=
  planeL2Pt (Real.cos (2 * Real.pi * (k.1 : ℝ) / m)) (Real.sin (2 * Real.pi * (k.1 : ℝ) / m))

/-- Definition unfolding for `circleCandidate`. -/
theorem circleCandidate_def (m : ℕ) (k : Fin m) :
    circleCandidate m k =
      planeL2Pt (Real.cos (2 * Real.pi * (k.1 : ℝ) / m))
        (Real.sin (2 * Real.pi * (k.1 : ℝ) / m)) := by rfl

@[simp] theorem circleCandidate_zero (m : ℕ) (k : Fin m) :
    circleCandidate m k 0 = Real.cos (2 * Real.pi * (k.1 : ℝ) / m) := by rfl

@[simp] theorem circleCandidate_one (m : ℕ) (k : Fin m) :
    circleCandidate m k 1 = Real.sin (2 * Real.pi * (k.1 : ℝ) / m) := by rfl

private lemma cos_lt_one_of_pos_lt_two_pi {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) :
    Real.cos θ < 1 := by
  rcases le_or_gt θ Real.pi with hle | hgt
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hle⟩ h0
    simpa only [Real.cos_zero] using hlt
  · have hsub0 : 0 < 2 * Real.pi - θ := by linarith
    have hsub_le : 2 * Real.pi - θ ≤ Real.pi := by linarith
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hsub0.le, hsub_le⟩ hsub0
    rw [Real.cos_zero, Real.cos_two_pi_sub] at hlt
    exact hlt

private lemma circleCandidate_norm_sq (m : ℕ) (k : Fin m) :
    ‖circleCandidate m k‖ ^ 2 = 1 := by
  rw [norm_sq_l2Space, Fin.sum_univ_two, circleCandidate_zero, circleCandidate_one]
  exact Real.cos_sq_add_sin_sq _

private lemma circleCandidate_injective (m : ℕ) : Function.Injective (circleCandidate m) := by
  intro i j hij
  by_contra hne
  wlog hij_lt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hij_lt) (Ne.symm hne))
  have hm_pos : (0 : ℝ) < m :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; exact i.elim0)
  have hsq0 : ‖circleCandidate m i - circleCandidate m j‖ ^ 2 = 0 := by
    rw [hij, sub_self, norm_zero]; ring
  have hcos_eq : Real.cos (2 * Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / m) = 1 := by
    rw [norm_sq_sub_planeL2, circleCandidate_zero, circleCandidate_zero,
      circleCandidate_one, circleCandidate_one] at hsq0
    have htrig :
        (Real.cos (2 * Real.pi * (i.1 : ℝ) / m) - Real.cos (2 * Real.pi * (j.1 : ℝ) / m)) ^ 2 +
          (Real.sin (2 * Real.pi * (i.1 : ℝ) / m) - Real.sin (2 * Real.pi * (j.1 : ℝ) / m)) ^ 2 =
        2 - 2 * Real.cos (2 * Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / m) := by
      have hc1 := Real.cos_sq_add_sin_sq (2 * Real.pi * (i.1 : ℝ) / m)
      have hc2 := Real.cos_sq_add_sin_sq (2 * Real.pi * (j.1 : ℝ) / m)
      have harg : 2 * Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / m =
          2 * Real.pi * (j.1 : ℝ) / m - 2 * Real.pi * (i.1 : ℝ) / m := by ring
      rw [harg, Real.cos_sub]
      linarith
    linarith
  have hdiff_pos : (0 : ℝ) < (j.1 : ℝ) - (i.1 : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hij_lt)
  have hdiff_lt : (j.1 : ℝ) - (i.1 : ℝ) < m := by
    have hj : (j.1 : ℝ) < m := Nat.cast_lt.mpr j.isLt
    have hi : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
    linarith
  have hθ0 : 0 < 2 * Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / m :=
    div_pos (mul_pos (by positivity) hdiff_pos) hm_pos
  have hθ2 : 2 * Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / m < 2 * Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    exact mul_lt_mul_of_pos_left hdiff_lt (by positivity)
  exact (cos_lt_one_of_pos_lt_two_pi hθ0 hθ2).ne hcos_eq

private lemma circleCandidate_antipode_norm_sq_eq (m : ℕ) (k : Fin m) :
    ‖-circleCandidate m k - circleCandidate m k‖ ^ 2 = 4 := by
  have heq : -circleCandidate m k - circleCandidate m k = (-2 : ℝ) • circleCandidate m k := by
    ext idx; simp [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply]; ring
  rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, circleCandidate_norm_sq]
  norm_num

private lemma circleCandidate_antipode_norm_sq_lt (m : ℕ) {k j : Fin m} (hjk : j ≠ k) :
    ‖-circleCandidate m k - circleCandidate m j‖ ^ 2 < 4 := by
  have hsum : ‖-circleCandidate m k - circleCandidate m j‖ ^ 2 +
      ‖circleCandidate m k - circleCandidate m j‖ ^ 2 = 4 := by
    have h1 := circleCandidate_norm_sq m k
    have h2 := circleCandidate_norm_sq m j
    rw [norm_sq_l2Space, Fin.sum_univ_two] at h1 h2
    rw [norm_sq_sub_planeL2, norm_sq_sub_planeL2]
    simp only [PiLp.neg_apply]
    linarith
  have hne : circleCandidate m k ≠ circleCandidate m j :=
    (circleCandidate_injective m).ne hjk.symm
  have hpos : 0 < ‖circleCandidate m k - circleCandidate m j‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  linarith

private lemma exists_nonorth_dir {m : ℕ} (f : Fin m → PlaneL2) (hf : Function.Injective f) :
    ∃ w : PlaneL2, ∀ i j : Fin m, i ≠ j →
      w 0 * (f j 0 - f i 0) + w 1 * (f j 1 - f i 1) ≠ 0 := by
  classical
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let bad : Finset ℝ := pairs.image fun p ↦ -(f p.2 0 - f p.1 0) / (f p.2 1 - f p.1 1)
  let cands : Finset ℝ := (Finset.range (m * m + 1)).image Nat.cast
  have hcard_bad : bad.card ≤ m * m := by
    calc bad.card ≤ pairs.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_filter_le _ _
      _ = m * m := by simp
  have hcard_cands : cands.card = m * m + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨t, ht_cands, ht_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by omega : bad.card < cands.card)
  refine ⟨planeL2Pt 1 t, fun i j hij heq ↦ ?_⟩
  simp only [planeL2Pt_zero, planeL2Pt_one, one_mul] at heq
  by_cases hdy : f j 1 - f i 1 = 0
  · rw [hdy, mul_zero, add_zero] at heq
    apply hij (hf ?_)
    ext idx; fin_cases idx <;> dsimp <;> linarith
  · apply ht_not_bad
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
    rw [div_eq_iff hdy]; linarith

private lemma norm_sq_add_smul_sub_diff (p w a b : PlaneL2) (δ : ℝ) :
    (‖(p + δ • w) - a‖ ^ 2 - ‖(p + δ • w) - b‖ ^ 2) =
      (‖p - a‖ ^ 2 - ‖p - b‖ ^ 2) +
        2 * δ * (w 0 * (b 0 - a 0) + w 1 * (b 1 - a 1)) := by
  rw [norm_sq_sub_planeL2, norm_sq_sub_planeL2, norm_sq_sub_planeL2, norm_sq_sub_planeL2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- For every `m : ℕ`, there is a planar $\ell_2$-Euclidean profile on `Fin m` represented by
`circleCandidate m` in which every candidate is ranked last by at least one ranking. -/
theorem exists_isEuclideanProfile_planeL2_fin_card_lastRanked_eq (m : ℕ) :
    ∃ R : Finset (StrictRanking (Fin m)),
      IsCandidateRep PlaneL2 R (circleCandidate m) ∧
        lastRankedCandidates R = Finset.univ ∧
        (lastRankedCandidates R).card = m := by
  classical
  cases m with
  | zero =>
    have huniv : lastRankedCandidates (∅ : Finset (StrictRanking (Fin 0))) = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun i ↦ i.elim0
    exact ⟨∅, fun _ hr ↦ (Finset.notMem_empty _ hr).elim, huniv,
      by rw [huniv, Finset.card_univ, Fintype.card_fin]⟩
  | succ n =>
    set m := n + 1
    let f := circleCandidate m
    obtain ⟨w, hw⟩ := exists_nonorth_dir f (circleCandidate_injective m)
    let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    let stepBound (k : Fin m) (p : Fin m × Fin m) : ℝ :=
      let a := ‖-f k - f p.1‖ ^ 2 - ‖-f k - f p.2‖ ^ 2
      let b := 2 * (w 0 * (f p.2 0 - f p.1 0) + w 1 * (f p.2 1 - f p.1 1))
      if a = 0 then 1 else |a| / (2 * |b|)
    have hstep_pos : ∀ (k : Fin m) (p : Fin m × Fin m), p ∈ pairs → 0 < stepBound k p := by
      intro k p hp
      have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hb : 2 * (w 0 * (f p.2 0 - f p.1 0) + w 1 * (f p.2 1 - f p.1 1)) ≠ 0 :=
        mul_ne_zero two_ne_zero (hw p.1 p.2 hij)
      dsimp only [stepBound]
      split_ifs with ha
      · exact zero_lt_one
      · exact div_pos (abs_pos.mpr ha) (mul_pos two_pos (abs_pos.mpr hb))
    let S (k : Fin m) : Finset ℝ := insert 1 (pairs.image (stepBound k))
    let δ (k : Fin m) : ℝ := (S k).min' (Finset.insert_nonempty 1 _) / 2
    have hδ_pos : ∀ k : Fin m, 0 < δ k := fun k ↦ by
      refine half_pos ((Finset.lt_min'_iff _ _).mpr fun x hx ↦ ?_)
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact zero_lt_one
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx'
        exact hstep_pos k p hp
    have hδ_lt : ∀ (k : Fin m) (p : Fin m × Fin m), p ∈ pairs → δ k < stepBound k p := by
      intro k p hp
      have hmin : (S k).min' (Finset.insert_nonempty 1 _) ≤ stepBound k p :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
      have hm_pos : 0 < (S k).min' (Finset.insert_nonempty 1 _) := by
        have := hδ_pos k; dsimp only [δ] at this; linarith
      dsimp only [δ]; linarith
    let v (k : Fin m) : PlaneL2 := -f k + (δ k) • w
    have hinj : ∀ k : Fin m, Function.Injective (fun j ↦ ‖v k - f j‖) := by
      intro k i j heq
      by_contra hij
      have hsq : ‖v k - f i‖ ^ 2 - ‖v k - f j‖ ^ 2 = 0 := by
        dsimp only at heq; rw [heq, sub_self]
      rw [norm_sq_add_smul_sub_diff (-f k) w (f i) (f j) (δ k)] at hsq
      have hp_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hlt := hδ_lt k (i, j) hp_mem
      have hb_ne : 2 * (w 0 * (f j 0 - f i 0) + w 1 * (f j 1 - f i 1)) ≠ 0 :=
        mul_ne_zero two_ne_zero (hw i j hij)
      set a := ‖-f k - f i‖ ^ 2 - ‖-f k - f j‖ ^ 2
      set b := 2 * (w 0 * (f j 0 - f i 0) + w 1 * (f j 1 - f i 1))
      have hlin : a + δ k * b = 0 := by linarith
      dsimp only [stepBound] at hlt
      change δ k < (if a = 0 then 1 else |a| / (2 * |b|)) at hlt
      split_ifs at hlt with ha
      · rw [ha, zero_add] at hlin
        exact mul_ne_zero (hδ_pos k).ne' hb_ne hlin
      · have habs : |a| = δ k * |b| := by
          have : a = -(δ k * b) := by linarith
          rw [this, abs_neg, abs_mul, abs_of_pos (hδ_pos k)]
        have hmul := mul_lt_mul_of_pos_right hlt (abs_pos.mpr hb_ne)
        have hdiv : |a| / (2 * |b|) * |b| = |a| / 2 := by
          have hb0 : |b| ≠ 0 := abs_ne_zero.mpr hb_ne
          field_simp
        rw [hdiv] at hmul
        have ha_pos : 0 < |a| := abs_pos.mpr ha
        linarith
    have hlast : ∀ (k j : Fin m), j ≠ k → ‖v k - f j‖ < ‖v k - f k‖ := by
      intro k j hjk
      have hp_mem : (j, k) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
      have hlt := hδ_lt k (j, k) hp_mem
      set a := ‖-f k - f j‖ ^ 2 - ‖-f k - f k‖ ^ 2
      set b := 2 * (w 0 * (f k 0 - f j 0) + w 1 * (f k 1 - f j 1))
      have ha_neg : a < 0 := by
        dsimp only [a, f]
        rw [circleCandidate_antipode_norm_sq_eq m k]
        linarith [circleCandidate_antipode_norm_sq_lt m hjk]
      have hb_ne : b ≠ 0 := mul_ne_zero two_ne_zero (hw j k hjk)
      dsimp only [stepBound] at hlt
      change δ k < (if a = 0 then 1 else |a| / (2 * |b|)) at hlt
      rw [ite_eq_right_iff.mpr fun h0 ↦ (ha_neg.ne h0).elim] at hlt
      have hmul := mul_lt_mul_of_pos_right hlt (abs_pos.mpr hb_ne)
      have hdiv : |a| / (2 * |b|) * |b| = |a| / 2 := by
        have hb0 : |b| ≠ 0 := abs_ne_zero.mpr hb_ne
        field_simp
      rw [hdiv, abs_of_neg ha_neg] at hmul
      have hprod : |δ k * b| ≤ δ k * |b| := by
        rw [abs_mul, abs_of_pos (hδ_pos k)]
      have hdiff_neg : ‖v k - f j‖ ^ 2 - ‖v k - f k‖ ^ 2 < 0 := by
        rw [norm_sq_add_smul_sub_diff (-f k) w (f j) (f k) (δ k)]
        change a + 2 * δ k * (w 0 * (f k 0 - f j 0) + w 1 * (f k 1 - f j 1)) < 0
        have heq_b : 2 * δ k * (w 0 * (f k 0 - f j 0) + w 1 * (f k 1 - f j 1)) = δ k * b := by
          dsimp only [b]; ring
        rw [heq_b]
        linarith [le_abs_self (δ k * b)]
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_neg.mp hdiff_neg)
    let r (k : Fin m) : StrictRanking (Fin m) := rankingOfDist f (v k) (hinj k)
    let R : Finset (StrictRanking (Fin m)) := Finset.univ.image r
    have hrep : IsCandidateRep PlaneL2 R f := by
      intro r' hr'
      rcases Finset.mem_image.mp hr' with ⟨k, _, rfl⟩
      exact ⟨v k, mem_rankingArea_rankingOfDist f (v k) (hinj k)⟩
    have huniv : lastRankedCandidates R = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro k
      rw [mem_lastRankedCandidates_iff]
      refine ⟨r k, Finset.mem_image_of_mem r (Finset.mem_univ k), fun j hjk ↦ ?_⟩
      rw [prefers_rankingOfDist_iff]
      exact hlast k j hjk
    exact ⟨R, hrep, huniv, by rw [huniv, Finset.card_univ, Fintype.card_fin]⟩

/-- For any finite candidate set `C`, there exists a planar $\ell_2$-Euclidean profile in which
every candidate in `C` is ranked last at least once. -/
theorem exists_isEuclideanProfile_planeL2_card_lastRanked_eq (C : Type*) [Fintype C] :
    ∃ R : Finset (StrictRanking C),
      IsEuclideanProfile PlaneL2 R ∧
        lastRankedCandidates R = Finset.univ ∧
        (lastRankedCandidates R).card = Fintype.card C := by
  classical
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  obtain ⟨R₀, hrep₀, huniv₀, _⟩ :=
    exists_isEuclideanProfile_planeL2_fin_card_lastRanked_eq (Fintype.card C)
  have hE₀ : IsEuclideanProfile PlaneL2 R₀ :=
    (isEuclideanProfile_iff_exists_isCandidateRep PlaneL2 R₀).mpr ⟨_, hrep₀⟩
  let R : Finset (StrictRanking C) := R₀.map (StrictRanking.congr e).toEmbedding
  have huniv : lastRankedCandidates R = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro c
    have hmem : e.symm c ∈ lastRankedCandidates R₀ := by rw [huniv₀]; exact Finset.mem_univ _
    rw [mem_lastRankedCandidates_iff] at hmem ⊢
    obtain ⟨r, hr, hlast⟩ := hmem
    refine ⟨StrictRanking.congr e r, Finset.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hlast.congr e
  exact ⟨R, hE₀.congr e, huniv, by rw [huniv, Finset.card_univ]⟩

/-! ### Maximum Profile Cardinality in the Plane under $\ell_1$ and $\ell_\infty$ -/

/-- The maximum cardinality of a planar $\ell_1$-Euclidean profile on `m` candidates. -/
noncomputable def maxCardProfilePlaneL1 (m : ℕ) : ℕ :=
  sSup { n : ℕ | ∃ R : Finset (StrictRanking (Fin m)), IsEuclideanProfile PlaneL1 R ∧ R.card = n }

/-- The maximum cardinality of a planar $\ell_\infty$-Euclidean profile on `m` candidates. -/
noncomputable def maxCardProfilePlaneLInf (m : ℕ) : ℕ :=
  sSup
    { n : ℕ | ∃ R : Finset (StrictRanking (Fin m)), IsEuclideanProfile PlaneLInf R ∧ R.card = n }

/-- Definition unfolding for `maxCardProfilePlaneL1`. -/
theorem maxCardProfilePlaneL1_def (m : ℕ) :
    maxCardProfilePlaneL1 m = sSup
      { n : ℕ | ∃ R : Finset (StrictRanking (Fin m)),
        IsEuclideanProfile PlaneL1 R ∧ R.card = n } := by rfl

/-- Definition unfolding for `maxCardProfilePlaneLInf`. -/
theorem maxCardProfilePlaneLInf_def (m : ℕ) :
    maxCardProfilePlaneLInf m = sSup
      { n : ℕ | ∃ R : Finset (StrictRanking (Fin m)),
        IsEuclideanProfile PlaneLInf R ∧ R.card = n } := by rfl

private lemma cardSet_nonempty (E : Type*) [SeminormedAddCommGroup E] (C : Type*) :
    { n : ℕ | ∃ R : Finset (StrictRanking C), IsEuclideanProfile E R ∧ R.card = n }.Nonempty :=
  ⟨0, ∅, (isEuclideanProfile_iff_exists_isCandidateRep E ∅).mpr
    ⟨fun _ ↦ 0, fun _ hr ↦ (Finset.notMem_empty _ hr).elim⟩, Finset.card_empty⟩

private lemma cardSet_bddAbove (E : Type*) [SeminormedAddCommGroup E] (C : Type*) [Finite C] :
    BddAbove { n : ℕ | ∃ R : Finset (StrictRanking C), IsEuclideanProfile E R ∧ R.card = n } := by
  cases nonempty_fintype C
  exact ⟨(Fintype.card C).factorial, fun _ ⟨R, _, hn⟩ ↦ by
    subst hn
    exact R.card_le_univ.trans_eq card_strictRanking⟩

private lemma cardSet_eq_of_equiv (E : Type*) [SeminormedAddCommGroup E] {C₁ C₂ : Type*}
    (e : C₁ ≃ C₂) :
    { n : ℕ | ∃ R : Finset (StrictRanking C₁), IsEuclideanProfile E R ∧ R.card = n } =
      { n : ℕ | ∃ R : Finset (StrictRanking C₂), IsEuclideanProfile E R ∧ R.card = n } := by
  ext n; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R.map (StrictRanking.congr e).toEmbedding, hR.congr e, Finset.card_map _⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R.map (StrictRanking.congr e.symm).toEmbedding, hR.congr e.symm, Finset.card_map _⟩

/-- `maxCardProfilePlaneL1 m` is the greatest cardinality of a planar $\ell_1$-Euclidean profile
on `Fin m`. -/
theorem isGreatest_maxCardProfilePlaneL1 (m : ℕ) :
    IsGreatest
      { n : ℕ | ∃ R : Finset (StrictRanking (Fin m)), IsEuclideanProfile PlaneL1 R ∧ R.card = n }
      (maxCardProfilePlaneL1 m) :=
  ⟨Nat.sSup_mem (cardSet_nonempty PlaneL1 (Fin m)) (cardSet_bddAbove PlaneL1 (Fin m)),
    fun _ hn ↦ le_csSup (cardSet_bddAbove PlaneL1 (Fin m)) hn⟩

/-- `maxCardProfilePlaneL1 m` is the greatest cardinality of a planar $\ell_1$-Euclidean profile
on any finite candidate set `C` of cardinality `m`. -/
theorem isGreatest_card_isEuclideanProfile_planeL1 {C : Type*} [Fintype C] {m : ℕ}
    (hC : Fintype.card C = m) :
    IsGreatest
      { n : ℕ | ∃ R : Finset (StrictRanking C), IsEuclideanProfile PlaneL1 R ∧ R.card = n }
      (maxCardProfilePlaneL1 m) := by
  let e : C ≃ Fin m := Fintype.equivOfCardEq (by simp [hC])
  rw [cardSet_eq_of_equiv PlaneL1 e]
  exact isGreatest_maxCardProfilePlaneL1 m

/-- `maxCardProfilePlaneLInf m` is the greatest cardinality of a planar $\ell_\infty$-Euclidean
profile on `Fin m`. -/
theorem isGreatest_maxCardProfilePlaneLInf (m : ℕ) :
    IsGreatest
      { n : ℕ | ∃ R : Finset (StrictRanking (Fin m)), IsEuclideanProfile PlaneLInf R ∧ R.card = n }
      (maxCardProfilePlaneLInf m) :=
  ⟨Nat.sSup_mem (cardSet_nonempty PlaneLInf (Fin m)) (cardSet_bddAbove PlaneLInf (Fin m)),
    fun _ hn ↦ le_csSup (cardSet_bddAbove PlaneLInf (Fin m)) hn⟩

/-- `maxCardProfilePlaneLInf m` is the greatest cardinality of a planar $\ell_\infty$-Euclidean
profile on any finite candidate set `C` of cardinality `m`. -/
theorem isGreatest_card_isEuclideanProfile_planeLInf {C : Type*} [Fintype C] {m : ℕ}
    (hC : Fintype.card C = m) :
    IsGreatest
      { n : ℕ | ∃ R : Finset (StrictRanking C), IsEuclideanProfile PlaneLInf R ∧ R.card = n }
      (maxCardProfilePlaneLInf m) := by
  let e : C ≃ Fin m := Fintype.equivOfCardEq (by simp [hC])
  rw [cardSet_eq_of_equiv PlaneLInf e]
  exact isGreatest_maxCardProfilePlaneLInf m

/-- Planar $\ell_1$ and $\ell_\infty$ maximum profile cardinalities coincide for every `m`. -/
theorem maxCardProfilePlaneL1_eq_maxCardProfilePlaneLInf (m : ℕ) :
    maxCardProfilePlaneL1 m = maxCardProfilePlaneLInf m := by
  rw [maxCardProfilePlaneL1_def, maxCardProfilePlaneLInf_def]
  congr 1; ext n
  simp only [Set.mem_ofPred_eq, isEuclideanProfile_planeL1_iff_planeLInf]

/-- On 4 candidates, the maximum planar $\ell_1$-Euclidean profile cardinality is 19. -/
theorem maxCardProfilePlaneL1_four : maxCardProfilePlaneL1 4 = 19 :=
  (isGreatest_maxCardProfilePlaneL1 4).unique
    (isGreatest_card_isEuclideanProfile_planeL1_fin4 (Fintype.card_fin 4))

/-! ### Explicit $O(m^4)$ Upper Bound via Planar Affine Sign Patterns -/

private def evalAffine1 (l : ℝ × ℝ) (t : ℝ) : ℝ := l.1 * t + l.2

private def evalAffine2 (g : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ := g.1 * p.1 + g.2.1 * p.2 + g.2.2

private lemma sign_res_inj_on_last {N : ℕ} {S : Finset (Fin (N + 1) → Bool)} {b : Bool} :
    Set.InjOn (fun (τ : Fin (N + 1) → Bool) (k : Fin N) ↦ τ k.castSucc)
      ↑(S.filter fun τ ↦ τ (Fin.last N) = b) := by
  intro τ₁ h₁ τ₂ h₂ heq
  have hb₁ : τ₁ (Fin.last N) = b := (Finset.mem_filter.mp h₁).2
  have hb₂ : τ₂ (Fin.last N) = b := (Finset.mem_filter.mp h₂).2
  ext k
  rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
  · exact congrFun heq j
  · exact hb₁.trans hb₂.symm

private lemma card_signPatterns_1d :
    ∀ (N : ℕ) (L : Fin N → ℝ × ℝ) (T : Finset ℝ),
      (∀ t ∈ T, ∀ k : Fin N, evalAffine1 (L k) t ≠ 0) →
      (T.image fun t (k : Fin N) ↦ decide (0 < evalAffine1 (L k) t)).card ≤ N + 1
  | 0, _, T, _ => by classical exact (Finset.card_le_univ _).trans (by simp)
  | N + 1, L, T, hT => by
    classical
    let initL : Fin N → ℝ × ℝ := fun k ↦ L k.castSucc
    let lLast : ℝ × ℝ := L (Fin.last N)
    let S₁ := T.image fun t (k : Fin (N + 1)) ↦ decide (0 < evalAffine1 (L k) t)
    let S₀ := T.image fun t (k : Fin N) ↦ decide (0 < evalAffine1 (initL k) t)
    let res : (Fin (N + 1) → Bool) → (Fin N → Bool) := fun τ k ↦ τ k.castSucc
    let S₁T := S₁.filter fun τ ↦ τ (Fin.last N) = true
    let S₁F := S₁.filter fun τ ↦ τ (Fin.last N) = false
    have hpart : S₁.card = S₁T.card + S₁F.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S₁) (fun τ ↦ τ (Fin.last N) = true)
      have heqF : (S₁.filter fun τ ↦ ¬ τ (Fin.last N) = true) = S₁F := by
        ext τ; simp only [S₁F, Finset.mem_filter, Bool.not_eq_true]
      rw [heqF] at h; exact h.symm
    have hunion_sub : S₁T.image res ∪ S₁F.image res ⊆ S₀ := by
      intro σ hσ; rcases Finset.mem_union.mp hσ with h | h <;>
        rcases Finset.mem_image.mp h with ⟨τ, hτ, rfl⟩ <;>
        rcases Finset.mem_image.mp (Finset.mem_of_mem_filter _ hτ) with ⟨t, ht, rfl⟩ <;>
        exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    let splitSet := S₁T.image res ∩ S₁F.image res
    have hsplit_le : splitSet.card ≤ 1 := by
      let r0 : ℝ := -lLast.2 / lLast.1
      refine (Finset.card_le_card (s := splitSet)
        (t := {fun k ↦ decide (0 < evalAffine1 (initL k) r0)})
        fun σ hσ ↦ Finset.mem_singleton.mpr (funext fun k ↦ ?_)).trans (by simp)
      rcases Finset.mem_inter.mp hσ with ⟨hT_mem, hF_mem⟩
      rcases Finset.mem_image.mp hT_mem with ⟨τ₁, hτ₁, hres₁⟩
      rcases Finset.mem_image.mp hF_mem with ⟨τ₂, hτ₂, hres₂⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hτ₁).1 with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hτ₂).1 with ⟨t₂, ht₂, rfl⟩
      have hpos : 0 < evalAffine1 lLast t₁ := of_decide_eq_true (Finset.mem_filter.mp hτ₁).2
      have hneg : evalAffine1 lLast t₂ < 0 := lt_of_le_of_ne
        (not_lt.mp (of_decide_eq_false (Finset.mem_filter.mp hτ₂).2)) (hT t₂ ht₂ (Fin.last N))
      have ha_ne : lLast.1 ≠ 0 := fun ha0 ↦ by
        simp only [evalAffine1, ha0, zero_mul, zero_add] at hpos hneg; linarith
      set u := evalAffine1 lLast t₁; set v := -evalAffine1 lLast t₂
      have hv_pos : 0 < v := neg_pos.mpr hneg; have huv_pos : 0 < u + v := add_pos hpos hv_pos
      have hr0_eq : (u + v) * r0 = u * t₂ + v * t₁ := mul_left_cancel₀ ha_ne (by
        dsimp only [r0, u, v, evalAffine1]; field_simp; ring)
      have hk_comb : (u + v) * evalAffine1 (initL k) r0 =
          u * evalAffine1 (initL k) t₂ + v * evalAffine1 (initL k) t₁ := by
        dsimp only [evalAffine1]; linear_combination (initL k).1 * hr0_eq
      have hk1 := congrFun hres₁ k; have hk2 := congrFun hres₂ k
      cases hσk : σ k
      · rw [hσk] at hk1 hk2
        have hn1 := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hk1)) (hT t₁ ht₁ k.castSucc)
        have hn2 := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hk2)) (hT t₂ ht₂ k.castSucc)
        have hnr : evalAffine1 (initL k) r0 < 0 := by
          by_contra hge; have := mul_nonneg huv_pos.le (not_lt.mp hge)
          have := add_neg (mul_neg_of_pos_of_neg hpos hn2) (mul_neg_of_pos_of_neg hv_pos hn1)
          linarith
        exact (decide_eq_false (not_lt.mpr hnr.le)).symm
      · rw [hσk] at hk1 hk2
        have hp1 := of_decide_eq_true hk1; have hp2 := of_decide_eq_true hk2
        have hpr : 0 < evalAffine1 (initL k) r0 := by
          by_contra hle; have := mul_nonpos_of_nonneg_of_nonpos huv_pos.le (not_lt.mp hle)
          have := add_pos (mul_pos hpos hp2) (mul_pos hv_pos hp1); linarith
        exact (decide_eq_true hpr).symm
    have hsum := Finset.card_union_add_card_inter (S₁T.image res) (S₁F.image res)
    have hunion_le : (S₁T.image res ∪ S₁F.image res).card ≤ N + 1 := (Finset.card_le_card
      hunion_sub).trans (card_signPatterns_1d N initL T fun t ht k ↦ hT t ht k.castSucc)
    change S₁.card ≤ N + 1 + 1
    rw [hpart, ← Finset.card_image_of_injOn (f := res) sign_res_inj_on_last,
      ← Finset.card_image_of_injOn (f := res) sign_res_inj_on_last, ← hsum]
    change (S₁T.image res ∪ S₁F.image res).card + splitSet.card ≤ N + 1 + 1; omega

private lemma card_signPatterns_2d :
    ∀ (N : ℕ) (G : Fin N → ℝ × ℝ × ℝ) (P : Finset (ℝ × ℝ)),
      (∀ p ∈ P, ∀ k : Fin N, evalAffine2 (G k) p ≠ 0) →
      (P.image fun p (k : Fin N) ↦ decide (0 < evalAffine2 (G k) p)).card ≤
        N * (N + 1) / 2 + 1
  | 0, _, P, _ => by classical exact (Finset.card_le_univ _).trans (by simp)
  | N + 1, G, P, hP => by
    classical
    let initG : Fin N → ℝ × ℝ × ℝ := fun k ↦ G k.castSucc
    let gLast : ℝ × ℝ × ℝ := G (Fin.last N)
    let S₁ := P.image fun p (k : Fin (N + 1)) ↦ decide (0 < evalAffine2 (G k) p)
    let S₀ := P.image fun p (k : Fin N) ↦ decide (0 < evalAffine2 (initG k) p)
    let res : (Fin (N + 1) → Bool) → (Fin N → Bool) := fun τ k ↦ τ k.castSucc
    let S₁T := S₁.filter fun τ ↦ τ (Fin.last N) = true
    let S₁F := S₁.filter fun τ ↦ τ (Fin.last N) = false
    have hpart : S₁.card = S₁T.card + S₁F.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S₁) (fun τ ↦ τ (Fin.last N) = true)
      have heqF : (S₁.filter fun τ ↦ ¬ τ (Fin.last N) = true) = S₁F := by
        ext τ; simp only [S₁F, Finset.mem_filter, Bool.not_eq_true]
      rw [heqF] at h; exact h.symm
    have hunion_sub : S₁T.image res ∪ S₁F.image res ⊆ S₀ := by
      intro σ hσ; rcases Finset.mem_union.mp hσ with h | h <;>
        rcases Finset.mem_image.mp h with ⟨τ, hτ, rfl⟩ <;>
        rcases Finset.mem_image.mp (Finset.mem_of_mem_filter _ hτ) with ⟨p, hp, rfl⟩ <;>
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    let splitSet := S₁T.image res ∩ S₁F.image res
    have hsplit_le : splitSet.card ≤ N + 1 := by
      by_cases hne : splitSet.Nonempty
      · obtain ⟨σ₀, hσ₀⟩ := hne
        have hwit : ∀ σ ∈ splitSet, ∃ p₁ ∈ P, ∃ p₂ ∈ P,
            0 < evalAffine2 gLast p₁ ∧ evalAffine2 gLast p₂ < 0 ∧
            (∀ k : Fin N, decide (0 < evalAffine2 (initG k) p₁) = σ k) ∧
            (∀ k : Fin N, decide (0 < evalAffine2 (initG k) p₂) = σ k) := fun σ hσ ↦ by
          rcases Finset.mem_inter.mp hσ with ⟨hT_mem, hF_mem⟩
          rcases Finset.mem_image.mp hT_mem with ⟨τ₁, hτ₁, hres₁⟩
          rcases Finset.mem_image.mp hF_mem with ⟨τ₂, hτ₂, hres₂⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hτ₁).1 with ⟨p₁, hp₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hτ₂).1 with ⟨p₂, hp₂, rfl⟩
          exact ⟨p₁, hp₁, p₂, hp₂, of_decide_eq_true (Finset.mem_filter.mp hτ₁).2,
            lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Finset.mem_filter.mp hτ₂).2))
              (hP p₂ hp₂ (Fin.last N)), fun k ↦ congrFun hres₁ k, fun k ↦ congrFun hres₂ k⟩
        obtain ⟨q₁, _, q₂, _, hq₁, hq₂, _, _⟩ := hwit σ₀ hσ₀
        have hab_ne : gLast.1 ≠ 0 ∨ gLast.2.1 ≠ 0 := by
          by_contra hz; push Not at hz
          simp only [evalAffine2, hz.1, hz.2, zero_mul, add_zero, zero_add] at hq₁ hq₂; linarith
        let α₁ : ℝ := if gLast.2.1 = 0 then 0 else 1
        let β₁ : ℝ := if gLast.2.1 = 0 then -gLast.2.2 / gLast.1 else 0
        let α₂ : ℝ := if gLast.2.1 = 0 then 1 else -gLast.1 / gLast.2.1
        let β₂ : ℝ := if gLast.2.1 = 0 then 0 else -gLast.2.2 / gLast.2.1
        let L' : Fin N → ℝ × ℝ := fun k ↦
          ((initG k).1 * α₁ + (initG k).2.1 * α₂,
           (initG k).1 * β₁ + (initG k).2.1 * β₂ + (initG k).2.2)
        have hγ_eval : ∀ (z : ℝ × ℝ), evalAffine2 gLast z = 0 →
            ∀ k : Fin N, evalAffine1 (L' k) (if gLast.2.1 = 0 then z.2 else z.1) =
              evalAffine2 (initG k) z := fun z hz k ↦ by
          dsimp only [evalAffine1, evalAffine2, L', α₁, β₁, α₂, β₂]
          by_cases hb : gLast.2.1 = 0
          · simp only [hb, ↓reduceIte]
            have ha := hab_ne.resolve_right (not_not.mpr hb)
            have hz1 : z.1 = -gLast.2.2 / gLast.1 := by
              rw [eq_div_iff ha]; dsimp only [evalAffine2] at hz; rw [hb] at hz; linarith
            rw [hz1]; field_simp; ring
          · simp only [hb, ↓reduceIte]
            have hz2 : z.2 = (-gLast.1 * z.1 - gLast.2.2) / gLast.2.1 := by
              rw [eq_div_iff hb]; dsimp only [evalAffine2] at hz; linarith
            rw [hz2]; field_simp; ring
        choose p₁ hp₁P p₂ hp₂P hp₁_pos hp₂_neg hp₁_sg hp₂_sg using fun σ : splitSet ↦ hwit σ.1 σ.2
        let zOf (σ : splitSet) : ℝ × ℝ :=
          let u := evalAffine2 gLast (p₁ σ); let v := -evalAffine2 gLast (p₂ σ)
          ((u * (p₂ σ).1 + v * (p₁ σ).1) / (u + v), (u * (p₂ σ).2 + v * (p₁ σ).2) / (u + v))
        let tOf (σ : splitSet) : ℝ := if gLast.2.1 = 0 then (zOf σ).2 else (zOf σ).1
        have hz_zero : ∀ σ : splitSet, evalAffine2 gLast (zOf σ) = 0 := fun σ ↦ by
          set u := evalAffine2 gLast (p₁ σ); set v := -evalAffine2 gLast (p₂ σ)
          have huv_ne : u + v ≠ 0 := (add_pos (hp₁_pos σ) (neg_pos.mpr (hp₂_neg σ))).ne'
          apply mul_left_cancel₀ huv_ne
          rw [mul_zero]
          dsimp only [zOf, evalAffine2]
          change (u + v) * (gLast.1 * ((u * (p₂ σ).1 + v * (p₁ σ).1) / (u + v)) +
            gLast.2.1 * ((u * (p₂ σ).2 + v * (p₁ σ).2) / (u + v)) + gLast.2.2) = 0
          field_simp
          dsimp only [u, v, evalAffine2]; ring
        have hz_sign : ∀ (σ : splitSet) (k : Fin N),
            evalAffine2 (initG k) (zOf σ) ≠ 0 ∧
              decide (0 < evalAffine2 (initG k) (zOf σ)) = σ.1 k := fun σ k ↦ by
          set u := evalAffine2 gLast (p₁ σ); set v := -evalAffine2 gLast (p₂ σ)
          have hu : 0 < u := hp₁_pos σ; have hv : 0 < v := neg_pos.mpr (hp₂_neg σ)
          have huv : 0 < u + v := add_pos hu hv
          have hk_comb : (u + v) * evalAffine2 (initG k) (zOf σ) =
              u * evalAffine2 (initG k) (p₂ σ) + v * evalAffine2 (initG k) (p₁ σ) := by
            have huv_ne : u + v ≠ 0 := huv.ne'
            dsimp only [zOf, evalAffine2]
            change (u + v) * ((initG k).1 * ((u * (p₂ σ).1 + v * (p₁ σ).1) / (u + v)) +
              (initG k).2.1 * ((u * (p₂ σ).2 + v * (p₁ σ).2) / (u + v)) + (initG k).2.2) = _
            field_simp; ring
          have hk1 := hp₁_sg σ k; have hk2 := hp₂_sg σ k
          cases hσk : σ.1 k
          · rw [hσk] at hk1 hk2
            have hn1 :=
              lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hk1)) (hP _ (hp₁P σ) k.castSucc)
            have hn2 :=
              lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hk2)) (hP _ (hp₂P σ) k.castSucc)
            have hnr : evalAffine2 (initG k) (zOf σ) < 0 := by
              by_contra hge; have := mul_nonneg huv.le (not_lt.mp hge)
              have := add_neg (mul_neg_of_pos_of_neg hu hn2) (mul_neg_of_pos_of_neg hv hn1)
              linarith
            exact ⟨hnr.ne, decide_eq_false (not_lt.mpr hnr.le)⟩
          · rw [hσk] at hk1 hk2
            have hp1 := of_decide_eq_true hk1; have hp2 := of_decide_eq_true hk2
            have hpr : 0 < evalAffine2 (initG k) (zOf σ) := by
              by_contra hle; have := mul_nonpos_of_nonneg_of_nonpos huv.le (not_lt.mp hle)
              have := add_pos (mul_pos hu hp2) (mul_pos hv hp1); linarith
            exact ⟨hpr.ne', decide_eq_true hpr⟩
        let T : Finset ℝ := Finset.univ.image tOf
        refine (Finset.card_le_card (s := splitSet) (t := T.image fun t k ↦
            decide (0 < evalAffine1 (L' k) t)) fun σ hσ ↦ ?_).trans
          (card_signPatterns_1d N L' T fun t ht k ↦ by
            rcases Finset.mem_image.mp ht with ⟨σ, _, rfl⟩
            rw [hγ_eval (zOf σ) (hz_zero σ) k]; exact (hz_sign σ k).1)
        refine Finset.mem_image.mpr ⟨tOf ⟨σ, hσ⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
          funext fun k ↦ ?_⟩
        rw [hγ_eval (zOf ⟨σ, hσ⟩) (hz_zero ⟨σ, hσ⟩) k]; exact (hz_sign ⟨σ, hσ⟩ k).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hsum := Finset.card_union_add_card_inter (S₁T.image res) (S₁F.image res)
    have hunion_le : (S₁T.image res ∪ S₁F.image res).card ≤ N * (N + 1) / 2 + 1 :=
      (Finset.card_le_card hunion_sub).trans
        (card_signPatterns_2d N initG P fun p hp k ↦ hP p hp k.castSucc)
    have hdiv : (N + 1) * (N + 1 + 1) / 2 = N * (N + 1) / 2 + (N + 1) := by
      have hring : (N + 1) * (N + 1 + 1) = N * (N + 1) + 2 * (N + 1) := by ring
      rw [hring, Nat.add_mul_div_left _ _ two_pos]
    change S₁.card ≤ (N + 1) * (N + 1 + 1) / 2 + 1
    rw [hdiv, hpart, ← Finset.card_image_of_injOn (f := res) sign_res_inj_on_last,
      ← Finset.card_image_of_injOn (f := res) sign_res_inj_on_last, ← hsum]
    change (S₁T.image res ∪ S₁F.image res).card + splitSet.card ≤ N * (N + 1) / 2 + (N + 1) + 1
    omega

private lemma exists_shift_avoiding (x₀ δ : ℝ) (hδ : 0 < δ) (B : Finset ℝ) (K : ℕ)
    (hB : B.card ≤ K) :
    ∃ x' : ℝ, |x' - x₀| < δ ∧ x' ∉ B := by
  classical
  let step (t : ℕ) : ℝ := x₀ + ((t + 1 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ) * δ
  have hinj : Function.Injective step := by
    intro t₁ t₂ heq
    dsimp only [step] at heq
    have hden_pos : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
    have hmul : ((t₁ + 1 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ) =
        ((t₂ + 1 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ) := mul_right_cancel₀ hδ.ne' (by linarith)
    have hnum : ((t₁ + 1 : ℕ) : ℝ) = ((t₂ + 1 : ℕ) : ℝ) :=
      (div_left_inj₀ hden_pos.ne').mp hmul
    exact Nat.succ_injective (Nat.cast_injective hnum)
  let C : Finset ℝ := (Finset.range (K + 1)).image step
  have hcard : B.card < C.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]; omega
  obtain ⟨x', hx'C, hx'B⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rcases Finset.mem_image.mp hx'C with ⟨t, ht, rfl⟩
  have ht_lt : t < K + 1 := Finset.mem_range.mp ht
  have hden_pos : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
  have hfrac_pos : 0 < ((t + 1 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ) := by positivity
  have hfrac_lt : ((t + 1 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hden_pos]; exact_mod_cast (by omega : t + 1 < K + 2)
  refine ⟨step t, ?_, hx'B⟩
  dsimp only [step]
  rw [add_sub_cancel_left, abs_of_pos (mul_pos hfrac_pos hδ)]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hfrac_lt hδ

private lemma same_sign_cases {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : decide (0 < x) = decide (0 < y)) :
    (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
  cases hb : decide (0 < y)
  · rw [hb] at hs
    exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hs)) hx,
      lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hb)) hy⟩
  · rw [hb] at hs
    exact Or.inl ⟨of_decide_eq_true hs, of_decide_eq_true hb⟩

private lemma same_mul_pos_iff {c x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : decide (0 < x) = decide (0 < y)) :
    0 < c * x ↔ 0 < c * y := by
  rcases same_sign_cases hx hy hs with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ <;>
    rcases lt_trichotomy c 0 with hc | rfl | hc <;>
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma same_prod_sign_iff {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : x₁ ≠ 0) (hy₁ : y₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hsx : decide (0 < x₁) = decide (0 < x₂)) (hsy : decide (0 < y₁) = decide (0 < y₂)) :
    (x₁ * y₁ < 0 ↔ x₂ * y₂ < 0) ∧ (0 < x₁ * y₁ ↔ 0 < x₂ * y₂) := by
  rcases same_sign_cases hx₁ hx₂ hsx with ⟨hx10, hx20⟩ | ⟨hx10, hx20⟩ <;>
    rcases same_sign_cases hy₁ hy₂ hsy with ⟨hy10, hy20⟩ | ⟨hy10, hy20⟩ <;>
    exact ⟨⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩⟩

private lemma card_le_of_isEuclideanProfile_planeLInf_fin {m : ℕ}
    (R : Finset (StrictRanking (Fin m))) (hR : IsEuclideanProfile PlaneLInf R) :
    R.card ≤ (4 * m ^ 2 + 1) ^ 2 := by
  classical
  rcases le_or_gt m 1 with hm1 | hm2
  · calc R.card ≤ (Finset.univ : Finset (StrictRanking (Fin m))).card := R.card_le_univ
      _ = m.factorial := by rw [Finset.card_univ, card_strictRanking, Fintype.card_fin]
      _ ≤ 1 := by interval_cases m <;> decide
      _ ≤ (4 * m ^ 2 + 1) ^ 2 := by nlinarith
  by_cases hRne : R.Nonempty
  · rw [isEuclideanProfile_iff_exists_isCandidateRep] at hR
    obtain ⟨g, hg⟩ := hR
    choose w hw using fun r : R ↦ hg r.1 r.2
    have hpert : ∀ r : R, ∃ p : ℝ × ℝ,
        planeLInfPt p.1 p.2 ∈ rankingArea g r.1 ∧
        (∀ i j : Fin m, 2 * p.1 - (g i 0 + g j 0) ≠ 0) ∧
        (∀ i j : Fin m, 2 * p.2 - (g i 1 + g j 1) ≠ 0) ∧
        (∀ i j : Fin m, p.1 - p.2 - (g i 0 - g j 1) ≠ 0) ∧
        (∀ i j : Fin m, p.1 + p.2 - (g i 0 + g j 1) ≠ 0) := by
      intro r
      let c0 : Fin m := ⟨0, by omega⟩
      let c1 : Fin m := ⟨1, by omega⟩
      let pairsR := (Finset.univ : Finset (Fin m × Fin m)).filter fun q ↦ r.1.prefers q.1 q.2
      have hpairs_ne : pairsR.Nonempty := by
        rcases r.1.prefers_trichotomous c0 c1 with h01 | heq | h10
        · exact ⟨(c0, c1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩⟩
        · exact absurd (congrArg Fin.val heq) (by simp [c0, c1])
        · exact ⟨(c1, c0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10⟩⟩
      let ε : ℝ := pairsR.inf' hpairs_ne fun q ↦ ‖w r - g q.2‖ - ‖w r - g q.1‖
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff hpairs_ne).mpr fun q hq ↦
        sub_pos.mpr (hw r q.1 q.2 (Finset.mem_filter.mp hq).2)
      let badV : Finset ℝ :=
        (Finset.univ : Finset (Fin m × Fin m)).image fun q ↦ (g q.1 1 + g q.2 1) / 2
      have hbadV_card : badV.card ≤ m ^ 2 :=
        Finset.card_image_le.trans (by simp [sq])
      obtain ⟨v', hv'_dist, hv'_not⟩ :=
        exists_shift_avoiding (w r 1) (ε / 2) (half_pos hε_pos) badV (m ^ 2) hbadV_card
      let U1 : Finset ℝ :=
        (Finset.univ : Finset (Fin m × Fin m)).image fun q ↦ (g q.1 0 + g q.2 0) / 2
      let U2 : Finset ℝ :=
        (Finset.univ : Finset (Fin m × Fin m)).image fun q ↦ v' + (g q.1 0 - g q.2 1)
      let U3 : Finset ℝ :=
        (Finset.univ : Finset (Fin m × Fin m)).image fun q ↦ -v' + (g q.1 0 + g q.2 1)
      have hbadU_card : (U1 ∪ U2 ∪ U3).card ≤ 3 * m ^ 2 := by
        have h1 : U1.card ≤ m ^ 2 := Finset.card_image_le.trans (by simp [sq])
        have h2 : U2.card ≤ m ^ 2 := Finset.card_image_le.trans (by simp [sq])
        have h3 : U3.card ≤ m ^ 2 := Finset.card_image_le.trans (by simp [sq])
        have hu12 := Finset.card_union_le U1 U2
        have hu123 := Finset.card_union_le (U1 ∪ U2) U3
        omega
      obtain ⟨u', hu'_dist, hu'_not⟩ :=
        exists_shift_avoiding (w r 0) (ε / 2) (half_pos hε_pos) (U1 ∪ U2 ∪ U3) (3 * m ^ 2)
          hbadU_card
      refine ⟨(u', v'), ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        have hshift : ‖planeLInfPt u' v' - w r‖ < ε / 2 := by
          rw [norm_sub_planeLInf, planeLInfPt_zero, planeLInfPt_one]
          exact max_lt hu'_dist hv'_dist
        have hgap : ε ≤ ‖w r - g b‖ - ‖w r - g a‖ :=
          Finset.inf'_le (fun q : Fin m × Fin m ↦ ‖w r - g q.2‖ - ‖w r - g q.1‖)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)
        have htri₁ : ‖planeLInfPt u' v' - g a‖ ≤
            ‖planeLInfPt u' v' - w r‖ + ‖w r - g a‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le (planeLInfPt u' v' - w r) (w r - g a)
        have htri₂ : ‖w r - g b‖ ≤
            ‖w r - planeLInfPt u' v'‖ + ‖planeLInfPt u' v' - g b‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le (w r - planeLInfPt u' v') (planeLInfPt u' v' - g b)
        rw [norm_sub_rev (w r) (planeLInfPt u' v')] at htri₂
        linarith
      · intro i j heq; apply hu'_not; refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by linarith⟩
      · intro i j heq; apply hv'_not
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by linarith⟩
      · intro i j heq; apply hu'_not; refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by linarith⟩
      · intro i j heq; apply hu'_not; refine Finset.mem_union_right _ ?_
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by linarith⟩
    choose pt hpt_area hpt0 hpt1 hpt2 hpt3 using hpert
    let idxEquiv : (Fin 4 × Fin m × Fin m) ≃ Fin (4 * m ^ 2) :=
      ((Equiv.prodAssoc (Fin 4) (Fin m) (Fin m)).symm.trans
        (Equiv.prodCongr (finProdFinEquiv.trans (finProdFinEquiv.symm.trans finProdFinEquiv))
          (Equiv.refl _))).trans
        (by
          refine (finProdFinEquiv.trans (finCongr ?_))
          ring)
    let lineOf : Fin 4 × Fin m × Fin m → ℝ × ℝ × ℝ := fun ⟨s, i, j⟩ ↦
      match s with
      | 0 => (2, 0, -(g i 0 + g j 0))
      | 1 => (0, 2, -(g i 1 + g j 1))
      | 2 => (1, -1, -(g i 0 - g j 1))
      | 3 => (1, 1, -(g i 0 + g j 1))
    let G : Fin (4 * m ^ 2) → ℝ × ℝ × ℝ := lineOf ∘ idxEquiv.symm
    let P : Finset (ℝ × ℝ) := Finset.univ.image pt
    have hP_ne : ∀ p ∈ P, ∀ k : Fin (4 * m ^ 2), evalAffine2 (G k) p ≠ 0 := by
      intro p hp k
      rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
      obtain ⟨⟨s, i, j⟩, rfl⟩ := idxEquiv.surjective k
      simp only [G, Function.comp_apply, Equiv.symm_apply_apply]
      fin_cases s
      · simpa only [lineOf, evalAffine2, zero_mul, add_zero] using
          fun h0 : 2 * (pt r).1 + -(g i 0 + g j 0) = 0 ↦ hpt0 r i j (by linarith)
      · simpa only [lineOf, evalAffine2, zero_mul, zero_add] using
          fun h0 : 2 * (pt r).2 + -(g i 1 + g j 1) = 0 ↦ hpt1 r i j (by linarith)
      · simpa only [lineOf, evalAffine2, one_mul, neg_one_mul] using
          fun h0 : (pt r).1 + -(pt r).2 + -(g i 0 - g j 1) = 0 ↦ hpt2 r i j (by linarith)
      · simpa only [lineOf, evalAffine2, one_mul] using
          fun h0 : (pt r).1 + (pt r).2 + -(g i 0 + g j 1) = 0 ↦ hpt3 r i j (by linarith)
    let signMap : R → (Fin (4 * m ^ 2) → Bool) :=
      fun r k ↦ decide (0 < evalAffine2 (G k) (pt r))
    have hsign_inj : Function.Injective signMap := by
      intro r₁ r₂ hsg
      have hline : ∀ (s : Fin 4) (i j : Fin m),
          decide (0 < evalAffine2 (lineOf (s, i, j)) (pt r₁)) =
            decide (0 < evalAffine2 (lineOf (s, i, j)) (pt r₂)) := by
        intro s i j
        have hk := congrFun hsg (idxEquiv (s, i, j))
        simpa only [signMap, G, Function.comp_apply, Equiv.symm_apply_apply] using hk
      have hcmp_uu : ∀ i j : Fin m,
          |(pt r₁).1 - g i 0| < |(pt r₁).1 - g j 0| ↔
            |(pt r₂).1 - g i 0| < |(pt r₂).1 - g j 0| := by
        intro i j
        have hsq : ∀ u : ℝ, (|u - g i 0| < |u - g j 0|) ↔
            0 < (g i 0 - g j 0) * (2 * u - (g i 0 + g j 0)) := fun u ↦ by
          rw [← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
          exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
        rw [hsq, hsq]
        have hs := hline 0 i j
        have he1 : evalAffine2 (lineOf (0, i, j)) (pt r₁) = 2 * (pt r₁).1 - (g i 0 + g j 0) := by
          simp [lineOf, evalAffine2]; ring
        have he2 : evalAffine2 (lineOf (0, i, j)) (pt r₂) = 2 * (pt r₂).1 - (g i 0 + g j 0) := by
          simp [lineOf, evalAffine2]; ring
        rw [he1, he2] at hs
        exact same_mul_pos_iff (hpt0 r₁ i j) (hpt0 r₂ i j) hs
      have hcmp_vv : ∀ i j : Fin m,
          |(pt r₁).2 - g i 1| < |(pt r₁).2 - g j 1| ↔
            |(pt r₂).2 - g i 1| < |(pt r₂).2 - g j 1| := by
        intro i j
        have hsq : ∀ v : ℝ, (|v - g i 1| < |v - g j 1|) ↔
            0 < (g i 1 - g j 1) * (2 * v - (g i 1 + g j 1)) := fun v ↦ by
          rw [← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
          exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
        rw [hsq, hsq]
        have hs := hline 1 i j
        have he1 : evalAffine2 (lineOf (1, i, j)) (pt r₁) = 2 * (pt r₁).2 - (g i 1 + g j 1) := by
          simp [lineOf, evalAffine2]; ring
        have he2 : evalAffine2 (lineOf (1, i, j)) (pt r₂) = 2 * (pt r₂).2 - (g i 1 + g j 1) := by
          simp [lineOf, evalAffine2]; ring
        rw [he1, he2] at hs
        exact same_mul_pos_iff (hpt1 r₁ i j) (hpt1 r₂ i j) hs
      have hcmp_uv : ∀ i j : Fin m,
          (|(pt r₁).1 - g i 0| < |(pt r₁).2 - g j 1| ↔
            |(pt r₂).1 - g i 0| < |(pt r₂).2 - g j 1|) ∧
          (|(pt r₁).2 - g j 1| < |(pt r₁).1 - g i 0| ↔
            |(pt r₂).2 - g j 1| < |(pt r₂).1 - g i 0|) := by
        intro i j
        have hs2 := hline 2 i j
        have hs3 := hline 3 i j
        have he21 : evalAffine2 (lineOf (2, i, j)) (pt r₁) =
            (pt r₁).1 - (pt r₁).2 - (g i 0 - g j 1) := by simp [lineOf, evalAffine2]; ring
        have he22 : evalAffine2 (lineOf (2, i, j)) (pt r₂) =
            (pt r₂).1 - (pt r₂).2 - (g i 0 - g j 1) := by simp [lineOf, evalAffine2]; ring
        have he31 : evalAffine2 (lineOf (3, i, j)) (pt r₁) =
            (pt r₁).1 + (pt r₁).2 - (g i 0 + g j 1) := by simp [lineOf, evalAffine2]; ring
        have he32 : evalAffine2 (lineOf (3, i, j)) (pt r₂) =
            (pt r₂).1 + (pt r₂).2 - (g i 0 + g j 1) := by simp [lineOf, evalAffine2]; ring
        rw [he21, he22] at hs2
        rw [he31, he32] at hs3
        have ⟨hneg_iff, hpos_iff⟩ :=
          same_prod_sign_iff (hpt2 r₁ i j) (hpt3 r₁ i j) (hpt2 r₂ i j) (hpt3 r₂ i j) hs2 hs3
        have hlt1 : ∀ p : ℝ × ℝ, |p.1 - g i 0| < |p.2 - g j 1| ↔
            (p.1 - p.2 - (g i 0 - g j 1)) * (p.1 + p.2 - (g i 0 + g j 1)) < 0 := fun p ↦ by
          rw [← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
          exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
        have hlt2 : ∀ p : ℝ × ℝ, |p.2 - g j 1| < |p.1 - g i 0| ↔
            0 < (p.1 - p.2 - (g i 0 - g j 1)) * (p.1 + p.2 - (g i 0 + g j 1)) := fun p ↦ by
          rw [← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
          exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
        rw [hlt1, hlt1, hlt2, hlt2]
        exact ⟨hneg_iff, hpos_iff⟩
      apply Subtype.ext; ext i j
      have hpref_iff : ∀ r : R, r.1.prefers i j ↔
          ‖planeLInfPt (pt r).1 (pt r).2 - g i‖ < ‖planeLInfPt (pt r).1 (pt r).2 - g j‖ := by
        intro r
        refine ⟨fun h ↦ hpt_area r i j h, fun hlt ↦ ?_⟩
        rcases r.1.prefers_trichotomous i j with hij | rfl | hji
        · exact hij
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (lt_trans hlt (hpt_area r j i hji)) (lt_irrefl _)
      rw [hpref_iff r₁, hpref_iff r₂, norm_sub_planeLInf, norm_sub_planeLInf,
        norm_sub_planeLInf, norm_sub_planeLInf]
      simp only [planeLInfPt_zero, planeLInfPt_one, max_lt_iff, lt_max_iff]
      rw [hcmp_uu i j, (hcmp_uv i j).1, (hcmp_uv j i).2, hcmp_vv i j]
    have himg : Finset.univ.image signMap =
        P.image (fun p (k : Fin (4 * m ^ 2)) ↦ decide (0 < evalAffine2 (G k) p)) := by
      ext σ; simp only [P, signMap, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨pt r, ⟨r, rfl⟩, hr⟩, fun ⟨_, ⟨r, rfl⟩, hr⟩ ↦ ⟨r, hr⟩⟩
    have hcard_R : R.card = (Finset.univ.image signMap).card := by
      rw [Finset.card_image_of_injective _ hsign_inj, Finset.card_univ, Fintype.card_coe]
    have h2d := card_signPatterns_2d (4 * m ^ 2) G P hP_ne
    rw [hcard_R, himg]
    have hpoly : (4 * m ^ 2) * (4 * m ^ 2 + 1) / 2 + 1 ≤ (4 * m ^ 2 + 1) ^ 2 := by
      have hmul : (4 * m ^ 2) * (4 * m ^ 2 + 1) / 2 ≤ (4 * m ^ 2) * (4 * m ^ 2 + 1) :=
        Nat.div_le_self _ _
      nlinarith
    exact h2d.trans hpoly
  · rw [Finset.not_nonempty_iff_eq_empty.mp hRne]; simp

/-- Explicit $O(m^4)$ upper bound on the cardinality of any planar $\ell_1$-Euclidean profile over
a finite candidate set `C`. -/
theorem card_le_of_isEuclideanProfile_planeL1 {C : Type*} [Fintype C]
    (R : Finset (StrictRanking C)) (hR : IsEuclideanProfile PlaneL1 R) :
    R.card ≤ (4 * (Fintype.card C) ^ 2 + 1) ^ 2 := by
  classical
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let R' := R.map (StrictRanking.congr e).toEmbedding
  have hR' : IsEuclideanProfile PlaneLInf R' :=
    (isEuclideanProfile_planeL1_iff_planeLInf R').mp (hR.congr e)
  simpa only [R', Finset.card_map] using card_le_of_isEuclideanProfile_planeLInf_fin R' hR'

/-- Explicit $O(m^4)$ upper bound on the cardinality of any planar $\ell_\infty$-Euclidean profile
over a finite candidate set `C`. -/
theorem card_le_of_isEuclideanProfile_planeLInf {C : Type*} [Fintype C]
    (R : Finset (StrictRanking C)) (hR : IsEuclideanProfile PlaneLInf R) :
    R.card ≤ (4 * (Fintype.card C) ^ 2 + 1) ^ 2 :=
  card_le_of_isEuclideanProfile_planeL1 R ((isEuclideanProfile_planeL1_iff_planeLInf R).mpr hR)

/-- Explicit polynomial upper bound `maxCardProfilePlaneL1 m ≤ (4 * m ^ 2 + 1) ^ 2`. -/
theorem maxCardProfilePlaneL1_le (m : ℕ) :
    maxCardProfilePlaneL1 m ≤ (4 * m ^ 2 + 1) ^ 2 := by
  obtain ⟨R, hR, hcard⟩ := (isGreatest_maxCardProfilePlaneL1 m).1
  rw [← hcard]
  simpa only [Fintype.card_fin] using card_le_of_isEuclideanProfile_planeL1 R hR

/-- Explicit polynomial upper bound `maxCardProfilePlaneLInf m ≤ (4 * m ^ 2 + 1) ^ 2`. -/
theorem maxCardProfilePlaneLInf_le (m : ℕ) :
    maxCardProfilePlaneLInf m ≤ (4 * m ^ 2 + 1) ^ 2 := by
  rw [← maxCardProfilePlaneL1_eq_maxCardProfilePlaneLInf]
  exact maxCardProfilePlaneL1_le m

/-! ### Asymptotic $\Theta(m^4)$ Lower Bound and Characterization -/

/-- For every `m ≥ 2`, `maxCardProfilePlaneL1 m ≥ (horizCount m + 1) * (vertCount m + 1)`. -/
theorem le_maxCardProfilePlaneL1_of_two_le (m : ℕ) (hm : 2 ≤ m) :
    (horizCount m + 1) * (vertCount m + 1) ≤ maxCardProfilePlaneL1 m := by
  obtain ⟨R, hrep, hcard⟩ := exists_isCandidateRep_appendixB_card_ge m (by omega)
  have hE : IsEuclideanProfile PlaneL1 R :=
    (isEuclideanProfile_iff_exists_isCandidateRep PlaneL1 R).mpr ⟨_, hrep.1⟩
  rw [← hcard]
  exact (isGreatest_maxCardProfilePlaneL1 m).2 ⟨R, hE, rfl⟩

/-- `horizCount m` is asymptotically $\Theta(m^2)$ as `m → ∞`. -/
theorem horizCount_isTheta_pow_two :
    (fun m : ℕ ↦ (horizCount m : ℝ)) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 ((Filter.eventually_ge_atTop 1).mono fun m _ ↦ ?_),
    Asymptotics.IsBigO.of_bound 9 ((Filter.eventually_ge_atTop 4).mono fun m hm ↦ ?_)⟩
  · rw [horizCount_eq_sq_div_two, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast Nat.pow_le_pow_left (Nat.div_le_self m 2) 2
  · rw [horizCount_eq_sq_div_two, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have h1 : m ≤ 3 * (m / 2) := by omega
    exact_mod_cast (by nlinarith : m ^ 2 ≤ 9 * (m / 2) ^ 2)

/-- `vertCount m` is asymptotically $\Theta(m^2)$ as `m → ∞`. -/
theorem vertCount_isTheta_pow_two :
    (fun m : ℕ ↦ (vertCount m : ℝ)) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 ((Filter.eventually_ge_atTop 1).mono fun m _ ↦ ?_),
    Asymptotics.IsBigO.of_bound 16 ((Filter.eventually_ge_atTop 4).mono fun m hm ↦ ?_)⟩
  · rw [vertCount_eq_mul_div_two, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), one_mul]
    have h1 : (m - 1) / 2 ≤ m := (Nat.div_le_self _ 2).trans (Nat.sub_le _ 1)
    have h2 : (m - 1) / 2 + 1 ≤ m := by omega
    exact_mod_cast (Nat.mul_le_mul h1 h2).trans_eq (sq m).symm
  · rw [vertCount_eq_mul_div_two, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have hnat : m ^ 2 ≤ 16 * (((m - 1) / 2) * ((m - 1) / 2 + 1)) := by
      have h1 : m ≤ 4 * ((m - 1) / 2) := by omega
      nlinarith
    exact_mod_cast hnat

/-- The maximum cardinality of a planar $\ell_1$-Euclidean profile on `m` candidates is
asymptotically $\Theta(m^4)$ as `m → ∞`. -/
theorem maxCardProfilePlaneL1_isTheta_pow_four :
    (fun m : ℕ ↦ (maxCardProfilePlaneL1 m : ℝ)) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 4) := by
  refine ⟨Asymptotics.IsBigO.of_bound 25 ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_),
    Asymptotics.IsBigO.of_bound 144 ((Filter.eventually_ge_atTop 4).mono fun m hm ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hnat : maxCardProfilePlaneL1 m ≤ 25 * m ^ 4 := by
      refine (maxCardProfilePlaneL1_le m).trans ?_
      have h1 : 1 ≤ m ^ 2 := one_le_pow₀ hm
      nlinarith
    exact_mod_cast hnat
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hnat : m ^ 4 ≤ 144 * maxCardProfilePlaneL1 m := by
      have hlb := le_maxCardProfilePlaneL1_of_two_le m (by omega)
      rw [horizCount_eq_sq_div_two, vertCount_eq_mul_div_two] at hlb
      have h1 : m ≤ 3 * (m / 2) := by omega
      have h2 : m ≤ 4 * ((m - 1) / 2) := by omega
      have ha : m ^ 2 ≤ 9 * (m / 2) ^ 2 := by nlinarith
      have hb : m ^ 2 ≤ 16 * (((m - 1) / 2) * ((m - 1) / 2 + 1)) := by nlinarith
      have hc : m ^ 4 ≤ 144 * ((m / 2) ^ 2 * (((m - 1) / 2) * ((m - 1) / 2 + 1))) :=
        calc m ^ 4 = m ^ 2 * m ^ 2 := by ring
          _ ≤ (9 * (m / 2) ^ 2) * (16 * (((m - 1) / 2) * ((m - 1) / 2 + 1))) :=
              Nat.mul_le_mul ha hb
          _ = 144 * ((m / 2) ^ 2 * (((m - 1) / 2) * ((m - 1) / 2 + 1))) := by ring
      have hd : (m / 2) ^ 2 * (((m - 1) / 2) * ((m - 1) / 2 + 1)) ≤ maxCardProfilePlaneL1 m :=
        (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)).trans hlb
      omega
    exact_mod_cast hnat

/-- The maximum cardinality of a planar $\ell_\infty$-Euclidean profile on `m` candidates is
asymptotically $\Theta(m^4)$ as `m → ∞`. -/
theorem maxCardProfilePlaneLInf_isTheta_pow_four :
    (fun m : ℕ ↦ (maxCardProfilePlaneLInf m : ℝ)) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 4) := by
  simpa only [← maxCardProfilePlaneL1_eq_maxCardProfilePlaneLInf] using
    maxCardProfilePlaneL1_isTheta_pow_four

end Papers.arxiv_2202_03185
