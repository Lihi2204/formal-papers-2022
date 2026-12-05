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

public import Papers.arxiv_2202_03185.Defs

/-!
# Planar Examples and Relation between $\ell_1$ and $\ell_\infty$ Norms

Formalization of the planar $\ell_2$ examples in Section 3.2 and Section 3.3 of
`arXiv:2202.03185v2` under standard Lean axioms:
* Complete 3-candidate profile realization in `PlaneL2` (`isEuclideanProfile_planeL2_univ_fin3`)
  and 9-voter, 4-candidate non-realizability in `PlaneL2` (`example2Profile`,
  `not_isEuclideanProfile_planeL2_example2`).
* Linear isometric equivalence `planeL1EquivLInf : PlaneL1 ≃ₗᵢ[ℝ] PlaneLInf`, $45^\circ$ rotation
  `planeL1ToLInfRot45`, norm-sphere homothety (`planeL1ToLInfRot45_image_normSphere`,
  `planeL1Rot45Centered_image_normSphere`), and planar $\ell_1$/$\ell_\infty$ equivalence
  (`isVoterEuclidean_planeL1_iff_planeLInf`, `isEuclideanProfile_planeL1_iff_planeLInf`).
* Upper bounds $2d$ (under $\ell_\infty$) and $2^d$ (under $\ell_1$) on the number of candidates
  ranked last by at least one voter in $\mathbb{R}^d$, tightness for all $d$, and separation
  between $\ell_1$ and $\ell_\infty$ for every $d \ge 3$ (`exists_l1_not_lInf_of_three_le`).

## Main declarations

- `Papers.arxiv_2202_03185.isEuclideanProfile_planeL2_univ_fin3`,
  `Papers.arxiv_2202_03185.example2Profile`,
  `Papers.arxiv_2202_03185.card_example2Profile`,
  `Papers.arxiv_2202_03185.not_isEuclideanProfile_planeL2_example2`.
- `Papers.arxiv_2202_03185.planeL1EquivLInf`,
  `Papers.arxiv_2202_03185.planeL1ToLInfRot45`,
  `Papers.arxiv_2202_03185.planeL1ToLInfRot45_image_normSphere`,
  `Papers.arxiv_2202_03185.planeL1Rot45Centered_image_normSphere`,
  `Papers.arxiv_2202_03185.isVoterEuclidean_planeL1_iff_planeLInf`,
  `Papers.arxiv_2202_03185.isEuclideanProfile_planeL1_iff_planeLInf`.
- `Papers.arxiv_2202_03185.card_lastRankedCandidates_lInf_le`,
  `Papers.arxiv_2202_03185.card_voterLastRankedCandidates_lInf_le`,
  `Papers.arxiv_2202_03185.card_lastRankedCandidates_l1_le`,
  `Papers.arxiv_2202_03185.card_voterLastRankedCandidates_l1_le`,
  `Papers.arxiv_2202_03185.exists_isEuclideanProfile_lInf_card_lastRanked_eq`,
  `Papers.arxiv_2202_03185.exists_isEuclideanProfile_l1_card_lastRanked_eq`,
  `Papers.arxiv_2202_03185.exists_l1_not_lInf_of_three_le`.

## Source correspondence

- `main.tex` (lines 199–376):
  - : `isEuclideanProfile_planeL2_univ_fin3`.
  - : `example2Profile`, `card_example2Profile`,
    `not_isEuclideanProfile_planeL2_example2`.
  -  and : `planeL1EquivLInf`, `planeL1ToLInfRot45`,
    `planeL1ToLInfRot45_image_normSphere`, `planeL1Rot45Centered_image_normSphere`,
    `isVoterEuclidean_planeL1_iff_planeLInf`, `isEuclideanProfile_planeL1_iff_planeLInf`.
  - : `card_lastRankedCandidates_lInf_le`, `card_lastRankedCandidates_l1_le`,
    `card_voterLastRankedCandidates_lInf_le`, `card_voterLastRankedCandidates_l1_le`,
    `exists_isEuclideanProfile_lInf_card_lastRanked_eq`,
    `exists_isEuclideanProfile_l1_card_lastRanked_eq`, `exists_l1_not_lInf_of_three_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_03185

/-! ### Examples in the Euclidean Plane -/

private lemma ex1_step (f : Fin 3 → PlaneL2) (σ : Fin 3 ≃ Fin 3) {a b c : Fin 3}
    (ha : σ 0 = a) (hb : σ 1 = b) (hc : σ 2 = c) (x y : ℝ)
    (h1 : (x - f a 0) ^ 2 + (y - f a 1) ^ 2 < (x - f b 0) ^ 2 + (y - f b 1) ^ 2)
    (h2 : (x - f b 0) ^ 2 + (y - f b 1) ^ 2 < (x - f c 0) ^ 2 + (y - f c 1) ^ 2) :
    (rankingArea f (rankingOfEquiv σ)).Nonempty := by
  refine ⟨planeL2Pt x y, fun c₁ c₂ hpref ↦ ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective c₁; obtain ⟨j, rfl⟩ := σ.surjective c₂
  rw [prefers_rankingOfEquiv_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hpref
  have hlt1 : ‖planeL2Pt x y - f (σ 0)‖ < ‖planeL2Pt x y - f (σ 1)‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sub_planeL2, norm_sq_sub_planeL2, ha,
      hb]
    simpa only [planeL2Pt_zero, planeL2Pt_one] using h1
  have hlt2 : ‖planeL2Pt x y - f (σ 1)‖ < ‖planeL2Pt x y - f (σ 2)‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sub_planeL2, norm_sq_sub_planeL2, hb,
      hc]
    simpa only [planeL2Pt_zero, planeL2Pt_one] using h2
  fin_cases i <;> fin_cases j <;> simp at hpref
  · exact hlt1
  · exact hlt1.trans hlt2
  · exact hlt2

/-- The complete profile of all 6 strict rankings on 3 candidates is Euclidean in `PlaneL2`. -/
theorem isEuclideanProfile_planeL2_univ_fin3 :
    IsEuclideanProfile PlaneL2 (Finset.univ : Finset (StrictRanking (Fin 3))) := by
  rw [isEuclideanProfile_iff_exists_isCandidateRep]
  let f : Fin 3 → PlaneL2 := ![planeL2Pt 3 3, planeL2Pt 8 6, planeL2Pt 6 2]
  refine ⟨f, fun r _ ↦ ?_⟩
  let σ : Fin 3 ≃ Fin 3 := strictRankingEquiv r
  rw [(strictRankingEquiv.symm_apply_apply r).symm]
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize hs0 : σ 0 = s0 at h01 h02 ⊢; generalize hs1 : σ 1 = s1 at h01 h12 ⊢
  generalize hs2 : σ 2 = s2 at h02 h12 ⊢
  fin_cases s0 <;> fin_cases s1 <;> fin_cases s2 <;>
    simp only [ne_eq, not_true_eq_false] at h01 h02 h12
  · exact ex1_step f σ hs0 hs1 hs2 2 8 (by norm_num [f]) (by norm_num [f])
  · exact ex1_step f σ hs0 hs1 hs2 2 (9 / 2) (by norm_num [f]) (by norm_num [f])
  · exact ex1_step f σ hs0 hs1 hs2 5 10 (by norm_num [f]) (by norm_num [f])
  · exact ex1_step f σ hs0 hs1 hs2 9 8 (by norm_num [f]) (by norm_num [f])
  · exact ex1_step f σ hs0 hs1 hs2 6 1 (by norm_num [f]) (by norm_num [f])
  · exact ex1_step f σ hs0 hs1 hs2 9 2 (by norm_num [f]) (by norm_num [f])

/-- The 9 explicit 4-candidate preference tuples forming `example2Profile`. -/
def example2Tuple : Fin 9 → (Fin 4 → Fin 4)
  | 0 => ![3, 2, 0, 1] | 1 => ![2, 3, 0, 1] | 2 => ![3, 2, 1, 0]
  | 3 => ![2, 3, 1, 0] | 4 => ![1, 0, 3, 2] | 5 => ![1, 0, 2, 3]
  | 6 => ![0, 1, 3, 2] | 7 => ![0, 1, 2, 3] | 8 => ![1, 2, 0, 3]

private lemma example2Tuple_outer_inj : Function.Injective example2Tuple := by
  let sig : Fin 9 → Fin 4 × Fin 4 × Fin 4 := fun i ↦
    (example2Tuple i 0, example2Tuple i 1, example2Tuple i 2)
  have hsig : Function.Injective sig := by decide
  intro i j hij; exact hsig (by simp only [sig, hij])

/-- The 9 explicit strict rankings on 4 candidates (`0, 1, 2, 3`) forming `example2Profile`. -/
noncomputable def example2Rank (i : Fin 9) : StrictRanking (Fin 4) :=
  rankingOfTuple (example2Tuple i) (by fin_cases i <;> decide)

/-- Injectivity of `example2Rank`. -/
theorem example2Rank_injective : Function.Injective example2Rank := fun _ _ hij ↦
  example2Tuple_outer_inj ((rankingOfTuple_eq_iff _ _).mp hij)

/-- The 9-ranking, 4-candidate profile
`{(3,2,0,1), (2,3,0,1), (3,2,1,0), (2,3,1,0), (1,0,3,2), (1,0,2,3), (0,1,3,2), (0,1,2,3),
(1,2,0,3)}` that is not Euclidean in `PlaneL2`. -/
noncomputable def example2Profile : Finset (StrictRanking (Fin 4)) :=
  Finset.univ.map ⟨example2Rank, example2Rank_injective⟩

/-- Membership characterization for `example2Profile`. -/
theorem mem_example2Profile_iff (r : StrictRanking (Fin 4)) :
    r ∈ example2Profile ↔ ∃ i : Fin 9, example2Rank i = r := by
  simp only [example2Profile, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and]

/-- `example2Profile` has cardinality 9. -/
theorem card_example2Profile : example2Profile.card = 9 := by
  simp only [example2Profile, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma ex2_pref (i : Fin 9) (j₁ j₂ : Fin 4) (hlt : j₁ < j₂) :
    (example2Rank i).prefers (example2Tuple i j₁) (example2Tuple i j₂) :=
  (prefers_rankingOfTuple_apply (example2Tuple i) _ j₁ j₂).mpr hlt

private lemma ex2_segment_zero {f : Fin 4 → PlaneL2} (c d : Fin 4) {p q : PlaneL2}
    (hcdp : ‖p - f c‖ ^ 2 - ‖p - f d‖ ^ 2 < 0)
    (hcdq : 0 < ‖q - f c‖ ^ 2 - ‖q - f d‖ ^ 2) :
    ∃ m : PlaneL2, ‖m - f c‖ ^ 2 - ‖m - f d‖ ^ 2 = 0 ∧
      (∀ x y : Fin 4, ‖p - f x‖ ^ 2 - ‖p - f y‖ ^ 2 = 0 →
        ‖q - f x‖ ^ 2 - ‖q - f y‖ ^ 2 = 0 → ‖m - f x‖ ^ 2 - ‖m - f y‖ ^ 2 = 0) ∧
      (∀ x y : Fin 4, ‖p - f x‖ ^ 2 - ‖p - f y‖ ^ 2 < 0 →
        ‖q - f x‖ ^ 2 - ‖q - f y‖ ^ 2 < 0 → ‖m - f x‖ ^ 2 - ‖m - f y‖ ^ 2 < 0) := by
  let δ := fun (x y : Fin 4) (z : PlaneL2) ↦ ‖z - f x‖ ^ 2 - ‖z - f y‖ ^ 2
  have hden : 0 < δ c d q - δ c d p := sub_pos.mpr (hcdp.trans hcdq)
  let t : ℝ := (-δ c d p) / (δ c d q - δ c d p)
  have ht0 : 0 < t := div_pos (neg_pos.mpr hcdp) hden
  have hs0 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hden).mpr (by linarith))
  have hcomb : ∀ x y : Fin 4,
      δ x y ((1 - t) • p + t • q) = (1 - t) * δ x y p + t * δ x y q := fun x y ↦ by
    simpa only [δ, norm_sub_rev _ (f x), norm_sub_rev _ (f y)] using
      norm_sq_sub_l2Space_convex_comb (f x) (f y) p q (1 - t) t (by ring)
  refine ⟨(1 - t) • p + t • q, ?_, fun x y hxp hxq ↦ ?_, fun x y hxp hxq ↦ ?_⟩
  · change δ c d ((1 - t) • p + t • q) = 0; rw [hcomb c d]
    have hmul : t * (δ c d q - δ c d p) = -δ c d p := div_mul_cancel₀ _ hden.ne'
    linarith
  · change δ x y ((1 - t) • p + t • q) = 0; rw [hcomb x y]
    change (1 - t) * (‖p - f x‖ ^ 2 - ‖p - f y‖ ^ 2) +
      t * (‖q - f x‖ ^ 2 - ‖q - f y‖ ^ 2) = 0
    rw [hxp, hxq]; ring
  · change δ x y ((1 - t) • p + t • q) < 0; rw [hcomb x y]
    exact add_neg (mul_neg_of_pos_of_neg hs0 hxp) (mul_neg_of_pos_of_neg ht0 hxq)

private lemma ex2_proportional_of_orth {u₀ u₁ w₀ w₁ d₀ d₁ : ℝ}
    (hd : d₀ ≠ 0 ∨ d₁ ≠ 0) (hw : w₀ ≠ 0 ∨ w₁ ≠ 0)
    (hud : u₀ * d₀ + u₁ * d₁ = 0) (hwd : w₀ * d₀ + w₁ * d₁ = 0) :
    ∃ lam : ℝ, u₀ = lam * w₀ ∧ u₁ = lam * w₁ := by
  rcases hd with hd0 | hd1
  · have hw1 : w₁ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, add_zero] at hwd
      rcases mul_eq_zero.mp hwd with hw0 | hdz
      · rcases hw with h | h <;> contradiction
      · exact hd0 hdz
    refine ⟨u₁ / w₁, mul_right_cancel₀ hd0 ?_, (div_mul_cancel₀ u₁ hw1).symm⟩
    have hu : u₀ * d₀ = -(u₁ * d₁) := by linarith
    have hw' : w₀ * d₀ = -(w₁ * d₁) := by linarith
    rw [hu, mul_assoc, hw']; field_simp
  · have hw0 : w₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_add] at hwd
      rcases mul_eq_zero.mp hwd with hw1 | hdz
      · rcases hw with h | h <;> contradiction
      · exact hd1 hdz
    refine ⟨u₀ / w₀, (div_mul_cancel₀ u₀ hw0).symm, mul_right_cancel₀ hd1 ?_⟩
    have hu : u₁ * d₁ = -(u₀ * d₀) := by linarith
    have hw' : w₁ * d₁ = -(w₀ * d₀) := by linarith
    rw [hu, mul_assoc, hw']; field_simp

/-- `example2Profile` is not Euclidean in `PlaneL2`. -/
theorem not_isEuclideanProfile_planeL2_example2 :
    ¬ IsEuclideanProfile PlaneL2 example2Profile := by
  intro h; rw [isEuclideanProfile_iff_exists_isCandidateRep] at h; obtain ⟨f, hf⟩ := h
  choose v hv_area using fun i : Fin 9 ↦
    hf (example2Rank i) ((mem_example2Profile_iff _).mpr ⟨i, rfl⟩)
  let δ := fun (x y : Fin 4) (z : PlaneL2) ↦ ‖z - f x‖ ^ 2 - ‖z - f y‖ ^ 2
  have hp : ∀ (i : Fin 9) (a b : Fin 4), (example2Rank i).prefers a b → δ a b (v i) < 0 :=
    fun i a b hab ↦
      sub_neg.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hv_area i a b hab))
  have hpg : ∀ (i : Fin 9) (a b : Fin 4), (example2Rank i).prefers b a → 0 < δ a b (v i) :=
    fun i a b hba ↦ by have hlt := hp i b a hba; dsimp only [δ] at hlt ⊢; linarith
  obtain ⟨p12, h12_32, _, h12_neg⟩ := ex2_segment_zero (f := f) 3 2
    (hp 0 3 2 (ex2_pref 0 0 1 (by decide))) (hpg 1 3 2 (ex2_pref 1 0 1 (by decide)))
  obtain ⟨p34, h34_32, _, h34_neg⟩ := ex2_segment_zero (f := f) 3 2
    (hp 2 3 2 (ex2_pref 2 0 1 (by decide))) (hpg 3 3 2 (ex2_pref 3 0 1 (by decide)))
  have hp12_01 := h12_neg 0 1 (hp 0 0 1 (ex2_pref 0 2 3 (by decide)))
    (hp 1 0 1 (ex2_pref 1 2 3 (by decide)))
  have hp12_20 := h12_neg 2 0 (hp 0 2 0 (ex2_pref 0 1 2 (by decide)))
    (hp 1 2 0 (ex2_pref 1 0 2 (by decide)))
  have hp34_01 : 0 < δ 0 1 p34 := by
    have h := h34_neg 1 0 (hp 2 1 0 (ex2_pref 2 2 3 (by decide)))
      (hp 3 1 0 (ex2_pref 3 2 3 (by decide)))
    dsimp only [δ] at h ⊢; linarith
  have hp34_20 := h34_neg 2 0 (hp 2 2 0 (ex2_pref 2 1 3 (by decide)))
    (hp 3 2 0 (ex2_pref 3 0 3 (by decide)))
  obtain ⟨qTop, hqt_01, hqt_eq, hqt_neg⟩ := ex2_segment_zero (f := f) 0 1 hp12_01 hp34_01
  have hqt_32 := hqt_eq 3 2 h12_32 h34_32
  have hqt_20 := hqt_neg 2 0 hp12_20 hp34_20
  obtain ⟨p56, h56_32, _, h56_neg⟩ := ex2_segment_zero (f := f) 3 2
    (hp 4 3 2 (ex2_pref 4 2 3 (by decide))) (hpg 5 3 2 (ex2_pref 5 2 3 (by decide)))
  obtain ⟨p78, h78_32, _, h78_neg⟩ := ex2_segment_zero (f := f) 3 2
    (hp 6 3 2 (ex2_pref 6 2 3 (by decide))) (hpg 7 3 2 (ex2_pref 7 2 3 (by decide)))
  have hp56_01 : 0 < δ 0 1 p56 := by
    have h := h56_neg 1 0 (hp 4 1 0 (ex2_pref 4 0 1 (by decide)))
      (hp 5 1 0 (ex2_pref 5 0 1 (by decide)))
    dsimp only [δ] at h ⊢; linarith
  have hp56_02 := h56_neg 0 2 (hp 4 0 2 (ex2_pref 4 1 3 (by decide)))
    (hp 5 0 2 (ex2_pref 5 1 2 (by decide)))
  have hp78_01 := h78_neg 0 1 (hp 6 0 1 (ex2_pref 6 0 1 (by decide)))
    (hp 7 0 1 (ex2_pref 7 0 1 (by decide)))
  have hp78_02 := h78_neg 0 2 (hp 6 0 2 (ex2_pref 6 0 3 (by decide)))
    (hp 7 0 2 (ex2_pref 7 0 2 (by decide)))
  obtain ⟨qBot, hqb_01, hqb_eq, hqb_neg⟩ := ex2_segment_zero (f := f) 0 1 hp78_01 hp56_01
  have hqb_32 := hqb_eq 3 2 h78_32 h56_32
  have hqb_02 := hqb_neg 0 2 hp78_02 hp56_02
  have hq_ne : qTop ≠ qBot := fun hq ↦ by
    have h1 : ‖qBot - f 2‖ ^ 2 - ‖qBot - f 0‖ ^ 2 < 0 := hq ▸ hqt_20
    have h2 : ‖qBot - f 0‖ ^ 2 - ‖qBot - f 2‖ ^ 2 < 0 := hqb_02
    linarith
  have hd_ne : qTop 0 - qBot 0 ≠ 0 ∨ qTop 1 - qBot 1 ≠ 0 := by
    by_contra hzero; push Not at hzero; apply hq_ne
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨sub_eq_zero.mp hzero.1, sub_eq_zero.mp hzero.2⟩)
  have hdiff_eq : ∀ x y : Fin 4, ∀ p q : PlaneL2, δ x y p - δ x y q =
      -2 * ((f x 0 - f y 0) * (p 0 - q 0) + (f x 1 - f y 1) * (p 1 - q 1)) := by
    intro x y p q; dsimp only [δ]
    rw [norm_sq_sub_planeL2, norm_sq_sub_planeL2, norm_sq_sub_planeL2, norm_sq_sub_planeL2]; ring
  have hw_ne : f 0 0 - f 1 0 ≠ 0 ∨ f 0 1 - f 1 1 ≠ 0 := by
    by_contra hzero; push Not at hzero
    have heq := hdiff_eq 0 1 (v 0) (v 2); rw [hzero.1, hzero.2] at heq
    have hv0 := hp 0 0 1 (ex2_pref 0 2 3 (by decide))
    have hv2 := hpg 2 0 1 (ex2_pref 2 2 3 (by decide)); linarith
  have hud : (f 3 0 - f 2 0) * (qTop 0 - qBot 0) + (f 3 1 - f 2 1) * (qTop 1 - qBot 1) = 0 := by
    have hq := hdiff_eq 3 2 qTop qBot; dsimp only [δ] at hq; rw [hqt_32, hqb_32] at hq; linarith
  have hwd : (f 0 0 - f 1 0) * (qTop 0 - qBot 0) + (f 0 1 - f 1 1) * (qTop 1 - qBot 1) = 0 := by
    have hq := hdiff_eq 0 1 qTop qBot; dsimp only [δ] at hq; rw [hqt_01, hqb_01] at hq; linarith
  obtain ⟨lam, hlam0, hlam1⟩ := ex2_proportional_of_orth hd_ne hw_ne hud hwd
  have hrel : ∀ p : PlaneL2, δ 3 2 p = lam * δ 0 1 p := fun p ↦ by
    have h32 := hdiff_eq 3 2 p qTop; have h01 := hdiff_eq 0 1 p qTop
    dsimp only [δ] at h32 h01 ⊢
    rw [hqt_32, sub_zero] at h32; rw [hqt_01, sub_zero] at h01
    rw [h32, h01, hlam0, hlam1]; ring
  have hv0_01 := hp 0 0 1 (ex2_pref 0 2 3 (by decide))
  have hv1_01 := hp 1 0 1 (ex2_pref 1 2 3 (by decide))
  have hv0_32 := hp 0 3 2 (ex2_pref 0 0 1 (by decide))
  have hv1_32 := hpg 1 3 2 (ex2_pref 1 0 1 (by decide))
  rw [hrel (v 0)] at hv0_32; rw [hrel (v 1)] at hv1_32; nlinarith

/-! ### Relation between $\ell_1$ and $\ell_\infty$ Norms in the Plane -/

private lemma max_abs_add_sub_eq (x y : ℝ) : max |x + y| |x - y| = |x| + |y| := by
  refine le_antisymm (max_le (abs_add_le x y) (abs_sub x y)) ?_
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · refine le_max_of_le_left ?_
    rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
  · refine le_max_of_le_right ?_
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; linarith
  · refine le_max_of_le_right ?_
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; linarith
  · refine le_max_of_le_left ?_
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy)]; linarith

/-- The linear isometric equivalence `PlaneL1 ≃ₗᵢ[ℝ] PlaneLInf` given by
`(x, y) ↦ (x + y, x - y)`. -/
noncomputable def planeL1EquivLInf : PlaneL1 ≃ₗᵢ[ℝ] PlaneLInf where
  toFun p := planeLInfPt (p 0 + p 1) (p 0 - p 1)
  invFun q := planeL1Pt ((q 0 + q 1) / 2) ((q 0 - q 1) / 2)
  left_inv p := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by simp only [planeL1Pt_zero, planeLInfPt_zero, planeLInfPt_one]; ring,
     by simp only [planeL1Pt_one, planeLInfPt_zero, planeLInfPt_one]; ring⟩)
  right_inv q := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by simp only [planeLInfPt_zero, planeL1Pt_zero, planeL1Pt_one]; ring,
     by simp only [planeLInfPt_one, planeL1Pt_zero, planeL1Pt_one]; ring⟩)
  map_add' p₁ p₂ := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by simp only [planeLInfPt_zero, PiLp.add_apply]; ring,
     by simp only [planeLInfPt_one, PiLp.add_apply]; ring⟩)
  map_smul' c p := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by simp only [planeLInfPt_zero, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring,
     by simp only [planeLInfPt_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩)
  norm_map' p := by
    change ‖planeLInfPt (p 0 + p 1) (p 0 - p 1)‖ = ‖p‖
    rw [← sub_zero (planeLInfPt _ _), norm_sub_planeLInf, norm_l1Space, Fin.sum_univ_two]
    simp only [PiLp.zero_apply, sub_zero, planeLInfPt_zero, planeLInfPt_one]
    exact max_abs_add_sub_eq (p 0) (p 1)

@[simp] theorem planeL1EquivLInf_apply (p : PlaneL1) :
    planeL1EquivLInf p = planeLInfPt (p 0 + p 1) (p 0 - p 1) := rfl

@[simp] theorem planeL1EquivLInf_symm_apply (q : PlaneLInf) :
    planeL1EquivLInf.symm q = planeL1Pt ((q 0 + q 1) / 2) ((q 0 - q 1) / 2) := rfl

/-- The $45^\circ$ orthogonal linear equivalence `PlaneL1 ≃ₗ[ℝ] PlaneLInf` mapping
`(x, y) ↦ ((x + y) / √2, (x - y) / √2)`. -/
noncomputable def planeL1ToLInfRot45 : PlaneL1 ≃ₗ[ℝ] PlaneLInf where
  toFun p := planeLInfPt ((p 0 + p 1) / √2) ((p 0 - p 1) / √2)
  invFun q := planeL1Pt ((q 0 + q 1) / √2) ((q 0 - q 1) / √2)
  left_inv p := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp only [planeL1Pt_zero, planeL1Pt_one, planeLInfPt_zero, planeLInfPt_one] <;>
      field_simp <;> rw [h2] <;> ring
  right_inv q := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp only [planeLInfPt_zero, planeLInfPt_one, planeL1Pt_zero, planeL1Pt_one] <;>
      field_simp <;> rw [h2] <;> ring
  map_add' p₁ p₂ := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by simp only [planeLInfPt_zero, PiLp.add_apply]; ring,
     by simp only [planeLInfPt_one, PiLp.add_apply]; ring⟩)
  map_smul' c p := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by simp only [planeLInfPt_zero, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring,
     by simp only [planeLInfPt_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩)

@[simp] theorem planeL1ToLInfRot45_apply (p : PlaneL1) :
    planeL1ToLInfRot45 p = planeLInfPt ((p 0 + p 1) / √2) ((p 0 - p 1) / √2) := rfl

@[simp] theorem planeL1ToLInfRot45_symm_apply (q : PlaneLInf) :
    planeL1ToLInfRot45.symm q = planeL1Pt ((q 0 + q 1) / √2) ((q 0 - q 1) / √2) := rfl

/-- `planeL1ToLInfRot45` scales the $\ell_1$ norm to the $\ell_\infty$ norm by `1 / √2`. -/
theorem norm_planeL1ToLInfRot45 (p : PlaneL1) : ‖planeL1ToLInfRot45 p‖ = ‖p‖ / √2 := by
  have hsqrt : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [← sub_zero (planeL1ToLInfRot45 p), norm_sub_planeLInf, norm_l1Space, Fin.sum_univ_two]
  simp only [planeL1ToLInfRot45_apply, PiLp.zero_apply, sub_zero, planeLInfPt_zero,
    planeLInfPt_one, abs_div, abs_of_pos hsqrt]
  rw [eq_div_iff hsqrt.ne', ← max_abs_add_sub_eq (p 0) (p 1)]
  rcases le_total |p 0 + p 1| |p 0 - p 1| with hle | hle
  · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hsqrt.le)]
    exact div_mul_cancel₀ _ hsqrt.ne'
  · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle hsqrt.le)]
    exact div_mul_cancel₀ _ hsqrt.ne'

/-- Under `planeL1ToLInfRot45`, `normSphere p δ` maps onto
`normSphere (planeL1ToLInfRot45 p) (δ / √2)`. -/
theorem planeL1ToLInfRot45_image_normSphere (p : PlaneL1) (δ : ℝ) :
    planeL1ToLInfRot45 '' normSphere p δ = normSphere (planeL1ToLInfRot45 p) (δ / √2) := by
  have hsqrt : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext y; simp only [Set.mem_image, mem_normSphere_iff]; constructor
  · rintro ⟨q, hq, rfl⟩; rw [← map_sub, norm_planeL1ToLInfRot45, hq]
  · intro hy; refine ⟨planeL1ToLInfRot45.symm y, ?_, planeL1ToLInfRot45.apply_symm_apply y⟩
    have hmap : planeL1ToLInfRot45 (p - planeL1ToLInfRot45.symm y) =
        planeL1ToLInfRot45 p - y := by rw [map_sub, planeL1ToLInfRot45.apply_symm_apply]
    have hn := norm_planeL1ToLInfRot45 (p - planeL1ToLInfRot45.symm y)
    rw [hmap, hy] at hn; exact ((div_left_inj₀ hsqrt).mp hn).symm

/-- Centered around `p` (with counterpart `planeLInfPt (p 0) (p 1)`), the $45^\circ$ rotation maps
`normSphere p δ` onto `normSphere (planeLInfPt (p 0) (p 1)) (δ / √2)`. -/
theorem planeL1Rot45Centered_image_normSphere (p : PlaneL1) (δ : ℝ) :
    (fun q : PlaneL1 ↦ planeLInfPt (p 0) (p 1) + planeL1ToLInfRot45 (q - p)) ''
      normSphere p δ = normSphere (planeLInfPt (p 0) (p 1)) (δ / √2) := by
  have hsqrt : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext y; simp only [Set.mem_image, mem_normSphere_iff]; constructor
  · rintro ⟨q, hq, rfl⟩
    have hsub : planeLInfPt (p 0) (p 1) - (planeLInfPt (p 0) (p 1) + planeL1ToLInfRot45 (q - p)) =
        planeL1ToLInfRot45 (p - q) := by rw [sub_add_cancel_left, ← map_neg, neg_sub]
    rw [hsub, norm_planeL1ToLInfRot45, hq]
  · intro hy; let p₀ := planeLInfPt (p 0) (p 1)
    refine ⟨p + planeL1ToLInfRot45.symm (y - p₀), ?_, ?_⟩
    · have hsub : p - (p + planeL1ToLInfRot45.symm (y - p₀)) =
          -planeL1ToLInfRot45.symm (y - p₀) := by abel
      rw [hsub, norm_neg]
      have hn := norm_planeL1ToLInfRot45 (planeL1ToLInfRot45.symm (y - p₀))
      rw [planeL1ToLInfRot45.apply_symm_apply, norm_sub_rev, hy] at hn
      exact ((div_left_inj₀ hsqrt).mp hn).symm
    · simp only [p₀, add_sub_cancel_left, planeL1ToLInfRot45.apply_symm_apply, add_sub_cancel]

/-- Isometric equivalence preserves `IsVoterEuclidean`. -/
theorem isVoterEuclidean_iff_of_isometryEquiv
    {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    (e : E₁ ≃ᵢ E₂) {V C : Type*} (P : V → StrictRanking C) :
    IsVoterEuclidean E₁ P ↔ IsVoterEuclidean E₂ P := by
  refine ⟨fun ⟨fV, fC, h⟩ ↦ ⟨e ∘ fV, e ∘ fC, fun v c₁ c₂ hc ↦ ?_⟩,
    fun ⟨fV, fC, h⟩ ↦ ⟨e.symm ∘ fV, e.symm ∘ fC, fun v c₁ c₂ hc ↦ ?_⟩⟩
  · simpa only [Function.comp_apply, ← dist_eq_norm, e.dist_eq] using h v c₁ c₂ hc
  · simpa only [Function.comp_apply, ← dist_eq_norm, e.symm.dist_eq] using h v c₁ c₂ hc

/-- Isometric equivalence preserves `IsEuclideanProfile`. -/
theorem isEuclideanProfile_iff_of_isometryEquiv
    {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    (e : E₁ ≃ᵢ E₂) {C : Type*} (R : Finset (StrictRanking C)) :
    IsEuclideanProfile E₁ R ↔ IsEuclideanProfile E₂ R :=
  isVoterEuclidean_iff_of_isometryEquiv e (fun r : R ↦ r.1)

/-- A voter-indexed profile is Euclidean in `PlaneL1` iff it is Euclidean in `PlaneLInf`. -/
theorem isVoterEuclidean_planeL1_iff_planeLInf {V C : Type*} (P : V → StrictRanking C) :
    IsVoterEuclidean PlaneL1 P ↔ IsVoterEuclidean PlaneLInf P :=
  isVoterEuclidean_iff_of_isometryEquiv planeL1EquivLInf.toIsometryEquiv P

/-- A profile is Euclidean in `PlaneL1` iff it is Euclidean in `PlaneLInf`. -/
theorem isEuclideanProfile_planeL1_iff_planeLInf {C : Type*} (R : Finset (StrictRanking C)) :
    IsEuclideanProfile PlaneL1 R ↔ IsEuclideanProfile PlaneLInf R :=
  isEuclideanProfile_iff_of_isometryEquiv planeL1EquivLInf.toIsometryEquiv R

/-! ### Last-Ranked Candidate Bounds and Non-Equivalence for $d \ge 3$ -/

/-- In an $\ell_\infty$-Euclidean profile in $\mathbb{R}^d$ ($d \ge 1$), at most $2d$ candidates
are ranked last by some ranking in `R`. -/
theorem card_lastRankedCandidates_lInf_le {d : ℕ} (hd : 1 ≤ d) {C : Type*} [Fintype C]
    (R : Finset (StrictRanking C)) (hR : IsEuclideanProfile (LInfSpace d) R) :
    (lastRankedCandidates R).card ≤ 2 * d := by
  classical
  by_cases hC : IsEmpty C
  · simp [Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)]
  rw [not_isEmpty_iff] at hC; have : NeZero d := ⟨by omega⟩; rcases hR with ⟨fV, fC, hf⟩
  choose cMin _ hcMin using fun i : Fin d ↦
    Finset.exists_min_image (Finset.univ : Finset C) (fun c ↦ fC c i) Finset.univ_nonempty
  choose cMax _ hcMax using fun i : Fin d ↦
    Finset.exists_max_image (Finset.univ : Finset C) (fun c ↦ fC c i) Finset.univ_nonempty
  let E : Finset C := (Finset.univ.image cMin) ∪ (Finset.univ.image cMax)
  have hsub : lastRankedCandidates R ⊆ E := by
    intro c hc; rw [mem_lastRankedCandidates_iff] at hc; rcases hc with ⟨r, hr, hlast⟩
    by_contra hcE
    have hneMin : ∀ i, cMin i ≠ c := fun i heq ↦
      hcE (Finset.mem_union_left _ (heq ▸ Finset.mem_image_of_mem cMin (Finset.mem_univ i)))
    have hneMax : ∀ i, cMax i ≠ c := fun i heq ↦
      hcE (Finset.mem_union_right _ (heq ▸ Finset.mem_image_of_mem cMax (Finset.mem_univ i)))
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin d ↦ |fV ⟨r, hr⟩ i - fC c i|)
    rw [← norm_sub_lInfSpace (fV ⟨r, hr⟩) (fC c)] at hi
    rcases le_total (fV ⟨r, hr⟩ i) (fC c i) with hle | hlt
    · have habs : ‖fV ⟨r, hr⟩ - fC c‖ ≤ |fV ⟨r, hr⟩ i - fC (cMax i) i| := by
        rw [hi, abs_of_nonpos (sub_nonpos.mpr hle),
          abs_of_nonpos (sub_nonpos.mpr (hle.trans (hcMax i c (Finset.mem_univ c))))]
        linarith [hcMax i c (Finset.mem_univ c)]
      have hcoord : |fV ⟨r, hr⟩ i - fC (cMax i) i| ≤ ‖fV ⟨r, hr⟩ - fC (cMax i)‖ := by
        rw [norm_sub_lInfSpace]
        exact Finset.le_sup' (fun j ↦ |fV ⟨r, hr⟩ j - fC (cMax i) j|) (Finset.mem_univ i)
      exact absurd ((habs.trans hcoord).trans_lt (hf ⟨r, hr⟩ (cMax i) c (hlast _ (hneMax i))))
        (lt_irrefl _)
    · have habs : ‖fV ⟨r, hr⟩ - fC c‖ ≤ |fV ⟨r, hr⟩ i - fC (cMin i) i| := by
        rw [hi, abs_of_nonneg (sub_nonneg.mpr hlt),
          abs_of_nonneg (sub_nonneg.mpr ((hcMin i c (Finset.mem_univ c)).trans hlt))]
        linarith [hcMin i c (Finset.mem_univ c)]
      have hcoord : |fV ⟨r, hr⟩ i - fC (cMin i) i| ≤ ‖fV ⟨r, hr⟩ - fC (cMin i)‖ := by
        rw [norm_sub_lInfSpace]
        exact Finset.le_sup' (fun j ↦ |fV ⟨r, hr⟩ j - fC (cMin i) j|) (Finset.mem_univ i)
      exact absurd ((habs.trans hcoord).trans_lt (hf ⟨r, hr⟩ (cMin i) c (hlast _ (hneMin i))))
        (lt_irrefl _)
  calc (lastRankedCandidates R).card ≤ E.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image cMin).card + (Finset.univ.image cMax).card := Finset.card_union_le _ _
    _ ≤ d + d := add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))
    _ = 2 * d := by ring

/-- Voter-indexed $\ell_\infty$ upper bound: at most $2d$ candidates are ranked last by some voter.
-/
theorem card_voterLastRankedCandidates_lInf_le {d : ℕ} (hd : 1 ≤ d) {V C : Type*}
    [Fintype V] [Fintype C] (P : V → StrictRanking C)
    (hP : IsVoterEuclidean (LInfSpace d) P) :
    (voterLastRankedCandidates P).card ≤ 2 * d := by
  classical
  have hR := (isVoterEuclidean_iff_isEuclideanProfile_image P).mp hP
  have hsub : voterLastRankedCandidates P ⊆ lastRankedCandidates (Finset.univ.image P) := by
    intro c hc; rw [mem_voterLastRankedCandidates_iff] at hc; rcases hc with ⟨v, hv⟩
    exact (mem_lastRankedCandidates_iff _ c).mpr
      ⟨P v, Finset.mem_image_of_mem P (Finset.mem_univ v), hv⟩
  exact (Finset.card_le_card hsub).trans (card_lastRankedCandidates_lInf_le hd _ hR)

/-- In an $\ell_1$-Euclidean profile in $\mathbb{R}^d$, at most $2^d$ candidates are ranked last
by some ranking in `R`. -/
theorem card_lastRankedCandidates_l1_le {d : ℕ} {C : Type*} [Fintype C]
    (R : Finset (StrictRanking C)) (hR : IsEuclideanProfile (L1Space d) R) :
    (lastRankedCandidates R).card ≤ 2 ^ d := by
  classical
  by_cases hC : IsEmpty C
  · simp [Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)]
  rw [not_isEmpty_iff] at hC; rcases hR with ⟨fV, fC, hf⟩
  let sgn : (Fin d → Bool) → Fin d → ℝ := fun u i ↦ if u i then 1 else -1
  let score : (Fin d → Bool) → C → ℝ := fun u c ↦ ∑ i : Fin d, sgn u i * fC c i
  choose cExt _ hcExt using fun u : Fin d → Bool ↦
    Finset.exists_max_image (Finset.univ : Finset C) (score u) Finset.univ_nonempty
  let E : Finset C := Finset.univ.image cExt
  have hsub : lastRankedCandidates R ⊆ E := by
    intro c hc; rw [mem_lastRankedCandidates_iff] at hc; rcases hc with ⟨r, hr, hlast⟩
    by_contra hcE
    have hne : ∀ u, cExt u ≠ c := fun u heq ↦
      hcE (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq⟩)
    let u : Fin d → Bool := fun i ↦ decide (fV ⟨r, hr⟩ i ≤ fC c i)
    have hc_dist : ‖fV ⟨r, hr⟩ - fC c‖ =
        ∑ i : Fin d, sgn u i * (fC c i - fV ⟨r, hr⟩ i) := by
      rw [norm_sub_l1Space]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hle : fV ⟨r, hr⟩ i ≤ fC c i
      · simp [sgn, u, hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      · simp [sgn, u, hle, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hle))]
    have hext_dist : ∑ i : Fin d, sgn u i * (fC (cExt u) i - fV ⟨r, hr⟩ i) ≤
        ‖fV ⟨r, hr⟩ - fC (cExt u)‖ := by
      rw [norm_sub_l1Space]; refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hu : u i
      · simp only [sgn, hu, ↓reduceIte]; rw [one_mul, abs_sub_comm]; exact le_abs_self _
      · simp only [sgn, hu, Bool.false_eq_true, ↓reduceIte]; rw [neg_one_mul, neg_sub]
        exact le_abs_self _
    have hscore_le : ∑ i : Fin d, sgn u i * (fC c i - fV ⟨r, hr⟩ i) ≤
        ∑ i : Fin d, sgn u i * (fC (cExt u) i - fV ⟨r, hr⟩ i) := by
      have hm := hcExt u c (Finset.mem_univ c)
      simp only [score, mul_sub, Finset.sum_sub_distrib] at hm ⊢; linarith
    have hlt_pref := hf ⟨r, hr⟩ (cExt u) c (hlast (cExt u) (hne u)); linarith
  calc (lastRankedCandidates R).card ≤ E.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
    _ = 2 ^ d := by simp [Fintype.card_bool, Fintype.card_fin]

/-- Voter-indexed $\ell_1$ upper bound: at most $2^d$ candidates are ranked last by some voter. -/
theorem card_voterLastRankedCandidates_l1_le {d : ℕ} {V C : Type*}
    [Fintype V] [Fintype C] (P : V → StrictRanking C)
    (hP : IsVoterEuclidean (L1Space d) P) :
    (voterLastRankedCandidates P).card ≤ 2 ^ d := by
  classical
  have hR := (isVoterEuclidean_iff_isEuclideanProfile_image P).mp hP
  have hsub : voterLastRankedCandidates P ⊆ lastRankedCandidates (Finset.univ.image P) := by
    intro c hc; rw [mem_voterLastRankedCandidates_iff] at hc; rcases hc with ⟨v, hv⟩
    exact (mem_lastRankedCandidates_iff _ c).mpr
      ⟨P v, Finset.mem_image_of_mem P (Finset.mem_univ v), hv⟩
  exact (Finset.card_le_card hsub).trans (card_lastRankedCandidates_l1_le _ hR)

private lemma lInf_tight_eps_bounds {d : ℕ} (hd : 1 ≤ d) (c : Fin d × Bool) :
    0 < (((2 * c.1.1 + if c.2 then 1 else 0 : ℕ) + 1 : ℕ) : ℝ) / (8 * d + 8 : ℝ) ∧
      (((2 * c.1.1 + if c.2 then 1 else 0 : ℕ) + 1 : ℕ) : ℝ) / (8 * d + 8 : ℝ) < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  have hden : (0 : ℝ) < 8 * d + 8 := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num)]
  have hc1 : c.1.1 + 1 ≤ d := c.1.isLt
  have hb : (if c.2 then 1 else 0) ≤ 1 := by cases c.2 <;> simp
  have hnum_r : (((2 * c.1.1 + if c.2 then 1 else 0 : ℕ) + 1 : ℕ) : ℝ) ≤ 2 * d := by
    exact_mod_cast (by omega : 2 * c.1.1 + (if c.2 then 1 else 0) + 1 ≤ 2 * d)
  linarith

private lemma lInf_tight_eps_inj {d : ℕ} :
    Function.Injective (fun c : Fin d × Bool ↦
      (((2 * c.1.1 + if c.2 then 1 else 0 : ℕ) + 1 : ℕ) : ℝ) / (8 * d + 8 : ℝ)) := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hden : (8 * d + 8 : ℝ) ≠ 0 := by positivity
  have hnat : ((2 * i₁.1 + if b₁ then 1 else 0 : ℕ) + 1 : ℕ) =
      ((2 * i₂.1 + if b₂ then 1 else 0 : ℕ) + 1 : ℕ) := by
    exact_mod_cast ((div_left_inj₀ hden).mp h)
  cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hnat
  · simp [Fin.ext (by omega : i₁.1 = i₂.1)]
  · omega
  · omega
  · simp [Fin.ext (by omega : i₁.1 = i₂.1)]

private lemma lInf_norm_single_sub_single_ne {d : ℕ} [NeZero d] (i j : Fin d) (hij : i ≠ j)
    (s a : ℝ) (hs : |s| = 1) (ha : 1 ≤ |a|) :
    ‖(PiLp.single ⊤ i s : LInfSpace d) - PiLp.single ⊤ j a‖ = |a| := by
  rw [norm_sub_lInfSpace]
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
  · simp only [PiLp.single_apply]
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) hij
    · subst hki; simp only [hij, ↓reduceIte, sub_zero, hs]; exact le_trans (by norm_num) ha
    · subst hkj; simp only [hij.symm, ↓reduceIte, zero_sub, abs_neg]; exact le_rfl
    · simp only [hki, hkj, ↓reduceIte, sub_zero, abs_zero]; exact le_trans (by norm_num) ha
  · have hj := Finset.le_sup' (fun k : Fin d ↦ |(PiLp.single ⊤ i s : LInfSpace d) k -
        (PiLp.single ⊤ j a : LInfSpace d) k|) (Finset.mem_univ j)
    simpa only [PiLp.sub_apply, PiLp.single_apply, hij.symm, ↓reduceIte, zero_sub, abs_neg] using hj

/-- Tightness of the $2d$ upper bound for $\ell_\infty$-Euclidean profiles in $\mathbb{R}^d$ for
all $d \ge 1$. -/
theorem exists_isEuclideanProfile_lInf_card_lastRanked_eq {d : ℕ} (hd : 1 ≤ d) :
    ∃ (R : Finset (StrictRanking (Fin d × Bool))),
      IsEuclideanProfile (LInfSpace d) R ∧ (lastRankedCandidates R).card = 2 * d := by
  classical
  have : NeZero d := ⟨by omega⟩
  let eps : Fin d × Bool → ℝ := fun c ↦
    (((2 * c.1.1 + if c.2 then 1 else 0 : ℕ) + 1 : ℕ) : ℝ) / (8 * d + 8 : ℝ)
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let f : Fin d × Bool → LInfSpace d := fun c ↦ PiLp.single ⊤ c.1 (sgn c.2 * (1 + eps c))
  let w : Fin d × Bool → LInfSpace d := fun c ↦ PiLp.single ⊤ c.1 (sgn (!c.2))
  have hsgn_abs : ∀ b : Bool, |sgn b| = 1 := fun b ↦ by cases b <;> norm_num [sgn]
  have hsgn_neg : ∀ b : Bool, sgn (!b) = -sgn b := fun b ↦ by cases b <;> norm_num [sgn]
  have hdist : ∀ (i : Fin d) (b : Bool) (j : Fin d) (b' : Bool),
      ‖w (i, b) - f (j, b')‖ = if j = i then (if b' = b then 2 + eps (i, b) else eps (i, !b))
        else 1 + eps (j, b') := by
    intro i b j b'; by_cases hji : j = i
    · subst hji; simp only [w, f, ↓reduceIte]
      have hsub : (PiLp.single ⊤ j (sgn (!b)) : LInfSpace d) -
          PiLp.single ⊤ j (sgn b' * (1 + eps (j, b'))) =
          PiLp.single ⊤ j (sgn (!b) - sgn b' * (1 + eps (j, b'))) := (PiLp.single_sub ⊤ j).symm
      rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
      have heps0 := (lInf_tight_eps_bounds hd (j, b')).1
      by_cases hbb' : b = b'
      · subst hbb'; simp only [↓reduceIte, hsgn_neg]
        have hval : -sgn b - sgn b * (1 + eps (j, b)) = -(sgn b * (2 + eps (j, b))) := by ring
        rw [hval, abs_neg, abs_mul, hsgn_abs, one_mul, abs_of_pos (by linarith)]
      · have hnot : b' = !b := by cases b <;> cases b' <;> simp at hbb' ⊢
        subst hnot; simp only [Ne.symm hbb', ↓reduceIte]
        have hval : sgn (!b) - sgn (!b) * (1 + eps (j, !b)) = -(sgn (!b) * eps (j, !b)) := by ring
        rw [hval, abs_neg, abs_mul, hsgn_abs, one_mul, abs_of_pos heps0]
    · simp only [w, f, hji, ↓reduceIte]
      have heps0 := (lInf_tight_eps_bounds hd (j, b')).1
      have ha1 : 1 ≤ |sgn b' * (1 + eps (j, b'))| := by
        rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (by linarith)]; linarith
      rw [lInf_norm_single_sub_single_ne i j (Ne.symm hji) _ _ (hsgn_abs _) ha1,
        abs_mul, hsgn_abs, one_mul, abs_of_pos (by linarith)]
  have hinj : ∀ c : Fin d × Bool, Function.Injective (fun c' ↦ ‖w c - f c'‖) := by
    rintro ⟨i, b⟩ ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq; dsimp only at heq
    rw [hdist i b j₁ b₁, hdist i b j₂ b₂] at heq
    have ⟨hp1, hl1⟩ := lInf_tight_eps_bounds hd (i, !b)
    have ⟨hp2, hl2⟩ := lInf_tight_eps_bounds hd (i, b)
    have ⟨hpj1, hlj1⟩ := lInf_tight_eps_bounds hd (j₁, b₁)
    have ⟨hpj2, hlj2⟩ := lInf_tight_eps_bounds hd (j₂, b₂)
    by_cases hj1 : j₁ = i <;> by_cases hj2 : j₂ = i <;> simp only [hj1, hj2, ↓reduceIte] at heq
    · subst hj1 hj2
      by_cases hb1 : b₁ = b <;> by_cases hb2 : b₂ = b <;> simp only [hb1, hb2, ↓reduceIte] at heq
      · subst hb1 hb2; rfl
      · exfalso; linarith
      · exfalso; linarith
      · cases b <;> cases b₁ <;> cases b₂ <;> simp at hb1 hb2 ⊢
    · subst hj1; by_cases hb1 : b₁ = b <;> simp only [hb1, ↓reduceIte] at heq <;> exfalso <;>
        linarith
    · subst hj2; by_cases hb2 : b₂ = b <;> simp only [hb2, ↓reduceIte] at heq <;> exfalso <;>
        linarith
    · exact lInf_tight_eps_inj (by linarith : eps (j₁, b₁) = eps (j₂, b₂))
  let r : Fin d × Bool → StrictRanking (Fin d × Bool) := fun c ↦ rankingOfDist f (w c) (hinj c)
  refine ⟨Finset.univ.image r, ?_, ?_⟩
  · rw [isEuclideanProfile_iff_exists_isCandidateRep]; refine ⟨f, fun r' hr' ↦ ?_⟩
    rcases Finset.mem_image.mp hr' with ⟨c, _, rfl⟩
    exact ⟨w c, mem_rankingArea_rankingOfDist f (w c) (hinj c)⟩
  · have hlast_all : lastRankedCandidates (Finset.univ.image r) = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]; rintro ⟨i, b⟩; rw [mem_lastRankedCandidates_iff]
      refine ⟨r (i, b), Finset.mem_image_of_mem r (Finset.mem_univ _), fun ⟨j, b'⟩ hne ↦ ?_⟩
      rw [prefers_rankingOfDist_iff, hdist i b j b', hdist i b i b]; simp only [↓reduceIte]
      have hl1 := (lInf_tight_eps_bounds hd (i, !b)).2
      have hlj := (lInf_tight_eps_bounds hd (j, b')).2
      have hp0 := (lInf_tight_eps_bounds hd (i, b)).1
      by_cases hji : j = i
      · subst hji; have hbb' : b' ≠ b := fun hb' ↦ hne (by subst hb'; rfl)
        simp only [↓reduceIte, hbb']; linarith
      · simp only [hji, ↓reduceIte]; linarith
    rw [hlast_all, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

private lemma sum_half_pow_lt_one (d : ℕ) :
    ∑ i : Fin d, (1 / 2 : ℝ) ^ (i.1 + 1) < 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
    have hshift : ∑ i : Fin d, (1 / 2 : ℝ) ^ (i.1 + 1 + 1) =
        (1 / 2 : ℝ) * ∑ i : Fin d, (1 / 2 : ℝ) ^ (i.1 + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' _ _
    linarith

private lemma binary_half_pow_sum_inj :
    ∀ {d : ℕ} {p q : Fin d → Bool},
      (∑ i : Fin d, if p i then (1 / 2 : ℝ) ^ i.1 else 0) =
        (∑ i : Fin d, if q i then (1 / 2 : ℝ) ^ i.1 else 0) → p = q
  | 0, p, q, _ => funext fun i ↦ Fin.elim0 i
  | d + 1, p, q, h => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, Fin.val_succ] at h
    have htail_le : ∀ r : Fin d → Bool,
        (∑ i : Fin d, if r i then (1 / 2 : ℝ) ^ (i.1 + 1) else 0) < 1 := fun r ↦ by
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) (sum_half_pow_lt_one d)
      split_ifs <;> [exact le_rfl; positivity]
    have htail_nn : ∀ r : Fin d → Bool,
        0 ≤ ∑ i : Fin d, if r i then (1 / 2 : ℝ) ^ (i.1 + 1) else 0 := fun r ↦
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
    have h0 : p 0 = q 0 := by
      by_cases hp : p 0 <;> by_cases hq : q 0
      · rw [hp, hq]
      · simp only [hp, ↓reduceIte, hq, Bool.false_eq_true] at h
        linarith [htail_nn (fun i ↦ p i.succ), htail_le (fun i ↦ q i.succ)]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, hq] at h
        linarith [htail_nn (fun i ↦ q i.succ), htail_le (fun i ↦ p i.succ)]
      · simp only [hp, hq]
    have htail_eq :
        (∑ i : Fin d, if p i.succ then (1 / 2 : ℝ) ^ i.1 else 0) =
          ∑ i : Fin d, if q i.succ then (1 / 2 : ℝ) ^ i.1 else 0 := by
      have hsub :
          (∑ i : Fin d, if p i.succ then (1 / 2 : ℝ) ^ (i.1 + 1) else 0) =
            ∑ i : Fin d, if q i.succ then (1 / 2 : ℝ) ^ (i.1 + 1) else 0 := by
        rw [h0] at h; linarith
      have hmul : ∀ r : Fin d → Bool,
          (∑ i : Fin d, if r i then (1 / 2 : ℝ) ^ (i.1 + 1) else 0) =
            (1 / 2 : ℝ) * ∑ i : Fin d, if r i then (1 / 2 : ℝ) ^ i.1 else 0 := fun r ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> [exact pow_succ' _ _; exact (mul_zero _).symm]
      rw [hmul (fun i ↦ p i.succ), hmul (fun i ↦ q i.succ)] at hsub; linarith
    exact funext (Fin.cases h0 (fun j ↦ congrFun (binary_half_pow_sum_inj htail_eq) j))

/-- Tightness of the $2^d$ upper bound for $\ell_1$-Euclidean profiles in $\mathbb{R}^d$ for all
$d \ge 0$. -/
theorem exists_isEuclideanProfile_l1_card_lastRanked_eq (d : ℕ) :
    ∃ (R : Finset (StrictRanking (Fin d → Bool))),
      IsEuclideanProfile (L1Space d) R ∧ (lastRankedCandidates R).card = 2 ^ d := by
  classical
  let f : (Fin d → Bool) → L1Space d := fun u ↦ WithLp.toLp 1 (fun i ↦ if u i then (1 : ℝ) else -1)
  let v : (Fin d → Bool) → L1Space d := fun u ↦
    WithLp.toLp 1 (fun i ↦ (if u i then (-1 : ℝ) else 1) * (1 / 2 : ℝ) ^ (i.1 + 1))
  have hdist : ∀ u u' : Fin d → Bool,
      ‖v u - f u'‖ = (∑ i : Fin d, (1 - (1 / 2 : ℝ) ^ (i.1 + 1))) +
          ∑ i : Fin d, if decide (u' i = u i) then (1 / 2 : ℝ) ^ i.1 else 0 := by
    intro u u'; rw [norm_sub_l1Space, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ (i.1 + 1) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (i.1 + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have htwo : 2 * (1 / 2 : ℝ) ^ (i.1 + 1) = (1 / 2 : ℝ) ^ i.1 := by rw [pow_succ']; ring
    simp only [v, f]
    cases hu : u i <;> cases hu' : u' i <;> simp only [↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, decide_true, decide_false, one_mul, neg_one_mul]
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hinj : ∀ u : Fin d → Bool, Function.Injective (fun u' ↦ ‖v u - f u'‖) := by
    intro u u₁ u₂ heq; dsimp only at heq; rw [hdist u u₁, hdist u u₂] at heq
    have hdec := binary_half_pow_sum_inj (by linarith :
      (∑ i : Fin d, if decide (u₁ i = u i) then (1 / 2 : ℝ) ^ i.1 else 0) =
        ∑ i : Fin d, if decide (u₂ i = u i) then (1 / 2 : ℝ) ^ i.1 else 0)
    funext i; have hi := congrFun hdec i
    cases h1 : u₁ i <;> cases h2 : u₂ i <;> cases hu : u i <;> simp [h1, h2, hu] at hi ⊢
  let r : (Fin d → Bool) → StrictRanking (Fin d → Bool) := fun u ↦ rankingOfDist f (v u) (hinj u)
  let R : Finset (StrictRanking (Fin d → Bool)) := Finset.univ.image r
  refine ⟨R, ?_, ?_⟩
  · rw [isEuclideanProfile_iff_exists_isCandidateRep]; refine ⟨f, fun r' hr' ↦ ?_⟩
    rcases Finset.mem_image.mp hr' with ⟨u, _, rfl⟩
    exact ⟨v u, mem_rankingArea_rankingOfDist f (v u) (hinj u)⟩
  · have hlast_all : lastRankedCandidates R = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]; intro u; rw [mem_lastRankedCandidates_iff]
      refine ⟨r u, Finset.mem_image_of_mem r (Finset.mem_univ u), fun u' hne ↦ ?_⟩
      rw [prefers_rankingOfDist_iff, hdist u u', hdist u u]
      have hne_coord : ∃ i : Fin d, u' i ≠ u i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne_coord
      have hlt_sum :
          (∑ i : Fin d, if decide (u' i = u i) then (1 / 2 : ℝ) ^ i.1 else 0) <
            ∑ i : Fin d, if decide (u i = u i) then (1 / 2 : ℝ) ^ i.1 else 0 := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · by_cases h : u' i = u i <;> simp [h]
        · simp [hi₀]
      linarith
    rw [hlast_all, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma two_mul_lt_two_pow {d : ℕ} (hd : 3 ≤ d) : 2 * d < 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ']; omega

/-- For every dimension `d ≥ 3`, there exists a profile on `Fin d → Bool` that is
$\ell_1$-Euclidean in $\mathbb{R}^d$ but not $\ell_\infty$-Euclidean in $\mathbb{R}^d$. -/
theorem exists_l1_not_lInf_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ (R : Finset (StrictRanking (Fin d → Bool))),
      IsEuclideanProfile (L1Space d) R ∧ ¬ IsEuclideanProfile (LInfSpace d) R := by
  obtain ⟨R, hL1, hcard⟩ := exists_isEuclideanProfile_l1_card_lastRanked_eq d
  refine ⟨R, hL1, fun hLInf ↦ ?_⟩
  have hle := card_lastRankedCandidates_lInf_le (by omega) R hLInf
  have hlt := two_mul_lt_two_pow hd
  omega

end Papers.arxiv_2202_03185
