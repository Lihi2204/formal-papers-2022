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

public import Papers.arxiv_2202_03185.NormComparison

/-!
# Maximum Size of $\ell_1$-Euclidean Profiles on Four Candidates

Formalization of Section 5.1 (, lines 947–1217) of `arXiv:2202.03185v2`
under standard Lean axioms:
* Upper bound of 19 distinct strict rankings for any $\ell_1$- (and $\ell_\infty$-)Euclidean profile
  on 4 candidates, proved algebraically in `PlaneLInf` via generic perturbation, coordinate sorting,
  and explicit exclusion of unreachable rankings.
* Explicit 19-ranking profile $\mathcal{P}^*_0$ (`profileP0`) and its $\ell_1$-Euclidean realization
  (`isEuclideanProfile_planeL1_profileP0`).
* Exact maximum cardinality theorem (`isGreatest_card_isEuclideanProfile_planeL1_fin4`) and its
  $\ell_\infty$ counterpart (`isGreatest_card_isEuclideanProfile_planeLInf_fin4`).

## Main declarations

- `Papers.arxiv_2202_03185.card_le_nineteen_planeLInf_fin4`,
  `Papers.arxiv_2202_03185.card_le_nineteen_planeL1_fin4`,
  `Papers.arxiv_2202_03185.card_le_nineteen_of_isEuclideanProfile_planeLInf`,
  `Papers.arxiv_2202_03185.card_le_nineteen_of_isEuclideanProfile_planeL1`
- `Papers.arxiv_2202_03185.profileP0Tuple`,
  `Papers.arxiv_2202_03185.profileP0Tuple_injective`,
  `Papers.arxiv_2202_03185.profileP0Rank`,
  `Papers.arxiv_2202_03185.profileP0Rank_injective`,
  `Papers.arxiv_2202_03185.profileP0`,
  `Papers.arxiv_2202_03185.mem_profileP0_iff`,
  `Papers.arxiv_2202_03185.card_profileP0`,
  `Papers.arxiv_2202_03185.isEuclideanProfile_planeL1_profileP0`
- `Papers.arxiv_2202_03185.isGreatest_card_isEuclideanProfile_planeL1_fin4`,
  `Papers.arxiv_2202_03185.isGreatest_card_isEuclideanProfile_planeLInf_fin4`

## Source correspondence

- `main.tex` (, lines 947–1217):
  - : `card_le_nineteen_of_isEuclideanProfile_planeL1`,
    `card_le_nineteen_planeL1_fin4`.
  - : `profileP0Tuple`, `profileP0`, `card_profileP0`,
    `isEuclideanProfile_planeL1_profileP0`.
  - : `isGreatest_card_isEuclideanProfile_planeL1_fin4`,
    `isGreatest_card_isEuclideanProfile_planeLInf_fin4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_03185

/-! ### Generic Perturbation and Coordinate Normalization in `PlaneLInf` -/

private lemma abs_sub_lt_max_abs_of_lt {a x b y : ℝ} (ha : a < x) (hb : x < b) :
    |y - x| < max |y - a| |y - b| := by
  rcases le_total y x with hy | hy
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonpos (sub_nonpos.mpr (hy.trans hb.le))]
    linarith
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr (ha.le.trans hy))]
    linarith

private noncomputable def posLinBound (a b : ℝ) : ℝ :=
  if a = 0 then 1 else |a| / (2 * |b|)

private lemma posLinBound_pos {a b : ℝ} (hb : b ≠ 0) : 0 < posLinBound a b := by
  unfold posLinBound; split_ifs with ha
  · norm_num
  · exact div_pos (abs_pos.mpr ha) (mul_pos (by norm_num) (abs_pos.mpr hb))

private lemma add_mul_ne_zero_of_lt_posLinBound {a b t : ℝ} (hb : b ≠ 0) (ht0 : 0 < t)
    (ht : t < posLinBound a b) : a + b * t ≠ 0 := by
  unfold posLinBound at ht; split_ifs at ht with ha
  · subst ha; rw [zero_add]; exact mul_ne_zero hb ht0.ne'
  · intro heq
    have h1 : |a| = |b| * |t| := by
      have : a = -(b * t) := by linarith
      rw [this, abs_neg, abs_mul]
    have h2 : |b| * |t| < |a| / 2 := by
      rw [abs_of_pos ht0]
      have hmul := mul_lt_mul_of_pos_left ht (abs_pos.mpr hb)
      have hcancel : |b| * (|a| / (2 * |b|)) = |a| / 2 := by
        have hb0 : |b| ≠ 0 := abs_ne_zero.mpr hb
        field_simp
      linarith
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    linarith

private lemma perturb_g0_diff (i j : Fin 4) (hij : i ≠ j) :
    1 ≤ |(2 ^ j.1 : ℝ) - (2 ^ i.1 : ℝ)| ∧ |(2 ^ j.1 : ℝ) - (2 ^ i.1 : ℝ)| ≤ 7 := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals norm_num

private lemma perturb_g1_diff (i j : Fin 4) (hij : i ≠ j) :
    32 ≤ |(32 * 2 ^ j.1 : ℝ) - (32 * 2 ^ i.1 : ℝ)| := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals norm_num

private lemma perturb_coeff_uv_ne_zero {i₁ i₂ j₁ j₂ : Fin 4} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    ((2 ^ i₂.1 : ℝ) - 2 ^ i₁.1) - sg * ((32 * 2 ^ j₂.1 : ℝ) - 32 * 2 ^ j₁.1) ≠ 0 := by
  intro heq
  have h1 := (perturb_g0_diff i₁ i₂ hi).2
  have h2 := perturb_g1_diff j₁ j₂ hj
  have habs_eq : |(2 ^ i₂.1 : ℝ) - 2 ^ i₁.1| = |(32 * 2 ^ j₂.1 : ℝ) - 32 * 2 ^ j₁.1| := by
    have hsub : (2 ^ i₂.1 : ℝ) - 2 ^ i₁.1 = sg * ((32 * 2 ^ j₂.1 : ℝ) - 32 * 2 ^ j₁.1) := by
      linarith
    rw [hsub, abs_mul]; rcases hsg with rfl | rfl <;> simp
  linarith

private noncomputable def perturbCoordBound (c g : Fin 4 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun q : Fin 4 × Fin 4 ↦
    if q.1 = q.2 then 1 else posLinBound (c q.1 - c q.2) (g q.1 - g q.2)

private lemma perturbCoordBound_pos {c g : Fin 4 → ℝ} (hg : ∀ i j : Fin 4, i ≠ j → g i - g j ≠ 0) :
    0 < perturbCoordBound c g := by
  refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ ?_
  split_ifs with hq
  · norm_num
  · exact posLinBound_pos (hg q.1 q.2 hq)

private lemma injective_add_mul_of_lt_perturbCoordBound {c g : Fin 4 → ℝ}
    (hg : ∀ i j : Fin 4, i ≠ j → g i - g j ≠ 0) {t : ℝ} (ht0 : 0 < t)
    (ht : t < perturbCoordBound c g) : Function.Injective (fun i ↦ c i + t * g i) := by
  intro i j hij; by_contra hne
  have hle := Finset.inf'_le (fun q : Fin 4 × Fin 4 ↦
    if q.1 = q.2 then 1 else posLinBound (c q.1 - c q.2) (g q.1 - g q.2)) (Finset.mem_univ (i, j))
  simp only [hne, ↓reduceIte] at hle
  have hzero : (c i - c j) + (g i - g j) * t = 0 := by dsimp only at hij; linarith
  exact add_mul_ne_zero_of_lt_posLinBound (hg i j hne) ht0 (lt_of_lt_of_le ht hle) hzero

private lemma perturb_exists_generic (R : Finset (StrictRanking (Fin 4))) (hRne : R.Nonempty)
    (hR : IsEuclideanProfile PlaneLInf R) :
    ∃ f : Fin 4 → PlaneLInf,
      IsCandidateRep PlaneLInf R f ∧
      Function.Injective (fun i ↦ f i 0) ∧
      Function.Injective (fun i ↦ f i 1) ∧
      ∀ i₁ i₂ j₁ j₂ : Fin 4, i₁ ≠ i₂ → j₁ ≠ j₂ → |f i₂ 0 - f i₁ 0| ≠ |f j₂ 1 - f j₁ 1| := by
  classical
  rw [isEuclideanProfile_iff_exists_isCandidateRep] at hR
  obtain ⟨f, hf⟩ := hR
  have : Nonempty R := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
  choose p hp_area using fun r : R ↦ hf r.1 r.2
  let g0 : Fin 4 → ℝ := fun i ↦ (2 ^ i.1 : ℝ)
  let g1 : Fin 4 → ℝ := fun i ↦ (32 * 2 ^ i.1 : ℝ)
  have hg0_ne : ∀ i j : Fin 4, i ≠ j → g0 i - g0 j ≠ 0 := fun i j hij hz ↦ by
    have h1 := (perturb_g0_diff j i (Ne.symm hij)).1; rw [hz, abs_zero] at h1; linarith
  have hg1_ne : ∀ i j : Fin 4, i ≠ j → g1 i - g1 j ≠ 0 := fun i j hij hz ↦ by
    have h1 := perturb_g1_diff j i (Ne.symm hij); rw [hz, abs_zero] at h1; linarith
  let gap : R × Fin 4 × Fin 4 → ℝ := fun x ↦
    if x.1.1.prefers x.2.1 x.2.2 then ‖p x.1 - f x.2.2‖ - ‖p x.1 - f x.2.1‖ else 1
  let eps : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
  have heps_pos : 0 < eps := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ by
    dsimp only [gap]; split_ifs with hpref
    · exact sub_pos.mpr (hp_area x.1 x.2.1 x.2.2 hpref)
    · norm_num
  let boundU : ℝ := perturbCoordBound (fun i ↦ f i 0) g0
  let boundV : ℝ := perturbCoordBound (fun i ↦ f i 1) g1
  have hboundU_pos : 0 < boundU := perturbCoordBound_pos hg0_ne
  have hboundV_pos : 0 < boundV := perturbCoordBound_pos hg1_ne
  let buv : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool → ℝ := fun q ↦
    let sg : ℝ := if q.2.2.2.2 then 1 else -1
    if q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2.1 then 1
    else posLinBound ((f q.2.1 0 - f q.1 0) - sg * (f q.2.2.2.1 1 - f q.2.2.1 1))
      ((g0 q.2.1 - g0 q.1) - sg * (g1 q.2.2.2.1 - g1 q.2.2.1))
  let boundUV : ℝ := Finset.univ.inf' Finset.univ_nonempty buv
  have hboundUV_pos : 0 < boundUV := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ by
    dsimp only [buv]; by_cases hq : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2.1
    · simp only [hq, ↓reduceIte]; norm_num
    · simp only [hq, ↓reduceIte]; push Not at hq
      refine posLinBound_pos (perturb_coeff_uv_ne_zero hq.1 hq.2 _ (by cases q.2.2.2.2 <;> simp))
  let t : ℝ := min (eps / 1000) (min boundU (min boundV boundUV)) / 2
  have ht_pos : 0 < t := by positivity
  have ht_boundUV : t < boundUV := lt_of_lt_of_le (half_lt_self (by positivity))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let f' : Fin 4 → PlaneLInf := fun i ↦ planeLInfPt (f i 0 + t * g0 i) (f i 1 + t * g1 i)
  refine ⟨f', fun r hr ↦ ?_, ?_, ?_, fun i₁ i₂ j₁ j₂ hi hj heq ↦ ?_⟩
  · refine ⟨p ⟨r, hr⟩, fun c₁ c₂ hpref ↦ ?_⟩
    have hshift : ∀ c : Fin 4, ‖f' c - f c‖ ≤ 256 * t := fun c ↦ by
      rw [norm_sub_planeLInf]
      simp only [f', planeLInfPt_zero, planeLInfPt_one, add_sub_cancel_left]
      have hg0_le : g0 c ≤ 256 := by fin_cases c <;> norm_num [g0]
      have hg1_le : g1 c ≤ 256 := by fin_cases c <;> norm_num [g1]
      refine max_le ?_ ?_
      · rw [abs_of_nonneg (mul_nonneg ht_pos.le (by positivity))]; nlinarith
      · rw [abs_of_nonneg (mul_nonneg ht_pos.le (by positivity))]; nlinarith
    have h1 : ‖p ⟨r, hr⟩ - f' c₁‖ ≤ ‖p ⟨r, hr⟩ - f c₁‖ + 256 * t := by
      have htri : ‖p ⟨r, hr⟩ - f' c₁‖ ≤ ‖p ⟨r, hr⟩ - f c₁‖ + ‖f c₁ - f' c₁‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (p ⟨r, hr⟩ - f c₁) (f c₁ - f' c₁)
      rw [norm_sub_rev (f c₁) (f' c₁)] at htri; linarith [hshift c₁]
    have h2 : ‖p ⟨r, hr⟩ - f c₂‖ ≤ ‖p ⟨r, hr⟩ - f' c₂‖ + 256 * t := by
      have htri : ‖p ⟨r, hr⟩ - f c₂‖ ≤ ‖p ⟨r, hr⟩ - f' c₂‖ + ‖f' c₂ - f c₂‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (p ⟨r, hr⟩ - f' c₂) (f' c₂ - f c₂)
      linarith [hshift c₂]
    have ht_eps : t < eps / 1000 := lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_left _ _)
    have hgap_le : eps ≤ ‖p ⟨r, hr⟩ - f c₂‖ - ‖p ⟨r, hr⟩ - f c₁‖ := by
      have hle := Finset.inf'_le gap (Finset.mem_univ (⟨r, hr⟩, c₁, c₂))
      simpa only [gap, hpref, ↓reduceIte] using hle
    linarith
  · simpa only [f', planeLInfPt_zero] using injective_add_mul_of_lt_perturbCoordBound hg0_ne ht_pos
      (lt_of_lt_of_le (half_lt_self (by positivity)) ((min_le_right _ _).trans (min_le_left _ _)))
  · simpa only [f', planeLInfPt_one] using injective_add_mul_of_lt_perturbCoordBound hg1_ne ht_pos
      (lt_of_lt_of_le (half_lt_self (by positivity))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  · simp only [f', planeLInfPt_zero, planeLInfPt_one] at heq
    rcases abs_eq_abs.mp heq with hcase | hcase
    · have hle := Finset.inf'_le buv (Finset.mem_univ (i₁, i₂, j₁, j₂, true))
      simp only [buv, hi, hj, or_self, ↓reduceIte] at hle
      exact add_mul_ne_zero_of_lt_posLinBound (perturb_coeff_uv_ne_zero hi hj 1 (Or.inl rfl))
        ht_pos (lt_of_lt_of_le ht_boundUV hle) (by linarith)
    · have hle := Finset.inf'_le buv (Finset.mem_univ (i₁, i₂, j₁, j₂, false))
      simp only [buv, hi, hj, or_self, ↓reduceIte, Bool.false_eq_true] at hle
      exact add_mul_ne_zero_of_lt_posLinBound (perturb_coeff_uv_ne_zero hi hj (-1) (Or.inr rfl))
        ht_pos (lt_of_lt_of_le ht_boundUV hle) (by linarith)

private lemma exists_sort_equiv_fin4 (u : Fin 4 → ℝ) (hu : Function.Injective u) :
    ∃ e : Fin 4 ≃ Fin 4, StrictMono (u ∘ e.symm) := by
  classical
  let S : Fin 4 → Finset (Fin 4) := fun i ↦ Finset.univ.filter fun j ↦ u j < u i
  let rank : Fin 4 → Fin 4 := fun i ↦ ⟨(S i).card, by
    refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ ?_)
    have hi : i ∈ S i := h.symm ▸ Finset.mem_univ i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl] at hi⟩
  have hmono : ∀ {i₁ i₂ : Fin 4}, u i₁ < u i₂ → rank i₁ < rank i₂ := fun {i₁ i₂} hlt ↦ by
    change (S i₁).card < (S i₂).card
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj ↦ ?_).mpr ⟨i₁, ?_, ?_⟩)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hlt
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact lt_irrefl _
  have hinj : Function.Injective rank := fun i₁ i₂ heq ↦ by
    by_contra hne
    rcases lt_trichotomy (u i₁) (u i₂) with hlt | huet | hgt
    · exact (hmono hlt).ne heq
    · exact hne (hu huet)
    · exact (hmono hgt).ne heq.symm
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective rank ((Finite.injective_iff_bijective).mp hinj)
  refine ⟨e, fun k₁ k₂ hlt ↦ ?_⟩
  change u (e.symm k₁) < u (e.symm k₂)
  rcases lt_trichotomy (u (e.symm k₁)) (u (e.symm k₂)) with h12 | heq | h21
  · exact h12
  · exact absurd (congrArg e (hu heq)) (by simp [hlt.ne])
  · have hr := hmono h21
    change e (e.symm k₂) < e (e.symm k₁) at hr
    rw [e.apply_symm_apply, e.apply_symm_apply] at hr
    exact absurd (lt_trans hlt hr) (lt_irrefl _)

/-! ### Case 1: Interior Candidate Cannot Be Ranked Last -/

private lemma not_isRankedLast_of_interior (R : Finset (StrictRanking (Fin 4)))
    (f : Fin 4 → PlaneLInf) (hf : IsCandidateRep PlaneLInf R f)
    (c0 a1 a2 b1 b2 : Fin 4) (ha1 : a1 ≠ c0) (ha2 : a2 ≠ c0) (hb1 : b1 ≠ c0) (hb2 : b2 ≠ c0)
    (hu : f a1 0 < f c0 0 ∧ f c0 0 < f a2 0) (hv : f b1 1 < f c0 1 ∧ f c0 1 < f b2 1) :
    ∀ r ∈ R, ¬ r.IsRankedLast c0 := by
  intro r hr hlast
  obtain ⟨p, hp⟩ := hf r hr
  have h1 := abs_sub_lt_max_abs_of_lt (y := p 0) hu.1 hu.2
  have h2 := abs_sub_lt_max_abs_of_lt (y := p 1) hv.1 hv.2
  have hda1 : ‖p - f a1‖ < ‖p - f c0‖ := hp a1 c0 (hlast a1 ha1)
  have hda2 : ‖p - f a2‖ < ‖p - f c0‖ := hp a2 c0 (hlast a2 ha2)
  have hdb1 : ‖p - f b1‖ < ‖p - f c0‖ := hp b1 c0 (hlast b1 hb1)
  have hdb2 : ‖p - f b2‖ < ‖p - f c0‖ := hp b2 c0 (hlast b2 hb2)
  rw [norm_sub_planeLInf] at hda1 hda2 hdb1 hdb2
  have hc0 : max |p 0 - f c0 0| |p 1 - f c0 1| < ‖p - f c0‖ :=
    max_lt (h1.trans (max_lt ((le_max_left _ _).trans_lt hda1) ((le_max_left _ _).trans_lt hda2)))
      (h2.trans (max_lt ((le_max_right _ _).trans_lt hdb1) ((le_max_right _ _).trans_lt hdb2)))
  rw [← norm_sub_planeLInf] at hc0; exact lt_irrefl _ hc0

private def lastThreeTuple : Fin 6 → (Fin 4 → Fin 4)
  | 0 => ![0, 1, 2, 3] | 1 => ![0, 2, 1, 3] | 2 => ![1, 0, 2, 3]
  | 3 => ![1, 2, 0, 3] | 4 => ![2, 0, 1, 3] | 5 => ![2, 1, 0, 3]

private lemma lastThreeTuple_inj (k : Fin 6) : Function.Injective (lastThreeTuple k) := by
  fin_cases k <;> decide

private lemma lastThreeTuple_outer_inj : Function.Injective lastThreeTuple := by
  let sig : Fin 6 → Fin 4 × Fin 4 := fun k ↦ (lastThreeTuple k 0, lastThreeTuple k 1)
  have hsig : Function.Injective sig := by decide
  intro k₁ k₂ h; exact hsig (by simp only [sig, h])

private lemma card_le_eighteen_of_not_isRankedLast (R : Finset (StrictRanking (Fin 4)))
    (c0 : Fin 4) (hno : ∀ r ∈ R, ¬ r.IsRankedLast c0) : R.card ≤ 18 := by
  classical
  let σ : Fin 4 ≃ Fin 4 := Equiv.swap c0 3
  let g : Fin 6 → StrictRanking (Fin 4) := fun k ↦
    StrictRanking.congr σ (rankingOfTuple (lastThreeTuple k) (lastThreeTuple_inj k))
  have hginj : Function.Injective g := fun k₁ k₂ heq ↦
    lastThreeTuple_outer_inj
      ((rankingOfTuple_eq_iff _ _).mp ((StrictRanking.congr σ).injective heq))
  let L : Finset (StrictRanking (Fin 4)) := Finset.univ.image g
  have hL_card : L.card = 6 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint R L := by
    rw [Finset.disjoint_left]; intro r hr hL
    rcases Finset.mem_image.mp hL with ⟨k, _, rfl⟩
    refine hno _ hr ?_
    have h3 : (rankingOfTuple (lastThreeTuple k) (lastThreeTuple_inj k)).IsRankedLast 3 := by
      rw [StrictRanking.isRankedLast_iff]; intro c' hc'
      have hpos : lastThreeTuple k 3 = 3 := by fin_cases k <;> decide
      have hc'ne : ∃ j : Fin 4, lastThreeTuple k j = c' := by
        fin_cases k <;> fin_cases c' <;> first | exact absurd rfl hc' | decide
      obtain ⟨j, hj⟩ := hc'ne
      have hjlt : j < 3 := by
        by_contra hge
        have hj3 : j = 3 := le_antisymm (Fin.is_le j) (not_lt.mp hge)
        subst hj3; exact hc' (hj.symm.trans hpos)
      rw [← hj, ← hpos]; exact (prefers_rankingOfTuple_apply _ _ j 3).mpr hjlt
    simpa only [σ, Equiv.swap_apply_right] using h3.congr σ
  have hsum : R.card + L.card ≤ (Finset.univ : Finset (StrictRanking (Fin 4))).card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have huniv : (Finset.univ : Finset (StrictRanking (Fin 4))).card = 24 := by
    rw [Finset.card_univ, card_strictRanking, Fintype.card_fin]; decide
  omega

/-! ### Case 2: Normalized Configuration and Excluded Rankings -/

private lemma flipY_normalization (R : Finset (StrictRanking (Fin 4))) (f : Fin 4 → PlaneLInf)
    (hf : IsCandidateRep PlaneLInf R f)
    (hu : f 0 0 < f 1 0 ∧ f 1 0 < f 2 0 ∧ f 2 0 < f 3 0)
    (ivmin ivmax : Fin 4) (hpair : (ivmin = 1 ∧ ivmax = 2) ∨ (ivmin = 2 ∧ ivmax = 1))
    (hv0 : f ivmin 1 < f 0 1 ∧ f 0 1 < f ivmax 1)
    (hv3 : f ivmin 1 < f 3 1 ∧ f 3 1 < f ivmax 1)
    (hspan : f ivmax 1 - f ivmin 1 < f 3 0 - f 0 0) :
    ∃ f' : Fin 4 → PlaneLInf,
      IsCandidateRep PlaneLInf R f' ∧
      (f' 0 0 < f' 1 0 ∧ f' 1 0 < f' 2 0 ∧ f' 2 0 < f' 3 0) ∧
      (f' 2 1 < f' 0 1 ∧ f' 0 1 < f' 1 1) ∧
      (f' 2 1 < f' 3 1 ∧ f' 3 1 < f' 1 1) ∧
      f' 1 1 - f' 2 1 < f' 3 0 - f' 0 0 := by
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let f' : Fin 4 → PlaneLInf := fun i ↦ planeLInfPt (f i 0) (-f i 1)
    refine ⟨f', fun r hr ↦ ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hf r hr
      refine ⟨planeLInfPt (p 0) (-p 1), fun c₁ c₂ hc ↦ ?_⟩
      have hdist : ∀ c : Fin 4, ‖planeLInfPt (p 0) (-p 1) - f' c‖ = ‖p - f c‖ := fun c ↦ by
        rw [norm_sub_planeLInf, norm_sub_planeLInf]
        simp only [f', planeLInfPt_zero, planeLInfPt_one]
        rw [show -p 1 - -f c 1 = -(p 1 - f c 1) by ring, abs_neg]
      rw [hdist c₁, hdist c₂]; exact hp c₁ c₂ hc
    · simpa only [f', planeLInfPt_zero] using hu
    · simp only [f', planeLInfPt_one]; constructor <;> linarith [hv0.1, hv0.2]
    · simp only [f', planeLInfPt_one]; constructor <;> linarith [hv3.1, hv3.2]
    · simp only [f', planeLInfPt_zero, planeLInfPt_one]; linarith
  · exact ⟨f, hf, hu, hv0, hv3, hspan⟩

private lemma swap_and_sort_case (R1 : Finset (StrictRanking (Fin 4))) (f1 : Fin 4 → PlaneLInf)
    (hf1 : IsCandidateRep PlaneLInf R1 f1)
    (hu1 : f1 0 0 < f1 1 0 ∧ f1 1 0 < f1 2 0 ∧ f1 2 0 < f1 3 0)
    (hv1 : Function.Injective (fun i ↦ f1 i 1))
    (ivmin ivmax : Fin 4)
    (hivmin : ∀ x : Fin 4, f1 ivmin 1 ≤ f1 x 1) (hivmax : ∀ x : Fin 4, f1 x 1 ≤ f1 ivmax 1)
    (hcase1 : ivmin ≠ 0 ∧ ivmin ≠ 3 ∧ ivmax ≠ 0 ∧ ivmax ≠ 3)
    (hswap : f1 3 0 - f1 0 0 < f1 ivmax 1 - f1 ivmin 1) :
    ∃ (R' : Finset (StrictRanking (Fin 4))) (f' : Fin 4 → PlaneLInf),
      R'.card = R1.card ∧ IsCandidateRep PlaneLInf R' f' ∧
      (f' 0 0 < f' 1 0 ∧ f' 1 0 < f' 2 0 ∧ f' 2 0 < f' 3 0) ∧
      (f' 2 1 < f' 0 1 ∧ f' 0 1 < f' 1 1) ∧
      (f' 2 1 < f' 3 1 ∧ f' 3 1 < f' 1 1) ∧
      f' 1 1 - f' 2 1 < f' 3 0 - f' 0 0 := by
  let f1_sw : Fin 4 → PlaneLInf := fun i ↦ planeLInfPt (f1 i 1) (f1 i 0)
  have hf1_sw : IsCandidateRep PlaneLInf R1 f1_sw := fun r hr ↦ by
    obtain ⟨p, hp⟩ := hf1 r hr
    refine ⟨planeLInfPt (p 1) (p 0), fun c₁ c₂ hc ↦ ?_⟩
    have hdist : ∀ c : Fin 4, ‖planeLInfPt (p 1) (p 0) - f1_sw c‖ = ‖p - f1 c‖ := fun c ↦ by
      rw [norm_sub_planeLInf, norm_sub_planeLInf, max_comm]; rfl
    rw [hdist c₁, hdist c₂]; exact hp c₁ c₂ hc
  obtain ⟨e', he'_mono⟩ := exists_sort_equiv_fin4 (fun i ↦ f1_sw i 0) hv1
  let R2 : Finset (StrictRanking (Fin 4)) := R1.map (StrictRanking.congr e').toEmbedding
  let f2 : Fin 4 → PlaneLInf := f1_sw ∘ e'.symm
  have hf2 : IsCandidateRep PlaneLInf R2 f2 := fun r' hr' ↦ by
    rcases Finset.mem_map.mp hr' with ⟨r, hr, rfl⟩
    obtain ⟨p, hp⟩ := hf1_sw r hr
    exact ⟨p, fun d₁ d₂ hd ↦ hp _ _ ((StrictRanking.congr_prefers_iff e' r d₁ d₂).mp hd)⟩
  have hu2 : f2 0 0 < f2 1 0 ∧ f2 1 0 < f2 2 0 ∧ f2 2 0 < f2 3 0 :=
    ⟨he'_mono (by decide), he'_mono (by decide), he'_mono (by decide)⟩
  have he'_min : e' ivmin = 0 := by
    by_contra hne; have := he'_mono (Fin.pos_of_ne_zero hne)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, f1_sw, planeLInfPt_zero] at this
    linarith [hivmin (e'.symm 0)]
  have he'_max : e' ivmax = 3 := by
    by_contra hne; have := he'_mono (lt_of_le_of_ne (Fin.is_le _) hne)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, f1_sw, planeLInfPt_zero] at this
    linarith [hivmax (e'.symm 3)]
  have hpair2 : (e' 0 = 1 ∧ e' 3 = 2) ∨ (e' 0 = 2 ∧ e' 3 = 1) := by
    have h00 : e' 0 ≠ 0 := fun h ↦ hcase1.1 (e'.injective (he'_min.trans h.symm))
    have h03 : e' 0 ≠ 3 := fun h ↦ hcase1.2.2.1 (e'.injective (he'_max.trans h.symm))
    have h30 : e' 3 ≠ 0 := fun h ↦ hcase1.2.1 (e'.injective (he'_min.trans h.symm))
    have h33 : e' 3 ≠ 3 := fun h ↦ hcase1.2.2.2 (e'.injective (he'_max.trans h.symm))
    have hne : e' 0 ≠ e' 3 := e'.injective.ne (by decide)
    generalize ha : e' 0 = a at h00 h03 hne; generalize hb : e' 3 = b at h30 h33 hne
    fin_cases a <;> fin_cases b <;> simp at h00 h03 h30 h33 hne ⊢
  have hv2_lt : ∀ j : Fin 4, j ≠ e' 0 → j ≠ e' 3 → f2 (e' 0) 1 < f2 j 1 ∧ f2 j 1 < f2 (e' 3) 1 :=
    fun j hj0 hj3 ↦ by
      simp only [f2, Function.comp_apply, f1_sw, planeLInfPt_one, Equiv.symm_apply_apply]
      have hsj0 : e'.symm j ≠ 0 := fun heq ↦ hj0 (by rw [← heq, e'.apply_symm_apply])
      have hsj3 : e'.symm j ≠ 3 := fun heq ↦ hj3 (by rw [← heq, e'.apply_symm_apply])
      have hmid : e'.symm j = 1 ∨ e'.symm j = 2 := by
        generalize hk : e'.symm j = k at hsj0 hsj3; fin_cases k <;> simp at hsj0 hsj3 ⊢
      rcases hmid with heq | heq <;> rw [heq]
      · exact ⟨hu1.1, hu1.2.1.trans hu1.2.2⟩
      · exact ⟨hu1.1.trans hu1.2.1, hu1.2.2⟩
  have hspan2 : f2 (e' 3) 1 - f2 (e' 0) 1 < f2 3 0 - f2 0 0 := by
    have heq0 : e'.symm 0 = ivmin := by rw [← he'_min, Equiv.symm_apply_apply]
    have heq3 : e'.symm 3 = ivmax := by rw [← he'_max, Equiv.symm_apply_apply]
    simpa only [f2, Function.comp_apply, f1_sw, planeLInfPt_zero, planeLInfPt_one,
      Equiv.symm_apply_apply, heq0, heq3] using hswap
  obtain ⟨f', hf', h1, h2, h3, h4⟩ := flipY_normalization R2 f2 hf2 hu2 (e' 0) (e' 3) hpair2
    (hv2_lt 0 (fun h ↦ hcase1.1 (e'.injective (he'_min.trans h)))
      (fun h ↦ hcase1.2.1 (e'.injective (he'_min.trans h))))
    (hv2_lt 3 (fun h ↦ hcase1.2.2.1 (e'.injective (he'_max.trans h)))
      (fun h ↦ hcase1.2.2.2 (e'.injective (he'_max.trans h)))) hspan2
  exact ⟨R2, f', Finset.card_map _, hf', h1, h2, h3, h4⟩

private lemma reduce_to_normalized (R : Finset (StrictRanking (Fin 4))) (f : Fin 4 → PlaneLInf)
    (hf : IsCandidateRep PlaneLInf R f)
    (hu : Function.Injective (fun i ↦ f i 0)) (hv : Function.Injective (fun i ↦ f i 1))
    (huv : ∀ i₁ i₂ j₁ j₂ : Fin 4, i₁ ≠ i₂ → j₁ ≠ j₂ → |f i₂ 0 - f i₁ 0| ≠ |f j₂ 1 - f j₁ 1|) :
    ∃ (R' : Finset (StrictRanking (Fin 4))) (f' : Fin 4 → PlaneLInf),
      R'.card = R.card ∧ IsCandidateRep PlaneLInf R' f' ∧
      ((∃ c0 : Fin 4, ∀ r ∈ R', ¬ r.IsRankedLast c0) ∨
        ((f' 0 0 < f' 1 0 ∧ f' 1 0 < f' 2 0 ∧ f' 2 0 < f' 3 0) ∧
         (f' 2 1 < f' 0 1 ∧ f' 0 1 < f' 1 1) ∧
         (f' 2 1 < f' 3 1 ∧ f' 3 1 < f' 1 1) ∧
         f' 1 1 - f' 2 1 < f' 3 0 - f' 0 0)) := by
  classical
  obtain ⟨e, he_mono⟩ := exists_sort_equiv_fin4 (fun i ↦ f i 0) hu
  let R1 : Finset (StrictRanking (Fin 4)) := R.map (StrictRanking.congr e).toEmbedding
  let f1 : Fin 4 → PlaneLInf := f ∘ e.symm
  have hR1_card : R1.card = R.card := Finset.card_map _
  have hf1 : IsCandidateRep PlaneLInf R1 f1 := fun r' hr' ↦ by
    rcases Finset.mem_map.mp hr' with ⟨r, hr, rfl⟩; obtain ⟨p, hp⟩ := hf r hr
    exact ⟨p, fun d₁ d₂ hd ↦ hp _ _ ((StrictRanking.congr_prefers_iff e r d₁ d₂).mp hd)⟩
  have hu1 : f1 0 0 < f1 1 0 ∧ f1 1 0 < f1 2 0 ∧ f1 2 0 < f1 3 0 :=
    ⟨he_mono (by decide), he_mono (by decide), he_mono (by decide)⟩
  have hv1 : Function.Injective (fun i ↦ f1 i 1) := hv.comp e.symm.injective
  have huv1 : ∀ i₁ i₂ j₁ j₂ : Fin 4,
      i₁ ≠ i₂ → j₁ ≠ j₂ → |f1 i₂ 0 - f1 i₁ 0| ≠ |f1 j₂ 1 - f1 j₁ 1| :=
    fun i₁ i₂ j₁ j₂ hi hj ↦ huv (e.symm i₁) (e.symm i₂) (e.symm j₁) (e.symm j₂)
      (e.symm.injective.ne hi) (e.symm.injective.ne hj)
  obtain ⟨ivmin, _, hivmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 4)) (fun i ↦ f1 i 1) Finset.univ_nonempty
  obtain ⟨ivmax, _, hivmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun i ↦ f1 i 1) Finset.univ_nonempty
  have hv1_lt : ∀ j : Fin 4, j ≠ ivmin → j ≠ ivmax → f1 ivmin 1 < f1 j 1 ∧ f1 j 1 < f1 ivmax 1 :=
    fun j hmin hmax ↦
      ⟨lt_of_le_of_ne (hivmin j (Finset.mem_univ j)) (fun heq ↦ hmin (hv1 heq).symm),
       lt_of_le_of_ne (hivmax j (Finset.mem_univ j)) (fun heq ↦ hmax (hv1 heq))⟩
  have himin_ne_max : ivmin ≠ ivmax := by
    intro heq; have h01 : (0 : Fin 4) ≠ 1 := by decide
    rcases eq_or_ne ivmin 0 with rfl | h0
    · exact hv1.ne h01 (le_antisymm (hivmin 1 (Finset.mem_univ 1))
        (heq ▸ hivmax 1 (Finset.mem_univ 1)))
    · exact hv1.ne h0 (le_antisymm (hivmin 0 (Finset.mem_univ 0))
        (heq ▸ hivmax 0 (Finset.mem_univ 0)))
  by_cases hcase1 : ivmin = 0 ∨ ivmin = 3 ∨ ivmax = 0 ∨ ivmax = 3
  · have hc0 : ∃ c0 : Fin 4, (c0 = 1 ∨ c0 = 2) ∧ c0 ≠ ivmin ∧ c0 ≠ ivmax := by
      fin_cases ivmin <;> fin_cases ivmax <;> simp at himin_ne_max hcase1 ⊢
    obtain ⟨c0, hc0_12, hc0_min, hc0_max⟩ := hc0
    have hc0_ne0 : (0 : Fin 4) ≠ c0 := by rcases hc0_12 with rfl | rfl <;> decide
    have hc0_ne3 : (3 : Fin 4) ≠ c0 := by rcases hc0_12 with rfl | rfl <;> decide
    have hu_c0 : f1 0 0 < f1 c0 0 ∧ f1 c0 0 < f1 3 0 := by
      rcases hc0_12 with rfl | rfl
      · exact ⟨hu1.1, hu1.2.1.trans hu1.2.2⟩
      · exact ⟨hu1.1.trans hu1.2.1, hu1.2.2⟩
    refine ⟨R1, f1, hR1_card, hf1, Or.inl ⟨c0, not_isRankedLast_of_interior R1 f1 hf1 c0 0 3
      ivmin ivmax hc0_ne0 hc0_ne3 hc0_min.symm hc0_max.symm hu_c0 (hv1_lt c0 hc0_min hc0_max)⟩⟩
  · push Not at hcase1
    have hpair : (ivmin = 1 ∧ ivmax = 2) ∨ (ivmin = 2 ∧ ivmax = 1) := by
      fin_cases ivmin <;> fin_cases ivmax <;> simp at himin_ne_max hcase1 ⊢
    have hspan_ne : f1 3 0 - f1 0 0 ≠ f1 ivmax 1 - f1 ivmin 1 := by
      have hne_abs := huv1 0 3 ivmin ivmax (by decide) himin_ne_max
      have hpos_u : 0 < f1 3 0 - f1 0 0 := by linarith [hu1.1, hu1.2.1, hu1.2.2]
      have hpos_v : 0 < f1 ivmax 1 - f1 ivmin 1 := by
        have := hv1_lt 0 hcase1.1.symm hcase1.2.2.1.symm; linarith [this.1, this.2]
      rwa [abs_of_pos hpos_u, abs_of_pos hpos_v] at hne_abs
    rcases lt_or_gt_of_ne hspan_ne with hswap | hnoswap
    · obtain ⟨R2, f', hR2_card, hf', h1, h2, h3, h4⟩ :=
        swap_and_sort_case R1 f1 hf1 hu1 hv1 ivmin ivmax
          (fun x ↦ hivmin x (Finset.mem_univ x)) (fun x ↦ hivmax x (Finset.mem_univ x))
          hcase1 hswap
      exact ⟨R2, f', hR2_card.trans hR1_card, hf', Or.inr ⟨h1, h2, h3, h4⟩⟩
    · obtain ⟨f', hf', h1, h2, h3, h4⟩ := flipY_normalization R1 f1 hf1 hu1 ivmin ivmax hpair
        (hv1_lt 0 hcase1.1.symm hcase1.2.2.1.symm)
        (hv1_lt 3 hcase1.2.1.symm hcase1.2.2.2.symm) hnoswap
      exact ⟨R1, f', hR1_card, hf', Or.inr ⟨h1, h2, h3, h4⟩⟩

private lemma not_prefers_03_over_12 (f : Fin 4 → PlaneLInf) (p : PlaneLInf)
    (hu : f 0 0 < f 1 0 ∧ f 1 0 < f 2 0 ∧ f 2 0 < f 3 0)
    (hv0 : f 2 1 < f 0 1 ∧ f 0 1 < f 1 1) (hspan : f 1 1 - f 2 1 < f 3 0 - f 0 0)
    (h01 : ‖p - f 0‖ < ‖p - f 1‖) (h02 : ‖p - f 0‖ < ‖p - f 2‖)
    (h31 : ‖p - f 3‖ < ‖p - f 1‖) (h32 : ‖p - f 3‖ < ‖p - f 2‖) : False := by
  let M : ℝ := max ‖p - f 0‖ ‖p - f 3‖
  have hM1 : M < ‖p - f 1‖ := max_lt h01 h31
  have hM2 : M < ‖p - f 2‖ := max_lt h02 h32
  have hp0_0 : |p 0 - f 0 0| ≤ M :=
    (le_max_left _ _).trans (by rw [← norm_sub_planeLInf]; exact le_max_left _ _)
  have hp0_3 : |p 0 - f 3 0| ≤ M :=
    (le_max_left _ _).trans (by rw [← norm_sub_planeLInf]; exact le_max_right _ _)
  have hp1_0 : |p 1 - f 0 1| ≤ M :=
    (le_max_right _ _).trans (by rw [← norm_sub_planeLInf]; exact le_max_left _ _)
  have hp0_lo : f 3 0 - M ≤ p 0 := by linarith [(abs_le.mp hp0_3).1]
  have hp0_hi : p 0 ≤ f 0 0 + M := by linarith [(abs_le.mp hp0_0).2]
  have hx1 : |p 0 - f 1 0| < M := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2.1, hu.2.2]
  have hx2 : |p 0 - f 2 0| < M := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2.1, hu.2.2]
  have hy1 : M < |p 1 - f 1 1| := by
    rw [norm_sub_planeLInf] at hM1
    rcases lt_max_iff.mp hM1 with h | h <;> [exact absurd (hx1.trans h) (lt_irrefl _); exact h]
  have hy2 : M < |p 1 - f 2 1| := by
    rw [norm_sub_planeLInf] at hM2
    rcases lt_max_iff.mp hM2 with h | h <;> [exact absurd (hx2.trans h) (lt_irrefl _); exact h]
  have hp1_lt : p 1 < f 1 1 := by
    by_contra hge; push Not at hge
    have hbad : |p 1 - f 1 1| < M := by
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith [hv0.2, (abs_le.mp hp1_0).2]
    exact absurd (hy1.trans hbad) (lt_irrefl _)
  have hp1_gt : f 2 1 < p 1 := by
    by_contra hle; push Not at hle
    have hbad : |p 1 - f 2 1| < M := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [hv0.1, (abs_le.mp hp1_0).1]
    exact absurd (hy2.trans hbad) (lt_irrefl _)
  rw [abs_of_neg (sub_neg.mpr hp1_lt)] at hy1; rw [abs_of_pos (sub_pos.mpr hp1_gt)] at hy2; linarith

private lemma fin4_three_sub :
    (3 : Fin 4) - 0 = 3 ∧ (3 : Fin 4) - 1 = 2 ∧ (3 : Fin 4) - 2 = 1 ∧ (3 : Fin 4) - 3 = 0 := by
  decide

private lemma norm_cond_A (u v : Fin 4 → ℝ) (px py : ℝ)
    (hu : u 0 < u 1 ∧ u 1 < u 2 ∧ u 2 < u 3) (hv0 : v 2 < v 0 ∧ v 0 < v 1)
    (hspan : v 1 - v 2 < u 3 - u 0)
    (h01 : max |px - u 0| |py - v 0| < max |px - u 1| |py - v 1|)
    (h13 : max |px - u 1| |py - v 1| < max |px - u 3| |py - v 3|)
    (h32 : max |px - u 3| |py - v 3| < max |px - u 2| |py - v 2|) :
    u 3 - u 1 < v 0 - v 2 := by
  have h02 : max |px - u 0| |py - v 0| < max |px - u 2| |py - v 2| := (h01.trans h13).trans h32
  have hy0_2 : |py - v 0| < max |px - u 2| |py - v 2| := (le_max_right _ _).trans_lt h02
  have hx2 : |px - u 2| < max |px - u 2| |py - v 2| :=
    (abs_sub_lt_max_abs_of_lt (hu.1.trans hu.2.1) hu.2.2).trans
      (max_lt ((le_max_left _ _).trans_lt h02) ((le_max_left _ _).trans_lt h32))
  have hd2_eq : max |px - u 2| |py - v 2| = py - v 2 := by
    have hgt : |px - u 2| < |py - v 2| := by
      by_contra hle; push Not at hle; rw [max_eq_left hle] at hx2; exact lt_irrefl _ hx2
    rw [max_eq_right hgt.le]
    by_cases hpy : v 2 ≤ py
    · exact abs_of_nonneg (sub_nonneg.mpr hpy)
    · push Not at hpy
      have hbad : |py - v 2| < |py - v 0| := by
        rw [abs_of_neg (sub_neg.mpr hpy), abs_of_neg (sub_neg.mpr (hpy.trans hv0.1))]
        linarith [hv0.1]
      rw [max_eq_right hgt.le] at hy0_2; exact absurd (hbad.trans hy0_2) (lt_irrefl _)
  have hx0_1 : |px - u 0| < max |px - u 1| |py - v 1| := (le_max_left _ _).trans_lt h01
  have hy0_1 : |py - v 0| < max |px - u 1| |py - v 1| := (le_max_right _ _).trans_lt h01
  have hy1_bad : ¬ |px - u 1| ≤ |py - v 1| := by
    intro hle; rw [max_eq_right hle] at hx0_1 hy0_1
    by_cases hpy : v 1 ≤ py
    · rw [abs_of_nonneg (sub_nonneg.mpr hpy)] at hy0_1
      have h0le : py - v 0 ≤ |py - v 0| := le_abs_self _; linarith [hv0.2]
    · push Not at hpy; rw [abs_of_neg (sub_neg.mpr hpy)] at hx0_1
      have hu3 : u 3 - px ≤ max |px - u 3| |py - v 3| :=
        le_max_of_le_left (by rw [abs_sub_comm]; exact le_abs_self _)
      have hd32 : u 3 - px < py - v 2 := (hu3.trans_lt h32).trans_eq hd2_eq
      have hpx0 : px - u 0 ≤ |px - u 0| := le_abs_self _; linarith
  push Not at hy1_bad
  have hd1_eq : max |px - u 1| |py - v 1| = u 1 - px := by
    rw [max_eq_left hy1_bad.le]
    by_cases hpx : u 1 ≤ px
    · rw [max_eq_left hy1_bad.le, abs_of_nonneg (sub_nonneg.mpr hpx)] at hx0_1
      have hle : px - u 0 ≤ |px - u 0| := le_abs_self _; linarith [hu.1]
    · push Not at hpx; rw [abs_of_neg (sub_neg.mpr hpx)]; ring
  have hp1 : py - v 0 < u 1 - px := by
    have hpy0 : py - v 0 ≤ |py - v 0| := le_abs_self _; linarith [hy0_1, hd1_eq]
  have hp2 : u 3 - px < py - v 2 := by
    have hu3 : u 3 - px ≤ max |px - u 3| |py - v 3| :=
      ((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans (le_max_left _ _)
    linarith [h32, hd2_eq]
  linarith

private lemma norm_cond_D (u v : Fin 4 → ℝ) (px py : ℝ)
    (hu : u 0 < u 1 ∧ u 1 < u 2 ∧ u 2 < u 3) (hv3 : v 2 < v 3 ∧ v 3 < v 1)
    (hspan : v 1 - v 2 < u 3 - u 0)
    (h32 : max |px - u 3| |py - v 3| < max |px - u 2| |py - v 2|)
    (h20 : max |px - u 2| |py - v 2| < max |px - u 0| |py - v 0|)
    (h01 : max |px - u 0| |py - v 0| < max |px - u 1| |py - v 1|) :
    u 2 - u 0 < v 1 - v 3 := by
  let u' : Fin 4 → ℝ := fun i ↦ -u (3 - i); let v' : Fin 4 → ℝ := fun i ↦ -v (3 - i)
  have hd : ∀ i : Fin 4,
      max |-px - u' i| |-py - v' i| = max |px - u (3 - i)| |py - v (3 - i)| := fun i ↦ by
    simp only [u', v']
    rw [show -px - -u (3 - i) = -(px - u (3 - i)) by ring, abs_neg,
        show -py - -v (3 - i) = -(py - v (3 - i)) by ring, abs_neg]
  obtain ⟨h0, h1, h2, h3⟩ := fin4_three_sub
  have h := norm_cond_A u' v' (-px) (-py)
    ⟨neg_lt_neg hu.2.2, neg_lt_neg hu.2.1, neg_lt_neg hu.1⟩ ⟨neg_lt_neg hv3.2, neg_lt_neg hv3.1⟩
    (by change -v 2 - -v 1 < -u 0 - -u 3; linarith)
    (by simpa only [hd, h0, h1] using h32) (by simpa only [hd, h1, h3] using h20)
    (by simpa only [hd, h3, h2] using h01)
  change -u 0 - -u 2 < -v 3 - -v 1 at h; linarith

private lemma norm_cond_B (u v : Fin 4 → ℝ) (px py : ℝ)
    (hu : u 0 < u 1 ∧ u 1 < u 2 ∧ u 2 < u 3)
    (hv0 : v 2 < v 0 ∧ v 0 < v 1) (hv3 : v 2 < v 3 ∧ v 3 < v 1)
    (hv30 : v 3 < v 0) (hspan : v 1 - v 2 < u 3 - u 0)
    (h02 : max |px - u 0| |py - v 0| < max |px - u 2| |py - v 2|)
    (h23 : max |px - u 2| |py - v 2| < max |px - u 3| |py - v 3|)
    (h31 : max |px - u 3| |py - v 3| < max |px - u 1| |py - v 1|) :
    u 3 - u 2 < v 1 - v 0 := by
  have h03 : max |px - u 0| |py - v 0| < max |px - u 3| |py - v 3| := h02.trans h23
  have h01 : max |px - u 0| |py - v 0| < max |px - u 1| |py - v 1| := h03.trans h31
  have h21 : max |px - u 2| |py - v 2| < max |px - u 1| |py - v 1| := h23.trans h31
  have hx1 : |px - u 1| < max |px - u 1| |py - v 1| :=
    (abs_sub_lt_max_abs_of_lt hu.1 (hu.2.1.trans hu.2.2)).trans
      (max_lt ((le_max_left _ _).trans_lt h01) ((le_max_left _ _).trans_lt h31))
  have hd1_eq : max |px - u 1| |py - v 1| = v 1 - py := by
    have hgt : |px - u 1| < |py - v 1| := by
      by_contra hle; push Not at hle; rw [max_eq_left hle] at hx1; exact lt_irrefl _ hx1
    rw [max_eq_right hgt.le]
    by_cases hpy : v 1 ≤ py
    · have hbad : |py - v 1| < |py - v 2| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hpy),
            abs_of_nonneg (sub_nonneg.mpr ((hv0.1.trans hv0.2).le.trans hpy))]
        linarith [hv0.1, hv0.2]
      have h2r : |py - v 2| < max |px - u 1| |py - v 1| := (le_max_right _ _).trans_lt h21
      rw [max_eq_right hgt.le] at h2r; exact absurd (hbad.trans h2r) (lt_irrefl _)
    · push Not at hpy; rw [abs_of_neg (sub_neg.mpr hpy)]; ring
  have hy3 : |py - v 3| < max |px - u 3| |py - v 3| :=
    (abs_sub_lt_max_abs_of_lt hv3.1 hv30).trans
      (max_lt ((le_max_right _ _).trans_lt h23) ((le_max_right _ _).trans_lt h03))
  have hd3_eq : max |px - u 3| |py - v 3| = u 3 - px := by
    have hgt : |py - v 3| < |px - u 3| := by
      by_contra hle; push Not at hle; rw [max_eq_right hle] at hy3; exact lt_irrefl _ hy3
    rw [max_eq_left hgt.le]
    by_cases hpx : u 3 ≤ px
    · have hbad : |px - u 3| < |px - u 0| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hpx),
            abs_of_nonneg (sub_nonneg.mpr ((hu.1.trans hu.2.1).trans hu.2.2 |>.le.trans hpx))]
        linarith [hu.1, hu.2.1, hu.2.2]
      have h0l : |px - u 0| < max |px - u 3| |py - v 3| := (le_max_left _ _).trans_lt h03
      rw [max_eq_left hgt.le] at h0l; exact absurd (hbad.trans h0l) (lt_irrefl _)
    · push Not at hpx; rw [abs_of_neg (sub_neg.mpr hpx)]; ring
  have hy2_bad : ¬ |px - u 2| ≤ |py - v 2| := by
    intro hle; rw [max_eq_right hle] at h02
    by_cases hpy : py ≤ v 2
    · have h0r : |py - v 0| < |py - v 2| := (le_max_right _ _).trans_lt h02
      rw [abs_of_nonpos (sub_nonpos.mpr hpy),
          abs_of_nonpos (sub_nonpos.mpr (hpy.trans hv0.1.le))] at h0r; linarith [hv0.1]
    · push Not at hpy; rw [abs_of_pos (sub_pos.mpr hpy)] at h02
      have h0l : px - u 0 ≤ max |px - u 0| |py - v 0| := (le_abs_self _).trans (le_max_left _ _)
      linarith [h31, hd3_eq, hd1_eq]
  push Not at hy2_bad
  have hd2_eq : max |px - u 2| |py - v 2| = u 2 - px := by
    rw [max_eq_left hy2_bad.le] at h02 ⊢
    by_cases hpx : u 2 ≤ px
    · rw [abs_of_nonneg (sub_nonneg.mpr hpx)] at h02
      have h0l : px - u 0 ≤ max |px - u 0| |py - v 0| := (le_abs_self _).trans (le_max_left _ _)
      linarith [hu.1, hu.2.1]
    · push Not at hpx; rw [abs_of_neg (sub_neg.mpr hpx)]; ring
  have hp1 : v 0 - py < u 2 - px := by
    have hpy0 : v 0 - py ≤ max |px - u 0| |py - v 0| :=
      ((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans (le_max_right _ _)
    linarith [h02, hd2_eq]
  have hp2 : u 3 - px < v 1 - py := by linarith [h31, hd3_eq, hd1_eq]
  linarith

private lemma norm_cond_C (u v : Fin 4 → ℝ) (px py : ℝ)
    (hu : u 0 < u 1 ∧ u 1 < u 2 ∧ u 2 < u 3)
    (hv0 : v 2 < v 0 ∧ v 0 < v 1) (hv3 : v 2 < v 3 ∧ v 3 < v 1)
    (hv30 : v 3 < v 0) (hspan : v 1 - v 2 < u 3 - u 0)
    (h31 : max |px - u 3| |py - v 3| < max |px - u 1| |py - v 1|)
    (h10 : max |px - u 1| |py - v 1| < max |px - u 0| |py - v 0|)
    (h02 : max |px - u 0| |py - v 0| < max |px - u 2| |py - v 2|) :
    u 1 - u 0 < v 3 - v 2 := by
  let u' : Fin 4 → ℝ := fun i ↦ -u (3 - i); let v' : Fin 4 → ℝ := fun i ↦ -v (3 - i)
  have hd : ∀ i : Fin 4,
      max |-px - u' i| |-py - v' i| = max |px - u (3 - i)| |py - v (3 - i)| := fun i ↦ by
    simp only [u', v']
    rw [show -px - -u (3 - i) = -(px - u (3 - i)) by ring, abs_neg,
        show -py - -v (3 - i) = -(py - v (3 - i)) by ring, abs_neg]
  obtain ⟨h0, h1, h2, h3⟩ := fin4_three_sub
  have h := norm_cond_B u' v' (-px) (-py)
    ⟨neg_lt_neg hu.2.2, neg_lt_neg hu.2.1, neg_lt_neg hu.1⟩ ⟨neg_lt_neg hv3.2, neg_lt_neg hv3.1⟩
    ⟨neg_lt_neg hv0.2, neg_lt_neg hv0.1⟩ (neg_lt_neg hv30)
    (by change -v 2 - -v 1 < -u 0 - -u 3; linarith)
    (by simpa only [hd, h0, h2] using h31) (by simpa only [hd, h2, h3] using h10)
    (by simpa only [hd, h3, h1] using h02)
  change -u 0 - -u 1 < -v 2 - -v 3 at h; linarith

private def excludedTuple : Fin 8 → (Fin 4 → Fin 4)
  | 0 => ![0, 3, 1, 2] | 1 => ![0, 3, 2, 1] | 2 => ![3, 0, 1, 2] | 3 => ![3, 0, 2, 1]
  | 4 => ![0, 1, 3, 2] | 5 => ![0, 2, 3, 1] | 6 => ![3, 1, 0, 2] | 7 => ![3, 2, 0, 1]

private lemma excludedTuple_inj (k : Fin 8) : Function.Injective (excludedTuple k) := by
  fin_cases k <;> decide

private lemma excludedTuple_outer_inj : Function.Injective excludedTuple := by
  let sig : Fin 8 → Fin 4 × Fin 4 × Fin 4 := fun k ↦
    (excludedTuple k 0, excludedTuple k 1, excludedTuple k 2)
  have hsig : Function.Injective sig := by decide
  intro k₁ k₂ h; exact hsig (by simp only [sig, h])

private lemma card_le_nineteen_normalized (R : Finset (StrictRanking (Fin 4)))
    (f : Fin 4 → PlaneLInf) (hf : IsCandidateRep PlaneLInf R f)
    (hu : f 0 0 < f 1 0 ∧ f 1 0 < f 2 0 ∧ f 2 0 < f 3 0)
    (hv0 : f 2 1 < f 0 1 ∧ f 0 1 < f 1 1) (hv3 : f 2 1 < f 3 1 ∧ f 3 1 < f 1 1)
    (hspan : f 1 1 - f 2 1 < f 3 0 - f 0 0) : R.card ≤ 19 := by
  classical
  let rk : Fin 8 → StrictRanking (Fin 4) := fun k ↦
    rankingOfTuple (excludedTuple k) (excludedTuple_inj k)
  have hrk_inj : Function.Injective rk := fun k₁ k₂ h ↦
    excludedTuple_outer_inj ((rankingOfTuple_eq_iff _ _).mp h)
  have hpref03 : ∀ (k a b : Fin 4), (a = 0 ∨ a = 3) → (b = 1 ∨ b = 2) →
      (rk (Fin.castLE (by decide) k)).prefers a b := fun k a b ha hb ↦
    (prefers_rankingOfTuple_iff _ _ _ _).mpr
      (by fin_cases k <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide)
  have h03 : ∀ k : Fin 4, rk (Fin.castLE (by decide) k) ∉ R := fun k hk ↦ by
    obtain ⟨p, hp⟩ := hf _ hk
    exact not_prefers_03_over_12 f p hu hv0 hspan
      (hp 0 1 (hpref03 k 0 1 (Or.inl rfl) (Or.inl rfl)))
      (hp 0 2 (hpref03 k 0 2 (Or.inl rfl) (Or.inr rfl)))
      (hp 3 1 (hpref03 k 3 1 (Or.inr rfl) (Or.inl rfl)))
      (hp 3 2 (hpref03 k 3 2 (Or.inr rfl) (Or.inr rfl)))
  have step : ∀ {k : Fin 8} {p : PlaneLInf}, p ∈ rankingArea f (rk k) → ∀ {i j : Fin 4}, i < j →
      max |p 0 - f (excludedTuple k i) 0| |p 1 - f (excludedTuple k i) 1| <
        max |p 0 - f (excludedTuple k j) 0| |p 1 - f (excludedTuple k j) 1| :=
    fun {k p} hp {i j} hij ↦ by
      simpa only [norm_sub_planeLInf] using hp _ _ ((prefers_rankingOfTuple_apply _ _ i j).mpr hij)
  have hextra : rk 4 ∉ R ∨ rk 5 ∉ R ∨ rk 6 ∉ R ∨ rk 7 ∉ R := by
    by_contra hcon; push Not at hcon
    obtain ⟨h4, h5, h6, h7⟩ := hcon
    obtain ⟨p4, hp4⟩ := hf _ h4; obtain ⟨p7, hp7⟩ := hf _ h7
    have hA : f 3 0 - f 1 0 < f 0 1 - f 2 1 := norm_cond_A (fun i ↦ f i 0) (fun i ↦ f i 1)
      (p4 0) (p4 1) hu hv0 hspan (step hp4 (by decide : (0 : Fin 4) < 1))
      (step hp4 (by decide : (1 : Fin 4) < 2)) (step hp4 (by decide : (2 : Fin 4) < 3))
    have hD : f 2 0 - f 0 0 < f 1 1 - f 3 1 := norm_cond_D (fun i ↦ f i 0) (fun i ↦ f i 1)
      (p7 0) (p7 1) hu hv3 hspan (step hp7 (by decide : (0 : Fin 4) < 1))
      (step hp7 (by decide : (1 : Fin 4) < 2)) (step hp7 (by decide : (2 : Fin 4) < 3))
    rcases le_or_gt (f 0 1) (f 3 1) with hv03 | hv30
    · linarith [hu.2.1]
    · obtain ⟨p5, hp5⟩ := hf _ h5; obtain ⟨p6, hp6⟩ := hf _ h6
      have hB : f 3 0 - f 2 0 < f 1 1 - f 0 1 := norm_cond_B (fun i ↦ f i 0) (fun i ↦ f i 1)
        (p5 0) (p5 1) hu hv0 hv3 hv30 hspan (step hp5 (by decide : (0 : Fin 4) < 1))
        (step hp5 (by decide : (1 : Fin 4) < 2)) (step hp5 (by decide : (2 : Fin 4) < 3))
      have hC : f 1 0 - f 0 0 < f 3 1 - f 2 1 := norm_cond_C (fun i ↦ f i 0) (fun i ↦ f i 1)
        (p6 0) (p6 1) hu hv0 hv3 hv30 hspan (step hp6 (by decide : (0 : Fin 4) < 1))
        (step hp6 (by decide : (1 : Fin 4) < 2)) (step hp6 (by decide : (2 : Fin 4) < 3))
      linarith
  let E0 : Finset (StrictRanking (Fin 4)) := Finset.univ.image fun k : Fin 4 ↦
    rk (Fin.castLE (by decide) k)
  have hE0_card : E0.card = 4 := by
    have hinj0 : Function.Injective (fun k : Fin 4 ↦ rk (Fin.castLE (by decide) k)) :=
      fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) (hrk_inj h))
    rw [Finset.card_image_of_injective Finset.univ hinj0, Finset.card_univ, Fintype.card_fin]
  have finish : ∀ k4 : Fin 8, 4 ≤ k4.1 → rk k4 ∉ R → R.card ≤ 19 := fun k4 hk4_ge hk4_notin ↦ by
    have hk4_not_E0 : rk k4 ∉ E0 := by
      rw [Finset.mem_image]; rintro ⟨j, _, hj⟩
      have hval := congrArg Fin.val (hrk_inj hj); simp only [Fin.val_castLE] at hval; omega
    let E : Finset (StrictRanking (Fin 4)) := insert (rk k4) E0
    have hE_card : E.card = 5 := by rw [Finset.card_insert_of_notMem hk4_not_E0, hE0_card]
    have hdisj : Disjoint R E := by
      rw [Finset.disjoint_left]; intro r hr hE
      rcases Finset.mem_insert.mp hE with rfl | hE0
      · exact hk4_notin hr
      · rcases Finset.mem_image.mp hE0 with ⟨k, _, rfl⟩; exact h03 k hr
    have hsum : R.card + E.card ≤ (Finset.univ : Finset (StrictRanking (Fin 4))).card := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
    have huniv : (Finset.univ : Finset (StrictRanking (Fin 4))).card = 24 := by
      rw [Finset.card_univ, card_strictRanking, Fintype.card_fin]; decide
    omega
  rcases hextra with h | h | h | h
  · exact finish 4 (by decide) h
  · exact finish 5 (by decide) h
  · exact finish 6 (by decide) h
  · exact finish 7 (by decide) h

/-! ### Maximum Profile Size Upper Bound of 19 -/

/-- Any $\ell_\infty$-Euclidean profile on `Fin 4` has at most 19 distinct strict rankings. -/
theorem card_le_nineteen_planeLInf_fin4 (R : Finset (StrictRanking (Fin 4)))
    (hR : IsEuclideanProfile PlaneLInf R) : R.card ≤ 19 := by
  by_cases hRne : R.Nonempty
  · obtain ⟨f, hf, hu, hv, huv⟩ := perturb_exists_generic R hRne hR
    obtain ⟨R', f', hcard, hf', hcase⟩ := reduce_to_normalized R f hf hu hv huv
    rw [← hcard]
    rcases hcase with ⟨c0, hc0⟩ | ⟨h1, h2, h3, h4⟩
    · exact (card_le_eighteen_of_not_isRankedLast R' c0 hc0).trans (by decide)
    · exact card_le_nineteen_normalized R' f' hf' h1 h2 h3 h4
  · rw [Finset.not_nonempty_iff_eq_empty] at hRne; subst hRne; simp

/-- Any $\ell_1$-Euclidean profile on `Fin 4` has at most 19 distinct strict rankings. -/
theorem card_le_nineteen_planeL1_fin4 (R : Finset (StrictRanking (Fin 4)))
    (hR : IsEuclideanProfile PlaneL1 R) : R.card ≤ 19 :=
  card_le_nineteen_planeLInf_fin4 R ((isEuclideanProfile_planeL1_iff_planeLInf R).mp hR)

/-- Any $\ell_\infty$-Euclidean profile on 4 candidates has at most 19 distinct strict rankings. -/
theorem card_le_nineteen_of_isEuclideanProfile_planeLInf {C : Type*} [Fintype C]
    (hC : Fintype.card C = 4) (R : Finset (StrictRanking C))
    (hR : IsEuclideanProfile PlaneLInf R) : R.card ≤ 19 := by
  let e : C ≃ Fin 4 := Fintype.equivOfCardEq (by simp [hC])
  have hR' : IsEuclideanProfile PlaneLInf (R.map (StrictRanking.congr e).toEmbedding) := hR.congr e
  simpa only [Finset.card_map] using card_le_nineteen_planeLInf_fin4 _ hR'

/-- Any $\ell_1$-Euclidean profile on 4 candidates has at most 19 distinct strict rankings. -/
theorem card_le_nineteen_of_isEuclideanProfile_planeL1 {C : Type*} [Fintype C]
    (hC : Fintype.card C = 4) (R : Finset (StrictRanking C))
    (hR : IsEuclideanProfile PlaneL1 R) : R.card ≤ 19 :=
  card_le_nineteen_of_isEuclideanProfile_planeLInf hC R
    ((isEuclideanProfile_planeL1_iff_planeLInf R).mp hR)

/-! ### Profile $\mathcal{P}^*_0$ and Its $\ell_1$-Euclidean Realization -/

/-- The 19 explicit 4-candidate preference tuples forming `profileP0`. -/
def profileP0Tuple (i : Fin 19) : Fin 4 → Fin 4 :=
  match i.1 with
  | 0 => ![0, 1, 2, 3] | 1 => ![0, 1, 3, 2] | 2 => ![0, 2, 1, 3] | 3 => ![0, 2, 3, 1]
  | 4 => ![0, 3, 1, 2] | 5 => ![0, 3, 2, 1] | 6 => ![1, 0, 2, 3] | 7 => ![1, 0, 3, 2]
  | 8 => ![1, 3, 0, 2] | 9 => ![1, 3, 2, 0] | 10 => ![2, 0, 3, 1] | 11 => ![2, 3, 0, 1]
  | 12 => ![2, 3, 1, 0] | 13 => ![3, 0, 1, 2] | 14 => ![3, 0, 2, 1] | 15 => ![3, 1, 0, 2]
  | 16 => ![3, 1, 2, 0] | 17 => ![3, 2, 0, 1] | _ => ![3, 2, 1, 0]

/-- Each tuple `profileP0Tuple i` is injective on `Fin 4`. -/
theorem profileP0Tuple_injective (i : Fin 19) : Function.Injective (profileP0Tuple i) := by
  fin_cases i <;> decide

private lemma profileP0Tuple_outer_inj : Function.Injective profileP0Tuple := by
  let sig : Fin 19 → Fin 4 × Fin 4 × Fin 4 := fun i ↦
    (profileP0Tuple i 0, profileP0Tuple i 1, profileP0Tuple i 2)
  have hnodup : ((List.finRange 19).map sig).Nodup := by decide
  have hsig : Function.Injective sig := fun i j hij ↦
    List.inj_on_of_nodup_map hnodup (List.mem_finRange i) (List.mem_finRange j) hij
  intro i j hij; exact hsig (by simp only [sig, hij])

/-- The 19 explicit strict rankings on 4 candidates (`0, 1, 2, 3`) forming `profileP0`. -/
noncomputable def profileP0Rank (i : Fin 19) : StrictRanking (Fin 4) :=
  rankingOfTuple (profileP0Tuple i) (profileP0Tuple_injective i)

/-- Injectivity of `profileP0Rank`. -/
theorem profileP0Rank_injective : Function.Injective profileP0Rank := fun _ _ hij ↦
  profileP0Tuple_outer_inj ((rankingOfTuple_eq_iff _ _).mp hij)

/-- The explicit 19-ranking profile $\mathcal{P}^*_0$ on `Fin 4`. -/
noncomputable def profileP0 : Finset (StrictRanking (Fin 4)) :=
  Finset.univ.map ⟨profileP0Rank, profileP0Rank_injective⟩

/-- Membership characterization for `profileP0`. -/
theorem mem_profileP0_iff (r : StrictRanking (Fin 4)) :
    r ∈ profileP0 ↔ ∃ i : Fin 19, profileP0Rank i = r := by
  simp only [profileP0, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]

/-- `profileP0` has cardinality 19. -/
theorem card_profileP0 : profileP0.card = 19 := by
  simp only [profileP0, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma profileP0_point_witness (f : Fin 4 → PlaneL1) (i : Fin 19) (a b c d : Fin 4)
    (ha : profileP0Tuple i 0 = a) (hb : profileP0Tuple i 1 = b)
    (hc : profileP0Tuple i 2 = c) (hd : profileP0Tuple i 3 = d) (x y : ℝ)
    (h123 :
      |x - f a 0| + |y - f a 1| < |x - f b 0| + |y - f b 1| ∧
      |x - f b 0| + |y - f b 1| < |x - f c 0| + |y - f c 1| ∧
      |x - f c 0| + |y - f c 1| < |x - f d 0| + |y - f d 1|) :
    (rankingArea f (profileP0Rank i)).Nonempty := by
  refine ⟨planeL1Pt x y, fun c₁ c₂ hpref ↦ ?_⟩
  change (rankingOfTuple (profileP0Tuple i) (profileP0Tuple_injective i)).prefers c₁ c₂ at hpref
  rw [prefers_rankingOfTuple_iff] at hpref
  rcases hpref with ⟨j₁, j₂, hj₁, hj₂, hlt⟩
  subst hj₁ hj₂
  have hdist : ∀ e : Fin 4, ‖planeL1Pt x y - f e‖ = |x - f e 0| + |y - f e 1| := fun e ↦ by
    rw [norm_sub_planeL1, planeL1Pt_zero, planeL1Pt_one]
  have hv0 : ‖planeL1Pt x y - f (profileP0Tuple i 0)‖ <
      ‖planeL1Pt x y - f (profileP0Tuple i 1)‖ := by rw [ha, hb, hdist, hdist]; exact h123.1
  have hv1 : ‖planeL1Pt x y - f (profileP0Tuple i 1)‖ <
      ‖planeL1Pt x y - f (profileP0Tuple i 2)‖ := by rw [hb, hc, hdist, hdist]; exact h123.2.1
  have hv2 : ‖planeL1Pt x y - f (profileP0Tuple i 2)‖ <
      ‖planeL1Pt x y - f (profileP0Tuple i 3)‖ := by rw [hc, hd, hdist, hdist]; exact h123.2.2
  have hj1_eq : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 := by fin_cases j₁ <;> simp
  have hj2_eq : j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3 := by fin_cases j₂ <;> simp
  rcases hj1_eq with rfl | rfl | rfl | rfl <;> rcases hj2_eq with rfl | rfl | rfl | rfl
  all_goals first | exact absurd hlt (by decide) | exact hv0 | exact hv1 | exact hv2 |
    exact hv0.trans hv1 | exact hv1.trans hv2 | exact (hv0.trans hv1).trans hv2

/-- The 19-ranking profile `profileP0` is Euclidean in `PlaneL1`. -/
theorem isEuclideanProfile_planeL1_profileP0 : IsEuclideanProfile PlaneL1 profileP0 := by
  rw [isEuclideanProfile_iff_exists_isCandidateRep]
  let f : Fin 4 → PlaneL1 :=
    ![planeL1Pt 0 8, planeL1Pt 10 10, planeL1Pt 4 1, planeL1Pt 8 3]
  refine ⟨f, fun r hr ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (mem_profileP0_iff r).mp hr
  let w := profileP0_point_witness f
  fin_cases i
  · exact w 0 0 1 2 3 rfl rfl rfl rfl 1 (19 / 2) (by norm_num [f])
  · exact w 1 0 1 3 2 rfl rfl rfl rfl (11 / 2) 8 (by norm_num [f])
  · exact w 2 0 2 1 3 rfl rfl rfl rfl 1 8 (by norm_num [f])
  · exact w 3 0 2 3 1 rfl rfl rfl rfl 1 (11 / 2) (by norm_num [f])
  · exact w 4 0 3 1 2 rfl rfl rfl rfl (11 / 2) (36 / 5) (by norm_num [f])
  · exact w 5 0 3 2 1 rfl rfl rfl rfl (51 / 10) (69 / 10) (by norm_num [f])
  · exact w 6 1 0 2 3 rfl rfl rfl rfl (9 / 2) (21 / 2) (by norm_num [f])
  · exact w 7 1 0 3 2 rfl rfl rfl rfl 6 (21 / 2) (by norm_num [f])
  · exact w 8 1 3 0 2 rfl rfl rfl rfl 9 9 (by norm_num [f])
  · exact w 9 1 3 2 0 rfl rfl rfl rfl (21 / 2) 6 (by norm_num [f])
  · exact w 10 2 0 3 1 rfl rfl rfl rfl (1 / 2) 2 (by norm_num [f])
  · exact w 11 2 3 0 1 rfl rfl rfl rfl 3 2 (by norm_num [f])
  · exact w 12 2 3 1 0 rfl rfl rfl rfl (13 / 2) (1 / 2) (by norm_num [f])
  · exact w 13 3 0 1 2 rfl rfl rfl rfl (29 / 5) 7 (by norm_num [f])
  · exact w 14 3 0 2 1 rfl rfl rfl rfl (11 / 2) (67 / 10) (by norm_num [f])
  · exact w 15 3 1 0 2 rfl rfl rfl rfl (15 / 2) (69 / 10) (by norm_num [f])
  · exact w 16 3 1 2 0 rfl rfl rfl rfl 9 5 (by norm_num [f])
  · exact w 17 3 2 0 1 rfl rfl rfl rfl (11 / 2) 5 (by norm_num [f])
  · exact w 18 3 2 1 0 rfl rfl rfl rfl 7 4 (by norm_num [f])

/-! ### Exact Maximum Cardinality on Four Candidates -/

/-- The maximum cardinality of an $\ell_1$-Euclidean profile on 4 candidates is 19. -/
theorem isGreatest_card_isEuclideanProfile_planeL1_fin4 {C : Type*} [Fintype C]
    (hC : Fintype.card C = 4) :
    IsGreatest
      { n : ℕ | ∃ R : Finset (StrictRanking C), IsEuclideanProfile PlaneL1 R ∧ R.card = n } 19 := by
  refine ⟨?_, ?_⟩
  · let e : Fin 4 ≃ C := Fintype.equivOfCardEq (by simp [hC])
    refine ⟨profileP0.map (StrictRanking.congr e).toEmbedding,
      isEuclideanProfile_planeL1_profileP0.congr e, ?_⟩
    rw [Finset.card_map, card_profileP0]
  · rintro n ⟨R, hR, rfl⟩
    exact card_le_nineteen_of_isEuclideanProfile_planeL1 hC R hR

/-- The maximum cardinality of an $\ell_\infty$-Euclidean profile on 4 candidates is 19. -/
theorem isGreatest_card_isEuclideanProfile_planeLInf_fin4 {C : Type*} [Fintype C]
    (hC : Fintype.card C = 4) :
    IsGreatest
      { n : ℕ | ∃ R : Finset (StrictRanking C), IsEuclideanProfile PlaneLInf R ∧ R.card = n }
      19 := by
  have hset :
      { n : ℕ | ∃ R : Finset (StrictRanking C), IsEuclideanProfile PlaneLInf R ∧ R.card = n } =
        { n : ℕ | ∃ R : Finset (StrictRanking C), IsEuclideanProfile PlaneL1 R ∧ R.card = n } := by
    ext n; simp only [Set.mem_ofPred_eq, isEuclideanProfile_planeL1_iff_planeLInf]
  rw [hset]
  exact isGreatest_card_isEuclideanProfile_planeL1_fin4 hC

end Papers.arxiv_2202_03185

