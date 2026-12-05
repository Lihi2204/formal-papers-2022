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

public import Papers.arxiv_2202_03185.PlanarL1Types

/-!
# Canonical Perturbation, Four-Subtype Classification, and Planar $\ell_1$ Realizations

Formalization of the second half of Section 4.1 (, lines 466–711),
together with the non-convexity of $\ell_1$ and $\ell_\infty$ preference areas (Section 3.2,
line 189) and universal realizability of profiles on at most three candidates (lines 129, 938) of
`arXiv:2202.03185v2` under standard Lean axioms:
* Canonical perturbation theorem establishing that every planar $\ell_1$-Euclidean profile admits
  a Type 1 representation (`exists_isType1Rep_of_isEuclideanProfile_planeL1`,
  `exists_isType1Rep_of_isVoterEuclidean_planeL1`).
* Refined four-subtype classification of Type 1 pairs into horizontal/vertical minus/plus classes
  (`IsTypeHMinus`, `IsTypeVMinus`, `IsTypeHPlus`, `IsTypeVPlus`), pairwise mutual exclusion,
  exhaustiveness (`isType1Pair_iff_four_types`), and diagonal equations on the middle segment
  (`add_coords_eq_of_mem_segment_vert_minus`, `sub_coords_eq_of_mem_segment_vert_plus`,
  `add_coords_eq_of_mem_segment_horiz_minus`, `sub_coords_eq_of_mem_segment_horiz_plus`).
* Non-convexity of preference ranking areas under the planar $\ell_1$ and $\ell_\infty$ norms
  (`exists_not_convex_rankingArea_planeL1`, `exists_not_convex_rankingArea_planeLInf`).
* Explicit planar $\ell_1$ realization of the complete 3-candidate profile
  (`isEuclideanProfile_planeL1_univ_fin3`), universal realizability when `Fintype.card C ≤ 3`
  under $\ell_1$, $\ell_\infty$, and $\ell_2$ (`isEuclideanProfile_planeL1_of_card_le_three`,
  `isEuclideanProfile_planeLInf_of_card_le_three`, `isEuclideanProfile_planeL2_of_card_le_three`),
  and explicit $\ell_1$ realization of the 9-ranking, 4-candidate profile separating $\ell_1$ from
  $\ell_2$ (`isEuclideanProfile_planeL1_example2`,
  `isEuclideanProfile_planeL1_and_not_planeL2_example2`).

## Main declarations

- `Papers.arxiv_2202_03185.exists_isType1Rep_of_isEuclideanProfile_planeL1`,
  `Papers.arxiv_2202_03185.exists_isType1Rep_of_isVoterEuclidean_planeL1`.
- `Papers.arxiv_2202_03185.isTypeHMinus_iff`, `Papers.arxiv_2202_03185.isTypeVMinus_iff`,
  `Papers.arxiv_2202_03185.isTypeHPlus_iff`, `Papers.arxiv_2202_03185.isTypeVPlus_iff`,
  `Papers.arxiv_2202_03185.isType1Pair_iff_four_types`.
- `Papers.arxiv_2202_03185.add_coords_eq_of_mem_segment_vert_minus`,
  `Papers.arxiv_2202_03185.sub_coords_eq_of_mem_segment_vert_plus`,
  `Papers.arxiv_2202_03185.add_coords_eq_of_mem_segment_horiz_minus`,
  `Papers.arxiv_2202_03185.sub_coords_eq_of_mem_segment_horiz_plus`.
- `Papers.arxiv_2202_03185.exists_not_convex_rankingArea_planeL1`,
  `Papers.arxiv_2202_03185.exists_not_convex_rankingArea_planeLInf`.
- `Papers.arxiv_2202_03185.isEuclideanProfile_planeL1_univ_fin3`,
  `Papers.arxiv_2202_03185.isEuclideanProfile_planeL1_of_card_le_three`,
  `Papers.arxiv_2202_03185.isEuclideanProfile_planeLInf_of_card_le_three`,
  `Papers.arxiv_2202_03185.isEuclideanProfile_planeL2_of_card_le_three`,
  `Papers.arxiv_2202_03185.isEuclideanProfile_planeL1_example2`,
  `Papers.arxiv_2202_03185.isEuclideanProfile_planeL1_and_not_planeL2_example2`.

## Source correspondence

- `main.tex`:
  - Line 189: `exists_not_convex_rankingArea_planeL1`, `exists_not_convex_rankingArea_planeLInf`.
  -  (lines 468–487): `exists_isType1Rep_of_isEuclideanProfile_planeL1`,
    `exists_isType1Rep_of_isVoterEuclidean_planeL1`.
  - Lines 491–598 and : `isTypeHMinus_iff`, `isTypeVMinus_iff`,
    `isTypeHPlus_iff`, `isTypeVPlus_iff`, `isType1Pair_iff_four_types`,
    `add_coords_eq_of_mem_segment_vert_minus`, `sub_coords_eq_of_mem_segment_vert_plus`,
    `add_coords_eq_of_mem_segment_horiz_minus`, `sub_coords_eq_of_mem_segment_horiz_plus`.
  - Lines 129, 602–638, 938 and : `isEuclideanProfile_planeL1_univ_fin3`,
    `isEuclideanProfile_planeL1_of_card_le_three`, `isEuclideanProfile_planeLInf_of_card_le_three`,
    `isEuclideanProfile_planeL2_of_card_le_three`.
  - Lines 640–711 and : `isEuclideanProfile_planeL1_example2`,
    `isEuclideanProfile_planeL1_and_not_planeL2_example2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03185

/-! ### Canonical Perturbation to Type 1 Representations -/

private lemma pow_five_slopes_ne_zero {m i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    (5 : ℝ) ^ i - (5 : ℝ) ^ j ≠ 0 ∧
      (5 : ℝ) ^ (m + i) - (5 : ℝ) ^ (m + j) ≠ 0 ∧
      ((5 : ℝ) ^ i - (5 : ℝ) ^ j) + ((5 : ℝ) ^ (m + i) - (5 : ℝ) ^ (m + j)) ≠ 0 ∧
      ((5 : ℝ) ^ i - (5 : ℝ) ^ j) - ((5 : ℝ) ^ (m + i) - (5 : ℝ) ^ (m + j)) ≠ 0 := by
  suffices hlt_case : ∀ {a b : ℕ}, a < b → b < m →
      (5 : ℝ) ^ a - (5 : ℝ) ^ b ≠ 0 ∧
        (5 : ℝ) ^ (m + a) - (5 : ℝ) ^ (m + b) ≠ 0 ∧
        ((5 : ℝ) ^ a - (5 : ℝ) ^ b) + ((5 : ℝ) ^ (m + a) - (5 : ℝ) ^ (m + b)) ≠ 0 ∧
        ((5 : ℝ) ^ a - (5 : ℝ) ^ b) - ((5 : ℝ) ^ (m + a) - (5 : ℝ) ^ (m + b)) ≠ 0 by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_case hlt hj
    · obtain ⟨h1, h2, h3, h4⟩ := hlt_case hgt hi
      exact ⟨fun h ↦ h1 (by linarith), fun h ↦ h2 (by linarith),
        fun h ↦ h3 (by linarith), fun h ↦ h4 (by linarith)⟩
  intro a b hab hbm
  have h5 : (1 : ℝ) < 5 := by norm_num
  have hpow_ab : (5 : ℝ) ^ a < (5 : ℝ) ^ b := pow_lt_pow_right₀ h5 hab
  have hpow_mab : (5 : ℝ) ^ (m + a) < (5 : ℝ) ^ (m + b) :=
    pow_lt_pow_right₀ h5 (Nat.add_lt_add_left hab m)
  have hpow_pos : 0 < (5 : ℝ) ^ a := pow_pos (by norm_num) a
  have hpow_mpos : 0 < (5 : ℝ) ^ (m + a) := pow_pos (by norm_num) (m + a)
  have hpow_bm : (5 : ℝ) ^ b ≤ (5 : ℝ) ^ (m + a) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_step : 5 * (5 : ℝ) ^ (m + a) ≤ (5 : ℝ) ^ (m + b) := by
    calc 5 * (5 : ℝ) ^ (m + a)
        = (5 : ℝ) ^ (m + a + 1) := by ring
      _ ≤ (5 : ℝ) ^ (m + b) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def linRootBound (a b : ℝ) : ℝ :=
  if a = 0 then 1 else |a / b|

private lemma linRootBound_pos {b : ℝ} (a : ℝ) (hb : b ≠ 0) : 0 < linRootBound a b := by
  unfold linRootBound
  split_ifs with ha
  · exact zero_lt_one
  · exact abs_pos.mpr (div_ne_zero ha hb)

private lemma add_mul_ne_zero_of_lt_linRootBound {a b t : ℝ} (hb : b ≠ 0) (ht0 : 0 < t)
    (ht : t < linRootBound a b) : a + t * b ≠ 0 := by
  intro heq
  unfold linRootBound at ht
  split_ifs at ht with ha
  · rw [ha, zero_add] at heq
    exact absurd heq (mul_ne_zero ht0.ne' hb)
  · have htb : t = -(a / b) := by
      rw [← neg_div]
      exact (eq_div_iff hb).mpr (by linarith)
    have htabs : t = |a / b| := by
      calc t = |t| := (abs_of_pos ht0).symm
        _ = |-(a / b)| := congrArg abs htb
        _ = |a / b| := abs_neg _
    exact ht.ne htabs

private lemma exists_pos_lt_forall {ι : Type*} [Finite ι] (g : ι → ℝ)
    (hg : ∀ x : ι, 0 < g x) : ∃ t : ℝ, 0 < t ∧ ∀ x : ι, t < g x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hE | hNE
  · exact ⟨1, zero_lt_one, fun x ↦ isEmptyElim x⟩
  · let m := Finset.univ.inf' Finset.univ_nonempty g
    have hm : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hg x
    exact ⟨m / 2, half_pos hm, fun x ↦
      (half_lt_self hm).trans_le (Finset.inf'_le g (Finset.mem_univ x))⟩

/-- Every planar $\ell_1$-Euclidean profile on a finite candidate set admits a Type 1
representation (`IsType1Rep`), i.e., a candidate embedding realizing all rankings in `R` whose
distinct candidate pairs all satisfy `0 < Δx`, `0 < Δy`, and `Δx ≠ Δy`. -/
theorem exists_isType1Rep_of_isEuclideanProfile_planeL1 {C : Type*} [Finite C]
    (R : Finset (StrictRanking C)) (hR : IsEuclideanProfile PlaneL1 R) :
    ∃ f : C → PlaneL1, IsType1Rep R f := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  obtain ⟨f₀, hf₀⟩ := (isEuclideanProfile_iff_exists_isCandidateRep PlaneL1 R).mp hR
  let m : ℕ := Fintype.card C
  let e : C ≃ Fin m := Fintype.equivFin C
  let u : C → PlaneL1 := fun c ↦
    planeL1Pt ((5 : ℝ) ^ (e c).1) ((5 : ℝ) ^ (m + (e c).1))
  let M : ℝ := 2 * (5 : ℝ) ^ (2 * m)
  have hM_pos : 0 < M := mul_pos (by norm_num) (pow_pos (by norm_num) (2 * m))
  have hu_norm : ∀ c : C, ‖u c‖ ≤ M := fun c ↦ by
    rw [norm_l1Space, Fin.sum_univ_two]
    simp only [u, planeL1Pt_zero, planeL1Pt_one]
    have hp1 : 0 < (5 : ℝ) ^ (e c).1 := pow_pos (by norm_num) _
    have hp2 : 0 < (5 : ℝ) ^ (m + (e c).1) := pow_pos (by norm_num) _
    rw [abs_of_pos hp1, abs_of_pos hp2]
    have hle1 : (5 : ℝ) ^ (e c).1 ≤ (5 : ℝ) ^ (2 * m) :=
      pow_le_pow_right₀ (by norm_num) (by have := (e c).2; omega)
    have hle2 : (5 : ℝ) ^ (m + (e c).1) ≤ (5 : ℝ) ^ (2 * m) :=
      pow_le_pow_right₀ (by norm_num) (by have := (e c).2; omega)
    dsimp only [M]; linarith
  let pairBound : C × C → ℝ := fun p ↦
    if p.1 = p.2 then 1
    else
      let dx₀ := f₀ p.1 0 - f₀ p.2 0
      let dy₀ := f₀ p.1 1 - f₀ p.2 1
      let bx := (5 : ℝ) ^ (e p.1).1 - (5 : ℝ) ^ (e p.2).1
      let by_ := (5 : ℝ) ^ (m + (e p.1).1) - (5 : ℝ) ^ (m + (e p.2).1)
      min (min (linRootBound dx₀ bx) (linRootBound dy₀ by_))
        (min (linRootBound (dx₀ + dy₀) (bx + by_)) (linRootBound (dx₀ - dy₀) (bx - by_)))
  have hpair_pos : ∀ p : C × C, 0 < pairBound p := fun ⟨c₁, c₂⟩ ↦ by
    dsimp only [pairBound]
    split_ifs with hce
    · exact zero_lt_one
    · have hidx_ne : (e c₁).1 ≠ (e c₂).1 := fun h ↦ hce (e.injective (Fin.ext h))
      obtain ⟨hbx, hby, hbplus, hbminus⟩ :=
        pow_five_slopes_ne_zero (e c₁).2 (e c₂).2 hidx_ne
      exact lt_min (lt_min (linRootBound_pos _ hbx) (linRootBound_pos _ hby))
        (lt_min (linRootBound_pos _ hbplus) (linRootBound_pos _ hbminus))
  let v : R → PlaneL1 := fun r ↦ (hf₀ r.1 r.2).choose
  have hv_mem : ∀ r : R, v r ∈ rankingArea f₀ r.1 := fun r ↦ (hf₀ r.1 r.2).choose_spec
  let rankBound : R × C × C → ℝ := fun q ↦
    if q.1.1.prefers q.2.1 q.2.2 then
      (‖v q.1 - f₀ q.2.2‖ - ‖v q.1 - f₀ q.2.1‖) / (2 * M)
    else 1
  have hrank_pos : ∀ q : R × C × C, 0 < rankBound q := fun ⟨r, c₁, c₂⟩ ↦ by
    dsimp only [rankBound]
    split_ifs with hpref
    · exact div_pos (sub_pos.mpr (hv_mem r c₁ c₂ hpref)) (by linarith)
    · exact zero_lt_one
  obtain ⟨t, ht0, ht_lt⟩ := exists_pos_lt_forall (Sum.elim pairBound rankBound) (fun x ↦ by
    rcases x with p | q
    · exact hpair_pos p
    · exact hrank_pos q)
  refine ⟨fun c ↦ f₀ c + t • u c, ⟨fun r hr ↦ ?_, fun c₁ c₂ hne ↦ ?_⟩⟩
  · refine ⟨v ⟨r, hr⟩, fun c₁ c₂ hpref ↦ ?_⟩
    have htr : t < rankBound (⟨r, hr⟩, c₁, c₂) := ht_lt (Sum.inr (⟨r, hr⟩, c₁, c₂))
    simp only [rankBound, hpref, ↓reduceIte] at htr
    have hgap : t * (2 * M) < ‖v ⟨r, hr⟩ - f₀ c₂‖ - ‖v ⟨r, hr⟩ - f₀ c₁‖ :=
      (lt_div_iff₀ (by linarith)).mp htr
    have hd1 : ‖v ⟨r, hr⟩ - (f₀ c₁ + t • u c₁)‖ ≤ ‖v ⟨r, hr⟩ - f₀ c₁‖ + t * M := by
      have heq : v ⟨r, hr⟩ - (f₀ c₁ + t • u c₁) = (v ⟨r, hr⟩ - f₀ c₁) - t • u c₁ := by abel
      rw [heq]
      calc ‖(v ⟨r, hr⟩ - f₀ c₁) - t • u c₁‖
          ≤ ‖v ⟨r, hr⟩ - f₀ c₁‖ + ‖t • u c₁‖ := norm_sub_le _ _
        _ = ‖v ⟨r, hr⟩ - f₀ c₁‖ + t * ‖u c₁‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        _ ≤ ‖v ⟨r, hr⟩ - f₀ c₁‖ + t * M := by nlinarith [hu_norm c₁]
    have hd2 : ‖v ⟨r, hr⟩ - f₀ c₂‖ ≤ ‖v ⟨r, hr⟩ - (f₀ c₂ + t • u c₂)‖ + t * M := by
      have heq : v ⟨r, hr⟩ - f₀ c₂ = (v ⟨r, hr⟩ - (f₀ c₂ + t • u c₂)) + t • u c₂ := by abel
      calc ‖v ⟨r, hr⟩ - f₀ c₂‖
          = ‖(v ⟨r, hr⟩ - (f₀ c₂ + t • u c₂)) + t • u c₂‖ := congrArg norm heq
        _ ≤ ‖v ⟨r, hr⟩ - (f₀ c₂ + t • u c₂)‖ + ‖t • u c₂‖ := norm_add_le _ _
        _ = ‖v ⟨r, hr⟩ - (f₀ c₂ + t • u c₂)‖ + t * ‖u c₂‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        _ ≤ ‖v ⟨r, hr⟩ - (f₀ c₂ + t • u c₂)‖ + t * M := by nlinarith [hu_norm c₂]
    linarith
  · have htp : t < pairBound (c₁, c₂) := ht_lt (Sum.inl (c₁, c₂))
    simp only [pairBound, hne, ↓reduceIte] at htp
    have hidx_ne : (e c₁).1 ≠ (e c₂).1 := fun h ↦ hne (e.injective (Fin.ext h))
    obtain ⟨hbx, hby, hbplus, hbminus⟩ :=
      pow_five_slopes_ne_zero (e c₁).2 (e c₂).2 hidx_ne
    have ht_x : t < linRootBound (f₀ c₁ 0 - f₀ c₂ 0)
        ((5 : ℝ) ^ (e c₁).1 - (5 : ℝ) ^ (e c₂).1) :=
      htp.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have ht_y : t < linRootBound (f₀ c₁ 1 - f₀ c₂ 1)
        ((5 : ℝ) ^ (m + (e c₁).1) - (5 : ℝ) ^ (m + (e c₂).1)) :=
      htp.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have ht_p : t < linRootBound ((f₀ c₁ 0 - f₀ c₂ 0) + (f₀ c₁ 1 - f₀ c₂ 1))
        (((5 : ℝ) ^ (e c₁).1 - (5 : ℝ) ^ (e c₂).1) +
          ((5 : ℝ) ^ (m + (e c₁).1) - (5 : ℝ) ^ (m + (e c₂).1))) :=
      htp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have ht_m : t < linRootBound ((f₀ c₁ 0 - f₀ c₂ 0) - (f₀ c₁ 1 - f₀ c₂ 1))
        (((5 : ℝ) ^ (e c₁).1 - (5 : ℝ) ^ (e c₂).1) -
          ((5 : ℝ) ^ (m + (e c₁).1) - (5 : ℝ) ^ (m + (e c₂).1))) :=
      htp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hdx_eq : (f₀ c₁ + t • u c₁) 0 - (f₀ c₂ + t • u c₂) 0 =
        (f₀ c₁ 0 - f₀ c₂ 0) + t * ((5 : ℝ) ^ (e c₁).1 - (5 : ℝ) ^ (e c₂).1) := by
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeL1Pt_zero]; ring
    have hdy_eq : (f₀ c₁ + t • u c₁) 1 - (f₀ c₂ + t • u c₂) 1 =
        (f₀ c₁ 1 - f₀ c₂ 1) + t * ((5 : ℝ) ^ (m + (e c₁).1) - (5 : ℝ) ^ (m + (e c₂).1)) := by
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeL1Pt_one]; ring
    have hdx_ne : (f₀ c₁ + t • u c₁) 0 - (f₀ c₂ + t • u c₂) 0 ≠ 0 := by
      rw [hdx_eq]; exact add_mul_ne_zero_of_lt_linRootBound hbx ht0 ht_x
    have hdy_ne : (f₀ c₁ + t • u c₁) 1 - (f₀ c₂ + t • u c₂) 1 ≠ 0 := by
      rw [hdy_eq]; exact add_mul_ne_zero_of_lt_linRootBound hby ht0 ht_y
    have hsum_ne : ((f₀ c₁ + t • u c₁) 0 - (f₀ c₂ + t • u c₂) 0) +
        ((f₀ c₁ + t • u c₁) 1 - (f₀ c₂ + t • u c₂) 1) ≠ 0 := by
      have heq : ((f₀ c₁ + t • u c₁) 0 - (f₀ c₂ + t • u c₂) 0) +
          ((f₀ c₁ + t • u c₁) 1 - (f₀ c₂ + t • u c₂) 1) =
          ((f₀ c₁ 0 - f₀ c₂ 0) + (f₀ c₁ 1 - f₀ c₂ 1)) +
            t * (((5 : ℝ) ^ (e c₁).1 - (5 : ℝ) ^ (e c₂).1) +
              ((5 : ℝ) ^ (m + (e c₁).1) - (5 : ℝ) ^ (m + (e c₂).1))) := by
        rw [hdx_eq, hdy_eq]; ring
      rw [heq]; exact add_mul_ne_zero_of_lt_linRootBound hbplus ht0 ht_p
    have hdiff_ne : ((f₀ c₁ + t • u c₁) 0 - (f₀ c₂ + t • u c₂) 0) -
        ((f₀ c₁ + t • u c₁) 1 - (f₀ c₂ + t • u c₂) 1) ≠ 0 := by
      have heq : ((f₀ c₁ + t • u c₁) 0 - (f₀ c₂ + t • u c₂) 0) -
          ((f₀ c₁ + t • u c₁) 1 - (f₀ c₂ + t • u c₂) 1) =
          ((f₀ c₁ 0 - f₀ c₂ 0) - (f₀ c₁ 1 - f₀ c₂ 1)) +
            t * (((5 : ℝ) ^ (e c₁).1 - (5 : ℝ) ^ (e c₂).1) -
              ((5 : ℝ) ^ (m + (e c₁).1) - (5 : ℝ) ^ (m + (e c₂).1))) := by
        rw [hdx_eq, hdy_eq]; ring
      rw [heq]; exact add_mul_ne_zero_of_lt_linRootBound hbminus ht0 ht_m
    rw [isType1Pair_iff]
    refine ⟨abs_pos.mpr hdx_ne, abs_pos.mpr hdy_ne, fun habs ↦ ?_⟩
    rcases abs_eq_abs.mp habs with heq | heq
    · exact hdiff_ne (sub_eq_zero.mpr heq)
    · exact hsum_ne (by linarith)

/-- Voter-indexed counterpart of `exists_isType1Rep_of_isEuclideanProfile_planeL1`: every planar
$\ell_1$-Euclidean voter-indexed profile admits a Euclidean representation in which all distinct
candidate pairs form Type 1 pairs. -/
theorem exists_isType1Rep_of_isVoterEuclidean_planeL1 {V C : Type*} [Finite V] [Finite C]
    (P : V → StrictRanking C) (hP : IsVoterEuclidean PlaneL1 P) :
    ∃ (fV : V → PlaneL1) (fC : C → PlaneL1),
      IsVoterEuclideanRep PlaneL1 P fV fC ∧
        ∀ ⦃c₁ c₂ : C⦄, c₁ ≠ c₂ → IsType1Pair (fC c₁) (fC c₂) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hR : IsEuclideanProfile PlaneL1 (Finset.univ.image P) :=
    (isVoterEuclidean_iff_isEuclideanProfile_image P).mp hP
  obtain ⟨fC, hfC_rep, hfC_type1⟩ :=
    exists_isType1Rep_of_isEuclideanProfile_planeL1 (Finset.univ.image P) hR
  have hv_ne : ∀ v : V, (rankingArea fC (P v)).Nonempty := fun v ↦
    hfC_rep (P v) (Finset.mem_image_of_mem P (Finset.mem_univ v))
  exact ⟨fun v ↦ (hv_ne v).choose, fC,
    fun v c₁ c₂ hc ↦ (hv_ne v).choose_spec c₁ c₂ hc, hfC_type1⟩

/-! ### Four-Subtype Classification of Type 1 Hypersurfaces and Diagonal Equations -/

/-- Coordinate characterization of `IsTypeHMinus`. -/
@[simp] theorem isTypeHMinus_iff (p q : PlaneL1) :
    IsTypeHMinus p q ↔
      0 < |p 0 - q 0| ∧ |p 0 - q 0| < |p 1 - q 1| ∧ 0 < (p 0 - q 0) * (p 1 - q 1) := Iff.rfl

/-- Coordinate characterization of `IsTypeVMinus`. -/
@[simp] theorem isTypeVMinus_iff (p q : PlaneL1) :
    IsTypeVMinus p q ↔
      0 < |p 1 - q 1| ∧ |p 1 - q 1| < |p 0 - q 0| ∧ 0 < (p 0 - q 0) * (p 1 - q 1) := Iff.rfl

/-- Coordinate characterization of `IsTypeHPlus`. -/
@[simp] theorem isTypeHPlus_iff (p q : PlaneL1) :
    IsTypeHPlus p q ↔
      0 < |p 0 - q 0| ∧ |p 0 - q 0| < |p 1 - q 1| ∧ (p 0 - q 0) * (p 1 - q 1) < 0 := Iff.rfl

/-- Coordinate characterization of `IsTypeVPlus`. -/
@[simp] theorem isTypeVPlus_iff (p q : PlaneL1) :
    IsTypeVPlus p q ↔
      0 < |p 1 - q 1| ∧ |p 1 - q 1| < |p 0 - q 0| ∧ (p 0 - q 0) * (p 1 - q 1) < 0 := Iff.rfl

/-- Symmetry of `IsTypeHMinus`. -/
theorem IsTypeHMinus.symm {p q : PlaneL1} (h : IsTypeHMinus p q) : IsTypeHMinus q p := by
  rcases h with ⟨hx, hxy, hprod⟩
  rw [isTypeHMinus_iff, abs_sub_comm (q 0), abs_sub_comm (q 1)]
  exact ⟨hx, hxy, by nlinarith⟩

/-- Symmetry of `IsTypeVMinus`. -/
theorem IsTypeVMinus.symm {p q : PlaneL1} (h : IsTypeVMinus p q) : IsTypeVMinus q p := by
  rcases h with ⟨hy, hyx, hprod⟩
  rw [isTypeVMinus_iff, abs_sub_comm (q 1), abs_sub_comm (q 0)]
  exact ⟨hy, hyx, by nlinarith⟩

/-- Symmetry of `IsTypeHPlus`. -/
theorem IsTypeHPlus.symm {p q : PlaneL1} (h : IsTypeHPlus p q) : IsTypeHPlus q p := by
  rcases h with ⟨hx, hxy, hprod⟩
  rw [isTypeHPlus_iff, abs_sub_comm (q 0), abs_sub_comm (q 1)]
  exact ⟨hx, hxy, by nlinarith⟩

/-- Symmetry of `IsTypeVPlus`. -/
theorem IsTypeVPlus.symm {p q : PlaneL1} (h : IsTypeVPlus p q) : IsTypeVPlus q p := by
  rcases h with ⟨hy, hyx, hprod⟩
  rw [isTypeVPlus_iff, abs_sub_comm (q 1), abs_sub_comm (q 0)]
  exact ⟨hy, hyx, by nlinarith⟩

/-- Every `IsTypeHMinus` pair is a horizontal pair. -/
theorem IsTypeHMinus.isHorizontalPair {p q : PlaneL1} (h : IsTypeHMinus p q) :
    IsHorizontalPair p q := h.2.1

/-- Every `IsTypeHPlus` pair is a horizontal pair. -/
theorem IsTypeHPlus.isHorizontalPair {p q : PlaneL1} (h : IsTypeHPlus p q) :
    IsHorizontalPair p q := h.2.1

/-- Every `IsTypeVMinus` pair is a vertical pair. -/
theorem IsTypeVMinus.isVerticalPair {p q : PlaneL1} (h : IsTypeVMinus p q) :
    IsVerticalPair p q := h.2.1

/-- Every `IsTypeVPlus` pair is a vertical pair. -/
theorem IsTypeVPlus.isVerticalPair {p q : PlaneL1} (h : IsTypeVPlus p q) :
    IsVerticalPair p q := h.2.1

/-- `IsTypeHMinus` and `IsTypeVMinus` are mutually exclusive. -/
theorem IsTypeHMinus.not_isTypeVMinus {p q : PlaneL1} (h : IsTypeHMinus p q) :
    ¬ IsTypeVMinus p q := fun hv ↦ lt_asymm h.2.1 hv.2.1

/-- `IsTypeHMinus` and `IsTypeHPlus` are mutually exclusive. -/
theorem IsTypeHMinus.not_isTypeHPlus {p q : PlaneL1} (h : IsTypeHMinus p q) :
    ¬ IsTypeHPlus p q := fun hp ↦ lt_asymm h.2.2 hp.2.2

/-- `IsTypeHMinus` and `IsTypeVPlus` are mutually exclusive. -/
theorem IsTypeHMinus.not_isTypeVPlus {p q : PlaneL1} (h : IsTypeHMinus p q) :
    ¬ IsTypeVPlus p q := fun hv ↦ lt_asymm h.2.1 hv.2.1

/-- `IsTypeVMinus` and `IsTypeHPlus` are mutually exclusive. -/
theorem IsTypeVMinus.not_isTypeHPlus {p q : PlaneL1} (h : IsTypeVMinus p q) :
    ¬ IsTypeHPlus p q := fun hp ↦ lt_asymm h.2.1 hp.2.1

/-- `IsTypeVMinus` and `IsTypeVPlus` are mutually exclusive. -/
theorem IsTypeVMinus.not_isTypeVPlus {p q : PlaneL1} (h : IsTypeVMinus p q) :
    ¬ IsTypeVPlus p q := fun hv ↦ lt_asymm h.2.2 hv.2.2

/-- `IsTypeHPlus` and `IsTypeVPlus` are mutually exclusive. -/
theorem IsTypeHPlus.not_isTypeVPlus {p q : PlaneL1} (h : IsTypeHPlus p q) :
    ¬ IsTypeVPlus p q := fun hv ↦ lt_asymm h.2.1 hv.2.1

/-- Exhaustive partition of `IsType1Pair` into the four subtypes `IsTypeHMinus`, `IsTypeVMinus`,
`IsTypeHPlus`, and `IsTypeVPlus`. -/
theorem isType1Pair_iff_four_types (p q : PlaneL1) :
    IsType1Pair p q ↔
      IsTypeHMinus p q ∨ IsTypeVMinus p q ∨ IsTypeHPlus p q ∨ IsTypeVPlus p q := by
  rw [isType1Pair_iff, isTypeHMinus_iff, isTypeVMinus_iff, isTypeHPlus_iff, isTypeVPlus_iff]
  constructor
  · rintro ⟨hx, hy, hne⟩
    have hprod_ne : (p 0 - q 0) * (p 1 - q 1) ≠ 0 :=
      mul_ne_zero (abs_pos.mp hx) (abs_pos.mp hy)
    rcases lt_or_gt_of_ne hne with hxy | hyx <;> rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hxy, hneg⟩))
    · exact Or.inl ⟨hx, hxy, hpos⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hy, hyx, hneg⟩))
    · exact Or.inr (Or.inl ⟨hy, hyx, hpos⟩)
  · rintro (⟨hx, hxy, _⟩ | ⟨hy, hyx, _⟩ | ⟨hx, hxy, _⟩ | ⟨hy, hyx, _⟩)
    · exact ⟨hx, hx.trans hxy, hxy.ne⟩
    · exact ⟨hy.trans hyx, hy, hyx.ne'⟩
    · exact ⟨hx, hx.trans hxy, hxy.ne⟩
    · exact ⟨hy.trans hyx, hy, hyx.ne'⟩

/-- For a vertical minus (`IsTypeVMinus`) pair `(p, q)`, every point `z` on the middle segment
`[vertUpperCorner p q, vertLowerCorner p q]` lies on the minus diagonal
`z 0 + z 1 = (p 0 + p 1 + q 0 + q 1) / 2`. -/
theorem add_coords_eq_of_mem_segment_vert_minus {p q z : PlaneL1} (h : IsTypeVMinus p q)
    (hz : z ∈ segment ℝ (vertUpperCorner p q) (vertLowerCorner p q)) :
    z 0 + z 1 = (p 0 + p 1 + q 0 + q 1) / 2 := by
  suffices hlt_case : ∀ {a b : PlaneL1}, a 0 < b 0 → IsTypeVMinus a b →
      z ∈ segment ℝ (vertUpperCorner a b) (vertLowerCorner a b) →
      z 0 + z 1 = (a 0 + a 1 + b 0 + b 1) / 2 by
    have hne0 : p 0 ≠ q 0 := sub_ne_zero.mp (abs_pos.mp (h.1.trans h.2.1))
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact hlt_case hlt h hz
    · rw [vertUpperCorner_comm, vertLowerCorner_comm] at hz
      have heq := hlt_case hgt h.symm hz
      linarith
  intro a b hab hv hzs
  have hprod : 0 < (a 0 - b 0) * (a 1 - b 1) := hv.2.2
  have ha1 : a 1 < b 1 := by nlinarith
  rw [segment_eq_image] at hzs
  rcases hzs with ⟨θ, _, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vertUpperCorner_zero_of_lt hab,
    vertLowerCorner_zero_of_lt hab, vertUpperCorner_one, vertLowerCorner_one,
    max_eq_right ha1.le, min_eq_left ha1.le]
  ring

/-- For a vertical plus (`IsTypeVPlus`) pair `(p, q)`, every point `z` on the middle segment
`[vertUpperCorner p q, vertLowerCorner p q]` lies on the plus diagonal
`z 0 - z 1 = (p 0 - p 1 + q 0 - q 1) / 2`. -/
theorem sub_coords_eq_of_mem_segment_vert_plus {p q z : PlaneL1} (h : IsTypeVPlus p q)
    (hz : z ∈ segment ℝ (vertUpperCorner p q) (vertLowerCorner p q)) :
    z 0 - z 1 = (p 0 - p 1 + q 0 - q 1) / 2 := by
  suffices hlt_case : ∀ {a b : PlaneL1}, a 0 < b 0 → IsTypeVPlus a b →
      z ∈ segment ℝ (vertUpperCorner a b) (vertLowerCorner a b) →
      z 0 - z 1 = (a 0 - a 1 + b 0 - b 1) / 2 by
    have hne0 : p 0 ≠ q 0 := sub_ne_zero.mp (abs_pos.mp (h.1.trans h.2.1))
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact hlt_case hlt h hz
    · rw [vertUpperCorner_comm, vertLowerCorner_comm] at hz
      have heq := hlt_case hgt h.symm hz
      linarith
  intro a b hab hv hzs
  have hprod : (a 0 - b 0) * (a 1 - b 1) < 0 := hv.2.2
  have hb1 : b 1 < a 1 := by nlinarith
  rw [segment_eq_image] at hzs
  rcases hzs with ⟨θ, _, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vertUpperCorner_zero_of_lt hab,
    vertLowerCorner_zero_of_lt hab, vertUpperCorner_one, vertLowerCorner_one,
    max_eq_left hb1.le, min_eq_right hb1.le]
  ring

/-- For a horizontal minus (`IsTypeHMinus`) pair `(p, q)`, every point `z` on the middle segment
`[horizLeftCorner p q, horizRightCorner p q]` lies on the minus diagonal
`z 0 + z 1 = (p 0 + p 1 + q 0 + q 1) / 2`. -/
theorem add_coords_eq_of_mem_segment_horiz_minus {p q z : PlaneL1} (h : IsTypeHMinus p q)
    (hz : z ∈ segment ℝ (horizLeftCorner p q) (horizRightCorner p q)) :
    z 0 + z 1 = (p 0 + p 1 + q 0 + q 1) / 2 := by
  have hv : IsTypeVMinus (planeL1Swap p) (planeL1Swap q) := by
    rw [isTypeVMinus_iff, planeL1Swap_zero, planeL1Swap_one, planeL1Swap_zero, planeL1Swap_one]
    exact ⟨h.1, h.2.1, by nlinarith [h.2.2]⟩
  have hzs : planeL1Swap z ∈
      segment ℝ (vertUpperCorner (planeL1Swap p) (planeL1Swap q))
        (vertLowerCorner (planeL1Swap p) (planeL1Swap q)) := by
    rw [segment_symm ℝ (vertUpperCorner _ _) (vertLowerCorner _ _)]
    have himg : planeL1Swap z ∈
        planeL1Swap '' segment ℝ (horizLeftCorner p q) (horizRightCorner p q) := ⟨z, hz, rfl⟩
    rwa [image_planeL1Swap_segment, horizLeftCorner_def, horizRightCorner_def,
      planeL1Swap_planeL1Swap, planeL1Swap_planeL1Swap] at himg
  have heq := add_coords_eq_of_mem_segment_vert_minus hv hzs
  simp only [planeL1Swap_zero, planeL1Swap_one] at heq
  linarith

/-- For a horizontal plus (`IsTypeHPlus`) pair `(p, q)`, every point `z` on the middle segment
`[horizLeftCorner p q, horizRightCorner p q]` lies on the plus diagonal
`z 0 - z 1 = (p 0 - p 1 + q 0 - q 1) / 2`. -/
theorem sub_coords_eq_of_mem_segment_horiz_plus {p q z : PlaneL1} (h : IsTypeHPlus p q)
    (hz : z ∈ segment ℝ (horizLeftCorner p q) (horizRightCorner p q)) :
    z 0 - z 1 = (p 0 - p 1 + q 0 - q 1) / 2 := by
  have hv : IsTypeVPlus (planeL1Swap p) (planeL1Swap q) := by
    rw [isTypeVPlus_iff, planeL1Swap_zero, planeL1Swap_one, planeL1Swap_zero, planeL1Swap_one]
    exact ⟨h.1, h.2.1, by nlinarith [h.2.2]⟩
  have hzs : planeL1Swap z ∈
      segment ℝ (vertUpperCorner (planeL1Swap p) (planeL1Swap q))
        (vertLowerCorner (planeL1Swap p) (planeL1Swap q)) := by
    rw [segment_symm ℝ (vertUpperCorner _ _) (vertLowerCorner _ _)]
    have himg : planeL1Swap z ∈
        planeL1Swap '' segment ℝ (horizLeftCorner p q) (horizRightCorner p q) := ⟨z, hz, rfl⟩
    rwa [image_planeL1Swap_segment, horizLeftCorner_def, horizRightCorner_def,
      planeL1Swap_planeL1Swap, planeL1Swap_planeL1Swap] at himg
  have heq := sub_coords_eq_of_mem_segment_vert_plus hv hzs
  simp only [planeL1Swap_zero, planeL1Swap_one] at heq
  linarith

/-! ### Non-Convexity of Preference Ranking Areas under $\ell_1$ and $\ell_\infty$ -/

/-- Under the planar $\ell_1$ norm, preference ranking areas are not necessarily convex. -/
theorem exists_not_convex_rankingArea_planeL1 :
    ∃ (f : Fin 2 → PlaneL1) (r : StrictRanking (Fin 2)), ¬ Convex ℝ (rankingArea f r) := by
  let f : Fin 2 → PlaneL1 := ![planeL1Pt 3 3, planeL1Pt 7 5]
  let r : StrictRanking (Fin 2) := rankingOfEquiv (Equiv.refl (Fin 2))
  refine ⟨f, r, fun hconv ↦ ?_⟩
  let x : PlaneL1 := planeL1Pt 5 3
  let y : PlaneL1 := planeL1Pt 3 9
  have hx : x ∈ rankingArea f r := by
    intro c₁ c₂ hpref
    fin_cases c₁ <;> fin_cases c₂ <;> simp [r] at hpref
    rw [norm_sub_planeL1, norm_sub_planeL1]
    norm_num [x, f]
  have hy : y ∈ rankingArea f r := by
    intro c₁ c₂ hpref
    fin_cases c₁ <;> fin_cases c₂ <;> simp [r] at hpref
    rw [norm_sub_planeL1, norm_sub_planeL1]
    norm_num [y, f]
  have hm := hconv hx hy (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have h01 : r.prefers 0 1 := by simp [r]
  have hlt : ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) - f 0‖ <
      ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) - f 1‖ := hm 0 1 h01
  rw [norm_sub_planeL1, norm_sub_planeL1] at hlt
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, y, f, Matrix.cons_val_zero,
    Matrix.cons_val_one, planeL1Pt_zero, planeL1Pt_one] at hlt
  norm_num at hlt

/-- Under the planar $\ell_\infty$ norm, preference ranking areas are not necessarily convex. -/
theorem exists_not_convex_rankingArea_planeLInf :
    ∃ (f : Fin 2 → PlaneLInf) (r : StrictRanking (Fin 2)), ¬ Convex ℝ (rankingArea f r) := by
  obtain ⟨f, r, hnot⟩ := exists_not_convex_rankingArea_planeL1
  refine ⟨planeL1EquivLInf ∘ f, r, fun hconv ↦ hnot fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hex : planeL1EquivLInf x ∈ rankingArea (planeL1EquivLInf ∘ f) r := fun c₁ c₂ hc ↦ by
    simpa only [Function.comp_apply, ← map_sub, planeL1EquivLInf.norm_map] using hx c₁ c₂ hc
  have hey : planeL1EquivLInf y ∈ rankingArea (planeL1EquivLInf ∘ f) r := fun c₁ c₂ hc ↦ by
    simpa only [Function.comp_apply, ← map_sub, planeL1EquivLInf.norm_map] using hy c₁ c₂ hc
  have hem := hconv hex hey ha hb hab
  intro c₁ c₂ hc
  have hlt := hem c₁ c₂ hc
  rwa [Function.comp_apply, Function.comp_apply, ← map_smul, ← map_smul, ← map_add, ← map_sub,
    ← map_sub, planeL1EquivLInf.norm_map, planeL1EquivLInf.norm_map] at hlt

/-! ### Planar $\ell_1$ Realizations for Three and Four Candidates -/

private lemma ex1_l1_step (f : Fin 3 → PlaneL1) (σ : Fin 3 ≃ Fin 3) {a b c : Fin 3}
    (ha : σ 0 = a) (hb : σ 1 = b) (hc : σ 2 = c) (x y : ℝ)
    (h1 : |x - f a 0| + |y - f a 1| < |x - f b 0| + |y - f b 1|)
    (h2 : |x - f b 0| + |y - f b 1| < |x - f c 0| + |y - f c 1|) :
    (rankingArea f (rankingOfEquiv σ)).Nonempty := by
  refine ⟨planeL1Pt x y, fun c₁ c₂ hpref ↦ ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective c₁
  obtain ⟨j, rfl⟩ := σ.surjective c₂
  rw [prefers_rankingOfEquiv_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hpref
  have hlt1 : ‖planeL1Pt x y - f (σ 0)‖ < ‖planeL1Pt x y - f (σ 1)‖ := by
    rw [norm_sub_planeL1, norm_sub_planeL1, ha, hb]
    simpa only [planeL1Pt_zero, planeL1Pt_one] using h1
  have hlt2 : ‖planeL1Pt x y - f (σ 1)‖ < ‖planeL1Pt x y - f (σ 2)‖ := by
    rw [norm_sub_planeL1, norm_sub_planeL1, hb, hc]
    simpa only [planeL1Pt_zero, planeL1Pt_one] using h2
  fin_cases i <;> fin_cases j <;> simp at hpref
  · exact hlt1
  · exact hlt1.trans hlt2
  · exact hlt2

/-- The complete profile of all 6 strict rankings on 3 candidates is Euclidean in `PlaneL1`. -/
theorem isEuclideanProfile_planeL1_univ_fin3 :
    IsEuclideanProfile PlaneL1 (Finset.univ : Finset (StrictRanking (Fin 3))) := by
  rw [isEuclideanProfile_iff_exists_isCandidateRep]
  let f : Fin 3 → PlaneL1 := ![planeL1Pt 3 3, planeL1Pt 8 6, planeL1Pt 6 2]
  refine ⟨f, fun r _ ↦ ?_⟩
  let σ : Fin 3 ≃ Fin 3 := strictRankingEquiv r
  rw [(strictRankingEquiv.symm_apply_apply r).symm]
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize hs0 : σ 0 = s0 at h01 h02 ⊢
  generalize hs1 : σ 1 = s1 at h01 h12 ⊢
  generalize hs2 : σ 2 = s2 at h02 h12 ⊢
  fin_cases s0 <;> fin_cases s1 <;> fin_cases s2 <;>
    simp only [ne_eq, not_true_eq_false] at h01 h02 h12
  · exact ex1_l1_step f σ hs0 hs1 hs2 2 8 (by norm_num [f]) (by norm_num [f])
  · exact ex1_l1_step f σ hs0 hs1 hs2 2 (9 / 2) (by norm_num [f]) (by norm_num [f])
  · exact ex1_l1_step f σ hs0 hs1 hs2 (9 / 2) 9 (by norm_num [f]) (by norm_num [f])
  · exact ex1_l1_step f σ hs0 hs1 hs2 9 8 (by norm_num [f]) (by norm_num [f])
  · exact ex1_l1_step f σ hs0 hs1 hs2 (11 / 2) 1 (by norm_num [f]) (by norm_num [f])
  · exact ex1_l1_step f σ hs0 hs1 hs2 9 2 (by norm_num [f]) (by norm_num [f])

private lemma isEuclideanProfile_of_card_le_three_of_univ_fin3
    {E : Type*} [SeminormedAddCommGroup E] [Nonempty E]
    (huniv : IsEuclideanProfile E (Finset.univ : Finset (StrictRanking (Fin 3))))
    {C : Type*} [Fintype C] (hC : Fintype.card C ≤ 3) (R : Finset (StrictRanking C)) :
    IsEuclideanProfile E R := by
  obtain ⟨f₃, hf₃⟩ := (isEuclideanProfile_iff_exists_isCandidateRep E _).mp huniv
  rcases Nat.lt_or_eq_of_le hC with hlt3 | hm3
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt3) with hlt2 | hm2
    · have hle1 : Fintype.card C ≤ 1 := Nat.le_of_lt_succ hlt2
      have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hle1
      rw [isEuclideanProfile_iff_exists_isCandidateRep]
      exact ⟨fun _ ↦ Classical.arbitrary E, fun r _ ↦
        ⟨Classical.arbitrary E, fun c₁ c₂ h ↦ absurd (Subsingleton.elim c₁ c₂) (r.prefers_ne h)⟩⟩
    · let e : C ≃ Fin 2 := Fintype.equivFinOfCardEq hm2
      rw [isEuclideanProfile_iff_exists_isCandidateRep]
      refine ⟨fun c ↦ f₃ (Fin.castSucc (e c)), fun r _ ↦ ?_⟩
      rcases r.prefers_trichotomous (e.symm 0) (e.symm 1) with h01 | heq | h10
      · obtain ⟨v, hv⟩ := hf₃ (rankingOfEquiv (Equiv.refl (Fin 3))) (Finset.mem_univ _)
        refine ⟨v, fun c₁ c₂ hc ↦ ?_⟩
        obtain ⟨i, rfl⟩ := e.symm.surjective c₁
        obtain ⟨j, rfl⟩ := e.symm.surjective c₂
        fin_cases i <;> fin_cases j
        · exact absurd hc (r.prefers_irrefl _)
        · simpa using hv 0 1 ((prefers_rankingOfEquiv_iff _ _ _).mpr (by decide))
        · exact absurd hc (r.prefers_asymm h01)
        · exact absurd hc (r.prefers_irrefl _)
      · exact absurd (e.symm.injective heq) (by decide)
      · obtain ⟨v, hv⟩ := hf₃ (rankingOfEquiv (Equiv.swap 0 1)) (Finset.mem_univ _)
        refine ⟨v, fun c₁ c₂ hc ↦ ?_⟩
        obtain ⟨i, rfl⟩ := e.symm.surjective c₁
        obtain ⟨j, rfl⟩ := e.symm.surjective c₂
        fin_cases i <;> fin_cases j
        · exact absurd hc (r.prefers_irrefl _)
        · exact absurd hc (r.prefers_asymm h10)
        · simpa using hv 1 0 ((prefers_rankingOfEquiv_iff _ _ _).mpr (by decide))
        · exact absurd hc (r.prefers_irrefl _)
  · let e : C ≃ Fin 3 := Fintype.equivFinOfCardEq hm3
    exact IsEuclideanProfile.of_isIsoToSubprofile ⟨e, fun _ _ ↦ Finset.mem_univ _⟩ huniv

/-- Every profile on at most 3 candidates is Euclidean in `PlaneL1`. -/
theorem isEuclideanProfile_planeL1_of_card_le_three {C : Type*} [Fintype C]
    (hC : Fintype.card C ≤ 3) (R : Finset (StrictRanking C)) :
    IsEuclideanProfile PlaneL1 R :=
  isEuclideanProfile_of_card_le_three_of_univ_fin3 isEuclideanProfile_planeL1_univ_fin3 hC R

/-- Every profile on at most 3 candidates is Euclidean in `PlaneLInf`. -/
theorem isEuclideanProfile_planeLInf_of_card_le_three {C : Type*} [Fintype C]
    (hC : Fintype.card C ≤ 3) (R : Finset (StrictRanking C)) :
    IsEuclideanProfile PlaneLInf R :=
  (isEuclideanProfile_planeL1_iff_planeLInf R).mp
    (isEuclideanProfile_planeL1_of_card_le_three hC R)

/-- Every profile on at most 3 candidates is Euclidean in `PlaneL2`. -/
theorem isEuclideanProfile_planeL2_of_card_le_three {C : Type*} [Fintype C]
    (hC : Fintype.card C ≤ 3) (R : Finset (StrictRanking C)) :
    IsEuclideanProfile PlaneL2 R :=
  isEuclideanProfile_of_card_le_three_of_univ_fin3 isEuclideanProfile_planeL2_univ_fin3 hC R

private lemma prefers_example2Rank_iff (i : Fin 9) (c₁ c₂ : Fin 4) :
    (example2Rank i).prefers c₁ c₂ ↔
      ∃ j₁ j₂ : Fin 4, example2Tuple i j₁ = c₁ ∧ example2Tuple i j₂ = c₂ ∧ j₁ < j₂ :=
  prefers_rankingOfTuple_iff (example2Tuple i) _ c₁ c₂

private lemma ex2_l1_step (f : Fin 4 → PlaneL1) (i : Fin 9) {t : Fin 4 → Fin 4}
    (ht : example2Tuple i = t) (x y : ℝ)
    (h01 : |x - f (t 0) 0| + |y - f (t 0) 1| < |x - f (t 1) 0| + |y - f (t 1) 1|)
    (h12 : |x - f (t 1) 0| + |y - f (t 1) 1| < |x - f (t 2) 0| + |y - f (t 2) 1|)
    (h23 : |x - f (t 2) 0| + |y - f (t 2) 1| < |x - f (t 3) 0| + |y - f (t 3) 1|) :
    (rankingArea f (example2Rank i)).Nonempty := by
  refine ⟨planeL1Pt x y, fun c₁ c₂ hpref ↦ ?_⟩
  rw [prefers_example2Rank_iff, ht] at hpref
  rcases hpref with ⟨j₁, j₂, rfl, rfl, hlt⟩
  have hn01 : ‖planeL1Pt x y - f (t 0)‖ < ‖planeL1Pt x y - f (t 1)‖ := by
    rw [norm_sub_planeL1, norm_sub_planeL1]
    simpa only [planeL1Pt_zero, planeL1Pt_one] using h01
  have hn12 : ‖planeL1Pt x y - f (t 1)‖ < ‖planeL1Pt x y - f (t 2)‖ := by
    rw [norm_sub_planeL1, norm_sub_planeL1]
    simpa only [planeL1Pt_zero, planeL1Pt_one] using h12
  have hn23 : ‖planeL1Pt x y - f (t 2)‖ < ‖planeL1Pt x y - f (t 3)‖ := by
    rw [norm_sub_planeL1, norm_sub_planeL1]
    simpa only [planeL1Pt_zero, planeL1Pt_one] using h23
  fin_cases j₁ <;> fin_cases j₂ <;> simp at hlt
  · exact hn01
  · exact hn01.trans hn12
  · exact (hn01.trans hn12).trans hn23
  · exact hn12
  · exact hn12.trans hn23
  · exact hn23

/-- The 9-ranking, 4-candidate profile `example2Profile` is Euclidean in `PlaneL1`. -/
theorem isEuclideanProfile_planeL1_example2 :
    IsEuclideanProfile PlaneL1 example2Profile := by
  rw [isEuclideanProfile_iff_exists_isCandidateRep]
  let f : Fin 4 → PlaneL1 := ![planeL1Pt 4 1, planeL1Pt 1 6, planeL1Pt 6 8, planeL1Pt 8 2]
  refine ⟨f, fun r hr ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (mem_example2Profile_iff r).mp hr
  fin_cases i
  · exact ex2_l1_step f 0 (t := ![3, 2, 0, 1]) rfl (17 / 2) (17 / 4)
      (by norm_num [f]) (by norm_num [f]) (by norm_num [f])
  · exact ex2_l1_step f 1 (t := ![2, 3, 0, 1]) rfl 6 (9 / 2)
      (by norm_num [f]) (by norm_num [f]) (by norm_num [f])
  · exact ex2_l1_step f 2 (t := ![3, 2, 1, 0]) rfl (17 / 2) (11 / 2)
      (by norm_num [f]) (by norm_num [f]) (by norm_num [f])
  · exact ex2_l1_step f 3 (t := ![2, 3, 1, 0]) rfl (67 / 10) (11 / 2)
      (by norm_num [f]) (by norm_num [f]) (by norm_num [f])
  · exact ex2_l1_step f 4 (t := ![1, 0, 3, 2]) rfl 1 (13 / 4)
      (by norm_num [f]) (by norm_num [f]) (by norm_num [f])
  · exact ex2_l1_step f 5 (t := ![1, 0, 2, 3]) rfl (3 / 2) (19 / 4)
      (by norm_num [f]) (by norm_num [f]) (by norm_num [f])
  · exact ex2_l1_step f 6 (t := ![0, 1, 3, 2]) rfl (29 / 10) (13 / 4)
      (by norm_num [f]) (by norm_num [f]) (by norm_num [f])
  · exact ex2_l1_step f 7 (t := ![0, 1, 2, 3]) rfl 4 (9 / 2)
      (by norm_num [f]) (by norm_num [f]) (by norm_num [f])
  · exact ex2_l1_step f 8 (t := ![1, 2, 0, 3]) rfl (3 / 2) 7
      (by norm_num [f]) (by norm_num [f]) (by norm_num [f])

/-- Planar separation between $\ell_1$ and $\ell_2$: `example2Profile` is Euclidean in `PlaneL1`
but not Euclidean in `PlaneL2`. -/
theorem isEuclideanProfile_planeL1_and_not_planeL2_example2 :
    IsEuclideanProfile PlaneL1 example2Profile ∧
      ¬ IsEuclideanProfile PlaneL2 example2Profile :=
  ⟨isEuclideanProfile_planeL1_example2, not_isEuclideanProfile_planeL2_example2⟩

end Papers.arxiv_2202_03185
