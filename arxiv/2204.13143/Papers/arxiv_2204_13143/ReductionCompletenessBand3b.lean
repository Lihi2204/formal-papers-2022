module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.ReductionCompletenessBand3a

/-!
# Band-3 Completeness Coverage, Part 2 (`arXiv:2204.13143`)

Proves the right-half Band-3 coverage subcases (`sub3c` through `sub3e`), covering `(xv11, xF]`,
`(xF, xv14]`, and the inter-gadget gaps `(xv14(k), bx(k + 1)]`.

## Main results

* `Papers.arxiv_2204_13143.band3_cover_sub3c_true`,
  `Papers.arxiv_2204_13143.band3_cover_sub3c_lastSrc`,
  `Papers.arxiv_2204_13143.band3_cover_sub3d_true`,
  `Papers.arxiv_2204_13143.band3_cover_sub3d_false`,
  `Papers.arxiv_2204_13143.band3_cover_sub3e`: right-half Band-3 coverage lemmas.
-/

public section

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

private theorem lineHeightLoc_at_le {r : ℕ} {g q : EuclideanSpace ℝ (Fin 2)} {xP B : ℝ}
    (hgq : g 0 < q 0)
    (hnum : yLoc r (g 1) * (q 0 - xP) + yLoc r (q 1) * (xP - g 0) ≤ B * (q 0 - g 0)) :
    lineHeightLoc r g q xP ≤ B := by
  have hden := sub_pos.mpr hgq
  have hnum_eq : lineHeightLoc r g q xP * (q 0 - g 0) =
      yLoc r (g 1) * (q 0 - xP) + yLoc r (q 1) * (xP - g 0) := by
    simp only [lineHeightLoc_eq]; field_simp [hden.ne']; ring
  nlinarith only [hnum_eq, hnum, hden]

private theorem no_mainCh_between_gadk {n r k : ℕ} {ψ : CNF ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n) {a b : ℝ}
    (ha : gadBx n r k ≤ a) (hb : b ≤ gadBx n r k + 605 * (n : ℝ))
    (h1 : a < gadBx n r k → b ≤ gadBx n r k)
    (h2 : a < gadBx n r k + (redEta n : ℝ) → b ≤ gadBx n r k + (redEta n : ℝ))
    (h3 : a < gadBx n r k + 600 * (n : ℝ) - 1 → b ≤ gadBx n r k + 600 * (n : ℝ) - 1)
    (h4 : a < gadBx n r k + 600 * (n : ℝ) - 1 + (redEta n : ℝ) →
        b ≤ gadBx n r k + 600 * (n : ℝ) - 1 + (redEta n : ℝ))
    (h5 : a < gadBx n r k + 600 * (n : ℝ) → b ≤ gadBx n r k + 600 * (n : ℝ))
    (h6 : a < gadBx n r k + 600 * (n : ℝ) + (redEta n : ℝ) →
        b ≤ gadBx n r k + 600 * (n : ℝ) + (redEta n : ℝ))
    (h7 : a < gadBx n r k + 605 * (n : ℝ) → b ≤ gadBx n r k + 605 * (n : ℝ)) :
    ∀ w ∈ roundMainCh n ψ hn hm r, ¬ (a < w.1 ∧ w.1 < b) := by
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  intro w hw ⟨hw1, hw2⟩
  have hg' := mainCh_in_gadk hn hm hr hk hw (by linarith only [ha, hw1, h1n])
    (by linarith only [hb, hw2, h1n])
  have hlistM := gadgetMain_map_eq n ψ r k; dsimp only at hlistM
  rw [hlistM] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
  rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · linarith only [h1 hw1, hw2]
  · linarith only [h2 hw1, hw2]
  · linarith only [h3 hw1, hw2]
  · linarith only [h4 hw1, hw2]
  · linarith only [h5 hw1, hw2]
  · linarith only [h6 hw1, hw2]
  · linarith only [h7 hw1, hw2]

/-- Subcase 3c (`true` branch): `g2 = (xv11, yv11)` covers `(bx + 600*n - 1, bx + 600*n]`. -/
theorem band3_cover_sub3c_true {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    (hsig : σ (redVarAt n r k) = true)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_11 : gadBx n r k + 600 * (n : ℝ) - 1 < q 0) (hq_xF : q 0 ≤ gadBx n r k + 600 * (n : ℝ))
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuard2 n σ r k) q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hbxk := gadBx_eq (n := n) (r := r) hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set bx := gadBx n r k
  set sE := (gadYv1 n k - gadYv11 n k) / (600 * (n : ℝ) - 2)
  set g := redGuard2 n σ r k
  have hg_reg := redGuard2_mem_region σ hn hm hr hk
  have hg0 : g 0 = bx + 600 * (n : ℝ) - 1 := by simp [g, redGuard2_eq, hsig, bx]
  have hg1 : yLoc r (g 1) = gadYv11 n k := by simp [g, redGuard2_eq, hsig, yLoc_yLoc]
  have hgq : g 0 < q 0 := by rw [hg0]; exact hq_11
  have hlistM := gadgetMain_map_eq n ψ r k; dsimp only at hlistM
  have hlistO := gadgetOpp_map_eq n ψ r k; dsimp only at hlistO
  refine halfSees_of_round_loc hn hm hr hg_reg hq (by rw [hg0]; nlinarith only [hbxk, hk0, h1])
    hq_hi hgq ?_ ?_
  · intro v hv hgv hvq
    have hv_gad := mainCh_in_gadk hn hm hr hk (mem_roundMainCh_of_roundMain hn hm hr hv)
      (by linarith only [hgv, hg0, h1]) (by linarith only [hvq, hq_xF, h1])
    rw [hlistM] at hv_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_gad
    have hv_eq : v = (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ),
        yLoc r (gadYv11 n k - sE * (redEta n : ℝ))) := by
      rcases hv_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · linarith only [hgv, hg0, h1]
      · linarith only [hgv, hg0, hη1, h1]
      · linarith only [hgv, hg0]
      · rfl
      all_goals linarith only [hvq, hq_xF, hη0, h1]
    subst hv_eq; simp only [yLoc_yLoc]
    have hmem_m : ∀ p ∈ (gadgetMainQ n ψ r k).map qToR, p ∈ roundMainCh n ψ hn hm r := by
      intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
      exact mem_roundMainCh_of_roundMain hn hm hr (mem_roundMain_of_gadgetMain hk hz)
    have hpE_in : (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ),
        yLoc r (gadYv11 n k - sE * (redEta n : ℝ))) ∈
        roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlistM]; dsimp only [bx, sE]; simp)
    have hxF_in : (bx + 600 * (n : ℝ), yLoc r (gadYF n k)) ∈
        roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlistM]; dsimp only [bx]; simp)
    have hno : ∀ w ∈ roundMainCh n ψ hn hm r,
        ¬ (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ) < w.1 ∧ w.1 < bx + 600 * (n : ℝ)) :=
      no_mainCh_between_gadk hn hm hr hk (by linarith only [h1, hη0]) (by linarith only [h1])
        (fun h ↦ by linarith only [h, h1, hη0]) (fun h ↦ by linarith only [h, h1, hη0, hη1])
        (fun h ↦ by linarith only [h, hη0]) (fun h ↦ by linarith only [h])
        (fun h ↦ by linarith only [h]) (fun _ ↦ by linarith only [hη0])
        (fun _ ↦ by linarith only [h1])
    have hlt_xF : bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ) < bx + 600 * (n : ℝ) := by
      linarith only [hη1]
    have hline := evalMain_line hn hm hq hpE_in hxF_in hlt_xF hno hvq.le hq_xF
    simp only [yLoc_yLoc] at hline
    have hsE_nn : 0 ≤ sE := div_nonneg (by simp only [gadYv1_eq, gadYv11_eq]; nlinarith only [h1])
      (by linarith only [h1])
    have hslope_cmp : (gadYv11 n k - sE * (redEta n : ℝ) - gadYv11 n k) /
        (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ) - (bx + 600 * (n : ℝ) - 1)) ≤
        (gadYF n k - (gadYv11 n k - sE * (redEta n : ℝ))) /
          (bx + 600 * (n : ℝ) - (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ))) := by
      have h1' : (gadYv11 n k - sE * (redEta n : ℝ) - gadYv11 n k) /
          (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ) - (bx + 600 * (n : ℝ) - 1)) = -sE := by
        field_simp [hη0.ne']; ring
      have h2' : 0 ≤ (gadYF n k - (gadYv11 n k - sE * (redEta n : ℝ))) /
          (bx + 600 * (n : ℝ) - (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ))) :=
        div_nonneg (by
          simp only [gadYF_eq, gadYv11_eq]; have := mul_nonneg hsE_nn hη0.le
          linarith only [this, h1])
          (sub_pos.mpr hlt_xF).le
      linarith only [h1', hsE_nn, h2']
    have hge := slope_ge_of_step (xL := bx + 600 * (n : ℝ) - 1) (yL := gadYv11 n k)
      (x1 := bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ))
      (y1 := gadYv11 n k - sE * (redEta n : ℝ)) (x2 := bx + 600 * (n : ℝ)) (y2 := gadYF n k)
      (x := q 0) (y := yLoc r (q 1)) (by linarith only [hη0]) hlt_xF hvq.le hline hslope_cmp
    have hmul := mul_le_mul_of_nonneg_right hge hη0.le
    have hsimp1 : (gadYv11 n k - sE * (redEta n : ℝ) - gadYv11 n k) /
        (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ) - (bx + 600 * (n : ℝ) - 1)) * (redEta n : ℝ) =
        -sE * (redEta n : ℝ) := by field_simp [hη0.ne']; ring
    have hsimp2 : (yLoc r (q 1) - gadYv11 n k) / (q 0 - (bx + 600 * (n : ℝ) - 1)) * (redEta n : ℝ) =
        (yLoc r (q 1) - gadYv11 n k) *
          ((bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ) - (bx + 600 * (n : ℝ) - 1)) /
            (q 0 - (bx + 600 * (n : ℝ) - 1))) := by ring
    simp only [lineHeightLoc_eq]; rw [hg0, hg1]; linarith only [hmul, hsimp1, hsimp2]
  · intro u hu hgu huq
    -- Zero opp vertices in `(bx + 600*n - 1, bx + 600*n)`
    rcases mem_roundOpp_in_gadget hu with ha | ⟨j, hj, hm'⟩
    · have hb := (anchorOpp_pairwise_and_bounds (r := r) hn).2 u ha
      nlinarith only [hgu, hg0, hbxk, hb.2.1, hk0, hη1, h1]
    · have hb := (gadgetOpp_pairwise_and_bounds hn hj).2 u hm'
      have hjk : j = k := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hbxj := gadBx_eq (n := n) (r := r) hj
          have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          nlinarith only [hgu, hg0, hb.2.1, hbxj, hbxk, this, hη1, h1]
        · have hbxj := gadBx_eq (n := n) (r := r) hj
          have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          nlinarith only [huq, hq_xF, hb.1, hbxj, hbxk, this, h1]
      subst hjk; rw [hlistO] at hm'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        linarith only [hgu, huq, hg0, hq_xF, hη0, hη1, h1]

/-- Subcase 3c (`false`, `yl > yF`): `gLastSrc = redGuardSrc n ψ σ r (n - 1)` covers the upper
triangle `[xv11, xF]` with `gadYF n k < yl < yAncR n` (using `k ≤ n - 2`). -/
theorem band3_cover_sub3c_lastSrc {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k + 1 < n)
    (hdummyL : σ (redVarAt n r (n - 1)) = true)
    (hnoT : ∀ r' < ψ.length, redLitInClause ψ r' (redVarAt n r (n - 1)) true = false)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_11 : gadBx n r k + 600 * (n : ℝ) - 1 < q 0) (hq_xF : q 0 ≤ gadBx n r k + 600 * (n : ℝ))
    (hq_hi : q 0 ≤ roundEndX n ψ.length r)
    (hy_gtF : gadYF n k < yLoc r (q 1)) (hy_lt : yLoc r (q 1) < yAncR n) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardSrc n ψ σ r (n - 1)) q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη1 := redEta_le hn
  have hyA := yAncR_eq hn
  have hbxk := gadBx_eq (n := n) (r := r) (by omega : k < n)
  have hbx0 := gadBx_eq (n := n) (r := r) (k := 0) (by omega)
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hbx0
  have hbyk := gadBy0_bounds hn (by omega : k < n)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hk
  set bx := gadBx n r k
  set g := redGuardSrc n ψ σ r (n - 1)
  have hL := lastSrc_coords σ hn hr hdummyL hnoT; dsimp only at hL
  have hg_ltP : g 0 < (redPOf n r : ℝ) := by nlinarith only [hL.1, h1]
  have hP_ltq : (redPOf n r : ℝ) < q 0 := by nlinarith only [hq_11, hbxk, hk0, h1]
  have hgq : g 0 < q 0 := hg_ltP.trans hP_ltq
  have hqP_le : q 0 - (redPOf n r : ℝ) ≤ 20000 * (n : ℝ) ^ 2 - 2000 * (n : ℝ) := by
    nlinarith only [hq_xF, hbxk, hk2, h1]
  have hdx_le : q 0 - g 0 ≤ 40000 * (n : ℝ) ^ 2 := by nlinarith only [hL.1, hqP_le, h1]
  have hslope : (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) ≤ -95 / 100 := by
    rw [div_le_iff₀ (sub_pos.mpr hgq)]; nlinarith only [hy_lt, hyA, hL.2.1, hdx_le, hH, h1]
  have hatP : lineHeightLoc r g q (redPOf n r : ℝ) ≤ 10 * (n : ℝ) := by
    refine lineHeightLoc_at_le hgq ?_
    have h1' : yLoc r (g 1) * (q 0 - (redPOf n r : ℝ)) ≤
        (redH n : ℝ) * (20000 * (n : ℝ) ^ 2 - 2000 * (n : ℝ)) :=
      mul_le_mul hL.2.2 hqP_le (sub_pos.mpr hP_ltq).le (by nlinarith only [hH, h1])
    have h2' : yLoc r (q 1) * ((redPOf n r : ℝ) - g 0) ≤ yAncR n * (20000 * (n : ℝ) ^ 2) := by
      rw [hL.1]; exact mul_le_mul_of_nonneg_right hy_lt.le (by positivity)
    have hpos : 0 ≤ 10 * (n : ℝ) * (q 0 - g 0) := mul_nonneg (by positivity) (sub_pos.mpr hgq).le
    nlinarith only [h1', h2', hyA, hH, h1, hpos]
  have hq_ge : -(redH n : ℝ) - 1 ≤ yLoc r (q 1) := by
    simp only [gadYF_eq] at hy_gtF; linarith only [hy_gtF, hbyk.1]
  refine halfSees_of_cross_round_loc σ hn hm hr (by omega : n - 1 < n) hq
    (by nlinarith only [hq_11, hbxk, hbx0, hk0, h1]) hq_hi hy_lt.le ?_
    (cross_round_clear_opp hn hg_ltP hP_ltq hatP hslope)
  intro v hv hvq
  by_cases hfar : 4 * (n : ℝ) ≤ q 0 - v.1
  · exact cross_round_clear_main_far hn hgq hq_ge (by linarith only [hslope]) hv hfar
  · push Not at hfar
    have hv_gad := mainCh_in_gadk hn hm hr (by omega : k < n)
      (mem_roundMainCh_of_roundMain hn hm hr hv)
      (by linarith only [hfar, hq_11, h1]) (by linarith only [hvq, hq_xF, h1])
    have hlistM := gadgetMain_map_eq n ψ r k; dsimp only at hlistM
    rw [hlistM] at hv_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_gad
    have hv_le : yLoc r v.2 ≤ yLoc r (q 1) := by
      rcases hv_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · linarith only [hfar, hq_11, h1]
      · linarith only [hfar, hq_11, hη1, h1]
      · simp only [yLoc_yLoc]; simp only [gadYv11_eq, gadYF_eq] at hy_gtF ⊢
        linarith only [hy_gtF, h1]
      · simp only [yLoc_yLoc]; simp only [gadYv1_eq, gadYv11_eq, gadYF_eq] at hy_gtF ⊢
        have hnn : 0 ≤ (gadBy0 n k + 6000 * (n : ℝ) ^ 2 - (gadBy0 n k - 500 * (n : ℝ))) /
            (600 * (n : ℝ) - 2) * (redEta n : ℝ) :=
          mul_nonneg (div_nonneg (by nlinarith only [h1]) (by linarith only [h1]))
            (redEta_pos hn).le
        linarith only [hy_gtF, hnn, h1]
      all_goals linarith only [hvq, hq_xF, (redEta_pos hn), h1]
    have hg_ge : yLoc r (q 1) ≤ yLoc r (g 1) := by nlinarith only [hy_lt, hyA, hL.2.1, hH, h1]
    have hvg : g 0 ≤ v.1 := by
      have hM := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 v hv
      linarith only [hg_ltP, hM.1]
    have hlin := (lineHeightLoc_between hvg hvq.le hgq hg_ge le_rfl le_rfl hg_ge).1
    linarith only [hv_le, hlin]

/-- Subcase 3d (`true` branch): `gSrc(r, k)` covers `(bx(k) + 600*n, bx(k) + 605*n]` in Band 3. -/
theorem band3_cover_sub3d_true {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    (hsig : σ (redVarAt n r k) = true)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_xF : gadBx n r k + 600 * (n : ℝ) < q 0) (hq_14 : q 0 ≤ gadBx n r k + 605 * (n : ℝ))
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_lt : yLoc r (q 1) < yAncR n) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardSrc n ψ σ r k) q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hα0 := redAlpha_pos hn
  have hα2 := redAlpha_mul_sq hn
  have hyA := yAncR_eq hn
  have hbxk := gadBx_eq (n := n) (r := r) hk
  have hbx0 := gadBx_eq (n := n) (r := r) (k := 0) (by omega)
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hbx0
  have hbyk := gadBy0_bounds hn hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hXrev := redXOf_bounds (by omega : n - 1 - k < n)
  set bx := gadBx n r k
  set yF := gadYF n k
  set g := redGuardSrc n ψ σ r k
  have hsrc := (redGuardSrc_eq_gadgetSrcQ (r := r) (k := k) (ψ := ψ) σ hk).1 hsig
  have hsc := (src_coords (r := r) (k := k) (ψ := ψ) σ hn hk).1 hsig
  have hg_ltP : g 0 < (redPOf n r : ℝ) := by nlinarith only [hsc.1, hXrev.1, h1]
  have hP_ltq : (redPOf n r : ℝ) < q 0 := by nlinarith only [hq_xF, hbxk, hk0, h1]
  have hgq : g 0 < q 0 := hg_ltP.trans hP_ltq
  have hxF_P : bx + 600 * (n : ℝ) - (redPOf n r : ℝ) = (redXOf n (n - 1 - k) : ℝ) := by
    simp only [bx, gadBx_val]; ring
  have hqP_le : q 0 - (redPOf n r : ℝ) ≤ (redXOf n (n - 1 - k) : ℝ) + 5 * (n : ℝ) := by
    linarith only [hq_14, hxF_P]
  have hdx_le : q 0 - g 0 ≤ 40005 * (n : ℝ) ^ 2 := by nlinarith only [hsc.1, hqP_le, hXrev.2, h1]
  have hdx_ge : 36000 * (n : ℝ) ^ 2 ≤ q 0 - g 0 := by
    have hqP_ge : (redXOf n (n - 1 - k) : ℝ) ≤ q 0 - (redPOf n r : ℝ) := by
      linarith only [hq_xF, hxF_P]
    nlinarith only [hsc.1, hqP_ge, hXrev.1, h1]
  have hslope : (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) ≤ -95 / 100 := by
    rw [div_le_iff₀ (sub_pos.mpr hgq)]; nlinarith only [hy_lt, hyA, hsc.2.1, hdx_le, hH, h1]
  have hatP : lineHeightLoc r g q (redPOf n r : ℝ) ≤ 10 * (n : ℝ) := by
    refine lineHeightLoc_at_le hgq ?_
    have h1' : yLoc r (g 1) * (q 0 - (redPOf n r : ℝ)) ≤
        (redH n : ℝ) * ((redXOf n (n - 1 - k) : ℝ) + 5 * (n : ℝ)) :=
      mul_le_mul hsc.2.2 hqP_le (sub_pos.mpr hP_ltq).le (by nlinarith only [hH, h1])
    have h2' : yLoc r (q 1) * ((redPOf n r : ℝ) - g 0) ≤
        yAncR n * (redXOf n (n - 1 - k) : ℝ) := by
      rw [hsc.1]; exact mul_le_mul_of_nonneg_right hy_lt.le (by nlinarith only [hXrev.1, h1])
    nlinarith only [h1', h2', hyA, hH, hXrev.2, hdx_ge, h1]
  set sF := (((gadgetSrcQ n ψ r k).1.2 : ℝ) - yF) /
    (bx + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ))
  have hsrc0 : ((gadgetSrcQ n ψ r k).1.1 : ℝ) = g 0 ∧
      ((gadgetSrcQ n ψ r k).1.2 : ℝ) = yLoc r (g 1) := by
    dsimp only [g]; rw [hsrc]; simp [mkPlane_zero, mkPlane_one, yLoc_yLoc]
  have hsF_bds : 9 / 10 ≤ sF ∧ sF ≤ 2 := by
    dsimp only [sF]; rw [hsrc0.1, hsrc0.2]
    have hden_eq : bx + 600 * (n : ℝ) - g 0 = 2 * (redXOf n (n - 1 - k) : ℝ) := by
      linarith only [hxF_P, hsc.1]
    rw [hden_eq]
    have hdp : 0 < 2 * (redXOf n (n - 1 - k) : ℝ) := by nlinarith only [hXrev.1, h1]
    constructor
    · rw [le_div_iff₀ hdp]; simp only [yF, gadYF_eq]
      nlinarith only [hsc.2.1, hbyk.2, hH, hXrev.2, h1]
    · rw [div_le_iff₀ hdp]; simp only [yF, gadYF_eq]
      nlinarith only [hsc.2.2, hbyk.1, hH, hXrev.1, h1]
  have hlistM := gadgetMain_map_eq n ψ r k; dsimp only at hlistM
  have hmem_m : ∀ p ∈ (gadgetMainQ n ψ r k).map qToR, p ∈ roundMainCh n ψ hn hm r := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
    exact mem_roundMainCh_of_roundMain hn hm hr (mem_roundMain_of_gadgetMain hk hz)
  have hxF_in : (bx + 600 * (n : ℝ), yLoc r yF) ∈ roundMainCh n ψ hn hm r :=
    hmem_m _ (by rw [hlistM]; dsimp only [bx, yF]; simp)
  have hpF_in : (bx + 600 * (n : ℝ) + (redEta n : ℝ), yLoc r (yF - sF * (redEta n : ℝ))) ∈
      roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlistM]; dsimp only [bx, yF, sF]; simp)
  have hxv14_in : (bx + 605 * (n : ℝ), yLoc r (gadYv14 n ψ r k)) ∈
      roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlistM]; dsimp only [bx]; simp)
  have hyv14_ge : yF - 1 / 100 ≤ gadYv14 n ψ r k := by
    simp only [gadYv14_eq, yF]; split_ifs
    · have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnk : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - k ≤ n)
        nlinarith only [hnk, h1]
      have := mul_le_mul_of_nonneg_left hnk_le hα0.le
      linarith only [this, hα2]
    · linarith
  have hq_above : yF - sF * (q 0 - (bx + 600 * (n : ℝ))) ≤ yLoc r (q 1) ∧
      -(redH n : ℝ) - 1 ≤ yLoc r (q 1) := by
    have hsF_eta : sF * (redEta n : ℝ) ≤ 1 / 100 := by
      have := mul_le_mul_of_nonneg_right hsF_bds.2 hη0.le; linarith only [this, hη1]
    by_cases hmid : q 0 ≤ bx + 600 * (n : ℝ) + (redEta n : ℝ)
    · have hno : ∀ w ∈ roundMainCh n ψ hn hm r,
          ¬ (bx + 600 * (n : ℝ) < w.1 ∧ w.1 < bx + 600 * (n : ℝ) + (redEta n : ℝ)) := by
        intro w hw ⟨hw1, hw2⟩
        have hg' := mainCh_in_gadk hn hm hr hk hw (by linarith only [hw1, h1])
          (by linarith only [hw2, hη1, h1])
        rw [hlistM] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          linarith only [hw1, hw2, hη0, hη1, h1]
      have hl := evalMain_line hn hm hq hxF_in hpF_in (by linarith only [hη0]) hno hq_xF.le hmid
      simp only [yLoc_yLoc] at hl
      have hsimp : yF + (yF - sF * (redEta n : ℝ) - yF) *
          ((q 0 - (bx + 600 * (n : ℝ))) /
            (bx + 600 * (n : ℝ) + (redEta n : ℝ) - (bx + 600 * (n : ℝ)))) =
          yF - sF * (q 0 - (bx + 600 * (n : ℝ))) := by field_simp [hη0.ne']; ring
      have h1' : yF - sF * (q 0 - (bx + 600 * (n : ℝ))) ≤ yLoc r (q 1) := by
        linarith only [hl, hsimp]
      have hm2 := mul_le_mul_of_nonneg_left (by linarith only [hmid] :
        q 0 - (bx + 600 * (n : ℝ)) ≤ (redEta n : ℝ)) (by linarith only [hsF_bds.1] : 0 ≤ sF)
      exact ⟨h1', by simp only [yF, gadYF_eq] at h1'; linarith only [h1', hm2, hsF_eta, hbyk.1]⟩
    · push Not at hmid
      have hno : ∀ w ∈ roundMainCh n ψ hn hm r,
          ¬ (bx + 600 * (n : ℝ) + (redEta n : ℝ) < w.1 ∧ w.1 < bx + 605 * (n : ℝ)) :=
        no_mainCh_between_gadk hn hm hr hk (by linarith only [h1, hη0]) le_rfl
          (fun h ↦ by linarith only [h, h1, hη0]) (fun h ↦ by linarith only [h, h1, hη0, hη1])
          (fun h ↦ by linarith only [h, h1, hη0]) (fun h ↦ by linarith only [h, h1, hη0, hη1])
          (fun h ↦ by linarith only [h, hη0]) (fun h ↦ by linarith only [h])
          (fun _ ↦ le_rfl)
      have hlt_14 : bx + 600 * (n : ℝ) + (redEta n : ℝ) < bx + 605 * (n : ℝ) := by
        linarith only [hη1, h1]
      have hl := evalMain_line hn hm hq hpF_in hxv14_in hlt_14 hno hmid.le hq_14
      simp only [yLoc_yLoc] at hl
      have hslope_ge : -1 / 10 ≤ (gadYv14 n ψ r k - (yF - sF * (redEta n : ℝ))) /
          (bx + 605 * (n : ℝ) - (bx + 600 * (n : ℝ) + (redEta n : ℝ))) := by
        rw [le_div_iff₀ (sub_pos.mpr hlt_14)]
        have hsF_nn : 0 ≤ sF * (redEta n : ℝ) := mul_nonneg (by linarith only [hsF_bds.1]) hη0.le
        linarith only [hyv14_ge, hsF_nn, hη1, h1]
      have hm1 := mul_le_mul_of_nonneg_right hslope_ge (sub_pos.mpr hmid).le
      have hsimp : (gadYv14 n ψ r k - (yF - sF * (redEta n : ℝ))) *
          ((q 0 - (bx + 600 * (n : ℝ) + (redEta n : ℝ))) /
            (bx + 605 * (n : ℝ) - (bx + 600 * (n : ℝ) + (redEta n : ℝ)))) =
          (gadYv14 n ψ r k - (yF - sF * (redEta n : ℝ))) /
            (bx + 605 * (n : ℝ) - (bx + 600 * (n : ℝ) + (redEta n : ℝ))) *
            (q 0 - (bx + 600 * (n : ℝ) + (redEta n : ℝ))) := by ring
      have hq_m : yF - sF * (redEta n : ℝ) -
          (1 / 10) * (q 0 - (bx + 600 * (n : ℝ) + (redEta n : ℝ))) ≤
          yLoc r (q 1) := by linarith only [hl, hm1, hsimp]
      have h1' : yF - sF * (q 0 - (bx + 600 * (n : ℝ))) ≤ yLoc r (q 1) := by
        have : sF * (q 0 - (bx + 600 * (n : ℝ))) - sF * (redEta n : ℝ) =
            sF * (q 0 - (bx + 600 * (n : ℝ) + (redEta n : ℝ))) := by ring
        have hm2 := mul_le_mul_of_nonneg_right (by linarith only [hsF_bds.1] : (1 / 10 : ℝ) ≤ sF)
          (sub_pos.mpr hmid).le
        linarith only [hq_m, this, hm2]
      have hq_lb : -(redH n : ℝ) - 1 ≤ yLoc r (q 1) := by
        have hge2 : yF - 1 / 100 - sF * (redEta n : ℝ) ≤ yLoc r (q 1) := by
          refine evalMain_ge hn hm hq hpF_in hxv14_in hmid.le hq_14 fun w hw hw1 hw2 ↦ ?_
          have hg' := mainCh_in_gadk hn hm hr hk hw (by linarith only [hw1, h1, hη0])
            (by linarith only [hw2, h1])
          rw [hlistM] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · linarith only [hw1, h1, hη0]
          · linarith only [hw1, h1, hη1]
          · linarith only [hw1, h1, hη0]
          · linarith only [hw1, h1, hη1]
          · linarith only [hw1, hη0]
          · simp only [yLoc_yLoc]; linarith
          · simp only [yLoc_yLoc]; have := mul_nonneg (by linarith only [hsF_bds.1] : 0 ≤ sF) hη0.le
            linarith only [hyv14_ge, this]
        simp only [yF, gadYF_eq] at hge2; linarith only [hge2, hsF_eta, hbyk.1]
      exact ⟨h1', hq_lb⟩
  refine halfSees_of_cross_round_loc σ hn hm hr hk hq
    (by nlinarith only [hq_xF, hbxk, hbx0, hk0, h1]) hq_hi hy_lt.le ?_
    (cross_round_clear_opp hn hg_ltP hP_ltq hatP hslope)
  intro v hv hvq
  by_cases hfar : 4 * (n : ℝ) ≤ q 0 - v.1
  · exact cross_round_clear_main_far hn hgq hq_above.2 (by linarith only [hslope]) hv hfar
  · push Not at hfar
    have hv_gad := mainCh_in_gadk hn hm hr hk (mem_roundMainCh_of_roundMain hn hm hr hv)
      (by linarith only [hfar, hq_xF, h1]) (by linarith only [hvq, hq_14, h1])
    rw [hlistM] at hv_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_gad
    have hg_ge : yLoc r (q 1) ≤ yLoc r (g 1) := by nlinarith only [hy_lt, hyA, hsc.2.1, hH, h1]
    have hvg : g 0 ≤ v.1 := by
      have hM := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 v hv
      linarith only [hg_ltP, hM.1]
    have hlin_q : yLoc r (q 1) ≤ lineHeightLoc r g q v.1 :=
      (lineHeightLoc_between hvg hvq.le hgq hg_ge le_rfl le_rfl hg_ge).1
    have hg_above : yF + sF * (bx + 600 * (n : ℝ) - g 0) ≤ yLoc r (g 1) := by
      dsimp only [sF]; rw [hsrc0.1, hsrc0.2]
      have hden : bx + 600 * (n : ℝ) - g 0 ≠ 0 :=
        (by nlinarith only [hg_ltP, hbxk, hk0, h1] : 0 < bx + 600 * (n : ℝ) - g 0).ne'
      exact le_of_eq (by field_simp [hden]; ring)
    have hpk := lineHeightLoc_pocket_main (r := r) (g := g) (q := q)
      (x₀ := bx + 600 * (n : ℝ)) (y₀ := yF) (s := sF) (η := (redEta n : ℝ))
      hη0 (by nlinarith only [hg_ltP, hbxk, hk0, h1]) hq_xF hg_above hq_above.1
    rcases hv_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith only [hfar, hq_xF, h1]
    · linarith only [hfar, hq_xF, hη1, h1]
    · simp only [yLoc_yLoc]; simp only [gadYv11_eq]; linarith only [hq_above.2, hbyk.2, h1, hlin_q]
    · simp only [yLoc_yLoc]
      have hnn : 0 ≤ (gadYv1 n k - gadYv11 n k) / (600 * (n : ℝ) - 2) * (redEta n : ℝ) :=
        mul_nonneg (div_nonneg (by simp only [gadYv1_eq, gadYv11_eq]; nlinarith only [h1])
          (by linarith only [h1])) hη0.le
      simp only [gadYv11_eq] at hnn ⊢; linarith only [hq_above.2, hbyk.2, hnn, h1, hlin_q]
    · simpa [yLoc_yLoc] using hpk.1
    · simpa [yLoc_yLoc] using hpk.2 hvq
    · linarith only [hvq, hq_14]

/-- Subcase 3d (`false` branch): `g2 = (xF, yF)` covers `(bx(k) + 600*n, bx(k) + 605*n]`. -/
theorem band3_cover_sub3d_false {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    (hsig : σ (redVarAt n r k) = false)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_xF : gadBx n r k + 600 * (n : ℝ) < q 0) (hq_14 : q 0 ≤ gadBx n r k + 605 * (n : ℝ))
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuard2 n σ r k) q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hα0 := redAlpha_pos hn
  have hα2 := redAlpha_mul_sq hn
  have hbxk := gadBx_eq (n := n) (r := r) hk
  have hbyk := gadBy0_bounds hn hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hXrev := redXOf_bounds (by omega : n - 1 - k < n)
  set bx := gadBx n r k
  set yF := gadYF n k
  set sF := (((gadgetSrcQ n ψ r k).1.2 : ℝ) - yF) /
    (bx + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ))
  have hsF_ge : 9 / 10 ≤ sF := by
    have hxF_P : bx + 600 * (n : ℝ) - (redPOf n r : ℝ) = (redXOf n (n - 1 - k) : ℝ) := by
      simp only [bx, gadBx_val]; ring
    have hsrcT : (redPOf n r : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ) =
        (redXOf n (n - 1 - k) : ℝ) ∧
        (redH n : ℝ) - 1 / 50 ≤ ((gadgetSrcQ n ψ r k).1.2 : ℝ) := by
      by_cases hr0 : r = 0
      · subst hr0; have hv : redVarAt n 0 k = n - 1 - k := by simp [redVarAt_eq]
        simp only [gadgetSrcQ_eq, ↓reduceIte, hv, Rat.cast_neg, redPOf_cast, Nat.cast_zero,
          zero_mul]
        exact ⟨by ring, by linarith⟩
      · have hreq : r = (r - 1) + 1 := by omega
        have hPr_diff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) = (redSPin n : ℝ) := by
          conv_lhs => rw [hreq]
          rw [redPOf_cast, redPOf_cast]; push_cast; ring
        have hSP := redSPin_cast hn
        have hkp : n - 1 - k < n := by omega
        have hsub : n - 1 - (n - 1 - k) = k := by omega
        have hby' := gadBy0_bounds hn hkp
        have hdt' := gadDT_bounds (ψ := ψ) (r := r - 1) hn hkp
        have hrev := redXOf_rev hk
        have hXk := redXOf_cast n k
        have hv_eq : redVarAt n (r - 1) (n - 1 - k) = redVarAt n r k := redVarAt_prev (by omega) hk
        simp only [gadgetSrcQ_eq, hr0, ↓reduceIte, hsub]
        have hx : ((redPOf n (r - 1) + redXOf n k - 600 * (n : ℚ) : ℚ) : ℝ) =
            (redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ) - 600 * (n : ℝ) := by push_cast; ring
        have hy : ((-(-redH n + redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) *
              ((n - (n - 1 - k) : ℕ) : ℚ) +
            if redLitInClause ψ (r - 1) (redVarAt n r k) true = true then
              redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) / 2 else 0) : ℚ) : ℝ) =
            -(gadBy0 n (n - 1 - k) + gadDT n ψ (r - 1) (n - 1 - k)) := by
          simp only [gadBy0_eq, gadDT_eq]; rw [hv_eq]; split_ifs <;> push_cast <;> ring
        rw [hx, hy]
        exact ⟨by nlinarith only [hPr_diff, hSP, hrev, hXk], by linarith only [hby'.2, hdt'.2]⟩
    have hden_eq : bx + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ) =
        2 * (redXOf n (n - 1 - k) : ℝ) := by linarith only [hxF_P, hsrcT.1]
    dsimp only [sF]; rw [hden_eq, le_div_iff₀ (by nlinarith only [hXrev.1, h1])]
    simp only [yF, gadYF_eq]; nlinarith only [hsrcT.2, hbyk.2, hH, hXrev.2, h1]
  set g := redGuard2 n σ r k
  have hg_reg := redGuard2_mem_region σ hn hm hr hk
  have hg0 : g 0 = bx + 600 * (n : ℝ) := by simp [g, redGuard2_eq, hsig, bx]
  have hg1 : yLoc r (g 1) = yF := by simp [g, redGuard2_eq, hsig, yF, yLoc_yLoc]
  have hgq : g 0 < q 0 := by rw [hg0]; exact hq_xF
  have hlistM := gadgetMain_map_eq n ψ r k; dsimp only at hlistM
  have hlistO := gadgetOpp_map_eq n ψ r k; dsimp only at hlistO
  refine halfSees_of_round_loc hn hm hr hg_reg hq (by rw [hg0]; nlinarith only [hbxk, hk0, h1])
    hq_hi hgq ?_ ?_
  · intro v hv hgv hvq
    have hv_gad := mainCh_in_gadk hn hm hr hk (mem_roundMainCh_of_roundMain hn hm hr hv)
      (by linarith only [hgv, hg0, h1]) (by linarith only [hvq, hq_14, h1])
    rw [hlistM] at hv_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_gad
    have hv_eq : v = (bx + 600 * (n : ℝ) + (redEta n : ℝ), yLoc r (yF - sF * (redEta n : ℝ))) := by
      rcases hv_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · linarith only [hgv, hg0, h1]
      · linarith only [hgv, hg0, hη1, h1]
      · linarith only [hgv, hg0]
      · linarith only [hgv, hg0, hη1]
      · linarith only [hgv, hg0]
      · rfl
      · linarith only [hvq, hq_14]
    subst hv_eq; simp only [yLoc_yLoc]
    have hmem_m : ∀ p ∈ (gadgetMainQ n ψ r k).map qToR, p ∈ roundMainCh n ψ hn hm r := by
      intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
      exact mem_roundMainCh_of_roundMain hn hm hr (mem_roundMain_of_gadgetMain hk hz)
    have hpF_in : (bx + 600 * (n : ℝ) + (redEta n : ℝ), yLoc r (yF - sF * (redEta n : ℝ))) ∈
        roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlistM]; dsimp only [bx, yF, sF]; simp)
    have hxv14_in : (bx + 605 * (n : ℝ), yLoc r (gadYv14 n ψ r k)) ∈
        roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlistM]; dsimp only [bx]; simp)
    have hno : ∀ w ∈ roundMainCh n ψ hn hm r,
        ¬ (bx + 600 * (n : ℝ) + (redEta n : ℝ) < w.1 ∧ w.1 < bx + 605 * (n : ℝ)) :=
      no_mainCh_between_gadk hn hm hr hk (by linarith only [h1, hη0]) le_rfl
        (fun h ↦ by linarith only [h, h1, hη0]) (fun h ↦ by linarith only [h, h1, hη0, hη1])
        (fun h ↦ by linarith only [h, h1, hη0]) (fun h ↦ by linarith only [h, h1, hη0, hη1])
        (fun h ↦ by linarith only [h, hη0]) (fun h ↦ by linarith only [h])
        (fun _ ↦ le_rfl)
    have hlt_14 : bx + 600 * (n : ℝ) + (redEta n : ℝ) < bx + 605 * (n : ℝ) := by
      linarith only [hη1, h1]
    have hline := evalMain_line hn hm hq hpF_in hxv14_in hlt_14 hno hvq.le hq_14
    simp only [yLoc_yLoc] at hline
    have hyv14_ge : yF - 1 / 100 ≤ gadYv14 n ψ r k := by
      simp only [gadYv14_eq, yF]; split_ifs
      · have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hnk : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - k ≤ n)
          nlinarith only [hnk, h1]
        have := mul_le_mul_of_nonneg_left hnk_le hα0.le; linarith only [this, hα2]
      · linarith
    have hslope_cmp : (yF - sF * (redEta n : ℝ) - yF) /
        (bx + 600 * (n : ℝ) + (redEta n : ℝ) - (bx + 600 * (n : ℝ))) ≤
        (gadYv14 n ψ r k - (yF - sF * (redEta n : ℝ))) /
          (bx + 605 * (n : ℝ) - (bx + 600 * (n : ℝ) + (redEta n : ℝ))) := by
      have h1' : (yF - sF * (redEta n : ℝ) - yF) /
          (bx + 600 * (n : ℝ) + (redEta n : ℝ) - (bx + 600 * (n : ℝ))) = -sF := by
        field_simp [hη0.ne']; ring
      have h2' : -1 / 10 ≤ (gadYv14 n ψ r k - (yF - sF * (redEta n : ℝ))) /
          (bx + 605 * (n : ℝ) - (bx + 600 * (n : ℝ) + (redEta n : ℝ))) := by
        rw [le_div_iff₀ (sub_pos.mpr hlt_14)]
        have hsF_nn : 0 ≤ sF * (redEta n : ℝ) := mul_nonneg (by linarith only [hsF_ge]) hη0.le
        linarith only [hyv14_ge, hsF_nn, hη1, h1]
      linarith only [h1', hsF_ge, h2']
    have hge := slope_ge_of_step (xL := bx + 600 * (n : ℝ)) (yL := yF)
      (x1 := bx + 600 * (n : ℝ) + (redEta n : ℝ)) (y1 := yF - sF * (redEta n : ℝ))
      (x2 := bx + 605 * (n : ℝ)) (y2 := gadYv14 n ψ r k) (x := q 0) (y := yLoc r (q 1))
      (by linarith only [hη0]) hlt_14 hvq.le hline hslope_cmp
    have hmul := mul_le_mul_of_nonneg_right hge hη0.le
    have hsimp1 : (yF - sF * (redEta n : ℝ) - yF) /
        (bx + 600 * (n : ℝ) + (redEta n : ℝ) - (bx + 600 * (n : ℝ))) * (redEta n : ℝ) =
        -sF * (redEta n : ℝ) := by field_simp [hη0.ne']; ring
    have hsimp2 : (yLoc r (q 1) - yF) / (q 0 - (bx + 600 * (n : ℝ))) * (redEta n : ℝ) =
        (yLoc r (q 1) - yF) *
          ((bx + 600 * (n : ℝ) + (redEta n : ℝ) - (bx + 600 * (n : ℝ))) /
            (q 0 - (bx + 600 * (n : ℝ)))) := by ring
    simp only [lineHeightLoc_eq]; rw [hg0, hg1]; linarith only [hmul, hsimp1, hsimp2]
  · intro u hu hgu huq
    rcases mem_roundOpp_in_gadget hu with ha | ⟨j, hj, hm'⟩
    · have hb := (anchorOpp_pairwise_and_bounds (r := r) hn).2 u ha
      nlinarith only [hgu, hg0, hbxk, hb.2.1, hk0, hη1, h1]
    · have hb := (gadgetOpp_pairwise_and_bounds hn hj).2 u hm'
      have hjk : j = k := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hbxj := gadBx_eq (n := n) (r := r) hj
          have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          nlinarith only [hgu, hg0, hb.2.1, hbxj, hbxk, this, hη1, h1]
        · have hbxj := gadBx_eq (n := n) (r := r) hj
          have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          nlinarith only [huq, hq_14, hb.1, hbxj, hbxk, this, h1]
      subst hjk; rw [hlistO] at hm'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        linarith only [hgu, huq, hg0, hq_14, hη0, hη1, h1]

/-- Subcase 3e: `gLastSrc = redGuardSrc n ψ σ r (n - 1)` covers the inter-gadget gap
`(bx(k) + 605*n, bx(k + 1)]` for every `k + 1 < n`. -/
theorem band3_cover_sub3e {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hkn : k + 1 < n)
    (hdummyL : σ (redVarAt n r (n - 1)) = true)
    (hnoT : ∀ r' < ψ.length, redLitInClause ψ r' (redVarAt n r (n - 1)) true = false)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_14 : gadBx n r k + 605 * (n : ℝ) < q 0) (hq_next : q 0 ≤ gadBx n r (k + 1))
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_lt : yLoc r (q 1) < yAncR n) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardSrc n ψ σ r (n - 1)) q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη1 := redEta_le hn
  have hα0 := redAlpha_pos hn
  have hα2 := redAlpha_mul_sq hn
  have hyA := yAncR_eq hn
  have hbxk := gadBx_eq (n := n) (r := r) (by omega : k < n)
  have hbx1 := gadBx_eq (n := n) (r := r) hkn
  have hbx0 := gadBx_eq (n := n) (r := r) (k := 0) (by omega)
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hbx0
  have hbyk := gadBy0_bounds hn (by omega : k < n)
  have hby1 := gadBy0_bounds hn hkn
  have hdt1 := gadDT_bounds (ψ := ψ) (r := r) hn hkn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hkn
  set bx := gadBx n r k
  set g := redGuardSrc n ψ σ r (n - 1)
  have hL := lastSrc_coords σ hn hr hdummyL hnoT; dsimp only at hL
  have hg_ltP : g 0 < (redPOf n r : ℝ) := by nlinarith only [hL.1, h1]
  have hP_ltq : (redPOf n r : ℝ) < q 0 := by nlinarith only [hq_14, hbxk, hk0, h1]
  have hgq : g 0 < q 0 := hg_ltP.trans hP_ltq
  have hqP_le : q 0 - (redPOf n r : ℝ) ≤ 20000 * (n : ℝ) ^ 2 - 600 * (n : ℝ) := by
    have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
    nlinarith only [hq_next, hbx1, this, h1]
  have hdx_le : q 0 - g 0 ≤ 40000 * (n : ℝ) ^ 2 := by nlinarith only [hL.1, hqP_le, h1]
  have hslope : (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) ≤ -95 / 100 := by
    rw [div_le_iff₀ (sub_pos.mpr hgq)]; nlinarith only [hy_lt, hyA, hL.2.1, hdx_le, hH, h1]
  have hatP : lineHeightLoc r g q (redPOf n r : ℝ) ≤ 10 * (n : ℝ) := by
    refine lineHeightLoc_at_le hgq ?_
    have h1' : yLoc r (g 1) * (q 0 - (redPOf n r : ℝ)) ≤
        (redH n : ℝ) * (20000 * (n : ℝ) ^ 2 - 600 * (n : ℝ)) :=
      mul_le_mul hL.2.2 hqP_le (sub_pos.mpr hP_ltq).le (by nlinarith only [hH, h1])
    have h2' : yLoc r (q 1) * ((redPOf n r : ℝ) - g 0) ≤ yAncR n * (20000 * (n : ℝ) ^ 2) := by
      rw [hL.1]; exact mul_le_mul_of_nonneg_right hy_lt.le (by positivity)
    have hpos : 0 ≤ 10 * (n : ℝ) * (q 0 - g 0) := mul_nonneg (by positivity) (sub_pos.mpr hgq).le
    nlinarith only [h1', h2', hyA, hH, h1, hpos]
  -- Evaluate mainCh on `[bx + 605*n, bx(k+1)]`
  have hlistk := gadgetMain_map_eq n ψ r k; dsimp only at hlistk
  have hlist1 := gadgetMain_map_eq n ψ r (k + 1); dsimp only at hlist1
  have hxv14_in : (bx + 605 * (n : ℝ), yLoc r (gadYv14 n ψ r k)) ∈ roundMainCh n ψ hn hm r := by
    have hm' : (bx + 605 * (n : ℝ), yLoc r (gadYv14 n ψ r k)) ∈ (gadgetMainQ n ψ r k).map qToR := by
      rw [hlistk]; dsimp only [bx]; simp
    rw [List.mem_map] at hm'; rcases hm' with ⟨z, hz, hzeq⟩
    exact hzeq ▸ mem_roundMainCh_of_roundMain hn hm hr
      (mem_roundMain_of_gadgetMain (by omega) hz)
  have hbx1_in : (gadBx n r (k + 1), yLoc r (gadYT n ψ r (k + 1))) ∈ roundMainCh n ψ hn hm r := by
    have hm' : (gadBx n r (k + 1), yLoc r (gadYT n ψ r (k + 1))) ∈
        (gadgetMainQ n ψ r (k + 1)).map qToR := by rw [hlist1]; simp
    rw [List.mem_map] at hm'; rcases hm' with ⟨z, hz, hzeq⟩
    exact hzeq ▸ mem_roundMainCh_of_roundMain hn hm hr (mem_roundMain_of_gadgetMain hkn hz)
  have hdx_gap : gadBx n r (k + 1) - (bx + 605 * (n : ℝ)) = 1395 * (n : ℝ) := by
    rw [hbx1, hbxk]; push_cast; ring
  have hno_gap : ∀ w ∈ roundMainCh n ψ hn hm r,
      ¬ (bx + 605 * (n : ℝ) < w.1 ∧ w.1 < gadBx n r (k + 1)) := by
    intro w hw ⟨hw1, hw2⟩
    have hC3 := xC3R_eq (n := n) (r := r) hn
    have hE := roundEndX_ge_xC3R (n := n) (m := ψ.length) (r := r) hn
    have hw_gtP : (redPOf n r : ℝ) < w.1 := by nlinarith only [hw1, hbxk, hk0, h1]
    have hw_ltE : w.1 < roundEndX n ψ.length r := by
      have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
      nlinarith only [hw2, hbx1, hC3, hE, this, h1]
    rcases mem_roundMain_in_gadget (mem_roundMain_of_roundMainCh hn hm hr hw hw_gtP hw_ltE) with
        ha | ⟨j, hj, hm'⟩ | rfl
    · have hb := (anchorMain_pairwise_and_bounds (r := r) hn).2 w ha
      nlinarith only [hw1, hbxk, hb.2.1, hk0, hη1, h1]
    · have hb := (gadgetMain_pairwise_and_bounds hn hj).2 w hm'
      have hbxj := gadBx_eq (n := n) (r := r) hj
      rcases le_or_gt j k with hle | hgt
      · have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
        nlinarith only [hw1, hb.2.1, hbxj, hbxk, this, h1]
      · have : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
        nlinarith only [hw2, hb.1, hbxj, hbx1, this, h1]
    · have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
      nlinarith only [hw2, hbx1, hC3, this, h1]
  have hl := evalMain_line hn hm hq hxv14_in hbx1_in (by linarith only [hdx_gap, h1])
    hno_gap hq_14.le hq_next
  simp only [yLoc_yLoc] at hl
  have hyv14_le : gadYv14 n ψ r k ≤ gadBy0 n k := by
    simp only [gadYv14_eq, gadYF_eq]; split_ifs
    · have hnn : 0 ≤ (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) / 100 := by positivity
      linarith only [hnn]
    · exact le_rfl
  have hyv14_ge : gadBy0 n k - 1 / 100 ≤ gadYv14 n ψ r k := by
    simp only [gadYv14_eq, gadYF_eq]; split_ifs
    · have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnk : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - k ≤ n)
        nlinarith only [hnk, h1]
      have := mul_le_mul_of_nonneg_left hnk_le hα0.le; linarith only [this, hα2]
    · linarith
  have hq_ge : -(redH n : ℝ) - 1 ≤ yLoc r (q 1) := by
    have hge_min : -(redH n : ℝ) - 1 / 100 ≤ yLoc r (q 1) := by
      refine evalMain_ge hn hm hq hxv14_in hbx1_in hq_14.le hq_next fun w hw hw1 hw2 ↦ ?_
      have hne_in : w.1 = bx + 605 * (n : ℝ) ∨ w.1 = gadBx n r (k + 1) := by
        by_contra hne; push Not at hne
        exact hno_gap w hw ⟨lt_of_le_of_ne hw1 (Ne.symm hne.1), lt_of_le_of_ne hw2 hne.2⟩
      have hev := evalPLField_mem (roundMainCh_sorted hn hm) hw
      rcases hne_in with heq1 | heq2
      · have h2 := evalPLField_mem (roundMainCh_sorted hn hm) hxv14_in
        rw [heq1] at hev; have hyeq : w.2 = yLoc r (gadYv14 n ψ r k) := by linarith only [hev, h2]
        rw [hyeq, yLoc_yLoc]; linarith only [hyv14_ge, hbyk.1]
      · have h2 := evalPLField_mem (roundMainCh_sorted hn hm) hbx1_in
        rw [heq2] at hev
        have hyeq : w.2 = yLoc r (gadYT n ψ r (k + 1)) := by linarith only [hev, h2]
        rw [hyeq, yLoc_yLoc]; simp only [gadYT_eq]; linarith only [hby1.1, hdt1.1]
    linarith only [hge_min]
  refine halfSees_of_cross_round_loc σ hn hm hr (by omega : n - 1 < n) hq
    (by nlinarith only [hq_14, hbxk, hbx0, hk0, h1]) hq_hi hy_lt.le ?_
    (cross_round_clear_opp hn hg_ltP hP_ltq hatP hslope)
  intro v hv hvq
  by_cases hfar : 4 * (n : ℝ) ≤ q 0 - v.1
  · exact cross_round_clear_main_far hn hgq hq_ge (by linarith only [hslope]) hv hfar
  · push Not at hfar
    -- Only vertex within `4 * n` of `q 0 ∈ (bx + 605*n, bx(k+1)]` is `v = (bx + 605*n, yv14(k))`!
    have hv_eq : v = (bx + 605 * (n : ℝ), yLoc r (gadYv14 n ψ r k)) := by
      have hv_not_gap : v.1 ≤ bx + 605 * (n : ℝ) := by
        by_contra hgt; push Not at hgt
        exact hno_gap v (mem_roundMainCh_of_roundMain hn hm hr hv) ⟨hgt, lt_of_lt_of_le hvq hq_next⟩
      have hv_gad := mainCh_in_gadk hn hm hr (by omega : k < n)
        (mem_roundMainCh_of_roundMain hn hm hr hv)
        (by
          have : q 0 ≤ bx + 605 * (n : ℝ) + 4 * (n : ℝ) → bx - 1 < v.1 := by
            intro _; linarith only [hfar, hq_14, h1]
          linarith only [hv_not_gap, hfar, hq_14, h1])
        (by linarith only [hv_not_gap, h1])
      rw [hlistk] at hv_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_gad
      rcases hv_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · linarith only [hfar, hq_14, h1]
      · linarith only [hfar, hq_14, hη1, h1]
      · linarith only [hfar, hq_14, h1]
      · linarith only [hfar, hq_14, hη1, h1]
      · linarith only [hfar, hq_14, h1]
      · linarith only [hfar, hq_14, hη1, h1]
      · rfl
    subst hv_eq; simp only [yLoc_yLoc]
    have hm_slope : -1 / 10 ≤ (gadYT n ψ r (k + 1) - gadYv14 n ψ r k) /
        (gadBx n r (k + 1) - (bx + 605 * (n : ℝ))) := by
      rw [hdx_gap, le_div_iff₀ (by linarith only [h1])]
      simp only [gadYT_eq]; linarith only [hby1.1, hdt1.1, hyv14_le, hbyk.2, h1]
    have hmul1 := mul_le_mul_of_nonneg_right hm_slope (sub_pos.mpr hq_14).le
    have hsimp1 : (gadYT n ψ r (k + 1) - gadYv14 n ψ r k) *
        ((q 0 - (bx + 605 * (n : ℝ))) / (gadBx n r (k + 1) - (bx + 605 * (n : ℝ)))) =
        (gadYT n ψ r (k + 1) - gadYv14 n ψ r k) / (gadBx n r (k + 1) - (bx + 605 * (n : ℝ))) *
          (q 0 - (bx + 605 * (n : ℝ))) := by ring
    have hshift : lineHeightLoc r g q (bx + 605 * (n : ℝ)) =
        yLoc r (q 1) -
          (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) * (q 0 - (bx + 605 * (n : ℝ))) := by
      simp only [lineHeightLoc_eq]; field_simp [(sub_pos.mpr hgq).ne']; ring
    have hmul2 := mul_le_mul_of_nonneg_right hslope (sub_pos.mpr hq_14).le
    rw [hshift]; linarith only [hl, hmul1, hsimp1, hmul2, hq_14]

end Papers.arxiv_2204_13143
