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

public import Papers.arxiv_2204_13143.ReductionCompletenessBase

/-!
# Start-Zone Completeness Coverage (`arXiv:2204.13143`)

Proves that `satGuards n ψ σ` half-guards every point `q` of the reduction polygon in the
starting zone `q 0 ≤ 0`, using `redGuardStart n σ k` for the ceiling and floor pockets of variable
`k` and `redGuardL n` for all remaining points.

## Main results

* `Papers.arxiv_2204_13143.satGuards_cover_start`: every `q ∈ (redChains n ψ hn hm).region` with
  `q 0 ≤ 0` is half-seen by some guard in `satGuards n ψ σ`.
-/

public section

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

private theorem start_param_pack {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ∧ (redH n : ℝ) = 20000 * (n : ℝ) ^ 2 ∧
    (redX0 n : ℝ) = 20000 * (n : ℝ) ^ 2 ∧
    0 < (redEta n : ℝ) ∧ (redEta n : ℝ) ≤ 1 / 10000000000 :=
  ⟨by exact_mod_cast hn, redH_cast n, redX0_cast n, redEta_pos hn, redEta_le hn⟩

private theorem startCeil_slope_le {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    (startHF n (i + 1) - startHF n i) /
        (-(redXOf n (i + 1) : ℝ) - (-(redXOf n i : ℝ) + 2 * (redEta n : ℝ))) ≤
      (startHF n i + (redH n : ℝ)) /
        (-(redXOf n i : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000)) := by
  obtain ⟨h1, hH, hX0, hη0, hη1⟩ := start_param_pack hn
  have hXi := redXOf_bounds (by omega : i < n)
  have hXi1 := redXOf_bounds hi
  have hHF := startHF_bounds hn (by omega : i < n); dsimp only at hHF
  have hXdiff : (redXOf n i : ℝ) - (redXOf n (i + 1) : ℝ) = 2000 * (n : ℝ) := by
    rw [redXOf_cast, redXOf_cast]; push_cast; ring
  have hd_i : 0 < (redXOf n i : ℝ) - 600 * (n : ℝ) := by nlinarith only [hXi.1, h1]
  have hd_i1 : 0 < (redXOf n (i + 1) : ℝ) - 600 * (n : ℝ) := by nlinarith only [hXi1.1, h1]
  have hnum_eq : startHF n (i + 1) - startHF n i =
      (redH n : ℝ) * (600 * (n : ℝ)) * (2000 * (n : ℝ)) /
        (((redXOf n (i + 1) : ℝ) - 600 * (n : ℝ)) * ((redXOf n i : ℝ) - 600 * (n : ℝ))) := by
    simp only [startHF_eq]; field_simp [hd_i.ne', hd_i1.ne']
    have : (redXOf n i : ℝ) = (redXOf n (i + 1) : ℝ) + 2000 * (n : ℝ) := by linarith only [hXdiff]
    rw [this]; ring
  have hden_ge : 17000 * (n : ℝ) ^ 2 ≤ (redXOf n (i + 1) : ℝ) - 600 * (n : ℝ) := by
    nlinarith only [hXi1.1, h1]
  have hden_ge2 : 17000 * (n : ℝ) ^ 2 ≤ (redXOf n i : ℝ) - 600 * (n : ℝ) := by
    nlinarith only [hXi.1, h1]
  have hH0 : 0 ≤ (redH n : ℝ) := by nlinarith only [hH, h1]
  have hnum_le : startHF n (i + 1) - startHF n i ≤ (redH n : ℝ) / (200 * (n : ℝ) ^ 2) := by
    rw [hnum_eq, div_le_div_iff₀ (mul_pos hd_i1 hd_i) (by positivity)]
    have hprod : (17000 * (n : ℝ) ^ 2) * (17000 * (n : ℝ) ^ 2) ≤
        ((redXOf n (i + 1) : ℝ) - 600 * (n : ℝ)) * ((redXOf n i : ℝ) - 600 * (n : ℝ)) :=
      mul_le_mul hden_ge hden_ge2 (by positivity) hd_i1.le
    have hm1 := mul_le_mul_of_nonneg_left hprod hH0
    have h4 : (redH n : ℝ) * (600 * (n : ℝ)) * (2000 * (n : ℝ)) * (200 * (n : ℝ) ^ 2) =
        (redH n : ℝ) * (240000000 * (n : ℝ) ^ 4) := by ring
    have h5 : (redH n : ℝ) * (17000 * (n : ℝ) ^ 2 * (17000 * (n : ℝ) ^ 2)) =
        (redH n : ℝ) * (289000000 * (n : ℝ) ^ 4) := by ring
    have hgap : (redH n : ℝ) * (240000000 * (n : ℝ) ^ 4) ≤
        (redH n : ℝ) * (289000000 * (n : ℝ) ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ hH0
      have : 0 ≤ (n : ℝ) ^ 4 := by positivity
      linarith only [this]
    linarith only [hm1, h4, h5, hgap]
  have hdx_eq : -(redXOf n (i + 1) : ℝ) - (-(redXOf n i : ℝ) + 2 * (redEta n : ℝ)) =
      2000 * (n : ℝ) - 2 * (redEta n : ℝ) := by linarith only [hXdiff]
  have hdx_ge : 1000 * (n : ℝ) ≤ -(redXOf n (i + 1) : ℝ) -
      (-(redXOf n i : ℝ) + 2 * (redEta n : ℝ)) := by rw [hdx_eq]; linarith only [h1, hη1]
  have hlhs : (startHF n (i + 1) - startHF n i) /
      (-(redXOf n (i + 1) : ℝ) - (-(redXOf n i : ℝ) + 2 * (redEta n : ℝ))) ≤
      (redH n : ℝ) / (200000 * (n : ℝ) ^ 3) := by
    have h1' : (startHF n (i + 1) - startHF n i) /
        (-(redXOf n (i + 1) : ℝ) - (-(redXOf n i : ℝ) + 2 * (redEta n : ℝ))) ≤
        ((redH n : ℝ) / (200 * (n : ℝ) ^ 2)) / (1000 * (n : ℝ)) :=
      div_le_div₀ (div_nonneg hH0 (by positivity)) hnum_le (by positivity) hdx_ge
    have h2' : ((redH n : ℝ) / (200 * (n : ℝ) ^ 2)) / (1000 * (n : ℝ)) =
        (redH n : ℝ) / (200000 * (n : ℝ) ^ 3) := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
      field_simp [hn0]; ring
    linarith only [h1', h2']
  have hrx_pos : 0 < -(redXOf n i : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000) := by
    nlinarith only [hXi.2, hX0, hη0]
  have hrx_le : -(redXOf n i : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000) ≤
      3001 * (n : ℝ) ^ 2 := by nlinarith only [hXi.1, hX0, hη1, h1]
  have hrhs : (redH n : ℝ) / (2000 * (n : ℝ) ^ 2) ≤
      (startHF n i + (redH n : ℝ)) /
        (-(redXOf n i : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000)) := by
    rw [div_le_div_iff₀ (by positivity) hrx_pos]
    have hsum : 2 * (redH n : ℝ) ≤ startHF n i + (redH n : ℝ) := by
      simp only [startHF_eq]; linarith only [hHF.1, h1]
    have hm1 := mul_le_mul_of_nonneg_left hrx_le hH0
    have hm2 := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ 2000 * (n : ℝ) ^ 2)
    have h3 : (redH n : ℝ) * (3001 * (n : ℝ) ^ 2) ≤ 2 * (redH n : ℝ) * (2000 * (n : ℝ) ^ 2) := by
      have ha : (redH n : ℝ) * (3001 * (n : ℝ) ^ 2) = 3001 * ((redH n : ℝ) * (n : ℝ) ^ 2) := by ring
      have hb : 2 * (redH n : ℝ) * (2000 * (n : ℝ) ^ 2) =
          4000 * ((redH n : ℝ) * (n : ℝ) ^ 2) := by ring
      have hnn : 0 ≤ (redH n : ℝ) * (n : ℝ) ^ 2 := mul_nonneg hH0 (by positivity)
      linarith only [ha, hb, hnn]
    linarith only [hm1, hm2, h3]
  have hcmp : (redH n : ℝ) / (200000 * (n : ℝ) ^ 3) ≤ (redH n : ℝ) / (2000 * (n : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : 2000 * (n : ℝ) ^ 2 ≤ 200000 * (n : ℝ) ^ 3 := by nlinarith only [h1]
    exact mul_le_mul_of_nonneg_left hle hH0
  exact hlhs.trans (hcmp.trans hrhs)

private theorem startCeil_slope_antitone {n : ℕ} (hn : 1 ≤ n) {i j : ℕ}
    (hij : i ≤ j) (hj : j < n) :
    (startHF n j + (redH n : ℝ)) /
        (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000)) ≤
      (startHF n i + (redH n : ℝ)) /
        (-(redXOf n i : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000)) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · refine le_trans ?_ (ih (by omega) (by omega))
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hX0 := redX0_cast n
      have hη0 := redEta_pos hn
      have hη1 := redEta_le hn
      have hXj := redXOf_bounds (by omega : j < n)
      have hXj1 := redXOf_bounds hj
      have hHF1 := startHF_bounds hn hj; dsimp only at hHF1
      have hH := redH_cast n
      have hXdiff : (redXOf n j : ℝ) - (redXOf n (j + 1) : ℝ) = 2000 * (n : ℝ) := by
        rw [redXOf_cast, redXOf_cast]; push_cast; ring
      have hx1 : -(redX0 n : ℝ) - 1000 < -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) := by
        nlinarith only [hXj.2, hX0, hη0]
      have hx12 : -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) < -(redXOf n (j + 1) : ℝ) := by
        linarith only [hXdiff, hη1, h1]
      have hstep1 := slope_le_of_step (yL := -(redH n : ℝ)) (y1 := startHF n j)
        (y2 := startHF n (j + 1)) (y := startHF n (j + 1)) hx1 hx12 hx12.le
        (by
          have hd : -(redXOf n (j + 1) : ℝ) - (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ)) ≠ 0 := by
            linarith only [hx12]
          rw [div_self hd, mul_one]; linarith)
        (by simpa only [sub_neg_eq_add] using startCeil_slope_le hn hj)
      have hstep2 : (startHF n (j + 1) + (redH n : ℝ)) /
          (-(redXOf n (j + 1) : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000)) ≤
          (startHF n (j + 1) + (redH n : ℝ)) /
            (-(redXOf n (j + 1) : ℝ) - (-(redX0 n : ℝ) - 1000)) := by
        have hpos1 : 0 < -(redXOf n (j + 1) : ℝ) - (-(redX0 n : ℝ) - 1000) := by
          nlinarith only [hXj1.2, hX0]
        have hnum_nn : 0 ≤ startHF n (j + 1) + (redH n : ℝ) := by
          simp only [startHF_eq]; nlinarith only [hHF1.1, hH, h1]
        exact div_le_div_of_nonneg_left hnum_nn hpos1 (by linarith only [hη0])
      exact hstep2.trans (by simpa [sub_neg_eq_add] using hstep1)

private theorem startFloor_x_ge {n j : ℕ} (hn : 1 ≤ n) {p : ℝ × ℝ}
    (hp : p ∈ (startFloorQ n j).map qToR) : -(redXOf n j : ℝ) + 100 ≤ p.1 := by
  have hη0 := redEta_pos hn
  rw [List.mem_map] at hp; rcases hp with ⟨p0, hp0, rfl⟩
  simp only [startFloorQ_eq] at hp0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp0
  rcases hp0 with rfl | rfl | rfl <;>
    (simp only [qToR_eq, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat]
     linarith only [hη0])

private theorem start_cover_ceil_pocket {n k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hk : k < n) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ (redChains n ψ hn hm).region) (hq0 : q 0 ≤ 0)
    (hq1 : -(redXOf n k : ℝ) ≤ q 0) (hq2 : q 0 ≤ -(redXOf n k : ℝ) + 2 * (redEta n : ℝ)) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardStart n σ k) q := by
  obtain ⟨h1, hH, hX0, hη0, hη1⟩ := start_param_pack hn
  have hgb := (redChains n ψ hn hm).mem_region_iff.mp hq
  set g := redGuardStart n σ k
  have hg_reg := redGuardStart_mem_region σ hn hm hk
  have hg0 : g 0 = -(redXOf n k : ℝ) := by simp [g, redGuardStart_eq]
  have hHF := startHF_bounds hn hk; dsimp only at hHF
  have hg1_le : g 1 ≤ startHF n k := by
    simp only [g, redGuardStart_eq, mkPlane_one]; split_ifs
    · simp only [startHF_eq]; linarith only [hHF.1, h1]
    · exact le_rfl
  rcases eq_or_lt_of_le (hg0.symm ▸ hq1 : g 0 ≤ q 0) with heq | hgq
  · exact halfSees_same_x (redChains n ψ hn hm).toSimplePolygon_isXMonotone
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hg_reg)
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hq) heq
  · rw [halfSees_iff_vertices (redChains n ψ hn hm) hg_reg hq hgq]
    refine ⟨fun v hv hgv hvq ↦ ?_, fun u hu hgu huq ↦ ?_⟩
    · rw [redChains_floor] at hv
      rcases mem_redFloor_cases hv with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
      · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hgv
        have hXk := redXOf_bounds hk; nlinarith only [hgv, hg0, hXk.2, hX0, h1]
      · have hb := (startFloor_pairwise_and_bounds hn hj).2 v hmem
        rcases lt_or_ge j k with hlt | hge
        · have : -(redXOf n j : ℝ) + 100 + 2 * (redEta n : ℝ) < -(redXOf n k : ℝ) := by
            rw [redXOf_cast, redXOf_cast]
            have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
            nlinarith only [this, hη1, h1]
          linarith only [hgv, hg0, hb.2.1, this]
        · have : -(redXOf n k : ℝ) + 2 * (redEta n : ℝ) < -(redXOf n j : ℝ) + 100 := by
            rw [redXOf_cast, redXOf_cast]
            have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
            nlinarith only [this, hη1, h1]
          have hfl_x := startFloor_x_ge hn hmem
          linarith only [hvq, hq2, hfl_x, this]
      · have hb := roundFloor_x_bounds hn hmem
        have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
        linarith only [hvq, hq0, hb.1, hPr0]
      · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [hvq, hq0, hpos]
    · rw [redChains_ceil] at hu
      rcases mem_redCeil_cases hu with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
      · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hgu
        have hXk := redXOf_bounds hk; nlinarith only [hgu, hg0, hXk.2, hX0, h1]
      · have hb := startCeil_mem_bounds hn hmem
        have hjk : j = k := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) < -(redXOf n k : ℝ) := by
              rw [redXOf_cast, redXOf_cast]
              have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
              nlinarith only [this, hη1, h1]
            linarith only [hgu, hg0, hb.2.1, this]
          · have : -(redXOf n k : ℝ) + 2 * (redEta n : ℝ) < -(redXOf n j : ℝ) := by
              rw [redXOf_cast, redXOf_cast]
              have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
              nlinarith only [this, hη1, h1]
            linarith only [huq, hq2, hb.1, this]
        subst j
        rw [List.mem_map] at hmem; rcases hmem with ⟨u0, hu0, rfl⟩
        simp only [startCeilQ_eq] at hu0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0
        rcases hu0 with rfl | rfl | rfl
        · simp only [qToR_eq, Rat.cast_neg] at hgu; linarith only [hgu, hg0]
        · have hcm := startCeil_mem_ceil (ψ := ψ) hn hm hk
          have hq_le : q 1 ≤ startHF n k + 50 * (redH n : ℝ) * (redEta n : ℝ) := by
            refine hgb.2.2.2.trans (evalPL_le_of_interval (redChains n ψ hn hm).ceil_sorted
              hcm.1 hcm.2.2 hq1 hq2 fun w hw hw1 hw2 ↦ ?_)
            rw [redChains_ceil] at hw
            rcases mem_redCeil_cases hw with rfl | ⟨j', hj', hmw⟩ | ⟨r', _, hmw⟩ | rfl
            · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hw1
              have hXk := redXOf_bounds hk; nlinarith only [hw1, hXk.2, hX0, h1]
            · have hbw := startCeil_mem_bounds hn hmw
              have hjk' : j' = k := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have : -(redXOf n j' : ℝ) + 2 * (redEta n : ℝ) < -(redXOf n k : ℝ) := by
                    rw [redXOf_cast, redXOf_cast]
                    have : (j' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
                    nlinarith only [this, hη1, h1]
                  linarith only [hw1, hbw.2.1, this]
                · have : -(redXOf n k : ℝ) + 2 * (redEta n : ℝ) < -(redXOf n j' : ℝ) := by
                    rw [redXOf_cast, redXOf_cast]
                    have : (k : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast hgt
                    nlinarith only [this, hη1, h1]
                  linarith only [hw2, hbw.1, this]
              subst j'; exact hbw.2.2.2
            · have hbw := roundCeil_x_bounds hn hmw
              have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by
                rw [redPOf_cast, redSPin_cast hn]; positivity
              have hXk := redXOf_bounds hk; nlinarith only [hw2, hbw.1, hPr0, hXk.1, hη1, h1]
            · have hpos := redRightPt_x_pos (m := ψ.length) hn
              have hXk := redXOf_bounds hk; nlinarith only [hw2, hpos, hXk.1, hη1, h1]
          have hH0 : 0 ≤ (redH n : ℝ) := by rw [hH]; positivity
          have h50 : 0 ≤ 50 * (redH n : ℝ) * (redEta n : ℝ) := by positivity
          have hlin := (lineHeight_between hgu.le huq.le hgq
            (min_le_left (g 1) (q 1)) (min_le_right (g 1) (q 1))
            (hg1_le.trans (by linarith only [h50])) hq_le).2
          simpa [startHF_eq, qToR_eq, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_div,
            Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast] using hlin
        · simp only [qToR_eq, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat] at huq
          linarith only [huq, hq2]
      · have hb := roundCeil_x_bounds hn hmem
        have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
        linarith only [huq, hq0, hb.1, hPr0]
      · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [huq, hq0, hpos]

private theorem start_cover_floor_pocket {n k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hk : k < n) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ (redChains n ψ hn hm).region) (hq0 : q 0 ≤ 0)
    (hq1 : -(redXOf n k : ℝ) + 100 ≤ q 0)
    (hq2 : q 0 ≤ -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ))
    (hqy : q 1 ≤ -(redH n : ℝ)) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardStart n σ k) q := by
  obtain ⟨h1, hH, hX0, hη0, hη1⟩ := start_param_pack hn
  have hgb := (redChains n ψ hn hm).mem_region_iff.mp hq
  set g := redGuardStart n σ k
  have hg_reg := redGuardStart_mem_region σ hn hm hk
  have hg0 : g 0 = -(redXOf n k : ℝ) := by simp [g, redGuardStart_eq]
  have hHF := startHF_bounds hn hk; dsimp only at hHF
  have hg1_ge : (redH n : ℝ) ≤ g 1 := by
    simp only [g, redGuardStart_eq, mkPlane_one]; split_ifs
    · exact le_rfl
    · simp only [startHF_eq]; linarith only [hHF.1, h1]
  have hg1_le : g 1 ≤ startHF n k := by
    simp only [g, redGuardStart_eq, mkPlane_one]; split_ifs
    · simp only [startHF_eq]; linarith only [hHF.1, h1]
    · exact le_rfl
  have hgq : g 0 < q 0 := by linarith only [hg0, hq1]
  have hfl := startFloor_mem_floor (ψ := ψ) hn hm hk
  have hq_lb : -(redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (q 0 - (-(redXOf n k : ℝ) + 100)) ≤
      q 1 := by
    have hno_in : ∀ w ∈ (redChains n ψ hn hm).floor,
        ¬ (-(redXOf n k : ℝ) + 100 < w.1 ∧ w.1 < -(redXOf n k : ℝ) + 100 + (redEta n : ℝ)) ∧
        ¬ (-(redXOf n k : ℝ) + 100 + (redEta n : ℝ) < w.1 ∧
          w.1 < -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ)) := by
      intro w hw; rw [redChains_floor] at hw
      rcases mem_redFloor_cases hw with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
      · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat]
        have hXk := redXOf_bounds hk
        exact ⟨fun ⟨h, _⟩ ↦ by nlinarith only [h, hXk.2, hX0],
          fun ⟨h, _⟩ ↦ by nlinarith only [h, hXk.2, hX0, hη0]⟩
      · have hbw := (startFloor_pairwise_and_bounds hn hj).2 w hmem
        by_cases hjk : j = k
        · subst hjk; rw [List.mem_map] at hmem; rcases hmem with ⟨w0, hw0, rfl⟩
          simp only [startFloorQ_eq] at hw0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw0
          rcases hw0 with rfl | rfl | rfl <;>
            (simp only [qToR_eq, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat]
             exact ⟨fun ⟨a, b⟩ ↦ by linarith only [a, b, hη0],
               fun ⟨a, b⟩ ↦ by linarith only [a, b, hη0]⟩)
        · rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hsep : -(redXOf n j : ℝ) + 100 + 2 * (redEta n : ℝ) < -(redXOf n k : ℝ) + 100 := by
              rw [redXOf_cast, redXOf_cast]
              have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
              nlinarith only [this, hη1, h1]
            exact ⟨fun ⟨h, _⟩ ↦ by linarith only [h, hbw.2.1, hsep],
              fun ⟨h, _⟩ ↦ by linarith only [h, hbw.2.1, hsep, hη0]⟩
          · have hsep : -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ) < -(redXOf n j : ℝ) + 100 := by
              rw [redXOf_cast, redXOf_cast]
              have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
              nlinarith only [this, hη1, h1]
            have hfl_x := startFloor_x_ge hn hmem
            exact ⟨fun ⟨_, h⟩ ↦ by linarith only [h, hfl_x, hsep, hη0],
              fun ⟨_, h⟩ ↦ by linarith only [h, hfl_x, hsep]⟩
      · have hbw := roundFloor_x_bounds hn hmem
        have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
        have hXk := redXOf_bounds hk
        exact ⟨fun ⟨_, h⟩ ↦ by nlinarith only [h, hbw.1, hPr0, hXk.1, hη1, h1],
          fun ⟨_, h⟩ ↦ by nlinarith only [h, hbw.1, hPr0, hXk.1, hη1, h1]⟩
      · have hpos := redRightPt_x_pos (m := ψ.length) hn
        have hXk := redXOf_bounds hk
        exact ⟨fun ⟨_, h⟩ ↦ by nlinarith only [h, hpos, hXk.1, hη1, h1],
          fun ⟨_, h⟩ ↦ by nlinarith only [h, hpos, hXk.1, hη1, h1]⟩
    by_cases hmid : q 0 ≤ -(redXOf n k : ℝ) + 100 + (redEta n : ℝ)
    · have hev := evalPL_eq_line_of_no_vertex_between (redChains n ψ hn hm).floor_sorted
        hfl.1 hfl.2.1 (by linarith only [hη0]) (fun w hw ↦ (hno_in w hw).1) hq1 hmid
      have hfl_ge := hgb.2.2.1; rw [XMonotoneChains.floorFun_eq] at hfl_ge
      rw [hev] at hfl_ge
      have hsimp : -(redH n : ℝ) +
          (-(redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (redEta n : ℝ) - -(redH n : ℝ)) *
            ((q 0 - (-(redXOf n k : ℝ) + 100)) /
              (-(redXOf n k : ℝ) + 100 + (redEta n : ℝ) - (-(redXOf n k : ℝ) + 100))) =
          -(redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (q 0 - (-(redXOf n k : ℝ) + 100)) := by
        field_simp [hη0.ne']; ring
      linarith only [hfl_ge, hsimp]
    · push Not at hmid
      have hev := evalPL_eq_line_of_no_vertex_between (redChains n ψ hn hm).floor_sorted
        hfl.2.1 hfl.2.2 (by linarith only [hη0]) (fun w hw ↦ (hno_in w hw).2) hmid.le hq2
      have hfl_ge := hgb.2.2.1; rw [XMonotoneChains.floorFun_eq] at hfl_ge
      rw [hev] at hfl_ge
      have hfl_min : -(redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (redEta n : ℝ) ≤ q 1 := by
        have ht0 : 0 ≤ (q 0 - (-(redXOf n k : ℝ) + 100 + (redEta n : ℝ))) /
            (-(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ) -
              (-(redXOf n k : ℝ) + 100 + (redEta n : ℝ))) :=
          div_nonneg (by linarith only [hmid]) (by linarith only [hη0])
        have hdy : 0 ≤ -(redH n : ℝ) -
            (-(redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (redEta n : ℝ)) := by
          nlinarith only [hH, hη0, h1]
        have hm1 := mul_nonneg hdy ht0
        linarith only [hfl_ge, hm1]
      have hH0 : 0 ≤ 2 * (redH n : ℝ) / 100 := by nlinarith only [hH, h1]
      have hmon := mul_le_mul_of_nonneg_left (by linarith only [hmid] :
        (redEta n : ℝ) ≤ q 0 - (-(redXOf n k : ℝ) + 100)) hH0
      linarith only [hmon, hfl_min]
  rw [halfSees_iff_vertices (redChains n ψ hn hm) hg_reg hq hgq]
  refine ⟨fun v hv hgv hvq ↦ ?_, fun u hu hgu huq ↦ ?_⟩
  · rw [redChains_floor] at hv
    rcases mem_redFloor_cases hv with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
    · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hgv
      have hXk := redXOf_bounds hk; nlinarith only [hgv, hg0, hXk.2, hX0, h1]
    · have hbw := (startFloor_pairwise_and_bounds hn hj).2 v hmem
      have hjk : j = k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : -(redXOf n j : ℝ) + 100 + 2 * (redEta n : ℝ) < -(redXOf n k : ℝ) := by
            rw [redXOf_cast, redXOf_cast]
            have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
            nlinarith only [this, hη1, h1]
          linarith only [hgv, hg0, hbw.2.1, this]
        · have : -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ) < -(redXOf n j : ℝ) + 100 := by
            rw [redXOf_cast, redXOf_cast]
            have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
            nlinarith only [this, hη1, h1]
          have hfl_x := startFloor_x_ge hn hmem
          linarith only [hvq, hq2, hfl_x, this]
      subst j
      have hden : 0 < q 0 - g 0 := sub_pos.mpr hgq
      have hray_ge : ∀ x : ℝ, g 0 ≤ x → x ≤ q 0 →
          (redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (x - g 0) ≤ lineHeight g q x := by
        intro x hxg hxq
        have hq_ge : (redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (q 0 - g 0) ≤ q 1 := by
          have : (redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (q 0 - g 0) =
              -(redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (q 0 - (-(redXOf n k : ℝ) + 100)) := by
            rw [hg0]; ring
          linarith only [this, hq_lb]
        set t := (x - g 0) / (q 0 - g 0)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxg) hden.le
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith only [hxq])
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have hconv : lineHeight g q x = (1 - t) * g 1 + t * q 1 := by
          simp only [lineHeight_eq, t]; ring
        have hm1 := mul_le_mul_of_nonneg_left hg1_ge h1t
        have hm2 := mul_le_mul_of_nonneg_left hq_ge ht0
        have hlin : (1 - t) * (redH n : ℝ) +
            t * ((redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (q 0 - g 0)) =
            (redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (x - g 0) := by
          dsimp only [t]; field_simp [hden.ne']; ring
        linarith only [hconv, hm1, hm2, hlin]
      rw [List.mem_map] at hmem; rcases hmem with ⟨v0, hv0, rfl⟩
      simp only [startFloorQ_eq] at hv0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv0
      rcases hv0 with rfl | rfl | rfl
      · have h := hray_ge _ hgv.le hvq.le
        simp only [qToR_eq, Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat] at h ⊢
        rw [hg0] at h; linarith only [h]
      · have h := hray_ge _ hgv.le hvq.le
        simp only [qToR_eq, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_div,
          Rat.cast_ofNat] at h ⊢
        rw [hg0] at h; linarith only [h]
      · simp only [qToR_eq, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat] at hvq
        linarith only [hvq, hq2]
    · have hb := roundFloor_x_bounds hn hmem
      have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
      linarith only [hvq, hq0, hb.1, hPr0]
    · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [hvq, hq0, hpos]
  · rw [redChains_ceil] at hu
    rcases mem_redCeil_cases hu with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
    · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hgu
      have hXk := redXOf_bounds hk; nlinarith only [hgu, hg0, hXk.2, hX0, h1]
    · have hbu := startCeil_mem_bounds hn hmem
      have hj_ge : k ≤ j := by
        by_contra hlt; push Not at hlt
        have : -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) < -(redXOf n k : ℝ) := by
          rw [redXOf_cast, redXOf_cast]
          have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          nlinarith only [this, hη1, h1]
        linarith only [hgu, hg0, hbu.2.1, this]
      have hu_ge : g 1 ≤ u.2 := hg1_le.trans ((startHF_mono hn hj_ge hj).trans hbu.2.2.1)
      have hq_le : q 1 ≤ g 1 := by nlinarith only [hqy, hg1_ge, hH, h1]
      have hlin := (lineHeight_between hgu.le huq.le hgq hq_le le_rfl le_rfl hq_le).2
      linarith only [hlin, hu_ge]
    · have hb := roundCeil_x_bounds hn hmem
      have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
      linarith only [huq, hq0, hb.1, hPr0]
    · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [huq, hq0, hpos]

private theorem start_ge_negH_of_not_pocket {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region) (hq0 : q 0 ≤ 0)
    (hfp : ¬ ∃ k < n, -(redXOf n k : ℝ) + 100 ≤ q 0 ∧
      q 0 ≤ -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ) ∧ q 1 ≤ -(redH n : ℝ)) :
    -(redH n : ℝ) ≤ q 1 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hX0 := redX0_cast n
  have hgb := (redChains n ψ hn hm).mem_region_iff.mp hq
  by_contra hlt; push Not at hlt
  have h0_fl : (0, yAncR n) ∈ (redChains n ψ hn hm).floor := by
    rw [redChains_floor]
    have hq' : redPtQ 0 (redPOf n 0) (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ)) ∈
        roundFloorQ n ψ 0 := by simp [roundFloorQ_eq, roundMainQ_eq, anchorMainQ_eq]
    convert mem_redFloor_of_round (r := 0) (by omega) hq' using 1
    simp only [qToR_redPtQ, redPOf_cast, Nat.cast_zero, zero_mul, yLoc_eq, Nat.zero_mod,
      ↓reduceIte, yAncR_val, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast]
    exact Prod.ext rfl (by ring)
  have hne : (redChains n ψ hn hm).floor ≠ [] :=
    List.ne_nil_of_length_pos (by have := (redChains n ψ hn hm).floor_two_le; omega)
  have hh1 : ((redChains n ψ hn hm).floor.head hne).1 ≤ q 0 := by
    rw [← XMonotoneChains.leftPt_eq_floor_head]; exact hgb.1
  have hh2 : q 0 ≤ ((redChains n ψ hn hm).floor.getLast hne).1 := by
    rw [← XMonotoneChains.rightPt_eq_floor_getLast]; exact hgb.2.1
  obtain ⟨idx, hidx, hi1, hi2⟩ :=
    exists_edge_of_mem_Icc (redChains n ψ hn hm).floor_two_le
      (redChains n ψ hn hm).floor_sorted hh1 hh2
  set a := (redChains n ψ hn hm).floor[idx]
  set b := (redChains n ψ hn hm).floor[idx + 1]
  have ha_mem : a ∈ (redChains n ψ hn hm).floor := List.getElem_mem _
  have hb_mem : b ∈ (redChains n ψ hn hm).floor := List.getElem_mem _
  have hab_lt : a.1 < b.1 :=
    pairwise_lt_getElem (redChains n ψ hn hm).floor_sorted (by omega) hidx (by omega)
  have hval_ge : ∀ w ∈ (redChains n ψ hn hm).floor, w.1 ≤ 0 → w.2 < -(redH n : ℝ) →
      ∃ k < n, w.1 = -(redXOf n k : ℝ) + 100 + (redEta n : ℝ) := by
    intro w hw hw0 hwy
    have hw_orig := hw; rw [redChains_floor] at hw
    rcases mem_redFloor_cases hw with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
    · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_neg] at hwy; linarith only [hwy]
    · rw [List.mem_map] at hmem; rcases hmem with ⟨w0, hw0', rfl⟩
      simp only [startFloorQ_eq] at hw0'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw0'
      rcases hw0' with rfl | rfl | rfl
      · simp only [qToR_eq, Rat.cast_neg] at hwy; linarith only [hwy]
      · exact ⟨j, hj, by simp [qToR_eq]⟩
      · simp only [qToR_eq, Rat.cast_neg] at hwy; linarith only [hwy]
    · have hb := roundFloor_x_bounds hn hmem
      by_cases hr'0 : r' = 0
      · subst hr'0
        have hPr0 : (redPOf n 0 : ℝ) = 0 := by simp [redPOf_cast]
        have hw_eq0 : w.1 = 0 := le_antisymm hw0 (hPr0 ▸ hb.1)
        have h1' := evalPLField_mem (redChains n ψ hn hm).floor_sorted hw_orig
        have h2' := evalPLField_mem (redChains n ψ hn hm).floor_sorted h0_fl
        rw [hw_eq0] at h1'; have heq_y : w.2 = yAncR n := by linarith only [h1', h2']
        rw [heq_y, yAncR_eq hn] at hwy; linarith only [hwy]
      · have hPr : (redSPin n : ℝ) ≤ (redPOf n r' : ℝ) := by
          rw [redPOf_cast, redSPin_cast hn]
          have : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast (by omega : 1 ≤ r')
          nlinarith only [this, h1]
        have hSP := redSPin_cast hn; nlinarith only [hw0, hb.1, hPr, hSP, h1]
    · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [hw0, hpos]
  have ha_ge : -(redH n : ℝ) ≤ a.2 := by
    by_contra hlt_a; push Not at hlt_a
    obtain ⟨k, hk, hak⟩ := hval_ge a ha_mem (hi1.trans hq0) hlt_a
    have hfl2 := (startFloor_mem_floor (ψ := ψ) hn hm hk).2.2
    obtain ⟨j2, hj2, hjeq⟩ := List.getElem_of_mem hfl2
    have hj2_x : (redChains n ψ hn hm).floor[j2].1 =
        -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ) := congrArg Prod.fst hjeq
    have hidx_lt : idx < j2 := by
      by_contra hge; push Not at hge
      have := sorted_x_le_of_le (redChains n ψ hn hm).floor_sorted hj2 (by omega) hge
      linarith only [this, hj2_x, hak, hη0]
    have hle' := sorted_x_le_of_le (redChains n ψ hn hm).floor_sorted hidx hj2 hidx_lt
    exact hfp ⟨k, hk, by linarith only [hi1, hak, hη0], by linarith only [hi2, hle', hj2_x], hlt.le⟩
  have hb_ge : -(redH n : ℝ) ≤ b.2 := by
    by_contra hlt_b; push Not at hlt_b
    have hb_le0 : b.1 ≤ 0 := by
      by_contra hgt0; push Not at hgt0
      obtain ⟨i0, hi0, h0eq⟩ := List.getElem_of_mem h0_fl
      have h0x : (redChains n ψ hn hm).floor[i0].1 = 0 := congrArg Prod.fst h0eq
      have hidx_lt : idx < i0 := by
        by_contra hge; push Not at hge
        have h1' := sorted_x_le_of_le (redChains n ψ hn hm).floor_sorted hi0 (by omega) hge
        have ha0 : a.1 = 0 := le_antisymm (hi1.trans hq0) (by linarith only [h1', h0x])
        have hq_eq0 : q 0 = 0 := le_antisymm hq0 (by linarith only [hi1, ha0])
        have : (redChains n ψ hn hm).floor[i0].1 < (redChains n ψ hn hm).floor[idx + 1].1 := by
          linarith only [h0x, hgt0]
        have hi0_lt : i0 < idx + 1 := by
          by_contra hge2; push Not at hge2
          have := sorted_x_le_of_le (redChains n ψ hn hm).floor_sorted hidx hi0 hge2
          linarith only [this, h0x, hgt0]
        have hidx_eq : idx = i0 := by
          rcases eq_or_lt_of_le hge with rfl | hlt'
          · rfl
          · have := pairwise_lt_getElem (redChains n ψ hn hm).floor_sorted hi0 (by omega) hlt'
            linarith only [this, h0x, ha0]
        subst hidx_eq
        have hfl_at0 : (redChains n ψ hn hm).floorFun (q 0) = yAncR n := by
          rw [hq_eq0]; rw [XMonotoneChains.floorFun_eq, evalPL_eq_evalPLField]
          exact evalPLField_mem (redChains n ψ hn hm).floor_sorted h0_fl
        rw [yAncR_eq hn] at hfl_at0; linarith only [hfl_at0, hgb.2.2.1, hlt]
      have hle' := sorted_x_le_of_le (redChains n ψ hn hm).floor_sorted hidx hi0 hidx_lt
      linarith only [hle', h0x, hgt0]
    obtain ⟨k, hk, hbk⟩ := hval_ge b hb_mem hb_le0 hlt_b
    have hfl0 := (startFloor_mem_floor (ψ := ψ) hn hm hk).1
    obtain ⟨j0, hj0, hjeq⟩ := List.getElem_of_mem hfl0
    have hj0_x : (redChains n ψ hn hm).floor[j0].1 = -(redXOf n k : ℝ) + 100 :=
      congrArg Prod.fst hjeq
    have hj0_lt : j0 < idx + 1 := by
      by_contra hge; push Not at hge
      have := sorted_x_le_of_le (redChains n ψ hn hm).floor_sorted hidx hj0 hge
      linarith only [this, hj0_x, hbk, hη0]
    have hle' := sorted_x_le_of_le (redChains n ψ hn hm).floor_sorted hj0
      (by omega : idx < (redChains n ψ hn hm).floor.length) (by omega : j0 ≤ idx)
    exact hfp ⟨k, hk, by linarith only [hle', hj0_x, hi1], by linarith only [hi2, hbk, hη0], hlt.le⟩
  have hfl_ge : -(redH n : ℝ) ≤ (redChains n ψ hn hm).floorFun (q 0) := by
    rw [XMonotoneChains.floorFun_eq, evalPL_eq_evalPLField]
    rw [evalPLField_on_edge (redChains n ψ hn hm).floor_sorted hidx hi1 hi2]
    have ht0 : 0 ≤ (q 0 - a.1) / (b.1 - a.1) :=
      div_nonneg (sub_nonneg.mpr hi1) (sub_pos.mpr hab_lt).le
    have ht1 : (q 0 - a.1) / (b.1 - a.1) ≤ 1 :=
      (div_le_one (sub_pos.mpr hab_lt)).mpr (by linarith only [hi2])
    nlinarith only [ha_ge, hb_ge, ht0, ht1]
  linarith only [hfl_ge, hgb.2.2.1, hlt]

/-- Coverage of every point `q` in the start zone (`q 0 ≤ 0`) by `redGuardL` or `redGuardStart`. -/
theorem satGuards_cover_start {n : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ (redChains n ψ hn hm).region) (hq0 : q 0 ≤ 0) :
    ∃ g ∈ satGuards n ψ σ, HalfSees (redChains n ψ hn hm).toSimplePolygon g q := by
  by_cases hcp : ∃ k < n, -(redXOf n k : ℝ) ≤ q 0 ∧ q 0 ≤ -(redXOf n k : ℝ) + 2 * (redEta n : ℝ)
  · rcases hcp with ⟨k, hk, hq1, hq2⟩
    exact ⟨redGuardStart n σ k, redGuardStart_mem_satGuards ψ σ hk,
      start_cover_ceil_pocket σ hn hm hk hq hq0 hq1 hq2⟩
  by_cases hfp : ∃ k < n, -(redXOf n k : ℝ) + 100 ≤ q 0 ∧
      q 0 ≤ -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ) ∧ q 1 ≤ -(redH n : ℝ)
  · rcases hfp with ⟨k, hk, hq1, hq2, hqy⟩
    exact ⟨redGuardStart n σ k, redGuardStart_mem_satGuards ψ σ hk,
      start_cover_floor_pocket σ hn hm hk hq hq0 hq1 hq2 hqy⟩
  refine ⟨redGuardL n, redGuardL_mem_satGuards n ψ σ, ?_⟩
  obtain ⟨h1, hH, hX0, hη0, hη1⟩ := start_param_pack hn
  have hgb := (redChains n ψ hn hm).mem_region_iff.mp hq
  have hxL_eq : (redChains n ψ hn hm).xL = -(redX0 n : ℝ) - 1000 := redChains_xL n ψ hn hm
  set g := redGuardL n
  have hg_reg := redGuardL_mem_region (ψ := ψ) hn hm
  have hg0 : g 0 = -(redX0 n : ℝ) - 1000 := by simp [g, redGuardL_eq]
  have hg1 : g 1 = -(redH n : ℝ) := by simp [g, redGuardL_eq]
  rcases eq_or_lt_of_le (by rw [hg0, ← hxL_eq]; exact hgb.1 : g 0 ≤ q 0) with heq | hgq
  · exact halfSees_same_x (redChains n ψ hn hm).toSimplePolygon_isXMonotone
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hg_reg)
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hq) heq
  · have hq_ge_negH := start_ge_negH_of_not_pocket hn hm hq hq0 hfp
    rw [halfSees_iff_vertices (redChains n ψ hn hm) hg_reg hq hgq]
    refine ⟨fun v hv hgv hvq ↦ ?_, fun u hu hgu huq ↦ ?_⟩
    · have hv_le : v.2 ≤ -(redH n : ℝ) := by
        rw [redChains_floor] at hv
        rcases mem_redFloor_cases hv with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
        · simp [redLeftPtQ_eq, qToR_eq]
        · exact (startFloor_pairwise_and_bounds hn hj).2 v hmem |>.2.2.2
        · have hb := roundFloor_x_bounds hn hmem
          have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
          linarith only [hvq, hq0, hb.1, hPr0]
        · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [hvq, hq0, hpos]
      have hlin := (lineHeight_between hgv.le hvq.le hgq (by rw [hg1]) hq_ge_negH
        (le_max_left _ _) (le_max_right _ _)).1
      linarith only [hv_le, hlin]
    · rw [redChains_ceil] at hu
      rcases mem_redCeil_cases hu with rfl | ⟨i, hi, hmem⟩ | ⟨r', _, hmem⟩ | rfl
      · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hgu
        linarith only [hgu, hg0]
      · have hbu := startCeil_mem_bounds hn hmem
        have hnot_i : -(redXOf n i : ℝ) + 2 * (redEta n : ℝ) < q 0 := by
          by_contra hle; push Not at hle
          exact hcp ⟨i, hi, by linarith only [hbu.1, hgu, huq], hle⟩
        have hex_j : ∃ j < n, -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) < q 0 ∧
            (∀ j' < n, j < j' → q 0 < -(redXOf n j' : ℝ)) := by
          set S := Finset.filter (fun j ↦ -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) < q 0)
            (Finset.range n)
          have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hnot_i⟩⟩
          refine ⟨S.max' hS, Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1,
            (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun j' hj' hlt ↦ ?_⟩
          have hnot : ¬ (-(redXOf n j' : ℝ) + 2 * (redEta n : ℝ) < q 0) := fun hm' ↦ by
            have := Finset.le_max' S j' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj', hm'⟩)
            omega
          push Not at hnot
          by_contra hge; push Not at hge
          exact hcp ⟨j', hj', hge, hnot⟩
        rcases hex_j with ⟨j, hj, hqj_lo, hqj_hi⟩
        have hij : i ≤ j := by
          by_contra hlt; push Not at hlt
          linarith only [huq, hbu.1, hqj_hi i hi hlt]
        have hslope_q : (q 1 - g 1) / (q 0 - g 0) ≤
            (startHF n j + (redH n : ℝ)) /
              (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000)) := by
          have hcl_j := (startCeil_mem_ceil (ψ := ψ) hn hm hj).2.2
          have hx1 : -(redX0 n : ℝ) - 1000 < -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) := by
            have hXj := redXOf_bounds hj; nlinarith only [hXj.2, hX0, hη0]
          by_cases hj1 : j + 1 < n
          · have hq_lt : q 0 < -(redXOf n (j + 1) : ℝ) := hqj_hi (j + 1) hj1 (by omega)
            have hcl_j1 := (startCeil_mem_ceil (ψ := ψ) hn hm hj1).1
            have hno : ∀ w ∈ (redChains n ψ hn hm).ceil,
                ¬ (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ) < w.1 ∧
                  w.1 < -(redXOf n (j + 1) : ℝ)) := by
              intro w hw ⟨hw1, hw2⟩; rw [redChains_ceil] at hw
              rcases mem_redCeil_cases hw with rfl | ⟨j', hj', hmw⟩ | ⟨r', _, hmw⟩ | rfl
              · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg,
                  Rat.cast_ofNat] at hw1
                have hXj := redXOf_bounds hj; nlinarith only [hw1, hXj.2, hX0, hη0]
              · have hbw := startCeil_mem_bounds hn hmw
                rcases le_or_gt j' j with hle | hgt
                · have : -(redXOf n j' : ℝ) + 2 * (redEta n : ℝ) ≤
                      -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) := by
                    rw [redXOf_cast, redXOf_cast]
                    have : (j' : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
                    nlinarith only [this, h1]
                  linarith only [hw1, hbw.2.1, this]
                · have : -(redXOf n (j + 1) : ℝ) ≤ -(redXOf n j' : ℝ) := by
                    rw [redXOf_cast, redXOf_cast]
                    have : ((j + 1 : ℕ) : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hgt
                    nlinarith only [this, h1]
                  linarith only [hw2, hbw.1, this]
              · have hbw := roundCeil_x_bounds hn hmw
                have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by
                  rw [redPOf_cast, redSPin_cast hn]; positivity
                have hXj1 := redXOf_bounds hj1; nlinarith only [hw2, hbw.1, hPr0, hXj1.1, h1]
              · have hpos := redRightPt_x_pos (m := ψ.length) hn
                have hXj1 := redXOf_bounds hj1; nlinarith only [hw2, hpos, hXj1.1, h1]
            have hev := evalPL_eq_line_of_no_vertex_between (redChains n ψ hn hm).ceil_sorted
              hcl_j hcl_j1 (by linarith only [hqj_lo, hq_lt]) hno hqj_lo.le hq_lt.le
            have hq_line : q 1 ≤ startHF n j + (startHF n (j + 1) - startHF n j) *
                ((q 0 - (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ))) /
                  (-(redXOf n (j + 1) : ℝ) - (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ)))) := by
              have := hgb.2.2.2; rw [XMonotoneChains.ceilFun_eq] at this
              rw [hev] at this; exact this
            have hst := slope_le_of_step (yL := -(redH n : ℝ)) hx1
              (by linarith only [hqj_lo, hq_lt])
              hqj_lo.le hq_line (by simpa only [sub_neg_eq_add] using startCeil_slope_le hn hj1)
            simpa [hg0, hg1, sub_neg_eq_add] using hst
          · have hcl_0 : (0, 30 * (n : ℝ)) ∈ (redChains n ψ hn hm).ceil := by
              rw [redChains_ceil]
              have h0 : redPtQ 0 (redPOf n 0) (30 * (n : ℚ)) ∈ roundCeilQ n ψ 0 := by
                simp [roundCeilQ_eq, roundOppQ_eq, anchorOppQ_eq]
              convert mem_redCeil_of_round (r := 0) (by omega) h0 using 1
              simp [qToR_redPtQ, redPOf_cast, yLoc_eq]
            have hno : ∀ w ∈ (redChains n ψ hn hm).ceil,
                ¬ (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ) < w.1 ∧ w.1 < 0) := by
              intro w hw ⟨hw1, hw2⟩; rw [redChains_ceil] at hw
              rcases mem_redCeil_cases hw with rfl | ⟨j', hj', hmw⟩ | ⟨r', _, hmw⟩ | rfl
              · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg,
                  Rat.cast_ofNat] at hw1
                have hXj := redXOf_bounds hj; nlinarith only [hw1, hXj.2, hX0, hη0]
              · have hbw := startCeil_mem_bounds hn hmw
                have : -(redXOf n j' : ℝ) + 2 * (redEta n : ℝ) ≤
                    -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) := by
                  rw [redXOf_cast, redXOf_cast]
                  have : (j' : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : j' ≤ j)
                  nlinarith only [this, h1]
                linarith only [hw1, hbw.2.1, this]
              · have hbw := roundCeil_x_bounds hn hmw
                have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by
                  rw [redPOf_cast, redSPin_cast hn]; positivity
                linarith only [hw2, hbw.1, hPr0]
              · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [hw2, hpos]
            have hXj := redXOf_bounds hj
            have hlt0 : -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) < 0 := by
              nlinarith only [hXj.1, hη1, h1]
            have hev := evalPL_eq_line_of_no_vertex_between (redChains n ψ hn hm).ceil_sorted
              hcl_j hcl_0 hlt0 hno hqj_lo.le hq0
            have hq_line : q 1 ≤ startHF n j + (30 * (n : ℝ) - startHF n j) *
                ((q 0 - (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ))) /
                  (0 - (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ)))) := by
              have := hgb.2.2.2; rw [XMonotoneChains.ceilFun_eq] at this
              rw [hev] at this; exact this
            have hHFj := startHF_bounds hn hj; dsimp only at hHFj
            have hneg_slope : (30 * (n : ℝ) - startHF n j) /
                (0 - (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ))) ≤
                (startHF n j - (-(redH n : ℝ))) /
                  (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000)) := by
              have h1' : (30 * (n : ℝ) - startHF n j) /
                  (0 - (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ))) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg
                  (by simp only [startHF_eq]; nlinarith only [hHFj.1, hH, h1])
                  (by linarith only [hlt0])
              have h2' : 0 ≤ (startHF n j - (-(redH n : ℝ))) /
                  (-(redXOf n j : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000)) :=
                div_nonneg (by simp only [startHF_eq]; nlinarith only [hHFj.1, hH, h1])
                  (sub_pos.mpr hx1).le
              linarith only [h1', h2']
            have hst := slope_le_of_step hx1 hlt0 hqj_lo.le hq_line hneg_slope
            simpa [hg0, hg1, sub_neg_eq_add] using hst
        have hslope_i := hslope_q.trans (startCeil_slope_antitone hn hij hj)
        have hHFi := startHF_bounds hn hi; dsimp only at hHFi
        have hslope_u : (startHF n i + (redH n : ℝ)) /
            (-(redXOf n i : ℝ) + 2 * (redEta n : ℝ) - (-(redX0 n : ℝ) - 1000)) ≤
            (u.2 - g 1) / (u.1 - g 0) := by
          have hpos_u : 0 < u.1 - g 0 := sub_pos.mpr hgu
          have hnum_le : startHF n i + (redH n : ℝ) ≤ u.2 - g 1 := by
            rw [hg1]; linarith only [hbu.2.2.1]
          have hden_le : u.1 - g 0 ≤ -(redXOf n i : ℝ) + 2 * (redEta n : ℝ) -
              (-(redX0 n : ℝ) - 1000) := by rw [hg0]; linarith only [hbu.2.1]
          have hnum_nn : 0 ≤ startHF n i + (redH n : ℝ) := by
            simp only [startHF_eq]; nlinarith only [hHFi.1, hH, h1]
          exact div_le_div₀ (by linarith only [hnum_nn, hnum_le]) hnum_le hpos_u hden_le
        have htot := hslope_i.trans hslope_u
        have hmul := mul_le_mul_of_nonneg_right htot (sub_pos.mpr hgu).le
        have hsimp : (u.2 - g 1) / (u.1 - g 0) * (u.1 - g 0) = u.2 - g 1 :=
          div_mul_cancel₀ _ (sub_pos.mpr hgu).ne'
        have hsimp2 : (q 1 - g 1) / (q 0 - g 0) * (u.1 - g 0) =
            (q 1 - g 1) * ((u.1 - g 0) / (q 0 - g 0)) := by ring
        simp only [lineHeight_eq]; linarith only [hmul, hsimp, hsimp2]
      · have hb := roundCeil_x_bounds hn hmem
        have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
        linarith only [huq, hq0, hb.1, hPr0]
      · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [huq, hq0, hpos]

/-! ### Coverage of Band 1 (`yAnc ≤ yLoc r (q 1) ≤ -17000 * n²`) -/

/-- Coverage of Band 1 of round `r`: `redGuardAnc n r` sees every point `q` in round `r` with
`yAncR n ≤ yLoc r (q 1) ≤ -17000 * n²`. -/
theorem satGuards_cover_band1 {n r : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_lo : (redPOf n r : ℝ) ≤ q 0) (hq_hi : q 0 ≤ roundEndX n ψ.length r)
    (hy_lo : yAncR n ≤ yLoc r (q 1)) (hy_hi : yLoc r (q 1) ≤ -17000 * (n : ℝ) ^ 2) :
    ∃ g ∈ satGuards n ψ σ, HalfSees (redChains n ψ hn hm).toSimplePolygon g q := by
  refine ⟨redGuardAnc n r, redGuardAnc_mem_satGuards σ hr, ?_⟩
  set g := redGuardAnc n r
  have hg_reg := redGuardAnc_mem_region (ψ := ψ) hn hm hr
  have hg0 : g 0 = (redPOf n r : ℝ) := by simp [g, redGuardAnc_eq]
  have hg1 : yLoc r (g 1) = yAncR n := by simp [g, redGuardAnc_eq, yLoc_yLoc]
  rcases eq_or_lt_of_le (hg0.symm ▸ hq_lo : g 0 ≤ q 0) with heq | hgq
  · exact halfSees_same_x (redChains n ψ hn hm).toSimplePolygon_isXMonotone
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hg_reg)
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hq) heq
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hH := redH_cast n
    have hyA := yAncR_eq hn
    have hyA_le : yAncR n ≤ -17000 * (n : ℝ) ^ 2 := by nlinarith only [hyA, hH, h1]
    refine halfSees_of_round_loc hn hm hr hg_reg hq (by rw [hg0]) hq_hi hgq ?_ ?_
    · intro v hv hgv hvq
      have hM := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 v hv
      have hlin := (lineHeightLoc_between hgv.le hvq.le hgq (by rw [hg1]) hy_lo
        (by rw [hg1]; exact hyA_le) hy_hi).1
      linarith only [hM.2.2.2, hlin]
    · intro u hu hgu huq
      have hO := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 u hu
      have hlin := (lineHeightLoc_between hgu.le huq.le hgq (by rw [hg1]) hy_lo
        (by rw [hg1]; exact hyA_le) hy_hi).2
      linarith only [hO.2.2.1, hlin]

end Papers.arxiv_2204_13143
