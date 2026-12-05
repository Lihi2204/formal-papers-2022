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

public import Papers.arxiv_2204_13143.ReductionCompletenessBand2

/-!
# Band-3 Completeness Coverage, Part 1 (`arXiv:2204.13143`)

Proves that `satGuards n ψ σ` half-guards every point `q` in Band 3 (`yLoc r (q 1) < yAncR n`) of
every clause round `r < ψ.length`, assuming the boundary dummy slots `0` and `n - 1` have
`σ = true` and do not occur in clause `r`, and that clause `r` has at least one satisfied literal
under `σ`.

## Main results

* `Papers.arxiv_2204_13143.band3_cover_anc`, `Papers.arxiv_2204_13143.band3_cover_g1_true`,
  `Papers.arxiv_2204_13143.band3_cover_sub3a_false`,
  `Papers.arxiv_2204_13143.band3_cover_g1_false`:
  left-half Band-3 coverage lemmas.
-/

public section

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

/-! ### Main-Chain Evaluation and Cross-Round Clearance Helpers -/

/-- The main chain of round `r` (`floor` on even rounds, `ceil` on odd rounds). -/
@[expose] noncomputable def roundMainCh (n : ℕ) (ψ : CNF ℕ) (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (r : ℕ) : List (ℝ × ℝ) :=
  if r % 2 = 0 then (redChains n ψ hn hm).floor else (redChains n ψ hn hm).ceil

theorem roundMainCh_eq (n : ℕ) (ψ : CNF ℕ) (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (r : ℕ) :
    roundMainCh n ψ hn hm r =
      if r % 2 = 0 then (redChains n ψ hn hm).floor else (redChains n ψ hn hm).ceil := rfl

theorem roundMainCh_sorted {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    (roundMainCh n ψ hn hm r).Pairwise (fun a b ↦ a.1 < b.1) := by
  dsimp only [roundMainCh]; split_ifs
  · exact (redChains n ψ hn hm).floor_sorted
  · exact (redChains n ψ hn hm).ceil_sorted

theorem mem_roundMainCh_of_roundMain {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {p : ℝ × ℝ} (hp : p ∈ (roundMainQ n ψ r).map qToR) :
    p ∈ roundMainCh n ψ hn hm r := by
  rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
  dsimp only [roundMainCh]; split_ifs with hpar
  · rw [redChains_floor]; exact mem_redFloor_of_round hr (by simpa [roundFloorQ_eq, hpar] using hz)
  · rw [redChains_ceil]; exact mem_redCeil_of_round hr (by simpa [roundCeilQ_eq, hpar] using hz)

theorem mem_roundMain_of_roundMainCh {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {v : ℝ × ℝ} (hv : v ∈ roundMainCh n ψ hn hm r)
    (hv1 : (redPOf n r : ℝ) < v.1) (hv2 : v.1 < roundEndX n ψ.length r) :
    v ∈ (roundMainQ n ψ r).map qToR := by
  have hch := mem_round_chain_of_between hn hm hr hv1 hv2
  dsimp only [roundMainCh] at hv; split_ifs at hv with hpar
  · simpa [roundFloorQ_eq, hpar] using hch.1 hv
  · simpa [roundCeilQ_eq, hpar] using hch.2 hv

theorem evalMain_ge {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    {a b : ℝ × ℝ} {m : ℝ} (ha : a ∈ roundMainCh n ψ hn hm r) (hb : b ∈ roundMainCh n ψ hn hm r)
    (h1' : a.1 ≤ q 0) (h2' : q 0 ≤ b.1)
    (hm_bd : ∀ v ∈ roundMainCh n ψ hn hm r, a.1 ≤ v.1 → v.1 ≤ b.1 → m ≤ yLoc r v.2) :
    m ≤ yLoc r (q 1) := by
  have hq_ge : yLoc r (evalPL (roundMainCh n ψ hn hm r) (q 0)) ≤ yLoc r (q 1) :=
    (round_main_opp_eval_bounds hn hm hq).1
  refine le_trans ?_ hq_ge
  by_cases hpar : r % 2 = 0
  · simp only [yLoc_eq, hpar, ↓reduceIte]
    exact evalPL_ge_of_interval (roundMainCh_sorted hn hm) ha hb h1' h2' fun v hv hv1 hv2 ↦ by
      simpa [yLoc_eq, hpar] using hm_bd v hv hv1 hv2
  · simp only [yLoc_eq, hpar, ↓reduceIte]
    have hle := evalPL_le_of_interval (roundMainCh_sorted hn hm) ha hb h1' h2' (M := -m)
      fun v hv hv1 hv2 ↦ by
        have := hm_bd v hv hv1 hv2; simp only [yLoc_eq, hpar, ↓reduceIte] at this
        linarith only [this]
    linarith only [hle]

theorem evalMain_line {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    {a b : ℝ × ℝ} (ha : a ∈ roundMainCh n ψ hn hm r) (hb : b ∈ roundMainCh n ψ hn hm r)
    (hab : a.1 < b.1) (hno : ∀ v ∈ roundMainCh n ψ hn hm r, ¬ (a.1 < v.1 ∧ v.1 < b.1))
    (h1' : a.1 ≤ q 0) (h2' : q 0 ≤ b.1) :
    yLoc r a.2 + (yLoc r b.2 - yLoc r a.2) * ((q 0 - a.1) / (b.1 - a.1)) ≤ yLoc r (q 1) := by
  have hq_ge : yLoc r (evalPL (roundMainCh n ψ hn hm r) (q 0)) ≤ yLoc r (q 1) :=
    (round_main_opp_eval_bounds hn hm hq).1
  refine le_trans ?_ hq_ge
  rw [evalPL_eq_line_of_no_vertex_between (roundMainCh_sorted hn hm) ha hb hab hno h1' h2']
  rw [yLoc_add, mul_comm (b.2 - a.2), yLoc_mul, yLoc_sub]
  exact le_of_eq (by ring)

/-- Explicit 7-vertex expansion of `(gadgetMainQ n ψ r k).map qToR`. -/
theorem gadgetMain_map_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    let bx := gadBx n r k
    let yT := gadYT n ψ r k
    let yF := gadYF n k
    let sD := (((gadgetSrcQ n ψ r k).2.2 : ℝ) - yT) / (bx - ((gadgetSrcQ n ψ r k).2.1 : ℝ))
    let sF := (((gadgetSrcQ n ψ r k).1.2 : ℝ) - yF) /
      (bx + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ))
    let sE := (gadYv1 n k - gadYv11 n k) / (600 * (n : ℝ) - 2)
    (gadgetMainQ n ψ r k).map qToR =
      [(bx, yLoc r yT),
       (bx + (redEta n : ℝ), yLoc r (yT - sD * (redEta n : ℝ))),
       (bx + 600 * (n : ℝ) - 1, yLoc r (gadYv11 n k)),
       (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ), yLoc r (gadYv11 n k - sE * (redEta n : ℝ))),
       (bx + 600 * (n : ℝ), yLoc r yF),
       (bx + 600 * (n : ℝ) + (redEta n : ℝ), yLoc r (yF - sF * (redEta n : ℝ))),
       (bx + 605 * (n : ℝ), yLoc r (gadYv14 n ψ r k))] := by
  dsimp only
  have hdt_cast : ((if redLitInClause ψ r (redVarAt n r k) true = true then
      redAlpha n * ((n - k : ℕ) : ℚ) / 2 else 0 : ℚ) : ℝ) = gadDT n ψ r k := by
    simp only [gadDT_eq]; split_ifs <;> simp
  have hv14_cast : ((if redLitInClause ψ r (redVarAt n r k) false = true then
      -redH n + redAlpha n * ((n - k : ℕ) : ℚ) * ((n - k : ℕ) : ℚ) -
        redAlpha n * ((n - k : ℕ) : ℚ) / 100
      else -redH n + redAlpha n * ((n - k : ℕ) : ℚ) * ((n - k : ℕ) : ℚ) : ℚ) : ℝ) =
      gadYv14 n ψ r k := by
    simp only [gadYv14_eq, gadYF_eq, gadBy0_eq]; split_ifs <;> push_cast <;> ring
  simp only [gadgetMainQ_eq]
  simp only [List.map_cons, List.map_nil, qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one, hdt_cast]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Prod.ext rfl (congrArg (yLoc r) (by simp only [gadYT_eq, gadBy0_eq]; ring))
  · exact Prod.ext rfl (congrArg (yLoc r) (by simp only [gadYT_eq, gadBy0_eq, gadBx_val]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv11_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv1_eq, gadYv11_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYF_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYF_eq, gadBy0_eq, gadBx_val]; ring))
  · refine Prod.ext (by simp only [gadBx_val]) (congrArg (yLoc r) ?_)
    convert hv14_cast using 1

theorem mainCh_in_gadk {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) (hk : k < n) {v : ℝ × ℝ} (hv : v ∈ roundMainCh n ψ hn hm r)
    (hv1 : gadBx n r k - 1000 * (n : ℝ) < v.1) (hv2 : v.1 < gadBx n r k + 2000 * (n : ℝ)) :
    v ∈ (gadgetMainQ n ψ r k).map qToR := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη1 := redEta_le hn
  have hbxk := gadBx_eq (n := n) (r := r) hk
  have hC3 := xC3R_eq (n := n) (r := r) hn
  have hE := roundEndX_ge_xC3R (n := n) (m := ψ.length) (r := r) hn
  have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hv_gtP : (redPOf n r : ℝ) < v.1 := by nlinarith only [hv1, hbxk, hk0, h1]
  have hv_ltE : v.1 < roundEndX n ψ.length r := by nlinarith only [hv2, hbxk, hC3, hE, hk_le, h1]
  rcases mem_roundMain_in_gadget (mem_roundMain_of_roundMainCh hn hm hr hv hv_gtP hv_ltE) with
      ha | ⟨j, hj, hm'⟩ | rfl
  · have hb := (anchorMain_pairwise_and_bounds (r := r) hn).2 v ha
    nlinarith only [hv1, hbxk, hb.2.1, hk0, hη1, h1]
  · have hb := (gadgetMain_pairwise_and_bounds hn hj).2 v hm'
    have hjk : j = k := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hbxj := gadBx_eq (n := n) (r := r) hj
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        nlinarith only [hv1, hb.2.1, hbxj, hbxk, this, h1]
      · have hbxj := gadBx_eq (n := n) (r := r) hj
        have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        nlinarith only [hv2, hb.1, hbxj, hbxk, this, h1]
    subst hjk; exact hm'
  · nlinarith only [hv2, hbxk, hC3, hk_le, h1]

/-- Universal opposite-chain clearance for a cross-round ray passing at or below `10 * n` at
`x = P_r` with downward slope at most `-0.95`. -/
theorem cross_round_clear_opp {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n)
    {g q : EuclideanSpace ℝ (Fin 2)} (hg_ltP : g 0 < (redPOf n r : ℝ))
    (hP_ltq : (redPOf n r : ℝ) < q 0)
    (hatP : lineHeightLoc r g q (redPOf n r : ℝ) ≤ 10 * (n : ℝ))
    (hslope : (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) ≤ -95 / 100) :
    ∀ u ∈ (roundOppQ n ψ r).map qToR, u.1 < q 0 → lineHeightLoc r g q u.1 ≤ yLoc r u.2 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hgq : g 0 < q 0 := hg_ltP.trans hP_ltq
  intro u hu _
  have hshift : lineHeightLoc r g q u.1 =
      lineHeightLoc r g q (redPOf n r : ℝ) +
        (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) * (u.1 - (redPOf n r : ℝ)) := by
    simp only [lineHeightLoc_eq]; field_simp [(sub_pos.mpr hgq).ne']; ring
  rcases mem_roundOpp_in_gadget hu with ha | ⟨j, hj, hm'⟩
  · rw [List.mem_map] at ha; rcases ha with ⟨u0, hu0, rfl⟩
    simp only [anchorOppQ_eq] at hu0; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0
    rcases hu0 with rfl | rfl | rfl | rfl
    · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      linarith only [hatP, h1]
    · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_natCast] at hshift ⊢
      have hdx : (redPOf n r : ℝ) + 100 * (n : ℝ) - (redPOf n r : ℝ) = 100 * (n : ℝ) := by ring
      rw [hshift, hdx]
      have hm1 := mul_le_mul_of_nonneg_right hslope
        (by linarith only [h1] : (0 : ℝ) ≤ 100 * (n : ℝ))
      linarith only [hatP, hm1, h1]
    · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
        Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] at hshift ⊢
      have hdx : 100 * (n : ℝ) ≤ (redPOf n r : ℝ) + 100 * (n : ℝ) + (redEta n : ℝ) -
          (redPOf n r : ℝ) := by linarith only [hη0]
      have hm1 := mul_le_mul_of_nonneg_right hslope
        (by linarith only [hdx, h1] :
          (0 : ℝ) ≤ (redPOf n r : ℝ) + 100 * (n : ℝ) + (redEta n : ℝ) - (redPOf n r : ℝ))
      have hH := redH_cast n; have hα2 := redAlpha_mul_sq hn
      have hnn : 0 ≤ (-60 * (n : ℝ) -
          (-(redH n : ℝ) + 2 * (redAlpha n : ℝ) * (n : ℝ) * (n : ℝ))) /
          (100 * (n : ℝ)) * (redEta n : ℝ) :=
        mul_nonneg (div_nonneg (by nlinarith only [hH, hα2, h1]) (by linarith only [h1])) hη0.le
      rw [hshift]; linarith only [hatP, hm1, hdx, hnn, h1]
    · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_natCast] at hshift ⊢
      have hdx : 100 * (n : ℝ) ≤ (redPOf n r : ℝ) + 100 * (n : ℝ) + 2 * (redEta n : ℝ) -
          (redPOf n r : ℝ) := by linarith only [hη0]
      have hm1 := mul_le_mul_of_nonneg_right hslope
        (by linarith only [hdx, h1] :
          (0 : ℝ) ≤ (redPOf n r : ℝ) + 100 * (n : ℝ) + 2 * (redEta n : ℝ) - (redPOf n r : ℝ))
      rw [hshift]; linarith only [hatP, hm1, hdx, h1]
  · have hb := (gadgetOpp_pairwise_and_bounds hn hj).2 u hm'
    have hbxj := gadBx_eq (n := n) (r := r) hj
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hdx : 18000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) ≤ u.1 - (redPOf n r : ℝ) := by
      nlinarith only [hb.1, hbxj, hj0, h1]
    have hm1 := mul_le_mul_of_nonneg_right hslope
      (by nlinarith only [hdx, h1] : (0 : ℝ) ≤ u.1 - (redPOf n r : ℝ))
    rw [hshift]; nlinarith only [hatP, hm1, hdx, hb.2.2.1, h1]

/-- Universal far-main-vertex clearance for a downward ray of slope at most `-0.9` with target
`yLoc r (q 1) ≥ -H - 1` and `q 0 - v.1 ≥ 4 * n`. -/
theorem cross_round_clear_main_far {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n)
    {g q : EuclideanSpace ℝ (Fin 2)} (hgq : g 0 < q 0)
    (hq_ge : -(redH n : ℝ) - 1 ≤ yLoc r (q 1))
    (hslope : (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) ≤ -9 / 10)
    {v : ℝ × ℝ} (hv : v ∈ (roundMainQ n ψ r).map qToR) (hfar : 4 * (n : ℝ) ≤ q 0 - v.1) :
    yLoc r v.2 ≤ lineHeightLoc r g q v.1 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hyA := yAncR_eq hn
  have hM := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 v hv
  have hshift : lineHeightLoc r g q v.1 =
      yLoc r (q 1) - (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) * (q 0 - v.1) := by
    simp only [lineHeightLoc_eq]; field_simp [(sub_pos.mpr hgq).ne']; ring
  have hmul := mul_le_mul_of_nonneg_right hslope (by linarith only [hfar, h1] : 0 ≤ q 0 - v.1)
  rw [hshift]; linarith only [hM.2.2.2, hyA, hq_ge, hmul, hfar, h1]

/-- Common properties of `gLastSrc = redGuardSrc n ψ σ r (n - 1)` under dummy-slot hypotheses. -/
theorem lastSrc_coords {n r : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool) (hn : 1 ≤ n)
    (hr : r < ψ.length) (hdummyL : σ (redVarAt n r (n - 1)) = true)
    (hnoT : ∀ r' < ψ.length, redLitInClause ψ r' (redVarAt n r (n - 1)) true = false) :
    let g := redGuardSrc n ψ σ r (n - 1)
    (redPOf n r : ℝ) - g 0 = 20000 * (n : ℝ) ^ 2 ∧
      (redH n : ℝ) - 1 / 50 ≤ yLoc r (g 1) ∧ yLoc r (g 1) ≤ (redH n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hX0 := redX0_cast n
  have hSP := redSPin_cast hn
  have hlast : n - 1 < n := by omega
  have hsrc := (redGuardSrc_eq_gadgetSrcQ (r := r) (k := n - 1) (ψ := ψ) σ hlast).1 hdummyL
  dsimp only; rw [hsrc]; simp only [mkPlane_zero, mkPlane_one, yLoc_yLoc]
  by_cases hr0 : r = 0
  · subst hr0
    have hv : redVarAt n 0 (n - 1) = 0 := by simp [redVarAt_eq]
    simp only [gadgetSrcQ_eq, ↓reduceIte, hv, Rat.cast_neg, redXOf_cast, Nat.cast_zero, zero_mul,
      mul_zero, sub_zero, redPOf_cast]
    exact ⟨by ring, by linarith, le_rfl⟩
  · have hkp : n - 1 - (n - 1) = 0 := by omega
    have hreq : r = (r - 1) + 1 := by omega
    have hPr_diff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) = (redSPin n : ℝ) := by
      conv_lhs => rw [hreq]
      rw [redPOf_cast, redPOf_cast]; push_cast; ring
    have hbx0 := gadBx_eq (n := n) (r := r - 1) (k := 0) (by omega)
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hbx0
    have hby0 := gadBy0_bounds hn (k := 0) (by omega)
    have hno : redLitInClause ψ (r - 1) (redVarAt n r (n - 1)) true = false :=
      hnoT (r - 1) (by omega)
    simp only [gadgetSrcQ_eq, hr0, ↓reduceIte, hkp, hno, Bool.false_eq_true, add_zero]
    have hx_eq : ((redPOf n (r - 1) + redXOf n (n - 1 - 0) - 600 * (n : ℚ) : ℚ) : ℝ) =
        gadBx n (r - 1) 0 := by simp only [gadBx_val]; push_cast; ring
    have hy_eq : ((-(-redH n + redAlpha n * ((n - 0 : ℕ) : ℚ) * ((n - 0 : ℕ) : ℚ)) : ℚ) : ℝ) =
        -gadBy0 n 0 := by simp only [gadBy0_eq]; push_cast; ring
    rw [hx_eq, hy_eq]
    exact ⟨by linarith only [hPr_diff, hSP, hbx0],
      by linarith only [hby0.2], by linarith only [hby0.1]⟩

/-- Common coordinates of `redGuardSrc n ψ σ r k` (both polarities). -/
theorem src_coords {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool) (hn : 1 ≤ n) (hk : k < n) :
    let g := redGuardSrc n ψ σ r k
    let Xrev := (redXOf n (n - 1 - k) : ℝ)
    (σ (redVarAt n r k) = true →
      (redPOf n r : ℝ) - g 0 = Xrev ∧
        (redH n : ℝ) - 1 / 50 ≤ yLoc r (g 1) ∧ yLoc r (g 1) ≤ (redH n : ℝ)) ∧
    (σ (redVarAt n r k) = false →
      (r = 0 → (redPOf n r : ℝ) - g 0 = Xrev ∧ yLoc r (g 1) = startHF n (n - 1 - k)) ∧
      (r ≠ 0 → (redPOf n r : ℝ) - g 0 = Xrev - 600 * (n : ℝ) ∧
        (redH n : ℝ) - 1 / 50 ≤ yLoc r (g 1) ∧ yLoc r (g 1) ≤ (redH n : ℝ))) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hSP := redSPin_cast hn
  have hsrc := redGuardSrc_eq_gadgetSrcQ (r := r) (k := k) (ψ := ψ) σ hk
  dsimp only; constructor
  · intro hsig; rw [hsrc.1 hsig]; simp only [mkPlane_zero, mkPlane_one, yLoc_yLoc]
    by_cases hr0 : r = 0
    · subst hr0; have hv : redVarAt n 0 k = n - 1 - k := by simp [redVarAt_eq]
      simp only [gadgetSrcQ_eq, ↓reduceIte, hv, Rat.cast_neg, redPOf_cast, Nat.cast_zero, zero_mul]
      exact ⟨by ring, by linarith, le_rfl⟩
    · have hreq : r = (r - 1) + 1 := by omega
      have hPr_diff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) = (redSPin n : ℝ) := by
        conv_lhs => rw [hreq]
        rw [redPOf_cast, redPOf_cast]; push_cast; ring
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
      exact ⟨by nlinarith only [hPr_diff, hSP, hrev, hXk],
        by linarith only [hby'.2, hdt'.2], by linarith only [hby'.1, hdt'.1]⟩
  · intro hsig; rw [hsrc.2 hsig]; simp only [mkPlane_zero, mkPlane_one, yLoc_yLoc]
    constructor
    · intro hr0; subst hr0; have hv : redVarAt n 0 k = n - 1 - k := by simp [redVarAt_eq]
      simp only [gadgetSrcQ_eq, ↓reduceIte, hv, Rat.cast_neg, redPOf_cast, Nat.cast_zero, zero_mul,
        startHF_eq, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast]
      exact ⟨by ring, trivial⟩
    · intro hr0
      have hreq : r = (r - 1) + 1 := by omega
      have hPr_diff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) = (redSPin n : ℝ) := by
        conv_lhs => rw [hreq]
        rw [redPOf_cast, redPOf_cast]; push_cast; ring
      have hkp : n - 1 - k < n := by omega
      have hsub : n - 1 - (n - 1 - k) = k := by omega
      have hby' := gadBy0_bounds hn hkp
      have hrev := redXOf_rev hk
      have hXk := redXOf_cast n k
      simp only [gadgetSrcQ_eq, hr0, ↓reduceIte, hsub]
      have hx : ((redPOf n (r - 1) + redXOf n k - 600 * (n : ℚ) + 600 * (n : ℚ) : ℚ) : ℝ) =
          (redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ) := by push_cast; ring
      have hy : ((-(-redH n + redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) *
            ((n - (n - 1 - k) : ℕ) : ℚ)) : ℚ) : ℝ) = -gadBy0 n (n - 1 - k) := by
        simp only [gadBy0_eq]; push_cast; ring
      rw [hx, hy]
      exact ⟨by nlinarith only [hPr_diff, hSP, hrev, hXk],
        by linarith only [hby'.2], by linarith only [hby'.1]⟩

/-! ### Band-3 Subcase Lemmas -/

private theorem band3a_param_pack {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ∧ (redH n : ℝ) = 20000 * (n : ℝ) ^ 2 ∧
    0 < (redEta n : ℝ) ∧ (redEta n : ℝ) ≤ 1 / 10000000000 ∧
    yAncR n = -(redH n : ℝ) + 1 / 50 :=
  ⟨by exact_mod_cast hn, redH_cast n, redEta_pos hn, redEta_le hn, yAncR_eq hn⟩

theorem band3_cover_anc {n r : ℕ} {ψ : CNF ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_lo : (redPOf n r : ℝ) ≤ q 0) (hq_bx0 : q 0 ≤ gadBx n r 0)
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_lt : yLoc r (q 1) < yAncR n) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardAnc n r) q := by
  obtain ⟨h1, hH, hη0, hη1, hyA⟩ := band3a_param_pack hn
  have hbx0 := gadBx_eq (n := n) (r := r) (k := 0) (by omega)
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hbx0
  have hby0 := gadBy0_bounds hn (k := 0) (by omega)
  have hdt0 := gadDT_bounds (ψ := ψ) (r := r) hn (k := 0) (by omega)
  set P := (redPOf n r : ℝ)
  set g := redGuardAnc n r
  have hg_reg := redGuardAnc_mem_region (ψ := ψ) hn hm hr
  have hg0 : g 0 = P := by simp [g, redGuardAnc_eq, P]
  have hg1 : yLoc r (g 1) = yAncR n := by simp [g, redGuardAnc_eq, yLoc_yLoc]
  rcases eq_or_lt_of_le (hg0.symm ▸ hq_lo : g 0 ≤ q 0) with heq | hgq
  · exact halfSees_same_x (redChains n ψ hn hm).toSimplePolygon_isXMonotone
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hg_reg)
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hq) heq
  · refine halfSees_of_round_loc hn hm hr hg_reg hq (by rw [hg0]) hq_hi hgq ?_ ?_
    · intro v hv hgv hvq
      -- Only main vertex in `(P, bx(0))` is `(P + η, yAnc - 50*H*η)`
      have hv_eq : v = (P + (redEta n : ℝ),
          yLoc r (yAncR n - 50 * (redH n : ℝ) * (redEta n : ℝ))) := by
        rcases mem_roundMain_in_gadget hv with ha | ⟨j, hj, hm'⟩ | rfl
        · rw [List.mem_map] at ha; rcases ha with ⟨v0, hv0, rfl⟩
          simp only [anchorMainQ_eq] at hv0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv0
          rcases hv0 with rfl | rfl
          · simp only [qToR_redPtQ] at hgv; linarith only [hgv, hg0]
          · simp only [qToR_redPtQ, P, yAncR_val, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
              Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
            exact Prod.ext rfl (congrArg (yLoc r) (by ring))
        · have hb := (gadgetMain_pairwise_and_bounds hn hj).2 v hm'
          have hbxj := gadBx_eq (n := n) (r := r) hj
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          nlinarith only [hvq, hq_bx0, hb.1, hbxj, hbx0, hj0, h1]
        · have hC3 := xC3R_eq (n := n) (r := r) hn
          nlinarith only [hvq, hq_bx0, hbx0, hC3, h1]
      subst hv_eq; simp only [yLoc_yLoc]
      -- Evaluate mainCh on `[P + η, bx(0)]`
      have hPη_in : (P + (redEta n : ℝ),
          yLoc r (yAncR n - 50 * (redH n : ℝ) * (redEta n : ℝ))) ∈ roundMainCh n ψ hn hm r := by
        refine mem_roundMainCh_of_roundMain hn hm hr ?_
        have h0 : redPtQ r (redPOf n r + redEta n)
            (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ) - 50 * redH n * redEta n) ∈
            roundMainQ n ψ r := by simp [roundMainQ_eq, anchorMainQ_eq]
        convert List.mem_map_of_mem h0 using 1
        simp only [qToR_redPtQ, P, yAncR_val, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
          Rat.cast_mul,
          Rat.cast_ofNat, Rat.cast_natCast]
        exact Prod.ext rfl (congrArg (yLoc r) (by ring))
      have hbx0_in : (gadBx n r 0, yLoc r (gadYT n ψ r 0)) ∈ roundMainCh n ψ hn hm r := by
        have hlist := gadgetMain_map_eq n ψ r 0; dsimp only at hlist
        have hm0 : (gadBx n r 0, yLoc r (gadYT n ψ r 0)) ∈ (gadgetMainQ n ψ r 0).map qToR := by
          rw [hlist]; simp
        rw [List.mem_map] at hm0; rcases hm0 with ⟨z, hz, hzeq⟩
        exact hzeq ▸ mem_roundMainCh_of_roundMain hn hm hr
          (mem_roundMain_of_gadgetMain (by omega) hz)
      have hno : ∀ w ∈ roundMainCh n ψ hn hm r,
          ¬ (P + (redEta n : ℝ) < w.1 ∧ w.1 < gadBx n r 0) := by
        intro w hw ⟨hw1, hw2⟩
        have hw_ltE : w.1 < roundEndX n ψ.length r := by
          have hC3 := xC3R_eq (n := n) (r := r) hn
          have hE := roundEndX_ge_xC3R (n := n) (m := ψ.length) (r := r) hn
          nlinarith only [hw2, hbx0, hC3, hE, h1]
        rcases mem_roundMain_in_gadget (mem_roundMain_of_roundMainCh hn hm hr hw
          (by linarith only [hw1, hη0]) hw_ltE) with ha | ⟨j, hj, hm'⟩ | rfl
        · have hb := (anchorMain_pairwise_and_bounds (r := r) hn).2 w ha
          linarith only [hw1, hb.2.1]
        · have hb := (gadgetMain_pairwise_and_bounds hn hj).2 w hm'
          have hbxj := gadBx_eq (n := n) (r := r) hj
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          nlinarith only [hw2, hb.1, hbxj, hbx0, hj0, h1]
        · have hC3 := xC3R_eq (n := n) (r := r) hn; nlinarith only [hw2, hbx0, hC3, h1]
      have hPη_lt_bx0 : P + (redEta n : ℝ) < gadBx n r 0 := by nlinarith only [hbx0, hη1, h1]
      have hline := evalMain_line hn hm hq hPη_in hbx0_in hPη_lt_bx0 hno hvq.le hq_bx0
      simp only [yLoc_yLoc] at hline
      have hslope_cmp : (yAncR n - 50 * (redH n : ℝ) * (redEta n : ℝ) - yAncR n) /
          (P + (redEta n : ℝ) - P) ≤
          (gadYT n ψ r 0 - (yAncR n - 50 * (redH n : ℝ) * (redEta n : ℝ))) /
            (gadBx n r 0 - (P + (redEta n : ℝ))) := by
        have h1' : (yAncR n - 50 * (redH n : ℝ) * (redEta n : ℝ) - yAncR n) /
            (P + (redEta n : ℝ) - P) = -50 * (redH n : ℝ) := by field_simp [hη0.ne']; ring
        rw [h1', le_div_iff₀ (sub_pos.mpr hPη_lt_bx0)]
        have hηH := redEta_mul_H hn
        have hηH_nn : 0 ≤ (redEta n : ℝ) * (redH n : ℝ) := by rw [hηH]; positivity
        simp only [gadYT_eq]; nlinarith only [hby0.1, hdt0.1, hyA, hH, hbx0, hη1, hηH_nn, h1]
      have hge := slope_ge_of_step (xL := P) (yL := yAncR n) (x1 := P + (redEta n : ℝ))
        (y1 := yAncR n - 50 * (redH n : ℝ) * (redEta n : ℝ))
        (x2 := gadBx n r 0) (y2 := gadYT n ψ r 0) (x := q 0) (y := yLoc r (q 1))
        (by linarith only [hη0]) hPη_lt_bx0 hvq.le hline hslope_cmp
      have hmul := mul_le_mul_of_nonneg_right hge hη0.le
      have hsimp1 : (yAncR n - 50 * (redH n : ℝ) * (redEta n : ℝ) - yAncR n) /
          (P + (redEta n : ℝ) - P) * (redEta n : ℝ) =
          -50 * (redH n : ℝ) * (redEta n : ℝ) := by field_simp [hη0.ne']; ring
      have hsimp2 : (yLoc r (q 1) - yAncR n) / (q 0 - P) * (redEta n : ℝ) =
          (yLoc r (q 1) - yAncR n) * ((P + (redEta n : ℝ) - P) / (q 0 - P)) := by ring
      simp only [lineHeightLoc_eq]; rw [hg0, hg1]; linarith only [hmul, hsimp1, hsimp2]
    · intro u hu hgu huq
      have hO := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 u hu
      have hyA_le : yAncR n ≤ -17000 * (n : ℝ) ^ 2 := by nlinarith only [hyA, hH, h1]
      have hlin := (lineHeightLoc_between hgu.le huq.le hgq (min_le_left _ _) (min_le_right _ _)
        (by rw [hg1]; exact hyA_le) (hy_lt.le.trans hyA_le)).2
      linarith only [hlin, hO.2.2.1]

/-- Helper for `g1(true)` covering `[bx(k), bx(k) + 600*n - 1]` in Band 3. -/
theorem band3_cover_g1_true {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    (hsig : σ (redVarAt n r k) = true)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_lo : gadBx n r k ≤ q 0) (hq_xv11 : q 0 ≤ gadBx n r k + 600 * (n : ℝ) - 1)
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_lt : yLoc r (q 1) < yAncR n) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuard1 n ψ σ r k) q := by
  obtain ⟨h1, hH, hη0, hη1, hyA⟩ := band3a_param_pack hn
  have hbxk := gadBx_eq (n := n) (r := r) hk
  have hbyk := gadBy0_bounds hn hk
  have hdtk := gadDT_bounds (ψ := ψ) (r := r) hn hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set bx := gadBx n r k
  set yT := gadYT n ψ r k
  set sD := (((gadgetSrcQ n ψ r k).2.2 : ℝ) - yT) / (bx - ((gadgetSrcQ n ψ r k).2.1 : ℝ))
  have hsD_ge1 : 1 ≤ sD := by
    have hsrcF : (redH n : ℝ) - 1 / 50 ≤ ((gadgetSrcQ n ψ r k).2.2 : ℝ) ∧
        0 < bx - ((gadgetSrcQ n ψ r k).2.1 : ℝ) ∧
        bx - ((gadgetSrcQ n ψ r k).2.1 : ℝ) ≤ 40000 * (n : ℝ) ^ 2 - 600 * (n : ℝ) := by
      have hXrev := redXOf_bounds (by omega : n - 1 - k < n)
      by_cases hr0 : r = 0
      · subst hr0
        have hv : redVarAt n 0 k = n - 1 - k := by simp [redVarAt_eq]
        have hHF := startHF_bounds hn (by omega : n - 1 - k < n); dsimp only at hHF
        have hP0 : (redPOf n 0 : ℝ) = 0 := by simp [redPOf_cast]
        simp only [gadgetSrcQ_eq, ↓reduceIte, hv, Rat.cast_neg, Rat.cast_div, Rat.cast_mul,
          Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast]
        have hbx_d : bx - -(redXOf n (n - 1 - k) : ℝ) =
            2 * (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) := by
          simp only [bx, gadBx_val]; rw [hP0]; ring
        rw [hbx_d]
        exact ⟨by linarith only [hHF.1, h1], by nlinarith only [hXrev.1, h1],
          by nlinarith only [hXrev.2, h1]⟩
      · have hreq : r = (r - 1) + 1 := by omega
        have hPr_diff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) = (redSPin n : ℝ) := by
          conv_lhs => rw [hreq]
          rw [redPOf_cast, redPOf_cast]; push_cast; ring
        have hSP := redSPin_cast hn
        have hkp : n - 1 - k < n := by omega
        have hsub : n - 1 - (n - 1 - k) = k := by omega
        have hby' := gadBy0_bounds hn hkp
        have hrev := redXOf_rev hk
        have hXk := redXOf_cast n k
        simp only [gadgetSrcQ_eq, hr0, ↓reduceIte, hsub]
        have hx : ((redPOf n (r - 1) + redXOf n k - 600 * (n : ℚ) + 600 * (n : ℚ) : ℚ) : ℝ) =
            (redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ) := by push_cast; ring
        have hy : ((-(-redH n + redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) *
              ((n - (n - 1 - k) : ℕ) : ℚ)) : ℚ) : ℝ) = -gadBy0 n (n - 1 - k) := by
          simp only [gadBy0_eq]; push_cast; ring
        rw [hx, hy]
        have hdx : bx - ((redPOf n (r - 1) : ℝ) + (redXOf n k : ℝ)) =
            2 * (redXOf n (n - 1 - k) : ℝ) - 1200 * (n : ℝ) := by
          simp only [bx, gadBx_val]; nlinarith only [hPr_diff, hSP, hrev, hXk]
        rw [hdx]
        exact ⟨by linarith only [hby'.2], by nlinarith only [hXrev.1, h1],
          by nlinarith only [hXrev.2, h1]⟩
    dsimp only [sD]; rw [le_div_iff₀ hsrcF.2.1]
    simp only [yT, gadYT_eq]; nlinarith only [hsrcF.1, hsrcF.2.2, hbyk.2, hdtk.2, hH, h1]
  set g := redGuard1 n ψ σ r k
  have hg_reg := redGuard1_mem_region σ hn hm hr hk
  have hg0 : g 0 = bx := by simp [g, redGuard1_eq, hsig, bx]
  have hg1 : yLoc r (g 1) = yT := by simp [g, redGuard1_eq, hsig, yT, yLoc_yLoc]
  rcases eq_or_lt_of_le (hg0.symm ▸ hq_lo : g 0 ≤ q 0) with heq | hgq
  · exact halfSees_same_x (redChains n ψ hn hm).toSimplePolygon_isXMonotone
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hg_reg)
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hq) heq
  · have hlist := gadgetMain_map_eq n ψ r k; dsimp only at hlist
    have hmem_m : ∀ p ∈ (gadgetMainQ n ψ r k).map qToR, p ∈ roundMainCh n ψ hn hm r := by
      intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
      exact mem_roundMainCh_of_roundMain hn hm hr (mem_roundMain_of_gadgetMain hk hz)
    have hpD_in : (bx + (redEta n : ℝ), yLoc r (yT - sD * (redEta n : ℝ))) ∈
        roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlist]; dsimp only [bx, yT, sD]; simp)
    have hxv11_in : (bx + 600 * (n : ℝ) - 1, yLoc r (gadYv11 n k)) ∈
        roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlist]; dsimp only [bx]; simp)
    refine halfSees_of_round_loc hn hm hr hg_reg hq (by rw [hg0]; nlinarith only [hbxk, hk0, h1])
      hq_hi hgq ?_ ?_
    · intro v hv hgv hvq
      have hv_gad := mainCh_in_gadk hn hm hr hk (mem_roundMainCh_of_roundMain hn hm hr hv)
        (by linarith only [hgv, hg0, h1]) (by linarith only [hvq, hq_xv11, h1])
      rw [hlist] at hv_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_gad
      have hv_eq : v = (bx + (redEta n : ℝ), yLoc r (yT - sD * (redEta n : ℝ))) := by
        rcases hv_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · linarith only [hgv, hg0]
        · rfl
        all_goals linarith only [hvq, hq_xv11, hη0, h1]
      subst hv_eq; simp only [yLoc_yLoc]
      have hno : ∀ w ∈ roundMainCh n ψ hn hm r,
          ¬ (bx + (redEta n : ℝ) < w.1 ∧ w.1 < bx + 600 * (n : ℝ) - 1) := by
        intro w hw ⟨hw1, hw2⟩
        have hg' := mainCh_in_gadk hn hm hr hk hw (by linarith only [hw1, hη0, h1])
          (by linarith only [hw2, h1])
        rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          linarith only [hw1, hw2, hη0, h1]
      have hlt_11 : bx + (redEta n : ℝ) < bx + 600 * (n : ℝ) - 1 := by linarith only [hη1, h1]
      have hline := evalMain_line hn hm hq hpD_in hxv11_in hlt_11 hno hvq.le hq_xv11
      simp only [yLoc_yLoc] at hline
      have hslope_cmp : (yT - sD * (redEta n : ℝ) - yT) / (bx + (redEta n : ℝ) - bx) ≤
          (gadYv11 n k - (yT - sD * (redEta n : ℝ))) /
            (bx + 600 * (n : ℝ) - 1 - (bx + (redEta n : ℝ))) := by
        have h1' : (yT - sD * (redEta n : ℝ) - yT) / (bx + (redEta n : ℝ) - bx) = -sD := by
          field_simp [hη0.ne']; ring
        have h2' : -1 ≤ (gadYv11 n k - (yT - sD * (redEta n : ℝ))) /
            (bx + 600 * (n : ℝ) - 1 - (bx + (redEta n : ℝ))) := by
          rw [le_div_iff₀ (sub_pos.mpr hlt_11)]
          have hsD_nn : 0 ≤ sD * (redEta n : ℝ) := mul_nonneg (by linarith only [hsD_ge1]) hη0.le
          simp only [gadYv11_eq, yT, gadYT_eq]; linarith only [hdtk.2, hsD_nn, hη1, h1]
        linarith only [h1', hsD_ge1, h2']
      have hge := slope_ge_of_step (xL := bx) (yL := yT) (x1 := bx + (redEta n : ℝ))
        (y1 := yT - sD * (redEta n : ℝ)) (x2 := bx + 600 * (n : ℝ) - 1) (y2 := gadYv11 n k)
        (x := q 0) (y := yLoc r (q 1)) (by linarith only [hη0]) hlt_11 hvq.le hline hslope_cmp
      have hmul := mul_le_mul_of_nonneg_right hge hη0.le
      have hsimp1 : (yT - sD * (redEta n : ℝ) - yT) / (bx + (redEta n : ℝ) - bx) * (redEta n : ℝ) =
          -sD * (redEta n : ℝ) := by field_simp [hη0.ne']; ring
      have hsimp2 : (yLoc r (q 1) - yT) / (q 0 - bx) * (redEta n : ℝ) =
          (yLoc r (q 1) - yT) * ((bx + (redEta n : ℝ) - bx) / (q 0 - bx)) := by ring
      simp only [lineHeightLoc_eq]; rw [hg0, hg1]; linarith only [hmul, hsimp1, hsimp2]
    · intro u hu hgu huq
      have hO := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 u hu
      have hyA_le : yAncR n ≤ -17000 * (n : ℝ) ^ 2 := by nlinarith only [hyA, hH, h1]
      have hg_le : yLoc r (g 1) ≤ -17000 * (n : ℝ) ^ 2 := by
        rw [hg1]; exact (gadYT_lt_yAncR hn hk).le.trans hyA_le
      have hlin := (lineHeightLoc_between hgu.le huq.le hgq (min_le_left _ _) (min_le_right _ _)
        hg_le (hy_lt.le.trans hyA_le)).2
      linarith only [hlin, hO.2.2.1]

/-- Subcase 3a (`false` branch): `gSrc(r, k)` covers `[bx(k), bx(k) + 1]` in Band 3. -/
theorem band3_cover_sub3a_false {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    (hsig : σ (redVarAt n r k) = false)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_lo : gadBx n r k ≤ q 0) (hq_1 : q 0 ≤ gadBx n r k + 1)
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_lt : yLoc r (q 1) < yAncR n) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardSrc n ψ σ r k) q := by
  obtain ⟨h1, hH, hη0, hη1, hyA⟩ := band3a_param_pack hn
  have hbxk := gadBx_eq (n := n) (r := r) hk
  have hbx0 := gadBx_eq (n := n) (r := r) (k := 0) (by omega)
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hbx0
  have hbyk := gadBy0_bounds hn hk
  have hdtk := gadDT_bounds (ψ := ψ) (r := r) hn hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hXrev := redXOf_bounds (by omega : n - 1 - k < n)
  set bx := gadBx n r k
  set yT := gadYT n ψ r k
  set g := redGuardSrc n ψ σ r k
  have hsrc := (redGuardSrc_eq_gadgetSrcQ (r := r) (k := k) (ψ := ψ) σ hk).2 hsig
  have hsrc0 : ((gadgetSrcQ n ψ r k).2.1 : ℝ) = g 0 ∧
      ((gadgetSrcQ n ψ r k).2.2 : ℝ) = yLoc r (g 1) := by
    dsimp only [g]; rw [hsrc]; simp [mkPlane_zero, mkPlane_one, yLoc_yLoc]
  have hsc := (src_coords (r := r) (k := k) (ψ := ψ) σ hn hk).2 hsig
  have hg_ltP : g 0 < (redPOf n r : ℝ) := by
    by_cases hr0 : r = 0
    · nlinarith only [(hsc.1 hr0).1, hXrev.1, h1]
    · nlinarith only [(hsc.2 hr0).1, hXrev.1, h1]
  have hP_ltq : (redPOf n r : ℝ) < q 0 := by nlinarith only [hq_lo, hbxk, hk0, h1]
  have hgq : g 0 < q 0 := hg_ltP.trans hP_ltq
  have hg_y_ge : (redH n : ℝ) - 1 / 50 ≤ yLoc r (g 1) := by
    by_cases hr0 : r = 0
    · have hHF := startHF_bounds hn (by omega : n - 1 - k < n); dsimp only at hHF
      rw [(hsc.1 hr0).2]; simp only [startHF_eq]; linarith only [hHF.1, h1]
    · exact (hsc.2 hr0).2.1
  have hdx_le : q 0 - g 0 ≤ 40000 * (n : ℝ) ^ 2 := by
    have hqP : q 0 - (redPOf n r : ℝ) ≤ (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) + 1 := by
      simp only [bx, gadBx_val] at hq_1; linarith only [hq_1]
    by_cases hr0 : r = 0
    · nlinarith only [(hsc.1 hr0).1, hqP, hXrev.2, h1]
    · nlinarith only [(hsc.2 hr0).1, hqP, hXrev.2, h1]
  have hslope : (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) ≤ -95 / 100 := by
    rw [div_le_iff₀ (sub_pos.mpr hgq)]
    nlinarith only [hy_lt, hyA, hg_y_ge, hdx_le, hH, h1]
  have hatP : lineHeightLoc r g q (redPOf n r : ℝ) ≤ 10 * (n : ℝ) := by
    simp only [lineHeightLoc_eq]
    have hden := sub_pos.mpr hgq
    have hnum_eq : (yLoc r (g 1) + (yLoc r (q 1) - yLoc r (g 1)) *
        (((redPOf n r : ℝ) - g 0) / (q 0 - g 0))) * (q 0 - g 0) =
        yLoc r (g 1) * (q 0 - (redPOf n r : ℝ)) + yLoc r (q 1) * ((redPOf n r : ℝ) - g 0) := by
      field_simp [hden.ne']; ring
    have hqP : q 0 - (redPOf n r : ℝ) ≤ (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) + 1 := by
      simp only [bx, gadBx_val] at hq_1; linarith only [hq_1]
    have hden_ge : 30000 * (n : ℝ) ^ 2 ≤ q 0 - g 0 := by
      have hqP_ge : (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) ≤ q 0 - (redPOf n r : ℝ) := by
        simp only [bx, gadBx_val] at hq_lo; linarith only [hq_lo]
      by_cases hr0 : r = 0
      · nlinarith only [(hsc.1 hr0).1, hqP_ge, hXrev.1, h1]
      · nlinarith only [(hsc.2 hr0).1, hqP_ge, hXrev.1, h1]
    have hnum_le : yLoc r (g 1) * (q 0 - (redPOf n r : ℝ)) +
        yLoc r (q 1) * ((redPOf n r : ℝ) - g 0) ≤ 10 * (n : ℝ) * (q 0 - g 0) := by
      by_cases hr0 : r = 0
      · have hHF := startHF_bounds hn (by omega : n - 1 - k < n); dsimp only at hHF
        have hhd : 0 < (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) := by nlinarith only [hXrev.1, h1]
        have hmul_eq : startHF n (n - 1 - k) * ((redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ)) =
            (redH n : ℝ) * (redXOf n (n - 1 - k) : ℝ) := by
          simp only [startHF_eq]; exact div_mul_cancel₀ _ hhd.ne'
        rw [(hsc.1 hr0).1, (hsc.1 hr0).2]
        have h1' : startHF n (n - 1 - k) * (q 0 - (redPOf n r : ℝ)) ≤
            startHF n (n - 1 - k) * ((redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hqP (by simp only [startHF_eq]; nlinarith only [hHF.1, hH, h1])
        have h2' : yLoc r (q 1) * (redXOf n (n - 1 - k) : ℝ) ≤
            yAncR n * (redXOf n (n - 1 - k) : ℝ) :=
          mul_le_mul_of_nonneg_right hy_lt.le (by nlinarith only [hXrev.1, h1])
        have hHF_le : startHF n (n - 1 - k) ≤ (redH n : ℝ) + 700 * (n : ℝ) := hHF.2
        nlinarith only [h1', h2', hmul_eq, hHF_le, hyA, hH, hXrev.2, hden_ge, h1]
      · rw [(hsc.2 hr0).1]
        have hgy_le := (hsc.2 hr0).2.2
        have h1' : yLoc r (g 1) * (q 0 - (redPOf n r : ℝ)) ≤
            (redH n : ℝ) * ((redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) + 1) :=
          mul_le_mul hgy_le hqP (sub_pos.mpr hP_ltq).le (by nlinarith only [hH, h1])
        have h2' : yLoc r (q 1) * ((redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ)) ≤
            yAncR n * ((redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hy_lt.le (by nlinarith only [hXrev.1, h1])
        nlinarith only [h1', h2', hyA, hH, hXrev.2, hden_ge, h1]
    nlinarith only [hnum_eq, hnum_le, hden]
  -- Exact lower bound on `q 1` from `pD` pocket edge
  set sD := (((gadgetSrcQ n ψ r k).2.2 : ℝ) - yT) / (bx - ((gadgetSrcQ n ψ r k).2.1 : ℝ))
  have hsD_ge1 : 1 ≤ sD := by
    dsimp only [sD]; rw [hsrc0.1, hsrc0.2]
    have hdx_bx : 0 < bx - g 0 := by nlinarith only [hg_ltP, hbxk, hk0, h1]
    have hdx_bx_le : bx - g 0 ≤ 40000 * (n : ℝ) ^ 2 - 600 * (n : ℝ) := by
      have hbxP : bx - (redPOf n r : ℝ) = (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) := by
        simp only [bx, gadBx_val]; ring
      by_cases hr0 : r = 0
      · nlinarith only [(hsc.1 hr0).1, hbxP, hXrev.2, h1]
      · nlinarith only [(hsc.2 hr0).1, hbxP, hXrev.2, h1]
    rw [le_div_iff₀ hdx_bx]
    simp only [yT, gadYT_eq]; nlinarith only [hg_y_ge, hdx_bx_le, hbyk.2, hdtk.2, hH, h1]
  have hlist := gadgetMain_map_eq n ψ r k; dsimp only at hlist
  have hmem_m : ∀ p ∈ (gadgetMainQ n ψ r k).map qToR, p ∈ roundMainCh n ψ hn hm r := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
    exact mem_roundMainCh_of_roundMain hn hm hr (mem_roundMain_of_gadgetMain hk hz)
  have hbx_in : (bx, yLoc r yT) ∈ roundMainCh n ψ hn hm r :=
    hmem_m _ (by rw [hlist]; dsimp only [bx, yT]; simp)
  have hpD_in : (bx + (redEta n : ℝ), yLoc r (yT - sD * (redEta n : ℝ))) ∈
      roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlist]; dsimp only [bx, yT, sD]; simp)
  have hxv11_in : (bx + 600 * (n : ℝ) - 1, yLoc r (gadYv11 n k)) ∈
      roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlist]; dsimp only [bx]; simp)
  have hq_above : yT - sD * (q 0 - bx) ≤ yLoc r (q 1) ∧ -(redH n : ℝ) - 1 ≤ yLoc r (q 1) := by
    by_cases hmid : q 0 ≤ bx + (redEta n : ℝ)
    · have hno : ∀ w ∈ roundMainCh n ψ hn hm r, ¬ (bx < w.1 ∧ w.1 < bx + (redEta n : ℝ)) := by
        intro w hw ⟨hw1, hw2⟩
        have hg' := mainCh_in_gadk hn hm hr hk hw (by linarith only [hw1, h1])
          (by linarith only [hw2, hη1, h1])
        rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          linarith only [hw1, hw2, hη0, hη1, h1]
      have hl := evalMain_line hn hm hq hbx_in hpD_in (by linarith only [hη0]) hno hq_lo hmid
      simp only [yLoc_yLoc] at hl
      have hsimp : yT + (yT - sD * (redEta n : ℝ) - yT) *
          ((q 0 - bx) / (bx + (redEta n : ℝ) - bx)) = yT - sD * (q 0 - bx) := by
        field_simp [hη0.ne']; ring
      have h1' : yT - sD * (q 0 - bx) ≤ yLoc r (q 1) := by linarith only [hl, hsimp]
      have hsD_eta : sD * (redEta n : ℝ) ≤ 1 := by
        have hsD_le : sD ≤ 2 := by
          dsimp only [sD]; rw [hsrc0.1, hsrc0.2]
          have hden_ge : 30000 * (n : ℝ) ^ 2 ≤ bx - g 0 := by
            have hbxP : (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) = bx - (redPOf n r : ℝ) := by
              simp only [bx, gadBx_val]; ring
            by_cases hr0 : r = 0
            · nlinarith only [(hsc.1 hr0).1, hbxP, hXrev.1, h1]
            · nlinarith only [(hsc.2 hr0).1, hbxP, hXrev.1, h1]
          have hgy_le : yLoc r (g 1) ≤ (redH n : ℝ) + 700 * (n : ℝ) := by
            by_cases hr0 : r = 0
            · have hHF := startHF_bounds hn (by omega : n - 1 - k < n); dsimp only at hHF
              rw [(hsc.1 hr0).2]; exact hHF.2
            · linarith only [(hsc.2 hr0).2.2, h1]
          rw [div_le_iff₀ (by nlinarith only [hden_ge, h1])]
          simp only [yT, gadYT_eq]; nlinarith only [hgy_le, hbyk.1, hdtk.1, hH, hden_ge, h1]
        have hm1 := mul_le_mul_of_nonneg_right hsD_le hη0.le
        linarith only [hm1, hη1]
      have hm2 := mul_le_mul_of_nonneg_left (by linarith only [hmid] : q 0 - bx ≤ (redEta n : ℝ))
        (by linarith only [hsD_ge1] : 0 ≤ sD)
      exact ⟨h1', by
        simp only [yT, gadYT_eq] at h1'; linarith only [h1', hm2, hsD_eta, hbyk.1, hdtk.1]⟩
    · push Not at hmid
      have hno : ∀ w ∈ roundMainCh n ψ hn hm r,
          ¬ (bx + (redEta n : ℝ) < w.1 ∧ w.1 < bx + 600 * (n : ℝ) - 1) := by
        intro w hw ⟨hw1, hw2⟩
        have hg' := mainCh_in_gadk hn hm hr hk hw (by linarith only [hw1, hη0, h1])
          (by linarith only [hw2, h1])
        rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          linarith only [hw1, hw2, hη0, h1]
      have hlt_11 : bx + (redEta n : ℝ) < bx + 600 * (n : ℝ) - 1 := by linarith only [hη1, h1]
      have hl := evalMain_line hn hm hq hpD_in hxv11_in hlt_11 hno hmid.le
        (by linarith only [hq_1, h1])
      simp only [yLoc_yLoc] at hl
      have hslope_ge : -1 ≤ (gadYv11 n k - (yT - sD * (redEta n : ℝ))) /
          (bx + 600 * (n : ℝ) - 1 - (bx + (redEta n : ℝ))) := by
        rw [le_div_iff₀ (sub_pos.mpr hlt_11)]
        have hsD_nn : 0 ≤ sD * (redEta n : ℝ) := mul_nonneg (by linarith only [hsD_ge1]) hη0.le
        simp only [gadYv11_eq, yT, gadYT_eq]; linarith only [hdtk.2, hsD_nn, hη1, h1]
      have hm1 := mul_le_mul_of_nonneg_right hslope_ge (sub_pos.mpr hmid).le
      have hsimp : (gadYv11 n k - (yT - sD * (redEta n : ℝ))) *
          ((q 0 - (bx + (redEta n : ℝ))) / (bx + 600 * (n : ℝ) - 1 - (bx + (redEta n : ℝ)))) =
          (gadYv11 n k - (yT - sD * (redEta n : ℝ))) /
            (bx + 600 * (n : ℝ) - 1 - (bx + (redEta n : ℝ))) *
            (q 0 - (bx + (redEta n : ℝ))) := by ring
      have hq_m : yT - sD * (redEta n : ℝ) - (q 0 - (bx + (redEta n : ℝ))) ≤ yLoc r (q 1) := by
        linarith only [hl, hm1, hsimp]
      have h2' : yT - sD * (q 0 - bx) ≤
          yT - sD * (redEta n : ℝ) - (q 0 - (bx + (redEta n : ℝ))) := by
        have : sD * (q 0 - bx) - sD * (redEta n : ℝ) = sD * (q 0 - (bx + (redEta n : ℝ))) := by ring
        have hm2 := mul_le_mul_of_nonneg_right hsD_ge1 (sub_pos.mpr hmid).le
        linarith only [this, hm2]
      have hq_lb : -(redH n : ℝ) - 1 ≤ yLoc r (q 1) := by
        have hslope_le : -501 / 598 ≤ (gadYv11 n k - (yT - sD * (redEta n : ℝ))) /
            (bx + 600 * (n : ℝ) - 1 - (bx + (redEta n : ℝ))) := by
          rw [le_div_iff₀ (sub_pos.mpr hlt_11)]
          have hsD_nn : 0 ≤ sD * (redEta n : ℝ) := mul_nonneg (by linarith only [hsD_ge1]) hη0.le
          simp only [gadYv11_eq, yT, gadYT_eq]; linarith only [hdtk.2, hsD_nn, hη1, h1]
        have hsD_eta : sD * (redEta n : ℝ) ≤ 1 / 100 := by
          have hsD_le : sD ≤ 2 := by
            dsimp only [sD]; rw [hsrc0.1, hsrc0.2]
            have hden_ge : 30000 * (n : ℝ) ^ 2 ≤ bx - g 0 := by
              have hbxP : (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) = bx - (redPOf n r : ℝ) := by
                simp only [bx, gadBx_val]; ring
              by_cases hr0 : r = 0
              · nlinarith only [(hsc.1 hr0).1, hbxP, hXrev.1, h1]
              · nlinarith only [(hsc.2 hr0).1, hbxP, hXrev.1, h1]
            have hgy_le : yLoc r (g 1) ≤ (redH n : ℝ) + 700 * (n : ℝ) := by
              by_cases hr0 : r = 0
              · have hHF := startHF_bounds hn (by omega : n - 1 - k < n); dsimp only at hHF
                rw [(hsc.1 hr0).2]; exact hHF.2
              · linarith only [(hsc.2 hr0).2.2, h1]
            rw [div_le_iff₀ (by nlinarith only [hden_ge, h1])]
            simp only [yT, gadYT_eq]; nlinarith only [hgy_le, hbyk.1, hdtk.1, hH, hden_ge, h1]
          have hm2 := mul_le_mul_of_nonneg_right hsD_le hη0.le
          linarith only [hm2, hη1]
        have hm3 := mul_le_mul_of_nonneg_right hslope_le (sub_pos.mpr hmid).le
        have hdx_le1 : q 0 - (bx + (redEta n : ℝ)) ≤ 1 := by linarith only [hq_1, hη0]
        have hyT_ge : -(redH n : ℝ) ≤ yT := by
          simp only [yT, gadYT_eq]; linarith only [hbyk.1, hdtk.1]
        linarith only [hl, hm3, hsimp, hsD_eta, hdx_le1, hyT_ge]
      exact ⟨by linarith only [h2', hq_m], hq_lb⟩
  refine halfSees_of_cross_round_loc σ hn hm hr hk hq
    (by nlinarith only [hq_lo, hbxk, hbx0, hk0, h1]) hq_hi hy_lt.le ?_
    (cross_round_clear_opp hn hg_ltP hP_ltq hatP hslope)
  intro v hv hvq
  by_cases hfar : 4 * (n : ℝ) ≤ q 0 - v.1
  · exact cross_round_clear_main_far hn hgq hq_above.2 (by linarith only [hslope]) hv hfar
  · push Not at hfar
    have hv_gad := mainCh_in_gadk hn hm hr hk (mem_roundMainCh_of_roundMain hn hm hr hv)
      (by linarith only [hfar, hq_lo, h1]) (by linarith only [hvq, hq_1, h1])
    rw [hlist] at hv_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_gad
    have hv_sub : v = (bx, yLoc r yT) ∨
        v = (bx + (redEta n : ℝ), yLoc r (yT - sD * (redEta n : ℝ))) := by
      rcases hv_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals linarith only [hvq, hq_1, hη0, h1]
    have hg_above : yT + sD * (bx - g 0) ≤ yLoc r (g 1) := by
      dsimp only [sD]; rw [hsrc0.1, hsrc0.2]
      have hden : bx - g 0 ≠ 0 := (by nlinarith only [hg_ltP, hbxk, hk0, h1] : 0 < bx - g 0).ne'
      exact le_of_eq (by field_simp [hden]; ring)
    have hpk := lineHeightLoc_pocket_main (r := r) (g := g) (q := q)
      (x₀ := bx) (y₀ := yT) (s := sD) (η := (redEta n : ℝ))
      hη0 (by nlinarith only [hg_ltP, hbxk, hk0, h1])
      (by rcases hv_sub with rfl | rfl <;> linarith only [hvq, hη0]) hg_above hq_above.1
    rcases hv_sub with rfl | rfl
    · simpa [yLoc_yLoc] using hpk.1
    · simpa [yLoc_yLoc] using hpk.2 hvq

/-- Subcase 3b (`false` branch): `g1 = (xv1, yv1)` covers `(bx(k) + 1, bx(k) + 600*n - 1]` AND
`(bx(k) + 600*n - 1, bx(k) + 600*n]` when `yLoc r (q 1) ≤ gadYF n k`. -/
theorem band3_cover_g1_false {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    (hsig : σ (redVarAt n r k) = false)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_lo : gadBx n r k + 1 < q 0) (hq_xF : q 0 ≤ gadBx n r k + 600 * (n : ℝ))
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_lt : yLoc r (q 1) < yAncR n)
    (hy_cond : gadBx n r k + 600 * (n : ℝ) - 1 < q 0 → yLoc r (q 1) ≤ gadYF n k) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuard1 n ψ σ r k) q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hyA := yAncR_eq hn
  have hbxk := gadBx_eq (n := n) (r := r) hk
  have hbyk := gadBy0_bounds hn hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set bx := gadBx n r k
  set sE := (gadYv1 n k - gadYv11 n k) / (600 * (n : ℝ) - 2)
  set g := redGuard1 n ψ σ r k
  have hg_reg := redGuard1_mem_region σ hn hm hr hk
  have hg0 : g 0 = bx + 1 := by simp [g, redGuard1_eq, hsig, bx]
  have hg1 : yLoc r (g 1) = gadYv1 n k := by simp [g, redGuard1_eq, hsig, yLoc_yLoc]
  have hgq : g 0 < q 0 := by rw [hg0]; exact hq_lo
  have hlistM := gadgetMain_map_eq n ψ r k; dsimp only at hlistM
  have hlistO := gadgetOpp_map_eq n ψ r k; dsimp only at hlistO
  refine halfSees_of_round_loc hn hm hr hg_reg hq (by rw [hg0]; nlinarith only [hbxk, hk0, h1])
    hq_hi hgq ?_ ?_
  · intro v hv hgv hvq
    have hv_gad := mainCh_in_gadk hn hm hr hk (mem_roundMainCh_of_roundMain hn hm hr hv)
      (by linarith only [hgv, hg0, h1]) (by linarith only [hvq, hq_xF, h1])
    rw [hlistM] at hv_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_gad
    have hv_sub : v = (bx + 600 * (n : ℝ) - 1, yLoc r (gadYv11 n k)) ∨
        v = (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ),
          yLoc r (gadYv11 n k - sE * (redEta n : ℝ))) := by
      rcases hv_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · linarith only [hgv, hg0]
      · linarith only [hgv, hg0, hη1]
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals linarith only [hvq, hq_xF, hη0, h1]
    have hq_gt_11 : bx + 600 * (n : ℝ) - 1 < q 0 := by
      rcases hv_sub with rfl | rfl <;> linarith only [hvq, hη0]
    have hmem_m : ∀ p ∈ (gadgetMainQ n ψ r k).map qToR, p ∈ roundMainCh n ψ hn hm r := by
      intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
      exact mem_roundMainCh_of_roundMain hn hm hr (mem_roundMain_of_gadgetMain hk hz)
    have hxv11_in : (bx + 600 * (n : ℝ) - 1, yLoc r (gadYv11 n k)) ∈
        roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlistM]; dsimp only [bx]; simp)
    have hpE_in : (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ),
        yLoc r (gadYv11 n k - sE * (redEta n : ℝ))) ∈
        roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlistM]; dsimp only [bx, sE]; simp)
    have hxF_in : (bx + 600 * (n : ℝ), yLoc r (gadYF n k)) ∈
        roundMainCh n ψ hn hm r := hmem_m _ (by rw [hlistM]; dsimp only [bx]; simp)
    have hsE_nn : 0 ≤ sE := div_nonneg (by simp only [gadYv1_eq, gadYv11_eq]; nlinarith only [h1])
      (by linarith only [h1])
    have hq_above : gadYv11 n k - sE * (q 0 - (bx + 600 * (n : ℝ) - 1)) ≤ yLoc r (q 1) := by
      by_cases hmid : q 0 ≤ bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ)
      · have hno : ∀ w ∈ roundMainCh n ψ hn hm r,
            ¬ (bx + 600 * (n : ℝ) - 1 < w.1 ∧ w.1 < bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ)) := by
          intro w hw ⟨hw1, hw2⟩
          have hg' := mainCh_in_gadk hn hm hr hk hw (by linarith only [hw1, h1])
            (by linarith only [hw2, h1, hη1])
          rw [hlistM] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hw1, hw2, hη0, hη1, h1]
        have hl := evalMain_line hn hm hq hxv11_in hpE_in (by linarith only [hη0])
          hno hq_gt_11.le hmid
        simp only [yLoc_yLoc] at hl
        have hsimp : gadYv11 n k + (gadYv11 n k - sE * (redEta n : ℝ) - gadYv11 n k) *
            ((q 0 - (bx + 600 * (n : ℝ) - 1)) /
              (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ) - (bx + 600 * (n : ℝ) - 1))) =
            gadYv11 n k - sE * (q 0 - (bx + 600 * (n : ℝ) - 1)) := by field_simp [hη0.ne']; ring
        linarith only [hl, hsimp]
      · push Not at hmid
        have hge_pE : gadYv11 n k - sE * (redEta n : ℝ) ≤ yLoc r (q 1) := by
          refine evalMain_ge hn hm hq hpE_in hxF_in hmid.le hq_xF fun w hw hw1 hw2 ↦ ?_
          have hg' := mainCh_in_gadk hn hm hr hk hw (by linarith only [hw1, h1, hη0])
            (by linarith only [hw2, h1])
          rw [hlistM] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · linarith only [hw1, h1, hη0]
          · linarith only [hw1, h1, hη1]
          · linarith only [hw1, hη0]
          · simp only [yLoc_yLoc]; exact le_rfl
          · simp only [yLoc_yLoc]; simp only [gadYF_eq, gadYv11_eq]
            have := mul_nonneg hsE_nn hη0.le; linarith only [this, h1]
          all_goals linarith only [hw2, hη0, h1]
        have hm1 := mul_le_mul_of_nonneg_left (by linarith only [hmid] :
          (redEta n : ℝ) ≤ q 0 - (bx + 600 * (n : ℝ) - 1)) hsE_nn
        linarith only [hge_pE, hm1]
    have hg_above : gadYv11 n k + sE * (bx + 600 * (n : ℝ) - 1 - g 0) ≤ yLoc r (g 1) := by
      rw [hg0, hg1]; dsimp only [sE]
      have hden : 600 * (n : ℝ) - 2 ≠ 0 := by linarith only [h1]
      exact le_of_eq (by field_simp [hden]; ring)
    have hpk := lineHeightLoc_pocket_main (r := r) (g := g) (q := q)
      (x₀ := bx + 600 * (n : ℝ) - 1) (y₀ := gadYv11 n k) (s := sE) (η := (redEta n : ℝ))
      hη0 (by rw [hg0]; linarith only [h1]) hq_gt_11 hg_above hq_above
    rcases hv_sub with rfl | rfl
    · simpa [yLoc_yLoc] using hpk.1
    · simpa [yLoc_yLoc] using hpk.2 hvq
  · intro u hu hgu huq
    have hu_gad : u ∈ (gadgetOppQ n ψ r k).map qToR := by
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
        subst hjk; exact hm'
    rw [hlistO] at hu_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_gad
    rcases hu_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith only [hgu, hg0]
    · simp only [yLoc_yLoc]
      have hq_le : yLoc r (q 1) ≤ gadYv1 n k := by
        simp only [gadYv1_eq]; nlinarith only [hy_lt, hyA, hbyk.1, h1]
      have hsI_nn : 0 ≤ (gadYv1 n k - gadYT n ψ r k) * (redEta n : ℝ) := by
        have hdt := gadDT_bounds (ψ := ψ) (r := r) hn hk
        simp only [gadYv1_eq, gadYT_eq]; exact mul_nonneg (by nlinarith only [hdt.2, h1]) hη0.le
      have hlin := (lineHeightLoc_between hgu.le huq.le hgq (min_le_left _ _) (min_le_right _ _)
        (by rw [hg1]) hq_le).2
      linarith only [hlin, hsI_nn]
    · -- `u = (bx + 200*n, yv3)`: check slope from `(bx + 1, yv1)` to `q` vs `(bx + 600*n, yF)`!
      simp only [yLoc_yLoc]; simp only [lineHeightLoc_eq, gadYv3_eq]; rw [hg0, hg1]
      have hdx_u : bx + 200 * (n : ℝ) - (bx + 1) = 200 * (n : ℝ) - 1 := by ring
      rw [hdx_u]
      have hslope_le : (yLoc r (q 1) - gadYv1 n k) / (q 0 - (bx + 1)) ≤
          -(gadYv1 n k - gadYF n k) / (600 * (n : ℝ) - 1) := by
        have hden1 : 0 < q 0 - (bx + 1) := sub_pos.mpr hq_lo
        have hden2 : 0 < 600 * (n : ℝ) - 1 := by linarith only [h1]
        rw [div_le_div_iff₀ hden1 hden2]
        have hdiff : gadYv1 n k - gadYF n k = 6000 * (n : ℝ) ^ 2 := by
          simp only [gadYv1_eq, gadYF_eq]; ring
        rw [hdiff]
        by_cases hle11 : q 0 ≤ bx + 600 * (n : ℝ) - 1
        · have hdy : yLoc r (q 1) - gadYv1 n k ≤ -6000 * (n : ℝ) ^ 2 + 1 / 50 := by
            simp only [gadYv1_eq]; linarith only [hy_lt, hyA, hbyk.1]
          have hdx_le : q 0 - (bx + 1) ≤ 600 * (n : ℝ) - 2 := by linarith only [hle11]
          nlinarith only [hdy, hdx_le, hden2, h1]
        · push Not at hle11
          have hdy : yLoc r (q 1) - gadYv1 n k ≤ -6000 * (n : ℝ) ^ 2 := by
            have := hy_cond hle11; simp only [gadYv1_eq, gadYF_eq] at this ⊢; linarith only [this]
          have hdx_le : q 0 - (bx + 1) ≤ 600 * (n : ℝ) - 1 := by linarith only [hq_xF]
          nlinarith only [hdy, hdx_le, hden2, h1]
      have hmul := mul_le_mul_of_nonneg_right hslope_le
        (by linarith only [h1] : 0 ≤ 200 * (n : ℝ) - 1)
      have h1' : (yLoc r (q 1) - gadYv1 n k) / (q 0 - (bx + 1)) * (200 * (n : ℝ) - 1) =
          (yLoc r (q 1) - gadYv1 n k) * ((200 * (n : ℝ) - 1) / (q 0 - (bx + 1))) := by ring
      have h2' : -(gadYv1 n k - gadYF n k) / (600 * (n : ℝ) - 1) * (200 * (n : ℝ) - 1) =
          -((gadYv1 n k - gadYF n k) / (600 * (n : ℝ) - 1) * (200 * (n : ℝ) - 1)) := by ring
      linarith only [hmul, h1', h2']
    all_goals linarith only [huq, hq_xF, hη0, h1]

end Papers.arxiv_2204_13143
