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
# Band-2 Completeness Coverage (`arXiv:2204.13143`)

Proves that `satGuards n ψ σ` half-guards every point `q` in Band 2 (`yLoc r (q 1) > -17000 * n²`)
of every clause round `r < ψ.length`, under the boundary dummy-variable condition
`σ (redVarAt n r 0) = true`.

## Main results

* `Papers.arxiv_2204_13143.gadgetOpp_map_eq`: explicit 9-vertex expansion of
  `(gadgetOppQ n ψ r k).map qToR`.
* `Papers.arxiv_2204_13143.satGuards_cover_band2`: coverage of Band 2 for round `r`.
-/

public section

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

/-! ### Reusable Opposite-Chain Evaluation and Gadget Expansion Helpers -/

/-- The opposite chain of round `r` (`ceil` on even rounds, `floor` on odd rounds). -/
@[expose] noncomputable def roundOppCh (n : ℕ) (ψ : CNF ℕ) (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (r : ℕ) : List (ℝ × ℝ) :=
  if r % 2 = 0 then (redChains n ψ hn hm).ceil else (redChains n ψ hn hm).floor

theorem roundOppCh_sorted {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    (roundOppCh n ψ hn hm r).Pairwise (fun a b ↦ a.1 < b.1) := by
  dsimp only [roundOppCh]; split_ifs
  · exact (redChains n ψ hn hm).ceil_sorted
  · exact (redChains n ψ hn hm).floor_sorted

theorem mem_roundOppCh_of_roundOpp {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {p : ℝ × ℝ} (hp : p ∈ (roundOppQ n ψ r).map qToR) :
    p ∈ roundOppCh n ψ hn hm r := by
  rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
  dsimp only [roundOppCh]; split_ifs with hpar
  · rw [redChains_ceil]; exact mem_redCeil_of_round hr (by simpa [roundCeilQ_eq, hpar] using hz)
  · rw [redChains_floor]; exact mem_redFloor_of_round hr (by simpa [roundFloorQ_eq, hpar] using hz)

theorem mem_roundOpp_of_roundOppCh {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {u : ℝ × ℝ} (hu : u ∈ roundOppCh n ψ hn hm r)
    (hu1 : (redPOf n r : ℝ) < u.1) (hu2 : u.1 < roundEndX n ψ.length r) :
    u ∈ (roundOppQ n ψ r).map qToR := by
  have hch := mem_round_chain_of_between hn hm hr hu1 hu2
  dsimp only [roundOppCh] at hu; split_ifs at hu with hpar
  · simpa [roundCeilQ_eq, hpar] using hch.2 hu
  · simpa [roundFloorQ_eq, hpar] using hch.1 hu

theorem evalOpp_le {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    {a b : ℝ × ℝ} {M : ℝ} (ha : a ∈ roundOppCh n ψ hn hm r) (hb : b ∈ roundOppCh n ψ hn hm r)
    (h1' : a.1 ≤ q 0) (h2' : q 0 ≤ b.1)
    (hM : ∀ u ∈ roundOppCh n ψ hn hm r, a.1 ≤ u.1 → u.1 ≤ b.1 → yLoc r u.2 ≤ M) :
    yLoc r (q 1) ≤ M := by
  have hq_le : yLoc r (q 1) ≤ yLoc r (evalPL (roundOppCh n ψ hn hm r) (q 0)) :=
    (round_main_opp_eval_bounds hn hm hq).2
  refine hq_le.trans ?_
  by_cases hpar : r % 2 = 0
  · simp only [yLoc_eq, hpar, ↓reduceIte]
    exact evalPL_le_of_interval (roundOppCh_sorted hn hm) ha hb h1' h2' fun u hu hu1 hu2 ↦ by
      simpa [yLoc_eq, hpar] using hM u hu hu1 hu2
  · simp only [yLoc_eq, hpar, ↓reduceIte]
    have hge := evalPL_ge_of_interval (roundOppCh_sorted hn hm) ha hb h1' h2' (m := -M)
      fun u hu hu1 hu2 ↦ by
        have := hM u hu hu1 hu2; simp only [yLoc_eq, hpar, ↓reduceIte] at this; linarith only [this]
    linarith only [hge]

theorem evalOpp_line {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    {a b : ℝ × ℝ} (ha : a ∈ roundOppCh n ψ hn hm r) (hb : b ∈ roundOppCh n ψ hn hm r)
    (hab : a.1 < b.1) (hno : ∀ u ∈ roundOppCh n ψ hn hm r, ¬ (a.1 < u.1 ∧ u.1 < b.1))
    (h1' : a.1 ≤ q 0) (h2' : q 0 ≤ b.1) :
    yLoc r (q 1) ≤ yLoc r a.2 + (yLoc r b.2 - yLoc r a.2) * ((q 0 - a.1) / (b.1 - a.1)) := by
  have hq_le : yLoc r (q 1) ≤ yLoc r (evalPL (roundOppCh n ψ hn hm r) (q 0)) :=
    (round_main_opp_eval_bounds hn hm hq).2
  refine hq_le.trans ?_
  rw [evalPL_eq_line_of_no_vertex_between (roundOppCh_sorted hn hm) ha hb hab hno h1' h2']
  rw [yLoc_add, mul_comm (b.2 - a.2), yLoc_mul, yLoc_sub]
  exact le_of_eq (by ring)

/-- Explicit 9-vertex expansion of `(gadgetOppQ n ψ r k).map qToR`. -/
theorem gadgetOpp_map_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    let bx := gadBx n r k
    let sI := gadYv1 n k - gadYT n ψ r k
    let sH := 500 * (n : ℝ) + (redDeltaH n : ℝ)
    let sG := (gadYv7 n k - gadYT n ψ r k) / (900 * (n : ℝ))
    (gadgetOppQ n ψ r k).map qToR =
      [(bx + 1, yLoc r (gadYv1 n k)),
       (bx + 1 + (redEta n : ℝ), yLoc r (gadYv1 n k + sI * (redEta n : ℝ))),
       (bx + 200 * (n : ℝ), yLoc r (gadYv3 n k)),
       (bx + 607 * (n : ℝ), yLoc r (gadYv4 n k)),
       (bx + 607 * (n : ℝ) + (redEta n : ℝ), yLoc r (gadYv4 n k + sH * (redEta n : ℝ))),
       (bx + 607 * (n : ℝ) + 2 * (redEta n : ℝ), yLoc r (gadYv4 n k)),
       (bx + 900 * (n : ℝ), yLoc r (gadYv7 n k)),
       (bx + 900 * (n : ℝ) + (redEta n : ℝ), yLoc r (gadYv7 n k + sG * (redEta n : ℝ))),
       (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ), yLoc r (gadYv7 n k))] := by
  dsimp only
  have hdt_cast : ((if redLitInClause ψ r (redVarAt n r k) true = true then
      redAlpha n * ((n - k : ℕ) : ℚ) / 2 else 0 : ℚ) : ℝ) = gadDT n ψ r k := by
    simp only [gadDT_eq]; split_ifs <;> simp
  simp only [gadgetOppQ_eq]
  simp only [List.map_cons, List.map_nil, qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one, hdt_cast]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv1_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv1_eq, gadYT_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv3_eq, gadYv1_eq, gadYF_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv4_eq, gadYv11_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv4_eq, gadYv11_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv4_eq, gadYv11_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv7_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv7_eq, gadYT_eq, gadBy0_eq]; ring))
  · exact Prod.ext (by simp only [gadBx_val])
      (congrArg (yLoc r) (by simp only [gadYv7_eq, gadBy0_eq]; ring))

theorem gadgetOpp_y_le_neg10000 {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hk : k < n)
    {u : ℝ × ℝ} (hu : u ∈ (gadgetOppQ n ψ r k).map qToR) :
    yLoc r u.2 ≤ -10000 * (n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hδ0 := redDeltaH_pos hn
  have hby := gadBy0_bounds hn hk
  have hdt := gadDT_bounds (ψ := ψ) (r := r) hn hk
  have hv3 := gadYv3_bounds (k := k) hn
  have hv4 := gadYv4_bounds (k := k) hn
  have hηn2 : (n : ℝ) ^ 2 * (redEta n : ℝ) ≤ 1 / 10000000000 := by
    rw [redEta_cast]
    have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
    have h1sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1]
    have heq : (n : ℝ) ^ 2 * (1 / (10000000000 * (n : ℝ) ^ 4)) =
        1 / (10000000000 * (n : ℝ) ^ 2) := by field_simp [hn0]
    rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h1sq]
  have hlist := gadgetOpp_map_eq n ψ r k; dsimp only at hlist
  rw [hlist] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [yLoc_yLoc]
  · simp only [gadYv1_eq]; nlinarith only [hby.2, hH, h1]
  · have hsI : (gadYv1 n k - gadYT n ψ r k) * (redEta n : ℝ) ≤ 1 := by
      have hle : gadYv1 n k - gadYT n ψ r k ≤ 6000 * (n : ℝ) ^ 2 := by
        simp only [gadYv1_eq, gadYT_eq]; linarith only [hdt.1]
      have hm := mul_le_mul_of_nonneg_right hle hη0.le
      nlinarith only [hm, hηn2]
    have h1' : gadYv1 n k ≤ -10000 * (n : ℝ) ^ 2 - 1 := by
      simp only [gadYv1_eq]; nlinarith only [hby.2, hH, h1]
    linarith only [h1', hsI]
  · nlinarith only [hv3.2, hby.2, hH, h1]
  · nlinarith only [hv4.2, hby.2, hH, h1]
  · have hsH : (500 * (n : ℝ) + (redDeltaH n : ℝ)) * (redEta n : ℝ) ≤ 1 := by
      have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
        have := redDeltaH_mul_sq hn; nlinarith only [this, h1, hδ0]
      have hle : 500 * (n : ℝ) + (redDeltaH n : ℝ) ≤ 501 * (n : ℝ) ^ 2 := by
        nlinarith only [hδ1, h1]
      have hm := mul_le_mul_of_nonneg_right hle hη0.le
      nlinarith only [hm, hηn2]
    nlinarith only [hv4.2, hby.2, hH, hsH, h1]
  · nlinarith only [hv4.2, hby.2, hH, h1]
  · simp only [gadYv7_eq]; nlinarith only [hby.2, hH, h1]
  · have hsG : (gadYv7 n k - gadYT n ψ r k) / (900 * (n : ℝ)) * (redEta n : ℝ) ≤ 1 := by
      have hle : (gadYv7 n k - gadYT n ψ r k) / (900 * (n : ℝ)) ≤ 4 * (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by linarith only [h1])]
        simp only [gadYv7_eq, gadYT_eq]; nlinarith only [hdt.1, h1]
      have hm := mul_le_mul_of_nonneg_right hle hη0.le
      nlinarith only [hm, hηn2]
    have h1' : gadYv7 n k ≤ -10000 * (n : ℝ) ^ 2 - 1 := by
      simp only [gadYv7_eq]; nlinarith only [hby.2, hH, h1]
    linarith only [h1', hsG]
  · simp only [gadYv7_eq]; nlinarith only [hby.2, hH, h1]

private theorem opp_in_gadk {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) (hk : k < n) {w : ℝ × ℝ} (hw : w ∈ roundOppCh n ψ hn hm r)
    (hw1 : gadBx n r k < w.1) (hw2 : w.1 < gadBx n r k + 2000 * (n : ℝ) + 1) :
    w ∈ (gadgetOppQ n ψ r k).map qToR := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη1 := redEta_le hn
  have hbxk := gadBx_eq (n := n) (r := r) hk
  have hC3 := xC3R_eq (n := n) (r := r) hn
  have hE := roundEndX_ge_xC3R (n := n) (m := ψ.length) (r := r) hn
  have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hw_gtP : (redPOf n r : ℝ) < w.1 := by nlinarith only [hw1, hbxk, hk0, h1]
  have hw_ltE : w.1 < roundEndX n ψ.length r := by nlinarith only [hw2, hbxk, hC3, hE, hk_le, h1]
  rcases mem_roundOpp_in_gadget (mem_roundOpp_of_roundOppCh hn hm hr hw hw_gtP hw_ltE) with
      ha | ⟨j, hj, hm'⟩
  · have hb := (anchorOpp_pairwise_and_bounds (r := r) hn).2 w ha
    nlinarith only [hw1, hbxk, hb.2.1, hk0, hη1, h1]
  · have hb := (gadgetOpp_pairwise_and_bounds hn hj).2 w hm'
    have hjk : j = k := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hbxj := gadBx_eq (n := n) (r := r) hj
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        nlinarith only [hw1, hb.2.1, hbxj, hbxk, this, hη1, h1]
      · have hbxj := gadBx_eq (n := n) (r := r) hj
        have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        nlinarith only [hw2, hb.1, hbxj, hbxk, this, h1]
    subst hjk; exact hm'

private theorem main_in_gadk {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hk : k < n)
    {v : ℝ × ℝ} (hv : v ∈ (roundMainQ n ψ r).map qToR)
    (hv1 : gadBx n r k < v.1) (hv2 : v.1 < gadBx n r k + 2000 * (n : ℝ)) :
    v ∈ (gadgetMainQ n ψ r k).map qToR := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη1 := redEta_le hn
  have hbxk := gadBx_eq (n := n) (r := r) hk
  have hC3 := xC3R_eq (n := n) (r := r) hn
  have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rcases mem_roundMain_in_gadget hv with ha | ⟨j, hj, hm'⟩ | rfl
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

/-! ### Band-2 Subcase Lemmas -/

private theorem band2_cover_anc {n r : ℕ} {ψ : CNF ℕ} (_σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_lo : (redPOf n r : ℝ) ≤ q 0) (hq_anc : q 0 ≤ gadBx n r 0 + 1)
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_gt : -17000 * (n : ℝ) ^ 2 < yLoc r (q 1)) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardAnc n r) q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hyA := yAncR_eq hn
  have hbx0 := gadBx_eq (n := n) (r := r) (k := 0) (by omega)
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hbx0
  have hC3 := xC3R_eq (n := n) (r := r) hn
  have hE := roundEndX_ge_xC3R (n := n) (m := ψ.length) (r := r) hn
  set g := redGuardAnc n r
  have hg_reg := redGuardAnc_mem_region (ψ := ψ) hn hm hr
  have hg0 : g 0 = (redPOf n r : ℝ) := by simp [g, redGuardAnc_eq]
  have hg1 : yLoc r (g 1) = yAncR n := by simp [g, redGuardAnc_eq, yLoc_yLoc]
  rcases eq_or_lt_of_le (hg0.symm ▸ hq_lo : g 0 ≤ q 0) with heq | hgq
  · exact halfSees_same_x (redChains n ψ hn hm).toSimplePolygon_isXMonotone
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hg_reg)
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hq) heq
  · refine halfSees_of_round_loc hn hm hr hg_reg hq (by rw [hg0]) hq_hi hgq ?_ ?_
    · intro v hv hgv hvq
      have hM := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 v hv
      have hq_ge : yAncR n ≤ yLoc r (q 1) := by nlinarith only [hy_gt, hyA, hH, h1]
      have hlin := (lineHeightLoc_between hgv.le hvq.le hgq (by rw [hg1]) hq_ge
        (le_max_left _ _) (le_max_right _ _)).1
      linarith only [hM.2.2.2, hlin]
    · intro u hu hgu huq
      have hanc_u : u ∈ (anchorOppQ n r).map qToR := by
        rcases mem_roundOpp_in_gadget hu with ha | ⟨j, hj, hm'⟩
        · exact ha
        · have hb := (gadgetOpp_pairwise_and_bounds hn hj).2 u hm'
          have hbxj := gadBx_eq (n := n) (r := r) hj
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          nlinarith only [huq, hq_anc, hb.1, hbxj, hbx0, hj0, h1]
      set P := (redPOf n r : ℝ)
      set sAO := (-60 * (n : ℝ) - yAncR n) / (100 * (n : ℝ))
      have hsAO_nn : 0 ≤ sAO := div_nonneg (by nlinarith only [hyA, hH, h1]) (by linarith only [h1])
      have hAO_mem :
          (P + 100 * (n : ℝ), yLoc r (-60 * (n : ℝ))) ∈ roundOppCh n ψ hn hm r ∧
          (P + 100 * (n : ℝ) + (redEta n : ℝ),
            yLoc r (-60 * (n : ℝ) + sAO * (redEta n : ℝ))) ∈ roundOppCh n ψ hn hm r ∧
          (P + 100 * (n : ℝ) + 2 * (redEta n : ℝ), yLoc r (-60 * (n : ℝ))) ∈
            roundOppCh n ψ hn hm r ∧
          (gadBx n r 0 + 1, yLoc r (gadYv1 n 0)) ∈ roundOppCh n ψ hn hm r := by
        refine ⟨mem_roundOppCh_of_roundOpp hn hm hr ?_, mem_roundOppCh_of_roundOpp hn hm hr ?_,
          mem_roundOppCh_of_roundOpp hn hm hr ?_, mem_roundOppCh_of_roundOpp hn hm hr ?_⟩
        · have h0 : redPtQ r (redPOf n r + 100 * (n : ℚ)) (-60 * (n : ℚ)) ∈ roundOppQ n ψ r := by
            simp [roundOppQ_eq, anchorOppQ_eq]
          convert List.mem_map_of_mem h0 using 1; simp [P, qToR_redPtQ]
        · have h0 : redPtQ r (redPOf n r + 100 * (n : ℚ) + redEta n)
              (-60 * (n : ℚ) + (-60 * (n : ℚ) -
                (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ))) / (100 * (n : ℚ)) * redEta n) ∈
              roundOppQ n ψ r := by simp [roundOppQ_eq, anchorOppQ_eq]
          convert List.mem_map_of_mem h0 using 1
          simp only [P, sAO, yAncR_val, qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
            Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
          exact Prod.ext rfl (congrArg (yLoc r) (by ring))
        · have h0 : redPtQ r (redPOf n r + 100 * (n : ℚ) + 2 * redEta n)
              (-60 * (n : ℚ)) ∈ roundOppQ n ψ r := by simp [roundOppQ_eq, anchorOppQ_eq]
          convert List.mem_map_of_mem h0 using 1; simp [P, qToR_redPtQ]
        · have hlist := gadgetOpp_map_eq n ψ r 0; dsimp only at hlist
          have hm0 : (gadBx n r 0 + 1, yLoc r (gadYv1 n 0)) ∈ (gadgetOppQ n ψ r 0).map qToR := by
            rw [hlist]; simp
          rw [List.mem_map] at hm0; rcases hm0 with ⟨z, hz, hzeq⟩
          exact hzeq ▸ mem_roundOpp_of_gadgetOpp (by omega) hz
      have hu_cases : u = (P + 100 * (n : ℝ), yLoc r (-60 * (n : ℝ))) ∨
          u = (P + 100 * (n : ℝ) + (redEta n : ℝ),
            yLoc r (-60 * (n : ℝ) + sAO * (redEta n : ℝ))) ∨
          u = (P + 100 * (n : ℝ) + 2 * (redEta n : ℝ), yLoc r (-60 * (n : ℝ))) := by
        rw [List.mem_map] at hanc_u; rcases hanc_u with ⟨u0, hu0, rfl⟩
        simp only [anchorOppQ_eq] at hu0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0
        rcases hu0 with rfl | rfl | rfl | rfl
        · simp only [qToR_redPtQ] at hgu; linarith only [hgu, hg0]
        · exact Or.inl (by simp [P, qToR_redPtQ])
        · refine Or.inr (Or.inl ?_)
          simp only [P, sAO, yAncR_val, qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
            Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
          exact Prod.ext rfl (congrArg (yLoc r) (by ring))
        · exact Or.inr (Or.inr (by simp [P, qToR_redPtQ]))
      have hq_gt_100 : P + 100 * (n : ℝ) < q 0 := by
        rcases hu_cases with rfl | rfl | rfl <;> linarith only [huq, hη0]
      by_cases hq_in_pk : q 0 ≤ P + 100 * (n : ℝ) + 2 * (redEta n : ℝ)
      · have hwr : ∀ w ∈ roundOppCh n ψ hn hm r, P < w.1 →
            w.1 < P + 100 * (n : ℝ) + 2 * (redEta n : ℝ) + 1 → w ∈ (anchorOppQ n r).map qToR := by
          intro w hw hw1 hw2
          have hw_lt : w.1 < roundEndX n ψ.length r := by nlinarith only [hw2, hC3, hE, hη1, h1]
          rcases mem_roundOpp_in_gadget (mem_roundOpp_of_roundOppCh hn hm hr hw hw1 hw_lt) with
              ha | ⟨j, hj, hm'⟩
          · exact ha
          · have hb := (gadgetOpp_pairwise_and_bounds hn hj).2 w hm'
            have hbxj := gadBx_eq (n := n) (r := r) hj
            have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            nlinarith only [hw2, hb.1, hbxj, hj0, hη1, h1]
        have hno_pk : ∀ w ∈ roundOppCh n ψ hn hm r,
            ¬ (P + 100 * (n : ℝ) < w.1 ∧ w.1 < P + 100 * (n : ℝ) + (redEta n : ℝ)) := by
          intro w hw ⟨hw1, hw2⟩
          have ha := hwr w hw (by linarith only [hw1, h1]) (by linarith only [hw2, hη0])
          rw [List.mem_map] at ha; rcases ha with ⟨w0, hw0, rfl⟩
          simp only [anchorOppQ_eq] at hw0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw0
          rcases hw0 with rfl | rfl | rfl | rfl <;>
            (simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
              Rat.cast_natCast] at hw1 hw2; linarith only [hw1, hw2, h1, hη0])
        have hpk := lineHeightLoc_pocket_opp (r := r) (g := g) (q := q)
          (x₀ := P + 100 * (n : ℝ)) (y₀ := -60 * (n : ℝ)) (s := sAO) (η := (redEta n : ℝ))
          hη0 hsAO_nn (by rw [hg0]; linarith only [h1]) hq_gt_100
          (by
            rw [hg1, hg0]; dsimp only [sAO, P]
            have hn0 : (100 * (n : ℝ)) ≠ 0 := by linarith only [h1]
            have : -60 * (n : ℝ) - (-60 * (n : ℝ) - yAncR n) / (100 * (n : ℝ)) *
                (redPOf n r + 100 * (n : ℝ) - redPOf n r) = yAncR n := by
              field_simp [hn0]; ring
            linarith only [this])
          (fun hle ↦ by
            have h := evalOpp_line hn hm hq hAO_mem.1 hAO_mem.2.1 (by linarith only [hη0])
              hno_pk hq_gt_100.le hle
            simp only [yLoc_yLoc] at h
            have hsimp : -60 * (n : ℝ) + (-60 * (n : ℝ) + sAO * (redEta n : ℝ) - -60 * (n : ℝ)) *
                ((q 0 - (P + 100 * (n : ℝ))) /
                  (P + 100 * (n : ℝ) + (redEta n : ℝ) - (P + 100 * (n : ℝ)))) =
                -60 * (n : ℝ) + sAO * (q 0 - (P + 100 * (n : ℝ))) := by
              field_simp [hη0.ne']; ring
            linarith only [h, hsimp])
          (fun hgt ↦ by
            refine evalOpp_le hn hm hq hAO_mem.2.1 hAO_mem.2.2.1 hgt.le hq_in_pk
              fun w hw hw1 hw2 ↦ ?_
            have ha := hwr w hw (by linarith only [hw1, h1, hη0]) (by linarith only [hw2])
            rw [List.mem_map] at ha; rcases ha with ⟨w0, hw0, rfl⟩
            simp only [anchorOppQ_eq] at hw0
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw0
            rcases hw0 with rfl | rfl | rfl | rfl
            · simp only [qToR_redPtQ] at hw1; linarith only [hw1, h1, hη0]
            · simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
                Rat.cast_natCast] at hw1; linarith only [hw1, hη0]
            · simp only [qToR_redPtQ, yLoc_yLoc, sAO, yAncR_val, Rat.cast_add, Rat.cast_sub,
                Rat.cast_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
              exact le_of_eq (by ring)
            · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat,
                Rat.cast_natCast]
              have := mul_nonneg hsAO_nn hη0.le; linarith only [this])
        rcases hu_cases with rfl | rfl | rfl
        · simpa [yLoc_yLoc] using hpk.1
        · simpa [yLoc_yLoc] using hpk.2 huq
        · linarith only [huq, hq_in_pk]
      · push Not at hq_in_pk
        have hq_le60 : yLoc r (q 1) ≤ -60 * (n : ℝ) := by
          refine evalOpp_le hn hm hq hAO_mem.2.2.1 hAO_mem.2.2.2 hq_in_pk.le hq_anc
            fun w hw hw1 hw2 ↦ ?_
          have hw_lt : w.1 < roundEndX n ψ.length r := by
            nlinarith only [hw2, hbx0, hC3, hE, h1]
          rcases mem_roundOpp_in_gadget (mem_roundOpp_of_roundOppCh hn hm hr hw
            (by linarith only [hw1, h1, hη0]) hw_lt) with ha | ⟨j, hj, hm'⟩
          · rw [List.mem_map] at ha; rcases ha with ⟨w0, hw0, rfl⟩
            simp only [anchorOppQ_eq] at hw0
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw0
            rcases hw0 with rfl | rfl | rfl | rfl
            · simp only [qToR_redPtQ] at hw1; linarith only [hw1, h1, hη0]
            · simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
                Rat.cast_natCast] at hw1; linarith only [hw1, hη0]
            · simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
                Rat.cast_natCast] at hw1; linarith only [hw1, hη0]
            · simp [qToR_redPtQ, yLoc_yLoc]
          · have h10 := gadgetOpp_y_le_neg10000 hn hj hm'
            nlinarith only [h10, h1]
        have hg_le60 : yLoc r (g 1) ≤ -60 * (n : ℝ) := by rw [hg1]; nlinarith only [hyA, hH, h1]
        have hlin := (lineHeightLoc_between hgu.le huq.le hgq
          (min_le_left _ _) (min_le_right _ _) hg_le60 hq_le60).2
        have hu_ge60 : -60 * (n : ℝ) ≤ yLoc r u.2 := by
          rcases hu_cases with rfl | rfl | rfl <;> simp only [yLoc_yLoc]
          · exact le_rfl
          · have := mul_nonneg hsAO_nn hη0.le; linarith only [this]
          · exact le_rfl
        linarith only [hlin, hu_ge60]

private theorem band2_cover_sub2a {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_lo : gadBx n r k + 1 < q 0) (hq_200 : q 0 ≤ gadBx n r k + 200 * (n : ℝ))
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_gt : -17000 * (n : ℝ) ^ 2 < yLoc r (q 1)) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuard1 n ψ σ r k) q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hyA := yAncR_eq hn
  have hbxk := gadBx_eq (n := n) (r := r) hk
  have hdtk := gadDT_bounds (ψ := ψ) (r := r) hn hk
  have hyv3k := gadYv3_bounds (k := k) hn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set bx := gadBx n r k
  set sIk := gadYv1 n k - gadYT n ψ r k
  have hsIk_nn : 0 ≤ sIk := by simp only [sIk, gadYv1_eq, gadYT_eq]; nlinarith only [hdtk.2, h1]
  have hlist := gadgetOpp_map_eq n ψ r k; dsimp only at hlist
  have hmem_opp : ∀ p ∈ (gadgetOppQ n ψ r k).map qToR, p ∈ roundOppCh n ψ hn hm r := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
    exact mem_roundOppCh_of_roundOpp hn hm hr (mem_roundOpp_of_gadgetOpp hk hz)
  have hxv1_in : (bx + 1, yLoc r (gadYv1 n k)) ∈ roundOppCh n ψ hn hm r :=
    hmem_opp _ (by rw [hlist]; dsimp only [bx]; simp)
  have hpI_in : (bx + 1 + (redEta n : ℝ), yLoc r (gadYv1 n k + sIk * (redEta n : ℝ))) ∈
      roundOppCh n ψ hn hm r := hmem_opp _ (by rw [hlist]; dsimp only [bx, sIk]; simp)
  have hxv3_in : (bx + 200 * (n : ℝ), yLoc r (gadYv3 n k)) ∈ roundOppCh n ψ hn hm r :=
    hmem_opp _ (by rw [hlist]; dsimp only [bx]; simp)
  set g := redGuard1 n ψ σ r k
  have hg_reg := redGuard1_mem_region σ hn hm hr hk
  have hg_ge_bx : bx ≤ g 0 := by
    simp only [g, redGuard1_eq]; split_ifs <;> (simp only [mkPlane_zero]; linarith)
  have hPr_g : (redPOf n r : ℝ) ≤ g 0 := by nlinarith only [hg_ge_bx, hbxk, hk0, h1]
  have hgq : g 0 < q 0 := by
    simp only [g, redGuard1_eq]; split_ifs <;> (simp only [mkPlane_zero]; linarith only [hq_lo])
  refine halfSees_of_round_loc hn hm hr hg_reg hq hPr_g hq_hi hgq ?_ ?_
  · intro v hv hgv hvq
    have hv_gad := main_in_gadk hn hk hv (by linarith only [hgv, hg_ge_bx])
      (by linarith only [hvq, hq_200, h1])
    have hgm := (gadgetMain_y_le hn hk hv_gad).1
    have hvy : yLoc r v.2 ≤ yLoc r (g 1) := by
      simp only [g, redGuard1_eq]; split_ifs
      · simp only [mkPlane_one, yLoc_yLoc]; exact hgm
      · simp only [mkPlane_one, yLoc_yLoc]; simp only [gadYv1_eq, gadYT_eq] at hgm ⊢
        nlinarith only [hgm, hdtk.2, h1]
    have hq_ge : yLoc r v.2 ≤ yLoc r (q 1) := by
      have hM := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 v hv
      nlinarith only [hM.2.2.2, hyA, hH, hy_gt, h1]
    exact (lineHeightLoc_between hgv.le hvq.le hgq hvy hq_ge (le_max_left _ _)
      (le_max_right _ _)).1
  · intro u hu hgu huq
    have hu_gad := opp_in_gadk hn hm hr hk (mem_roundOppCh_of_roundOpp hn hm hr hu)
      (by linarith only [hgu, hg_ge_bx]) (by linarith only [huq, hq_200, h1])
    rw [hlist] at hu_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_gad
    have hu_sub : u = (bx + 1, yLoc r (gadYv1 n k)) ∨
        u = (bx + 1 + (redEta n : ℝ), yLoc r (gadYv1 n k + sIk * (redEta n : ℝ))) := by
      rcases hu_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals linarith only [huq, hq_200, h1, hη0]
    have hq_ub_left : q 0 ≤ bx + 1 + (redEta n : ℝ) →
        yLoc r (q 1) ≤ gadYv1 n k + sIk * (q 0 - (bx + 1)) := by
      intro hle
      have hno : ∀ w ∈ roundOppCh n ψ hn hm r,
          ¬ (bx + 1 < w.1 ∧ w.1 < bx + 1 + (redEta n : ℝ)) := by
        intro w hw ⟨hw1, hw2⟩
        have hg' := opp_in_gadk hn hm hr hk hw (by linarith only [hw1])
          (by linarith only [hw2, h1, hη1])
        rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          linarith only [hw1, hw2, hη0, hη1, h1]
      have h := evalOpp_line hn hm hq hxv1_in hpI_in (by linarith only [hη0]) hno hq_lo.le hle
      simp only [yLoc_yLoc] at h
      have hsimp : gadYv1 n k + (gadYv1 n k + sIk * (redEta n : ℝ) - gadYv1 n k) *
          ((q 0 - (bx + 1)) / (bx + 1 + (redEta n : ℝ) - (bx + 1))) =
          gadYv1 n k + sIk * (q 0 - (bx + 1)) := by field_simp [hη0.ne']; ring
      linarith only [h, hsimp]
    have hq_ub_right : bx + 1 + (redEta n : ℝ) < q 0 →
        yLoc r (q 1) ≤ gadYv1 n k + sIk * (redEta n : ℝ) := by
      intro hgt
      refine evalOpp_le hn hm hq hpI_in hxv3_in hgt.le hq_200 fun w hw hw1 hw2 ↦ ?_
      have hg' := opp_in_gadk hn hm hr hk hw (by linarith only [hw1, hη0])
        (by linarith only [hw2, h1])
      rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · linarith only [hw1, hη0]
      · simp only [yLoc_yLoc]; exact le_rfl
      · simp only [yLoc_yLoc]; simp only [gadYv1_eq]
        have := mul_nonneg hsIk_nn hη0.le; nlinarith only [hyv3k.2, this, h1]
      all_goals linarith only [hw2, h1, hη0]
    simp only [g, redGuard1_eq] at hgu huq hgq ⊢
    split_ifs at hgu huq hgq ⊢ with hsig
    · have hpk := lineHeightLoc_pocket_opp (r := r) (g := mkPlane bx (yLoc r (gadYT n ψ r k)))
        (q := q) (x₀ := bx + 1) (y₀ := gadYv1 n k) (s := sIk) (η := (redEta n : ℝ))
        hη0 hsIk_nn (by simp) hq_lo
        (by simp only [mkPlane_zero, mkPlane_one, yLoc_yLoc, sIk]; exact le_of_eq (by ring))
        hq_ub_left hq_ub_right
      rcases hu_sub with rfl | rfl
      · simpa [yLoc_yLoc] using hpk.1
      · simpa [yLoc_yLoc] using hpk.2 huq
    · rcases hu_sub with rfl | rfl
      · simp only [mkPlane_zero] at hgu; linarith only [hgu]
      · simp only [yLoc_yLoc]
        have hg_le : yLoc r ((mkPlane (bx + 1) (yLoc r (gadYv1 n k))) 1) ≤
            gadYv1 n k + sIk * (redEta n : ℝ) := by
          simp only [mkPlane_one, yLoc_yLoc]
          have := mul_nonneg hsIk_nn hη0.le; linarith only [this]
        exact (lineHeightLoc_between hgu.le huq.le hgq (min_le_left _ _) (min_le_right _ _)
          hg_le (hq_ub_right huq)).2

private theorem band2_gad_bounds {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hk : k < n) :
    gadBx n r k = (redPOf n r : ℝ) + 18000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) +
        2000 * (k : ℝ) * (n : ℝ) ∧
    (-(redH n : ℝ) < gadBy0 n k ∧ gadBy0 n k ≤ -(redH n : ℝ) + 1 / 100) ∧
    (0 ≤ gadDT n ψ r k ∧ gadDT n ψ r k ≤ 1 / 200) ∧
    (gadBy0 n k + 4000 * (n : ℝ) ^ 2 ≤ gadYv3 n k ∧
      gadYv3 n k ≤ gadBy0 n k + 4010 * (n : ℝ) ^ 2) ∧
    (gadBy0 n k + 3500 * (n : ℝ) ^ 2 ≤ gadYv4 n k ∧
      gadYv4 n k ≤ gadBy0 n k + 3500 * (n : ℝ) ^ 2 + 1) :=
  ⟨gadBx_eq (n := n) (r := r) hk, gadBy0_bounds hn hk, gadDT_bounds (ψ := ψ) (r := r) hn hk,
    gadYv3_bounds (k := k) hn, gadYv4_bounds (k := k) hn⟩

private theorem band2_cover_sub2b {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    (hdummy0 : σ (redVarAt n r 0) = true)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_200 : gadBx n r k + 200 * (n : ℝ) < q 0) (hq_607 : q 0 ≤ gadBx n r k + 607 * (n : ℝ))
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_gt : -17000 * (n : ℝ) ^ 2 < yLoc r (q 1)) :
    ∃ g ∈ satGuards n ψ σ, HalfSees (redChains n ψ hn hm).toSimplePolygon g q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  obtain ⟨hbxk, hbyk, hdtk, hyv3k, hyv4k⟩ := band2_gad_bounds (ψ := ψ) (r := r) hn hk
  have hC3 := xC3R_eq (n := n) (r := r) hn
  have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set bx := gadBx n r k
  set sIk := gadYv1 n k - gadYT n ψ r k
  have hsIk_nn : 0 ≤ sIk := by simp only [sIk, gadYv1_eq, gadYT_eq]; nlinarith only [hdtk.2, h1]
  have hlist := gadgetOpp_map_eq n ψ r k; dsimp only at hlist
  have hmem_opp : ∀ p ∈ (gadgetOppQ n ψ r k).map qToR, p ∈ roundOppCh n ψ hn hm r := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
    exact mem_roundOppCh_of_roundOpp hn hm hr (mem_roundOpp_of_gadgetOpp hk hz)
  have hxv3_in : (bx + 200 * (n : ℝ), yLoc r (gadYv3 n k)) ∈ roundOppCh n ψ hn hm r :=
    hmem_opp _ (by rw [hlist]; dsimp only [bx]; simp)
  have hxv4_in : (bx + 607 * (n : ℝ), yLoc r (gadYv4 n k)) ∈ roundOppCh n ψ hn hm r :=
    hmem_opp _ (by rw [hlist]; dsimp only [bx]; simp)
  have hq_le_yv3 : yLoc r (q 1) ≤ gadYv3 n k := by
    refine evalOpp_le hn hm hq hxv3_in hxv4_in hq_200.le hq_607 fun w hw hw1 hw2 ↦ ?_
    have hg' := opp_in_gadk hn hm hr hk hw (by linarith only [hw1, h1]) (by linarith only [hw2, h1])
    rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith only [hw1, h1]
    · linarith only [hw1, h1, hη1]
    · simp only [yLoc_yLoc]; exact le_rfl
    · simp only [yLoc_yLoc]; nlinarith only [hyv3k.1, hyv4k.2, h1]
    all_goals linarith only [hw2, hη0, h1]
  by_cases hsig : σ (redVarAt n r k) = true
  · refine ⟨redGuard1 n ψ σ r k, redGuard1_mem_satGuards σ hr hk, ?_⟩
    set g := redGuard1 n ψ σ r k
    have hg_reg := redGuard1_mem_region σ hn hm hr hk
    have hg0 : g 0 = bx := by simp [g, redGuard1_eq, hsig, bx]
    have hg1 : yLoc r (g 1) = gadYT n ψ r k := by simp [g, redGuard1_eq, hsig, yLoc_yLoc]
    have hgq : g 0 < q 0 := by linarith only [hg0, hq_200, h1]
    refine halfSees_of_round_loc hn hm hr hg_reg hq (by rw [hg0]; nlinarith only [hbxk, hk0, h1])
      hq_hi hgq ?_ ?_
    · intro v hv hgv hvq
      have hv_gad := main_in_gadk hn hk hv (by linarith only [hgv, hg0])
        (by linarith only [hvq, hq_607, h1])
      have hvy := (gadgetMain_y_le hn hk hv_gad).1
      have hq_ge : gadYT n ψ r k ≤ yLoc r (q 1) := by
        simp only [gadYT_eq]; nlinarith only [hbyk.2, hdtk.2, hH, hy_gt, h1]
      have hlin := (lineHeightLoc_between hgv.le hvq.le hgq (by rw [hg1]) hq_ge
        (le_max_left _ _) (le_max_right _ _)).1
      linarith only [hvy, hlin]
    · intro u hu hgu huq
      have hu_gad := opp_in_gadk hn hm hr hk (mem_roundOppCh_of_roundOpp hn hm hr hu)
        (by linarith only [hgu, hg0]) (by linarith only [huq, hq_607, h1])
      rw [hlist] at hu_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_gad
      have hu_ge : gadYv3 n k ≤ yLoc r u.2 := by
        rcases hu_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [yLoc_yLoc]; simp only [gadYv1_eq]; nlinarith only [hyv3k.2, h1]
        · simp only [yLoc_yLoc]
          have hge : gadYv3 n k ≤ gadYv1 n k := by
            simp only [gadYv1_eq]; nlinarith only [hyv3k.2, h1]
          have hsI0 : 0 ≤ (gadYv1 n k - gadYT n ψ r k) * (redEta n : ℝ) := mul_nonneg hsIk_nn hη0.le
          linarith only [hge, hsI0]
        · simp only [yLoc_yLoc]; exact le_rfl
        all_goals linarith only [huq, hq_607, hη0, h1]
      have hg_le : yLoc r (g 1) ≤ gadYv3 n k := by
        rw [hg1]; simp only [gadYT_eq]; nlinarith only [hyv3k.1, hdtk.2, h1]
      have hlin := (lineHeightLoc_between hgu.le huq.le hgq (min_le_left _ _) (min_le_right _ _)
        hg_le hq_le_yv3).2
      linarith only [hlin, hu_ge]
  · have hk1 : 1 ≤ k := by
      by_contra h0; have hk0' : k = 0 := by omega
      subst hk0'; exact hsig hdummy0
    refine ⟨redGuardHigh n ψ σ r (k - 1), redGuardHigh_mem_satGuards σ hr (by omega), ?_⟩
    set g := redGuardHigh n ψ σ r (k - 1)
    have hg_reg := redGuardHigh_mem_region (k := k - 1) σ hn hm hr (by omega)
    have hbxp := gadBx_eq (n := n) (r := r) (k := k - 1) (by omega)
    have hbyp := gadBy0_bounds hn (by omega : k - 1 < n)
    have hdtp := gadDT_bounds (ψ := ψ) (r := r) hn (by omega : k - 1 < n)
    have hsub_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
    have hbx_diff : bx - gadBx n r (k - 1) = 2000 * (n : ℝ) := by rw [hbxk, hbxp, hsub_k]; ring
    have hg_x_lo : gadBx n r (k - 1) ≤ g 0 := by
      simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]
      split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
    have hg_x_hi : g 0 ≤ gadBx n r (k - 1) + 600 * (n : ℝ) := by
      simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]
      split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
    have hg_y_lo : gadBy0 n (k - 1) ≤ yLoc r (g 1) := by
      simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]; split_ifs <;>
        simp only [mkPlane_one, yLoc_yLoc, gadYT_eq, gadYF_eq]
      · linarith only [hdtp.1]
      · exact le_rfl
    have hg_y_hi : yLoc r (g 1) ≤ gadYT n ψ r (k - 1) := by
      simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]; split_ifs <;>
        simp only [mkPlane_one, yLoc_yLoc, gadYT_eq, gadYF_eq]
      · exact le_rfl
      · linarith only [hdtp.1]
    have hgq : g 0 < q 0 := by linarith only [hg_x_hi, hbx_diff, hq_200, h1]
    have hPr_g : (redPOf n r : ℝ) ≤ g 0 := by
      have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hg_x_lo, hbxp, this, h1]
    refine halfSees_of_round_loc hn hm hr hg_reg hq hPr_g hq_hi hgq ?_ ?_
    · intro v hv hgv hvq
      have hv_le : yLoc r v.2 ≤ yLoc r (g 1) := by
        rcases mem_roundMain_in_gadget hv with ha | ⟨j, hj, hm'⟩ | rfl
        · have hb := (anchorMain_pairwise_and_bounds (r := r) hn).2 v ha
          have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith only [hgv, hg_x_lo, hbxp, hb.2.1, this, hη1, h1]
        · have hb := (gadgetMain_pairwise_and_bounds hn hj).2 v hm'
          have hjk_or : j = k - 1 ∨ j = k := by
            by_contra hne; push Not at hne
            have hbxj := gadBx_eq (n := n) (r := r) hj
            rcases lt_or_gt_of_ne hne.1 with hlt | hgt
            · have : (j : ℝ) + 1 ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
              nlinarith only [hgv, hg_x_lo, hb.2.1, hbxj, hbxp, this, h1]
            · have hgt2 : k < j := by omega
              have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt2
              nlinarith only [hvq, hq_607, hb.1, hbxj, hbxk, this, h1]
          rcases hjk_or with hjk1 | hjk2
          · subst j
            have hgm := gadgetMain_y_le hn hj hm'
            simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq] at hgv ⊢
            split_ifs at hgv ⊢
            · simp only [mkPlane_one, yLoc_yLoc]; exact hgm.1
            · simp only [mkPlane_zero] at hgv; simp only [mkPlane_one, yLoc_yLoc]
              exact hgm.2.1 hgv
          · subst j
            have hgm := (gadgetMain_y_le hn hk hm').1
            have hlt := gadYT_lt_gadBy0_prev (ψ := ψ) (r := r) hn hk1 hk
            linarith only [hgm, hlt, hg_y_lo]
        · nlinarith only [hvq, hq_607, hbxk, hC3, hk_le, h1]
      have hq_ge : yLoc r (g 1) ≤ yLoc r (q 1) := by
        simp only [gadYT_eq] at hg_y_hi; nlinarith only [hg_y_hi, hbyp.2, hdtp.2, hH, hy_gt, h1]
      have hlin := (lineHeightLoc_between hgv.le hvq.le hgq le_rfl hq_ge
        (le_max_left _ _) (le_max_right _ _)).1
      linarith only [hv_le, hlin]
    · intro u hu hgu huq
      rcases mem_roundOpp_in_gadget hu with ha | ⟨j, hj, hm'⟩
      · have hb := (anchorOpp_pairwise_and_bounds (r := r) hn).2 u ha
        have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith only [hgu, hg_x_lo, hbxp, hb.2.1, this, hη1, h1]
      · have hb := (gadgetOpp_pairwise_and_bounds hn hj).2 u hm'
        have hjk_or : j = k - 1 ∨ j = k := by
          by_contra hne; push Not at hne
          have hbxj := gadBx_eq (n := n) (r := r) hj
          rcases lt_or_gt_of_ne hne.1 with hlt | hgt
          · have : (j : ℝ) + 1 ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
            nlinarith only [hgu, hg_x_lo, hb.2.1, hbxj, hbxp, this, hη1, h1]
          · have hgt2 : k < j := by omega
            have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt2
            nlinarith only [huq, hq_607, hb.1, hbxj, hbxk, this, h1]
        rcases hjk_or with hjk1 | hjk2
        · subst j
          have hdx_num : u.1 - g 0 ≤ 901 * (n : ℝ) := by nlinarith only [hb.2.1, hg_x_lo, hη1, h1]
          have hdx_den : 1600 * (n : ℝ) ≤ q 0 - g 0 := by
            linarith only [hq_200, hg_x_hi, hbx_diff, h1]
          have hdy : yLoc r (q 1) - yLoc r (g 1) ≤ 4010 * (n : ℝ) ^ 2 := by
            have hby_lt : gadBy0 n k ≤ gadBy0 n (k - 1) := by
              have := gadYT_lt_gadBy0_prev (ψ := ψ) (r := r) hn hk1 hk
              simp only [gadYT_eq] at this; linarith only [this, hdtk.1]
            linarith only [hq_le_yv3, hyv3k.2, hby_lt, hg_y_lo]
          have hden_pos : 0 < q 0 - g 0 := sub_pos.mpr hgq
          have ht_le : (u.1 - g 0) / (q 0 - g 0) ≤ 901 / 1600 := by
            rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith only [hdx_num, hdx_den]
          have hrise : (yLoc r (q 1) - yLoc r (g 1)) * ((u.1 - g 0) / (q 0 - g 0)) ≤
              2400 * (n : ℝ) ^ 2 := by
            have hm1 := mul_le_mul hdy ht_le (div_nonneg (sub_nonneg.mpr hgu.le) hden_pos.le)
              (by positivity)
            nlinarith only [hm1, h1]
          have hu_ge : -(redH n : ℝ) + 3000 * (n : ℝ) ^ 2 ≤ yLoc r u.2 := by
            nlinarith only [hb.2.2.1, hH, h1]
          simp only [lineHeightLoc_eq]; simp only [gadYT_eq] at hg_y_hi
          nlinarith only [hg_y_hi, hbyp.2, hdtp.2, hrise, hu_ge, h1]
        · subst j
          rw [hlist] at hm'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
          have hu_ge : gadYv3 n k ≤ yLoc r u.2 := by
            rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [yLoc_yLoc]; simp only [gadYv1_eq]; nlinarith only [hyv3k.2, h1]
            · simp only [yLoc_yLoc]
              have hge : gadYv3 n k ≤ gadYv1 n k := by
                simp only [gadYv1_eq]; nlinarith only [hyv3k.2, h1]
              have hsI0 : 0 ≤ (gadYv1 n k - gadYT n ψ r k) * (redEta n : ℝ) :=
                mul_nonneg hsIk_nn hη0.le
              linarith only [hge, hsI0]
            · simp only [yLoc_yLoc]; exact le_rfl
            all_goals linarith only [huq, hq_607, hη0, h1]
          have hg_le : yLoc r (g 1) ≤ gadYv3 n k := by
            simp only [gadYT_eq] at hg_y_hi
            nlinarith only [hg_y_hi, hbyp.2, hdtp.2, hyv3k.1, hbyk.1, h1]
          have hlin := (lineHeightLoc_between hgu.le huq.le hgq (min_le_left _ _)
            (min_le_right _ _) hg_le hq_le_yv3).2
          linarith only [hlin, hu_ge]

private theorem band2_cover_sub2c {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_607 : gadBx n r k + 607 * (n : ℝ) < q 0)
    (hq_607r : q 0 ≤ gadBx n r k + 607 * (n : ℝ) + 2 * (redEta n : ℝ))
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_gt : -17000 * (n : ℝ) ^ 2 < yLoc r (q 1)) :
    ∃ g ∈ satGuards n ψ σ, HalfSees (redChains n ψ hn hm).toSimplePolygon g q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hδ0 := redDeltaH_pos hn
  obtain ⟨hbxk, hbyk, hdtk, hyv3k, hyv4k⟩ := band2_gad_bounds (ψ := ψ) (r := r) hn hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set bx := gadBx n r k
  set sIk := gadYv1 n k - gadYT n ψ r k
  set sHk := 500 * (n : ℝ) + (redDeltaH n : ℝ)
  have hsIk_nn : 0 ≤ sIk := by simp only [sIk, gadYv1_eq, gadYT_eq]; nlinarith only [hdtk.2, h1]
  have hsHk_nn : 0 ≤ sHk := by dsimp only [sHk]; linarith only [hδ0, h1]
  have hlist := gadgetOpp_map_eq n ψ r k; dsimp only at hlist
  have hmem_opp : ∀ p ∈ (gadgetOppQ n ψ r k).map qToR, p ∈ roundOppCh n ψ hn hm r := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
    exact mem_roundOppCh_of_roundOpp hn hm hr (mem_roundOpp_of_gadgetOpp hk hz)
  have hxv4_in : (bx + 607 * (n : ℝ), yLoc r (gadYv4 n k)) ∈ roundOppCh n ψ hn hm r :=
    hmem_opp _ (by rw [hlist]; dsimp only [bx]; simp)
  have hpH_in : (bx + 607 * (n : ℝ) + (redEta n : ℝ),
      yLoc r (gadYv4 n k + sHk * (redEta n : ℝ))) ∈ roundOppCh n ψ hn hm r :=
    hmem_opp _ (by rw [hlist]; dsimp only [bx, sHk]; simp)
  have hxv4r_in : (bx + 607 * (n : ℝ) + 2 * (redEta n : ℝ), yLoc r (gadYv4 n k)) ∈
      roundOppCh n ψ hn hm r := hmem_opp _ (by rw [hlist]; dsimp only [bx]; simp)
  by_cases hy_ge4 : gadYv4 n k ≤ yLoc r (q 1)
  · refine ⟨redGuard2 n σ r k, redGuard2_mem_satGuards σ hr hk, ?_⟩
    set g := redGuard2 n σ r k
    have hg_reg := redGuard2_mem_region σ hn hm hr hk
    have hg_ge_bx : bx ≤ g 0 := by
      simp only [g, redGuard2_eq]
      split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
    have hPr_g : (redPOf n r : ℝ) ≤ g 0 := by nlinarith only [hg_ge_bx, hbxk, hk0, h1]
    have hgq : g 0 < q 0 := by
      simp only [g, redGuard2_eq]; split_ifs <;>
        (simp only [mkPlane_zero]; linarith only [hq_607, h1])
    have hq_ub_left : q 0 ≤ bx + 607 * (n : ℝ) + (redEta n : ℝ) →
        yLoc r (q 1) ≤ gadYv4 n k + sHk * (q 0 - (bx + 607 * (n : ℝ))) := by
      intro hle
      have hno : ∀ w ∈ roundOppCh n ψ hn hm r,
          ¬ (bx + 607 * (n : ℝ) < w.1 ∧ w.1 < bx + 607 * (n : ℝ) + (redEta n : ℝ)) := by
        intro w hw ⟨hw1, hw2⟩
        have hg' := opp_in_gadk hn hm hr hk hw (by linarith only [hw1, h1])
          (by linarith only [hw2, h1, hη1])
        rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          linarith only [hw1, hw2, hη0, hη1, h1]
      have h := evalOpp_line hn hm hq hxv4_in hpH_in (by linarith only [hη0]) hno hq_607.le hle
      simp only [yLoc_yLoc] at h
      have hsimp : gadYv4 n k + (gadYv4 n k + sHk * (redEta n : ℝ) - gadYv4 n k) *
          ((q 0 - (bx + 607 * (n : ℝ))) /
            (bx + 607 * (n : ℝ) + (redEta n : ℝ) - (bx + 607 * (n : ℝ)))) =
          gadYv4 n k + sHk * (q 0 - (bx + 607 * (n : ℝ))) := by field_simp [hη0.ne']; ring
      linarith only [h, hsimp]
    have hq_ub_right : bx + 607 * (n : ℝ) + (redEta n : ℝ) < q 0 →
        yLoc r (q 1) ≤ gadYv4 n k + sHk * (redEta n : ℝ) := by
      intro hgt
      refine evalOpp_le hn hm hq hpH_in hxv4r_in hgt.le hq_607r fun w hw hw1 hw2 ↦ ?_
      have hg' := opp_in_gadk hn hm hr hk hw (by linarith only [hw1, h1, hη0])
        (by linarith only [hw2, h1, hη1])
      rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · linarith only [hw1, h1, hη0]
      · linarith only [hw1, h1, hη0]
      · linarith only [hw1, h1, hη0]
      · linarith only [hw1, hη0]
      · simp only [yLoc_yLoc]; exact le_rfl
      · simp only [yLoc_yLoc]; have := mul_nonneg hsHk_nn hη0.le; linarith only [this]
      all_goals linarith only [hw2, h1, hη1]
    refine halfSees_of_round_loc hn hm hr hg_reg hq hPr_g hq_hi hgq ?_ ?_
    · intro v hv hgv hvq
      have hv_gad := main_in_gadk hn hk hv (by linarith only [hgv, hg_ge_bx])
        (by linarith only [hvq, hq_607r, h1, hη1])
      have hgm := gadgetMain_y_le hn hk hv_gad
      simp only [g, redGuard2_eq] at hgv hvq hgq ⊢
      split_ifs at hgv hvq hgq ⊢ with hsig
      · simp only [mkPlane_zero] at hgv hgq
        have hv_split : yLoc r v.2 ≤ gadYv11 n k ∨
            (bx + 600 * (n : ℝ) ≤ v.1 ∧ yLoc r v.2 ≤ gadYF n k) := by
          rw [List.mem_map] at hv_gad; rcases hv_gad with ⟨v0, hv0, rfl⟩
          simp only [gadgetMainQ_eq] at hv0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv0
          have hbx_eq' : (redPOf n r : ℝ) + (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) = bx := rfl
          rcases hv0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
              Rat.cast_natCast] at hgv; linarith only [hgv, hbx_eq', h1]
          · simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
              Rat.cast_natCast] at hgv; linarith only [hgv, hbx_eq', hη1, h1]
          · simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
              Rat.cast_natCast, Rat.cast_one] at hgv; linarith only [hgv, hbx_eq']
          · left
            simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
              Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
            have hby_c : -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) *
                ((n - k : ℕ) : ℝ) = gadBy0 n k := by simp only [gadBy0_eq]; ring
            have hden : ((redPOf n r : ℝ) + (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) +
                600 * (n : ℝ) - 1) - ((redPOf n r : ℝ) + (redXOf n (n - 1 - k) : ℝ) -
                600 * (n : ℝ) + 1) = 600 * (n : ℝ) - 2 := by ring
            rw [hby_c, hden]
            have hnn : 0 ≤ (gadBy0 n k + 6000 * (n : ℝ) * (n : ℝ) -
                (gadBy0 n k - 500 * (n : ℝ))) / (600 * (n : ℝ) - 2) * (redEta n : ℝ) :=
              mul_nonneg (div_nonneg (by nlinarith only [h1]) (by linarith only [h1])) hη0.le
            simp only [gadYv11_eq]; linarith only [hnn]
          · right; refine ⟨by simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_natCast]; rw [hbx_eq'], ?_⟩
            simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
              Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
            simp only [gadYF_eq, gadBy0_eq]; exact le_of_eq (by ring)
          · right
            refine ⟨by simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_natCast]; linarith only [hbx_eq', hη0], hgm.2.1 (by
              simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
                Rat.cast_natCast]; linarith only [hbx_eq', hη0])⟩
          · right
            refine ⟨by simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_natCast]; linarith only [hbx_eq', h1], hgm.2.1 (by
              simp only [qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
                Rat.cast_natCast]; linarith only [hbx_eq', h1])⟩
        rcases hv_split with hv_le11 | ⟨hv_xF, hv_leF⟩
        · have hq_ge11 : gadYv11 n k ≤ yLoc r (q 1) := by
            simp only [gadYv11_eq]; nlinarith only [hy_ge4, hyv4k.1, h1]
          have hlin := (lineHeightLoc_between
            (g := mkPlane (bx + 600 * (n : ℝ) - 1) (yLoc r (gadYv11 n k)))
            (by simp only [mkPlane_zero]; exact hgv.le) hvq.le
            (by simp only [mkPlane_zero]; exact hgq)
            (by simp only [mkPlane_one, yLoc_yLoc]; exact le_rfl) hq_ge11
            (le_max_left _ _) (le_max_right _ _)).1
          linarith only [hv_le11, hlin]
        · have hslope_ge : 500 * (n : ℝ) ≤
              (yLoc r (q 1) - gadYv11 n k) / (q 0 - (bx + 600 * (n : ℝ) - 1)) := by
            have hden : 0 < q 0 - (bx + 600 * (n : ℝ) - 1) := by linarith only [hq_607, h1]
            rw [le_div_iff₀ hden]
            have hnum : (500 * (n : ℝ) + (redDeltaH n : ℝ)) * (7 * (n : ℝ) + 1) ≤
                yLoc r (q 1) - gadYv11 n k := by
              simp only [gadYv4_eq] at hy_ge4; linarith only [hy_ge4]
            have hden_le : q 0 - (bx + 600 * (n : ℝ) - 1) ≤
                7 * (n : ℝ) + 1 + 2 * (redEta n : ℝ) := by
              linarith only [hq_607r]
            have hδ_beats : 1000 * (n : ℝ) * (redEta n : ℝ) ≤
                (redDeltaH n : ℝ) * (7 * (n : ℝ) + 1) := by
              rw [redDeltaH_cast, redEta_cast]
              have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
              have hle : 1000 * (n : ℝ) * (1 / (10000000000 * (n : ℝ) ^ 4)) =
                  1 / (10000000 * (n : ℝ) ^ 3) := by field_simp [hn0]; ring
              rw [hle, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith only [h1]
            nlinarith only [hnum, hden_le, hδ_beats, h1]
          have h1' : (yLoc r (q 1) - gadYv11 n k) / (q 0 - (bx + 600 * (n : ℝ) - 1)) *
              (v.1 - (bx + 600 * (n : ℝ) - 1)) =
              (yLoc r (q 1) - gadYv11 n k) *
                ((v.1 - (bx + 600 * (n : ℝ) - 1)) / (q 0 - (bx + 600 * (n : ℝ) - 1))) := by ring
          have h2' : 500 * (n : ℝ) ≤ 500 * (n : ℝ) * (v.1 - (bx + 600 * (n : ℝ) - 1)) := by
            nlinarith only [hv_xF, h1]
          have h3' := mul_le_mul_of_nonneg_right hslope_ge
            (by linarith only [hv_xF] : (0 : ℝ) ≤ v.1 - (bx + 600 * (n : ℝ) - 1))
          simp only [lineHeightLoc_eq]; simp only [mkPlane_zero, mkPlane_one, yLoc_yLoc]
          simp only [gadYF_eq, gadYv11_eq] at hv_leF h1' h3' ⊢
          linarith only [hv_leF, h1', h2', h3']
      · simp only [mkPlane_zero] at hgv
        have hv_leF := hgm.2.1 hgv
        have hq_geF : gadYF n k ≤ yLoc r (q 1) := by
          simp only [gadYF_eq]; nlinarith only [hy_ge4, hyv4k.1, h1]
        have hlin := (lineHeightLoc_between
          (g := mkPlane (bx + 600 * (n : ℝ)) (yLoc r (gadYF n k)))
          (by simp only [mkPlane_zero]; exact hgv.le) hvq.le
          (by simp only [mkPlane_zero]; exact hgq)
          (by simp only [mkPlane_one, yLoc_yLoc]; exact le_rfl) hq_geF
          (le_max_left _ _) (le_max_right _ _)).1
        linarith only [hv_leF, hlin]
    · intro u hu hgu huq
      have hu_gad := opp_in_gadk hn hm hr hk (mem_roundOppCh_of_roundOpp hn hm hr hu)
        (by linarith only [hgu, hg_ge_bx]) (by linarith only [huq, hq_607r, h1, hη1])
      rw [hlist] at hu_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_gad
      have hg_ge : bx + 600 * (n : ℝ) - 1 ≤ g 0 := by
        simp only [g, redGuard2_eq]
        split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
      have hu_sub : u = (bx + 607 * (n : ℝ), yLoc r (gadYv4 n k)) ∨
          u = (bx + 607 * (n : ℝ) + (redEta n : ℝ),
            yLoc r (gadYv4 n k + sHk * (redEta n : ℝ))) := by
        rcases hu_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · linarith only [hgu, hg_ge, h1]
        · linarith only [hgu, hg_ge, hη1, h1]
        · linarith only [hgu, hg_ge, h1]
        · exact Or.inl rfl
        · exact Or.inr rfl
        all_goals linarith only [huq, hq_607r, hη0, hη1, h1]
      have hg_below : yLoc r (g 1) ≤ gadYv4 n k - sHk * (bx + 607 * (n : ℝ) - g 0) := by
        simp only [g, redGuard2_eq]; split_ifs
        · simp only [mkPlane_zero, mkPlane_one, yLoc_yLoc, gadYv4_eq, sHk]; exact le_of_eq (by ring)
        · simp only [mkPlane_zero, mkPlane_one, yLoc_yLoc, gadYv4_eq, gadYv11_eq, gadYF_eq, sHk]
          have : gadBy0 n k - 500 * (n : ℝ) + (500 * (n : ℝ) + (redDeltaH n : ℝ)) *
              (7 * (n : ℝ) + 1) - (500 * (n : ℝ) + (redDeltaH n : ℝ)) *
              (bx + 607 * (n : ℝ) - (bx + 600 * (n : ℝ))) =
              gadBy0 n k + (redDeltaH n : ℝ) := by ring
          linarith only [this, hδ0]
      have hpk := lineHeightLoc_pocket_opp (r := r) (g := g) (q := q)
        (x₀ := bx + 607 * (n : ℝ)) (y₀ := gadYv4 n k) (s := sHk) (η := (redEta n : ℝ))
        hη0 hsHk_nn
        (by simp only [g, redGuard2_eq]
            split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1]))
        hq_607 hg_below hq_ub_left hq_ub_right
      rcases hu_sub with rfl | rfl
      · simpa [yLoc_yLoc] using hpk.1
      · simpa [yLoc_yLoc] using hpk.2 huq
  · push Not at hy_ge4
    refine ⟨redGuardHigh n ψ σ r k, redGuardHigh_mem_satGuards σ hr hk, ?_⟩
    set g := redGuardHigh n ψ σ r k
    have hg_reg := redGuardHigh_mem_region σ hn hm hr hk
    have hg_ge_bx : bx ≤ g 0 := by
      simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]
      split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
    have hPr_g : (redPOf n r : ℝ) ≤ g 0 := by nlinarith only [hg_ge_bx, hbxk, hk0, h1]
    have hgq : g 0 < q 0 := by
      simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]; split_ifs <;>
        (simp only [mkPlane_zero]; linarith only [hq_607, h1])
    refine halfSees_of_round_loc hn hm hr hg_reg hq hPr_g hq_hi hgq ?_ ?_
    · intro v hv hgv hvq
      have hv_gad := main_in_gadk hn hk hv (by linarith only [hgv, hg_ge_bx])
        (by linarith only [hvq, hq_607r, h1, hη1])
      have hgm := gadgetMain_y_le hn hk hv_gad
      have hv_le : yLoc r v.2 ≤ yLoc r (g 1) := by
        simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq] at hgv ⊢; split_ifs at hgv ⊢
        · simp only [mkPlane_one, yLoc_yLoc]; exact hgm.1
        · simp only [mkPlane_zero] at hgv; simp only [mkPlane_one, yLoc_yLoc]; exact hgm.2.1 hgv
      have hq_ge : yLoc r (g 1) ≤ yLoc r (q 1) := by
        simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]; split_ifs <;>
          (simp only [mkPlane_one, yLoc_yLoc, gadYT_eq, gadYF_eq];
           nlinarith only [hbyk.2, hdtk.2, hH, hy_gt, h1])
      have hlin := (lineHeightLoc_between hgv.le hvq.le hgq le_rfl hq_ge
        (le_max_left _ _) (le_max_right _ _)).1
      linarith only [hv_le, hlin]
    · intro u hu hgu huq
      have hu_gad := opp_in_gadk hn hm hr hk (mem_roundOppCh_of_roundOpp hn hm hr hu)
        (by linarith only [hgu, hg_ge_bx]) (by linarith only [huq, hq_607r, h1, hη1])
      rw [hlist] at hu_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_gad
      have hu_ge : gadYv4 n k ≤ yLoc r u.2 := by
        rcases hu_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [yLoc_yLoc]; simp only [gadYv1_eq]; nlinarith only [hyv4k.2, h1]
        · simp only [yLoc_yLoc]
          have hge : gadYv4 n k ≤ gadYv1 n k := by
            simp only [gadYv1_eq]; nlinarith only [hyv4k.2, h1]
          have hsI0 : 0 ≤ (gadYv1 n k - gadYT n ψ r k) * (redEta n : ℝ) := mul_nonneg hsIk_nn hη0.le
          linarith only [hge, hsI0]
        · simp only [yLoc_yLoc]; nlinarith only [hyv3k.1, hyv4k.2, h1]
        · simp only [yLoc_yLoc]; exact le_rfl
        · simp only [yLoc_yLoc]; have := mul_nonneg hsHk_nn hη0.le; linarith only [this]
        all_goals linarith only [huq, hq_607r, hη0, hη1, h1]
      have hg_le : yLoc r (g 1) ≤ gadYv4 n k := by
        simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]; split_ifs <;>
          (simp only [mkPlane_one, yLoc_yLoc, gadYT_eq, gadYF_eq];
           nlinarith only [hyv4k.1, hdtk.2, h1])
      have hlin := (lineHeightLoc_between hgu.le huq.le hgq (min_le_left _ _) (min_le_right _ _)
        hg_le hy_ge4.le).2
      linarith only [hlin, hu_ge]

private theorem band2_cover_sub2d {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_607r : gadBx n r k + 607 * (n : ℝ) + 2 * (redEta n : ℝ) < q 0)
    (hq_next : k + 1 < n → q 0 ≤ gadBx n r (k + 1) + 1)
    (hq_hi : q 0 ≤ roundEndX n ψ.length r) (hy_gt : -17000 * (n : ℝ) ^ 2 < yLoc r (q 1)) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardHigh n ψ σ r k) q := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hα0 := redAlpha_pos hn
  have hδ0 := redDeltaH_pos hn
  have hyA := yAncR_eq hn
  obtain ⟨hbxk, hbyk, hdtk, hyv3k, hyv4k⟩ := band2_gad_bounds (ψ := ψ) (r := r) hn hk
  have hC3 := xC3R_eq (n := n) (r := r) hn
  have hE := roundEndX_ge_xC3R (n := n) (m := ψ.length) (r := r) hn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set bx := gadBx n r k
  set sIk := gadYv1 n k - gadYT n ψ r k
  set sHk := 500 * (n : ℝ) + (redDeltaH n : ℝ)
  set sGk := (gadYv7 n k - gadYT n ψ r k) / (900 * (n : ℝ))
  have hsIk_nn : 0 ≤ sIk := by simp only [sIk, gadYv1_eq, gadYT_eq]; nlinarith only [hdtk.2, h1]
  have hsHk_nn : 0 ≤ sHk := by dsimp only [sHk]; linarith only [hδ0, h1]
  have hsGk_nn : 0 ≤ sGk := div_nonneg
    (by simp only [gadYv7_eq, gadYT_eq]; nlinarith only [hdtk.2, h1])
    (by linarith only [h1])
  have hlist := gadgetOpp_map_eq n ψ r k; dsimp only at hlist
  have hmem_opp : ∀ p ∈ (gadgetOppQ n ψ r k).map qToR, p ∈ roundOppCh n ψ hn hm r := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
    exact mem_roundOppCh_of_roundOpp hn hm hr (mem_roundOpp_of_gadgetOpp hk hz)
  have hxv4r_in : (bx + 607 * (n : ℝ) + 2 * (redEta n : ℝ), yLoc r (gadYv4 n k)) ∈
      roundOppCh n ψ hn hm r := hmem_opp _ (by rw [hlist]; dsimp only [bx]; simp)
  have hxv7_in : (bx + 900 * (n : ℝ), yLoc r (gadYv7 n k)) ∈ roundOppCh n ψ hn hm r :=
    hmem_opp _ (by rw [hlist]; dsimp only [bx]; simp)
  have hpG_in : (bx + 900 * (n : ℝ) + (redEta n : ℝ),
      yLoc r (gadYv7 n k + sGk * (redEta n : ℝ))) ∈ roundOppCh n ψ hn hm r :=
    hmem_opp _ (by rw [hlist]; dsimp only [bx, sGk]; simp)
  have hxv7r_in : (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ), yLoc r (gadYv7 n k)) ∈
      roundOppCh n ψ hn hm r := hmem_opp _ (by rw [hlist]; dsimp only [bx]; simp)
  set g := redGuardHigh n ψ σ r k
  have hg_reg := redGuardHigh_mem_region σ hn hm hr hk
  have hg_x_lo : bx ≤ g 0 := by
    simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]
    split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
  have hg_x_hi : g 0 ≤ bx + 600 * (n : ℝ) := by
    simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]
    split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
  have hg_y_lo : gadBy0 n k ≤ yLoc r (g 1) := by
    simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]; split_ifs <;>
      simp only [mkPlane_one, yLoc_yLoc, gadYT_eq, gadYF_eq]
    · linarith only [hdtk.1]
    · exact le_rfl
  have hg_y_hi : yLoc r (g 1) ≤ gadYT n ψ r k := by
    simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]; split_ifs <;>
      simp only [mkPlane_one, yLoc_yLoc, gadYT_eq, gadYF_eq]
    · exact le_rfl
    · linarith only [hdtk.1]
  have hPr_g : (redPOf n r : ℝ) ≤ g 0 := by nlinarith only [hg_x_lo, hbxk, hk0, h1]
  have hgq : g 0 < q 0 := by linarith only [hg_x_hi, hq_607r, h1, hη0]
  refine halfSees_of_round_loc hn hm hr hg_reg hq hPr_g hq_hi hgq ?_ ?_
  · intro v hv hgv hvq
    have hv_le : yLoc r v.2 ≤ yLoc r (g 1) := by
      rcases mem_roundMain_in_gadget hv with ha | ⟨j, hj, hm'⟩ | rfl
      · have hb := (anchorMain_pairwise_and_bounds (r := r) hn).2 v ha
        nlinarith only [hgv, hg_x_lo, hbxk, hb.2.1, hk0, hη1, h1]
      · have hb := (gadgetMain_pairwise_and_bounds hn hj).2 v hm'
        have hj_ge : k ≤ j := by
          by_contra hlt; push Not at hlt
          have hbxj := gadBx_eq (n := n) (r := r) hj
          have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          nlinarith only [hgv, hg_x_lo, hb.2.1, hbxj, hbxk, this, h1]
        rcases eq_or_lt_of_le hj_ge with rfl | hgt
        · have hgm := gadgetMain_y_le hn hk hm'
          simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq] at hgv ⊢; split_ifs at hgv ⊢
          · simp only [mkPlane_one, yLoc_yLoc]; exact hgm.1
          · simp only [mkPlane_zero] at hgv; simp only [mkPlane_one, yLoc_yLoc]; exact hgm.2.1 hgv
        · have hgm := (gadgetMain_y_le hn hj hm').1
          have hstep := gadYT_lt_gadBy0_prev (ψ := ψ) (r := r) hn (by omega) hj
          have hmono : gadBy0 n (j - 1) ≤ gadBy0 n k := by
            simp only [gadBy0_eq]
            have hsub : ((n - (j - 1) : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n - (j - 1) ≤ n - k)
            have hnn : (0 : ℝ) ≤ ((n - (j - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
            have hsq : ((n - (j - 1) : ℕ) : ℝ) ^ 2 ≤ ((n - k : ℕ) : ℝ) ^ 2 := by
              nlinarith only [hsub, hnn]
            have := mul_le_mul_of_nonneg_left hsq hα0.le
            linarith only [this]
          linarith only [hgm, hstep, hmono, hg_y_lo]
      · simp only [yLoc_yLoc]; linarith only [hbyk.1, hg_y_lo]
    have hq_ge : yLoc r (g 1) ≤ yLoc r (q 1) := by
      simp only [gadYT_eq] at hg_y_hi; nlinarith only [hg_y_hi, hbyk.2, hdtk.2, hH, hy_gt, h1]
    have hlin := (lineHeightLoc_between hgv.le hvq.le hgq le_rfl hq_ge
      (le_max_left _ _) (le_max_right _ _)).1
    linarith only [hv_le, hlin]
  · intro u hu hgu huq
    have hu_gad : u ∈ (gadgetOppQ n ψ r k).map qToR := by
      rcases mem_roundOpp_in_gadget hu with ha | ⟨j, hj, hm'⟩
      · have hb := (anchorOpp_pairwise_and_bounds (r := r) hn).2 u ha
        nlinarith only [hgu, hg_x_lo, hbxk, hb.2.1, hk0, hη1, h1]
      · have hb := (gadgetOpp_pairwise_and_bounds hn hj).2 u hm'
        have hjk : j = k := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hbxj := gadBx_eq (n := n) (r := r) hj
            have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
            nlinarith only [hgu, hg_x_lo, hb.2.1, hbxj, hbxk, this, hη1, h1]
          · have hkn : k + 1 < n := by omega
            have hq_le_next := hq_next hkn
            have hbxj := gadBx_eq (n := n) (r := r) hj
            have hbxk1 := gadBx_eq (n := n) (r := r) hkn
            have : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
            nlinarith only [huq, hq_le_next, hb.1, hbxj, hbxk1, this, h1]
        subst hjk; exact hm'
    rw [hlist] at hu_gad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_gad
    by_cases hq_le7 : q 0 ≤ bx + 900 * (n : ℝ)
    · have hq_le4 : yLoc r (q 1) ≤ gadYv4 n k := by
        refine evalOpp_le hn hm hq hxv4r_in hxv7_in hq_607r.le hq_le7 fun w hw hw1 hw2 ↦ ?_
        have hg' := opp_in_gadk hn hm hr hk hw (by linarith only [hw1, h1, hη0])
          (by linarith only [hw2, h1])
        rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · linarith only [hw1, h1, hη0]
        · linarith only [hw1, h1, hη0]
        · linarith only [hw1, h1, hη0]
        · linarith only [hw1, hη0]
        · linarith only [hw1, hη0]
        · simp only [yLoc_yLoc]; exact le_rfl
        · simp only [yLoc_yLoc]; simp only [gadYv7_eq]; nlinarith only [hyv4k.1, h1]
        all_goals linarith only [hw2, hη0]
      have hu_ge4 : gadYv4 n k ≤ yLoc r u.2 := by
        rcases hu_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [yLoc_yLoc]; simp only [gadYv1_eq]; nlinarith only [hyv4k.2, h1]
        · simp only [yLoc_yLoc]
          have hge : gadYv4 n k ≤ gadYv1 n k := by
            simp only [gadYv1_eq]; nlinarith only [hyv4k.2, h1]
          have hsI0 : 0 ≤ (gadYv1 n k - gadYT n ψ r k) * (redEta n : ℝ) := mul_nonneg hsIk_nn hη0.le
          linarith only [hge, hsI0]
        · simp only [yLoc_yLoc]; nlinarith only [hyv3k.1, hyv4k.2, h1]
        · simp only [yLoc_yLoc]; exact le_rfl
        · simp only [yLoc_yLoc]; have := mul_nonneg hsHk_nn hη0.le; linarith only [this]
        · simp only [yLoc_yLoc]; exact le_rfl
        all_goals linarith only [huq, hq_le7, hη0]
      have hg_le4 : yLoc r (g 1) ≤ gadYv4 n k := by
        simp only [gadYT_eq] at hg_y_hi; nlinarith only [hg_y_hi, hyv4k.1, hdtk.2, h1]
      have hlin := (lineHeightLoc_between hgu.le huq.le hgq (min_le_left _ _) (min_le_right _ _)
        hg_le4 hq_le4).2
      linarith only [hlin, hu_ge4]
    push Not at hq_le7
    by_cases hq_le7r : q 0 ≤ bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ)
    · have hq_ub_left : q 0 ≤ bx + 900 * (n : ℝ) + (redEta n : ℝ) →
          yLoc r (q 1) ≤ gadYv7 n k + sGk * (q 0 - (bx + 900 * (n : ℝ))) := by
        intro hle
        have hno : ∀ w ∈ roundOppCh n ψ hn hm r,
            ¬ (bx + 900 * (n : ℝ) < w.1 ∧ w.1 < bx + 900 * (n : ℝ) + (redEta n : ℝ)) := by
          intro w hw ⟨hw1, hw2⟩
          have hg' := opp_in_gadk hn hm hr hk hw (by linarith only [hw1, h1])
            (by linarith only [hw2, h1, hη1])
          rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hw1, hw2, hη0, hη1, h1]
        have h := evalOpp_line hn hm hq hxv7_in hpG_in (by linarith only [hη0]) hno hq_le7.le hle
        simp only [yLoc_yLoc] at h
        have hsimp : gadYv7 n k + (gadYv7 n k + sGk * (redEta n : ℝ) - gadYv7 n k) *
            ((q 0 - (bx + 900 * (n : ℝ))) /
              (bx + 900 * (n : ℝ) + (redEta n : ℝ) - (bx + 900 * (n : ℝ)))) =
            gadYv7 n k + sGk * (q 0 - (bx + 900 * (n : ℝ))) := by field_simp [hη0.ne']; ring
        linarith only [h, hsimp]
      have hq_ub_right : bx + 900 * (n : ℝ) + (redEta n : ℝ) < q 0 →
          yLoc r (q 1) ≤ gadYv7 n k + sGk * (redEta n : ℝ) := by
        intro hgt
        refine evalOpp_le hn hm hq hpG_in hxv7r_in hgt.le hq_le7r fun w hw hw1 hw2 ↦ ?_
        have hg' := opp_in_gadk hn hm hr hk hw (by linarith only [hw1, h1, hη0])
          (by linarith only [hw2, h1, hη1])
        rw [hlist] at hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · linarith only [hw1, h1, hη0]
        · linarith only [hw1, h1, hη0]
        · linarith only [hw1, h1, hη0]
        · linarith only [hw1, h1, hη0]
        · linarith only [hw1, h1, hη0]
        · linarith only [hw1, h1, hη0, hη1]
        · linarith only [hw1, hη0]
        · simp only [yLoc_yLoc]; exact le_rfl
        · simp only [yLoc_yLoc]; have := mul_nonneg hsGk_nn hη0.le; linarith only [this]
      have hq_le4 : yLoc r (q 1) ≤ gadYv4 n k := by
        have hsG_eta_le : sGk * (redEta n : ℝ) ≤ 1 := by
          have hsG_le : sGk ≤ 4 * (n : ℝ) := by
            simp only [sGk, gadYv7_eq, gadYT_eq]; rw [div_le_iff₀ (by linarith only [h1])]
            nlinarith only [hdtk.1, h1]
          have hm1 := mul_le_mul_of_nonneg_right hsG_le hη0.le
          have hηn : (n : ℝ) * (redEta n : ℝ) ≤ 1 / 4 := by
            rw [redEta_cast]
            have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1]
            have h1' : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [h1, hsq]
            have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
            have heq : (n : ℝ) * (1 / (10000000000 * (n : ℝ) ^ 4)) =
                1 / (10000000000 * (n : ℝ) ^ 3) := by field_simp [hn0]
            rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h1']
          linarith only [hm1, hηn]
        have hq_le7' : yLoc r (q 1) ≤ gadYv7 n k + sGk * (redEta n : ℝ) := by
          by_cases hmid : q 0 ≤ bx + 900 * (n : ℝ) + (redEta n : ℝ)
          · have h1' := hq_ub_left hmid
            have h2' := mul_le_mul_of_nonneg_left (by linarith only [hmid] :
              q 0 - (bx + 900 * (n : ℝ)) ≤ (redEta n : ℝ)) hsGk_nn
            linarith only [h1', h2']
          · exact hq_ub_right (by linarith only [hmid])
        simp only [gadYv7_eq] at hq_le7'; nlinarith only [hq_le7', hsG_eta_le, hyv4k.1, h1]
      have hg_le4 : yLoc r (g 1) ≤ gadYv4 n k := by
        simp only [gadYT_eq] at hg_y_hi; nlinarith only [hg_y_hi, hyv4k.1, hdtk.2, h1]
      have hg_below7 : yLoc r (g 1) ≤ gadYv7 n k - sGk * (bx + 900 * (n : ℝ) - g 0) := by
        simp only [g, redGuardHigh_eq, redGuard1_eq, redGuard2_eq]; split_ifs
        · simp only [mkPlane_zero, mkPlane_one, yLoc_yLoc, sGk]
          have hn0 : (900 * (n : ℝ)) ≠ 0 := by linarith only [h1]
          have : gadYv7 n k - (gadYv7 n k - gadYT n ψ r k) / (900 * (n : ℝ)) *
              (bx + 900 * (n : ℝ) - bx) = gadYT n ψ r k := by field_simp [hn0]; ring
          linarith only [this]
        · simp only [mkPlane_zero, mkPlane_one, yLoc_yLoc, sGk]
          have hn0 : (900 * (n : ℝ)) ≠ 0 := by linarith only [h1]
          have : gadYv7 n k - (gadYv7 n k - gadYT n ψ r k) / (900 * (n : ℝ)) *
              (bx + 900 * (n : ℝ) - (bx + 600 * (n : ℝ))) =
              (2 / 3) * gadYv7 n k + (1 / 3) * gadYT n ψ r k := by field_simp [hn0]; ring
          simp only [gadYv7_eq, gadYT_eq, gadYF_eq] at this ⊢; nlinarith only [this, hdtk.1, h1]
      have hpk := lineHeightLoc_pocket_opp (r := r) (g := g) (q := q)
        (x₀ := bx + 900 * (n : ℝ)) (y₀ := gadYv7 n k) (s := sGk) (η := (redEta n : ℝ))
        hη0 hsGk_nn (by linarith only [hg_x_hi, h1]) hq_le7 hg_below7 hq_ub_left hq_ub_right
      have hlin4 := (lineHeightLoc_between hgu.le huq.le hgq (min_le_left _ _) (min_le_right _ _)
        hg_le4 hq_le4).2
      rcases hu_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [yLoc_yLoc]; simp only [gadYv1_eq]; nlinarith only [hlin4, hyv4k.2, h1]
      · simp only [yLoc_yLoc]
        have hge : gadYv4 n k ≤ gadYv1 n k := by simp only [gadYv1_eq]; nlinarith only [hyv4k.2, h1]
        have hsI0 : 0 ≤ (gadYv1 n k - gadYT n ψ r k) * (redEta n : ℝ) := mul_nonneg hsIk_nn hη0.le
        linarith only [hlin4, hge, hsI0]
      · simp only [yLoc_yLoc]; nlinarith only [hlin4, hyv3k.1, hyv4k.2, h1]
      · simpa [yLoc_yLoc] using hlin4
      · simp only [yLoc_yLoc]; have := mul_nonneg hsHk_nn hη0.le; linarith only [hlin4, this]
      · simpa [yLoc_yLoc] using hlin4
      · simpa [yLoc_yLoc] using hpk.1
      · simpa [yLoc_yLoc] using hpk.2 huq
      · linarith only [huq, hq_le7r]
    push Not at hq_le7r
    have hg_slope7 : 3 * (n : ℝ) ≤ (gadYv7 n k - yLoc r (g 1)) /
        (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ) - g 0) := by
      have hden_pos : 0 < bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ) - g 0 := by
        linarith only [hg_x_hi, h1, hη0]
      have hden_le : bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ) - g 0 ≤ 901 * (n : ℝ) := by
        linarith only [hg_x_lo, h1, hη1]
      rw [le_div_iff₀ hden_pos]
      simp only [gadYv7_eq] at *; simp only [gadYT_eq] at hg_y_hi
      nlinarith only [hg_y_hi, hdtk.2, hden_le, h1]
    have hm_le : yLoc r (q 1) ≤ gadYv7 n k + 3 * (n : ℝ) *
        (q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) := by
      by_cases hkn : k + 1 < n
      · have hq_le_next := hq_next hkn
        have hbx1 := gadBx_eq (n := n) (r := r) hkn
        have hxv1_next_in : (gadBx n r (k + 1) + 1, yLoc r (gadYv1 n (k + 1))) ∈
            roundOppCh n ψ hn hm r := by
          have hlist1 := gadgetOpp_map_eq n ψ r (k + 1); dsimp only at hlist1
          have hm1 : (gadBx n r (k + 1) + 1, yLoc r (gadYv1 n (k + 1))) ∈
              (gadgetOppQ n ψ r (k + 1)).map qToR := by rw [hlist1]; simp
          rw [List.mem_map] at hm1; rcases hm1 with ⟨z, hz, hzeq⟩
          exact hzeq ▸ mem_roundOppCh_of_roundOpp hn hm hr (mem_roundOpp_of_gadgetOpp hkn hz)
        have hno_gap : ∀ w ∈ roundOppCh n ψ hn hm r,
            ¬ (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ) < w.1 ∧ w.1 < gadBx n r (k + 1) + 1) := by
          intro w hw ⟨hw1, hw2⟩
          have hw_gtP : (redPOf n r : ℝ) < w.1 := by nlinarith only [hw1, hbxk, hk0, h1, hη0]
          have hw_ltE : w.1 < roundEndX n ψ.length r := by
            have hk1_le : ((k + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
            nlinarith only [hw2, hbx1, hC3, hE, hk1_le, h1]
          rcases mem_roundOpp_in_gadget (mem_roundOpp_of_roundOppCh hn hm hr hw hw_gtP hw_ltE) with
              ha | ⟨j, hj, hm'⟩
          · have hb := (anchorOpp_pairwise_and_bounds (r := r) hn).2 w ha
            nlinarith only [hw1, hbxk, hb.2.1, hk0, hη0, hη1, h1]
          · have hb := (gadgetOpp_pairwise_and_bounds hn hj).2 w hm'
            have hbxj := gadBx_eq (n := n) (r := r) hj
            rcases le_or_gt j k with hle | hgt
            · have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
              nlinarith only [hw1, hb.2.1, hbxj, hbxk, this, h1]
            · have : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
              nlinarith only [hw2, hb.1, hbxj, hbx1, this, h1]
        have hdx_eq : gadBx n r (k + 1) + 1 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ)) =
            1100 * (n : ℝ) + 1 - 2 * (redEta n : ℝ) := by rw [hbx1, hbxk]; push_cast; ring
        have hev := evalOpp_line hn hm hq hxv7r_in hxv1_next_in
          (by linarith only [hdx_eq, h1, hη1]) hno_gap hq_le7r.le hq_le_next
        simp only [yLoc_yLoc] at hev
        have hslope_le : (gadYv1 n (k + 1) - gadYv7 n k) /
            (gadBx n r (k + 1) + 1 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) ≤ 3 * (n : ℝ) := by
          rw [hdx_eq, div_le_iff₀ (by linarith only [h1, hη1])]
          have hby1 := gadBy0_bounds hn hkn
          simp only [gadYv1_eq, gadYv7_eq]; nlinarith only [hby1.2, hbyk.1, hη1, h1]
        have hmul := mul_le_mul_of_nonneg_right hslope_le (sub_pos.mpr hq_le7r).le
        have hsimp : (gadYv1 n (k + 1) - gadYv7 n k) *
            ((q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) /
              (gadBx n r (k + 1) + 1 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ)))) =
            (gadYv1 n (k + 1) - gadYv7 n k) /
              (gadBx n r (k + 1) + 1 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) *
              (q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) := by ring
        linarith only [hev, hmul, hsimp]
      · have hklast : k = n - 1 := by omega
        have hbx_C3 : xC3R n r - bx = 2000 * (n : ℝ) := by
          have := xC3R_eq_gadBx_last (r := r) hn; rw [← hklast] at this; linarith only [this]
        by_cases hr1 : r + 1 < ψ.length
        · have hq_le_P1 : q 0 ≤ (redPOf n (r + 1) : ℝ) := by simpa [roundEndX_eq, hr1] using hq_hi
          have hP1_in : ((redPOf n (r + 1) : ℝ), yLoc r (-yAncR n)) ∈ roundOppCh n ψ hn hm r := by
            have h0 : redPtQ (r + 1) (redPOf n (r + 1))
                (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ)) ∈ roundMainQ n ψ (r + 1) := by
              simp [roundMainQ_eq, anchorMainQ_eq]
            have hq' : qToR (redPtQ (r + 1) (redPOf n (r + 1))
                (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ))) ∈ roundOppCh n ψ hn hm r := by
              dsimp only [roundOppCh]; split_ifs with hpar
              · have hodd : (r + 1) % 2 ≠ 0 := by omega
                rw [redChains_ceil]
                exact mem_redCeil_of_round hr1 (by simp [roundCeilQ_eq, hodd, h0])
              · have heven : (r + 1) % 2 = 0 := by omega
                rw [redChains_floor]
                exact mem_redFloor_of_round hr1 (by simp [roundFloorQ_eq, heven, h0])
            convert hq' using 1
            simp only [qToR_redPtQ, yLoc_succ, yLoc_neg, yAncR_val, Rat.cast_add, Rat.cast_neg,
              Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
            exact Prod.ext rfl (congrArg (fun t ↦ -yLoc r t) (by ring))
          have hno_gap : ∀ w ∈ roundOppCh n ψ hn hm r,
              ¬ (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ) < w.1 ∧ w.1 < (redPOf n (r + 1) : ℝ)) := by
            intro w hw ⟨hw1, hw2⟩
            have hw_gtP : (redPOf n r : ℝ) < w.1 := by nlinarith only [hw1, hbxk, hk0, h1, hη0]
            have hw_ltE : w.1 < roundEndX n ψ.length r := by simpa [roundEndX_eq, hr1] using hw2
            have hO := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 w
              (mem_roundOpp_of_roundOppCh hn hm hr hw hw_gtP hw_ltE)
            rw [← hklast] at hO; linarith only [hw1, hO.2.1]
          have hP1_sub := redPOf_succ_sub_xC3R (r := r) hn
          have hdx_ge : 18000 * (n : ℝ) ^ 2 ≤
              (redPOf n (r + 1) : ℝ) - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ)) := by
            nlinarith only [hP1_sub, hbx_C3, hη1, h1]
          have hev := evalOpp_line hn hm hq hxv7r_in hP1_in (by nlinarith only [hdx_ge, h1])
            hno_gap hq_le7r.le hq_le_P1
          simp only [yLoc_yLoc] at hev
          have hslope_le : (-yAncR n - gadYv7 n k) /
              ((redPOf n (r + 1) : ℝ) - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) ≤
              3 * (n : ℝ) := by
            rw [div_le_iff₀ (by nlinarith only [hdx_ge, h1])]
            simp only [gadYv7_eq]; nlinarith only [hyA, hbyk.1, hH, hdx_ge, h1]
          have hmul := mul_le_mul_of_nonneg_right hslope_le (sub_pos.mpr hq_le7r).le
          have hsimp : (-yAncR n - gadYv7 n k) *
              ((q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) /
                ((redPOf n (r + 1) : ℝ) - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ)))) =
              (-yAncR n - gadYv7 n k) /
                ((redPOf n (r + 1) : ℝ) - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) *
                (q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) := by ring
          linarith only [hev, hmul, hsimp]
        · have hrlast : r = ψ.length - 1 := by omega
          have hq_le_R : q 0 ≤ xC3R n r + 1000 := by simpa [roundEndX_eq, hr1] using hq_hi
          have hR_in : (xC3R n r + 1000, yLoc r (-(redH n : ℝ))) ∈ roundOppCh n ψ hn hm r := by
            have hq' : qToR (redRightPtQ n ψ.length) ∈ roundOppCh n ψ hn hm r := by
              dsimp only [roundOppCh]; split_ifs
              · rw [redChains_ceil]; apply List.mem_map_of_mem; simp [redCeilQ_eq]
              · rw [redChains_floor]; apply List.mem_map_of_mem; simp [redFloorQ_eq]
            convert hq' using 1
            simp only [redRightPtQ_eq, qToR_eq, xC3R_val, ← hrlast, yLoc_eq]; split_ifs <;> simp
          have hno_gap : ∀ w ∈ roundOppCh n ψ hn hm r,
              ¬ (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ) < w.1 ∧ w.1 < xC3R n r + 1000) := by
            intro w hw ⟨hw1, hw2⟩
            have hw_gtP : (redPOf n r : ℝ) < w.1 := by nlinarith only [hw1, hbxk, hk0, h1, hη0]
            have hw_ltE : w.1 < roundEndX n ψ.length r := by simpa [roundEndX_eq, hr1] using hw2
            have hO := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 w
              (mem_roundOpp_of_roundOppCh hn hm hr hw hw_gtP hw_ltE)
            rw [← hklast] at hO; linarith only [hw1, hO.2.1]
          have hev := evalOpp_line hn hm hq hxv7r_in hR_in (by linarith only [hbx_C3, hη1, h1])
            hno_gap hq_le7r.le hq_le_R
          simp only [yLoc_yLoc] at hev
          have hneg_dy : -(redH n : ℝ) - gadYv7 n k ≤ 0 := by
            simp only [gadYv7_eq]; nlinarith only [hbyk.1, h1]
          have ht0 : 0 ≤ (q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) /
              (xC3R n r + 1000 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) :=
            div_nonneg (sub_pos.mpr hq_le7r).le (by linarith only [hbx_C3, hη1, h1])
          have hprod := mul_nonpos_of_nonpos_of_nonneg hneg_dy ht0
          have hpos := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ)) (sub_pos.mpr hq_le7r).le
          linarith only [hev, hprod, hpos]
    have hq_slope_le : (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) ≤
        (gadYv7 n k - yLoc r (g 1)) / (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ) - g 0) := by
      have hx1 : g 0 < bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ) := by
        linarith only [hg_x_hi, h1, hη0]
      exact slope_le_of_step (xL := g 0) (yL := yLoc r (g 1))
        (x1 := bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ)) (y1 := gadYv7 n k)
        (x2 := q 0) (y2 := gadYv7 n k + 3 * (n : ℝ) *
          (q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))))
        hx1 hq_le7r hq_le7r.le
        (by
          have hd : q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ)) ≠ 0 := (sub_pos.mpr hq_le7r).ne'
          rw [div_self hd, mul_one]; linarith only [hm_le])
        (by
          have hd : q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ)) ≠ 0 := (sub_pos.mpr hq_le7r).ne'
          have hsimp : (gadYv7 n k + 3 * (n : ℝ) *
              (q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) - gadYv7 n k) /
              (q 0 - (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ))) = 3 * (n : ℝ) := by
            rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hd]
          rw [hsimp]; exact hg_slope7)
    have hu_slope : (gadYv7 n k - yLoc r (g 1)) /
        (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ) - g 0) ≤
        (yLoc r u.2 - yLoc r (g 1)) / (u.1 - g 0) := by
      have hpos_u : 0 < u.1 - g 0 := sub_pos.mpr hgu
      have hden_le : u.1 - g 0 ≤ bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ) - g 0 := by
        rcases hu_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          linarith only [hη0, hη1, h1]
      have hnum_le : gadYv7 n k - yLoc r (g 1) ≤ yLoc r u.2 - yLoc r (g 1) := by
        rcases hu_gad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [yLoc_yLoc]
        · simp only [gadYv1_eq, gadYv7_eq]; nlinarith only [h1]
        · have hge : gadYv7 n k ≤ gadYv1 n k := by
            simp only [gadYv1_eq, gadYv7_eq]; nlinarith only [h1]
          have hsI0 : 0 ≤ (gadYv1 n k - gadYT n ψ r k) * (redEta n : ℝ) := mul_nonneg hsIk_nn hη0.le
          linarith only [hge, hsI0]
        · simp only [gadYv7_eq]; nlinarith only [hyv3k.1, h1]
        · simp only [gadYv7_eq]; nlinarith only [hyv4k.1, h1]
        · simp only [gadYv7_eq]; have := mul_nonneg hsHk_nn hη0.le
          nlinarith only [hyv4k.1, this, h1]
        · simp only [gadYv7_eq]; nlinarith only [hyv4k.1, h1]
        · exact le_rfl
        · have := mul_nonneg hsGk_nn hη0.le; linarith only [this]
        · exact le_rfl
      have hnum_nn : 0 ≤ gadYv7 n k - yLoc r (g 1) := by
        simp only [gadYv7_eq]; simp only [gadYT_eq] at hg_y_hi; nlinarith only [hg_y_hi, hdtk.2, h1]
      exact div_le_div₀ (by linarith only [hnum_nn, hnum_le]) hnum_le hpos_u hden_le
    have htot := hq_slope_le.trans hu_slope
    have hmul := mul_le_mul_of_nonneg_right htot (sub_pos.mpr hgu).le
    have hsimp1 : (yLoc r u.2 - yLoc r (g 1)) / (u.1 - g 0) * (u.1 - g 0) =
        yLoc r u.2 - yLoc r (g 1) := div_mul_cancel₀ _ (sub_pos.mpr hgu).ne'
    have hsimp2 : (yLoc r (q 1) - yLoc r (g 1)) / (q 0 - g 0) * (u.1 - g 0) =
        (yLoc r (q 1) - yLoc r (g 1)) * ((u.1 - g 0) / (q 0 - g 0)) := by ring
    simp only [lineHeightLoc_eq]; linarith only [hmul, hsimp1, hsimp2]

/-- Coverage of Band 2 (`yLoc r (q 1) > -17000 * n²`) of round `r`, assuming dummy boundary
variable `σ (redVarAt n r 0) = true`. -/
theorem satGuards_cover_band2 {n r : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length)
    (hdummy0 : σ (redVarAt n r 0) = true)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_lo : (redPOf n r : ℝ) ≤ q 0) (hq_hi : q 0 ≤ roundEndX n ψ.length r)
    (hy_gt : -17000 * (n : ℝ) ^ 2 < yLoc r (q 1)) :
    ∃ g ∈ satGuards n ψ σ, HalfSees (redChains n ψ hn hm).toSimplePolygon g q := by
  by_cases hq_anc : q 0 ≤ gadBx n r 0 + 1
  · exact ⟨redGuardAnc n r, redGuardAnc_mem_satGuards σ hr,
      band2_cover_anc σ hn hm hr hq hq_lo hq_anc hq_hi hy_gt⟩
  push Not at hq_anc
  set S := Finset.filter (fun k ↦ gadBx n r k + 1 < q 0) (Finset.range n)
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq_anc⟩⟩
  set k := S.max' hSne
  have hk : k < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1
  have hqk_lo : gadBx n r k + 1 < q 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hqk_hi : ∀ hkn : k + 1 < n, q 0 ≤ gadBx n r (k + 1) + 1 := fun hkn ↦ by
    by_contra hlt; push Not at hlt
    have := Finset.le_max' S (k + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hlt⟩)
    omega
  by_cases hq2a : q 0 ≤ gadBx n r k + 200 * (n : ℝ)
  · exact ⟨redGuard1 n ψ σ r k, redGuard1_mem_satGuards σ hr hk,
      band2_cover_sub2a σ hn hm hr hk hq hqk_lo hq2a hq_hi hy_gt⟩
  push Not at hq2a
  by_cases hq2b : q 0 ≤ gadBx n r k + 607 * (n : ℝ)
  · exact band2_cover_sub2b σ hn hm hr hk hdummy0 hq hq2a hq2b hq_hi hy_gt
  push Not at hq2b
  by_cases hq2c : q 0 ≤ gadBx n r k + 607 * (n : ℝ) + 2 * (redEta n : ℝ)
  · exact band2_cover_sub2c σ hn hm hr hk hq hq2b hq2c hq_hi hy_gt
  push Not at hq2c
  exact ⟨redGuardHigh n ψ σ r k, redGuardHigh_mem_satGuards σ hr hk,
    band2_cover_sub2d σ hn hm hr hk hq hq2c hqk_hi hq_hi hy_gt⟩

end Papers.arxiv_2204_13143
