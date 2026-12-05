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

public import Papers.arxiv_2204_13143.ReductionGeom

/-!
# Completeness Base Infrastructure, Guard Set, and Band 1 (`arXiv:2204.13143`)

Defines the polarity-unified intra-round and cross-round visibility criteria, the exact guard
placement `satGuards n ψ σ` for a satisfying truth assignment `σ`, cardinality and region
membership proofs, reusable gadget coordinate and slope lemmas, and coverage of Band 1 of every
clause round.

## Main definitions

* `Papers.arxiv_2204_13143.lineHeightLoc`: ray height in round-`r` local vertical coordinates.
* `Papers.arxiv_2204_13143.redGuardL`, `Papers.arxiv_2204_13143.redGuardStart`,
  `Papers.arxiv_2204_13143.redGuardAnc`, `Papers.arxiv_2204_13143.redGuard1`,
  `Papers.arxiv_2204_13143.redGuard2`, `Papers.arxiv_2204_13143.satGuards`: explicit guard set
  for a satisfying truth assignment.

## Main results

* `Papers.arxiv_2204_13143.halfSees_of_round_loc`: polarity-unified intra-round visibility test.
* `Papers.arxiv_2204_13143.halfSees_of_cross_round_loc`: cross-round visibility reduction to
  round-`r` vertices.
* `Papers.arxiv_2204_13143.satGuards_card_le`,
  `Papers.arxiv_2204_13143.satGuards_subset_region`: budget bound and region membership.
-/

public section

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

/-! ### Local Coordinates, Vertex Region Membership, and Polarity-Unified Visibility -/

/-- Height of the ray from `g` to `q` at horizontal coordinate `x`, in round-`r` local vertical
orientation. -/
@[expose] noncomputable def lineHeightLoc (r : ℕ)
    (g q : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  yLoc r (g 1) + (yLoc r (q 1) - yLoc r (g 1)) * ((x - g 0) / (q 0 - g 0))

theorem lineHeightLoc_eq (r : ℕ) (g q : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    lineHeightLoc r g q x =
      yLoc r (g 1) + (yLoc r (q 1) - yLoc r (g 1)) * ((x - g 0) / (q 0 - g 0)) := rfl

theorem lineHeightLoc_eq_yLoc (r : ℕ) (g q : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    lineHeightLoc r g q x = yLoc r (lineHeight g q x) := by
  simp only [lineHeightLoc, lineHeight_eq]
  rw [yLoc_add, mul_comm (q 1 - g 1), yLoc_mul, yLoc_sub]; ring

theorem lineHeightLoc_between {r : ℕ} {g q : EuclideanSpace ℝ (Fin 2)} {x lo hi : ℝ}
    (hgx : g 0 ≤ x) (hxq : x ≤ q 0) (hgq : g 0 < q 0)
    (hlo_g : lo ≤ yLoc r (g 1)) (hlo_q : lo ≤ yLoc r (q 1))
    (hhi_g : yLoc r (g 1) ≤ hi) (hhi_q : yLoc r (q 1) ≤ hi) :
    lo ≤ lineHeightLoc r g q x ∧ lineHeightLoc r g q x ≤ hi := by
  dsimp only [lineHeightLoc]
  have hden : 0 < q 0 - g 0 := sub_pos.mpr hgq
  set t := (x - g 0) / (q 0 - g 0)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hgx) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hconv : yLoc r (g 1) + (yLoc r (q 1) - yLoc r (g 1)) * t =
      (1 - t) * yLoc r (g 1) + t * yLoc r (q 1) := by ring
  rw [hconv]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  constructor
  · have m1 := mul_le_mul_of_nonneg_left hlo_g h1t
    have m2 := mul_le_mul_of_nonneg_left hlo_q ht0
    linarith
  · have m1 := mul_le_mul_of_nonneg_left hhi_g h1t
    have m2 := mul_le_mul_of_nonneg_left hhi_q ht0
    linarith

theorem lineHeight_between {g q : EuclideanSpace ℝ (Fin 2)} {x lo hi : ℝ}
    (hgx : g 0 ≤ x) (hxq : x ≤ q 0) (hgq : g 0 < q 0)
    (hlo_g : lo ≤ g 1) (hlo_q : lo ≤ q 1) (hhi_g : g 1 ≤ hi) (hhi_q : q 1 ≤ hi) :
    lo ≤ lineHeight g q x ∧ lineHeight g q x ≤ hi := by
  have h := lineHeightLoc_between (r := 0) hgx hxq hgq (by simpa [yLoc_eq] using hlo_g)
    (by simpa [yLoc_eq] using hlo_q) (by simpa [yLoc_eq] using hhi_g)
    (by simpa [yLoc_eq] using hhi_q)
  simpa [lineHeightLoc_eq_yLoc, yLoc_eq] using h

theorem mem_region_of_mem_floor (C : XMonotoneChains) {p : ℝ × ℝ} (hp : p ∈ C.floor) :
    mkPlane p.1 p.2 ∈ C.region := by
  rw [C.mem_region_iff]; simp only [mkPlane_zero, mkPlane_one]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hx1 : C.xL ≤ C.floor[i].1 := by
    rw [XMonotoneChains.xL_eq, XMonotoneChains.leftPt_eq_floor_head, List.head_eq_getElem]
    exact sorted_x_le_of_le C.floor_sorted (by omega) hi (Nat.zero_le _)
  have hx2 : C.floor[i].1 ≤ C.xR := by
    rw [XMonotoneChains.xR_eq, XMonotoneChains.rightPt_eq_floor_getLast, List.getLast_eq_getElem]
    exact sorted_x_le_of_le C.floor_sorted hi (by omega) (by omega)
  have hfl : C.floorFun C.floor[i].1 = C.floor[i].2 := by
    rw [XMonotoneChains.floorFun_eq, evalPL_eq_evalPLField]
    exact evalPLField_mem C.floor_sorted (List.getElem_mem _)
  refine ⟨hx1, hx2, hfl.le, hfl ▸ C.floorFun_le_ceilFun hx1 hx2⟩

theorem mem_region_of_mem_ceil (C : XMonotoneChains) {p : ℝ × ℝ} (hp : p ∈ C.ceil) :
    mkPlane p.1 p.2 ∈ C.region := by
  rw [C.mem_region_iff]; simp only [mkPlane_zero, mkPlane_one]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hx1 : C.xL ≤ C.ceil[i].1 := by
    rw [XMonotoneChains.xL_eq, XMonotoneChains.leftPt_eq_ceil_head, List.head_eq_getElem]
    exact sorted_x_le_of_le C.ceil_sorted (by omega) hi (Nat.zero_le _)
  have hx2 : C.ceil[i].1 ≤ C.xR := by
    rw [XMonotoneChains.xR_eq, XMonotoneChains.rightPt_eq_ceil_getLast, List.getLast_eq_getElem]
    exact sorted_x_le_of_le C.ceil_sorted hi (by omega) (by omega)
  have hcl : C.ceilFun C.ceil[i].1 = C.ceil[i].2 := by
    rw [XMonotoneChains.ceilFun_eq, evalPL_eq_evalPLField]
    exact evalPLField_mem C.ceil_sorted (List.getElem_mem _)
  refine ⟨hx1, hx2, hcl ▸ C.floorFun_le_ceilFun hx1 hx2, hcl.symm.le⟩

theorem redRightPt_x_eq (n m : ℕ) :
    (qToR (redRightPtQ n m)).1 = xC3R n (m - 1) + 1000 := by
  simp [redRightPtQ_eq, qToR_eq, xC3R_val]

theorem redRightPt_x_pos {n m : ℕ} (hn : 1 ≤ n) :
    0 < (qToR (redRightPtQ n m)).1 := by
  rw [redRightPt_x_eq]
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC3 := xC3R_eq (n := n) (r := m - 1) hn
  have hPr0 : 0 ≤ (redPOf n (m - 1) : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
  nlinarith only [hC3, hPr0, h1]

theorem roundFloor_x_bounds {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ (roundFloorQ n ψ r).map qToR) :
    (redPOf n r : ℝ) ≤ p.1 ∧ p.1 ≤ xC3R n r :=
  (roundChain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2.2.1 p hp

theorem roundCeil_x_bounds {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ (roundCeilQ n ψ r).map qToR) :
    (redPOf n r : ℝ) ≤ p.1 ∧ p.1 ≤ xC3R n r :=
  (roundChain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2.2.2 p hp

theorem roundEndX_ge_xC3R {n m r : ℕ} (hn : 1 ≤ n) : xC3R n r + 1000 ≤ roundEndX n m r := by
  rw [roundEndX_eq]; split_ifs
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have := redPOf_succ_sub_xC3R (r := r) hn
    nlinarith only [h1, this]
  · exact le_rfl

/-- Any floor/ceil vertex strictly between `P_r` and `roundEndX n m r` belongs to round `r`. -/
theorem mem_round_chain_of_between {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {p : ℝ × ℝ}
    (hp1 : (redPOf n r : ℝ) < p.1) (hp2 : p.1 < roundEndX n ψ.length r) :
    (p ∈ (redChains n ψ hn hm).floor → p ∈ (roundFloorQ n ψ r).map qToR) ∧
    (p ∈ (redChains n ψ hn hm).ceil → p ∈ (roundCeilQ n ψ r).map qToR) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hPr0 : 0 ≤ (redPOf n r : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
  have hround_of_cases : ∀ (r' : ℕ), r' < ψ.length →
      ((redPOf n r' : ℝ) ≤ p.1 ∧ p.1 ≤ xC3R n r') → r' = r := by
    intro r' hr' ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : r' + 1 ≤ r := hlt
      have hsub := redPOf_succ_sub_xC3R (r := r') hn
      have hPr_mono : (redPOf n (r' + 1) : ℝ) ≤ (redPOf n r : ℝ) := by
        rw [redPOf_cast, redPOf_cast, redSPin_cast hn]
        have : ((r' + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle
        nlinarith only [this, h1]
      nlinarith only [hp1, hhi, hsub, hPr_mono, h1]
    · have hle : r + 1 ≤ r' := hgt
      have hr1 : r + 1 < ψ.length := by omega
      have hPr_mono : (redPOf n (r + 1) : ℝ) ≤ (redPOf n r' : ℝ) := by
        rw [redPOf_cast, redPOf_cast, redSPin_cast hn]
        have : ((r + 1 : ℕ) : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hle
        nlinarith only [this, h1]
      simp only [roundEndX_eq, hr1, ↓reduceIte] at hp2
      linarith only [hp2, hlo, hPr_mono]
  have hnot_right : p ≠ qToR (redRightPtQ n ψ.length) := by
    intro h; subst h
    rw [redRightPt_x_eq] at hp2
    simp only [roundEndX_eq] at hp2; split_ifs at hp2 with hlt
    · have hle : r + 1 ≤ ψ.length - 1 := by omega
      have hPr_mono : (redPOf n (r + 1) : ℝ) ≤ (redPOf n (ψ.length - 1) : ℝ) := by
        rw [redPOf_cast, redPOf_cast, redSPin_cast hn]
        have : ((r + 1 : ℕ) : ℝ) ≤ ((ψ.length - 1 : ℕ) : ℝ) := by exact_mod_cast hle
        nlinarith only [this, h1]
      have hxC := xC3R_eq (n := n) (r := ψ.length - 1) hn
      nlinarith only [hp2, hPr_mono, hxC, h1]
    · have hreq : r = ψ.length - 1 := by omega
      subst hreq; linarith only [hp2]
  constructor
  · intro hfl
    rw [redChains_floor] at hfl
    rcases mem_redFloor_cases hfl with rfl | ⟨k, hk, hmem⟩ | ⟨r', hr', hmem⟩ | rfl
    · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hp1
      have hX0 := redX0_cast n; nlinarith only [hp1, hPr0, hX0, h1]
    · have hb := (startFloor_pairwise_and_bounds hn hk).2 p hmem
      have hXk := redXOf_bounds hk
      have hη1 := redEta_le hn
      nlinarith only [hp1, hPr0, hb.2.1, hXk.1, hη1, h1]
    · have hb := roundFloor_x_bounds hn hmem
      have heq := hround_of_cases r' hr' hb
      subst heq; exact hmem
    · exact absurd rfl hnot_right
  · intro hcl
    rw [redChains_ceil] at hcl
    rcases mem_redCeil_cases hcl with rfl | ⟨k, hk, hmem⟩ | ⟨r', hr', hmem⟩ | rfl
    · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hp1
      have hX0 := redX0_cast n; nlinarith only [hp1, hPr0, hX0, h1]
    · have hb := (startCeil_pairwise_and_bounds hn hk).2 p hmem
      have hXk := redXOf_bounds hk
      have hη1 := redEta_le hn
      nlinarith only [hp1, hPr0, hb.2.1, hXk.1, hη1, h1]
    · have hb := roundCeil_x_bounds hn hmem
      have heq := hround_of_cases r' hr' hb
      subst heq; exact hmem
    · exact absurd rfl hnot_right

/-- Polarity-unified intra-round visibility test: if `P_r ≤ g 0 < q 0 ≤ roundEndX n m r`, it
suffices to check round-`r` main-chain vertices below and opposite-chain vertices above the ray in
round-`r` local vertical coordinates `yLoc r`. -/
theorem halfSees_of_round_loc {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {g q : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ (redChains n ψ hn hm).region) (hq : q ∈ (redChains n ψ hn hm).region)
    (hPr_g : (redPOf n r : ℝ) ≤ g 0) (hq_end : q 0 ≤ roundEndX n ψ.length r)
    (hgq : g 0 < q 0)
    (hmain : ∀ v ∈ (roundMainQ n ψ r).map qToR, g 0 < v.1 → v.1 < q 0 →
      yLoc r v.2 ≤ lineHeightLoc r g q v.1)
    (hopp : ∀ u ∈ (roundOppQ n ψ r).map qToR, g 0 < u.1 → u.1 < q 0 →
      lineHeightLoc r g q u.1 ≤ yLoc r u.2) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon g q := by
  rw [halfSees_iff_vertices (redChains n ψ hn hm) hg hq hgq]
  refine ⟨fun v hv hgv hvq ↦ ?_, fun u hu hgu huq ↦ ?_⟩
  · have hmem := (mem_round_chain_of_between hn hm hr (lt_of_le_of_lt hPr_g hgv)
      (lt_of_lt_of_le hvq hq_end)).1 hv
    by_cases hpar : r % 2 = 0
    · have hm' : v ∈ (roundMainQ n ψ r).map qToR := by simpa [roundFloorQ_eq, hpar] using hmem
      have h := hmain v hm' hgv hvq
      rw [lineHeightLoc_eq_yLoc] at h; simpa [yLoc_eq, hpar] using h
    · have ho' : v ∈ (roundOppQ n ψ r).map qToR := by simpa [roundFloorQ_eq, hpar] using hmem
      have h := hopp v ho' hgv hvq
      rw [lineHeightLoc_eq_yLoc] at h; simp only [yLoc_eq, hpar, ↓reduceIte] at h; linarith
  · have hmem := (mem_round_chain_of_between hn hm hr (lt_of_le_of_lt hPr_g hgu)
      (lt_of_lt_of_le huq hq_end)).2 hu
    by_cases hpar : r % 2 = 0
    · have ho' : u ∈ (roundOppQ n ψ r).map qToR := by simpa [roundCeilQ_eq, hpar] using hmem
      have h := hopp u ho' hgu huq
      rw [lineHeightLoc_eq_yLoc] at h; simpa [yLoc_eq, hpar] using h
    · have hm' : u ∈ (roundMainQ n ψ r).map qToR := by simpa [roundCeilQ_eq, hpar] using hmem
      have h := hmain u hm' hgu huq
      rw [lineHeightLoc_eq_yLoc] at h; simp only [yLoc_eq, hpar, ↓reduceIte] at h; linarith

/-- Local vertical bounds on any point `q ∈ (redChains n ψ hn hm).region` in round `r`. -/
theorem round_main_opp_eval_bounds {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region) :
    let mainCh := if r % 2 = 0 then (redChains n ψ hn hm).floor else (redChains n ψ hn hm).ceil
    let oppCh := if r % 2 = 0 then (redChains n ψ hn hm).ceil else (redChains n ψ hn hm).floor
    yLoc r (evalPL mainCh (q 0)) ≤ yLoc r (q 1) ∧
      yLoc r (q 1) ≤ yLoc r (evalPL oppCh (q 0)) := by
  have hgb := (redChains n ψ hn hm).mem_region_iff.mp hq
  rw [XMonotoneChains.floorFun_eq, XMonotoneChains.ceilFun_eq] at hgb
  by_cases hpar : r % 2 = 0
  · simp only [hpar, ↓reduceIte, yLoc_eq]; exact ⟨hgb.2.2.1, hgb.2.2.2⟩
  · simp only [hpar, ↓reduceIte, yLoc_eq]; exact ⟨by linarith [hgb.2.2.2], by linarith [hgb.2.2.1]⟩

/-! ### Real-Valued Gadget Coordinates and Satisfying Guard Set -/

/-- Starting-zone ceiling height `hF(k) = H * X_k / (X_k - 600 n)`. -/
@[expose] noncomputable def startHF (n k : ℕ) : ℝ :=
  (redH n : ℝ) * (redXOf n k : ℝ) / ((redXOf n k : ℝ) - 600 * (n : ℝ))

theorem startHF_eq (n k : ℕ) :
    startHF n k = (redH n : ℝ) * (redXOf n k : ℝ) / ((redXOf n k : ℝ) - 600 * (n : ℝ)) := rfl

/-- Leftmost polygon-corner guard `gL = (-X₀ - 1000, -H)`. -/
@[expose] noncomputable def redGuardL (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (-(redX0 n : ℝ) - 1000) (-(redH n : ℝ))

theorem redGuardL_eq (n : ℕ) :
    redGuardL n = mkPlane (-(redX0 n : ℝ) - 1000) (-(redH n : ℝ)) := rfl

/-- Starting-zone guard for variable `k < n` under truth assignment `σ`. -/
@[expose] noncomputable def redGuardStart (n : ℕ) (σ : ℕ → Bool) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  mkPlane (-(redXOf n k : ℝ)) (if σ k = true then (redH n : ℝ) else startHF n k)

theorem redGuardStart_eq (n : ℕ) (σ : ℕ → Bool) (k : ℕ) :
    redGuardStart n σ k =
      mkPlane (-(redXOf n k : ℝ)) (if σ k = true then (redH n : ℝ) else startHF n k) := rfl

/-- Round-`r` anchor guard `A_r = (P_r, yLoc r yAnc)`. -/
@[expose] noncomputable def redGuardAnc (n r : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (redPOf n r : ℝ) (yLoc r (yAncR n))

theorem redGuardAnc_eq (n r : ℕ) :
    redGuardAnc n r = mkPlane (redPOf n r : ℝ) (yLoc r (yAncR n)) := rfl

/-- First variable-gadget guard `g₁(r, k)` under truth assignment `σ`. -/
@[expose] noncomputable def redGuard1 (n : ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool) (r k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  if σ (redVarAt n r k) = true then
    mkPlane (gadBx n r k) (yLoc r (gadYT n ψ r k))
  else
    mkPlane (gadBx n r k + 1) (yLoc r (gadYv1 n k))

theorem redGuard1_eq (n : ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool) (r k : ℕ) :
    redGuard1 n ψ σ r k =
      if σ (redVarAt n r k) = true then mkPlane (gadBx n r k) (yLoc r (gadYT n ψ r k))
      else mkPlane (gadBx n r k + 1) (yLoc r (gadYv1 n k)) := rfl

/-- Second variable-gadget guard `g₂(r, k)` under truth assignment `σ`. -/
@[expose] noncomputable def redGuard2 (n : ℕ) (σ : ℕ → Bool) (r k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  if σ (redVarAt n r k) = true then
    mkPlane (gadBx n r k + 600 * (n : ℝ) - 1) (yLoc r (gadYv11 n k))
  else
    mkPlane (gadBx n r k + 600 * (n : ℝ)) (yLoc r (gadYF n k))

theorem redGuard2_eq (n : ℕ) (σ : ℕ → Bool) (r k : ℕ) :
    redGuard2 n σ r k =
      if σ (redVarAt n r k) = true then
        mkPlane (gadBx n r k + 600 * (n : ℝ) - 1) (yLoc r (gadYv11 n k))
      else mkPlane (gadBx n r k + 600 * (n : ℝ)) (yLoc r (gadYF n k)) := rfl

/-- The high-elevation guard in gadget `(r, k)` (`g₁` when `true`, `g₂` when `false`). -/
@[expose] noncomputable def redGuardHigh (n : ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool) (r k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  if σ (redVarAt n r k) = true then redGuard1 n ψ σ r k else redGuard2 n σ r k

theorem redGuardHigh_eq (n : ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool) (r k : ℕ) :
    redGuardHigh n ψ σ r k =
      if σ (redVarAt n r k) = true then redGuard1 n ψ σ r k else redGuard2 n σ r k := rfl

/-- The source guard feeding gadget `(r, k)` from the preceding round (or start zone). -/
@[expose] noncomputable def redGuardSrc (n : ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool) (r k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  if r = 0 then redGuardStart n σ (redVarAt n 0 k)
  else redGuardHigh n ψ σ (r - 1) (n - 1 - k)

/-- Full finite guard set for a satisfying truth assignment `σ`, of size at most
`redBudget n ψ.length = n * (1 + 2 * m) + m + 1`. -/
noncomputable def satGuards (n : ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  {redGuardL n} ∪
  (Finset.range n).image (redGuardStart n σ) ∪
  (Finset.range ψ.length).image (redGuardAnc n) ∪
  (Finset.range ψ.length ×ˢ Finset.range n).image (fun rk ↦ redGuard1 n ψ σ rk.1 rk.2) ∪
  (Finset.range ψ.length ×ˢ Finset.range n).image (fun rk ↦ redGuard2 n σ rk.1 rk.2)

theorem redGuardL_mem_satGuards (n : ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool) :
    redGuardL n ∈ satGuards n ψ σ := by
  simp [satGuards]

theorem redGuardStart_mem_satGuards {n k : ℕ} (ψ : CNF ℕ) (σ : ℕ → Bool) (hk : k < n) :
    redGuardStart n σ k ∈ satGuards n ψ σ := by
  simp only [satGuards, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  left; left; left; right; exact ⟨k, hk, rfl⟩

theorem redGuardAnc_mem_satGuards {n r : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool) (hr : r < ψ.length) :
    redGuardAnc n r ∈ satGuards n ψ σ := by
  simp only [satGuards, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  left; left; right; exact ⟨r, hr, rfl⟩

theorem redGuard1_mem_satGuards {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hr : r < ψ.length) (hk : k < n) :
    redGuard1 n ψ σ r k ∈ satGuards n ψ σ := by
  simp only [satGuards, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  left; right; exact ⟨(r, k), ⟨hr, hk⟩, rfl⟩

theorem redGuard2_mem_satGuards {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hr : r < ψ.length) (hk : k < n) :
    redGuard2 n σ r k ∈ satGuards n ψ σ := by
  simp only [satGuards, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  right; exact ⟨(r, k), ⟨hr, hk⟩, rfl⟩

theorem redGuardHigh_mem_satGuards {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hr : r < ψ.length) (hk : k < n) :
    redGuardHigh n ψ σ r k ∈ satGuards n ψ σ := by
  dsimp only [redGuardHigh]; split_ifs
  · exact redGuard1_mem_satGuards σ hr hk
  · exact redGuard2_mem_satGuards σ hr hk

theorem redGuardSrc_mem_satGuards {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hr : r < ψ.length) (hk : k < n) :
    redGuardSrc n ψ σ r k ∈ satGuards n ψ σ := by
  dsimp only [redGuardSrc]; split_ifs with h0
  · exact redGuardStart_mem_satGuards ψ σ (redVarAt_lt hk)
  · exact redGuardHigh_mem_satGuards σ (by omega) (by omega)

theorem satGuards_card_le (n : ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool) :
    (satGuards n ψ σ).card ≤ redBudget n ψ.length := by
  simp only [satGuards, redBudget_eq]
  have h1 := Finset.card_union_le
    ({redGuardL n} ∪ (Finset.range n).image (redGuardStart n σ) ∪
      (Finset.range ψ.length).image (redGuardAnc n) ∪
      (Finset.range ψ.length ×ˢ Finset.range n).image (fun rk ↦ redGuard1 n ψ σ rk.1 rk.2))
    ((Finset.range ψ.length ×ˢ Finset.range n).image (fun rk ↦ redGuard2 n σ rk.1 rk.2))
  have h2 := Finset.card_union_le
    ({redGuardL n} ∪ (Finset.range n).image (redGuardStart n σ) ∪
      (Finset.range ψ.length).image (redGuardAnc n))
    ((Finset.range ψ.length ×ˢ Finset.range n).image (fun rk ↦ redGuard1 n ψ σ rk.1 rk.2))
  have h3 := Finset.card_union_le
    ({redGuardL n} ∪ (Finset.range n).image (redGuardStart n σ))
    ((Finset.range ψ.length).image (redGuardAnc n))
  have h4 := Finset.card_union_le
    ({redGuardL n} : Finset (EuclideanSpace ℝ (Fin 2)))
    ((Finset.range n).image (redGuardStart n σ))
  have hc1 : ((Finset.range n).image (redGuardStart n σ)).card ≤ n :=
    Finset.card_image_le.trans (by simp)
  have hc2 : ((Finset.range ψ.length).image (redGuardAnc n)).card ≤ ψ.length :=
    Finset.card_image_le.trans (by simp)
  have hc3 : ((Finset.range ψ.length ×ˢ Finset.range n).image
      (fun rk ↦ redGuard1 n ψ σ rk.1 rk.2)).card ≤ ψ.length * n :=
    Finset.card_image_le.trans (by simp)
  have hc4 : ((Finset.range ψ.length ×ˢ Finset.range n).image
      (fun rk ↦ redGuard2 n σ rk.1 rk.2)).card ≤ ψ.length * n :=
    Finset.card_image_le.trans (by simp)
  have hc0 : ({redGuardL n} : Finset (EuclideanSpace ℝ (Fin 2))).card = 1 := Finset.card_singleton _
  have hmul : n * (1 + 2 * ψ.length) = n + ψ.length * n + ψ.length * n := by ring
  omega

/-! ### Vertex-Membership Helpers and Guard Region Membership -/

theorem mem_roundMain_of_gadgetMain {n r k : ℕ} {ψ : CNF ℕ} (hk : k < n) {p : ℚ × ℚ}
    (hp : p ∈ gadgetMainQ n ψ r k) :
    qToR p ∈ (roundMainQ n ψ r).map qToR := by
  apply List.mem_map_of_mem
  simp only [roundMainQ_eq]
  rw [List.mem_append]; left; rw [List.mem_append]; right
  rw [List.mem_flatMap]; exact ⟨k, List.mem_range.mpr hk, hp⟩

theorem mem_roundOpp_of_gadgetOpp {n r k : ℕ} {ψ : CNF ℕ} (hk : k < n) {p : ℚ × ℚ}
    (hp : p ∈ gadgetOppQ n ψ r k) :
    qToR p ∈ (roundOppQ n ψ r).map qToR := by
  apply List.mem_map_of_mem
  simp only [roundOppQ_eq]
  rw [List.mem_append]; right
  rw [List.mem_flatMap]; exact ⟨k, List.mem_range.mpr hk, hp⟩

theorem mem_roundMain_in_gadget {n r : ℕ} {ψ : CNF ℕ}
    {v : ℝ × ℝ} (hv : v ∈ (roundMainQ n ψ r).map qToR) :
    v ∈ (anchorMainQ n r).map qToR ∨
      (∃ j < n, v ∈ (gadgetMainQ n ψ r j).map qToR) ∨
      v = (xC3R n r, yLoc r (-(redH n : ℝ))) := by
  rw [List.mem_map] at hv; rcases hv with ⟨q, hq, rfl⟩
  simp only [roundMainQ_eq] at hq
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton] at hq
  rcases hq with (hanc | ⟨j, hj, hmem⟩) | rfl
  · exact Or.inl (List.mem_map_of_mem hanc)
  · exact Or.inr (Or.inl ⟨j, hj, List.mem_map_of_mem hmem⟩)
  · exact Or.inr (Or.inr (by simp [clauseMainQ_eq, qToR_redPtQ, xC3R_val]))

theorem mem_roundOpp_in_gadget {n r : ℕ} {ψ : CNF ℕ}
    {u : ℝ × ℝ} (hu : u ∈ (roundOppQ n ψ r).map qToR) :
    u ∈ (anchorOppQ n r).map qToR ∨ ∃ j < n, u ∈ (gadgetOppQ n ψ r j).map qToR := by
  rw [List.mem_map] at hu; rcases hu with ⟨q, hq, rfl⟩
  simp only [roundOppQ_eq] at hq
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hq
  rcases hq with hanc | ⟨j, hj, hmem⟩
  · exact Or.inl (List.mem_map_of_mem hanc)
  · exact Or.inr ⟨j, hj, List.mem_map_of_mem hmem⟩

theorem mem_region_of_mem_roundMain {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {p : ℝ × ℝ} (hp : p ∈ (roundMainQ n ψ r).map qToR) :
    mkPlane p.1 p.2 ∈ (redChains n ψ hn hm).region := by
  rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
  by_cases hpar : r % 2 = 0
  · refine mem_region_of_mem_floor (redChains n ψ hn hm) ?_
    rw [redChains_floor]; exact mem_redFloor_of_round hr (by simpa [roundFloorQ_eq, hpar] using hq)
  · refine mem_region_of_mem_ceil (redChains n ψ hn hm) ?_
    rw [redChains_ceil]; exact mem_redCeil_of_round hr (by simpa [roundCeilQ_eq, hpar] using hq)

theorem mem_region_of_mem_roundOpp {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {p : ℝ × ℝ} (hp : p ∈ (roundOppQ n ψ r).map qToR) :
    mkPlane p.1 p.2 ∈ (redChains n ψ hn hm).region := by
  rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
  by_cases hpar : r % 2 = 0
  · refine mem_region_of_mem_ceil (redChains n ψ hn hm) ?_
    rw [redChains_ceil]; exact mem_redCeil_of_round hr (by simpa [roundCeilQ_eq, hpar] using hq)
  · refine mem_region_of_mem_floor (redChains n ψ hn hm) ?_
    rw [redChains_floor]; exact mem_redFloor_of_round hr (by simpa [roundFloorQ_eq, hpar] using hq)

theorem startCeil_mem_bounds {n j : ℕ} (hn : 1 ≤ n) {u : ℝ × ℝ}
    (hu : u ∈ (startCeilQ n j).map qToR) :
    -(redXOf n j : ℝ) ≤ u.1 ∧ u.1 ≤ -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) ∧
      startHF n j ≤ u.2 ∧ u.2 ≤ startHF n j + 50 * (redH n : ℝ) * (redEta n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  rw [List.mem_map] at hu; rcases hu with ⟨u0, hu0, rfl⟩
  simp only [startCeilQ_eq] at hu0; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0
  rcases hu0 with rfl | rfl | rfl <;>
    simp only [qToR_eq, startHF, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
  · exact ⟨le_rfl, by linarith only [hη0], le_rfl, by nlinarith only [hH, hη0, h1]⟩
  · exact ⟨by linarith only [hη0], by linarith only [hη0], by nlinarith only [hH, hη0, h1], le_rfl⟩
  · exact ⟨by linarith only [hη0], le_rfl, le_rfl, by nlinarith only [hH, hη0, h1]⟩

theorem startCeil_mem_ceil {n k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hk : k < n) :
    (-(redXOf n k : ℝ), startHF n k) ∈ (redChains n ψ hn hm).ceil ∧
    (-(redXOf n k : ℝ) + (redEta n : ℝ),
      startHF n k + 50 * (redH n : ℝ) * (redEta n : ℝ)) ∈ (redChains n ψ hn hm).ceil ∧
    (-(redXOf n k : ℝ) + 2 * (redEta n : ℝ), startHF n k) ∈ (redChains n ψ hn hm).ceil := by
  have hmem : ∀ p ∈ startCeilQ n k, qToR p ∈ (redChains n ψ hn hm).ceil := by
    intro p hp; rw [redChains_ceil]; apply List.mem_map_of_mem
    simp only [redCeilQ_eq]
    rw [List.mem_append]; left; rw [List.mem_append]; left; rw [List.mem_append]; right
    rw [List.mem_flatMap]; exact ⟨k, List.mem_range.mpr hk, hp⟩
  refine ⟨?_, ?_, ?_⟩
  · convert hmem (-redXOf n k, redH n * redXOf n k / (redXOf n k - 600 * (n : ℚ)))
      (by simp [startCeilQ_eq]) using 1; simp [qToR_eq, startHF]
  · convert hmem (-redXOf n k + redEta n,
        redH n * redXOf n k / (redXOf n k - 600 * (n : ℚ)) + 50 * redH n * redEta n)
      (by simp [startCeilQ_eq]) using 1; simp [qToR_eq, startHF]
  · convert hmem (-redXOf n k + 2 * redEta n,
        redH n * redXOf n k / (redXOf n k - 600 * (n : ℚ)))
      (by simp [startCeilQ_eq]) using 1; simp [qToR_eq, startHF]

theorem startFloor_mem_floor {n k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hk : k < n) :
    (-(redXOf n k : ℝ) + 100, -(redH n : ℝ)) ∈ (redChains n ψ hn hm).floor ∧
    (-(redXOf n k : ℝ) + 100 + (redEta n : ℝ),
      -(redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (redEta n : ℝ)) ∈ (redChains n ψ hn hm).floor ∧
    (-(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ), -(redH n : ℝ)) ∈
      (redChains n ψ hn hm).floor := by
  have hmem : ∀ p ∈ startFloorQ n k, qToR p ∈ (redChains n ψ hn hm).floor := by
    intro p hp; rw [redChains_floor]; apply List.mem_map_of_mem
    simp only [redFloorQ_eq]
    rw [List.mem_append]; left; rw [List.mem_append]; left; rw [List.mem_append]; right
    rw [List.mem_flatMap]; exact ⟨k, List.mem_range.mpr hk, hp⟩
  refine ⟨?_, ?_, ?_⟩
  · convert hmem (-redXOf n k + 100, -redH n) (by simp [startFloorQ_eq]) using 1; simp [qToR_eq]
  · convert hmem (-redXOf n k + 100 + redEta n, -redH n - 2 * redH n / 100 * redEta n)
      (by simp [startFloorQ_eq]) using 1; simp [qToR_eq]
  · convert hmem (-redXOf n k + 100 + 2 * redEta n, -redH n)
      (by simp [startFloorQ_eq]) using 1; simp [qToR_eq]

theorem redGuardL_mem_region {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    redGuardL n ∈ (redChains n ψ hn hm).region := by
  have hmem : (-(redX0 n : ℝ) - 1000, -(redH n : ℝ)) ∈ (redChains n ψ hn hm).floor := by
    rw [redChains_floor]
    have h0 : redLeftPtQ n ∈ redFloorQ n ψ := by simp [redFloorQ_eq]
    convert List.mem_map_of_mem h0 using 1
    simp [redLeftPtQ_eq, qToR_eq]
  exact mem_region_of_mem_floor (redChains n ψ hn hm) hmem

theorem redGuardStart_mem_region {n k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hk : k < n) :
    redGuardStart n σ k ∈ (redChains n ψ hn hm).region := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hXk := redXOf_bounds hk
  have hceil_mem := (startCeil_mem_ceil (ψ := ψ) hn hm hk).1
  dsimp only [redGuardStart]; split_ifs
  · have hce := (redChains n ψ hn hm).mem_region_iff.mp
      (mem_region_of_mem_ceil (redChains n ψ hn hm) hceil_mem)
    simp only [mkPlane_zero, mkPlane_one] at hce
    have hcl_eq : (redChains n ψ hn hm).ceilFun (-(redXOf n k : ℝ)) = startHF n k := by
      rw [XMonotoneChains.ceilFun_eq, evalPL_eq_evalPLField]
      exact evalPLField_mem (redChains n ψ hn hm).ceil_sorted hceil_mem
    have hfl_le : (redChains n ψ hn hm).floorFun (-(redXOf n k : ℝ)) ≤ -(redH n : ℝ) := by
      have hL : (redChains n ψ hn hm).leftPt ∈ (redChains n ψ hn hm).floor := by
        rw [XMonotoneChains.leftPt_eq_floor_head]; exact List.head_mem _
      have hlast_st := (startFloor_mem_floor (ψ := ψ) hn hm hk).1
      refine evalPL_le_of_interval (redChains n ψ hn hm).floor_sorted hL hlast_st
        hce.1 (by linarith) fun v hv _ hv2 ↦ ?_
      rw [redChains_floor] at hv
      rcases mem_redFloor_cases hv with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
      · simp [redLeftPtQ_eq, qToR_eq]
      · exact (startFloor_pairwise_and_bounds hn hj).2 v hmem |>.2.2.2
      · have hb := roundFloor_x_bounds hn hmem
        have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
        nlinarith only [hv2, hb.1, hPr0, hXk.1, h1]
      · have hpos := redRightPt_x_pos (m := ψ.length) hn
        nlinarith only [hv2, hpos, hXk.1, h1]
    have hHF := startHF_bounds hn hk; dsimp only at hHF
    rw [(redChains n ψ hn hm).mem_region_iff]; simp only [mkPlane_zero, mkPlane_one]
    refine ⟨hce.1, hce.2.1, ?_, ?_⟩
    · nlinarith only [hfl_le, hH, h1]
    · rw [hcl_eq]; dsimp only [startHF]; linarith only [hHF.1, h1]
  · exact mem_region_of_mem_ceil (redChains n ψ hn hm) hceil_mem

theorem redGuardAnc_mem_region {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) :
    redGuardAnc n r ∈ (redChains n ψ hn hm).region := by
  have hp : ((redPOf n r : ℝ), yLoc r (yAncR n)) ∈ (roundMainQ n ψ r).map qToR := by
    have h0 : redPtQ r (redPOf n r) (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ)) ∈
        roundMainQ n ψ r := by simp [roundMainQ_eq, anchorMainQ_eq]
    convert List.mem_map_of_mem h0 using 1
    simp only [qToR_redPtQ, yAncR_val, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast]
    exact Prod.ext rfl (congrArg (yLoc r) (by ring))
  exact mem_region_of_mem_roundMain hn hm hr hp

theorem redGuard1_mem_region {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n) :
    redGuard1 n ψ σ r k ∈ (redChains n ψ hn hm).region := by
  dsimp only [redGuard1]; split_ifs
  · have hp : (gadBx n r k, yLoc r (gadYT n ψ r k)) ∈ (roundMainQ n ψ r).map qToR := by
      have h0 := mem_roundMain_of_gadgetMain (n := n) (ψ := ψ) (r := r) hk
        (by simp [gadgetMainQ_eq] : redPtQ r (redPOf n r + redXOf n (n - 1 - k) - 600 * (n : ℚ))
          (-redH n + redAlpha n * ((n - k : ℕ) : ℚ) * ((n - k : ℕ) : ℚ) +
            if redLitInClause ψ r (redVarAt n r k) true = true then
              redAlpha n * ((n - k : ℕ) : ℚ) / 2 else 0) ∈ gadgetMainQ n ψ r k)
      convert h0 using 1
      have hdt : ((if redLitInClause ψ r (redVarAt n r k) true = true then
          redAlpha n * ((n - k : ℕ) : ℚ) / 2 else 0 : ℚ) : ℝ) = gadDT n ψ r k := by
        simp only [gadDT_eq]; split_ifs <;> simp
      simp only [qToR_redPtQ, gadBx_val, gadYT_eq, gadBy0_eq, Rat.cast_add, Rat.cast_sub,
        Rat.cast_neg,
        Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hdt]
      exact Prod.ext rfl (congrArg (yLoc r) (by ring))
    exact mem_region_of_mem_roundMain hn hm hr hp
  · have hp : (gadBx n r k + 1, yLoc r (gadYv1 n k)) ∈ (roundOppQ n ψ r).map qToR := by
      have h0 := mem_roundOpp_of_gadgetOpp (n := n) (ψ := ψ) (r := r) hk
        (by simp [gadgetOppQ_eq] : redPtQ r (redPOf n r + redXOf n (n - 1 - k) - 600 * (n : ℚ) + 1)
          (-redH n + redAlpha n * ((n - k : ℕ) : ℚ) * ((n - k : ℕ) : ℚ) +
            6000 * (n : ℚ) * (n : ℚ)) ∈ gadgetOppQ n ψ r k)
      convert h0 using 1
      simp only [qToR_redPtQ, gadBx_val, gadYv1_eq, gadBy0_eq, Rat.cast_add, Rat.cast_sub,
        Rat.cast_neg,
        Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
      exact Prod.ext rfl (congrArg (yLoc r) (by ring))
    exact mem_region_of_mem_roundOpp hn hm hr hp

theorem redGuard2_mem_region {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n) :
    redGuard2 n σ r k ∈ (redChains n ψ hn hm).region := by
  dsimp only [redGuard2]; split_ifs
  · have hp : (gadBx n r k + 600 * (n : ℝ) - 1, yLoc r (gadYv11 n k)) ∈
        (roundMainQ n ψ r).map qToR := by
      have h0 := mem_roundMain_of_gadgetMain (n := n) (ψ := ψ) (r := r) hk
        (by simp [gadgetMainQ_eq] :
          redPtQ r (redPOf n r + redXOf n (n - 1 - k) - 600 * (n : ℚ) + 600 * (n : ℚ) - 1)
            (-redH n + redAlpha n * ((n - k : ℕ) : ℚ) * ((n - k : ℕ) : ℚ) - 500 * (n : ℚ)) ∈
            gadgetMainQ n ψ r k)
      convert h0 using 1
      simp only [qToR_redPtQ, gadBx_val, gadYv11_eq, gadBy0_eq, Rat.cast_add, Rat.cast_sub,
        Rat.cast_neg,
        Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
      exact Prod.ext rfl (congrArg (yLoc r) (by ring))
    exact mem_region_of_mem_roundMain hn hm hr hp
  · have hp : (gadBx n r k + 600 * (n : ℝ), yLoc r (gadYF n k)) ∈ (roundMainQ n ψ r).map qToR := by
      have h0 := mem_roundMain_of_gadgetMain (n := n) (ψ := ψ) (r := r) hk
        (by simp [gadgetMainQ_eq] :
          redPtQ r (redPOf n r + redXOf n (n - 1 - k) - 600 * (n : ℚ) + 600 * (n : ℚ))
            (-redH n + redAlpha n * ((n - k : ℕ) : ℚ) * ((n - k : ℕ) : ℚ)) ∈
            gadgetMainQ n ψ r k)
      convert h0 using 1
      simp only [qToR_redPtQ, gadBx_val, gadYF_eq, gadBy0_eq, Rat.cast_add, Rat.cast_sub,
        Rat.cast_neg,
        Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      exact Prod.ext rfl (congrArg (yLoc r) (by ring))
    exact mem_region_of_mem_roundMain hn hm hr hp

theorem redGuardHigh_mem_region {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n) :
    redGuardHigh n ψ σ r k ∈ (redChains n ψ hn hm).region := by
  dsimp only [redGuardHigh]; split_ifs
  · exact redGuard1_mem_region σ hn hm hr hk
  · exact redGuard2_mem_region σ hn hm hr hk

theorem redGuardSrc_mem_region {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n) :
    redGuardSrc n ψ σ r k ∈ (redChains n ψ hn hm).region := by
  dsimp only [redGuardSrc]; split_ifs
  · exact redGuardStart_mem_region σ hn hm (redVarAt_lt hk)
  · exact redGuardHigh_mem_region σ hn hm (by omega) (by omega)

theorem satGuards_subset_region {n : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    ∀ g ∈ satGuards n ψ σ, g ∈ (redChains n ψ hn hm).region := by
  intro g hg
  simp only [satGuards, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_product, Finset.mem_range] at hg
  rcases hg with ((((rfl | ⟨k, hk, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨⟨r, k⟩, ⟨hr, hk⟩, rfl⟩) |
      ⟨⟨r, k⟩, ⟨hr, hk⟩, rfl⟩)
  · exact redGuardL_mem_region hn hm
  · exact redGuardStart_mem_region σ hn hm hk
  · exact redGuardAnc_mem_region hn hm hr
  · exact redGuard1_mem_region σ hn hm hr hk
  · exact redGuard2_mem_region σ hn hm hr hk

/-! ### Reusable Gadget Coordinate and Slope Bounds -/

theorem gadBy0_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    -(redH n : ℝ) < gadBy0 n k ∧ gadBy0 n k ≤ -(redH n : ℝ) + 1 / 100 := by
  have hα0 := redAlpha_pos hn
  have hα2 := redAlpha_mul_sq hn
  have hnk1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - k)
  have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - k ≤ n)
  have hsq1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) ^ 2 := by nlinarith only [hnk1]
  have hsq2 : ((n - k : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hnk1, hnk_le]
  simp only [gadBy0_eq]
  constructor
  · have := mul_pos hα0 (lt_of_lt_of_le zero_lt_one hsq1); linarith only [this]
  · have := mul_le_mul_of_nonneg_left hsq2 hα0.le; linarith only [this, hα2]

theorem gadDT_bounds {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hk : k < n) :
    0 ≤ gadDT n ψ r k ∧ gadDT n ψ r k ≤ 1 / 200 := by
  have hα0 := redAlpha_pos hn
  have hα2 := redAlpha_mul_sq hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - k ≤ n)
  have hnk0 : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [gadDT_eq]; split_ifs
  · refine ⟨by positivity, ?_⟩
    have hmul : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hnk_le, h1]
    have := mul_le_mul_of_nonneg_left hmul hα0.le
    linarith only [this, hα2]
  · exact ⟨le_rfl, by norm_num⟩

theorem gadYT_lt_gadBy0_prev {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hk0 : 1 ≤ k) (hk : k < n) :
    gadYT n ψ r k < gadBy0 n (k - 1) := by
  have hα0 := redAlpha_pos hn
  have hsub : ((n - (k - 1) : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by
    have : n - (k - 1) = (n - k) + 1 := by omega
    rw [this]; push_cast; ring
  have hnk1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - k)
  have hdt : gadDT n ψ r k ≤ (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) / 2 := by
    simp only [gadDT_eq]; split_ifs
    · exact le_rfl
    · positivity
  simp only [gadYT_eq, gadBy0_eq]
  rw [hsub]
  have hdiff : ((n - k : ℕ) : ℝ) ^ 2 + ((n - k : ℕ) : ℝ) / 2 < (((n - k : ℕ) : ℝ) + 1) ^ 2 := by
    nlinarith only [hnk1]
  have hmul := mul_lt_mul_of_pos_left hdiff hα0
  linarith only [hdt, hmul]

theorem gadYT_lt_yAncR {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hk : k < n) :
    gadYT n ψ r k < yAncR n := by
  have h1 := gadBy0_bounds hn hk
  have h2 := gadDT_bounds (ψ := ψ) (r := r) hn hk
  simp only [gadYT_eq]; rw [yAncR_eq hn]; linarith only [h1.2, h2.2]

theorem gadYv3_bounds {n k : ℕ} (hn : 1 ≤ n) :
    gadBy0 n k + 4000 * (n : ℝ) ^ 2 ≤ gadYv3 n k ∧
      gadYv3 n k ≤ gadBy0 n k + 4010 * (n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 600 * (n : ℝ) - 1 := by linarith only [h1]
  have hdiff : gadYv1 n k - gadYF n k = 6000 * (n : ℝ) ^ 2 := by
    simp only [gadYv1_eq, gadYF_eq]; ring
  simp only [gadYv3_eq]; rw [hdiff]
  have hlo : (2000 * (n : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2) * (600 * (n : ℝ) - 1) ≤
      6000 * (n : ℝ) ^ 2 * (200 * (n : ℝ) - 1) := by nlinarith only [h1]
  have hhi : 6000 * (n : ℝ) ^ 2 * (200 * (n : ℝ) - 1) ≤
      2000 * (n : ℝ) ^ 2 * (600 * (n : ℝ) - 1) := by nlinarith only [h1]
  have hf1 : 1990 * (n : ℝ) ^ 2 ≤
      6000 * (n : ℝ) ^ 2 / (600 * (n : ℝ) - 1) * (200 * (n : ℝ) - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith only [hlo]
  have hf2 : 6000 * (n : ℝ) ^ 2 / (600 * (n : ℝ) - 1) * (200 * (n : ℝ) - 1) ≤
      2000 * (n : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith only [hhi]
  simp only [gadYv1_eq]
  exact ⟨by linarith only [hf2], by linarith only [hf1]⟩

theorem gadYv4_bounds {n k : ℕ} (hn : 1 ≤ n) :
    gadBy0 n k + 3500 * (n : ℝ) ^ 2 ≤ gadYv4 n k ∧
      gadYv4 n k ≤ gadBy0 n k + 3500 * (n : ℝ) ^ 2 + 1 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ0 := redDeltaH_pos hn
  have hδ2 := redDeltaH_mul_sq hn
  have hδ_le : (redDeltaH n : ℝ) * (7 * (n : ℝ) + 1) ≤ 1 := by
    have hle : 7 * (n : ℝ) + 1 ≤ 8 * (n : ℝ) ^ 2 := by nlinarith only [h1]
    have hmul := mul_le_mul_of_nonneg_left hle hδ0.le
    linarith only [hmul, hδ2]
  simp only [gadYv4_eq, gadYv11_eq]
  have hexp : gadBy0 n k - 500 * (n : ℝ) + (500 * (n : ℝ) + (redDeltaH n : ℝ)) *
      (7 * (n : ℝ) + 1) =
      gadBy0 n k + 3500 * (n : ℝ) ^ 2 + (redDeltaH n : ℝ) * (7 * (n : ℝ) + 1) := by ring
  rw [hexp]
  exact ⟨by nlinarith only [hδ0, h1], by linarith only [hδ_le]⟩

/-- Every main-chain vertex in gadget `(r, k)` has local `y`-coordinate at most `gadYT`, and if
strictly right of `xF = bx + 600 n`, at most `gadYF`. -/
theorem gadgetMain_y_le {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hk : k < n)
    {v : ℝ × ℝ} (hv : v ∈ (gadgetMainQ n ψ r k).map qToR) :
    yLoc r v.2 ≤ gadYT n ψ r k ∧
      (gadBx n r k + 600 * (n : ℝ) < v.1 → yLoc r v.2 ≤ gadYF n k) ∧
      (gadBx n r k < v.1 → v.1 < gadBx n r k + 600 * (n : ℝ) - 1 → yLoc r v.2 ≤ gadYT n ψ r k) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hα0 := redAlpha_pos hn
  have hby := gadBy0_bounds hn hk
  have hdt := gadDT_bounds (ψ := ψ) (r := r) hn hk
  have hnk0 : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [List.mem_map] at hv; rcases hv with ⟨q, hq, rfl⟩
  simp only [gadgetMainQ_eq] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have hcast_dT : ((if redLitInClause ψ r (redVarAt n r k) true = true then
      redAlpha n * ((n - k : ℕ) : ℚ) / 2 else 0 : ℚ) : ℝ) = gadDT n ψ r k := by
    simp only [gadDT_eq]; split_ifs <;> simp
  have hsrc_ge : -(redH n : ℝ) + 1 / 50 < ((gadgetSrcQ n ψ r k).1.2 : ℝ) ∧
      -(redH n : ℝ) + 1 / 50 < ((gadgetSrcQ n ψ r k).2.2 : ℝ) ∧
      ((gadgetSrcQ n ψ r k).1.1 : ℝ) < gadBx n r k ∧
      ((gadgetSrcQ n ψ r k).2.1 : ℝ) < gadBx n r k := by
    by_cases hr0 : r = 0
    · simp only [gadgetSrcQ_eq, hr0, ↓reduceIte]
      have hXv := redXOf_bounds (redVarAt_lt (r := 0) hk)
      have hHF := startHF_bounds hn (redVarAt_lt (r := 0) hk); dsimp only at hHF
      have hbx := gadBx_eq (n := n) (r := 0) hk
      have hP0 : (redPOf n 0 : ℝ) = 0 := by simp [redPOf_cast]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      refine ⟨by nlinarith only [hH, h1], by nlinarith only [hHF.1, hH, h1],
        by nlinarith only [hbx, hP0, hXv.1, hk0, h1],
        by nlinarith only [hbx, hP0, hXv.1, hk0, h1]⟩
    · simp only [gadgetSrcQ_eq, hr0, ↓reduceIte]
      have hkp : n - 1 - k < n := by omega
      have hby' := gadBy0_bounds hn hkp
      have hdt' := gadDT_bounds (ψ := ψ) (r := r - 1) hn hkp
      have hbx' := gadBx_eq (n := n) (r := r - 1) hkp
      have hbx := gadBx_eq (n := n) (r := r) hk
      have hPr_diff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) = (redSPin n : ℝ) := by
        have hreq : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hreq]
        rw [redPOf_cast, redPOf_cast]; push_cast; ring
      have hSP := redSPin_cast hn
      have hkp_le : ((n - 1 - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 - k ≤ n)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hdtp : ((if redLitInClause ψ (r - 1) (redVarAt n r k) true = true then
          redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) / 2 else 0 : ℚ) : ℝ) ≤ 1 / 200 := by
        have hv_eq : redVarAt n r k = redVarAt n (r - 1) (n - 1 - k) :=
          (redVarAt_prev (by omega) hk).symm
        rw [hv_eq]
        have : ((if redLitInClause ψ (r - 1) (redVarAt n (r - 1) (n - 1 - k)) true = true then
            redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) / 2 else 0 : ℚ) : ℝ) =
            gadDT n ψ (r - 1) (n - 1 - k) := by simp only [gadDT_eq]; split_ifs <;> simp
        rw [this]; exact hdt'.2
      have hbyp : ((-redH n + redAlpha n * ((n - (n - 1 - k) : ℕ) : ℚ) *
          ((n - (n - 1 - k) : ℕ) : ℚ) : ℚ) : ℝ) = gadBy0 n (n - 1 - k) := by
        simp only [gadBy0_eq]; push_cast; ring
      have hbxp : ((redPOf n (r - 1) + redXOf n (n - 1 - (n - 1 - k)) - 600 * (n : ℚ) : ℚ) : ℝ) =
          gadBx n (r - 1) (n - 1 - k) := by simp only [gadBx_val]; push_cast; ring
      simp only [Rat.cast_neg, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
        hbyp, hbxp]
      refine ⟨by nlinarith only [hby'.2, hdtp, hH, h1],
        by nlinarith only [hby'.2, hH, h1],
        by nlinarith only [hbx', hbx, hPr_diff, hSP, hkp_le, hk0, h1],
        by nlinarith only [hbx', hbx, hPr_diff, hSP, hkp_le, hk0, h1]⟩
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast, hcast_dT]
    have heq : -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) +
        gadDT n ψ r k = gadYT n ψ r k := by simp only [gadYT_eq, gadBy0_eq]; ring
    have hx : (redPOf n r : ℝ) + (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) = gadBx n r k := rfl
    rw [heq]
    exact ⟨le_rfl, fun h ↦ by linarith only [h, hx, h1], fun _ _ ↦ le_rfl⟩
  · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, hcast_dT]
    have hyt : -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) +
        gadDT n ψ r k = gadYT n ψ r k := by simp only [gadYT_eq, gadBy0_eq]; ring
    have hbx_eq' : (redPOf n r : ℝ) + (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) = gadBx n r k :=
      rfl
    have hsD_nn : 0 ≤ (((gadgetSrcQ n ψ r k).2.2 : ℝ) - gadYT n ψ r k) /
        (gadBx n r k - ((gadgetSrcQ n ψ r k).2.1 : ℝ)) := by
      apply div_nonneg
      · simp only [gadYT_eq]; linarith only [hsrc_ge.2.1, hby.2, hdt.2]
      · linarith only [hsrc_ge.2.2.2]
    have hmul : 0 ≤ (((gadgetSrcQ n ψ r k).2.2 : ℝ) - gadYT n ψ r k) /
        (gadBx n r k - ((gadgetSrcQ n ψ r k).2.1 : ℝ)) * (redEta n : ℝ) :=
      mul_nonneg hsD_nn hη0.le
    rw [hyt, hbx_eq']
    have hη1 := redEta_le hn
    exact ⟨by linarith only [hmul], fun h ↦ by linarith only [h, hη1, h1],
      fun _ _ ↦ by linarith only [hmul]⟩
  · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
    have hy : -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) -
        500 * (n : ℝ) = gadBy0 n k - 500 * (n : ℝ) := by simp only [gadBy0_eq]; ring
    rw [hy]; simp only [gadYT_eq, gadYF_eq]
    exact ⟨by linarith only [hdt.1, h1], fun _ ↦ by linarith only [h1],
      fun _ _ ↦ by linarith only [hdt.1, h1]⟩
  · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
    have hy : -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) =
        gadBy0 n k := by simp only [gadBy0_eq]; ring
    have hden : ((redPOf n r : ℝ) + (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) +
          600 * (n : ℝ) - 1) -
        ((redPOf n r : ℝ) + (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) + 1) =
        600 * (n : ℝ) - 2 := by ring
    rw [hy, hden]
    have hsE_nn : 0 ≤ (gadBy0 n k + 6000 * (n : ℝ) * (n : ℝ) - (gadBy0 n k - 500 * (n : ℝ))) /
        (600 * (n : ℝ) - 2) * (redEta n : ℝ) :=
      mul_nonneg (div_nonneg (by nlinarith only [h1]) (by linarith only [h1])) hη0.le
    simp only [gadYT_eq, gadYF_eq]
    exact ⟨by linarith only [hdt.1, hsE_nn, h1], fun _ ↦ by linarith only [hsE_nn, h1],
      fun _ _ ↦ by linarith only [hdt.1, hsE_nn, h1]⟩
  · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast]
    have hy : -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) =
        gadYF n k := by simp only [gadYF_eq, gadBy0_eq]; ring
    rw [hy]; simp only [gadYT_eq, gadYF_eq]
    exact ⟨by linarith only [hdt.1], fun _ ↦ le_rfl, fun _ _ ↦ by linarith only [hdt.1]⟩
  · simp only [qToR_redPtQ, yLoc_yLoc, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    have hy : -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) =
        gadYF n k := by simp only [gadYF_eq, gadBy0_eq]; ring
    have hbx_eq' : (redPOf n r : ℝ) + (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) = gadBx n r k :=
      rfl
    rw [hy, hbx_eq']
    have hsF_nn : 0 ≤ (((gadgetSrcQ n ψ r k).1.2 : ℝ) - gadYF n k) /
        (gadBx n r k + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ)) * (redEta n : ℝ) :=
      mul_nonneg (div_nonneg (by simp only [gadYF_eq]; linarith only [hsrc_ge.1, hby.2])
        (by linarith only [hsrc_ge.2.2.1, h1])) hη0.le
    simp only [gadYT_eq, gadYF_eq] at hsF_nn ⊢
    exact ⟨by linarith only [hdt.1, hsF_nn], fun _ ↦ by linarith only [hsF_nn],
      fun _ _ ↦ by linarith only [hdt.1, hsF_nn]⟩
  · simp only [qToR_redPtQ, yLoc_yLoc]
    have hle : ((if redLitInClause ψ r (redVarAt n r k) false = true then
        -redH n + redAlpha n * ((n - k : ℕ) : ℚ) * ((n - k : ℕ) : ℚ) -
          redAlpha n * ((n - k : ℕ) : ℚ) / 100
      else -redH n + redAlpha n * ((n - k : ℕ) : ℚ) * ((n - k : ℕ) : ℚ) : ℚ) : ℝ) ≤
        gadYF n k := by
      split_ifs
      · simp only [gadYF_eq, gadBy0_eq]; push_cast
        have hnn : 0 ≤ (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) / 100 := by positivity
        linarith only [hnn]
      · simp only [gadYF_eq, gadBy0_eq]; push_cast; linarith
    simp only [gadYT_eq, gadYF_eq] at hle ⊢
    exact ⟨by linarith only [hle, hdt.1], fun _ ↦ hle, fun _ _ ↦ by linarith only [hle, hdt.1]⟩

/-- Monotonicity of `startHF n k`: increasing in `k < n`. -/
theorem startHF_mono {n i j : ℕ} (hn : 1 ≤ n) (hij : i ≤ j) (hj : j < n) :
    startHF n i ≤ startHF n j := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hXi := redXOf_bounds (by omega : i < n)
  have hXj := redXOf_bounds hj
  have hXle : (redXOf n j : ℝ) ≤ (redXOf n i : ℝ) := by
    rw [redXOf_cast, redXOf_cast]
    have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    nlinarith only [this, h1]
  have hd1 : 0 < (redXOf n i : ℝ) - 600 * (n : ℝ) := by nlinarith only [hXi.1, h1]
  have hd2 : 0 < (redXOf n j : ℝ) - 600 * (n : ℝ) := by nlinarith only [hXj.1, h1]
  dsimp only [startHF]
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff : (redH n : ℝ) * (redXOf n j : ℝ) * ((redXOf n i : ℝ) - 600 * (n : ℝ)) -
      (redH n : ℝ) * (redXOf n i : ℝ) * ((redXOf n j : ℝ) - 600 * (n : ℝ)) =
      (redH n : ℝ) * (600 * (n : ℝ)) * ((redXOf n i : ℝ) - (redXOf n j : ℝ)) := by ring
  have hnn : 0 ≤ (redH n : ℝ) * (600 * (n : ℝ)) * ((redXOf n i : ℝ) - (redXOf n j : ℝ)) :=
    mul_nonneg (by nlinarith only [hH, h1]) (sub_nonneg.mpr hXle)
  linarith only [hdiff, hnn]

/-! ### Reusable Slope and Pocket-Ray Helpers -/

theorem slope_le_of_step {xL yL x1 y1 x2 y2 x y : ℝ}
    (hx1 : xL < x1) (hx12 : x1 < x2) (h1x : x1 ≤ x)
    (hy_line : y ≤ y1 + (y2 - y1) * ((x - x1) / (x2 - x1)))
    (hm : (y2 - y1) / (x2 - x1) ≤ (y1 - yL) / (x1 - xL)) :
    (y - yL) / (x - xL) ≤ (y1 - yL) / (x1 - xL) := by
  have hd1 : 0 < x1 - xL := sub_pos.mpr hx1
  have hdx : 0 < x - xL := by linarith only [hx1, h1x]
  have hd12 : 0 < x2 - x1 := sub_pos.mpr hx12
  rw [div_le_div_iff₀ hdx hd1]
  have hm' : (y2 - y1) / (x2 - x1) * (x - x1) ≤ (y1 - yL) / (x1 - xL) * (x - x1) :=
    mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h1x)
  have hy' : y - yL ≤ (y1 - yL) + (y1 - yL) / (x1 - xL) * (x - x1) := by
    have : (y2 - y1) * ((x - x1) / (x2 - x1)) = (y2 - y1) / (x2 - x1) * (x - x1) := by ring
    linarith only [hy_line, hm', this]
  have hmul := mul_le_mul_of_nonneg_right hy' hd1.le
  have hsimp : ((y1 - yL) + (y1 - yL) / (x1 - xL) * (x - x1)) * (x1 - xL) =
      (y1 - yL) * (x - xL) := by field_simp [hd1.ne']; ring
  linarith only [hmul, hsimp]

theorem slope_ge_of_step {xL yL x1 y1 x2 y2 x y : ℝ}
    (hx1 : xL < x1) (hx12 : x1 < x2) (h1x : x1 ≤ x)
    (hy_line : y1 + (y2 - y1) * ((x - x1) / (x2 - x1)) ≤ y)
    (hm : (y1 - yL) / (x1 - xL) ≤ (y2 - y1) / (x2 - x1)) :
    (y1 - yL) / (x1 - xL) ≤ (y - yL) / (x - xL) := by
  have h := slope_le_of_step (xL := xL) (yL := -yL) (x1 := x1) (y1 := -y1)
    (x2 := x2) (y2 := -y2) (x := x) (y := -y) hx1 hx12 h1x
    (by
      have : -y1 + (-y2 - -y1) * ((x - x1) / (x2 - x1)) =
          -(y1 + (y2 - y1) * ((x - x1) / (x2 - x1))) := by ring
      linarith only [hy_line, this])
    (by
      have h1 : (-y2 - -y1) / (x2 - x1) = -((y2 - y1) / (x2 - x1)) := by ring
      have h2 : (-y1 - -yL) / (x1 - xL) = -((y1 - yL) / (x1 - xL)) := by ring
      linarith only [hm, h1, h2])
  have h1 : (-y - -yL) / (x - xL) = -((y - yL) / (x - xL)) := by ring
  have h2 : (-y1 - -yL) / (x1 - xL) = -((y1 - yL) / (x1 - xL)) := by ring
  linarith only [h, h1, h2]

/-- Opposite-chain pocket ray clearance helper. -/
theorem lineHeightLoc_pocket_opp {r : ℕ} {g q : EuclideanSpace ℝ (Fin 2)} {x₀ y₀ s η : ℝ}
    (hη : 0 < η) (hs : 0 ≤ s) (hg0 : g 0 < x₀) (hx1 : x₀ < q 0)
    (hg_below : yLoc r (g 1) ≤ y₀ - s * (x₀ - g 0))
    (hq_left : q 0 ≤ x₀ + η → yLoc r (q 1) ≤ y₀ + s * (q 0 - x₀))
    (hq_right : x₀ + η < q 0 → yLoc r (q 1) ≤ y₀ + s * η) :
    lineHeightLoc r g q x₀ ≤ y₀ ∧
      (x₀ + η < q 0 → lineHeightLoc r g q (x₀ + η) ≤ y₀ + s * η) := by
  have hgq : g 0 < q 0 := hg0.trans hx1
  have hden : 0 < q 0 - g 0 := sub_pos.mpr hgq
  have hq_all : yLoc r (q 1) ≤ y₀ + s * (q 0 - x₀) := by
    by_cases hmid : q 0 ≤ x₀ + η
    · exact hq_left hmid
    · push Not at hmid
      have h1 := hq_right hmid
      have h2 := mul_le_mul_of_nonneg_left (by linarith only [hmid] : η ≤ q 0 - x₀) hs
      linarith only [h1, h2]
  constructor
  · dsimp only [lineHeightLoc]
    set t := (x₀ - g 0) / (q 0 - g 0)
    have ht0 : 0 ≤ t := div_nonneg (sub_pos.mpr hg0).le hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith only [hx1])
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hconv : yLoc r (g 1) + (yLoc r (q 1) - yLoc r (g 1)) * t =
        (1 - t) * yLoc r (g 1) + t * yLoc r (q 1) := by ring
    rw [hconv]
    have hm1 := mul_le_mul_of_nonneg_left hg_below h1t
    have hm2 := mul_le_mul_of_nonneg_left hq_all ht0
    have hlin : (1 - t) * (y₀ - s * (x₀ - g 0)) + t * (y₀ + s * (q 0 - x₀)) = y₀ := by
      dsimp only [t]; field_simp [hden.ne']; ring
    linarith only [hm1, hm2, hlin]
  · intro hgt
    have hg_le : yLoc r (g 1) ≤ y₀ + s * η := by
      have : 0 ≤ s * (x₀ - g 0) := mul_nonneg hs (sub_pos.mpr hg0).le
      have : 0 ≤ s * η := mul_nonneg hs hη.le
      linarith only [hg_below, ‹0 ≤ s * (x₀ - g 0)›, ‹0 ≤ s * η›]
    have hq_le := hq_right hgt
    exact (lineHeightLoc_between (by linarith only [hg0, hη]) hgt.le hgq
      (min_le_left _ _) (min_le_right _ _) hg_le hq_le).2

/-- Main-chain pocket ray clearance helper (mirror of `lineHeightLoc_pocket_opp`). -/
theorem lineHeightLoc_pocket_main {r : ℕ} {g q : EuclideanSpace ℝ (Fin 2)} {x₀ y₀ s η : ℝ}
    (hη : 0 < η) (hg0 : g 0 < x₀) (hx1 : x₀ < q 0)
    (hg_above : y₀ + s * (x₀ - g 0) ≤ yLoc r (g 1))
    (hq_above : y₀ - s * (q 0 - x₀) ≤ yLoc r (q 1)) :
    y₀ ≤ lineHeightLoc r g q x₀ ∧
      (x₀ + η < q 0 → y₀ - s * η ≤ lineHeightLoc r g q (x₀ + η)) := by
  have hgq : g 0 < q 0 := hg0.trans hx1
  have hden : 0 < q 0 - g 0 := sub_pos.mpr hgq
  have hline_all : ∀ x : ℝ, g 0 ≤ x → x ≤ q 0 → y₀ - s * (x - x₀) ≤ lineHeightLoc r g q x := by
    intro x hxg hxq
    dsimp only [lineHeightLoc]
    set t := (x - g 0) / (q 0 - g 0)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxg) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith only [hxq])
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hconv : yLoc r (g 1) + (yLoc r (q 1) - yLoc r (g 1)) * t =
        (1 - t) * yLoc r (g 1) + t * yLoc r (q 1) := by ring
    rw [hconv]
    have hm1 := mul_le_mul_of_nonneg_left hg_above h1t
    have hm2 := mul_le_mul_of_nonneg_left hq_above ht0
    have hlin : (1 - t) * (y₀ + s * (x₀ - g 0)) + t * (y₀ - s * (q 0 - x₀)) =
        y₀ - s * (x - x₀) := by dsimp only [t]; field_simp [hden.ne']; ring
    linarith only [hm1, hm2, hlin]
  refine ⟨by have := hline_all x₀ hg0.le hx1.le; linarith only [this], fun hgt ↦ ?_⟩
  have h := hline_all (x₀ + η) (by linarith only [hg0, hη]) hgt.le
  have : x₀ + η - x₀ = η := by ring
  rw [this] at h; exact h

/-! ### Cross-Round Visibility Reduction -/

/-- Exact coordinate match between `redGuardSrc n ψ σ r k` and `gadgetSrcQ n ψ r k`. -/
theorem redGuardSrc_eq_gadgetSrcQ {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool) (hk : k < n) :
    (σ (redVarAt n r k) = true →
      redGuardSrc n ψ σ r k =
        mkPlane ((gadgetSrcQ n ψ r k).1.1 : ℝ) (yLoc r ((gadgetSrcQ n ψ r k).1.2 : ℝ))) ∧
    (σ (redVarAt n r k) = false →
      redGuardSrc n ψ σ r k =
        mkPlane ((gadgetSrcQ n ψ r k).2.1 : ℝ) (yLoc r ((gadgetSrcQ n ψ r k).2.2 : ℝ))) := by
  by_cases hr0 : r = 0
  · subst hr0
    constructor <;> intro hsig <;>
      simp [redGuardSrc, redGuardStart, gadgetSrcQ_eq, hsig, yLoc_eq, startHF]
  · have hreq : r = (r - 1) + 1 := by omega
    have hv_eq : redVarAt n (r - 1) (n - 1 - k) = redVarAt n r k := redVarAt_prev (by omega) hk
    constructor <;> intro hsig
    · simp only [redGuardSrc, hr0, ↓reduceIte, redGuardHigh, redGuard1, hv_eq, hsig, gadgetSrcQ_eq]
      apply congrArg₂ mkPlane
      · simp only [gadBx_val]; push_cast; ring
      · conv_rhs => rw [hreq, yLoc_succ]
        rw [← yLoc_neg]; congr 1
        simp only [gadYT_eq, gadDT_eq, gadBy0_eq]
        simp only [← hreq, hv_eq]
        split_ifs <;> push_cast <;> ring
    · simp only [redGuardSrc, hr0, ↓reduceIte, redGuardHigh, redGuard2, hv_eq, hsig,
        Bool.false_eq_true, gadgetSrcQ_eq]
      apply congrArg₂ mkPlane
      · simp only [gadBx_val]; push_cast; ring
      · conv_rhs => rw [hreq, yLoc_succ]
        rw [← yLoc_neg]; congr 1
        simp only [gadYF_eq, gadBy0_eq]
        push_cast; ring

/-- Cross-round visibility reduction for `redGuardSrc n ψ σ r k` seeing a target `q` in round `r`
with `gadBx n r 0 ≤ q 0 ≤ roundEndX n ψ.length r` and `yLoc r (q 1) ≤ yAncR n`: all vertices left
of `P_r` are automatically cleared, so it suffices to check vertices of round `r`. -/
theorem halfSees_of_cross_round_loc {n r k : ℕ} {ψ : CNF ℕ} (σ : ℕ → Bool)
    (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) (hr : r < ψ.length) (hk : k < n)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (redChains n ψ hn hm).region)
    (hq_lo : gadBx n r 0 ≤ q 0) (hq_hi : q 0 ≤ roundEndX n ψ.length r)
    (hq_y : yLoc r (q 1) ≤ yAncR n)
    (hmain : ∀ v ∈ (roundMainQ n ψ r).map qToR,
      v.1 < q 0 → yLoc r v.2 ≤ lineHeightLoc r (redGuardSrc n ψ σ r k) q v.1)
    (hopp : ∀ u ∈ (roundOppQ n ψ r).map qToR,
      u.1 < q 0 → lineHeightLoc r (redGuardSrc n ψ σ r k) q u.1 ≤ yLoc r u.2) :
    HalfSees (redChains n ψ hn hm).toSimplePolygon (redGuardSrc n ψ σ r k) q := by
  set g := redGuardSrc n ψ σ r k
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη1 := redEta_le hn
  have hyA := yAncR_eq hn
  have hg_reg : g ∈ (redChains n ψ hn hm).region := redGuardSrc_mem_region σ hn hm hr hk
  have hq_yb := mem_redChains_y_bounds hn hm hq
  have hq_yl_lo : -(redH n : ℝ) - 701 * (n : ℝ) ≤ yLoc r (q 1) := by
    simp only [yLoc_eq]; split_ifs <;> linarith only [hq_yb.1, hq_yb.2]
  have hbx0 := gadBx_eq (n := n) (r := r) (k := 0) (by omega)
  by_cases hr0 : r = 0
  · subst hr0
    set v0 := redVarAt n 0 k
    have hv0 : v0 < n := redVarAt_lt hk
    have hXv := redXOf_bounds hv0
    have hHF := startHF_bounds hn hv0; dsimp only at hHF
    have hg0 : g 0 = -(redXOf n v0 : ℝ) := by simp [g, redGuardSrc, redGuardStart, v0]
    have hg1_ge : (redH n : ℝ) ≤ g 1 := by
      simp only [g, redGuardSrc, ↓reduceIte, redGuardStart, mkPlane_one]
      split_ifs
      · exact le_rfl
      · dsimp only [startHF]; linarith only [hHF.1, h1]
    have hg1_le : g 1 ≤ startHF n v0 := by
      simp only [g, redGuardSrc, ↓reduceIte, redGuardStart, mkPlane_one]
      split_ifs
      · dsimp only [startHF]; linarith only [hHF.1, h1]
      · exact le_rfl
    have hgq : g 0 < q 0 := by
      have hP0 : (redPOf n 0 : ℝ) = 0 := by simp [redPOf_cast]
      nlinarith only [hg0, hXv.1, hq_lo, hbx0, hP0, h1]
    rw [halfSees_iff_vertices (redChains n ψ hn hm) hg_reg hq hgq]
    refine ⟨fun v hv hgv hvq ↦ ?_, fun u hu hgu huq ↦ ?_⟩
    · by_cases hv0x : v.1 < 0
      · rw [redChains_floor] at hv
        rcases mem_redFloor_cases hv with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
        · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hgv
          have hX0 := redX0_cast n; nlinarith only [hgv, hg0, hXv.2, hX0, h1]
        · have hb := (startFloor_pairwise_and_bounds hn hj).2 v hmem
          have hdx_num : v.1 - g 0 ≤ 20000 * (n : ℝ) ^ 2 := by linarith only [hv0x, hg0, hXv.2]
          have hdx_den : 36000 * (n : ℝ) ^ 2 ≤ q 0 - g 0 := by
            have hP0 : (redPOf n 0 : ℝ) = 0 := by simp [redPOf_cast]
            nlinarith only [hg0, hXv.1, hq_lo, hbx0, hP0, h1]
          have hdy : g 1 - q 1 ≤ 41401 * (n : ℝ) ^ 2 := by
            have : yLoc 0 (q 1) = q 1 := by simp [yLoc_eq]
            rw [this] at hq_yl_lo
            have hHF2 : startHF n v0 ≤ (redH n : ℝ) + 700 * (n : ℝ) := hHF.2
            nlinarith only [hg1_le, hHF2, hq_yl_lo, hH, h1]
          have hden_pos : 0 < q 0 - g 0 := sub_pos.mpr hgq
          have ht_le : (v.1 - g 0) / (q 0 - g 0) ≤ 20000 / 36000 := by
            rw [div_le_div_iff₀ hden_pos (by norm_num)]
            have h1' : (v.1 - g 0) * 36000 ≤ 20000 * (n : ℝ) ^ 2 * 36000 := by
              linarith only [hdx_num]
            have h2' : 20000 * (36000 * (n : ℝ) ^ 2) ≤ 20000 * (q 0 - g 0) := by
              linarith only [hdx_den]
            linarith only [h1', h2']
          have hdrop : (g 1 - q 1) * ((v.1 - g 0) / (q 0 - g 0)) ≤ 23500 * (n : ℝ) ^ 2 := by
            have hm1 := mul_le_mul hdy ht_le (div_nonneg (sub_nonneg.mpr hgv.le) hden_pos.le)
              (by positivity)
            nlinarith only [hm1, h1]
          simp only [lineHeight_eq]
          have : g 1 + (q 1 - g 1) * ((v.1 - g 0) / (q 0 - g 0)) =
              g 1 - (g 1 - q 1) * ((v.1 - g 0) / (q 0 - g 0)) := by ring
          rw [this]; nlinarith only [hb.2.2.2, hg1_ge, hdrop, hH, h1]
        · have hb := roundFloor_x_bounds hn hmem
          have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
          linarith only [hv0x, hb.1, hPr0]
        · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [hv0x, hpos]
      · push Not at hv0x
        have hmem : v ∈ (roundMainQ n ψ 0).map qToR := by
          by_cases hv0e : v.1 = 0
          · rw [redChains_floor] at hv
            rcases mem_redFloor_cases hv with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
            · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hv0e
              have hX0 := redX0_cast n; nlinarith only [hv0e, hX0, h1]
            · have hb := (startFloor_pairwise_and_bounds hn hj).2 v hmem
              have hXj := redXOf_bounds hj; nlinarith only [hv0e, hb.2.1, hXj.1, hη1, h1]
            · have hr'0 : r' = 0 := by
                by_contra hne
                have hb := roundFloor_x_bounds hn hmem
                have hPr : (redSPin n : ℝ) ≤ (redPOf n r' : ℝ) := by
                  rw [redPOf_cast, redSPin_cast hn]
                  have : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast (by omega : 1 ≤ r')
                  nlinarith only [this, h1]
                have hSP := redSPin_cast hn; nlinarith only [hv0e, hb.1, hPr, hSP, h1]
              subst hr'0; simpa [roundFloorQ_eq] using hmem
            · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [hv0e, hpos]
          · have hv_pos : (redPOf n 0 : ℝ) < v.1 := by
              rw [redPOf_cast]; simp only [CharP.cast_eq_zero, zero_mul]
              exact lt_of_le_of_ne hv0x (Ne.symm hv0e)
            have h0 := (mem_round_chain_of_between hn hm hr hv_pos (lt_of_lt_of_le hvq hq_hi)).1 hv
            simpa [roundFloorQ_eq] using h0
        have h := hmain v hmem hvq
        rw [lineHeightLoc_eq_yLoc] at h; simpa [yLoc_eq] using h
    · by_cases hu0x : u.1 < 0
      · rw [redChains_ceil] at hu
        rcases mem_redCeil_cases hu with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
        · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hgu
          have hX0 := redX0_cast n; nlinarith only [hgu, hg0, hXv.2, hX0, h1]
        · have hb := startCeil_mem_bounds hn hmem
          have hj_ge : v0 ≤ j := by
            by_contra hlt; push Not at hlt
            have hsep : -(redXOf n j : ℝ) + 2 * (redEta n : ℝ) < -(redXOf n v0 : ℝ) := by
              rw [redXOf_cast, redXOf_cast]
              have : (j : ℝ) + 1 ≤ (v0 : ℝ) := by exact_mod_cast hlt
              nlinarith only [this, hη1, h1]
            linarith only [hgu, hg0, hb.2.1, hsep]
          have hmono := startHF_mono hn hj_ge hj
          have hu_ge : g 1 ≤ u.2 := hg1_le.trans (hmono.trans hb.2.2.1)
          have hq_le : q 1 ≤ g 1 := by
            have : yLoc 0 (q 1) = q 1 := by simp [yLoc_eq]
            rw [this] at hq_y; nlinarith only [hq_y, hyA, hg1_ge, hH, h1]
          have hlin := (lineHeight_between hgu.le huq.le hgq hq_le le_rfl le_rfl hq_le).2
          linarith only [hlin, hu_ge]
        · have hb := roundCeil_x_bounds hn hmem
          have hPr0 : 0 ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
          linarith only [hu0x, hb.1, hPr0]
        · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [hu0x, hpos]
      · push Not at hu0x
        have hmem : u ∈ (roundOppQ n ψ 0).map qToR := by
          by_cases hu0e : u.1 = 0
          · rw [redChains_ceil] at hu
            rcases mem_redCeil_cases hu with rfl | ⟨j, hj, hmem⟩ | ⟨r', _, hmem⟩ | rfl
            · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hu0e
              have hX0 := redX0_cast n; nlinarith only [hu0e, hX0, h1]
            · have hb := (startCeil_pairwise_and_bounds hn hj).2 u hmem
              have hXj := redXOf_bounds hj; nlinarith only [hu0e, hb.2.1, hXj.1, hη1, h1]
            · have hr'0 : r' = 0 := by
                by_contra hne
                have hb := roundCeil_x_bounds hn hmem
                have hPr : (redSPin n : ℝ) ≤ (redPOf n r' : ℝ) := by
                  rw [redPOf_cast, redSPin_cast hn]
                  have : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast (by omega : 1 ≤ r')
                  nlinarith only [this, h1]
                have hSP := redSPin_cast hn; nlinarith only [hu0e, hb.1, hPr, hSP, h1]
              subst hr'0; simpa [roundCeilQ_eq] using hmem
            · have hpos := redRightPt_x_pos (m := ψ.length) hn; linarith only [hu0e, hpos]
          · have hu_pos : (redPOf n 0 : ℝ) < u.1 := by
              rw [redPOf_cast]; simp only [CharP.cast_eq_zero, zero_mul]
              exact lt_of_le_of_ne hu0x (Ne.symm hu0e)
            have h0 := (mem_round_chain_of_between hn hm hr hu_pos (lt_of_lt_of_le huq hq_hi)).2 hu
            simpa [roundCeilQ_eq] using h0
        have h := hopp u hmem huq
        rw [lineHeightLoc_eq_yLoc] at h; simpa [yLoc_eq] using h
  · have hr1 : 1 ≤ r := by omega
    set rp := r - 1
    set kp := n - 1 - k
    have hkp : kp < n := by omega
    have hreq : r = rp + 1 := by omega
    have hby' := gadBy0_bounds hn hkp
    have hdt' := gadDT_bounds (ψ := ψ) (r := rp) hn hkp
    have hbx' := gadBx_eq (n := n) (r := rp) hkp
    have hbx'_last := gadBx_eq (n := n) (r := rp) (k := n - 1) (by omega)
    have hSP := redSPin_cast hn
    have hPr_diff : (redPOf n r : ℝ) - (redPOf n rp : ℝ) = (redSPin n : ℝ) := by
      conv_lhs => rw [hreq]
      rw [redPOf_cast, redPOf_cast]; push_cast; ring
    have hg_eq : g = redGuardHigh n ψ σ rp kp := by simp [g, redGuardSrc, hr0, rp, kp]
    have hg_x_lo : gadBx n rp kp ≤ g 0 := by
      rw [hg_eq]; dsimp only [redGuardHigh, redGuard1, redGuard2]
      split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
    have hg_x_hi : g 0 ≤ gadBx n rp kp + 600 * (n : ℝ) := by
      rw [hg_eq]; dsimp only [redGuardHigh, redGuard1, redGuard2]
      split_ifs <;> (simp only [mkPlane_zero]; linarith only [h1])
    have hg_yl_ge : (redH n : ℝ) - 1 / 50 ≤ yLoc r (g 1) := by
      rw [hg_eq]; dsimp only [redGuardHigh, redGuard1, redGuard2]
      split_ifs <;>
        (simp only [mkPlane_one]; rw [hreq, yLoc_succ, yLoc_yLoc]
         simp only [gadYT_eq, gadYF_eq]; linarith only [hby'.2, hdt'.2])
    have hg_yl_le : yLoc r (g 1) ≤ (redH n : ℝ) := by
      rw [hg_eq]; dsimp only [redGuardHigh, redGuard1, redGuard2]
      split_ifs <;>
        (simp only [mkPlane_one]; rw [hreq, yLoc_succ, yLoc_yLoc]
         simp only [gadYT_eq, gadYF_eq]; linarith only [hby'.1, hdt'.1])
    have hkp_le : (kp : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkp
    have hkp0 : (0 : ℝ) ≤ (kp : ℝ) := Nat.cast_nonneg kp
    have hgq : g 0 < q 0 := by
      nlinarith only [hg_x_hi, hbx', hbx0, hq_lo, hPr_diff, hSP, hkp_le, h1]
    have hg_main_rp : ∀ v ∈ (roundMainQ n ψ rp).map qToR, g 0 < v.1 →
        yLoc r (g 1) ≤ yLoc r v.2 := by
      intro v hv hgv
      have hv_rp : yLoc rp v.2 ≤ yLoc rp (g 1) := by
        rcases mem_roundMain_in_gadget hv with hanc | ⟨j, hj, hmem⟩ | rfl
        · have hb := (anchorMain_pairwise_and_bounds (r := rp) hn).2 v hanc
          nlinarith only [hgv, hg_x_lo, hbx', hb.2.1, hkp0, hη1, h1]
        · have hb := (gadgetMain_pairwise_and_bounds hn hj).2 v hmem
          have hj_ge : kp ≤ j := by
            by_contra hlt; push Not at hlt
            have hbxj := gadBx_eq (n := n) (r := rp) hj
            have : (j : ℝ) + 1 ≤ (kp : ℝ) := by exact_mod_cast hlt
            nlinarith only [hgv, hg_x_lo, hbx', hbxj, hb.2.1, this, h1]
          have hgm := gadgetMain_y_le hn hj hmem
          rcases eq_or_lt_of_le hj_ge with rfl | hlt
          · rw [hg_eq]; dsimp only [redGuardHigh, redGuard1, redGuard2]
            split_ifs with hs
            · simp only [mkPlane_one, yLoc_yLoc]; exact hgm.1
            · simp only [mkPlane_one, yLoc_yLoc]
              rw [hg_eq] at hgv
              dsimp only [redGuardHigh, redGuard2] at hgv
              rw [ite_eq_right hs, ite_eq_right hs] at hgv
              simp only [mkPlane_zero] at hgv
              exact hgm.2.1 hgv
          · have hstep := gadYT_lt_gadBy0_prev (ψ := ψ) (r := rp) hn (by omega) hj
            have hmono : gadBy0 n (j - 1) ≤ gadBy0 n kp := by
              simp only [gadBy0_eq]
              have hα0 := redAlpha_pos hn
              have hsub : ((n - (j - 1) : ℕ) : ℝ) ≤ ((n - kp : ℕ) : ℝ) := by
                exact_mod_cast (by omega : n - (j - 1) ≤ n - kp)
              have hnn : (0 : ℝ) ≤ ((n - (j - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
              have hsq : ((n - (j - 1) : ℕ) : ℝ) ^ 2 ≤ ((n - kp : ℕ) : ℝ) ^ 2 := by
                nlinarith only [hsub, hnn]
              have := mul_le_mul_of_nonneg_left hsq hα0.le
              linarith only [this]
            have hg_ge_by0 : gadBy0 n kp ≤ yLoc rp (g 1) := by
              rw [hg_eq]; dsimp only [redGuardHigh, redGuard1, redGuard2]
              split_ifs <;> simp only [mkPlane_one, yLoc_yLoc, gadYT_eq, gadYF_eq]
              · linarith only [hdt'.1]
              · exact le_rfl
            linarith only [hgm.1, hstep, hmono, hg_ge_by0]
        · simp only [yLoc_yLoc]
          have hg_ge_by0 : gadBy0 n kp ≤ yLoc rp (g 1) := by
            rw [hg_eq]; dsimp only [redGuardHigh, redGuard1, redGuard2]
            split_ifs <;> simp only [mkPlane_one, yLoc_yLoc, gadYT_eq, gadYF_eq]
            · linarith only [hdt'.1]
            · exact le_rfl
          linarith only [hby'.1, hg_ge_by0]
      rw [hreq, yLoc_succ, yLoc_succ]; linarith only [hv_rp]
    have hg_opp_rp : ∀ u ∈ (roundOppQ n ψ rp).map qToR, g 0 < u.1 →
        yLoc r u.2 ≤ lineHeightLoc r g q u.1 := by
      intro u hu hgu
      have hb := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := rp) hn).2 u hu
      have hu_yl : yLoc r u.2 ≤ 17000 * (n : ℝ) ^ 2 := by
        rw [hreq, yLoc_succ]; linarith only [hb.2.2.1]
      have hdx_num : u.1 - g 0 ≤ 2000 * (n : ℝ) ^ 2 := by
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
        nlinarith only [hb.2.1, hg_x_lo, hbx'_last, hbx', hkp0, hsub, hη1, h1]
      have hdx_den : 36000 * (n : ℝ) ^ 2 ≤ q 0 - g 0 := by
        nlinarith only [hg_x_hi, hbx', hbx0, hq_lo, hPr_diff, hSP, hkp_le, h1]
      have hdy : yLoc r (g 1) - yLoc r (q 1) ≤ 40701 * (n : ℝ) ^ 2 := by
        nlinarith only [hg_yl_le, hq_yl_lo, hH, h1]
      have hden_pos : 0 < q 0 - g 0 := sub_pos.mpr hgq
      have ht_le : (u.1 - g 0) / (q 0 - g 0) ≤ 2000 / 36000 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]
        have h1' : (u.1 - g 0) * 36000 ≤ 2000 * (n : ℝ) ^ 2 * 36000 := by linarith only [hdx_num]
        have h2' : 2000 * (36000 * (n : ℝ) ^ 2) ≤ 2000 * (q 0 - g 0) := by linarith only [hdx_den]
        linarith only [h1', h2']
      have hdrop : (yLoc r (g 1) - yLoc r (q 1)) * ((u.1 - g 0) / (q 0 - g 0)) ≤
          2300 * (n : ℝ) ^ 2 := by
        have hm1 := mul_le_mul hdy ht_le (div_nonneg (sub_nonneg.mpr hgu.le) hden_pos.le)
          (by positivity)
        nlinarith only [hm1, h1]
      dsimp only [lineHeightLoc]
      have : yLoc r (g 1) + (yLoc r (q 1) - yLoc r (g 1)) * ((u.1 - g 0) / (q 0 - g 0)) =
          yLoc r (g 1) - (yLoc r (g 1) - yLoc r (q 1)) * ((u.1 - g 0) / (q 0 - g 0)) := by ring
      rw [this]; nlinarith only [hu_yl, hg_yl_ge, hdrop, hH, h1]
    have hmem_rp_or_r : ∀ p : ℝ × ℝ, g 0 < p.1 → p.1 < q 0 →
        (p ∈ (redChains n ψ hn hm).floor →
          p ∈ (roundFloorQ n ψ rp).map qToR ∨ p ∈ (roundFloorQ n ψ r).map qToR) ∧
        (p ∈ (redChains n ψ hn hm).ceil →
          p ∈ (roundCeilQ n ψ rp).map qToR ∨ p ∈ (roundCeilQ n ψ r).map qToR) := by
      intro p hp1 hp2
      have hPrp_lt : (redPOf n rp : ℝ) < p.1 := by
        have hbx_ge : (redPOf n rp : ℝ) ≤ gadBx n rp kp := by nlinarith only [hbx', hkp0, h1]
        linarith only [hp1, hg_x_lo, hbx_ge]
      by_cases hp_mid : p.1 < (redPOf n r : ℝ)
      · have hend : roundEndX n ψ.length rp = (redPOf n r : ℝ) := by
          simp only [roundEndX_eq]; rw [← hreq]; simp [hr]
        have h0 := mem_round_chain_of_between hn hm (r := rp) (by omega) hPrp_lt
          (hend.symm ▸ hp_mid)
        exact ⟨fun hf ↦ Or.inl (h0.1 hf), fun hc ↦ Or.inl (h0.2 hc)⟩
      · push Not at hp_mid
        by_cases hpeq : p.1 = (redPOf n r : ℝ)
        · have hr'_eq : ∀ r' < ψ.length, (redPOf n r' : ℝ) ≤ p.1 → p.1 ≤ xC3R n r' → r' = r := by
            intro r' hr' hlo hhi
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hsub := redPOf_succ_sub_xC3R (r := r') hn
              have hmono : (redPOf n (r' + 1) : ℝ) ≤ (redPOf n r : ℝ) := by
                rw [redPOf_cast, redPOf_cast, redSPin_cast hn]
                have : ((r' + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlt
                nlinarith only [this, h1]
              nlinarith only [hpeq, hhi, hsub, hmono, h1]
            · have hmono : (redPOf n (r + 1) : ℝ) ≤ (redPOf n r' : ℝ) := by
                rw [redPOf_cast, redPOf_cast, redSPin_cast hn]
                have : ((r + 1 : ℕ) : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hgt
                nlinarith only [this, h1]
              have hdiff : (redPOf n (r + 1) : ℝ) - (redPOf n r : ℝ) = (redSPin n : ℝ) := by
                rw [redPOf_cast, redPOf_cast]; push_cast; ring
              nlinarith only [hpeq, hlo, hmono, hdiff, hSP, h1]
          have hPr_pos : 0 < (redPOf n r : ℝ) := by
            rw [redPOf_cast, redSPin_cast hn]
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            nlinarith only [this, h1]
          have hnot_right : p ≠ qToR (redRightPtQ n ψ.length) := by
            intro h; subst h; rw [redRightPt_x_eq] at hpeq
            have hC3 := xC3R_eq (n := n) (r := ψ.length - 1) hn
            have hmono : (redPOf n r : ℝ) ≤ (redPOf n (ψ.length - 1) : ℝ) := by
              rw [redPOf_cast, redPOf_cast, redSPin_cast hn]
              have : (r : ℝ) ≤ ((ψ.length - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : r ≤ ψ.length - 1)
              nlinarith only [this, h1]
            nlinarith only [hpeq, hC3, hmono, h1]
          constructor
          · intro hf; rw [redChains_floor] at hf
            rcases mem_redFloor_cases hf with rfl | ⟨j, hj, hmem⟩ | ⟨r', hr', hmem⟩ | rfl
            · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hpeq
              have hX0 := redX0_cast n; nlinarith only [hpeq, hPr_pos, hX0, h1]
            · have hb := (startFloor_pairwise_and_bounds hn hj).2 p hmem
              have hXj := redXOf_bounds hj; nlinarith only [hpeq, hPr_pos, hb.2.1, hXj.1, hη1, h1]
            · have hb := roundFloor_x_bounds hn hmem
              have heq := hr'_eq r' hr' hb.1 hb.2; subst heq; exact Or.inr hmem
            · exact absurd rfl hnot_right
          · intro hc; rw [redChains_ceil] at hc
            rcases mem_redCeil_cases hc with rfl | ⟨j, hj, hmem⟩ | ⟨r', hr', hmem⟩ | rfl
            · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hpeq
              have hX0 := redX0_cast n; nlinarith only [hpeq, hPr_pos, hX0, h1]
            · have hb := (startCeil_pairwise_and_bounds hn hj).2 p hmem
              have hXj := redXOf_bounds hj; nlinarith only [hpeq, hPr_pos, hb.2.1, hXj.1, hη1, h1]
            · have hb := roundCeil_x_bounds hn hmem
              have heq := hr'_eq r' hr' hb.1 hb.2; subst heq; exact Or.inr hmem
            · exact absurd rfl hnot_right
        · have hp_gt : (redPOf n r : ℝ) < p.1 := lt_of_le_of_ne hp_mid (Ne.symm hpeq)
          have h0 := mem_round_chain_of_between hn hm hr hp_gt (lt_of_lt_of_le hp2 hq_hi)
          exact ⟨fun hf ↦ Or.inr (h0.1 hf), fun hc ↦ Or.inr (h0.2 hc)⟩
    have hq_le_g : yLoc r (q 1) ≤ yLoc r (g 1) := by nlinarith only [hq_y, hyA, hg_yl_ge, hH, h1]
    rw [halfSees_iff_vertices (redChains n ψ hn hm) hg_reg hq hgq]
    refine ⟨fun v hv hgv hvq ↦ ?_, fun u hu hgu huq ↦ ?_⟩
    · have hcase := (hmem_rp_or_r v hgv hvq).1 hv
      by_cases hpar : r % 2 = 0
      · have hrp_odd : rp % 2 ≠ 0 := by omega
        rcases hcase with hmem | hmem
        · have ho : v ∈ (roundOppQ n ψ rp).map qToR := by simpa [roundFloorQ_eq, hrp_odd] using hmem
          have h := hg_opp_rp v ho hgv
          rw [lineHeightLoc_eq_yLoc] at h; simpa [yLoc_eq, hpar] using h
        · have hm' : v ∈ (roundMainQ n ψ r).map qToR := by simpa [roundFloorQ_eq, hpar] using hmem
          have h := hmain v hm' hvq
          rw [lineHeightLoc_eq_yLoc] at h; simpa [yLoc_eq, hpar] using h
      · have hrp_even : rp % 2 = 0 := by omega
        rcases hcase with hmem | hmem
        · have hm' : v ∈ (roundMainQ n ψ rp).map qToR := by
            simpa [roundFloorQ_eq, hrp_even] using hmem
          have hv_ge := hg_main_rp v hm' hgv
          have hlin := (lineHeightLoc_between hgv.le hvq.le hgq hq_le_g le_rfl le_rfl hq_le_g).2
          have hle : lineHeightLoc r g q v.1 ≤ yLoc r v.2 := hlin.trans hv_ge
          rw [lineHeightLoc_eq_yLoc] at hle; simp only [yLoc_eq, hpar, ↓reduceIte] at hle; linarith
        · have ho' : v ∈ (roundOppQ n ψ r).map qToR := by simpa [roundFloorQ_eq, hpar] using hmem
          have h := hopp v ho' hvq
          rw [lineHeightLoc_eq_yLoc] at h; simp only [yLoc_eq, hpar, ↓reduceIte] at h; linarith
    · have hcase := (hmem_rp_or_r u hgu huq).2 hu
      by_cases hpar : r % 2 = 0
      · have hrp_odd : rp % 2 ≠ 0 := by omega
        rcases hcase with hmem | hmem
        · have hm' : u ∈ (roundMainQ n ψ rp).map qToR := by
            simpa [roundCeilQ_eq, hrp_odd] using hmem
          have hu_ge := hg_main_rp u hm' hgu
          have hlin := (lineHeightLoc_between hgu.le huq.le hgq hq_le_g le_rfl le_rfl hq_le_g).2
          have hle : lineHeightLoc r g q u.1 ≤ yLoc r u.2 := hlin.trans hu_ge
          rw [lineHeightLoc_eq_yLoc] at hle; simpa [yLoc_eq, hpar] using hle
        · have ho' : u ∈ (roundOppQ n ψ r).map qToR := by simpa [roundCeilQ_eq, hpar] using hmem
          have h := hopp u ho' huq
          rw [lineHeightLoc_eq_yLoc] at h; simpa [yLoc_eq, hpar] using h
      · have hrp_even : rp % 2 = 0 := by omega
        rcases hcase with hmem | hmem
        · have ho : u ∈ (roundOppQ n ψ rp).map qToR := by simpa [roundCeilQ_eq, hrp_even] using hmem
          have h := hg_opp_rp u ho hgu
          rw [lineHeightLoc_eq_yLoc] at h; simp only [yLoc_eq, hpar, ↓reduceIte] at h; linarith
        · have hm' : u ∈ (roundMainQ n ψ r).map qToR := by simpa [roundCeilQ_eq, hpar] using hmem
          have h := hmain u hm' huq
          rw [lineHeightLoc_eq_yLoc] at h; simp only [yLoc_eq, hpar, ↓reduceIte] at h; linarith

end Papers.arxiv_2204_13143
