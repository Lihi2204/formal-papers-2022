module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.CutDistortion

/-!
# Converse Realization of `V1`/`V2` Centroidal Codebooks from Straddling Roots

This module proves the converse realization theorems `exists_symmSplitEven_of_straddleRoot` and
`exists_symmSplitOdd_of_straddleRoot`: every root $c \in (0, 3/4)$ of `straddleQuad p D c = 0`
with admissible straddling boundary $u \le 1/2 \le v$ induces a genuine symmetric centroidal
codebook witnessing membership in `V1EvenSet`/`V2EvenSet` or `V1OddSet`/`V2OddSet` with exact
distortion `2 * straddleHalfCost p D u v`.

## Main declarations

- `exists_symmSplitEven_of_straddleRoot`: converse realization for even $n = 2N$ ($N \ge 2$).
- `exists_symmSplitOdd_of_straddleRoot`: converse realization for odd $n = 2N + 1$ ($N \ge 2$).

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4 (Propositions 4.1–4.3 and Definition 4.6, lines 720–872): converse construction of
    symmetric centroidal solutions realizing `V1(k, m)` and `V2(k, m)`.

## Formalization Notes

- For $p = 0$ (no points in $(0, 1/2]$ before the straddling cell) or $q = 0$ with $c \le 1/2$, no
  real straddling root exists (`no_straddleQuad_root_zero_left`, `straddleQuad_q0_neg_of_le_half`),
  so every real root $c \in (0, 3/4)$ produces admissible positive integers $(k, m)$ with
  $k \ge 1, m \ge 1$ (and $k \ge 2$ on the $V2$ branch).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

private lemma mem_mirror_iff {α : Finset ℝ}
    (hsym : IsSymmetricCodebook α) (x : ℝ) :
    x ∈ α ↔ 3 / 2 - x ∈ α := by
  have h_img : ∀ z ∈ α, 3 / 2 - z ∈ α := fun z hz ↦ by
    rw [← (isSymmetricCodebook_iff α).mp hsym]; exact Finset.mem_image_of_mem _ hz
  exact ⟨h_img x, fun hx ↦ by
    have h1 := h_img (3 / 2 - x) hx
    rwa [show (3 / 2 : ℝ) - (3 / 2 - x) = x by ring] at h1⟩

/-- Even-$n$ converse realization: any root `c ∈ (0, 3/4)` of `straddleQuad p (2 * q) c = 0`
(with $N \ge 2, p < N, q = N - 1 - p$, and $u \le 1/2 \le v$) satisfies $1 \le p$, realizes a
centroidal `IsSymmSplitEven` codebook achieving `2 * straddleHalfCost p (2 * q) u v`, and lies
in `V1EvenSet p (q + 1)` when $1/2 < c$ or `V2EvenSet (p + 1) q` (with $1 \le q$) when
$c \le 1/2$. -/
theorem exists_symmSplitEven_of_straddleRoot {N p : ℕ} (hN : 2 ≤ N) (hp : p < N) {c : ℝ}
    (hc0 : 0 < c) (hc34 : c < 3 / 4)
    (hu12 : 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ ((2 * (N - 1 - p) : ℕ) * c + 3 / 4) / ((2 * (N - 1 - p) : ℕ) + 1))
    (hq : straddleQuad p (2 * (N - 1 - p)) c = 0) :
    let q := N - 1 - p
    let D := 2 * q
    let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
    let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
    1 ≤ p ∧
    (1 / 2 < c → 2 * straddleHalfCost p D u v ∈ V1EvenSet p (q + 1)) ∧
    (c ≤ 1 / 2 → 1 ≤ q ∧ 2 * straddleHalfCost p D u v ∈ V2EvenSet (p + 1) q) := by
  intro q D u v
  have hp1 : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hD2 : 2 ≤ D := by dsimp only [D, q]; omega
    exact no_straddleQuad_root_zero_left hD2 c hq
  obtain ⟨hu_pos, huc, huv, hv34, hv_eq0, hv_lt, hcent_uv⟩ :=
    straddle_c_mem_bounds hp1 hc0 hc34 hu12 hv12 hq
  let y := mkStraddleCuts N p D u v
  have hy0 : y 0 = 0 := mkStraddleCuts_zero_eq hp1 u v
  have hy_last : y (Fin.last N) = 3 / 4 := mkStraddleCuts_last_even_eq hp u v
  have hy_sm : StrictMono y := mkStraddleCuts_strictMono hp1 hp hu_pos huv hv_eq0 hv_lt
    (fun hD0 ↦ by dsimp only [D, q] at hD0; omega)
  let cVec : Fin N → ℝ := fun j ↦ halfIntervalCentroid (y j.castSucc) (y j.succ)
  obtain ⟨hL_c, hM_c, hR_c, hy_mid⟩ :
      (∀ j : Fin N, j.1 < p →
        cVec j = (2 * (j.1 : ℝ) + 1) * u / (2 * (p : ℝ)) ∧ 0 < cVec j ∧ cVec j ≤ 1 / 2) ∧
      cVec ⟨p, hp⟩ = c ∧
      (∀ j : Fin N, p < j.1 →
        cVec j = v + (2 * ((j.1 - (p + 1) : ℕ) : ℝ) + 1) * (3 / 4 - v) / (D : ℝ) ∧
          1 / 2 < cVec j ∧ cVec j < 3 / 4) ∧
      (∀ (j : Fin (N + 1)), 0 < j.1 → (hjN : j.1 < N) →
        y j = (cVec ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjN⟩ + cVec ⟨j.1, hjN⟩) / 2) :=
    mkStraddleCuts_centroid_eval hp1 hp
      (fun hD0 ↦ by omega) (fun _ ↦ by omega)
      hu_pos hu12 hv12 hv34 rfl rfl hcent_uv
  let L : Finset ℝ := Finset.univ.image cVec
  let α : Finset ℝ := L ∪ L.image (fun x ↦ 3 / 2 - x)
  have hsym : IsSymmetricCodebook α := isSymmetricCodebook_mirror L
  have hc_in : ∀ j : Fin N, cVec j ∈ α := fun j ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem cVec (Finset.mem_univ j))
  have hc_lt34 : ∀ j : Fin N, cVec j < 3 / 4 := fun j ↦ by
    rcases lt_trichotomy j.1 p with hlt | heq | hgt
    · exact (hL_c j hlt).2.2.trans_lt (by norm_num)
    · rw [show j = ⟨p, hp⟩ from Fin.ext heq, hM_c]; exact hc34
    · exact (hR_c j hgt).2.2
  have hall_le : ∀ x ∈ α, x ≤ 3 / 4 → x ∈ Set.range cVec := by
    intro x hx hx34
    simp only [α, L, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨j, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩
    · exact ⟨j, rfl⟩
    · linarith [hc_lt34 j]
  obtain ⟨hcent_α, hc_sm, hc_Ioo⟩ := symmetric_codebook_isCentroidal_of_cuts hN hy0 hy_sm
    hy_last.le (fun _ ↦ rfl) hy_mid hsym hc_in (Or.inl ⟨hy_last, hall_le⟩)
  have hdist_α : distortionError (overlapUniformMeasure (1 / 2)) α = 2 * partitionCost N y :=
    (distortionError_cut_symmetric hN hy0 hy_sm hy_last.le (fun _ ↦ rfl) hy_mid hsym hc_in
      (Or.inl ⟨hy_last, hall_le⟩)).1 hy_last
  have hcost_y : partitionCost N y = straddleHalfCost p D u v := by
    have hp0 : p ≠ 0 := by omega
    rw [split_cost_at_p p hp y, straddleHalfCost_def,
      mkStraddleCuts_left_cost hp1 hp hu_pos.le hu12,
      mkStraddleCuts_mid_cost hp1 hp hv_eq0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hp0]
    have hR : partitionCost (N - (p + 1)) (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) =
        if D = 0 then 0 else (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2) := by
      by_cases hD0 : D = 0
      · have hq0' : N - (p + 1) = 0 := by omega
        simp [hD0, hq0', partitionCost_def]
      · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
        have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hD0, partitionCost_def]
        have hsum_eq : (∑ j : Fin (N - (p + 1)),
              halfIntervalVariance (y ⟨p + 1 + j.castSucc.1, by omega⟩)
                (y ⟨p + 1 + j.succ.1, by omega⟩)) =
            ∑ _ : Fin (N - (p + 1)), 8 * (3 / 4 - v) ^ 3 / (12 * (D : ℝ) ^ 3) :=
          Finset.sum_congr rfl fun j _ ↦
            mkStraddleCuts_right_term_cost hD1 (by dsimp only [D, q]; omega) hv12 hv34 j
        change (∑ j : Fin (N - (p + 1)),
            halfIntervalVariance (y ⟨p + 1 + j.castSucc.1, by omega⟩)
              (y ⟨p + 1 + j.succ.1, by omega⟩)) = (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2)
        rw [hsum_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hDq : ((N - (p + 1) : ℕ) : ℝ) = (D : ℝ) / 2 := by
          have : 2 * (N - (p + 1)) = D := by dsimp only [D, q]; omega
          have h1 : 2 * ((N - (p + 1) : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast this
          linarith
        rw [hDq]; field_simp [hD_pos.ne']; ring
    rw [hR]
  have hsym_α : ∀ x, x ∈ α ↔ 3 / 2 - x ∈ α := mem_mirror_iff hsym
  have hIoo_α : ∀ x ∈ α, x ∈ Ioo (0 : ℝ) (3 / 2) := fun x hx ↦ by
    simp only [α, L, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨j, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩
    · exact ⟨(hc_Ioo j).1, (hc_Ioo j).2.trans (by norm_num)⟩
    · exact ⟨by linarith [(hc_Ioo j).2], by linarith [(hc_Ioo j).1]⟩
  have hy_p : y ⟨p, by omega⟩ = u := by
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp1)
    dsimp only [y]
    rw [mkStraddleCuts_left_eq hp1 u v (by dsimp; exact le_rfl)]
    dsimp only
    exact mul_div_cancel_left₀ u hp_ne
  have hy_p1 : y ⟨p + 1, by omega⟩ = v := mkStraddleCuts_p1_eq hp u v hv_eq0
  refine ⟨hp1, fun hc12 ↦ ?_, fun hc12 ↦ ?_⟩
  · let a : Fin p → ℝ := fun i ↦ cVec ⟨i.1, by omega⟩
    let b : Fin (q + 1) → ℝ := fun j ↦ cVec ⟨p + j.1, by omega⟩
    have hsplit : IsSymmSplitEven α a b := by
      refine ⟨hsym_α, hIoo_α,
        fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr hij),
        fun i ↦ ⟨(hc_Ioo _).1, (hL_c ⟨i.1, by omega⟩ i.2).2.2⟩,
        fun i ↦ hc_in _,
        fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega)),
        fun j ↦ ?_,
        fun j ↦ hc_in _,
        fun x hx hx34 ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjp
        · have heq : (⟨p + j.1, by omega⟩ : Fin N) = ⟨p, hp⟩ := Fin.ext (by simp [hj0])
          dsimp only [b]; rw [heq, hM_c]; exact ⟨hc12, hc34⟩
        · exact ⟨(hR_c ⟨p + j.1, by omega⟩ (by dsimp; omega)).2.1,
            (hR_c ⟨p + j.1, by omega⟩ (by dsimp; omega)).2.2⟩
      · obtain ⟨i, rfl⟩ := hall_le x hx hx34
        by_cases hip : i.1 < p
        · exact Or.inl ⟨⟨i.1, hip⟩, rfl⟩
        · exact Or.inr ⟨⟨i.1 - p, by omega⟩, congrArg cVec (Fin.ext (by dsimp; omega))⟩
    have hV1 : (a ⟨p - 1, by omega⟩ + b ⟨0, Nat.succ_pos q⟩) / 2 ≤ 1 / 2 := by
      have hm := hy_mid ⟨p, by omega⟩ hp1 hp
      have ha_eq : a ⟨p - 1, by omega⟩ = cVec ⟨p - 1, by omega⟩ := rfl
      have hb_eq : b ⟨0, Nat.succ_pos q⟩ = cVec ⟨p, hp⟩ := congrArg cVec (Fin.ext (by simp))
      have hm' : y ⟨p, by omega⟩ = (cVec ⟨p - 1, by omega⟩ + cVec ⟨p, hp⟩) / 2 := hm
      rw [ha_eq, hb_eq, ← hm', hy_p]; exact hu12
    exact (mem_V1EvenSet_iff p (q + 1) _).mpr
      ⟨hp1, Nat.succ_pos q, α, a, b, hsplit, hcent_α, hV1, by rw [hdist_α, hcost_y]⟩
  · have hD2 : ¬ D ≤ 1 := fun hD1 ↦ (straddleQuad_q0_neg_of_le_half hp1 hD1 hv12 hc12).ne hq
    have hq1 : 1 ≤ q := by dsimp only [D] at hD2; omega
    have hq1' : 1 ≤ N - 1 - p := hq1
    refine ⟨hq1, ?_⟩
    let a : Fin (p + 1) → ℝ := fun i ↦ cVec ⟨i.1, by omega⟩
    let b : Fin q → ℝ := fun j ↦ cVec ⟨p + 1 + j.1, by omega⟩
    have hsplit : IsSymmSplitEven α a b := by
      refine ⟨hsym_α, hIoo_α,
        fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr hij),
        fun i ↦ ?_,
        fun i ↦ hc_in _,
        fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega)),
        fun j ↦ ⟨(hR_c ⟨p + 1 + j.1, by omega⟩ (by dsimp; omega)).2.1,
          (hR_c ⟨p + 1 + j.1, by omega⟩ (by dsimp; omega)).2.2⟩,
        fun j ↦ hc_in _,
        fun x hx hx34 ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hip | hip
        · exact ⟨(hc_Ioo _).1, (hL_c ⟨i.1, by omega⟩ hip).2.2⟩
        · have heq : (⟨i.1, by omega⟩ : Fin N) = ⟨p, hp⟩ := Fin.ext hip
          dsimp only [a]; rw [heq, hM_c]; exact ⟨hc0, hc12⟩
      · obtain ⟨i, rfl⟩ := hall_le x hx hx34
        by_cases hip : i.1 ≤ p
        · exact Or.inl ⟨⟨i.1, by omega⟩, rfl⟩
        · exact Or.inr ⟨⟨i.1 - (p + 1), by omega⟩, congrArg cVec (Fin.ext (by dsimp; omega))⟩
    have hV2 : 1 / 2 ≤ (a ⟨p, Nat.lt_succ_self p⟩ + b ⟨0, hq1⟩) / 2 := by
      have hm := hy_mid ⟨p + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have ha_eq : a ⟨p, Nat.lt_succ_self p⟩ = cVec ⟨p, hp⟩ := rfl
      have hb_eq : b ⟨0, hq1⟩ = cVec ⟨p + 1, by omega⟩ := congrArg cVec (Fin.ext (by simp))
      have hm' : y ⟨p + 1, by omega⟩ = (cVec ⟨p, hp⟩ + cVec ⟨p + 1, by omega⟩) / 2 := hm
      rw [ha_eq, hb_eq, ← hm', hy_p1]; exact hv12
    exact (mem_V2EvenSet_iff (p + 1) q _).mpr
      ⟨Nat.succ_pos p, hq1, α, a, b, hsplit, hcent_α, hV2, by rw [hdist_α, hcost_y]⟩

/-- Odd-$n$ converse realization: any root `c ∈ (0, 3/4)` of `straddleQuad p (2 * q + 1) c = 0`
(with $N \ge 2, p < N, q = N - 1 - p$, and $u \le 1/2 \le v$) satisfies $1 \le p$, realizes a
centroidal `IsSymmSplitOdd` codebook achieving `2 * straddleHalfCost p (2 * q + 1) u v`, and lies
in `V1OddSet p (q + 1)` when $1/2 < c$ or `V2OddSet (p + 1) q` (with $1 \le q$) when
$c \le 1/2$. -/
theorem exists_symmSplitOdd_of_straddleRoot {N p : ℕ} (hN : 2 ≤ N) (hp : p < N) {c : ℝ}
    (hc0 : 0 < c) (hc34 : c < 3 / 4)
    (hu12 : 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ ((2 * (N - 1 - p) + 1 : ℕ) * c + 3 / 4) / ((2 * (N - 1 - p) + 1 : ℕ) + 1))
    (hq : straddleQuad p (2 * (N - 1 - p) + 1) c = 0) :
    let q := N - 1 - p
    let D := 2 * q + 1
    let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
    let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
    1 ≤ p ∧
    (1 / 2 < c → 2 * straddleHalfCost p D u v ∈ V1OddSet p (q + 1)) ∧
    (c ≤ 1 / 2 → 1 ≤ q ∧ 2 * straddleHalfCost p D u v ∈ V2OddSet (p + 1) q) := by
  intro q D u v
  have hp1 : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hD2 : 2 ≤ D := by dsimp only [D, q]; omega
    exact no_straddleQuad_root_zero_left hD2 c hq
  obtain ⟨hu_pos, huc, huv, hv34, hv_eq0, hv_lt, hcent_uv⟩ :=
    straddle_c_mem_bounds hp1 hc0 hc34 hu12 hv12 hq
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hv_strict : v < 3 / 4 := hv_lt hD1
  let y := mkStraddleCuts N p D u v
  have hy0 : y 0 = 0 := mkStraddleCuts_zero_eq hp1 u v
  have hy_last_eq : y (Fin.last N) =
      v + 2 * ((N - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) :=
    mkStraddleCuts_right_eq hD1 u v (by simp only [Fin.val_last]; exact hp)
  have hy_last_lt : y (Fin.last N) < 3 / 4 := by
    rw [hy_last_eq]
    have hD_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD1
    have hlt : 2 * ((N - (p + 1) : ℕ) : ℝ) < (D : ℝ) := by
      exact_mod_cast (by dsimp only [D, q]; omega : 2 * (N - (p + 1)) < D)
    have h34 : 0 < 3 / 4 - v := sub_pos.mpr hv_strict
    have hdiv : 2 * ((N - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) < 3 / 4 - v := by
      rw [div_lt_iff₀ hD_r]; nlinarith
    linarith
  have hy_sm : StrictMono y := mkStraddleCuts_strictMono hp1 hp hu_pos huv hv_eq0 hv_lt
    (fun hD0 ↦ by omega)
  let cVec : Fin N → ℝ := fun j ↦ halfIntervalCentroid (y j.castSucc) (y j.succ)
  obtain ⟨hL_c, hM_c, hR_c, hy_mid⟩ :
      (∀ j : Fin N, j.1 < p →
        cVec j = (2 * (j.1 : ℝ) + 1) * u / (2 * (p : ℝ)) ∧ 0 < cVec j ∧ cVec j ≤ 1 / 2) ∧
      cVec ⟨p, hp⟩ = c ∧
      (∀ j : Fin N, p < j.1 →
        cVec j = v + (2 * ((j.1 - (p + 1) : ℕ) : ℝ) + 1) * (3 / 4 - v) / (D : ℝ) ∧
          1 / 2 < cVec j ∧ cVec j < 3 / 4) ∧
      (∀ (j : Fin (N + 1)), 0 < j.1 → (hjN : j.1 < N) →
        y j = (cVec ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjN⟩ + cVec ⟨j.1, hjN⟩) / 2) :=
    mkStraddleCuts_centroid_eval hp1 hp
      (fun hD0 ↦ by omega) (fun _ ↦ by dsimp only [D, q]; omega)
      hu_pos hu12 hv12 hv34 rfl rfl hcent_uv
  have hmid_last : y (Fin.last N) = (cVec ⟨N - 1, by omega⟩ + 3 / 4) / 2 := by
    have hD_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD1
    by_cases hq0 : q = 0
    · have hpn : p = N - 1 := by dsimp only [q] at hq0; omega
      have hc_eq : cVec ⟨N - 1, by omega⟩ = c := by
        have : (⟨N - 1, by omega⟩ : Fin N) = ⟨p, hp⟩ := Fin.ext hpn.symm
        rw [this, hM_c]
      have hsub0 : N - (p + 1) = 0 := by omega
      have hD_eq : D = 1 := by dsimp only [D]; omega
      rw [hc_eq, hy_last_eq, hsub0, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
      have hvc : v = ((1 : ℝ) * c + 3 / 4) / ((1 : ℝ) + 1) := by
        dsimp only [v]; rw [hD_eq]; norm_num
      linarith
    · have hgt : p < N - 1 := by dsimp only [q] at hq0; omega
      have hr := (hR_c ⟨N - 1, by omega⟩ hgt).1
      rw [hr, hy_last_eq]
      have he1 : 2 * ((N - 1 - (p + 1) : ℕ) : ℝ) + 1 = (D : ℝ) - 2 := by
        have : 2 * (N - 1 - (p + 1)) + 1 + 2 = D := by dsimp only [D, q]; omega
        have h1 : 2 * ((N - 1 - (p + 1) : ℕ) : ℝ) + 1 + 2 = (D : ℝ) := by exact_mod_cast this
        linarith
      have he2 : 2 * ((N - (p + 1) : ℕ) : ℝ) = (D : ℝ) - 1 := by
        have : 2 * (N - (p + 1)) + 1 = D := by dsimp only [D, q]; omega
        have h1 : 2 * ((N - (p + 1) : ℕ) : ℝ) + 1 = (D : ℝ) := by exact_mod_cast this
        linarith
      rw [he1, he2]; field_simp [hD_r.ne']; ring
  let L0 : Finset ℝ := insert (3 / 4) (Finset.univ.image cVec)
  let α : Finset ℝ := L0 ∪ L0.image (fun x ↦ 3 / 2 - x)
  have hsym : IsSymmetricCodebook α := isSymmetricCodebook_mirror L0
  have hc_in : ∀ j : Fin N, cVec j ∈ α := fun j ↦
    Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem cVec (Finset.mem_univ j)))
  have h34_in : (3 / 4 : ℝ) ∈ α := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hc_lt34 : ∀ j : Fin N, cVec j < 3 / 4 := fun j ↦ by
    rcases lt_trichotomy j.1 p with hlt | heq | hgt
    · exact (hL_c j hlt).2.2.trans_lt (by norm_num)
    · rw [show j = ⟨p, hp⟩ from Fin.ext heq, hM_c]; exact hc34
    · exact (hR_c j hgt).2.2
  have hall_lt : ∀ x ∈ α, x < 3 / 4 → x ∈ Set.range cVec := by
    intro x hx hx34
    simp only [α, L0, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with (rfl | ⟨j, rfl⟩) | ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
    · linarith
    · exact ⟨j, rfl⟩
    · linarith
    · linarith [hc_lt34 j]
  obtain ⟨hcent_α, hc_sm, hc_Ioo⟩ := symmetric_codebook_isCentroidal_of_cuts hN hy0 hy_sm
    hy_last_lt.le (fun _ ↦ rfl) hy_mid hsym hc_in
    (Or.inr ⟨hy_last_lt, hmid_last, h34_in, hall_lt⟩)
  have hdist_α : distortionError (overlapUniformMeasure (1 / 2)) α =
      2 * rightFixedPartitionCost (3 / 4) N y :=
    (distortionError_cut_symmetric hN hy0 hy_sm hy_last_lt.le (fun _ ↦ rfl) hy_mid hsym hc_in
      (Or.inr ⟨hy_last_lt, hmid_last, h34_in, hall_lt⟩)).2 hy_last_lt
  have hcost_y : rightFixedPartitionCost (3 / 4) N y = straddleHalfCost p D u v := by
    have hp0 : p ≠ 0 := by omega
    have hD0 : D ≠ 0 := by omega
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD1
    rw [rightFixedPartitionCost_def, split_cost_at_p p hp y, straddleHalfCost_def,
      mkStraddleCuts_left_cost hp1 hp hu_pos.le hu12,
      mkStraddleCuts_mid_cost hp1 hp hv_eq0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hp0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hD0]
    have hR : partitionCost (N - (p + 1)) (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) +
          rightFixedCost (3 / 4) (y (Fin.last N)) =
        (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2) := by
      rw [partitionCost_def]
      have hrf : rightFixedCost (3 / 4) (y (Fin.last N)) =
          (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 3) := by
        have h0 : 1 / 2 ≤ y (Fin.last N) := by
          rw [hy_last_eq]
          have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
          linarith [show 0 ≤ 2 * ((N - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) by positivity]
        rw [rightFixedCost_of_half_le h0 hy_last_lt.le le_rfl, hy_last_eq]
        have heq : 3 / 4 - (v + 2 * ((N - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ)) =
            (3 / 4 - v) / (D : ℝ) := by
          have hDq : (D : ℝ) = 2 * ((N - (p + 1) : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by dsimp only [D, q]; omega : D = 2 * (N - (p + 1)) + 1)
          rw [hDq]; field_simp [hD_pos.ne']; ring
        rw [heq]; ring
      have hsum_eq : (∑ j : Fin (N - (p + 1)),
            halfIntervalVariance (y ⟨p + 1 + j.castSucc.1, by omega⟩)
              (y ⟨p + 1 + j.succ.1, by omega⟩)) =
          ∑ _ : Fin (N - (p + 1)), 8 * (3 / 4 - v) ^ 3 / (12 * (D : ℝ) ^ 3) :=
        Finset.sum_congr rfl fun j _ ↦
          mkStraddleCuts_right_term_cost hD1 (by dsimp only [D, q]; omega) hv12 hv34 j
      change (∑ j : Fin (N - (p + 1)),
          halfIntervalVariance (y ⟨p + 1 + j.castSucc.1, by omega⟩)
            (y ⟨p + 1 + j.succ.1, by omega⟩)) + rightFixedCost (3 / 4) (y (Fin.last N)) =
        (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2)
      rw [hsum_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hrf]
      have h2q : ((N - (p + 1) : ℕ) : ℝ) = ((D : ℝ) - 1) / 2 := by
        have : 2 * (N - (p + 1)) + 1 = D := by dsimp only [D, q]; omega
        have h1 : 2 * ((N - (p + 1) : ℕ) : ℝ) + 1 = (D : ℝ) := by exact_mod_cast this
        linarith
      rw [h2q]; field_simp [hD_pos.ne']; ring
    linarith
  have hsym_α : ∀ x, x ∈ α ↔ 3 / 2 - x ∈ α := mem_mirror_iff hsym
  have hIoo_α : ∀ x ∈ α, x ∈ Ioo (0 : ℝ) (3 / 2) := fun x hx ↦ by
    simp only [α, L0, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with (rfl | ⟨j, rfl⟩) | ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
    · norm_num
    · exact ⟨(hc_Ioo j).1, (hc_Ioo j).2.trans (by norm_num)⟩
    · norm_num
    · exact ⟨by linarith [(hc_Ioo j).2], by linarith [(hc_Ioo j).1]⟩
  have hy_p : y ⟨p, by omega⟩ = u := by
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp1)
    dsimp only [y]
    rw [mkStraddleCuts_left_eq hp1 u v (by dsimp; exact le_rfl)]
    exact mul_div_cancel_left₀ u hp_ne
  have hy_p1 : y ⟨p + 1, by omega⟩ = v := mkStraddleCuts_p1_eq hp u v hv_eq0
  refine ⟨hp1, fun hc12 ↦ ?_, fun hc12 ↦ ?_⟩
  · let a : Fin p → ℝ := fun i ↦ cVec ⟨i.1, by omega⟩
    let b : Fin (q + 1) → ℝ := fun j ↦ cVec ⟨p + j.1, by omega⟩
    have hsplit : IsSymmSplitOdd α a b := by
      refine ⟨hsym_α, hIoo_α, h34_in,
        fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr hij),
        fun i ↦ ⟨(hc_Ioo _).1, (hL_c ⟨i.1, by omega⟩ i.2).2.2⟩,
        fun i ↦ hc_in _,
        fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega)),
        fun j ↦ ?_,
        fun j ↦ hc_in _,
        fun x hx hx34 ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjp
        · have heq : (⟨p + j.1, by omega⟩ : Fin N) = ⟨p, hp⟩ := Fin.ext (by simp [hj0])
          dsimp only [b]; rw [heq, hM_c]; exact ⟨hc12, hc34⟩
        · exact ⟨(hR_c ⟨p + j.1, by omega⟩ (by dsimp; omega)).2.1,
            (hR_c ⟨p + j.1, by omega⟩ (by dsimp; omega)).2.2⟩
      · obtain ⟨i, rfl⟩ := hall_lt x hx hx34
        by_cases hip : i.1 < p
        · exact Or.inl ⟨⟨i.1, hip⟩, rfl⟩
        · exact Or.inr ⟨⟨i.1 - p, by omega⟩, congrArg cVec (Fin.ext (by dsimp; omega))⟩
    have hV1 : (a ⟨p - 1, by omega⟩ + b ⟨0, Nat.succ_pos q⟩) / 2 ≤ 1 / 2 := by
      have hm := hy_mid ⟨p, by omega⟩ hp1 hp
      have ha_eq : a ⟨p - 1, by omega⟩ = cVec ⟨p - 1, by omega⟩ := rfl
      have hb_eq : b ⟨0, Nat.succ_pos q⟩ = cVec ⟨p, hp⟩ := congrArg cVec (Fin.ext (by simp))
      have hm' : y ⟨p, by omega⟩ = (cVec ⟨p - 1, by omega⟩ + cVec ⟨p, hp⟩) / 2 := hm
      rw [ha_eq, hb_eq, ← hm', hy_p]; exact hu12
    exact (mem_V1OddSet_iff p (q + 1) _).mpr
      ⟨hp1, Nat.succ_pos q, α, a, b, hsplit, hcent_α, hV1, by rw [hdist_α, hcost_y]⟩
  · have hD2 : ¬ D ≤ 1 := fun hD1 ↦ (straddleQuad_q0_neg_of_le_half hp1 hD1 hv12 hc12).ne hq
    have hq1 : 1 ≤ q := by dsimp only [D] at hD2; omega
    have hq1' : 1 ≤ N - 1 - p := hq1
    refine ⟨hq1, ?_⟩
    let a : Fin (p + 1) → ℝ := fun i ↦ cVec ⟨i.1, by omega⟩
    let b : Fin q → ℝ := fun j ↦ cVec ⟨p + 1 + j.1, by omega⟩
    have hsplit : IsSymmSplitOdd α a b := by
      refine ⟨hsym_α, hIoo_α, h34_in,
        fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr hij),
        fun i ↦ ?_,
        fun i ↦ hc_in _,
        fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega)),
        fun j ↦ ⟨(hR_c ⟨p + 1 + j.1, by omega⟩ (by dsimp; omega)).2.1,
          (hR_c ⟨p + 1 + j.1, by omega⟩ (by dsimp; omega)).2.2⟩,
        fun j ↦ hc_in _,
        fun x hx hx34 ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hip | hip
        · exact ⟨(hc_Ioo _).1, (hL_c ⟨i.1, by omega⟩ hip).2.2⟩
        · have heq : (⟨i.1, by omega⟩ : Fin N) = ⟨p, hp⟩ := Fin.ext hip
          dsimp only [a]; rw [heq, hM_c]; exact ⟨hc0, hc12⟩
      · obtain ⟨i, rfl⟩ := hall_lt x hx hx34
        by_cases hip : i.1 ≤ p
        · exact Or.inl ⟨⟨i.1, by omega⟩, rfl⟩
        · exact Or.inr ⟨⟨i.1 - (p + 1), by omega⟩, congrArg cVec (Fin.ext (by dsimp; omega))⟩
    have hV2 : 1 / 2 ≤ (a ⟨p, Nat.lt_succ_self p⟩ + b ⟨0, hq1⟩) / 2 := by
      have hm := hy_mid ⟨p + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have ha_eq : a ⟨p, Nat.lt_succ_self p⟩ = cVec ⟨p, hp⟩ := rfl
      have hb_eq : b ⟨0, hq1⟩ = cVec ⟨p + 1, by omega⟩ := congrArg cVec (Fin.ext (by simp))
      have hm' : y ⟨p + 1, by omega⟩ = (cVec ⟨p, hp⟩ + cVec ⟨p + 1, by omega⟩) / 2 := hm
      rw [ha_eq, hb_eq, ← hm', hy_p1]; exact hv12
    exact (mem_V2OddSet_iff (p + 1) q _).mpr
      ⟨Nat.succ_pos p, hq1, α, a, b, hsplit, hcent_α, hV2, by rw [hdist_α, hcost_y]⟩

end Papers.arxiv_2207_14152
