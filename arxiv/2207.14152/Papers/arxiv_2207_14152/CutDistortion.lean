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

public import Papers.arxiv_2207_14152.SymmetricStraddle

import Papers.arxiv_2207_14152.Basic

/-!
# Cut-Induced Symmetric Distortion and `mkStraddleCuts` Evaluation

This module proves `distortionError_cut_symmetric` — evaluating `distortionError` as
`2 * partitionCost N y` (even $n$) or `2 * rightFixedPartitionCost (3/4) N y` (odd $n$) for
centroidal cut-induced symmetric codebooks — along with monotonicity, centroid, and cost formulas
for `mkStraddleCuts` at roots of `straddleQuad p D c = 0`.

## Main declarations

- `distortionError_cut_symmetric`: exact distortion evaluation for cut-induced symmetric codebooks.
- `mkStraddleCuts_zero_eq`, `mkStraddleCuts_left_eq`, `mkStraddleCuts_p1_eq`,
  `mkStraddleCuts_right_eq`, `mkStraddleCuts_last_even_eq`, `mkStraddleCuts_last_odd_eq`:
  cutpoint evaluation formulas without unfolding `mkStraddleCuts` across module boundaries.
- `mkStraddleCuts_strictMono`, `straddle_c_mem_bounds`, `mkStraddleCuts_centroid_eval`,
  `mkStraddleCuts_left_cost`, `mkStraddleCuts_mid_cost`, `mkStraddleCuts_right_term_cost`:
  structural and cost identities used by `SymmetricRealization.lean`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4 (Propositions 4.1–4.3 and Definition 4.6, lines 720–872): cut-induced distortion
    and converse realization helpers for `V1(k, m)` and `V2(k, m)`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Distortion Error of Cut-Induced Symmetric Codebooks -/

private lemma sum_adjacent_fin' {k : ℕ} {y : Fin (k + 1) → ℝ} {f : ℝ → ℝ}
    (hf : ∀ u v, IntervalIntegrable f volume u v) :
    ∑ j : Fin k, ∫ x in (y j.castSucc)..(y j.succ), f x =
      ∫ x in (y 0)..(y (Fin.last k)), f x := by
  let yNat : ℕ → ℝ := fun n ↦ if h : n ≤ k then y ⟨n, by omega⟩ else y (Fin.last k)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := yNat) (n := k)
    (f := f) (μ := volume) fun j _ ↦ hf _ _
  have hy0 : yNat 0 = y 0 := by simp [yNat]
  have hyk : yNat k = y (Fin.last k) := by simp [yNat]; rfl
  rw [hy0, hyk] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hya : yNat j.1 = y j.castSucc := by simp [yNat, Nat.le_of_lt j.2]; rfl
  have hyb : yNat (j.1 + 1) = y j.succ := by simp [yNat, Nat.succ_le_of_lt j.2]; rfl
  rw [hya, hyb]

private lemma minSqDist_eq_on_cut_cell {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ}
    {c : Fin N → ℝ} (hc_sm : StrictMono c) (hc_Ioo : ∀ j : Fin N, c j ∈ Ioo (0 : ℝ) (3 / 4))
    (hy_mid : ∀ (j : Fin (N + 1)), 0 < j.1 → (hjN : j.1 < N) →
      y j = (c ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjN⟩ + c ⟨j.1, hjN⟩) / 2)
    {α : Finset ℝ} (hsym : IsSymmetricCodebook α) (hsub : ∀ j : Fin N, c j ∈ α)
    (hodd_or_even :
      (y (Fin.last N) = 3 / 4 ∧ ∀ x ∈ α, x ≤ 3 / 4 → x ∈ Set.range c) ∨
      (y (Fin.last N) < 3 / 4 ∧ y (Fin.last N) = (c ⟨N - 1, by omega⟩ + 3 / 4) / 2 ∧
        (3 / 4 : ℝ) ∈ α ∧ ∀ x ∈ α, x < 3 / 4 → x ∈ Set.range c))
    (j : Fin N) {x : ℝ} (hx : x ∈ Ioo (y j.castSucc) (y j.succ)) :
    minSqDist α x = (x - c j) ^ 2 := by
  have hmem_sym : ∀ z, z ∈ α ↔ 3 / 2 - z ∈ α := fun z ↦ by
    have h_img : ∀ w ∈ α, 3 / 2 - w ∈ α := fun w hw ↦ by
      rw [← (isSymmetricCodebook_iff α).mp hsym]; exact Finset.mem_image_of_mem _ hw
    exact ⟨h_img z, fun hz ↦ by
      have h1 := h_img (3 / 2 - z) hz
      rwa [show (3 / 2 : ℝ) - (3 / 2 - z) = z by ring] at h1⟩
  refine le_antisymm ?_ ?_
  · simpa [Real.norm_eq_abs, sq_abs] using minSqDist_le (hsub j) x
  · rw [minSqDist_of_nonempty ⟨c j, hsub j⟩, Finset.le_min'_iff]
    intro v hv
    obtain ⟨b, hbα, rfl⟩ := Finset.mem_image.mp hv
    rw [Real.norm_eq_abs, sq_abs]
    rcases lt_trichotomy b (c j) with hlt | rfl | hgt
    · have hb34 : b < 3 / 4 := hlt.trans (hc_Ioo j).2
      obtain ⟨i, rfl⟩ : b ∈ Set.range c := by
        rcases hodd_or_even with ⟨_, hall⟩ | ⟨_, _, _, hall⟩
        · exact hall b hbα hb34.le
        · exact hall b hbα hb34
      have hij : i < j := hc_sm.lt_iff_lt.mp hlt
      have hj0 : 0 < j.1 := by omega
      have hile : c i ≤ c ⟨j.1 - 1, by omega⟩ := hc_sm.monotone (Fin.mk_le_mk.mpr (by omega))
      have hmid : y j.castSucc = (c ⟨j.1 - 1, by omega⟩ + c j) / 2 := by
        have h := hy_mid j.castSucc hj0 j.2
        exact h.trans (congrArg (· / 2) (congrArg₂ (· + ·)
          (congrArg c (Fin.ext rfl)) (congrArg c (Fin.ext rfl))))
      nlinarith [hx.1]
    · exact le_rfl
    · have hle_right : y j.succ ≤ (c j + b) / 2 := by
        by_cases hj1 : j.1 + 1 < N
        · have hmid : y j.succ = (c j + c ⟨j.1 + 1, hj1⟩) / 2 := by
            have h := hy_mid j.succ (by dsimp; omega) hj1
            exact h.trans (congrArg (· / 2) (congrArg₂ (· + ·)
              (congrArg c (Fin.ext rfl)) (congrArg c (Fin.ext rfl))))
          have hnext : c ⟨j.1 + 1, hj1⟩ ≤ b := by
            by_cases hb34 : b < 3 / 4
            · obtain ⟨i, rfl⟩ : b ∈ Set.range c := by
                rcases hodd_or_even with ⟨_, hall⟩ | ⟨_, _, _, hall⟩
                · exact hall b hbα hb34.le
                · exact hall b hbα hb34
              have hji : j.1 < i.1 := Fin.lt_def.mp (hc_sm.lt_iff_lt.mp hgt)
              exact hc_sm.monotone (Fin.mk_le_mk.mpr (by omega))
            · exact (hc_Ioo ⟨j.1 + 1, hj1⟩).2.le.trans (not_lt.mp hb34)
          linarith
        · have hj_last : j = ⟨N - 1, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
          have hys : y j.succ = y (Fin.last N) := congrArg y (Fin.ext (by dsimp; omega))
          have hcj : c j = c ⟨N - 1, by omega⟩ := congrArg c hj_last
          rcases hodd_or_even with ⟨hlast, hall⟩ | ⟨_, hmid_last, _, hall⟩
          · have hb_gt : 3 / 4 < b := by
              by_contra hle; push Not at hle
              obtain ⟨i, rfl⟩ := hall b hbα hle
              have hle_c : c i ≤ c ⟨N - 1, by omega⟩ :=
                hc_sm.monotone (Fin.mk_le_mk.mpr (by omega))
              linarith
            obtain ⟨i, hi⟩ := hall (3 / 2 - b) ((hmem_sym b).mp hbα) (by linarith)
            have hle_c : c i ≤ c ⟨N - 1, by omega⟩ :=
              hc_sm.monotone (Fin.mk_le_mk.mpr (by omega))
            linarith
          · have hb_ge : 3 / 4 ≤ b := by
              by_contra hlt; push Not at hlt
              obtain ⟨i, rfl⟩ := hall b hbα hlt
              have hle_c : c i ≤ c ⟨N - 1, by omega⟩ :=
                hc_sm.monotone (Fin.mk_le_mk.mpr (by omega))
              linarith
            linarith
      nlinarith [hx.2]

private lemma minSqDist_eq_on_rightFixed_cell {N : ℕ} (hN : 2 ≤ N) {y_last : ℝ}
    {c : Fin N → ℝ} (hc_sm : StrictMono c)
    (hmid_last : y_last = (c ⟨N - 1, by omega⟩ + 3 / 4) / 2)
    {α : Finset ℝ} (h34 : (3 / 4 : ℝ) ∈ α) (hall : ∀ x ∈ α, x < 3 / 4 → x ∈ Set.range c)
    {x : ℝ} (hx : x ∈ Ioo y_last (3 / 4)) :
    minSqDist α x = (x - 3 / 4) ^ 2 := by
  refine le_antisymm ?_ ?_
  · simpa [Real.norm_eq_abs, sq_abs] using minSqDist_le h34 x
  · rw [minSqDist_of_nonempty ⟨3 / 4, h34⟩, Finset.le_min'_iff]
    intro v hv
    obtain ⟨b, hbα, rfl⟩ := Finset.mem_image.mp hv
    rw [Real.norm_eq_abs, sq_abs]
    rcases lt_trichotomy b (3 / 4) with hlt | rfl | hgt
    · obtain ⟨i, rfl⟩ := hall b hbα hlt
      have hle_c : c i ≤ c ⟨N - 1, by omega⟩ := hc_sm.monotone (Fin.mk_le_mk.mpr (by omega))
      nlinarith [hx.1, hx.2]
    · exact le_rfl
    · nlinarith [hx.2]

/-- Exact distortion evaluation for any cut-induced symmetric codebook on $[0, 3/4]$, returning
`2 * partitionCost N y` in the even case (`y (Fin.last N) = 3/4`) and
`2 * rightFixedPartitionCost (3/4) N y` in the odd case (`y (Fin.last N) < 3/4`). -/
theorem distortionError_cut_symmetric {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ}
    (hy0 : y 0 = 0) (hy_sm : StrictMono y) (hy_top : y (Fin.last N) ≤ 3 / 4)
    {c : Fin N → ℝ} (hc_def : ∀ j : Fin N, c j = halfIntervalCentroid (y j.castSucc) (y j.succ))
    (hy_mid : ∀ (j : Fin (N + 1)), 0 < j.1 → (hjN : j.1 < N) →
      y j = (c ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjN⟩ + c ⟨j.1, hjN⟩) / 2)
    {α : Finset ℝ} (hsym : IsSymmetricCodebook α) (hsub : ∀ j : Fin N, c j ∈ α)
    (hodd_or_even :
      (y (Fin.last N) = 3 / 4 ∧ ∀ x ∈ α, x ≤ 3 / 4 → x ∈ Set.range c) ∨
      (y (Fin.last N) < 3 / 4 ∧ y (Fin.last N) = (c ⟨N - 1, by omega⟩ + 3 / 4) / 2 ∧
        (3 / 4 : ℝ) ∈ α ∧ ∀ x ∈ α, x < 3 / 4 → x ∈ Set.range c)) :
    (y (Fin.last N) = 3 / 4 →
      distortionError (overlapUniformMeasure (1 / 2)) α = 2 * partitionCost N y) ∧
    (y (Fin.last N) < 3 / 4 →
      distortionError (overlapUniformMeasure (1 / 2)) α =
        2 * rightFixedPartitionCost (3 / 4) N y) := by
  obtain ⟨_, hc_sm, hc_Ioo⟩ :=
    symmetric_codebook_isCentroidal_of_cuts hN hy0 hy_sm hy_top hc_def hy_mid hsym hsub hodd_or_even
  have hpart : ∫ x in (0 : ℝ)..(y (Fin.last N)),
        minSqDist α x * overlapUniformDensity (1 / 2) x =
      partitionCost N y := by
    have hsum := sum_adjacent_fin' (y := y) fun u v ↦
      intervalIntegrable_mul_halfDensity (continuous_minSqDist α) u v
    rw [hy0] at hsum
    rw [← hsum, partitionCost_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : y j.castSucc < y j.succ := hy_sm (Fin.castSucc_lt_succ (i := j))
    rw [intervalIntegral.integral_of_le hlt.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hcongr : EqOn (fun x ↦ minSqDist α x * overlapUniformDensity (1 / 2) x)
        (fun x ↦ (x - c j) ^ 2 * overlapUniformDensity (1 / 2) x) (Ioo (y j.castSucc) (y j.succ)) :=
      fun x hx ↦ by
        dsimp only
        rw [minSqDist_eq_on_cut_cell hN hc_sm hc_Ioo hy_mid hsym hsub hodd_or_even j hx]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← intervalIntegral.integral_of_le hlt.le,
      halfIntervalVariance_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn), hc_def j]
  refine ⟨fun hlast ↦ ?_, fun hlast_lt ↦ ?_⟩
  · rw [distortionError_symmetric_eq_two_mul_halfIntegral hsym, ← hlast, hpart]
  · rcases hodd_or_even with ⟨h34, _⟩ | ⟨_, hmid_last, h34_in, hall⟩
    · linarith
    · have hadd := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mul_halfDensity (continuous_minSqDist α) 0 (y (Fin.last N)))
        (intervalIntegrable_mul_halfDensity (continuous_minSqDist α) (y (Fin.last N))
          (3 / 4))).symm
      have hrf : ∫ x in (y (Fin.last N))..(3 / 4),
            minSqDist α x * overlapUniformDensity (1 / 2) x =
          rightFixedCost (3 / 4) (y (Fin.last N)) := by
        rw [intervalIntegral.integral_of_le hlast_lt.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        have hcongr : EqOn (fun x ↦ minSqDist α x * overlapUniformDensity (1 / 2) x)
            (fun x ↦ (x - 3 / 4) ^ 2 * overlapUniformDensity (1 / 2) x)
            (Ioo (y (Fin.last N)) (3 / 4)) := fun x hx ↦ by
          dsimp only
          rw [minSqDist_eq_on_rightFixed_cell hN hc_sm hmid_last h34_in hall hx]
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← intervalIntegral.integral_of_le hlast_lt.le,
          rightFixedCost_eq_integral hlast_lt.le]
      rw [distortionError_symmetric_eq_two_mul_halfIntegral hsym, hadd, hpart, hrf,
        rightFixedPartitionCost_def]

/-! ### Evaluation and Structural Helpers for `mkStraddleCuts` -/

private lemma mkStraddleCuts_apply (N p D : ℕ) (u v : ℝ) (i : Fin (N + 1)) :
    mkStraddleCuts N p D u v i =
      if i.1 ≤ p then (if p = 0 then 0 else (i.1 : ℝ) * u / (p : ℝ))
      else if D = 0 then 3 / 4
      else v + 2 * ((i.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) :=
  rfl

/-- Initial cut point `mkStraddleCuts N p D u v 0 = 0` when `1 ≤ p`. -/
theorem mkStraddleCuts_zero_eq {N p D : ℕ} (hp : 1 ≤ p) (u v : ℝ) :
    mkStraddleCuts N p D u v 0 = 0 := by
  rw [mkStraddleCuts_apply]
  have hp0 : p ≠ 0 := by omega
  simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, hp0, Nat.cast_zero, zero_mul, zero_div]

/-- Left-prefix cut formula for `mkStraddleCuts` when `i.1 ≤ p` and `1 ≤ p`. -/
theorem mkStraddleCuts_left_eq {N p D : ℕ} (hp : 1 ≤ p) (u v : ℝ) {i : Fin (N + 1)}
    (hi : i.1 ≤ p) : mkStraddleCuts N p D u v i = (i.1 : ℝ) * u / (p : ℝ) := by
  rw [mkStraddleCuts_apply]
  have hp0 : p ≠ 0 := by omega
  simp only [hi, hp0, ↓reduceIte]

/-- Right-suffix cut formula for `mkStraddleCuts` when `p < i.1` and `1 ≤ D`. -/
theorem mkStraddleCuts_right_eq {N p D : ℕ} (hD : 1 ≤ D) (u v : ℝ) {i : Fin (N + 1)}
    (hi : p < i.1) :
    mkStraddleCuts N p D u v i =
      v + 2 * ((i.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
  rw [mkStraddleCuts_apply]
  have hpi : ¬ i.1 ≤ p := not_le.mpr hi
  have hD0 : D ≠ 0 := by omega
  simp only [hpi, hD0, ↓reduceIte]

/-- Evaluation of `mkStraddleCuts` at `p + 1`. -/
theorem mkStraddleCuts_p1_eq {N p D : ℕ} (hpN : p < N) (u v : ℝ) (hv34 : D = 0 → v = 3 / 4) :
    mkStraddleCuts N p D u v ⟨p + 1, by omega⟩ = v := by
  rw [mkStraddleCuts_apply]
  have hp1 : ¬ (⟨p + 1, by omega⟩ : Fin (N + 1)).1 ≤ p := by dsimp; omega
  simp only [hp1, ↓reduceIte]
  split_ifs with hD0
  · exact (hv34 hD0).symm
  · simp

/-- Evaluation of `mkStraddleCuts` at `Fin.last N` when `p < N` and `D = 2 * (N - 1 - p)`. -/
theorem mkStraddleCuts_last_even_eq {N p : ℕ} (hpN : p < N) (u v : ℝ) :
    mkStraddleCuts N p (2 * (N - 1 - p)) u v (Fin.last N) = 3 / 4 := by
  rw [mkStraddleCuts_apply]
  have hnp : ¬ (Fin.last N).1 ≤ p := by simp; omega
  simp only [hnp, ↓reduceIte]
  split_ifs with hD0
  · rfl
  · have hne : ((N - 1 - p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (Fin.last N).1 - (p + 1) = N - 1 - p := by simp; omega
    rw [heq]; push_cast; field_simp [hne]; ring

/-- Strict monotonicity of `mkStraddleCuts` under admissible root bounds. -/
theorem mkStraddleCuts_strictMono {N p D : ℕ} (hp : 1 ≤ p) (_hpN : p < N)
    {u v : ℝ} (hu0 : 0 < u) (huv : u < v) (hv34 : D = 0 → v = 3 / 4)
    (hv_lt : 1 ≤ D → v < 3 / 4) (hDN : D = 0 → p + 1 = N) :
    StrictMono (mkStraddleCuts N p D u v) := by
  intro i j hij
  have hij' : i.1 < j.1 := hij
  by_cases hi : i.1 ≤ p <;> by_cases hj : j.1 ≤ p
  · rw [mkStraddleCuts_left_eq hp u v hi, mkStraddleCuts_left_eq hp u v hj]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hij_r : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij'
    gcongr
  · have hle_u : mkStraddleCuts N p D u v i ≤ u := by
      rw [mkStraddleCuts_left_eq hp u v hi]
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hip : (i.1 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hi
      rw [div_le_iff₀ hp_pos]; nlinarith
    have hge_v : v ≤ mkStraddleCuts N p D u v j := by
      by_cases hD0 : D = 0
      · rw [mkStraddleCuts_apply]; simp only [hj, hD0, ↓reduceIte, hv34 hD0]; exact le_rfl
      · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
        rw [mkStraddleCuts_right_eq hD1 u v (not_le.mp hj)]
        have h34 : 0 < 3 / 4 - v := sub_pos.mpr (hv_lt hD1)
        have hnn : 0 ≤ 2 * ((j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by positivity
        linarith
    exact hle_u.trans_lt (huv.trans_le hge_v)
  · omega
  · have hD0 : D ≠ 0 := fun h ↦ by have := hDN h; omega
    have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
    rw [mkStraddleCuts_right_eq hD1 u v (not_le.mp hi),
      mkStraddleCuts_right_eq hD1 u v (not_le.mp hj)]
    have h34 : 0 < 3 / 4 - v := sub_pos.mpr (hv_lt hD1)
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD1
    have hlt : ((i.1 - (p + 1) : ℕ) : ℝ) < ((j.1 - (p + 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    gcongr

/-- Interval and centroid bounds at a root `c ∈ (0, 3/4)` of `straddleQuad p D c = 0`. -/
theorem straddle_c_mem_bounds {p D : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc0 : 0 < c)
    (hc34 : c < 3 / 4) (hu12 : 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
    (hq : straddleQuad p D c = 0) :
    let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
    let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
    0 < u ∧ u < c ∧ u < v ∧ v ≤ 3 / 4 ∧ (D = 0 → v = 3 / 4) ∧ (1 ≤ D → v < 3 / 4) ∧
      halfIntervalCentroid u v = c := by
  intro u v
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have h2p1 : 0 < 2 * (p : ℝ) + 1 := by positivity
  have hD1 : 0 < (D : ℝ) + 1 := by positivity
  have hu0 : 0 < u := by dsimp only [u]; positivity
  have huc : u < c := by dsimp only [u]; rw [div_lt_iff₀ h2p1]; nlinarith
  have hv_ge_c : c < v := by dsimp only [v]; rw [lt_div_iff₀ hD1]; linarith
  have huv : u < v := huc.trans hv_ge_c
  have hv34 : v ≤ 3 / 4 := by dsimp only [v]; rw [div_le_iff₀ hD1]; nlinarith
  have hv_eq0 : D = 0 → v = 3 / 4 := fun h ↦ by dsimp only [v]; simp [h]
  have hv_lt : 1 ≤ D → v < 3 / 4 := fun hD ↦ by
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    dsimp only [v]; rw [div_lt_iff₀ hD1]; nlinarith
  have hstr := (halfIntervalVariance_straddle_eq hu0.le hu12 hv12 hv34 huv).1
  have hq' : 4 * c * (4 * v - 2 * u - 1) = 8 * v ^ 2 - 4 * u ^ 2 - 1 := by
    rw [straddleQuad_def] at hq; linarith
  have hden : 4 * (4 * v - 2 * u - 1) ≠ 0 := by linarith
  have hcent : halfIntervalCentroid u v = c := mul_right_cancel₀ hden (by linarith)
  exact ⟨hu0, huc, huv, hv34, hv_eq0, hv_lt, hcent⟩

/-- Exact centroid evaluations and midpoint cut rule for `mkStraddleCuts`. -/
theorem mkStraddleCuts_centroid_eval {N p D : ℕ} (hp : 1 ≤ p) (hpN : p < N)
    (hDN : D = 0 → p + 1 = N) (hD_top : 1 ≤ D → 2 * (N - (p + 1)) ≤ D)
    {c u v : ℝ} (hu0 : 0 < u) (hu12 : u ≤ 1 / 2) (hv12 : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4)
    (hu_c : u = 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1))
    (hv_c : v = ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)) (hcent : halfIntervalCentroid u v = c) :
    let y := mkStraddleCuts N p D u v
    let cVec : Fin N → ℝ := fun j ↦ halfIntervalCentroid (y j.castSucc) (y j.succ)
    (∀ j : Fin N, j.1 < p →
      cVec j = (2 * (j.1 : ℝ) + 1) * u / (2 * (p : ℝ)) ∧ 0 < cVec j ∧ cVec j ≤ 1 / 2) ∧
    cVec ⟨p, hpN⟩ = c ∧
    (∀ j : Fin N, p < j.1 →
      cVec j = v + (2 * ((j.1 - (p + 1) : ℕ) : ℝ) + 1) * (3 / 4 - v) / (D : ℝ) ∧
        1 / 2 < cVec j ∧ cVec j < 3 / 4) ∧
    (∀ (j : Fin (N + 1)), 0 < j.1 → (hjN : j.1 < N) →
      y j = (cVec ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjN⟩ + cVec ⟨j.1, hjN⟩) / 2) := by
  intro y cVec
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have h2p1 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
  have hleft : ∀ j : Fin N, j.1 < p →
      cVec j = (2 * (j.1 : ℝ) + 1) * u / (2 * (p : ℝ)) ∧ 0 < cVec j ∧ cVec j ≤ 1 / 2 := by
    intro j hj
    have hy1 : y j.castSucc = (j.1 : ℝ) * u / (p : ℝ) :=
      mkStraddleCuts_left_eq hp u v (by dsimp; omega)
    have hy2 : y j.succ = ((j.1 + 1 : ℕ) : ℝ) * u / (p : ℝ) :=
      mkStraddleCuts_left_eq hp u v (by dsimp; omega)
    have h0 : 0 ≤ y j.castSucc := by rw [hy1]; positivity
    have hlt : y j.castSucc < y j.succ := by
      rw [hy1, hy2]
      have : (j.1 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      gcongr
    have h12 : y j.succ ≤ 1 / 2 := by
      rw [hy2]
      have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ p)
      have hdiv : ((j.1 + 1 : ℕ) : ℝ) * u / (p : ℝ) ≤ u := by
        rw [div_le_iff₀ hp_pos]; nlinarith
      exact hdiv.trans hu12
    have hval : cVec j = (2 * (j.1 : ℝ) + 1) * u / (2 * (p : ℝ)) := by
      dsimp only [cVec]
      rw [halfIntervalCentroid_of_le_half h0 hlt h12, hy1, hy2]
      push_cast; field_simp [hp_pos.ne']; ring
    have hpos : 0 < cVec j := by rw [hval]; positivity
    have hle_u : cVec j ≤ u := by
      rw [hval]
      have h1 : 2 * (j.1 : ℝ) + 1 ≤ 2 * (p : ℝ) := by
        have : 2 * j.1 + 1 ≤ 2 * p := by omega
        exact_mod_cast this
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))]; nlinarith
    exact ⟨hval, hpos, hle_u.trans hu12⟩
  have hmid_c : cVec ⟨p, hpN⟩ = c := by
    have hy1 : y (⟨p, hpN⟩ : Fin N).castSucc = u := by
      dsimp only [y]
      rw [mkStraddleCuts_left_eq hp u v (by dsimp; omega)]
      exact mul_div_cancel_left₀ u hp_pos.ne'
    have hy2 : y (⟨p, hpN⟩ : Fin N).succ = v := by
      change mkStraddleCuts N p D u v ⟨p + 1, by omega⟩ = v
      exact mkStraddleCuts_p1_eq hpN u v fun hD0 ↦ by rw [hv_c, hD0]; norm_num
    dsimp only [cVec]; rw [hy1, hy2, hcent]
  have hright : ∀ j : Fin N, p < j.1 →
      cVec j = v + (2 * ((j.1 - (p + 1) : ℕ) : ℝ) + 1) * (3 / 4 - v) / (D : ℝ) ∧
        1 / 2 < cVec j ∧ cVec j < 3 / 4 := by
    intro j hj
    have hD0 : D ≠ 0 := fun h ↦ by have := hDN h; omega
    have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hD_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    have h2N := hD_top hD_pos
    have hv_lt : v < 3 / 4 := by
      have : 2 * (j.1 - (p + 1)) + 1 < D ∨ 2 * (j.1 - (p + 1)) + 1 = D := by omega
      have h34_not : v ≠ 3 / 4 := by
        intro hveq
        have hcv : c = 3 / 4 := by
          rw [hv_c, div_eq_iff hD1] at hveq
          exact mul_left_cancel₀ hD_r.ne' (by linarith)
        have huc' : u < 3 / 4 := by
          rw [hu_c, div_lt_iff₀ (by positivity)]
          nlinarith [show c ≤ 3 / 4 from hcv.le]
        have := (halfIntervalCentroid_mem_Ioo hu0.le (by linarith [hveq, huc'] : u < v) hv34).2
        linarith
      exact lt_of_le_of_ne hv34 h34_not
    have hy1 : y j.castSucc =
        v + 2 * ((j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) :=
      mkStraddleCuts_right_eq hD_pos u v (by dsimp; omega)
    have hy2 : y j.succ =
        v + 2 * ((j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) :=
      mkStraddleCuts_right_eq hD_pos u v (by dsimp; omega)
    have h12 : 1 / 2 ≤ y j.castSucc := by
      rw [hy1]
      have hnn : 0 ≤ 2 * ((j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
        have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34; positivity
      linarith
    have hlt : y j.castSucc < y j.succ := by
      rw [hy1, hy2]
      have h1 : ((j.1 - (p + 1) : ℕ) : ℝ) < ((j.1 + 1 - (p + 1) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (by omega)
      have h34 : 0 < 3 / 4 - v := sub_pos.mpr hv_lt
      gcongr
    have h34_ub : y j.succ ≤ 3 / 4 := by
      rw [hy2]
      have hle : 2 * ((j.1 + 1 - (p + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by
        have : 2 * (j.1 + 1 - (p + 1)) ≤ D := by omega
        exact_mod_cast this
      have h34 : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
      have hdiv : 2 * ((j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤ 3 / 4 - v := by
        rw [div_le_iff₀ hD_r]; nlinarith
      linarith
    have hval : cVec j =
        v + (2 * ((j.1 - (p + 1) : ℕ) : ℝ) + 1) * (3 / 4 - v) / (D : ℝ) := by
      dsimp only [cVec]
      rw [halfIntervalCentroid_of_half_le h12 hlt h34_ub, hy1, hy2]
      have heq : ((j.1 + 1 - (p + 1) : ℕ) : ℝ) = ((j.1 - (p + 1) : ℕ) : ℝ) + 1 := by
        rw [show j.1 + 1 - (p + 1) = (j.1 - (p + 1)) + 1 by omega]; push_cast; ring
      rw [heq]; field_simp [hD_r.ne']; ring
    have hgt_12 : 1 / 2 < cVec j := by
      have : v < cVec j := by
        rw [hval]
        have hpos : 0 < (2 * ((j.1 - (p + 1) : ℕ) : ℝ) + 1) * (3 / 4 - v) / (D : ℝ) := by
          have : 0 < 3 / 4 - v := sub_pos.mpr hv_lt; positivity
        linarith
      linarith
    have hlt_34 : cVec j < 3 / 4 := by
      rw [hval]
      have h34 : 0 < 3 / 4 - v := sub_pos.mpr hv_lt
      have hlt_strict : 2 * ((j.1 - (p + 1) : ℕ) : ℝ) + 1 < (D : ℝ) := by
        have : 2 * (j.1 - (p + 1)) + 1 < D := by omega
        exact_mod_cast this
      have hdiv_lt : (2 * ((j.1 - (p + 1) : ℕ) : ℝ) + 1) * (3 / 4 - v) / (D : ℝ) < 3 / 4 - v := by
        rw [div_lt_iff₀ hD_r]; nlinarith
      linarith
    exact ⟨hval, hgt_12, hlt_34⟩
  refine ⟨hleft, hmid_c, hright, fun j hj0 hjN ↦ ?_⟩
  rcases lt_trichotomy j.1 p with hlt | heq | hgt
  · have hl1 := (hleft ⟨j.1 - 1, by omega⟩ (by dsimp; omega)).1
    have hl2 := (hleft ⟨j.1, hjN⟩ hlt).1
    dsimp only [y]
    rw [mkStraddleCuts_left_eq hp u v hlt.le, hl1, hl2]
    have hcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by
      rw [Nat.cast_sub hj0, Nat.cast_one]
    dsimp only at *; rw [hcast]; field_simp [hp_pos.ne']; ring
  · have hl1 := (hleft ⟨j.1 - 1, by omega⟩ (by dsimp; omega)).1
    have hc2 : cVec ⟨j.1, hjN⟩ = c := by
      have : (⟨j.1, hjN⟩ : Fin N) = ⟨p, hpN⟩ := Fin.ext heq
      rw [this, hmid_c]
    dsimp only [y]
    rw [mkStraddleCuts_left_eq hp u v heq.le, hl1, hc2]
    have hcast : ((j.1 - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [heq, Nat.cast_sub hp, Nat.cast_one]
    have h2pc : 2 * (p : ℝ) * c = (2 * (p : ℝ) + 1) * u := by
      rw [hu_c]; field_simp [h2p1]
    have hjp : (j.1 : ℝ) = (p : ℝ) := by exact_mod_cast heq
    dsimp only at *; rw [hcast, hjp]
    field_simp [hp_pos.ne']; linarith
  · have hD0 : D ≠ 0 := fun h ↦ by have := hDN h; omega
    have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hD_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    rcases eq_or_lt_of_le (by omega : p + 1 ≤ j.1) with heq1 | hgt1
    · have hc1 : cVec ⟨j.1 - 1, by omega⟩ = c := by
        have : (⟨j.1 - 1, by omega⟩ : Fin N) = ⟨p, hpN⟩ := Fin.ext (by dsimp; omega)
        rw [this, hmid_c]
      have hr2 := (hright ⟨j.1, hjN⟩ hgt).1
      dsimp only [y]
      rw [mkStraddleCuts_right_eq hD_pos u v hgt, hc1, hr2]
      have hsub0 : j.1 - (p + 1) = 0 := by omega
      simp only [hsub0, Nat.cast_zero, mul_zero, zero_add, one_mul]
      have hDc : (D : ℝ) * c + 3 / 4 = ((D : ℝ) + 1) * v := by
        rw [hv_c]; field_simp [hD1]
      have h34_eq : 3 / 4 - v = (D : ℝ) * (v - c) := by linarith
      rw [h34_eq]; field_simp [hD_r.ne']; ring
    · have hr1 := (hright ⟨j.1 - 1, by omega⟩ (by dsimp; omega)).1
      have hr2 := (hright ⟨j.1, hjN⟩ hgt).1
      dsimp only [y]
      rw [mkStraddleCuts_right_eq hD_pos u v hgt, hr1, hr2]
      have hcast : ((j.1 - 1 - (p + 1) : ℕ) : ℝ) + 1 = ((j.1 - (p + 1) : ℕ) : ℝ) := by
        rw [show j.1 - (p + 1) = (j.1 - 1 - (p + 1)) + 1 by omega]; push_cast; ring
      dsimp only at *
      have hcast' : ((j.1 - 1 - (p + 1) : ℕ) : ℝ) = ((j.1 - (p + 1) : ℕ) : ℝ) - 1 := by linarith
      rw [hcast']; field_simp [hD_r.ne']; ring

/-- Left-prefix partition cost for `mkStraddleCuts`. -/
theorem mkStraddleCuts_left_cost {N p D : ℕ} (hp : 1 ≤ p) (hpN : p < N) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2) :
    partitionCost p (fun i ↦ mkStraddleCuts N p D u v ⟨i.1, by omega⟩) =
      u ^ 3 / (24 * (p : ℝ) ^ 2) := by
  let y := mkStraddleCuts N p D u v
  rw [partitionCost_def]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hterm : ∀ i : Fin p,
      halfIntervalVariance (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩) =
        u ^ 3 / (24 * (p : ℝ) ^ 3) := fun i ↦ by
    dsimp only [y]
    rw [mkStraddleCuts_left_eq hp u v (by dsimp; omega),
      mkStraddleCuts_left_eq hp u v (by dsimp; omega)]
    dsimp only
    have h0 : 0 ≤ (i.1 : ℝ) * u / (p : ℝ) := by positivity
    have hstep : (i.1 : ℝ) * u / (p : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) * u / (p : ℝ) := by
      have : (i.1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      gcongr
    have h12 : ((i.1 + 1 : ℕ) : ℝ) * u / (p : ℝ) ≤ 1 / 2 := by
      have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr i.2
      have hdiv : ((i.1 + 1 : ℕ) : ℝ) * u / (p : ℝ) ≤ u := by
        rw [div_le_iff₀ hp_pos]; nlinarith
      exact hdiv.trans hu12
    rw [halfIntervalVariance_of_le_half h0 hstep h12]
    push_cast; field_simp [hp_pos.ne']; ring
  have hsum_eq : (∑ j : Fin p,
        halfIntervalVariance (y ⟨j.castSucc.1, by omega⟩) (y ⟨j.succ.1, by omega⟩)) =
      ∑ _ : Fin p, u ^ 3 / (24 * (p : ℝ) ^ 3) := Finset.sum_congr rfl fun j _ ↦ hterm j
  change (∑ j : Fin p,
      halfIntervalVariance (y ⟨j.castSucc.1, by omega⟩) (y ⟨j.succ.1, by omega⟩)) =
    u ^ 3 / (24 * (p : ℝ) ^ 2)
  rw [hsum_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hp_pos.ne']

/-- Straddling-cell interval variance for `mkStraddleCuts`. -/
theorem mkStraddleCuts_mid_cost {N p D : ℕ} (hp : 1 ≤ p) (hpN : p < N) {u v : ℝ}
    (hv34 : D = 0 → v = 3 / 4) :
    halfIntervalVariance (mkStraddleCuts N p D u v ⟨p, by omega⟩)
        (mkStraddleCuts N p D u v ⟨p + 1, by omega⟩) =
      halfIntervalVariance u v := by
  have h1 : mkStraddleCuts N p D u v ⟨p, by omega⟩ = u := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    rw [mkStraddleCuts_left_eq hp u v (by dsimp; exact le_rfl)]
    dsimp only
    exact mul_div_cancel_left₀ u hp0
  have h2 : mkStraddleCuts N p D u v ⟨p + 1, by omega⟩ = v :=
    mkStraddleCuts_p1_eq hpN u v hv34
  rw [h1, h2]

/-- Single right-suffix cell variance for `mkStraddleCuts` when `1 ≤ D`. -/
theorem mkStraddleCuts_right_term_cost {N p D : ℕ} (hD : 1 ≤ D)
    (hD_top : 2 * (N - (p + 1)) ≤ D) {u v : ℝ} (hv12 : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4)
    (j : Fin (N - (p + 1))) :
    halfIntervalVariance (mkStraddleCuts N p D u v ⟨p + 1 + j.1, by omega⟩)
        (mkStraddleCuts N p D u v ⟨p + 1 + j.1 + 1, by omega⟩) =
      8 * (3 / 4 - v) ^ 3 / (12 * (D : ℝ) ^ 3) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [mkStraddleCuts_right_eq hD u v (by dsimp; omega),
    mkStraddleCuts_right_eq hD u v (by dsimp; omega)]
  have h0 : 1 / 2 ≤ v + 2 * ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
    have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
    have hnn : 0 ≤ 2 * ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by positivity
    linarith
  have hstep : v + 2 * ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤
      v + 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
    have hle : ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) ≤
        ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
    gcongr
  have h34_ub : v + 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤
      3 / 4 := by
    have hle : 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by
      have : 2 * (p + 1 + j.1 + 1 - (p + 1)) ≤ D := by omega
      exact_mod_cast this
    have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
    have hfrac : 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤
        3 / 4 - v := by rw [div_le_iff₀ hD_pos]; nlinarith
    linarith
  rw [halfIntervalVariance_of_half_le h0 hstep h34_ub]
  have heq1 : ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) = (j.1 : ℝ) := by congr 1; omega
  have heq2 : ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by
    rw [show p + 1 + j.1 + 1 - (p + 1) = j.1 + 1 by omega]; push_cast; ring
  rw [heq1, heq2]; field_simp [hD_pos.ne']; ring

end Papers.arxiv_2207_14152
