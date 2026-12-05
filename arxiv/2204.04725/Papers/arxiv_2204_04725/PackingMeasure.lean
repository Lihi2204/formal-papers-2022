module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ingebretson, "The Hausdorff and
   packing measure of some digital expansions", arXiv:2204.04725,
   https://arxiv.org/abs/2204.04725, DOI: https://doi.org/10.4064/aa220124-25-11. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04725.Basic

/-!
# Minimal Centered Density and Packing Measure Geometry of $C(n, l)$

Computation of the minimal centered density $d_{\mathrm{mc}} = 2^{-s(n, l)}$ of the natural
self-similar probability measure $\mu$ on $C(n, l)$ from Section 4 of Daniel Ingebretson,
*The Hausdorff and packing measure of some digital expansions* (`arXiv:2204.04725`), verified
under standard Lean axioms.

## Main declarations

* **Blow-up reduction for centered subintervals**:
  `Papers.arxiv_2204_04725.isCenteredSubinterval_preimage_digitIFS`,
  `Papers.arxiv_2204_04725.digitDensity_preimage_digitIFS`,
  `Papers.arxiv_2204_04725.minimalCenteredDensity_eq_sInf_not_subset_basicInterval`.
* **Explicit packing witness interval**:
  `Papers.arxiv_2204_04725.packingWitnessInterval`,
  `Papers.arxiv_2204_04725.isCenteredSubinterval_packingWitnessInterval`,
  `Papers.arxiv_2204_04725.digitMeasure_Icc_sub_inv_digitSup`,
  `Papers.arxiv_2204_04725.digitDensity_packingWitnessInterval`,
  `Papers.arxiv_2204_04725.minimalCenteredDensity_le`.
* **Boundary subinterval density lower bounds**:
  `Papers.arxiv_2204_04725.one_le_digitDensity_Icc_zero`,
  `Papers.arxiv_2204_04725.one_le_digitDensity_Icc_digitSup`,
  `Papers.arxiv_2204_04725.one_le_digitDensity_Icc_zero_and_digitSup`.
* **Minimal centered density lower bound and exact evaluation**:
  `Papers.arxiv_2204_04725.two_rpow_neg_digitDim_le_digitDensity_of_isCenteredSubinterval`,
  `Papers.arxiv_2204_04725.two_rpow_neg_digitDim_le_minimalCenteredDensity`,
  `Papers.arxiv_2204_04725.minimalCenteredDensity_eq`,
  `Papers.arxiv_2204_04725.isLeast_minimalCenteredDensity`.

## Source correspondence

* `main.tex` (`arXiv:2204.04725`):
  * ,  (Section 4, lines 503–511):
    `isCenteredSubinterval_preimage_digitIFS`, `digitDensity_preimage_digitIFS`,
    `minimalCenteredDensity_eq_sInf_not_subset_basicInterval`.
  * Section 4, lines 513–520: `packingWitnessInterval`,
    `isCenteredSubinterval_packingWitnessInterval`, `digitMeasure_Icc_sub_inv_digitSup`,
    `digitDensity_packingWitnessInterval`, `minimalCenteredDensity_le`.
  * Lemma 4.1 (, lines 522–574): `one_le_digitDensity_Icc_zero`,
    `one_le_digitDensity_Icc_digitSup`, `one_le_digitDensity_Icc_zero_and_digitSup`.
  * Corollary 4.2 and exact minimal centered density (lines 576–607):
    `two_rpow_neg_digitDim_le_digitDensity_of_isCenteredSubinterval`,
    `two_rpow_neg_digitDim_le_minimalCenteredDensity`, `minimalCenteredDensity_eq`,
    `isLeast_minimalCenteredDensity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04725

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Private Geometry, Measure, and Subadditivity Helpers -/

section PrivateHelpers

private noncomputable def levelOneBlock (n l : ℕ) (j : Fin n) : Set ℝ :=
  digitIFS n l j '' Set.Icc (0 : ℝ) (digitSup n l)

private lemma digitIFS_image_Icc {n l : ℕ} (hl : 1 < l) (i : Fin n) (a b : ℝ) :
    digitIFS n l i '' Set.Icc a b = Set.Icc (digitIFS n l i a) (digitIFS n l i b) := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl
  ext y; simp only [Set.mem_image, Set.mem_Icc, digitIFS_apply]
  refine ⟨by rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨div_le_div_of_nonneg_right (by linarith) hl_pos.le,
      div_le_div_of_nonneg_right (by linarith) hl_pos.le⟩,
    fun ⟨hy1, hy2⟩ ↦ ⟨(l : ℝ) * y - i, ⟨by have := (div_le_iff₀ hl_pos).mp hy1; linarith,
      by have := (le_div_iff₀ hl_pos).mp hy2; linarith⟩, by field_simp [hl_pos.ne']; ring⟩⟩

private lemma levelOneBlock_eq_Icc {n l : ℕ} (hl : 1 < l) (j : Fin n) :
    levelOneBlock n l j = Set.Icc ((j : ℝ) / l) (((j : ℝ) + digitSup n l) / l) := by
  rw [levelOneBlock, digitIFS_image_Icc hl, digitIFS_apply, digitIFS_apply, zero_add,
    add_comm (digitSup n l)]

private lemma basicInterval_singleton_eq_Icc {n l : ℕ} (hl : 1 < l) (i : Fin n) :
    basicInterval n l [i] = Set.Icc ((i : ℝ) / l) (((i : ℝ) + 1) / l) := by
  rw [basicInterval_cons, basicInterval_nil, digitIFS_image_Icc hl, digitIFS_apply, digitIFS_apply,
    zero_add, add_comm (1 : ℝ)]

private lemma digitCantorSet_eq_iUnion_digitIFS {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l)
    (hl : n ≤ l) :
    digitCantorSet n l = ⋃ i : Fin n, digitIFS n l i '' digitCantorSet n l := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ext x; rw [digitCantorSet_eq_range_simCodingMap hl1 hl, Set.mem_iUnion]
  simp only [Set.mem_image, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, rfl⟩
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp (Dynamics.length_seqRestrict ω 1)
    refine ⟨i, Dynamics.simCodingMap (digitIFS n l) (Dynamics.seqShift^[1] ω), ⟨_, rfl⟩, ?_⟩
    rw [← Dynamics.wordMap_singleton (digitIFS n l) i, ← hi,
      ← Dynamics.simCodingMap_seqAppendWord (isContractingSimilarity_digitIFS hl1),
      Dynamics.seqAppendWord_seqRestrict_seqShift]
  · rintro ⟨i, _, ⟨ω, rfl⟩, rfl⟩
    exact ⟨Dynamics.seqAppendWord [i] ω, by
      rw [Dynamics.simCodingMap_seqAppendWord (isContractingSimilarity_digitIFS hl1),
        Dynamics.wordMap_singleton]⟩

private lemma digitCantorSet_subset_iUnion_levelOneBlock {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l)
    (hl : n ≤ l) :
    digitCantorSet n l ⊆ ⋃ j : Fin n, levelOneBlock n l j := by
  rw [digitCantorSet_eq_iUnion_digitIFS hn hl1 hl]
  exact Set.iUnion_mono fun j ↦ Set.image_mono (digitCantorSet_subset_Icc_zero_digitSup hn hl1 hl)

private lemma digitMeasure_Icc_add {n l : ℕ} (hn : 2 ≤ n) (hl : n ≤ l) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    digitMeasure n l (Set.Icc a c) =
      digitMeasure n l (Set.Icc a b) + digitMeasure n l (Set.Icc b c) := by
  have _ := nullSingletonClass_digitMeasure hn hl
  have h := measure_union_add_inter (μ := digitMeasure n l) (s := Set.Icc a b)
    (t := Set.Icc b c) measurableSet_Icc
  rwa [Set.Icc_union_Icc_eq_Icc hab hbc, Set.Icc_inter_Icc, max_eq_right hab, min_eq_left hbc,
    Set.Icc_self, measure_singleton, add_zero] at h

private lemma digitMeasure_Icc_digitSup_right {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) (b : ℝ) :
    digitMeasure n l (Set.Icc (digitSup n l) b) = 0 := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le; have _ := nullSingletonClass_digitMeasure hn hl.le
  exact measure_mono_null (t := {digitSup n l} ∪ Set.Ioi (digitSup n l))
    (fun _ hx ↦ (eq_or_lt_of_le hx.1).imp Eq.symm id)
    (measure_union_null (measure_singleton _) (digitMeasure_Ioi_digitSup (by omega) hl1 hl.le))

private lemma digitMeasure_levelOneGap {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) (i : Fin n) :
    digitMeasure n l (Set.Icc (((i : ℝ) + digitSup n l) / l) (((i : ℝ) + 1) / l)) = 0 := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have heq : Set.Icc (((i : ℝ) + digitSup n l) / l) (((i : ℝ) + 1) / l) =
      digitIFS n l i '' Set.Icc (digitSup n l) 1 := by
    rw [digitIFS_image_Icc hl1, digitIFS_apply, digitIFS_apply, add_comm (digitSup n l),
      add_comm (1 : ℝ)]
  rw [heq, digitMeasure_image_digitIFS (by omega) hl1 hl.le i
      (Set.Icc_subset_Icc (digitSup_pos hn hl1).le le_rfl),
    digitMeasure_Icc_digitSup_right hn hl 1, mul_zero]

private lemma digitMeasure_Icc_zero_div {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) {i : ℕ} (hi : i ≤ n) :
    digitMeasure n l (Set.Icc (0 : ℝ) ((i : ℝ) / l)) = (i : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have _ := nullSingletonClass_digitMeasure hn hl.le
  induction i with
  | zero => simp [Set.Icc_self]
  | succ k ih =>
    have hk : k < n := Nat.lt_of_succ_le hi
    have h1 : (0 : ℝ) ≤ (k : ℝ) / l := div_nonneg (Nat.cast_nonneg k) hl_pos.le
    have h2 : (k : ℝ) / l ≤ ((k + 1 : ℕ) : ℝ) / l :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hl_pos.le
    rw [digitMeasure_Icc_add hn hl.le h1 h2, ih hk.le,
      show Set.Icc ((k : ℝ) / l) (((k + 1 : ℕ) : ℝ) / l) = basicInterval n l [⟨k, hk⟩] by
        rw [basicInterval_singleton_eq_Icc hl1, Nat.cast_succ],
      digitMeasure_basicInterval (by omega) hl1 hl.le [⟨k, hk⟩], List.length_singleton, pow_one,
      Nat.cast_succ, add_mul, one_mul]

private lemma digitMeasure_levelOneBlock {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) (j : Fin n) :
    digitMeasure n l (levelOneBlock n l j) = (n : ℝ≥0∞)⁻¹ := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  rw [levelOneBlock,
    digitMeasure_image_digitIFS (by omega) hl1 hl.le j
      (Set.Icc_subset_Icc le_rfl (digitSup_lt_one hl1 hl).le),
    digitMeasure_Icc_zero_digitSup (by omega) hl1 hl.le, mul_one]

private lemma rpow_add_lt_add_rpow {s a u : ℝ} (hs1 : s < 1) (ha : 0 < a) (hu : 0 < u) :
    (a + u) ^ s < a ^ s + u ^ s := by
  have hau : 0 < a + u := by linarith
  have hp := Real.rpow_lt_rpow_of_exponent_gt (div_pos ha hau) ((div_lt_one hau).mpr (by linarith))
    hs1
  have hq := Real.rpow_lt_rpow_of_exponent_gt (div_pos hu hau) ((div_lt_one hau).mpr (by linarith))
    hs1
  rw [Real.rpow_one, Real.div_rpow ha.le hau.le] at hp
  rw [Real.rpow_one, Real.div_rpow hu.le hau.le] at hq
  have hsum : 1 < (a ^ s + u ^ s) / (a + u) ^ s := by
    rw [add_div]; linarith [show a / (a + u) + u / (a + u) = 1 by rw [← add_div, div_self hau.ne']]
  exact (one_lt_div (Real.rpow_pos_of_pos hau s)).mp hsum

private lemma two_rpow_neg_mul_two_rpow (s : ℝ) : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ s = 1 := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]

private lemma two_rpow_neg_le_of_sub_Icc {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) {a b u v : ℝ}
    (hab : a < b) (huv : u < v)
    (hμ : digitMeasure n l (Set.Icc a b) = digitMeasure n l (Set.Icc u v))
    (hlen : b - a ≤ 2 * (v - u)) (h1 : 1 ≤ digitDensity n l (Set.Icc u v)) :
    (2 : ℝ) ^ (-digitDim n l) ≤ digitDensity n l (Set.Icc a b) := by
  have hs_pos : 0 < digitDim n l := digitDim_pos hn (lt_of_lt_of_le hn hl.le)
  rw [digitDensity_def, Real.diam_Icc huv.le,
    one_le_div (Real.rpow_pos_of_pos (sub_pos.mpr huv) _)] at h1
  have hpow : (b - a) ^ digitDim n l ≤ (2 : ℝ) ^ digitDim n l * (v - u) ^ digitDim n l := by
    rw [← Real.mul_rpow (by norm_num) (sub_nonneg.mpr huv.le)]
    exact Real.rpow_le_rpow (sub_nonneg.mpr hab.le) hlen hs_pos.le
  rw [digitDensity_def, hμ, Real.diam_Icc hab.le,
    le_div_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hab) _)]
  calc (2 : ℝ) ^ (-digitDim n l) * (b - a) ^ digitDim n l
      ≤ (2 : ℝ) ^ (-digitDim n l) * ((2 : ℝ) ^ digitDim n l * (v - u) ^ digitDim n l) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos (by norm_num) _).le
    _ = (v - u) ^ digitDim n l := by rw [← mul_assoc, two_rpow_neg_mul_two_rpow, one_mul]
    _ ≤ (digitMeasure n l (Set.Icc u v)).toReal := h1

end PrivateHelpers

/-! ### Section 1: Blow-Up Reduction for Centered Subintervals -/

section CenteredBlowUp

/-- If $U \subseteq \phi_i([0, 1])$ is a closed interval centered in $C(n, l)$, then its blow-up
$\phi_i^{-1}(U)$ is also a closed interval centered in $C(n, l)$. -/
theorem isCenteredSubinterval_preimage_digitIFS {n l : ℕ} (hn : 2 ≤ n) (hl : n < l)
    {i : Fin n} {U : Set ℝ} (hU : IsCenteredSubinterval (digitCantorSet n l) U)
    (hsub : U ⊆ basicInterval n l [i]) :
    IsCenteredSubinterval (digitCantorSet n l) (digitIFS n l i ⁻¹' U) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  obtain ⟨a, b, _, hab, _, hc, rfl⟩ := isCenteredSubinterval_iff.mp hU
  rw [basicInterval_singleton_eq_Icc hl1] at hsub
  have ha_ge : (i : ℝ) / l ≤ a := (hsub (Set.left_mem_Icc.mpr hab.le)).1
  have hb_le : b ≤ ((i : ℝ) + 1) / l := (hsub (Set.right_mem_Icc.mpr hab.le)).2
  let a' : ℝ := (l : ℝ) * a - i; let b' : ℝ := (l : ℝ) * b - i
  have hc_mem : (a' + b') / 2 ∈ digitCantorSet n l := by
    have hc_eq : (a + b) / 2 = digitIFS n l i ((a' + b') / 2) := by
      rw [digitIFS_apply]; dsimp [a', b']; field_simp [hl_pos.ne']; ring
    rw [digitCantorSet_eq_iUnion_digitIFS (by omega) hl1 hl.le] at hc
    obtain ⟨j, y, hy, hjy⟩ := Set.mem_iUnion.mp hc
    have hy_sub := digitCantorSet_subset_Icc_zero_digitSup (by omega) hl1 hl.le hy
    have hr1 := digitSup_lt_one hl1 hl
    have hci : (i : ℝ) / l < (y + j) / l ∧ (y + j) / l < ((i : ℝ) + 1) / l := by
      have : (y + j) / l = (a + b) / 2 := by simpa [digitIFS_apply] using hjy
      rw [this]; exact ⟨by linarith, by linarith⟩
    have hji : j = i := Fin.ext <| by
      have h1 : (j : ℕ) < (i : ℕ) + 1 := by
        exact_mod_cast (by
          have := (div_lt_div_iff_of_pos_right hl_pos).mp hci.2; linarith [hy_sub.1]
          : (j : ℝ) < (i : ℝ) + 1)
      have h2 : (i : ℕ) < (j : ℕ) + 1 := by
        exact_mod_cast (by
          have := (div_lt_div_iff_of_pos_right hl_pos).mp hci.1; linarith [hy_sub.2]
          : (i : ℝ) < (j : ℝ) + 1)
      omega
    subst hji
    have heq : y = (a' + b') / 2 := by
      rw [hc_eq, digitIFS_apply, digitIFS_apply] at hjy
      have := mul_right_cancel₀ (inv_ne_zero hl_pos.ne') (by simpa [div_eq_mul_inv] using hjy)
      linarith
    exact heq ▸ hy
  refine isCenteredSubinterval_iff.mpr ⟨a', b',
    by have := (div_le_iff₀ hl_pos).mp ha_ge; dsimp [a']; linarith,
    by dsimp [a', b']; nlinarith,
    by have := (le_div_iff₀ hl_pos).mp hb_le; dsimp [b']; linarith, hc_mem, ?_⟩
  ext x; simp only [Set.mem_preimage, Set.mem_Icc, digitIFS_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by have := (le_div_iff₀ hl_pos).mp h1; dsimp [a']; linarith,
      by have := (div_le_iff₀ hl_pos).mp h2; dsimp [b']; linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(le_div_iff₀ hl_pos).mpr (by dsimp [a'] at h1; linarith),
      (div_le_iff₀ hl_pos).mpr (by dsimp [b'] at h2; linarith)⟩⟩

/-- If $U \subseteq \phi_i([0, 1])$, then $\phi_i^{-1}(U)$ has the same density as $U$. -/
theorem digitDensity_preimage_digitIFS {n l : ℕ} (hn : 2 ≤ n) (hl : n < l)
    {i : Fin n} {U : Set ℝ} (hsub : U ⊆ basicInterval n l [i]) :
    digitDensity n l (digitIFS n l i ⁻¹' U) = digitDensity n l U := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have hpre_sub : digitIFS n l i ⁻¹' U ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ by
    have hmem := hsub hx
    rw [basicInterval_singleton_eq_Icc hl1, Set.mem_Icc, digitIFS_apply] at hmem
    exact ⟨by have := (div_le_div_iff_of_pos_right hl_pos).mp hmem.1; linarith,
      by have := (div_le_div_iff_of_pos_right hl_pos).mp hmem.2; linarith⟩
  have himg : digitIFS n l i '' (digitIFS n l i ⁻¹' U) = U :=
    Set.image_preimage_eq_iff.mpr fun y _ ↦
      ⟨(l : ℝ) * y - i, by rw [digitIFS_apply]; field_simp [hl_pos.ne']; ring⟩
  conv_rhs => rw [← himg]
  exact (digitDensity_image_digitIFS (by omega) hl1 hl.le i hpre_sub).symm

private lemma exists_centeredSubinterval_not_subset_basicInterval {n l : ℕ} (hn : 2 ≤ n)
    (hl : n < l) {U : Set ℝ} (hU : IsCenteredSubinterval (digitCantorSet n l) U) :
    ∃ V : Set ℝ, IsCenteredSubinterval (digitCantorSet n l) V ∧
      (∀ i : Fin n, ¬ V ⊆ basicInterval n l [i]) ∧ digitDensity n l V = digitDensity n l U := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have hstep : ∀ M : ℕ, ∀ W : Set ℝ, IsCenteredSubinterval (digitCantorSet n l) W →
      1 < (l : ℝ) ^ M * Metric.diam W →
      ∃ V : Set ℝ, IsCenteredSubinterval (digitCantorSet n l) V ∧
        (∀ i : Fin n, ¬ V ⊆ basicInterval n l [i]) ∧ digitDensity n l V = digitDensity n l W := by
    intro M; induction M with
    | zero =>
      intro W hW hlt
      have hle : Metric.diam W ≤ 1 :=
        (Metric.diam_mono hW.isSubintervalIcc.subset_Icc (Metric.isBounded_Icc 0 1)).trans_eq
          (by rw [Real.diam_Icc zero_le_one, sub_zero])
      rw [pow_zero, one_mul] at hlt; linarith
    | succ M ih =>
      intro W hW hlt
      by_cases hall : ∀ i : Fin n, ¬ W ⊆ basicInterval n l [i]
      · exact ⟨W, hW, hall, rfl⟩
      · push Not at hall; obtain ⟨i, hi⟩ := hall
        let W' := digitIFS n l i ⁻¹' W
        have hW' := isCenteredSubinterval_preimage_digitIFS hn hl hW hi
        have himg : digitIFS n l i '' W' = W := Set.image_preimage_eq_iff.mpr fun y _ ↦
          ⟨(l : ℝ) * y - i, by rw [digitIFS_apply]; field_simp [hl_pos.ne']; ring⟩
        have hdiam : Metric.diam W = (l : ℝ)⁻¹ * Metric.diam W' := by
          have hd := diam_wordMap_digitIFS_image hl1 [i]
            ((Metric.isBounded_Icc 0 1).subset hW'.isSubintervalIcc.subset_Icc)
          rwa [Dynamics.wordMap_singleton, himg, List.length_singleton, pow_one] at hd
        have hlt' : 1 < (l : ℝ) ^ M * Metric.diam W' := by
          rw [hdiam, pow_succ] at hlt
          linarith [show (l : ℝ) ^ M * (l : ℝ) * ((l : ℝ)⁻¹ * Metric.diam W') =
            (l : ℝ) ^ M * Metric.diam W' by field_simp [hl_pos.ne']]
        obtain ⟨V, hV, hV_not, hV_eq⟩ := ih W' hW' hlt'
        exact ⟨V, hV, hV_not, hV_eq.trans (digitDensity_preimage_digitIFS hn hl hi)⟩
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (Metric.diam U)⁻¹ (by exact_mod_cast hl1 : (1 : ℝ) < l)
  exact hstep M U hU (by rwa [inv_lt_iff_one_lt_mul₀ hU.isSubintervalIcc.diam_pos] at hM)

/-- Minimal centered density depends only on centered closed subintervals not contained in any
level-one basic interval. -/
theorem minimalCenteredDensity_eq_sInf_not_subset_basicInterval {n l : ℕ} (hn : 2 ≤ n)
    (hl : n < l) :
    minimalCenteredDensity n l =
      sInf (digitDensity n l ''
        {U : Set ℝ | IsCenteredSubinterval (digitCantorSet n l) U ∧
          ∀ i : Fin n, ¬ U ⊆ basicInterval n l [i]}) := by
  rw [minimalCenteredDensity_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨V, ⟨hV, _⟩, h⟩ ↦ ⟨V, hV, h⟩⟩
  rintro ⟨U, hU, rfl⟩
  obtain ⟨V, hV, hV_not, hV_eq⟩ := exists_centeredSubinterval_not_subset_basicInterval hn hl hU
  exact ⟨V, ⟨hV, hV_not⟩, hV_eq⟩

end CenteredBlowUp

/-! ### Section 2: Packing Witness Interval and Upper Bound -/

section PackingWitness

/-- The explicit centered subinterval $[r(n, l) - l^{-1}, r(n, l) + l^{-1}]$ achieving density
$2^{-s(n, l)}$. -/
noncomputable def packingWitnessInterval (n l : ℕ) : Set ℝ :=
  Set.Icc (digitSup n l - (l : ℝ)⁻¹) (digitSup n l + (l : ℝ)⁻¹)

lemma packingWitnessInterval_def (n l : ℕ) :
    packingWitnessInterval n l =
      Set.Icc (digitSup n l - (l : ℝ)⁻¹) (digitSup n l + (l : ℝ)⁻¹) := by rfl

/-- The witness interval $[r(n, l) - l^{-1}, r(n, l) + l^{-1}]$ is a centered closed subinterval
of $[0, 1]$ centered in $C(n, l)$. -/
theorem isCenteredSubinterval_packingWitnessInterval {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    IsCenteredSubinterval (digitCantorSet n l) (packingWitnessInterval n l) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have hinv_pos : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.mpr hl_pos
  have hb : digitSup n l + (l : ℝ)⁻¹ ≤ 1 := by
    have hnl : (n : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt hl
    have hdiv : (n : ℝ) / l + (l : ℝ)⁻¹ ≤ 1 := by
      rw [inv_eq_one_div, ← add_div, div_le_one hl_pos]; exact hnl
    linarith [digitSup_lt_div hl1 hl]
  refine isCenteredSubinterval_iff.mpr
    ⟨digitSup n l - (l : ℝ)⁻¹, digitSup n l + (l : ℝ)⁻¹,
      sub_nonneg.mpr (inv_lt_digitSup hn hl1).le, by linarith, hb, ?_,
      packingWitnessInterval_def n l⟩
  rw [show ((digitSup n l - (l : ℝ)⁻¹) + (digitSup n l + (l : ℝ)⁻¹)) / 2 = digitSup n l by ring]
  exact digitSup_mem_digitCantorSet (by omega) hl1 hl.le

/-- The left half $[r(n, l) - l^{-1}, r(n, l)]$ of the packing witness interval has $\mu$-measure
$n^{-1}$. -/
theorem digitMeasure_Icc_sub_inv_digitSup {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    digitMeasure n l (Set.Icc (digitSup n l - (l : ℝ)⁻¹) (digitSup n l)) = (n : ℝ≥0∞)⁻¹ := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  let iPrev : Fin n := ⟨n - 2, by omega⟩; let iLast : Fin n := ⟨n - 1, by omega⟩
  have hfix := digitIFSMap_digitSup (show 0 < n by omega) hl1; rw [digitIFSMap_apply] at hfix
  have hcast_prev : ((iPrev : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - 1 := by
    dsimp [iPrev]; rw [Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n)]; norm_num; ring
  have hleft : digitSup n l - (l : ℝ)⁻¹ = (((iPrev : ℕ) : ℝ) + digitSup n l) / l := by
    rw [hcast_prev, inv_eq_one_div]
    linarith [show (((n - 1 : ℕ) : ℝ) - 1 + digitSup n l) / l =
      (digitSup n l + ((n - 1 : ℕ) : ℝ)) / l - 1 / l by ring]
  have hmid : (((iPrev : ℕ) : ℝ) + 1) / l = ((iLast : ℕ) : ℝ) / l := by
    rw [hcast_prev]; dsimp [iLast]; ring
  have hright : (((iLast : ℕ) : ℝ) + digitSup n l) / l = digitSup n l := by
    dsimp [iLast]; rw [add_comm]; exact hfix
  have hle1 : digitSup n l - (l : ℝ)⁻¹ ≤ ((iLast : ℕ) : ℝ) / l := by
    rw [hleft, ← hmid]
    exact div_le_div_of_nonneg_right (by linarith [digitSup_lt_one hl1 hl]) hl_pos.le
  have hle2 : ((iLast : ℕ) : ℝ) / l ≤ digitSup n l := by
    rw [← hright]; exact div_le_div_of_nonneg_right (by linarith [digitSup_pos hn hl1]) hl_pos.le
  rw [digitMeasure_Icc_add hn hl.le hle1 hle2, hleft, ← hmid,
    digitMeasure_levelOneGap hn hl iPrev, zero_add, hmid, ← hright,
    ← levelOneBlock_eq_Icc hl1 iLast, digitMeasure_levelOneBlock hn hl iLast]

/-- Exact density of the packing witness interval:
$d([r(n, l) - l^{-1}, r(n, l) + l^{-1}]) = 2^{-s(n, l)}$. -/
theorem digitDensity_packingWitnessInterval {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    digitDensity n l (packingWitnessInterval n l) = (2 : ℝ) ^ (-digitDim n l) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hinv_pos : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast zero_lt_one.trans hl1)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show 0 < n by omega).ne'
  have hmeas : digitMeasure n l (packingWitnessInterval n l) = (n : ℝ≥0∞)⁻¹ := by
    rw [packingWitnessInterval_def,
      digitMeasure_Icc_add hn hl.le (b := digitSup n l) (by linarith) (by linarith),
      digitMeasure_Icc_sub_inv_digitSup hn hl, digitMeasure_Icc_digitSup_right hn hl, add_zero]
  have hdiam : Metric.diam (packingWitnessInterval n l) = 2 * (l : ℝ)⁻¹ := by
    rw [packingWitnessInterval_def, Real.diam_Icc (by linarith)]; ring
  rw [digitDensity_def, hmeas, hdiam, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Real.mul_rpow (by norm_num) hinv_pos.le, inv_rpow_digitDim (by omega) hl1,
    mul_comm ((2 : ℝ) ^ _), div_mul_eq_div_div, div_self (inv_ne_zero hn_ne), one_div,
    Real.rpow_neg (by norm_num)]

/-- Upper bound $d_{\mathrm{mc}} \le 2^{-s(n, l)}$ on the minimal centered density. -/
theorem minimalCenteredDensity_le {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    minimalCenteredDensity n l ≤ (2 : ℝ) ^ (-digitDim n l) := by
  rw [minimalCenteredDensity_def]
  exact csInf_le (bddBelow_centeredSubinterval_digitDensity n l)
    ⟨packingWitnessInterval n l, isCenteredSubinterval_packingWitnessInterval hn hl,
      digitDensity_packingWitnessInterval hn hl⟩

end PackingWitness

/-! ### Section 3: Boundary Subinterval Density Lower Bounds -/

section BoundaryIntervalBounds

private lemma continuous_digitMeasure_Icc_zero {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    Continuous (fun y : ℝ ↦ (digitMeasure n l (Set.Icc (0 : ℝ) y)).toReal) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have _ := isProbabilityMeasure_digitMeasure (show 0 < n by omega) hl1
  have _ := nullSingletonClass_digitMeasure hn hl.le
  let F : ℝ → ℝ := fun y ↦ (digitMeasure n l (Set.Icc (0 : ℝ) y)).toReal
  have hF_mono : Monotone F := fun _ _ hxy ↦
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Icc_subset_Icc_right hxy))
  have hinv_small : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ((k : ℝ) + 1)⁻¹ ≤ δ := fun δ hδ ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
    exact ⟨k, (inv_le_comm₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) hδ).mpr (by linarith)⟩
  rw [continuous_iff_continuousAt]; intro y₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hleft : Tendsto (fun k : ℕ ↦ F (y₀ - ((k : ℝ) + 1)⁻¹)) atTop (𝓝 (F y₀)) := by
    have hU : (⋃ k : ℕ, Set.Icc (0 : ℝ) (y₀ - ((k : ℝ) + 1)⁻¹)) = Set.Ico (0 : ℝ) y₀ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ico]
      refine ⟨fun ⟨_, hx0, hxk⟩ ↦ ⟨hx0, lt_of_le_of_lt hxk (sub_lt_self y₀ (by positivity))⟩,
        fun ⟨hx0, hxy⟩ ↦ ?_⟩
      obtain ⟨k, hk⟩ := hinv_small (y₀ - x) (sub_pos.mpr hxy)
      exact ⟨k, hx0, by linarith⟩
    have hm : Monotone (fun k : ℕ ↦ Set.Icc (0 : ℝ) (y₀ - ((k : ℝ) + 1)⁻¹)) := fun a b hab ↦
      Set.Icc_subset_Icc_right (sub_le_sub_left (inv_anti₀ (by positivity : (0 : ℝ) < (a : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hab 1 : (a : ℝ) + 1 ≤ (b : ℝ) + 1)) y₀)
    have hμ_eq : digitMeasure n l (Set.Ico (0 : ℝ) y₀) = digitMeasure n l (Set.Icc (0 : ℝ) y₀) :=
      le_antisymm (measure_mono Set.Ico_subset_Icc_self)
        ((measure_mono (s := Set.Icc (0 : ℝ) y₀) (t := Set.Ico (0 : ℝ) y₀ ∪ {y₀}) fun _ hx ↦
          (lt_or_eq_of_le hx.2).imp (fun h ↦ ⟨hx.1, h⟩) id).trans
          ((measure_union_le (Set.Ico (0 : ℝ) y₀) {y₀}).trans
            (by rw [measure_singleton, add_zero])))
    have ht := tendsto_measure_iUnion_atTop (μ := digitMeasure n l) hm; rw [hU, hμ_eq] at ht
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht
  have hright : Tendsto (fun k : ℕ ↦ F (y₀ + ((k : ℝ) + 1)⁻¹)) atTop (𝓝 (F y₀)) := by
    have hI : (⋂ k : ℕ, Set.Icc (0 : ℝ) (y₀ + ((k : ℝ) + 1)⁻¹)) = Set.Icc (0 : ℝ) y₀ := by
      ext x; simp only [Set.mem_iInter, Set.mem_Icc]
      refine ⟨fun h ↦ ⟨(h 0).1, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩,
        fun hx k ↦ ⟨hx.1, le_trans hx.2 (le_add_of_nonneg_right (by positivity))⟩⟩
      obtain ⟨k, hk⟩ := hinv_small δ hδ; exact (h k).2.trans (by linarith)
    have ha : Antitone (fun k : ℕ ↦ Set.Icc (0 : ℝ) (y₀ + ((k : ℝ) + 1)⁻¹)) := fun a b hab ↦
      Set.Icc_subset_Icc_right (add_le_add_right (inv_anti₀ (by positivity : (0 : ℝ) < (a : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hab 1 : (a : ℝ) + 1 ≤ (b : ℝ) + 1)) y₀)
    have ht := tendsto_measure_iInter_atTop (μ := digitMeasure n l)
      (fun _ ↦ measurableSet_Icc.nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
    rw [hI] at ht; exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hleft ε hε
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hright ε hε
  refine ⟨min (((k₁ : ℝ) + 1)⁻¹) (((k₂ : ℝ) + 1)⁻¹), lt_min (by positivity) (by positivity),
    fun y hy ↦ ?_⟩
  have h1 := hk₁ k₁ le_rfl; have h2 := hk₂ k₂ le_rfl
  rw [Real.dist_eq, abs_lt] at hy h1 h2; rw [Real.dist_eq, abs_lt]
  have hlo := hF_mono (show y₀ - ((k₁ : ℝ) + 1)⁻¹ ≤ y by
    linarith [hy.1, min_le_left (((k₁ : ℝ) + 1)⁻¹) (((k₂ : ℝ) + 1)⁻¹)])
  have hhi := hF_mono (show y ≤ y₀ + ((k₂ : ℝ) + 1)⁻¹ by
    linarith [hy.2, min_le_right (((k₁ : ℝ) + 1)⁻¹) (((k₂ : ℝ) + 1)⁻¹)])
  exact ⟨by linarith, by linarith⟩

private lemma exists_scale_Icc_zero_mem {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) {y : ℝ}
    (hy0 : 0 < y) (hyr : y ≤ digitSup n l) :
    ∃ y' ∈ Set.Icc (digitSup n l / l) (digitSup n l),
      digitDensity n l (Set.Icc (0 : ℝ) y') = digitDensity n l (Set.Icc (0 : ℝ) y) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  classical
  have hex : ∃ m : ℕ, digitSup n l / l ≤ (l : ℝ) ^ m * y := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((digitSup n l / l) / y)
      (by exact_mod_cast hl1 : (1 : ℝ) < l)
    exact ⟨m, ((div_lt_iff₀ hy0).mp hm).le⟩
  let m := Nat.find hex
  have hm_le : (l : ℝ) ^ m * y ≤ digitSup n l := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hyr
    · have hlt := (lt_div_iff₀ hl_pos).mp
        (lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hpos zero_lt_one)))
      have hpow : (l : ℝ) ^ (m - 1) * (l : ℝ) = (l : ℝ) ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      linarith [show (l : ℝ) ^ m * y = (l : ℝ) ^ (m - 1) * y * l by rw [← hpow]; ring]
  refine ⟨(l : ℝ) ^ m * y, ⟨Nat.find_spec hex, hm_le⟩, ?_⟩
  let w : Dynamics.Word (Fin n) := List.replicate m ⟨0, by omega⟩
  have hval : digitWordVal l w = 0 := by
    dsimp [w]; induction m with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
  have himg : Dynamics.wordMap (digitIFS n l) w '' Set.Icc (0 : ℝ) ((l : ℝ) ^ m * y) =
      Set.Icc (0 : ℝ) y := by
    have hpow_pos : 0 < (l : ℝ) ^ m := pow_pos hl_pos m
    ext x; simp only [Set.mem_image, Set.mem_Icc, wordMap_digitIFS_eq, hval, add_zero,
      show w.length = m from List.length_replicate]
    refine ⟨?_, fun ⟨hx0, hxy⟩ ↦ ⟨(l : ℝ) ^ m * x,
      ⟨by positivity, mul_le_mul_of_nonneg_left hxy hpow_pos.le⟩,
      by rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]⟩⟩
    rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨by positivity, (mul_le_mul_of_nonneg_left ht1 (by positivity)).trans_eq
      (by rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul])⟩
  rw [← himg, digitDensity_image_wordMap (by omega) hl1 hl.le w
    (Set.Icc_subset_Icc_right (hm_le.trans (digitSup_lt_one hl1 hl).le))]

/-- Every initial subinterval $[0, y]$ with $0 < y \le r(n, l)$ has density at least $1$. -/
theorem one_le_digitDensity_Icc_zero {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) {y : ℝ}
    (hy0 : 0 < y) (hyr : y ≤ digitSup n l) :
    1 ≤ digitDensity n l (Set.Icc (0 : ℝ) y) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have hr_pos : 0 < digitSup n l := digitSup_pos hn hl1
  have hs_pos : 0 < digitDim n l := digitDim_pos hn hl1
  have hs_lt : digitDim n l < 1 := digitDim_lt_one hl1 hl
  let g : ℝ → ℝ := fun t ↦ digitDensity n l (Set.Icc (0 : ℝ) t)
  have hg_eq : ∀ t : ℝ, 0 < t → g t = (digitMeasure n l (Set.Icc (0 : ℝ) t)).toReal /
      t ^ digitDim n l := fun t ht ↦ by
    dsimp [g]; rw [digitDensity_def, Real.diam_Icc ht.le, sub_zero]
  have hg_cont : ContinuousOn g (Set.Icc (digitSup n l / l) (digitSup n l)) := by
    refine ContinuousOn.congr
      (f := fun t : ℝ ↦ (digitMeasure n l (Set.Icc (0 : ℝ) t)).toReal / t ^ digitDim n l) ?_
      fun t ht ↦ hg_eq t (lt_of_lt_of_le (div_pos hr_pos hl_pos) ht.1)
    exact (continuous_digitMeasure_Icc_zero hn hl).continuousOn.div
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl
        (lt_of_lt_of_le (div_pos hr_pos hl_pos) ht.1).ne')
      fun t ht ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le (div_pos hr_pos hl_pos) ht.1) _).ne'
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨digitSup n l, div_le_self hr_pos.le (by exact_mod_cast hl1.le), le_rfl⟩ hg_cont
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (div_pos hr_pos hl_pos) hy₀_mem.1
  have hy₀_global : ∀ t : ℝ, 0 < t → t ≤ digitSup n l → g y₀ ≤ g t := fun t ht0 htr ↦ by
    obtain ⟨t', ht'_mem, ht'_eq⟩ := exists_scale_Icc_zero_mem hn hl ht0 htr
    exact (hy₀_min ht'_mem).trans_eq ht'_eq
  have h1l_le : (l : ℝ)⁻¹ ≤ y₀ := by
    by_contra hlt; push Not at hlt
    have hnull : digitMeasure n l (Set.Icc y₀ (l : ℝ)⁻¹) = 0 :=
      measure_mono_null (Set.Icc_subset_Icc (by simpa using hy₀_mem.1) (by simp [one_div]))
        (digitMeasure_levelOneGap hn hl ⟨0, by omega⟩)
    have h1 := digitMeasure_Icc_zero_div hn hl (show 1 ≤ n by omega)
    simp only [Nat.cast_one, one_mul, one_div] at h1
    have hμ_eq : digitMeasure n l (Set.Icc (0 : ℝ) y₀) = (n : ℝ≥0∞)⁻¹ := by
      have hadd := digitMeasure_Icc_add hn hl.le hy₀_pos.le hlt.le
      rw [hnull, add_zero] at hadd; exact hadd.symm.trans h1
    have hgl : g (l : ℝ)⁻¹ < g y₀ := by
      rw [hg_eq _ (inv_pos.mpr hl_pos), hg_eq _ hy₀_pos, hμ_eq, h1,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
      exact div_lt_div_of_pos_left (inv_pos.mpr (by exact_mod_cast (show 0 < n by omega)))
        (Real.rpow_pos_of_pos hy₀_pos _) (Real.rpow_lt_rpow hy₀_pos.le hlt hs_pos)
    linarith [hy₀_global (l : ℝ)⁻¹ (inv_pos.mpr hl_pos) (inv_lt_digitSup hn hl1).le]
  let i : ℕ := ⌊(l : ℝ) * y₀⌋₊
  have hi_ge : 1 ≤ i := Nat.le_floor <| by
    have := mul_le_mul_of_nonneg_left h1l_le hl_pos.le
    rw [mul_inv_cancel₀ hl_pos.ne'] at this; simpa using this
  have hi_lt : i < n := by
    have hmul := (lt_div_iff₀ hl_pos).mp (lt_of_le_of_lt hy₀_mem.2 (digitSup_lt_div hl1 hl))
    have hlt_r : (i : ℝ) < n :=
      lt_of_le_of_lt (Nat.floor_le (by positivity)) (by linarith)
    exact_mod_cast hlt_r
  have ha_le : (i : ℝ) / l ≤ y₀ :=
    (div_le_iff₀ hl_pos).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
  have hb_gt : y₀ < ((i : ℝ) + 1) / l :=
    (lt_div_iff₀ hl_pos).mpr (by rw [mul_comm]; exact Nat.lt_floor_add_one _)
  have hy₀_eq : y₀ = (i : ℝ) / l := by
    by_contra hne_eq
    have ha_lt : (i : ℝ) / l < y₀ := lt_of_le_of_ne ha_le (Ne.symm hne_eq)
    by_cases hgap : ((i : ℝ) + digitSup n l) / l < y₀
    · have hfix := digitIFSMap_digitSup (show 0 < n by omega) hl1
      rw [digitIFSMap_apply, add_comm] at hfix
      have hi_lt_last : i + 1 < n := by
        by_contra hge; rw [show i = n - 1 by omega, hfix] at hgap; linarith [hy₀_mem.2]
      have hnext_le : ((i : ℝ) + 1) / l ≤ digitSup n l := by
        have hle : (i : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_sub_one_of_lt hi_lt_last
        rw [← hfix]; exact div_le_div_of_nonneg_right (by linarith) hl_pos.le
      have hμ_eq : digitMeasure n l (Set.Icc (0 : ℝ) y₀) =
          digitMeasure n l (Set.Icc (0 : ℝ) (((i : ℝ) + 1) / l)) := by
        have hnull := measure_mono_null (Set.Icc_subset_Icc hgap.le le_rfl)
          (digitMeasure_levelOneGap hn hl ⟨i, hi_lt⟩)
        rw [digitMeasure_Icc_add hn hl.le hy₀_pos.le hb_gt.le, hnull, add_zero]
      have hμ_pos : 0 < (digitMeasure n l (Set.Icc (0 : ℝ) (((i : ℝ) + 1) / l))).toReal := by
        have hdiv := digitMeasure_Icc_zero_div hn hl (show i + 1 ≤ n by omega)
        rw [Nat.cast_add, Nat.cast_one] at hdiv
        rw [hdiv, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast]; positivity
      have hlt_g : g (((i : ℝ) + 1) / l) < g y₀ := by
        rw [hg_eq _ (by positivity), hg_eq _ hy₀_pos, hμ_eq]
        exact div_lt_div_of_pos_left hμ_pos (Real.rpow_pos_of_pos hy₀_pos _)
          (Real.rpow_lt_rpow hy₀_pos.le hb_gt hs_pos)
      linarith [hy₀_global (((i : ℝ) + 1) / l) (by positivity) hnext_le]
    · push Not at hgap; let a : ℝ := (i : ℝ) / l; let u : ℝ := y₀ - a
      have ha_pos : 0 < a := div_pos (by exact_mod_cast hi_ge) hl_pos
      have hu_pos : 0 < u := sub_pos.mpr ha_lt
      have hlu_le : (l : ℝ) * u ≤ digitSup n l := by
        have := (le_div_iff₀ hl_pos).mp hgap; dsimp [u, a]; field_simp [hl_pos.ne'] at this ⊢
        linarith
      have himg_u : digitIFS n l ⟨i, hi_lt⟩ '' Set.Icc (0 : ℝ) ((l : ℝ) * u) = Set.Icc a y₀ := by
        rw [digitIFS_image_Icc hl1, digitIFS_apply, digitIFS_apply, zero_add]
        congr 1; dsimp [u, a]; field_simp [hl_pos.ne']; ring
      have hdens_u : digitDensity n l (Set.Icc a y₀) = g ((l : ℝ) * u) := by
        dsimp [g]; rw [← himg_u, digitDensity_image_digitIFS (by omega) hl1 hl.le ⟨i, hi_lt⟩
          (Set.Icc_subset_Icc_right (hlu_le.trans (digitSup_lt_one hl1 hl).le))]
      have hμ_add : (digitMeasure n l (Set.Icc (0 : ℝ) y₀)).toReal =
          (digitMeasure n l (Set.Icc (0 : ℝ) a)).toReal +
            (digitMeasure n l (Set.Icc a y₀)).toReal := by
        have _ := isProbabilityMeasure_digitMeasure (show 0 < n by omega) hl1
        rw [digitMeasure_Icc_add hn hl.le ha_pos.le ha_lt.le,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hgy₀_pos : 0 < g y₀ := by
        rw [hg_eq _ hy₀_pos, hμ_add]
        have hpos_a : 0 < (digitMeasure n l (Set.Icc (0 : ℝ) a)).toReal := by
          dsimp [a]; rw [digitMeasure_Icc_zero_div hn hl hi_lt.le, ENNReal.toReal_mul,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; positivity
        exact div_pos (add_pos_of_pos_of_nonneg hpos_a ENNReal.toReal_nonneg)
          (Real.rpow_pos_of_pos hy₀_pos _)
      have hga : g y₀ * a ^ digitDim n l ≤ (digitMeasure n l (Set.Icc (0 : ℝ) a)).toReal := by
        have h := hy₀_global a ha_pos (ha_lt.le.trans hy₀_mem.2)
        rwa [hg_eq a ha_pos, le_div_iff₀ (Real.rpow_pos_of_pos ha_pos _)] at h
      have hgu : g y₀ * u ^ digitDim n l ≤ (digitMeasure n l (Set.Icc a y₀)).toReal := by
        have h := (hy₀_global ((l : ℝ) * u) (mul_pos hl_pos hu_pos) hlu_le).trans_eq hdens_u.symm
        rwa [digitDensity_def, Real.diam_Icc ha_lt.le,
          le_div_iff₀ (Real.rpow_pos_of_pos hu_pos _)] at h
      have hsubadd : y₀ ^ digitDim n l < a ^ digitDim n l + u ^ digitDim n l := by
        rw [show y₀ = a + u by dsimp [u]; ring]; exact rpow_add_lt_add_rpow hs_lt ha_pos hu_pos
      have heq_y₀ : (digitMeasure n l (Set.Icc (0 : ℝ) y₀)).toReal = g y₀ * y₀ ^ digitDim n l := by
        rw [hg_eq _ hy₀_pos, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy₀_pos _).ne']
      nlinarith
  have h1_le_y₀ : 1 ≤ g y₀ := by
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi_ge
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [hy₀_eq, hg_eq _ (div_pos hi_pos hl_pos), digitMeasure_Icc_zero_div hn hl hi_lt.le,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Real.div_rpow (Nat.cast_nonneg i) hl_pos.le, rpow_digitDim (by omega) hl1,
      show (i : ℝ) * (n : ℝ)⁻¹ / ((i : ℝ) ^ digitDim n l / (n : ℝ)) =
        (i : ℝ) ^ (1 - digitDim n l) by
        rw [Real.rpow_sub hi_pos, Real.rpow_one]
        field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hi_pos _).ne']]
    exact Real.one_le_rpow (by exact_mod_cast hi_ge) (sub_nonneg.mpr hs_lt.le)
  exact h1_le_y₀.trans (hy₀_global y hy0 hyr)

/-- Every terminal subinterval $[x, r(n, l)]$ with $0 \le x < r(n, l)$ has density at least $1$. -/
theorem one_le_digitDensity_Icc_digitSup {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) {x : ℝ}
    (hx0 : 0 ≤ x) (hxr : x < digitSup n l) :
    1 ≤ digitDensity n l (Set.Icc x (digitSup n l)) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have himg : (fun t ↦ digitSup n l - t) '' Set.Icc (0 : ℝ) (digitSup n l - x) =
      Set.Icc x (digitSup n l) := by
    ext z; simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨by rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
      fun ⟨hz1, hz2⟩ ↦ ⟨digitSup n l - z, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [← himg, digitDensity_image_reflection (by omega) hl1]
  exact one_le_digitDensity_Icc_zero hn hl (sub_pos.mpr hxr) (sub_le_self _ hx0)

/-- Combined boundary subinterval density lower bounds: $d([0, y]) \ge 1$ for $0 < y \le r(n, l)$
and $d([x, r(n, l)]) \ge 1$ for $0 \le x < r(n, l)$. -/
theorem one_le_digitDensity_Icc_zero_and_digitSup {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    (∀ y : ℝ, 0 < y → y ≤ digitSup n l → 1 ≤ digitDensity n l (Set.Icc (0 : ℝ) y)) ∧
      (∀ x : ℝ, 0 ≤ x → x < digitSup n l → 1 ≤ digitDensity n l (Set.Icc x (digitSup n l))) :=
  ⟨fun _ hy0 hyr ↦ one_le_digitDensity_Icc_zero hn hl hy0 hyr,
    fun _ hx0 hxr ↦ one_le_digitDensity_Icc_digitSup hn hl hx0 hxr⟩

end BoundaryIntervalBounds

/-! ### Section 4: Minimal Centered Density Lower Bound and Exact Value -/

section MinimalCenteredDensityLowerBound

private noncomputable def hitBlocks (n l : ℕ) (a b : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j : Fin n ↦ (Set.Ioo a b ∩ levelOneBlock n l j).Nonempty)

private lemma mem_hitBlocks_iff {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) {a b : ℝ} (hab : a < b)
    (j : Fin n) :
    j ∈ hitBlocks n l a b ↔ a < ((j : ℝ) + digitSup n l) / l ∧ (j : ℝ) / l < b := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have hr_pos : 0 < digitSup n l := digitSup_pos hn hl1
  classical
  simp only [hitBlocks, Finset.mem_filter, Finset.mem_univ, true_and, levelOneBlock_eq_Icc hl1,
    Set.Nonempty, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc]
  refine ⟨fun ⟨_, ⟨hax, hxb⟩, h1, h2⟩ ↦ ⟨lt_of_lt_of_le hax h2, lt_of_le_of_lt h1 hxb⟩,
    fun ⟨h1, h2⟩ ↦ ?_⟩
  have hlt : max a ((j : ℝ) / l) < min b (((j : ℝ) + digitSup n l) / l) :=
    max_lt (lt_min hab h1) (lt_min h2 (div_lt_div_of_pos_right (by linarith) hl_pos))
  exact ⟨(max a ((j : ℝ) / l) + min b (((j : ℝ) + digitSup n l) / l)) / 2,
    ⟨by linarith [le_max_left a ((j : ℝ) / l)],
      by linarith [min_le_left b (((j : ℝ) + digitSup n l) / l)]⟩,
    by linarith [le_max_right a ((j : ℝ) / l)],
    by linarith [min_le_right b (((j : ℝ) + digitSup n l) / l)]⟩

private lemma reflection_levelOneBlock {n l : ℕ} (hl : 1 < l) (j : Fin n) :
    (fun t ↦ digitSup n l - t) '' levelOneBlock n l j = levelOneBlock n l (Fin.rev j) := by
  have hrev : n - 1 - (j : ℕ) = (Fin.rev j : ℕ) := by rw [Fin.val_rev]; omega
  ext y; simp only [levelOneBlock, Set.mem_image, Set.mem_Icc, digitIFS_eq_digitIFSMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, ⟨hx0, hxr⟩, rfl⟩, rfl⟩
    exact ⟨digitSup n l - x, ⟨by linarith, by linarith⟩, by
      rw [← hrev, ← digitSup_sub_digitIFSMap hl j.isLt x]⟩
  · rintro ⟨x, ⟨hx0, hxr⟩, rfl⟩
    exact ⟨digitIFSMap l j (digitSup n l - x),
      ⟨digitSup n l - x, ⟨by linarith, by linarith⟩, rfl⟩, by
      rw [digitSup_sub_digitIFSMap hl j.isLt, sub_sub_cancel, hrev]⟩

private lemma hitBlocks_reflection {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) {a b : ℝ} (hab : a < b) :
    hitBlocks n l (digitSup n l - b) (digitSup n l - a) = (hitBlocks n l a b).image Fin.rev := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hrev_eq : ∀ k : Fin n,
      (digitSup n l - ((k : ℝ) + digitSup n l) / l = ((Fin.rev k : ℕ) : ℝ) / l) ∧
      (digitSup n l - (k : ℝ) / l = (((Fin.rev k : ℕ) : ℝ) + digitSup n l) / l) := fun k ↦ by
    have hrev : n - 1 - (k : ℕ) = (Fin.rev k : ℕ) := by rw [Fin.val_rev]; omega
    have h1 := digitSup_sub_digitIFSMap (n := n) hl1 k.isLt (digitSup n l)
    have h2 := digitSup_sub_digitIFSMap (n := n) hl1 k.isLt 0
    simp only [digitIFSMap_apply, sub_self, zero_add, sub_zero, hrev] at h1 h2
    exact ⟨by rw [add_comm (k : ℝ)]; exact h1, by rw [add_comm ((Fin.rev k : ℕ) : ℝ)]; exact h2⟩
  ext j; rw [Finset.mem_image, mem_hitBlocks_iff hn hl (sub_lt_sub_left hab _)]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Fin.rev j, (mem_hitBlocks_iff hn hl hab _).mpr ?_, Fin.rev_rev j⟩,
    fun ⟨k, hk, hkj⟩ ↦ ?_⟩
  · have hr := hrev_eq j; exact ⟨by linarith, by linarith⟩
  · subst hkj; rw [mem_hitBlocks_iff hn hl hab] at hk; have hr := hrev_eq k
    exact ⟨by linarith, by linarith⟩

private lemma digitMeasure_Icc_eq_of_hitBlocks_singleton {n l : ℕ} (hn : 2 ≤ n) (hl : n < l)
    {a b : ℝ} {m : Fin n} (hS : hitBlocks n l a b = {m}) :
    digitMeasure n l (Set.Icc a b) = digitMeasure n l (Set.Icc a b ∩ levelOneBlock n l m) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le; have _ := nullSingletonClass_digitMeasure hn hl.le
  refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
  have hsub : Set.Icc a b ⊆
      (Set.Icc a b ∩ levelOneBlock n l m) ∪ ((digitCantorSet n l)ᶜ ∪ ({a} ∪ {b})) := by
    intro x hx; by_cases hxC : x ∈ digitCantorSet n l
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp
        (digitCantorSet_subset_iUnion_levelOneBlock (by omega) hl1 hl.le hxC)
      by_cases hjm : j = m
      · exact Or.inl ⟨hx, hjm ▸ hj⟩
      · right; right; by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxb : x = b
          · exact Or.inr hxb
          · exfalso
            have hj_mem : j ∈ hitBlocks n l a b := by
              classical
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
                ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩, hj⟩⟩
            exact hjm (Finset.mem_singleton.mp (hS ▸ hj_mem))
    · exact Or.inr (Or.inl hxC)
  have hnull : digitMeasure n l ((digitCantorSet n l)ᶜ ∪ ({a} ∪ {b})) = 0 :=
    measure_union_null (digitMeasure_digitCantorSet_compl (by omega) hl1 hl.le)
      (measure_union_null (measure_singleton a) (measure_singleton b))
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))

private lemma prev_blockRight_le_left {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) {a b : ℝ}
    (hab : a < b) {j : Fin n} (hj_pos : 0 < (j : ℕ)) (hL_lt_b : (j : ℝ) / l < b)
    (hj_min : ∀ k ∈ hitBlocks n l a b, j ≤ k) :
    ((j : ℝ) - 1 + digitSup n l) / l ≤ a := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans (lt_of_lt_of_le hn hl.le)
  let jPrev : Fin n := ⟨(j : ℕ) - 1, by omega⟩
  have hjPrev_not : jPrev ∉ hitBlocks n l a b := fun hmem ↦
    not_lt.mpr (hj_min jPrev hmem) (show jPrev < j by simp [Fin.lt_def, jPrev]; omega)
  have hcast : ((jPrev : ℕ) : ℝ) = (j : ℝ) - 1 := by
    dsimp [jPrev]; rw [Nat.cast_sub hj_pos, Nat.cast_one]
  have hLprev_lt_b : ((jPrev : ℕ) : ℝ) / l < b :=
    lt_trans (div_lt_div_of_pos_right (by rw [hcast]; linarith) hl_pos) hL_lt_b
  have hnot := mt (mem_hitBlocks_iff hn hl hab jPrev).mpr hjPrev_not; push Not at hnot
  rw [← hcast]
  exact by_contra fun hgt ↦ not_le.mpr hLprev_lt_b (hnot (lt_of_not_ge hgt))

private lemma one_le_digitDensity_Icc_to_blockRight {n l : ℕ} (hn : 2 ≤ n) (hl : n < l)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) {j : Fin n} (hj_in : j ∈ hitBlocks n l a b)
    (hj_min : ∀ k ∈ hitBlocks n l a b, j ≤ k) :
    1 ≤ digitDensity n l (Set.Icc a (((j : ℝ) + digitSup n l) / l)) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have ⟨ha_lt_R, hL_lt_b⟩ := (mem_hitBlocks_iff hn hl hab j).mp hj_in
  by_cases hL : (j : ℝ) / l ≤ a
  · have hxa0 : 0 ≤ (l : ℝ) * a - j := by have := (div_le_iff₀ hl_pos).mp hL; linarith
    have hxa_lt : (l : ℝ) * a - j < digitSup n l := by
      have := (lt_div_iff₀ hl_pos).mp ha_lt_R; linarith
    have himg : digitIFS n l j '' Set.Icc ((l : ℝ) * a - j) (digitSup n l) =
        Set.Icc a (((j : ℝ) + digitSup n l) / l) := by
      rw [digitIFS_image_Icc hl1, digitIFS_apply, digitIFS_apply, add_comm (digitSup n l)]
      congr 1; field_simp [hl_pos.ne']; ring
    rw [← himg, digitDensity_image_digitIFS (by omega) hl1 hl.le j
        (Set.Icc_subset_Icc hxa0 (digitSup_lt_one hl1 hl).le)]
    exact one_le_digitDensity_Icc_digitSup hn hl hxa0 hxa_lt
  · push Not at hL
    have hj_pos : 0 < (j : ℕ) := by
      exact_mod_cast (by have := (lt_div_iff₀ hl_pos).mp (lt_of_le_of_lt ha0 hL); linarith
        : (0 : ℝ) < j)
    have hRprev := prev_blockRight_le_left hn hl hab hj_pos hL_lt_b hj_min
    have hlen_le : ((j : ℝ) + digitSup n l) / l - a ≤ (l : ℝ)⁻¹ := by
      rw [inv_eq_one_div]
      linarith [show ((j : ℝ) + digitSup n l) / l - ((j : ℝ) - 1 + digitSup n l) / l = 1 / l by
        ring]
    have hμ_ge : (n : ℝ)⁻¹ ≤
        (digitMeasure n l (Set.Icc a (((j : ℝ) + digitSup n l) / l))).toReal := by
      have _ := isProbabilityMeasure_digitMeasure (show 0 < n by omega) hl1
      have hmono := ENNReal.toReal_mono (measure_ne_top (digitMeasure n l) _)
        (measure_mono (show levelOneBlock n l j ⊆ Set.Icc a (((j : ℝ) + digitSup n l) / l) by
          rw [levelOneBlock_eq_Icc hl1]; exact Set.Icc_subset_Icc hL.le le_rfl))
      rwa [digitMeasure_levelOneBlock hn hl j, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hmono
    have hden_le : (((j : ℝ) + digitSup n l) / l - a) ^ digitDim n l ≤ (n : ℝ)⁻¹ := by
      rw [← inv_rpow_digitDim (by omega) hl1]
      exact Real.rpow_le_rpow (sub_nonneg.mpr ha_lt_R.le) hlen_le (digitDim_pos hn hl1).le
    rw [digitDensity_def, Real.diam_Icc ha_lt_R.le,
      one_le_div (Real.rpow_pos_of_pos (sub_pos.mpr ha_lt_R) _)]
    exact hden_le.trans hμ_ge

private lemma two_rpow_neg_digitDim_le_of_not_subset_basicInterval {n l : ℕ} (hn : 2 ≤ n)
    (hl : n < l) :
    ∀ k : ℕ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (a + b) / 2 ∈ digitCantorSet n l →
      (∀ i : Fin n, ¬ Set.Icc a b ⊆ basicInterval n l [i]) → (hitBlocks n l a b).card = k →
      (2 : ℝ) ^ (-digitDim n l) ≤ digitDensity n l (Set.Icc a b) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl.le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have hs_pos : 0 < digitDim n l := digitDim_pos hn hl1
  have hs_lt : digitDim n l < 1 := digitDim_lt_one hl1 hl
  have h2ns_pos : (0 : ℝ) < (2 : ℝ) ^ (-digitDim n l) := Real.rpow_pos_of_pos (by norm_num) _
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b ha0 hab hb1 hc hnot hcard
    obtain ⟨m, hm_mem⟩ := Set.mem_iUnion.mp
      (digitCantorSet_subset_iUnion_levelOneBlock (by omega) hl1 hl.le hc)
    have hm_Icc : (m : ℝ) / l ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ ((m : ℝ) + digitSup n l) / l := by
      rwa [levelOneBlock_eq_Icc hl1, Set.mem_Icc] at hm_mem
    have hm_hit : m ∈ hitBlocks n l a b :=
      (mem_hitBlocks_iff hn hl hab m).mpr ⟨by linarith, by linarith⟩
    have hne : (hitBlocks n l a b).Nonempty := ⟨m, hm_hit⟩
    rcases eq_or_lt_of_le (hcard ▸ Finset.one_le_card.mpr hne : 1 ≤ k) with rfl | hk2
    · -- Base case: `hitBlocks n l a b = {m}`
      have hS : hitBlocks n l a b = {m} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
        exact (Finset.mem_singleton.mp (hx ▸ hm_hit)) ▸ hx
      have hμ_eq := digitMeasure_Icc_eq_of_hitBlocks_singleton hn hl hS
      rw [levelOneBlock_eq_Icc hl1] at hμ_eq
      by_cases hL : (m : ℝ) / l ≤ a
      · have hR : ((m : ℝ) + digitSup n l) / l < b := by
          by_contra hle; push Not at hle; refine hnot m ?_
          rw [basicInterval_singleton_eq_Icc hl1]
          exact Set.Icc_subset_Icc hL (hle.trans (div_le_div_of_nonneg_right
            (by linarith [digitSup_lt_one hl1 hl]) hl_pos.le))
        rw [Set.Icc_inter_Icc, max_eq_left hL, min_eq_right hR.le] at hμ_eq
        exact two_rpow_neg_le_of_sub_Icc hn hl hab (by linarith [hm_Icc.2]) hμ_eq
          (by linarith [hm_Icc.2]) (one_le_digitDensity_Icc_to_blockRight hn hl ha0 hab hm_hit
            fun j hj ↦ (Finset.mem_singleton.mp (hS ▸ hj)).symm.le)
      · push Not at hL
        by_cases hR : b ≤ ((m : ℝ) + digitSup n l) / l
        · rw [Set.Icc_inter_Icc, max_eq_right hL.le, min_eq_left hR] at hμ_eq
          have hL_lt_b : (m : ℝ) / l < b := by linarith [hm_Icc.1]
          have hlb_pos : 0 < (l : ℝ) * b - m := by
            have := (div_lt_iff₀ hl_pos).mp hL_lt_b; linarith
          have hlb_le : (l : ℝ) * b - m ≤ digitSup n l := by
            have := (le_div_iff₀ hl_pos).mp hR; linarith
          have himg : digitIFS n l m '' Set.Icc (0 : ℝ) ((l : ℝ) * b - m) =
              Set.Icc ((m : ℝ) / l) b := by
            rw [digitIFS_image_Icc hl1, digitIFS_apply, digitIFS_apply, zero_add]
            congr 1; field_simp [hl_pos.ne']; ring
          refine two_rpow_neg_le_of_sub_Icc hn hl hab hL_lt_b hμ_eq (by linarith [hm_Icc.1]) ?_
          rw [← himg, digitDensity_image_digitIFS (by omega) hl1 hl.le m
            (Set.Icc_subset_Icc le_rfl (hlb_le.trans (digitSup_lt_one hl1 hl).le))]
          exact one_le_digitDensity_Icc_zero hn hl hlb_pos hlb_le
        · push Not at hR
          rw [Set.Icc_inter_Icc, max_eq_right hL.le, min_eq_right hR.le,
            ← levelOneBlock_eq_Icc hl1, digitMeasure_levelOneBlock hn hl m] at hμ_eq
          have hm_pos : 0 < (m : ℕ) := by
            exact_mod_cast (by have := (lt_div_iff₀ hl_pos).mp (lt_of_le_of_lt ha0 hL); linarith
              : (0 : ℝ) < m)
          have hRprev := prev_blockRight_le_left hn hl hab hm_pos (by linarith [hm_Icc.1])
            fun j hj ↦ (Finset.mem_singleton.mp (hS ▸ hj)).symm.le
          have hlen : b - a ≤ 2 * (l : ℝ)⁻¹ := by
            rw [inv_eq_one_div]
            linarith [hm_Icc.2, show ((m : ℝ) + digitSup n l) / l -
              ((m : ℝ) - 1 + digitSup n l) / l = 1 / l by ring]
          have hpow : (b - a) ^ digitDim n l ≤ (2 : ℝ) ^ digitDim n l * (n : ℝ)⁻¹ := by
            rw [← inv_rpow_digitDim (by omega) hl1, ← Real.mul_rpow (by norm_num) (by positivity)]
            exact Real.rpow_le_rpow (sub_nonneg.mpr hab.le) hlen hs_pos.le
          rw [digitDensity_def, hμ_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Real.diam_Icc hab.le, le_div_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hab) _)]
          calc (2 : ℝ) ^ (-digitDim n l) * (b - a) ^ digitDim n l
              ≤ (2 : ℝ) ^ (-digitDim n l) * ((2 : ℝ) ^ digitDim n l * (n : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left hpow h2ns_pos.le
            _ = (n : ℝ)⁻¹ := by rw [← mul_assoc, two_rpow_neg_mul_two_rpow, one_mul]
    · -- Inductive step: `2 ≤ k`
      have caseA : ∀ (a₁ b₁ : ℝ) (m₁ : Fin n) (hne₁ : (hitBlocks n l a₁ b₁).Nonempty),
          0 ≤ a₁ → a₁ < b₁ → b₁ ≤ 1 → (a₁ + b₁) / 2 ∈ digitCantorSet n l →
          (a₁ + b₁) / 2 ∈ levelOneBlock n l m₁ → (hitBlocks n l a₁ b₁).card = k →
          (hitBlocks n l a₁ b₁).min' hne₁ < m₁ →
          (2 : ℝ) ^ (-digitDim n l) ≤ digitDensity n l (Set.Icc a₁ b₁) := by
        intro a₁ b₁ m₁ hne₁ ha₁ hab₁ hb₁ hc₁ hm₁ hcard₁ hlt_min
        let j := (hitBlocks n l a₁ b₁).min' hne₁
        have hj_in : j ∈ hitBlocks n l a₁ b₁ := Finset.min'_mem _ hne₁
        have hm₁_Icc : (m₁ : ℝ) / l ≤ (a₁ + b₁) / 2 ∧
            (a₁ + b₁) / 2 ≤ ((m₁ : ℝ) + digitSup n l) / l := by
          rwa [levelOneBlock_eq_Icc hl1, Set.mem_Icc] at hm₁
        let Rj : ℝ := ((j : ℝ) + digitSup n l) / l; let c₁ : ℝ := (a₁ + b₁) / 2
        let wR : ℝ := 2 * c₁ - Rj
        have ha₁_lt_Rj : a₁ < Rj := ((mem_hitBlocks_iff hn hl hab₁ j).mp hj_in).1
        have hj1 : (j : ℝ) + 1 ≤ m₁ := by exact_mod_cast Nat.succ_le_of_lt hlt_min
        have hRj_lt_c₁ : Rj < c₁ := lt_of_lt_of_le (div_lt_div_of_pos_right
          (by linarith [digitSup_lt_one hl1 hl]) hl_pos) hm₁_Icc.1
        have hW_lt : Rj < wR := by dsimp [wR]; linarith
        have hW_lt_b₁ : wR < b₁ := by dsimp [wR, c₁]; linarith
        have hW_not : ∀ i : Fin n, ¬ Set.Icc Rj wR ⊆ basicInterval n l [i] := fun i hsub ↦ by
          rw [basicInterval_singleton_eq_Icc hl1] at hsub
          have h1 := (div_le_div_iff_of_pos_right hl_pos).mp
            (hsub (Set.left_mem_Icc.mpr hW_lt.le)).1
          have hgt : ((j : ℝ) + 1) / l < wR := by
            have := div_le_div_of_nonneg_right hj1 hl_pos.le
            dsimp [wR, c₁] at hRj_lt_c₁ ⊢; linarith [hm₁_Icc.1, hRj_lt_c₁]
          have h2 := (div_lt_div_iff_of_pos_right hl_pos).mp
            (lt_of_lt_of_le hgt (hsub (Set.right_mem_Icc.mpr hW_lt.le)).2)
          have h1' : (i : ℕ) < (j : ℕ) + 1 := by
            exact_mod_cast (by linarith [digitSup_lt_one hl1 hl] : (i : ℝ) < (j : ℝ) + 1)
          have h2' : (j : ℕ) < (i : ℕ) := by exact_mod_cast (by linarith : (j : ℝ) < i)
          omega
        have hW_card : (hitBlocks n l Rj wR).card < k := hcard₁ ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ by
            rw [mem_hitBlocks_iff hn hl hW_lt] at ht
            exact (mem_hitBlocks_iff hn hl hab₁ t).mpr ⟨lt_trans ha₁_lt_Rj ht.1,
              lt_trans ht.2 hW_lt_b₁⟩,
            fun heq ↦ lt_irrefl Rj ((mem_hitBlocks_iff hn hl hW_lt j).mp (heq.symm ▸ hj_in)).1⟩)
        have hW_dens := ih _ hW_card Rj wR (le_trans ha₁ ha₁_lt_Rj.le) hW_lt
          (le_trans hW_lt_b₁.le hb₁)
          (by rw [show (Rj + wR) / 2 = c₁ by dsimp [wR]; ring]; exact hc₁) hW_not rfl
        have hL_dens := one_le_digitDensity_Icc_to_blockRight hn hl ha₁ hab₁ hj_in
          (fun t ht ↦ Finset.min'_le _ t ht)
        let u : ℝ := Rj - a₁; let v : ℝ := wR - Rj
        have hu_pos : 0 < u := sub_pos.mpr ha₁_lt_Rj; have hv_pos : 0 < v := sub_pos.mpr hW_lt
        have hsubadd : (b₁ - a₁) ^ digitDim n l ≤
            (2 : ℝ) ^ digitDim n l * u ^ digitDim n l + v ^ digitDim n l := by
          rw [show b₁ - a₁ = 2 * u + v by dsimp [u, v, wR, c₁]; ring,
            ← Real.mul_rpow (by norm_num) hu_pos.le]
          exact (rpow_add_lt_add_rpow hs_lt (mul_pos (by norm_num) hu_pos) hv_pos).le
        have hμ_ge : (digitMeasure n l (Set.Icc a₁ Rj)).toReal +
            (digitMeasure n l (Set.Icc Rj wR)).toReal ≤
            (digitMeasure n l (Set.Icc a₁ b₁)).toReal := by
          have _ := isProbabilityMeasure_digitMeasure (show 0 < n by omega) hl1
          rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            ← digitMeasure_Icc_add hn hl.le ha₁_lt_Rj.le hW_lt.le]
          exact ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (Set.Icc_subset_Icc_right hW_lt_b₁.le))
        rw [digitDensity_def, Real.diam_Icc ha₁_lt_Rj.le,
          one_le_div (Real.rpow_pos_of_pos hu_pos _)] at hL_dens
        rw [digitDensity_def, Real.diam_Icc hW_lt.le,
          le_div_iff₀ (Real.rpow_pos_of_pos hv_pos _)] at hW_dens
        rw [digitDensity_def, Real.diam_Icc hab₁.le,
          le_div_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hab₁) _)]
        calc (2 : ℝ) ^ (-digitDim n l) * (b₁ - a₁) ^ digitDim n l
            ≤ (2 : ℝ) ^ (-digitDim n l) * ((2 : ℝ) ^ digitDim n l * u ^ digitDim n l +
                v ^ digitDim n l) := mul_le_mul_of_nonneg_left hsubadd h2ns_pos.le
          _ = u ^ digitDim n l + (2 : ℝ) ^ (-digitDim n l) * v ^ digitDim n l := by
              rw [mul_add, ← mul_assoc, two_rpow_neg_mul_two_rpow, one_mul]
          _ ≤ (digitMeasure n l (Set.Icc a₁ Rj)).toReal +
                (digitMeasure n l (Set.Icc Rj wR)).toReal := add_le_add hL_dens hW_dens
          _ ≤ (digitMeasure n l (Set.Icc a₁ b₁)).toReal := hμ_ge
      rcases lt_or_eq_of_le (Finset.min'_le _ m hm_hit) with hlt_min | heq_min
      · exact caseA a b m hne ha0 hab hb1 hc hm_mem hcard hlt_min
      · -- Case B: `m = j_min < j_max`, reflect via `t ↦ r - t`
        let jMax := (hitBlocks n l a b).max' hne
        have hm_lt_max : m < jMax := lt_of_le_of_ne (Finset.le_max' _ m hm_hit) fun heq ↦ by
          have hsub : hitBlocks n l a b ⊆ {m} := fun t ht ↦ Finset.mem_singleton.mpr <|
            le_antisymm ((Finset.le_max' _ t ht).trans_eq heq.symm)
              (heq_min.symm.trans_le (Finset.min'_le _ t ht))
          have : k ≤ 1 := hcard ▸ (Finset.card_le_card hsub).trans_eq (Finset.card_singleton m)
          omega
        have hb_le_r : b ≤ digitSup n l := by
          rcases Nat.eq_zero_or_pos (m : ℕ) with hm0 | hm_pos
          · have hc_le : (a + b) / 2 ≤ digitSup n l / l := by simpa [hm0] using hm_Icc.2
            have h2div : 2 * (digitSup n l / l) ≤ digitSup n l := by
              rw [show 2 * (digitSup n l / l) = digitSup n l * (2 / l) by ring]
              exact mul_le_of_le_one_right (digitSup_pos hn hl1).le
                ((div_le_one hl_pos).mpr (by exact_mod_cast (show 2 ≤ l by omega)))
            linarith
          · have hRprev := prev_blockRight_le_left hn hl hab hm_pos (by linarith [hm_Icc.1])
              (fun t ht ↦ heq_min ▸ Finset.min'_le _ t ht)
            have hm1_le : (m : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show (m : ℕ) + 1 ≤ n - 1 by
                have := Nat.succ_le_of_lt hm_lt_max; have := jMax.isLt; omega)
            have hfix := digitIFSMap_digitSup (show 0 < n by omega) hl1
            rw [digitIFSMap_apply, add_comm] at hfix
            have htop : ((m : ℝ) + 1 + digitSup n l) / l ≤ digitSup n l := by
              rw [← hfix]; exact div_le_div_of_nonneg_right (by linarith) hl_pos.le
            linarith [hm_Icc.2, show 2 * (((m : ℝ) + digitSup n l) / l) -
              ((m : ℝ) - 1 + digitSup n l) / l = ((m : ℝ) + 1 + digitSup n l) / l by ring]
        let a' : ℝ := digitSup n l - b; let b' : ℝ := digitSup n l - a
        have himg_ref : (fun t ↦ digitSup n l - t) '' Set.Icc a b = Set.Icc a' b' := by
          ext z; simp only [Set.mem_image, Set.mem_Icc]
          exact ⟨by
              rintro ⟨t, ⟨h1, h2⟩, rfl⟩
              exact ⟨by dsimp [a']; linarith, by dsimp [b']; linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨digitSup n l - z,
              ⟨by dsimp [b'] at h2; linarith, by dsimp [a'] at h1; linarith⟩, by ring⟩⟩
        rw [← digitDensity_image_reflection (by omega) hl1 (Set.Icc a b), himg_ref]
        have hS' := hitBlocks_reflection hn hl hab
        have hne' : (hitBlocks n l a' b').Nonempty := hS' ▸ hne.image Fin.rev
        have hmid_eq : (a' + b') / 2 = digitSup n l - (a + b) / 2 := by dsimp [a', b']; ring
        refine caseA a' b' (Fin.rev m) hne' (sub_nonneg.mpr hb_le_r) (sub_lt_sub_left hab _)
          (le_trans (sub_le_self _ ha0) (digitSup_lt_one hl1 hl).le)
          (hmid_eq ▸ (digitCantorSet_reflection_iff (by omega) hl1 hl.le).mp hc)
          (by rw [hmid_eq, ← reflection_levelOneBlock hl1 m]; exact Set.mem_image_of_mem _ hm_mem)
          (by rw [hS', Finset.card_image_of_injective _ Fin.rev_injective, hcard]) ?_
        have hrev_lt : Fin.rev jMax < Fin.rev m := by
          simp only [Fin.lt_def, Fin.val_rev]; have := jMax.isLt; have := m.isLt; omega
        exact lt_of_le_of_lt
          (Finset.min'_le _ _ (hS' ▸ Finset.mem_image_of_mem _ (Finset.max'_mem _ hne))) hrev_lt

/-- Every closed subinterval of $[0, 1]$ centered in $C(n, l)$ has density at least
$2^{-s(n, l)}$. -/
theorem two_rpow_neg_digitDim_le_digitDensity_of_isCenteredSubinterval {n l : ℕ} (hn : 2 ≤ n)
    (hl : n < l) {U : Set ℝ} (hU : IsCenteredSubinterval (digitCantorSet n l) U) :
    (2 : ℝ) ^ (-digitDim n l) ≤ digitDensity n l U := by
  obtain ⟨V, hV, hV_not, hV_eq⟩ := exists_centeredSubinterval_not_subset_basicInterval hn hl hU
  obtain ⟨a, b, ha, hab, hb, hc, rfl⟩ := isCenteredSubinterval_iff.mp hV
  rw [← hV_eq]
  exact two_rpow_neg_digitDim_le_of_not_subset_basicInterval hn hl _ a b ha hab hb hc hV_not rfl

/-- Lower bound $2^{-s(n, l)} \le d_{\mathrm{mc}}$ on the minimal centered density. -/
theorem two_rpow_neg_digitDim_le_minimalCenteredDensity {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    (2 : ℝ) ^ (-digitDim n l) ≤ minimalCenteredDensity n l := by
  rw [minimalCenteredDensity_def]
  refine le_csInf
    ⟨_, packingWitnessInterval n l, isCenteredSubinterval_packingWitnessInterval hn hl, rfl⟩ ?_
  rintro _ ⟨U, hU, rfl⟩
  exact two_rpow_neg_digitDim_le_digitDensity_of_isCenteredSubinterval hn hl hU

/-- Exact evaluation $d_{\mathrm{mc}} = 2^{-s(n, l)}$ of the minimal centered density. -/
theorem minimalCenteredDensity_eq {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    minimalCenteredDensity n l = (2 : ℝ) ^ (-digitDim n l) :=
  le_antisymm (minimalCenteredDensity_le hn hl)
    (two_rpow_neg_digitDim_le_minimalCenteredDensity hn hl)

/-- The minimal centered density is attained as the least element of the centered-subinterval
density set, witnessed by `packingWitnessInterval n l`. -/
theorem isLeast_minimalCenteredDensity {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    IsLeast
      (digitDensity n l '' {U : Set ℝ | IsCenteredSubinterval (digitCantorSet n l) U})
      (minimalCenteredDensity n l) := by
  refine ⟨⟨packingWitnessInterval n l, isCenteredSubinterval_packingWitnessInterval hn hl,
    (digitDensity_packingWitnessInterval hn hl).trans (minimalCenteredDensity_eq hn hl).symm⟩, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  exact (minimalCenteredDensity_eq hn hl).trans_le
    (two_rpow_neg_digitDim_le_digitDensity_of_isCenteredSubinterval hn hl hU)

end MinimalCenteredDensityLowerBound

end Papers.arxiv_2204_04725

end
