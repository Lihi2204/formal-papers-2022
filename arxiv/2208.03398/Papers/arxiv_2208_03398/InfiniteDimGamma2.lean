module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Geometric Approach For
   Majorizing Measures", arXiv:2208.03398, https://arxiv.org/abs/2208.03398. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03398.InfiniteDimSetup
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Infinite Dimensionality of `ℓ¹(ℕ)` and Divergence of `γ₂` on `conv(counterSet)`

This module establishes the first core ingredient for refuting Section 5 Theorem 4 of Shih-Yu
Chang, *Geometric Approach For Majorizing Measures* (`arXiv:2208.03398`,
`GeometricApproach_GC_v2.tex`), using only standard Lean axioms.

## Main declarations

- `not_finiteDimensional_L1Seq`: verifies that `L1Seq = ℓ¹(ℕ, ℝ)` is infinite-dimensional.
- `ennrealGamma2_convexHull_counterSet_eq_top`: proves `γ₂(conv(counterSet)) = ∞` via
  exponentially large Hamming-separated finite coordinate averages in `conv(counterSet)`.
- `exists_finite_subset_convexHull_counterSet_gamma2_gt`: constructs finite subsets of
  `conv(counterSet)` with finite `ennrealGamma2` and arbitrarily large finite `gamma2`.

## Source correspondence

- `\label{sec:Infinite Dimensional T Discussions}` (`GeometricApproach_GC_v2.tex:467-528`):
  unboundedness of `γ₂(T_h)` needed for refuting `\label{thm:the existence of L}`.

## Mathematical notes

See `InfiniteDimRefutation.lean` and `README.md#formalization-notes` for the formal refutation of
Theorem 4 (`\label{thm:the existence of L}`).
-/

open scoped ENNReal NNReal Topology
open Filter Metric ProbabilityTheory Set

namespace Papers.arxiv_2208_03398

public section

/-- The sequence space `L1Seq = ℓ¹(ℕ, ℝ)` is not finite-dimensional. -/
theorem not_finiteDimensional_L1Seq : ¬ FiniteDimensional ℝ L1Seq := by
  intro hfin
  have : ProperSpace L1Seq := FiniteDimensional.proper ℝ L1Seq
  have hcomp : IsCompact (closedBall (0 : L1Seq) 1) := isCompact_closedBall 0 1
  have hmem : ∀ n : ℕ, l1Basis n ∈ closedBall (0 : L1Seq) 1 := fun n ↦ by
    rw [mem_closedBall_zero_iff, norm_l1Basis]
  obtain ⟨x, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
  have hdist : ∀ i j : ℕ, i ≠ j → dist (l1Basis i) (l1Basis j) = 2 := by
    intro i j hij
    rw [dist_eq_norm, norm_sub_l1_eq_tsum]
    have hsplit : (∑' k : ℕ, |l1Basis i k - l1Basis j k|) =
        ∑ k ∈ ({i, j} : Finset ℕ), |l1Basis i k - l1Basis j k| := by
      refine tsum_eq_sum fun k hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [l1Basis_apply, hk.1, hk.2]
    rw [hsplit, Finset.sum_pair hij]
    simp only [l1Basis_apply, ↓reduceIte, hij, hij.symm]
    norm_num
  have hcauchy : CauchySeq (fun k : ℕ ↦ l1Basis (φ k)) := hφ_lim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
  have hne : φ N ≠ φ (N + 1) := hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
  have hlt : dist (l1Basis (φ N)) (l1Basis (φ (N + 1))) < 1 :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [hdist _ _ hne] at hlt
  norm_num at hlt

private lemma summable_abs_sub_l1 (x y : L1Seq) :
    Summable (fun i : ℕ ↦ |x i - y i|) := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  have h := lp.memℓp (x - y)
  rw [memℓp_gen_iff hp] at h
  simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h

private lemma lp_sum_apply {α : Type*} (s : Finset α) (f : α → L1Seq) (i : ℕ) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private noncomputable def avgBasis (M : ℕ) (I : Finset (Fin M)) : L1Seq :=
  ((M : ℝ)⁻¹) • ∑ k ∈ I, seqA k • l1Basis (2 * (k : ℕ))

private lemma avgBasis_mem_convexHull {M : ℕ} (hM : 1 ≤ M) (I : Finset (Fin M)) :
    avgBasis M I ∈ convexHull ℝ counterSet := by
  classical
  let w : Fin M → ℝ := fun _ ↦ (M : ℝ)⁻¹
  let p : Fin M → L1Seq := fun k ↦ if k ∈ I then seqA k • l1Basis (2 * (k : ℕ)) else 0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin M)), 0 ≤ w k := fun _ _ ↦ by
    dsimp [w]; positivity
  have hw_sum : ∑ k : Fin M, w k = 1 := by
    simp [w, hM_pos.ne']
  have hp_mem : ∀ k ∈ (Finset.univ : Finset (Fin M)), p k ∈ counterSet := fun k _ ↦ by
    dsimp [p]
    split_ifs
    · exact mem_counterSet_iff.mpr (Or.inl (mem_counterT1_iff.mpr (Or.inr ⟨(k : ℕ), rfl⟩)))
    · exact zero_mem_counterSet
  have hcm : (Finset.univ : Finset (Fin M)).centerMass w p ∈ convexHull ℝ counterSet := by
    refine Convex.centerMass_mem (convex_convexHull ℝ counterSet) hw_nonneg ?_ ?_
    · rw [hw_sum]; exact zero_lt_one
    · intro k hk; exact subset_convexHull ℝ counterSet (hp_mem k hk)
  have heq : (Finset.univ : Finset (Fin M)).centerMass w p = avgBasis M I := by
    rw [Finset.centerMass, hw_sum, inv_one, one_smul, ← Finset.smul_sum]
    have hsum : ∑ k : Fin M, p k = ∑ k ∈ I, seqA k • l1Basis (2 * (k : ℕ)) := by
      simp only [p, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp
    rw [hsum]; rfl
  rwa [heq] at hcm

private lemma avgBasis_apply_even_lt {M : ℕ} (I : Finset (Fin M)) (j : Fin M) :
    avgBasis M I (2 * (j : ℕ)) = if j ∈ I then (M : ℝ)⁻¹ * seqA j else 0 := by
  classical
  rw [avgBasis, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp_sum_apply]
  have hsum : ∑ k ∈ I, (seqA k • l1Basis (2 * (k : ℕ))) (2 * (j : ℕ)) =
      if j ∈ I then seqA j else 0 := by
    have hterm : ∀ k ∈ I, (seqA k • l1Basis (2 * (k : ℕ))) (2 * (j : ℕ)) =
        if k = j then seqA k else 0 := fun k _ ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : 2 * (j : ℕ) ≠ 2 * (k : ℕ) := fun h ↦ hkj (Fin.ext (by omega))
        simp [hkj, hne]
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [hsum]
  split_ifs <;> simp

private lemma dist_avgBasis_ge {M : ℕ} (hM : 1 ≤ M) (I J : Finset (Fin M)) :
    ((symmDiff I J).card : ℝ) / (M : ℝ) * seqA (M - 1) ≤
      dist (avgBasis M I) (avgBasis M J) := by
  rw [dist_eq_norm, norm_sub_l1_eq_tsum]
  have hs := summable_abs_sub_l1 (avgBasis M I) (avgBasis M J)
  let emb : Fin M ↪ ℕ :=
    ⟨fun k : Fin M ↦ 2 * (k : ℕ), fun a b h ↦ Fin.ext (by dsimp at h; omega)⟩
  have hsum_le := hs.sum_le_tsum ((symmDiff I J).map emb) fun i _ ↦ abs_nonneg _
  rw [Finset.sum_map] at hsum_le
  have hterm : ∀ k ∈ symmDiff I J,
      (M : ℝ)⁻¹ * seqA (M - 1) ≤ |avgBasis M I (emb k) - avgBasis M J (emb k)| := by
    intro k hk
    change (M : ℝ)⁻¹ * seqA (M - 1) ≤ |avgBasis M I (2 * (k : ℕ)) - avgBasis M J (2 * (k : ℕ))|
    rw [avgBasis_apply_even_lt, avgBasis_apply_even_lt]
    have hA_le : seqA (M - 1) ≤ seqA k := seqA_anti (Nat.le_sub_one_of_lt k.isLt)
    have hM_nn : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
    rcases Finset.mem_symmDiff.mp hk with ⟨hkI, hkJ⟩ | ⟨hkJ, hkI⟩
    · simp only [hkI, ↓reduceIte, hkJ, sub_zero]
      rw [abs_of_nonneg (mul_nonneg hM_nn (seqA_pos _).le)]
      exact mul_le_mul_of_nonneg_left hA_le hM_nn
    · simp only [hkI, ↓reduceIte, hkJ, zero_sub, abs_neg]
      rw [abs_of_nonneg (mul_nonneg hM_nn (seqA_pos _).le)]
      exact mul_le_mul_of_nonneg_left hA_le hM_nn
  have hcard_le : ((symmDiff I J).card : ℝ) * ((M : ℝ)⁻¹ * seqA (M - 1)) ≤
      ∑ k ∈ symmDiff I J, |avgBasis M I (emb k) - avgBasis M J (emb k)| := by
    calc
      ((symmDiff I J).card : ℝ) * ((M : ℝ)⁻¹ * seqA (M - 1))
          = ∑ _k ∈ symmDiff I J, ((M : ℝ)⁻¹ * seqA (M - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ symmDiff I J, |avgBasis M I (emb k) - avgBasis M J (emb k)| :=
            Finset.sum_le_sum hterm
  have heq : ((symmDiff I J).card : ℝ) / (M : ℝ) * seqA (M - 1) =
      ((symmDiff I J).card : ℝ) * ((M : ℝ)⁻¹ * seqA (M - 1)) := by
    rw [div_eq_mul_inv]; ring
  rw [heq]
  exact hcard_le.trans hsum_le

private lemma exists_separated_convexHull_finset (h : ℕ) :
    ∃ S : Finset L1Seq, (S : Set L1Seq) ⊆ convexHull ℝ counterSet ∧
      admissibleCard h < S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        (1 / 16 : ℝ) * ((2 * (2 ^ h + 1) : ℕ) : ℝ) ^ (-(9 / 20 : ℝ)) < dist x y := by
  classical
  let M : ℕ := 2 * (2 ^ h + 1)
  have hM : 1 ≤ M := by
    dsimp [M]
    have hpow : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega
  obtain ⟨ℱ, hℱ_card, hℱ_sep⟩ := exists_hamming_separated_finset M
  have hdist : ∀ I ∈ ℱ, ∀ J ∈ ℱ, I ≠ J →
      (1 / 16 : ℝ) * (M : ℝ) ^ (-(9 / 20 : ℝ)) < dist (avgBasis M I) (avgBasis M J) := by
    intro I hI J hJ hIJ
    have hcard_gt : (M : ℝ) / 16 < ((symmDiff I J).card : ℝ) := by
      have hnat : M / 16 + 1 ≤ (symmDiff I J).card := hℱ_sep I hI J hJ hIJ
      have hdiv : (M : ℝ) / 16 < ((M / 16 + 1 : ℕ) : ℝ) := by
        have hlt : M < 16 * (M / 16 + 1) := Nat.lt_mul_div_succ M (by norm_num)
        have hltR : (M : ℝ) < 16 * ((M / 16 + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
      exact lt_of_lt_of_le hdiv (Nat.cast_le.mpr hnat)
    have hseq : seqA (M - 1) = (M : ℝ) ^ (-(9 / 20 : ℝ)) := by
      rw [seqA_def, Nat.cast_sub hM, Nat.cast_one, sub_add_cancel]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hmul : ((M : ℝ) / 16) / (M : ℝ) * (M : ℝ) ^ (-(9 / 20 : ℝ)) <
        ((symmDiff I J).card : ℝ) / (M : ℝ) * seqA (M - 1) := by
      rw [hseq]
      exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hcard_gt hM_pos)
        (Real.rpow_pos_of_pos hM_pos _)
    have hlhs : ((M : ℝ) / 16) / (M : ℝ) * (M : ℝ) ^ (-(9 / 20 : ℝ)) =
        (1 / 16 : ℝ) * (M : ℝ) ^ (-(9 / 20 : ℝ)) := by
      field_simp [hM_pos.ne']
    rw [hlhs] at hmul
    exact lt_of_lt_of_le hmul (dist_avgBasis_ge hM I J)
  have hinj : (ℱ : Set (Finset (Fin M))).InjOn (avgBasis M) := by
    intro I hI J hJ heq
    by_contra hIJ
    have hgt := hdist I hI J hJ hIJ
    rw [heq, dist_self] at hgt
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hpos : 0 < (1 / 16 : ℝ) * (M : ℝ) ^ (-(9 / 20 : ℝ)) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hM_pos _)
    linarith
  refine ⟨ℱ.image (avgBasis M), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨I, _, rfl⟩
    exact avgBasis_mem_convexHull hM I
  · rw [Finset.card_image_of_injOn hinj]
    have hhalf : M / 2 = 2 ^ h + 1 := Nat.mul_div_right (2 ^ h + 1) zero_lt_two
    rw [hhalf] at hℱ_card
    have hlt : admissibleCard h < 2 ^ (2 ^ h + 1) := by
      cases h with
      | zero => rw [admissibleCard_zero]; norm_num
      | succ k =>
        rw [admissibleCard_succ]
        exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    exact lt_of_lt_of_le hlt hℱ_card
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨I, hI, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨J, hJ, rfl⟩
    exact hdist I hI J hJ (fun hIJ ↦ hxy (by rw [hIJ]))

private lemma ennrealGamma2_lower_of_separated_finset {T : Set L1Seq} (h : ℕ) {S : Finset L1Seq}
    (hST : (S : Set L1Seq) ⊆ T) (hcard : admissibleCard h < S.card) {δ : ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2) * δ) ≤ ProbabilityTheory.ennrealGamma2 T dist := by
  refine le_iInf₂ fun A hA ↦ ?_
  have hmap : ∀ x ∈ S, cellOf A h x ∈ A h := fun x hx ↦ hA.cellOf_mem h (hST hx)
  have hlt : (A h).card < S.card := lt_of_le_of_lt (hA.card_le h) hcard
  obtain ⟨x, hxS, y, hyS, hxy_ne, hcell_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmap
  have hy_cell : y ∈ cellOf A h x := by
    rw [hcell_eq]
    exact hA.mem_cellOf_self h (hST hyS)
  have hx_cell : x ∈ cellOf A h x := hA.mem_cellOf_self h (hST hxS)
  have hdiam : ENNReal.ofReal δ ≤ quasiEDiam (dist : L1Seq → L1Seq → ℝ) (cellOf A h x) :=
    (ENNReal.ofReal_le_ofReal (hsep x hxS y hyS hxy_ne)).trans
      (ofReal_le_quasiEDiam hx_cell hy_cell)
  have hterm : ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2) * δ) ≤ ennrealCellCost dist A x := by
    rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos zero_lt_two _).le, ennrealCellCost_def]
    calc
      ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * ENNReal.ofReal δ
          ≤ ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam dist (cellOf A h x) := by
            gcongr
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * quasiEDiam dist (cellOf A k x) :=
            le_tsum (fun k : ℕ ↦
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * quasiEDiam dist (cellOf A k x)) h
  exact hterm.trans (le_iSup₂_of_le x (hST hxS) le_rfl)

private lemma sep_level_lower_bound (h : ℕ) :
    (1 / 16 : ℝ) * (2 : ℝ) ^ (-(9 / 10 : ℝ)) * (2 : ℝ) ^ ((h : ℝ) / 20) ≤
      (2 : ℝ) ^ ((h : ℝ) / 2) *
        ((1 / 16 : ℝ) * ((2 * (2 ^ h + 1) : ℕ) : ℝ) ^ (-(9 / 20 : ℝ))) := by
  have hM_le : ((2 * (2 ^ h + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (h + 2 : ℕ) := by
    have hnat : 2 * (2 ^ h + 1) ≤ 2 ^ (h + 2) := by
      have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      rw [pow_add]
      omega
    exact_mod_cast hnat
  have hM_pos : (0 : ℝ) < ((2 * (2 ^ h + 1) : ℕ) : ℝ) := by positivity
  have hrpow_ge : (2 : ℝ) ^ (-(9 / 20 : ℝ) * ((h + 2 : ℕ) : ℝ)) ≤
      ((2 * (2 ^ h + 1) : ℕ) : ℝ) ^ (-(9 / 20 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hM_pos hM_le (by norm_num : (-(9 / 20 : ℝ)) ≤ 0)
    have h2 : ((2 : ℝ) ^ (h + 2 : ℕ)) ^ (-(9 / 20 : ℝ)) =
        (2 : ℝ) ^ (-(9 / 20 : ℝ) * ((h + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      ring_nf
    rwa [h2] at h1
  have hexp : (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ (-(9 / 20 : ℝ) * ((h + 2 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-(9 / 10 : ℝ)) * (2 : ℝ) ^ ((h : ℝ) / 20) := by
    rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    congr 1
    push_cast
    ring
  calc
    (1 / 16 : ℝ) * (2 : ℝ) ^ (-(9 / 10 : ℝ)) * (2 : ℝ) ^ ((h : ℝ) / 20)
        = (1 / 16 : ℝ) * ((2 : ℝ) ^ ((h : ℝ) / 2) *
            (2 : ℝ) ^ (-(9 / 20 : ℝ) * ((h + 2 : ℕ) : ℝ))) := by
          rw [hexp]; ring
    _ ≤ (1 / 16 : ℝ) * ((2 : ℝ) ^ ((h : ℝ) / 2) *
            ((2 * (2 ^ h + 1) : ℕ) : ℝ) ^ (-(9 / 20 : ℝ))) := by
          gcongr
    _ = (2 : ℝ) ^ ((h : ℝ) / 2) *
          ((1 / 16 : ℝ) * ((2 * (2 ^ h + 1) : ℕ) : ℝ) ^ (-(9 / 20 : ℝ))) := by
          ring

private lemma tendsto_c0_pow_atTop :
    Tendsto (fun h : ℕ ↦ (1 / 16 : ℝ) * (2 : ℝ) ^ (-(9 / 10 : ℝ)) * (2 : ℝ) ^ ((h : ℝ) / 20))
      atTop atTop := by
  have h1 : Tendsto (fun h : ℕ ↦ (h : ℝ) / 20) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have h2 : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atTop atTop :=
    tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two
  exact (h2.comp h1).const_mul_atTop (by positivity)

/-- The Talagrand functional `γ₂` diverges on the convex hull of `counterSet`. -/
theorem ennrealGamma2_convexHull_counterSet_eq_top :
    ProbabilityTheory.ennrealGamma2 (convexHull ℝ counterSet) dist = ⊤ := by
  by_contra hne
  set v : ℝ := (ProbabilityTheory.ennrealGamma2 (convexHull ℝ counterSet) dist).toReal
  obtain ⟨h, hh⟩ := (tendsto_c0_pow_atTop.eventually_gt_atTop v).exists
  obtain ⟨S, hS_sub, hS_card, hS_sep⟩ := exists_separated_convexHull_finset h
  have hlow := ennrealGamma2_lower_of_separated_finset h hS_sub hS_card
    (fun x hx y hy hxy ↦ (hS_sep x hx y hy hxy).le)
  have hbound : ENNReal.ofReal ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(9 / 10 : ℝ)) *
      (2 : ℝ) ^ ((h : ℝ) / 20)) ≤ ENNReal.ofReal v := by
    refine (ENNReal.ofReal_le_ofReal (sep_level_lower_bound h)).trans ?_
    rwa [ENNReal.ofReal_toReal hne]
  have hle : (1 / 16 : ℝ) * (2 : ℝ) ^ (-(9 / 10 : ℝ)) * (2 : ℝ) ^ ((h : ℝ) / 20) ≤ v :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hbound
  linarith

/-- Finite subsets of `conv(counterSet)` achieve arbitrarily large finite values of `gamma2`. -/
theorem exists_finite_subset_convexHull_counterSet_gamma2_gt (B : ℝ) :
    ∃ S : Set L1Seq, S ⊆ convexHull ℝ counterSet ∧ S.Finite ∧
      ProbabilityTheory.ennrealGamma2 S dist < ⊤ ∧
      B < ProbabilityTheory.gamma2 S dist := by
  obtain ⟨h, hh⟩ := (tendsto_c0_pow_atTop.eventually_gt_atTop B).exists
  obtain ⟨S, hS_sub, hS_card, hS_sep⟩ := exists_separated_convexHull_finset h
  have hfin : ProbabilityTheory.ennrealGamma2 (S : Set L1Seq) dist < ⊤ :=
    isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite S.finite_toSet
  have hlow := ennrealGamma2_lower_of_separated_finset h (Subset.rfl : (S : Set L1Seq) ⊆ S)
    hS_card (fun x hx y hy hxy ↦ (hS_sep x hx y hy hxy).le)
  have hbound : ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2) *
      ((1 / 16 : ℝ) * ((2 * (2 ^ h + 1) : ℕ) : ℝ) ^ (-(9 / 20 : ℝ)))) ≤
      ENNReal.ofReal (ProbabilityTheory.gamma2 (S : Set L1Seq) dist) := by
    rwa [ProbabilityTheory.gamma2_def, ENNReal.ofReal_toReal hfin.ne]
  have hreal_low : (2 : ℝ) ^ ((h : ℝ) / 2) *
      ((1 / 16 : ℝ) * ((2 * (2 ^ h + 1) : ℕ) : ℝ) ^ (-(9 / 20 : ℝ))) ≤
      ProbabilityTheory.gamma2 (S : Set L1Seq) dist :=
    (ENNReal.ofReal_le_ofReal_iff (ProbabilityTheory.gamma2_nonneg _ _)).mp hbound
  refine ⟨(S : Set L1Seq), hS_sub, S.finite_toSet, hfin, ?_⟩
  exact lt_of_lt_of_le (hh.trans_le (sep_level_lower_bound h)) hreal_low

end

end Papers.arxiv_2208_03398
