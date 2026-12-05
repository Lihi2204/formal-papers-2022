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
public import Papers.arxiv_2208_03398.InfiniteDimGamma2
public import Papers.arxiv_2208_03398.InfiniteDimConvexCover
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Covering-Number Lower Bound and Refutation of Section 5

This module completes the formalization of Section 5 of Shih-Yu Chang,
*Geometric Approach For Majorizing Measures* (`arXiv:2208.03398`,
`GeometricApproach_GC_v2.tex`), using only standard Lean axioms.

## Main declarations

- `cLo`, `cLo_pos`, and `externalCoveringNumber_counterSet_lower`: lower bound
  `cLo * ε ^ (-5/3) ≤ log N_ext(counterSet, ε)` for `0 < ε ≤ 1/64` via Gilbert–Varshamov
  Hamming separation on odd coordinates.
- `coveringNumber_counterSet_ne_top` and `externalCoveringNumber_counterSet_ne_top`: finiteness
  of covering numbers on `counterSet`.
- `nonvacuity_counterSet_standing`: verifies all standing infinite-dimensional hypotheses on
  `(L1Seq, counterSet)`.
- `disproof_thm_the_existence_of_L`: formal refutation of Theorem 4
  (`\label{thm:the existence of L}`) with `f ε = C * ε ^ (-3/4)` integrable on
  `(0, diam counterSet]`, internal and external covering ratios `≤ f ε`, yet
  `γ₂(conv(counterSet)) = ∞`.

## Source correspondence

- `\label{thm:the existence of L}` (`GeometricApproach_GC_v2.tex:505-528`): refuted literally by
  `disproof_thm_the_existence_of_L`, with standing-hypothesis witness
  `nonvacuity_counterSet_standing`.

## Mathematical notes

Theorem 4 (`\label{thm:the existence of L}`, `GeometricApproach_GC_v2.tex:505-521`) is false in
infinite-dimensional Banach spaces: a compact set `counterSet ⊆ ℓ¹(ℕ)` of positive diameter and
finite positive `γ₂` can have `log N(conv T, ε) / log N(T, ε) ≤ C ε^(-3/4)` integrable on
`(0, diam T]` while `γ₂(conv T) = ∞`. No downstream results in `GeometricApproach_GC_v2.tex`
depend on Theorem 4. See `README.md#formalization-notes`.
-/

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Metric ProbabilityTheory Set

namespace Papers.arxiv_2208_03398

public section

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

private noncomputable def oddIndicator (M : ℕ) (I : Finset (Fin M)) : L1Seq :=
  ∑ k ∈ I, seqC (M - 1) • l1Basis (2 * (k : ℕ) + 1)

private lemma oddIndicator_apply_even {M : ℕ} (I : Finset (Fin M)) (k : ℕ) :
    oddIndicator M I (2 * k) = 0 := by
  classical
  rw [oddIndicator, lp_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply,
    ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma oddIndicator_apply_odd_lt {M : ℕ} (I : Finset (Fin M)) (j : Fin M) :
    oddIndicator M I (2 * (j : ℕ) + 1) = if j ∈ I then seqC (M - 1) else 0 := by
  classical
  rw [oddIndicator, lp_sum_apply]
  have hterm : ∀ k ∈ I, (seqC (M - 1) • l1Basis (2 * (k : ℕ) + 1)) (2 * (j : ℕ) + 1) =
      if k = j then seqC (M - 1) else 0 := fun k _ ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : 2 * (j : ℕ) + 1 ≠ 2 * (k : ℕ) + 1 := fun h ↦ hkj (Fin.ext (by omega))
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
      simp [hkj]
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma oddIndicator_apply_odd_ge {M : ℕ} (I : Finset (Fin M)) {k : ℕ} (hk : M ≤ k) :
    oddIndicator M I (2 * k + 1) = 0 := by
  classical
  rw [oddIndicator, lp_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l1Basis_apply,
    ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma oddIndicator_mem_counterSet {M : ℕ} (I : Finset (Fin M)) :
    oddIndicator M I ∈ counterSet := by
  rw [mem_counterSet_iff]
  refine Or.inr ?_
  rw [mem_counterT2_iff]
  refine ⟨fun k ↦ oddIndicator_apply_even I k, fun k ↦ ?_⟩
  by_cases hk : k < M
  · let j : Fin M := ⟨k, hk⟩
    have hval : oddIndicator M I (2 * k + 1) = if j ∈ I then seqC (M - 1) else 0 :=
      oddIndicator_apply_odd_lt I j
    rw [hval]
    split_ifs
    · exact ⟨(seqC_pos _).le, seqC_anti (Nat.le_sub_one_of_lt hk)⟩
    · exact ⟨le_rfl, (seqC_pos _).le⟩
  · rw [oddIndicator_apply_odd_ge I (not_lt.mp hk)]
    exact ⟨le_rfl, (seqC_pos _).le⟩

private lemma dist_oddIndicator_ge {M : ℕ} (I J : Finset (Fin M)) :
    ((symmDiff I J).card : ℝ) * seqC (M - 1) ≤
      dist (oddIndicator M I) (oddIndicator M J) := by
  rw [dist_eq_norm, norm_sub_l1_eq_tsum]
  have hs := summable_abs_sub_l1 (oddIndicator M I) (oddIndicator M J)
  let emb : Fin M ↪ ℕ :=
    ⟨fun k : Fin M ↦ 2 * (k : ℕ) + 1, fun a b h ↦ Fin.ext (by dsimp at h; omega)⟩
  have hsum_le := hs.sum_le_tsum ((symmDiff I J).map emb) fun i _ ↦ abs_nonneg _
  rw [Finset.sum_map] at hsum_le
  have hterm : ∀ k ∈ symmDiff I J,
      seqC (M - 1) ≤ |oddIndicator M I (emb k) - oddIndicator M J (emb k)| := by
    intro k hk
    change seqC (M - 1) ≤
      |oddIndicator M I (2 * (k : ℕ) + 1) - oddIndicator M J (2 * (k : ℕ) + 1)|
    rw [oddIndicator_apply_odd_lt, oddIndicator_apply_odd_lt]
    rcases Finset.mem_symmDiff.mp hk with ⟨hkI, hkJ⟩ | ⟨hkJ, hkI⟩
    · simp only [hkI, ↓reduceIte, hkJ, sub_zero]
      rw [abs_of_nonneg (seqC_pos _).le]
    · simp only [hkI, ↓reduceIte, hkJ, zero_sub, abs_neg]
      rw [abs_of_nonneg (seqC_pos _).le]
  have hcard_le : ((symmDiff I J).card : ℝ) * seqC (M - 1) ≤
      ∑ k ∈ symmDiff I J, |oddIndicator M I (emb k) - oddIndicator M J (emb k)| := by
    calc
      ((symmDiff I J).card : ℝ) * seqC (M - 1)
          = ∑ _k ∈ symmDiff I J, seqC (M - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ symmDiff I J, |oddIndicator M I (emb k) - oddIndicator M J (emb k)| :=
            Finset.sum_le_sum hterm
  exact hcard_le.trans hsum_le

/-- Explicit positive constant in the `ε ^ (-5/3)` log-covering lower bound on
`counterSet`. -/
noncomputable def cLo : ℝ :=
  (1 / 8 : ℝ) * (1 / 32 : ℝ) ^ (5 / 3 : ℝ) * Real.log 2

theorem cLo_pos : 0 < cLo := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [cLo]
  positivity

/-- For every `ε > 0`, the external `ε`-covering number of `counterSet` is finite. -/
theorem externalCoveringNumber_counterSet_ne_top {ε : ℝ} (hε : 0 < ε) :
    Metric.externalCoveringNumber (Real.toNNReal ε) counterSet ≠ ⊤ := by
  have hεnn : (0 : ℝ≥0) < Real.toNNReal ε := Real.toNNReal_pos.mpr hε
  rcases Metric.exists_finite_isCover_of_isCompact hεnn.ne' isCompact_counterSet with
    ⟨C, _, hCfin, hCcov⟩
  exact ne_top_of_le_ne_top hCfin.encard_lt_top.ne hCcov.externalCoveringNumber_le_encard

/-- For every `ε > 0`, the internal `ε`-covering number of `counterSet` is finite. -/
theorem coveringNumber_counterSet_ne_top {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal ε) counterSet ≠ ⊤ := by
  have hεnn : (0 : ℝ≥0) < Real.toNNReal ε := Real.toNNReal_pos.mpr hε
  rcases Metric.exists_finite_isCover_of_isCompact hεnn.ne' isCompact_counterSet with
    ⟨C, hCT, hCfin, hCcov⟩
  exact ne_top_of_le_ne_top hCfin.encard_lt_top.ne (hCcov.coveringNumber_le_encard hCT)

/-- Lower bound `cLo * ε ^ (-5/3) ≤ log N_ext(counterSet, ε)` for `0 < ε ≤ 1/64`. -/
theorem externalCoveringNumber_counterSet_lower {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 64) :
    cLo * ε ^ (-(5 / 3 : ℝ)) ≤
      Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) := by
  classical
  have hne_top : Metric.externalCoveringNumber (Real.toNNReal ε) counterSet ≠ ⊤ :=
    externalCoveringNumber_counterSet_ne_top hε
  let x : ℝ := (1 / (32 * ε)) ^ (5 / 3 : ℝ)
  have hbase_ge : 2 ≤ 1 / (32 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hx_ge : 2 ≤ x := by
    have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (1 / (32 * ε)) ^ (5 / 3 : ℝ) := by
      calc
        (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (5 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ ≤ (1 / (32 * ε)) ^ (5 / 3 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hbase_ge (by norm_num)
    simpa [x] using h1
  let M : ℕ := ⌊x⌋₊
  have hx_nonneg : 0 ≤ x := by positivity
  have hM_ge2 : 2 ≤ M := Nat.le_floor (by exact_mod_cast hx_ge)
  have hM_ge1 : 1 ≤ M := by omega
  have hM_le : (M : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hM_gt : x / 2 ≤ (M : ℝ) := by
    have hlt : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  obtain ⟨ℱ, hℱ_card, hℱ_sep⟩ := exists_hamming_separated_finset M
  have hsep_dist : ∀ I ∈ ℱ, ∀ J ∈ ℱ, I ≠ J →
      2 * ε < dist (oddIndicator M I) (oddIndicator M J) := by
    intro I hI J hJ hIJ
    have hcard_gt : (M : ℝ) / 16 < ((symmDiff I J).card : ℝ) := by
      have hnat : M / 16 + 1 ≤ (symmDiff I J).card := hℱ_sep I hI J hJ hIJ
      have hdiv : (M : ℝ) / 16 < ((M / 16 + 1 : ℕ) : ℝ) := by
        have hlt : M < 16 * (M / 16 + 1) := Nat.lt_mul_div_succ M (by norm_num)
        have hltR : (M : ℝ) < 16 * ((M / 16 + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
      exact lt_of_lt_of_le hdiv (Nat.cast_le.mpr hnat)
    have hseq : seqC (M - 1) = (M : ℝ) ^ (-(8 / 5 : ℝ)) := by
      rw [seqC_def, Nat.cast_sub hM_ge1, Nat.cast_one, sub_add_cancel]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
    have hmul : (1 / 16 : ℝ) * (M : ℝ) ^ (-(3 / 5 : ℝ)) <
        ((symmDiff I J).card : ℝ) * seqC (M - 1) := by
      have hpow_eq : ((M : ℝ) / 16) * (M : ℝ) ^ (-(8 / 5 : ℝ)) =
          (1 / 16 : ℝ) * (M : ℝ) ^ (-(3 / 5 : ℝ)) := by
        have h1 : (M : ℝ) * (M : ℝ) ^ (-(8 / 5 : ℝ)) = (M : ℝ) ^ (-(3 / 5 : ℝ)) := by
          rw [show (M : ℝ) * (M : ℝ) ^ (-(8 / 5 : ℝ)) =
              (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(8 / 5 : ℝ)) by rw [Real.rpow_one],
            ← Real.rpow_add hM_pos]
          norm_num
        linarith [show ((M : ℝ) / 16) * (M : ℝ) ^ (-(8 / 5 : ℝ)) =
          (1 / 16 : ℝ) * ((M : ℝ) * (M : ℝ) ^ (-(8 / 5 : ℝ))) by ring]
      rw [hseq, ← hpow_eq]
      exact mul_lt_mul_of_pos_right hcard_gt (Real.rpow_pos_of_pos hM_pos _)
    have hrpow_ge : 32 * ε ≤ (M : ℝ) ^ (-(3 / 5 : ℝ)) := by
      have hx_pow : x ^ (-(3 / 5 : ℝ)) = 32 * ε := by
        dsimp only [x]
        rw [← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg (by positivity), Real.rpow_one]
        field_simp
      rw [← hx_pow]
      exact Real.rpow_le_rpow_of_nonpos hM_pos hM_le (by norm_num)
    have h2e : 2 * ε ≤ (1 / 16 : ℝ) * (M : ℝ) ^ (-(3 / 5 : ℝ)) := by linarith
    exact lt_of_le_of_lt h2e (lt_of_lt_of_le hmul (dist_oddIndicator_ge I J))
  let D : Set L1Seq := (ℱ.image (oddIndicator M) : Set L1Seq)
  have hinj : (ℱ : Set (Finset (Fin M))).InjOn (oddIndicator M) := by
    intro I hI J hJ heq
    by_contra hIJ
    have hgt := hsep_dist I hI J hJ hIJ
    rw [heq, dist_self] at hgt
    linarith
  have hD_sub : D ⊆ counterSet := by
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨I, _, rfl⟩
    exact oddIndicator_mem_counterSet I
  have hD_sep : Metric.IsSeparated (2 * Real.toNNReal ε) D := by
    intro z₁ hz₁ z₂ hz₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₁) with ⟨I, hI, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₂) with ⟨J, hJ, rfl⟩
    have hIJ : I ≠ J := fun h ↦ hne (by rw [h])
    have hlt := hsep_dist I hI J hJ hIJ
    rw [edist_dist]
    have hcoe : (2 : ℝ≥0∞) * (Real.toNNReal ε : ℝ≥0∞) = ENNReal.ofReal (2 * ε) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le,
        ENNReal.ofReal_mul (by norm_num)]
      simp
    rw [hcoe]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hlt)).mpr hlt
  have hD_card : ((2 ^ (M / 2) : ℕ) : ℕ∞) ≤ D.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj]
    exact_mod_cast hℱ_card
  have hpack : Metric.packingNumber (2 * Real.toNNReal ε) counterSet ≤
      Metric.externalCoveringNumber (Real.toNNReal ε) counterSet :=
    Metric.packingNumber_two_mul_le_externalCoveringNumber (Real.toNNReal ε) counterSet
  have hcov_ge : ((2 ^ (M / 2) : ℕ) : ℕ∞) ≤
      Metric.externalCoveringNumber (Real.toNNReal ε) counterSet :=
    hD_card.trans ((hD_sep.encard_le_packingNumber hD_sub).trans hpack)
  have hnat_ge :
      2 ^ (M / 2) ≤ (Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_top]
    exact hcov_ge
  have hlog_ge : ((M / 2 : ℕ) : ℝ) * Real.log 2 ≤
      Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) := by
    have h1 : ((2 ^ (M / 2) : ℕ) : ℝ) ≤
        ((Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) := by
      exact_mod_cast hnat_ge
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
  have hM2_ge : x / 8 ≤ ((M / 2 : ℕ) : ℝ) := by
    have hdiv_ge : (M : ℝ) / 4 ≤ ((M / 2 : ℕ) : ℝ) := by
      have hnat : M ≤ 4 * (M / 2) := by omega
      have hR : (M : ℝ) ≤ 4 * ((M / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  have hx_eq : x / 8 = (1 / 8 : ℝ) * (1 / 32 : ℝ) ^ (5 / 3 : ℝ) * ε ^ (-(5 / 3 : ℝ)) := by
    dsimp only [x]
    rw [show 1 / (32 * ε) = (1 / 32 : ℝ) * ε⁻¹ by ring,
      Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le,
      ← Real.rpow_neg hε.le]
    ring
  have hlo_le : cLo * ε ^ (-(5 / 3 : ℝ)) ≤ ((M / 2 : ℕ) : ℝ) * Real.log 2 := by
    have h1 : cLo * ε ^ (-(5 / 3 : ℝ)) = (x / 8) * Real.log 2 := by
      rw [cLo, hx_eq]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hM2_ge (Real.log_pos one_lt_two).le
  exact hlo_le.trans hlog_ge

/-- Non-vacuity of the Section 5 standing hypotheses on `(L1Seq, counterSet)`: `L1Seq` is an
infinite-dimensional Banach space and `counterSet` is compact, nonempty, has positive diameter, and
satisfies `0 < γ₂(counterSet) < ∞`. -/
theorem nonvacuity_counterSet_standing :
    ¬ FiniteDimensional ℝ L1Seq ∧ CompleteSpace L1Seq ∧
      IsCompact counterSet ∧ counterSet.Nonempty ∧ 0 < Metric.diam counterSet ∧
      0 < ProbabilityTheory.ennrealGamma2 counterSet dist ∧
      ProbabilityTheory.ennrealGamma2 counterSet dist < ⊤ ∧
      0 < ProbabilityTheory.gamma2 counterSet dist := by
  refine ⟨not_finiteDimensional_L1Seq, inferInstance, isCompact_counterSet, counterSet_nonempty,
    diam_counterSet_pos, ennrealGamma2_counterSet_pos, ennrealGamma2_counterSet_lt_top, ?_⟩
  rw [ProbabilityTheory.gamma2_def]
  exact ENNReal.toReal_pos ennrealGamma2_counterSet_pos.ne' ennrealGamma2_counterSet_lt_top.ne

/-- Refutation of the Section 5 covering-ratio integrability criterion: in the infinite-dimensional
Banach space `L1Seq = ℓ¹(ℕ, ℝ)`, the compact set `T = counterSet` of positive diameter has finite
positive `γ₂(T)` and satisfies `log N(conv T, ε) / log N(T, ε) ≤ C ε^(-3/4)` (for both internal
and external covering numbers) across all `0 < ε ≤ diam(T)` with `ε ↦ C ε^(-3/4)` integrable on
`(0, diam(T)]`, yet `γ₂(conv T) = ∞` (and finite subsets of `conv T` have arbitrarily large finite
`gamma2`), so no constant `L` satisfies `γ₂(conv T) ≤ L γ₂(T)`. -/
theorem disproof_thm_the_existence_of_L :
    ∃ (T : Set L1Seq) (f : ℝ → ℝ),
      IsCompact T ∧ T.Nonempty ∧ 0 < Metric.diam T ∧
      0 < ProbabilityTheory.ennrealGamma2 T dist ∧
      ProbabilityTheory.ennrealGamma2 T dist < ⊤ ∧
      0 < ProbabilityTheory.gamma2 T dist ∧
      (∀ ε : ℝ, 0 < ε → 0 ≤ f ε) ∧
      IntervalIntegrable f volume 0 (Metric.diam T) ∧
      IntegrableOn f (Set.Ioc 0 (Metric.diam T)) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ Metric.diam T →
        Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ T) ≠ ⊤ ∧
        Metric.coveringNumber (Real.toNNReal ε) T ≠ ⊤ ∧
        Metric.externalCoveringNumber (Real.toNNReal ε) (convexHull ℝ T) ≠ ⊤ ∧
        Metric.externalCoveringNumber (Real.toNNReal ε) T ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ T)).toNat : ℝ) /
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) T).toNat : ℝ) ≤ f ε ∧
        Real.log ((Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ T)).toNat : ℝ) ≤
          f ε * Real.log ((Metric.coveringNumber (Real.toNNReal ε) T).toNat : ℝ) ∧
        Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) (convexHull ℝ T)).toNat : ℝ) /
          Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) T).toNat : ℝ) ≤ f ε ∧
        Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) (convexHull ℝ T)).toNat : ℝ) ≤
          f ε * Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) T).toNat : ℝ)) ∧
      ProbabilityTheory.ennrealGamma2 (convexHull ℝ T) dist = ⊤ ∧
      (∀ L : ℝ, ¬ (ProbabilityTheory.ennrealGamma2 (convexHull ℝ T) dist ≤
        ENNReal.ofReal L * ProbabilityTheory.ennrealGamma2 T dist)) ∧
      (∀ L : ℝ, ∃ S ⊆ convexHull ℝ T, S.Finite ∧
        ProbabilityTheory.ennrealGamma2 S dist < ⊤ ∧
        L * ProbabilityTheory.gamma2 T dist < ProbabilityTheory.gamma2 S dist) := by
  let B₀ : ℕ :=
    (Metric.coveringNumber (Real.toNNReal (1 / 64 : ℝ)) (convexHull ℝ counterSet)).toNat
  let C_small : ℝ := cHi / cLo
  let C_large : ℝ := (Real.log (B₀ : ℝ) / Real.log 2) * (Metric.diam counterSet) ^ (3 / 4 : ℝ)
  let C : ℝ := max 1 (max C_small C_large)
  let f : ℝ → ℝ := fun ε ↦ C * ε ^ (-(3 / 4 : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_small : C_small ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_large : C_large ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hdiam_pos : 0 < Metric.diam counterSet := diam_counterSet_pos
  have hint : IntervalIntegrable f volume 0 (Metric.diam counterSet) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))).const_mul C
  have hint_ioc : IntegrableOn f (Set.Ioc 0 (Metric.diam counterSet)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hdiam_pos.le).mp hint
  refine ⟨counterSet, f, isCompact_counterSet, counterSet_nonempty, hdiam_pos,
    ennrealGamma2_counterSet_pos, ennrealGamma2_counterSet_lt_top, ?_, ?_, hint, hint_ioc, ?_,
    ennrealGamma2_convexHull_counterSet_eq_top, ?_, ?_⟩
  · rw [ProbabilityTheory.gamma2_def]
    exact ENNReal.toReal_pos ennrealGamma2_counterSet_pos.ne' ennrealGamma2_counterSet_lt_top.ne
  · intro ε hε
    dsimp only [f]
    exact mul_nonneg hC_pos.le (Real.rpow_nonneg hε.le _)
  · intro ε hε hε_diam
    have h1 : Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) ≠ ⊤ :=
      coveringNumber_convexHull_ne_top hε
    have h2 : Metric.coveringNumber (Real.toNNReal ε) counterSet ≠ ⊤ :=
      coveringNumber_counterSet_ne_top hε
    have h3 : Metric.externalCoveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) ≠ ⊤ :=
      externalCoveringNumber_convexHull_ne_top hε
    have h4 : Metric.externalCoveringNumber (Real.toNNReal ε) counterSet ≠ ⊤ :=
      externalCoveringNumber_counterSet_ne_top hε
    refine ⟨h1, h2, h3, h4, ?_⟩
    have h_ext_le_int_hull :
        Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
          (convexHull ℝ counterSet)).toNat : ℝ) ≤
        Real.log ((Metric.coveringNumber (Real.toNNReal ε)
          (convexHull ℝ counterSet)).toNat : ℝ) := by
      have hpos : 0 < (Metric.externalCoveringNumber (Real.toNNReal ε)
          (convexHull ℝ counterSet)).toNat := by
        have hp : 0 < Metric.externalCoveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) :=
          Metric.externalCoveringNumber_pos_iff.mpr
            (counterSet_nonempty.mono (subset_convexHull ℝ counterSet))
        rw [← ENat.natCast_toNat h3] at hp
        exact_mod_cast hp
      have hle := ENat.toNat_le_toNat
        (Metric.externalCoveringNumber_le_coveringNumber (Real.toNNReal ε) _) h1
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    have h_ext_le_int_T :
        Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) ≤
        Real.log ((Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) := by
      have hpos : 0 < (Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat := by
        have hp : 0 < Metric.externalCoveringNumber (Real.toNNReal ε) counterSet :=
          Metric.externalCoveringNumber_pos_iff.mpr counterSet_nonempty
        rw [← ENat.natCast_toNat h4] at hp
        exact_mod_cast hp
      have hle := ENat.toNat_le_toNat
        (Metric.externalCoveringNumber_le_coveringNumber (Real.toNNReal ε) _) h2
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    by_cases hsmall : ε ≤ 1 / 64
    · have hlo := externalCoveringNumber_counterSet_lower hε hsmall
      have hhi := coveringNumber_convexHull_upper_small hε hsmall
      have hlo_pos : 0 < cLo * ε ^ (-(5 / 3 : ℝ)) :=
        mul_pos cLo_pos (Real.rpow_pos_of_pos hε _)
      have hcHi_nn : 0 ≤ cHi * ε ^ (-(29 / 12 : ℝ)) :=
        mul_nonneg cHi_pos.le (Real.rpow_nonneg hε.le _)
      have h_ext_pos :
          0 < Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) :=
        lt_of_lt_of_le hlo_pos hlo
      have h_int_pos :
          0 < Real.log ((Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) :=
        lt_of_lt_of_le h_ext_pos h_ext_le_int_T
      have h_bound_small :
          cHi * ε ^ (-(29 / 12 : ℝ)) / (cLo * ε ^ (-(5 / 3 : ℝ))) ≤ f ε := by
        have hpow_eq : ε ^ (-(29 / 12 : ℝ)) / ε ^ (-(5 / 3 : ℝ)) = ε ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_sub hε]
          norm_num
        have hcalc : cHi * ε ^ (-(29 / 12 : ℝ)) / (cLo * ε ^ (-(5 / 3 : ℝ))) =
            C_small * ε ^ (-(3 / 4 : ℝ)) := by
          dsimp only [C_small]
          rw [mul_div_mul_comm, hpow_eq]
        rw [hcalc]
        dsimp only [f]
        exact mul_le_mul_of_nonneg_right hC_small (Real.rpow_nonneg hε.le _)
      have hint_div :
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat : ℝ) /
            Real.log ((Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) ≤ f ε :=
        (div_le_div₀ hcHi_nn hhi hlo_pos (hlo.trans h_ext_le_int_T)).trans h_bound_small
      have hext_div :
          Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
              (convexHull ℝ counterSet)).toNat : ℝ) /
            Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) ≤
              f ε :=
        (div_le_div₀ hcHi_nn (h_ext_le_int_hull.trans hhi) hlo_pos hlo).trans h_bound_small
      exact ⟨hint_div, (div_le_iff₀ h_int_pos).mp hint_div,
        hext_div, (div_le_iff₀ h_ext_pos).mp hext_div⟩
    · push Not at hsmall
      have h_hull_le_B0 :
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat : ℝ) ≤
            Real.log (B₀ : ℝ) := by
        have hpos : 0 < (Metric.coveringNumber (Real.toNNReal ε)
            (convexHull ℝ counterSet)).toNat := by
          have hp : 0 < Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) :=
            Metric.coveringNumber_pos_iff.mpr
              (counterSet_nonempty.mono (subset_convexHull ℝ counterSet))
          rw [← ENat.natCast_toNat h1] at hp
          exact_mod_cast hp
        have hanti : Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) ≤
            Metric.coveringNumber (Real.toNNReal (1 / 64 : ℝ)) (convexHull ℝ counterSet) :=
          Metric.coveringNumber_anti (Real.toNNReal_le_toNNReal hsmall.le)
        have hnat := ENat.toNat_le_toNat hanti (coveringNumber_convexHull_ne_top (by norm_num))
        exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)
      have hlogB0_nn : 0 ≤ Real.log (B₀ : ℝ) := by
        have hB0_pos : 1 ≤ B₀ := by
          have hp : 0 < Metric.coveringNumber (Real.toNNReal (1 / 64 : ℝ))
              (convexHull ℝ counterSet) :=
            Metric.coveringNumber_pos_iff.mpr
              (counterSet_nonempty.mono (subset_convexHull ℝ counterSet))
          rw [← ENat.natCast_toNat (coveringNumber_convexHull_ne_top (by norm_num))] at hp
          exact_mod_cast hp
        exact Real.log_nonneg (by exact_mod_cast hB0_pos)
      have h_large_le_f : Real.log (B₀ : ℝ) / Real.log 2 ≤ f ε := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hrpow_le : (Metric.diam counterSet) ^ (-(3 / 4 : ℝ)) ≤ ε ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hε hε_diam (by norm_num)
        have hcalc : C_large * ε ^ (-(3 / 4 : ℝ)) =
            (Real.log (B₀ : ℝ) / Real.log 2) *
              ((Metric.diam counterSet) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 4 : ℝ))) := by
          dsimp only [C_large]; ring
        have hprod_ge : 1 ≤ (Metric.diam counterSet) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 4 : ℝ)) := by
          calc
            1 = (Metric.diam counterSet) ^ (3 / 4 : ℝ) *
                  (Metric.diam counterSet) ^ (-(3 / 4 : ℝ)) := by
                rw [← Real.rpow_add hdiam_pos]
                norm_num
            _ ≤ (Metric.diam counterSet) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hdiam_pos.le _)
        calc
          Real.log (B₀ : ℝ) / Real.log 2
              = (Real.log (B₀ : ℝ) / Real.log 2) * 1 := (mul_one _).symm
          _ ≤ (Real.log (B₀ : ℝ) / Real.log 2) *
                ((Metric.diam counterSet) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left hprod_ge (div_nonneg hlogB0_nn hlog2_pos.le)
          _ = C_large * ε ^ (-(3 / 4 : ℝ)) := hcalc.symm
          _ ≤ f ε := by
            dsimp only [f]
            exact mul_le_mul_of_nonneg_right hC_large (Real.rpow_nonneg hε.le _)
      have h_f_nn : 0 ≤ f ε := by dsimp only [f]; positivity
      have hint_pair :
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat : ℝ) /
            Real.log ((Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) ≤ f ε ∧
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat : ℝ) ≤
            f ε * Real.log ((Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) := by
        by_cases hcov1 : Metric.coveringNumber (Real.toNNReal ε) counterSet ≤ 1
        · have hhull1 := coveringNumber_convexHull_le_one_of_le_one hcov1
          have hT_le : (Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat ≤ 1 := by
            simpa using ENat.toNat_le_toNat hcov1 (by decide : (1 : ℕ∞) ≠ ⊤)
          have hT_pos : 0 < (Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat := by
            have hp : 0 < Metric.coveringNumber (Real.toNNReal ε) counterSet :=
              Metric.coveringNumber_pos_iff.mpr counterSet_nonempty
            rw [← ENat.natCast_toNat h2] at hp
            exact_mod_cast hp
          have hH_le :
              (Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat ≤ 1 := by
            simpa using ENat.toNat_le_toNat hhull1 (by decide : (1 : ℕ∞) ≠ ⊤)
          have hH_pos :
              0 < (Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat := by
            have hp : 0 < Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) :=
              Metric.coveringNumber_pos_iff.mpr
                (counterSet_nonempty.mono (subset_convexHull ℝ counterSet))
            rw [← ENat.natCast_toNat h1] at hp
            exact_mod_cast hp
          have hT_eq : (Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat = 1 := by omega
          have hH_eq :
              (Metric.coveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet)).toNat = 1 := by
            omega
          simp [hT_eq, hH_eq, h_f_nn]
        · have h2le : 2 ≤ (Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat := by
            have hlt1 : (1 : ℕ∞) < Metric.coveringNumber (Real.toNNReal ε) counterSet :=
              not_le.mp hcov1
            rw [← ENat.natCast_toNat h2] at hlt1
            exact_mod_cast hlt1
          have hlog2 : Real.log 2 ≤
              Real.log ((Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast h2le)
          have hlogT_pos :
              0 < Real.log ((Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) :=
            lt_of_lt_of_le (Real.log_pos one_lt_two) hlog2
          have hdiv :
              Real.log ((Metric.coveringNumber (Real.toNNReal ε)
                  (convexHull ℝ counterSet)).toNat : ℝ) /
                Real.log ((Metric.coveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) ≤ f ε :=
            (div_le_div₀ hlogB0_nn h_hull_le_B0 (Real.log_pos one_lt_two) hlog2).trans
              h_large_le_f
          exact ⟨hdiv, (div_le_iff₀ hlogT_pos).mp hdiv⟩
      have hext_pair :
          Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
              (convexHull ℝ counterSet)).toNat : ℝ) /
            Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) ≤
              f ε ∧
          Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
              (convexHull ℝ counterSet)).toNat : ℝ) ≤
            f ε * Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
              counterSet).toNat : ℝ) := by
        by_cases hcov1 : Metric.externalCoveringNumber (Real.toNNReal ε) counterSet ≤ 1
        · have hhull1 := externalCoveringNumber_convexHull_le_one_of_le_one hcov1
          have hT_le : (Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat ≤ 1 := by
            simpa using ENat.toNat_le_toNat hcov1 (by decide : (1 : ℕ∞) ≠ ⊤)
          have hT_pos :
              0 < (Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat := by
            have hp : 0 < Metric.externalCoveringNumber (Real.toNNReal ε) counterSet :=
              Metric.externalCoveringNumber_pos_iff.mpr counterSet_nonempty
            rw [← ENat.natCast_toNat h4] at hp
            exact_mod_cast hp
          have hH_le :
              (Metric.externalCoveringNumber (Real.toNNReal ε)
                (convexHull ℝ counterSet)).toNat ≤ 1 := by
            simpa using ENat.toNat_le_toNat hhull1 (by decide : (1 : ℕ∞) ≠ ⊤)
          have hH_pos :
              0 < (Metric.externalCoveringNumber (Real.toNNReal ε)
                (convexHull ℝ counterSet)).toNat := by
            have hp :
                0 < Metric.externalCoveringNumber (Real.toNNReal ε) (convexHull ℝ counterSet) :=
              Metric.externalCoveringNumber_pos_iff.mpr
                (counterSet_nonempty.mono (subset_convexHull ℝ counterSet))
            rw [← ENat.natCast_toNat h3] at hp
            exact_mod_cast hp
          have hT_eq :
              (Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat = 1 := by omega
          have hH_eq :
              (Metric.externalCoveringNumber (Real.toNNReal ε)
                (convexHull ℝ counterSet)).toNat = 1 := by omega
          simp [hT_eq, hH_eq, h_f_nn]
        · have h2le : 2 ≤ (Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat := by
            have hlt1 : (1 : ℕ∞) < Metric.externalCoveringNumber (Real.toNNReal ε) counterSet :=
              not_le.mp hcov1
            rw [← ENat.natCast_toNat h4] at hlt1
            exact_mod_cast hlt1
          have hlog2 : Real.log 2 ≤
              Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast h2le)
          have hlogT_pos :
              0 < Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
                counterSet).toNat : ℝ) :=
            lt_of_lt_of_le (Real.log_pos one_lt_two) hlog2
          have hdiv :
              Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
                  (convexHull ℝ counterSet)).toNat : ℝ) /
                Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) counterSet).toNat : ℝ) ≤
                  f ε :=
            (div_le_div₀ hlogB0_nn (h_ext_le_int_hull.trans h_hull_le_B0)
              (Real.log_pos one_lt_two) hlog2).trans h_large_le_f
          exact ⟨hdiv, (div_le_iff₀ hlogT_pos).mp hdiv⟩
      exact ⟨hint_pair.1, hint_pair.2, hext_pair.1, hext_pair.2⟩
  · intro L hle
    rw [ennrealGamma2_convexHull_counterSet_eq_top, top_le_iff] at hle
    have hfin : ENNReal.ofReal L * ProbabilityTheory.ennrealGamma2 counterSet dist ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ennrealGamma2_counterSet_lt_top.ne
    exact hfin hle
  · intro L
    exact exists_finite_subset_convexHull_counterSet_gamma2_gt
      (L * ProbabilityTheory.gamma2 counterSet dist)

end

end Papers.arxiv_2208_03398
