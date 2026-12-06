module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2212_05820.KKTMultiplierExtraction
public import Papers.arxiv_2212_05820.OneVarKKTExtraction

/-!
# Global Minimum Dichotomy on Bounded Support (Lemma 3)

This module completes Lemma 3 (`minimum_condition` / `lem_minimum`, lines 302–453) of Tomohiro
Nishiyama, *"Lower Bounds for the Total Variation Distance Given Means and Variances of
Distributions"* (`arXiv:2212.05820v2`):

1. `globalMin_boundedDiscretePairSet_dichotomy` and
   `exists_globalMin_boundedDiscretePairSet_dichotomy`: combines
   `exists_activeSupport_isLocalMinOn`, `extract_kkt_of_activeSupport_isLocalMinOn`,
   `extract_oneVar_kkt_of_activeSupport_isLocalMinOn`, and `kkt_support_classification_bound` to
   establish the three-way dichotomy needed for the `R → ∞` support-escape argument
   (`discretePairSet_probTvDist_ge`).
2. `lemma3_literal_dichotomy_counterexample`: genuine-carrier counterexample (`n = 2, R = 10`,
   `mP = 1, σP = 1, mQ = -1, σQ = 2`) showing that the literal two-way dichotomy of Lemma 3 in
   `TVDistance_v2.tex` fails when `n = 2` and `σP, σQ > 0` excludes three-point star
   configurations from `𝒫_{2,R}`.
3. `globalMin_boundedDiscretePairSet_two_way_dichotomy` and
   `exists_globalMin_boundedDiscretePairSet_two_way_dichotomy`: sharp repaired two-way Lemma 3
   theorems under the missing feasibility hypothesis ensuring `𝒫_{n,R}` contains an attaining
   configuration (in particular when `0 < σP ∧ 0 < σQ → 3 ≤ n` and `R` bounds the optimal
   three-point or two-point support).

## Formalization notes

See `Papers/arxiv_2212_05820/README.md` (`## Formalization Notes`) for Lemma 3
(`minimum_condition`, lines 302–315).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory Optimization
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Global Minimum Dichotomy on Bounded Support (Lemma 3) -/

/-- **Three-way global minimum dichotomy on bounded support (Lemma 3, `minimum_condition`,
lines 302–453)**: for any global minimizer `t ∈ feasibleTupleSet n R mP σP mQ σQ` with `0 ≤ σP`,
`0 ≤ σQ`, and `mP ≠ mQ`, either:
1. `probTvDist P* Q* = a² / ((σP + σQ)² + a²)`, `∀ i, |t.1 i| < R`, and
   `(P*, Q*) ∈ threePointStarSet` (when `0 < σP` and `0 < σQ`) or `(P*, Q*) ∈ discretePairSet 2`
   (otherwise); OR
2. `probTvDist P* Q* > a² / ((σP + σQ)² + a²)` and `∀ i, |x* i| < R` (which cannot occur when
   `feasibleTupleSet n R` contains the optimal 3-point or 2-point witness); OR
3. `∃ i, |x* i| = R` (boundary attainment `max_i |x*_i| = R`). -/
theorem globalMin_boundedDiscretePairSet_dichotomy {n : ℕ} {R mP σP mQ σQ : ℝ}
    (hσP : 0 ≤ σP) (hσQ : 0 ≤ σQ) (hm_ne : mP ≠ mQ)
    {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)}
    (ht : t ∈ feasibleTupleSet n R mP σP mQ σQ)
    (hmin : IsMinOn
      (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        probTvDist (finiteAtomicMeasure s.2.1 s.1) (finiteAtomicMeasure s.2.2 s.1))
      (feasibleTupleSet n R mP σP mQ σQ) t) :
    (probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) =
        (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ∧
      (∀ i, |t.1 i| < R) ∧
      (0 < σP ∧ 0 < σQ →
        (finiteAtomicMeasure t.2.1 t.1, finiteAtomicMeasure t.2.2 t.1) ∈ threePointStarSet) ∧
      (¬ (0 < σP ∧ 0 < σQ) →
        (finiteAtomicMeasure t.2.1 t.1, finiteAtomicMeasure t.2.2 t.1) ∈ discretePairSet 2)) ∨
    ((mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) <
        probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) ∧
      ∀ i, |t.1 i| < R) ∨
    (∃ i, |t.1 i| = R) := by
  by_cases hbnd : ∃ i, |t.1 i| = R
  · exact Or.inr (Or.inr hbnd)
  · push Not at hbnd
    have hint : ∀ i, |t.1 i| < R :=
      fun i ↦ lt_of_le_of_ne ((mem_feasibleTupleSet_iff.mp ht).1 i) (hbnd i)
    have hmem_meas := mem_feasibleTupleSet_to_measures hσP hσQ ht
    rcases eq_or_lt_of_le hσP with rfl | hσP_pos
    · rcases eq_or_lt_of_le hσQ with rfl | hσQ_pos
      · -- `σP = 0` and `σQ = 0`: `P = δ_{mP}`, `Q = δ_{mQ}`, `TV = 1`
        left
        have hdirac_of_var0 (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
            (m0 : ℝ) (hm0 : ∑ i, w i * t.1 i = m0) (hs0 : ∑ i, w i * t.1 i ^ 2 = m0 ^ 2 + 0 ^ 2) :
            finiteAtomicMeasure w t.1 = Measure.dirac m0 := by
          have hv0 : ∑ i, w i * (t.1 i - m0) ^ 2 = 0 := by
            have hid : ∑ i, w i * (t.1 i - m0) ^ 2 =
                (∑ i, w i * t.1 i ^ 2) - 2 * m0 * (∑ i, w i * t.1 i) + m0 ^ 2 * (∑ i, w i) := by
              simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                ← Finset.sum_mul]
              have hmid : ∑ x, w x * (2 * t.1 x * m0) = 2 * m0 * ∑ x, w x * t.1 x := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ ↦ by ring
              rw [hmid]; ring
            rw [hid, hs0, hm0, hw_sum]; ring
          rw [finiteAtomicMeasure_def]
          have hsupp : ∀ i, w i ≠ 0 → t.1 i = m0 := fun i hwi ↦ by
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
              mul_nonneg (hw_nn j) (sq_nonneg _))).mp hv0 i (Finset.mem_univ i)
            exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hwi))
          have hsum_dirac : (∑ i, ENNReal.ofReal (w i) • Measure.dirac (t.1 i)) =
              ∑ i, ENNReal.ofReal (w i) • Measure.dirac m0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hwi : w i = 0
            · simp [hwi]
            · rw [hsupp i hwi]
          rw [hsum_dirac, ← Finset.sum_smul,
            ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nn i), hw_sum,
            ENNReal.ofReal_one, one_smul]
        rcases mem_feasibleTupleSet_iff.mp ht with
          ⟨_, hp_nn, hp_sum, hq_nn, hq_sum, hmP, hsP, hmQ, hsQ⟩
        have hP_d := hdirac_of_var0 t.2.1 hp_nn hp_sum mP hmP hsP
        have hQ_d := hdirac_of_var0 t.2.2 hq_nn hq_sum mQ hmQ hsQ
        have htv_one :
            probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) = 1 := by
          rw [hP_d, hQ_d, probTvDist_dirac_left]
          have hzero : (Measure.dirac mQ : Measure ℝ) {mP} = 0 := by
            simp [hm_ne]
          simp [measureReal_def, hzero]
        have ha_ne : mP - mQ ≠ 0 := sub_ne_zero.mpr hm_ne
        have hrhs_one : (mP - mQ) ^ 2 / ((0 + 0) ^ 2 + (mP - mQ) ^ 2) = 1 := by
          have : (0 + 0 : ℝ) ^ 2 + (mP - mQ) ^ 2 = (mP - mQ) ^ 2 := by ring
          rw [this, div_self (pow_ne_zero 2 ha_ne)]
        rw [hrhs_one]
        refine ⟨htv_one, hint, fun h ↦ absurd h.1 (lt_irrefl 0), fun _ ↦ ?_⟩
        rw [mem_discretePairSet_iff]
        refine ⟨![mP, mQ], ![1, 0], ![0, 1],
          fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two],
          fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two], ?_, ?_⟩
        · rw [hP_d, finiteAtomicMeasure_def, Fin.sum_univ_two]; simp
        · rw [hQ_d, finiteAtomicMeasure_def, Fin.sum_univ_two]; simp
      · -- `σP = 0` and `0 < σQ`: swap `P` and `Q` and apply one-variance KKT extraction
        let t_swap : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) := (t.1, t.2.2, t.2.1)
        have ht_swap : t_swap ∈ feasibleTupleSet n R mQ σQ mP 0 := by
          rw [mem_feasibleTupleSet_iff]
          rcases mem_feasibleTupleSet_iff.mp ht with
            ⟨hxR, hp_nn, hp_sum, hq_nn, hq_sum, hmP, hsP, hmQ, hsQ⟩
          exact ⟨hxR, hq_nn, hq_sum, hp_nn, hp_sum, hmQ, hsQ, hmP, hsP⟩
        have hmin_swap : IsMinOn
            (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
              probTvDist (finiteAtomicMeasure s.2.1 s.1) (finiteAtomicMeasure s.2.2 s.1))
            (feasibleTupleSet n R mQ σQ mP 0) t_swap := by
          intro s hs
          rw [mem_feasibleTupleSet_iff] at hs
          rcases hs with ⟨hxR, hu_nn, hu_sum, hv_nn, hv_sum, hmQ_s, hsQ_s, hmP_s, hsP_s⟩
          have hback : (s.1, s.2.2, s.2.1) ∈ feasibleTupleSet n R mP 0 mQ σQ :=
            mem_feasibleTupleSet_iff.mpr
              ⟨hxR, hv_nn, hv_sum, hu_nn, hu_sum, hmP_s, hsP_s, hmQ_s, hsQ_s⟩
          have hle := hmin hback
          dsimp [t_swap] at hle ⊢
          rw [probTvDist_comm (finiteAtomicMeasure t.2.2 t.1)]
          rwa [probTvDist_comm (finiteAtomicMeasure s.2.2 s.1)] at hle
        obtain ⟨m, x', p', q', _, _, hx'_inj, hact, hfeas, hP_eq, hQ_eq, hloc⟩ :=
          exists_activeSupport_isLocalMinOn ht_swap hint hmin_swap
        obtain ⟨heq_tv, hmem2⟩ := extract_oneVar_kkt_of_activeSupport_isLocalMinOn
          hσQ_pos hm_ne.symm hx'_inj hact hfeas hloc
        rw [hP_eq, hQ_eq] at heq_tv hmem2
        dsimp [t_swap] at heq_tv hmem2
        rw [probTvDist_comm] at heq_tv
        left
        refine ⟨?_, hint, fun h ↦ absurd h.1 (lt_irrefl 0), fun _ ↦ ?_⟩
        · rw [heq_tv, show (mQ - mP) ^ 2 = (mP - mQ) ^ 2 by ring, add_comm σQ 0]
        · rcases mem_discretePairSet_iff.mp hmem2 with
            ⟨x2, p2, q2, hp2_nn, hp2_sum, hq2_nn, hq2_sum, h1, h2⟩
          exact mem_discretePairSet_iff.mpr
            ⟨x2, q2, p2, hq2_nn, hq2_sum, hp2_nn, hp2_sum, h2, h1⟩
    · rcases eq_or_lt_of_le hσQ with rfl | hσQ_pos
      · -- `0 < σP` and `σQ = 0`
        obtain ⟨m, x', p', q', _, _, hx'_inj, hact, hfeas, hP_eq, hQ_eq, hloc⟩ :=
          exists_activeSupport_isLocalMinOn ht hint hmin
        obtain ⟨heq_tv, hmem2⟩ := extract_oneVar_kkt_of_activeSupport_isLocalMinOn
          hσP_pos hm_ne hx'_inj hact hfeas hloc
        rw [hP_eq, hQ_eq] at heq_tv hmem2
        left
        exact ⟨heq_tv, hint, fun h ↦ absurd h.2 (lt_irrefl 0), fun _ ↦ hmem2⟩
      · -- `0 < σP` and `0 < σQ`
        obtain ⟨m, x', p', q', _, _, hx'_inj, hact, hfeas, hP_eq, hQ_eq, hloc⟩ :=
          exists_activeSupport_isLocalMinOn ht hint hmin
        obtain ⟨lam, nu, s, hkkt⟩ := extract_kkt_of_activeSupport_isLocalMinOn
          hσP_pos hσQ_pos hm_ne hx'_inj hact hfeas hloc
        have hmem' : (finiteAtomicMeasure p' x', finiteAtomicMeasure q' x') ∈
            momentPairSet mP σP mQ σQ := by
          rw [hP_eq, hQ_eq]; exact hmem_meas.2
        rcases kkt_support_classification_bound hσP_pos hσQ_pos hm_ne hmem' hkkt with
          ⟨heq_tv, hstar⟩ | hgt_tv
        · rw [hP_eq, hQ_eq] at heq_tv hstar
          left
          exact ⟨heq_tv, hint, fun _ ↦ hstar, fun h ↦ absurd ⟨hσP_pos, hσQ_pos⟩ h⟩
        · rw [hP_eq, hQ_eq] at hgt_tv
          exact Or.inr (Or.inl ⟨hgt_tv, hint⟩)

/-- Combined global minimum existence and three-way dichotomy on
`feasibleTupleSet n R mP σP mQ σQ`. -/
theorem exists_globalMin_boundedDiscretePairSet_dichotomy {n : ℕ} {R mP σP mQ σQ : ℝ}
    (hσP : 0 ≤ σP) (hσQ : 0 ≤ σQ) (hm_ne : mP ≠ mQ)
    (hne : (feasibleTupleSet n R mP σP mQ σQ).Nonempty) :
    ∃ t ∈ feasibleTupleSet n R mP σP mQ σQ,
      IsMinOn
        (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
          probTvDist (finiteAtomicMeasure s.2.1 s.1) (finiteAtomicMeasure s.2.2 s.1))
        (feasibleTupleSet n R mP σP mQ σQ) t ∧
      ((probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) =
          (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ∧
        (∀ i, |t.1 i| < R) ∧
        (0 < σP ∧ 0 < σQ →
          (finiteAtomicMeasure t.2.1 t.1, finiteAtomicMeasure t.2.2 t.1) ∈ threePointStarSet) ∧
        (¬ (0 < σP ∧ 0 < σQ) →
          (finiteAtomicMeasure t.2.1 t.1, finiteAtomicMeasure t.2.2 t.1) ∈ discretePairSet 2)) ∨
      ((mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) <
          probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) ∧
        ∀ i, |t.1 i| < R) ∨
      (∃ i, |t.1 i| = R)) := by
  obtain ⟨t, ht, hmin⟩ := exists_isMinOn_feasibleTupleSet hne
  exact ⟨t, ht, hmin, globalMin_boundedDiscretePairSet_dichotomy hσP hσQ hm_ne ht hmin⟩

/-! ### Counterexample to Literal Two-Way Lemma 3 and Sharp Repaired Two-Way Dichotomy -/

/-- Counterexample to the literal two-way statement of Lemma 3 (`TVDistance_v2.tex`,
Section 3.1, lines 302–315): for `n = 2`, `R = 10`, `mP = 1`,
`σP = 1`, `mQ = -1`, `σQ = 2`, the feasible set `feasibleTupleSet 2 10 1 1 (-1) 2` is nonempty
(inhabited by the unique two-point moment-matching pair), yet **every** feasible tuple
`(x, p, q) ∈ feasibleTupleSet 2 10 1 1 (-1) 2` has strictly interior support `∀ i, |x i| < 10`
while `probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) > 4 / 13` (so neither
disjunct of the literal Lemma 3 dichotomy holds). -/
theorem lemma3_literal_dichotomy_counterexample :
    (feasibleTupleSet 2 10 1 1 (-1) 2).Nonempty ∧
    ∀ t ∈ feasibleTupleSet 2 10 1 1 (-1) 2,
      ¬ (probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) =
          ((1 : ℝ) - (-1)) ^ 2 / (((1 : ℝ) + 2) ^ 2 + ((1 : ℝ) - (-1)) ^ 2) ∧
        ∀ i, |t.1 i| < 10) ∧
      ¬ (∃ i, |t.1 i| = 10) := by
  have h1m1_ne : (1 : ℝ) ≠ -1 := by norm_num
  have hσP_pos : (0 : ℝ) < 1 := by norm_num
  have hσQ_pos : (0 : ℝ) < 2 := by norm_num
  -- Explicit 2-point pair matching `mP = 1, σP = 1, mQ = -1, σQ = 2`
  let s : ℝ := Real.sqrt 65
  have hs_sq : s ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  have hs_lt9 : s < 9 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  let x0 : Fin 2 → ℝ := ![-(3 : ℝ) / 4 - s / 4, -(3 : ℝ) / 4 + s / 4]
  let p0 : Fin 2 → ℝ := ![(s - 7) / (2 * s), (s + 7) / (2 * s)]
  let q0 : Fin 2 → ℝ := ![(s + 1) / (2 * s), (s - 1) / (2 * s)]
  have hx00 : x0 0 = -3 / 4 - s / 4 := rfl
  have hx01 : x0 1 = -3 / 4 + s / 4 := rfl
  have hp00 : p0 0 = (s - 7) / (2 * s) := rfl
  have hp01 : p0 1 = (s + 7) / (2 * s) := rfl
  have hq00 : q0 0 = (s + 1) / (2 * s) := rfl
  have hq01 : q0 1 = (s - 1) / (2 * s) := rfl
  have hs_gt7 : 7 < s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx0_lt10 : ∀ i : Fin 2, |x0 i| ≤ 10 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hx00, abs_le]; constructor <;> linarith
    · rw [hx01, abs_le]; constructor <;> linarith
  have hp0_nn : ∀ i : Fin 2, 0 ≤ p0 i := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hp00]; exact div_nonneg (by linarith) (by linarith)
    · rw [hp01]; exact div_nonneg (by linarith) (by linarith)
  have hq0_nn : ∀ i : Fin 2, 0 ≤ q0 i := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hq00]; exact div_nonneg (by linarith) (by linarith)
    · rw [hq01]; exact div_nonneg (by linarith) (by linarith)
  have hp0_sum : ∑ i : Fin 2, p0 i = 1 := by
    rw [Fin.sum_univ_two, hp00, hp01]
    field_simp [hs_pos.ne']; ring
  have hq0_sum : ∑ i : Fin 2, q0 i = 1 := by
    rw [Fin.sum_univ_two, hq00, hq01]
    field_simp [hs_pos.ne']; ring
  have hmP0 : ∑ i : Fin 2, p0 i * x0 i = 1 := by
    rw [Fin.sum_univ_two, hp00, hp01, hx00, hx01]
    field_simp [hs_pos.ne']
    nlinarith [hs_sq]
  have hsP0 : ∑ i : Fin 2, p0 i * x0 i ^ 2 = (1 : ℝ) ^ 2 + 1 ^ 2 := by
    rw [Fin.sum_univ_two, hp00, hp01, hx00, hx01]
    field_simp [hs_pos.ne']
    nlinarith [hs_sq]
  have hmQ0 : ∑ i : Fin 2, q0 i * x0 i = -1 := by
    rw [Fin.sum_univ_two, hq00, hq01, hx00, hx01]
    field_simp [hs_pos.ne']
    nlinarith [hs_sq]
  have hsQ0 : ∑ i : Fin 2, q0 i * x0 i ^ 2 = (-1 : ℝ) ^ 2 + 2 ^ 2 := by
    rw [Fin.sum_univ_two, hq00, hq01, hx00, hx01]
    field_simp [hs_pos.ne']
    nlinarith [hs_sq]
  have hmem_t0 : (x0, p0, q0) ∈ feasibleTupleSet 2 10 1 1 (-1) 2 :=
    mem_feasibleTupleSet_iff.mpr
      ⟨hx0_lt10, hp0_nn, hp0_sum, hq0_nn, hq0_sum, hmP0, hsP0, hmQ0, hsQ0⟩
  refine ⟨⟨(x0, p0, q0), hmem_t0⟩, fun t ht ↦ ?_⟩
  have hmeas_bd := mem_feasibleTupleSet_to_measures hσP_pos.le hσQ_pos.le ht
  have hmem2 : (finiteAtomicMeasure t.2.1 t.1, finiteAtomicMeasure t.2.2 t.1) ∈
      discretePairSet 2 ∩ momentPairSet 1 1 (-1) 2 :=
    ⟨boundedDiscretePairSet_subset_discretePairSet 2 10 hmeas_bd.1, hmeas_bd.2⟩
  have hgt_lb := twoPoint_probTvDist_gt_lowerBound_of_pos hσP_pos hσQ_pos h1m1_ne hmem2
  refine ⟨fun h1 ↦ hgt_lb.ne' h1.1, ?_⟩
  -- Any feasible point in `𝒫_2 ∩ 𝒫[1,1;-1,2]` must coincide as measures with `(P0, Q0)` by Lemma 2,
  -- hence has support inside `{-3/4 ± s/4} ⊂ (-10, 10)`
  have ht0_meas_bd := mem_feasibleTupleSet_to_measures hσP_pos.le hσQ_pos.le hmem_t0
  have ht0_mem2 : (finiteAtomicMeasure p0 x0, finiteAtomicMeasure q0 x0) ∈
      discretePairSet 2 ∩ momentPairSet 1 1 (-1) 2 :=
    ⟨boundedDiscretePairSet_subset_discretePairSet 2 10 ht0_meas_bd.1, ht0_meas_bd.2⟩
  obtain ⟨⟨P', Q'⟩, _, huniq⟩ :=
    existsUnique_mem_discretePairSet_two_inter_momentPairSet (mP := 1) (σP := 1) (mQ := -1)
      (σQ := 2) h1m1_ne hσP_pos.le hσQ_pos.le
  have hP_eq : finiteAtomicMeasure t.2.1 t.1 = finiteAtomicMeasure p0 x0 :=
    congrArg Prod.fst ((huniq _ hmem2).trans (huniq _ ht0_mem2).symm)
  have hQ_eq : finiteAtomicMeasure t.2.2 t.1 = finiteAtomicMeasure q0 x0 :=
    congrArg Prod.snd ((huniq _ hmem2).trans (huniq _ ht0_mem2).symm)
  have hsupp_mem : ∀ i : Fin 2, 0 < t.2.1 i ∨ 0 < t.2.2 i →
      t.1 i = x0 0 ∨ t.1 i = x0 1 := by
    intro i hi
    have hpos_i : 0 < (finiteAtomicMeasure t.2.1 t.1) {t.1 i} ∨
        0 < (finiteAtomicMeasure t.2.2 t.1) {t.1 i} := by
      rcases hi with hpi | hqi
      · left
        rw [finiteAtomicMeasure_apply t.2.1 t.1 (measurableSet_singleton _)]
        refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpi) ?_
        have hle := Finset.single_le_sum (f := fun j : Fin 2 ↦
          ENNReal.ofReal (t.2.1 j) * ({t.1 i} : Set ℝ).indicator 1 (t.1 j))
          (fun _ _ ↦ bot_le) (Finset.mem_univ i)
        simpa using hle
      · right
        rw [finiteAtomicMeasure_apply t.2.2 t.1 (measurableSet_singleton _)]
        refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hqi) ?_
        have hle := Finset.single_le_sum (f := fun j : Fin 2 ↦
          ENNReal.ofReal (t.2.2 j) * ({t.1 i} : Set ℝ).indicator 1 (t.1 j))
          (fun _ _ ↦ bot_le) (Finset.mem_univ i)
        simpa using hle
    by_contra hnot
    push Not at hnot
    rcases hpos_i with hp_s | hq_s
    · rw [hP_eq, finiteAtomicMeasure_apply p0 x0 (measurableSet_singleton _),
        Fin.sum_univ_two] at hp_s
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hnot.1.symm),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hnot.2.symm)] at hp_s
    · rw [hQ_eq, finiteAtomicMeasure_apply q0 x0 (measurableSet_singleton _),
        Fin.sum_univ_two] at hq_s
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hnot.1.symm),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hnot.2.symm)] at hq_s
  have ht_inj_weight : ∀ i : Fin 2, 0 < t.2.1 i ∨ 0 < t.2.2 i := by
    by_contra hno
    push Not at hno
    rcases hno with ⟨i0, hi0p, hi0q⟩
    rw [mem_feasibleTupleSet_iff] at ht
    have hpz : t.2.1 i0 = 0 := le_antisymm hi0p (ht.2.1 i0)
    have hqz : t.2.2 i0 = 0 := le_antisymm hi0q (ht.2.2.2.1 i0)
    let j0 : Fin 2 := ⟨1 - i0.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩
    have hj0_ne : j0 ≠ i0 := fun h ↦ by
      have : j0.1 = i0.1 := congrArg Fin.val h
      have hi0lt : i0.1 < 2 := i0.2
      dsimp [j0] at this
      omega
    have hp_j0 : t.2.1 j0 = 1 := by
      have hs := ht.2.2.1
      rw [← Finset.add_sum_erase Finset.univ t.2.1 (Finset.mem_univ i0)] at hs
      have her : Finset.univ.erase i0 = {j0} := by
        ext k; fin_cases i0 <;> fin_cases k <;> simp [j0]
      rw [hpz, zero_add, her, Finset.sum_singleton] at hs
      exact hs
    have hvar_zero : Var[id; finiteAtomicMeasure t.2.1 t.1] = 0 := by
      rw [variance_finiteAtomicMeasure t.1 ht.2.1 ht.2.2.1]
      have hsub : Finset.univ = ({i0, j0} : Finset (Fin 2)) := by
        ext k; fin_cases i0 <;> fin_cases k <;> simp [j0]
      have hs1 : ∑ k : Fin 2, t.2.1 k * t.1 k = t.1 j0 := by
        rw [hsub, Finset.sum_pair hj0_ne.symm, hpz, hp_j0]; ring
      have hs2 : ∑ k : Fin 2, t.2.1 k * t.1 k ^ 2 = t.1 j0 ^ 2 := by
        rw [hsub, Finset.sum_pair hj0_ne.symm, hpz, hp_j0]; ring
      rw [hs1, hs2]; ring
    have hv_eq := (mem_momentPairSet_iff.mp hmeas_bd.2).2.2.2.2.2.2.2.2.1
    rw [hvar_zero] at hv_eq
    norm_num at hv_eq
  rintro ⟨i, hiR⟩
  rcases hsupp_mem i (ht_inj_weight i) with h0 | h1
  · have hlt : |x0 0| < 10 := abs_lt.mpr (by rw [hx00]; constructor <;> linarith)
    rw [h0] at hiR
    linarith
  · have hlt : |x0 1| < 10 := abs_lt.mpr (by rw [hx01]; constructor <;> linarith)
    rw [h1] at hiR
    linarith

/-- Explicit global-minimizer witness refuting the literal two-way statement of Lemma 3:
there exists a global minimizer `t` on `feasibleTupleSet 2 10 1 1 (-1) 2` that satisfies neither
disjunct of the literal Lemma 3 dichotomy. -/
theorem exists_globalMin_lemma3_literal_dichotomy_counterexample :
    ∃ t ∈ feasibleTupleSet 2 10 1 1 (-1) 2,
      IsMinOn
        (fun s : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          probTvDist (finiteAtomicMeasure s.2.1 s.1) (finiteAtomicMeasure s.2.2 s.1))
        (feasibleTupleSet 2 10 1 1 (-1) 2) t ∧
      ¬ (probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) =
          ((1 : ℝ) - (-1)) ^ 2 / (((1 : ℝ) + 2) ^ 2 + ((1 : ℝ) - (-1)) ^ 2) ∧
        ∀ i, |t.1 i| < 10) ∧
      ¬ (∃ i, |t.1 i| = 10) := by
  obtain ⟨hne, hfail⟩ := lemma3_literal_dichotomy_counterexample
  obtain ⟨t, ht, hmin⟩ := exists_isMinOn_feasibleTupleSet hne
  exact ⟨t, ht, hmin, hfail t ht⟩

/-- **Repaired two-way global minimum dichotomy on bounded support (Lemma 3, `minimum_condition`,
lines 302–315)**: whenever `feasibleTupleSet n R mP σP mQ σQ` contains a tuple achieving TV
distance at most `a² / ((σP + σQ)² + a²)`, the second (strict interior non-optimal) branch of
`globalMin_boundedDiscretePairSet_dichotomy` is impossible, yielding the exact two-way dichotomy
of Lemma 3. -/
theorem globalMin_boundedDiscretePairSet_two_way_dichotomy {n : ℕ} {R mP σP mQ σQ : ℝ}
    (hσP : 0 ≤ σP) (hσQ : 0 ≤ σQ) (hm_ne : mP ≠ mQ)
    (hatt : ∃ s ∈ feasibleTupleSet n R mP σP mQ σQ,
      probTvDist (finiteAtomicMeasure s.2.1 s.1) (finiteAtomicMeasure s.2.2 s.1) ≤
        (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2))
    {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)}
    (ht : t ∈ feasibleTupleSet n R mP σP mQ σQ)
    (hmin : IsMinOn
      (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        probTvDist (finiteAtomicMeasure s.2.1 s.1) (finiteAtomicMeasure s.2.2 s.1))
      (feasibleTupleSet n R mP σP mQ σQ) t) :
    (probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) =
        (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ∧
      (∀ i, |t.1 i| < R) ∧
      (0 < σP ∧ 0 < σQ →
        (finiteAtomicMeasure t.2.1 t.1, finiteAtomicMeasure t.2.2 t.1) ∈ threePointStarSet) ∧
      (¬ (0 < σP ∧ 0 < σQ) →
        (finiteAtomicMeasure t.2.1 t.1, finiteAtomicMeasure t.2.2 t.1) ∈ discretePairSet 2)) ∨
    (∃ i, |t.1 i| = R) := by
  rcases globalMin_boundedDiscretePairSet_dichotomy hσP hσQ hm_ne ht hmin with
    h1 | ⟨hgt, _⟩ | h3
  · exact Or.inl h1
  · obtain ⟨s, hs, hs_le⟩ := hatt
    have hmin_le :
        probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) ≤
          probTvDist (finiteAtomicMeasure s.2.1 s.1) (finiteAtomicMeasure s.2.2 s.1) :=
      hmin hs
    linarith
  · exact Or.inr h3

/-- **Existence + repaired two-way Lemma 3 dichotomy (`minimum_condition`, lines 302–315)**:
under the explicit support-size (`3 ≤ n` when `σP, σQ > 0`, `2 ≤ n` otherwise) and radius
conditions ensuring `[-R, R]` contains the canonical three-point star or two-point extremizer,
a global minimizer exists on `feasibleTupleSet n R mP σP mQ σQ` and satisfies the exact two-way
dichotomy of Lemma 3. -/
theorem exists_globalMin_boundedDiscretePairSet_two_way_dichotomy {n : ℕ} {R mP σP mQ σQ : ℝ}
    (hσP : 0 ≤ σP) (hσQ : 0 ≤ σQ) (hm_ne : mP ≠ mQ)
    (hn : if 0 < σP ∧ 0 < σQ then 3 ≤ n else 2 ≤ n)
    (hR : if 0 < σP ∧ 0 < σQ then
        |(mP * σQ + mQ * σP) / (σP + σQ)| ≤ R ∧
        |mP + σP * (σP + σQ) / (mP - mQ)| ≤ R ∧
        |mQ - σQ * (σP + σQ) / (mP - mQ)| ≤ R
      else if 0 < σP then |mQ| ≤ R ∧ |mP + σP ^ 2 / (mP - mQ)| ≤ R
      else if 0 < σQ then |mP| ≤ R ∧ |mQ - σQ ^ 2 / (mP - mQ)| ≤ R
      else |mP| ≤ R ∧ |mQ| ≤ R) :
    ∃ t ∈ feasibleTupleSet n R mP σP mQ σQ,
      IsMinOn
        (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
          probTvDist (finiteAtomicMeasure s.2.1 s.1) (finiteAtomicMeasure s.2.2 s.1))
        (feasibleTupleSet n R mP σP mQ σQ) t ∧
      ((probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) =
          (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ∧
        (∀ i, |t.1 i| < R) ∧
        (0 < σP ∧ 0 < σQ →
          (finiteAtomicMeasure t.2.1 t.1, finiteAtomicMeasure t.2.2 t.1) ∈ threePointStarSet) ∧
        (¬ (0 < σP ∧ 0 < σQ) →
          (finiteAtomicMeasure t.2.1 t.1, finiteAtomicMeasure t.2.2 t.1) ∈ discretePairSet 2)) ∨
      (∃ i, |t.1 i| = R)) := by
  have ha : mP - mQ ≠ 0 := sub_ne_zero.mpr hm_ne
  let a := mP - mQ
  let s := σP + σQ
  let d := s ^ 2 + a ^ 2
  have hd_pos : 0 < d := by positivity
  let p := a ^ 2 / d
  have hp_pos : 0 < p := div_pos (sq_pos_of_ne_zero ha) hd_pos
  have hp_le1 : p ≤ 1 := (div_le_one hd_pos).mpr (by linarith [sq_nonneg s])
  have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le1
  have hatt : ∃ u ∈ feasibleTupleSet n R mP σP mQ σQ,
      probTvDist (finiteAtomicMeasure u.2.1 u.1) (finiteAtomicMeasure u.2.2 u.1) ≤ p := by
    by_cases hpos : 0 < σP ∧ 0 < σQ
    · simp only [hpos, ↓reduceIte] at hn hR
      rcases hpos with ⟨hσP_pos, hσQ_pos⟩
      have hs_pos : 0 < s := add_pos hσP_pos hσQ_pos
      rcases hR with ⟨hx1R, hx2R, hx3R⟩
      let x1 := (mP * σQ + mQ * σP) / s
      let x2 := mP + σP * s / a
      let x3 := mQ - σQ * s / a
      let x3v : Fin 3 → ℝ := ![x1, x2, x3]
      let p3v : Fin 3 → ℝ := ![1 - p, p, 0]
      let q3v : Fin 3 → ℝ := ![1 - p, 0, p]
      have hsplit {k : ℕ} (hk : k ≤ n) (f : Fin k → ℝ) (g : Fin n → ℝ)
          (hg : ∀ i : Fin n, g i = if h : i.1 < k then f ⟨i.1, h⟩ else 0) :
          ∑ i : Fin n, g i = ∑ j : Fin k, f j := by
        let lift : Fin k ↪ Fin n :=
          ⟨fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
        have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ Finset.univ.map lift →
            g i = 0 := by
          intro i _ hnot
          have hge : ¬ i.1 < k := fun hlt ↦
            hnot (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [hg i, dite_eq_right_of_eq_false (eq_false hge)]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map lift)) hzero,
          Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hg (lift j)]
        exact dite_eq_left_of_eq_true (eq_true (j.2 : (lift j).1 < k))
      let x : Fin n → ℝ := fun i ↦ if h : i.1 < 3 then x3v ⟨i.1, h⟩ else x1
      let pu : Fin n → ℝ := fun i ↦ if h : i.1 < 3 then p3v ⟨i.1, h⟩ else 0
      let qu : Fin n → ℝ := fun i ↦ if h : i.1 < 3 then q3v ⟨i.1, h⟩ else 0
      have hx_R : ∀ i, |x i| ≤ R := fun i ↦ by
        dsimp [x]
        by_cases hi : i.1 < 3
        · rw [dite_eq_left_of_eq_true (eq_true hi)]
          rcases (⟨i.1, hi⟩ : Fin 3) with ⟨v, hv⟩
          interval_cases v
          · simpa [x3v, x1] using hx1R
          · simpa [x3v, x2] using hx2R
          · simpa [x3v, x3] using hx3R
        · rw [dite_eq_right_of_eq_false (eq_false hi)]; exact hx1R
      have hpu_nn : ∀ i, 0 ≤ pu i := fun i ↦ by
        dsimp [pu]
        by_cases hi : i.1 < 3
        · rw [dite_eq_left_of_eq_true (eq_true hi)]
          rcases (⟨i.1, hi⟩ : Fin 3) with ⟨v, hv⟩
          interval_cases v
          · simpa [p3v] using h1mp_nn
          · simpa [p3v] using hp_pos.le
          · simp [p3v]
        · rw [dite_eq_right_of_eq_false (eq_false hi)]
      have hqu_nn : ∀ i, 0 ≤ qu i := fun i ↦ by
        dsimp [qu]
        by_cases hi : i.1 < 3
        · rw [dite_eq_left_of_eq_true (eq_true hi)]
          rcases (⟨i.1, hi⟩ : Fin 3) with ⟨v, hv⟩
          interval_cases v
          · simpa [q3v] using h1mp_nn
          · simp [q3v]
          · simpa [q3v] using hp_pos.le
        · rw [dite_eq_right_of_eq_false (eq_false hi)]
      have hpu_sum : ∑ i, pu i = 1 := by
        rw [hsplit hn p3v pu (fun _ ↦ rfl), Fin.sum_univ_three]
        simp [p3v]
      have hqu_sum : ∑ i, qu i = 1 := by
        rw [hsplit hn q3v qu (fun _ ↦ rfl), Fin.sum_univ_three]
        simp [q3v]
      have hmPu : ∑ i, pu i * x i = mP := by
        rw [hsplit hn (fun j ↦ p3v j * x3v j) (fun i ↦ pu i * x i) (fun i ↦ by
          dsimp [pu, x]; by_cases hi : i.1 < 3 <;> simp [hi])]
        rw [Fin.sum_univ_three]
        change (1 - p) * x1 + p * x2 + 0 * x3 = mP
        dsimp [p, x1, x2, d, s, a]
        field_simp [hd_pos.ne', hs_pos.ne', ha]; ring
      have hsPu : ∑ i, pu i * x i ^ 2 = mP ^ 2 + σP ^ 2 := by
        rw [hsplit hn (fun j ↦ p3v j * x3v j ^ 2) (fun i ↦ pu i * x i ^ 2) (fun i ↦ by
          dsimp [pu, x]; by_cases hi : i.1 < 3 <;> simp [hi])]
        rw [Fin.sum_univ_three]
        change (1 - p) * x1 ^ 2 + p * x2 ^ 2 + 0 * x3 ^ 2 = mP ^ 2 + σP ^ 2
        dsimp [p, x1, x2, d, s, a]
        field_simp [hd_pos.ne', hs_pos.ne', ha]; ring
      have hmQu : ∑ i, qu i * x i = mQ := by
        rw [hsplit hn (fun j ↦ q3v j * x3v j) (fun i ↦ qu i * x i) (fun i ↦ by
          dsimp [qu, x]; by_cases hi : i.1 < 3 <;> simp [hi])]
        rw [Fin.sum_univ_three]
        change (1 - p) * x1 + 0 * x2 + p * x3 = mQ
        dsimp [p, x1, x3, d, s, a]
        field_simp [hd_pos.ne', hs_pos.ne', ha]; ring
      have hsQu : ∑ i, qu i * x i ^ 2 = mQ ^ 2 + σQ ^ 2 := by
        rw [hsplit hn (fun j ↦ q3v j * x3v j ^ 2) (fun i ↦ qu i * x i ^ 2) (fun i ↦ by
          dsimp [qu, x]; by_cases hi : i.1 < 3 <;> simp [hi])]
        rw [Fin.sum_univ_three]
        change (1 - p) * x1 ^ 2 + 0 * x2 ^ 2 + p * x3 ^ 2 = mQ ^ 2 + σQ ^ 2
        dsimp [p, x1, x3, d, s, a]
        field_simp [hd_pos.ne', hs_pos.ne', ha]; ring
      have htv_le : probTvDist (finiteAtomicMeasure pu x) (finiteAtomicMeasure qu x) ≤ p := by
        refine (probTvDist_finiteAtomicMeasure_le x hpu_nn hqu_nn).trans_eq ?_
        rw [hsplit hn (fun j ↦ |p3v j - q3v j|) (fun i ↦ |pu i - qu i|) (fun i ↦ by
          dsimp [pu, qu]; by_cases hi : i.1 < 3 <;> simp [hi]), Fin.sum_univ_three]
        change 1 / 2 * (|(1 - p) - (1 - p)| + |p - 0| + |0 - p|) = p
        rw [sub_self, abs_zero, sub_zero, zero_sub, abs_neg, abs_of_nonneg hp_pos.le]; ring
      exact ⟨(x, pu, qu),
        mem_feasibleTupleSet_iff.mpr
          ⟨hx_R, hpu_nn, hpu_sum, hqu_nn, hqu_sum, hmPu, hsPu, hmQu, hsQu⟩,
        htv_le⟩
    · simp only [hpos, ↓reduceIte] at hn hR
      have build2 (x1 x2 : ℝ) (p2v q2v : Fin 2 → ℝ) (hx1R : |x1| ≤ R) (hx2R : |x2| ≤ R)
          (hp2_nn : ∀ j, 0 ≤ p2v j) (hq2_nn : ∀ j, 0 ≤ q2v j) :
          ∃ u : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
            (∀ i, |u.1 i| ≤ R) ∧ (∀ i, 0 ≤ u.2.1 i) ∧ (∀ i, 0 ≤ u.2.2 i) ∧
            (∑ i, u.2.1 i = ∑ j : Fin 2, p2v j) ∧
            (∑ i, u.2.2 i = ∑ j : Fin 2, q2v j) ∧
            (∑ i, u.2.1 i * u.1 i = ∑ j : Fin 2, p2v j * (![x1, x2] : Fin 2 → ℝ) j) ∧
            (∑ i, u.2.1 i * u.1 i ^ 2 =
              ∑ j : Fin 2, p2v j * (![x1, x2] : Fin 2 → ℝ) j ^ 2) ∧
            (∑ i, u.2.2 i * u.1 i = ∑ j : Fin 2, q2v j * (![x1, x2] : Fin 2 → ℝ) j) ∧
            (∑ i, u.2.2 i * u.1 i ^ 2 =
              ∑ j : Fin 2, q2v j * (![x1, x2] : Fin 2 → ℝ) j ^ 2) ∧
            probTvDist (finiteAtomicMeasure u.2.1 u.1) (finiteAtomicMeasure u.2.2 u.1) ≤
              1 / 2 * ∑ j : Fin 2, |p2v j - q2v j| := by
        let x2v : Fin 2 → ℝ := ![x1, x2]
        let x : Fin n → ℝ := fun i ↦ if h : i.1 < 2 then x2v ⟨i.1, h⟩ else x1
        let pu : Fin n → ℝ := fun i ↦ if h : i.1 < 2 then p2v ⟨i.1, h⟩ else 0
        let qu : Fin n → ℝ := fun i ↦ if h : i.1 < 2 then q2v ⟨i.1, h⟩ else 0
        have hsplit (f : Fin 2 → ℝ) (g : Fin n → ℝ)
            (hg : ∀ i : Fin n, g i = if h : i.1 < 2 then f ⟨i.1, h⟩ else 0) :
            ∑ i : Fin n, g i = ∑ j : Fin 2, f j := by
          let lift : Fin 2 ↪ Fin n :=
            ⟨fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
          have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ Finset.univ.map lift →
              g i = 0 := by
            intro i _ hnot
            have hge : ¬ i.1 < 2 := fun hlt ↦
              hnot (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            rw [hg i, dite_eq_right_of_eq_false (eq_false hge)]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map lift)) hzero,
            Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hg (lift j)]
          exact dite_eq_left_of_eq_true (eq_true (j.2 : (lift j).1 < 2))
        have hxR : ∀ i, |x i| ≤ R := fun i ↦ by
          dsimp [x]
          by_cases hi : i.1 < 2
          · rw [dite_eq_left_of_eq_true (eq_true hi)]
            rcases (⟨i.1, hi⟩ : Fin 2) with ⟨v, hv⟩
            interval_cases v
            · simpa [x2v] using hx1R
            · simpa [x2v] using hx2R
          · rw [dite_eq_right_of_eq_false (eq_false hi)]; exact hx1R
        have hpu_nn : ∀ i, 0 ≤ pu i := fun i ↦ by
          dsimp [pu]
          by_cases hi : i.1 < 2
          · rw [dite_eq_left_of_eq_true (eq_true hi)]; exact hp2_nn _
          · rw [dite_eq_right_of_eq_false (eq_false hi)]
        have hqu_nn : ∀ i, 0 ≤ qu i := fun i ↦ by
          dsimp [qu]
          by_cases hi : i.1 < 2
          · rw [dite_eq_left_of_eq_true (eq_true hi)]; exact hq2_nn _
          · rw [dite_eq_right_of_eq_false (eq_false hi)]
        refine ⟨(x, pu, qu), hxR, hpu_nn, hqu_nn,
          hsplit p2v pu (fun _ ↦ rfl), hsplit q2v qu (fun _ ↦ rfl),
          hsplit _ _ (fun i ↦ by dsimp [pu, x]; by_cases hi : i.1 < 2 <;> simp [hi, x2v]),
          hsplit _ _ (fun i ↦ by dsimp [pu, x]; by_cases hi : i.1 < 2 <;> simp [hi, x2v]),
          hsplit _ _ (fun i ↦ by dsimp [qu, x]; by_cases hi : i.1 < 2 <;> simp [hi, x2v]),
          hsplit _ _ (fun i ↦ by dsimp [qu, x]; by_cases hi : i.1 < 2 <;> simp [hi, x2v]), ?_⟩
        refine (probTvDist_finiteAtomicMeasure_le x hpu_nn hqu_nn).trans_eq ?_
        rw [hsplit (fun j ↦ |p2v j - q2v j|) (fun i ↦ |pu i - qu i|) (fun i ↦ by
          dsimp [pu, qu]; by_cases hi : i.1 < 2 <;> simp [hi])]
      by_cases hσP_pos : 0 < σP
      · have hσQ_z : σQ = 0 := by
          rcases eq_or_lt_of_le hσQ with h0 | hqpos
          · exact h0.symm
          · exact False.elim (hpos ⟨hσP_pos, hqpos⟩)
        subst hσQ_z
        simp only [hσP_pos, ↓reduceIte] at hR
        let x1 := mQ
        let x2 := mP + σP ^ 2 / a
        have hp2_nn : ∀ j : Fin 2, 0 ≤ (![1 - p, p] : Fin 2 → ℝ) j := fun j ↦ by
          fin_cases j <;> simp [h1mp_nn, hp_pos.le]
        have hq2_nn : ∀ j : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) j := fun j ↦ by
          fin_cases j <;> norm_num
        obtain ⟨u, hxR, hpu_nn, hqu_nn, hp_s, hq_s, hmP_u, hsP_u, hmQ_u, hsQ_u, htv⟩ :=
          build2 x1 x2 ![1 - p, p] ![1, 0] hR.1 hR.2 hp2_nn hq2_nn
        have hmP0 : ∑ j : Fin 2, (![1 - p, p] : Fin 2 → ℝ) j * (![x1, x2] : Fin 2 → ℝ) j = mP := by
          rw [Fin.sum_univ_two]
          change (1 - p) * x1 + p * x2 = mP
          dsimp [p, x1, x2, d, s, a]; field_simp [hd_pos.ne', ha]; ring
        have hsP0 : ∑ j : Fin 2, (![1 - p, p] : Fin 2 → ℝ) j *
            (![x1, x2] : Fin 2 → ℝ) j ^ 2 = mP ^ 2 + σP ^ 2 := by
          rw [Fin.sum_univ_two]
          change (1 - p) * x1 ^ 2 + p * x2 ^ 2 = mP ^ 2 + σP ^ 2
          dsimp [p, x1, x2, d, s, a]; field_simp [hd_pos.ne', ha]; ring
        have htv_eq : 1 / 2 * ∑ j : Fin 2, |(![1 - p, p] : Fin 2 → ℝ) j -
            (![1, 0] : Fin 2 → ℝ) j| = p := by
          rw [Fin.sum_univ_two]
          change 1 / 2 * (|(1 - p) - 1| + |p - 0|) = p
          rw [show (1 - p) - 1 = -p by ring, abs_neg, sub_zero, abs_of_nonneg hp_pos.le]; ring
        exact ⟨u, mem_feasibleTupleSet_iff.mpr
            ⟨hxR, hpu_nn, by rw [hp_s, Fin.sum_univ_two]; norm_num,
            hqu_nn, by rw [hq_s, Fin.sum_univ_two]; norm_num,
            hmP_u.trans hmP0, hsP_u.trans hsP0,
            hmQ_u.trans (by simp [Fin.sum_univ_two, x1]),
            hsQ_u.trans (by simp [Fin.sum_univ_two, x1])⟩,
          htv.trans_eq htv_eq⟩
      · have hσP_z : σP = 0 := le_antisymm (not_lt.mp hσP_pos) hσP
        subst hσP_z
        simp only [lt_irrefl, ↓reduceIte] at hR
        by_cases hσQ_pos : 0 < σQ
        · simp only [hσQ_pos, ↓reduceIte] at hR
          let x1 := mP
          let x2 := mQ - σQ ^ 2 / a
          have hp2_nn : ∀ j : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) j := fun j ↦ by
            fin_cases j <;> norm_num
          have hq2_nn : ∀ j : Fin 2, 0 ≤ (![1 - p, p] : Fin 2 → ℝ) j := fun j ↦ by
            fin_cases j <;> simp [h1mp_nn, hp_pos.le]
          obtain ⟨u, hxR, hpu_nn, hqu_nn, hp_s, hq_s, hmP_u, hsP_u, hmQ_u, hsQ_u, htv⟩ :=
            build2 x1 x2 ![1, 0] ![1 - p, p] hR.1 hR.2 hp2_nn hq2_nn
          have hmQ0 : ∑ j : Fin 2, (![1 - p, p] : Fin 2 → ℝ) j *
              (![x1, x2] : Fin 2 → ℝ) j = mQ := by
            rw [Fin.sum_univ_two]
            change (1 - p) * x1 + p * x2 = mQ
            dsimp [p, x1, x2, d, s, a]; field_simp [hd_pos.ne', ha]; ring
          have hsQ0 : ∑ j : Fin 2, (![1 - p, p] : Fin 2 → ℝ) j *
              (![x1, x2] : Fin 2 → ℝ) j ^ 2 = mQ ^ 2 + σQ ^ 2 := by
            rw [Fin.sum_univ_two]
            change (1 - p) * x1 ^ 2 + p * x2 ^ 2 = mQ ^ 2 + σQ ^ 2
            dsimp [p, x1, x2, d, s, a]; field_simp [hd_pos.ne', ha]; ring
          have htv_eq : 1 / 2 * ∑ j : Fin 2, |(![1, 0] : Fin 2 → ℝ) j -
              (![1 - p, p] : Fin 2 → ℝ) j| = p := by
            rw [Fin.sum_univ_two]
            change 1 / 2 * (|1 - (1 - p)| + |0 - p|) = p
            rw [show (1 : ℝ) - (1 - p) = p by ring, zero_sub, abs_neg,
              abs_of_nonneg hp_pos.le]; ring
          exact ⟨u, mem_feasibleTupleSet_iff.mpr
              ⟨hxR, hpu_nn, by rw [hp_s, Fin.sum_univ_two]; norm_num,
              hqu_nn, by rw [hq_s, Fin.sum_univ_two]; norm_num,
              hmP_u.trans (by simp [Fin.sum_univ_two, x1]),
              hsP_u.trans (by simp [Fin.sum_univ_two, x1]),
              hmQ_u.trans hmQ0, hsQ_u.trans hsQ0⟩,
            htv.trans_eq htv_eq⟩
        · have hσQ_z : σQ = 0 := le_antisymm (not_lt.mp hσQ_pos) hσQ
          subst hσQ_z
          simp only [lt_irrefl, ↓reduceIte] at hR
          have hp2_nn : ∀ j : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) j := fun j ↦ by
            fin_cases j <;> norm_num
          have hq2_nn : ∀ j : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℝ) j := fun j ↦ by
            fin_cases j <;> norm_num
          obtain ⟨u, hxR, hpu_nn, hqu_nn, hp_s, hq_s, hmP_u, hsP_u, hmQ_u, hsQ_u, htv⟩ :=
            build2 mP mQ ![1, 0] ![0, 1] hR.1 hR.2 hp2_nn hq2_nn
          have hp_val : p = 1 := by
            dsimp [p, d, s]; have hden : (0 + 0 : ℝ) ^ 2 + a ^ 2 = a ^ 2 := by ring
            rw [hden, div_self (pow_ne_zero 2 ha)]
          have htv_eq : 1 / 2 * ∑ j : Fin 2, |(![1, 0] : Fin 2 → ℝ) j -
              (![0, 1] : Fin 2 → ℝ) j| = p := by
            rw [Fin.sum_univ_two, hp_val]; norm_num
          exact ⟨u, mem_feasibleTupleSet_iff.mpr
              ⟨hxR, hpu_nn, by rw [hp_s, Fin.sum_univ_two]; norm_num,
              hqu_nn, by rw [hq_s, Fin.sum_univ_two]; norm_num,
              hmP_u.trans (by simp [Fin.sum_univ_two]),
              hsP_u.trans (by simp [Fin.sum_univ_two]),
              hmQ_u.trans (by simp [Fin.sum_univ_two]),
              hsQ_u.trans (by simp [Fin.sum_univ_two])⟩,
            htv.trans_eq htv_eq⟩
  obtain ⟨u, hu_mem, hu_le⟩ := hatt
  obtain ⟨t, ht, hmin⟩ := exists_isMinOn_feasibleTupleSet ⟨u, hu_mem⟩
  exact ⟨t, ht, hmin,
    globalMin_boundedDiscretePairSet_two_way_dichotomy hσP hσQ hm_ne ⟨u, hu_mem, hu_le⟩ ht hmin⟩

end Papers.arxiv_2212_05820
