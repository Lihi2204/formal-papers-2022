module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.CovarianceSigns
public import Papers.arxiv_2207_00926.BivariateExpansions
public import Papers.arxiv_2207_00926.CumulantMoments
public import Papers.arxiv_2207_00926.MultivariateCumulantsPointwise
public import Papers.arxiv_2207_00926.CovarianceBounds

/-!
# Leading-Term and Chebyshev Bounds for Lemma 5 (`lem-7`, `arXiv:2207.00926v1`)

This module supplies the second-moment bivariate expansion bounds and Chebyshev product estimate
backing the leading-term cancellation in Lemma 5 (`\label{lem-7}` of `Supp.tex:662-724`):

- `chebyshev_sum_one_cube_le`: `(∑ f) * (∑ f^3) ≤ (#univ) * ∑ f^4` for `f ≥ 0`.
- `abs_I11_add_I22_le`: bounds `|I11 + I22|` by `|I23| + O(S0 + p0 + Var[S]) + O(S4)` using
  `Var[R]` and `Var[V] + 2 * Cov(V, S)` under `c0 * p ≤ p0`.
- `abs_I11_add_I22_le_unscaled`: bounds `|I11 + I22|` by `|I23| + O(S0 + p + Var[S]) + O(S4)`
  under `(Cond-2)` with zero lower-fraction assumption on `p0 / p`.
- `abs_I11_mul_I23_le`: bounds `3 * |I11| * |I23|` by `(1/2) * dCoef1Bound^2 * dCoef3Bound^2 *
  p^2 * S4` via `chebyshev_sum_one_cube_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Chebyshev Inequality and Leading-Term `I11 + I22` Bound -/

section LeadingTermBounds

private lemma abs_sum2_le_mul_sum2 {α : Type*} (S : Finset α) (c : ℝ) (f g : α → α → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, |f i j| ≤ c * g i j) :
    |∑ i ∈ S, ∑ j ∈ S, f i j| ≤ c * ∑ i ∈ S, ∑ j ∈ S, g i j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => h i hi j hj

/-- Chebyshev's sum inequality for powers `(1, 3)` on nonnegative values over a finite type:
`(∑ x, f x) * (∑ x, f x ^ 3) ≤ Fintype.card α * ∑ x, f x ^ 4`. -/
theorem chebyshev_sum_one_cube_le {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x : α, f x) * (∑ x : α, f x ^ 3) ≤ (Fintype.card α : ℝ) * ∑ x : α, f x ^ 4 := by
  have hnonneg : 0 ≤ ∑ x : α, ∑ y : α,
      (f x - f y) ^ 2 * (f x ^ 2 + f x * f y + f y ^ 2) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (sq_nonneg _) (by
        have hx := hf x
        have hy := hf y
        positivity)
  have hid : ∀ x y : α, (f x - f y) ^ 2 * (f x ^ 2 + f x * f y + f y ^ 2) =
      f x ^ 4 + f y ^ 4 - f x * f y ^ 3 - f y * f x ^ 3 := fun x y => by ring
  simp_rw [hid] at hnonneg
  have hsum : (∑ x : α, ∑ y : α, (f x ^ 4 + f y ^ 4 - f x * f y ^ 3 - f y * f x ^ 3)) =
      2 * (Fintype.card α : ℝ) * (∑ x : α, f x ^ 4) -
        2 * (∑ x : α, f x) * (∑ x : α, f x ^ 3) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hsum] at hnonneg
  linarith only [hnonneg]

private lemma sum_offDiag_covTest_all_eq {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) :
    |(∑ i : Fin p, ∑ j : Fin p, if i ≠ j then covTest t μ Sigma i j else 0) -
        ((∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
              dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) +
          (1 / 2 : ℝ) * (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
              dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0) +
          (1 / 6 : ℝ) * (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
              dCoef3 t (μ i) * dCoef3 t (μ j) * Sigma i j ^ 3 else 0))| ≤
      bivariateExpandConst * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0 := by
  have hI11 : (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
        dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) =
      ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
        dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0 := by
    have hu : ∀ a b : Fin p, (a ∉ H1 μ ∨ b ∉ H1 μ) →
        dCoef1 t (μ a) * dCoef1 t (μ b) * Sigma a b = 0 := fun a b h => by
      rcases h with ha | hb
      · have ha0 : μ a = 0 := not_not.mp fun hne => ha ((mem_H1_iff μ a).mpr hne)
        simp [ha0, dCoef1_zero ht]
      · have hb0 : μ b = 0 := not_not.mp fun hne => hb ((mem_H1_iff μ b).mpr hne)
        simp [hb0, dCoef1_zero ht]
    simpa [Finset.univ_inter] using
      sum2_H1_eq_sum2 Finset.univ μ (fun a b => dCoef1 t (μ a) * dCoef1 t (μ b) * Sigma a b) hu
  rw [hI11]
  have happrox_eq : (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
        dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) +
      (1 / 2 : ℝ) * (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
        dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0) +
      (1 / 6 : ℝ) * (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
        dCoef3 t (μ i) * dCoef3 t (μ j) * Sigma i j ^ 3 else 0) =
      ∑ i : Fin p, ∑ j : Fin p,
        if i ≠ j then bivariateCovApprox (μ i) (μ j) t (Sigma i j) else 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, bivariateCovApprox_def,
        dCoef1_def, dCoef2_def, dCoef3_def]
      ring
  rw [happrox_eq, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  refine abs_sum2_le_mul_sum2 Finset.univ bivariateExpandConst _ _ fun i _ j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
    exact lem4_general ht hSigma hdiag i j

private lemma sum_offDiag_covTest_notH1_eq {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) :
    |((∑ i : Fin p, ∑ j : Fin p, if i ≠ j then covTest t μ Sigma i j else 0) -
          (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then covTest t μ Sigma i j else 0)) -
        ((1 / 2 : ℝ) * (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
              dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0) -
          (1 / 2 : ℝ) * (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
              dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0))| ≤
      bivariateExpandConst * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0 := by
  have hc1 : ∀ f : Fin p → Fin p → ℝ,
      (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then f i j else 0) -
        (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then f i j else 0) =
      ∑ i : Fin p, ∑ j : Fin p,
        if i ≠ j ∧ ¬ (i ∈ H1 μ ∧ j ∈ H1 μ) then f i j else 0 := fun f => by
    rw [sum_univ_split_H0_H1 μ (fun i j => if i ≠ j then f i j else 0), add_sub_cancel_right]
    have hRHS := sum_univ_split_H0_H1 μ
      (fun i j => if i ≠ j ∧ ¬ (i ∈ H1 μ ∧ j ∈ H1 μ) then f i j else 0)
    have hd0 : ∀ i ∈ H0 μ, i ∉ H1 μ := fun i hi => Finset.disjoint_left.mp (disjoint_H0_H1 μ) hi
    have h00 : (∑ i ∈ H0 μ, ∑ j ∈ H0 μ,
          if i ≠ j ∧ ¬ (i ∈ H1 μ ∧ j ∈ H1 μ) then f i j else 0) =
        ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then f i j else 0 :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => by
        simp [hd0 i hi]
    have h01 : (∑ i ∈ H0 μ, ∑ j ∈ H1 μ,
          if i ≠ j ∧ ¬ (i ∈ H1 μ ∧ j ∈ H1 μ) then f i j else 0) =
        ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, if i ≠ j then f i j else 0 :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => by
        simp [hd0 i hi]
    have h10 : (∑ i ∈ H1 μ, ∑ j ∈ H0 μ,
          if i ≠ j ∧ ¬ (i ∈ H1 μ ∧ j ∈ H1 μ) then f i j else 0) =
        ∑ i ∈ H1 μ, ∑ j ∈ H0 μ, if i ≠ j then f i j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
        simp [hd0 j hj]
    have h11 : (∑ i ∈ H1 μ, ∑ j ∈ H1 μ,
          if i ≠ j ∧ ¬ (i ∈ H1 μ ∧ j ∈ H1 μ) then f i j else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by simp [hi, hj]
    rw [hRHS, h00, h01, h10, h11, add_zero]
  rw [hc1 (covTest t μ Sigma)]
  have happrox_eq : (1 / 2 : ℝ) * (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
        dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0) -
      (1 / 2 : ℝ) * (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
        dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0) =
      ∑ i : Fin p, ∑ j : Fin p, if i ≠ j ∧ ¬ (i ∈ H1 μ ∧ j ∈ H1 μ) then
        bivariateCovApprox (μ i) (μ j) t (Sigma i j) else 0 := by
    rw [← mul_sub,
      hc1 (fun i j => dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hc : i ≠ j ∧ ¬ (i ∈ H1 μ ∧ j ∈ H1 μ)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc),
        bivariateCovApprox_def, dCoef2_def, dCoef2_def]
      rcases not_and_or.mp hc.2 with hi0 | hj0
      · have hi : μ i = 0 := not_not.mp fun hne => hi0 ((mem_H1_iff μ i).mpr hne)
        simp only [hi, Ccoef_diff_zero_odd ht (by decide : Odd 1),
          Ccoef_diff_zero_odd ht (by decide : Odd 3)]
        ring
      · have hj : μ j = 0 := not_not.mp fun hne => hj0 ((mem_H1_iff μ j).mpr hne)
        simp only [hj, Ccoef_diff_zero_odd ht (by decide : Odd 1),
          Ccoef_diff_zero_odd ht (by decide : Odd 3)]
        ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
      ring
  rw [happrox_eq, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  refine abs_sum2_le_mul_sum2 Finset.univ bivariateExpandConst _ _ fun i _ j _ => ?_
  by_cases hc : i ≠ j ∧ ¬ (i ∈ H1 μ ∧ j ∈ H1 μ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc),
      ite_eq_left_of_eq_true _ _ (eq_true hc.1)]
    exact lem4_general ht hSigma hdiag i j
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc),
      sub_self, abs_zero]
    have hB := bivariateExpandConst_pos.le
    split_ifs <;> positivity

private lemma abs_I22_H1_le {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    |∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0| ≤
      dCoef2Bound ^ 2 * ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0 := by
  refine abs_sum2_le_mul_sum2 (H1 μ) (dCoef2Bound ^ 2) _ _ fun i _ j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, abs_mul, abs_pow, sq_abs]
    have h1 := abs_dCoef2_le t (μ i)
    have h2 := abs_dCoef2_le t (μ j)
    have hb := dCoef2Bound_nonneg
    have hsq := sq_nonneg (Sigma i j)
    calc |dCoef2 t (μ i)| * |dCoef2 t (μ j)| * Sigma i j ^ 2
        ≤ dCoef2Bound * dCoef2Bound * Sigma i j ^ 2 := by gcongr
      _ = dCoef2Bound ^ 2 * Sigma i j ^ 2 := by ring

private lemma abs_I11_add_I22_core_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hZ : HasLaw Z (multivariateGaussian μ Sigma) P) (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) :
    |(∑ i ∈ H1 μ, ∑ j ∈ H1 μ,
        if i ≠ j then dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) +
      (∑ k : Fin p, ∑ l : Fin p,
        if k ≠ l then dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0)| ≤
      |(1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p,
          if i ≠ j then dCoef3 t (μ i) * dCoef3 t (μ j) * Sigma i j ^ 3 else 0| +
        4 * Var[fun ω => VCount t μ (Z ω); P] +
        3 * Var[fun ω => SCount t μ (Z ω); P] +
        |2 * ((p0 μ : ℝ) * t * (1 - t)) + ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))| +
        (1 / 2 : ℝ) * |∑ i ∈ H1 μ, ∑ j ∈ H1 μ,
          if i ≠ j then dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0| +
        2 * bivariateExpandConst *
          ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0 := by
  set I11 := ∑ i ∈ H1 μ, ∑ j ∈ H1 μ,
    if i ≠ j then dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0
  set I22 := ∑ k : Fin p, ∑ l : Fin p,
    if k ≠ l then dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0
  set I23 := (1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p,
    if i ≠ j then dCoef3 t (μ i) * dCoef3 t (μ j) * Sigma i j ^ 3 else 0
  set I22_H1 := ∑ i ∈ H1 μ, ∑ j ∈ H1 μ,
    if i ≠ j then dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0
  set diagSum := 2 * ((p0 μ : ℝ) * t * (1 - t)) +
    ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmem_ind : ∀ j : Fin p, MemLp (fun ω => testInd t (Z ω) j) 2 P :=
    fun j => memLp_testInd hZ.aemeasurable t j 2
  have hmem_V : MemLp (fun ω => VCount t μ (Z ω)) 2 P := by
    have hV : (fun ω => VCount t μ (Z ω)) = ∑ j ∈ H0 μ, fun ω => testInd t (Z ω) j := by
      ext ω; simp [VCount_def]
    rw [hV]; exact memLp_finsetSum' (H0 μ) fun j _ => hmem_ind j
  have hmem_S : MemLp (fun ω => SCount t μ (Z ω)) 2 P := by
    have hS : (fun ω => SCount t μ (Z ω)) = ∑ j ∈ H1 μ, fun ω => testInd t (Z ω) j := by
      ext ω; simp [SCount_def]
    rw [hS]; exact memLp_finsetSum' (H1 μ) fun j _ => hmem_ind j
  have hcov_eq : ∀ i j : Fin p,
      cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] = covTest t μ Sigma i j :=
    fun i j => cov_testInd_eq_hasLaw Sigma hZ t i j
  have hdiag0 : ∑ i ∈ H0 μ, covTest t μ Sigma i i = (p0 μ : ℝ) * t * (1 - t) := by
    have hpt : ∀ i ∈ H0 μ, covTest t μ Sigma i i = t * (1 - t) := fun i hi => by
      rw [covTest_def, ← cov_testInd_eq_hasLaw Sigma hZ t i i,
        covariance_self (hmem_ind i).aemeasurable,
        variance_testInd_eq hZ hSigma hdiag ht i, (mem_H0_iff μ i).mp hi, xiFun_zero ht]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, ← p0_def]
    ring
  have hdiag1 : ∑ i ∈ H1 μ, covTest t μ Sigma i i =
      ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covTest_def, ← cov_testInd_eq_hasLaw Sigma hZ t i i,
      covariance_self (hmem_ind i).aemeasurable,
      variance_testInd_eq hZ hSigma hdiag ht i]
  have hsplit_diag : ∀ S : Finset (Fin p),
      (∑ i ∈ S, ∑ j ∈ S, covTest t μ Sigma i j) =
        (∑ i ∈ S, covTest t μ Sigma i i) +
          ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then covTest t μ Sigma i j else 0 := fun S => by
    have hpt : ∀ i ∈ S, (∑ j ∈ S, covTest t μ Sigma i j) =
        covTest t μ Sigma i i + ∑ j ∈ S, if i ≠ j then covTest t μ Sigma i j else 0 := by
      intro i hi
      have hpt2 : ∀ j ∈ S, covTest t μ Sigma i j =
          (if j = i then covTest t μ Sigma i i else 0) +
            if i ≠ j then covTest t μ Sigma i j else 0 := fun j _ => by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [Finset.sum_congr rfl hpt2, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hi]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  have hvarR_eq : Var[fun ω => RCount t (Z ω); P] =
      (p0 μ : ℝ) * t * (1 - t) + (∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))) +
        ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then covTest t μ Sigma i j else 0 := by
    have hR : (fun ω => RCount t (Z ω)) = ∑ j : Fin p, fun ω => testInd t (Z ω) j := by
      ext ω; simp [RCount_def]
    rw [hR, variance_sum' (fun j _ => hmem_ind j)]
    simp_rw [hcov_eq]
    rw [hsplit_diag Finset.univ]
    have hdiag_split : ∑ i : Fin p, covTest t μ Sigma i i =
        (p0 μ : ℝ) * t * (1 - t) + ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i)) := by
      rw [← H0_union_H1 μ, Finset.sum_union (disjoint_H0_H1 μ), hdiag0, hdiag1]
    rw [hdiag_split]
  have hvarV_covVS_eq : Var[fun ω => VCount t μ (Z ω); P] +
        2 * cov[fun ω => VCount t μ (Z ω), fun ω => SCount t μ (Z ω); P] =
      (p0 μ : ℝ) * t * (1 - t) +
        ((∑ i : Fin p, ∑ j : Fin p, if i ≠ j then covTest t μ Sigma i j else 0) -
          ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then covTest t μ Sigma i j else 0) := by
    have hV : (fun ω => VCount t μ (Z ω)) = ∑ j ∈ H0 μ, fun ω => testInd t (Z ω) j := by
      ext ω; simp [VCount_def]
    have hS : (fun ω => SCount t μ (Z ω)) = ∑ j ∈ H1 μ, fun ω => testInd t (Z ω) j := by
      ext ω; simp [SCount_def]
    have hv : Var[fun ω => VCount t μ (Z ω); P] =
        (p0 μ : ℝ) * t * (1 - t) +
          ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then covTest t μ Sigma i j else 0 := by
      rw [hV, variance_sum' (fun j _ => hmem_ind j)]
      simp_rw [hcov_eq]
      rw [hsplit_diag (H0 μ), hdiag0]
    have hcvs : cov[fun ω => VCount t μ (Z ω), fun ω => SCount t μ (Z ω); P] =
        ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j := by
      rw [hV, hS, covariance_sum_sum' (fun j _ => hmem_ind j) (fun j _ => hmem_ind j)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcov_eq i j
    have hsplit_all := sum_univ_split_H0_H1 μ
      (fun i j => if i ≠ j then covTest t μ Sigma i j else 0)
    have h01 : (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, if i ≠ j then covTest t μ Sigma i j else 0) =
        ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := fun he => Finset.disjoint_left.mp (disjoint_H0_H1 μ) hi (he ▸ hj)
      simp [hne]
    have h10 : (∑ i ∈ H1 μ, ∑ j ∈ H0 μ, if i ≠ j then covTest t μ Sigma i j else 0) =
        ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ j := fun he => Finset.disjoint_left.mp (disjoint_H0_H1 μ) hj (he.symm ▸ hi)
      simp [hne, covTest_comm]
    linarith only [hv, hcvs, hsplit_all, h01, h10]
  have herr_all := sum_offDiag_covTest_all_eq ht (μ := μ) hSigma hdiag
  have herr_not := sum_offDiag_covTest_notH1_eq ht (μ := μ) hSigma hdiag
  set varR := Var[fun ω => RCount t (Z ω); P]
  set varV := Var[fun ω => VCount t μ (Z ω); P]
  set varS := Var[fun ω => SCount t μ (Z ω); P]
  set covVS := cov[fun ω => VCount t μ (Z ω), fun ω => SCount t μ (Z ω); P]
  have hid : I11 + I22 =
      (varR + varV + 2 * covVS) - diagSum + (1 / 2 : ℝ) * I22_H1 - I23 -
        ((∑ i : Fin p, ∑ j : Fin p, if i ≠ j then covTest t μ Sigma i j else 0) -
          (I11 + (1 / 2 : ℝ) * I22 + I23)) -
        (((∑ i : Fin p, ∑ j : Fin p, if i ≠ j then covTest t μ Sigma i j else 0) -
          ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then covTest t μ Sigma i j else 0) -
          ((1 / 2 : ℝ) * I22 - (1 / 2 : ℝ) * I22_H1)) := by
    have hsum : varR + (varV + 2 * covVS) = diagSum +
        (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then covTest t μ Sigma i j else 0) +
        ((∑ i : Fin p, ∑ j : Fin p, if i ≠ j then covTest t μ Sigma i j else 0) -
          ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then covTest t μ Sigma i j else 0) := by
      dsimp only [varR, varV, covVS, diagSum]
      linarith only [hvarR_eq, hvarV_covVS_eq]
    linarith only [hsum]
  have hvarR_eq_VS : varR = varV + varS + 2 * covVS := by
    have hR : (fun ω => RCount t (Z ω)) =
        (fun ω => VCount t μ (Z ω)) + fun ω => SCount t μ (Z ω) := by
      ext ω; exact RCount_eq_VCount_add_SCount t μ (Z ω)
    change Var[fun ω => RCount t (Z ω); P] = _
    rw [hR, variance_add hmem_V hmem_S]
    ring
  have hcov_bd : |2 * covVS| ≤ varV + varS := by
    have h1 : 0 ≤ varV + varS + 2 * covVS := hvarR_eq_VS ▸ variance_nonneg _ P
    have h2 : 0 ≤ varV + varS - 2 * covVS := by
      have hv := variance_nonneg ((fun ω => VCount t μ (Z ω)) - fun ω => SCount t μ (Z ω)) P
      rw [variance_sub hmem_V hmem_S] at hv
      linarith only [hv]
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hquad_bd : |varR + varV + 2 * covVS| ≤ 4 * varV + 3 * varS := by
    rw [hvarR_eq_VS]
    have hnn1 : 0 ≤ varV := variance_nonneg _ P
    have hnn2 : 0 ≤ varS := variance_nonneg _ P
    rw [show varV + varS + 2 * covVS + varV + 2 * covVS = (2 * varV + varS) + 2 * (2 * covVS)
      by ring]
    calc |(2 * varV + varS) + 2 * (2 * covVS)|
        ≤ |2 * varV + varS| + |2 * (2 * covVS)| := abs_add_le _ _
      _ = (2 * varV + varS) + 2 * |2 * covVS| := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 4 * varV + 3 * varS := by linarith only [hcov_bd]
  set e1 := (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then covTest t μ Sigma i j else 0) -
    (I11 + (1 / 2 : ℝ) * I22 + I23)
  set e2 := ((∑ i : Fin p, ∑ j : Fin p, if i ≠ j then covTest t μ Sigma i j else 0) -
      ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then covTest t μ Sigma i j else 0) -
    ((1 / 2 : ℝ) * I22 - (1 / 2 : ℝ) * I22_H1)
  rw [hid]
  have t1 := abs_sub ((varR + varV + 2 * covVS) - diagSum + (1 / 2 : ℝ) * I22_H1 - I23 - e1) e2
  have t2 := abs_sub ((varR + varV + 2 * covVS) - diagSum + (1 / 2 : ℝ) * I22_H1 - I23) e1
  have t3 := abs_sub ((varR + varV + 2 * covVS) - diagSum + (1 / 2 : ℝ) * I22_H1) I23
  have t4 := abs_add_le ((varR + varV + 2 * covVS) - diagSum) ((1 / 2 : ℝ) * I22_H1)
  have t5 := abs_sub (varR + varV + 2 * covVS) diagSum
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t4
  linarith only [t1, t2, t3, t4, t5, hquad_bd, herr_all, herr_not]

/-- Bounds `|I11 + I22|` by `|I23| + O(S0 + p0 + Var[S]) + 2 * bivariateExpandConst * S4`
(`Supp.tex:676-715`). -/
theorem abs_I11_add_I22_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {t c0 C : ℝ} (ht : t ∈ Set.Ioo 0 1) (hc0 : 0 < c0) (hC : 0 < C)
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    (hp0 : c0 * (p : ℝ) ≤ (p0 μ : ℝ))
    (hcond2 : C * (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0) ≤
      (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p : ℝ)) :
    let I11 := ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
      dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0
    let I22 := ∑ k : Fin p, ∑ l : Fin p, if k ≠ l then
      dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0
    let I23 := (1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
      dCoef3 t (μ i) * dCoef3 t (μ j) * Sigma i j ^ 3 else 0
    let S0 := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0
    let S4 := ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0
    |I11 + I22| ≤ |I23| +
      (7 * (1 + 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 + bivariateExpandConst) + 5 +
        2 + 1 / c0 + (1 / 2 : ℝ) * dCoef2Bound ^ 2 * (1 / C + 1 / (C * c0))) *
        (S0 + (p0 μ : ℝ) + Var[fun ω => SCount t μ (Z ω); P]) +
      2 * bivariateExpandConst * S4 := by
  intro I11 I22 I23 S0 S4
  have hcore := abs_I11_add_I22_core_le ht hZ hSigma hdiag
  set I22_H1 := ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
    dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0
  set diagSum := 2 * ((p0 μ : ℝ) * t * (1 - t)) +
    ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))
  set varV := Var[fun ω => VCount t μ (Z ω); P]
  set varS := Var[fun ω => SCount t μ (Z ω); P]
  have hdiag_bd : 0 ≤ diagSum ∧ diagSum ≤ (2 + 1 / c0) * (p0 μ : ℝ) := by
    have hp0_nn : (0 : ℝ) ≤ p0 μ := Nat.cast_nonneg _
    have hxi_bd : ∀ i ∈ H1 μ, 0 ≤ xiFun t (μ i) * (1 - xiFun t (μ i)) ∧
        xiFun t (μ i) * (1 - xiFun t (μ i)) ≤ 1 := fun i _ => by
      have hp1 := xiFun_pos t (μ i)
      have hl1 := xiFun_lt_one ht (μ i)
      constructor <;> nlinarith only [hp1, hl1]
    have hsum_nn : 0 ≤ ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i)) :=
      Finset.sum_nonneg fun i hi => (hxi_bd i hi).1
    have hsum_le : (∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))) ≤ (p : ℝ) := by
      calc ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))
          ≤ ∑ _i ∈ H1 μ, (1 : ℝ) := Finset.sum_le_sum fun i hi => (hxi_bd i hi).2
        _ = (p1 μ : ℝ) := by simp [p1_def]
        _ ≤ (p : ℝ) := by exact_mod_cast (p0_add_p1 μ ▸ Nat.le_add_left (p1 μ) (p0 μ))
    have hp_le : (p : ℝ) ≤ (1 / c0) * (p0 μ : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc0]; linarith only [hp0]
    have ht1 : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 := by
      constructor <;> nlinarith only [ht.1, ht.2]
    constructor
    · exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp0_nn ht.1.le)
        (sub_nonneg.mpr ht.2.le))) hsum_nn
    · have h1 : 2 * ((p0 μ : ℝ) * t * (1 - t)) ≤ 2 * (p0 μ : ℝ) := by
        nlinarith only [hp0_nn, ht1.2]
      calc diagSum ≤ 2 * (p0 μ : ℝ) + (1 / c0) * (p0 μ : ℝ) := by
            linarith only [h1, hsum_le, hp_le]
        _ = (2 + 1 / c0) * (p0 μ : ℝ) := by ring
  have hI22H1_bd : |I22_H1| ≤
      dCoef2Bound ^ 2 * (1 / C + 1 / (C * c0)) * (S0 + (p0 μ : ℝ)) :=
    (abs_I22_H1_le t μ Sigma).trans ((mul_le_mul_of_nonneg_left
      (sum_offDiag_H1_sq_le_of_cond2 μ Sigma hC hc0 hp0 hcond2) (sq_nonneg _)).trans_eq
      (by ring))
  have hvarV_bd : varV ≤
      (1 + 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 + bivariateExpandConst) *
        (S0 + (p0 μ : ℝ)) :=
    variance_VCount_le hZ hSigma hdiag ht
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hp0_nn : (0 : ℝ) ≤ p0 μ := Nat.cast_nonneg _
  have hvarS_nn : 0 ≤ varS := variance_nonneg _ P
  set cV : ℝ := 1 + 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 + bivariateExpandConst
  have hcV_nn : 0 ≤ cV := by
    have hb := bivariateExpandConst_pos.le
    positivity
  have h4V : 4 * varV + 3 * varS ≤ (7 * cV + 5) * (S0 + (p0 μ : ℝ) + varS) := by
    have h41 : 4 * varV ≤ (7 * cV + 5) * (S0 + (p0 μ : ℝ)) := by
      have h1 : 4 * varV ≤ 4 * cV * (S0 + (p0 μ : ℝ)) := by linarith only [hvarV_bd]
      have h2 : 4 * cV ≤ 7 * cV + 5 := by linarith only [hcV_nn]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (add_nonneg hS0_nn hp0_nn))
    have h31 : 3 * varS ≤ (7 * cV + 5) * varS :=
      mul_le_mul_of_nonneg_right (by linarith only [hcV_nn]) hvarS_nn
    linarith only [h41, h31]
  have hdiag_le' : |diagSum| ≤ (2 + 1 / c0) * (S0 + (p0 μ : ℝ) + varS) := by
    rw [abs_of_nonneg hdiag_bd.1]
    exact hdiag_bd.2.trans (mul_le_mul_of_nonneg_left (by linarith only [hS0_nn, hvarS_nn])
      (by positivity))
  have hI22_le' : (1 / 2 : ℝ) * |I22_H1| ≤
      ((1 / 2 : ℝ) * dCoef2Bound ^ 2 * (1 / C + 1 / (C * c0))) *
        (S0 + (p0 μ : ℝ) + varS) := by
    have h1 : (1 / 2 : ℝ) * |I22_H1| ≤
        (1 / 2 : ℝ) * (dCoef2Bound ^ 2 * (1 / C + 1 / (C * c0)) * (S0 + (p0 μ : ℝ))) :=
      mul_le_mul_of_nonneg_left hI22H1_bd (by norm_num)
    have h2 : 0 ≤ (1 / 2 : ℝ) * dCoef2Bound ^ 2 * (1 / C + 1 / (C * c0)) := by positivity
    linarith only [h1, mul_le_mul_of_nonneg_right h2 hvarS_nn]
  linarith only [hcore, h4V, hdiag_le', hI22_le']

/-- Unscaled version of `abs_I11_add_I22_le` under `(Cond-2)` with zero lower-fraction assumption
on `p0 / p`: bounds `|I11 + I22|` by `|I23| + O(S0 + p + Var[S]) + 2 * bivariateExpandConst * S4`.
-/
theorem abs_I11_add_I22_le_unscaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {t C : ℝ} (ht : t ∈ Set.Ioo 0 1) (hC : 0 < C)
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    (hcond2 : C * (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0) ≤
      (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p : ℝ)) :
    let I11 := ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
      dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0
    let I22 := ∑ k : Fin p, ∑ l : Fin p, if k ≠ l then
      dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0
    let I23 := (1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
      dCoef3 t (μ i) * dCoef3 t (μ j) * Sigma i j ^ 3 else 0
    let S0 := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0
    let S4 := ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0
    |I11 + I22| ≤ |I23| +
      (7 * (1 + 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 + bivariateExpandConst) + 7 +
        (1 / 2 : ℝ) * dCoef2Bound ^ 2 / C) *
        (S0 + (p : ℝ) + Var[fun ω => SCount t μ (Z ω); P]) +
      2 * bivariateExpandConst * S4 := by
  intro I11 I22 I23 S0 S4
  have hcore := abs_I11_add_I22_core_le ht hZ hSigma hdiag
  set I22_H1 := ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
    dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2 else 0
  set diagSum := 2 * ((p0 μ : ℝ) * t * (1 - t)) +
    ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))
  set varV := Var[fun ω => VCount t μ (Z ω); P]
  set varS := Var[fun ω => SCount t μ (Z ω); P]
  have hp_sum : (p0 μ : ℝ) + (p1 μ : ℝ) = (p : ℝ) := by exact_mod_cast p0_add_p1 μ
  have hp0_nn : (0 : ℝ) ≤ p0 μ := Nat.cast_nonneg _
  have hp1_nn : (0 : ℝ) ≤ p1 μ := Nat.cast_nonneg _
  have hp0_le_p : (p0 μ : ℝ) ≤ (p : ℝ) := by linarith
  have hdiag_bd : 0 ≤ diagSum ∧ diagSum ≤ 2 * (p : ℝ) := by
    have hxi_bd : ∀ i ∈ H1 μ, 0 ≤ xiFun t (μ i) * (1 - xiFun t (μ i)) ∧
        xiFun t (μ i) * (1 - xiFun t (μ i)) ≤ 1 := fun i _ => by
      have hp1 := xiFun_pos t (μ i)
      have hl1 := xiFun_lt_one ht (μ i)
      constructor <;> nlinarith only [hp1, hl1]
    have hsum_nn : 0 ≤ ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i)) :=
      Finset.sum_nonneg fun i hi => (hxi_bd i hi).1
    have hsum_le : (∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))) ≤ (p1 μ : ℝ) := by
      calc ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))
          ≤ ∑ _i ∈ H1 μ, (1 : ℝ) := Finset.sum_le_sum fun i hi => (hxi_bd i hi).2
        _ = (p1 μ : ℝ) := by simp [p1_def]
    have ht1 : t * (1 - t) ≤ 1 := by nlinarith only [ht.1, ht.2]
    constructor
    · exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp0_nn ht.1.le)
        (sub_nonneg.mpr ht.2.le))) hsum_nn
    · have h1 : 2 * ((p0 μ : ℝ) * t * (1 - t)) ≤ 2 * (p0 μ : ℝ) := by
        nlinarith only [hp0_nn, ht1]
      linarith only [h1, hsum_le, hp_sum, hp1_nn]
  have hI22H1_bd : |I22_H1| ≤ (dCoef2Bound ^ 2 / C) * (S0 + (p : ℝ)) := by
    have hS1 : (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0) ≤
        (S0 + (p : ℝ)) / C := (le_div_iff₀ hC).mpr (by linarith only [hcond2])
    calc |I22_H1| ≤ dCoef2Bound ^ 2 * ((S0 + (p : ℝ)) / C) :=
          (abs_I22_H1_le t μ Sigma).trans (mul_le_mul_of_nonneg_left hS1 (sq_nonneg _))
      _ = (dCoef2Bound ^ 2 / C) * (S0 + (p : ℝ)) := by ring
  set cV : ℝ := 1 + 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 + bivariateExpandConst
  have hcV_nn : 0 ≤ cV := by
    have hb := bivariateExpandConst_pos.le
    positivity
  have hvarV_bd : varV ≤ cV * (S0 + (p : ℝ)) :=
    (variance_VCount_le hZ hSigma hdiag ht).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hp0_le_p]) hcV_nn)
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hvarS_nn : 0 ≤ varS := variance_nonneg _ P
  have h4V : 4 * varV + 3 * varS ≤ (7 * cV + 5) * (S0 + (p : ℝ) + varS) := by
    have h41 : 4 * varV ≤ (7 * cV + 5) * (S0 + (p : ℝ)) := by
      have h1 : 4 * varV ≤ 4 * cV * (S0 + (p : ℝ)) := by linarith only [hvarV_bd]
      have h2 : 4 * cV ≤ 7 * cV + 5 := by linarith only [hcV_nn]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (add_nonneg hS0_nn hp_nn))
    have h31 : 3 * varS ≤ (7 * cV + 5) * varS :=
      mul_le_mul_of_nonneg_right (by linarith only [hcV_nn]) hvarS_nn
    linarith only [h41, h31]
  have hdiag_le' : |diagSum| ≤ 2 * (S0 + (p : ℝ) + varS) := by
    rw [abs_of_nonneg hdiag_bd.1]
    linarith only [hdiag_bd.2, hS0_nn, hvarS_nn]
  have hI22_le' : (1 / 2 : ℝ) * |I22_H1| ≤
      ((1 / 2 : ℝ) * dCoef2Bound ^ 2 / C) * (S0 + (p : ℝ) + varS) := by
    have h1 : (1 / 2 : ℝ) * |I22_H1| ≤
        ((1 / 2 : ℝ) * dCoef2Bound ^ 2 / C) * (S0 + (p : ℝ)) := by
      calc (1 / 2 : ℝ) * |I22_H1|
          ≤ (1 / 2 : ℝ) * ((dCoef2Bound ^ 2 / C) * (S0 + (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hI22H1_bd (by norm_num)
        _ = ((1 / 2 : ℝ) * dCoef2Bound ^ 2 / C) * (S0 + (p : ℝ)) := by ring
    have h2 : 0 ≤ (1 / 2 : ℝ) * dCoef2Bound ^ 2 / C := by positivity
    linarith only [h1, mul_le_mul_of_nonneg_right h2 hvarS_nn]
  linarith only [hcore, h4V, hdiag_le', hI22_le']

/-- Bounds `3 * |I11| * |I23|` by `(1 / 2) * dCoef1Bound^2 * dCoef3Bound^2 * p^2 * S4`
via Chebyshev's sum inequality `chebyshev_sum_one_cube_le`. -/
theorem abs_I11_mul_I23_le {p : ℕ} {t : ℝ} (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    3 * |∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
          dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0| *
        |(1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
          dCoef3 t (μ i) * dCoef3 t (μ j) * Sigma i j ^ 3 else 0| ≤
      (1 / 2 : ℝ) * dCoef1Bound ^ 2 * dCoef3Bound ^ 2 * (p : ℝ) ^ 2 *
        ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0 := by
  let a : Fin p × Fin p → ℝ := fun x => if x.1 ≠ x.2 then |Sigma x.1 x.2| else 0
  have ha_nn : ∀ x : Fin p × Fin p, 0 ≤ a x := fun x => by dsimp [a]; split_ifs <;> positivity
  have hcheb := chebyshev_sum_one_cube_le a ha_nn
  have ha1 : (∑ x : Fin p × Fin p, a x) =
      ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma i j| else 0 := by
    rw [Fintype.sum_prod_type]
  have ha3 : (∑ x : Fin p × Fin p, a x ^ 3) =
      ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma i j| ^ 3 else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [a]; split_ifs <;> simp
  have ha4 : (∑ x : Fin p × Fin p, a x ^ 4) =
      ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [a]
    by_cases h : i ≠ j
    · simp only [h, not_false_eq_true, ↓reduceIte]
      calc |Sigma i j| ^ 4 = (|Sigma i j| ^ 2) ^ 2 := by ring
        _ = (Sigma i j ^ 2) ^ 2 := by rw [sq_abs]
        _ = Sigma i j ^ 4 := by ring
    · simp [h]
  have hcard : (Fintype.card (Fin p × Fin p) : ℝ) = (p : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  rw [ha1, ha3, ha4, hcard] at hcheb
  have hI11 : |∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
        dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0| ≤
      dCoef1Bound ^ 2 * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma i j| else 0 := by
    have hstep1 : |∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
          dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0| ≤
        dCoef1Bound ^ 2 * ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then |Sigma i j| else 0 := by
      refine abs_sum2_le_mul_sum2 (H1 μ) (dCoef1Bound ^ 2) _ _ fun i _ j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, abs_mul]
        have h1 := abs_dCoef1_le t (μ i)
        have h2 := abs_dCoef1_le t (μ j)
        have hb := dCoef1Bound_nonneg
        have hs := abs_nonneg (Sigma i j)
        calc |dCoef1 t (μ i)| * |dCoef1 t (μ j)| * |Sigma i j|
            ≤ dCoef1Bound * dCoef1Bound * |Sigma i j| := by gcongr
          _ = dCoef1Bound ^ 2 * |Sigma i j| := by ring
    have hstep2 : (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then |Sigma i j| else 0) ≤
        ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma i j| else 0 := by
      have hinner : ∀ i : Fin p, (∑ j ∈ H1 μ, if i ≠ j then |Sigma i j| else 0) ≤
          ∑ j : Fin p, if i ≠ j then |Sigma i j| else 0 := fun i =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
          split_ifs <;> positivity
      exact (Finset.sum_le_sum fun i _ => hinner i).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _))
  have hI23 : |(1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
        dCoef3 t (μ i) * dCoef3 t (μ j) * Sigma i j ^ 3 else 0| ≤
      (1 / 6 : ℝ) * dCoef3Bound ^ 2 *
        ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma i j| ^ 3 else 0 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine abs_sum2_le_mul_sum2 Finset.univ (dCoef3Bound ^ 2) _ _ fun i _ j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, abs_mul, abs_pow]
      have h1 := abs_dCoef3_le t (μ i)
      have h2 := abs_dCoef3_le t (μ j)
      have hb := dCoef3Bound_nonneg
      have hs := pow_nonneg (abs_nonneg (Sigma i j)) 3
      calc |dCoef3 t (μ i)| * |dCoef3 t (μ j)| * |Sigma i j| ^ 3
          ≤ dCoef3Bound * dCoef3Bound * |Sigma i j| ^ 3 := by gcongr
        _ = dCoef3Bound ^ 2 * |Sigma i j| ^ 3 := by ring
  calc 3 * |∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
          dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0| *
        |(1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
          dCoef3 t (μ i) * dCoef3 t (μ j) * Sigma i j ^ 3 else 0|
      ≤ 3 * (dCoef1Bound ^ 2 * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma i j| else 0) *
          ((1 / 6 : ℝ) * dCoef3Bound ^ 2 *
            ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma i j| ^ 3 else 0) := by
          gcongr
    _ = ((1 / 2 : ℝ) * dCoef1Bound ^ 2 * dCoef3Bound ^ 2) *
          ((∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma i j| else 0) *
            (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma i j| ^ 3 else 0)) := by ring
    _ ≤ ((1 / 2 : ℝ) * dCoef1Bound ^ 2 * dCoef3Bound ^ 2) *
          ((p : ℝ) ^ 2 * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0) :=
          mul_le_mul_of_nonneg_left hcheb (by positivity)
    _ = (1 / 2 : ℝ) * dCoef1Bound ^ 2 * dCoef3Bound ^ 2 * (p : ℝ) ^ 2 *
          ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0 := by ring

end LeadingTermBounds

end Papers.arxiv_2207_00926

end
