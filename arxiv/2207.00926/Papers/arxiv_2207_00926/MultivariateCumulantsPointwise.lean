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
public import Papers.arxiv_2207_00926.HermiteDerivatives
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.CovarianceSigns
public import Papers.arxiv_2207_00926.CumulantReduction
public import Papers.arxiv_2207_00926.CumulantMoments
public import Papers.arxiv_2207_00926.CubicExpansion4

/-!
# Pointwise Fourth-Order Cumulant Bounds and 4-Tuple Sum Helpers for `arXiv:2207.00926v1`

This module provides pointwise Taylor comparison bounds (`approx4`, `pathTerm4`, `starTerm4`,
`abs_cumul4_sub_approx4_le`) together with reusable 4-index sum algebraic helpers and `Distinct4`
permutation identities supporting Lemma 3 (`\label{lem-6}` of `Supp.tex:405-560`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Pointwise Fourth-Order Approximations and Error Terms -/

section PointwiseBounds

private lemma dCoef1_eq_zero_of_not_mem {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {a : Fin p} (ha : a ∉ H1 μ) : dCoef1 t (μ a) = 0 := by
  have h0 : μ a = 0 := not_not.mp fun hne => ha ((mem_H1_iff μ a).mpr hne)
  rw [h0, dCoef1_zero ht]

private lemma dCoef3_eq_zero_of_not_mem {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {a : Fin p} (ha : a ∉ H1 μ) : dCoef3 t (μ a) = 0 := by
  have h0 : μ a = 0 := not_not.mp fun hne => ha ((mem_H1_iff μ a).mpr hne)
  rw [h0, dCoef3_zero ht]

private lemma abs_path3_term_le {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) (a b c d : Fin p) (s1 s2 s3 : ℝ) :
    |s1 * s2 * s3 * dCoef2 t (μ a) * dCoef2 t (μ b) * dCoef1 t (μ c) * dCoef1 t (μ d)| ≤
      dCoef2Bound ^ 2 * dCoef1Bound ^ 2 *
        (if c ∈ H1 μ ∧ d ∈ H1 μ then |s1| * |s2| * |s3| else 0) := by
  by_cases hc : c ∈ H1 μ <;> by_cases hd : d ∈ H1 μ
  · simp only [hc, hd, and_self, ↓reduceIte, abs_mul]
    have h1 := abs_dCoef2_le t (μ a)
    have h2 := abs_dCoef2_le t (μ b)
    have h3 := abs_dCoef1_le t (μ c)
    have h4 := abs_dCoef1_le t (μ d)
    have hb1 := dCoef1Bound_nonneg
    have hb2 := dCoef2Bound_nonneg
    have hs1 := abs_nonneg s1
    have hs2 := abs_nonneg s2
    have hs3 := abs_nonneg s3
    calc |s1| * |s2| * |s3| * |dCoef2 t (μ a)| * |dCoef2 t (μ b)| * |dCoef1 t (μ c)| *
          |dCoef1 t (μ d)|
        ≤ |s1| * |s2| * |s3| * dCoef2Bound * dCoef2Bound * dCoef1Bound * dCoef1Bound := by
          gcongr
      _ = dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * (|s1| * |s2| * |s3|) := by ring
  · simp [dCoef1_eq_zero_of_not_mem ht hd, hc, hd]
  · simp [dCoef1_eq_zero_of_not_mem ht hc, hc, hd]
  · simp [dCoef1_eq_zero_of_not_mem ht hc, hc, hd]

private lemma abs_star3_term_le {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) (a b c d : Fin p) (s1 s2 s3 : ℝ) :
    |s1 * s2 * s3 * dCoef3 t (μ a) * dCoef1 t (μ b) * dCoef1 t (μ c) * dCoef1 t (μ d)| ≤
      dCoef3Bound * dCoef1Bound ^ 3 *
        (if a ∈ H1 μ ∧ b ∈ H1 μ ∧ c ∈ H1 μ ∧ d ∈ H1 μ then |s1| * |s2| * |s3| else 0) := by
  by_cases ha : a ∈ H1 μ <;> by_cases hb : b ∈ H1 μ <;>
    by_cases hc : c ∈ H1 μ <;> by_cases hd : d ∈ H1 μ
  · simp only [ha, hb, hc, hd, and_self, ↓reduceIte, abs_mul]
    have h1 := abs_dCoef3_le t (μ a)
    have h2 := abs_dCoef1_le t (μ b)
    have h3 := abs_dCoef1_le t (μ c)
    have h4 := abs_dCoef1_le t (μ d)
    have hb1 := dCoef1Bound_nonneg
    have hb3 := dCoef3Bound_nonneg
    have hs1 := abs_nonneg s1
    have hs2 := abs_nonneg s2
    have hs3 := abs_nonneg s3
    calc |s1| * |s2| * |s3| * |dCoef3 t (μ a)| * |dCoef1 t (μ b)| * |dCoef1 t (μ c)| *
          |dCoef1 t (μ d)|
        ≤ |s1| * |s2| * |s3| * dCoef3Bound * dCoef1Bound * dCoef1Bound * dCoef1Bound := by
          gcongr
      _ = dCoef3Bound * dCoef1Bound ^ 3 * (|s1| * |s2| * |s3|) := by ring
  all_goals simp [dCoef3_eq_zero_of_not_mem ht, dCoef1_eq_zero_of_not_mem ht, *]

private lemma abs_add12_le (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℝ) :
    |a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12| ≤
      |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| + |a8| + |a9| + |a10| + |a11| + |a12| := by
  have t1 := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11) a12
  have t2 := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10) a11
  have t3 := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) a10
  have t4 := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) a9
  have t5 := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7) a8
  have t6 := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6) a7
  have t7 := abs_add_le (a1 + a2 + a3 + a4 + a5) a6
  have t8 := abs_add_le (a1 + a2 + a3 + a4) a5
  have t9 := abs_add_le (a1 + a2 + a3) a4
  have t10 := abs_add_le (a1 + a2) a3
  have t11 := abs_add_le a1 a2
  linarith

/-- Leading `(B1)` fourth-order cumulant approximation for an ordered 4-tuple `(i, j, k, l)`. -/
def approx4 {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (i j k l : Fin p) : ℝ :=
  (Sigma i j * Sigma k l + Sigma i k * Sigma j l + Sigma i l * Sigma j k) *
      dCoef1 t (μ i) * dCoef1 t (μ j) * dCoef1 t (μ k) * dCoef1 t (μ l) +
    (1 / 2 : ℝ) *
      (Sigma i j ^ 2 * Sigma k l *
          dCoef2 t (μ i) * dCoef2 t (μ j) * dCoef1 t (μ k) * dCoef1 t (μ l) +
        Sigma i j * Sigma k l ^ 2 *
          dCoef1 t (μ i) * dCoef1 t (μ j) * dCoef2 t (μ k) * dCoef2 t (μ l) +
        Sigma i k ^ 2 * Sigma j l *
          dCoef2 t (μ i) * dCoef1 t (μ j) * dCoef2 t (μ k) * dCoef1 t (μ l) +
        Sigma i k * Sigma j l ^ 2 *
          dCoef1 t (μ i) * dCoef2 t (μ j) * dCoef1 t (μ k) * dCoef2 t (μ l) +
        Sigma i l ^ 2 * Sigma j k *
          dCoef2 t (μ i) * dCoef1 t (μ j) * dCoef1 t (μ k) * dCoef2 t (μ l) +
        Sigma i l * Sigma j k ^ 2 *
          dCoef1 t (μ i) * dCoef2 t (μ j) * dCoef2 t (μ k) * dCoef1 t (μ l))

/-- Definitional equality for `approx4`. -/
theorem approx4_def {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (i j k l : Fin p) :
    approx4 t μ Sigma i j k l =
      (Sigma i j * Sigma k l + Sigma i k * Sigma j l + Sigma i l * Sigma j k) *
          dCoef1 t (μ i) * dCoef1 t (μ j) * dCoef1 t (μ k) * dCoef1 t (μ l) +
        (1 / 2 : ℝ) *
          (Sigma i j ^ 2 * Sigma k l *
              dCoef2 t (μ i) * dCoef2 t (μ j) * dCoef1 t (μ k) * dCoef1 t (μ l) +
            Sigma i j * Sigma k l ^ 2 *
              dCoef1 t (μ i) * dCoef1 t (μ j) * dCoef2 t (μ k) * dCoef2 t (μ l) +
            Sigma i k ^ 2 * Sigma j l *
              dCoef2 t (μ i) * dCoef1 t (μ j) * dCoef2 t (μ k) * dCoef1 t (μ l) +
            Sigma i k * Sigma j l ^ 2 *
              dCoef1 t (μ i) * dCoef2 t (μ j) * dCoef1 t (μ k) * dCoef2 t (μ l) +
            Sigma i l ^ 2 * Sigma j k *
              dCoef2 t (μ i) * dCoef1 t (μ j) * dCoef1 t (μ k) * dCoef2 t (μ l) +
            Sigma i l * Sigma j k ^ 2 *
              dCoef1 t (μ i) * dCoef2 t (μ j) * dCoef2 t (μ k) * dCoef1 t (μ l)) :=
  rfl

/-- Path-graph error term `|σ_{ab}| |σ_{ac}| |σ_{bd}|` supported on `c, d ∈ H1 μ`. -/
def pathTerm4 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (a b c d : Fin p) : ℝ :=
  if c ∈ H1 μ ∧ d ∈ H1 μ then |Sigma a b| * |Sigma a c| * |Sigma b d| else 0

/-- Definitional equality for `pathTerm4`. -/
theorem pathTerm4_def {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (a b c d : Fin p) :
    pathTerm4 μ Sigma a b c d =
      if c ∈ H1 μ ∧ d ∈ H1 μ then |Sigma a b| * |Sigma a c| * |Sigma b d| else 0 :=
  rfl

/-- Star-graph error term `|σ_{ab}| |σ_{ac}| |σ_{ad}|` supported on `a, b, c, d ∈ H1 μ`. -/
def starTerm4 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (a b c d : Fin p) : ℝ :=
  if a ∈ H1 μ ∧ b ∈ H1 μ ∧ c ∈ H1 μ ∧ d ∈ H1 μ then
    |Sigma a b| * |Sigma a c| * |Sigma a d| else 0

/-- Definitional equality for `starTerm4`. -/
theorem starTerm4_def {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (a b c d : Fin p) :
    starTerm4 μ Sigma a b c d =
      if a ∈ H1 μ ∧ b ∈ H1 μ ∧ c ∈ H1 μ ∧ d ∈ H1 μ then
        |Sigma a b| * |Sigma a c| * |Sigma a d| else 0 :=
  rfl

/-- Pointwise bound on `|cumul4 P t Z i j k l - approx4 t μ Sigma i j k l|`. -/
theorem abs_cumul4_sub_approx4_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (i j k l : Fin p) :
    |cumul4 P t Z i j k l - approx4 t μ Sigma i j k l| ≤
      dCoef2Bound ^ 2 * dCoef1Bound ^ 2 *
          (pathTerm4 μ Sigma i j l k + pathTerm4 μ Sigma i j k l +
            pathTerm4 μ Sigma i k l j + pathTerm4 μ Sigma i k j l +
            pathTerm4 μ Sigma i l k j + pathTerm4 μ Sigma i l j k +
            pathTerm4 μ Sigma j k l i + pathTerm4 μ Sigma j k i l +
            pathTerm4 μ Sigma j l k i + pathTerm4 μ Sigma j l i k +
            pathTerm4 μ Sigma k l j i + pathTerm4 μ Sigma k l i j) +
        dCoef3Bound * dCoef1Bound ^ 3 *
          (starTerm4 μ Sigma i j k l + starTerm4 μ Sigma j i k l +
            starTerm4 μ Sigma k i j l + starTerm4 μ Sigma l i j k) +
        2 * cumulantExpandConst *
          (Sigma i j ^ 4 + Sigma i k ^ 4 + Sigma i l ^ 4 +
            Sigma j k ^ 4 + Sigma j l ^ 4 + Sigma k l ^ 4) := by
  let idx : Fin 4 → Fin p := ![i, j, k, l]
  let A := offDiagSubmatrix Sigma idx
  have hA_herm : A.IsHermitian := offDiagSubmatrix_isHermitian hSigma idx
  have hA_diag : ∀ a, A a a = 0 := offDiagSubmatrix_diag Sigma idx
  have hcum := cumul4_eq_integral_prod hZ hSigma hdiag ht idx
  have hbd := gaussian_centeredInd_prod_taylor_bound_general le_rfl ht hZ hSigma hdiag idx
  rw [← hcum] at hbd
  have hA01 : A 0 1 = Sigma i j := offDiagSubmatrix_of_ne Sigma idx (by decide)
  have hA02 : A 0 2 = Sigma i k := offDiagSubmatrix_of_ne Sigma idx (by decide)
  have hA03 : A 0 3 = Sigma i l := offDiagSubmatrix_of_ne Sigma idx (by decide)
  have hA12 : A 1 2 = Sigma j k := offDiagSubmatrix_of_ne Sigma idx (by decide)
  have hA13 : A 1 3 = Sigma j l := offDiagSubmatrix_of_ne Sigma idx (by decide)
  have hA23 : A 2 3 = Sigma k l := offDiagSubmatrix_of_ne Sigma idx (by decide)
  have hs : ∀ a b : Fin p, Sigma b a = Sigma a b := fun a b => by
    simpa using hSigma.isHermitian.apply a b
  have hrem : ∑ a : Fin 4, ∑ b : Fin 4, A a b ^ 4 =
      2 * (Sigma i j ^ 4 + Sigma i k ^ 4 + Sigma i l ^ 4 +
        Sigma j k ^ 4 + Sigma j l ^ 4 + Sigma k l ^ 4) := by
    have hA10 : A 1 0 = Sigma j i := offDiagSubmatrix_of_ne Sigma idx (by decide)
    have hA20 : A 2 0 = Sigma k i := offDiagSubmatrix_of_ne Sigma idx (by decide)
    have hA21 : A 2 1 = Sigma k j := offDiagSubmatrix_of_ne Sigma idx (by decide)
    have hA30 : A 3 0 = Sigma l i := offDiagSubmatrix_of_ne Sigma idx (by decide)
    have hA31 : A 3 1 = Sigma l j := offDiagSubmatrix_of_ne Sigma idx (by decide)
    have hA32 : A 3 2 = Sigma l k := offDiagSubmatrix_of_ne Sigma idx (by decide)
    simp only [Fin.sum_univ_four, hA_diag, hA01, hA02, hA03, hA12, hA13, hA23,
      hA10, hA20, hA21, hA30, hA31, hA32, hs j i, hs k i, hs l i, hs k j, hs l j, hs l k]
    ring
  have hex := cubicTaylorApprox_d4_eq ht (fun a => μ (idx a)) hA_herm hA_diag
  change cubicTaylorApprox t (fun a => μ (idx a)) A = _ at hex
  have hm0 : μ (idx 0) = μ i := rfl
  have hm1 : μ (idx 1) = μ j := rfl
  have hm2 : μ (idx 2) = μ k := rfl
  have hm3 : μ (idx 3) = μ l := rfl
  rw [hm0, hm1, hm2, hm3, hA01, hA02, hA03, hA12, hA13, hA23] at hex
  set pt1 := Sigma i j * Sigma i l * Sigma j k *
    dCoef2 t (μ i) * dCoef2 t (μ j) * dCoef1 t (μ l) * dCoef1 t (μ k)
  set pt2 := Sigma i j * Sigma i k * Sigma j l *
    dCoef2 t (μ i) * dCoef2 t (μ j) * dCoef1 t (μ k) * dCoef1 t (μ l)
  set pt3 := Sigma i k * Sigma i l * Sigma k j *
    dCoef2 t (μ i) * dCoef2 t (μ k) * dCoef1 t (μ l) * dCoef1 t (μ j)
  set pt4 := Sigma i k * Sigma i j * Sigma k l *
    dCoef2 t (μ i) * dCoef2 t (μ k) * dCoef1 t (μ j) * dCoef1 t (μ l)
  set pt5 := Sigma i l * Sigma i k * Sigma l j *
    dCoef2 t (μ i) * dCoef2 t (μ l) * dCoef1 t (μ k) * dCoef1 t (μ j)
  set pt6 := Sigma i l * Sigma i j * Sigma l k *
    dCoef2 t (μ i) * dCoef2 t (μ l) * dCoef1 t (μ j) * dCoef1 t (μ k)
  set pt7 := Sigma j k * Sigma j l * Sigma k i *
    dCoef2 t (μ j) * dCoef2 t (μ k) * dCoef1 t (μ l) * dCoef1 t (μ i)
  set pt8 := Sigma j k * Sigma j i * Sigma k l *
    dCoef2 t (μ j) * dCoef2 t (μ k) * dCoef1 t (μ i) * dCoef1 t (μ l)
  set pt9 := Sigma j l * Sigma j k * Sigma l i *
    dCoef2 t (μ j) * dCoef2 t (μ l) * dCoef1 t (μ k) * dCoef1 t (μ i)
  set pt10 := Sigma j l * Sigma j i * Sigma l k *
    dCoef2 t (μ j) * dCoef2 t (μ l) * dCoef1 t (μ i) * dCoef1 t (μ k)
  set pt11 := Sigma k l * Sigma k j * Sigma l i *
    dCoef2 t (μ k) * dCoef2 t (μ l) * dCoef1 t (μ j) * dCoef1 t (μ i)
  set pt12 := Sigma k l * Sigma k i * Sigma l j *
    dCoef2 t (μ k) * dCoef2 t (μ l) * dCoef1 t (μ i) * dCoef1 t (μ j)
  set s1 := Sigma i j * Sigma i k * Sigma i l *
    dCoef3 t (μ i) * dCoef1 t (μ j) * dCoef1 t (μ k) * dCoef1 t (μ l)
  set s2 := Sigma j i * Sigma j k * Sigma j l *
    dCoef3 t (μ j) * dCoef1 t (μ i) * dCoef1 t (μ k) * dCoef1 t (μ l)
  set s3 := Sigma k i * Sigma k j * Sigma k l *
    dCoef3 t (μ k) * dCoef1 t (μ i) * dCoef1 t (μ j) * dCoef1 t (μ l)
  set s4 := Sigma l i * Sigma l j * Sigma l k *
    dCoef3 t (μ l) * dCoef1 t (μ i) * dCoef1 t (μ j) * dCoef1 t (μ k)
  have hdiff : cubicTaylorApprox t (fun a => μ (idx a)) A - approx4 t μ Sigma i j k l =
      (pt1 + pt2 + pt3 + pt4 + pt5 + pt6 + pt7 + pt8 + pt9 + pt10 + pt11 + pt12) +
        (s1 + s2 + s3 + s4) := by
    rw [hex]
    dsimp only [approx4, pt1, pt2, pt3, pt4, pt5, pt6, pt7, pt8, pt9, pt10, pt11, pt12,
      s1, s2, s3, s4]
    rw [hs j i, hs k i, hs l i, hs k j, hs l j, hs l k]
    ring
  have hp1 := abs_path3_term_le ht μ i j l k (Sigma i j) (Sigma i l) (Sigma j k)
  have hp2 := abs_path3_term_le ht μ i j k l (Sigma i j) (Sigma i k) (Sigma j l)
  have hp3 := abs_path3_term_le ht μ i k l j (Sigma i k) (Sigma i l) (Sigma k j)
  have hp4 := abs_path3_term_le ht μ i k j l (Sigma i k) (Sigma i j) (Sigma k l)
  have hp5 := abs_path3_term_le ht μ i l k j (Sigma i l) (Sigma i k) (Sigma l j)
  have hp6 := abs_path3_term_le ht μ i l j k (Sigma i l) (Sigma i j) (Sigma l k)
  have hp7 := abs_path3_term_le ht μ j k l i (Sigma j k) (Sigma j l) (Sigma k i)
  have hp8 := abs_path3_term_le ht μ j k i l (Sigma j k) (Sigma j i) (Sigma k l)
  have hp9 := abs_path3_term_le ht μ j l k i (Sigma j l) (Sigma j k) (Sigma l i)
  have hp10 := abs_path3_term_le ht μ j l i k (Sigma j l) (Sigma j i) (Sigma l k)
  have hp11 := abs_path3_term_le ht μ k l j i (Sigma k l) (Sigma k j) (Sigma l i)
  have hp12 := abs_path3_term_le ht μ k l i j (Sigma k l) (Sigma k i) (Sigma l j)
  have hs1 := abs_star3_term_le ht μ i j k l (Sigma i j) (Sigma i k) (Sigma i l)
  have hs2 := abs_star3_term_le ht μ j i k l (Sigma j i) (Sigma j k) (Sigma j l)
  have hs3 := abs_star3_term_le ht μ k i j l (Sigma k i) (Sigma k j) (Sigma k l)
  have hs4 := abs_star3_term_le ht μ l i j k (Sigma l i) (Sigma l j) (Sigma l k)
  change |pt1| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i j l k at hp1
  change |pt2| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i j k l at hp2
  change |pt3| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i k l j at hp3
  change |pt4| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i k j l at hp4
  change |pt5| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i l k j at hp5
  change |pt6| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i l j k at hp6
  change |pt7| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma j k l i at hp7
  change |pt8| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma j k i l at hp8
  change |pt9| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma j l k i at hp9
  change |pt10| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma j l i k at hp10
  change |pt11| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma k l j i at hp11
  change |pt12| ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma k l i j at hp12
  change |s1| ≤ dCoef3Bound * dCoef1Bound ^ 3 * starTerm4 μ Sigma i j k l at hs1
  change |s2| ≤ dCoef3Bound * dCoef1Bound ^ 3 * starTerm4 μ Sigma j i k l at hs2
  change |s3| ≤ dCoef3Bound * dCoef1Bound ^ 3 * starTerm4 μ Sigma k i j l at hs3
  change |s4| ≤ dCoef3Bound * dCoef1Bound ^ 3 * starTerm4 μ Sigma l i j k at hs4
  have htri : |cumul4 P t Z i j k l - approx4 t μ Sigma i j k l| ≤
      |cumul4 P t Z i j k l - cubicTaylorApprox t (fun a => μ (idx a)) A| +
        |cubicTaylorApprox t (fun a => μ (idx a)) A - approx4 t μ Sigma i j k l| := by
    have heq : cumul4 P t Z i j k l - approx4 t μ Sigma i j k l =
        (cumul4 P t Z i j k l - cubicTaylorApprox t (fun a => μ (idx a)) A) +
          (cubicTaylorApprox t (fun a => μ (idx a)) A - approx4 t μ Sigma i j k l) := by ring
    rw [heq]; exact abs_add_le _ _
  rw [hrem] at hbd
  change |cumul4 P t Z i j k l - cubicTaylorApprox t (fun a => μ (idx a)) A| ≤
      cumulantExpandConst * (2 * (Sigma i j ^ 4 + Sigma i k ^ 4 + Sigma i l ^ 4 +
        Sigma j k ^ 4 + Sigma j l ^ 4 + Sigma k l ^ 4)) at hbd
  have hP_sum : |pt1 + pt2 + pt3 + pt4 + pt5 + pt6 + pt7 + pt8 + pt9 + pt10 + pt11 + pt12| ≤
      dCoef2Bound ^ 2 * dCoef1Bound ^ 2 *
        (pathTerm4 μ Sigma i j l k + pathTerm4 μ Sigma i j k l +
          pathTerm4 μ Sigma i k l j + pathTerm4 μ Sigma i k j l +
          pathTerm4 μ Sigma i l k j + pathTerm4 μ Sigma i l j k +
          pathTerm4 μ Sigma j k l i + pathTerm4 μ Sigma j k i l +
          pathTerm4 μ Sigma j l k i + pathTerm4 μ Sigma j l i k +
          pathTerm4 μ Sigma k l j i + pathTerm4 μ Sigma k l i j) := by
    calc |pt1 + pt2 + pt3 + pt4 + pt5 + pt6 + pt7 + pt8 + pt9 + pt10 + pt11 + pt12|
        ≤ |pt1| + |pt2| + |pt3| + |pt4| + |pt5| + |pt6| +
            |pt7| + |pt8| + |pt9| + |pt10| + |pt11| + |pt12| :=
          abs_add12_le pt1 pt2 pt3 pt4 pt5 pt6 pt7 pt8 pt9 pt10 pt11 pt12
      _ ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i j l k +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i j k l +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i k l j +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i k j l +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i l k j +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma i l j k +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma j k l i +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma j k i l +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma j l k i +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma j l i k +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma k l j i +
            dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * pathTerm4 μ Sigma k l i j := by
          gcongr
      _ = _ := by ring
  have hS_sum : |s1 + s2 + s3 + s4| ≤ dCoef3Bound * dCoef1Bound ^ 3 *
      (starTerm4 μ Sigma i j k l + starTerm4 μ Sigma j i k l +
        starTerm4 μ Sigma k i j l + starTerm4 μ Sigma l i j k) := by
    have t1 := abs_add_le (s1 + s2 + s3) s4
    have t2 := abs_add_le (s1 + s2) s3
    have t3 := abs_add_le s1 s2
    calc |s1 + s2 + s3 + s4| ≤ |s1| + |s2| + |s3| + |s4| := by linarith
      _ ≤ dCoef3Bound * dCoef1Bound ^ 3 * starTerm4 μ Sigma i j k l +
            dCoef3Bound * dCoef1Bound ^ 3 * starTerm4 μ Sigma j i k l +
            dCoef3Bound * dCoef1Bound ^ 3 * starTerm4 μ Sigma k i j l +
            dCoef3Bound * dCoef1Bound ^ 3 * starTerm4 μ Sigma l i j k := by
          gcongr
      _ = _ := by ring
  have hsum_ps := abs_add_le
    (pt1 + pt2 + pt3 + pt4 + pt5 + pt6 + pt7 + pt8 + pt9 + pt10 + pt11 + pt12)
    (s1 + s2 + s3 + s4)
  rw [hdiff] at htri
  linarith [htri, hbd, hsum_ps, hP_sum, hS_sum]

end PointwiseBounds

/-! ### Shared Four-Index Sum Helpers and Tuple Permutations -/

section SumHelpers

/-- Additivity of guarded 4-fold sums over `S`. -/
theorem sum4_cond_add {p : ℕ} (S : Finset (Fin p))
    (cond : Fin p → Fin p → Fin p → Fin p → Prop)
    [∀ i j k l, Decidable (cond i j k l)]
    (f g : Fin p → Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if cond i j k l then f i j k l + g i j k l else 0) =
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if cond i j k l then f i j k l else 0) +
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if cond i j k l then g i j k l else 0) := by
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

/-- Subtraction of guarded 4-fold sums over `S`. -/
theorem sum4_cond_sub {p : ℕ} (S : Finset (Fin p))
    (cond : Fin p → Fin p → Fin p → Fin p → Prop)
    [∀ i j k l, Decidable (cond i j k l)]
    (f g : Fin p → Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if cond i j k l then f i j k l - g i j k l else 0) =
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if cond i j k l then f i j k l else 0) -
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if cond i j k l then g i j k l else 0) := by
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

/-- Scaling of guarded 4-fold sums over `S`. -/
theorem sum4_cond_mul {p : ℕ} (S : Finset (Fin p))
    (cond : Fin p → Fin p → Fin p → Fin p → Prop)
    [∀ i j k l, Decidable (cond i j k l)]
    (c : ℝ) (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if cond i j k l then c * f i j k l else 0) =
      c * ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if cond i j k l then f i j k l else 0 := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

/-- Triangle inequality for guarded 4-fold sums over `S`. -/
theorem abs_sum4_cond_le {p : ℕ} (S : Finset (Fin p))
    (cond : Fin p → Fin p → Fin p → Fin p → Prop)
    [∀ i j k l, Decidable (cond i j k l)]
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    |∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if cond i j k l then f i j k l else 0| ≤
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if cond i j k l then |f i j k l| else 0 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  split_ifs <;> simp

/-- Rewriting a 2-fold sum over `S ∩ H1 μ` to `S` when `u` vanishes outside `H1 μ`. -/
theorem sum2_H1_eq_sum2 {p : ℕ} (S : Finset (Fin p)) (μ : EuclideanSpace ℝ (Fin p))
    (u : Fin p → Fin p → ℝ) (hu : ∀ a b : Fin p, (a ∉ H1 μ ∨ b ∉ H1 μ) → u a b = 0) :
    (∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then u i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then u i j else 0 := by
  classical
  have hflt : S.filter (· ∈ S ∩ H1 μ) = S ∩ H1 μ := by
    ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => Finset.inter_subset_left hx
  have hsum : ∀ g : Fin p → ℝ,
      (∑ x ∈ S ∩ H1 μ, g x) = ∑ x ∈ S, if x ∈ S ∩ H1 μ then g x else 0 := by
    intro g
    rw [← Finset.sum_filter]
    congr 1
    exact hflt.symm
  rw [hsum fun i => ∑ j ∈ S ∩ H1 μ, if i ≠ j then u i j else 0]
  refine Finset.sum_congr rfl fun i hiS => ?_
  by_cases hi : i ∈ S ∩ H1 μ
  · simp only [hi, ↓reduceIte, hsum fun j => if i ≠ j then u i j else 0]
    refine Finset.sum_congr rfl fun j hjS => ?_
    by_cases hj : j ∈ S ∩ H1 μ
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      split_ifs
      · exact (hu i j (Or.inr fun h => hj (Finset.mem_inter.mpr ⟨hjS, h⟩))).symm
      · rfl
  · simp only [hi, ↓reduceIte]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    split_ifs
    · exact hu i j (Or.inl fun h => hi (Finset.mem_inter.mpr ⟨hiS, h⟩))
    · rfl

/-- Product of two off-diagonal 2-fold sums as a single 4-fold sum. -/
theorem sum2_mul_sum2_eq_sum4 {p : ℕ} (S : Finset (Fin p)) (u v : Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then u i j else 0) *
        (∑ k ∈ S, ∑ l ∈ S, if k ≠ l then v k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if i ≠ j ∧ k ≠ l then u i j * v k l else 0 := by
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : i ≠ j <;> by_cases h2 : k ≠ l <;> simp [h1, h2]

/-- Difference between pair-distinct and 4-distinct sums over `S`. -/
theorem sum4_pair_sub_distinct_eq {p : ℕ} (S : Finset (Fin p))
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if i ≠ j ∧ k ≠ l then f i j k l else 0) -
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if (i ≠ j ∧ k ≠ l) ∧ ¬ Distinct4 i j k l then f i j k l else 0 := by
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : i ≠ j ∧ k ≠ l <;> by_cases hd : Distinct4 i j k l
  · simp [h1, hd]
  · simp [h1, hd]
  · have hnd : ¬ Distinct4 i j k l := fun hd' => h1 ⟨hd'.1, hd'.2.2.2.2.2⟩
    simp [h1, hnd]
  · simp [h1, hd]

/-- Filter identity `(S.filter (· ∈ (S ∩ H1 μ).erase a)) = (S ∩ H1 μ).erase a`. -/
theorem filter_inter_H1_erase {p : ℕ} (S : Finset (Fin p)) (μ : EuclideanSpace ℝ (Fin p))
    (a : Fin p) : S.filter (· ∈ (S ∩ H1 μ).erase a) = (S ∩ H1 μ).erase a := by
  ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun hx => Finset.inter_subset_left (Finset.erase_subset a _ hx)

/-- Filter identity `(S.filter (· ∈ S ∩ H1 μ)) = S ∩ H1 μ`. -/
theorem filter_inter_H1 {p : ℕ} (S : Finset (Fin p)) (μ : EuclideanSpace ℝ (Fin p)) :
    S.filter (· ∈ S ∩ H1 μ) = S ∩ H1 μ := by
  ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun hx => Finset.inter_subset_left hx

/-- Swap coordinates `1` and `2` in a `Distinct4` 4-fold sum. -/
theorem sum4_distinct_swap12 {p : ℕ} (S : Finset (Fin p))
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then f j i k l else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hd : Distinct4 i j k l ↔ Distinct4 j i k l := by simp only [distinct4_def]; tauto
  simp only [hd]

/-- Swap coordinates `2` and `3` in a `Distinct4` 4-fold sum. -/
theorem sum4_distinct_swap23 {p : ℕ} (S : Finset (Fin p))
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then f i k j l else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  have hd : Distinct4 i j k l ↔ Distinct4 i k j l := by simp only [distinct4_def]; tauto
  simp only [hd]

/-- Swap coordinates `3` and `4` in a `Distinct4` 4-fold sum. -/
theorem sum4_distinct_swap34 {p : ℕ} (S : Finset (Fin p))
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then f i j l k else 0 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  have hd : Distinct4 i j k l ↔ Distinct4 i j l k := by simp only [distinct4_def]; tauto
  simp only [hd]

/-- Swap the index pairs `(i, j)` and `(k, l)` in a `Distinct4` 4-fold sum. -/
theorem sum4_distinct_swap_pairs {p : ℕ} (S : Finset (Fin p))
    (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then f k l i j else 0 := by
  rw [sum4_distinct_swap23 S f,
    sum4_distinct_swap12 S (fun a b c d => f a c b d),
    sum4_distinct_swap34 S (fun a b c d => f b c a d),
    sum4_distinct_swap23 S (fun a b c d => f b d a c)]

end SumHelpers

end Papers.arxiv_2207_00926

end
