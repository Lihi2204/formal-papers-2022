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
public import Papers.arxiv_2207_00926.CumulantReduction
public import Papers.arxiv_2207_00926.CumulantMoments
public import Papers.arxiv_2207_00926.CubicExpansion3

/-!
# Lemma 4 (`lem-5`): Third-Order Cumulant Sum Bounds for `arXiv:2207.00926v1`

This module proves Lemma 4 (`\label{lem-5}` of `Supp.tex`) bounding the sum of absolute third-order
cumulants of rejection indicators over distinct index triples in an arbitrary subset
`S : Finset (Fin p)` (`lem5_subset`) as well as over all of `Fin p` (`lem5`).

## Main declarations

- `Papers.arxiv_2207_00926.lem5Const`, `Papers.arxiv_2207_00926.lem5_subset`,
  `Papers.arxiv_2207_00926.lem5`: Lemma 4 (`\label{lem-5}` of `Supp.tex`), bounding
  $\sum_{i \ne j \ne k} |\kappa_3(t_i, t_j, t_k)|$.

## Source correspondence

- `Supp.tex` Section 2, Lemma `\label{lem-5}` (lines 562–574). In `Supp.tex:567`, the third error
  term prints the dangling index `\sigma_{kl}` in place of `\sigma_{jk}` inside
  `\sum_{i\ne j\ne k}`; here we formalize the intended `|\sigma_{ij} \sigma_{ik} \sigma_{jk}|`
  bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Lemma 4 (`lem-5`): Triple Cumulant Sum Bound on Arbitrary Subsets -/

section Lemma5

/-- Explicit universal constant for Lemma 4 (`lem-5`). -/
def lem5Const : ℝ :=
  1 + 3 * dCoef2Bound * dCoef1Bound ^ 2 +
    3 * dCoef3Bound * dCoef2Bound * dCoef1Bound +
    dCoef2Bound ^ 3 +
    6 * cumulantExpandConst

/-- Definitional equality for `lem5Const`. -/
theorem lem5Const_def :
    lem5Const =
      1 + 3 * dCoef2Bound * dCoef1Bound ^ 2 +
        3 * dCoef3Bound * dCoef2Bound * dCoef1Bound +
        dCoef2Bound ^ 3 +
        6 * cumulantExpandConst :=
  rfl

/-- `lem5Const` is strictly positive. -/
theorem lem5Const_pos : 0 < lem5Const := by
  rw [lem5Const_def]
  have h1 := dCoef1Bound_nonneg
  have h2 := dCoef2Bound_nonneg
  have h3 := dCoef3Bound_nonneg
  have hc := cumulantExpandConst_pos
  positivity

private lemma abs_d2_d1_d1_le {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) (u v w : Fin p) (s1 s2 : ℝ) :
    |s1 * s2 * dCoef2 t (μ u) * dCoef1 t (μ v) * dCoef1 t (μ w)| ≤
      dCoef2Bound * dCoef1Bound ^ 2 *
        (if v ∈ H1 μ ∧ w ∈ H1 μ then |s1| * |s2| else 0) := by
  have hd1 : ∀ {a : Fin p}, a ∉ H1 μ → dCoef1 t (μ a) = 0 := fun {a} ha => by
    have h0 : μ a = 0 := not_not.mp fun hne => ha ((mem_H1_iff μ a).mpr hne)
    rw [h0, dCoef1_zero ht]
  by_cases hv : v ∈ H1 μ <;> by_cases hw : w ∈ H1 μ
  · simp only [hv, hw, and_self, ↓reduceIte, abs_mul]
    have h1 := abs_dCoef2_le t (μ u)
    have h2 := abs_dCoef1_le t (μ v)
    have h3 := abs_dCoef1_le t (μ w)
    have hb1 := dCoef1Bound_nonneg
    have hb2 := dCoef2Bound_nonneg
    have hs1 := abs_nonneg s1
    have hs2 := abs_nonneg s2
    calc |s1| * |s2| * |dCoef2 t (μ u)| * |dCoef1 t (μ v)| * |dCoef1 t (μ w)|
        ≤ |s1| * |s2| * dCoef2Bound * dCoef1Bound * dCoef1Bound := by gcongr
      _ = dCoef2Bound * dCoef1Bound ^ 2 * (|s1| * |s2|) := by ring
  · simp [hd1 hw, hv, hw]
  · simp [hd1 hv, hv, hw]
  · simp [hd1 hv, hv, hw]

private lemma abs_d3_d2_d1_le {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) (u v w : Fin p) (s1 s2 : ℝ) (hs1 : |s1| ≤ 1) :
    |(1 / 2 : ℝ) * (s1 ^ 2 * s2 * dCoef3 t (μ u) * dCoef2 t (μ v) * dCoef1 t (μ w))| ≤
      (1 / 2 : ℝ) * dCoef3Bound * dCoef2Bound * dCoef1Bound *
        (if u ∈ H1 μ ∧ w ∈ H1 μ then |s1| * |s2| else 0) := by
  have hd1 : ∀ {a : Fin p}, a ∉ H1 μ → dCoef1 t (μ a) = 0 := fun {a} ha => by
    have h0 : μ a = 0 := not_not.mp fun hne => ha ((mem_H1_iff μ a).mpr hne)
    rw [h0, dCoef1_zero ht]
  have hd3 : ∀ {a : Fin p}, a ∉ H1 μ → dCoef3 t (μ a) = 0 := fun {a} ha => by
    have h0 : μ a = 0 := not_not.mp fun hne => ha ((mem_H1_iff μ a).mpr hne)
    rw [h0, dCoef3_zero ht]
  by_cases hu : u ∈ H1 μ <;> by_cases hw : w ∈ H1 μ
  · simp only [hu, hw, and_self, ↓reduceIte, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hs1_sq : |s1| ^ 2 ≤ |s1| := by nlinarith [abs_nonneg s1]
    have h1 := abs_dCoef3_le t (μ u)
    have h2 := abs_dCoef2_le t (μ v)
    have h3 := abs_dCoef1_le t (μ w)
    have hb1 := dCoef1Bound_nonneg
    have hb2 := dCoef2Bound_nonneg
    have hb3 := dCoef3Bound_nonneg
    have hs1a := abs_nonneg s1
    have hs2a := abs_nonneg s2
    calc (1 / 2 : ℝ) * (|s1| ^ 2 * |s2| * |dCoef3 t (μ u)| * |dCoef2 t (μ v)| *
          |dCoef1 t (μ w)|)
        ≤ (1 / 2 : ℝ) * (|s1| * |s2| * dCoef3Bound * dCoef2Bound * dCoef1Bound) := by gcongr
      _ = (1 / 2 : ℝ) * dCoef3Bound * dCoef2Bound * dCoef1Bound * (|s1| * |s2|) := by ring
  · simp [hd1 hw, hu, hw]
  · simp [hd3 hu, hu, hw]
  · simp [hd3 hu, hu, hw]

private lemma abs_add6_le (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_add_le (a + b + c + d + e) f
  have h2 := abs_add_le (a + b + c + d) e
  have h3 := abs_add_le (a + b + c) d
  have h4 := abs_add_le (a + b) c
  have h5 := abs_add_le a b
  linarith

private lemma abs_cumul3_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (i j k : Fin p) :
    |cumul3 P t Z i j k| ≤
      dCoef2Bound * dCoef1Bound ^ 2 *
          ((if j ∈ H1 μ ∧ k ∈ H1 μ then |Sigma i j| * |Sigma i k| else 0) +
           (if i ∈ H1 μ ∧ k ∈ H1 μ then |Sigma j i| * |Sigma j k| else 0) +
           (if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma k i| * |Sigma k j| else 0)) +
        (1 / 2 : ℝ) * dCoef3Bound * dCoef2Bound * dCoef1Bound *
          ((if i ∈ H1 μ ∧ k ∈ H1 μ then |Sigma i j| * |Sigma i k| else 0) +
           (if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma i k| * |Sigma i j| else 0) +
           (if j ∈ H1 μ ∧ k ∈ H1 μ then |Sigma j i| * |Sigma j k| else 0) +
           (if j ∈ H1 μ ∧ i ∈ H1 μ then |Sigma j k| * |Sigma j i| else 0) +
           (if k ∈ H1 μ ∧ j ∈ H1 μ then |Sigma k i| * |Sigma k j| else 0) +
           (if k ∈ H1 μ ∧ i ∈ H1 μ then |Sigma k j| * |Sigma k i| else 0)) +
        dCoef2Bound ^ 3 * |Sigma i j * Sigma i k * Sigma j k| +
        2 * cumulantExpandConst * (Sigma i j ^ 4 + Sigma i k ^ 4 + Sigma j k ^ 4) := by
  let idx : Fin 3 → Fin p := ![i, j, k]
  let A := offDiagSubmatrix Sigma idx
  have hA_herm : A.IsHermitian := offDiagSubmatrix_isHermitian hSigma idx
  have hA_diag : ∀ a, A a a = 0 := offDiagSubmatrix_diag Sigma idx
  have hcum : cumul3 P t Z i j k =
      ∫ ω, (∏ a : Fin 3, (testInd t (Z ω) (idx a) - xiFun t (μ (idx a)))) ∂P :=
    cumul3_eq_integral_prod hZ hSigma hdiag ht idx
  have hbd := gaussian_centeredInd_prod_taylor_bound_general (by decide : 3 ≤ 4) ht hZ hSigma
    hdiag idx
  rw [← hcum] at hbd
  have hA01 : A 0 1 = Sigma i j := offDiagSubmatrix_of_ne Sigma idx (by decide)
  have hA02 : A 0 2 = Sigma i k := offDiagSubmatrix_of_ne Sigma idx (by decide)
  have hA12 : A 1 2 = Sigma j k := offDiagSubmatrix_of_ne Sigma idx (by decide)
  have hsij : Sigma j i = Sigma i j := by simpa using hSigma.isHermitian.apply i j
  have hsik : Sigma k i = Sigma i k := by simpa using hSigma.isHermitian.apply i k
  have hsjk : Sigma k j = Sigma j k := by simpa using hSigma.isHermitian.apply j k
  have hle1 : |Sigma i j| ≤ 1 := abs_sigma_le_one hSigma hdiag i j
  have hle2 : |Sigma i k| ≤ 1 := abs_sigma_le_one hSigma hdiag i k
  have hle3 : |Sigma j k| ≤ 1 := abs_sigma_le_one hSigma hdiag j k
  have hrem : ∑ a : Fin 3, ∑ b : Fin 3, A a b ^ 4 =
      2 * (Sigma i j ^ 4 + Sigma i k ^ 4 + Sigma j k ^ 4) := by
    have hA10 : A 1 0 = Sigma j i := offDiagSubmatrix_of_ne Sigma idx (by decide)
    have hA20 : A 2 0 = Sigma k i := offDiagSubmatrix_of_ne Sigma idx (by decide)
    have hA21 : A 2 1 = Sigma k j := offDiagSubmatrix_of_ne Sigma idx (by decide)
    simp only [Fin.sum_univ_three, hA_diag, hA01, hA02, hA12, hA10, hA20, hA21, hsij, hsik, hsjk]
    ring
  have hex := cubicTaylorApprox_d3_eq ht (fun a => μ (idx a)) hA_herm hA_diag
  have hm0 : μ (idx 0) = μ i := rfl
  have hm1 : μ (idx 1) = μ j := rfl
  have hm2 : μ (idx 2) = μ k := rfl
  rw [hm0, hm1, hm2, hA01, hA02, hA12] at hex
  have htri : |cumul3 P t Z i j k| ≤
      |cubicTaylorApprox t (fun a => μ (idx a)) A| +
        cumulantExpandConst * ∑ a : Fin 3, ∑ b : Fin 3, A a b ^ 4 := by
    have hsplit : cumul3 P t Z i j k =
        (cumul3 P t Z i j k - cubicTaylorApprox t (fun a => μ (idx a)) A) +
          cubicTaylorApprox t (fun a => μ (idx a)) A := by ring
    calc |cumul3 P t Z i j k|
        = |(cumul3 P t Z i j k - cubicTaylorApprox t (fun a => μ (idx a)) A) +
            cubicTaylorApprox t (fun a => μ (idx a)) A| := by rw [← hsplit]
      _ ≤ |cumul3 P t Z i j k - cubicTaylorApprox t (fun a => μ (idx a)) A| +
            |cubicTaylorApprox t (fun a => μ (idx a)) A| := abs_add_le _ _
      _ ≤ cumulantExpandConst * ∑ a : Fin 3, ∑ b : Fin 3, A a b ^ 4 +
            |cubicTaylorApprox t (fun a => μ (idx a)) A| := add_le_add hbd le_rfl
      _ = _ := add_comm _ _
  set q1 := Sigma i j * Sigma i k * dCoef2 t (μ i) * dCoef1 t (μ j) * dCoef1 t (μ k)
  set q2 := Sigma j i * Sigma j k * dCoef2 t (μ j) * dCoef1 t (μ i) * dCoef1 t (μ k)
  set q3 := Sigma k i * Sigma k j * dCoef2 t (μ k) * dCoef1 t (μ i) * dCoef1 t (μ j)
  set c1 := (1 / 2 : ℝ) * (Sigma i j ^ 2 * Sigma i k * dCoef3 t (μ i) * dCoef2 t (μ j) *
    dCoef1 t (μ k))
  set c2 := (1 / 2 : ℝ) * (Sigma i k ^ 2 * Sigma i j * dCoef3 t (μ i) * dCoef2 t (μ k) *
    dCoef1 t (μ j))
  set c3 := (1 / 2 : ℝ) * (Sigma j i ^ 2 * Sigma j k * dCoef3 t (μ j) * dCoef2 t (μ i) *
    dCoef1 t (μ k))
  set c4 := (1 / 2 : ℝ) * (Sigma j k ^ 2 * Sigma j i * dCoef3 t (μ j) * dCoef2 t (μ k) *
    dCoef1 t (μ i))
  set c5 := (1 / 2 : ℝ) * (Sigma k i ^ 2 * Sigma k j * dCoef3 t (μ k) * dCoef2 t (μ i) *
    dCoef1 t (μ j))
  set c6 := (1 / 2 : ℝ) * (Sigma k j ^ 2 * Sigma k i * dCoef3 t (μ k) * dCoef2 t (μ j) *
    dCoef1 t (μ i))
  set t222 := Sigma i j * Sigma i k * Sigma j k * dCoef2 t (μ i) * dCoef2 t (μ j) * dCoef2 t (μ k)
  have hex_rw : cubicTaylorApprox t (fun a => μ (idx a)) A =
      ((q1 + q2) + q3) + (c1 + c2 + c3 + c4 + c5 + c6) + t222 := by
    rw [hex]
    dsimp only [q1, q2, q3, c1, c2, c3, c4, c5, c6, t222]
    rw [hsij, hsik, hsjk]
    ring
  have h222 : |t222| ≤ dCoef2Bound ^ 3 * |Sigma i j * Sigma i k * Sigma j k| := by
    dsimp only [t222]
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := abs_dCoef2_le t (μ i)
    have h2 := abs_dCoef2_le t (μ j)
    have h3 := abs_dCoef2_le t (μ k)
    have hb2 := dCoef2Bound_nonneg
    have hsa := abs_nonneg (Sigma i j * Sigma i k * Sigma j k)
    calc |Sigma i j * Sigma i k * Sigma j k| * |dCoef2 t (μ i)| * |dCoef2 t (μ j)| *
          |dCoef2 t (μ k)|
        ≤ |Sigma i j * Sigma i k * Sigma j k| * dCoef2Bound * dCoef2Bound * dCoef2Bound := by
          gcongr
      _ = dCoef2Bound ^ 3 * |Sigma i j * Sigma i k * Sigma j k| := by ring
  have ht1 := abs_d2_d1_d1_le ht μ i j k (Sigma i j) (Sigma i k)
  have ht2 := abs_d2_d1_d1_le ht μ j i k (Sigma j i) (Sigma j k)
  have ht3 := abs_d2_d1_d1_le ht μ k i j (Sigma k i) (Sigma k j)
  have hc1 := abs_d3_d2_d1_le ht μ i j k (Sigma i j) (Sigma i k) hle1
  have hc2 := abs_d3_d2_d1_le ht μ i k j (Sigma i k) (Sigma i j) hle2
  have hc3 := abs_d3_d2_d1_le ht μ j i k (Sigma j i) (Sigma j k) (hsij ▸ hle1)
  have hc4 := abs_d3_d2_d1_le ht μ j k i (Sigma j k) (Sigma j i) hle3
  have hc5 := abs_d3_d2_d1_le ht μ k i j (Sigma k i) (Sigma k j) (hsik ▸ hle2)
  have hc6 := abs_d3_d2_d1_le ht μ k j i (Sigma k j) (Sigma k i) (hsjk ▸ hle3)
  have hex_bd : |cubicTaylorApprox t (fun a => μ (idx a)) A| ≤
      |q1| + |q2| + |q3| + (|c1| + |c2| + |c3| + |c4| + |c5| + |c6|) + |t222| := by
    rw [hex_rw]
    have t1 := abs_add_le (((q1 + q2) + q3) + (c1 + c2 + c3 + c4 + c5 + c6)) t222
    have t2 := abs_add_le ((q1 + q2) + q3) (c1 + c2 + c3 + c4 + c5 + c6)
    have t3 := abs_add_le (q1 + q2) q3
    have t4 := abs_add_le q1 q2
    have t5 := abs_add6_le c1 c2 c3 c4 c5 c6
    linarith
  rw [hrem] at htri
  linarith

private lemma sum3_distinct_swap12 {p : ℕ} (S : Finset (Fin p))
    (f : Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f j i k else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have hd : Distinct3 i j k ↔ Distinct3 j i k := by simp only [distinct3_def]; tauto
  simp only [hd]

private lemma sum3_distinct_swap23 {p : ℕ} (S : Finset (Fin p))
    (f : Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i k j else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hd : Distinct3 i j k ↔ Distinct3 i k j := by simp only [distinct3_def]; tauto
  simp only [hd]

private lemma sum3_distinct_cyc {p : ℕ} (S : Finset (Fin p))
    (f : Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f j k i else 0 := by
  rw [sum3_distinct_swap23 S f, sum3_distinct_swap12 S (fun a b c => f a c b)]

private lemma sum3_distinct_quad_le {p : ℕ} (S A : Finset (Fin p))
    (f : Fin p → Fin p → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then
        (if j ∈ A ∧ k ∈ A then f i j * f i k else 0) else 0) ≤
      ∑ i ∈ S, (∑ j ∈ (S ∩ A).erase i, f i j) ^ 2 := by
  classical
  refine Finset.sum_le_sum fun i _ => ?_
  let T := (S ∩ A).erase i
  have hTS : T ⊆ S := (Finset.erase_subset i _).trans Finset.inter_subset_left
  have hpt : ∀ j ∈ S, ∀ k ∈ S,
      (if Distinct3 i j k then (if j ∈ A ∧ k ∈ A then f i j * f i k else 0) else 0) ≤
        (if j ∈ T then if k ∈ T then f i j * f i k else 0 else 0) := by
    intro j hj k hk
    by_cases hd : Distinct3 i j k
    · by_cases hjk : j ∈ A ∧ k ∈ A
      · have hjT : j ∈ T := Finset.mem_erase.mpr ⟨hd.1.symm, Finset.mem_inter.mpr ⟨hj, hjk.1⟩⟩
        have hkT : k ∈ T := Finset.mem_erase.mpr ⟨hd.2.1.symm, Finset.mem_inter.mpr ⟨hk, hjk.2⟩⟩
        simp only [hd, ↓reduceIte, hjk, hjT, hkT]
        exact le_rfl
      · simp only [hd, ↓reduceIte, hjk]
        split_ifs
        · exact mul_nonneg (hf i j) (hf i k)
        · exact le_rfl
        · exact le_rfl
    · simp only [hd, ↓reduceIte]
      split_ifs
      · exact mul_nonneg (hf i j) (hf i k)
      · exact le_rfl
      · exact le_rfl
  calc ∑ j ∈ S, ∑ k ∈ S, (if Distinct3 i j k then
          (if j ∈ A ∧ k ∈ A then f i j * f i k else 0) else 0)
      ≤ ∑ j ∈ S, ∑ k ∈ S, (if j ∈ T then if k ∈ T then f i j * f i k else 0 else 0) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hpt j hj k hk
    _ = ∑ j ∈ S, if j ∈ T then ∑ k ∈ T, f i j * f i k else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ T
        · simp only [hj, ↓reduceIte, ← Finset.sum_filter]
          congr 1; ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hk => hTS hk
        · simp [hj]
    _ = ∑ j ∈ T, ∑ k ∈ T, f i j * f i k := by
        rw [← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hj => hTS hj
    _ = (∑ j ∈ T, f i j) ^ 2 := by rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]

private lemma sum3_distinct_cross_le {p : ℕ} (S A : Finset (Fin p))
    (f : Fin p → Fin p → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then
        (if i ∈ A ∧ k ∈ A then f i j * f i k else 0) else 0) ≤
      ∑ i ∈ S ∩ A, (∑ j ∈ S.erase i, f i j) * (∑ k ∈ (S ∩ A).erase i, f i k) := by
  classical
  have h1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then
        (if i ∈ A ∧ k ∈ A then f i j * f i k else 0) else 0) ≤
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if i ∈ S ∩ A then
        (if j ∈ S.erase i then if k ∈ (S ∩ A).erase i then f i j * f i k else 0 else 0) else 0 := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun k hk => ?_
    by_cases hd : Distinct3 i j k
    · by_cases hik : i ∈ A ∧ k ∈ A
      · have hi' : i ∈ S ∩ A := Finset.mem_inter.mpr ⟨hi, hik.1⟩
        have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hd.1.symm, hj⟩
        have hk' : k ∈ (S ∩ A).erase i :=
          Finset.mem_erase.mpr ⟨hd.2.1.symm, Finset.mem_inter.mpr ⟨hk, hik.2⟩⟩
        simp only [hd, ↓reduceIte, hik, hi', hj', hk']
        exact le_rfl
      · simp only [hd, ↓reduceIte, hik]
        split_ifs
        · exact mul_nonneg (hf i j) (hf i k)
        · exact le_rfl
        · exact le_rfl
        · exact le_rfl
    · simp only [hd, ↓reduceIte]
      split_ifs
      · exact mul_nonneg (hf i j) (hf i k)
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
  refine h1.trans_eq ?_
  have hinner : ∀ i ∈ S, (∑ j ∈ S, ∑ k ∈ S, if i ∈ S ∩ A then
        (if j ∈ S.erase i then if k ∈ (S ∩ A).erase i then f i j * f i k else 0 else 0) else 0) =
      if i ∈ S ∩ A then (∑ j ∈ S.erase i, f i j) * (∑ k ∈ (S ∩ A).erase i, f i k) else 0 := by
    intro i _
    by_cases hi : i ∈ S ∩ A
    · simp only [hi, ↓reduceIte]
      have hj_step : ∀ j ∈ S, (∑ k ∈ S, if j ∈ S.erase i then
            if k ∈ (S ∩ A).erase i then f i j * f i k else 0 else 0) =
          if j ∈ S.erase i then ∑ k ∈ (S ∩ A).erase i, f i j * f i k else 0 := by
        intro j _
        by_cases hj : j ∈ S.erase i
        · simp only [hj, ↓reduceIte, ← Finset.sum_filter]
          congr 1; ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hk => Finset.inter_subset_left (Finset.erase_subset i _ hk)
        · simp [hj]
      rw [Finset.sum_congr rfl hj_step, ← Finset.sum_filter]
      have hflt : S.filter (· ∈ S.erase i) = S.erase i := by
        ext j
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hj => Finset.erase_subset i S hj
      rw [hflt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    · simp [hi]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1; ext i; simp [Finset.mem_inter]

private lemma sum3_distinct_rem4_le {p : ℕ} (S : Finset (Fin p))
    (g : Fin p → Fin p → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then (g i j + g i k + g j k) else 0) ≤
      3 * (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then g i j else 0 := by
  have hpt : ∀ i j k : Fin p, (if Distinct3 i j k then (g i j + g i k + g j k) else 0) ≤
      (if i ≠ j then g i j else 0) + (if i ≠ k then g i k else 0) +
        (if j ≠ k then g j k else 0) := fun i j k => by
    by_cases hd : Distinct3 i j k
    · have := hd.1; have := hd.2.1; have := hd.2.2
      split_ifs
      exact le_rfl
    · split_ifs <;> linarith [hg i j, hg i k, hg j k]
  have hsplit := Finset.sum_le_sum fun i (_ : i ∈ S) =>
    Finset.sum_le_sum fun j (_ : j ∈ S) =>
      Finset.sum_le_sum fun k (_ : k ∈ S) => hpt i j k
  simp only [Finset.sum_add_distrib] at hsplit
  have hs1 : (∑ i ∈ S, ∑ j ∈ S, ∑ _k ∈ S, if i ≠ j then g i j else 0) =
      (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then g i j else 0 := by
    simp [Finset.mul_sum]
  have hs2 : (∑ i ∈ S, ∑ _j ∈ S, ∑ k ∈ S, if i ≠ k then g i k else 0) =
      (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then g i j else 0 := by
    calc (∑ i ∈ S, ∑ _j ∈ S, ∑ k ∈ S, if i ≠ k then g i k else 0)
        = ∑ i ∈ S, (#S : ℝ) * ∑ k ∈ S, if i ≠ k then g i k else 0 :=
          Finset.sum_congr rfl fun i _ => by simp
      _ = (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then g i j else 0 := by rw [← Finset.mul_sum]
  have hs3 : (∑ _i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if j ≠ k then g j k else 0) =
      (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then g i j else 0 := by
    simp [Finset.mul_sum]
  linarith

/-- Subset-parameterized Lemma 4 (`\label{lem-5}` of `Supp.tex:562-570`):
for any subset `S : Finset (Fin p)`, bounds `∑_{i, j, k ∈ S distinct} |cumul3 P t Z i j k|`
by `lem5Const` times the four `O(·)` sums on `S`. -/
theorem lem5_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (S : Finset (Fin p)) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then |cumul3 P t Z i j k| else 0) ≤
      lem5Const *
        ((∑ i ∈ S, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2) +
          (∑ i ∈ S ∩ H1 μ, (∑ j ∈ S.erase i, |Sigma i j|) *
            (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|)) +
          (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
            if Distinct3 i j k then |Sigma i j * Sigma i k * Sigma j k| else 0) +
          (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 4 else 0) := by
  classical
  let f : Fin p → Fin p → ℝ := fun i j => |Sigma i j|
  have hf_nn : ∀ i j, 0 ≤ f i j := fun i j => abs_nonneg _
  have hquad1 := sum3_distinct_quad_le S (H1 μ) f hf_nn
  have hquad2 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then
        (if i ∈ H1 μ ∧ k ∈ H1 μ then |Sigma j i| * |Sigma j k| else 0) else 0) ≤
      ∑ i ∈ S, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2 := by
    rw [sum3_distinct_swap12 S (fun a b c =>
      if a ∈ H1 μ ∧ c ∈ H1 μ then |Sigma b a| * |Sigma b c| else 0)]
    exact hquad1
  have hquad3 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then
        (if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma k i| * |Sigma k j| else 0) else 0) ≤
      ∑ i ∈ S, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2 := by
    rw [sum3_distinct_cyc S (fun a b c =>
      if a ∈ H1 μ ∧ b ∈ H1 μ then |Sigma c a| * |Sigma c b| else 0)]
    exact hquad1
  have hcross1 := sum3_distinct_cross_le S (H1 μ) f hf_nn
  have hcross2 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then
        (if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma i k| * |Sigma i j| else 0) else 0) ≤
      ∑ i ∈ S ∩ H1 μ, (∑ j ∈ S.erase i, |Sigma i j|) *
        (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) := by
    rw [sum3_distinct_swap23 S (fun a b c =>
      if a ∈ H1 μ ∧ b ∈ H1 μ then |Sigma a c| * |Sigma a b| else 0)]
    exact hcross1
  have hcross3 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then
        (if j ∈ H1 μ ∧ k ∈ H1 μ then |Sigma j i| * |Sigma j k| else 0) else 0) ≤
      ∑ i ∈ S ∩ H1 μ, (∑ j ∈ S.erase i, |Sigma i j|) *
        (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) := by
    rw [sum3_distinct_swap12 S (fun a b c =>
      if b ∈ H1 μ ∧ c ∈ H1 μ then |Sigma b a| * |Sigma b c| else 0)]
    exact hcross1
  have hcross4 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then
        (if j ∈ H1 μ ∧ i ∈ H1 μ then |Sigma j k| * |Sigma j i| else 0) else 0) ≤
      ∑ i ∈ S ∩ H1 μ, (∑ j ∈ S.erase i, |Sigma i j|) *
        (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) := by
    rw [sum3_distinct_swap12 S (fun a b c =>
      if b ∈ H1 μ ∧ a ∈ H1 μ then |Sigma b c| * |Sigma b a| else 0)]
    exact hcross2
  have hcross5 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then
        (if k ∈ H1 μ ∧ j ∈ H1 μ then |Sigma k i| * |Sigma k j| else 0) else 0) ≤
      ∑ i ∈ S ∩ H1 μ, (∑ j ∈ S.erase i, |Sigma i j|) *
        (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) := by
    rw [sum3_distinct_cyc S (fun a b c =>
      if c ∈ H1 μ ∧ b ∈ H1 μ then |Sigma c a| * |Sigma c b| else 0)]
    exact hcross1
  have hcross6 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then
        (if k ∈ H1 μ ∧ i ∈ H1 μ then |Sigma k j| * |Sigma k i| else 0) else 0) ≤
      ∑ i ∈ S ∩ H1 μ, (∑ j ∈ S.erase i, |Sigma i j|) *
        (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) := by
    rw [sum3_distinct_cyc S (fun a b c =>
      if c ∈ H1 μ ∧ a ∈ H1 μ then |Sigma c b| * |Sigma c a| else 0)]
    exact hcross2
  have hrem4 := sum3_distinct_rem4_le S (fun i j => Sigma i j ^ 4) fun _ _ => by positivity
  set cQ : ℝ := dCoef2Bound * dCoef1Bound ^ 2
  set cC : ℝ := (1 / 2 : ℝ) * dCoef3Bound * dCoef2Bound * dCoef1Bound
  have hcQ : 0 ≤ cQ := mul_nonneg dCoef2Bound_nonneg (sq_nonneg dCoef1Bound)
  have hcC : 0 ≤ cC := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) dCoef3Bound_nonneg)
    dCoef2Bound_nonneg) dCoef1Bound_nonneg
  have hcR : 0 ≤ 2 * cumulantExpandConst := by linarith [cumulantExpandConst_pos]
  let Q1 : Fin p → Fin p → Fin p → ℝ := fun i j k =>
    if j ∈ H1 μ ∧ k ∈ H1 μ then |Sigma i j| * |Sigma i k| else 0
  let Q2 : Fin p → Fin p → Fin p → ℝ := fun i j k =>
    if i ∈ H1 μ ∧ k ∈ H1 μ then |Sigma j i| * |Sigma j k| else 0
  let Q3 : Fin p → Fin p → Fin p → ℝ := fun i j k =>
    if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma k i| * |Sigma k j| else 0
  let C1 : Fin p → Fin p → Fin p → ℝ := fun i j k =>
    if i ∈ H1 μ ∧ k ∈ H1 μ then |Sigma i j| * |Sigma i k| else 0
  let C2 : Fin p → Fin p → Fin p → ℝ := fun i j k =>
    if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma i k| * |Sigma i j| else 0
  let C3 : Fin p → Fin p → Fin p → ℝ := fun i j k =>
    if j ∈ H1 μ ∧ k ∈ H1 μ then |Sigma j i| * |Sigma j k| else 0
  let C4 : Fin p → Fin p → Fin p → ℝ := fun i j k =>
    if j ∈ H1 μ ∧ i ∈ H1 μ then |Sigma j k| * |Sigma j i| else 0
  let C5 : Fin p → Fin p → Fin p → ℝ := fun i j k =>
    if k ∈ H1 μ ∧ j ∈ H1 μ then |Sigma k i| * |Sigma k j| else 0
  let C6 : Fin p → Fin p → Fin p → ℝ := fun i j k =>
    if k ∈ H1 μ ∧ i ∈ H1 μ then |Sigma k j| * |Sigma k i| else 0
  let T3 : Fin p → Fin p → Fin p → ℝ := fun i j k => |Sigma i j * Sigma i k * Sigma j k|
  let T4 : Fin p → Fin p → Fin p → ℝ := fun i j k => Sigma i j ^ 4 + Sigma i k ^ 4 + Sigma j k ^ 4
  have hfull : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then |cumul3 P t Z i j k| else 0) ≤
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
        ((if Distinct3 i j k then cQ * Q1 i j k else 0) +
          (if Distinct3 i j k then cQ * Q2 i j k else 0) +
          (if Distinct3 i j k then cQ * Q3 i j k else 0) +
          (if Distinct3 i j k then cC * C1 i j k else 0) +
          (if Distinct3 i j k then cC * C2 i j k else 0) +
          (if Distinct3 i j k then cC * C3 i j k else 0) +
          (if Distinct3 i j k then cC * C4 i j k else 0) +
          (if Distinct3 i j k then cC * C5 i j k else 0) +
          (if Distinct3 i j k then cC * C6 i j k else 0) +
          (if Distinct3 i j k then dCoef2Bound ^ 3 * T3 i j k else 0) +
          (if Distinct3 i j k then (2 * cumulantExpandConst) * T4 i j k else 0)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => ?_
    by_cases hd : Distinct3 i j k
    · have hpt := abs_cumul3_le hZ hSigma hdiag ht i j k
      simp only [hd, ↓reduceIte]
      dsimp only [Q1, Q2, Q3, C1, C2, C3, C4, C5, C6, T3, T4, cQ, cC]
      linarith
    · simp [hd]
  simp only [Finset.sum_add_distrib] at hfull
  have hscale : ∀ (c : ℝ) (g : Fin p → Fin p → Fin p → ℝ),
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then c * g i j k else 0) =
        c * ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then g i j k else 0 := fun c g => by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  simp_rw [hscale] at hfull
  set SA := ∑ i ∈ S, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2
  set SB := ∑ i ∈ S ∩ H1 μ, (∑ j ∈ S.erase i, |Sigma i j|) *
    (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|)
  set SC := ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then T3 i j k else 0
  set SD := (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 4 else 0
  have sQ1 := mul_le_mul_of_nonneg_left hquad1 hcQ
  have sQ2 := mul_le_mul_of_nonneg_left hquad2 hcQ
  have sQ3 := mul_le_mul_of_nonneg_left hquad3 hcQ
  have sC1 := mul_le_mul_of_nonneg_left hcross1 hcC
  have sC2 := mul_le_mul_of_nonneg_left hcross2 hcC
  have sC3 := mul_le_mul_of_nonneg_left hcross3 hcC
  have sC4 := mul_le_mul_of_nonneg_left hcross4 hcC
  have sC5 := mul_le_mul_of_nonneg_left hcross5 hcC
  have sC6 := mul_le_mul_of_nonneg_left hcross6 hcC
  have sR4 := mul_le_mul_of_nonneg_left hrem4 hcR
  have hA_nn : 0 ≤ SA := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ SB := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hC_nn : 0 ≤ SC := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      dsimp [T3]; split_ifs <;> positivity
  have hD_nn : 0 ≤ SD := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hn1 : 0 ≤ 3 * dCoef2Bound * dCoef1Bound ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) dCoef2Bound_nonneg) (sq_nonneg _)
  have hn2 : 0 ≤ 3 * dCoef3Bound * dCoef2Bound * dCoef1Bound :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) dCoef3Bound_nonneg) dCoef2Bound_nonneg)
      dCoef1Bound_nonneg
  have hn3 : 0 ≤ dCoef2Bound ^ 3 := pow_nonneg dCoef2Bound_nonneg 3
  have hn4 : 0 ≤ 6 * cumulantExpandConst := by linarith [cumulantExpandConst_pos]
  have hq_le : 3 * cQ ≤ lem5Const := by rw [lem5Const_def]; dsimp [cQ]; linarith
  have hc_le : 6 * cC ≤ lem5Const := by rw [lem5Const_def]; dsimp [cC]; linarith
  have h2_le : dCoef2Bound ^ 3 ≤ lem5Const := by rw [lem5Const_def]; linarith
  have hr_le : 6 * cumulantExpandConst ≤ lem5Const := by rw [lem5Const_def]; linarith
  have t1 := mul_le_mul_of_nonneg_right hq_le hA_nn
  have t2 := mul_le_mul_of_nonneg_right hc_le hB_nn
  have t3 := mul_le_mul_of_nonneg_right h2_le hC_nn
  have t4 := mul_le_mul_of_nonneg_right hr_le hD_nn
  linarith

/-- **Lemma 4** (`\label{lem-5}` of `Supp.tex:562-570`): third-order cumulant sum bound over all
distinct triples in `Fin p`. -/
theorem lem5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
        if Distinct3 i j k then |cumul3 P t Z i j k| else 0) ≤
      lem5Const *
        ((∑ i : Fin p, (∑ j ∈ (H1 μ).erase i, |Sigma i j|) ^ 2) +
          (∑ i ∈ H1 μ, (∑ j ∈ Finset.univ.erase i, |Sigma i j|) *
            (∑ k ∈ (H1 μ).erase i, |Sigma i k|)) +
          (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
            if Distinct3 i j k then |Sigma i j * Sigma i k * Sigma j k| else 0) +
          (p : ℝ) * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0) := by
  simpa [Finset.univ_inter] using lem5_subset hZ hSigma hdiag ht Finset.univ

end Lemma5

end Papers.arxiv_2207_00926

end
