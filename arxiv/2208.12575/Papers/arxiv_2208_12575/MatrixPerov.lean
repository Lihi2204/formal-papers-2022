module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Mujahid Abbas, Sergei
   Silvestrov, "Perov type T-contractive Mappings on Cone b-Metric Spaces with Generalized
   c-Distance", arXiv:2208.12575 (v1), https://arxiv.org/abs/2208.12575. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Nonnegative Matrix Convergence Equivalences and Perov's Fixed-Point Theorem

This module formalizes the foundational matrix-analysis equivalences for entrywise nonnegative real
matrices converging to zero and Perov's fixed-point theorem on generalized metric spaces valued in
$\mathbb{R}^n$:

1. **Nonnegative matrix convergence equivalences**: for an entrywise nonnegative matrix
   $A \in M_n(\mathbb{R})$, equivalence of $A^k \to 0$ as $k \to \infty$, all complex spectrum
   elements having modulus strictly less than $1$, invertibility of $I_n - A$ with Neumann series
   $(I_n - A)^{-1} = \sum_{k=0}^{\infty} A^k$, and invertibility of $I_n - A$ with entrywise
   nonnegative inverse, together with the characteristic-polynomial root equivalence.
2. **Perov's fixed-point theorem**: generalized metric spaces `IsGeneralizedMetric` and completeness
   `IsCompleteGeneralizedMetric`, equivalence with Huang–Zhang cone-metric completeness over the
   standard nonnegative orthant $\{v \in \mathbb{R}^n : \forall i,\; 0 \le v_i\}$ for $n \ge 1$,
   existence and uniqueness of fixed points for Perov contractions $d(f u, f v) \le A \, d(u, v)$,
   convergence of all Picard orbits, a priori Neumann error bounds, and perturbation estimates for
   approximating maps $g$.

## Main declarations

- `Papers.arxiv_2208_12575.matrix_convergence_tfae`
- `Papers.arxiv_2208_12575.spectrum_map_ofReal_eq_isRoot_charpoly`
- `Papers.arxiv_2208_12575.matrix_tendsto_zero_iff_forall_charpoly_root_norm_lt_one`
- `Papers.arxiv_2208_12575.IsGeneralizedMetric`
- `Papers.arxiv_2208_12575.IsCompleteGeneralizedMetric`
- `Papers.arxiv_2208_12575.isCompleteGeneralizedMetric_iff_coneComplete`
- `Papers.arxiv_2208_12575.perov_fixed_point`

## Source correspondence

- `main.tex` (`arXiv:2208.12575v1`):
  - Theorem 2.7 (`\label{1.7}`): `Papers.arxiv_2208_12575.matrix_convergence_tfae`,
    `Papers.arxiv_2208_12575.spectrum_map_ofReal_eq_isRoot_charpoly`,
    `Papers.arxiv_2208_12575.matrix_tendsto_zero_iff_forall_charpoly_root_norm_lt_one`.
  - Theorem 2.8 (`\label{1.8}`): `Papers.arxiv_2208_12575.IsGeneralizedMetric`,
    `Papers.arxiv_2208_12575.IsCompleteGeneralizedMetric`,
    `Papers.arxiv_2208_12575.isCompleteGeneralizedMetric_iff_coneComplete`,
    `Papers.arxiv_2208_12575.perov_fixed_point`.
-/

@[expose] public section

open Filter Metric Set PaperLib
open scoped Topology NNReal ENNReal Matrix

namespace Papers.arxiv_2208_12575

/-! ### Nonnegative Matrix Convergence Equivalences -/

section MatrixConvergence

private lemma pow_entry_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : Fin n) : 0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hA l j)

private lemma mul_entry_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : Fin n) :
    0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA i l) (hB l j)

private lemma geom_sum_mul_one_sub {R : Type*} [Ring R] (a : R) (N : ℕ) :
    (∑ k ∈ Finset.range N, a ^ k) * (1 - a) = 1 - a ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (a : R) (N : ℕ) :
    (1 - a) * (∑ k ∈ Finset.range N, a ^ k) = 1 - a ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private lemma mat_sum_apply {α : Type*} {n : ℕ} (s : Finset α)
    (f : α → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]

private lemma summable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) : Summable (fun k ↦ ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma map_ofReal_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    rw [pow_zero, pow_zero, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    simp [Matrix.mul_apply]

private lemma matrix_tendsto_iff {α : Type*} {l : Filter α} {n : ℕ}
    {M : α → Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin n) ℝ} :
    Tendsto M l (𝓝 L) ↔
      ∀ i j : Fin n, Tendsto (fun k : α ↦ M k i j) l (𝓝 (L i j)) := by
  change Tendsto (fun k ↦ Matrix.of.symm (M k)) l (𝓝 (Matrix.of.symm L)) ↔ _
  simp only [tendsto_pi_nhds]
  rfl

private lemma matrix_hasSum_iff {n : ℕ} {f : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} :
    HasSum f S ↔ ∀ i j : Fin n, HasSum (fun k : ℕ ↦ f k i j) (S i j) := by
  simp only [HasSum, matrix_tendsto_iff, mat_sum_apply]

private lemma matrix_summable_iff {n : ℕ} {f : ℕ → Matrix (Fin n) (Fin n) ℝ} :
    Summable f ↔ ∀ i j : Fin n, Summable (fun k : ℕ ↦ f k i j) := by
  constructor
  · rintro ⟨S, hS⟩ i j
    exact ⟨S i j, matrix_hasSum_iff.mp hS i j⟩
  · intro h
    refine ⟨Matrix.of (fun i j ↦ ∑' k : ℕ, f k i j), matrix_hasSum_iff.mpr fun i j ↦ ?_⟩
    exact (h i j).hasSum

private lemma matrix_tsum_apply {n : ℕ} {f : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (h : Summable f) (i j : Fin n) :
    (∑' k : ℕ, f k) i j = ∑' k : ℕ, f k i j :=
  (matrix_hasSum_iff.mp h.hasSum i j).tsum_eq.symm

private lemma spectrum_lt_one_of_tendsto_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h1 : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)) :
    ∀ μ : ℂ, μ ∈ spectrum ℂ (A.map Complex.ofReal) → ‖μ‖ < 1 := by
  intro μ hμ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : spectrum ℂ (A.map Complex.ofReal) = ∅ := spectrum.of_subsingleton _
    rw [hempty] at hμ
    exact False.elim hμ
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
    let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
    have hentry : ∀ i j : Fin n, Tendsto (fun k : ℕ ↦ ‖(A ^ k) i j‖) atTop (𝓝 0) := by
      intro i j
      simpa using (matrix_tendsto_iff.mp h1 i j).norm
    have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ i : Fin n, ∑ j : Fin n, ‖(A ^ k) i j‖)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦ hentry i j
    have hnorm_tend : Tendsto (fun k : ℕ ↦ ‖A ^ k‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ norm_nonneg (A ^ k)) (fun k ↦ ?_) hsum_lim
      have hnn : ‖A ^ k‖₊ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(A ^ k) i j‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact Finset.sup_le fun i _ ↦
          Finset.single_le_sum (f := fun l : Fin n ↦ ∑ j : Fin n, ‖(A ^ k) l j‖₊)
            (fun _ _ ↦ by positivity) (Finset.mem_univ i)
      have hreal : (‖A ^ k‖₊ : ℝ) ≤ (∑ i : Fin n, ∑ j : Fin n, ‖(A ^ k) i j‖₊ : ℝ≥0) :=
        NNReal.coe_le_coe.mpr hnn
      simpa only [coe_nnNorm, NNReal.coe_sum] using hreal
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_tend 1 zero_lt_one
    let k : ℕ := max N 1
    have hk_ne : k ≠ 0 := by omega
    have hk_norm : ‖A ^ k‖ < 1 := by
      simpa only [dist_zero_right, Real.norm_of_nonneg (norm_nonneg (A ^ k))] using
        hN k (le_max_left N 1)
    have hrA : gelfandRadius A < 1 :=
      (gelfandRadius_le_norm_pow A hk_ne).trans_lt
        (Real.rpow_lt_one (norm_nonneg _) hk_norm (by positivity))
    have hrad_eq : gelfandRadius (A.map Complex.ofReal) = gelfandRadius A := by
      refine gelfandRadius_eq_of_norm_pow_eq fun m ↦ ?_
      rw [map_ofReal_pow]
      simp only [Matrix.linfty_opNorm_def, Matrix.map_apply]
      congr 1
      refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact Subtype.ext (Complex.norm_real _)
    have hrC : gelfandRadius (A.map Complex.ofReal) < 1 := hrad_eq ▸ hrA
    have hspec_rad : spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
      rw [spectrum.spectralRadius_eq_gelfandRadius]
      exact ENNReal.ofReal_lt_one.mpr hrC
    have hμ_le : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (A.map Complex.ofReal)) ↦ (‖z‖₊ : ℝ≥0∞))
        μ hμ
    exact_mod_cast hμ_le.trans_lt hspec_rad

private lemma summable_pow_of_spectrum_lt_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h2 : ∀ μ : ℂ, μ ∈ spectrum ℂ (A.map Complex.ofReal) → ‖μ‖ < 1) :
    Summable (fun k : ℕ ↦ A ^ k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact matrix_summable_iff.mpr fun i ↦ Fin.elim0 i
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
    let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
    have hspec_lt : spectralRadius ℂ (A.map Complex.ofReal) < (1 : ℝ≥0) :=
      spectrum.spectralRadius_lt_of_forall_lt (A.map Complex.ofReal) (r := 1) fun μ hμ ↦
        h2 μ hμ
    have hrC : gelfandRadius (A.map Complex.ofReal) < 1 := by
      rw [spectrum.spectralRadius_eq_gelfandRadius] at hspec_lt
      exact ENNReal.ofReal_lt_one.mp (by simpa using hspec_lt)
    have hrad_eq : gelfandRadius (A.map Complex.ofReal) = gelfandRadius A := by
      refine gelfandRadius_eq_of_norm_pow_eq fun m ↦ ?_
      rw [map_ofReal_pow]
      simp only [Matrix.linfty_opNorm_def, Matrix.map_apply]
      congr 1
      refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact Subtype.ext (Complex.norm_real _)
    have hrA : gelfandRadius A < 1 := hrad_eq ▸ hrC
    let r : ℝ := (gelfandRadius A + 1) / 2
    have hr_nonneg : 0 ≤ r := by positivity [gelfandRadius_nonneg A]
    have hAr : gelfandRadius A < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    obtain ⟨C, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hAr
    refine matrix_summable_iff.mpr fun i j ↦ ?_
    exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr_nonneg hr1).mul_left C)
      fun k ↦ (Matrix.norm_apply_le_linfty_opNorm (A ^ k) i j).trans (hbound k)

private lemma isUnit_and_inv_eq_tsum_of_summable_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsum : Summable (fun k : ℕ ↦ A ^ k)) :
    IsUnit (1 - A) ∧ Ring.inverse (1 - A) = ∑' k : ℕ, A ^ k := by
  let S : Matrix (Fin n) (Fin n) ℝ := ∑' k : ℕ, A ^ k
  have hlim_S : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A ^ k) atTop (𝓝 S) :=
    hsum.hasSum.tendsto_sum_nat
  have hlim_pow : Tendsto (fun N : ℕ ↦ A ^ N) atTop (𝓝 0) :=
    matrix_tendsto_iff.mpr fun i j ↦ (matrix_summable_iff.mp hsum i j).tendsto_atTop_zero
  have hleft : (1 - A) * S = 1 := by
    ext i j
    have h1 : Tendsto (fun N : ℕ ↦ ((1 - A) * ∑ k ∈ Finset.range N, A ^ k) i j)
        atTop (𝓝 (((1 - A) * S) i j)) := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum Finset.univ fun l _ ↦
        tendsto_const_nhds.mul (matrix_tendsto_iff.mp hlim_S l j)
    have h2 : Tendsto (fun N : ℕ ↦ ((1 - A) * ∑ k ∈ Finset.range N, A ^ k) i j)
        atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
      simp_rw [one_sub_mul_geom_sum A, Matrix.sub_apply]
      simpa using tendsto_const_nhds.sub (matrix_tendsto_iff.mp hlim_pow i j)
    exact tendsto_nhds_unique h1 h2
  have hright : S * (1 - A) = 1 := by
    ext i j
    have h1 : Tendsto (fun N : ℕ ↦ ((∑ k ∈ Finset.range N, A ^ k) * (1 - A)) i j)
        atTop (𝓝 ((S * (1 - A)) i j)) := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum Finset.univ fun l _ ↦
        (matrix_tendsto_iff.mp hlim_S i l).mul tendsto_const_nhds
    have h2 : Tendsto (fun N : ℕ ↦ ((∑ k ∈ Finset.range N, A ^ k) * (1 - A)) i j)
        atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
      simp_rw [geom_sum_mul_one_sub A, Matrix.sub_apply]
      simpa using tendsto_const_nhds.sub (matrix_tendsto_iff.mp hlim_pow i j)
    exact tendsto_nhds_unique h1 h2
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨1 - A, S, hleft, hright⟩
  exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩

private lemma geom_sum_eq_inv_sub_pow_mul_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hunit : IsUnit (1 - A)) (N : ℕ) :
    ∑ k ∈ Finset.range N, A ^ k = Ring.inverse (1 - A) - A ^ N * Ring.inverse (1 - A) := by
  obtain ⟨u, hu⟩ := hunit
  let B : Matrix (Fin n) (Fin n) ℝ := Ring.inverse (1 - A)
  have hmul : (1 - A) * B = 1 := by
    dsimp only [B]
    rw [← hu, Ring.inverse_unit u, Units.mul_inv]
  calc
    ∑ k ∈ Finset.range N, A ^ k
        = (∑ k ∈ Finset.range N, A ^ k) * 1 := (mul_one _).symm
    _ = (∑ k ∈ Finset.range N, A ^ k) * ((1 - A) * B) := by rw [hmul]
    _ = ((∑ k ∈ Finset.range N, A ^ k) * (1 - A)) * B := (mul_assoc _ _ _).symm
    _ = (1 - A ^ N) * B := by rw [geom_sum_mul_one_sub]
    _ = B - A ^ N * B := by rw [sub_mul, one_mul]

/-- For an entrywise nonnegative real matrix $A \in M_n(\mathbb{R})$, the following four
conditions are equivalent:
1. $A^k \to 0$ as $k \to \infty$;
2. every element $\mu \in \sigma_{\mathbb{C}}(A)$ satisfies $\|\mu\| < 1$;
3. $I_n - A$ is a unit and $(I_n - A)^{-1} = \sum_{k=0}^{\infty} A^k$;
4. $I_n - A$ is a unit and $(I_n - A)^{-1}$ is entrywise nonnegative. -/
theorem matrix_convergence_tfae {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) :
    List.TFAE [
      Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0),
      ∀ μ : ℂ, μ ∈ spectrum ℂ (A.map Complex.ofReal) → ‖μ‖ < 1,
      IsUnit (1 - A) ∧ Ring.inverse (1 - A) = ∑' k : ℕ, A ^ k,
      IsUnit (1 - A) ∧ ∀ i j, 0 ≤ Ring.inverse (1 - A) i j
    ] := by
  tfae_have 1 → 2 := spectrum_lt_one_of_tendsto_zero A
  tfae_have 2 → 3 := fun h2 ↦
    isUnit_and_inv_eq_tsum_of_summable_pow A (summable_pow_of_spectrum_lt_one A h2)
  tfae_have 3 → 4 := by
    rintro ⟨hunit, hinv⟩
    refine ⟨hunit, fun i j ↦ ?_⟩
    rw [hinv]
    by_cases hsum : Summable (fun k : ℕ ↦ A ^ k)
    · rw [matrix_tsum_apply hsum i j]
      exact tsum_nonneg fun k ↦ pow_entry_nonneg hA k i j
    · rw [tsum_eq_zero_of_not_summable hsum]
      simp
  tfae_have 4 → 1 := by
    rintro ⟨hunit, hinv_nonneg⟩
    rw [matrix_tendsto_iff]
    intro i j
    have hle : ∀ N : ℕ, ∑ k ∈ Finset.range N, (A ^ k) i j ≤ Ring.inverse (1 - A) i j := by
      intro N
      rw [← mat_sum_apply, geom_sum_eq_inv_sub_pow_mul_inv A hunit N, Matrix.sub_apply]
      exact sub_le_self (Ring.inverse (1 - A) i j)
        (mul_entry_nonneg (pow_entry_nonneg hA N) hinv_nonneg i j)
    have hsum_ij : Summable (fun k : ℕ ↦ (A ^ k) i j) :=
      summable_of_sum_range_le (fun k ↦ pow_entry_nonneg hA k i j) hle
    exact hsum_ij.tendsto_atTop_zero
  tfae_finish

/-- A complex number $\mu \in \mathbb{C}$ lies in the spectrum of `A.map Complex.ofReal` if and
only if $\mu$ is a root of the characteristic polynomial of `A.map Complex.ofReal`. -/
theorem spectrum_map_ofReal_eq_isRoot_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (A.map Complex.ofReal) ↔ (A.map Complex.ofReal).charpoly.IsRoot μ :=
  Matrix.mem_spectrum_iff_isRoot_charpoly

/-- An entrywise nonnegative real matrix $A \in M_n(\mathbb{R})$ satisfies $A^k \to 0$ as
$k \to \infty$ if and only if every root $\mu \in \mathbb{C}$ of the characteristic polynomial of
`A.map Complex.ofReal` satisfies $\|\mu\| < 1$. -/
theorem matrix_tendsto_zero_iff_forall_charpoly_root_norm_lt_one {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) ↔
      ∀ μ : ℂ, (A.map Complex.ofReal).charpoly.IsRoot μ → ‖μ‖ < 1 := by
  have h12 := (matrix_convergence_tfae A hA).out 1 2
  rw [h12]
  simp only [spectrum_map_ofReal_eq_isRoot_charpoly]

end MatrixConvergence

/-! ### Perov's Fixed-Point Theorem -/

section PerovFixedPoint

/-- A mapping $d : X \times X \to \mathbb{R}^n$ is a *generalized metric* (Perov metric) if for
all $x, y, z \in X$ and $i \in \mathrm{Fin}\,n$:
1. $0 \le d(x, y)_i$;
2. $d(x, y) = 0 \iff x = y$;
3. $d(x, y) = d(y, x)$;
4. $d(x, z)_i \le d(x, y)_i + d(y, z)_i$. -/
def IsGeneralizedMetric {X : Type*} {n : ℕ} (d : X → X → (Fin n → ℝ)) : Prop :=
  (∀ x y i, 0 ≤ d x y i) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z i, d x z i ≤ d x y i + d y z i

/-- Definitional unfolding of `Papers.arxiv_2208_12575.IsGeneralizedMetric`. -/
lemma isGeneralizedMetric_def {X : Type*} {n : ℕ} (d : X → X → (Fin n → ℝ)) :
    IsGeneralizedMetric d =
      ((∀ x y i, 0 ≤ d x y i) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z i, d x z i ≤ d x y i + d y z i) := rfl

/-- Unfolding characterization of `Papers.arxiv_2208_12575.IsGeneralizedMetric`. -/
@[simp, grind =]
lemma isGeneralizedMetric_iff {X : Type*} {n : ℕ} {d : X → X → (Fin n → ℝ)} :
    IsGeneralizedMetric d ↔
      (∀ x y i, 0 ≤ d x y i) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z i, d x z i ≤ d x y i + d y z i := Iff.rfl

/-- A generalized metric space $(X, d)$ valued in $\mathbb{R}^n$ is *complete* if every Cauchy
sequence $(u_k)$ in $X$ converges to some $x \in X$ in the sense that $d(u_k, x) \to 0$. -/
def IsCompleteGeneralizedMetric {X : Type*} {n : ℕ} (d : X → X → (Fin n → ℝ)) : Prop :=
  ∀ u : ℕ → X,
    (∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, ∀ i, d (u p) (u q) i < ε) →
    ∃ x : X, Tendsto (fun k : ℕ ↦ d (u k) x) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2208_12575.IsCompleteGeneralizedMetric`. -/
lemma isCompleteGeneralizedMetric_def {X : Type*} {n : ℕ} (d : X → X → (Fin n → ℝ)) :
    IsCompleteGeneralizedMetric d =
      (∀ u : ℕ → X,
        (∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, ∀ i, d (u p) (u q) i < ε) →
        ∃ x : X, Tendsto (fun k : ℕ ↦ d (u k) x) atTop (𝓝 0)) := rfl

/-- Unfolding characterization of `Papers.arxiv_2208_12575.IsCompleteGeneralizedMetric`. -/
@[simp, grind =]
lemma isCompleteGeneralizedMetric_iff {X : Type*} {n : ℕ} {d : X → X → (Fin n → ℝ)} :
    IsCompleteGeneralizedMetric d ↔
      ∀ u : ℕ → X,
        (∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, ∀ i, d (u p) (u q) i < ε) →
        ∃ x : X, Tendsto (fun k : ℕ ↦ d (u k) x) atTop (𝓝 0) := Iff.rfl

/-- Every generalized metric $d : X \times X \to \mathbb{R}^n$ induces a Huang–Zhang cone metric
over the nonnegative orthant $\{v \in \mathbb{R}^n : \forall i,\; 0 \le v_i\}$. -/
theorem IsGeneralizedMetric.isConeMetric {X : Type*} {n : ℕ} {d : X → X → (Fin n → ℝ)}
    (hd : IsGeneralizedMetric d) :
    ConeMetric.IsConeMetric {v : Fin n → ℝ | ∀ i, 0 ≤ v i} d := by
  refine ⟨fun x y ↦ ?_, hd.2.1, hd.2.2.1, fun x y z ↦ ?_⟩
  · simp only [ConeMetric.coneLe_iff, sub_zero, Set.mem_ofPred_eq]
    exact hd.1 x y
  · simp only [ConeMetric.coneLe_iff, Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, sub_nonneg]
    exact hd.2.2.2 x z y

private lemma interior_nonneg_pi_eq (n : ℕ) :
    interior {v : Fin n → ℝ | ∀ i, 0 ≤ v i} = {v : Fin n → ℝ | ∀ i, 0 < v i} := by
  have hpi : {v : Fin n → ℝ | ∀ i, 0 ≤ v i} = Set.univ.pi (fun _ : Fin n ↦ Set.Ici (0 : ℝ)) := by
    ext v
    simp [Pi.le_def]
  rw [hpi, interior_pi_set Set.finite_univ]
  ext v
  simp

private lemma coneLl_nonneg_pi_iff {n : ℕ} {a b : Fin n → ℝ} :
    ConeMetric.coneLl {v : Fin n → ℝ | ∀ i, 0 ≤ v i} a b ↔ ∀ i, a i < b i := by
  rw [ConeMetric.coneLl_iff, interior_nonneg_pi_eq, Set.mem_ofPred_eq]
  simp only [Pi.sub_apply, sub_pos]

/-- For $n \ge 1$ (`[NeZero n]`), a generalized metric space $(X, d)$ valued in $\mathbb{R}^n$ is
complete if and only if $(X, d)$ is complete as a cone metric space over the standard nonnegative
orthant $\{v \in \mathbb{R}^n : \forall i,\; 0 \le v_i\}$. -/
theorem isCompleteGeneralizedMetric_iff_coneComplete {X : Type*} {n : ℕ} [NeZero n]
    {d : X → X → (Fin n → ℝ)} (hd : IsGeneralizedMetric d) :
    IsCompleteGeneralizedMetric d ↔
      ConeMetric.IsComplete {v : Fin n → ℝ | ∀ i, 0 ≤ v i} d := by
  let P : Set (Fin n → ℝ) := {v | ∀ i, 0 ≤ v i}
  have hcauchy_iff : ∀ u : ℕ → X,
      (∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, ∀ i, d (u p) (u q) i < ε) ↔
        ConeMetric.IsCauchySeq P d u := by
    intro u
    constructor
    · intro hu c hc
      rw [coneLl_nonneg_pi_iff] at hc
      let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty c
      have hε : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hc i
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun p hp q hq ↦ coneLl_nonneg_pi_iff.mpr fun i ↦ ?_⟩
      exact (hN p hp q hq i).trans_le (Finset.inf'_le c (Finset.mem_univ i))
    · intro hu ε hε
      have hc : ConeMetric.coneLl P 0 (fun _ : Fin n ↦ ε) :=
        coneLl_nonneg_pi_iff.mpr fun _ ↦ hε
      obtain ⟨N, hN⟩ := hu (fun _ : Fin n ↦ ε) hc
      exact ⟨N, fun p hp q hq i ↦ coneLl_nonneg_pi_iff.mp (hN p hp q hq) i⟩
  have hconv_iff : ∀ (u : ℕ → X) (x : X),
      Tendsto (fun k : ℕ ↦ d (u k) x) atTop (𝓝 0) ↔ ConeMetric.ConvergesTo P d u x := by
    intro u x
    rw [show (0 : Fin n → ℝ) = fun _ ↦ 0 from rfl, tendsto_pi_nhds, ConeMetric.convergesTo_iff_ge]
    constructor
    · intro hu c hc
      rw [coneLl_nonneg_pi_iff] at hc
      have hex : ∀ i : Fin n, ∃ N : ℕ, ∀ k ≥ N, d (u k) x i < c i := by
        intro i
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hu i) (c i) (hc i)
        refine ⟨N, fun k hk ↦ ?_⟩
        have hdist : |d (u k) x i| < c i := by
          simpa only [dist_zero_right, Real.norm_eq_abs] using hN k hk
        exact (abs_lt.mp hdist).2
      choose N hN using hex
      refine ⟨Finset.univ.sup N, fun k hk ↦ coneLl_nonneg_pi_iff.mpr fun i ↦ ?_⟩
      exact hN i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)
    · intro hu i
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hc : ConeMetric.coneLl P 0 (fun _ : Fin n ↦ ε) :=
        coneLl_nonneg_pi_iff.mpr fun _ ↦ hε
      obtain ⟨N, hN⟩ := hu (fun _ : Fin n ↦ ε) hc
      refine ⟨N, fun k hk ↦ ?_⟩
      have hlt : d (u k) x i < ε := coneLl_nonneg_pi_iff.mp (hN k hk) i
      rw [dist_zero_right, Real.norm_of_nonneg (hd.1 (u k) x i)]
      exact hlt
  simp only [isCompleteGeneralizedMetric_iff, ConeMetric.isComplete_iff]
  exact forall_congr' fun u ↦ imp_congr (hcauchy_iff u) (exists_congr fun x ↦ hconv_iff u x)

private lemma mulVec_mono_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {u v : Fin n → ℝ} (huv : ∀ j, u j ≤ v j) (i : Fin n) :
    (M *ᵥ u) i ≤ (M *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hM i j)

private lemma dist_triangle_range {X : Type*} {n : ℕ} {d : X → X → (Fin n → ℝ)}
    (hd : IsGeneralizedMetric d) (x : ℕ → X) (k m : ℕ) (i : Fin n) :
    d (x k) (x (k + m)) i ≤ ∑ r ∈ Finset.range m, d (x (k + r)) (x (k + r + 1)) i := by
  induction m with
  | zero =>
    have hself : d (x k) (x k) = 0 := (hd.2.1 (x k) (x k)).mpr rfl
    simp [hself]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (hd.2.2.2 (x k) (x (k + m)) (x (k + m + 1)) i).trans (add_le_add ih le_rfl)

private lemma dist_iterate_le_pow {X : Type*} {n : ℕ} {d : X → X → (Fin n → ℝ)}
    {f : X → X} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hf : ∀ u v i, d (f u) (f v) i ≤ (A *ᵥ d u v) i)
    (u v : X) (k : ℕ) (i : Fin n) :
    d ((f^[k]) u) ((f^[k]) v) i ≤ ((A ^ k) *ᵥ d u v) i := by
  induction k generalizing i with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ',
      ← Matrix.mulVec_mulVec]
    exact (hf _ _ i).trans (mulVec_mono_nonneg hA ih i)

private lemma dist_iterate_succ_le_pow {X : Type*} {n : ℕ} {d : X → X → (Fin n → ℝ)}
    {f : X → X} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hf : ∀ u v i, d (f u) (f v) i ≤ (A *ᵥ d u v) i)
    (u₀ : X) (k : ℕ) (i : Fin n) :
    d ((f^[k]) u₀) ((f^[k + 1]) u₀) i ≤ ((A ^ k) *ᵥ d u₀ (f u₀)) i :=
  dist_iterate_le_pow hA hf u₀ (f u₀) k i

private lemma tendsto_dist_const_right {X : Type*} {n : ℕ} {d : X → X → (Fin n → ℝ)}
    (hd : IsGeneralizedMetric d) {y : ℕ → X} {uStar : X}
    (hy : Tendsto (fun m : ℕ ↦ d (y m) uStar) atTop (𝓝 0)) (z : X) (i : Fin n) :
    Tendsto (fun m : ℕ ↦ d z (y m) i) atTop (𝓝 (d z uStar i)) := by
  have hyi : Tendsto (fun m : ℕ ↦ d (y m) uStar i) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply] using tendsto_pi_nhds.mp hy i
  rw [Metric.tendsto_atTop] at hyi ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hyi ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  have h1 : d z (y m) i - d z uStar i ≤ d (y m) uStar i := by
    have htri := hd.2.2.2 z uStar (y m) i
    rw [hd.2.2.1 uStar (y m)] at htri
    linarith
  have h2 : -(d (y m) uStar i) ≤ d z (y m) i - d z uStar i := by
    have htri := hd.2.2.2 z (y m) uStar i
    linarith
  have habs : |d z (y m) i - d z uStar i| ≤ d (y m) uStar i := abs_le.mpr ⟨h2, h1⟩
  have hnorm : d (y m) uStar i < ε := by
    simpa only [dist_zero_right, Real.norm_of_nonneg (hd.1 (y m) uStar i)] using hN m hm
  rw [Real.dist_eq]
  exact habs.trans_lt hnorm

private lemma picard_cauchy_of_summable_pow {X : Type*} {n : ℕ} {d : X → X → (Fin n → ℝ)}
    (hd : IsGeneralizedMetric d) {f : X → X} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hsum_entry : ∀ i j : Fin n, Summable (fun k : ℕ ↦ (A ^ k) i j))
    (hf : ∀ u v i, d (f u) (f v) i ≤ (A *ᵥ d u v) i) (u₀ : X) :
    ∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, ∀ i, d ((f^[p]) u₀) ((f^[q]) u₀) i < ε := by
  intro ε hε
  let w : ℕ → Fin n → ℝ := fun k ↦ (A ^ k) *ᵥ d u₀ (f u₀)
  have hw_sum : ∀ i : Fin n, Summable (fun k : ℕ ↦ w k i) := by
    intro i
    simp only [w, Matrix.mulVec, dotProduct]
    exact summable_finset_sum' Finset.univ (fun j k ↦ (A ^ k) i j * d u₀ (f u₀) j)
      fun j _ ↦ (hsum_entry i j).mul_right _
  have hle_partial : ∀ p q : ℕ, p ≤ q → ∀ i : Fin n,
      d ((f^[p]) u₀) ((f^[q]) u₀) i ≤
        (∑ k ∈ Finset.range q, w k i) - ∑ k ∈ Finset.range p, w k i := by
    intro p q hpq i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have htri := dist_triangle_range hd (fun k ↦ (f^[k]) u₀) p m i
    have hstep : ∑ r ∈ Finset.range m, d ((f^[p + r]) u₀) ((f^[p + r + 1]) u₀) i ≤
        ∑ r ∈ Finset.range m, w (p + r) i :=
      Finset.sum_le_sum fun r _ ↦ dist_iterate_succ_le_pow hA_nonneg hf u₀ (p + r) i
    have hsum_split :
        (∑ k ∈ Finset.range (p + m), w k i) - ∑ k ∈ Finset.range p, w k i =
          ∑ r ∈ Finset.range m, w (p + r) i := by
      rw [Finset.sum_range_add, add_sub_cancel_left]
    exact htri.trans (hstep.trans_eq hsum_split.symm)
  have hex : ∀ i : Fin n, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N,
      |(∑ k ∈ Finset.range q, w k i) - ∑ k ∈ Finset.range p, w k i| < ε := by
    intro i
    have hcauchy : CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, w k i) :=
      (hw_sum i).hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    simpa only [Real.dist_eq] using hN q hq p hp
  choose N hN using hex
  refine ⟨Finset.univ.sup N, fun p hp q hq i ↦ ?_⟩
  have hp' : N i ≤ p := (Finset.le_sup (Finset.mem_univ i)).trans hp
  have hq' : N i ≤ q := (Finset.le_sup (Finset.mem_univ i)).trans hq
  rcases le_total p q with hpq | hqp
  · exact (hle_partial p q hpq i).trans_lt ((le_abs_self _).trans_lt (hN i p hp' q hq'))
  · rw [hd.2.2.1]
    exact (hle_partial q p hqp i).trans_lt ((le_abs_self _).trans_lt (hN i q hq' p hp'))

private lemma dist_iterate_le_pow_mul_inv {X : Type*} {n : ℕ} {d : X → X → (Fin n → ℝ)}
    (hd : IsGeneralizedMetric d) {f : X → X} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hsum_entry : ∀ i j : Fin n, Summable (fun k : ℕ ↦ (A ^ k) i j))
    (hB_entry : ∀ i j : Fin n, Ring.inverse (1 - A) i j = ∑' k : ℕ, (A ^ k) i j)
    (hf : ∀ u v i, d (f u) (f v) i ≤ (A *ᵥ d u v) i)
    (u₀ : X) {uStar : X} (horbit : Tendsto (fun k : ℕ ↦ d ((f^[k]) u₀) uStar) atTop (𝓝 0))
    (k : ℕ) (i : Fin n) :
    d ((f^[k]) u₀) uStar i ≤ ((A ^ k) *ᵥ (Ring.inverse (1 - A) *ᵥ d u₀ (f u₀))) i := by
  have hbound : ∀ m : ℕ, d ((f^[k]) u₀) ((f^[k + m]) u₀) i ≤
      ((A ^ k) *ᵥ ((∑ r ∈ Finset.range m, A ^ r) *ᵥ d u₀ (f u₀))) i := by
    intro m
    have htri := dist_triangle_range hd (fun t ↦ (f^[t]) u₀) k m i
    have hstep : ∑ r ∈ Finset.range m, d ((f^[k + r]) u₀) ((f^[k + r + 1]) u₀) i ≤
        ∑ r ∈ Finset.range m, ((A ^ (k + r)) *ᵥ d u₀ (f u₀)) i :=
      Finset.sum_le_sum fun r _ ↦ dist_iterate_succ_le_pow hA_nonneg hf u₀ (k + r) i
    have hsum_eq : ∑ r ∈ Finset.range m, ((A ^ (k + r)) *ᵥ d u₀ (f u₀)) i =
        ((A ^ k) *ᵥ ((∑ r ∈ Finset.range m, A ^ r) *ᵥ d u₀ (f u₀))) i := by
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [mat_sum_apply, pow_add, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        ← mul_assoc]
      rw [Finset.sum_comm]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
    exact htri.trans (hstep.trans_eq hsum_eq)
  have hlim_lhs : Tendsto (fun m : ℕ ↦ d ((f^[k]) u₀) ((f^[k + m]) u₀) i)
      atTop (𝓝 (d ((f^[k]) u₀) uStar i)) := by
    have horb_shift : Tendsto (fun m : ℕ ↦ d ((f^[k + m]) u₀) uStar) atTop (𝓝 0) := by
      have hcomp := horbit.comp (tendsto_add_atTop_nat k)
      simpa only [Function.comp_def, add_comm k] using hcomp
    exact tendsto_dist_const_right hd horb_shift ((f^[k]) u₀) i
  have hlim_rhs : Tendsto
      (fun m : ℕ ↦ ((A ^ k) *ᵥ ((∑ r ∈ Finset.range m, A ^ r) *ᵥ d u₀ (f u₀))) i)
      atTop (𝓝 (((A ^ k) *ᵥ (Ring.inverse (1 - A) *ᵥ d u₀ (f u₀))) i)) := by
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_finsetSum Finset.univ fun l _ ↦ tendsto_const_nhds.mul ?_
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    simp_rw [mat_sum_apply]
    rw [hB_entry l j]
    exact (hsum_entry l j).hasSum.tendsto_sum_nat.mul_const (d u₀ (f u₀) j)
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hbound)

private lemma dist_perturbed_iterate_le {X : Type*} {n : ℕ} {d : X → X → (Fin n → ℝ)}
    (hd : IsGeneralizedMetric d) {f g : X → X} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j) (hunit : IsUnit (1 - A))
    (hinv_nonneg : ∀ i j, 0 ≤ Ring.inverse (1 - A) i j)
    (hf : ∀ u v i, d (f u) (f v) i ≤ (A *ᵥ d u v) i)
    {a : Fin n → ℝ} (hg : ∀ u i, d (f u) (g u) i ≤ a i)
    (u₀ : X) {uStar : X} (hapriori : ∀ k i,
      d ((f^[k]) u₀) uStar i ≤ ((A ^ k) *ᵥ (Ring.inverse (1 - A) *ᵥ d u₀ (f u₀))) i)
    (k : ℕ) (i : Fin n) :
    d ((g^[k]) u₀) uStar i ≤
      (Ring.inverse (1 - A) *ᵥ a) i +
        ((A ^ k) *ᵥ (Ring.inverse (1 - A) *ᵥ d u₀ (f u₀))) i := by
  have ha_nonneg : ∀ j : Fin n, 0 ≤ a j :=
    fun j ↦ (hd.1 (f uStar) (g uStar) j).trans (hg uStar j)
  have hgf : ∀ m : ℕ, ∀ j : Fin n,
      d ((g^[m]) u₀) ((f^[m]) u₀) j ≤ ((∑ r ∈ Finset.range m, A ^ r) *ᵥ a) j := by
    intro m
    induction m with
    | zero =>
      intro j
      have hself : d u₀ u₀ = 0 := (hd.2.1 u₀ u₀).mpr rfl
      simp [hself]
    | succ m ih =>
      intro j
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have htri := hd.2.2.2 (g ((g^[m]) u₀)) (f ((g^[m]) u₀)) (f ((f^[m]) u₀)) j
      rw [hd.2.2.1 (g ((g^[m]) u₀)) (f ((g^[m]) u₀))] at htri
      have h1 : d (f ((g^[m]) u₀)) (g ((g^[m]) u₀)) j ≤ a j := hg ((g^[m]) u₀) j
      have h2 : d (f ((g^[m]) u₀)) (f ((f^[m]) u₀)) j ≤
          (A *ᵥ ((∑ r ∈ Finset.range m, A ^ r) *ᵥ a)) j :=
        (hf ((g^[m]) u₀) ((f^[m]) u₀) j).trans (mulVec_mono_nonneg hA_nonneg ih j)
      have hsum_step : a j + (A *ᵥ ((∑ r ∈ Finset.range m, A ^ r) *ᵥ a)) j =
          ((∑ r ∈ Finset.range (m + 1), A ^ r) *ᵥ a) j := by
        rw [Finset.sum_range_succ', add_comm (a j)]
        simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        have hone : (∑ x : Fin n, (A ^ 0) j x * a x) = a j := by
          simp [Matrix.one_apply]
        rw [hone]
        congr 1
        simp_rw [mat_sum_apply, pow_succ', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
          mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_comm]
      exact htri.trans ((add_le_add h1 h2).trans_eq hsum_step)
  have hsum_le_B : ((∑ r ∈ Finset.range k, A ^ r) *ᵥ a) i ≤ (Ring.inverse (1 - A) *ᵥ a) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (ha_nonneg j)
    rw [geom_sum_eq_inv_sub_pow_mul_inv A hunit k, Matrix.sub_apply]
    exact sub_le_self (Ring.inverse (1 - A) i j)
      (mul_entry_nonneg (pow_entry_nonneg hA_nonneg k) hinv_nonneg i j)
  exact (hd.2.2.2 ((g^[k]) u₀) ((f^[k]) u₀) uStar i).trans
    (add_le_add ((hgf k i).trans hsum_le_B) (hapriori k i))

/-- **Perov's fixed-point theorem**: let $(X, d)$ be a nonempty complete generalized metric space
valued in $\mathbb{R}^n$, and let $f : X \to X$ satisfy $d(f u, f v) \le A \, d(u, v)$ entrywise
for an entrywise nonnegative matrix $A \in M_n(\mathbb{R})$ with $A^k \to 0$. Then:
1. $f$ has a fixed point $u^{\ast} \in X$;
2. $u^{\ast}$ is the unique fixed point of $f$;
3. for every $u_0 \in X$, the Picard iterates $f^k(u_0)$ converge to $u^{\ast}$;
4. for every $u_0 \in X$ and $k \in \mathbb{N}$,
   $d(f^k(u_0), u^{\ast}) \le A^k (I_n - A)^{-1} d(u_0, f(u_0))$ entrywise;
5. if $g : X \to X$ and $a \in \mathbb{R}^n$ satisfy $d(f u, g u) \le a$ entrywise for all
   $u \in X$, then for every $u_0 \in X$ and $k \in \mathbb{N}$,
   $d(g^k(u_0), u^{\ast}) \le (I_n - A)^{-1} a + A^k (I_n - A)^{-1} d(u_0, f(u_0))$
   entrywise. -/
theorem perov_fixed_point {X : Type*} [Nonempty X] {n : ℕ} {d : X → X → (Fin n → ℝ)}
    (hd : IsGeneralizedMetric d) (hcomp : IsCompleteGeneralizedMetric d)
    {f : X → X} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hA_conv : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0))
    (hf : ∀ u v i, d (f u) (f v) i ≤ (A *ᵥ d u v) i) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ u₀ : X, Tendsto (fun k : ℕ ↦ d ((f^[k]) u₀) uStar) atTop (𝓝 0)) ∧
      (∀ u₀ : X, ∀ k : ℕ, ∀ i,
        d ((f^[k]) u₀) uStar i ≤ ((A ^ k) *ᵥ (Ring.inverse (1 - A) *ᵥ d u₀ (f u₀))) i) ∧
      (∀ (g : X → X) (a : Fin n → ℝ), (∀ u i, d (f u) (g u) i ≤ a i) →
        ∀ u₀ : X, ∀ k : ℕ, ∀ i,
          d ((g^[k]) u₀) uStar i ≤
            (Ring.inverse (1 - A) *ᵥ a) i +
              ((A ^ k) *ᵥ (Ring.inverse (1 - A) *ᵥ d u₀ (f u₀))) i) := by
  have htfae := matrix_convergence_tfae A hA_nonneg
  obtain ⟨hunit, hinv_tsum⟩ := (htfae.out 1 3).mp hA_conv
  obtain ⟨_, hinv_nonneg⟩ := (htfae.out 1 4).mp hA_conv
  have hsum_A : Summable (fun k : ℕ ↦ A ^ k) :=
    summable_pow_of_spectrum_lt_one A ((htfae.out 1 2).mp hA_conv)
  have hsum_entry : ∀ i j : Fin n, Summable (fun k : ℕ ↦ (A ^ k) i j) :=
    matrix_summable_iff.mp hsum_A
  have hB_entry : ∀ i j : Fin n, Ring.inverse (1 - A) i j = ∑' k : ℕ, (A ^ k) i j := by
    intro i j
    rw [hinv_tsum, matrix_tsum_apply hsum_A i j]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨uStar, huStar⟩ := hcomp (fun k : ℕ ↦ (f^[k]) x₀)
    (picard_cauchy_of_summable_pow hd hA_nonneg hsum_entry hf x₀)
  have huStar_entry : ∀ j : Fin n, Tendsto (fun k : ℕ ↦ d ((f^[k]) x₀) uStar j) atTop (𝓝 0) := by
    intro j
    simpa only [Pi.zero_apply] using tendsto_pi_nhds.mp huStar j
  have hfix : f uStar = uStar := by
    refine (hd.2.1 (f uStar) uStar).mp (funext fun i ↦ le_antisymm ?_ (hd.1 (f uStar) uStar i))
    have hbound : ∀ k : ℕ, d (f uStar) uStar i ≤
        (A *ᵥ d ((f^[k]) x₀) uStar) i + d ((f^[k + 1]) x₀) uStar i := by
      intro k
      have htri := hd.2.2.2 (f uStar) ((f^[k + 1]) x₀) uStar i
      rw [Function.iterate_succ_apply'] at htri ⊢
      have hcon := hf uStar ((f^[k]) x₀) i
      rw [hd.2.2.1 uStar ((f^[k]) x₀)] at hcon
      exact htri.trans (add_le_add hcon le_rfl)
    have hlim1 : Tendsto (fun k : ℕ ↦ (A *ᵥ d ((f^[k]) x₀) uStar) i) atTop (𝓝 (0 : ℝ)) := by
      simp only [Matrix.mulVec, dotProduct]
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_const_nhds.mul (huStar_entry j)
    have hlim2 : Tendsto (fun k : ℕ ↦ d ((f^[k + 1]) x₀) uStar i) atTop (𝓝 (0 : ℝ)) :=
      (huStar_entry i).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto
        (fun k : ℕ ↦ (A *ᵥ d ((f^[k]) x₀) uStar) i + d ((f^[k + 1]) x₀) uStar i)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [add_zero] using hlim1.add hlim2
    exact ge_of_tendsto hlim (Eventually.of_forall hbound)
  have horbit_zero : ∀ u₀ : X, Tendsto (fun k : ℕ ↦ d ((f^[k]) u₀) uStar) atTop (𝓝 0) := by
    intro u₀
    rw [show (0 : Fin n → ℝ) = fun _ ↦ 0 from rfl, tendsto_pi_nhds]
    intro i
    have hbound : ∀ k : ℕ, d ((f^[k]) u₀) uStar i ≤ ((A ^ k) *ᵥ d u₀ uStar) i := by
      intro k
      simpa only [Function.iterate_fixed hfix k] using
        dist_iterate_le_pow hA_nonneg hf u₀ uStar k i
    have hlim : Tendsto (fun k : ℕ ↦ ((A ^ k) *ᵥ d u₀ uStar) i) atTop (𝓝 (0 : ℝ)) := by
      simp only [Matrix.mulVec, dotProduct]
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦
        (matrix_tendsto_iff.mp hA_conv i j).mul_const (d u₀ uStar j)
    exact squeeze_zero (fun k ↦ hd.1 ((f^[k]) u₀) uStar i) hbound hlim
  have huniq : ∀ y : X, f y = y → y = uStar := by
    intro y hy
    refine (hd.2.1 y uStar).mp (funext fun i ↦ le_antisymm ?_ (hd.1 y uStar i))
    have hbound : ∀ k : ℕ, d y uStar i ≤ ((A ^ k) *ᵥ d y uStar) i := by
      intro k
      simpa only [Function.iterate_fixed hy k, Function.iterate_fixed hfix k] using
        dist_iterate_le_pow hA_nonneg hf y uStar k i
    have hlim : Tendsto (fun k : ℕ ↦ ((A ^ k) *ᵥ d y uStar) i) atTop (𝓝 (0 : ℝ)) := by
      simp only [Matrix.mulVec, dotProduct]
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦
        (matrix_tendsto_iff.mp hA_conv i j).mul_const (d y uStar j)
    exact ge_of_tendsto hlim (Eventually.of_forall hbound)
  have hapriori : ∀ u₀ : X, ∀ k : ℕ, ∀ i,
      d ((f^[k]) u₀) uStar i ≤ ((A ^ k) *ᵥ (Ring.inverse (1 - A) *ᵥ d u₀ (f u₀))) i :=
    fun u₀ ↦ dist_iterate_le_pow_mul_inv hd hA_nonneg hsum_entry hB_entry hf u₀ (horbit_zero u₀)
  exact ⟨uStar, hfix, huniq, horbit_zero, hapriori, fun g a hg u₀ ↦
    dist_perturbed_iterate_le hd hA_nonneg hunit hinv_nonneg hf hg u₀ (hapriori u₀)⟩

end PerovFixedPoint

end Papers.arxiv_2208_12575
