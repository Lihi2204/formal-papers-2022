module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Kanduc, "Isoparametric singularity
   extraction technique for 3D potential problems in BEM", arXiv:2203.11538,
   https://arxiv.org/abs/2203.11538, DOI: https://doi.org/10.1016/j.cma.2022.115271. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.NumericalAnalysis.BoundaryElement.Kernel3D
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2203_11538.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Papers.arxiv_2203_11538.KernelExpansions

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Kernel Series Convergence, Flat Geometry, and Curved Witness (Sections 2.1–2.2, Part 2)

Formalization of Sections 2.1–2.2 (Part 2) of Kanduč (`arXiv:2203.11538`): `HasExpGrowth`
and punctured-disk convergence of `singleLayerKernelSeries` and `doubleLayerKernelSeries`,
Remark 1 (flat affine geometry), and the curved analytic regular surface witness.
-/

public section

namespace Papers.arxiv_2203_11538

open scoped Nat

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
private lemma nat_succ_le_two_pow (n : ℕ) : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; omega
  exact_mod_cast h

private lemma abs_sum_range_le {m : ℕ} {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ i < m, |f i| ≤ M) : |∑ i ∈ Finset.range m, f i| ≤ (m : ℝ) * M := by
  calc |∑ i ∈ Finset.range m, f i| ≤ ∑ i ∈ Finset.range m, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range m, M := Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_range.mp hi)
    _ = (m : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma l1Norm_pow_le (P : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    (P ^ k).l1Norm ≤ P.l1Norm ^ k := by
  induction k with
  | zero => simp [MvPolynomial.l1Norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (MvPolynomial.l1Norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (MvPolynomial.l1Norm_nonneg _))


private lemma hasSum_cauchyProd {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hfa : Summable fun n ↦ |f n|) (hga : Summable fun n ↦ |g n|) :
    HasSum (fun n ↦ ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) (a * b) ∧
    Summable (fun n ↦ |∑ k ∈ Finset.range (n + 1), f k * g (n - k)|) ∧
    (∑' n, |∑ k ∈ Finset.range (n + 1), f k * g (n - k)|) ≤ (∑' n, |f n|) * (∑' n, |g n|) := by
  have hfn : Summable fun n ↦ ‖f n‖ := by simpa [Real.norm_eq_abs] using hfa
  have hgn : Summable fun n ↦ ‖g n‖ := by simpa [Real.norm_eq_abs] using hga
  have hsn := summable_norm_sum_mul_range_of_summable_norm hfn hgn
  have hsabs : Summable fun n ↦ |∑ k ∈ Finset.range (n + 1), f k * g (n - k)| := by
    simpa [Real.norm_eq_abs] using hsn
  have hts : a * b = ∑' n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
    rw [← hf.tsum_eq, ← hg.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfn hgn
  have hts_abs := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (f := fun n ↦ |f n|)
    (g := fun n ↦ |g n|) (by simpa [Real.norm_eq_abs] using hfa)
    (by simpa [Real.norm_eq_abs] using hga)
  have hs_abs_prod := (summable_norm_sum_mul_range_of_summable_norm
    (f := fun n ↦ |f n|) (g := fun n ↦ |g n|) (by simpa [Real.norm_eq_abs] using hfa)
    (by simpa [Real.norm_eq_abs] using hga)).of_norm
  refine ⟨hts.symm ▸ hsn.of_norm.hasSum, hsabs, ?_⟩
  rw [hts_abs]
  exact hsabs.tsum_le_tsum (fun n ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul])) hs_abs_prod

private lemma sum_range_homog_mul (f g : ℕ → ℕ → ℝ) (x y : ℝ) (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (p + 1), f (p - i) i * (x ^ (p - i) * y ^ i)) *
      (∑ j ∈ Finset.range (n - p + 1), g (n - p - j) j * (x ^ (n - p - j) * y ^ j)) =
    ∑ k ∈ Finset.range (n + 1),
      (∑ β₁ ∈ Finset.range (n - k + 1), ∑ β₂ ∈ Finset.range (k + 1),
        f β₁ β₂ * g (n - k - β₁) (k - β₂)) * (x ^ (n - k) * y ^ k) := by
  let T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      fun q ↦ q.1 + q.2.1 ≤ n ∧ q.2.2 ≤ n - (q.1 + q.2.1)
  have hL : ∑ p ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (p + 1), f (p - i) i * (x ^ (p - i) * y ^ i)) *
      (∑ j ∈ Finset.range (n - p + 1), g (n - p - j) j * (x ^ (n - p - j) * y ^ j)) =
      ∑ q ∈ T, f q.1 q.2.1 * g (n - q.1 - q.2.1 - q.2.2) q.2.2 *
        (x ^ (n - (q.2.1 + q.2.2)) * y ^ (q.2.1 + q.2.2)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun a ↦ (a.1.1 - a.1.2, a.1.2, a.2))
      (fun q ↦ ⟨⟨q.1 + q.2.1, q.2.1⟩, q.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_sigma, Finset.mem_range] at ha
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · intro q hq; simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · intro a ha; simp only [Finset.mem_sigma, Finset.mem_range] at ha
      rcases a with ⟨⟨p, i⟩, j⟩
      refine Sigma.ext (Sigma.ext ?_ (heq_of_eq rfl)) (heq_of_eq rfl)
      dsimp only at ha ⊢; omega
    · intro q hq; simp only [T, Finset.mem_filter] at hq
      rcases q with ⟨q1, q2, q3⟩
      exact Prod.ext (by dsimp only; omega) (Prod.ext rfl rfl)
    · intro a ha; simp only [Finset.mem_sigma, Finset.mem_range] at ha
      have h1 : n - (a.1.1 - a.1.2) - a.1.2 - a.2 = n - a.1.1 - a.2 := by omega
      have h2 : (a.1.1 - a.1.2) + (n - a.1.1 - a.2) = n - (a.1.2 + a.2) := by omega
      rw [h1, ← h2, pow_add, pow_add]; ring
  have hR : ∑ k ∈ Finset.range (n + 1),
      (∑ β₁ ∈ Finset.range (n - k + 1), ∑ β₂ ∈ Finset.range (k + 1),
        f β₁ β₂ * g (n - k - β₁) (k - β₂)) * (x ^ (n - k) * y ^ k) =
      ∑ q ∈ T, f q.1 q.2.1 * g (n - q.1 - q.2.1 - q.2.2) q.2.2 *
        (x ^ (n - (q.2.1 + q.2.2)) * y ^ (q.2.1 + q.2.2)) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun a ↦ (a.1.2, a.2, a.1.1 - a.2))
      (fun q ↦ ⟨⟨q.2.1 + q.2.2, q.1⟩, q.2.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_sigma, Finset.mem_range] at ha
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · intro q hq; simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · intro a ha; simp only [Finset.mem_sigma, Finset.mem_range] at ha
      rcases a with ⟨⟨k, b1⟩, b2⟩
      refine Sigma.ext (Sigma.ext ?_ (heq_of_eq rfl)) (heq_of_eq rfl)
      dsimp only at ha ⊢; omega
    · intro q hq; simp only [T, Finset.mem_filter] at hq
      rcases q with ⟨q1, q2, q3⟩
      exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    · intro a ha; simp only [Finset.mem_sigma, Finset.mem_range] at ha
      have h1 : n - a.1.2 - a.2 - (a.1.1 - a.2) = n - a.1.1 - a.1.2 := by omega
      have h2 : a.2 + (a.1.1 - a.2) = a.1.1 := by omega
      rw [h1, h2]
  rw [hL, hR]

private lemma abs_choose_le_pow {a A : ℝ} (hA : 1 ≤ A)
    (hstep : ∀ j : ℕ, |a - (j : ℝ)| / ((j : ℝ) + 1) ≤ A) (j : ℕ) :
    |Ring.choose a j| ≤ A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hrec : Ring.choose a (j + 1) = Ring.choose a j * ((a - (j : ℝ)) / ((j : ℝ) + 1)) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
        Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, Nat.factorial_succ, Nat.cast_mul, smul_eq_mul, smul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      have h1 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have h2 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    rw [hrec, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1), pow_succ]
    exact mul_le_mul ih (hstep j) (by positivity) (by positivity)

private lemma abs_choose_neg_half_le (j : ℕ) : |Ring.choose (-1 / 2 : ℝ) j| ≤ 1 := by
  simpa using abs_choose_le_pow (a := -1 / 2) (A := 1) le_rfl (fun k ↦ by
    rw [div_le_one (by positivity), abs_of_neg (by linarith)]; linarith) j

private lemma abs_choose_neg_three_halves_le (j : ℕ) :
    |Ring.choose (-3 / 2 : ℝ) j| ≤ (2 : ℝ) ^ j :=
  abs_choose_le_pow (a := -3 / 2) (A := 2) one_le_two (fun k ↦ by
    rw [div_le_iff₀ (by positivity), abs_of_neg (by linarith)]; linarith) j

private lemma sum_Icc_two_pow_le (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ (m - k)) ≤ (2 : ℝ) ^ m := by
  have h : (∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ (m - k)) = ∑ i ∈ Finset.range m, (2 : ℝ) ^ i := by
    refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨m - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hle : ∀ n : ℕ, (∑ i ∈ Finset.range n, (2 : ℝ) ^ i) ≤ (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  exact h.le.trans (hle m)

private lemma l1Norm_cTailPowerPoly_le {F : ℝ² → ℝ³} {s : ℝ²} {K ρ : ℝ} (hK : 1 ≤ K) (hρ : 1 ≤ ρ)
    (hc : ∀ k : ℕ, 1 ≤ k → (cPoly F s (k + 2)).l1Norm ≤ K * ρ ^ k) :
    ∀ j m : ℕ, (cTailPowerPoly F s j m).l1Norm ≤ K ^ j * (2 * ρ) ^ m
  | 0, 0 => by simp [cTailPowerPoly_zero_zero, MvPolynomial.l1Norm_one]
  | 0, m + 1 => by rw [cTailPowerPoly_zero_succ, MvPolynomial.l1Norm_zero]; positivity
  | j + 1, m => by
      rw [cTailPowerPoly_succ]
      calc _ ≤ ∑ k ∈ Finset.Icc 1 m,
            (cPoly F s (k + 2)).l1Norm * (cTailPowerPoly F s j (m - k)).l1Norm :=
          (MvPolynomial.l1Norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ MvPolynomial.l1Norm_mul_le _ _)
        _ ≤ ∑ k ∈ Finset.Icc 1 m, (K * ρ ^ k) * (K ^ j * (2 * ρ) ^ (m - k)) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul (hc k (Finset.mem_Icc.mp hk).1)
            (l1Norm_cTailPowerPoly_le hK hρ hc j (m - k)) (MvPolynomial.l1Norm_nonneg _)
            (by positivity)
        _ = K ^ (j + 1) * ρ ^ m * ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ (m - k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hp : ρ ^ k * ρ ^ (m - k) = ρ ^ m := by
              rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hk).2]
            rw [mul_pow, pow_succ]
            calc K * ρ ^ k * (K ^ j * (2 ^ (m - k) * ρ ^ (m - k)))
                = K ^ j * K * (ρ ^ k * ρ ^ (m - k)) * 2 ^ (m - k) := by ring
              _ = _ := by rw [hp]
        _ ≤ K ^ (j + 1) * ρ ^ m * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (sum_Icc_two_pow_le m) (by positivity)
        _ = K ^ (j + 1) * (2 * ρ) ^ m := by rw [mul_pow]; ring

private lemma l1Norm_binomialHomogPoly_le {F : ℝ² → ℝ³} {s : ℝ²} {a A K ρ : ℝ}
    (hA : 1 ≤ A) (hK : 1 ≤ K) (hρ : 1 ≤ ρ) (hP2 : (cPoly F s 2).l1Norm ≤ K)
    (hc : ∀ k : ℕ, 1 ≤ k → (cPoly F s (k + 2)).l1Norm ≤ K * ρ ^ k)
    (hch : ∀ j : ℕ, |Ring.choose a j| ≤ A ^ j) (m : ℕ) :
    (binomialHomogPoly a F s m).l1Norm ≤ (4 * A * K * ρ) ^ m := by
  rw [binomialHomogPoly_def]
  have hP2_nn := MvPolynomial.l1Norm_nonneg (cPoly F s 2)
  calc _ ≤ ∑ j ∈ Finset.range (m + 1),
        |Ring.choose a j| * (cPoly F s 2).l1Norm ^ (m - j) * (cTailPowerPoly F s j m).l1Norm :=
      (MvPolynomial.l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        have h1 : (MvPolynomial.C (Ring.choose a j) * cPoly F s 2 ^ (m - j)).l1Norm ≤
            |Ring.choose a j| * (cPoly F s 2).l1Norm ^ (m - j) :=
          (MvPolynomial.l1Norm_mul_le _ _).trans (by
            rw [MvPolynomial.l1Norm_C, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (l1Norm_pow_le _ _) (abs_nonneg _))
        exact (MvPolynomial.l1Norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right h1 (MvPolynomial.l1Norm_nonneg _)))
    _ ≤ ∑ _j ∈ Finset.range (m + 1), (2 * A * K * ρ) ^ m := Finset.sum_le_sum fun j hj ↦ by
        have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : |Ring.choose a j| * (cPoly F s 2).l1Norm ^ (m - j) ≤ A ^ j * K ^ (m - j) :=
          mul_le_mul (hch j) (pow_le_pow_left₀ hP2_nn hP2 _) (pow_nonneg hP2_nn _) (by positivity)
        have h2 := mul_le_mul h1 (l1Norm_cTailPowerPoly_le hK hρ hc j m)
          (MvPolynomial.l1Norm_nonneg _) (by positivity)
        have h3 : A ^ j * K ^ (m - j) * (K ^ j * (2 * ρ) ^ m) ≤
            A ^ m * K ^ (m - j) * (K ^ j * (2 * ρ) ^ m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hjm)
            (by positivity)) (by positivity)
        have hKm : K ^ (m - j) * K ^ j = K ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
        refine (h2.trans h3).trans (le_of_eq ?_)
        rw [mul_pow, mul_pow, mul_pow, mul_pow]
        calc A ^ m * K ^ (m - j) * (K ^ j * (2 ^ m * ρ ^ m))
            = 2 ^ m * A ^ m * (K ^ (m - j) * K ^ j) * ρ ^ m := by ring
          _ = _ := by rw [hKm]
    _ = (m + 1 : ℝ) * (2 * A * K * ρ) ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m * (2 * A * K * ρ) ^ m :=
        mul_le_mul_of_nonneg_right (nat_succ_le_two_pow m) (by positivity)
    _ = (4 * A * K * ρ) ^ m := by rw [← mul_pow]; ring_nf

/-- `HasExpGrowth` for `singleLayerKernelSeries` on any analytic regular surface. -/
theorem singleLayerKernelSeries_hasExpGrowth {F : ℝ² → ℝ³} {s : ℝ²}
    (hF : AnalyticAt ℝ F s) (hreg : ParametricSurface.normalCross F s ≠ 0) :
    (singleLayerKernelSeries F s hreg).HasExpGrowth := by
  obtain ⟨K₀, hK₀, ρ₀, hρ₀, hc₀⟩ := l1Norm_cPoly_le_of_analytic hF
  let K := max (K₀ * ρ₀ ^ 2) (cPoly F s 2).l1Norm
  have hK1 : 1 ≤ K := le_trans (by nlinarith [one_le_pow₀ hρ₀ (n := 2)]) (le_max_left _ _)
  have hc : ∀ k, 1 ≤ k → (cPoly F s (k + 2)).l1Norm ≤ K * ρ₀ ^ k := fun k _ ↦ by
    calc _ ≤ K₀ * ρ₀ ^ (k + 2) := hc₀ (k + 2)
      _ = K₀ * ρ₀ ^ 2 * ρ₀ ^ k := by rw [pow_add]; ring
      _ ≤ K * ρ₀ ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  rw [SingularKernelSeries.hasExpGrowth_iff]
  refine ⟨1, one_pos, 4 * K * ρ₀, by positivity, fun ℓ hℓ ↦ ?_⟩
  simp only [singleLayerKernelSeries_poly, show ℓ ≠ 0 by omega, ite_false]
  have h1 := l1Norm_binomialHomogPoly_le le_rfl hK1 hρ₀ (le_max_right _ _) hc
    (fun j ↦ by simpa using abs_choose_neg_half_le j) (ℓ - 1)
  have h2 : (4 * 1 * K * ρ₀) ^ (ℓ - 1) ≤ (4 * K * ρ₀) ^ ℓ := by
    rw [mul_one]; exact pow_le_pow_right₀ (by nlinarith) (Nat.sub_le ℓ 1)
  simpa only [one_mul] using h1.trans h2

/-- `HasExpGrowth` for `doubleLayerKernelSeries` on any analytic regular surface. -/
theorem doubleLayerKernelSeries_hasExpGrowth {F : ℝ² → ℝ³} {s : ℝ²}
    (hF : AnalyticAt ℝ F s) (hreg : ParametricSurface.normalCross F s ≠ 0) :
    (doubleLayerKernelSeries F s hreg).HasExpGrowth := by
  obtain ⟨K₀, hK₀, ρ₀, hρ₀, hc₀⟩ := l1Norm_cPoly_le_of_analytic hF
  obtain ⟨Kd, hKd, ρd, hρd, hd₀⟩ := l1Norm_dPoly_le_of_analytic hF
  let K := max (K₀ * ρ₀ ^ 2) (cPoly F s 2).l1Norm
  have hK1 : 1 ≤ K := le_trans (by nlinarith [one_le_pow₀ hρ₀ (n := 2)]) (le_max_left _ _)
  have hc : ∀ k, 1 ≤ k → (cPoly F s (k + 2)).l1Norm ≤ K * ρ₀ ^ k := fun k _ ↦ by
    calc _ ≤ K₀ * ρ₀ ^ (k + 2) := hc₀ (k + 2)
      _ = K₀ * ρ₀ ^ 2 * ρ₀ ^ k := by rw [pow_add]; ring
      _ ≤ K * ρ₀ ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  let B := max (8 * K * ρ₀) (K * ρd)
  have hB1 : 1 ≤ B := le_trans (by nlinarith) (le_max_left _ _)
  have hP2_nn := MvPolynomial.l1Norm_nonneg (cPoly F s 2)
  rw [SingularKernelSeries.hasExpGrowth_iff]
  refine ⟨Kd * ρd ^ 2, by positivity, 2 * B, by positivity, fun ℓ hℓ ↦ ?_⟩
  simp only [doubleLayerKernelSeries_poly, show ℓ ≠ 0 by omega, ite_false]
  set m := ℓ - 1
  calc _ ≤ ∑ r ∈ Finset.range ℓ,
        (cPoly F s 2).l1Norm ^ r * (dPoly F s (r + 2)).l1Norm *
          (binomialHomogPoly (-3 / 2) F s (m - r)).l1Norm :=
      (MvPolynomial.l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
        have h1 : (cPoly F s 2 ^ r * dPoly F s (r + 2)).l1Norm ≤
            (cPoly F s 2).l1Norm ^ r * (dPoly F s (r + 2)).l1Norm :=
          (MvPolynomial.l1Norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (l1Norm_pow_le _ _) (MvPolynomial.l1Norm_nonneg _))
        exact (MvPolynomial.l1Norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right h1 (MvPolynomial.l1Norm_nonneg _)))
    _ ≤ ∑ _r ∈ Finset.range ℓ, (Kd * ρd ^ 2) * B ^ m := Finset.sum_le_sum fun r hr ↦ by
        have hrm : r ≤ m := by have := Finset.mem_range.mp hr; omega
        have hBpoly : (binomialHomogPoly (-3 / 2) F s (m - r)).l1Norm ≤ B ^ (m - r) :=
          (l1Norm_binomialHomogPoly_le one_le_two hK1 hρ₀ (le_max_right _ _) hc
            abs_choose_neg_three_halves_le (m - r)).trans
            (pow_le_pow_left₀ (by positivity) (by
              have : 4 * 2 * K * ρ₀ = 8 * K * ρ₀ := by ring
              rw [this]; exact le_max_left _ _) (m - r))
        have h1 : (cPoly F s 2).l1Norm ^ r * (dPoly F s (r + 2)).l1Norm ≤
            K ^ r * (Kd * ρd ^ (r + 2)) :=
          mul_le_mul (pow_le_pow_left₀ hP2_nn (le_max_right _ _) r) (hd₀ (r + 2))
            (MvPolynomial.l1Norm_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 hBpoly (MvPolynomial.l1Norm_nonneg _) (by positivity)
        have h3 : K ^ r * (Kd * ρd ^ (r + 2)) = (Kd * ρd ^ 2) * (K * ρd) ^ r := by
          rw [pow_add, mul_pow]; ring
        rw [h3] at h2
        refine h2.trans ?_
        calc (Kd * ρd ^ 2) * (K * ρd) ^ r * B ^ (m - r)
            ≤ (Kd * ρd ^ 2) * B ^ r * B ^ (m - r) := by gcongr; exact le_max_right _ _
          _ = (Kd * ρd ^ 2) * B ^ m := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hrm]
    _ = ((m + 1 : ℕ) : ℝ) * ((Kd * ρd ^ 2) * B ^ m) := by
        simp [Finset.sum_const, nsmul_eq_mul, show ℓ = m + 1 by omega]
    _ ≤ (Kd * ρd ^ 2) * (2 * B) ^ ℓ := by
        have h1 : ((m + 1 : ℕ) : ℝ) * B ^ m ≤ (2 * B) ^ m := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by simpa using nat_succ_le_two_pow m)
            (by positivity)
        have h2 : (2 * B) ^ m ≤ (2 * B) ^ ℓ := pow_le_pow_right₀ (by nlinarith) (Nat.sub_le ℓ 1)
        nlinarith [show 0 ≤ Kd * ρd ^ 2 by positivity]

private lemma tsum_comm_abs {f : ℕ → ℕ → ℝ} (habs : Summable fun p : ℕ × ℕ ↦ |f p.1 p.2|) :
    (∑' i : ℕ, ∑' j : ℕ, f i j) = ∑' j : ℕ, ∑' i : ℕ, f i j := by
  have hsum : Summable (Function.uncurry f) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs, Function.uncurry] using habs)
  exact hsum.tsum_comm.symm

private lemma hasSum_taylor_abs {F : ℝ² → ℝ³} {p : FormalMultilinearSeries ℝ ℝ² ℝ³}
    {s : ℝ²} {r : ENNReal} (hp : HasFPowerSeriesOnBall F p s r) :
    ∃ ε > 0, ∀ z : ℝ², ‖z‖ ≤ ε →
      HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((z 0) ^ (n - k) * (z 1) ^ k) • taylorVectorCoeff F s (n - k) k) (F (s - z)) ∧
      Summable (fun n : ℕ ↦ ‖∑ k ∈ Finset.range (n + 1),
        ((z 0) ^ (n - k) * (z 1) ^ k) • taylorVectorCoeff F s (n - k) k‖) := by
  obtain ⟨C, hC, ρ₀, hρ₀, hbound⟩ := norm_taylorVectorCoeff_le_of_analytic ⟨p, r, hp⟩
  obtain ⟨r₁, hr₁pos, hr₁lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr₁ : (0 : ℝ) < r₁ := by exact_mod_cast hr₁pos
  refine ⟨min (r₁ / 2) (1 / (4 * ρ₀)), by positivity, fun z hz ↦ ?_⟩
  have hz_ball : (-z) ∈ Metric.eball (0 : ℝ²) r := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_neg, ← ofReal_norm]
    calc ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal (r₁ / 2) :=
          ENNReal.ofReal_le_ofReal (hz.trans (min_le_left _ _))
      _ < (r₁ : ENNReal) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff hr₁).mpr (by linarith)
      _ < r := hr₁lt
  have h1 := hp.hasSum_iteratedFDeriv hz_ball
  rw [show s + -z = s - z by abel] at h1
  refine ⟨h1.congr_fun fun n ↦ (inv_factorial_iteratedFDeriv_eq_sum hp n z).symm, ?_⟩
  have hq : 2 * ρ₀ * ‖z‖ ≤ 1 / 2 := by
    have hz2 : ‖z‖ ≤ 1 / (4 * ρ₀) := hz.trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left hz2 (show 0 ≤ 2 * ρ₀ by positivity)
    have hsimp : 2 * ρ₀ * (1 / (4 * ρ₀)) = 1 / 2 := by field_simp [hρ₀.ne']; ring
    linarith
  have hgeom := (summable_geometric_of_lt_one
    (by positivity : 0 ≤ 2 * ρ₀ * ‖z‖) (by linarith)).mul_left C
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  calc ‖∑ k ∈ Finset.range (n + 1), ((z 0) ^ (n - k) * (z 1) ^ k) • taylorVectorCoeff F s (n - k) k‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖((z 0) ^ (n - k) * (z 1) ^ k) •
          taylorVectorCoeff F s (n - k) k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), C * (ρ₀ * ‖z‖) ^ n := Finset.sum_le_sum fun k hk ↦ by
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
        have h0 : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
        have h1 : |z 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1
        calc _ ≤ (‖z‖ ^ (n - k) * ‖z‖ ^ k) * (C * ρ₀ ^ (n - k + k)) := by gcongr; exact hbound _ _
          _ = C * (ρ₀ * ‖z‖) ^ n := by rw [← pow_add, Nat.sub_add_cancel hk', mul_pow]; ring
    _ = (n + 1 : ℝ) * (C * (ρ₀ * ‖z‖) ^ n) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * (C * (ρ₀ * ‖z‖) ^ n) :=
        mul_le_mul_of_nonneg_right (nat_succ_le_two_pow n) (by positivity)
    _ = C * (2 * ρ₀ * ‖z‖) ^ n := by rw [mul_pow, mul_pow]; ring

private lemma hasSum_norm_sq_cPoly {F : ℝ² → ℝ³} {s : ℝ²} (hF : AnalyticAt ℝ F s) :
    ∃ ε > 0, ∀ z : ℝ², ‖z‖ ≤ ε →
      HasSum (fun n : ℕ ↦ MvPolynomial.eval (fun i ↦ z i) (cPoly F s (n + 2)))
        (‖F s - F (s - z)‖ ^ 2) := by
  obtain ⟨p, r, hp⟩ := hF
  obtain ⟨ε, hε, hts⟩ := hasSum_taylor_abs hp
  refine ⟨ε, hε, fun z hz ↦ ?_⟩
  obtain ⟨hsum, hnorm⟩ := hts z hz
  let a : ℕ → ℝ³ := fun n ↦ if n = 0 then 0 else -∑ k ∈ Finset.range (n + 1),
    ((z 0) ^ (n - k) * (z 1) ^ k) • taylorVectorCoeff F s (n - k) k
  have ha_sum : HasSum a (F s - F (s - z)) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsum
    have h0 : ∑ k ∈ Finset.range 1,
        ((z 0) ^ (0 - k) * (z 1) ^ k) • taylorVectorCoeff F s (0 - k) k =
        F s := by simp [taylorVectorCoeff_def]
    rw [Finset.sum_range_one, h0] at h1
    simpa [a] using (hasSum_nat_add_iff' 1).mp (by simpa [a, neg_sub] using h1.neg)
  have ha_norm : Summable fun n ↦ ‖a n‖ := hnorm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    by_cases hn : n = 0 <;> simp [a, hn]
  have hsq : ‖F s - F (s - z)‖ ^ 2 = ∑ j : Fin 3, (F s - F (s - z)) j * (F s - F (s - z)) j := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  have hcoord : ∀ j : Fin 3, HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.range (n + 1), a p j * a (n - p) j)
      ((F s - F (s - z)) j * (F s - F (s - z)) j) := fun j ↦ by
    have haj := (EuclideanSpace.proj j).hasSum ha_sum
    have hnj : Summable fun n ↦ |a n j| := ha_norm.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a n) j
    exact (hasSum_cauchyProd haj haj hnj hnj).1
  have htot := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
  rw [← hsq] at htot
  have hshift := (hasSum_nat_add_iff' 2).mpr htot
  have h01 : ∑ i ∈ Finset.range 2, ∑ j : Fin 3, ∑ p ∈ Finset.range (i + 1),
      a p j * a (i - p) j = 0 := by
    simp [Finset.sum_range_succ, a]
  rw [h01, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hmul : ∀ j : Fin 3, (∑ p ∈ Finset.range (n + 2 + 1), a p j * a (n + 2 - p) j) =
      ∑ k ∈ Finset.range (n + 2 + 1),
        (∑ β₁ ∈ Finset.range (n + 2 - k + 1), ∑ β₂ ∈ Finset.range (k + 1),
          (if 1 ≤ β₁ + β₂ ∧ 1 ≤ (n + 2 - k - β₁) + (k - β₂) then
            (taylorVectorCoeff F s β₁ β₂) j * (taylorVectorCoeff F s (n + 2 - k - β₁) (k - β₂)) j
          else 0)) * ((z 0) ^ (n + 2 - k) * (z 1) ^ k) := fun j ↦ by
    let f : ℕ → ℕ → ℝ := fun β₁ β₂ ↦ if 1 ≤ β₁ + β₂ then -(taylorVectorCoeff F s β₁ β₂) j else 0
    have ha_eq : ∀ p, a p j =
        ∑ i ∈ Finset.range (p + 1), f (p - i) i * ((z 0) ^ (p - i) * (z 1) ^ i) := by
      intro p; cases p with
      | zero => simp [a, f]
      | succ p =>
        change EuclideanSpace.proj j (a (p + 1)) = _
        simp only [a, Nat.succ_ne_zero, ite_false, map_neg, map_sum, map_smul, smul_eq_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [f, show 1 ≤ p + 1 - i + i by omega, ite_true, PiLp.proj_apply]; ring
    simp_rw [ha_eq]; rw [sum_range_homog_mul f f (z 0) (z 1) (n + 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ ?_
    by_cases h1 : 1 ≤ β₁ + β₂ <;> by_cases h2 : 1 ≤ (n + 2 - k - β₁) + (k - β₂) <;>
      simp [f, h1, h2]
  simp_rw [hmul, cPoly_def, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    cCoeff_def]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [← Finset.sum_mul]
  conv_lhs => rw [mul_assoc]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
  split_ifs
  · rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  · simp

private lemma hasSum_tripleProd_dPoly {F : ℝ² → ℝ³} {s : ℝ²} (hF : AnalyticAt ℝ F s) :
    ∃ ε > 0, ∀ z : ℝ², ‖z‖ ≤ ε →
      HasSum (fun r : ℕ ↦ MvPolynomial.eval (fun i ↦ z i) (dPoly F s (r + 2)))
        (tripleProd (F s - F (s - z)) (ParametricSurface.paramTangent F (s - z) 0)
          (ParametricSurface.paramTangent F (s - z) 1)) ∧
      Summable (fun r : ℕ ↦ |MvPolynomial.eval (fun i ↦ z i) (dPoly F s (r + 2))|) := by
  obtain ⟨p, r, hp⟩ := hF
  have hp0 : HasFPowerSeriesOnBall (fun t ↦ ParametricSurface.paramTangent F t 0)
      ((ContinuousLinearMap.apply ℝ ℝ³
          (EuclideanSpace.single (0 : Fin 2) 1)).compFormalMultilinearSeries
        p.derivSeries) s r := by
    rw [show (fun t ↦ ParametricSurface.paramTangent F t 0) =
      (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single (0 : Fin 2) 1)) ∘ fderiv ℝ F from
      funext fun t ↦ ParametricSurface.paramTangent_def F t 0]
    exact (ContinuousLinearMap.apply ℝ ℝ³
      (EuclideanSpace.single (0 : Fin 2) 1)).comp_hasFPowerSeriesOnBall
      hp.fderiv
  have hp1 : HasFPowerSeriesOnBall (fun t ↦ ParametricSurface.paramTangent F t 1)
      ((ContinuousLinearMap.apply ℝ ℝ³
          (EuclideanSpace.single (1 : Fin 2) 1)).compFormalMultilinearSeries
        p.derivSeries) s r := by
    rw [show (fun t ↦ ParametricSurface.paramTangent F t 1) =
      (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single (1 : Fin 2) 1)) ∘ fderiv ℝ F from
      funext fun t ↦ ParametricSurface.paramTangent_def F t 1]
    exact (ContinuousLinearMap.apply ℝ ℝ³
      (EuclideanSpace.single (1 : Fin 2) 1)).comp_hasFPowerSeriesOnBall
      hp.fderiv
  obtain ⟨ε₀, hε₀, hts⟩ := hasSum_taylor_abs hp
  obtain ⟨ε₁, hε₁, hts0⟩ := hasSum_taylor_abs hp0
  obtain ⟨ε₂, hε₂, hts1⟩ := hasSum_taylor_abs hp1
  obtain ⟨Kd, _, ρd, hρd, hd₀⟩ := l1Norm_dPoly_le_of_analytic ⟨p, r, hp⟩
  refine ⟨min (min ε₀ (min ε₁ ε₂)) (1 / (2 * ρd)), by positivity, fun z hz ↦ ?_⟩
  obtain ⟨hsum, hnorm⟩ := hts z (hz.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hsum0, hnorm0⟩ := hts0 z
    (hz.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨hsum1, hnorm1⟩ := hts1 z
    (hz.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let u : ℕ → ℝ³ := fun n ↦ if n = 0 then 0 else -∑ k ∈ Finset.range (n + 1),
    ((z 0) ^ (n - k) * (z 1) ^ k) • taylorVectorCoeff F s (n - k) k
  let v : ℕ → ℝ³ := fun n ↦ ∑ k ∈ Finset.range (n + 1), ((z 0) ^ (n - k) * (z 1) ^ k) •
    taylorVectorCoeff (fun t ↦ ParametricSurface.paramTangent F t 0) s (n - k) k
  let w : ℕ → ℝ³ := fun n ↦ ∑ k ∈ Finset.range (n + 1), ((z 0) ^ (n - k) * (z 1) ^ k) •
    taylorVectorCoeff (fun t ↦ ParametricSurface.paramTangent F t 1) s (n - k) k
  have hu_sum : HasSum u (F s - F (s - z)) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsum
    have h0 : ∑ k ∈ Finset.range 1,
        ((z 0) ^ (0 - k) * (z 1) ^ k) • taylorVectorCoeff F s (0 - k) k =
        F s := by simp [taylorVectorCoeff_def]
    rw [Finset.sum_range_one, h0] at h1
    simpa [u] using (hasSum_nat_add_iff' 1).mp (by simpa [u, neg_sub] using h1.neg)
  have hu_norm : Summable fun n ↦ ‖u n‖ := hnorm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    by_cases hn : n = 0 <;> simp [u, hn]
  have hv_sum : HasSum v (ParametricSurface.paramTangent F (s - z) 0) := hsum0
  have hw_sum : HasSum w (ParametricSurface.paramTangent F (s - z) 1) := hsum1
  have htriple : ∀ i j k : Fin 3,
      HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.range (n + 1), u p i *
        (∑ q ∈ Finset.range (n - p + 1), v q j * w (n - p - q) k))
        ((F s - F (s - z)) i * ParametricSurface.paramTangent F (s - z) 0 j *
          ParametricSurface.paramTangent F (s - z) 1 k) := fun i j k ↦ by
    have hui := (EuclideanSpace.proj i).hasSum hu_sum
    have hvj := (EuclideanSpace.proj j).hasSum hv_sum
    have hwk := (EuclideanSpace.proj k).hasSum hw_sum
    have hni : Summable fun n ↦ |u n i| := hu_norm.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u n) i
    have hnj : Summable fun n ↦ |v n j| := hnorm0.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v n) j
    have hnk : Summable fun n ↦ |w n k| := hnorm1.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w n) k
    obtain ⟨hvw, hvw_abs, _⟩ := hasSum_cauchyProd hvj hwk hnj hnk
    simpa [mul_assoc] using (hasSum_cauchyProd hui hvw hni hvw_abs).1
  have hsum_all : HasSum (fun n : ℕ ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k *
      (∑ p ∈ Finset.range (n + 1), u p i *
        (∑ q ∈ Finset.range (n - p + 1), v q j * w (n - p - q) k)))
      (tripleProd (F s - F (s - z)) (ParametricSurface.paramTangent F (s - z) 0)
        (ParametricSurface.paramTangent F (s - z) 1)) := by
    rw [tripleProd_eq_leviCivita_sum]
    exact hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ hasSum_sum fun k _ ↦ by
      simpa [mul_assoc] using (htriple i j k).mul_left (leviCivita i j k)
  have hmatch : ∀ n : ℕ, (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k *
      (∑ p ∈ Finset.range (n + 1), u p i *
        (∑ q ∈ Finset.range (n - p + 1), v q j * w (n - p - q) k))) =
      MvPolynomial.eval (fun i ↦ z i) (dPoly F s n) := fun n ↦ by
    have hijk : ∀ i j k : Fin 3, (∑ p ∈ Finset.range (n + 1), u p i *
        (∑ q ∈ Finset.range (n - p + 1), v q j * w (n - p - q) k)) =
        -∑ m ∈ Finset.range (n + 1),
          (∑ β₁ ∈ Finset.range (n - m + 1), ∑ β₂ ∈ Finset.range (m + 1),
            ∑ γ₁ ∈ Finset.range (n - m - β₁ + 1), ∑ γ₂ ∈ Finset.range (m - β₂ + 1),
              if 1 ≤ β₁ + β₂ then
                (taylorVectorCoeff F s β₁ β₂) i *
                  ((((γ₁ + 1 : ℕ) : ℝ) • taylorVectorCoeff F s (γ₁ + 1) γ₂) j) *
                  ((((m - β₂ - γ₂ + 1 : ℕ) : ℝ) •
                    taylorVectorCoeff F s (n - m - β₁ - γ₁) (m - β₂ - γ₂ + 1)) k)
              else 0) * ((z 0) ^ (n - m) * (z 1) ^ m) := fun i j k ↦ by
      let fu : ℕ → ℕ → ℝ := fun β₁ β₂ ↦ if 1 ≤ β₁ + β₂ then -(taylorVectorCoeff F s β₁ β₂) i else 0
      let fv : ℕ → ℕ → ℝ := fun γ₁ γ₂ ↦
        -((((γ₁ + 1 : ℕ) : ℝ) • taylorVectorCoeff F s (γ₁ + 1) γ₂) j)
      let fw : ℕ → ℕ → ℝ := fun δ₁ δ₂ ↦
        -((((δ₂ + 1 : ℕ) : ℝ) • taylorVectorCoeff F s δ₁ (δ₂ + 1)) k)
      have hu_eq : ∀ p, u p i =
          ∑ a ∈ Finset.range (p + 1), fu (p - a) a * ((z 0) ^ (p - a) * (z 1) ^ a) := by
        intro p; cases p with
        | zero => simp [u, fu]
        | succ p =>
          change EuclideanSpace.proj i (u (p + 1)) = _
          simp only [u, Nat.succ_ne_zero, ite_false, map_neg, map_sum, map_smul, smul_eq_mul,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          simp only [fu, show 1 ≤ p + 1 - a + a by omega, ite_true, PiLp.proj_apply]; ring
      have hv_eq : ∀ q, v q j =
          ∑ a ∈ Finset.range (q + 1), fv (q - a) a * ((z 0) ^ (q - a) * (z 1) ^ a) := by
        intro q; change EuclideanSpace.proj j (v q) = _
        simp only [v, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [taylorVectorCoeff_paramTangent_zero hp]; simp only [fv, map_neg, PiLp.proj_apply]; ring
      have hw_eq : ∀ q, w q k =
          ∑ a ∈ Finset.range (q + 1), fw (q - a) a * ((z 0) ^ (q - a) * (z 1) ^ a) := by
        intro q; change EuclideanSpace.proj k (w q) = _
        simp only [w, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [taylorVectorCoeff_paramTangent_one hp]; simp only [fw, map_neg, PiLp.proj_apply]; ring
      simp_rw [hu_eq, hv_eq, hw_eq, sum_range_homog_mul fv fw (z 0) (z 1)]
      rw [sum_range_homog_mul fu (fun r₁ r₂ ↦
        ∑ γ₁ ∈ Finset.range (r₁ + 1), ∑ γ₂ ∈ Finset.range (r₂ + 1),
        fv γ₁ γ₂ * fw (r₁ - γ₁) (r₂ - γ₂)) (z 0) (z 1) n, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← neg_mul]; congr 1
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
      simp only [fu, fv, fw]; split_ifs <;> ring
    simp_rw [hijk, dPoly_def, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      dCoeff_eq_leviCivita_sum, mul_neg, neg_mul, Finset.sum_neg_distrib]
    congr 1
    have hcomm3 : ∀ {α : Type} (s : Finset α) (g : Fin 3 → Fin 3 → Fin 3 → α → ℝ),
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ a ∈ s, g i j k a) =
        ∑ a ∈ s, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, g i j k a := fun s g ↦ by
      calc _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ a ∈ s, ∑ k : Fin 3, g i j k a :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin 3, ∑ a ∈ s, ∑ j : Fin 3, ∑ k : Fin 3, g i j k a :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    conv_lhs => simp only [Finset.mul_sum]
    refine (hcomm3 _ _).trans (Finset.sum_congr rfl fun m _ ↦ ?_)
    conv_lhs => simp only [← mul_assoc, ← Finset.sum_mul]
    congr 2
    conv_lhs => simp only [Finset.mul_sum]
    refine (hcomm3 _ _).trans (Finset.sum_congr rfl fun β₁ _ ↦ ?_)
    refine (hcomm3 _ _).trans (Finset.sum_congr rfl fun β₂ _ ↦ ?_)
    refine (hcomm3 _ _).trans (Finset.sum_congr rfl fun γ₁ _ ↦ ?_)
    refine (hcomm3 _ _).trans (Finset.sum_congr rfl fun γ₂ _ ↦ ?_)
    split_ifs
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    · simp
  have hshift := (hasSum_nat_add_iff' 2).mpr (HasSum.congr_fun hsum_all fun n ↦ (hmatch n).symm)
  have h01 : ∑ i ∈ Finset.range 2, MvPolynomial.eval (fun j ↦ z j) (dPoly F s i) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, dPoly_zero, dPoly_one, map_zero, add_zero]
  rw [h01, sub_zero] at hshift
  refine ⟨hshift, ?_⟩
  have hq : ρd * ‖z‖ ≤ 1 / 2 := by
    have hz1 : ‖z‖ ≤ 1 / (2 * ρd) := hz.trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left hz1 (by positivity : 0 ≤ ρd)
    have hs : ρd * (1 / (2 * ρd)) = 1 / 2 := by field_simp [show ρd ≠ 0 by linarith]
    linarith
  have hgeom := (summable_geometric_of_lt_one (by positivity : 0 ≤ ρd * ‖z‖) (by linarith)).mul_left
    (Kd * (ρd * ‖z‖) ^ 2)
  refine hgeom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ ?_
  calc |MvPolynomial.eval (fun i ↦ z i) (dPoly F s (m + 2))|
      ≤ (dPoly F s (m + 2)).l1Norm * ‖z‖ ^ (m + 2) :=
        abs_eval_le_l1Norm (isHomogeneous_dPoly F s _) z
    _ ≤ (Kd * ρd ^ (m + 2)) * ‖z‖ ^ (m + 2) := mul_le_mul_of_nonneg_right (hd₀ _) (by positivity)
    _ = Kd * (ρd * ‖z‖) ^ 2 * (ρd * ‖z‖) ^ m := by rw [pow_add, pow_add, mul_pow, mul_pow]; ring

private noncomputable def shiftZero (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else w (k - 1)

private lemma shiftZero_zero (w : ℕ → ℝ) : shiftZero w 0 = 0 := by rfl

private lemma shiftZero_succ (w : ℕ → ℝ) (k : ℕ) : shiftZero w (k + 1) = w k := by
  simp [shiftZero]

private lemma hasSum_power_series_cauchy (w : ℕ → ℝ) (t : ℕ → ℕ → ℝ) (u : ℝ)
    (hw_sum : HasSum w u) (hw_abs : Summable fun k ↦ |w k|)
    (ht0 : ∀ m : ℕ, t 0 m = if m = 0 then 1 else 0)
    (ht_rec : ∀ j m : ℕ, t (j + 1) m = ∑ k ∈ Finset.Icc 1 m, w (k - 1) * t j (m - k)) :
    ∀ j : ℕ, HasSum (t j) (u ^ j) ∧ Summable (fun m ↦ |t j m|) ∧
      ∑' m, |t j m| ≤ (∑' k, |w k|) ^ j := by
  intro j
  induction j with
  | zero =>
    have h0 : t 0 = fun m ↦ if m = 0 then 1 else 0 := funext ht0
    rw [h0]
    refine ⟨by simpa using hasSum_ite_eq 0 (1 : ℝ),
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp [Finset.mem_singleton.not.mp hm], ?_⟩
    rw [tsum_eq_single 0 (fun m hm ↦ by simp [hm])]
    simp
  | succ j ih =>
    obtain ⟨ih_sum, ih_abs, ih_le⟩ := ih
    have hw0_sum : HasSum (shiftZero w) u := by
      have h1 : HasSum (fun k ↦ shiftZero w (k + 1)) (u - ∑ i ∈ Finset.range 1, shiftZero w i) := by
        simpa [shiftZero_zero, shiftZero_succ] using hw_sum
      exact (hasSum_nat_add_iff' (f := shiftZero w) 1).mp h1
    have hw0_abs : Summable (fun k ↦ |shiftZero w k|) ∧ ∑' k, |shiftZero w k| = ∑' k, |w k| := by
      have h1 : Summable fun k ↦ |shiftZero w (k + 1)| := by simpa [shiftZero_succ] using hw_abs
      have h2 := (summable_nat_add_iff (f := fun k ↦ |shiftZero w k|) 1).mp h1
      refine ⟨h2, ?_⟩
      rw [h2.tsum_eq_zero_add]
      simp [shiftZero_zero, shiftZero_succ]
    have hrec : ∀ m, t (j + 1) m = ∑ k ∈ Finset.range (m + 1), shiftZero w k * t j (m - k) := by
      intro m
      rw [ht_rec j m, Finset.sum_range_succ', shiftZero_zero, zero_mul, add_zero]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [show k - 1 + 1 = k by omega]
        simp [shiftZero, show k ≠ 0 by omega]
    obtain ⟨hprod, hprod_abs, hprod_le⟩ :=
      hasSum_cauchyProd (f := shiftZero w) (g := t j) hw0_sum ih_sum hw0_abs.1 ih_abs
    rw [← pow_succ'] at hprod
    refine ⟨hprod.congr_fun fun m ↦ hrec m,
      hprod_abs.congr fun m ↦ by rw [hrec m], ?_⟩
    calc ∑' m, |t (j + 1) m| =
          ∑' m, |∑ k ∈ Finset.range (m + 1), shiftZero w k * t j (m - k)| :=
          tsum_congr fun m ↦ by rw [hrec m]
      _ ≤ (∑' k, |shiftZero w k|) * ∑' m, |t j m| := hprod_le
      _ = (∑' k, |w k|) * ∑' m, |t j m| := by rw [hw0_abs.2]
      _ ≤ (∑' k, |w k|) ^ (j + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left ih_le (tsum_nonneg fun _ ↦ abs_nonneg _)

private lemma hasSum_binomialHomogPoly {F : ℝ² → ℝ³} {s : ℝ²}
    (hF : AnalyticAt ℝ F s) (hreg : ParametricSurface.normalCross F s ≠ 0)
    {a A : ℝ} (hA : 1 ≤ A) (hch : ∀ j : ℕ, |Ring.choose a j| ≤ A ^ j) :
    ∃ ε > 0, ∀ z ∈ puncturedDisk ε,
      HasSum (fun m : ℕ ↦ quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
          MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly a F s m))
        ((‖F s - F (s - z)‖ ^ 2 / quadR (surfaceFirstForm F s) z ^ 2) ^ a) ∧
      Summable (fun m : ℕ ↦ |quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
          MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly a F s m)|) ∧
      0 < ‖F s - F (s - z)‖ := by
  have hQ : IsPosDefForm (surfaceFirstForm F s) := (isPosDefForm_surfaceFirstForm_iff F s).mpr hreg
  obtain ⟨c₁, _, hc₁, _, hRbounds⟩ := hQ.quadR_norm_bounds
  obtain ⟨ε₀, hε₀, hnorm_sum⟩ := hasSum_norm_sq_cPoly hF
  obtain ⟨K₀, hK₀, ρ₀, hρ₀, hc₀⟩ := l1Norm_cPoly_le_of_analytic hF
  refine ⟨min ε₀ (min (1 / (2 * ρ₀)) (c₁ ^ 2 / (4 * A * K₀ * ρ₀ ^ 3 + 1))), by positivity,
    fun z hz ↦ ?_⟩
  rw [mem_puncturedDisk] at hz
  have hzne : z ≠ 0 := norm_pos_iff.mp hz.1
  have hRpos : 0 < quadR (surfaceFirstForm F s) z := hQ.quadR_pos hzne
  have hP2 : MvPolynomial.eval (fun i ↦ z i) (cPoly F s 2) =
      quadR (surfaceFirstForm F s) z ^ 2 := by
    rw [cPoly_two_eq_formPoly, eval_formPoly, hQ.quadR_sq]
  have hshift := (hasSum_nat_add_iff' 1).mpr (hnorm_sum z (hz.2.trans (min_le_left _ _)))
  rw [Finset.sum_range_one, zero_add, hP2] at hshift
  let w : ℕ → ℝ := fun k ↦
    MvPolynomial.eval (fun i ↦ z i) (cPoly F s (k + 3)) / quadR (surfaceFirstForm F s) z ^ 2
  have hw_sum : HasSum w (‖F s - F (s - z)‖ ^ 2 / quadR (surfaceFirstForm F s) z ^ 2 - 1) := by
    have hdiv := hshift.div_const (quadR (surfaceFirstForm F s) z ^ 2)
    rwa [sub_div, div_self (pow_ne_zero 2 hRpos.ne')] at hdiv
  have hw_abs : Summable (fun k ↦ |w k|) ∧ ∑' k, |w k| ≤ 1 / (2 * A) := by
    have hbk : ∀ k, |w k| ≤ (K₀ * ρ₀ ^ 3 / c₁ ^ 2) * ‖z‖ * (ρ₀ * ‖z‖) ^ k := fun k ↦ by
      rw [abs_div, abs_of_pos (pow_pos hRpos 2)]
      have hRsq : c₁ ^ 2 * ‖z‖ ^ 2 ≤ quadR (surfaceFirstForm F s) z ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hRbounds z).1 2
      have hnum : |MvPolynomial.eval (fun i ↦ z i) (cPoly F s (k + 3))| ≤
          K₀ * ρ₀ ^ 3 * ‖z‖ ^ 3 * (ρ₀ * ‖z‖) ^ k := by
        calc _ ≤ (cPoly F s (k + 3)).l1Norm * ‖z‖ ^ (k + 3) :=
              abs_eval_le_l1Norm (isHomogeneous_cPoly F s _) z
          _ ≤ (K₀ * ρ₀ ^ (k + 3)) * ‖z‖ ^ (k + 3) :=
            mul_le_mul_of_nonneg_right (hc₀ _) (by positivity)
          _ = _ := by rw [pow_add, pow_add, mul_pow]; ring
      have hcz : 0 < c₁ ^ 2 * ‖z‖ ^ 2 := mul_pos (pow_pos hc₁ 2) (pow_pos hz.1 2)
      calc _ ≤ (K₀ * ρ₀ ^ 3 * ‖z‖ ^ 3 * (ρ₀ * ‖z‖) ^ k) / (c₁ ^ 2 * ‖z‖ ^ 2) :=
            div_le_div₀ (by positivity) hnum hcz hRsq
        _ = _ := by have hz0 := hz.1.ne'; field_simp [hc₁.ne', hz0]
    have hq : ρ₀ * ‖z‖ ≤ 1 / 2 := by
      have hz1 : ‖z‖ ≤ 1 / (2 * ρ₀) := hz.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have := mul_le_mul_of_nonneg_left hz1 (by positivity : 0 ≤ ρ₀)
      have hs : ρ₀ * (1 / (2 * ρ₀)) = 1 / 2 := by field_simp [show ρ₀ ≠ 0 by linarith]
      linarith
    have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ ρ₀ * ‖z‖) (by linarith)
    have hsabs : Summable fun k ↦ |w k| :=
      (hgeom.mul_left _).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbk
    refine ⟨hsabs, ?_⟩
    calc ∑' k, |w k| ≤ (K₀ * ρ₀ ^ 3 / c₁ ^ 2) * ‖z‖ * (1 - ρ₀ * ‖z‖)⁻¹ := by
          rw [← tsum_geometric_of_lt_one (by positivity) (by linarith), ← tsum_mul_left]
          exact hsabs.tsum_le_tsum hbk (hgeom.mul_left _)
      _ ≤ (K₀ * ρ₀ ^ 3 / c₁ ^ 2) * ‖z‖ * 2 := by
          gcongr; rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      _ ≤ 1 / (2 * A) := by
          have hz2 : ‖z‖ ≤ c₁ ^ 2 / (4 * A * K₀ * ρ₀ ^ 3 + 1) :=
            hz.2.trans ((min_le_right _ _).trans (min_le_right _ _))
          have h2 : (K₀ * ρ₀ ^ 3 / c₁ ^ 2) * ‖z‖ * 2 ≤
              (2 * K₀ * ρ₀ ^ 3) / (4 * A * K₀ * ρ₀ ^ 3 + 1) := by
            calc _ ≤ (K₀ * ρ₀ ^ 3 / c₁ ^ 2) * (c₁ ^ 2 / (4 * A * K₀ * ρ₀ ^ 3 + 1)) * 2 := by gcongr
              _ = _ := by field_simp [hc₁.ne']
          have h3 : (2 * K₀ * ρ₀ ^ 3) / (4 * A * K₀ * ρ₀ ^ 3 + 1) ≤ 1 / (2 * A) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          linarith
  set u := ∑' k, w k with hu_def
  have hu_eq : 1 + u = ‖F s - F (s - z)‖ ^ 2 / quadR (surfaceFirstForm F s) z ^ 2 := by
    rw [hu_def, hw_sum.tsum_eq]; ring
  have hu_abs : |u| ≤ 1 / (2 * A) := by
    have hnorm_le : |u| ≤ ∑' k, |w k| := by
      rw [hu_def]
      simpa [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := w) (by simpa [Real.norm_eq_abs] using hw_abs.1)
    exact hnorm_le.trans hw_abs.2
  have hu_lt1 : |u| < 1 :=
    hu_abs.trans_lt ((by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith :
      1 / (2 * A) ≤ 1 / 2).trans_lt (by norm_num))
  have hnorm_pos : 0 < ‖F s - F (s - z)‖ := by
    have h1u : 0 < 1 + u := by linarith [(abs_lt.mp hu_lt1).1]
    have hsq : 0 < ‖F s - F (s - z)‖ ^ 2 := by
      rw [show ‖F s - F (s - z)‖ ^ 2 = (1 + u) * quadR (surfaceFirstForm F s) z ^ 2 by
        rw [hu_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hRpos.ne')]]; positivity
    exact norm_pos_iff.mpr fun h ↦ by simp [h] at hsq
  have hbin : HasSum (fun j : ℕ ↦ Ring.choose a j * u ^ j) ((1 + u) ^ a) := by
    have hball := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum
      (by rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hu_lt1)
    simpa [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
      using hball
  let t : ℕ → ℕ → ℝ := fun j m ↦
    MvPolynomial.eval (fun i ↦ z i) (cTailPowerPoly F s j m) /
      quadR (surfaceFirstForm F s) z ^ (2 * j)
  have ht0 : ∀ m : ℕ, t 0 m = if m = 0 then 1 else 0 := fun m ↦ by
    cases m <;> simp [t, cTailPowerPoly_zero_zero, cTailPowerPoly_zero_succ]
  have ht_rec : ∀ j m : ℕ, t (j + 1) m = ∑ k ∈ Finset.Icc 1 m, w (k - 1) * t j (m - k) := by
    intro j m
    simp only [t, cTailPowerPoly_succ, map_sum, map_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    simp only [w, show k - 1 + 3 = k + 2 by omega]
    rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add, ← mul_div_mul_comm]
  have hw_s : HasSum w u :=
    hu_def ▸ (Summable.of_norm (by simpa [Real.norm_eq_abs] using hw_abs.1)).hasSum
  have ht_ind := hasSum_power_series_cauchy w t u hw_s hw_abs.1 ht0 ht_rec
  have habs_prod : Summable fun p : ℕ × ℕ ↦ |Ring.choose a p.1 * t p.1 p.2| := by
    rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
    refine ⟨fun j ↦ by simp only [abs_mul]; exact (ht_ind j).2.1.mul_left _, ?_⟩
    refine (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) fun j ↦ ?_
    simp only [abs_mul, tsum_mul_left]
    calc |Ring.choose a j| * ∑' m, |t j m|
        ≤ A ^ j * (1 / (2 * A)) ^ j := mul_le_mul (hch j)
          ((ht_ind j).2.2.trans (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) hw_abs.2 j))
          (tsum_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ j := by rw [← mul_pow]; congr 1; field_simp [show A ≠ 0 by linarith]
  have hinner : ∀ m, (∑' j, Ring.choose a j * t j m) =
      quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
        MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly a F s m) := fun m ↦ by
    rw [tsum_eq_sum (s := Finset.range (m + 1)) fun j hj ↦ by
      simp [t, cTailPowerPoly_eq_zero_of_lt F s j m (by rw [Finset.mem_range] at hj; omega)]]
    rw [binomialHomogPoly_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [t, map_mul, map_pow, MvPolynomial.eval_C, hP2]
    have hpow : quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
        (quadR (surfaceFirstForm F s) z ^ 2) ^ (m - j) =
        (quadR (surfaceFirstForm F s) z ^ (2 * j))⁻¹ := by
      rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hRpos.ne', ← zpow_natCast, ← zpow_neg]
      congr 1; omega
    calc Ring.choose a j * (MvPolynomial.eval (fun i ↦ z i) (cTailPowerPoly F s j m) /
          quadR (surfaceFirstForm F s) z ^ (2 * j))
        = Ring.choose a j * (quadR (surfaceFirstForm F s) z ^ (2 * j))⁻¹ *
          MvPolynomial.eval (fun i ↦ z i) (cTailPowerPoly F s j m) := by ring
      _ = _ := by rw [← hpow]; ring
  have h2 : Summable fun p : ℕ × ℕ ↦ |Ring.choose a p.2 * t p.2 p.1| :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr habs_prod
  have h3 := (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mp h2
  have hs_abs_m : Summable fun m : ℕ ↦ |quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
      MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly a F s m)| :=
    h3.2.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ by
      rw [← hinner m]
      simpa [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun j ↦ Ring.choose a j * t j m)
          (by simpa [Real.norm_eq_abs] using h3.1 m)
  refine ⟨?_, hs_abs_m, hnorm_pos⟩
  have hsum_m : Summable fun m : ℕ ↦ quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
      MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly a F s m) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using hs_abs_m)
  rw [← hu_eq]
  have htsum : ∑' m : ℕ, quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
      MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly a F s m) = (1 + u) ^ a := by
    calc ∑' m : ℕ, quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
          MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly a F s m)
        = ∑' m, ∑' j, Ring.choose a j * t j m := tsum_congr fun m ↦ (hinner m).symm
      _ = ∑' j, ∑' m, Ring.choose a j * t j m := (tsum_comm_abs habs_prod).symm
      _ = ∑' j, Ring.choose a j * u ^ j := tsum_congr fun j ↦ by
          rw [tsum_mul_left, (ht_ind j).1.tsum_eq]
      _ = (1 + u) ^ a := hbin.tsum_eq
  exact htsum ▸ hsum_m.hasSum

/-- Convergence of `singleLayerKernelSeries` on a punctured disk around any analytic regular
surface point (eqs. (9)–(10)). -/
theorem singleLayerKernelSeries_converges {F : ℝ² → ℝ³} {s : ℝ²}
    (hF : AnalyticAt ℝ F s) (hreg : ParametricSurface.normalCross F s ≠ 0) :
    ∃ ε > 0, ∀ z ∈ puncturedDisk ε,
      4 * Real.pi * singleLayerKernel3D (F s) (F (s - z)) =
        (singleLayerKernelSeries F s hreg).fullKernel z := by
  have hQ : IsPosDefForm (surfaceFirstForm F s) := (isPosDefForm_surfaceFirstForm_iff F s).mpr hreg
  obtain ⟨ε, hε, hbin⟩ := hasSum_binomialHomogPoly hF hreg le_rfl
    (fun j ↦ by simpa using abs_choose_neg_half_le j)
  refine ⟨ε, hε, fun z hz ↦ ?_⟩
  obtain ⟨hsum, _, hnorm_pos⟩ := hbin z hz
  have hRpos : 0 < quadR (surfaceFirstForm F s) z := hQ.quadR_pos (ne_zero_of_mem_puncturedDisk hz)
  have hmul := hsum.mul_left (quadR (surfaceFirstForm F s) z)⁻¹
  have hlhs : (quadR (surfaceFirstForm F s) z)⁻¹ *
      (‖F s - F (s - z)‖ ^ 2 / quadR (surfaceFirstForm F s) z ^ 2) ^ (-1 / 2 : ℝ) =
      4 * Real.pi * singleLayerKernel3D (F s) (F (s - z)) := by
    rw [four_pi_mul_singleLayerKernel3D, Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ‖F s - F (s - z)‖ 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (quadR (surfaceFirstForm F s) z) 2, ← Real.rpow_mul hRpos.le]
    norm_num
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    field_simp [hRpos.ne', hnorm_pos.ne']
  rw [hlhs] at hmul
  rw [SingularKernelSeries.fullKernel_def, ← hmul.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [SingularKernelSeries.term_def]
  simp only [singleLayerKernelSeries_Q, singleLayerKernelSeries_m₁, singleLayerKernelSeries_poly,
    Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.cast_zero, add_zero]
  rw [← mul_assoc]; congr 1
  rw [show (-2 * (((m + 1 : ℕ) : ℤ)) + 1 : ℤ) = (-1 : ℤ) + (-2 * (m : ℤ)) by push_cast; ring,
    zpow_add₀ hRpos.ne', zpow_neg_one]

/-- Convergence of `doubleLayerKernelSeries` on a punctured disk around any analytic regular
surface point (eqs. (16)–(17)). -/
theorem doubleLayerKernelSeries_converges {F : ℝ² → ℝ³} {s : ℝ²}
    (hF : AnalyticAt ℝ F s) (hreg : ParametricSurface.normalCross F s ≠ 0) :
    ∃ ε > 0, ∀ z ∈ puncturedDisk ε,
      4 * Real.pi * weightedDoubleLayerKernel F s (s - z) =
        (doubleLayerKernelSeries F s hreg).fullKernel z := by
  have hQ : IsPosDefForm (surfaceFirstForm F s) := (isPosDefForm_surfaceFirstForm_iff F s).mpr hreg
  obtain ⟨ε₁, hε₁, hbin⟩ :=
    hasSum_binomialHomogPoly hF hreg one_le_two abs_choose_neg_three_halves_le
  obtain ⟨ε₂, hε₂, hnum⟩ := hasSum_tripleProd_dPoly hF
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz ↦ ?_⟩
  rw [mem_puncturedDisk] at hz
  obtain ⟨hsum_b, habs_b, _⟩ := hbin z (mem_puncturedDisk.mpr ⟨hz.1, hz.2.trans (min_le_left _ _)⟩)
  obtain ⟨hsum_n, habs_n⟩ := hnum z (hz.2.trans (min_le_right _ _))
  have hRpos : 0 < quadR (surfaceFirstForm F s) z := hQ.quadR_pos (norm_pos_iff.mp hz.1)
  have hP2 : MvPolynomial.eval (fun i ↦ z i) (cPoly F s 2) =
      quadR (surfaceFirstForm F s) z ^ 2 := by
    rw [cPoly_two_eq_formPoly, eval_formPoly, hQ.quadR_sq]
  have hinv3 : (quadR (surfaceFirstForm F s) z ^ 3)⁻¹ *
      (‖F s - F (s - z)‖ ^ 2 / quadR (surfaceFirstForm F s) z ^ 2) ^ (-3 / 2 : ℝ) =
      (‖F s - F (s - z)‖ ^ 3)⁻¹ := by
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ‖F s - F (s - z)‖ 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (quadR (surfaceFirstForm F s) z) 2, ← Real.rpow_mul hRpos.le]
    norm_num; field_simp [pow_ne_zero 3 hRpos.ne']
  have hsum_b3 := hsum_b.mul_left (quadR (surfaceFirstForm F s) z ^ 3)⁻¹
  rw [hinv3] at hsum_b3
  have habs_b3 : Summable fun m : ℕ ↦ |(quadR (surfaceFirstForm F s) z ^ 3)⁻¹ *
      (quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
        MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly (-3 / 2) F s m))| := by
    rw [show (fun m : ℕ ↦ |(quadR (surfaceFirstForm F s) z ^ 3)⁻¹ *
          (quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
            MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly (-3 / 2) F s m))|) =
        fun m : ℕ ↦ |(quadR (surfaceFirstForm F s) z ^ 3)⁻¹| *
          |quadR (surfaceFirstForm F s) z ^ (-2 * (m : ℤ)) *
            MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly (-3 / 2) F s m)| from
      funext fun m ↦ abs_mul _ _]
    exact habs_b.mul_left _
  obtain ⟨hprod, _, _⟩ := hasSum_cauchyProd hsum_n hsum_b3 habs_n habs_b3
  have hlhs : tripleProd (F s - F (s - z)) (ParametricSurface.paramTangent F (s - z) 0)
        (ParametricSurface.paramTangent F (s - z) 1) * (‖F s - F (s - z)‖ ^ 3)⁻¹ =
      4 * Real.pi * weightedDoubleLayerKernel F s (s - z) := by
    rw [four_pi_mul_weightedDoubleLayerKernel, div_eq_mul_inv, ParametricSurface.normalCross_def,
      ← tripleProd_def]
  rw [hlhs] at hprod
  rw [SingularKernelSeries.fullKernel_def, ← hprod.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [SingularKernelSeries.term_def]
  simp only [doubleLayerKernelSeries_Q, doubleLayerKernelSeries_m₁, doubleLayerKernelSeries_poly,
    Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, map_sum, map_mul, map_pow, hP2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow : quadR (surfaceFirstForm F s) z ^ (-2 * (((m + 1 : ℕ) : ℤ) + (1 : ℕ)) + 1) *
      (quadR (surfaceFirstForm F s) z ^ 2) ^ r =
      (quadR (surfaceFirstForm F s) z ^ 3)⁻¹ *
        quadR (surfaceFirstForm F s) z ^ (-2 * ((m - r : ℕ) : ℤ)) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hRpos.ne', ← zpow_natCast _ 3, ← zpow_neg,
      ← zpow_add₀ hRpos.ne']
    congr 1; omega
  calc _ = ((quadR (surfaceFirstForm F s) z ^ 3)⁻¹ *
          quadR (surfaceFirstForm F s) z ^ (-2 * ((m - r : ℕ) : ℤ))) *
        MvPolynomial.eval (fun i ↦ z i) (dPoly F s (r + 2)) *
        MvPolynomial.eval (fun i ↦ z i) (binomialHomogPoly (-3 / 2) F s (m - r)) := by ring
    _ = _ := by rw [← hpow]; ring

/-! ### Section 5: Remark 1 (Flat Geometry) & Curved Analytic Surface Witness -/

private lemma hasFDerivAt_affine (c : ℝ³) (L : ℝ² →L[ℝ] ℝ³) (t : ℝ²) :
    HasFDerivAt (fun x ↦ c + L x) L t := by
  convert (hasFDerivAt_const c t).fun_add L.hasFDerivAt using 1
  ext x; simp

/-- For an affine map `F(t) = c + L t`, all Taylor coefficients of order `≥ 2` vanish. -/
theorem affine_taylorVectorCoeff_eq_zero (c : ℝ³) (L : ℝ² →L[ℝ] ℝ³) (s : ℝ²)
    {α₁ α₂ : ℕ} (h : 2 ≤ α₁ + α₂) : taylorVectorCoeff (fun t ↦ c + L t) s α₁ α₂ = 0 := by
  have hfd : fderiv ℝ (fun t ↦ c + L t) = fun _ ↦ L :=
    funext fun t ↦ (hasFDerivAt_affine c L t).fderiv
  have hzero : ∀ n : ℕ, 2 ≤ n → iteratedFDeriv ℝ n (fun t ↦ c + L t) s = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    ext v; rw [iteratedFDeriv_succ_apply_right, hfd,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; simp
  rw [taylorVectorCoeff_def, hzero (α₁ + α₂) h]; simp

lemma affine_cPoly_eq_zero (c : ℝ³) (L : ℝ² →L[ℝ] ℝ³) (s : ℝ²) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    cPoly (fun t ↦ c + L t) s ℓ = 0 := by
  rw [cPoly_def]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hc0 : cCoeff (fun t ↦ c + L t) s (ℓ - k) k = 0 := by
    rw [cCoeff_def]; refine Finset.sum_eq_zero fun β₁ hβ₁ ↦ Finset.sum_eq_zero fun β₂ hβ₂ ↦ ?_
    split_ifs with hcond
    · have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hβ₁' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ₁)
      have hβ₂' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ₂)
      by_cases h1 : 2 ≤ β₁ + β₂
      · rw [affine_taylorVectorCoeff_eq_zero c L s h1, inner_zero_left]
      · rw [affine_taylorVectorCoeff_eq_zero c L s (by omega : 2 ≤ (ℓ - k - β₁) + (k - β₂)),
          inner_zero_right]
    · rfl
  simp [hc0]

lemma affine_dPoly_eq_zero (c : ℝ³) (L : ℝ² →L[ℝ] ℝ³) (s : ℝ²) (ℓ : ℕ) :
    dPoly (fun t ↦ c + L t) s ℓ = 0 := by
  match ℓ with
  | 0 => exact dPoly_zero _ _
  | 1 => exact dPoly_one _ _
  | ℓ + 2 =>
    rw [dPoly_def]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hd0 : dCoeff (fun t ↦ c + L t) s (ℓ + 2 - k) k = 0 := by
      rw [dCoeff_def, neg_eq_zero]
      refine Finset.sum_eq_zero fun β₁ hβ₁ ↦ Finset.sum_eq_zero fun β₂ hβ₂ ↦
        Finset.sum_eq_zero fun γ₁ hγ₁ ↦ Finset.sum_eq_zero fun γ₂ hγ₂ ↦ ?_
      split_ifs
      · have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hβ₁' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ₁)
        have hβ₂' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ₂)
        have hγ₁' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hγ₁)
        have hγ₂' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hγ₂)
        by_cases hb : 2 ≤ β₁ + β₂
        · simp [affine_taylorVectorCoeff_eq_zero c L s hb, tripleProd_def]
        · by_cases hg : 1 ≤ γ₁ + γ₂
          · simp [affine_taylorVectorCoeff_eq_zero c L s (by omega : 2 ≤ (γ₁ + 1) + γ₂),
              tripleProd_def]
          · simp [affine_taylorVectorCoeff_eq_zero c L s
              (by omega : 2 ≤ (ℓ + 2 - k - β₁ - γ₁) + (k - β₂ - γ₂ + 1)), tripleProd_def]
      · rfl
    simp [hd0]

/-- Regularity (`normalCross ≠ 0`) of an affine parametrization `t ↦ c + L t` with injective `L`. -/
lemma affine_normalCross_ne_zero (c : ℝ³) (L : ℝ² →L[ℝ] ℝ³)
    (hinj : Function.Injective L) (s : ℝ²) :
    ParametricSurface.normalCross (fun t ↦ c + L t) s ≠ 0 := by
  let F := fun t ↦ c + L t
  have hfd : fderiv ℝ F s = L := (hasFDerivAt_affine c L s).fderiv
  exact (ParametricSurface.surfaceAreaElement_ne_zero_iff F s).mp
    ((ParametricSurface.surfaceAreaElement_ne_zero_iff_injective_fderiv F s).mpr (hfd ▸ hinj))

/-- **Remark 1 (Flat Geometry Linear Parametrization)**: for `F(t) = c + L t` with injective `L`,
`𝒦_{s,1}` matches `4π 𝒢_s` exactly (`ρ_sub ≡ 0`, `ρ_div ≡ 1`). -/
theorem remark1_flat_singleLayer_exact (c : ℝ³) (L : ℝ² →L[ℝ] ℝ³)
    (hinj : Function.Injective L) (s : ℝ²) :
    let F := fun t ↦ c + L t
    let K := singleLayerKernelSeries F s (affine_normalCross_ne_zero c L hinj s)
    (∀ z : ℝ², z ≠ 0 → K.truncKernel 1 z = 4 * Real.pi * singleLayerKernel3D (F s) (F (s - z))) ∧
    (∀ z : ℝ², K.subRegularized 1 z = 0) ∧
    (∀ z : ℝ², K.divRegularized 1 z = 1) := by
  intro F K
  have hreg : ParametricSurface.normalCross F s ≠ 0 := affine_normalCross_ne_zero c L hinj s
  have hfd : fderiv ℝ F s = L := (hasFDerivAt_affine c L s).fderiv
  have hQ : IsPosDefForm (surfaceFirstForm F s) := (isPosDefForm_surfaceFirstForm_iff F s).mpr hreg
  have htail : ∀ j m : ℕ, 1 ≤ m → cTailPowerPoly F s j m = 0 := by
    intro j; induction j with
    | zero =>
      intro m hm
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
      exact cTailPowerPoly_zero_succ F s m'
    | succ j _ =>
      intro m _; rw [cTailPowerPoly_succ]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [affine_cPoly_eq_zero c L s (by have := (Finset.mem_Icc.mp hk).1; omega), zero_mul]
  have hterm0 : ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ z : ℝ², K.term ℓ z = 0 := fun ℓ hℓ z ↦ by
    have hp : K.poly ℓ = 0 := by
      simp only [K, singleLayerKernelSeries_poly, show ℓ ≠ 0 by omega, ite_false,
        binomialHomogPoly_def]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [htail j (ℓ - 1) (by omega), mul_zero]
    simp [SingularKernelSeries.term_def, hp]
  have hfull : ∀ z : ℝ², K.fullKernel z = K.truncKernel 1 z := fun z ↦ by
    rw [SingularKernelSeries.fullKernel_def, SingularKernelSeries.truncKernel_def, Finset.Icc_self,
      Finset.sum_singleton, tsum_eq_single 0]
    exact fun k hk ↦ hterm0 (k + 1) (by omega) z
  refine ⟨fun z hz ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [SingularKernelSeries.truncKernel_def, Finset.Icc_self, Finset.sum_singleton,
      ← gTerm1_eq_term_one, gTerm1_def, zpow_neg_one, four_pi_mul_singleLayerKernel3D]
    congr 1
    have hsub : F s - F (s - z) = L z := by simp [F, map_sub]
    have hRsq : quadR (surfaceFirstForm F s) z ^ 2 = ‖L z‖ ^ 2 := by
      rw [hQ.quadR_sq, surfaceFirstForm_eval, hfd]
    rw [hsub]; nlinarith [hQ.quadR_pos hz, norm_nonneg (L z)]
  · rw [SingularKernelSeries.subRegularized_def]; split_ifs
    · rfl
    · rw [hfull, sub_self]
  · rw [SingularKernelSeries.divRegularized_def]; split_ifs with hz
    · rfl
    · have htne : K.truncKernel 1 z ≠ 0 := by
        rw [SingularKernelSeries.truncKernel_def, Finset.Icc_self, Finset.sum_singleton,
          ← gTerm1_eq_term_one, gTerm1_def, zpow_neg_one]
        exact inv_ne_zero (hQ.quadR_ne_zero hz)
      rw [hfull, div_self htne]

/-- Non-degenerate curved analytic surface witness `F(x, y) = (x, y, x² + x y + y²)`. -/
def curvedWitnessSurface (p : ℝ²) : ℝ³ := quadGraph 1 1 1 p

/-- Base point `s = (1/2, 1/3)` for the curved analytic surface witness. -/
noncomputable def curvedWitnessPoint : ℝ² := mkVec2 (1 / 2) (1 / 3)

theorem curvedWitness_analyticAt : AnalyticAt ℝ curvedWitnessSurface curvedWitnessPoint := by
  have heq : curvedWitnessSurface = fun p : ℝ² ↦
      p 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      p 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (p 0 ^ 2 + p 0 * p 1 + p 1 ^ 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext p i; fin_cases i <;>
      simp [curvedWitnessSurface, quadGraph_def, EuclideanSpace.single]
  rw [heq]
  have h0 : AnalyticAt ℝ (fun p : ℝ² ↦ p 0) curvedWitnessPoint :=
    (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).analyticAt _
  have h1 : AnalyticAt ℝ (fun p : ℝ² ↦ p 1) curvedWitnessPoint :=
    (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).analyticAt _
  exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add
    ((((h0.pow 2).add (h0.mul h1)).add (h1.pow 2)).smul analyticAt_const)

theorem curvedWitness_normalCross_ne_zero :
    ParametricSurface.normalCross curvedWitnessSurface curvedWitnessPoint ≠ 0 := fun h ↦ by
  have h2 := congrArg (fun v : ℝ³ ↦ v 2) h
  rw [show curvedWitnessSurface = quadGraph 1 1 1 from rfl, normalCross_quadGraph] at h2
  simp at h2

theorem curvedWitness_firstForm_b_ne_zero :
    (surfaceFirstForm curvedWitnessSurface curvedWitnessPoint).b ≠ 0 := by
  rw [surfaceFirstForm_b, ParametricSurface.firstFundForm_apply,
    show curvedWitnessSurface = quadGraph 1 1 1 from rfl,
    paramTangent_quadGraph_zero, paramTangent_quadGraph_one,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, curvedWitnessPoint]; norm_num

private lemma curvedWitness_taylor_20 :
    taylorVectorCoeff curvedWitnessSurface curvedWitnessPoint 2 0 = WithLp.toLp 2 ![0, 0, 1] := by
  have hpt : (fun t ↦ ParametricSurface.paramTangent curvedWitnessSurface t 0) =
      fun t ↦ WithLp.toLp 2 ![1, 0, 2 * t 0 + t 1] := by
    ext t i; rw [show curvedWitnessSurface = quadGraph 1 1 1 from rfl, paramTangent_quadGraph_zero]
    fin_cases i <;> simp
  have hd : HasFDerivAt (fun t : ℝ² ↦ WithLp.toLp 2 ![1, 0, 2 * t 0 + t 1])
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![(0 : ℝ² →L[ℝ] ℝ), (0 : ℝ² →L[ℝ] ℝ),
          (2 : ℝ) • EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ) +
            EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)])) curvedWitnessPoint := by
    have h0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).hasFDerivAt (x := curvedWitnessPoint)
    have h1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).hasFDerivAt (x := curvedWitnessPoint)
    have hpi : HasFDerivAt (fun t : ℝ² ↦ ![1, 0, 2 * t 0 + t 1])
        (ContinuousLinearMap.pi ![(0 : ℝ² →L[ℝ] ℝ), (0 : ℝ² →L[ℝ] ℝ),
          (2 : ℝ) • EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ) +
            EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)]) curvedWitnessPoint := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact hasFDerivAt_const _ _
      · exact hasFDerivAt_const _ _
      · exact (h0.const_mul 2).add h1
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp _ hpi
  have h1 :=
    taylorVectorCoeff_paramTangent_zero curvedWitness_analyticAt.choose_spec.choose_spec 1 0
  rw [taylorVectorCoeff_one_zero, ParametricSurface.paramTangent_def, hpt, hd.fderiv] at h1
  ext i; have hi := congrArg (fun v : ℝ³ ↦ v i) h1
  fin_cases i <;> simp [EuclideanSpace.single] at hi ⊢ <;> linarith

private lemma curvedWitness_taylor_11 :
    taylorVectorCoeff curvedWitnessSurface curvedWitnessPoint 1 1 = WithLp.toLp 2 ![0, 0, 1] := by
  have hpt : (fun t ↦ ParametricSurface.paramTangent curvedWitnessSurface t 1) =
      fun t ↦ WithLp.toLp 2 ![0, 1, t 0 + 2 * t 1] := by
    ext t i; rw [show curvedWitnessSurface = quadGraph 1 1 1 from rfl, paramTangent_quadGraph_one]
    fin_cases i <;> simp
  have hd : HasFDerivAt (fun t : ℝ² ↦ WithLp.toLp 2 ![0, 1, t 0 + 2 * t 1])
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![(0 : ℝ² →L[ℝ] ℝ), (0 : ℝ² →L[ℝ] ℝ),
          EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ) +
            (2 : ℝ) • EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)])) curvedWitnessPoint := by
    have h0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).hasFDerivAt (x := curvedWitnessPoint)
    have h1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).hasFDerivAt (x := curvedWitnessPoint)
    have hpi : HasFDerivAt (fun t : ℝ² ↦ ![0, 1, t 0 + 2 * t 1])
        (ContinuousLinearMap.pi ![(0 : ℝ² →L[ℝ] ℝ), (0 : ℝ² →L[ℝ] ℝ),
          EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ) +
            (2 : ℝ) • EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)]) curvedWitnessPoint := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact hasFDerivAt_const _ _
      · exact hasFDerivAt_const _ _
      · exact h0.add (h1.const_mul 2)
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp _ hpi
  have h1 := taylorVectorCoeff_paramTangent_one curvedWitness_analyticAt.choose_spec.choose_spec 1 0
  rw [taylorVectorCoeff_one_zero, ParametricSurface.paramTangent_def, hpt, hd.fderiv] at h1
  ext i; have hi := congrArg (fun v : ℝ³ ↦ v i) h1
  fin_cases i <;> simp [EuclideanSpace.single] at hi ⊢ <;> linarith

theorem curvedWitness_cPoly_three_ne_zero :
    cPoly curvedWitnessSurface curvedWitnessPoint 3 ≠ 0 := fun h ↦ by
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ (mkVec2 1 0) i)) h
  rw [cPoly_def, map_sum] at hev
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, map_zero, mkVec2_apply_zero, mkVec2_apply_one, one_pow, zero_pow,
    mul_zero, add_zero, zero_add, mul_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, one_ne_zero] at hev
  rw [cCoeff_def] at hev
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceSub,
    Nat.sub_self, Nat.reduceAdd, Nat.reduceLeDiff, and_self, and_false, false_and, ite_true,
    ite_false, add_zero, taylorVectorCoeff_one_zero, curvedWitness_taylor_20] at hev
  rw [show curvedWitnessSurface = quadGraph 1 1 1 from rfl, paramTangent_quadGraph_zero,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hev
  simp [dotProduct, Fin.sum_univ_three, curvedWitnessPoint] at hev; norm_num at hev

theorem curvedWitness_dPoly_two_ne_zero :
    dPoly curvedWitnessSurface curvedWitnessPoint 2 ≠ 0 := fun h ↦ by
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ (mkVec2 1 0) i)) h
  rw [dPoly_def, map_sum] at hev
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, map_zero, mkVec2_apply_zero, mkVec2_apply_one, one_pow, zero_pow,
    mul_zero, add_zero, zero_add, mul_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, one_ne_zero] at hev
  rw [dCoeff_def] at hev
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceSub,
    Nat.sub_self, Nat.reduceAdd, Nat.reduceLeDiff, ite_true, ite_false, add_zero,
    taylorVectorCoeff_one_zero, taylorVectorCoeff_zero_one, curvedWitness_taylor_20,
    curvedWitness_taylor_11] at hev
  rw [show curvedWitnessSurface = quadGraph 1 1 1 from rfl, paramTangent_quadGraph_zero,
    paramTangent_quadGraph_one] at hev
  simp [tripleProd_eq_det, Matrix.det_fin_three, curvedWitnessPoint] at hev; norm_num at hev

theorem curvedWitness_singleLayer_hasExpGrowth :
    (singleLayerKernelSeries curvedWitnessSurface curvedWitnessPoint
      curvedWitness_normalCross_ne_zero).HasExpGrowth :=
  singleLayerKernelSeries_hasExpGrowth curvedWitness_analyticAt curvedWitness_normalCross_ne_zero

theorem curvedWitness_doubleLayer_hasExpGrowth :
    (doubleLayerKernelSeries curvedWitnessSurface curvedWitnessPoint
      curvedWitness_normalCross_ne_zero).HasExpGrowth :=
  doubleLayerKernelSeries_hasExpGrowth curvedWitness_analyticAt curvedWitness_normalCross_ne_zero

private lemma curvedWitness_taylor_02 :
    taylorVectorCoeff curvedWitnessSurface curvedWitnessPoint 0 2 = WithLp.toLp 2 ![0, 0, 1] := by
  have hpt : (fun t ↦ ParametricSurface.paramTangent curvedWitnessSurface t 1) =
      fun t ↦ WithLp.toLp 2 ![0, 1, t 0 + 2 * t 1] := by
    ext t i; rw [show curvedWitnessSurface = quadGraph 1 1 1 from rfl, paramTangent_quadGraph_one]
    fin_cases i <;> simp
  have hd : HasFDerivAt (fun t : ℝ² ↦ WithLp.toLp 2 ![0, 1, t 0 + 2 * t 1])
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![(0 : ℝ² →L[ℝ] ℝ), (0 : ℝ² →L[ℝ] ℝ),
          EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ) +
            (2 : ℝ) • EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)])) curvedWitnessPoint := by
    have h0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).hasFDerivAt (x := curvedWitnessPoint)
    have h1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).hasFDerivAt (x := curvedWitnessPoint)
    have hpi : HasFDerivAt (fun t : ℝ² ↦ ![0, 1, t 0 + 2 * t 1])
        (ContinuousLinearMap.pi ![(0 : ℝ² →L[ℝ] ℝ), (0 : ℝ² →L[ℝ] ℝ),
          EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ) +
            (2 : ℝ) • EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)]) curvedWitnessPoint := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact hasFDerivAt_const _ _
      · exact hasFDerivAt_const _ _
      · exact h0.add (h1.const_mul 2)
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp _ hpi
  have h1 := taylorVectorCoeff_paramTangent_one curvedWitness_analyticAt.choose_spec.choose_spec 0 1
  rw [taylorVectorCoeff_zero_one, ParametricSurface.paramTangent_def, hpt, hd.fderiv] at h1
  ext i; have hi := congrArg (fun v : ℝ³ ↦ v i) h1
  fin_cases i <;> simp [EuclideanSpace.single] at hi ⊢ <;> linarith

/-- Explicit quadratic evaluation
`dPoly curvedWitnessSurface curvedWitnessPoint 2 (z) = z₀² + z₀ z₁ + z₁²`. -/
theorem curvedWitness_dPoly_two_eval (z : ℝ²) :
    MvPolynomial.eval (fun i ↦ z i) (dPoly curvedWitnessSurface curvedWitnessPoint 2) =
      z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 := by
  have h20 : dCoeff curvedWitnessSurface curvedWitnessPoint 2 0 = 1 := by
    rw [dCoeff_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceSub,
      Nat.sub_self, Nat.reduceAdd, Nat.reduceLeDiff, ite_true, ite_false, add_zero,
      taylorVectorCoeff_one_zero, taylorVectorCoeff_zero_one, curvedWitness_taylor_20,
      curvedWitness_taylor_11]
    rw [show curvedWitnessSurface = quadGraph 1 1 1 from rfl, paramTangent_quadGraph_zero,
      paramTangent_quadGraph_one]
    simp [tripleProd_eq_det, Matrix.det_fin_three, curvedWitnessPoint]; norm_num
  have h11 : dCoeff curvedWitnessSurface curvedWitnessPoint 1 1 = 1 := by
    rw [dCoeff_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, Nat.reduceAdd, Nat.reduceLeDiff, ite_true, ite_false, add_zero,
      taylorVectorCoeff_one_zero, taylorVectorCoeff_zero_one, curvedWitness_taylor_20,
      curvedWitness_taylor_11, curvedWitness_taylor_02]
    rw [show curvedWitnessSurface = quadGraph 1 1 1 from rfl, paramTangent_quadGraph_zero,
      paramTangent_quadGraph_one]
    simp [tripleProd_eq_det, Matrix.det_fin_three, curvedWitnessPoint]
  have h02 : dCoeff curvedWitnessSurface curvedWitnessPoint 0 2 = 1 := by
    rw [dCoeff_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceSub,
      Nat.sub_self, Nat.reduceAdd, Nat.reduceLeDiff, ite_true, ite_false, add_zero,
      taylorVectorCoeff_one_zero, taylorVectorCoeff_zero_one, curvedWitness_taylor_11,
      curvedWitness_taylor_02]
    rw [show curvedWitnessSurface = quadGraph 1 1 1 from rfl, paramTangent_quadGraph_zero,
      paramTangent_quadGraph_one]
    simp [tripleProd_eq_det, Matrix.det_fin_three, curvedWitnessPoint]; norm_num
  rw [dPoly_def, map_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp [h20, h11, h02]

/-- Positivity of `dPoly curvedWitnessSurface curvedWitnessPoint 2` away from `0`. -/
theorem curvedWitness_dPoly_two_pos {z : ℝ²} (hz : z ≠ 0) :
    0 < MvPolynomial.eval (fun i ↦ z i) (dPoly curvedWitnessSurface curvedWitnessPoint 2) := by
  rw [curvedWitness_dPoly_two_eval]
  have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hz (by ext i; fin_cases i <;> simp [h.1, h.2])
  have hsq : z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 = (z 0 + z 1 / 2) ^ 2 + 3 / 4 * z 1 ^ 2 := by ring
  rw [hsq]
  rcases hne with h0 | h1
  · by_cases h1' : z 1 = 0
    · rw [h1']; simp only [zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]; positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

end Papers.arxiv_2203_11538

end
