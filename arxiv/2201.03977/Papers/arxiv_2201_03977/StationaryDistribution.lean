module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Barbara Martinucci,
   Serena Spina, "Continuous-time multi-type Ehrenfest model and related Ornstein-Uhlenbeck
   diffusion on a star graph", arXiv:2201.03977v1, https://arxiv.org/abs/2201.03977, DOI:
   https://doi.org/10.1002/mma.8123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2201_03977.Lumpability

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Central

/-!
# Stationary Distribution, Generating Function, Moments, and Entropy (`arXiv:2201.03977v1`, Sec. 4)

Steady-state analysis of the continuous-time multi-type Ehrenfest model: hypergeometric
normalization `gVal`, stationary distribution `stationaryProb`, continuous-time Markov chain
ergodic convergence of `marginalProb` and `sumJointProb`, Gauss hypergeometric formula for the
asymptotic probability generating function `stationaryPGF`, symmetric ($\varrho = 1$) binomial and
classical Ehrenfest folding relations, closed-form stationary moments, and Shannon entropy.

## Main declarations

* `Papers.arxiv_2201_03977.gVal`, `Papers.arxiv_2201_03977.gVal_eq_inv_sum`,
  `Papers.arxiv_2201_03977.gVal_pos`, `Papers.arxiv_2201_03977.gVal_le_one`,
  `Papers.arxiv_2201_03977.gVal_one`: normalization $g(\varrho, N)$ and its $\varrho = 1$ value.
* `Papers.arxiv_2201_03977.stationaryProb`, `Papers.arxiv_2201_03977.sum_stationaryProb_eq_one`,
  `Papers.arxiv_2201_03977.vecMul_marginalGenerator_stationaryProb`,
  `Papers.arxiv_2201_03977.isPrimitive_uniformizedChain_marginalGenerator`,
  `Papers.arxiv_2201_03977.tendsto_marginalProb`,
  `Papers.arxiv_2201_03977.tendsto_sumJointProb`.
* `Papers.arxiv_2201_03977.stationaryPGF`, `Papers.arxiv_2201_03977.tendsto_probGenFun`,
  `Papers.arxiv_2201_03977.stationaryPGF_eq_hypergeometric`.
* `Papers.arxiv_2201_03977.stationaryProb_one_eq`,
  `Papers.arxiv_2201_03977.stationaryProb_one_eq_binom_decomp`,
  `Papers.arxiv_2201_03977.classicalEhrenfestProb`,
  `Papers.arxiv_2201_03977.ehrenfestNormConst`,
  `Papers.arxiv_2201_03977.stationaryProb_one_eq_classicalEhrenfest`,
  `Papers.arxiv_2201_03977.sum_classicalEhrenfestProb_div_ehrenfestNormConst`,
  `Papers.arxiv_2201_03977.ehrenfestNormConst_mul_sum_ne_one`.
* `Papers.arxiv_2201_03977.statMeanFormula`, `Papers.arxiv_2201_03977.statVarFormula`,
  `Papers.arxiv_2201_03977.statCVFormula`,
  `Papers.arxiv_2201_03977.statMeanFormula_eq_sum_stationaryProb`,
  `Papers.arxiv_2201_03977.statVarFormula_eq_sum_stationaryProb`,
  `Papers.arxiv_2201_03977.statMeanFormula_one`, `Papers.arxiv_2201_03977.statVarFormula_one`,
  `Papers.arxiv_2201_03977.statCVFormula_one`, `Papers.arxiv_2201_03977.stationaryPMF`,
  `Papers.arxiv_2201_03977.stationaryEntropy`,
  `Papers.arxiv_2201_03977.stationaryEntropy_nonneg`,
  `Papers.arxiv_2201_03977.stationaryEntropy_le_log`.

## Source correspondence

Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 4
(lines 896–1138, 1289–1301) and Appendix A (lines 2622–2812):
* , , , ,
  : `gVal`, `stationaryProb`, `stationaryProb_zero`, `tendsto_marginalProb`.
* , : `stationaryPGF`, `tendsto_probGenFun`,
  `stationaryPGF_eq_hypergeometric`.
* , , : `gVal_one`,
  `stationaryProb_one_eq`, `stationaryProb_one_eq_binom_decomp`, `four_pow_eq_choose_add_two_sum`,
  `sum_stationaryProb_one_closed_form`, `classicalEhrenfestProb`, `ehrenfestNormConst`,
  `stationaryProb_one_eq_classicalEhrenfest`.
* , , and steady-state entropy (lines 1289–1300):
  `statMeanFormula`, `statVarFormula`, `statCVFormula`, `statMeanFormula_one`,
  `statVarFormula_one`, `statCVFormula_one`, `stationaryPMF`, `stationaryEntropy`.

## Formalization Notes

* In Remark 4.3 (, lines 1055–1060), $c(\lambda, N)$ in line 1060 equals
  $1 + \binom{2N}{N} 4^{-N} = \sum_{j=-N}^0 \widetilde{q}_j + \sum_{j=0}^N \widetilde{q}_j$, acting
  as the denominator in $\rho(k) = (\widetilde{q}_k + \widetilde{q}_{-k}) / c(\lambda, N)$ (line
  1064). Normalization holds with division (`sum_classicalEhrenfestProb_div_ehrenfestNormConst`),
  whereas the product in line 1055 equals $(1 + \binom{2N}{N} 4^{-N})^2 \ne 1$ for $N \ge 1$
  (`ehrenfestNormConst_mul_sum_ne_one`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_03977

open Filter Polynomial Real
open scoped BigOperators Matrix Topology

/-! ### 1. Hypergeometric normalization and stationary distribution -/

section StationaryCarrier

/-- Reciprocal Gauss hypergeometric normalization
$g(\varrho, N) = ({}_2F_1(-N, 1; 1 + N; -\varrho))^{-1}$. -/
def gVal (rho : ℝ) (N : ℕ) : ℝ :=
  (ordinaryHypergeometric (-N : ℝ) 1 (1 + N : ℝ) (-rho))⁻¹

/-- Definitional expansion of `gVal`. -/
theorem gVal_def (rho : ℝ) (N : ℕ) :
    gVal rho N = (ordinaryHypergeometric (-N : ℝ) 1 (1 + N : ℝ) (-rho))⁻¹ := by rfl

private lemma choose_two_mul_step {N m : ℕ} (hm : m ≤ N) :
    (Nat.choose (2 * N) (N + (m + 1)) : ℝ) * ((N + m + 1 : ℕ) : ℝ) =
      (Nat.choose (2 * N) (N + m) : ℝ) * ((N - m : ℕ) : ℝ) := by
  have h1 := Nat.choose_succ_right_eq (2 * N) (N + m)
  rw [show 2 * N - (N + m) = N - m by omega] at h1
  exact_mod_cast (by simpa [Nat.add_assoc] using h1 :
    Nat.choose (2 * N) (N + (m + 1)) * (N + m + 1) = Nat.choose (2 * N) (N + m) * (N - m))

private lemma ascPochhammer_neg_nat_div_eq_choose_div {A B m : ℕ} (hm : m ≤ A) :
    (ascPochhammer ℝ m).eval (-((A : ℕ) : ℝ)) /
      (ascPochhammer ℝ m).eval ((B + 1 : ℕ) : ℝ) * (-1) ^ m =
      (Nat.choose (A + B) (B + m) : ℝ) / (Nat.choose (A + B) B : ℝ) := by
  induction m with
  | zero =>
    have hc : (Nat.choose (A + B) B : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos (show B ≤ A + B by omega))).ne'
    simp [div_self hc]
  | succ r ih =>
    have hr : r ≤ A := Nat.le_of_succ_le hm
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    have h1 := Nat.choose_succ_right_eq (A + B) (B + r)
    rw [show A + B - (B + r) = A - r by omega] at h1
    have hch : (Nat.choose (A + B) (B + (r + 1)) : ℝ) * (((B + 1 : ℕ) : ℝ) + (r : ℝ)) =
        (Nat.choose (A + B) (B + r) : ℝ) * ((A - r : ℕ) : ℝ) := by
      have h1r : ((Nat.choose (A + B) (B + r + 1) * (B + r + 1) : ℕ) : ℝ) =
          ((Nat.choose (A + B) (B + r) * (A - r) : ℕ) : ℝ) := by exact_mod_cast h1
      rw [show B + (r + 1) = B + r + 1 by omega]; push_cast at h1r ⊢; linarith
    have hd1 : (ascPochhammer ℝ r).eval ((B + 1 : ℕ) : ℝ) ≠ 0 :=
      (ascPochhammer_pos r ((B + 1 : ℕ) : ℝ) (by positivity)).ne'
    have hd2 : ((B + 1 : ℕ) : ℝ) + (r : ℝ) ≠ 0 := by positivity
    have hc : (Nat.choose (A + B) B : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
    have halg : (ascPochhammer ℝ r).eval (-((A : ℕ) : ℝ)) * (-((A : ℕ) : ℝ) + (r : ℝ)) /
          ((ascPochhammer ℝ r).eval ((B + 1 : ℕ) : ℝ) * (((B + 1 : ℕ) : ℝ) + (r : ℝ))) *
          ((-1) ^ r * -1) =
        ((ascPochhammer ℝ r).eval (-((A : ℕ) : ℝ)) /
          (ascPochhammer ℝ r).eval ((B + 1 : ℕ) : ℝ) * (-1) ^ r) *
          (((A - r : ℕ) : ℝ) / (((B + 1 : ℕ) : ℝ) + (r : ℝ))) := by
      rw [Nat.cast_sub hr]; field_simp [hd1, hd2]; ring
    rw [halg, ih hr]; field_simp [hc, hd2]; nlinarith [hch]

/-- Rising-factorial binomial ratio identity
$(-N)_k / (1 + N)_k \cdot (-1)^k = \binom{2N}{N + k} / \binom{2N}{N}$ for $k \le N$. -/
theorem neg_nat_ascPochhammer_div_succ_eq_choose_div {N k : ℕ} (hk : k ≤ N) :
    (ascPochhammer ℝ k).eval (-N : ℝ) / (ascPochhammer ℝ k).eval ((1 + N : ℕ) : ℝ) * (-1) ^ k =
      (Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ) := by
  have h := ascPochhammer_neg_nat_div_eq_choose_div (A := N) (B := N) hk
  rwa [Nat.add_comm N 1, ← two_mul N] at h

/-- Finite binomial-sum representation of ${}_2F_1(-N, 1; 1 + N; -\varrho)$. -/
theorem ordinaryHypergeometric_neg_one_eq_sum (rho : ℝ) (N : ℕ) :
    ordinaryHypergeometric (-N : ℝ) 1 (1 + N : ℝ) (-rho) =
      ∑ k ∈ Finset.range (N + 1),
        ((Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ)) * rho ^ k := by
  have hnat : (-N : ℝ) = -((N : ℕ) : ℝ) := by norm_cast
  rw [hnat, Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum N (1 : ℝ) (1 + N : ℝ) (-rho)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hrat := neg_nat_ascPochhammer_div_succ_eq_choose_div
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [show ((1 + N : ℕ) : ℝ) = 1 + (N : ℝ) by push_cast; ring] at hrat
  have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  rw [show (-rho) ^ k = (-1 : ℝ) ^ k * rho ^ k by rw [← mul_pow]; ring_nf, ← hrat, ← hnat]
  field_simp [hkfac]

/-- Reciprocal binomial-sum identity for `gVal`. -/
theorem gVal_eq_inv_sum (rho : ℝ) (N : ℕ) :
    gVal rho N =
      (∑ k ∈ Finset.range (N + 1),
        ((Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ)) * rho ^ k)⁻¹ := by
  rw [gVal_def, ordinaryHypergeometric_neg_one_eq_sum]

/-- Lower bound $\sum_{k=0}^N (\binom{2N}{N + k} / \binom{2N}{N}) \varrho^k \ge 1$ for
$\varrho \ge 0$. -/
theorem one_le_sum_choose_div_mul_pow {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    1 ≤ ∑ k ∈ Finset.range (N + 1),
      ((Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ)) * rho ^ k := by
  have hle := Finset.single_le_sum (f := fun k ↦
      ((Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ)) * rho ^ k)
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos N))
  have hc : (Nat.choose (2 * N) N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  simpa [hc] using hle

/-- Strict positivity $0 < g(\varrho, N)$ for $\varrho \ge 0$. -/
theorem gVal_pos {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) : 0 < gVal rho N := by
  rw [gVal_eq_inv_sum]
  exact inv_pos.mpr (lt_of_lt_of_le one_pos (one_le_sum_choose_div_mul_pow hrho N))

/-- Upper bound $g(\varrho, N) \le 1$ for $\varrho \ge 0$. -/
theorem gVal_le_one {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) : gVal rho N ≤ 1 := by
  rw [gVal_eq_inv_sum]; exact inv_le_one_of_one_le₀ (one_le_sum_choose_div_mul_pow hrho N)

private lemma two_mul_sum_choose_half (N : ℕ) :
    2 * ∑ k ∈ Finset.range (N + 1), Nat.choose (2 * N) (N + k) = 4 ^ N + Nat.choose (2 * N) N := by
  have htot : ∑ m ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) m = 4 ^ N := by
    rw [Nat.sum_range_choose (2 * N), pow_mul]; norm_num
  rw [show 2 * N + 1 = N + (N + 1) by omega, Finset.sum_range_add] at htot
  have hrev : ∑ m ∈ Finset.range N, Nat.choose (2 * N) m =
      ∑ j ∈ Finset.range N, Nat.choose (2 * N) (N + (j + 1)) := by
    rw [← Finset.sum_range_reflect (fun j ↦ Nat.choose (2 * N) j) N]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < N := Finset.mem_range.mp hj
    have hsym := (Nat.choose_symm (show N - 1 - j ≤ 2 * N by omega)).symm
    rwa [show 2 * N - (N - 1 - j) = N + (j + 1) by omega] at hsym
  have hs1 : ∑ k ∈ Finset.range (N + 1), Nat.choose (2 * N) (N + k) =
      Nat.choose (2 * N) N + ∑ j ∈ Finset.range N, Nat.choose (2 * N) (N + (j + 1)) := by
    rw [Finset.sum_range_succ']; simp [add_comm]
  omega

/-- Closed-form evaluation $g(1, N) = 2 \binom{2N}{N} / (\binom{2N}{N} + 4^N)$. -/
theorem gVal_one (N : ℕ) :
    gVal 1 N = 2 * (Nat.choose (2 * N) N : ℝ) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) := by
  rw [gVal_eq_inv_sum]
  have hc : (Nat.choose (2 * N) N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hsymm_r : 2 * ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) =
      (4 : ℝ) ^ N + (Nat.choose (2 * N) N : ℝ) := by exact_mod_cast two_mul_sum_choose_half N
  have hsum : ∑ k ∈ Finset.range (N + 1),
      ((Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ)) * (1 : ℝ) ^ k =
      ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) / (2 * (Nat.choose (2 * N) N : ℝ)) := by
    simp only [one_pow, mul_one, ← Finset.sum_div]; field_simp [hc]; linarith [hsymm_r]
  rw [hsum, inv_div]

/-- Stationary particle-count probability
$\rho(k) = \frac{g(\varrho, N)}{\binom{2N}{N}} \varrho^k \binom{2N}{N + k}$ on `Fin (N + 1)`. -/
def stationaryProb (rho : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  gVal rho N / (Nat.choose (2 * N) N : ℝ) * rho ^ k.val * (Nat.choose (2 * N) (N + k.val) : ℝ)

/-- Definitional expansion of `stationaryProb`. -/
theorem stationaryProb_def (rho : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    stationaryProb rho N k = gVal rho N / (Nat.choose (2 * N) N : ℝ) *
      rho ^ k.val * (Nat.choose (2 * N) (N + k.val) : ℝ) := by rfl

/-- At state $0$, the stationary probability $\rho(0)$ equals $g(\varrho, N)$. -/
@[simp, grind =]
theorem stationaryProb_zero (rho : ℝ) (N : ℕ) : stationaryProb rho N 0 = gVal rho N := by
  have hc : (Nat.choose (2 * N) N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  simp [stationaryProb, div_mul_cancel₀ _ hc]

/-- Nonnegativity $\rho(k) \ge 0$ for $\varrho \ge 0$. -/
theorem stationaryProb_nonneg {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) (k : Fin (N + 1)) :
    0 ≤ stationaryProb rho N k := by
  rw [stationaryProb_def]; have := (gVal_pos hrho N).le; positivity

/-- Strict positivity $\rho(k) > 0$ for $\varrho > 0$. -/
theorem stationaryProb_pos {rho : ℝ} (hrho : 0 < rho) (N : ℕ) (k : Fin (N + 1)) :
    0 < stationaryProb rho N k := by
  rw [stationaryProb_def]; have := gVal_pos hrho.le N
  have : (0 : ℝ) < (Nat.choose (2 * N) N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have : (0 : ℝ) < (Nat.choose (2 * N) (N + k.val) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  positivity

/-- Normalization $\sum_{k=0}^N \rho(k) = 1$ for $\varrho \ge 0$. -/
theorem sum_stationaryProb_eq_one {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    ∑ k : Fin (N + 1), stationaryProb rho N k = 1 := by
  simp_rw [stationaryProb_def]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ gVal rho N / (Nat.choose (2 * N) N : ℝ) *
    rho ^ k * (Nat.choose (2 * N) (N + k) : ℝ)) (N + 1)]
  have hfac : ∑ k ∈ Finset.range (N + 1),
      gVal rho N / (Nat.choose (2 * N) N : ℝ) * rho ^ k * (Nat.choose (2 * N) (N + k) : ℝ) =
      gVal rho N * (gVal rho N)⁻¹ := by
    rw [gVal_eq_inv_sum, inv_inv, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac, mul_inv_cancel₀ (gVal_pos hrho N).ne']

/-- `stationaryProb rho N` is a finite probability distribution for $\varrho \ge 0$. -/
theorem isProbDist_stationaryProb {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    ProbabilityTheory.IsProbDist (stationaryProb rho N) :=
  ⟨stationaryProb_nonneg hrho N, sum_stationaryProb_eq_one hrho N⟩

end StationaryCarrier

/-! ### 2. Continuous-time Markov chain balance, primitivity, and ergodic convergence -/

section ErgodicConvergence

/-- Detailed balance of `marginalGenerator` with respect to `stationaryProb (lam / mu) N`. -/
theorem stationaryProb_mul_marginalGenerator_comm {N : ℕ} (lam : ℝ) {mu : ℝ} (hmu : mu ≠ 0)
    (r k : Fin (N + 1)) :
    stationaryProb (lam / mu) N r * marginalGenerator N lam mu r k =
      stationaryProb (lam / mu) N k * marginalGenerator N lam mu k r := by
  have hadj {a b : Fin (N + 1)} (hab : b.val = a.val + 1) :
      stationaryProb (lam / mu) N a * marginalGenerator N lam mu a b =
        stationaryProb (lam / mu) N b * marginalGenerator N lam mu b a := by
    rw [marginalGenerator_apply_up lam mu hab,
      marginalGenerator_apply_down lam mu (by omega) hab.symm, stationaryProb_def,
      stationaryProb_def, hab, pow_succ]
    have hch := choose_two_mul_step (N := N) (m := a.val) (by omega)
    have hcast : ((N + (a.val + 1) : ℕ) : ℝ) = ((N + a.val + 1 : ℕ) : ℝ) :=
      congrArg Nat.cast (by omega)
    calc gVal (lam / mu) N / (Nat.choose (2 * N) N : ℝ) * (lam / mu) ^ a.val *
          (Nat.choose (2 * N) (N + a.val) : ℝ) * (lam * ((N - a.val : ℕ) : ℝ))
        = gVal (lam / mu) N / (Nat.choose (2 * N) N : ℝ) * (lam / mu) ^ a.val * (lam / mu * mu) *
            ((Nat.choose (2 * N) (N + a.val) : ℝ) * ((N - a.val : ℕ) : ℝ)) := by
          rw [div_mul_cancel₀ lam hmu]; ring
      _ = gVal (lam / mu) N / (Nat.choose (2 * N) N : ℝ) *
            ((lam / mu) ^ a.val * (lam / mu)) * (Nat.choose (2 * N) (N + (a.val + 1)) : ℝ) *
            (mu * ((N + (a.val + 1) : ℕ) : ℝ)) := by
          rw [← hch, hcast]; ring
  by_cases hrk : r = k
  · subst hrk; rfl
  · by_cases hup : k.val = r.val + 1
    · exact hadj hup
    · by_cases hdown : r.val = k.val + 1
      · exact (hadj hdown).symm
      · have hne : k.val ≠ r.val := fun h ↦ hrk (Fin.ext h.symm)
        rw [marginalGenerator_apply_of_abs_gt_one lam mu ⟨hne, fun h ↦ hdown h.symm, hup⟩,
          marginalGenerator_apply_of_abs_gt_one lam mu ⟨hne.symm, fun h ↦ hup h.symm, hdown⟩,
          mul_zero, mul_zero]

/-- Generator balance $\rho \cdot Q_{\mathrm{marg}} = 0$ for $\lambda \ge 0$ and $\mu > 0$. -/
theorem vecMul_marginalGenerator_stationaryProb {N : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) :
    stationaryProb (lam / mu) N ᵥ* marginalGenerator N lam mu = 0 := by
  ext k; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc ∑ r : Fin (N + 1), stationaryProb (lam / mu) N r * marginalGenerator N lam mu r k
      = ∑ r : Fin (N + 1), stationaryProb (lam / mu) N k * marginalGenerator N lam mu k r :=
        Finset.sum_congr rfl fun r _ ↦ stationaryProb_mul_marginalGenerator_comm lam hmu.ne' r k
    _ = stationaryProb (lam / mu) N k * ∑ r : Fin (N + 1), marginalGenerator N lam mu k r :=
        (Finset.mul_sum ..).symm
    _ = 0 := by rw [(isMarkovGenerator_marginalGenerator hlam hmu.le).row_sum k, mul_zero]

/-- `stationaryProb (lam / mu) N` is stationary for the uniformized marginal chain at rate
$\Lambda = 2 (\lambda + \mu) (N + 1)$ for $\lambda \ge 0$ and $\mu > 0$. -/
theorem isStationaryMeasure_uniformizedChain_marginalGenerator {N : ℕ} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ProbabilityTheory.IsStationaryMeasure
      (Matrix.uniformizedChain (marginalGenerator N lam mu)
        (2 * (lam + mu) * ((N + 1 : ℕ) : ℝ)))
      (stationaryProb (lam / mu) N) :=
  (Matrix.isStationaryMeasure_uniformizedChain_iff _ (by positivity) _).mpr
    (vecMul_marginalGenerator_stationaryProb hlam hmu)

private lemma departureRate_marginalGenerator_lt {N : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (k : Fin (N + 1)) :
    Matrix.departureRate (marginalGenerator N lam mu) k <
      2 * (lam + mu) * ((N + 1 : ℕ) : ℝ) := by
  rw [(isMarkovGenerator_marginalGenerator hlam hmu.le).departureRate_eq_neg_diag k]
  have hN : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0; rw [marginalGenerator_apply_zero_zero]; nlinarith
  · rw [marginalGenerator_apply_pos_diag lam mu (Nat.one_le_iff_ne_zero.mpr hk)]
    have hsub : ((N - k.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N k.val
    have hadd : ((N + k.val : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (show N + k.val ≤ 2 * N by omega)
    nlinarith

/-- Primitivity of the uniformized marginal chain at rate $\Lambda = 2 (\lambda + \mu) (N + 1)$ for
$\lambda, \mu > 0$. -/
theorem isPrimitive_uniformizedChain_marginalGenerator (N : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    (Matrix.uniformizedChain (marginalGenerator N lam mu)
      (2 * (lam + mu) * ((N + 1 : ℕ) : ℝ))).IsPrimitive := by
  let Λ : ℝ := 2 * (lam + mu) * ((N + 1 : ℕ) : ℝ)
  let P := Matrix.uniformizedChain (marginalGenerator N lam mu) Λ
  have hΛ : 0 < Λ := by positivity
  have hQ := isMarkovGenerator_marginalGenerator (N := N) hlam.le hmu.le
  have hdep : ∀ i : Fin (N + 1), Matrix.departureRate (marginalGenerator N lam mu) i ≤ Λ :=
    fun i ↦ (departureRate_marginalGenerator_lt hlam.le hmu i).le
  have hP_stoch := Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hdep
  have hP_diag (i : Fin (N + 1)) : 0 < P i i := by
    dsimp only [P]
    rw [Matrix.uniformizedChain_diag, hQ.diag_eq_neg_departureRate i]
    have hdiv := (div_lt_one hΛ).mpr (departureRate_marginalGenerator_lt hlam.le hmu i)
    linarith [show Λ⁻¹ * -Matrix.departureRate (marginalGenerator N lam mu) i =
      -(Matrix.departureRate (marginalGenerator N lam mu) i / Λ) by ring]
  have hP_up {i j : Fin (N + 1)} (hij : j.val = i.val + 1) : 0 < P i j := by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    dsimp only [P]
    rw [Matrix.uniformizedChain_of_ne _ Λ hne, marginalGenerator_apply_up lam mu hij]
    have : (0 : ℝ) < ((N - i.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - i.val)
    positivity
  have hP_down {i j : Fin (N + 1)} (hij : i.val = j.val + 1) : 0 < P i j := by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    dsimp only [P]
    rw [Matrix.uniformizedChain_of_ne _ Λ hne,
      marginalGenerator_apply_down lam mu (by omega) hij.symm]
    have : (0 : ℝ) < ((N + i.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + i.val)
    positivity
  have hpow : ∀ m : ℕ, ∀ i j : Fin (N + 1), i.val ≤ j.val + m → j.val ≤ i.val + m →
      0 < (P ^ m) i j := by
    intro m; induction m with
    | zero =>
      intro i j hij hji
      have heq : i = j := Fin.ext (by omega)
      subst heq; simp [pow_zero]
    | succ m ih =>
      intro i j hij hji; rw [pow_succ, Matrix.mul_apply]
      have hnn : ∀ s ∈ Finset.univ, 0 ≤ (P ^ m) i s * P s j := fun s _ ↦
        mul_nonneg ((Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛ hdep m).nonneg i s)
          (hP_stoch.nonneg s j)
      by_cases h1 : j.val + m < i.val
      · let s : Fin (N + 1) := ⟨j.val + 1, by omega⟩
        exact Finset.sum_pos' hnn ⟨s, Finset.mem_univ s,
          mul_pos (ih i s (by dsimp [s]; omega) (by dsimp [s]; omega)) (hP_down rfl)⟩
      · by_cases h2 : i.val + m < j.val
        · let s : Fin (N + 1) := ⟨j.val - 1, by omega⟩
          exact Finset.sum_pos' hnn ⟨s, Finset.mem_univ s,
            mul_pos (ih i s (by dsimp [s]; omega) (by dsimp [s]; omega))
              (hP_up (by dsimp [s]; omega))⟩
        · exact Finset.sum_pos' hnn ⟨j, Finset.mem_univ j,
            mul_pos (ih i j (by omega) (by omega)) (hP_diag j)⟩
  exact ⟨hP_stoch.nonneg, N + 1, Nat.succ_pos N, fun i j ↦ hpow (N + 1) i j (by omega) (by omega)⟩

/-- Ergodic convergence $\lim_{t \to +\infty} p(k, t) = \rho(k)$ for $\lambda, \mu > 0$. -/
theorem tendsto_marginalProb (N : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (k : Fin (N + 1)) :
    Tendsto (marginalProb N lam mu k) atTop (𝓝 (stationaryProb (lam / mu) N k)) := by
  let piStat := stationaryProb (lam / mu) N
  let Λ : ℝ := 2 * (lam + mu) * ((N + 1 : ℕ) : ℝ)
  have hQ := isMarkovGenerator_marginalGenerator (N := N) hlam.le hmu.le
  have hdep : ∀ i : Fin (N + 1), Matrix.departureRate (marginalGenerator N lam mu) i ≤ Λ :=
    fun i ↦ (departureRate_marginalGenerator_lt hlam.le hmu i).le
  have htv := Matrix.tendsto_ctmcMaxTvDist_of_isPrimitive hQ (by positivity : 0 < Λ) hdep
    (isPrimitive_uniformizedChain_marginalGenerator N hlam hmu)
    (vecMul_marginalGenerator_stationaryProb hlam.le hmu)
    (isProbDist_stationaryProb (div_nonneg hlam.le hmu.le) N)
  have hbd (t : ℝ) : |marginalProb N lam mu k t - piStat k| ≤
      2 * (marginalGenerator N lam mu).ctmcMaxTvDist piStat t := by
    let ν : Fin (N + 1) → ℝ := Pi.single 0 1
    have hν : (ν ᵥ* NormedSpace.exp (t • marginalGenerator N lam mu)) k =
        marginalProb N lam mu k t := by
      simp [ν, Matrix.vecMul, dotProduct, Pi.single_apply, marginalProb_def]
    have hle1 : |(ν ᵥ* NormedSpace.exp (t • marginalGenerator N lam mu)) k - piStat k| ≤
        ∑ x : Fin (N + 1),
          |(ν ᵥ* NormedSpace.exp (t • marginalGenerator N lam mu)) x - piStat x| :=
      Finset.single_le_sum
        (f := fun x ↦ |(ν ᵥ* NormedSpace.exp (t • marginalGenerator N lam mu)) x - piStat x|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    have hle2 := Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (marginalGenerator N lam mu)
      piStat t (ProbabilityTheory.isProbDist_pi_single (0 : Fin (N + 1)))
    rw [ProbabilityTheory.tvDistVec_apply] at hle2; rw [← hν]; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by simpa [Real.norm_eq_abs] using hbd t)
    (by simpa using htv.const_mul 2)

/-- Ergodic convergence $\lim_{t \to +\infty} \sum_{j \in D} p(k, j, t) = \rho(k)$ for any
row-stochastic switching matrix $C$ and initial ray $l_0$. -/
theorem tendsto_sumJointProb (N d : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : ProbabilityTheory.IsStochasticMatrix C)
    (l₀ : Fin d) (k : Fin (N + 1)) :
    Tendsto (sumJointProb N d lam mu C l₀ k) atTop (𝓝 (stationaryProb (lam / mu) N k)) :=
  (tendsto_marginalProb N hlam hmu k).congr fun t ↦
    (sumJointProb_eq_marginalProb lam mu hC l₀ k t).symm

end ErgodicConvergence

/-! ### 3. Asymptotic probability generating function and Gauss hypergeometric representation -/

section AsymptoticPGF

/-- Asymptotic probability generating function $F(z) = \sum_{k=0}^N z^k \rho(k)$. -/
def stationaryPGF (rho : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), z ^ k.val * stationaryProb rho N k

/-- Definitional expansion of `stationaryPGF`. -/
theorem stationaryPGF_def (rho : ℝ) (N : ℕ) (z : ℝ) :
    stationaryPGF rho N z = ∑ k : Fin (N + 1), z ^ k.val * stationaryProb rho N k := by rfl

/-- Convergence $\lim_{t \to +\infty} F(z, t) = F(z)$ for $\lambda, \mu > 0$ and
$z \in \mathbb{R}$. -/
theorem tendsto_probGenFun (N : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (z : ℝ) :
    Tendsto (probGenFun N lam mu z) atTop (𝓝 (stationaryPGF (lam / mu) N z)) := by
  rw [funext (probGenFun_def N lam mu z), stationaryPGF_def]
  exact tendsto_finsetSum Finset.univ fun k _ ↦
    (tendsto_marginalProb N hlam hmu k).const_mul (z ^ k.val)

/-- Normalization $F(1) = 1$ for $\varrho \ge 0$. -/
theorem stationaryPGF_one {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) : stationaryPGF rho N 1 = 1 := by
  simp [stationaryPGF_def, sum_stationaryProb_eq_one hrho N]

/-- Value at zero $F(0) = g(\varrho, N)$. -/
@[simp, grind =]
theorem stationaryPGF_zero (rho : ℝ) (N : ℕ) : stationaryPGF rho N 0 = gVal rho N := by
  rw [stationaryPGF_def, Fin.sum_univ_succ]; simp [stationaryProb_zero]

private lemma ascPochhammer_succ_div_succ_succ (j m : ℕ) :
    (ascPochhammer ℝ m).eval ((j : ℝ) + 1) / (ascPochhammer ℝ m).eval ((j : ℝ) + 2) =
      ((j : ℝ) + 1) / ((j : ℝ) + 1 + (m : ℝ)) := by
  have h1 : (ascPochhammer ℝ (m + 1)).eval ((j : ℝ) + 1) =
      ((j : ℝ) + 1) * (ascPochhammer ℝ m).eval ((j : ℝ) + 2) := by
    simpa [add_assoc, one_add_one_eq_two] using
      Hypergeometric.ascPochhammer_eval_succ_left (R := ℝ) m ((j : ℝ) + 1)
  have h2 := ascPochhammer_succ_eval m ((j : ℝ) + 1)
  have hpos1 : (ascPochhammer ℝ m).eval ((j : ℝ) + 2) ≠ 0 :=
    (ascPochhammer_pos m ((j : ℝ) + 2) (by positivity)).ne'
  have hpos2 : (j : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hpos1 hpos2]; linarith [h1.symm.trans h2]

private lemma shifted_pgf_poly_eq (rho : ℝ) (M : ℕ) (w : ℝ) :
    ∑ k ∈ Finset.range (M + 2),
        (Nat.choose (2 * (M + 1)) (M + 1 + k) : ℝ) * rho ^ k *
          (1 + w) ^ (M + 1 + k) * (1 - rho * w) ^ (M + 1 - k) =
      ∑ k ∈ Finset.range (M + 2), (Nat.choose (2 * (M + 1)) (M + 1 + k) : ℝ) * rho ^ k +
        (Nat.choose (2 * (M + 1)) (M + 1) : ℝ) * ∑ j ∈ Finset.range (M + 1),
          (Nat.choose (M + 1) (j + 1) : ℝ) * w ^ (j + 1) *
            ordinaryHypergeometric (-((M + 1 : ℕ) : ℝ)) ((j : ℝ) + 1) ((j : ℝ) + 2) (rho * w) := by
  let N := M + 1
  let f : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (N + 1),
    (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k * (1 + t) ^ (N + k) * (1 - rho * t) ^ (N - k)
  let g : ℝ → ℝ := fun t ↦ f 0 + (Nat.choose (2 * N) N : ℝ) * ∑ j ∈ Finset.range N,
    (Nat.choose N (j + 1) : ℝ) * t ^ (j + 1) *
      ordinaryHypergeometric (-(N : ℝ)) ((j : ℝ) + 1) ((j : ℝ) + 2) (rho * t)
  let psi : ℝ → ℝ := fun t ↦
    (Nat.choose (2 * N) N : ℝ) * (N : ℝ) * (1 + t) ^ M * (1 - rho * t) ^ N
  have hf_deriv (t : ℝ) : HasDerivAt f (psi t) t := by
    let W : ℕ → ℝ := fun k ↦ (Nat.choose (2 * N) (N + k) : ℝ) * ((N + k : ℕ) : ℝ) *
      rho ^ k * (1 + t) ^ (N + k - 1) * (1 - rho * t) ^ (N - k)
    have hterm : ∀ k ∈ Finset.range (N + 1),
        HasDerivAt (fun s ↦ (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k *
          (1 + s) ^ (N + k) * (1 - rho * s) ^ (N - k)) (W k - W (k + 1)) t := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hd1 : HasDerivAt (fun s ↦ (1 + s) ^ (N + k))
          (((N + k : ℕ) : ℝ) * (1 + t) ^ (N + k - 1)) t :=
        (((hasDerivAt_id' t).const_add (1 : ℝ)).fun_pow (N + k)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s ↦ (1 - rho * s) ^ (N - k))
          (-(((N - k : ℕ) : ℝ) * rho * (1 - rho * t) ^ (N - k - 1))) t :=
        (((hasDerivAt_const t (1 : ℝ)).fun_sub
          (hasDerivAt_const_mul rho)).fun_pow (N - k)).congr_deriv (by ring)
      refine ((hd1.const_mul
        ((Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k)).fun_mul hd2).congr_deriv ?_
      rcases hkN.eq_or_lt with rfl | hklt
      · simp [W, Nat.choose_eq_zero_of_lt (by omega : 2 * N < N + (N + 1))]; ring
      · have hch := choose_two_mul_step hklt.le
        dsimp only [W]
        rw [show N + (k + 1) - 1 = N + k by omega, show N - (k + 1) = N - k - 1 by omega,
          pow_succ rho k, show N + (k + 1) = N + k + 1 by omega]
        have hch' : (Nat.choose (2 * N) (N + k + 1) : ℝ) * ((N + k + 1 : ℕ) : ℝ) =
            (Nat.choose (2 * N) (N + k) : ℝ) * ((N - k : ℕ) : ℝ) := by
          simpa [Nat.add_assoc] using hch
        linear_combination rho ^ k * rho * (1 + t) ^ (N + k) * (1 - rho * t) ^ (N - k - 1) * hch'
    have htele : ∑ k ∈ Finset.range (N + 1), (W k - W (k + 1)) = psi t := by
      rw [Finset.sum_range_sub' W (N + 1)]
      dsimp only [W, psi]
      rw [show N + 0 - 1 = M by dsimp [N],
        Nat.choose_eq_zero_of_lt (by omega : 2 * N < N + (N + 1))]
      simp
    exact (HasDerivAt.fun_sum hterm).congr_deriv htele
  have hg_deriv (t : ℝ) : HasDerivAt g (psi t) t := by
    have hj_deriv : ∀ j ∈ Finset.range N,
        HasDerivAt (fun s ↦ (Nat.choose N (j + 1) : ℝ) * s ^ (j + 1) *
          ordinaryHypergeometric (-(N : ℝ)) ((j : ℝ) + 1) ((j : ℝ) + 2) (rho * s))
          ((Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * t ^ j * (1 - rho * t) ^ N) t := by
      intro j _
      have hexp : (fun s : ℝ ↦ (Nat.choose N (j + 1) : ℝ) * s ^ (j + 1) *
          ordinaryHypergeometric (-(N : ℝ)) ((j : ℝ) + 1) ((j : ℝ) + 2) (rho * s)) =
          fun s ↦ ∑ m ∈ Finset.range (N + 1),
            (Nat.choose N (j + 1) : ℝ) * (-1 : ℝ) ^ m * (N.choose m : ℝ) *
              (((j : ℝ) + 1) / ((j : ℝ) + 1 + (m : ℝ))) * rho ^ m * s ^ (j + 1 + m) := by
        ext s
        rw [Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose N
          ((j : ℝ) + 1) ((j : ℝ) + 2) (rho * s), Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [ascPochhammer_succ_div_succ_succ j m, mul_pow, pow_add]; ring
      rw [hexp]
      have hm_deriv : ∀ m ∈ Finset.range (N + 1),
          HasDerivAt (fun s : ℝ ↦ (Nat.choose N (j + 1) : ℝ) * (-1 : ℝ) ^ m * (N.choose m : ℝ) *
            (((j : ℝ) + 1) / ((j : ℝ) + 1 + (m : ℝ))) * rho ^ m * s ^ (j + 1 + m))
            ((Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * t ^ j *
              ((-rho * t) ^ m * (N.choose m : ℝ))) t := fun m _ ↦ by
        refine ((hasDerivAt_pow (j + 1 + m) t).const_mul _).congr_deriv ?_
        have hpos : (j : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
        rw [show j + 1 + m - 1 = j + m by omega, pow_add t j m,
          show (-rho * t) ^ m = (-1 : ℝ) ^ m * rho ^ m * t ^ m by
            rw [show -rho * t = -1 * rho * t by ring, mul_pow, mul_pow]]
        push_cast; field_simp [hpos]
      have hbin : ∑ m ∈ Finset.range (N + 1),
          (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * t ^ j *
            ((-rho * t) ^ m * (N.choose m : ℝ)) =
          (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * t ^ j * (1 - rho * t) ^ N := by
        rw [← Finset.mul_sum]
        have hb := (add_pow (-rho * t) (1 : ℝ) N).symm
        simp only [one_pow, mul_one, show -rho * t + 1 = 1 - rho * t by ring] at hb; rw [hb]
      exact (HasDerivAt.fun_sum hm_deriv).congr_deriv hbin
    have hsum_j : (Nat.choose (2 * N) N : ℝ) * ∑ j ∈ Finset.range N,
        (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * t ^ j * (1 - rho * t) ^ N = psi t := by
      have hbin_j : ∑ j ∈ Finset.range (M + 1),
          (Nat.choose (M + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * t ^ j =
          ((M + 1 : ℕ) : ℝ) * (1 + t) ^ M := by
        have hb := (add_pow t (1 : ℝ) M).symm
        simp only [one_pow, mul_one, show t + 1 = 1 + t by ring] at hb
        rw [← hb, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcr : ((j + 1 : ℕ) : ℝ) * (Nat.choose (M + 1) (j + 1) : ℝ) =
            ((M + 1 : ℕ) : ℝ) * (Nat.choose M j : ℝ) := by
          exact_mod_cast (by rw [mul_comm]; exact (Nat.add_one_mul_choose_eq M j).symm :
            (j + 1) * (M + 1).choose (j + 1) = (M + 1) * M.choose j)
        linear_combination t ^ j * hcr
      dsimp only [psi, N]; rw [← Finset.sum_mul, hbin_j]; ring
    exact (((HasDerivAt.fun_sum hj_deriv).const_mul
      (Nat.choose (2 * N) N : ℝ)).const_add (f 0)).congr_deriv hsum_j
  have hdiff : ∀ t : ℝ, HasDerivAt (fun s ↦ f s - g s) 0 t :=
    fun t ↦ ((hf_deriv t).fun_sub (hg_deriv t)).congr_deriv (sub_self (psi t))
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hdiff t).differentiableAt)
    (fun t ↦ (hdiff t).deriv) w 0
  have hf0 : f 0 = ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k := by
    simp [f]
  have hfw : f w = g w := by linarith [hconst, show g 0 = f 0 by simp [g]]
  simpa only [f, g, hf0, N] using hfw

/-- Hypergeometric closed form for `stationaryPGF` whenever $\varrho \ge 0$, $z \ne 0$, and
$1 + \varrho z \ne 0$. -/
theorem stationaryPGF_eq_hypergeometric {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) {z : ℝ}
    (hz : z ≠ 0) (hrhoz : 1 + rho * z ≠ 0) :
    stationaryPGF rho N z =
      (1 + rho * z) ^ (2 * N) / (z ^ N * (1 + rho) ^ (2 * N)) *
        (1 + gVal rho N * ∑ j ∈ Finset.range N,
          (Nat.choose N (j + 1) : ℝ) * ((z - 1) / (1 + rho * z)) ^ (j + 1) *
            ordinaryHypergeometric (-N : ℝ) ((j : ℝ) + 1) ((j : ℝ) + 2)
              (rho * (z - 1) / (1 + rho * z))) := by
  cases N with
  | zero => simp [stationaryPGF_def, stationaryProb_def, gVal_eq_inv_sum]
  | succ M =>
    let w : ℝ := (z - 1) / (1 + rho * z)
    have h1rho : 1 + rho ≠ 0 := by positivity
    have hc : (Nat.choose (2 * (M + 1)) (M + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
    have hgpos : gVal rho (M + 1) ≠ 0 := (gVal_pos hrho (M + 1)).ne'
    have hw1 : 1 + w = z * (1 + rho) / (1 + rho * z) := by
      dsimp only [w]; rw [one_add_div hrhoz, div_eq_div_iff hrhoz hrhoz]; ring
    have hw2 : 1 - rho * w = (1 + rho) / (1 + rho * z) := by
      dsimp only [w]; rw [← mul_div_assoc, one_sub_div hrhoz, div_eq_div_iff hrhoz hrhoz]; ring
    have hlhs : stationaryPGF rho (M + 1) z =
        (1 + rho * z) ^ (2 * (M + 1)) / (z ^ (M + 1) * (1 + rho) ^ (2 * (M + 1))) *
          (gVal rho (M + 1) / (Nat.choose (2 * (M + 1)) (M + 1) : ℝ) *
            ∑ k ∈ Finset.range (M + 2),
              (Nat.choose (2 * (M + 1)) (M + 1 + k) : ℝ) * rho ^ k *
                (1 + w) ^ (M + 1 + k) * (1 - rho * w) ^ (M + 1 - k)) := by
      rw [stationaryPGF_def]; simp_rw [stationaryProb_def]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ z ^ k *
        (gVal rho (M + 1) / (Nat.choose (2 * (M + 1)) (M + 1) : ℝ) *
          rho ^ k * (Nat.choose (2 * (M + 1)) (M + 1 + k) : ℝ))) (M + 2),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hp1 : (1 + rho) ^ (M + 1 + k) * (1 + rho) ^ (M + 1 - k) =
          (1 + rho) ^ (2 * (M + 1)) := by
        rw [← pow_add, show M + 1 + k + (M + 1 - k) = 2 * (M + 1) by omega]
      have hp2 : (1 + rho * z) ^ (M + 1 + k) * (1 + rho * z) ^ (M + 1 - k) =
          (1 + rho * z) ^ (2 * (M + 1)) := by
        rw [← pow_add, show M + 1 + k + (M + 1 - k) = 2 * (M + 1) by omega]
      rw [hw1, hw2, div_pow, mul_pow, div_pow, pow_add z (M + 1) k, ← hp1, ← hp2]
      have hzN : z ^ (M + 1) ≠ 0 := pow_ne_zero _ hz
      have h1rho1 : (1 + rho) ^ (M + 1 + k) ≠ 0 := pow_ne_zero _ h1rho
      have h1rho2 : (1 + rho) ^ (M + 1 - k) ≠ 0 := pow_ne_zero _ h1rho
      have hrz1 : (1 + rho * z) ^ (M + 1 + k) ≠ 0 := pow_ne_zero _ hrhoz
      have hrz2 : (1 + rho * z) ^ (M + 1 - k) ≠ 0 := pow_ne_zero _ hrhoz
      field_simp [hzN, h1rho1, h1rho2, hrz1, hrz2, hc]
    have hg0 : gVal rho (M + 1) / (Nat.choose (2 * (M + 1)) (M + 1) : ℝ) *
        (∑ k ∈ Finset.range (M + 2),
          (Nat.choose (2 * (M + 1)) (M + 1 + k) : ℝ) * rho ^ k) = 1 := by
      have hsum : (∑ k ∈ Finset.range (M + 2),
          (Nat.choose (2 * (M + 1)) (M + 1 + k) : ℝ) * rho ^ k) /
          (Nat.choose (2 * (M + 1)) (M + 1) : ℝ) = (gVal rho (M + 1))⁻¹ := by
        rw [gVal_eq_inv_sum, inv_inv, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [div_mul_eq_mul_div, mul_div_assoc, hsum, mul_inv_cancel₀ hgpos]
    rw [hlhs, shifted_pgf_poly_eq rho M w,
      mul_add (gVal rho (M + 1) / (Nat.choose (2 * (M + 1)) (M + 1) : ℝ)), hg0]
    congr 2
    dsimp only [w]
    rw [show rho * ((z - 1) / (1 + rho * z)) = rho * (z - 1) / (1 + rho * z) by ring]
    field_simp [hc]

/-- Specialization of `stationaryPGF_eq_hypergeometric` to $z \in (0, 1]$ for $\varrho \ge 0$. -/
theorem stationaryPGF_eq_hypergeometric_of_mem_Ioc {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) {z : ℝ}
    (hz : z ∈ Set.Ioc 0 1) :
    stationaryPGF rho N z =
      (1 + rho * z) ^ (2 * N) / (z ^ N * (1 + rho) ^ (2 * N)) *
        (1 + gVal rho N * ∑ j ∈ Finset.range N,
          (Nat.choose N (j + 1) : ℝ) * ((z - 1) / (1 + rho * z)) ^ (j + 1) *
            ordinaryHypergeometric (-N : ℝ) ((j : ℝ) + 1) ((j : ℝ) + 2)
              (rho * (z - 1) / (1 + rho * z))) :=
  stationaryPGF_eq_hypergeometric hrho N hz.1.ne' (by nlinarith [hz.1])

end AsymptoticPGF

/-! ### 4. Symmetric regime ($\varrho = 1$) and classical Ehrenfest comparison -/

section SymmetricComparison

/-- Closed-form stationary probabilities at $\varrho = 1$:
$\rho(k) = 2 \binom{2N}{N + k} / (\binom{2N}{N} + 4^N)$. -/
theorem stationaryProb_one_eq (N : ℕ) (k : Fin (N + 1)) :
    stationaryProb 1 N k =
      2 * (Nat.choose (2 * N) (N + k.val) : ℝ) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) := by
  rw [stationaryProb_def, gVal_one, one_pow, mul_one]
  have hc : (Nat.choose (2 * N) N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  field_simp [hc, (by positivity : (Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N ≠ 0)]

/-- Symmetric $\mathrm{Bin}(2N, 1/2)$ decomposition at $\varrho = 1$. -/
theorem stationaryProb_one_eq_binom_decomp (N : ℕ) (k : Fin (N + 1)) :
    stationaryProb 1 N k =
      (4 : ℝ) ^ N / ((4 : ℝ) ^ N + (Nat.choose (2 * N) N : ℝ)) *
        ((Nat.choose (2 * N) (N - k.val) : ℝ) / (2 : ℝ) ^ (2 * N) +
          (Nat.choose (2 * N) (N + k.val) : ℝ) / (2 : ℝ) ^ (2 * N)) := by
  rw [stationaryProb_one_eq]
  have hsym : Nat.choose (2 * N) (N - k.val) = Nat.choose (2 * N) (N + k.val) := by
    have h := (Nat.choose_symm (show N - k.val ≤ 2 * N by omega)).symm
    rwa [show 2 * N - (N - k.val) = N + k.val by omega] at h
  rw [hsym, show (2 : ℝ) ^ (2 * N) = (4 : ℝ) ^ N by rw [pow_mul]; norm_num]
  field_simp [(by positivity : (4 : ℝ) ^ N ≠ 0),
    (by positivity : (4 : ℝ) ^ N + (Nat.choose (2 * N) N : ℝ) ≠ 0)]; ring

/-- Explicit binomial decomposition $2^{2N} = \binom{2N}{N} + 2 \sum_{k=1}^N \binom{2N}{N + k}$. -/
theorem four_pow_eq_choose_add_two_sum (N : ℕ) :
    (2 : ℝ) ^ (2 * N) =
      (Nat.choose (2 * N) N : ℝ) +
        2 * ∑ k ∈ Finset.Icc 1 N, (Nat.choose (2 * N) (N + k) : ℝ) := by
  have h2 := two_mul_sum_choose_half N
  have hsplit : ∑ k ∈ Finset.range (N + 1), Nat.choose (2 * N) (N + k) =
      Nat.choose (2 * N) N + ∑ k ∈ Finset.Icc 1 N, Nat.choose (2 * N) (N + k) := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico (Nat.succ_pos N),
      Finset.sum_insert (by simp), add_zero]; rfl
  rw [hsplit] at h2; rw [show (2 : ℝ) ^ (2 * N) = (4 : ℝ) ^ N by rw [pow_mul]; norm_num]
  have hr : 2 * ((Nat.choose (2 * N) N : ℝ) +
      ∑ k ∈ Finset.Icc 1 N, (Nat.choose (2 * N) (N + k) : ℝ)) =
      (4 : ℝ) ^ N + (Nat.choose (2 * N) N : ℝ) := by exact_mod_cast h2
  linarith

/-- Unit-sum verification
$\sum_{k=0}^N \frac{2 \binom{2N}{N + k}}{\binom{2N}{N} + 4^N} = 1$. -/
theorem sum_stationaryProb_one_closed_form (N : ℕ) :
    ∑ k : Fin (N + 1),
      2 * (Nat.choose (2 * N) (N + k.val) : ℝ) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) =
      1 := by
  simpa only [← stationaryProb_one_eq] using sum_stationaryProb_eq_one zero_le_one N

/-- Classical symmetric Ehrenfest stationary probability
$\widetilde{q}_k = \binom{2N}{N - k} 4^{-N}$ for $|k| \le N$ (and $0$ outside). -/
def classicalEhrenfestProb (N : ℕ) (k : ℤ) : ℝ :=
  if |k| ≤ (N : ℤ) then (Nat.choose (2 * N) (Int.toNat ((N : ℤ) - k)) : ℝ) / (4 : ℝ) ^ N else 0

/-- Definitional expansion of `classicalEhrenfestProb`. -/
theorem classicalEhrenfestProb_def (N : ℕ) (k : ℤ) :
    classicalEhrenfestProb N k =
      if |k| ≤ (N : ℤ) then
        (Nat.choose (2 * N) (Int.toNat ((N : ℤ) - k)) : ℝ) / (4 : ℝ) ^ N
      else 0 := by rfl

/-- Symmetry $\widetilde{q}_{-k} = \widetilde{q}_k$ of `classicalEhrenfestProb`. -/
@[simp, grind =]
theorem classicalEhrenfestProb_neg (N : ℕ) (k : ℤ) :
    classicalEhrenfestProb N (-k) = classicalEhrenfestProb N k := by
  simp only [classicalEhrenfestProb_def, abs_neg]
  split_ifs with hk
  · have hbounds := abs_le.mp hk
    have hsym := (Nat.choose_symm (show Int.toNat ((N : ℤ) - k) ≤ 2 * N by omega)).symm
    rw [show 2 * N - Int.toNat ((N : ℤ) - k) = Int.toNat ((N : ℤ) - -k) by omega] at hsym
    rw [← hsym]
  · rfl

/-- Folding normalization constant
$c(\lambda, N) = 4^{-N} \{ 2 \binom{2N}{N} + [\binom{2N}{N - 1} + \binom{2N}{N + 1}]
  {}_2F_1(1, 1 - N; N + 2; -1) \}$. -/
def ehrenfestNormConst (N : ℕ) : ℝ :=
  (4 : ℝ)⁻¹ ^ N * (2 * (Nat.choose (2 * N) N : ℝ) +
    ((Nat.choose (2 * N) (N - 1) : ℝ) + (Nat.choose (2 * N) (N + 1) : ℝ)) *
      ordinaryHypergeometric 1 (1 - (N : ℝ)) ((N : ℝ) + 2) (-1))

/-- Definitional expansion of `ehrenfestNormConst`. -/
theorem ehrenfestNormConst_def (N : ℕ) :
    ehrenfestNormConst N =
      (4 : ℝ)⁻¹ ^ N * (2 * (Nat.choose (2 * N) N : ℝ) +
        ((Nat.choose (2 * N) (N - 1) : ℝ) + (Nat.choose (2 * N) (N + 1) : ℝ)) *
          ordinaryHypergeometric 1 (1 - (N : ℝ)) ((N : ℝ) + 2) (-1)) := by rfl

/-- For $1 \le N$, `ehrenfestNormConst N` simplifies to $1 + \binom{2N}{N} / 4^N$. -/
theorem ehrenfestNormConst_eq_one_add {N : ℕ} (hN : 1 ≤ N) :
    ehrenfestNormConst N = 1 + (Nat.choose (2 * N) N : ℝ) / (4 : ℝ) ^ N := by
  have h1N : 1 - (N : ℝ) = -(((N - 1 : ℕ) : ℝ)) := by rw [Nat.cast_sub hN]; push_cast; ring
  rw [ehrenfestNormConst_def, ordinaryHypergeometric_symm, h1N,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum (N - 1) 1 ((N : ℝ) + 2) (-1),
    show N - 1 + 1 = N by omega]
  have hsym1 : Nat.choose (2 * N) (N - 1) = Nat.choose (2 * N) (N + 1) := by
    have h := (Nat.choose_symm (show N - 1 ≤ 2 * N by omega)).symm
    rwa [show 2 * N - (N - 1) = N + 1 by omega] at h
  have hc1 : (Nat.choose (2 * N) (N + 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hsum_eq : ((Nat.choose (2 * N) (N - 1) : ℝ) + (Nat.choose (2 * N) (N + 1) : ℝ)) *
      ∑ m ∈ Finset.range N,
        ordinaryHypergeometricCoefficient (-((N - 1 : ℕ) : ℝ)) 1 ((N : ℝ) + 2) m * (-1) ^ m =
      2 * ∑ m ∈ Finset.range N, (Nat.choose (2 * N) (N + (m + 1)) : ℝ) := by
    rw [hsym1, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmN : m ≤ N - 1 := by have := Finset.mem_range.mp hm; omega
    have hrat := ascPochhammer_neg_nat_div_eq_choose_div (A := N - 1) (B := N + 1) hmN
    rw [show (N - 1) + (N + 1) = 2 * N by omega,
      show ((N + 1 + 1 : ℕ) : ℝ) = (N : ℝ) + 2 by push_cast; ring,
      show N + 1 + m = N + (m + 1) by omega] at hrat
    have hkfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hd : (ascPochhammer ℝ m).eval ((N : ℝ) + 2) ≠ 0 :=
      (ascPochhammer_pos m ((N : ℝ) + 2) (by positivity)).ne'
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    rw [div_mul_eq_mul_div, div_eq_div_iff hd hc1] at hrat
    field_simp [hkfac, hd, hc1]; linarith [hrat]
  rw [hsum_eq]
  have h2 : 2 * ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) =
      (4 : ℝ) ^ N + (Nat.choose (2 * N) N : ℝ) := by exact_mod_cast two_mul_sum_choose_half N
  rw [Finset.sum_range_succ', add_zero] at h2
  have htot : 2 * (Nat.choose (2 * N) N : ℝ) +
      2 * ∑ m ∈ Finset.range N, (Nat.choose (2 * N) (N + (m + 1)) : ℝ) =
      (4 : ℝ) ^ N + (Nat.choose (2 * N) N : ℝ) := by linarith [h2]
  rw [htot, inv_pow]; field_simp [(by positivity : (4 : ℝ) ^ N ≠ 0)]

/-- For $1 \le N$, `ehrenfestNormConst N` equals
$\sum_{j=-N}^0 \widetilde{q}_j + \sum_{j=0}^N \widetilde{q}_j$. -/
theorem ehrenfestNormConst_eq_sum_classicalEhrenfestProb {N : ℕ} (hN : 1 ≤ N) :
    ehrenfestNormConst N =
      (∑ j ∈ Finset.Icc (-(N : ℤ)) 0, classicalEhrenfestProb N j) +
        ∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), classicalEhrenfestProb N j := by
  rw [ehrenfestNormConst_eq_one_add hN]
  have hpos : ∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), classicalEhrenfestProb N j =
      ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) / (4 : ℝ) ^ N := by
    symm; refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ))
      (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        exact ⟨j.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hj.1⟩)
      fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have habs : |(k : ℤ)| ≤ (N : ℤ) := by rw [abs_of_nonneg (Nat.cast_nonneg k)]; omega
    rw [classicalEhrenfestProb_def, ite_eq_left habs,
      show Int.toNat ((N : ℤ) - (k : ℤ)) = N - k by omega]
    have hsym := (Nat.choose_symm (show N - k ≤ 2 * N by omega)).symm
    rw [show 2 * N - (N - k) = N + k by omega] at hsym; rw [hsym]
  have hneg : ∑ j ∈ Finset.Icc (-(N : ℤ)) 0, classicalEhrenfestProb N j =
      ∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), classicalEhrenfestProb N j :=
    Finset.sum_bij (fun j _ ↦ -j) (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by linarith)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        exact ⟨-j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg j⟩)
      (fun j _ ↦ (classicalEhrenfestProb_neg N j).symm)
  rw [hneg, hpos, ← two_mul, ← Finset.sum_div]
  have h2 : 2 * ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) =
      (4 : ℝ) ^ N + (Nat.choose (2 * N) N : ℝ) := by exact_mod_cast two_mul_sum_choose_half N
  field_simp [(by positivity : (4 : ℝ) ^ N ≠ 0)]; linarith [h2]

/-- Folding relation $\rho(k) = (\widetilde{q}_k + \widetilde{q}_{-k}) / c(\lambda, N)$ at
$\varrho = 1$ for $1 \le N$. -/
theorem stationaryProb_one_eq_classicalEhrenfest {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) :
    stationaryProb 1 N k =
      (classicalEhrenfestProb N k.val + classicalEhrenfestProb N (-(k.val : ℤ))) /
        ehrenfestNormConst N := by
  rw [stationaryProb_one_eq, ehrenfestNormConst_eq_one_add hN, classicalEhrenfestProb_neg]
  have habs : |(k.val : ℤ)| ≤ (N : ℤ) := by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega
  rw [classicalEhrenfestProb_def, ite_eq_left habs,
    show Int.toNat ((N : ℤ) - (k.val : ℤ)) = N - k.val by omega]
  have hsym := (Nat.choose_symm (show N - k.val ≤ 2 * N by omega)).symm
  rw [show 2 * N - (N - k.val) = N + k.val by omega] at hsym; rw [hsym]
  field_simp [(by positivity : (4 : ℝ) ^ N ≠ 0),
    (by positivity : (Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N ≠ 0),
    (by positivity : 1 + (Nat.choose (2 * N) N : ℝ) / (4 : ℝ) ^ N ≠ 0)]; ring

/-- At state $0$ for $1 \le N$ and $\varrho = 1$, $\rho(0) = 2 \widetilde{q}_0 / c(\lambda, N)$. -/
theorem stationaryProb_one_zero_eq_classicalEhrenfest {N : ℕ} (hN : 1 ≤ N) :
    stationaryProb 1 N 0 = 2 * classicalEhrenfestProb N 0 / ehrenfestNormConst N := by
  simpa [two_mul] using stationaryProb_one_eq_classicalEhrenfest hN 0

/-- Quotient normalization
$(\sum_{j=-N}^0 \widetilde{q}_j + \sum_{j=0}^N \widetilde{q}_j) / c(\lambda, N) = 1$ for
$1 \le N$. -/
theorem sum_classicalEhrenfestProb_div_ehrenfestNormConst {N : ℕ} (hN : 1 ≤ N) :
    ((∑ j ∈ Finset.Icc (-(N : ℤ)) 0, classicalEhrenfestProb N j) +
      ∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), classicalEhrenfestProb N j) /
      ehrenfestNormConst N = 1 := by
  rw [← ehrenfestNormConst_eq_sum_classicalEhrenfestProb hN, div_self]
  rw [ehrenfestNormConst_eq_one_add hN]; positivity

/-- For $1 \le N$, the product
$c(\lambda, N) \cdot (\sum_{j=-N}^0 \widetilde{q}_j + \sum_{j=0}^N \widetilde{q}_j)$ strictly
exceeds $1$. -/
theorem ehrenfestNormConst_mul_sum_ne_one {N : ℕ} (hN : 1 ≤ N) :
    ehrenfestNormConst N *
      ((∑ j ∈ Finset.Icc (-(N : ℤ)) 0, classicalEhrenfestProb N j) +
        ∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), classicalEhrenfestProb N j) ≠ 1 := by
  rw [← ehrenfestNormConst_eq_sum_classicalEhrenfestProb hN, ehrenfestNormConst_eq_one_add hN]
  have hc : (0 : ℝ) < (Nat.choose (2 * N) N : ℝ) / (4 : ℝ) ^ N :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  nlinarith

end SymmetricComparison

/-! ### 5. Stationary mean, variance, coefficient of variation, and Shannon entropy -/

section MomentsAndEntropy

/-- Closed-form stationary mean $\frac{N}{1 + \varrho} (\varrho - 1 + g(\varrho, N))$. -/
def statMeanFormula (rho : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) / (1 + rho) * (rho - 1 + gVal rho N)

/-- Definitional expansion of `statMeanFormula`. -/
theorem statMeanFormula_def (rho : ℝ) (N : ℕ) :
    statMeanFormula rho N = (N : ℝ) / (1 + rho) * (rho - 1 + gVal rho N) := by rfl

/-- Closed-form stationary variance
$\frac{N}{(1 + \varrho)^2} (\varrho (2 - g(\varrho, N) - g(\varrho, N) N)
  + N (1 - g(\varrho, N)) g(\varrho, N))$. -/
def statVarFormula (rho : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) / (1 + rho) ^ 2 *
    (rho * (2 - gVal rho N - gVal rho N * (N : ℝ)) + (N : ℝ) * (1 - gVal rho N) * gVal rho N)

/-- Definitional expansion of `statVarFormula`. -/
theorem statVarFormula_def (rho : ℝ) (N : ℕ) :
    statVarFormula rho N = (N : ℝ) / (1 + rho) ^ 2 *
      (rho * (2 - gVal rho N - gVal rho N * (N : ℝ)) +
        (N : ℝ) * (1 - gVal rho N) * gVal rho N) := by rfl

/-- Closed-form stationary coefficient of variation
$\sqrt{\frac{\varrho (2 - g(\varrho, N))}{N (\varrho - 1 + g(\varrho, N))^2}
  - \frac{g(\varrho, N)}{\varrho - 1 + g(\varrho, N)}}$. -/
def statCVFormula (rho : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (rho * (2 - gVal rho N) / ((N : ℝ) * (rho - 1 + gVal rho N) ^ 2) -
    gVal rho N / (rho - 1 + gVal rho N))

/-- Definitional expansion of `statCVFormula`. -/
theorem statCVFormula_def (rho : ℝ) (N : ℕ) :
    statCVFormula rho N =
      Real.sqrt (rho * (2 - gVal rho N) / ((N : ℝ) * (rho - 1 + gVal rho N) ^ 2) -
        gVal rho N / (rho - 1 + gVal rho N)) := by rfl

/-- Algebraic rearrangement of `statVarFormula` grouping the $N g(\varrho, N)$ terms. -/
theorem statVarFormula_eq (rho : ℝ) (N : ℕ) :
    statVarFormula rho N = (N : ℝ) / (1 + rho) ^ 2 *
      (2 * rho - rho * gVal rho N + (N : ℝ) * gVal rho N * (1 - rho - gVal rho N)) := by
  rw [statVarFormula_def]; ring

private lemma sum_nat_mul_choose_mul_pow (rho : ℝ) (N : ℕ) :
    (1 + rho) * ∑ k ∈ Finset.range (N + 1),
        (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k =
      (N : ℝ) * ((rho - 1) * ∑ k ∈ Finset.range (N + 1),
        (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k + (Nat.choose (2 * N) N : ℝ)) := by
  let u : ℕ → ℝ := fun k ↦ ((N : ℝ) + (k : ℝ)) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k
  have hstep : ∀ k ∈ Finset.range (N + 1),
      ((N : ℝ) - (k : ℝ)) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ (k + 1) -
        ((N : ℝ) + (k : ℝ)) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k = u (k + 1) - u k := by
    intro k hk; have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch := choose_two_mul_step hkN; rw [Nat.cast_sub hkN] at hch
    dsimp only [u]; push_cast at hch ⊢; linear_combination -rho ^ (k + 1) * hch
  have htele : ∑ k ∈ Finset.range (N + 1), (u (k + 1) - u k) =
      -(N : ℝ) * (Nat.choose (2 * N) N : ℝ) := by
    rw [Finset.sum_range_sub u (N + 1)]
    simp [u, Nat.choose_eq_zero_of_lt (by omega : 2 * N < N + (N + 1))]
  rw [← Finset.sum_congr rfl hstep] at htele
  have hexp : ∑ k ∈ Finset.range (N + 1),
      (((N : ℝ) - (k : ℝ)) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ (k + 1) -
        ((N : ℝ) + (k : ℝ)) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k) =
      (N : ℝ) * (rho - 1) * ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k -
        (1 + rho) * ∑ k ∈ Finset.range (N + 1),
          (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring
  linarith

private lemma sum_sq_choose_mul_pow (rho : ℝ) (N : ℕ) :
    (1 + rho) * ∑ k ∈ Finset.range (N + 1),
        (k : ℝ) ^ 2 * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k =
      (N : ℝ) * rho * ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k +
        ((N : ℝ) * rho - rho - (N : ℝ)) * ∑ k ∈ Finset.range (N + 1),
          (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k := by
  let u : ℕ → ℝ := fun k ↦
    ((N : ℝ) + (k : ℝ)) * (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k
  have hstep : ∀ k ∈ Finset.range (N + 1),
      ((N : ℝ) - (k : ℝ)) * ((k : ℝ) + 1) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ (k + 1) -
        ((N : ℝ) + (k : ℝ)) * (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k =
      u (k + 1) - u k := by
    intro k hk; have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch := choose_two_mul_step hkN; rw [Nat.cast_sub hkN] at hch
    dsimp only [u]; push_cast at hch ⊢; linear_combination -((k : ℝ) + 1) * rho ^ (k + 1) * hch
  have htele : ∑ k ∈ Finset.range (N + 1), (u (k + 1) - u k) = 0 := by
    rw [Finset.sum_range_sub u (N + 1)]
    simp [u, Nat.choose_eq_zero_of_lt (by omega : 2 * N < N + (N + 1))]
  rw [← Finset.sum_congr rfl hstep] at htele
  have hexp : ∑ k ∈ Finset.range (N + 1),
      (((N : ℝ) - (k : ℝ)) * ((k : ℝ) + 1) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ (k + 1) -
        ((N : ℝ) + (k : ℝ)) * (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k) =
      (N : ℝ) * rho * ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k +
        ((N : ℝ) * rho - rho - (N : ℝ)) * ∑ k ∈ Finset.range (N + 1),
          (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k -
        (1 + rho) * ∑ k ∈ Finset.range (N + 1),
          (k : ℝ) ^ 2 * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring
  linarith

private lemma sum_choose_mul_pow_pos {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    0 < ∑ j ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + j) : ℝ) * rho ^ j := by
  have h0 := Finset.single_le_sum (f := fun k ↦ (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k)
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos N))
  have hc : (0 : ℝ) < (Nat.choose (2 * N) N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  simp only [add_zero, pow_zero, mul_one] at h0; linarith

private lemma gVal_eq_choose_div_sum (rho : ℝ) (N : ℕ) :
    gVal rho N = (Nat.choose (2 * N) N : ℝ) /
      ∑ j ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + j) : ℝ) * rho ^ j := by
  rw [gVal_eq_inv_sum]
  have hS : ∑ k ∈ Finset.range (N + 1),
      ((Nat.choose (2 * N) (N + k) : ℝ) / (Nat.choose (2 * N) N : ℝ)) * rho ^ k =
      (∑ j ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + j) : ℝ) * rho ^ j) /
        (Nat.choose (2 * N) N : ℝ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hS, inv_div]

/-- Finite binomial-sum representation of `statMeanFormula` for $\varrho \ge 0$. -/
theorem statMeanFormula_eq_sum {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    statMeanFormula rho N =
      ∑ k ∈ Finset.range (N + 1),
        (k : ℝ) * (gVal rho N / (Nat.choose (2 * N) N : ℝ) *
          rho ^ k * (Nat.choose (2 * N) (N + k) : ℝ)) := by
  have h1rho : 1 + rho ≠ 0 := by positivity
  have hc : (Nat.choose (2 * N) N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  let S : ℝ := ∑ j ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + j) : ℝ) * rho ^ j
  have hS : S ≠ 0 := (sum_choose_mul_pow_pos hrho N).ne'
  have hg_eq : gVal rho N = (Nat.choose (2 * N) N : ℝ) / S := gVal_eq_choose_div_sum rho N
  have hm : ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k =
      ((N : ℝ) * ((rho - 1) * S + (Nat.choose (2 * N) N : ℝ))) / (1 + rho) :=
    eq_div_of_mul_eq h1rho (by rw [mul_comm]; exact sum_nat_mul_choose_mul_pow rho N)
  have hrhs : ∑ k ∈ Finset.range (N + 1),
      (k : ℝ) * (gVal rho N / (Nat.choose (2 * N) N : ℝ) *
        rho ^ k * (Nat.choose (2 * N) (N + k) : ℝ)) =
      (∑ k ∈ Finset.range (N + 1),
        (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k) / S := by
    rw [hg_eq, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hc, hS]
  rw [hrhs, hm, statMeanFormula_def, hg_eq]; field_simp [h1rho, hS]

/-- Exact identity $\mathbb{E}[\mathcal{N}] = \sum_{k=0}^N k \, \rho(k)$ for $\varrho \ge 0$. -/
theorem statMeanFormula_eq_sum_stationaryProb {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    statMeanFormula rho N = ∑ k : Fin (N + 1), (k.val : ℝ) * stationaryProb rho N k := by
  simp_rw [stationaryProb_def]
  rw [statMeanFormula_eq_sum hrho N,
    Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ) *
      (gVal rho N / (Nat.choose (2 * N) N : ℝ) * rho ^ k * (Nat.choose (2 * N) (N + k) : ℝ)))
      (N + 1)]

/-- Second-moment binomial-sum representation of `statVarFormula` for $\varrho \ge 0$. -/
theorem statVarFormula_eq_sum {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    statVarFormula rho N =
      ∑ k ∈ Finset.range (N + 1),
        (k : ℝ) ^ 2 * (gVal rho N / (Nat.choose (2 * N) N : ℝ) *
          rho ^ k * (Nat.choose (2 * N) (N + k) : ℝ)) -
        (statMeanFormula rho N) ^ 2 := by
  have h1rho : 1 + rho ≠ 0 := by positivity
  have hc : (Nat.choose (2 * N) N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  let S : ℝ := ∑ j ∈ Finset.range (N + 1), (Nat.choose (2 * N) (N + j) : ℝ) * rho ^ j
  have hS : S ≠ 0 := (sum_choose_mul_pow_pos hrho N).ne'
  have hg_eq : gVal rho N = (Nat.choose (2 * N) N : ℝ) / S := gVal_eq_choose_div_sum rho N
  have hs1 : ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k =
      (N : ℝ) * ((rho - 1) * S + (Nat.choose (2 * N) N : ℝ)) / (1 + rho) :=
    eq_div_of_mul_eq h1rho (by rw [mul_comm]; exact sum_nat_mul_choose_mul_pow rho N)
  have hs2 : ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k =
      ((N : ℝ) * rho * S + ((N : ℝ) * rho - rho - (N : ℝ)) *
        ∑ k ∈ Finset.range (N + 1),
          (k : ℝ) * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k) / (1 + rho) :=
    eq_div_of_mul_eq h1rho (by rw [mul_comm]; exact sum_sq_choose_mul_pow rho N)
  have hsum_sq : ∑ k ∈ Finset.range (N + 1),
      (k : ℝ) ^ 2 * (gVal rho N / (Nat.choose (2 * N) N : ℝ) *
        rho ^ k * (Nat.choose (2 * N) (N + k) : ℝ)) =
      (∑ k ∈ Finset.range (N + 1),
        (k : ℝ) ^ 2 * (Nat.choose (2 * N) (N + k) : ℝ) * rho ^ k) / S := by
    rw [hg_eq, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hc, hS]
  rw [hsum_sq, hs2, hs1, statVarFormula_def, statMeanFormula_def, hg_eq]
  field_simp [h1rho, hS]; ring

/-- Centered second-moment identity
$\mathrm{Var}[\mathcal{N}] = \sum_{k=0}^N (k - \mathbb{E}[\mathcal{N}])^2 \rho(k)$ for
$\varrho \ge 0$. -/
theorem statVarFormula_eq_sum_stationaryProb {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    statVarFormula rho N =
      ∑ k : Fin (N + 1), ((k.val : ℝ) - statMeanFormula rho N) ^ 2 * stationaryProb rho N k := by
  have hexp : ∑ k : Fin (N + 1),
      ((k.val : ℝ) - statMeanFormula rho N) ^ 2 * stationaryProb rho N k =
      (∑ k : Fin (N + 1), (k.val : ℝ) ^ 2 * stationaryProb rho N k) -
        2 * statMeanFormula rho N * (∑ k : Fin (N + 1), (k.val : ℝ) * stationaryProb rho N k) +
        (statMeanFormula rho N) ^ 2 * (∑ k : Fin (N + 1), stationaryProb rho N k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : ∑ k : Fin (N + 1), (k.val : ℝ) ^ 2 * stationaryProb rho N k =
      ∑ k ∈ Finset.range (N + 1),
        (k : ℝ) ^ 2 * (gVal rho N / (Nat.choose (2 * N) N : ℝ) *
          rho ^ k * (Nat.choose (2 * N) (N + k) : ℝ)) := by
    simp_rw [stationaryProb_def]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ) ^ 2 *
      (gVal rho N / (Nat.choose (2 * N) N : ℝ) *
        rho ^ k * (Nat.choose (2 * N) (N + k) : ℝ))) (N + 1)
  rw [hexp, hsq, ← statMeanFormula_eq_sum_stationaryProb hrho N,
    sum_stationaryProb_eq_one hrho N, statVarFormula_eq_sum hrho N]; ring

/-- Nonnegativity $\mathrm{Var}[\mathcal{N}] \ge 0$ for $\varrho \ge 0$. -/
theorem statVarFormula_nonneg {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    0 ≤ statVarFormula rho N := by
  rw [statVarFormula_eq_sum_stationaryProb hrho N]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (stationaryProb_nonneg hrho N k)

/-- For $N \ge 1$ and $\varrho > 0$, $\varrho - 1 + g(\varrho, N) > 0$. -/
theorem sub_one_add_gVal_pos {rho : ℝ} (hrho : 0 < rho) {N : ℕ} (hN : 1 ≤ N) :
    0 < rho - 1 + gVal rho N := by
  have hm : 0 < statMeanFormula rho N := by
    rw [statMeanFormula_eq_sum_stationaryProb hrho.le N]
    refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (stationaryProb_nonneg hrho.le N k)) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    simpa using stationaryProb_pos hrho N ⟨1, by omega⟩
  rw [statMeanFormula_def] at hm
  exact (mul_pos_iff_of_pos_left
    (div_pos (by exact_mod_cast (by omega : 0 < N)) (by positivity))).mp hm

/-- Strict positivity $\mathbb{E}[\mathcal{N}] > 0$ for $N \ge 1$ and $\varrho > 0$. -/
theorem statMeanFormula_pos {rho : ℝ} (hrho : 0 < rho) {N : ℕ} (hN : 1 ≤ N) :
    0 < statMeanFormula rho N := by
  rw [statMeanFormula_def]; have := sub_one_add_gVal_pos hrho hN
  have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  positivity

/-- Identity $\mathrm{CV}[\mathcal{N}] = \sqrt{\mathrm{Var}[\mathcal{N}]} / \mathbb{E}[\mathcal{N}]$
for $N \ge 1$ and $\varrho > 0$. -/
theorem statCVFormula_eq_sqrt_var_div_mean {rho : ℝ} (hrho : 0 < rho) {N : ℕ} (hN : 1 ≤ N) :
    statCVFormula rho N = Real.sqrt (statVarFormula rho N) / statMeanFormula rho N := by
  have hmean_pos := statMeanFormula_pos hrho hN
  have hr1g := sub_one_add_gVal_pos hrho hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1rho : 1 + rho ≠ 0 := by positivity
  rw [statCVFormula_def, ← Real.sqrt_sq hmean_pos.le,
    ← Real.sqrt_div (statVarFormula_nonneg hrho.le N)]
  congr 1; rw [statVarFormula_def, statMeanFormula_def]; field_simp [hN0, h1rho, hr1g.ne']; ring

/-- Stationary mean at $\varrho = 1$:
$\mathbb{E}[\mathcal{N}] = N \binom{2N}{N} / (\binom{2N}{N} + 4^N)$. -/
theorem statMeanFormula_one (N : ℕ) :
    statMeanFormula 1 N =
      (N : ℝ) * (Nat.choose (2 * N) N : ℝ) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) := by
  rw [statMeanFormula_def, gVal_one]
  field_simp [(by positivity : (Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N ≠ 0)]; ring

/-- Stationary variance at $\varrho = 1$. -/
theorem statVarFormula_one (N : ℕ) :
    statVarFormula 1 N =
      (N : ℝ) / 2 * (1 - (Nat.choose (2 * N) N : ℝ) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) *
        (1 + 2 * (N : ℝ) * (Nat.choose (2 * N) N : ℝ) /
          ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N))) := by
  rw [statVarFormula_def, gVal_one]
  field_simp [(by positivity : (Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N ≠ 0)]; ring

/-- Stationary coefficient of variation at $\varrho = 1$ for $1 \le N$. -/
theorem statCVFormula_one {N : ℕ} (hN : 1 ≤ N) :
    statCVFormula 1 N =
      Real.sqrt ((2 : ℝ) ^ (2 * N - 1) / ((N : ℝ) * (Nat.choose (2 * N) N : ℝ)) *
        (1 + (2 : ℝ) ^ (2 * N) / (Nat.choose (2 * N) N : ℝ)) - 1) := by
  rw [statCVFormula_def, gVal_one]; congr 1
  have hc : (Nat.choose (2 * N) N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (2 * N) = (4 : ℝ) ^ N := by rw [pow_mul]; norm_num
  have h2pow1 : (2 : ℝ) ^ (2 * N - 1) = (4 : ℝ) ^ N / 2 := by
    linarith [show 2 * (2 : ℝ) ^ (2 * N - 1) = (4 : ℝ) ^ N by
      rw [← pow_succ', show 2 * N - 1 + 1 = 2 * N by omega, h2pow]]
  rw [h2pow, h2pow1]; field_simp [hc, hN0, hden]; ring

/-- Stationary probability mass function on `Fin (N + 1)` for $\varrho \ge 0$. -/
def stationaryPMF (rho : ℝ) (hrho : 0 ≤ rho) (N : ℕ) : PMF (Fin (N + 1)) :=
  (isProbDist_stationaryProb hrho N).toPMF

/-- Definitional expansion of `stationaryPMF`. -/
theorem stationaryPMF_def (rho : ℝ) (hrho : 0 ≤ rho) (N : ℕ) :
    stationaryPMF rho hrho N = (isProbDist_stationaryProb hrho N).toPMF := by rfl

/-- Steady-state Shannon entropy $H(\mathcal{N}) = -\sum_{k=0}^N \rho(k) \log \rho(k)$. -/
def stationaryEntropy (rho : ℝ) (N : ℕ) : ℝ :=
  -∑ k : Fin (N + 1), stationaryProb rho N k * Real.log (stationaryProb rho N k)

/-- Definitional expansion of `stationaryEntropy`. -/
theorem stationaryEntropy_def (rho : ℝ) (N : ℕ) :
    stationaryEntropy rho N =
      -∑ k : Fin (N + 1), stationaryProb rho N k * Real.log (stationaryProb rho N k) := by rfl

/-- Bridge from `stationaryEntropy` to `InformationTheory.pmfShannonEntropyReal`. -/
theorem stationaryEntropy_eq_pmfShannonEntropyReal {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    stationaryEntropy rho N =
      InformationTheory.pmfShannonEntropyReal (stationaryPMF rho hrho N) := by
  rw [stationaryEntropy_def, InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stationaryPMF_def, (isProbDist_stationaryProb hrho N).toReal_toPMF_apply k, Real.negMulLog]
  ring

/-- Nonnegativity $0 \le H(\mathcal{N})$ of the steady-state Shannon entropy for $\varrho \ge 0$. -/
theorem stationaryEntropy_nonneg {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    0 ≤ stationaryEntropy rho N := by
  rw [stationaryEntropy_eq_pmfShannonEntropyReal hrho N]
  exact InformationTheory.pmfShannonEntropyReal_nonneg _

/-- Upper bound $H(\mathcal{N}) \le \log (N + 1)$ of the steady-state Shannon entropy for
$\varrho \ge 0$. -/
theorem stationaryEntropy_le_log {rho : ℝ} (hrho : 0 ≤ rho) (N : ℕ) :
    stationaryEntropy rho N ≤ Real.log ((N : ℝ) + 1) := by
  rw [stationaryEntropy_eq_pmfShannonEntropyReal hrho N]
  simpa [Fintype.card_fin] using
    InformationTheory.pmfShannonEntropyReal_le_log_card (stationaryPMF rho hrho N)

end MomentsAndEntropy

end Papers.arxiv_2201_03977
