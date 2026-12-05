module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. Alameda, Caroline Bang, Zachary
   Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel, "Cutoff in the
   Bernoulli-Laplace model with $O(n)$ swaps", arXiv:2203.08647,
   https://arxiv.org/abs/2203.08647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2203_08647.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Discrete Normal Approximation to the Hypergeometric Distribution

Formalizes Section 5.1 of Alameda et al. (`arXiv:2203.08647`): standard normal density
`stdNormalPDF` (`line 779`), discrete normal distribution `discreteNormalPMF` (`Definition 5.1`),
normalization asymptotics (`Lemma 5.2`, ), hypergeometric Hoeffding
concentration (`line 871`), local normal approximation (`Lemma 5.3`, , with
lower-tail endpoint $J_x = \lfloor kp + x\sigma \rfloor$), and total variation bound
(`Proposition 5.4`, ).

## Formalization Notes

* In `Lemma 5.3` (, `line 839`), the compiled source writes $J_x = \lfloor kp -
  x\sigma \rfloor$ for $x \in [-\delta\sigma, 0]$; since $x \le 0$, $-x\sigma \ge 0$ sits above the
  mean $kp$. `hypergeometric_sub_gaussian_sum_le` formalizes $J_x = \lfloor kp + x\sigma \rfloor$.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability

namespace Papers.arxiv_2203_08647

/-! ### 1. Standard Normal Density, Discrete Normal PMF, and Standardization Parameters -/

/-- Standard normal density $\phi(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x
/-- Unfolding formula for `stdNormalPDF`. -/
theorem stdNormalPDF_def (x : ℝ) : stdNormalPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x := rfl
/-- Explicit exponential formula for the standard normal density `stdNormalPDF`. -/
theorem stdNormalPDF_eq (x : ℝ) :
    stdNormalPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
  gaussianPDFReal_zero_one x
/-- Positivity of the standard normal density `stdNormalPDF`. -/
theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x := gaussianPDFReal_pos 0 1 x one_ne_zero
/-- Nonnegativity of the standard normal density `stdNormalPDF`. -/
theorem stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x := (stdNormalPDF_pos x).le
/-- Even symmetry of the standard normal density `stdNormalPDF`. -/
theorem stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x :=
  gaussianPDFReal_zero_neg 1 x

private lemma inv_sqrt_2pi_le1 : (√(2 * Real.pi))⁻¹ ≤ 1 :=
  (inv_le_one₀ (by positivity)).mpr (sqrt_one ▸ sqrt_le_sqrt (by linarith [Real.two_le_pi]))
private lemma stdNormalPDF_le_one (x : ℝ) : stdNormalPDF x ≤ 1 :=
  (stdNormalPDF_eq x).symm ▸ (mul_le_of_le_one_left (by positivity) inv_sqrt_2pi_le1).trans
    (exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x]))
private lemma exp_half_le_two : exp (1 / 2 : ℝ) ≤ 2 := by
  have h := add_one_le_exp (-(1 / 2 : ℝ))
  rw [exp_neg, inv_eq_one_div, le_div_iff₀ (exp_pos _)] at h; linarith only [h]

/-- Normalization constant $\mathcal{N} = \sum_{j \in \mathcal{S}} \frac{1}{s}\phi((j-x)/s)$. -/
noncomputable def discreteNormalNormConst (x s : ℝ) (S : Finset ℤ) : ℝ :=
  ∑ j ∈ S, stdNormalPDF (((j : ℝ) - x) / s) / s
/-- Unfolding formula for `discreteNormalNormConst`. -/
theorem discreteNormalNormConst_def (x s : ℝ) (S : Finset ℤ) :
    discreteNormalNormConst x s S = ∑ j ∈ S, stdNormalPDF (((j : ℝ) - x) / s) / s := rfl
/-- Probability mass function of $\mathrm{dN}(x, s, \mathcal{S})$ on $\mathbb{Z}$. -/
noncomputable def discreteNormalPMF (x s : ℝ) (S : Finset ℤ) (j : ℤ) : ℝ :=
  if j ∈ S then stdNormalPDF (((j : ℝ) - x) / s) / s / discreteNormalNormConst x s S else 0
/-- Unfolding formula for `discreteNormalPMF`. -/
theorem discreteNormalPMF_def (x s : ℝ) (S : Finset ℤ) (j : ℤ) :
    discreteNormalPMF x s S j =
      if j ∈ S then stdNormalPDF (((j : ℝ) - x) / s) / s / discreteNormalNormConst x s S else 0 :=
  rfl

/-- Positivity of `discreteNormalNormConst` when `0 < s` and `S` is nonempty. -/
theorem discreteNormalNormConst_pos {x s : ℝ} (hs : 0 < s) {S : Finset ℤ} (hS : S.Nonempty) :
    0 < discreteNormalNormConst x s S := sum_pos (fun _ _ ↦ div_pos (stdNormalPDF_pos _) hs) hS
/-- Nonnegativity of `discreteNormalPMF` when `0 ≤ s`. -/
theorem discreteNormalPMF_nonneg {x s : ℝ} (hs : 0 ≤ s) (S : Finset ℤ) (j : ℤ) :
    0 ≤ discreteNormalPMF x s S j := by
  rw [discreteNormalPMF]; split_ifs
  · exact div_nonneg (div_nonneg (stdNormalPDF_nonneg _) hs)
      (sum_nonneg fun _ _ ↦ div_nonneg (stdNormalPDF_nonneg _) hs)
  · exact le_rfl

/-- `discreteNormalPMF x s (Finset.Icc 0 k)` is a probability distribution on `Finset.Icc 0 k`
when $s > 0$. -/
theorem isProbDist_discreteNormalPMF_Icc (x : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) : IsProbDist
      (fun j : Finset.Icc (0 : ℤ) k ↦ discreteNormalPMF x s (Finset.Icc (0 : ℤ) k) j.1) := by
  have hZ := discreteNormalNormConst_pos (x := x) hs ⟨0, left_mem_Icc.mpr (Nat.cast_nonneg k)⟩
  refine ⟨fun j ↦ discreteNormalPMF_nonneg hs.le _ j.1, ?_⟩
  rw [sum_coe_sort (Icc (0 : ℤ) k) (discreteNormalPMF x s (Icc (0 : ℤ) k)), ← div_self hZ.ne',
    discreteNormalNormConst, sum_div]
  exact sum_congr rfl fun j hj ↦ by simp [discreteNormalPMF, discreteNormalNormConst, hj]

/-- Standard deviation scale $\sigma = \sqrt{k p q (1 - f)}$. -/
noncomputable def blSigma (n k l : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) * ((l : ℝ) / n) * (1 - (l : ℝ) / n) * (1 - (k : ℝ) / n))
/-- Unfolding formula for `blSigma`. -/
theorem blSigma_def (n k l : ℕ) :
    blSigma n k l =
      Real.sqrt ((k : ℝ) * ((l : ℝ) / n) * (1 - (l : ℝ) / n) * (1 - (k : ℝ) / n)) := rfl
/-- Standardized hypergeometric coordinate $\tilde{x}_j = (j - kp)/\sigma$. -/
noncomputable def blStdZ (n k l : ℕ) (j : ℤ) : ℝ :=
  ((j : ℝ) - (k : ℝ) * ((l : ℝ) / n)) / blSigma n k l
/-- Unfolding formula for `blStdZ`. -/
theorem blStdZ_def (n k l : ℕ) (j : ℤ) :
    blStdZ n k l j = ((j : ℝ) - (k : ℝ) * ((l : ℝ) / n)) / blSigma n k l := rfl

/-- Nonnegativity of the standardization scale `blSigma`. -/
theorem blSigma_nonneg (n k l : ℕ) : 0 ≤ blSigma n k l := sqrt_nonneg _
/-- Positivity of `blSigma` when `0 < k < n` and `0 < l < n`. -/
theorem blSigma_pos {n k l : ℕ} (hk0 : 0 < k) (hkn : k < n) (hl0 : 0 < l) (hln : l < n) :
    0 < blSigma n k l := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hk0) (by positivity))
    (sub_pos.mpr ((div_lt_one hn).mpr (Nat.cast_lt.mpr hln))))
    (sub_pos.mpr ((div_lt_one hn).mpr (Nat.cast_lt.mpr hkn))))

private lemma blSigma_le_sqrt {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) : blSigma n k l ≤ √n := by
  rw [blSigma]; refine sqrt_le_sqrt ?_; rcases Nat.eq_zero_or_pos n with rfl | hn0; · simp
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hp1 : (l : ℝ) / n ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr hl)
  have hf1 : (k : ℝ) / n ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr hk)
  have hq : (l : ℝ) / n * (1 - (l : ℝ) / n) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) hp1).trans
      (by linarith [show 0 ≤ (l : ℝ) / n by positivity])
  rw [mul_assoc (k : ℝ)]; exact ((mul_le_of_le_one_right (by positivity)
    (by linarith [show 0 ≤ (k : ℝ) / n by positivity])).trans
    (mul_le_mul (Nat.cast_le.mpr hk) hq (by positivity) hn.le)).trans_eq (mul_one _)

private lemma sqrt_le_self_of_one_le {n : ℕ} (hn1 : 1 ≤ n) : √n ≤ (n : ℝ) :=
  (sqrt_le_sqrt (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; nlinarith only [this])).trans_eq
    (sqrt_sq (Nat.cast_nonneg n))
private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 1 / x :=
  (exp_neg x ▸ inv_eq_one_div (exp x)) ▸
    one_div_le_one_div_of_le hx (by linarith [add_one_le_exp x])
private lemma range_image_Icc_zero (k : ℕ) :
    (range (k + 1)).image (fun j : ℕ ↦ (j : ℤ)) = Icc (0 : ℤ) k := by
  ext z; simp only [mem_image, mem_range, mem_Icc]; exact ⟨by rintro ⟨j, hj, rfl⟩; omega,
    by rintro ⟨hz0, hzk⟩; obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hz0; exact ⟨j, by omega, rfl⟩⟩

/-! ### 2. Normalization Asymptotics (`Lemma 5.2`) -/

private lemma scaledGaussianPDF_eq {μ σ : ℝ} (hσ : 0 < σ) : let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    v ≠ 0 ∧ (fun t : ℝ ↦ stdNormalPDF ((t - μ) / σ) / σ) = gaussianPDFReal μ v := by
  refine ⟨fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h)), funext fun t ↦ ?_⟩
  rw [gaussianPDFReal_eq_gaussianPDFReal_zero_one μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) t]
  change stdNormalPDF ((t - μ) / σ) / σ = stdNormalPDF ((t - μ) / √(σ ^ 2)) / √(σ ^ 2)
  rw [sqrt_sq hσ.le]

private lemma discreteNormalNormConst_Icc_bounds {μ σ : ℝ} (hσ : 0 < σ) {k : ℕ}
    (hμ0 : 0 < μ) (hμk : μ < k) : |discreteNormalNormConst μ σ (Finset.Icc (0 : ℤ) k) - 1| ≤
      2 / σ + 1 / (μ / σ) ^ 2 + 1 / (((k : ℝ) - μ) / σ) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ stdNormalPDF ((t - μ) / σ) / σ; let k' : ℝ := k
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; obtain ⟨hv, hg_eq⟩ := scaledGaussianPDF_eq (μ := μ) hσ
  have hg_int : Integrable g := by
    change Integrable (fun t ↦ stdNormalPDF ((t - μ) / σ) / σ)
    rw [hg_eq]; exact integrable_gaussianPDFReal μ v
  have hg_tot : ∫ t : ℝ, g t = 1 := hg_eq.symm ▸ integral_gaussianPDFReal_eq_one μ hv
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ div_nonneg (stdNormalPDF_nonneg _) hσ.le
  have hg_le : ∀ t, g t ≤ 1 / σ := fun t ↦ div_le_div_of_nonneg_right (stdNormalPDF_le_one _) hσ.le
  have hsum_eq : discreteNormalNormConst μ σ (Icc (0 : ℤ) k) = ∑ j ∈ range (k + 1), g (j : ℝ) := by
    rw [discreteNormalNormConst, ← range_image_Icc_zero k,
      sum_image (fun a _ b _ h ↦ Int.ofNat_inj.mp h)]; rfl
  obtain ⟨M, hM_eq⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr hμ0.le)
  have hM_le_μ : (M : ℝ) ≤ μ := by exact_mod_cast hM_eq ▸ Int.floor_le μ
  have hM_lt_k : M < k := by exact_mod_cast hM_le_μ.trans_lt hμk
  have hg_anti : AntitoneOn g (Set.Ici μ) := fun s (hs : μ ≤ s) _ _ hst ↦
    div_le_div_of_nonneg_right (antitoneOn_gaussianPDFReal 0 1 (div_nonneg (sub_nonneg.mpr hs)
      hσ.le) (div_nonneg (sub_nonneg.mpr (hs.trans hst)) hσ.le)
      (div_le_div_of_nonneg_right (sub_le_sub_right hst μ) hσ.le)) hσ.le
  let I : ℕ → ℝ := fun j ↦ ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), g t
  have hc (j : ℕ) (y : ℝ) : ∫ _t in (j : ℝ)..((j + 1 : ℕ) : ℝ), y = y := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have hI_le (j : ℕ) : I j ≤ 1 / σ := (intervalIntegral.integral_mono_on (by push_cast; linarith)
    hg_int.intervalIntegrable intervalIntegrable_const fun t _ ↦ hg_le t).trans_eq (hc j _)
  have hI_left (j : ℕ) (hj : j < M) : g (j : ℝ) ≤ I j ∧ I j ≤ g ((j + 1 : ℕ) : ℝ) := by
    have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hsym (u : ℝ) : g (2 * μ - u) = g u := by
      dsimp only [g]; rw [← stdNormalPDF_neg ((u - μ) / σ)]; congr 2; ring
    have hmono {u w : ℝ} (hw : w ≤ μ) (huw : u ≤ w) : g u ≤ g w := by
      rw [← hsym u, ← hsym w]; exact hg_anti (by simp only [Set.mem_Ici]; linarith)
        (by simp only [Set.mem_Ici]; linarith) (by linarith)
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ μ :=
      (by exact_mod_cast hj : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ)).trans hM_le_μ
    exact ⟨(hc j _).symm.trans_le (intervalIntegral.integral_mono_on hle intervalIntegrable_const
        hg_int.intervalIntegrable fun t ht ↦ hmono (ht.2.trans hj1) ht.1),
      (intervalIntegral.integral_mono_on hle hg_int.intervalIntegrable intervalIntegrable_const
        fun t ht ↦ hmono hj1 ht.2).trans_eq (hc j _)⟩
  have hI_right (j : ℕ) (hj : M + 1 ≤ j) : g ((j + 1 : ℕ) : ℝ) ≤ I j ∧ I j ≤ g (j : ℝ) := by
    have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hj0 : μ ≤ (j : ℝ) := (by exact_mod_cast hM_eq ▸ Int.lt_floor_add_one μ :
      μ < (M : ℝ) + 1).le.trans (by exact_mod_cast hj)
    exact ⟨(hc j _).symm.trans_le (intervalIntegral.integral_mono_on hle intervalIntegrable_const
        hg_int.intervalIntegrable fun t ht ↦ hg_anti (hj0.trans ht.1) (hj0.trans hle) ht.2),
      (intervalIntegral.integral_mono_on hle hg_int.intervalIntegrable intervalIntegrable_const
        fun t ht ↦ hg_anti hj0 (hj0.trans ht.1) ht.1).trans_eq (hc j _)⟩
  have hsum_I : ∑ j ∈ range k, I j = ∫ t in (0 : ℝ)..k', g t := by
    simpa [I, k'] using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ (j : ℝ)) (n := k) (f := g) (fun _ _ ↦ hg_int.intervalIntegrable)
  have hsplit_I : ∑ j ∈ range k, I j = (∑ j ∈ range M, I j) + I M + ∑ j ∈ Ico (M + 1) k, I j := by
    rw [range_eq_Ico, ← sum_Ico_consecutive I (Nat.zero_le M) hM_lt_k.le,
      sum_eq_sum_Ico_succ_bot hM_lt_k, range_eq_Ico, add_assoc]
  have hshift (a b : ℕ) :
      ∑ j ∈ Ico (a + 1) (b + 1), g (j : ℝ) = ∑ j ∈ Ico a b, g ((j + 1 : ℕ) : ℝ) := by
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show b + 1 - (a + 1) = b - a by omega]
    exact sum_congr rfl fun r _ ↦ by congr 2; omega
  have hupper :
      discreteNormalNormConst μ σ (Icc (0 : ℤ) k) ≤ (∫ t in (0 : ℝ)..k', g t) + 2 / σ := by
    rw [hsum_eq, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le M) (show M ≤ k + 1 by omega),
      sum_eq_sum_Ico_succ_bot (show M < k + 1 by omega),
      sum_eq_sum_Ico_succ_bot (show M + 1 < k + 1 by omega), hshift (M + 1) k, ← range_eq_Ico]
    have hIM_nn : 0 ≤ I M :=
      intervalIntegral.integral_nonneg (μ := volume) (by push_cast; linarith) fun t _ ↦ hg_nn t
    linarith [sum_le_sum (s := range M) fun j hj ↦ (hI_left j (mem_range.mp hj)).1,
      sum_le_sum (s := Ico (M + 1) k) fun j hj ↦ (hI_right j (mem_Ico.mp hj).1).1, hg_le (M : ℝ),
      hg_le ((M + 1 : ℕ) : ℝ), hIM_nn, hsum_I, hsplit_I,
      show 2 / σ = 1 / σ + 1 / σ by ring]
  have hlower_int :
      ∫ t in (0 : ℝ)..k', g t ≤ discreteNormalNormConst μ σ (Icc (0 : ℤ) k) + 1 / σ := by
    rw [← hsum_I, hsplit_I, hsum_eq, range_eq_Ico (k + 1), range_eq_Ico M]
    have hsub_sum : (∑ j ∈ Ico 1 (M + 1), g (j : ℝ)) + ∑ j ∈ Ico (M + 1) k, g (j : ℝ) ≤
        ∑ j ∈ Ico 0 (k + 1), g (j : ℝ) := by
      rw [sum_Ico_consecutive _ (by omega : 1 ≤ M + 1) (by omega : M + 1 ≤ k)]
      exact sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by simp only [mem_Ico] at hj ⊢; omega)
        (fun _ _ _ ↦ hg_nn _)
    have h1 := sum_le_sum (s := range M) fun j hj ↦ (hI_left j (mem_range.mp hj)).2
    have h2 := sum_le_sum (s := Ico (M + 1) k) fun j hj ↦ (hI_right j (mem_Ico.mp hj).1).2
    rw [range_eq_Ico M] at h1; linarith [h1, h2, hI_le M, hshift 0 M, hsub_sum]
  have htail_compl : 1 - ∫ t in (0 : ℝ)..k', g t ≤ 1 / (μ / σ) ^ 2 + 1 / ((k' - μ) / σ) ^ 2 := by
    set c := min μ (k' - μ); have hc_pos : 0 < c := lt_min hμ0 (sub_pos.mpr hμk)
    have hcheb : (gaussianReal μ v).real (Set.Ioc 0 k')ᶜ ≤ (v : ℝ) / c ^ 2 := by
      have hsub : (Set.Ioc 0 k')ᶜ ⊆ {ω : ℝ | c ≤ |ω - μ|} := fun t ht ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        simp only [Set.mem_ofPred_eq, c, min_le_iff, le_abs]
        rcases ht with h | h; · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (Or.inr (by linarith))
      have h1 := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := μ) (v := v) 2) hc_pos
      simp only [integral_id_gaussianReal, variance_id_gaussianReal, id_eq] at h1
      exact (measureReal_mono (μ := gaussianReal μ v) hsub).trans
        (by simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ (v : ℝ) / c ^ 2)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h1)
    have hmeas_eq : 1 - ∫ t in (0 : ℝ)..k', g t = (gaussianReal μ v).real (Set.Ioc 0 k')ᶜ := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg k), ← hg_tot,
        ← integral_add_compl measurableSet_Ioc hg_int, add_sub_cancel_left, Measure.real,
        gaussianReal_apply_eq_integral μ (v := v) hv, ENNReal.toReal_ofReal
          (setIntegral_nonneg measurableSet_Ioc.compl fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
      exact congrArg (fun f : ℝ → ℝ ↦ ∫ t in (Set.Ioc 0 k')ᶜ, f t) hg_eq
    have hmin_bound : (v : ℝ) / c ^ 2 ≤ 1 / (μ / σ) ^ 2 + 1 / ((k' - μ) / σ) ^ 2 := by
      have hv_eq : (v : ℝ) = σ ^ 2 := rfl; rw [hv_eq]; dsimp only [c]
      rcases le_total μ (k' - μ) with h | h
      · rw [min_eq_left h, show σ ^ 2 / μ ^ 2 = 1 / (μ / σ) ^ 2 by field_simp [hσ.ne', hμ0.ne']]
        linarith [show (0 : ℝ) ≤ 1 / ((k' - μ) / σ) ^ 2 by positivity]
      · rw [min_eq_right h, show σ ^ 2 / (k' - μ) ^ 2 = 1 / ((k' - μ) / σ) ^ 2 by
          field_simp [hσ.ne', (sub_pos.mpr hμk).ne']]
        linarith [show (0 : ℝ) ≤ 1 / (μ / σ) ^ 2 by positivity]
    linarith only [hmeas_eq, hcheb, hmin_bound]
  have hint_le1 : ∫ t in (0 : ℝ)..k', g t ≤ 1 := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg k), ← hg_tot]
    exact setIntegral_le_integral hg_int (ae_of_all _ hg_nn)
  rw [abs_le]; constructor <;> linarith only [hupper, hlower_int, htail_compl, hint_le1,
    show (0 : ℝ) ≤ 1 / (μ / σ) ^ 2 by positivity, show (0 : ℝ) ≤ 1 / ((k' - μ) / σ) ^ 2 by
      positivity, show (0 : ℝ) ≤ 1 / σ by positivity, show 2 / σ = 1 / σ + 1 / σ by ring]

private lemma bl_asymptotic_params {k l : ℕ → ℕ} {lam C : ℝ} (hk : BLSwapAssump k lam)
    (hl : ∀ᶠ n : ℕ in atTop, |(l n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n) :
    ∃ c₀ > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < k n ∧ k n < n ∧ 0 < l n ∧ l n < n ∧
      (1 / 4 : ℝ) ≤ (l n : ℝ) / n ∧ (l n : ℝ) / n ≤ 3 / 4 ∧
      (lam / 2 : ℝ) ≤ (k n : ℝ) / n ∧ (k n : ℝ) / n ≤ 3 / 4 ∧
      c₀ * Real.sqrt n ≤ blSigma n (k n) (l n) := by
  obtain ⟨hlam0, hlam12, htend, _, _⟩ := hk; have hev_k : ∀ᶠ n : ℕ in atTop,
      (lam / 2 : ℝ) ≤ (k n : ℝ) / n ∧ (k n : ℝ) / n ≤ (lam + 1 / 2) / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp htend) (min (lam / 2) ((1 / 2 - lam) / 2))
      (by positivity)] with n hn
    rw [dist_eq, abs_lt] at hn; exact ⟨by linarith [min_le_left (lam / 2) ((1 / 2 - lam) / 2)],
      by linarith [min_le_right (lam / 2) ((1 / 2 - lam) / 2)]⟩
  rw [eventually_atTop] at hev_k hl; obtain ⟨N₀, hN₀⟩ := hev_k; obtain ⟨N₁, hN₁⟩ := hl
  refine ⟨√((lam / 2) * (3 / 16) * ((1 / 2 - lam) / 2)), sqrt_pos.mpr (by positivity),
    max (max N₀ N₁) (Nat.ceil ((4 * |C| + 4) ^ 2) + 16), fun n hn ↦ ?_⟩
  have hn0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnM := le_trans (le_max_right _ _) hn
  let n' : ℝ := n; let k' : ℝ := k n; let l' : ℝ := l n
  have hn_pos : 0 < n' := Nat.cast_pos.mpr (by omega); have hsqrt_pos := sqrt_pos.mpr hn_pos
  obtain ⟨hk_lo, hk_hi⟩ := hN₀ n hn0; have hk_hi34 : k' / n' ≤ 3 / 4 := by linarith
  have hM_bound : 4 * |C| + 4 ≤ √n' := (sqrt_sq (by positivity)).symm.trans_le (sqrt_le_sqrt
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (show Nat.ceil ((4 * |C| + 4) ^ 2) ≤ n by omega))))
  have hl_bounds : -(n' / 4) ≤ l' - n' / 2 ∧ l' - n' / 2 ≤ n' / 4 := abs_le.mp <| by
    have h3 := mul_le_mul_of_nonneg_right (by linarith : 4 * |C| ≤ √n') hsqrt_pos.le
    rw [mul_self_sqrt hn_pos.le] at h3
    exact (hN₁ n hn1).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self C) hsqrt_pos.le).trans (by linarith))
  have hp_lo : (1 / 4 : ℝ) ≤ l' / n' := by rw [le_div_iff₀ hn_pos]; linarith
  have hp_hi : l' / n' ≤ 3 / 4 := by rw [div_le_iff₀ hn_pos]; linarith
  have hkn_lo : (lam / 2) * n' ≤ k' := (le_div_iff₀ hn_pos).mp hk_lo
  have hkn_hi : k' ≤ (3 / 4) * n' := (div_le_iff₀ hn_pos).mp hk_hi34
  have hk_pos : 0 < k' := lt_of_lt_of_le (mul_pos (half_pos hlam0) hn_pos) hkn_lo
  have hln : l n < n := Nat.cast_lt.mp (by linarith only [hl_bounds.2, hn_pos] : l' < n')
  refine ⟨Nat.cast_pos.mp hk_pos, Nat.cast_lt.mp (by linarith only [hkn_hi, hn_pos] : k' < n'),
    Nat.cast_pos.mp (by linarith only [hl_bounds.1, hn_pos] : 0 < l'),
    hln, hp_lo, hp_hi, hk_lo, hk_hi34, ?_⟩
  rw [← sqrt_mul (by positivity), blSigma]; refine sqrt_le_sqrt ?_
  have hb1 : ((lam / 2) * n') * (3 / 16) ≤ k' * ((l' / n') * (1 - l' / n')) :=
    mul_le_mul hkn_lo (by nlinarith only [hp_lo, hp_hi]) (by norm_num) (by positivity)
  have hb2 := mul_le_mul hb1 (by linarith : (1 / 2 - lam) / 2 ≤ 1 - k' / n') (by positivity)
    (mul_nonneg hk_pos.le (mul_nonneg (by linarith only [hp_lo]) (by linarith only [hp_hi])))
  exact ((by ring : (lam / 2) * (3 / 16) * ((1 / 2 - lam) / 2) * n' =
    (((lam / 2) * n') * (3 / 16)) * ((1 / 2 - lam) / 2)).trans_le hb2).trans_eq (by ring)

/-- Normalization constant asymptotics: $|\mathcal{N}_n - 1| \le C' / \sqrt{n}$ when
$\ell_n = n / 2 + O(\sqrt{n})$. -/
theorem discreteNormalNormConst_sub_one_le {k l : ℕ → ℕ} {lam C : ℝ}
    (hk : BLSwapAssump k lam)
    (hl : ∀ᶠ n : ℕ in atTop, |(l n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n) :
    ∃ C' > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |discreteNormalNormConst ((k n : ℝ) * ((l n : ℝ) / n))
        (blSigma n (k n) (l n)) (Finset.Icc (0 : ℤ) (k n)) - 1| ≤ C' / Real.sqrt n := by
  obtain ⟨c₀, hc₀, N, hN⟩ := bl_asymptotic_params hk hl; have hlam0 : 0 < lam := hk.1
  refine ⟨2 / c₀ + 128 / lam ^ 2, by positivity, max N 1, fun n hn ↦ ?_⟩
  obtain ⟨hk0, hkn, hl0, hln, hp_lo, _, hk_lo, _, hsig⟩ :=
    hN n (le_trans (le_max_left _ _) hn)
  have hn1 := le_trans (le_max_right _ _) hn; let n' : ℝ := n; let k' : ℝ := k n
  have hn_pos : 0 < n' := Nat.cast_pos.mpr hn1; have hsqrt_pos := sqrt_pos.mpr hn_pos
  set σ := blSigma n (k n) (l n); set μ := k' * ((l n : ℝ) / n')
  have hσ_pos : 0 < σ := blSigma_pos hk0 hkn hl0 hln
  have hkn_lo : (lam / 2) * n' ≤ k' := (le_div_iff₀ hn_pos).mp hk_lo
  have hrat_aux : (lam / 8) * √n' * σ ≤ (lam / 8) * n' :=
    (mul_le_mul_of_nonneg_left (blSigma_le_sqrt hkn.le hln.le) (by positivity)).trans_eq
      (by rw [mul_assoc, mul_self_sqrt hn_pos.le])
  obtain ⟨hrat1, hrat2⟩ : (lam / 8) * √n' ≤ μ / σ ∧ (lam / 8) * √n' ≤ (k' - μ) / σ := by
    have hstep : (lam / 8) * √n' * σ ≤ k' * (1 / 4) := by
      linarith only [hrat_aux, mul_le_mul_of_nonneg_right hkn_lo (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hσ_pos]; exact hstep.trans (mul_le_mul_of_nonneg_left hp_lo (by positivity))
    · rw [le_div_iff₀ hσ_pos, ← (by dsimp only [μ]; ring : k' * (1 - (l n : ℝ) / n') = k' - μ)]
      exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hb1 : 2 / σ ≤ (2 / c₀) / √n' := by
    rw [div_div, div_le_div_iff₀ hσ_pos (mul_pos hc₀ hsqrt_pos)]; linarith only [hsig]
  have hb_sq {z : ℝ} (hz : (lam / 8) * √n' ≤ z) : 1 / z ^ 2 ≤ (64 / lam ^ 2) / √n' := by
    have hsq : (lam ^ 2 / 64) * n' ≤ z ^ 2 :=
      (by rw [mul_pow, sq_sqrt hn_pos.le]; ring :
        (lam ^ 2 / 64) * n' = ((lam / 8) * √n') ^ 2).trans_le
        (pow_le_pow_left₀ (by positivity) hz 2)
    have h1 : (lam ^ 2 / 64) * √n' ≤ z ^ 2 := by
      nlinarith only [hsq, sqrt_le_self_of_one_le hn1, pow_pos hlam0 2]
    rw [div_div,
      div_le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le (by positivity) hz)) (by positivity)]
    linarith only [h1, show 1 * (lam ^ 2 * √n') = 64 * ((lam ^ 2 / 64) * √n') by ring]
  refine (discreteNormalNormConst_Icc_bounds hσ_pos (mul_pos (Nat.cast_pos.mpr hk0) (by linarith))
    (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hk0) (by linarith))).trans ?_
  linarith only [hb1, hb_sq hrat1, hb_sq hrat2, show (2 / c₀ + 128 / lam ^ 2) / √n' =
    (2 / c₀) / √n' + (64 / lam ^ 2) / √n' + (64 / lam ^ 2) / √n' by ring]

/-! ### 3. Hypergeometric Hoeffding Tail Bound (`line 871`) -/

private lemma bernoulli_mgf_le_hoeffding {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    1 - p + p * exp θ ≤ exp (p * θ + θ ^ 2 / 8) := by
  let pU : unitInterval := ⟨p, hp0, hp1⟩; let μB := Ber((1 : ℝ), 0, pU)
  have hb : ∀ᵐ x ∂μB, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact bernoulliMeasure_apply_of_notMem_of_notMem pU measurableSet_Icc.compl
      (by simp) (by simp)
  have hmgf := (hasSubgaussianMGF_of_mem_Icc (μ := μB) measurable_id.aemeasurable hb).mgf_le θ
  simp only [mgf, id_eq] at hmgf; rw [integral_id_bernoulliMeasure pU] at hmgf
  rw [integral_congr_ae (ae_of_all _ fun ω ↦ by
      change exp (θ * (ω - p)) = exp (-(θ * p)) * exp (θ * ω)
      rw [mul_sub, exp_sub, div_eq_mul_inv, ← exp_neg, mul_comm]), integral_const_mul] at hmgf
  change exp (-(θ * p)) * mgf id μB θ ≤ _ at hmgf; rw [mgf_id_bernoulliMeasure] at hmgf
  have hmul := mul_le_mul_of_nonneg_left hmgf (exp_pos (θ * p)).le
  rw [← exp_add, ← mul_assoc, ← exp_add, show θ * p + -(θ * p) = 0 by ring, exp_zero,
    one_mul] at hmul; exact hmul.trans_eq (by congr 1; norm_num; ring)

private lemma perm_avg_eq_powersetCard_avg {n k : ℕ} (hk : k ≤ n) (g : Finset (Fin n) → ℝ) :
    ((n.choose k : ℝ))⁻¹ * ∑ u ∈ (Finset.univ : Finset (Fin n)).powersetCard k, g u =
      (Nat.factorial n : ℝ)⁻¹ * ∑ perm : Equiv.Perm (Fin n),
        g ((Finset.univ.map (Fin.castLEEmb hk)).map perm.toEmbedding) := by
  let U : Finset (Fin n) := univ
  let E : Finset (Fin n) := (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk)
  let toSub : Equiv.Perm (Fin n) → Finset (Fin n) := fun perm ↦ E.map perm.toEmbedding
  have h1 : toSub 1 = E := Finset.map_refl
  have hcomp (α β : Equiv.Perm (Fin n)) : (toSub β).map α.toEmbedding = toSub (α * β) := by
    dsimp only [toSub]; rw [Finset.map_map]; rfl
  have hfib : ∀ u ∈ U.powersetCard k, #(univ.filter (fun perm : Equiv.Perm (Fin n) ↦ toSub perm =
      u)) = #(univ.filter (fun perm : Equiv.Perm (Fin n) ↦ toSub perm = toSub 1)) := fun u hu ↦ by
    let e : {x : Fin n // x ∈ toSub 1} ≃ {x : Fin n // x ∈ u} :=
      equivOfCardEq (by simp [toSub, E, (mem_powersetCard.mp hu).2])
    let σ₀ : Equiv.Perm (Fin n) := e.extendSubtype
    have hσ₀ : toSub σ₀ = u := eq_of_subset_of_card_le (fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; have hy1 : y ∈ toSub 1 := h1.symm ▸ hy
        simp only [Equiv.toEmbedding_apply, σ₀, Equiv.extendSubtype_apply_of_mem e y hy1]
        exact (e ⟨y, hy1⟩).2) (by simp [toSub, E, (mem_powersetCard.mp hu).2])
    dsimp only [toSub] at hσ₀
    refine card_bij (fun perm _ ↦ σ₀⁻¹ * perm) (fun perm hperm ↦ mem_filter.mpr ⟨mem_univ _,
      (map_inj (f := σ₀.toEmbedding)).mp (by
        rw [hcomp, mul_inv_cancel_left, (mem_filter.mp hperm).2, h1, hσ₀])⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h) (fun τ hτ ↦ ⟨σ₀ * τ, mem_filter.mpr ⟨mem_univ _, by
        have hτ' : toSub τ = toSub 1 := (mem_filter.mp hτ).2; rw [← hcomp, hτ', h1, hσ₀]⟩,
        inv_mul_cancel_left σ₀ τ⟩)
  have hsum (h : Finset (Fin n) → ℝ) : ∑ perm : Equiv.Perm (Fin n), h (toSub perm) =
      (#(univ.filter (fun perm : Equiv.Perm (Fin n) ↦ toSub perm = toSub 1)) : ℝ) *
        ∑ u ∈ U.powersetCard k, h u := by
    rw [← sum_fiberwise_of_maps_to (g := toSub) (t := U.powersetCard k)
      (fun perm _ ↦ mem_powersetCard.mpr ⟨subset_univ _, by simp [toSub, E]⟩)
      (fun perm ↦ h (toSub perm)), mul_sum]
    exact sum_congr rfl fun u hu ↦ by
      rw [sum_congr rfl (fun perm hperm ↦ by rw [(mem_filter.mp hperm).2]), sum_const, nsmul_eq_mul,
        ← hfib u hu]
  have hcnt := hsum (fun _ ↦ 1); simp only [sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_one, card_powersetCard, U] at hcnt
  change ((n.choose k : ℝ))⁻¹ * ∑ u ∈ U.powersetCard k, g u = _
  rw [hsum g, hcnt]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hk)]

private lemma hypergeometric_mgf_le_hoeffding {n l k : ℕ} (hk : k ≤ n) (hl : l ≤ n) (θ : ℝ) :
    mgf id ((hypergeometricMeasure n l k).map (Nat.cast : ℕ → ℝ)) θ ≤
      Real.exp ((k : ℝ) * ((l : ℝ) / n) * θ + (k : ℝ) * θ ^ 2 / 8) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := ⟨by omega, by omega⟩; simp only [mgf, id_eq]
    rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
      integral_hypergeometricMeasure _ (hK := le_rfl)]; simp
  let n' : ℝ := n; have hn_pos : 0 < n' := Nat.cast_pos.mpr hn0
  let U : Finset (Fin n) := univ; let T : Finset (Fin n) := U.filter (fun i : Fin n ↦ (i : ℕ) < l)
  have hT_card : #T = l := by rw [← Fintype.card_subtype]; exact Fintype.card_fin_lt_of_le hl
  let X : Fin n → ℝ := fun x ↦ if x ∈ T then 1 else 0
  have hlaw := map_card_inter_uniformOn_powersetCard U T k
  rw [card_univ, Fintype.card_fin, univ_inter, hT_card] at hlaw
  have hmgf_eq : mgf id ((hypergeometricMeasure n l k).map (Nat.cast : ℕ → ℝ)) θ =
      (n.choose k : ℝ)⁻¹ * ∑ u ∈ U.powersetCard k, exp (θ * (#(u ∩ T) : ℝ)) := by
    simp only [mgf]; rw [← hlaw, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
      integral_map (aemeasurable_uniformOn_finset _ _) (by fun_prop), integral_uniformOn_finset,
      card_powersetCard, card_univ, Fintype.card_fin]; simp [U, smul_eq_mul]
  have hcard_eq (perm : Equiv.Perm (Fin n)) : ∑ i : Fin k, X (perm (Fin.castLEEmb hk i)) =
      (#(((Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk)).map perm.toEmbedding ∩ T) :
        ℝ) := by
    have hcard : #(univ.filter fun i : Fin k ↦ perm (Fin.castLEEmb hk i) ∈ T) =
        #(((Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk)).map perm.toEmbedding ∩ T) :=
      card_bij (fun i _ ↦ perm (Fin.castLEEmb hk i)) (fun i hi ↦ mem_inter.mpr ⟨Finset.mem_map.mpr
          ⟨_, Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩, rfl⟩, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ (Fin.castLEEmb hk).injective (perm.injective h))
        (fun x hx ↦ by
          obtain ⟨hx1, hxT⟩ := mem_inter.mp hx; obtain ⟨y, hy1, rfl⟩ := Finset.mem_map.mp hx1
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy1
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hxT⟩, rfl⟩)
    rw [← hcard]; simp [X, sum_boole]
  have hwr_eq : (n' ^ k)⁻¹ * ∑ σ : Fin k → Fin n, exp (θ * ∑ i : Fin k, X (σ i)) =
      (1 - (l : ℝ) / n' + ((l : ℝ) / n') * exp θ) ^ k := by
    have hprod : ∑ σ : Fin k → Fin n, exp (θ * ∑ i : Fin k, X (σ i)) =
        (∑ x : Fin n, exp (θ * X x)) ^ k := by
      simp_rw [mul_sum, exp_sum]
      rw [← Fintype.prod_sum (fun (_ : Fin k) (j : Fin n) ↦ exp (θ * X j)),
        prod_const, card_univ, Fintype.card_fin]
    have hsum_x : ∑ x : Fin n, exp (θ * X x) = ((n - l : ℕ) : ℝ) + (l : ℝ) * exp θ := by
      simp_rw [X, apply_ite (fun y ↦ exp (θ * y)), mul_one, mul_zero, exp_zero, sum_ite, sum_const,
        nsmul_eq_mul, mul_one, filter_univ_mem, hT_card, show #(univ.filter fun x : Fin n ↦ x ∉ T) =
          n - l by rw [show univ.filter (fun x : Fin n ↦ x ∉ T) = Tᶜ by ext x; simp, card_compl,
            Fintype.card_fin, hT_card]]; ring
    rw [hprod, hsum_x, ← inv_pow, ← mul_pow]; congr 1
    dsimp only [n']; rw [Nat.cast_sub hl]; field_simp [hn_pos.ne']
  rw [hmgf_eq, perm_avg_eq_powersetCard_avg hk]; simp_rw [← hcard_eq]
  have hp1 : (l : ℝ) / n' ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hl)
  have hbase_nn : 0 ≤ 1 - (l : ℝ) / n' + ((l : ℝ) / n') * exp θ := by
    have hp0 : 0 ≤ (l : ℝ) / n' := by positivity
    nlinarith only [hp0, hp1, exp_pos θ]
  refine ((hoeffding_withoutReplacement_le_withReplacement_sum_castLE
    (convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ θ)) hk X
    (fun _ _ ↦ Set.mem_univ _)).trans_eq hwr_eq).trans ((pow_le_pow_left₀ hbase_nn
      (bernoulli_mgf_le_hoeffding (by positivity) hp1 θ) k).trans_eq (by
        rw [← exp_nat_mul]; congr 1; ring))

/-- Two-sided Hoeffding tail bound for $\mathrm{Hyper}(n, \ell, k)$:
$\mathbb{P}(|H - kp| \ge t) \le 2 e^{-2t^2/k}$. -/
theorem hypergeometricMeasure_abs_sub_ge_le {n l k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ n) (hl : l ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (hypergeometricMeasure n l k).real {j : ℕ | t ≤ |(j : ℝ) - (k : ℝ) * ((l : ℝ) / n)|} ≤
      2 * Real.exp (-2 * t ^ 2 / k) := by
  let _ : IsProbabilityMeasure (hypergeometricMeasure n l k) :=
    isProbabilityMeasure_hypergeometricMeasure hl hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0; set μ : ℝ := (k : ℝ) * ((l : ℝ) / n)
  let μH_real : Measure ℝ := (hypergeometricMeasure n l k).map (Nat.cast : ℕ → ℝ)
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) μH_real (hypergeometricMeasure n l k) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hupper : (hypergeometricMeasure n l k).real {j : ℕ | t ≤ (j : ℝ) - μ} ≤
      exp (-2 * t ^ 2 / k) := by
    rw [show {j : ℕ | t ≤ (j : ℝ) - μ} = {j : ℕ | t + μ ≤ (j : ℝ)} by
        ext j; simp only [Set.mem_ofPred_eq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      hcast.measureReal_eq (p := fun x : ℝ ↦ t + μ ≤ x) measurableSet_Ici]
    refine ((measure_ge_le_exp_mul_mgf (t + μ) (by positivity)
      (integrable_map_cast_hypergeometricMeasure _ n l k)).trans (mul_le_mul_of_nonneg_left
        (hypergeometric_mgf_le_hoeffding hk hl (4 * t / k)) (exp_pos _).le)).trans_eq ?_
    rw [← exp_add]; congr 1; field_simp [hk_pos.ne']; ring
  have hlower : (hypergeometricMeasure n l k).real {j : ℕ | t ≤ -((j : ℝ) - μ)} ≤
      exp (-2 * t ^ 2 / k) := by
    rw [show {j : ℕ | t ≤ -((j : ℝ) - μ)} = {j : ℕ | (j : ℝ) ≤ μ - t} by
        ext j; simp only [Set.mem_ofPred_eq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      hcast.measureReal_eq (p := fun x : ℝ ↦ x ≤ μ - t) measurableSet_Iic]
    refine ((measure_le_le_exp_mul_mgf (μ - t) (neg_nonpos.mpr (by positivity))
      (integrable_map_cast_hypergeometricMeasure _ n l k)).trans (mul_le_mul_of_nonneg_left
        (hypergeometric_mgf_le_hoeffding hk hl (-(4 * t / k))) (exp_pos _).le)).trans_eq ?_
    rw [← exp_add]; congr 1; field_simp [hk_pos.ne']; ring
  linarith only [hupper, hlower, TauCeti.measureReal_le_abs_le_add
    (μ := hypergeometricMeasure n l k) (f := fun j : ℕ ↦ (j : ℝ) - μ) (ε := t)]

/-! ### 4. Local Normal Approximation (`Lemma 5.3`, ) -/

private lemma hypergeometric_real_singleton_eq_three_binomial {n k l j : ℕ}
    (hjk : j ≤ k) (hjl : j ≤ l) (hlj : l - j ≤ n - k) (hkn : k ≤ n) (hln : l ≤ n) :
    (hypergeometricMeasure n l k).real {j} =
      ((k.choose j : ℝ) * ((l : ℝ) / n) ^ j * (1 - (l : ℝ) / n) ^ (k - j)) *
        (((n - k).choose (l - j) : ℝ) * ((l : ℝ) / n) ^ (l - j) *
          (1 - (l : ℝ) / n) ^ (n - k - (l - j))) /
        ((n.choose l : ℝ) * ((l : ℝ) / n) ^ l * (1 - (l : ℝ) / n) ^ (n - l)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · obtain ⟨rfl, rfl, rfl⟩ : k = 0 ∧ l = 0 ∧ j = 0 := ⟨by omega, by omega, by omega⟩
    simp [Measure.real]
  let n' : ℝ := n; have hn_pos : 0 < n' := Nat.cast_pos.mpr hn0
  let D := j.factorial * (l - j).factorial * (k - j).factorial * (n - k - (l - j)).factorial
  have h1 : l.choose j * (n - l).choose (k - j) * D = l.factorial * (n - l).factorial := calc
    _ = (l.choose j * j.factorial * (l - j).factorial) * ((n - l).choose (k - j) *
          (k - j).factorial * (n - l - (k - j)).factorial) := by
        dsimp only [D]; rw [show n - l - (k - j) = n - k - (l - j) by omega]; ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hjl,
        Nat.choose_mul_factorial_mul_factorial (by omega)]
  have h2 : k.choose j * (n - k).choose (l - j) * D = k.factorial * (n - k).factorial := calc
    _ = (k.choose j * j.factorial * (k - j).factorial) *
          ((n - k).choose (l - j) * (l - j).factorial * (n - k - (l - j)).factorial) := by
        dsimp only [D]; ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hjk,
        Nat.choose_mul_factorial_mul_factorial hlj]
  have hchoose_nat : l.choose j * (n - l).choose (k - j) * n.choose l =
      k.choose j * (n - k).choose (l - j) * n.choose k :=
    Nat.mul_right_cancel (by positivity : 0 < D) <| calc
      _ = (l.factorial * (n - l).factorial) * n.choose l := by rw [← h1]; ring
      _ = n.factorial := by rw [mul_comm, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hln]
      _ = (k.factorial * (n - k).factorial) * n.choose k := by
          rw [mul_comm, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkn]
      _ = _ := by rw [← h2]; ring
  rw [hypergeometricMeasure_real_singleton hln j, ite_eq_left_iff.mpr (fun h ↦ absurd hjk h),
    show ((l.choose j : ℝ) * ((n - l).choose (k - j) : ℝ)) / (n.choose k : ℝ) =
      ((k.choose j : ℝ) * ((n - k).choose (l - j) : ℝ)) / (n.choose l : ℝ) by
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hkn))
        (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hln))]; exact_mod_cast hchoose_nat]
  by_cases hl0 : l = 0
  · subst hl0; obtain rfl : j = 0 := by omega
    simp
  by_cases hln_eq : l = n
  · subst hln_eq; obtain rfl : j = k := by omega
    have h1 : (l : ℝ) / (l : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hl0); simp [h1]
  let p := (l : ℝ) / n'; let q := 1 - p
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
  have hq_pos : 0 < q := sub_pos.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (by omega)))
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hln))
    (by have := Nat.choose_ne_zero hln; positivity)]
  calc ((k.choose j : ℝ) * ((n - k).choose (l - j) : ℝ)) * ((n.choose l : ℝ) * p ^ l * q ^ (n - l))
      = (n.choose l : ℝ) * ((k.choose j : ℝ) * ((n - k).choose (l - j) : ℝ)) *
          (p ^ j * p ^ (l - j)) * (q ^ (k - j) * q ^ (n - k - (l - j))) := by
        rw [← pow_add, show j + (l - j) = l by omega, ← pow_add,
          show (k - j) + (n - k - (l - j)) = n - l by omega]; ring
    _ = _ := by ring

private lemma abs_log_one_add_le_two_abs {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |log (1 + y)| ≤ 2 * |y| := by
  have hy1 : 0 < 1 + y := by linarith
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg (log_nonneg (by linarith)), abs_of_nonneg hy0]
    exact (log_le_sub_one_of_pos hy1).trans (by linarith)
  · rw [abs_of_neg (log_neg hy1 (by linarith)), abs_of_neg hy0]
    have h1 := log_le_sub_one_of_pos (inv_pos.mpr hy1); rw [log_inv] at h1
    have h2 : (1 + y)⁻¹ - 1 ≤ 2 * (-y) := by
      rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hy1]; nlinarith only [hy, hy0, hy1]
    linarith only [h1, h2]

private lemma abs_exp_sub_one_le_abs_mul_one_add_exp (y : ℝ) : |exp y - 1| ≤ |y| * (1 + exp y) := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg (sub_nonneg.mpr (one_le_exp hy0)), abs_of_nonneg hy0]
    have h1 : exp y - 1 ≤ y * exp y := by
      have h2 := mul_le_mul_of_nonneg_left (exp_neg y ▸ add_one_le_exp (-y)) (exp_pos y).le
      rw [mul_add, mul_one, mul_inv_cancel₀ (exp_pos y).ne'] at h2; linarith
    nlinarith only [hy0, h1, exp_pos y]
  · rw [abs_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr hy0)), abs_of_neg hy0]
    nlinarith only [hy0, show 1 - exp y ≤ -y by linarith [add_one_le_exp y], exp_pos y]

private lemma binomial_log_normal_bound {N M R : ℕ} (hMR : M + R = N)
    {p Δ B : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hB1 : 1 ≤ B) (hBN : B ≤ (N : ℝ))
    (hBM : B ≤ (M : ℝ)) (hBR : B ≤ (R : ℝ))
    (hΔ : |Δ| ≤ (1 / 2 : ℝ) * ((N : ℝ) * p * (1 - p))) (hM_eq : (M : ℝ) = (N : ℝ) * p + Δ) :
    let v : ℝ := (N : ℝ) * p * (1 - p)
    |Real.log ((N.choose M : ℝ) * p ^ M * (1 - p) ^ R) -
      (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * v) - Δ ^ 2 / (2 * v))| ≤
      1 / (6 * B) + |Δ| / v + |Δ| ^ 3 / (3 * v ^ 2) := by
  intro v; obtain ⟨hN, hM, hR⟩ : 1 ≤ N ∧ 1 ≤ M ∧ 1 ≤ R := ⟨Nat.one_le_cast.mp (hB1.trans hBN),
    Nat.one_le_cast.mp (hB1.trans hBM), Nat.one_le_cast.mp (hB1.trans hBR)⟩
  let N' : ℝ := N; let M' : ℝ := M; let R' : ℝ := R; set q : ℝ := 1 - p
  obtain ⟨hN_pos, hM_pos, hR_pos, hq0⟩ : 0 < N' ∧ 0 < M' ∧ 0 < R' ∧ 0 < q :=
    ⟨Nat.cast_pos.mpr hN, Nat.cast_pos.mpr hM, Nat.cast_pos.mpr hR, sub_pos.mpr hp1⟩
  have hNp_pos := mul_pos hN_pos hp0; have hNq_pos := mul_pos hN_pos hq0
  have hv_pos : 0 < v := mul_pos hNp_pos hq0
  set u : ℝ := Δ / (N' * p); set w : ℝ := -Δ / (N' * q); have hΔ_b := abs_le.mp hΔ
  have hu_ge : -(1 / 2 : ℝ) ≤ u := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hNp_pos.le (by linarith : q ≤ 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [u]; rw [le_div_iff₀ hNp_pos]; linarith only [hΔ_b.1, h1]
  have hw_ge : -(1 / 2 : ℝ) ≤ w := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hNq_pos.le hp1.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [w]; rw [le_div_iff₀ hNq_pos]
    linarith only [hΔ_b.2, h1, show (1 / 2 : ℝ) * (N' * p * q) = (1 / 2) * (N' * q * p) by ring]
  have hu_pos : 0 < 1 + u := (by linarith); have hw_pos : 0 < 1 + w := (by linarith)
  have hNR : N' = M' + R' := by dsimp only [N', M', R']; exact_mod_cast hMR.symm
  have hM_u : M' = N' * p * (1 + u) := by dsimp only [u]; field_simp [hNp_pos.ne']; linarith
  have hR_w : R' = N' * q * (1 + w) := by dsimp only [w]; field_simp [hNq_pos.ne']; linarith
  let S : ℕ → ℝ := fun a ↦ log (Stirling.stirlingSeq a / √Real.pi)
  let kl : ℝ → ℝ := fun y ↦ (1 + y) * log (1 + y) - y - y ^ 2 / 2
  have hfac {a : ℕ} (ha : 1 ≤ a) : log (a.factorial : ℝ) =
      S a + (1 / 2 : ℝ) * log (2 * Real.pi * (a : ℝ)) + (a : ℝ) * log (a : ℝ) - (a : ℝ) := by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hst : 0 < Stirling.stirlingSeq a := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ha; exact Stirling.stirlingSeq'_pos r
    rw [show S a = log (Stirling.stirlingSeq a) - log √Real.pi from
        log_div hst.ne' (sqrt_pos.mpr Real.pi_pos).ne', Stirling.log_stirlingSeq_formula a,
      log_sqrt Real.pi_pos.le, log_mul (by norm_num) ha_pos.ne',
      log_mul (by positivity) ha_pos.ne', log_mul (by norm_num) Real.pi_pos.ne',
      log_div ha_pos.ne' (exp_pos 1).ne', log_exp]; ring
  have hch : (N.choose M : ℝ) = (N.factorial : ℝ) / ((M.factorial : ℝ) * (R.factorial : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by simpa [show N - M = R by omega, mul_assoc] using
      Nat.choose_mul_factorial_mul_factorial (show M ≤ N by omega) :
      N.choose M * (M.factorial * R.factorial) = N.factorial)
  have hdecomp : log ((N.choose M : ℝ) * p ^ M * q ^ R) - (-(1 / 2 : ℝ) * log (2 * Real.pi * v) -
      Δ ^ 2 / (2 * v)) = (S N - S M - S R) - (1 / 2 : ℝ) * (log (1 + u) + log (1 + w)) -
        (N' * p * kl u + N' * q * kl w) := by
    have hlin : N' * p * u + N' * q * w = 0 := by
      dsimp only [u, w]; field_simp [hNp_pos.ne', hNq_pos.ne']; ring
    have hqd : N' * p * (u ^ 2 / 2) + N' * q * (w ^ 2 / 2) = Δ ^ 2 / (2 * v) := by
      dsimp only [u, w, v]; field_simp [hNp_pos.ne', hNq_pos.ne']; ring
    have hlog2pi : log (2 * Real.pi * N') - log (2 * Real.pi * M') - log (2 * Real.pi * R') +
        log (2 * Real.pi * v) = -(log (1 + u) + log (1 + w)) := by
      have hpv : 0 < 2 * Real.pi * v := mul_pos (by positivity) hv_pos
      rw [← log_div (by positivity) (by positivity), ← log_div (by positivity) (by positivity),
        ← log_mul (by positivity) hpv.ne', ← log_mul (by positivity) (by positivity), ← log_inv]
      congr 1; rw [hM_u, hR_w]; dsimp only [v]
      field_simp [hN_pos.ne', hp0.ne', hq0.ne', hu_pos.ne', hw_pos.ne']; ring
    rw [hch, log_mul (by positivity) (pow_pos hq0 R).ne',
      log_mul (by positivity) (pow_pos hp0 M).ne',
      log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, hfac hN, hfac hM, hfac hR]
    have h1u1w : N' * p * (1 + u) + N' * q * (1 + w) = N' := by linarith only [hNR, hM_u, hR_w]
    have hmain : N' * log N' - M' * log M' - R' * log R' + M' * log p + R' * log q =
        -(N' * p * (1 + u) * log (1 + u) + N' * q * (1 + w) * log (1 + w)) := by
      rw [hM_u, hR_w, log_mul hNp_pos.ne' hu_pos.ne', log_mul hNq_pos.ne' hw_pos.ne',
        log_mul hN_pos.ne' hp0.ne', log_mul hN_pos.ne' hq0.ne',
        show N' * log N' = (N' * p * (1 + u) + N' * q * (1 + w)) * log N' by rw [h1u1w]]; ring
    dsimp only [kl]; linarith only [hNR, hlin, hqd, hlog2pi, hmain]
  have hSb {a : ℕ} (ha : 1 ≤ a) (hBa : B ≤ (a : ℝ)) : 0 ≤ S a ∧ S a ≤ 1 / (12 * B) :=
    ⟨Stirling.log_stirlingSeq_div_sqrt_pi_nonneg ha,
      (Stirling.log_stirlingSeq_div_sqrt_pi_le ha).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))⟩
  obtain ⟨hSN0, hSN1⟩ := hSb hN hBN; obtain ⟨hSM0, hSM1⟩ := hSb hM hBM
  obtain ⟨hSR0, hSR1⟩ := hSb hR hBR
  have hS_abs : |S N - S M - S R| ≤ 1 / (6 * B) := by
    rw [abs_le]; constructor <;> linarith only [hSN0, hSN1, hSM0, hSM1, hSR0, hSR1,
      show 1 / (6 * B) = 2 * (1 / (12 * B)) by ring]
  have hlog_abs : |(1 / 2 : ℝ) * (log (1 + u) + log (1 + w))| ≤ |Δ| / v := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (abs_log_one_add_le_two_abs hu_ge) (abs_log_one_add_le_two_abs hw_ge)))
      (by norm_num)).trans_eq ?_
    dsimp only [u, w, v]; simp only [abs_div, abs_neg, abs_of_pos hNp_pos, abs_of_pos hNq_pos]
    field_simp [hN_pos.ne', hp0.ne', hq0.ne']; dsimp only [q]; ring
  have hkl_abs : |N' * p * kl u + N' * q * kl w| ≤ |Δ| ^ 3 / (3 * v ^ 2) := by
    have hpq2 : p ^ 2 + q ^ 2 ≤ 1 := by dsimp only [q]; nlinarith only [hp0, hp1]
    refine ((abs_add_le _ _).trans (by rw [abs_mul (N' * p), abs_mul (N' * q),
      abs_of_pos hNp_pos, abs_of_pos hNq_pos])).trans ((add_le_add (mul_le_mul_of_nonneg_left
        (kl_remainder_abs_le hu_ge) hNp_pos.le) (mul_le_mul_of_nonneg_left
        (kl_remainder_abs_le hw_ge) hNq_pos.le)).trans ?_)
    dsimp only [u, w, v]; simp only [abs_div, abs_neg, abs_of_pos hNp_pos, abs_of_pos hNq_pos]
    exact (by field_simp [hN_pos.ne', hp0.ne', hq0.ne'] :
      N' * p * ((|Δ| / (N' * p)) ^ 3 / 3) + N' * q * ((|Δ| / (N' * q)) ^ 3 / 3) =
        (|Δ| ^ 3 / (3 * (N' * p * q) ^ 2)) * (q ^ 2 + p ^ 2)).trans_le
      (mul_le_of_le_one_right (by positivity) (by linarith only [hpq2]))
  rw [hdecomp]; exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    (add_le_add (add_le_add hS_abs hlog_abs) hkl_abs)

private lemma hypergeometric_pointwise_large_sigma {n k l j : ℕ}
    (hk0 : 0 < k) (hkn : k < n) (hl0 : 0 < l) (hln : l < n) (hsig16 : 16 < blSigma n k l)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 2)
    (hz_lo : -δ * blSigma n k l ≤ blStdZ n k l j) (hz_hi : blStdZ n k l j ≤ 0) :
    |(hypergeometricMeasure n l k).real {j} - stdNormalPDF (blStdZ n k l j) / blSigma n k l| ≤
      (400 / blSigma n k l ^ 2) * Real.exp (-blStdZ n k l j ^ 2 / 6) := by
  let n' : ℝ := n; let k' : ℝ := k; let l' : ℝ := l; let nk' : ℝ := ((n - k : ℕ) : ℝ)
  set σ := blSigma n k l; set z := blStdZ n k l j; set A := 1 + |z| + |z| ^ 3 / 3
  set B := (1 / 2 : ℝ) * σ ^ 2
  obtain ⟨hn_pos, hk_pos, hl_pos, hnk_pos⟩ : 0 < n' ∧ 0 < k' ∧ 0 < l' ∧ 0 < nk' :=
    ⟨Nat.cast_pos.mpr (by omega), Nat.cast_pos.mpr hk0, Nat.cast_pos.mpr hl0,
     Nat.cast_pos.mpr (by omega)⟩
  set p : ℝ := l' / n'; set q : ℝ := 1 - p; set f : ℝ := k' / n'
  have hp1 : p < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hln)
  have hf1 : f < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)
  obtain ⟨hp0, hq0, hf0, h1f0, hσ_pos⟩ : 0 < p ∧ 0 < q ∧ 0 < f ∧ 0 < 1 - f ∧ 0 < σ :=
    ⟨div_pos hl_pos hn_pos, sub_pos.mpr hp1, div_pos hk_pos hn_pos, sub_pos.mpr hf1,
     by linarith only [hsig16]⟩
  have hσ_sq : σ ^ 2 = k' * p * q * (1 - f) := sq_sqrt (by positivity)
  have hσ_gt256 : 256 < σ ^ 2 := by nlinarith only [hsig16]
  have hnk_eq : nk' = n' * (1 - f) := by
    dsimp only [nk', f, k', n']
    rw [Nat.cast_sub hkn.le, mul_sub, mul_one, mul_div_cancel₀ _ hn_pos.ne']
  have hσ2_kp : σ ^ 2 ≤ k' * p := (le_of_eq (hσ_sq.trans (by ring :
      k' * p * q * (1 - f) = (k' * p) * (q * (1 - f))))).trans
    (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left h1f0.le (by linarith : q ≤ 1)).trans (by linarith)))
  have hσ2_kq : σ ^ 2 ≤ k' * q := (le_of_eq (hσ_sq.trans (by ring :
      k' * p * q * (1 - f) = (k' * q) * (p * (1 - f))))).trans
    (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left h1f0.le hp1.le).trans (by linarith)))
  have hσ2_nkp : σ ^ 2 ≤ nk' * p := by
    rw [hσ_sq, hnk_eq]; exact (by ring : k' * p * q * (1 - f) = (k' * q) * (p * (1 - f))).trans_le
      ((mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hk_pos.le (by linarith)).trans
        (Nat.cast_le.mpr hkn.le)) (by positivity)).trans_eq (by ring))
  have hσ2_nkq : σ ^ 2 ≤ nk' * q := by
    rw [hσ_sq, hnk_eq]; exact (by ring : k' * p * q * (1 - f) = (k' * p) * (q * (1 - f))).trans_le
      ((mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hk_pos.le hp1.le).trans
        (Nat.cast_le.mpr hkn.le)) (by positivity)).trans_eq (by ring))
  set Δ : ℝ := (j : ℝ) - k' * p
  have hΔ_eq : Δ = σ * z := by
    dsimp only [z, blStdZ, Δ, σ, p, k', l', n']; rw [Int.cast_natCast, mul_div_cancel₀ _ hσ_pos.ne']
  have hz_abs : |z| ≤ (1 / 2 : ℝ) * σ := by
    rw [abs_le]; constructor <;>
      nlinarith only [show -δ * σ ≤ z from hz_lo, show z ≤ 0 from hz_hi, hδ0, hδ12, hσ_pos]
  have hΔ_abs : |Δ| ≤ B := by
    dsimp only [B]; rw [hΔ_eq, abs_mul, abs_of_pos hσ_pos]; nlinarith only [hz_abs, hσ_pos]
  have hnkp_eq : nk' * p = l' - k' * p := by
    rw [hnk_eq]; dsimp only [p, f]; field_simp [hn_pos.ne']
  have hnkq_eq : nk' * q = nk' - (l' - k' * p) := by
    rw [hnk_eq]; dsimp only [p, q, f]; field_simp [hn_pos.ne']
  have hΔ_b := abs_le.mp hΔ_abs; dsimp only [Δ, B] at hΔ_b; have hB_nn : 0 ≤ B := by positivity
  obtain ⟨hj_lo, hkj_lo, hlj_lo, hnlkj_lo⟩ :
      B ≤ (j : ℝ) ∧ B ≤ k' - (j : ℝ) ∧ B ≤ l' - (j : ℝ) ∧ B ≤ nk' - (l' - (j : ℝ)) :=
    ⟨by dsimp only [B]; linarith only [hΔ_b.1, hσ2_kp],
     by dsimp only [B]; linarith only [hΔ_b.2, hσ2_kq],
     by dsimp only [B]; linarith only [hΔ_b.2, hσ2_nkp, hnkp_eq],
     by dsimp only [B]; linarith only [hΔ_b.1, hσ2_nkq, hnkq_eq]⟩
  have hjk : j ≤ k := Nat.cast_le.mp (show (j : ℝ) ≤ k' by linarith only [hkj_lo, hB_nn])
  have hjl : j ≤ l := Nat.cast_le.mp (show (j : ℝ) ≤ l' by linarith only [hlj_lo, hB_nn])
  have hlj : l - j ≤ n - k := Nat.cast_le.mp (by
    dsimp only [l', nk'] at hnlkj_lo; rw [Nat.cast_sub hjl]; linarith only [hnlkj_lo, hB_nn] :
    ((l - j : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ))
  let v1 := k' * p * q; let v2 := nk' * p * q; let v3 := n' * p * q
  obtain ⟨hv1_eq, hv2_eq, hv3_eq⟩ :
      v1 = σ ^ 2 / (1 - f) ∧ v2 = σ ^ 2 / f ∧ v3 = σ ^ 2 / (f * (1 - f)) :=
    ⟨by dsimp only [v1]; rw [hσ_sq]; field_simp [h1f0.ne'],
     by dsimp only [v2]; rw [hσ_sq, hnk_eq]; dsimp only [f]; field_simp [hk_pos.ne', hn_pos.ne'],
     by have hnk_ne : n' - k' ≠ 0 := by have : k' < n' := Nat.cast_lt.mpr hkn; linarith only [this]
        dsimp only [v3]; rw [hσ_sq]; dsimp only [f]; field_simp [hk_pos.ne', hn_pos.ne', hnk_ne]⟩
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; nlinarith only [hsig16]
  have hB1 := binomial_log_normal_bound (Δ := Δ) (Nat.add_sub_of_le hjk) hp0 hp1 hB_ge1
    (show B ≤ k' by linarith only [hj_lo, hkj_lo]) hj_lo (by rw [Nat.cast_sub hjk]; exact hkj_lo)
    (by rw [show (k : ℝ) * p * (1 - p) = v1 from rfl, hv1_eq]; have hle := (le_div_iff₀ h1f0).mpr
          (mul_le_of_le_one_right (sq_nonneg σ) (by linarith : 1 - f ≤ 1))
        dsimp only [B] at hΔ_abs ⊢; linarith only [hΔ_abs, hle]) (by dsimp only [Δ]; ring)
  have hB2 := binomial_log_normal_bound (Δ := -Δ) (Nat.add_sub_of_le hlj) hp0 hp1 hB_ge1
    (show B ≤ nk' by linarith only [hlj_lo, hnlkj_lo, hB_nn])
    (by dsimp only [l'] at hlj_lo; rw [Nat.cast_sub hjl]; exact hlj_lo)
    (by dsimp only [l', nk'] at hnlkj_lo; rw [Nat.cast_sub (by omega), Nat.cast_sub hjl]
        exact hnlkj_lo)
    (by rw [abs_neg, show ((n - k : ℕ) : ℝ) * p * (1 - p) = v2 from rfl, hv2_eq]
        have hle := (le_div_iff₀ hf0).mpr (mul_le_of_le_one_right (sq_nonneg σ) hf1.le)
        dsimp only [B] at hΔ_abs ⊢; linarith only [hΔ_abs, hle])
    (by rw [Nat.cast_sub hjl]; dsimp only [Δ]; linarith only [hnkp_eq])
  have hB3 := binomial_log_normal_bound (Δ := 0) (Nat.add_sub_of_le hln.le) hp0 hp1 hB_ge1
    (by have h1 : k' ≤ n' := Nat.cast_le.mpr hkn.le
        have h2 := mul_le_of_le_one_right hk_pos.le hp1.le
        exact show B ≤ n' by dsimp only [B]; linarith only [h1, h2, hσ2_kp, hσ_gt256])
    (by have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn.le) hp0.le
        have hnp : n' * p = l' := by dsimp only [p]; field_simp [hn_pos.ne']
        exact show B ≤ l' by dsimp only [B]; linarith only [h1, hnp, hσ2_kp, hσ_gt256])
    (by rw [Nat.cast_sub hln.le]; have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn.le)
          hq0.le; have hnq : n' * q = n' - l' := by dsimp only [q, p]; field_simp [hn_pos.ne']
        exact show B ≤ n' - l' by dsimp only [B]; linarith only [h1, hnq, hσ2_kq, hσ_gt256])
    (by simp only [abs_zero]; positivity) (by dsimp only [p]; field_simp [hn_pos.ne']; ring)
  have hP_pos : 0 < (hypergeometricMeasure n l k).real {j} := by
    rw [hypergeometric_real_singleton_eq_three_binomial hjk hjl hlj hkn.le hln.le]
    have := Nat.choose_ne_zero hjk; have := Nat.choose_ne_zero hlj
    have := Nat.choose_ne_zero hln.le; positivity
  set E := log ((hypergeometricMeasure n l k).real {j}) - log (stdNormalPDF z / σ)
  have hE_abs : |E| ≤ A / σ := by
    have ⟨hv1_pos, hv2_pos, hv3_pos⟩ : 0 < v1 ∧ 0 < v2 ∧ 0 < v3 := ⟨by positivity, by positivity,
      by positivity⟩
    have hlogG_eq : log (stdNormalPDF z / σ) = (-(1 / 2 : ℝ) * log (2 * Real.pi * v1) - Δ ^ 2 /
        (2 * v1)) + (-(1 / 2 : ℝ) * log (2 * Real.pi * v2) - (-Δ) ^ 2 / (2 * v2)) -
        (-(1 / 2 : ℝ) * log (2 * Real.pi * v3) - 0 ^ 2 / (2 * v3)) := by
      have hlogv : log (2 * Real.pi * v1) + log (2 * Real.pi * v2) - log (2 * Real.pi * v3) =
          log (2 * Real.pi * σ ^ 2) := by
        rw [← log_mul (by positivity) (by positivity), ← log_div (by positivity) (by positivity)]
        congr 1; rw [hv1_eq, hv2_eq, hv3_eq]; field_simp [hf0.ne', h1f0.ne']
      have hquad : Δ ^ 2 / (2 * v1) + (-Δ) ^ 2 / (2 * v2) - 0 ^ 2 / (2 * v3) = z ^ 2 / 2 := by
        rw [hv1_eq, hv2_eq, hΔ_eq]; field_simp [hσ_pos.ne', hf0.ne', h1f0.ne']; ring
      have hlhs :
          log (stdNormalPDF z / σ) = -(1 / 2 : ℝ) * log (2 * Real.pi * σ ^ 2) - z ^ 2 / 2 := by
        rw [stdNormalPDF_eq, log_div (by positivity) hσ_pos.ne',
          log_mul (by positivity) (exp_pos _).ne', log_inv, log_sqrt (by positivity), log_exp,
          log_mul (by positivity) (sq_pos_of_pos hσ_pos).ne', log_pow]; ring
      linarith only [hlogv, hquad, hlhs]
    have htri : |E| ≤ (1 / (6 * B) + |Δ| / v1 + |Δ| ^ 3 / (3 * v1 ^ 2)) + (1 / (6 * B) + |-Δ| /
        v2 + |-Δ| ^ 3 / (3 * v2 ^ 2)) + (1 / (6 * B) + |(0 : ℝ)| / v3 + |(0 : ℝ)| ^ 3 /
        (3 * v3 ^ 2)) := by
      dsimp only [E]; rw [hypergeometric_real_singleton_eq_three_binomial hjk hjl hlj hkn.le hln.le]
      have := Nat.choose_ne_zero hjk; have := Nat.choose_ne_zero hlj
      have := Nat.choose_ne_zero hln.le
      rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        hlogG_eq, show ∀ a b c a' b' c' : ℝ, (a + b - c) - (a' + b' - c') =
          (a - a') + (b - b') - (c - c') by intros; ring]
      exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add hB1 hB2) hB3)
    have hsimp1 : |Δ| / v1 + |-Δ| / v2 = |z| / σ := by
      rw [abs_neg, hv1_eq, hv2_eq, hΔ_eq, abs_mul, abs_of_pos hσ_pos]
      field_simp [hσ_pos.ne', hf0.ne', h1f0.ne']; ring
    have hsimp2 : |Δ| ^ 3 / (3 * v1 ^ 2) + |-Δ| ^ 3 / (3 * v2 ^ 2) ≤ |z| ^ 3 / (3 * σ) := by
      rw [abs_neg, hv1_eq, hv2_eq, hΔ_eq, abs_mul, abs_of_pos hσ_pos]
      exact (by field_simp [hσ_pos.ne', hf0.ne', h1f0.ne'] :
        (σ * |z|) ^ 3 / (3 * (σ ^ 2 / (1 - f)) ^ 2) + (σ * |z|) ^ 3 / (3 * (σ ^ 2 / f) ^ 2) =
          (|z| ^ 3 / (3 * σ)) * ((1 - f) ^ 2 + f ^ 2)).trans_le
        (mul_le_of_le_one_right (by positivity) (by nlinarith only [hf0, hf1]))
    have hsimp0 : 1 / (6 * B) + 1 / (6 * B) +
        (1 / (6 * B) + |(0 : ℝ)| / v3 + |(0 : ℝ)| ^ 3 / (3 * v3 ^ 2)) ≤ 1 / σ := by
      simp only [abs_zero, zero_div, zero_pow (by norm_num : 3 ≠ 0), add_zero]
      rw [show 1 / (6 * B) + 1 / (6 * B) + 1 / (6 * B) = 1 / σ ^ 2 by dsimp only [B]; ring]
      exact one_div_le_one_div_of_le hσ_pos (by nlinarith only [hsig16])
    linarith only [htri, hsimp1, hsimp2, hsimp0,
      show A / σ = 1 / σ + |z| / σ + |z| ^ 3 / (3 * σ) by dsimp only [A]; ring]
  have hP_eq : (hypergeometricMeasure n l k).real {j} = (stdNormalPDF z / σ) * exp E := by
    dsimp only [E]; rw [exp_sub, exp_log hP_pos, exp_log (div_pos (stdNormalPDF_pos z) hσ_pos),
      mul_div_cancel₀ _ (div_pos (stdNormalPDF_pos z) hσ_pos).ne']
  have hE_quad : E ≤ 1 + z ^ 2 / 6 := by
    have hkl_quad : |z| ^ 3 / (3 * σ) ≤ z ^ 2 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),
        show |z| ^ 3 = |z| ^ 2 * |z| by ring, sq_abs]
      nlinarith only [hz_abs, abs_nonneg z, sq_nonneg z]
    have h1 : 1 / σ ≤ 1 / 2 := by rw [div_le_div_iff₀ hσ_pos (by norm_num)]; linarith only [hsig16]
    have h2 : |z| / σ ≤ 1 / 2 := by rw [div_le_iff₀ hσ_pos]; linarith only [hz_abs]
    linarith only [(abs_le.mp hE_abs).2, hkl_quad, h1, h2,
      show A / σ = 1 / σ + |z| / σ + |z| ^ 3 / (3 * σ) by dsimp only [A]; ring]
  have hpoly_exp : A * exp (-z ^ 2 / 6) ≤ 25 := by
    have hexp_ge := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ z ^ 2 / 6 by positivity) 3
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one,
      zero_add] at hexp_ge
    rw [show -z ^ 2 / 6 = -(z ^ 2 / 6) by ring, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have hz_sq : |z| ^ 2 = z ^ 2 := sq_abs z; dsimp only [A]
    nlinarith only [hexp_ge, hz_sq, sq_nonneg (|z| - 1), sq_nonneg (|z| ^ 2 - 4), abs_nonneg z]
  have hexp_prod : exp (-(z ^ 2 / 2)) * (1 + exp E) ≤ 5 * exp (-z ^ 2 / 3) := by
    have he1 : exp 1 ≤ 4 :=
      (by rw [← exp_nat_mul]; norm_num : exp 1 = (exp (1 / 2 : ℝ)) ^ 2).trans_le
        ((pow_le_pow_left₀ (exp_pos _).le exp_half_le_two 2).trans_eq (by norm_num))
    have h2 : exp (-(z ^ 2 / 2)) * exp E ≤ 4 * exp (-z ^ 2 / 3) := by
      rw [← exp_add]; exact (exp_le_exp.mpr (by linarith only [hE_quad])).trans
        ((exp_add 1 (-z ^ 2 / 3)).le.trans (mul_le_mul_of_nonneg_right he1 (exp_pos _).le))
    linarith only [exp_le_exp.mpr (by nlinarith only [sq_nonneg z] : -(z ^ 2 / 2) ≤ -z ^ 2 / 3), h2]
  have hpdf : stdNormalPDF z ≤ exp (-(z ^ 2 / 2)) :=
    (stdNormalPDF_eq z).symm ▸ mul_le_of_le_one_left (exp_pos _).le inv_sqrt_2pi_le1
  calc |(hypergeometricMeasure n l k).real {j} - stdNormalPDF z / σ|
      = (stdNormalPDF z / σ) * |exp E - 1| := by
        rw [hP_eq, show (stdNormalPDF z / σ) * exp E - stdNormalPDF z / σ =
          (stdNormalPDF z / σ) * (exp E - 1) by ring, abs_mul,
          abs_of_pos (div_pos (stdNormalPDF_pos z) hσ_pos)]
    _ ≤ (exp (-(z ^ 2 / 2)) / σ) * ((A / σ) * (1 + exp E)) :=
        (mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_abs_mul_one_add_exp E)
          (div_nonneg (stdNormalPDF_nonneg z) hσ_pos.le)).trans (mul_le_mul
          (div_le_div_of_nonneg_right hpdf hσ_pos.le) (mul_le_mul_of_nonneg_right hE_abs
            (by positivity)) (by positivity) (by positivity))
    _ ≤ (5 / σ ^ 2) * ((A * exp (-z ^ 2 / 6)) * exp (-z ^ 2 / 6)) := by
        rw [show (exp (-(z ^ 2 / 2)) / σ) * ((A / σ) * (1 + exp E)) =
          (A / σ ^ 2) * (exp (-(z ^ 2 / 2)) * (1 + exp E)) by ring]
        exact (mul_le_mul_of_nonneg_left hexp_prod (by positivity)).trans_eq
          (by rw [show -z ^ 2 / 3 = -z ^ 2 / 6 + -z ^ 2 / 6 by ring, exp_add]; ring)
    _ ≤ (400 / σ ^ 2) * exp (-z ^ 2 / 6) := by
        have h1 : (5 / σ ^ 2) * ((A * exp (-z ^ 2 / 6)) * exp (-z ^ 2 / 6)) ≤
            (5 / σ ^ 2) * (25 * exp (-z ^ 2 / 6)) := by gcongr
        exact h1.trans ((by ring : (5 / σ ^ 2) * (25 * exp (-z ^ 2 / 6)) =
          (125 / σ ^ 2) * exp (-z ^ 2 / 6)).trans_le (by gcongr; norm_num))

private lemma riemann_exp_neg_sq_div_12_sum_le {μ σ : ℝ} (hσ1 : 1 ≤ σ) (S : Finset ℕ)
    (hS : ∀ j ∈ S, (j : ℝ) ≤ μ) :
    ∑ j ∈ S, (1 / σ) * Real.exp (-(((j : ℝ) - μ) / σ) ^ 2 / 12) ≤ 8 := by
  have hσ : 0 < σ := by linarith
  let g : ℝ → ℝ := fun u ↦ exp (-u ^ 2 / 12); let φ : ℕ → ℝ := fun m ↦ ((m : ℝ) - μ) / σ
  let v : ℝ≥0 := 6; have hv : v ≠ 0 := by norm_num
  have hg_eq : g = fun u ↦ √(12 * Real.pi) * gaussianPDFReal 0 v u := by
    ext u; dsimp only [g, gaussianPDFReal]; have hv_r : (v : ℝ) = 6 := rfl
    have hpi : 0 < √(12 * Real.pi) := by positivity
    rw [hv_r, show (2 : ℝ) * Real.pi * 6 = 12 * Real.pi by ring,
      show -(u - 0) ^ 2 / (2 * 6) = -u ^ 2 / 12 by ring]; field_simp [hpi.ne']
  obtain ⟨hg_pos, hg_le1, hg_int, hg_tot⟩ :
      (∀ u, 0 < g u) ∧ (∀ u, g u ≤ 1) ∧ Integrable g ∧ ∫ u : ℝ, g u = √(12 * Real.pi) :=
    ⟨fun _ ↦ exp_pos _, fun u ↦ exp_le_one_iff.mpr (by nlinarith only [sq_nonneg u]),
     by rw [hg_eq]; exact (integrable_gaussianPDFReal 0 v).const_mul _,
     by rw [hg_eq, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one]⟩
  rcases S.eq_empty_or_nonempty with rfl | hne; · simp
  set a := S.min' hne; set b := S.max' hne
  have hsum_le : ∑ j ∈ S, (1 / σ) * g (φ j) ≤ ∑ j ∈ Ico a (b + 1), (1 / σ) * g (φ j) :=
    sum_le_sum_of_subset_of_nonneg (fun j hj ↦ mem_Ico.mpr ⟨S.min'_le j hj,
      Nat.lt_succ_of_le (S.le_max' j hj)⟩) fun _ _ _ ↦ by positivity
  have hstep (j : ℕ) (hj : j ∈ Ico a b) : (1 / σ) * g (φ j) ≤ ∫ u in (φ j)..(φ (j + 1)), g u := by
    have hj_le := (mem_Ico.mp hj).2; have hmax_le := hS _ (S.max'_mem hne)
    have hj1_le : φ (j + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by have hb : ((j + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hj_le
          linarith only [hb, hmax_le]) hσ.le
    have hlo_le_hi : φ j ≤ φ (j + 1) := div_le_div_of_nonneg_right (by push_cast; linarith) hσ.le
    have hconst : (1 / σ) * g (φ j) = ∫ _u in (φ j)..(φ (j + 1)), g (φ j) := by
      dsimp only [φ]; rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast
      field_simp [hσ.ne']; ring
    exact hconst.trans_le (intervalIntegral.integral_mono_on hlo_le_hi intervalIntegrable_const
      hg_int.intervalIntegrable fun u hu ↦ exp_le_exp.mpr (by nlinarith only [hu.1, hu.2, hj1_le]))
  have htele : (∑ j ∈ Ico a b, ∫ u in (φ j)..(φ (j + 1)), g u) = ∫ u in (φ a)..(φ b), g u := by
    rw [sum_Ico_eq_sum_range]; have ha_le : a ≤ b := S.min'_le _ (S.max'_mem hne)
    simpa [show φ (a + (b - a)) = φ b by congr 2; omega, Nat.add_assoc, φ] using
      intervalIntegral.sum_integral_adjacent_intervals (a := fun r : ℕ ↦ φ (a + r))
        (n := b - a) (f := g) (fun _ _ ↦ hg_int.intervalIntegrable)
  have hint_le : ∫ u in (φ a)..(φ b), g u ≤ √(12 * Real.pi) := by
    rw [intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (sub_le_sub_right
      (Nat.cast_le.mpr (S.min'_le _ (S.max'_mem hne))) μ) hσ.le), ← hg_tot]
    exact setIntegral_le_integral hg_int (ae_of_all _ fun u ↦ (hg_pos u).le)
  have hsqrt_le7 := (sqrt_le_sqrt (by linarith [Real.pi_le_four] : 12 * Real.pi ≤ 7 ^ 2)).trans_eq
    (sqrt_sq (by norm_num))
  have hlast_le1 : (1 / σ) * g (φ b) ≤ 1 := (mul_le_mul (div_le_one_of_le₀ hσ1 hσ.le)
    (hg_le1 (φ b)) (hg_pos (φ b)).le zero_le_one).trans_eq (one_mul 1)
  linarith only [hsum_le, sum_Ico_succ_top (S.min'_le _ (S.max'_mem hne))
    (fun j ↦ (1 / σ) * g (φ j)), sum_le_sum hstep, htele, hint_le, hsqrt_le7, hlast_le1]

/-- Local normal approximation lower-tail sum bound for $\mathrm{Hyper}(n, \ell, k)$ with
endpoint $J_x = \lfloor kp + x\sigma \rfloor$. -/
theorem hypergeometric_sub_gaussian_sum_le : ∃ C > 0, ∀ n k l : ℕ, 0 < k → k < n → 0 < l → l < n →
      ∀ δ x : ℝ, δ ∈ Set.Ioc (0 : ℝ) (1 / 2) → x ∈ Set.Icc (-δ * blSigma n k l) 0 →
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ -δ * blSigma n k l ≤ blStdZ n k l (j : ℤ) ∧
            (j : ℤ) ≤ ⌊(k : ℝ) * ((l : ℝ) / n) + x * blSigma n k l⌋),
          |(hypergeometricMeasure n l k).real {j} -
            stdNormalPDF (blStdZ n k l (j : ℤ)) / blSigma n k l| ≤
          C / (blSigma n k l * (1 - (k : ℝ) / n)) * (1 + x ^ 2) * Real.exp (-0.07 * x ^ 2) := by
  refine ⟨200000, by norm_num, fun n k l hk0 hkn hl0 hln δ x hδ hx ↦ ?_⟩
  let _ : IsProbabilityMeasure (hypergeometricMeasure n l k) :=
    isProbabilityMeasure_hypergeometricMeasure hln.le hkn.le
  let n' : ℝ := n; let k' : ℝ := k; let l' : ℝ := l; set σ := blSigma n k l; let z := blStdZ n k l
  let P : ℕ → ℝ := fun j ↦ (hypergeometricMeasure n l k).real {j}
  let G : ℕ → ℝ := fun j ↦ stdNormalPDF (z (j : ℤ)) / σ; change ∑ j ∈ _, |P j - G j| ≤ _
  have hn_pos : 0 < n' := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < σ := blSigma_pos hk0 hkn hl0 hln
  have hf1 : 0 < 1 - k' / n' := sub_pos.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn))
  have h1f_le1 : 1 - k' / n' ≤ 1 := by linarith only [show 0 ≤ k' / n' by positivity]
  set S := (range (k + 1)).filter
    (fun j : ℕ ↦ -δ * σ ≤ z (j : ℤ) ∧ (j : ℤ) ≤ ⌊k' * (l' / n') + x * σ⌋)
  have hS_prop (j : ℕ) (hj : j ∈ S) :
      -δ * σ ≤ z (j : ℤ) ∧ z (j : ℤ) ≤ x ∧ (j : ℝ) ≤ k' * (l' / n') := by
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hj
    have hj_le : (j : ℝ) ≤ k' * (l' / n') + x * σ := by exact_mod_cast Int.le_floor.mp hhi
    have hz_le : z (j : ℤ) ≤ x := by
      dsimp only [z, blStdZ]; rw [Int.cast_natCast, div_le_iff₀ hσ_pos]; linarith only [hj_le]
    exact ⟨hlo, hz_le, by nlinarith only [hj_le, hx.2, hσ_pos]⟩
  by_cases hσ16 : 16 < σ
  · have hpt (j : ℕ) (hj : j ∈ S) :
        |P j - G j| ≤ (400 / σ) * exp (-x ^ 2 / 12) * ((1 / σ) * exp (-z (j : ℤ) ^ 2 / 12)) := by
      obtain ⟨hlo, hz_le, _⟩ := hS_prop j hj
      have hz_sq : x ^ 2 ≤ z (j : ℤ) ^ 2 := by nlinarith only [hz_le, hx.2]
      refine (hypergeometric_pointwise_large_sigma hk0 hkn hl0 hln hσ16 hδ.1 hδ.2 hlo
        (hz_le.trans hx.2)).trans ((by rw [show -z (j : ℤ) ^ 2 / 6 = -z (j : ℤ) ^ 2 / 12 +
          -z (j : ℤ) ^ 2 / 12 by ring, exp_add]; field_simp [hσ_pos.ne'] : (400 / σ ^ 2) *
            exp (-z (j : ℤ) ^ 2 / 6) = (400 / σ) * exp (-z (j : ℤ) ^ 2 / 12) *
              ((1 / σ) * exp (-z (j : ℤ) ^ 2 / 12))).trans_le (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hz_sq])) (by positivity))
          (by positivity)))
    have hsum1 : ∑ j ∈ S, |P j - G j| ≤ (3200 / σ) * exp (-x ^ 2 / 12) :=
      ((sum_le_sum hpt).trans_eq (mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left
        (riemann_exp_neg_sq_div_12_sum_le (by linarith only [hσ16]) S
          (fun j hj ↦ (hS_prop j hj).2.2)) (by positivity)).trans_eq (by ring))
    have hexp07 := exp_le_exp.mpr (by nlinarith only [sq_nonneg x] : -x ^ 2 / 12 ≤ -0.07 * x ^ 2)
    have hden : 3200 / σ ≤ 200000 / (σ * (1 - k' / n')) := by
      rw [div_le_div_iff₀ hσ_pos (mul_pos hσ_pos hf1)]
      nlinarith only [hσ_pos, mul_le_of_le_one_right hσ_pos.le h1f_le1]
    exact hsum1.trans ((mul_le_mul hden hexp07 (exp_pos _).le (by positivity)).trans
      ((show (200000 / (σ * (1 - k' / n'))) * exp (-0.07 * x ^ 2) =
        (200000 / (σ * (1 - k' / n'))) * 1 * exp (-0.07 * x ^ 2) by ring).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by nlinarith only [sq_nonneg x] : 1 ≤ 1 + x ^ 2) (by positivity)) (exp_pos _).le)))
  · push Not at hσ16; have hx2 : x ^ 2 ≤ 64 := by
      have hx_lo : -8 ≤ x := by nlinarith only [hx.1, hδ.1, hδ.2, hσ_pos, hσ16]
      nlinarith only [hx_lo, hx.2]
    have hexp_inv : (1 : ℝ) ≤ 1024 * exp (-0.07 * x ^ 2) := by
      have he5 : exp 5 ≤ 1024 := (show exp 5 = (exp (1 / 2 : ℝ)) ^ 10 by
        rw [← exp_nat_mul]; norm_num).trans_le ((pow_le_pow_left₀ (exp_pos _).le
          exp_half_le_two 10).trans_eq (by norm_num))
      have h1 : (1 : ℝ) ≤ 1024 * exp (-5) := by
        rw [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos 5)]; exact he5
      linarith only [h1, exp_le_exp.mpr (by linarith only [hx2] : (-5 : ℝ) ≤ -0.07 * x ^ 2)]
    have hcard_S : (#S : ℝ) ≤ 129 := by
      rcases S.eq_empty_or_nonempty with hS0 | hne; · simp [hS0]
      set a := S.min' hne; obtain ⟨_, hlo_a, _⟩ := mem_filter.mp (S.min'_mem hne)
      have ha_lo : k' * (l' / n') - δ * σ ^ 2 ≤ (a : ℝ) := by
        dsimp only [z, blStdZ] at hlo_a; rw [Int.cast_natCast, le_div_iff₀ hσ_pos] at hlo_a
        linarith only [hlo_a, show -δ * σ * σ = -(δ * σ ^ 2) by ring]
      have hδσ2 : δ * σ ^ 2 ≤ 128 := by nlinarith only [hδ.1, hδ.2, hσ_pos, hσ16]
      have hcard := card_le_card (show S ⊆ Icc a (a + 128) from fun j hj ↦ by
        have hj_lt : (j : ℝ) < ((a + 129 : ℕ) : ℝ) := by
          push_cast; linarith only [ha_lo, (hS_prop j hj).2.2, hδσ2]
        exact mem_Icc.mpr ⟨S.min'_le j hj, Nat.lt_succ_iff.mp (by exact_mod_cast hj_lt)⟩)
      rw [Nat.card_Icc] at hcard; exact_mod_cast show #S ≤ 129 by omega
    have hH_sum : ∑ j ∈ S, P j ≤ 1 := (sum_measureReal_singleton (μ := hypergeometricMeasure n l k)
      S).trans_le ((measureReal_mono (Set.subset_univ _)).trans_eq (by rw [Measure.real]; simp))
    have hG_sum : ∑ j ∈ S, G j ≤ 129 / σ :=
      (sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (stdNormalPDF_le_one _) hσ_pos.le).trans
        (by rw [sum_const, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right hcard_S (by positivity)).trans_eq (by ring))
    have htot : ∑ j ∈ S, |P j - G j| ≤ 145 / (σ * (1 - k' / n')) := by
      have hsum := (sum_le_sum fun j _ ↦ (abs_sub (P j) (G j)).trans_eq (by rw [abs_of_nonneg
        (measureReal_nonneg (μ := hypergeometricMeasure n l k) (s := {j})),
        abs_of_nonneg (div_nonneg (stdNormalPDF_nonneg _) hσ_pos.le)])).trans
        (sum_add_distrib.le.trans (add_le_add hH_sum hG_sum))
      have h1_le : 1 ≤ 16 / (σ * (1 - k' / n')) := (one_le_div (mul_pos hσ_pos hf1)).mpr
        ((mul_le_of_le_one_right hσ_pos.le h1f_le1).trans hσ16)
      have h129_le : 129 / σ ≤ 129 / (σ * (1 - k' / n')) := div_le_div_of_nonneg_left (by norm_num)
        (mul_pos hσ_pos hf1) (mul_le_of_le_one_right hσ_pos.le h1f_le1)
      linarith only [hsum, h1_le, h129_le, show 16 / (σ * (1 - k' / n')) +
        129 / (σ * (1 - k' / n')) = 145 / (σ * (1 - k' / n')) by ring]
    refine htot.trans ?_; rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (by nlinarith only [hexp_inv, sq_nonneg x, exp_pos (-0.07 * x ^ 2)]) (mul_pos hσ_pos hf1).le

/-! ### 5. Total Variation Distance to Discrete Normal (`Proposition 5.4`, ) -/

private lemma hypergeometric_real_singleton_symm {n l k j : ℕ} (hjk : j ≤ k) (hln : l ≤ n) :
    (hypergeometricMeasure n l k).real {j} = (hypergeometricMeasure n (n - l) k).real {k - j} := by
  rw [Measure.real, Measure.real, hypergeometricMeasure_singleton hln,
    hypergeometricMeasure_singleton (Nat.sub_le n l), hypergeometricWeight_of_le hjk,
    hypergeometricWeight_of_le (Nat.sub_le k j), Nat.sub_sub_self hln,
    Nat.sub_sub_self hjk, mul_comm]

private lemma blSigma_symm {n k l : ℕ} (hln : l ≤ n) : blSigma n k (n - l) = blSigma n k l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0; · simp [blSigma]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; dsimp only [blSigma]
  rw [show ((n - l : ℕ) : ℝ) / n = 1 - (l : ℝ) / n by rw [Nat.cast_sub hln]; field_simp [hn.ne'],
    sub_sub_cancel]; congr 1; ring

private lemma blStdZ_symm {n k l j : ℕ} (hjk : j ≤ k) (hln : l ≤ n) :
    blStdZ n k (n - l) ((k - j : ℕ) : ℤ) = -blStdZ n k l (j : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0; · simp [blStdZ, blSigma]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; dsimp only [blStdZ]
  rw [blSigma_symm hln, Nat.cast_sub hjk, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    show ((n - l : ℕ) : ℝ) / n = 1 - (l : ℝ) / n by
      rw [Nat.cast_sub hln]; field_simp [hn.ne']]; ring

/-- Total variation distance bound $O(n^{-1/2})$ between $\mathrm{Hyper}(n, \ell_n, k_n)$ and
$\mathrm{dN}(k_n p_n, \sigma_n, \{0, \dots, k_n\})$. -/
theorem hypergeometric_tv_discreteNormal_le {k l : ℕ → ℕ} {lam C : ℝ}
    (hk : BLSwapAssump k lam)
    (hl : ∀ᶠ n : ℕ in atTop, |(l n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n) :
    ∃ C' > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) (k n),
        |(hypergeometricMeasure n (l n) (k n)).real {j.toNat} -
          discreteNormalPMF ((k n : ℝ) * ((l n : ℝ) / n))
            (blSigma n (k n) (l n)) (Finset.Icc (0 : ℤ) (k n)) j| ≤ C' / Real.sqrt n := by
  obtain ⟨c₀, hc₀, N₁, hN₁⟩ := bl_asymptotic_params hk hl
  obtain ⟨C₁, hC₁, N₂, hN₂⟩ := discreteNormalNormConst_sub_one_le hk hl
  obtain ⟨C₂, hC₂, hStat⟩ := hypergeometric_sub_gaussian_sum_le
  set r₀ := (1 / 20 : ℝ) * c₀ ^ 2; set c_t := min (2 * r₀ ^ 2) ((1 / 2 : ℝ) * (1 / 20 : ℝ) * r₀)
  have hc_t : 0 < c_t := by positivity
  let C_rat := C₂ / (c₀ * (1 - 3 / 4)); set C' := 2 / c_t + 4 / (c_t * c₀) + C₁ + 4 * C_rat
  refine ⟨C', by positivity, max (max N₁ N₂) (Nat.ceil ((2 * C₁) ^ 2) + 1), fun n hn ↦ ?_⟩
  obtain ⟨hk0, hkn, hl0, hln, _, _, _, hk_hi34, hsig⟩ :=
    hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  let _ : IsProbabilityMeasure (hypergeometricMeasure n (l n) (k n)) :=
    isProbabilityMeasure_hypergeometricMeasure hln.le hkn.le
  let n' : ℝ := n; let k' : ℝ := k n; let l' : ℝ := l n
  have hn_pos : 0 < n' := Nat.cast_pos.mpr (by omega); have hsqrt_pos := sqrt_pos.mpr hn_pos
  have hσ_pos := blSigma_pos hk0 hkn hl0 hln
  set σ := blSigma n (k n) (l n); set μ := k' * (l' / n')
  let z := blStdZ n (k n) (l n); let R := range (k n + 1)
  set normC := discreteNormalNormConst μ σ (Icc (0 : ℤ) (k n))
  let P : ℕ → ℝ := fun j ↦ (hypergeometricMeasure n (l n) (k n)).real {j}
  let G : ℕ → ℝ := fun j ↦ stdNormalPDF (z (j : ℤ)) / σ
  have hnorm_err : |normC - 1| ≤ C₁ / √n' :=
    hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hM_bound : 2 * C₁ ≤ √n' := (sqrt_sq (by positivity)).symm.trans_le (sqrt_le_sqrt
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (show Nat.ceil ((2 * C₁) ^ 2) ≤ n by
      have := le_trans (le_max_right _ _) hn; omega))))
  have hnorm_ge : (1 / 2 : ℝ) ≤ normC := by
    have h1 : C₁ / √n' ≤ 1 / 2 := by rw [div_le_iff₀ hsqrt_pos]; linarith only [hM_bound]
    linarith only [(abs_le.mp hnorm_err).1, h1]
  have hnorm_pos : 0 < normC := by linarith only [hnorm_ge]
  have hsum_nat : ∑ j ∈ Icc (0 : ℤ) (k n), |(hypergeometricMeasure n (l n) (k n)).real {j.toNat} -
      discreteNormalPMF μ σ (Icc (0 : ℤ) (k n)) j| = ∑ j ∈ R, |P j - G j / normC| := by
    rw [← range_image_Icc_zero (k n), sum_image (fun a _ b _ h ↦ Int.ofNat_inj.mp h)]
    refine sum_congr rfl fun j hj ↦ ?_; rw [show (j : ℤ).toNat = j from rfl, discreteNormalPMF,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_image.mpr ⟨j, hj, rfl⟩) h),
      range_image_Icc_zero (k n)]; rfl
  set δ : ℝ := 1 / 20; have hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  set S_tail := R.filter (fun j : ℕ ↦ ¬(|z (j : ℤ)| ≤ δ * σ))
  set S_mid := R.filter (fun j : ℕ ↦ |z (j : ℤ)| ≤ δ * σ)
  have hσ2_ge : c₀ ^ 2 * n' ≤ σ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hsig 2; rwa [mul_pow, sq_sqrt hn_pos.le] at this
  have hr₀_le : r₀ * n' ≤ δ * σ ^ 2 := by dsimp only [r₀, δ]; nlinarith only [hσ2_ge]
  have hH_tail : ∑ j ∈ S_tail, P j ≤ 2 / (c_t * √n') := by
    have hsub : (S_tail : Set ℕ) ⊆ {j : ℕ | δ * σ ^ 2 ≤ |(j : ℝ) - μ|} := fun j hj ↦ by
      have hnot := (mem_filter.mp hj).2; push Not at hnot; dsimp only [z, blStdZ] at hnot
      rw [Int.cast_natCast, abs_div, abs_of_pos hσ_pos] at hnot
      exact ((lt_div_iff₀ hσ_pos).mp hnot).le.trans_eq' (by ring)
    have hrate : c_t * n' ≤ 2 * (δ * σ ^ 2) ^ 2 / k' := by
      have h6 : 2 * r₀ ^ 2 * n' ^ 2 ≤ 2 * (δ * σ ^ 2) ^ 2 := by
        have hp := pow_le_pow_left₀ (by positivity) hr₀_le 2
        linarith only [hp, show 2 * r₀ ^ 2 * n' ^ 2 = 2 * (r₀ * n') ^ 2 by ring]
      rw [le_div_iff₀ (Nat.cast_pos.mpr hk0)]; exact ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkn.le) (by positivity))).trans
        ((by ring : 2 * r₀ ^ 2 * n' * n' = 2 * r₀ ^ 2 * n' ^ 2).trans_le h6)
    exact (sum_measureReal_singleton (μ := hypergeometricMeasure n (l n) (k n)) S_tail).trans_le
      (((measureReal_mono (μ := hypergeometricMeasure n (l n) (k n)) hsub).trans
        ((hypergeometricMeasure_abs_sub_ge_le hk0 hkn.le hln.le (by positivity)).trans
          (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (by linarith only [hrate, show
            -2 * (δ * σ ^ 2) ^ 2 / k' = -(2 * (δ * σ ^ 2) ^ 2 / k') by ring])).trans
            (exp_neg_le_inv (mul_pos hc_t hn_pos))) (by norm_num)))).trans
        ((mul_one_div _ _).trans_le
          (div_le_div_of_nonneg_left (by norm_num) (mul_pos hc_t hsqrt_pos)
            (mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le (by omega)) hc_t.le))))
  have hG_tail : ∑ j ∈ S_tail, G j / normC ≤ 8 / (c_t * c₀ * √n') := by
    have hterm (j : ℕ) (hj : j ∈ S_tail) : G j / normC ≤ (2 / (c₀ * √n')) * exp (-(c_t * n')) := by
      have hnot := (mem_filter.mp hj).2; push Not at hnot
      have hsq : (δ * σ) ^ 2 ≤ z (j : ℤ) ^ 2 := by
        nlinarith only [sq_abs (z (j : ℤ)), hnot.le, show (0 : ℝ) ≤ δ * σ by positivity]
      have hct : c_t * n' ≤ (δ * σ) ^ 2 / 2 := by
        have h1 : c_t * n' ≤ ((1 / 2 : ℝ) * (1 / 20 : ℝ) * r₀) * n' :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le
        have h2 : ((1 / 2 : ℝ) * (1 / 20 : ℝ) * r₀) * n' =
            ((1 / 2 : ℝ) * (1 / 20 : ℝ)) * (r₀ * n') := by ring
        have h3 : ((1 / 2 : ℝ) * (1 / 20 : ℝ)) * (r₀ * n') ≤
            ((1 / 2 : ℝ) * (1 / 20 : ℝ)) * ((1 / 20 : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hr₀_le (by norm_num)
        dsimp only [δ]; linarith only [h1, h2, h3,
          show (1 / 20 * σ) ^ 2 / 2 = (1 / 2 : ℝ) * (1 / 20 : ℝ) * ((1 / 20 : ℝ) * σ ^ 2) by ring]
      have hsq2 : (δ * σ) ^ 2 / 2 ≤ z (j : ℤ) ^ 2 / 2 := by gcongr
      have hpdf : stdNormalPDF (z (j : ℤ)) ≤ exp (-(c_t * n')) := (stdNormalPDF_eq _).symm ▸
        (mul_le_of_le_one_left (exp_pos _).le inv_sqrt_2pi_le1).trans
          (exp_le_exp.mpr (by linarith only [hct, hsq2]))
      exact (div_le_div₀ (by positivity) (div_le_div₀ (by positivity) hpdf (mul_pos hc₀ hsqrt_pos)
        hsig) (by norm_num) hnorm_ge).trans_eq (by ring)
    have hcard : (#S_tail : ℝ) ≤ 2 * n' := by
      have h1 : (#S_tail : ℝ) ≤ k' + 1 := by
        dsimp only [S_tail, k']; exact_mod_cast (card_filter_le R _).trans_eq (card_range _)
      linarith only [h1, show k' ≤ n' from Nat.cast_le.mpr hkn.le,
        show (1 : ℝ) ≤ n' from Nat.one_le_cast.mpr (by omega)]
    exact ((sum_le_sum hterm).trans (by simp)).trans ((mul_le_mul hcard (mul_le_mul_of_nonneg_left
      (exp_neg_le_inv (mul_pos hc_t hn_pos)) (by positivity)) (by positivity) (by positivity)).trans
      ((by field_simp [hn_pos.ne', hsqrt_pos.ne', hc_t.ne', hc₀.ne']; ring : (2 * n') * ((2 /
        (c₀ * √n')) * (1 / (c_t * n'))) = (4 / (c_t * c₀)) / √n').trans_le
        (by rw [div_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity))))
  have htail_bound : ∑ j ∈ S_tail, |P j - G j / normC| ≤ (4 / c_t + 8 / (c_t * c₀)) / √n' :=
    (sum_le_sum fun j _ ↦ (abs_sub _ _).trans_eq (by rw [abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg (div_nonneg (div_nonneg (stdNormalPDF_nonneg _) hσ_pos.le)
        hnorm_pos.le)])).trans ((sum_add_distrib).le.trans ((add_le_add hH_tail hG_tail).trans (by
      rw [show 2 / (c_t * √n') + 8 / (c_t * c₀ * √n') = (2 / c_t + 8 / (c_t * c₀)) / √n' by ring]
      gcongr; norm_num)))
  have hnorm_replace : ∑ j ∈ S_mid, |G j / normC - G j| ≤ 2 * C₁ / √n' := by
    have hsum_le : ∑ j ∈ S_mid, G j ≤ normC := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ ↦ div_nonneg (stdNormalPDF_nonneg _) hσ_pos.le).trans_eq (by
      dsimp only [normC, discreteNormalNormConst]
      rw [← range_image_Icc_zero (k n), sum_image (fun a _ b _ h ↦ Int.ofNat_inj.mp h)]; rfl)
    rw [sum_congr rfl (fun j _ ↦ by
      rw [show G j / normC - G j = ((1 - normC) / normC) * G j by field_simp [hnorm_pos.ne'],
        abs_mul, abs_div, abs_of_pos hnorm_pos,
        abs_of_nonneg (div_nonneg (stdNormalPDF_nonneg _) hσ_pos.le)]), ← mul_sum]
    have hstep : (|1 - normC| / normC) * normC ≤ 2 * C₁ / √n' :=
      (by rw [div_mul_cancel₀ _ hnorm_pos.ne', abs_sub_comm] : (|1 - normC| / normC) * normC =
        |normC - 1|).trans_le (hnorm_err.trans (div_le_div_of_nonneg_right (by linarith only [hC₁])
          hsqrt_pos.le))
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans hstep
  have hden_prod : c₀ * (1 - 3 / 4) * √n' ≤ σ * (1 - k' / n') :=
    (by ring : c₀ * (1 - 3 / 4) * √n' = (c₀ * √n') * (1 - 3 / 4)).trans_le
      (mul_le_mul hsig (by linarith only [hk_hi34]) (by norm_num) hσ_pos.le)
  have hside (l₁ : ℕ) (hl₁0 : 0 < l₁) (hl₁n : l₁ < n) (hsig' : blSigma n (k n) l₁ = σ) :
      ∑ j ∈ R.filter (fun j : ℕ ↦ -δ * σ ≤ blStdZ n (k n) l₁ (j : ℤ) ∧ blStdZ n (k n) l₁
        (j : ℤ) ≤ 0), |(hypergeometricMeasure n l₁ (k n)).real {j} -
          stdNormalPDF (blStdZ n (k n) l₁ (j : ℤ)) / σ| ≤ C_rat / √n' := by
    let F₁ := R.filter (fun j : ℕ ↦ -δ * σ ≤ blStdZ n (k n) l₁ (j : ℤ) ∧
      blStdZ n (k n) l₁ (j : ℤ) ≤ 0)
    let F₂ := R.filter (fun j : ℕ ↦ -δ * blSigma n (k n) l₁ ≤ blStdZ n (k n) l₁ (j : ℤ) ∧
      (j : ℤ) ≤ ⌊k' * ((l₁ : ℝ) / n') + 0 * blSigma n (k n) l₁⌋)
    have hsub : F₁ ⊆ F₂ := fun j hj ↦ by
      obtain ⟨hrng, hlo, hhi⟩ := mem_filter.mp hj; dsimp only [blStdZ] at hhi
      rw [Int.cast_natCast, div_le_iff₀ (hsig'.symm ▸ hσ_pos)] at hhi
      exact mem_filter.mpr ⟨hrng, hsig'.symm ▸ hlo, Int.le_floor.mpr (by exact_mod_cast
        (by linarith only [hhi, show (0 : ℝ) * blSigma n (k n) l₁ = 0 by ring] :
          (j : ℝ) ≤ k' * ((l₁ : ℝ) / n') + 0 * blSigma n (k n) l₁))⟩
    have hsub_le : ∑ j ∈ F₁, |(hypergeometricMeasure n l₁ (k n)).real {j} -
        stdNormalPDF (blStdZ n (k n) l₁ (j : ℤ)) / σ| ≤ ∑ j ∈ F₂, |(hypergeometricMeasure n l₁
          (k n)).real {j} - stdNormalPDF (blStdZ n (k n) l₁ (j : ℤ)) / blSigma n (k n) l₁| := by
      dsimp only [F₁, F₂] at hsub ⊢; simp only [hsig'] at hsub ⊢
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    refine hsub_le.trans ((hStat n (k n) l₁ hk0 hkn hl₁0 hl₁n δ 0 hδ
      ⟨by rw [hsig']; dsimp only [δ]; nlinarith only [hσ_pos], le_rfl⟩).trans ?_)
    rw [hsig']; norm_num; rw [div_div]
    exact div_le_div_of_nonneg_left hC₂.le (by positivity) hden_prod
  set S_lo := S_mid.filter (fun j : ℕ ↦ z (j : ℤ) ≤ 0)
  set S_hi := S_mid.filter (fun j : ℕ ↦ ¬(z (j : ℤ) ≤ 0))
  have hlo_bound : ∑ j ∈ S_lo, |P j - G j| ≤ C_rat / √n' :=
    (sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      obtain ⟨hmid, hz0⟩ := mem_filter.mp hj; obtain ⟨hrng, habs⟩ := mem_filter.mp hmid
      dsimp only [z] at habs hz0; exact mem_filter.mpr ⟨hrng, by linarith only [(abs_le.mp habs).1],
        hz0⟩) fun _ _ _ ↦ abs_nonneg _).trans (hside (l n) hl0 hln rfl)
  have hhi_bound : ∑ j ∈ S_hi, |P j - G j| ≤ C_rat / √n' := by
    let P' : ℕ → ℝ := fun j' ↦ (hypergeometricMeasure n (n - l n) (k n)).real {j'}
    let G' : ℕ → ℝ := fun j' ↦ stdNormalPDF (blStdZ n (k n) (n - l n) (j' : ℤ)) / σ
    have hmem_jk (j : ℕ) (hj : j ∈ S_hi) : j ≤ k n :=
      Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1)
    have hbij : ∑ j ∈ S_hi, |P j - G j| = ∑ j' ∈ S_hi.image (fun j ↦ k n - j), |P' j' - G' j'| := by
      rw [sum_image (fun a ha b hb h ↦ by have := hmem_jk a ha; have := hmem_jk b hb; omega)]
      refine sum_congr rfl fun j hj ↦ ?_; have hjk := hmem_jk j hj; dsimp only [P, G, P', G', z]
      rw [hypergeometric_real_singleton_symm hjk hln.le, blStdZ_symm hjk hln.le, stdNormalPDF_neg]
    have hhi_sub : S_hi.image (fun j ↦ k n - j) ⊆ R.filter (fun j' : ℕ ↦
        -δ * σ ≤ blStdZ n (k n) (n - l n) (j' : ℤ) ∧ blStdZ n (k n) (n - l n) (j' : ℤ) ≤ 0) := by
      intro j' hj'; obtain ⟨j, hj, rfl⟩ := mem_image.mp hj'
      obtain ⟨hmid, hnot0⟩ := mem_filter.mp hj; obtain ⟨hrng, habs⟩ := mem_filter.mp hmid
      have hjk : j ≤ k n := Nat.lt_succ_iff.mp (mem_range.mp hrng)
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩ <;>
        [rw [blStdZ_symm hjk hln.le]; rw [blStdZ_symm hjk hln.le]] <;>
        [linarith only [(abs_le.mp habs).2]; linarith only [lt_of_not_ge hnot0]]
    rw [hbij]; exact (sum_le_sum_of_subset_of_nonneg hhi_sub fun _ _ _ ↦ abs_nonneg _).trans
      (hside (n - l n) (by omega) (by omega) (blSigma_symm hln.le))
  have hmid_bound : ∑ j ∈ S_mid, |P j - G j / normC| ≤ (2 * C₁ + 2 * C_rat) / √n' := by
    have htri : ∑ j ∈ S_mid, |P j - G j / normC| ≤ (∑ j ∈ S_mid, |P j - G j|) +
        ∑ j ∈ S_mid, |G j / normC - G j| :=
      (sum_le_sum fun j _ ↦ (by ring_nf : |P j - G j / normC| =
        |(P j - G j) - (G j / normC - G j)|) ▸ abs_sub _ _).trans_eq sum_add_distrib
    have hsplit_lohi := (sum_filter_add_sum_filter_not S_mid (fun j : ℕ ↦ z (j : ℤ) ≤ 0)
      (fun j ↦ |P j - G j|)).symm
    linarith only [htri, hsplit_lohi, hlo_bound, hhi_bound, hnorm_replace,
      show (2 * C₁ + 2 * C_rat) / √n' = C_rat / √n' + C_rat / √n' + 2 * C₁ / √n' by ring]
  rw [hsum_nat, ← sum_filter_add_sum_filter_not R (fun j : ℕ ↦ |z (j : ℤ)| ≤ δ * σ)
    (fun j ↦ |P j - G j / normC|)]
  have htot : (∑ j ∈ S_mid, |P j - G j / normC|) + ∑ j ∈ S_tail, |P j - G j / normC| ≤
      (2 * C') / √n' := by
    have hpos_rem : 0 ≤ C_rat / √n' := by positivity
    have h2C' : (2 * C') / √n' = (2 * C₁ + 2 * C_rat) / √n' +
        (4 / c_t + 8 / (c_t * c₀)) / √n' + 6 * (C_rat / √n') := by dsimp only [C']; ring
    linarith only [hmid_bound, htail_bound, hpos_rem, h2C']
  linarith only [htot, show (1 / 2 : ℝ) * ((2 * C') / √n') = C' / √n' by ring]

end Papers.arxiv_2203_08647
