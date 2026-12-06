module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fouad Maouche, "An hybrid
   deterministic-stochastic iterative procedure to solve the heat equation", arXiv:2210.02536 (v1),
   https://arxiv.org/abs/2210.02536. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Analysis.Spectral.EulerProductDecay
public import Papers.arxiv_2210_02536.CrankNicolson

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Preliminary Euler-Product and Weighted Squared-Sum Decay Bounds

This module formalizes Section 2 (`Preliminary results`, Lemma 1 Eq. (7), Eq. (10), and Lemma 2
Eq. (11)) of Fouad Maouche, *An hybrid deterministic-stochastic iterative procedure to solve the
heat equation* (`arXiv:2210.02536v1`):

1. **Lemma 1 (Eq. (7), `articlef.tex:354-364`)**: if $A \in \mathcal{B}(E)$ has positive spectral
   abscissa $\delta \le \mathrm{Re}(z)$ for all $z \in \sigma_{\mathbb{C}}(A_{\mathbb{C}})$
   ($\delta > 0$), then there exist $\gamma > 0$ and $p > 0$ such that for all integers
   $1 \le i \le k$,
   $$\left\|\prod_{j=i+1}^k \Bigl(I - \frac{1}{j} A\Bigr)\right\|
     \le \gamma \left(\frac{i + 1}{k + 1}\right)^p.$$
2. **Asymptotic vanishing of the full product (Eq. (10), `articlef.tex:408-413`)**:
   $\lim_{k \to \infty} \left\|\prod_{j=1}^k (I - j^{-1} A)\right\| = 0$.
3. **Lemma 2 (Eq. (11), `articlef.tex:416-424`)**: lowering the exponent $p$ into $(0, 1/2)$
   (which preserves Lemma 1 because $(i + 1)/(k + 1) \in (0, 1]$) ensures $2 - 2p > 1$, so the
   weighted squared sum satisfies
   $$\sum_{i=1}^k \left\|\prod_{j=i+1}^k \Bigl(I - \frac{1}{j} A\Bigr) \frac{1}{i}\right\|^2
     \le C \frac{\gamma^2}{(k + 1)^{2p}}$$
   for all $k \ge 1$ with a finite positive constant $C > 0$.

## Main declarations

- `Papers.arxiv_2210_02536.eulerProduct_norm_le_of_spectralAbscissa_pos`: Lemma 1 (Eq. (7)).
- `Papers.arxiv_2210_02536.eulerProduct_norm_le_of_le_exponent`: exponent reduction into
  $(0, 1/2)$.
- `Papers.arxiv_2210_02536.tendsto_eulerProduct_zero_norm_zero`: asymptotic vanishing (Eq. (10)).
- `Papers.arxiv_2210_02536.sum_eulerProduct_div_sq_le`: Lemma 2 (Eq. (11)).

## Source correspondence

Corresponds to `articlef.tex` (`arXiv:2210.02536v1`), Section 2:
- Lemma 1 (Eq. (7), `articlef.tex:354-404`): `eulerProduct_norm_le_of_spectralAbscissa_pos`.
- Eq. (10) (`articlef.tex:407-413`): `tendsto_eulerProduct_zero_norm_zero`.
- Lemma 2 (Eq. (11), `articlef.tex:416-483`): `sum_eulerProduct_div_sq_le`.

## Formalization Notes

None (see `README.md#formalization-notes` for Corollary 1 Eq. (23) and Lemma 2 exponent range).
-/

public section

open Filter Topology

namespace Papers.arxiv_2210_02536

section PreliminaryDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 1 (Eq. (7), `articlef.tex:354-364`):** if $A \in \mathcal{B}(E)$ has complexified
spectrum strictly in the open right half-plane ($\delta \le \mathrm{Re}(z)$ for all
$z \in \sigma_{\mathbb{C}}(A_{\mathbb{C}})$ with $\delta > 0$), then there exist $\gamma > 0$ and
$p > 0$ such that for all $1 \le i \le k$,
$$\|\mathrm{eulerProd}(A, i, k)\| \le \gamma \left(\frac{i + 1}{k + 1}\right)^p.$$ -/
theorem eulerProduct_norm_le_of_spectralAbscissa_pos
    [CompleteSpace E] {A : E →L[ℝ] E} {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ z ∈ spectrum ℂ A.complexify, δ ≤ z.re) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ p : ℝ, 0 < p ∧ ∀ i k : ℕ, 1 ≤ i → i ≤ k →
      ‖eulerProd A i k‖ ≤ γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by
  obtain ⟨γ, hγ, p, hp, hbound⟩ :=
    ContinuousLinearMap.norm_eulerProduct_le_of_complexify_spectralAbscissa_pos hδ hspec
  refine ⟨γ, hγ, p, hp, fun i k hi hik ↦ ?_⟩
  rw [eulerProd_def]
  exact hbound i k hi hik

/-- Since $(i + 1)/(k + 1) \in (0, 1]$ for $1 \le i \le k$, any Euler-product decay bound with
exponent $p_0 \in \mathbb{R}$ also holds with any smaller exponent $p \le p_0$. -/
theorem eulerProduct_norm_le_of_le_exponent
    {A : E →L[ℝ] E} {γ p₀ p : ℝ} (hγ : 0 < γ) (hpp₀ : p ≤ p₀)
    (hbound : ∀ i k : ℕ, 1 ≤ i → i ≤ k →
      ‖eulerProd A i k‖ ≤ γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p₀) :
    ∀ i k : ℕ, 1 ≤ i → i ≤ k →
      ‖eulerProd A i k‖ ≤ γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by
  intro i k hi hik
  refine (hbound i k hi hik).trans (mul_le_mul_of_nonneg_left ?_ hγ.le)
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hratio_pos : 0 < ((i : ℝ) + 1) / ((k : ℝ) + 1) := div_pos hi_pos hk_pos
  have hratio_le : ((i : ℝ) + 1) / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hk_pos]
    exact add_le_add_left (Nat.cast_le.mpr hik) 1
  exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le hpp₀

/-- **Asymptotic vanishing (Eq. (10), `articlef.tex:408-413`):** under positive spectral abscissa,
the full Euler product $\prod_{j=1}^k (I - j^{-1} A)$ converges to $0$ in operator norm as
$k \to \infty$. -/
theorem tendsto_eulerProduct_zero_norm_zero
    [CompleteSpace E] {A : E →L[ℝ] E} {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ z ∈ spectrum ℂ A.complexify, δ ≤ z.re) :
    Tendsto (fun k : ℕ ↦ ‖eulerProd A 0 k‖) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, p, hp, hbound⟩ := eulerProduct_norm_le_of_spectralAbscissa_pos hδ hspec
  let C₀ : ℝ := γ * (2 : ℝ) ^ p * ‖eulerFactor A 1‖
  have h_upper : Tendsto (fun k : ℕ ↦ C₀ * ((k : ℝ) + 1) ^ (-p)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [C₀] using h1.const_mul C₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  rw [eventually_atTop]
  refine ⟨1, fun k hk ↦ ?_⟩
  have hsplit : eulerProd A 0 k = eulerProd A 1 k * eulerFactor A 1 :=
    eulerProd_zero_right A hk
  have h1 := hbound 1 k le_rfl hk
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpow : ((((1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ^ p =
      (2 : ℝ) ^ p * ((k : ℝ) + 1) ^ (-p) := by
    rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.div_rpow (by norm_num) hk_pos.le, Real.rpow_neg hk_pos.le, div_eq_mul_inv]
  calc
    ‖eulerProd A 0 k‖
      ≤ ‖eulerProd A 1 k‖ * ‖eulerFactor A 1‖ := by
          rw [hsplit]
          exact norm_mul_le _ _
    _ ≤ (γ * ((((1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) * ‖eulerFactor A 1‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = C₀ * ((k : ℝ) + 1) ^ (-p) := by
          rw [hpow]
          dsimp [C₀]
          ring

/-- **Lemma 2 (Eq. (11), `articlef.tex:416-424`):** under the spectral abscissa hypothesis of
Lemma 1, there exist $\gamma > 0$, $p \in (0, 1/2)$ (hence $p > 0$), and $C > 0$ such that both
Lemma 1 holds with $(\gamma, p)$ and for every $k \ge 1$,
$$\sum_{i=1}^k \left\|i^{-1} \prod_{j=i+1}^k \Bigl(I - \frac{1}{j} A\Bigr)\right\|^2
  \le C \frac{\gamma^2}{(k + 1)^{2p}}.$$ -/
theorem sum_eulerProduct_div_sq_le
    [CompleteSpace E] {A : E →L[ℝ] E} {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ z ∈ spectrum ℂ A.complexify, δ ≤ z.re) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧ ∃ C : ℝ, 0 < C ∧
      (∀ i k : ℕ, 1 ≤ i → i ≤ k →
        ‖eulerProd A i k‖ ≤ γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) ∧
      (∀ k : ℕ, 1 ≤ k →
        ∑ i ∈ Finset.Icc 1 k, ‖(i : ℝ)⁻¹ • eulerProd A i k‖ ^ 2 ≤
          C * (γ ^ 2 / ((k : ℝ) + 1) ^ (2 * p))) := by
  obtain ⟨γ, hγ, p₀, hp₀, hbound₀⟩ := eulerProduct_norm_le_of_spectralAbscissa_pos hδ hspec
  let p : ℝ := min p₀ (1 / 4)
  have hp_pos : 0 < p := lt_min hp₀ (by norm_num)
  have hp_le_p₀ : p ≤ p₀ := min_le_left _ _
  have hp_lt_half : p < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hbound := eulerProduct_norm_le_of_le_exponent hγ hp_le_p₀ hbound₀
  let q : ℝ := 2 - 2 * p
  have hq_gt_one : 1 < q := by dsimp [q]; linarith
  have hsumm : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ q)⁻¹ := by
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
      simp only [← one_div]
      exact (Real.summable_one_div_nat_rpow).mpr hq_gt_one
    have h2 : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ q)⁻¹ :=
      (summable_nat_add_iff 1).mpr h1
    simpa using h2
  let C : ℝ := (2 : ℝ) ^ (2 * p) * ∑' n : ℕ, (((n : ℝ) + 1) ^ q)⁻¹
  have htsum_pos : 0 < ∑' n : ℕ, (((n : ℝ) + 1) ^ q)⁻¹ :=
    hsumm.tsum_pos (fun n ↦ by positivity) 0 (by positivity)
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) htsum_pos
  refine ⟨γ, hγ, p, hp_pos, hp_lt_half, C, hC_pos, hbound, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      ‖(i : ℝ)⁻¹ • eulerProd A i k‖ ^ 2 ≤
        (γ ^ 2 / ((k : ℝ) + 1) ^ (2 * p)) * ((2 : ℝ) ^ (2 * p) * ((i : ℝ) ^ q)⁻¹) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hnorm : ‖(i : ℝ)⁻¹ • eulerProd A i k‖ = (i : ℝ)⁻¹ * ‖eulerProd A i k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hi_pos)]
    have hprod_le := hbound i k hi1 hik
    have hsq1 : ‖(i : ℝ)⁻¹ • eulerProd A i k‖ ^ 2 ≤
        ((i : ℝ)⁻¹ * (γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p)) ^ 2 := by
      rw [hnorm]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hi_pos.le))
    have hrpow2 : ((((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) ^ 2 =
        ((i : ℝ) + 1) ^ (2 * p) / ((k : ℝ) + 1) ^ (2 * p) := by
      rw [Real.div_rpow hi1_pos.le hk_pos.le, div_pow,
        ← Real.rpow_natCast (((i : ℝ) + 1) ^ p) 2, ← Real.rpow_mul hi1_pos.le,
        ← Real.rpow_natCast (((k : ℝ) + 1) ^ p) 2, ← Real.rpow_mul hk_pos.le]
      ring_nf
    have hi_le_2i : (i : ℝ) + 1 ≤ 2 * (i : ℝ) := by
      have : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi1
      linarith
    have hnum_le : ((i : ℝ) + 1) ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * (i : ℝ) ^ (2 * p) := by
      calc
        ((i : ℝ) + 1) ^ (2 * p) ≤ (2 * (i : ℝ)) ^ (2 * p) :=
          Real.rpow_le_rpow hi1_pos.le hi_le_2i (by positivity)
        _ = (2 : ℝ) ^ (2 * p) * (i : ℝ) ^ (2 * p) :=
          Real.mul_rpow (by norm_num) hi_pos.le
    have hi_pow_eq : (i : ℝ) ^ (2 * p) * ((i : ℝ) ^ 2)⁻¹ = ((i : ℝ) ^ q)⁻¹ := by
      have h2 : (i : ℝ) ^ (2 : ℕ) = (i : ℝ) ^ (2 : ℝ) := (Real.rpow_two (i : ℝ)).symm
      rw [h2, ← Real.rpow_neg hi_pos.le, ← Real.rpow_add hi_pos, ← Real.rpow_neg hi_pos.le]
      congr 1
      dsimp [q]
      ring
    calc
      ‖(i : ℝ)⁻¹ • eulerProd A i k‖ ^ 2
        ≤ ((i : ℝ)⁻¹ * (γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p)) ^ 2 := hsq1
      _ = (γ ^ 2 / ((k : ℝ) + 1) ^ (2 * p)) *
            (((i : ℝ) + 1) ^ (2 * p) * ((i : ℝ) ^ 2)⁻¹) := by
          rw [mul_pow, mul_pow, hrpow2]
          ring
      _ ≤ (γ ^ 2 / ((k : ℝ) + 1) ^ (2 * p)) *
            (((2 : ℝ) ^ (2 * p) * (i : ℝ) ^ (2 * p)) * ((i : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnum_le (by positivity)) (by positivity)
      _ = (γ ^ 2 / ((k : ℝ) + 1) ^ (2 * p)) * ((2 : ℝ) ^ (2 * p) * ((i : ℝ) ^ q)⁻¹) := by
          rw [mul_assoc, hi_pow_eq]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_le_tsum : ∑ i ∈ Finset.Icc 1 k, ((i : ℝ) ^ q)⁻¹ ≤
      ∑' n : ℕ, (((n : ℝ) + 1) ^ q)⁻¹ := by
    let s' : Finset ℕ := (Finset.Icc 1 k).image (fun i ↦ i - 1)
    have hinj : Set.InjOn (fun i : ℕ ↦ i - 1) (Finset.Icc 1 k : Set ℕ) := by
      intro i₁ hi₁ i₂ hi₂ hEq
      have h1 : 1 ≤ i₁ := (Finset.mem_Icc.mp hi₁).1
      have h2 : 1 ≤ i₂ := (Finset.mem_Icc.mp hi₂).1
      dsimp only at hEq
      omega
    have hsum_eq : ∑ i ∈ Finset.Icc 1 k, ((i : ℝ) ^ q)⁻¹ =
        ∑ n ∈ s', (((n : ℝ) + 1) ^ q)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
        rw [Nat.cast_sub hi1, Nat.cast_one, sub_add_cancel]
      rw [hcast]
    rw [hsum_eq]
    exact hsumm.sum_le_tsum s' (fun _ _ ↦ by positivity)
  have hmul_le : (2 : ℝ) ^ (2 * p) * ∑ i ∈ Finset.Icc 1 k, ((i : ℝ) ^ q)⁻¹ ≤ C :=
    mul_le_mul_of_nonneg_left hsum_le_tsum (by positivity)
  calc
    (γ ^ 2 / ((k : ℝ) + 1) ^ (2 * p)) *
        ((2 : ℝ) ^ (2 * p) * ∑ i ∈ Finset.Icc 1 k, ((i : ℝ) ^ q)⁻¹)
      ≤ (γ ^ 2 / ((k : ℝ) + 1) ^ (2 * p)) * C :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)
    _ = C * (γ ^ 2 / ((k : ℝ) + 1) ^ (2 * p)) := by ring

end PreliminaryDecay

end Papers.arxiv_2210_02536
