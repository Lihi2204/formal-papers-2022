module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13601.OrthogMeasure
public import Papers.arxiv_2212_13601.AlSalamChihara
public import Papers.arxiv_2212_13601.AskeyWilsonBeta
public import PaperLib.Analysis.QCalculus.QGauss

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthonormality of the Al--Salam--Chihara Polynomial Basis (Eq. (263))

Formalization of the orthogonality relation (, Eq. (263)) in Section 3
of El Moize, Mouayn, and Ahbli (`arXiv:2212.13601v1`):
$$\int_{\mathcal{I}_q} \varphi_m^{(q)}(x)\,\varphi_n^{(q)}(x)\,\omega_{q,\alpha}(x)\,dx =
\delta_{m,n}$$
for $0 < q < 1$ and $-1 < \alpha < q$.

## Main declarations

* `Papers.arxiv_2212_13601.continuous_polyBasis`.
* `Papers.arxiv_2212_13601.integral_polyBasis_mul_orthogWeight`.
* `Papers.arxiv_2212_13601.integral_polyBasis_mul_orthogMeasure`.
-/

public section

namespace Papers.arxiv_2212_13601

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

section OrthogonalityProof

private noncomputable def polyTrigCoeff (q α : ℝ) (n j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ j * (q : ℂ) ^ (j * (j - 1)) * (α : ℂ) ^ j) /
    (TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) j *
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - 2 * j))

private noncomputable def polyTrigExpand (q α : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    polyTrigCoeff q α n j *
      (Complex.exp (-((n - 2 * j : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
        rogersSzegoR (n - 2 * j) (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))

private lemma cos_mul_rogersSzegoR_trig (q : ℂ) (m : ℕ) (θ : ℝ) :
    2 * (Real.cos θ : ℂ) *
      (Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) *
        rogersSzegoR m (Complex.exp (2 * (θ : ℂ) * Complex.I)) q) =
    Complex.exp (-((m + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
        rogersSzegoR (m + 1) (Complex.exp (2 * (θ : ℂ) * Complex.I)) q +
      (1 - q ^ m) *
        (Complex.exp (-((m - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
          rogersSzegoR (m - 1) (Complex.exp (2 * (θ : ℂ) * Complex.I)) q) := by
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hcos : 2 * (Real.cos θ : ℂ) = w + w⁻¹ := by
    dsimp only [w]
    rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hw2 : Complex.exp (2 * (θ : ℂ) * Complex.I) = w ^ 2 := by
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hwm : ∀ k : ℕ, Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) = (w ^ k)⁻¹ := by
    intro k
    dsimp only [w]
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; ring
  rw [hcos, hw2, hwm m, hwm (m + 1), hwm (m - 1)]
  have hr1 : rogersSzegoR 1 (w ^ 2) q = 1 + w ^ 2 := by
    rw [rogersSzegoR_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self]
  have hrec : rogersSzegoR m (w ^ 2) q * (1 + w ^ 2) =
      rogersSzegoR (m + 1) (w ^ 2) q + (1 - q ^ m) * w ^ 2 * rogersSzegoR (m - 1) (w ^ 2) q := by
    rw [← hr1, rogersSzegoR_mul_rogersSzegoR m 1 (w ^ 2) q, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero, pow_zero, one_mul, mul_one,
      Nat.mul_zero, Nat.sub_zero, QAnalogue.qBinom_self, QAnalogue.qBinom_one_right,
      TauCeti.qPochhammer_one, pow_one]
    have h1q : QAnalogue.qInt q m * (1 - q) = 1 - q ^ m := by
      rw [mul_comm, QAnalogue.one_sub_mul_qInt]
    have hm1 : m + 1 - 2 * 1 = m - 1 := by omega
    rw [hm1, h1q]
  have hmul : (w + w⁻¹) * (w ^ m)⁻¹ = (w ^ (m + 1))⁻¹ * (1 + w ^ 2) := by
    rw [pow_succ, mul_inv, mul_add, mul_one,
      sq, ← mul_assoc ((w ^ m)⁻¹ * w⁻¹) w w, inv_mul_cancel_right₀ hw_ne]
    ring
  rw [← mul_assoc, hmul, mul_assoc, mul_comm (1 + w ^ 2) (rogersSzegoR m (w ^ 2) q), hrec,
    mul_add, ← mul_assoc ((w ^ (m + 1))⁻¹) ((1 - q ^ m) * w ^ 2)]
  congr 1
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hw_shift : (w ^ (m + 1 + 1))⁻¹ * w ^ 2 = (w ^ m)⁻¹ := by
      rw [pow_succ w (m + 1), mul_inv, sq, ← mul_assoc, inv_mul_cancel_right₀ hw_ne,
        pow_succ w m, mul_inv, inv_mul_cancel_right₀ hw_ne]
    have hcomm : (w ^ (m + 1 + 1))⁻¹ * ((1 - q ^ (m + 1)) * w ^ 2) =
        (1 - q ^ (m + 1)) * ((w ^ (m + 1 + 1))⁻¹ * w ^ 2) := by ring
    rw [hcomm, hw_shift, mul_assoc]

private lemma polyTrigExpand_succ_succ {q α : ℝ} (h : IsValidParam q α) (n : ℕ) (θ : ℝ) :
    (1 - (q : ℂ) ^ (n + 2)) * polyTrigExpand q α (n + 2) θ =
      2 * (Real.cos θ : ℂ) * polyTrigExpand q α (n + 1) θ -
        (1 + (α : ℂ) * (q : ℂ) ^ n) * polyTrigExpand q α n θ := by
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h.q_pos.le]; exact h.q_lt_one
  have hnormq2 : ‖(q : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnormq two_ne_zero
  have hqq : ∀ m : ℕ, TauCeti.qPochhammer (q : ℂ) (q : ℂ) m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hnormq
  have hqq2 : ∀ m : ℕ, TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hnormq2
  let H : ℕ → ℂ := fun m ↦
    Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) *
      rogersSzegoR m (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)
  change (1 - (q : ℂ) ^ (n + 2)) *
      (∑ j ∈ Finset.range ((n + 2) / 2 + 1), polyTrigCoeff q α (n + 2) j * H (n + 2 - 2 * j)) =
    2 * (Real.cos θ : ℂ) *
      (∑ j ∈ Finset.range ((n + 1) / 2 + 1), polyTrigCoeff q α (n + 1) j * H (n + 1 - 2 * j)) -
    (1 + (α : ℂ) * (q : ℂ) ^ n) *
      (∑ j ∈ Finset.range (n / 2 + 1), polyTrigCoeff q α n j * H (n - 2 * j))
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hcos_sum :
      (∑ j ∈ Finset.range ((n + 1) / 2 + 1),
          2 * (Real.cos θ : ℂ) * (polyTrigCoeff q α (n + 1) j * H (n + 1 - 2 * j))) =
        (∑ j ∈ Finset.range ((n + 1) / 2 + 1),
          polyTrigCoeff q α (n + 1) j * H (n + 2 - 2 * j)) +
        ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
          (polyTrigCoeff q α (n + 1) j * (1 - (q : ℂ) ^ (n + 1 - 2 * j))) * H (n - 2 * j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ (n + 1) / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsub1 : n + 1 - 2 * j + 1 = n + 2 - 2 * j := by omega
    have hsub2 : n + 1 - 2 * j - 1 = n - 2 * j := by omega
    calc 2 * (Real.cos θ : ℂ) * (polyTrigCoeff q α (n + 1) j * H (n + 1 - 2 * j))
        = polyTrigCoeff q α (n + 1) j * (2 * (Real.cos θ : ℂ) * H (n + 1 - 2 * j)) := by ring
      _ = polyTrigCoeff q α (n + 1) j *
            (H (n + 1 - 2 * j + 1) + (1 - (q : ℂ) ^ (n + 1 - 2 * j)) * H (n + 1 - 2 * j - 1)) := by
          dsimp only [H]; rw [cos_mul_rogersSzegoR_trig]
      _ = _ := by rw [hsub1, hsub2]; ring
  rw [hcos_sum]
  have hshift_back :
      (∑ j ∈ Finset.range ((n + 1) / 2 + 1),
          (polyTrigCoeff q α (n + 1) j * (1 - (q : ℂ) ^ (n + 1 - 2 * j))) * H (n - 2 * j)) =
        ∑ j ∈ Finset.range (n / 2 + 1),
          (polyTrigCoeff q α (n + 1) j * (1 - (q : ℂ) ^ (n + 1 - 2 * j))) * H (n - 2 * j) := by
    rcases Nat.even_or_odd n with ⟨M, hM⟩ | ⟨M, hM⟩
    · have h1 : (n + 1) / 2 = M := by omega
      have h2 : n / 2 = M := by omega
      rw [h1, h2]
    · have h1 : (n + 1) / 2 = M + 1 := by omega
      have h2 : n / 2 = M := by omega
      rw [h1, h2, Finset.sum_range_succ _ (M + 1)]
      have h0 : n + 1 - 2 * (M + 1) = 0 := by omega
      simp [h0]
  rw [hshift_back]
  have hshift_idx :
      (∑ j ∈ Finset.range (n / 2 + 1),
          (polyTrigCoeff q α (n + 1) j * (1 - (q : ℂ) ^ (n + 1 - 2 * j)) -
            (1 + (α : ℂ) * (q : ℂ) ^ n) * polyTrigCoeff q α n j) * H (n - 2 * j)) =
        ∑ j ∈ Finset.range (n / 2 + 1),
          (polyTrigCoeff q α (n + 1) j * (1 - (q : ℂ) ^ (n + 1 - 2 * j)) -
            (1 + (α : ℂ) * (q : ℂ) ^ n) * polyTrigCoeff q α n j) * H (n + 2 - 2 * (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show n + 2 - 2 * (j + 1) = n - 2 * j by omega]
  have hcomb :
      (∑ j ∈ Finset.range (n / 2 + 1),
          (polyTrigCoeff q α (n + 1) j * (1 - (q : ℂ) ^ (n + 1 - 2 * j))) * H (n - 2 * j)) -
        (∑ j ∈ Finset.range (n / 2 + 1),
          (1 + (α : ℂ) * (q : ℂ) ^ n) * (polyTrigCoeff q α n j * H (n - 2 * j))) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (polyTrigCoeff q α (n + 1) j * (1 - (q : ℂ) ^ (n + 1 - 2 * j)) -
          (1 + (α : ℂ) * (q : ℂ) ^ n) * polyTrigCoeff q α n j) * H (n + 2 - 2 * (j + 1)) := by
    rw [← Finset.sum_sub_distrib, ← hshift_idx]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [add_sub_assoc, hcomb]
  have hdiv2 : (n + 2) / 2 = n / 2 + 1 := by omega
  rw [hdiv2, Finset.sum_range_succ' _ (n / 2 + 1), Finset.sum_range_succ' _ ((n + 1) / 2)]
  have hj0 : (1 - (q : ℂ) ^ (n + 2)) * (polyTrigCoeff q α (n + 2) 0 * H (n + 2 - 2 * 0)) =
      polyTrigCoeff q α (n + 1) 0 * H (n + 2 - 2 * 0) := by
    unfold polyTrigCoeff
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, TauCeti.qPochhammer_zero, one_mul, mul_one]
    rw [TauCeti.qPochhammer_succ (q : ℂ) (q : ℂ) (n + 1), ← pow_succ' (q : ℂ) (n + 1)]
    have h1 : 1 - (q : ℂ) ^ (n + 2) ≠ 0 := by
      intro h0
      have := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_pow, norm_one] at this
      exact (pow_lt_one₀ (norm_nonneg _) hnormq (Nat.succ_ne_zero _)).ne this.symm
    field_simp [hqq (n + 1), h1]
  rw [add_comm (∑ j ∈ Finset.range (n / 2 + 1), _), add_comm (∑ j ∈ Finset.range ((n + 1) / 2), _),
    add_assoc, hj0]
  congr 1
  have htail_step : ∀ j ∈ Finset.range (n / 2 + 1),
      (polyTrigCoeff q α (n + 1) j * (1 - (q : ℂ) ^ (n + 1 - 2 * j)) -
        (1 + (α : ℂ) * (q : ℂ) ^ n) * polyTrigCoeff q α n j) =
      ((q : ℂ) ^ (n + 2 - 2 * (j + 1)) * (1 - (q : ℂ) ^ (2 * (j + 1)))) *
        polyTrigCoeff q α (n + 2) (j + 1) := by
    intro j hj
    have hj' : j ≤ n / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold polyTrigCoeff
    have hsub1 : n + 1 - 2 * j = (n - 2 * j) + 1 := by omega
    have hsub2 : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
    rw [hsub1, hsub2, TauCeti.qPochhammer_succ (q : ℂ) (q : ℂ) (n - 2 * j),
      ← pow_succ' (q : ℂ) (n - 2 * j),
      TauCeti.qPochhammer_succ ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) j, ← pow_succ' ((q : ℂ) ^ 2) j,
      ← pow_mul]
    have hq_step : 1 - (q : ℂ) ^ (n - 2 * j + 1) ≠ 0 := by
      intro h0
      have := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_pow, norm_one] at this
      exact (pow_lt_one₀ (norm_nonneg _) hnormq (by omega)).ne this.symm
    have hne_q2j : 1 - (q : ℂ) ^ 2 * (q : ℂ) ^ (j * 2) ≠ 0 := by
      intro h0
      have := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_mul, norm_pow, norm_pow, norm_one] at this
      have hlt : ‖(q : ℂ)‖ ^ 2 * ‖(q : ℂ)‖ ^ (j * 2) < 1 := by
        have h1 : ‖(q : ℂ)‖ ^ (j * 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hnormq.le
        nlinarith [norm_nonneg (q : ℂ)]
      exact hlt.ne this.symm
    have hnum_den : 1 - (q : ℂ) ^ (2 * (j + 1)) = 1 - (q : ℂ) ^ 2 * (q : ℂ) ^ (j * 2) := by
      rw [Nat.mul_add, pow_add]; ring
    have hexp : (j + 1) * (j + 1 - 1) = j * (j - 1) + 2 * j := by
      cases j with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel]; ring
    rw [hexp, pow_add (q : ℂ) (j * (j - 1)) (2 * j), pow_succ (-1 : ℂ) j, pow_succ (α : ℂ) j]
    have hn_split : (q : ℂ) ^ n = (q : ℂ) ^ (2 * j) * (q : ℂ) ^ (n - 2 * j) := by
      rw [← pow_add]; congr 1; omega
    rw [hn_split, hnum_den]
    field_simp [hqq2 j, hqq (n - 2 * j), hq_step, hne_q2j]
    ring
  have hmid_step : ∀ j : ℕ, 2 * (j + 1) ≤ n + 1 →
      polyTrigCoeff q α (n + 1) (j + 1) =
        (1 - (q : ℂ) ^ (n + 2 - 2 * (j + 1))) * polyTrigCoeff q α (n + 2) (j + 1) := by
    intro j hj
    unfold polyTrigCoeff
    have hsub : n + 2 - 2 * (j + 1) = (n + 1 - 2 * (j + 1)) + 1 := by omega
    rw [hsub, TauCeti.qPochhammer_succ (q : ℂ) (q : ℂ) (n + 1 - 2 * (j + 1)),
      ← pow_succ' (q : ℂ) (n + 1 - 2 * (j + 1))]
    have hne : 1 - (q : ℂ) ^ (n + 1 - 2 * (j + 1) + 1) ≠ 0 := by
      intro h0
      have := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_pow, norm_one] at this
      exact (pow_lt_one₀ (norm_nonneg _) hnormq (Nat.succ_ne_zero _)).ne this.symm
    field_simp [hqq2 (j + 1), hqq (n + 1 - 2 * (j + 1)), hne]
  have hcomb_term : ∀ j : ℕ, 2 * (j + 1) ≤ n + 1 →
      polyTrigCoeff q α (n + 1) (j + 1) * H (n + 2 - 2 * (j + 1)) +
        ((q : ℂ) ^ (n + 2 - 2 * (j + 1)) * (1 - (q : ℂ) ^ (2 * (j + 1)))) *
          polyTrigCoeff q α (n + 2) (j + 1) * H (n + 2 - 2 * (j + 1)) =
      (1 - (q : ℂ) ^ (n + 2)) *
        (polyTrigCoeff q α (n + 2) (j + 1) * H (n + 2 - 2 * (j + 1))) := by
    intro j hj
    rw [hmid_step j hj]
    have hsplit : (q : ℂ) ^ (n + 2) =
        (q : ℂ) ^ (n + 2 - 2 * (j + 1)) * (q : ℂ) ^ (2 * (j + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hq2j : (q : ℂ) ^ (2 * (j + 1)) = (q : ℂ) ^ 2 * (q : ℂ) ^ (2 * j) := by
      rw [Nat.mul_add, pow_add]; ring
    calc (1 - (q : ℂ) ^ (n + 2 - 2 * (j + 1))) * polyTrigCoeff q α (n + 2) (j + 1) *
            H (n + 2 - 2 * (j + 1)) +
          ((q : ℂ) ^ (n + 2 - 2 * (j + 1)) * (1 - (q : ℂ) ^ (2 * (j + 1)))) *
            polyTrigCoeff q α (n + 2) (j + 1) * H (n + 2 - 2 * (j + 1))
        = (1 - (q : ℂ) ^ (n + 2 - 2 * (j + 1)) * (q : ℂ) ^ (2 * (j + 1))) *
            (polyTrigCoeff q α (n + 2) (j + 1) * H (n + 2 - 2 * (j + 1))) := by
          rw [hq2j]; ring
      _ = _ := by rw [← hsplit]
  rcases Nat.even_or_odd n with ⟨M, hM⟩ | ⟨M, hM⟩
  · have h1 : n / 2 = M := by omega
    have h2 : (n + 1) / 2 = M := by omega
    rw [h1, h2, Finset.sum_range_succ _ M, Finset.sum_range_succ _ M, ← add_assoc]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < M := Finset.mem_range.mp hj
      rw [htail_step j (Finset.mem_range.mpr (by omega)), hcomb_term j (by omega)]
    · rw [htail_step M (Finset.mem_range.mpr (by omega)),
        show n + 2 - 2 * (M + 1) = 0 by omega, pow_zero, one_mul,
        show 2 * (M + 1) = n + 2 by linarith]
      ring
  · have h1 : n / 2 = M := by omega
    have h2 : (n + 1) / 2 = M + 1 := by omega
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [htail_step j (Finset.mem_range.mpr (by omega)), hcomb_term j (by omega)]

private lemma polyBasis_xOfTheta_eq_polyTrigExpand {q α : ℝ} (h : IsValidParam q α)
    (n : ℕ) (θ : ℝ) :
    ((polyBasis q α n (xOfTheta q θ) : ℝ) : ℂ) =
      ((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) *
        polyTrigExpand q α n θ := by
  have h1q : 0 < 1 - q := h.one_sub_q_pos
  have hs1q : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q
  have hq_pos : ∀ m : ℕ, 0 < TauCeti.qPochhammer q q m := fun m ↦
    TauCeti.qPochhammer_pos h.q_lt_one h.q_pos.le h.q_lt_one.le m
  have hα_pos : ∀ m : ℕ, 0 < TauCeti.qPochhammer (-α) q m := fun m ↦
    TauCeti.qPochhammer_pos h.neg_alpha_lt_one h.q_pos.le h.q_lt_one.le m
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [polyBasis_def, monicPolyRealization_zero, qAlphaFactorial_zero]
      simp [polyTrigExpand, polyTrigCoeff, rogersSzegoR_def]
    · rw [polyBasis_def, monicPolyRealization_one, qAlphaFactorial_succ, qAlphaFactorial_zero,
        one_mul, qAlphaSeq_succ, xOfTheta_def]
      simp only [pow_zero, mul_one]
      unfold polyTrigExpand polyTrigCoeff
      rw [Finset.sum_range_one, TauCeti.qPochhammer_one, TauCeti.qPochhammer_one,
        TauCeti.qPochhammer_zero]
      simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one, one_mul, zero_add, Nat.cast_one,
        neg_one_mul]
      have hcos : Complex.exp (-(θ : ℂ) * Complex.I) *
          rogersSzegoR 1 (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) =
          2 * (Real.cos θ : ℂ) := by
        have hr1 : rogersSzegoR 1 (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) =
            1 + Complex.exp (2 * (θ : ℂ) * Complex.I) := by
          rw [rogersSzegoR_def, Finset.sum_range_succ, Finset.sum_range_one]
          simp [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self]
        rw [hr1, mul_add, mul_one, ← Complex.exp_add,
          show -(θ : ℂ) * Complex.I + 2 * (θ : ℂ) * Complex.I = (θ : ℂ) * Complex.I by ring,
          show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
          Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      have h1a : 0 < 1 + α := by linarith [h.2.2.1]
      rw [hcos, QAnalogue.qInt_one_right, mul_one, Real.sqrt_div h1q.le, sub_neg_eq_add]
      push_cast
      have h1q_ne : (1 - (q : ℂ)) ≠ 0 := by exact_mod_cast h1q.ne'
      have hs1q_ne : ((Real.sqrt (1 - q) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1q.ne'
      have hs1a_ne : ((Real.sqrt (1 + α) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1a).ne'
      have hsq : ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ 2 = 1 - (q : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt h1q.le]; push_cast; ring
      field_simp [h1q_ne, hs1q_ne, hs1a_ne]
      rw [hsq, TauCeti.qPochhammer_one]
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hrec := congrArg (fun r : ℝ ↦ (r : ℂ))
        (polyBasis_three_term_recurrence h n (xOfTheta q θ))
      push_cast at hrec
      rw [ih1, ih0] at hrec
      have hstep1 :
          ((Real.sqrt (qAlphaSeq q α (n + 1)) : ℝ) : ℂ) *
            ((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) =
          ((1 + (α : ℂ) * (q : ℂ) ^ n) / ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
            ((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
              TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ) := by
        have h1 : 0 < 1 + α * q ^ n := h.one_add_alpha_mul_pow_pos n
        have h2 : 0 < 1 - q ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ h.q_pos.le h.q_lt_one (by omega))
        have hseq : qAlphaSeq q α (n + 1) = (1 + α * q ^ n) * ((1 - q ^ (n + 1)) / (1 - q)) := by
          rw [qAlphaSeq_succ, ← QAnalogue.one_sub_mul_qInt,
            mul_div_cancel_left₀ _ h.one_sub_q_pos.ne']
        have hqp1 : TauCeti.qPochhammer q q (n + 1) =
            TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
          rw [TauCeti.qPochhammer_succ, ← pow_succ' q n]
        have hap1 : TauCeti.qPochhammer (-α) q (n + 1) =
            TauCeti.qPochhammer (-α) q n * (1 + α * q ^ n) := by
          rw [TauCeti.qPochhammer_succ]; ring
        have hreal : Real.sqrt (qAlphaSeq q α (n + 1)) *
            Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) =
            ((1 + α * q ^ n) / Real.sqrt (1 - q)) *
              Real.sqrt (TauCeti.qPochhammer q q (n + 1) / TauCeti.qPochhammer (-α) q (n + 1)) := by
          rw [hseq, hqp1, hap1,
            Real.sqrt_mul h1.le, Real.sqrt_div h2.le,
            Real.sqrt_div (hq_pos n).le,
            Real.sqrt_div (mul_nonneg (hq_pos n).le h2.le),
            Real.sqrt_mul (hq_pos n).le, Real.sqrt_mul (hα_pos n).le]
          have hs_a : Real.sqrt (1 + α * q ^ n) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
          have hs_q : Real.sqrt (1 - q) ≠ 0 := hs1q.ne'
          have hs_ap : Real.sqrt (TauCeti.qPochhammer (-α) q n) ≠ 0 :=
            (Real.sqrt_pos.mpr (hα_pos n)).ne'
          field_simp [hs_a, hs_q, hs_ap]
          rw [Real.sq_sqrt h1.le]
        exact_mod_cast hreal
      have hstep2 :
          ((Real.sqrt (qAlphaSeq q α (n + 2)) : ℝ) : ℂ) *
            ((Real.sqrt (TauCeti.qPochhammer q q (n + 2) /
              TauCeti.qPochhammer (-α) q (n + 2)) : ℝ) : ℂ) =
          ((1 - (q : ℂ) ^ (n + 2)) / ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
            ((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
              TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ) := by
        have h1 : 0 < 1 + α * q ^ (n + 1) := h.one_add_alpha_mul_pow_pos (n + 1)
        have h2 : 0 < 1 - q ^ (n + 2) := sub_pos.mpr (pow_lt_one₀ h.q_pos.le h.q_lt_one (by omega))
        have hseq : qAlphaSeq q α (n + 2) =
            (1 + α * q ^ (n + 1)) * ((1 - q ^ (n + 2)) / (1 - q)) := by
          rw [qAlphaSeq_succ, ← QAnalogue.one_sub_mul_qInt,
            mul_div_cancel_left₀ _ h.one_sub_q_pos.ne']
        have hqp2 : TauCeti.qPochhammer q q (n + 2) =
            TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 2)) := by
          rw [TauCeti.qPochhammer_succ, ← pow_succ' q (n + 1)]
        have hap2 : TauCeti.qPochhammer (-α) q (n + 2) =
            TauCeti.qPochhammer (-α) q (n + 1) * (1 + α * q ^ (n + 1)) := by
          rw [TauCeti.qPochhammer_succ]; ring
        have hreal : Real.sqrt (qAlphaSeq q α (n + 2)) *
            Real.sqrt (TauCeti.qPochhammer q q (n + 2) / TauCeti.qPochhammer (-α) q (n + 2)) =
            ((1 - q ^ (n + 2)) / Real.sqrt (1 - q)) *
              Real.sqrt (TauCeti.qPochhammer q q (n + 1) / TauCeti.qPochhammer (-α) q (n + 1)) := by
          rw [hseq, hqp2, hap2,
            Real.sqrt_mul h1.le, Real.sqrt_div h2.le,
            Real.sqrt_div (hq_pos (n + 1)).le,
            Real.sqrt_div (mul_nonneg (hq_pos (n + 1)).le h2.le),
            Real.sqrt_mul (hq_pos (n + 1)).le, Real.sqrt_mul (hα_pos (n + 1)).le]
          have hs_a : Real.sqrt (1 + α * q ^ (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
          have hs_q : Real.sqrt (1 - q) ≠ 0 := hs1q.ne'
          have hs_ap : Real.sqrt (TauCeti.qPochhammer (-α) q (n + 1)) ≠ 0 :=
            (Real.sqrt_pos.mpr (hα_pos (n + 1))).ne'
          field_simp [hs_a, hs_q, hs_ap]
          rw [Real.sq_sqrt h2.le]
        exact_mod_cast hreal
      rw [← mul_assoc ((Real.sqrt (qAlphaSeq q α (n + 1)) : ℝ) : ℂ), hstep1] at hrec
      have hs_mid : ((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
          TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
          (div_pos (hq_pos (n + 1)) (hα_pos (n + 1)))).ne'
      have hs1q_ne : ((Real.sqrt (1 - q) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1q.ne'
      have hx_def : ((xOfTheta q θ : ℝ) : ℂ) =
          2 * (Real.cos θ : ℂ) / ((Real.sqrt (1 - q) : ℝ) : ℂ) := by
        rw [xOfTheta_def]; push_cast; rfl
      rw [hx_def] at hrec
      have h1q_n2 : (1 - (q : ℂ) ^ (n + 2)) ≠ 0 := by
        intro h0
        have := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_pow, norm_one] at this
        have hnormq : ‖(q : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg h.q_pos.le]; exact h.q_lt_one
        exact (pow_lt_one₀ (norm_nonneg _) hnormq (Nat.succ_ne_zero _)).ne this.symm
      have hfactor_ne :
          ((1 - (q : ℂ) ^ (n + 2)) / ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
            ((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
              TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (div_ne_zero h1q_n2 hs1q_ne) hs_mid
      have hprod_eq :
          (((1 - (q : ℂ) ^ (n + 2)) / ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
            ((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
              TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ)) *
            ((polyBasis q α (n + 2) (xOfTheta q θ) : ℝ) : ℂ) =
          (((1 - (q : ℂ) ^ (n + 2)) / ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
            ((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
              TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ)) *
            (((Real.sqrt (TauCeti.qPochhammer q q (n + 2) /
              TauCeti.qPochhammer (-α) q (n + 2)) : ℝ) : ℂ) * polyTrigExpand q α (n + 2) θ) := by
        calc (((1 - (q : ℂ) ^ (n + 2)) / ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
              ((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
                TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ)) *
              ((polyBasis q α (n + 2) (xOfTheta q θ) : ℝ) : ℂ)
            = ((Real.sqrt (qAlphaSeq q α (n + 2)) : ℝ) : ℂ) *
                ((Real.sqrt (TauCeti.qPochhammer q q (n + 2) /
                  TauCeti.qPochhammer (-α) q (n + 2)) : ℝ) : ℂ) *
                ((polyBasis q α (n + 2) (xOfTheta q θ) : ℝ) : ℂ) := by rw [hstep2]
          _ = ((Real.sqrt (TauCeti.qPochhammer q q (n + 2) /
                TauCeti.qPochhammer (-α) q (n + 2)) : ℝ) : ℂ) *
                (((Real.sqrt (qAlphaSeq q α (n + 2)) : ℝ) : ℂ) *
                  ((polyBasis q α (n + 2) (xOfTheta q θ) : ℝ) : ℂ)) := by ring
          _ = ((Real.sqrt (TauCeti.qPochhammer q q (n + 2) /
                TauCeti.qPochhammer (-α) q (n + 2)) : ℝ) : ℂ) *
                ((2 * (Real.cos θ : ℂ) / ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
                  (((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
                    TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ) *
                    polyTrigExpand q α (n + 1) θ) -
                  ((1 + (α : ℂ) * (q : ℂ) ^ n) / ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
                    ((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
                      TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ) *
                    polyTrigExpand q α n θ) := by
                linear_combination ((Real.sqrt (TauCeti.qPochhammer q q (n + 2) /
                  TauCeti.qPochhammer (-α) q (n + 2)) : ℝ) : ℂ) * (-hrec)
          _ = (((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
                TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ) /
                ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
                ((Real.sqrt (TauCeti.qPochhammer q q (n + 2) /
                  TauCeti.qPochhammer (-α) q (n + 2)) : ℝ) : ℂ) *
                (2 * (Real.cos θ : ℂ) * polyTrigExpand q α (n + 1) θ -
                  (1 + (α : ℂ) * (q : ℂ) ^ n) * polyTrigExpand q α n θ) := by ring
          _ = (((Real.sqrt (TauCeti.qPochhammer q q (n + 1) /
                TauCeti.qPochhammer (-α) q (n + 1)) : ℝ) : ℂ) /
                ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
                ((Real.sqrt (TauCeti.qPochhammer q q (n + 2) /
                  TauCeti.qPochhammer (-α) q (n + 2)) : ℝ) : ℂ) *
                ((1 - (q : ℂ) ^ (n + 2)) * polyTrigExpand q α (n + 2) θ) := by
                rw [polyTrigExpand_succ_succ h n θ]
          _ = _ := by ring
      exact mul_left_cancel₀ hfactor_ne hprod_eq

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun θ : ℝ ↦ ∑ i ∈ s, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_continuous {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add
      ((hf i (Finset.mem_insert_self i s)).intervalIntegrable (μ := volume) a b)
      ((continuous_finset_sum' s (fun j ↦ f j)
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).intervalIntegrable (μ := volume) a b),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_trigAskeyWilsonRatio_mul_rogersSzego {q α : ℝ} (h : IsValidParam q α)
    (P : ℕ) :
    (((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) / (4 * Real.pi)) *
      (∫ θ in (-Real.pi)..Real.pi,
        trigAskeyWilsonRatio q α θ *
          (Complex.exp (-(P : ℂ) * (θ : ℂ) * Complex.I) *
            rogersSzegoR P (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))) =
      if P % 2 = 0 then
        (α : ℂ) ^ (P / 2) * TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) (P / 2)
      else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.q_ne_zero
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h.q_pos.le]; exact h.q_lt_one
  let a : ℂ := (α : ℂ) ^ (1 / 2 : ℂ)
  have ha2 : a ^ 2 = (α : ℂ) := by
    dsimp only [a]; rw [← Complex.cpow_nat_mul]; norm_num
  have ha_norm : ‖a‖ < 1 := by
    by_cases hα0 : α = 0
    · subst hα0; simp [a]
    · have ha_ne : a ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at ha2
        exact hα0 (Complex.ofReal_eq_zero.mp ha2.symm)
      have hsq : ‖a‖ ^ 2 < 1 := by
        rw [← norm_pow, ha2, Complex.norm_real]
        exact h.norm_alpha_lt_one
      nlinarith [norm_nonneg a]
  have hneg_a_norm : ‖-a‖ < 1 := by simpa using ha_norm
  let boundOf : ℂ → ℕ → ℝ := fun u r ↦
    (‖u‖ ^ r / ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) r‖) *
      ∑ k ∈ Finset.range (r + 1), ‖QAnalogue.qBinom (q : ℂ) r k‖
  have hsum_bound : ∀ u : ℂ, ‖u‖ < 1 → Summable (boundOf u) := by
    intro u hu1
    obtain ⟨c, hc_pos, hc_le⟩ : ∃ c : ℝ, 0 < c ∧
        ∀ k : ℕ, c ≤ ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) k‖ := by
      have hinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq hnormq
      have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) k‖) Filter.atTop
          (nhds ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖) :=
        (TauCeti.tendsto_qPochhammer hnormq (q : ℂ)).norm
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim
        (‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖ / 2) (half_pos (norm_pos_iff.mpr hinf_ne))
      let s := (Finset.range (N + 1)).image (fun k ↦ ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) k‖)
      have hs_ne : s.Nonempty := ⟨‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) 0‖,
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), rfl⟩⟩
      refine ⟨min (‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖ / 2) (s.min' hs_ne), ?_, ?_⟩
      · refine lt_min (half_pos (norm_pos_iff.mpr hinf_ne)) ?_
        rw [Finset.lt_min'_iff]
        intro y hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        exact norm_pos_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hnormq k)
      · intro k
        by_cases hk : k ≤ N
        · exact (min_le_right _ _).trans (Finset.min'_le _ _
            (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩))
        · have hdist := hN k (by omega)
          rw [Real.dist_eq, abs_lt] at hdist
          exact (min_le_left _ _).trans (by linarith)
    have hqbin_le : ∀ r k : ℕ, k ≤ r → ‖QAnalogue.qBinom (q : ℂ) r k‖ ≤ 1 / c ^ 2 := by
      intro r k hkr
      rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hnormq hkr, norm_div, norm_mul]
      have hnum : ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) r‖ ≤ 1 := by
        clear hkr
        induction r with
        | zero => simp [TauCeti.qPochhammer_zero]
        | succ m ih =>
          rw [TauCeti.qPochhammer_succ, norm_mul, ← pow_succ' (q : ℂ) m]
          have h1 : 0 ≤ 1 - q ^ (m + 1) :=
            sub_nonneg.mpr (pow_le_one₀ h.q_pos.le h.q_lt_one.le)
          have h2 : 1 - q ^ (m + 1) ≤ 1 := sub_le_self 1 (pow_nonneg h.q_pos.le _)
          have hcast : 1 - (q : ℂ) ^ (m + 1) = ((1 - q ^ (m + 1) : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_of_nonneg h1]
          exact (mul_le_mul ih h2 h1 zero_le_one).trans_eq (one_mul 1)
      calc ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) r‖ /
            (‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) k‖ *
              ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) (r - k)‖)
          ≤ 1 / (c * c) :=
            div_le_div₀ zero_le_one hnum (mul_pos hc_pos hc_pos)
              (mul_le_mul (hc_le k) (hc_le (r - k)) hc_pos.le (norm_nonneg _))
        _ = 1 / c ^ 2 := by rw [sq]
    let g : ℕ → ℝ := fun r ↦ ((r + 1 : ℝ) * (1 / c ^ 3)) * ‖u‖ ^ r
    have hg_sum : Summable g := by
      by_cases hu0 : ‖u‖ = 0
      · rw [← summable_nat_add_iff 1]
        exact summable_of_ne_finset_zero (s := ∅) fun n _ ↦ by simp [g, hu0]
      · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
        obtain ⟨ρ, hρ_gt, hρ_lt1⟩ := exists_between hu1
        refine summable_of_ratio_norm_eventually_le (r := ρ) hρ_lt1 ?_
        rw [Filter.eventually_atTop]
        obtain ⟨M, hM⟩ := exists_nat_gt (‖u‖ / (ρ - ‖u‖))
        refine ⟨M + 1, fun r hr ↦ ?_⟩
        have hg_pos : 0 < g r := by dsimp only [g]; positivity
        rw [Real.norm_of_nonneg (by dsimp only [g]; positivity), Real.norm_of_nonneg hg_pos.le]
        dsimp only [g]
        rw [Nat.cast_succ]
        have hlin : (r + 1 + 1 : ℝ) * ‖u‖ ≤ ρ * (r + 1 : ℝ) := by
          have hr1 : (0 : ℝ) < (r + 1 : ℝ) := by positivity
          have h1 : ‖u‖ / (ρ - ‖u‖) < (r : ℝ) :=
            lt_of_lt_of_le hM (by exact_mod_cast (by omega : M ≤ r))
          have h2 : ‖u‖ < (r : ℝ) * (ρ - ‖u‖) := (div_lt_iff₀ (sub_pos.mpr hρ_gt)).mp h1
          nlinarith
        calc (r + 1 + 1 : ℝ) * (1 / c ^ 3) * ‖u‖ ^ (r + 1)
            = ((r + 1 + 1 : ℝ) * ‖u‖) * ((1 / c ^ 3) * ‖u‖ ^ r) := by rw [pow_succ]; ring
          _ ≤ (ρ * (r + 1 : ℝ)) * ((1 / c ^ 3) * ‖u‖ ^ r) :=
              mul_le_mul_of_nonneg_right hlin (by positivity)
          _ = _ := by ring
    refine Summable.of_nonneg_of_le (fun r ↦ by dsimp only [boundOf]; positivity)
      (fun r ↦ ?_) hg_sum
    dsimp only [boundOf, g]
    have hsum_le : (∑ k ∈ Finset.range (r + 1), ‖QAnalogue.qBinom (q : ℂ) r k‖) ≤
        (r + 1 : ℝ) * (1 / c ^ 2) := by
      calc (∑ k ∈ Finset.range (r + 1), ‖QAnalogue.qBinom (q : ℂ) r k‖)
          ≤ ∑ _ ∈ Finset.range (r + 1), (1 / c ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ hqbin_le r k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        _ = (r + 1 : ℝ) * (1 / c ^ 2) := by simp
    calc (‖u‖ ^ r / ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) r‖) *
          ∑ k ∈ Finset.range (r + 1), ‖QAnalogue.qBinom (q : ℂ) r k‖
        ≤ (‖u‖ ^ r / c) * ((r + 1 : ℝ) * (1 / c ^ 2)) :=
          mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) r) hc_pos (hc_le r))
            hsum_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = ((r + 1 : ℝ) * (1 / c ^ 3)) * ‖u‖ ^ r := by ring
  let termA : ℕ → ℝ → ℂ := fun r θ ↦
    (a ^ r / TauCeti.qPochhammer (q : ℂ) (q : ℂ) r) *
      (Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I) *
        rogersSzegoR r (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))
  let termB : ℕ → ℝ → ℂ := fun s θ ↦
    ((-a) ^ s / TauCeti.qPochhammer (q : ℂ) (q : ℂ) s) *
      (Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) *
        rogersSzegoR s (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))
  have hnorm_rogers : ∀ (n : ℕ) (θ : ℝ),
      ‖rogersSzegoR n (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)‖ ≤
        ∑ k ∈ Finset.range (n + 1), ‖QAnalogue.qBinom (q : ℂ) n k‖ := by
    intro n θ
    rw [rogersSzegoR_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow,
      show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
  have htermA_bound : ∀ r : ℕ, ∀ θ : ℝ, ‖termA r θ‖ ≤ boundOf a r := fun r θ ↦ by
    dsimp only [termA, boundOf]
    rw [norm_mul, norm_mul, norm_div, norm_pow,
      show -(r : ℂ) * (θ : ℂ) * Complex.I = ((-r * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_mul_of_nonneg_left (hnorm_rogers r θ) (by positivity)
  have htermB_bound : ∀ s : ℕ, ∀ θ : ℝ, ‖termB s θ‖ ≤ boundOf (-a) s := fun s θ ↦ by
    dsimp only [termB, boundOf]
    rw [norm_mul, norm_mul, norm_div, norm_pow,
      show -(s : ℂ) * (θ : ℂ) * Complex.I = ((-s * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_mul_of_nonneg_left (hnorm_rogers s θ) (by positivity)
  have hprod_sum : Summable fun x : ℕ × ℕ ↦ boundOf a x.1 * boundOf (-a) x.2 :=
    (hsum_bound a ha_norm).mul_of_nonneg (hsum_bound (-a) hneg_a_norm)
      (fun _ ↦ by dsimp only [boundOf]; positivity)
      (fun _ ↦ by dsimp only [boundOf]; positivity)
  have hhasSum_denom : ∀ θ : ℝ,
      HasSum (fun x : ℕ × ℕ ↦ termA x.1 θ * termB x.2 θ)
        ((TauCeti.qPochhammerInf ((α : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) ((q : ℂ) ^ 2) *
          TauCeti.qPochhammerInf ((α : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I))
            ((q : ℂ) ^ 2))⁻¹) := by
    intro θ
    have hs1 : HasSum (fun r ↦ termA r θ)
        ((TauCeti.qPochhammerInf (a * Complex.exp ((θ : ℂ) * Complex.I)) (q : ℂ) *
          TauCeti.qPochhammerInf (a * Complex.exp (-((θ : ℂ) * Complex.I))) (q : ℂ))⁻¹) :=
      hasSum_inv_qPochhammer_pair_trig hnormq ha_norm θ
    have hs2 : HasSum (fun s ↦ termB s θ)
        ((TauCeti.qPochhammerInf (-a * Complex.exp ((θ : ℂ) * Complex.I)) (q : ℂ) *
          TauCeti.qPochhammerInf (-a * Complex.exp (-((θ : ℂ) * Complex.I))) (q : ℂ))⁻¹) :=
      hasSum_inv_qPochhammer_pair_trig hnormq hneg_a_norm θ
    have hnorm_pair : Summable fun x : ℕ × ℕ ↦ (fun r ↦ termA r θ) x.1 * (fun s ↦ termB s θ) x.2 :=
      Summable.of_norm <| hprod_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul (htermA_bound x.1 θ) (htermB_bound x.2 θ)
          (norm_nonneg _) (by dsimp only [boundOf]; positivity)
    have hden_eq :
        (TauCeti.qPochhammerInf (a * Complex.exp ((θ : ℂ) * Complex.I)) (q : ℂ) *
          TauCeti.qPochhammerInf (a * Complex.exp (-((θ : ℂ) * Complex.I))) (q : ℂ))⁻¹ *
        (TauCeti.qPochhammerInf (-a * Complex.exp ((θ : ℂ) * Complex.I)) (q : ℂ) *
          TauCeti.qPochhammerInf (-a * Complex.exp (-((θ : ℂ) * Complex.I))) (q : ℂ))⁻¹ =
        (TauCeti.qPochhammerInf ((α : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) ((q : ℂ) ^ 2) *
          TauCeti.qPochhammerInf ((α : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I))
            ((q : ℂ) ^ 2))⁻¹ := by
      have hp1 : (a * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 =
          (α : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I) := by
        rw [mul_pow, ha2, ← Complex.exp_nat_mul]; congr 2; ring
      have hp2 : (a * Complex.exp (-((θ : ℂ) * Complex.I))) ^ 2 =
          (α : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I) := by
        rw [mul_pow, ha2, ← Complex.exp_nat_mul]; congr 2; ring
      rw [← hp1, ← hp2,
        QCalculus.qPochhammerInf_sq_eq_mul_neg (a * Complex.exp ((θ : ℂ) * Complex.I)) hnormq,
        QCalculus.qPochhammerInf_sq_eq_mul_neg (a * Complex.exp (-((θ : ℂ) * Complex.I))) hnormq,
        neg_mul, neg_mul, ← mul_inv]
      congr 1; ring
    rw [← hden_eq]
    exact hs1.mul hs2 hnorm_pair
  let JTP : ℝ → ℂ := fun θ ↦
    TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
      TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
      TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I)) (q : ℂ)
  let RP : ℝ → ℂ := fun θ ↦
    Complex.exp (-(P : ℂ) * (θ : ℂ) * Complex.I) *
      rogersSzegoR P (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)
  have hJTP_cont : Continuous JTP := by
    dsimp only [JTP]
    exact (continuous_const.mul ((continuous_qPochhammerInf_left hnormq).comp
      (Complex.continuous_exp.comp (by fun_prop)))).mul
      ((continuous_qPochhammerInf_left hnormq).comp (Complex.continuous_exp.comp (by fun_prop)))
  obtain ⟨MJ, hMJ_pos, hMJ_le⟩ :
      ∃ MJ : ℝ, 0 < MJ ∧ ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ‖JTP θ‖ ≤ MJ := by
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hJTP_cont.continuousOn
    exact ⟨max M0 1, zero_lt_one.trans_le (le_max_right _ _),
      fun θ hθ ↦ (hM0 θ hθ).trans (le_max_left _ _)⟩
  let BP : ℝ := ∑ k ∈ Finset.range (P + 1), ‖QAnalogue.qBinom (q : ℂ) P k‖
  have hBP_nn : 0 ≤ BP := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let F : ℕ × ℕ → ℝ → ℂ := fun x θ ↦ JTP θ * (termA x.1 θ * termB x.2 θ) * RP θ
  have hF_cont : ∀ x : ℕ × ℕ, Continuous (F x) := fun x ↦ by
    dsimp only [F, termA, termB, RP]
    simp only [rogersSzegoR_def]
    exact (hJTP_cont.mul (by fun_prop)).mul (by fun_prop)
  have hF_bound : ∀ x : ℕ × ℕ, ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
      ‖F x θ‖ ≤ (MJ * BP) * (boundOf a x.1 * boundOf (-a) x.2) := by
    intro x θ hθ
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    have hθ_icc : θ ∈ Set.Icc (-Real.pi) Real.pi := Set.Ioc_subset_Icc_self hθ
    have hF_norm : ‖F x θ‖ ≤ ‖JTP θ‖ * (‖termA x.1 θ‖ * ‖termB x.2 θ‖) * ‖RP θ‖ := by
      calc ‖JTP θ * (termA x.1 θ * termB x.2 θ) * RP θ‖
          ≤ ‖JTP θ * (termA x.1 θ * termB x.2 θ)‖ * ‖RP θ‖ := norm_mul_le _ _
        _ ≤ (‖JTP θ‖ * ‖termA x.1 θ * termB x.2 θ‖) * ‖RP θ‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖JTP θ‖ * (‖termA x.1 θ‖ * ‖termB x.2 θ‖) * ‖RP θ‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
    have hRP : ‖RP θ‖ ≤ BP := by
      dsimp only [RP]
      rw [norm_mul,
        show -(P : ℂ) * (θ : ℂ) * Complex.I = ((-P * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hnorm_rogers P θ
    calc ‖F x θ‖
        ≤ ‖JTP θ‖ * (‖termA x.1 θ‖ * ‖termB x.2 θ‖) * ‖RP θ‖ := hF_norm
      _ ≤ MJ * (boundOf a x.1 * boundOf (-a) x.2) * BP :=
          mul_le_mul (mul_le_mul (hMJ_le θ hθ_icc)
            (mul_le_mul (htermA_bound x.1 θ) (htermB_bound x.2 θ)
              (norm_nonneg _) (by dsimp only [boundOf]; positivity))
            (by positivity) hMJ_pos.le) hRP (norm_nonneg _) (by positivity)
      _ = (MJ * BP) * (boundOf a x.1 * boundOf (-a) x.2) := by ring
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (fun x (_ : ℝ) ↦ (MJ * BP) * (boundOf a x.1 * boundOf (-a) x.2))
    (fun x ↦ (hF_cont x).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun θ hθ ↦ hF_bound x θ hθ)
    (Filter.Eventually.of_forall fun _ _ ↦ hprod_sum.mul_left (MJ * BP))
    (continuous_const.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
    (Filter.Eventually.of_forall fun θ _ ↦ ((hhasSum_denom θ).mul_left (JTP θ)).mul_right (RP θ))
  have hint_eq :
      (∫ θ in (-Real.pi)..Real.pi,
        trigAskeyWilsonRatio q α θ *
          (Complex.exp (-(P : ℂ) * (θ : ℂ) * Complex.I) *
            rogersSzegoR P (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))) =
      ∑' x : ℕ × ℕ, ∫ θ in (-Real.pi)..Real.pi, F x θ := by
    calc (∫ θ in (-Real.pi)..Real.pi,
          trigAskeyWilsonRatio q α θ *
            (Complex.exp (-(P : ℂ) * (θ : ℂ) * Complex.I) *
              rogersSzegoR P (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)))
        = ∫ t in (-Real.pi)..Real.pi,
            JTP t *
              (TauCeti.qPochhammerInf
                  ((α : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I)) ((q : ℂ) ^ 2) *
                TauCeti.qPochhammerInf
                  ((α : ℂ) * Complex.exp (-2 * (t : ℂ) * Complex.I)) ((q : ℂ) ^ 2))⁻¹ *
              RP t := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [trigAskeyWilsonRatio_def]
          dsimp only [JTP, RP]
          rw [div_eq_mul_inv]
      _ = ∑' x : ℕ × ℕ, ∫ θ in (-Real.pi)..Real.pi, F x θ := hdom.tsum_eq.symm
  rw [hint_eq]
  have hqq_ne : ∀ m : ℕ, TauCeti.qPochhammer (q : ℂ) (q : ℂ) m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hnormq
  let termK : ℕ → ℕ × ℕ → ℂ := fun k x ↦
    if k ≤ x.2 ∧ x.1 = x.2 + P - 2 * k then
      (4 * Real.pi : ℂ) * QAnalogue.qBinom (q : ℂ) P k * a ^ x.1 * (-a) ^ x.2 /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) (x.2 - k)
    else 0
  have hterm_int : ∀ x : ℕ × ℕ,
      (∫ θ in (-Real.pi)..Real.pi, F x θ) = ∑ k ∈ Finset.range (P + 1), termK k x := by
    intro ⟨r, s⟩
    have hlin : ∀ θ : ℝ, F (r, s) θ =
        ∑ k ∈ Finset.range (P + 1),
          ((a ^ r / TauCeti.qPochhammer (q : ℂ) (q : ℂ) r) *
            ((-a) ^ s / TauCeti.qPochhammer (q : ℂ) (q : ℂ) s) *
            (QAnalogue.qBinom (q : ℂ) s k * QAnalogue.qBinom (q : ℂ) P k *
              TauCeti.qPochhammer (q : ℂ) (q : ℂ) k)) *
            (JTP θ *
              (Complex.exp (-((r + (s + P - 2 * k) : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                rogersSzegoR r (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
                rogersSzegoR (s + P - 2 * k) (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))) := by
      intro θ
      dsimp only [F, termA, termB, RP]
      have hgrp :
          JTP θ *
              (a ^ r / TauCeti.qPochhammer (q : ℂ) (q : ℂ) r *
                (Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I) *
                  rogersSzegoR r (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)) *
              ((-a) ^ s / TauCeti.qPochhammer (q : ℂ) (q : ℂ) s *
                (Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) *
                  rogersSzegoR s (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)))) *
              (Complex.exp (-(P : ℂ) * (θ : ℂ) * Complex.I) *
                rogersSzegoR P (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)) =
          ((a ^ r / TauCeti.qPochhammer (q : ℂ) (q : ℂ) r) *
              ((-a) ^ s / TauCeti.qPochhammer (q : ℂ) (q : ℂ) s) * JTP θ *
              Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-(P : ℂ) * (θ : ℂ) * Complex.I) *
              rogersSzegoR r (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)) *
            (rogersSzegoR s (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
              rogersSzegoR P (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)) := by ring
      rw [hgrp, rogersSzegoR_mul_rogersSzegoR s P (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkP : k ≤ P := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hexp_prod :
          Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (-(P : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I)) =
          Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I +
            (-(s : ℂ) * (θ : ℂ) * Complex.I +
              (-(P : ℂ) * (θ : ℂ) * Complex.I + (k : ℂ) * (2 * (θ : ℂ) * Complex.I)))) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; ring
      by_cases hks : k ≤ s
      · have hexp :
            -(r : ℂ) * (θ : ℂ) * Complex.I +
              (-(s : ℂ) * (θ : ℂ) * Complex.I +
                (-(P : ℂ) * (θ : ℂ) * Complex.I + (k : ℂ) * (2 * (θ : ℂ) * Complex.I))) =
            -((r + (s + P - 2 * k) : ℕ) : ℂ) * (θ : ℂ) * Complex.I := by
          have hcast : (((s + P - 2 * k : ℕ) : ℂ)) = (s : ℂ) + (P : ℂ) - 2 * (k : ℂ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [Nat.cast_add, hcast]
          ring
        calc a ^ r / TauCeti.qPochhammer (q : ℂ) (q : ℂ) r *
              ((-a) ^ s / TauCeti.qPochhammer (q : ℂ) (q : ℂ) s) * JTP θ *
              Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-(P : ℂ) * (θ : ℂ) * Complex.I) *
              rogersSzegoR r (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
              (QAnalogue.qBinom (q : ℂ) s k * QAnalogue.qBinom (q : ℂ) P k *
                TauCeti.qPochhammer (q : ℂ) (q : ℂ) k *
                (Complex.exp (2 * (θ : ℂ) * Complex.I)) ^ k *
                rogersSzegoR (s + P - 2 * k) (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))
            = a ^ r / TauCeti.qPochhammer (q : ℂ) (q : ℂ) r *
                ((-a) ^ s / TauCeti.qPochhammer (q : ℂ) (q : ℂ) s) *
                (QAnalogue.qBinom (q : ℂ) s k * QAnalogue.qBinom (q : ℂ) P k *
                  TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) *
                (JTP θ *
                  ((Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I) *
                    Complex.exp (-(s : ℂ) * (θ : ℂ) * Complex.I) *
                    Complex.exp (-(P : ℂ) * (θ : ℂ) * Complex.I) *
                    Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I))) *
                    rogersSzegoR r (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
                    rogersSzegoR (s + P - 2 * k)
                      (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))) := by
              rw [← Complex.exp_nat_mul]; ring
          _ = _ := by rw [hexp_prod, hexp]
      · push Not at hks
        simp [QAnalogue.qBinom_eq_zero_of_lt (q : ℂ) hks]
    simp_rw [hlin]
    rw [integral_finset_sum_continuous (Finset.range (P + 1))
      (fun k θ ↦
        a ^ r / TauCeti.qPochhammer (q : ℂ) (q : ℂ) r *
          ((-a) ^ s / TauCeti.qPochhammer (q : ℂ) (q : ℂ) s) *
          (QAnalogue.qBinom (q : ℂ) s k * QAnalogue.qBinom (q : ℂ) P k *
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) *
          (JTP θ *
            (Complex.exp (-((r + (s + P - 2 * k) : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
              rogersSzegoR r (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
              rogersSzegoR (s + P - 2 * k) (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))))
      (fun k _ ↦
        (hJTP_cont.mul (by simp only [rogersSzegoR_def]; fun_prop)).const_mul _)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkP : k ≤ P := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul]
    dsimp only [JTP, termK]
    rw [integral_jtp_mul_rogersSzego_trig hq0 hnormq r (s + P - 2 * k)]
    by_cases hks : k ≤ s
    · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hnormq hks]
      by_cases hr : r = s + P - 2 * k
      · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hr)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨hks, hr⟩)), hr]
        have h1 := hqq_ne (s + P - 2 * k)
        have h2 := hqq_ne s
        have h3 := hqq_ne k
        have h4 := hqq_ne (s - k)
        field_simp [h1, h2, h3, h4]
        ring
      · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hr hp)),
          ite_eq_right_iff.mpr (fun hcond ↦ False.elim (hr hcond.2)), mul_zero]
    · push Not at hks
      simp [QAnalogue.qBinom_eq_zero_of_lt (q : ℂ) hks, show ¬(k ≤ s ∧ r = s + P - 2 * k) by omega]
  simp_rw [hterm_int]
  have hsum_termK : ∀ k ∈ Finset.range (P + 1), Summable (termK k) := by
    intro k hk
    have hkP : k ≤ P := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have h_inj : Function.Injective (fun m : ℕ ↦ (m + P - k, m + k)) := by
      intro m₁ m₂ heq
      have := (Prod.mk.inj heq).2
      omega
    rw [← h_inj.summable_iff (fun ⟨r, s⟩ hnot ↦ by
      dsimp only [termK]
      rw [ite_eq_right_iff.mpr]
      rintro ⟨hks, hr⟩
      exact False.elim (hnot ⟨s - k, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩))]
    have h1m : ‖-(α : ℂ)‖ < 1 := by
      rw [norm_neg, Complex.norm_real]; exact h.norm_alpha_lt_one
    refine (((QCalculus.hasSum_inv_qPochhammer_mul_pow hnormq h1m).summable.norm).mul_left
      (4 * Real.pi * ‖QAnalogue.qBinom (q : ℂ) P k‖ * ‖a‖ ^ P)).of_norm_bounded fun m ↦ ?_
    dsimp only [termK, Function.comp_apply]
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨by omega, by omega⟩)),
      norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_pow, norm_pow, norm_neg]
    have ha_pow : ‖a‖ ^ (m + P - k) * ‖a‖ ^ (m + k) = ‖a‖ ^ P * ‖-(α : ℂ)‖ ^ m := by
      have ha2n : ‖a‖ ^ 2 = ‖-(α : ℂ)‖ := by rw [← norm_pow, ha2, norm_neg]
      rw [← pow_add, show m + P - k + (m + k) = P + 2 * m by omega, pow_add, pow_mul, ha2n]
    rw [mul_assoc _ (‖a‖ ^ (m + P - k)) (‖a‖ ^ (m + k)), ha_pow]
    calc 4 * Real.pi * ‖QAnalogue.qBinom (q : ℂ) P k‖ * (‖a‖ ^ P * ‖-(α : ℂ)‖ ^ m) /
          ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) (m + k - k)‖
        = (4 * Real.pi * ‖QAnalogue.qBinom (q : ℂ) P k‖ * ‖a‖ ^ P) *
            (‖-(α : ℂ)‖ ^ m / ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) m‖) := by
          rw [Nat.add_sub_cancel]; ring
      _ ≤ _ := le_of_eq (by rw [norm_div, norm_pow])
  rw [Summable.tsum_finsetSum hsum_termK, Finset.mul_sum]
  have hsum_k_eval : ∀ k ∈ Finset.range (P + 1),
      (∑' x : ℕ × ℕ, termK k x) =
        (4 * Real.pi : ℂ) * (-1 : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) P k * a ^ P *
          (TauCeti.qPochhammerInf (-(α : ℂ)) (q : ℂ))⁻¹ := by
    intro k hk
    have hkP : k ≤ P := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have h_inj : Function.Injective (fun m : ℕ ↦ (m + P - k, m + k)) := by
      intro m₁ m₂ heq
      have := (Prod.mk.inj heq).2
      omega
    have h_supp : Function.support (termK k) ⊆ Set.range (fun m : ℕ ↦ (m + P - k, m + k)) := by
      rintro ⟨r, s⟩ hx
      by_contra hnot
      apply hx
      dsimp only [termK]
      rw [ite_eq_right_iff.mpr]
      rintro ⟨hks, hr⟩
      exact False.elim (hnot ⟨s - k, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩)
    rw [← h_inj.tsum_eq h_supp]
    have hterm_m : ∀ m : ℕ, termK k (m + P - k, m + k) =
        ((4 * Real.pi : ℂ) * (-1 : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) P k * a ^ P) *
          ((-(α : ℂ)) ^ m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m) := by
      intro m
      dsimp only [termK]
      have ha_prod : a ^ (m + P - k) * (-a) ^ (m + k) =
          a ^ P * (α : ℂ) ^ m * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ k) := by
        calc a ^ (m + P - k) * (-a) ^ (m + k)
            = (a ^ (m + P - k) * a ^ (m + k)) * (-1 : ℂ) ^ (m + k) := by
              rw [neg_pow a (m + k)]; ring
          _ = a ^ (P + 2 * m) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ k) := by
              rw [← pow_add, show m + P - k + (m + k) = P + 2 * m by omega, pow_add (-1 : ℂ) m k]
          _ = a ^ P * (α : ℂ) ^ m * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ k) := by
              rw [pow_add a P (2 * m), pow_mul a 2 m, ha2]
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨by omega, by omega⟩)),
        Nat.add_sub_cancel, mul_assoc _ (a ^ (m + P - k)) ((-a) ^ (m + k)), ha_prod]
      have hneg1 : (-1 : ℂ) ^ m * (α : ℂ) ^ m = (-(α : ℂ)) ^ m := by
        rw [← mul_pow]; congr 1; ring
      calc (4 * Real.pi : ℂ) * QAnalogue.qBinom (q : ℂ) P k *
            (a ^ P * (α : ℂ) ^ m * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ k)) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) m
          = ((4 * Real.pi : ℂ) * (-1 : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) P k * a ^ P) *
              (((-1 : ℂ) ^ m * (α : ℂ) ^ m) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m) := by ring
        _ = _ := by rw [hneg1]
    simp_rw [hterm_m, tsum_mul_left]
    have h1m : ‖-(α : ℂ)‖ < 1 := by
      rw [norm_neg, Complex.norm_real]; exact h.norm_alpha_lt_one
    rw [(QCalculus.hasSum_inv_qPochhammer_mul_pow hnormq h1m).tsum_eq, one_div]
  have hcomb_k :
      (∑ k ∈ Finset.range (P + 1),
        (((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) / (4 * Real.pi)) *
          ∑' x : ℕ × ℕ, termK k x) =
      a ^ P * ∑ k ∈ Finset.range (P + 1), (-1 : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) P k := by
    have hα_ne : TauCeti.qPochhammerInf (-(α : ℂ)) (q : ℂ) ≠ 0 := by
      refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq ?_
      rw [norm_neg, Complex.norm_real]; exact h.norm_alpha_lt_one
    have hcast_α : ((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) =
        TauCeti.qPochhammerInf (-(α : ℂ)) (q : ℂ) := by
      have ht : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (-(α : ℂ)) (q : ℂ) N)
          Filter.atTop (nhds ((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ)) :=
        ((Complex.continuous_ofReal.tendsto _).comp
          (TauCeti.tendsto_qPochhammer h.norm_q_lt_one (-α))).congr fun N ↦ by
          simp [TauCeti.qPochhammer_def]
      exact tendsto_nhds_unique ht (TauCeti.tendsto_qPochhammer hnormq (-(α : ℂ)))
    have h4pi : (4 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hsum_k_eval k hk, hcast_α]
    field_simp [hα_ne, h4pi]
  rw [hcomb_k]
  rcases Nat.even_or_odd P with ⟨M, hM⟩ | ⟨M, hM⟩
  · have hmod : P % 2 = 0 := by omega
    have hdiv : P / 2 = M := by omega
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hmod)), hdiv, show P = 2 * M by omega,
      QCalculus.sum_neg_one_pow_mul_qBinom_even (q : ℂ) M, pow_mul a 2 M, ha2]
  · have hmod : P % 2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hmod hp)), show P = 2 * M + 1 by omega,
      QCalculus.sum_neg_one_pow_mul_qBinom_odd (q : ℂ) M, mul_zero]

/-- Continuity of the $n$-th normalized Al--Salam--Chihara polynomial $\varphi_n^{(q)}$. -/
theorem continuous_polyBasis {q α : ℝ} (n : ℕ) :
    Continuous (polyBasis q α n) := by
  have hmonic : ∀ m : ℕ, Continuous (monicPolyRealization q α · m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | m
      · have h0 : (fun x ↦ monicPolyRealization q α x 0) = fun _ ↦ 1 :=
          funext (monicPolyRealization_zero q α)
        rw [h0]; exact continuous_const
      · have h1 : (fun x ↦ monicPolyRealization q α x 1) = id :=
          funext (monicPolyRealization_one q α)
        rw [h1]; exact continuous_id
      · have h2 : (fun x ↦ monicPolyRealization q α x (m + 2)) =
            fun x ↦ x * monicPolyRealization q α x (m + 1) -
              qAlphaSeq q α (m + 1) * monicPolyRealization q α x m :=
          funext fun x ↦ monicPolyRealization_succ_succ q α x m
        rw [h2]
        exact (continuous_id.mul (ih (m + 1) (by omega))).sub
          (continuous_const.mul (ih m (by omega)))
  have hdef : polyBasis q α n =
      fun x ↦ (Real.sqrt (qAlphaFactorial q α n))⁻¹ * monicPolyRealization q α x n := by
    ext x; exact polyBasis_def q α n x
  rw [hdef]
  exact continuous_const.mul (hmonic n)

private lemma integral_polyBasis_orthogMeasure {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    (∫ x, polyBasis q α n x ∂(orthogMeasure q α)) = if n = 0 then 1 else 0 := by
  apply Complex.ofReal_injective
  rw [integral_orthogMeasure_eq_trig h (continuous_polyBasis n)]
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h.q_pos.le]; exact h.q_lt_one
  have hnormq2 : ‖(q : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnormq two_ne_zero
  have hqq2 : ∀ m : ℕ, TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hnormq2
  have hexp_int :
      (((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) / (4 * Real.pi)) *
        (∫ θ in (-Real.pi)..Real.pi,
          trigAskeyWilsonRatio q α θ * ((polyBasis q α n (xOfTheta q θ) : ℝ) : ℂ)) =
      ((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (n / 2 + 1),
          polyTrigCoeff q α n j *
            (if (n - 2 * j) % 2 = 0 then
              (α : ℂ) ^ ((n - 2 * j) / 2) *
                TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) ((n - 2 * j) / 2)
            else 0) := by
    have hcongr : (∫ θ in (-Real.pi)..Real.pi,
        trigAskeyWilsonRatio q α θ * ((polyBasis q α n (xOfTheta q θ) : ℝ) : ℂ)) =
        ((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (n / 2 + 1),
            polyTrigCoeff q α n j *
              ∫ θ in (-Real.pi)..Real.pi,
                trigAskeyWilsonRatio q α θ *
                  (Complex.exp (-((n - 2 * j : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                    rogersSzegoR (n - 2 * j) (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)) := by
      have hfun : ∀ θ : ℝ,
          trigAskeyWilsonRatio q α θ * ((polyBasis q α n (xOfTheta q θ) : ℝ) : ℂ) =
          ((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (n / 2 + 1),
              polyTrigCoeff q α n j *
                (trigAskeyWilsonRatio q α θ *
                  (Complex.exp (-((n - 2 * j : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                    rogersSzegoR (n - 2 * j) (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))) := by
        intro θ
        rw [polyBasis_xOfTheta_eq_polyTrigExpand h n θ, polyTrigExpand]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hfun]
      rw [intervalIntegral.integral_const_mul,
        integral_finset_sum_continuous (Finset.range (n / 2 + 1))
          (fun j θ ↦
            polyTrigCoeff q α n j *
              (trigAskeyWilsonRatio q α θ *
                (Complex.exp (-((n - 2 * j : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                  rogersSzegoR (n - 2 * j) (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))))
          (fun j _ ↦
            ((continuous_trigAskeyWilsonRatio h).mul
              (by simp only [rogersSzegoR_def]; fun_prop)).const_mul _)]
      refine congrArg
        (((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) * ·)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [intervalIntegral.integral_const_mul]
    rw [hcongr]
    let intJ : ℕ → ℂ := fun j ↦
      ∫ θ in (-Real.pi)..Real.pi,
        trigAskeyWilsonRatio q α θ *
          (Complex.exp (-((n - 2 * j : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
            rogersSzegoR (n - 2 * j) (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ))
    calc (((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) / (4 * Real.pi)) *
          (((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (n / 2 + 1), polyTrigCoeff q α n j * intJ j)
        = ((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) *
            ((((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) / (4 * Real.pi)) *
              ∑ j ∈ Finset.range (n / 2 + 1), polyTrigCoeff q α n j * intJ j) := by ring
      _ = ((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (n / 2 + 1),
              polyTrigCoeff q α n j *
                ((((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) / (4 * Real.pi)) * intJ j) := by
          rw [Finset.mul_sum]
          refine congrArg
            (((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) * ·)
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          ring
      _ = _ := by
          refine congrArg
            (((Real.sqrt (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (-α) q n) : ℝ) : ℂ) * ·)
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          dsimp only [intJ]
          rw [integral_trigAskeyWilsonRatio_mul_rogersSzego h (n - 2 * j)]
  rw [hexp_int]
  rcases n with _ | n
  · simp [polyTrigCoeff]
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ False.elim (Nat.succ_ne_zero n h0))]
    rcases Nat.even_or_odd (n + 1) with ⟨M, hM⟩ | ⟨M, hM⟩
    · have hM_pos : 1 ≤ M := by omega
      have hdiv2 : (n + 1) / 2 = M := by omega
      rw [hdiv2]
      have hsum_even :
          (∑ j ∈ Finset.range (M + 1),
            polyTrigCoeff q α (n + 1) j *
              (if (n + 1 - 2 * j) % 2 = 0 then
                (α : ℂ) ^ ((n + 1 - 2 * j) / 2) *
                  TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) ((n + 1 - 2 * j) / 2)
              else 0)) =
          ((α : ℂ) ^ M / TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) M) *
            TauCeti.qPochhammer (1 : ℂ) ((q : ℂ) ^ 2) M := by
        rw [QCalculus.qPochhammer_eq_sum_qBinom (1 : ℂ) ((q : ℂ) ^ 2) M, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hsub : n + 1 - 2 * j = 2 * (M - j) := by omega
        rw [hsub, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (by omega))),
          Nat.mul_div_cancel_left _ two_pos]
        unfold polyTrigCoeff
        rw [hsub, QCalculus.qPochhammer_two_mul (q : ℂ) (q : ℂ) (M - j),
          QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hnormq2 hjM]
        have hexp_j : (q : ℂ) ^ (j * (j - 1)) = ((q : ℂ) ^ 2) ^ j.choose 2 := by
          rw [← pow_mul]; congr 1
          rw [Nat.choose_two_right]
          exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd).symm
        have hα_pow : (α : ℂ) ^ M = (α : ℂ) ^ j * (α : ℂ) ^ (M - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjM]
        rw [hexp_j, hα_pow, one_pow j, mul_one]
        have h1 := hqq2 j
        have h2 := hqq2 (M - j)
        have h3 := hqq2 M
        have h4 : TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) (M - j) ≠ 0 := by
          rw [TauCeti.qPochhammer_def]
          exact Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
            have := congrArg norm (sub_eq_zero.mp h0)
            rw [norm_mul, norm_pow, norm_pow, norm_one] at this
            have hlt : ‖(q : ℂ)‖ * (‖(q : ℂ)‖ ^ 2) ^ i < 1 := by
              have h1' : (‖(q : ℂ)‖ ^ 2) ^ i ≤ 1 :=
                pow_le_one₀ (by positivity) (by rw [← norm_pow]; exact hnormq2.le)
              nlinarith [norm_nonneg (q : ℂ)]
            exact hlt.ne this.symm
        field_simp [h1, h2, h3, h4]
      have hpoch_one : TauCeti.qPochhammer (1 : ℂ) ((q : ℂ) ^ 2) M = 0 := by
        obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
        clear hsum_even hM hM_pos hdiv2
        induction K with
        | zero => simp [TauCeti.qPochhammer_one]
        | succ K ih =>
          rw [TauCeti.qPochhammer_succ, ih, zero_mul]
      rw [hsum_even, hpoch_one, mul_zero, mul_zero]
      simp
    · have hzero : ∀ j ∈ Finset.range ((n + 1) / 2 + 1),
          polyTrigCoeff q α (n + 1) j *
            (if (n + 1 - 2 * j) % 2 = 0 then
              (α : ℂ) ^ ((n + 1 - 2 * j) / 2) *
                TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) ((n + 1 - 2 * j) / 2)
            else 0) = 0 := by
        intro j hj
        have hj' : j ≤ (n + 1) / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [ite_eq_right_iff.mpr (fun hmod ↦ False.elim (by omega)), mul_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero]
      simp

/-- **Orthonormality of the Al--Salam--Chihara polynomial basis (Eq. (263))**:
for $0 < q < 1$ and $-1 < \alpha < q$,
$$\int_{\mathcal{I}_q} \varphi_m^{(q)}(x)\,\varphi_n^{(q)}(x)\,\omega_{q,\alpha}(x)\,dx =
\delta_{m,n}.$$ -/
theorem integral_polyBasis_mul_orthogWeight {q α : ℝ} (h : IsValidParam q α) (m n : ℕ) :
    (∫ x in orthogInterval q, polyBasis q α m x * polyBasis q α n x * orthogWeight q α x) =
      if m = n then 1 else 0 := by
  have hwnn : ∀ᵐ x ∂(volume.restrict (orthogInterval q)), 0 ≤ orthogWeight q α x := by
    rw [orthogInterval_def, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx ↦ (orthogWeight_pos h hx).le
  have hwm : AEMeasurable (orthogWeight q α) (volume.restrict (orthogInterval q)) :=
    (integrableOn_orthogWeight h).aemeasurable
  have hsupp_ae : ∀ᵐ x ∂(orthogMeasure q α), x ∈ orthogInterval q := by
    have hcompl : {a : ℝ | a ∉ orthogInterval q} = (orthogInterval q)ᶜ := rfl
    rw [ae_iff, hcompl, orthogMeasure_def, orthogInterval_def,
      withDensity_apply _ measurableSet_Ioo.compl]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply measurableSet_Ioo.compl]
    simp
  have hbridge : ∀ k l : ℕ,
      (∫ x in orthogInterval q, polyBasis q α k x * polyBasis q α l x * orthogWeight q α x) =
        ∫ x, polyBasis q α k x * polyBasis q α l x ∂(orthogMeasure q α) := by
    intro k l
    rw [orthogMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hwm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hwnn] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
    ring
  rw [hbridge]
  have h1_pos : 0 < Real.sqrt (qAlphaSeq q α 1) :=
    Real.sqrt_pos.mpr (qAlphaSeq_pos h 1)
  have hphi0 : ∀ x : ℝ, polyBasis q α 0 x = 1 := by
    intro x
    rw [polyBasis_def, monicPolyRealization_zero, qAlphaFactorial_zero, Real.sqrt_one, inv_one,
      mul_one]
  have hx_eq_phi1 : ∀ x : ℝ, x = Real.sqrt (qAlphaSeq q α 1) * polyBasis q α 1 x := by
    intro x
    rw [polyBasis_def, monicPolyRealization_one, qAlphaFactorial_succ, qAlphaFactorial_zero,
      one_mul]
    field_simp [h1_pos.ne']
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    rcases m with _ | _ | m
    · have h0 : ∀ x : ℝ, polyBasis q α 0 x * polyBasis q α n x = polyBasis q α n x := by
        intro x; rw [hphi0, one_mul]
      simp_rw [h0]
      rw [integral_polyBasis_orthogMeasure h n]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hn h0)),
          ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hn h0.symm))]
    · rcases n with _ | k
      · have hsym : (∫ x, polyBasis q α 1 x * polyBasis q α 0 x ∂(orthogMeasure q α)) =
            ∫ x, polyBasis q α 0 x * polyBasis q α 1 x ∂(orthogMeasure q α) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
        have h0 : ∀ x : ℝ, polyBasis q α 0 x * polyBasis q α 1 x = polyBasis q α 1 x := by
          intro x; rw [hphi0, one_mul]
        rw [hsym]
        simp_rw [h0]
        rw [integral_polyBasis_orthogMeasure h 1]
      · have hk_pos : 0 < Real.sqrt (qAlphaSeq q α (k + 1)) :=
          Real.sqrt_pos.mpr (qAlphaSeq_pos h (k + 1))
        have hk2_pos : 0 < Real.sqrt (qAlphaSeq q α (k + 2)) :=
          Real.sqrt_pos.mpr (qAlphaSeq_pos h (k + 2))
        have hprod1 : ∀ x : ℝ, polyBasis q α 1 x * polyBasis q α (k + 1) x =
            (Real.sqrt (qAlphaSeq q α (k + 1)) / Real.sqrt (qAlphaSeq q α 1)) *
              polyBasis q α k x +
            (Real.sqrt (qAlphaSeq q α (k + 2)) / Real.sqrt (qAlphaSeq q α 1)) *
              polyBasis q α (k + 2) x := by
          intro x
          have hrec := polyBasis_three_term_recurrence h k x
          have hmul : (Real.sqrt (qAlphaSeq q α 1) * polyBasis q α 1 x) * polyBasis q α (k + 1) x =
              Real.sqrt (qAlphaSeq q α (k + 1)) * polyBasis q α k x +
                Real.sqrt (qAlphaSeq q α (k + 2)) * polyBasis q α (k + 2) x := by
            rw [← hx_eq_phi1 x]; exact hrec
          field_simp [h1_pos.ne']
          linarith
        have := isFiniteMeasure_orthogMeasure h
        have hint_poly : ∀ l : ℕ, Integrable (polyBasis q α l) (orthogMeasure q α) := by
          intro l
          obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (continuous_polyBasis l).continuousOn
          refine Integrable.of_bound (continuous_polyBasis l).aestronglyMeasurable B ?_
          filter_upwards [hsupp_ae] with x hx
          exact hB x (Set.Ioo_subset_Icc_self hx)
        simp_rw [hprod1]
        rw [integral_add ((hint_poly k).const_mul _) ((hint_poly (k + 2)).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_polyBasis_orthogMeasure h k, integral_polyBasis_orthogMeasure h (k + 2),
          ite_eq_right_iff.mpr (fun h0 ↦ False.elim (Nat.succ_ne_zero (k + 1) h0)),
          mul_zero, add_zero]
        by_cases hk0 : k = 0
        · subst hk0; simp [h1_pos.ne']
        · rw [ite_eq_right_iff.mpr (fun h0 ↦ False.elim (by omega)),
            ite_eq_right_iff.mpr (fun h0 ↦ False.elim (by omega)), mul_zero]
    · have hm2_pos : 0 < Real.sqrt (qAlphaSeq q α (m + 2)) :=
        Real.sqrt_pos.mpr (qAlphaSeq_pos h (m + 2))
      have := isFiniteMeasure_orthogMeasure h
      have hint_prod : ∀ a b : ℕ,
          Integrable (fun x ↦ polyBasis q α a x * polyBasis q α b x) (orthogMeasure q α) := by
        intro a b
        obtain ⟨Ba, hBa⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (continuous_polyBasis a).continuousOn
        obtain ⟨Bb, hBb⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (continuous_polyBasis b).continuousOn
        refine Integrable.of_bound
          ((continuous_polyBasis a).mul (continuous_polyBasis b)).aestronglyMeasurable
          (Ba * Bb) ?_
        filter_upwards [hsupp_ae] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBa x (Set.Ioo_subset_Icc_self hx))
          (hBb x (Set.Ioo_subset_Icc_self hx)) (abs_nonneg _)
          ((abs_nonneg _).trans (hBa x (Set.Ioo_subset_Icc_self hx)))
      have hstep_m : ∀ x : ℝ, polyBasis q α (m + 2) x =
          (Real.sqrt (qAlphaSeq q α (m + 2)))⁻¹ *
            (x * polyBasis q α (m + 1) x -
              Real.sqrt (qAlphaSeq q α (m + 1)) * polyBasis q α m x) := by
        intro x
        have hrec := polyBasis_three_term_recurrence h m x
        field_simp [hm2_pos.ne']
        linarith
      rcases n with _ | k
      · have hprod0 : ∀ x : ℝ, polyBasis q α (m + 2) x * polyBasis q α 0 x =
            (Real.sqrt (qAlphaSeq q α (m + 2)))⁻¹ *
              (Real.sqrt (qAlphaSeq q α 1) * (polyBasis q α (m + 1) x * polyBasis q α 1 x) -
                Real.sqrt (qAlphaSeq q α (m + 1)) * (polyBasis q α m x * polyBasis q α 0 x)) := by
          intro x
          have hx1 : x * polyBasis q α (m + 1) x =
              Real.sqrt (qAlphaSeq q α 1) * (polyBasis q α (m + 1) x * polyBasis q α 1 x) := by
            calc x * polyBasis q α (m + 1) x
                = (Real.sqrt (qAlphaSeq q α 1) * polyBasis q α 1 x) * polyBasis q α (m + 1) x := by
                  rw [← hx_eq_phi1 x]
              _ = _ := by ring
          rw [hstep_m x, hphi0 x, mul_one, hx1, mul_one]
        simp_rw [hprod0]
        rw [integral_const_mul,
          integral_sub ((hint_prod (m + 1) 1).const_mul _) ((hint_prod m 0).const_mul _),
          integral_const_mul, integral_const_mul,
          ih (m + 1) (Nat.lt_succ_self (m + 1)) 1,
          ih m ((Nat.lt_succ_self m).trans (Nat.lt_succ_self (m + 1))) 0]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [ite_eq_right_iff.mpr (fun h0 ↦ False.elim (by omega)),
            ite_eq_right_iff.mpr (fun h0 ↦ False.elim (by omega)),
            ite_eq_right_iff.mpr (fun h0 ↦ False.elim (by omega))]
          ring
      · have hprod_k : ∀ x : ℝ, polyBasis q α (m + 2) x * polyBasis q α (k + 1) x =
            (Real.sqrt (qAlphaSeq q α (m + 2)))⁻¹ *
              (Real.sqrt (qAlphaSeq q α (k + 1)) * (polyBasis q α (m + 1) x * polyBasis q α k x) +
                Real.sqrt (qAlphaSeq q α (k + 2)) *
                  (polyBasis q α (m + 1) x * polyBasis q α (k + 2) x) -
                Real.sqrt (qAlphaSeq q α (m + 1)) *
                  (polyBasis q α m x * polyBasis q α (k + 1) x)) := by
          intro x
          have hrec_k := polyBasis_three_term_recurrence h k x
          rw [hstep_m x, mul_assoc]
          congr 1
          calc (x * polyBasis q α (m + 1) x -
                  Real.sqrt (qAlphaSeq q α (m + 1)) * polyBasis q α m x) *
                polyBasis q α (k + 1) x
              = polyBasis q α (m + 1) x * (x * polyBasis q α (k + 1) x) -
                  Real.sqrt (qAlphaSeq q α (m + 1)) *
                    (polyBasis q α m x * polyBasis q α (k + 1) x) := by ring
            _ = polyBasis q α (m + 1) x *
                  (Real.sqrt (qAlphaSeq q α (k + 1)) * polyBasis q α k x +
                    Real.sqrt (qAlphaSeq q α (k + 2)) * polyBasis q α (k + 2) x) -
                  Real.sqrt (qAlphaSeq q α (m + 1)) *
                    (polyBasis q α m x * polyBasis q α (k + 1) x) := by rw [hrec_k]
            _ = _ := by ring
        simp_rw [hprod_k]
        have hint_sum : Integrable
            (fun x ↦
              Real.sqrt (qAlphaSeq q α (k + 1)) * (polyBasis q α (m + 1) x * polyBasis q α k x) +
              Real.sqrt (qAlphaSeq q α (k + 2)) *
                (polyBasis q α (m + 1) x * polyBasis q α (k + 2) x))
            (orthogMeasure q α) :=
          ((hint_prod (m + 1) k).const_mul _).add ((hint_prod (m + 1) (k + 2)).const_mul _)
        rw [integral_const_mul,
          integral_sub hint_sum ((hint_prod m (k + 1)).const_mul _),
          integral_add ((hint_prod (m + 1) k).const_mul _)
            ((hint_prod (m + 1) (k + 2)).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul,
          ih (m + 1) (Nat.lt_succ_self (m + 1)) k,
          ih (m + 1) (Nat.lt_succ_self (m + 1)) (k + 2),
          ih m ((Nat.lt_succ_self m).trans (Nat.lt_succ_self (m + 1))) (k + 1)]
        by_cases hmk : m + 2 = k + 1
        · have hk1 : k = m + 1 := by omega
          subst hk1
          rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn rfl)),
            ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn rfl)),
            ite_eq_right_iff.mpr (fun h0 ↦ by omega),
            ite_eq_right_iff.mpr (fun h0 ↦ by omega)]
          field_simp [hm2_pos.ne']
          ring
        · rw [ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hmk h0))]
          by_cases hmk2 : m = k + 1
          · subst hmk2
            rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega),
              ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn rfl)),
              ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn rfl))]
            ring
          · rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega),
              ite_eq_right_iff.mpr (fun h0 ↦ by omega),
              ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hmk2 h0))]
            ring

/-- Measure-integral version of `integral_polyBasis_mul_orthogWeight` with respect to
`orthogMeasure q α`. -/
theorem integral_polyBasis_mul_orthogMeasure {q α : ℝ} (h : IsValidParam q α) (m n : ℕ) :
    (∫ x, polyBasis q α m x * polyBasis q α n x ∂(orthogMeasure q α)) =
      if m = n then 1 else 0 := by
  have hwnn : ∀ᵐ x ∂(volume.restrict (orthogInterval q)), 0 ≤ orthogWeight q α x := by
    rw [orthogInterval_def, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx ↦ (orthogWeight_pos h hx).le
  have hwm : AEMeasurable (orthogWeight q α) (volume.restrict (orthogInterval q)) :=
    (integrableOn_orthogWeight h).aemeasurable
  rw [orthogMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hwm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_polyBasis_mul_orthogWeight h m n]
  refine integral_congr_ae ?_
  filter_upwards [hwnn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  ring

end OrthogonalityProof

end Papers.arxiv_2212_13601
