module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, and Iryna Tarasenko,
"An extremal problem for odd univalent polynomials", arXiv:2208.02054v1 (2022-08-03),
https://arxiv.org/abs/2208.02054v1.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Analysis.Fourier.FejerQuadrature
import PaperLib.Analysis.Fourier.FejerSzaszBound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Positivity

/-!
# Alternating-Tail Coefficients and Odd Cosine Polynomial Lower Bounds

This module formalizes the alternating-tail coefficient transform, odd-to-even cosine
factorization, and Fejér--Egerváry--Szász lower bound reduction from Section 2 of Dmitrishin,
Gray, Stokolos, and Tarasenko (`arXiv:2208.02054v1`, `2022-08-03`):

1. **Alternating tail coefficients**:
   `Papers.arxiv_2208_02054.alternatingTailCoeff`,
   `Papers.arxiv_2208_02054.alternatingTailCoeff_def`,
   `Papers.arxiv_2208_02054.alternatingTailCoeff_of_le`,
   `Papers.arxiv_2208_02054.alternatingTailCoeff_add_succ`, and
   `Papers.arxiv_2208_02054.alternatingTailCoeff_zero`.
2. **Odd cosine factorization and lower bound**:
   `Papers.arxiv_2208_02054.oddCosineSum_eq_cos_mul_evenCosineSum` and
   `Papers.arxiv_2208_02054.oddCosineSum_alternatingTail_lower_bound`.

## Main declarations

* `Papers.arxiv_2208_02054.alternatingTailCoeff`,
  `Papers.arxiv_2208_02054.alternatingTailCoeff_def`,
  `Papers.arxiv_2208_02054.alternatingTailCoeff_of_le`,
  `Papers.arxiv_2208_02054.alternatingTailCoeff_add_succ`,
  `Papers.arxiv_2208_02054.alternatingTailCoeff_zero`.
* `Papers.arxiv_2208_02054.oddCosineSum_eq_cos_mul_evenCosineSum`,
  `Papers.arxiv_2208_02054.oddCosineSum_alternatingTail_lower_bound`.

## Source correspondence

In `Brandt-CMFT_UPDATED.tex` (`arXiv:2208.02054v1`):

* Eq. (6), Eq. (7): `Papers.arxiv_2208_02054.alternatingTailCoeff`,
  `Papers.arxiv_2208_02054.alternatingTailCoeff_def`,
  `Papers.arxiv_2208_02054.alternatingTailCoeff_of_le`,
  `Papers.arxiv_2208_02054.alternatingTailCoeff_add_succ`,
  `Papers.arxiv_2208_02054.alternatingTailCoeff_zero`.
* Eq. (5) and Section 2 lower-bound reduction:
  `Papers.arxiv_2208_02054.oddCosineSum_eq_cos_mul_evenCosineSum`,
  `Papers.arxiv_2208_02054.oddCosineSum_alternatingTail_lower_bound`.
-/

public section

namespace Papers.arxiv_2208_02054

open Finset

/-- The alternating tail coefficient `γ_s = ∑_{j=s}^{N-1} (-1)^{j-s} a_j`. -/
def alternatingTailCoeff (N : ℕ) (a : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico s N, (-1 : ℝ) ^ (j - s) * a j

/-- Definitional formula for `Papers.arxiv_2208_02054.alternatingTailCoeff`. -/
theorem alternatingTailCoeff_def (N : ℕ) (a : ℕ → ℝ) (s : ℕ) :
    alternatingTailCoeff N a s = ∑ j ∈ Finset.Ico s N, (-1 : ℝ) ^ (j - s) * a j := by
  rfl

/-- Vanishing of `Papers.arxiv_2208_02054.alternatingTailCoeff N a s` when `N ≤ s`. -/
@[simp]
theorem alternatingTailCoeff_of_le {N : ℕ} (a : ℕ → ℝ) {s : ℕ} (hs : N ≤ s) :
    alternatingTailCoeff N a s = 0 := by
  rw [alternatingTailCoeff_def, Finset.Ico_eq_empty_of_le hs, Finset.sum_empty]

/-- Recurrence `γ_s + γ_{s+1} = a_s` for `s < N`. -/
theorem alternatingTailCoeff_add_succ {N : ℕ} (a : ℕ → ℝ) {s : ℕ} (hs : s < N) :
    alternatingTailCoeff N a s + alternatingTailCoeff N a (s + 1) = a s := by
  rw [alternatingTailCoeff_def, alternatingTailCoeff_def]
  have hsplit : Finset.Ico s N = insert s (Finset.Ico (s + 1) N) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul]
  have hneg : ∀ j ∈ Finset.Ico (s + 1) N,
      (-1 : ℝ) ^ (j - s) * a j = -((-1 : ℝ) ^ (j - (s + 1)) * a j) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hexp : j - s = (j - (s + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  ring

/-- Formula for `Papers.arxiv_2208_02054.alternatingTailCoeff N a 0`. -/
theorem alternatingTailCoeff_zero (N : ℕ) (a : ℕ → ℝ) :
    alternatingTailCoeff N a 0 = ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j := by
  rw [alternatingTailCoeff_def, Nat.Ico_zero_eq_range]
  simp

/-- Factorization of an odd cosine polynomial `∑_{j<N} a_j cos((2j+1)t)` as `cos t` times an
even cosine polynomial in the alternating tail coefficients `γ_k`. -/
theorem oddCosineSum_eq_cos_mul_evenCosineSum {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) (t : ℝ) :
    ∑ j ∈ Finset.range N, a j * Real.cos ((2 * (j : ℝ) + 1) * t) =
      Real.cos t * (alternatingTailCoeff N a 0 +
        2 * ∑ k ∈ Finset.Icc 1 (N - 1),
          alternatingTailCoeff N a k * Real.cos (2 * (k : ℝ) * t)) := by
  have ha : ∀ j ∈ Finset.range N, a j =
      alternatingTailCoeff N a j + alternatingTailCoeff N a (j + 1) := fun j hj ↦
    (alternatingTailCoeff_add_succ a (Finset.mem_range.mp hj)).symm
  have hsum1 : ∑ j ∈ Finset.range N,
      alternatingTailCoeff N a j * Real.cos ((2 * (j : ℝ) + 1) * t) =
      alternatingTailCoeff N a 0 * Real.cos t +
        ∑ k ∈ Finset.Icc 1 (N - 1),
          alternatingTailCoeff N a k * Real.cos ((2 * (k : ℝ) + 1) * t) := by
    have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  have hsum2 : ∑ j ∈ Finset.range N,
      alternatingTailCoeff N a (j + 1) * Real.cos ((2 * (j : ℝ) + 1) * t) =
      ∑ k ∈ Finset.Icc 1 (N - 1),
        alternatingTailCoeff N a k * Real.cos ((2 * (k : ℝ) - 1) * t) := by
    have hshift :
        ∑ j ∈ Finset.range N,
          alternatingTailCoeff N a (j + 1) * Real.cos ((2 * (j : ℝ) + 1) * t) =
        ∑ k ∈ Finset.Icc 1 N,
          alternatingTailCoeff N a k * Real.cos ((2 * (k : ℝ) - 1) * t) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j1 _ j2 _ h
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        push_cast
        ring_nf
    rw [hshift]
    have hsplit : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp; omega), alternatingTailCoeff_of_le a le_rfl,
      zero_mul, zero_add]
  calc
    ∑ j ∈ Finset.range N, a j * Real.cos ((2 * (j : ℝ) + 1) * t)
      = ∑ j ∈ Finset.range N,
          (alternatingTailCoeff N a j + alternatingTailCoeff N a (j + 1)) *
            Real.cos ((2 * (j : ℝ) + 1) * t) := Finset.sum_congr rfl fun j hj ↦ by rw [ha j hj]
    _ = (∑ j ∈ Finset.range N, alternatingTailCoeff N a j * Real.cos ((2 * (j : ℝ) + 1) * t)) +
          ∑ j ∈ Finset.range N,
            alternatingTailCoeff N a (j + 1) * Real.cos ((2 * (j : ℝ) + 1) * t) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
    _ = alternatingTailCoeff N a 0 * Real.cos t +
          ∑ k ∈ Finset.Icc 1 (N - 1),
            alternatingTailCoeff N a k *
              (Real.cos ((2 * (k : ℝ) + 1) * t) + Real.cos ((2 * (k : ℝ) - 1) * t)) := by
        rw [hsum1, hsum2, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = Real.cos t * (alternatingTailCoeff N a 0 +
          2 * ∑ k ∈ Finset.Icc 1 (N - 1),
            alternatingTailCoeff N a k * Real.cos (2 * (k : ℝ) * t)) := by
        have hcos : ∀ k ∈ Finset.Icc 1 (N - 1),
            alternatingTailCoeff N a k *
              (Real.cos ((2 * (k : ℝ) + 1) * t) + Real.cos ((2 * (k : ℝ) - 1) * t)) =
              2 * Real.cos t * (alternatingTailCoeff N a k * Real.cos (2 * (k : ℝ) * t)) := by
          intro k _
          rw [Real.cos_add_cos]
          have h1 : (((2 * (k : ℝ) + 1) * t + (2 * (k : ℝ) - 1) * t) / 2) =
              2 * (k : ℝ) * t := by ring
          have h2 : (((2 * (k : ℝ) + 1) * t - (2 * (k : ℝ) - 1) * t) / 2) = t := by ring
          rw [h1, h2]
          ring
        rw [Finset.sum_congr rfl hcos, ← Finset.mul_sum]
        ring

/-- Positivity of the normalized even cosine polynomial and lower bound on `γ_0` for a
nonnegative odd cosine polynomial on `[0, π / 2]`. -/
theorem oddCosineSum_alternatingTail_lower_bound {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ)
    (ha0 : a 0 = 1)
    (hpos : ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      0 ≤ ∑ j ∈ Finset.range N, a j * Real.cos ((2 * (j : ℝ) + 1) * t)) :
    0 < alternatingTailCoeff N a 0 ∧
      (∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 (N - 1),
        (alternatingTailCoeff N a k / alternatingTailCoeff N a 0) * Real.cos ((k : ℝ) * θ)) ∧
      1 / (2 * Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ≤ alternatingTailCoeff N a 0 := by
  let γ : ℕ → ℝ := alternatingTailCoeff N a
  let Q : ℝ → ℝ := fun θ ↦ γ 0 + 2 * ∑ k ∈ Finset.Icc 1 (N - 1), γ k * Real.cos ((k : ℝ) * θ)
  have hQ_half_nonneg_Ico : ∀ t ∈ Set.Ico 0 (Real.pi / 2), 0 ≤ Q (2 * t) := by
    intro t ht
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hS := hpos t ⟨ht.1, ht.2.le⟩
    rw [oddCosineSum_eq_cos_mul_evenCosineSum hN a t] at hS
    have hQeq : Q (2 * t) = γ 0 +
        2 * ∑ k ∈ Finset.Icc 1 (N - 1), γ k * Real.cos (2 * (k : ℝ) * t) := by
      dsimp [Q]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring_nf
    rw [← hQeq] at hS
    exact nonneg_of_mul_nonneg_right hS hcos_pos
  have hQ_cont : Continuous Q := by
    dsimp [Q]
    fun_prop
  have hQ_nonneg_Icc : ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ Q θ := by
    intro θ hθ
    rcases lt_or_eq_of_le hθ.2 with hlt | rfl
    · have hhalf : θ / 2 ∈ Set.Ico 0 (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith⟩
      have h2t : 2 * (θ / 2) = θ := by ring
      simpa [h2t] using hQ_half_nonneg_Ico (θ / 2) hhalf
    · let seq : ℕ → ℝ := fun m ↦ Real.pi / 2 - 1 / ((m : ℝ) + 1)
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds (Real.pi / 2)) := by
        have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [seq] using tendsto_const_nhds.sub h0
      have hQ_tend :
          Filter.Tendsto (fun m : ℕ ↦ Q (2 * seq m)) Filter.atTop (nhds (Q Real.pi)) := by
        have hcomp : Filter.Tendsto (fun m : ℕ ↦ Q (2 * seq m)) Filter.atTop
            (nhds (Q (2 * (Real.pi / 2)))) :=
          (hQ_cont.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp hseq_tend
        have heq : 2 * (Real.pi / 2) = Real.pi := by ring
        rwa [heq] at hcomp
      have hev : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ Q (2 * seq m) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hinv : 1 / ((m : ℝ) + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          linarith
        have hmem : seq m ∈ Set.Ico 0 (Real.pi / 2) := by
          dsimp [seq]
          refine ⟨?_, ?_⟩
          · linarith [Real.two_le_pi]
          · have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            linarith
        exact hQ_half_nonneg_Ico (seq m) hmem
      exact ge_of_tendsto hQ_tend hev
  have hQ_nonneg : ∀ θ : ℝ, 0 ≤ Q θ := by
    intro θ
    let m : ℤ := round (θ / (2 * Real.pi))
    let u : ℝ := |θ - m * (2 * Real.pi)|
    have hu_mem : u ∈ Set.Icc 0 Real.pi := by
      refine ⟨abs_nonneg _, ?_⟩
      have hround := abs_sub_round (θ / (2 * Real.pi))
      have hmul : |θ / (2 * Real.pi) - m| * (2 * Real.pi) ≤ (1 / 2) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hround (by positivity)
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      calc
        |θ - m * (2 * Real.pi)|
          = |(θ / (2 * Real.pi) - m) * (2 * Real.pi)| := by
              congr 1
              field_simp [Real.pi_ne_zero]
        _ = |θ / (2 * Real.pi) - m| * |2 * Real.pi| := abs_mul _ _
        _ = |θ / (2 * Real.pi) - m| * (2 * Real.pi) := by rw [abs_of_pos h2pi]
        _ ≤ (1 / 2) * (2 * Real.pi) := hmul
        _ = Real.pi := by ring
    have hQu : Q u = Q θ := by
      dsimp [Q]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcos_eq : Real.cos ((k : ℝ) * u) = Real.cos ((k : ℝ) * θ) := by
        dsimp [u]
        have habs : (k : ℝ) * |θ - m * (2 * Real.pi)| =
            |(k : ℝ) * (θ - m * (2 * Real.pi))| := by
          calc
            (k : ℝ) * |θ - m * (2 * Real.pi)|
              = |(k : ℝ)| * |θ - m * (2 * Real.pi)| := by
                  congr 1
                  exact (abs_of_nonneg (Nat.cast_nonneg k)).symm
            _ = |(k : ℝ) * (θ - m * (2 * Real.pi))| := (abs_mul _ _).symm
        have harg : (k : ℝ) * (θ - m * (2 * Real.pi)) =
            (k : ℝ) * θ - ((k : ℤ) * m : ℤ) * (2 * Real.pi) := by
          push_cast
          ring
        rw [habs, Real.cos_abs, harg, Real.cos_sub_int_mul_two_pi]
      rw [hcos_eq]
    rw [← hQu]
    exact hQ_nonneg_Icc u hu_mem
  have hsum_Q :
      ∑ m ∈ Finset.range (2 * N), Q (Real.fejerNode (2 * N) m) = (2 * (N : ℝ)) * γ 0 := by
    have hsum_k : ∀ k ∈ Finset.Icc 1 (N - 1),
        ∑ m ∈ Finset.range (2 * N), Real.cos ((k : ℝ) * Real.fejerNode (2 * N) m) = 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      refine Real.sum_cos_mul_fejerNode_eq_zero (M := 2 * N) (k := k) ?_
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    dsimp [Q]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hzero : ∑ k ∈ Finset.Icc 1 (N - 1),
        γ k * ∑ m ∈ Finset.range (2 * N), Real.cos ((k : ℝ) * Real.fejerNode (2 * N) m) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ by rw [hsum_k k hk, mul_zero]
    have hinner : ∑ k ∈ Finset.Icc 1 (N - 1),
        ∑ m ∈ Finset.range (2 * N), γ k * Real.cos ((k : ℝ) * Real.fejerNode (2 * N) m) = 0 := by
      simp_rw [← Finset.mul_sum]
      exact hzero
    rw [hinner, mul_zero, add_zero]
    push_cast
    ring
  have hγ0_nonneg : 0 ≤ γ 0 := by
    have hs : 0 ≤ ∑ m ∈ Finset.range (2 * N), Q (Real.fejerNode (2 * N) m) :=
      Finset.sum_nonneg fun m _ ↦ hQ_nonneg _
    rw [hsum_Q] at hs
    have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    nlinarith
  have hγ0_pos : 0 < γ 0 := by
    refine lt_of_le_of_ne hγ0_nonneg ?_
    intro h0
    have hγ0_eq : γ 0 = 0 := h0.symm
    rcases eq_or_lt_of_le hN with rfl | hN2
    · have ha : γ 0 + γ 1 = a 0 := alternatingTailCoeff_add_succ a (by omega)
      have h1 : γ 1 = 0 := alternatingTailCoeff_of_le a le_rfl
      linarith [ha0]
    · have hsum_zero : ∑ m ∈ Finset.range (2 * N), Q (Real.fejerNode (2 * N) m) = 0 := by
        rw [hsum_Q, hγ0_eq, mul_zero]
      have hQ_zero_nodes : ∀ m ∈ Finset.range (2 * N), Q (Real.fejerNode (2 * N) m) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hQ_nonneg _).mp hsum_zero
      have hcos1_zero : ∑ m ∈ Finset.range (2 * N),
          Q (Real.fejerNode (2 * N) m) * Real.cos (Real.fejerNode (2 * N) m) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by rw [hQ_zero_nodes m hm, zero_mul]
      have hprod_sum : ∑ m ∈ Finset.range (2 * N),
          Q (Real.fejerNode (2 * N) m) * Real.cos (Real.fejerNode (2 * N) m) =
          (2 * (N : ℝ)) * γ 1 := by
        have horth : ∀ k ∈ Finset.Icc 1 (N - 1),
            ∑ m ∈ Finset.range (2 * N),
              Real.cos ((k : ℝ) * Real.fejerNode (2 * N) m) *
                Real.cos (Real.fejerNode (2 * N) m) =
            if k = 1 then (N : ℝ) else 0 := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hpair : ∀ m,
              Real.cos ((k : ℝ) * Real.fejerNode (2 * N) m) *
                  Real.cos (Real.fejerNode (2 * N) m) =
                (Real.cos (((k - 1 : ℕ) : ℝ) * Real.fejerNode (2 * N) m) +
                  Real.cos (((k + 1 : ℕ) : ℝ) * Real.fejerNode (2 * N) m)) / 2 := by
            intro m
            have h2 := Real.two_mul_cos_mul_cos ((k : ℝ) * Real.fejerNode (2 * N) m)
              (Real.fejerNode (2 * N) m)
            have hsub : (k : ℝ) * Real.fejerNode (2 * N) m - Real.fejerNode (2 * N) m =
                ((k - 1 : ℕ) : ℝ) * Real.fejerNode (2 * N) m := by
              rw [Nat.cast_sub hk.1, Nat.cast_one]
              ring
            have hadd : (k : ℝ) * Real.fejerNode (2 * N) m + Real.fejerNode (2 * N) m =
                ((k + 1 : ℕ) : ℝ) * Real.fejerNode (2 * N) m := by
              push_cast
              ring
            rw [hsub, hadd] at h2
            linarith
          have hadd_zero : ∑ m ∈ Finset.range (2 * N),
              Real.cos (((k + 1 : ℕ) : ℝ) * Real.fejerNode (2 * N) m) = 0 :=
            Real.sum_cos_mul_fejerNode_eq_zero (M := 2 * N) (k := k + 1) (by
              intro hdvd
              have := Nat.le_of_dvd (by omega) hdvd
              omega)
          simp_rw [hpair, ← Finset.sum_div, Finset.sum_add_distrib, hadd_zero, add_zero]
          split_ifs with hk1
          · subst hk1
            simp [Finset.card_range]
          · have hsub_zero : ∑ m ∈ Finset.range (2 * N),
                Real.cos (((k - 1 : ℕ) : ℝ) * Real.fejerNode (2 * N) m) = 0 :=
              Real.sum_cos_mul_fejerNode_eq_zero (M := 2 * N) (k := k - 1) (by
                intro hdvd
                have := Nat.le_of_dvd (by omega) hdvd
                omega)
            rw [hsub_zero, zero_div]
        dsimp [Q]
        simp_rw [add_mul, Finset.sum_add_distrib, hγ0_eq, zero_mul, Finset.sum_const_zero,
          zero_add, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hsum_inner : ∑ k ∈ Finset.Icc 1 (N - 1),
            ∑ m ∈ Finset.range (2 * N),
              2 * (γ k * Real.cos ((k : ℝ) * Real.fejerNode (2 * N) m)) *
                Real.cos (Real.fejerNode (2 * N) m) =
            2 * (N : ℝ) * γ 1 := by
          have hterm : ∀ k ∈ Finset.Icc 1 (N - 1),
              ∑ m ∈ Finset.range (2 * N),
                2 * (γ k * Real.cos ((k : ℝ) * Real.fejerNode (2 * N) m)) *
                  Real.cos (Real.fejerNode (2 * N) m) =
              if k = 1 then 2 * (N : ℝ) * γ 1 else 0 := by
            intro k hk
            have hmul : ∀ m, 2 * (γ k * Real.cos ((k : ℝ) * Real.fejerNode (2 * N) m)) *
                Real.cos (Real.fejerNode (2 * N) m) =
                (2 * γ k) * (Real.cos ((k : ℝ) * Real.fejerNode (2 * N) m) *
                  Real.cos (Real.fejerNode (2 * N) m)) := fun m ↦ by ring
            simp_rw [hmul, ← Finset.mul_sum, horth k hk]
            split_ifs with hk1
            · rw [hk1]
              ring
            · ring
          have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (N - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          simp only [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', h1mem, ↓reduceIte]
        exact hsum_inner
      rw [hprod_sum] at hcos1_zero
      have hγ1_eq : γ 1 = 0 := (mul_eq_zero.mp hcos1_zero).resolve_left (by positivity)
      have ha : γ 0 + γ 1 = a 0 := alternatingTailCoeff_add_succ a (by omega)
      linarith [ha0]
  have hnorm_nonneg : ∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 (N - 1),
      (γ k / γ 0) * Real.cos ((k : ℝ) * θ) := by
    intro θ
    have hQ := hQ_nonneg θ
    have hdiv : 0 ≤ Q θ / γ 0 := div_nonneg hQ hγ0_pos.le
    have hrewrite : Q θ / γ 0 =
        1 + 2 * ∑ k ∈ Finset.Icc 1 (N - 1), (γ k / γ 0) * Real.cos ((k : ℝ) * θ) := by
      dsimp [Q]
      rw [add_div, div_self hγ0_pos.ne', mul_div_assoc, Finset.sum_div]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [← hrewrite]
  have hlower : 1 / (2 * Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ≤ γ 0 := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · have h1 : γ 1 = 0 := alternatingTailCoeff_of_le a le_rfl
      have ha : γ 0 + γ 1 = a 0 := alternatingTailCoeff_add_succ a (by omega)
      have hγ0_one : γ 0 = 1 := by linarith [ha0]
      have hcos_eq : Real.pi / (2 * ((1 : ℕ) : ℝ) + 2) = Real.pi / 4 := by
        push_cast
        ring
      rw [hγ0_one, hcos_eq, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · have hn1 : 1 ≤ N - 1 := by omega
      have hbound := Real.fejer_szasz_cos_bound hn1 (fun k ↦ γ k / γ 0) hnorm_nonneg
      have hle_abs : γ 1 / γ 0 ≤ |γ 1 / γ 0| := le_abs_self _
      have hcast : ((N - 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
        ring
      rw [hcast] at hbound
      have hγ1_le : γ 1 ≤ γ 0 * Real.cos (Real.pi / ((N : ℝ) + 1)) := by
        rw [mul_comm]
        exact (div_le_iff₀ hγ0_pos).mp (hle_abs.trans hbound)
      have ha : γ 0 + γ 1 = a 0 := alternatingTailCoeff_add_succ a (by omega)
      have hhalf : 1 + Real.cos (Real.pi / ((N : ℝ) + 1)) =
          2 * Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
        have harg : Real.pi / ((N : ℝ) + 1) = 2 * (Real.pi / (2 * (N : ℝ) + 2)) := by
          have hden : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hden]
        rw [harg, Real.cos_two_mul]
        ring
      have h1_le : 1 ≤ γ 0 * (2 * Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) := by
        have hsum_le : γ 0 + γ 1 ≤ γ 0 * (1 + Real.cos (Real.pi / ((N : ℝ) + 1))) := by
          linarith [hγ1_le]
        rw [hhalf, ha, ha0] at hsum_le
        exact hsum_le
      have hcos_pos : 0 < Real.cos (Real.pi / (2 * (N : ℝ) + 2)) := by
        refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · have hden : 0 < 2 * (N : ℝ) + 2 := by positivity
          have hpos' : 0 < Real.pi / (2 * (N : ℝ) + 2) := div_pos Real.pi_pos hden
          linarith [Real.pi_pos, hpos']
        · rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) zero_lt_two]
          linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
      exact (div_le_iff₀ (by positivity)).mpr h1_le
  exact ⟨hγ0_pos, hnorm_nonneg, hlower⟩

end Papers.arxiv_2208_02054
