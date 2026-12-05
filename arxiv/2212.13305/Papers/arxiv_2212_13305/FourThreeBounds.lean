module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Applications of a class
   of transformations of complex sequences", arXiv:2212.13305, https://arxiv.org/abs/2212.13305.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2212_13305.FourThreeTerms
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries

/-!
# Pair-Difference Bounds, Convergence, and Holomorphy for the `₄F₃(-1)` Series

This module establishes the uniform `O((k+1)^{-1-δ})` difference bounds, convergence of partial
sums on `0 < Re(2b - a + 2n)`, absolute summability on `1 < Re(2b - a + 2n)`, and holomorphy in
each parameter for the three-parameter `₄F₃(-1)` series appearing in John M. Campbell,
*"Applications of a class of transformations of complex sequences"* (`arXiv:2212.13305`).

## Main declarations

* `Papers.arxiv_2212_13305.exists_norm_fourThreeTerm_sub_succ_le_on_compact`,
  `Papers.arxiv_2212_13305.exists_norm_fourThreePairTerm_le_on_compact`: uniform
  `O((k+1)^{-1-δ})` decay of consecutive term differences on compact subsets.
* `Papers.arxiv_2212_13305.tendsto_fourThreeTerm_zero`,
  `Papers.arxiv_2212_13305.summable_norm_fourThreePairTerm`: term decay and absolute
  summability of consecutive pair differences on `0 < Re(2b - a + 2n)`.
* `Papers.arxiv_2212_13305.tendsto_sum_range_fourThree_eq_pairSum`,
  `Papers.arxiv_2212_13305.hasSum_fourThree_of_one_lt`: convergence of partial sums and
  unconditional summability in the absolute-convergence half-space.
* `Papers.arxiv_2212_13305.differentiableOn_fourThreeTerm_b`,
  `Papers.arxiv_2212_13305.differentiableOn_fourThreePairSum_n`,
  `Papers.arxiv_2212_13305.differentiableOn_fourThreePairSum_b`,
  `Papers.arxiv_2212_13305.differentiableOn_fourThreePairSum_a`: holomorphy in each parameter.

## Source correspondence

Analytic convergence and holomorphy infrastructure supporting
`ComplexV8.tex` (`arXiv:2212.13305`), Theorem `\label{threereal}`
and Section 3.2 (term-by-term differentiation).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13305

open Filter Finset Topology Metric Set

/-! ### 1. Uniform `O((k + 1)^{-1-δ})` Pair-Difference Bounds -/

/-- Uniform `O((k + 1)^{-1-δ})` bound on `fourThreeTerm k - fourThreeTerm (k + 1)` over compact
subsets `K ⊆ ℂ³` avoiding lower poles and satisfying `δ ≤ Re(2b - a + 2n)`. -/
theorem exists_norm_fourThreeTerm_sub_succ_le_on_compact {K : Set (ℂ × ℂ × ℂ)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ p ∈ K, ∀ m : ℕ, p.2.1 + (m : ℂ) ≠ 0)
    (ha2 : ∀ p ∈ K, ∀ m : ℕ, p.1 / 2 + (m : ℂ) ≠ 0)
    (han : ∀ p ∈ K, ∀ m : ℕ, 1 + p.1 + p.2.2 + (m : ℂ) ≠ 0)
    (hconv : ∀ p ∈ K, δ ≤ (2 * p.2.1 - p.1 + 2 * p.2.2).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ k : ℕ,
      ‖fourThreeTerm p.1 p.2.1 p.2.2 k - fourThreeTerm p.1 p.2.1 p.2.2 (k + 1)‖ ≤
        C * ((k : ℝ) + 1) ^ (-1 - δ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_refl 0, fun _ h ↦ h.elim⟩
  obtain ⟨C₀, hC₀_nn, hterm⟩ := exists_norm_fourThreeTerm_le_on_compact hK hδ hb ha2 han hconv
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ × ℂ × ℂ)
  set R : ℝ := max R₀ 1
  have hnorm_le : ∀ p ∈ K, ‖p.1‖ ≤ R ∧ ‖p.2.1‖ ≤ R ∧ ‖p.2.2‖ ≤ R := by
    intro p hp
    have hmem := mem_closedBall_zero_iff.mp (hR₀ hp)
    exact ⟨(norm_fst_le p).trans (hmem.trans (le_max_left _ _)),
      ((norm_fst_le p.2).trans (norm_snd_le p)).trans (hmem.trans (le_max_left _ _)),
      ((norm_snd_le p.2).trans (norm_snd_le p)).trans (hmem.trans (le_max_left _ _))⟩
  set M : ℝ := 4 * R + 4
  have hR1 : 1 ≤ R := le_max_right _ _
  have hM_ge : 4 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  set N₀ : ℕ := Nat.ceil (2 * M) + 1
  have hpoly_diff : ∀ p : ℂ × ℂ × ℂ, ∀ k : ℕ,
      (((k : ℂ) + 1) * (p.2.1 + k) * (p.1 / 2 + k) * (1 + p.1 + p.2.2 + k)) -
        ((p.1 + k) * (-p.2.2 + k) * (p.1 / 2 + 1 + k) * (p.1 - p.2.1 + 1 + k)) =
      (2 * p.2.1 - p.1 + 2 * p.2.2) * (k : ℂ) ^ 3 +
        (((p.2.1 + p.1 / 2 + 1 + p.1 + p.2.2) +
          (p.2.1 * (p.1 / 2) + p.2.1 * (1 + p.1 + p.2.2) + (p.1 / 2) * (1 + p.1 + p.2.2))) -
         (p.1 * (-p.2.2) + p.1 * (p.1 / 2 + 1) + p.1 * (p.1 - p.2.1 + 1) +
          (-p.2.2) * (p.1 / 2 + 1) + (-p.2.2) * (p.1 - p.2.1 + 1) +
          (p.1 / 2 + 1) * (p.1 - p.2.1 + 1))) * (k : ℂ) ^ 2 +
        (((p.2.1 * (p.1 / 2) + p.2.1 * (1 + p.1 + p.2.2) + (p.1 / 2) * (1 + p.1 + p.2.2)) +
          p.2.1 * (p.1 / 2) * (1 + p.1 + p.2.2)) -
         (p.1 * (-p.2.2) * (p.1 / 2 + 1) + p.1 * (-p.2.2) * (p.1 - p.2.1 + 1) +
          p.1 * (p.1 / 2 + 1) * (p.1 - p.2.1 + 1) +
          (-p.2.2) * (p.1 / 2 + 1) * (p.1 - p.2.1 + 1))) * (k : ℂ) +
        (p.2.1 * (p.1 / 2) * (1 + p.1 + p.2.2) -
          p.1 * (-p.2.2) * (p.1 / 2 + 1) * (p.1 - p.2.1 + 1)) := by
    intro p k; ring
  let c₃ : ℂ × ℂ × ℂ → ℂ := fun p ↦ 2 * p.2.1 - p.1 + 2 * p.2.2
  let c₂ : ℂ × ℂ × ℂ → ℂ := fun p ↦
    ((p.2.1 + p.1 / 2 + 1 + p.1 + p.2.2) +
      (p.2.1 * (p.1 / 2) + p.2.1 * (1 + p.1 + p.2.2) + (p.1 / 2) * (1 + p.1 + p.2.2))) -
    (p.1 * (-p.2.2) + p.1 * (p.1 / 2 + 1) + p.1 * (p.1 - p.2.1 + 1) +
      (-p.2.2) * (p.1 / 2 + 1) + (-p.2.2) * (p.1 - p.2.1 + 1) +
      (p.1 / 2 + 1) * (p.1 - p.2.1 + 1))
  let c₁ : ℂ × ℂ × ℂ → ℂ := fun p ↦
    ((p.2.1 * (p.1 / 2) + p.2.1 * (1 + p.1 + p.2.2) + (p.1 / 2) * (1 + p.1 + p.2.2)) +
      p.2.1 * (p.1 / 2) * (1 + p.1 + p.2.2)) -
    (p.1 * (-p.2.2) * (p.1 / 2 + 1) + p.1 * (-p.2.2) * (p.1 - p.2.1 + 1) +
      p.1 * (p.1 / 2 + 1) * (p.1 - p.2.1 + 1) +
      (-p.2.2) * (p.1 / 2 + 1) * (p.1 - p.2.1 + 1))
  let c₀ : ℂ × ℂ × ℂ → ℂ := fun p ↦
    p.2.1 * (p.1 / 2) * (1 + p.1 + p.2.2) -
      p.1 * (-p.2.2) * (p.1 / 2 + 1) * (p.1 - p.2.1 + 1)
  have hc_cont : ContinuousOn (fun p ↦ ‖c₃ p‖ + ‖c₂ p‖ + ‖c₁ p‖ + ‖c₀ p‖) K := by
    have hcont3 : Continuous c₃ := by fun_prop
    have hcont2 : Continuous c₂ := by fun_prop
    have hcont1 : Continuous c₁ := by fun_prop
    have hcont0 : Continuous c₀ := by fun_prop
    exact (((hcont3.norm.add hcont2.norm).add hcont1.norm).add hcont0.norm).continuousOn
  obtain ⟨D₀, hD₀⟩ := hK.exists_bound_of_continuousOn hc_cont
  set D : ℝ := max D₀ 0
  have hD_nn : 0 ≤ D := le_max_right _ _
  have htail : ∀ p ∈ K, ∀ k : ℕ, N₀ ≤ k →
      ‖fourThreeTerm p.1 p.2.1 p.2.2 k - fourThreeTerm p.1 p.2.1 p.2.2 (k + 1)‖ ≤
        (32 * D * C₀) * ((k : ℝ) + 1) ^ (-1 - δ) := by
    intro p hp k hk
    obtain ⟨h1, h2, h3⟩ := hnorm_le p hp
    have hk_ge : 2 * M ≤ (k : ℝ) := by
      have h1' : (Nat.ceil (2 * M) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (2 * M) ≤ k)
      exact (Nat.le_ceil (2 * M)).trans h1'
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : (1 : ℕ) ≤ k := by omega
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    have hden_each : ∀ w : ℂ, ‖w‖ ≤ M → (k : ℝ) / 2 ≤ ‖w + (k : ℂ)‖ := by
      intro w hw
      have htri := norm_sub_norm_le (k : ℂ) (-w)
      rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_natCast] at htri
      linarith
    have hQ1 : (k : ℝ) / 2 ≤ ‖(k : ℂ) + 1‖ := by
      have := hden_each 1 (by simp only [norm_one]; linarith)
      rwa [add_comm] at this
    have hQ2 : (k : ℝ) / 2 ≤ ‖p.2.1 + (k : ℂ)‖ := hden_each p.2.1 (by linarith)
    have hQ3 : (k : ℝ) / 2 ≤ ‖p.1 / 2 + (k : ℂ)‖ :=
      hden_each (p.1 / 2) (by simp only [norm_div, Complex.norm_ofNat]; linarith)
    have hQ4 : (k : ℝ) / 2 ≤ ‖1 + p.1 + p.2.2 + (k : ℂ)‖ := by
      refine hden_each (1 + p.1 + p.2.2) ?_
      calc ‖1 + p.1 + p.2.2‖ ≤ ‖(1 : ℂ) + p.1‖ + ‖p.2.2‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖p.1‖) + ‖p.2.2‖ := by linarith [norm_add_le (1 : ℂ) p.1]
        _ ≤ M := by simp only [norm_one]; linarith
    set Q : ℂ := ((k : ℂ) + 1) * (p.2.1 + k) * (p.1 / 2 + k) * (1 + p.1 + p.2.2 + k)
    set P : ℂ := (p.1 + k) * (-p.2.2 + k) * (p.1 / 2 + 1 + k) * (p.1 - p.2.1 + 1 + k)
    have hQ_ge : (k : ℝ) ^ 4 / 16 ≤ ‖Q‖ := by
      have hnormQ : ‖Q‖ =
          ‖(k : ℂ) + 1‖ * ‖p.2.1 + k‖ * ‖p.1 / 2 + k‖ * ‖1 + p.1 + p.2.2 + k‖ := by
        simp only [Q, norm_mul]
      rw [hnormQ]
      calc (k : ℝ) ^ 4 / 16
          = ((k : ℝ) / 2) * ((k : ℝ) / 2) * ((k : ℝ) / 2) * ((k : ℝ) / 2) := by ring
        _ ≤ ‖(k : ℂ) + 1‖ * ‖p.2.1 + k‖ * ‖p.1 / 2 + k‖ * ‖1 + p.1 + p.2.2 + k‖ := by gcongr
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hQ_ge
      linarith [show (0 : ℝ) < (k : ℝ) ^ 4 / 16 by positivity]
    have hdiff_eq : fourThreeTerm p.1 p.2.1 p.2.2 k - fourThreeTerm p.1 p.2.1 p.2.2 (k + 1) =
        ((Q - P) / Q) * fourThreeTerm p.1 p.2.1 p.2.2 k := by
      rw [fourThreeTerm_succ_eq_ratio_mul (hb p hp) (ha2 p hp) (han p hp) k]
      change fourThreeTerm p.1 p.2.1 p.2.2 k - P / Q * fourThreeTerm p.1 p.2.1 p.2.2 k =
        (Q - P) / Q * fourThreeTerm p.1 p.2.1 p.2.2 k
      field_simp [hQ_ne]
    have hnum_le : ‖Q - P‖ ≤ D * (k : ℝ) ^ 3 := by
      have hc_le : ‖c₃ p‖ + ‖c₂ p‖ + ‖c₁ p‖ + ‖c₀ p‖ ≤ D := by
        have hnn : 0 ≤ ‖c₃ p‖ + ‖c₂ p‖ + ‖c₁ p‖ + ‖c₀ p‖ := by positivity
        have h := hD₀ p hp
        rw [Real.norm_of_nonneg hnn] at h
        exact h.trans (le_max_left _ _)
      have hQP : Q - P = c₃ p * (k : ℂ) ^ 3 + c₂ p * (k : ℂ) ^ 2 + c₁ p * (k : ℂ) + c₀ p :=
        hpoly_diff p k
      rw [hQP]
      have hk_sq : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
      have hk_lin : (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
      have hk_one : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
      calc ‖c₃ p * (k : ℂ) ^ 3 + c₂ p * (k : ℂ) ^ 2 + c₁ p * (k : ℂ) + c₀ p‖
          ≤ ‖c₃ p * (k : ℂ) ^ 3 + c₂ p * (k : ℂ) ^ 2 + c₁ p * (k : ℂ)‖ + ‖c₀ p‖ :=
            norm_add_le _ _
        _ ≤ ‖c₃ p * (k : ℂ) ^ 3 + c₂ p * (k : ℂ) ^ 2‖ + ‖c₁ p * (k : ℂ)‖ + ‖c₀ p‖ := by
            linarith [norm_add_le (c₃ p * (k : ℂ) ^ 3 + c₂ p * (k : ℂ) ^ 2) (c₁ p * (k : ℂ))]
        _ ≤ ‖c₃ p * (k : ℂ) ^ 3‖ + ‖c₂ p * (k : ℂ) ^ 2‖ + ‖c₁ p * (k : ℂ)‖ + ‖c₀ p‖ := by
            linarith [norm_add_le (c₃ p * (k : ℂ) ^ 3) (c₂ p * (k : ℂ) ^ 2)]
        _ = ‖c₃ p‖ * (k : ℝ) ^ 3 + ‖c₂ p‖ * (k : ℝ) ^ 2 + ‖c₁ p‖ * (k : ℝ) + ‖c₀ p‖ * 1 := by
            simp only [norm_mul, norm_pow, Complex.norm_natCast, mul_one]
        _ ≤ ‖c₃ p‖ * (k : ℝ) ^ 3 + ‖c₂ p‖ * (k : ℝ) ^ 3 + ‖c₁ p‖ * (k : ℝ) ^ 3 +
            ‖c₀ p‖ * (k : ℝ) ^ 3 := by gcongr
        _ = (‖c₃ p‖ + ‖c₂ p‖ + ‖c₁ p‖ + ‖c₀ p‖) * (k : ℝ) ^ 3 := by ring
        _ ≤ D * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hc_le (by positivity)
    have hfrac_le : ‖(Q - P) / Q‖ ≤ 16 * D / (k : ℝ) := by
      rw [norm_div]
      calc ‖Q - P‖ / ‖Q‖ ≤ (D * (k : ℝ) ^ 3) / ((k : ℝ) ^ 4 / 16) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hQ_ge
        _ = 16 * D / (k : ℝ) := by field_simp [hk_pos.ne']
    have hfrac_le2 : 16 * D / (k : ℝ) ≤ 32 * D * ((k : ℝ) + 1) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      have hinv : ((k : ℝ))⁻¹ ≤ 2 * ((k : ℝ) + 1)⁻¹ := by
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        rw [inv_le_iff_one_le_mul₀ hk_pos]
        rw [show 2 * ((k : ℝ) + 1)⁻¹ * (k : ℝ) = (2 * (k : ℝ)) / ((k : ℝ) + 1) by ring]
        rw [one_le_div hk1_pos]
        linarith
      calc 16 * D / (k : ℝ) = 16 * D * ((k : ℝ))⁻¹ := div_eq_mul_inv _ _
        _ ≤ 16 * D * (2 * ((k : ℝ) + 1)⁻¹) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 32 * D * ((k : ℝ) + 1)⁻¹ := by ring
    rw [hdiff_eq, norm_mul]
    calc ‖(Q - P) / Q‖ * ‖fourThreeTerm p.1 p.2.1 p.2.2 k‖
        ≤ (32 * D * ((k : ℝ) + 1) ^ (-1 : ℝ)) * (C₀ * ((k : ℝ) + 1) ^ (-δ)) :=
          mul_le_mul (hfrac_le.trans hfrac_le2) (hterm p hp k) (norm_nonneg _) (by positivity)
      _ = (32 * D * C₀) * (((k : ℝ) + 1) ^ (-1 : ℝ) * ((k : ℝ) + 1) ^ (-δ)) := by ring
      _ = (32 * D * C₀) * ((k : ℝ) + 1) ^ (-1 - δ) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < (k : ℝ) + 1), sub_eq_add_neg]
  have hfin : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K,
      ‖fourThreeTerm p.1 p.2.1 p.2.2 k - fourThreeTerm p.1 p.2.1 p.2.2 (k + 1)‖ ≤
        M * ((k : ℝ) + 1) ^ (-1 - δ) := by
    intro k
    have hcont : ContinuousOn (fun p : ℂ × ℂ × ℂ ↦
        fourThreeTerm p.1 p.2.1 p.2.2 k - fourThreeTerm p.1 p.2.1 p.2.2 (k + 1)) K :=
      (continuousOn_fourThreeTerm hb ha2 han k).sub (continuousOn_fourThreeTerm hb ha2 han (k + 1))
    obtain ⟨Mk, hMk⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max Mk 0 * ((k : ℝ) + 1) ^ (1 + δ), by positivity, fun p hp ↦ ?_⟩
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc ‖fourThreeTerm p.1 p.2.1 p.2.2 k - fourThreeTerm p.1 p.2.1 p.2.2 (k + 1)‖
        ≤ max Mk 0 := (hMk p hp).trans (le_max_left _ _)
      _ = max Mk 0 * ((k : ℝ) + 1) ^ (1 + δ) * ((k : ℝ) + 1) ^ (-1 - δ) := by
          rw [mul_assoc, ← Real.rpow_add hpos, show (1 + δ) + (-1 - δ) = 0 by ring,
            Real.rpow_zero, mul_one]
  choose Mfun hMfun_nn hMfun using hfin
  let C : ℝ := max (32 * D * C₀) (∑ k ∈ range N₀, Mfun k)
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun p hp k ↦ ?_⟩
  by_cases hk : N₀ ≤ k
  · exact (htail p hp k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hk
    have hle : Mfun k ≤ ∑ j ∈ range N₀, Mfun j :=
      single_le_sum (fun j _ ↦ hMfun_nn j) (Finset.mem_range.mpr hk)
    exact (hMfun k p hp).trans
      (mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _)) (by positivity))

/-- Uniform `O((j + 1)^{-1-δ})` bound on `fourThreePairTerm` over compact subsets `K ⊆ ℂ³`. -/
theorem exists_norm_fourThreePairTerm_le_on_compact {K : Set (ℂ × ℂ × ℂ)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ p ∈ K, ∀ m : ℕ, p.2.1 + (m : ℂ) ≠ 0)
    (ha2 : ∀ p ∈ K, ∀ m : ℕ, p.1 / 2 + (m : ℂ) ≠ 0)
    (han : ∀ p ∈ K, ∀ m : ℕ, 1 + p.1 + p.2.2 + (m : ℂ) ≠ 0)
    (hconv : ∀ p ∈ K, δ ≤ (2 * p.2.1 - p.1 + 2 * p.2.2).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ j : ℕ,
      ‖fourThreePairTerm p.1 p.2.1 p.2.2 j‖ ≤ C * ((j : ℝ) + 1) ^ (-1 - δ) := by
  obtain ⟨C, hC_nn, hbound⟩ :=
    exists_norm_fourThreeTerm_sub_succ_le_on_compact hK hδ hb ha2 han hconv
  refine ⟨C, hC_nn, fun p hp j ↦ ?_⟩
  rw [fourThreePairTerm_def]
  have h1 := hbound p hp (2 * j)
  have hle : (j : ℝ) + 1 ≤ ((2 * j : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hpow : (((2 * j : ℕ) : ℝ) + 1) ^ (-1 - δ) ≤ ((j : ℝ) + 1) ^ (-1 - δ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left hpow hC_nn)

/-! ### 2. Convergence and Holomorphy of `fourThreePairSum` -/

private lemma summable_mul_add_one_rpow (C : ℝ) {s : ℝ} (hs : s < -1) :
    Summable (fun j : ℕ ↦ C * ((j : ℝ) + 1) ^ s) := by
  have h1 : Summable (fun j : ℕ ↦ ((j : ℝ)) ^ s) := Real.summable_nat_rpow.mpr hs
  have h2 : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ)) ^ s) :=
    h1.comp_injective Nat.succ_injective
  exact (h2.mul_left C).congr fun j ↦ by push_cast; rfl

/-- Under `0 < Re(2b - a + 2n)` and non-resonant lower parameters, `fourThreeTerm a b n k → 0`. -/
theorem tendsto_fourThreeTerm_zero {a b n : ℂ}
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) (hconv : 0 < (2 * b - a + 2 * n).re) :
    Tendsto (fourThreeTerm a b n) atTop (𝓝 0) := by
  set δ : ℝ := (2 * b - a + 2 * n).re
  obtain ⟨C, _, hbound⟩ := exists_norm_fourThreeTerm_le_on_compact (K := {(a, b, n)})
    isCompact_singleton hconv (by simpa using hb) (by simpa using ha2)
    (by simpa using han) (fun p hp ↦ by rw [mem_singleton_iff.mp hp])
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hr : Tendsto (fun k : ℕ ↦ C * ((k : ℝ) + 1) ^ (-δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-δ)) atTop (𝓝 0) := by
      simpa [neg_neg] using tendsto_rpow_neg_atTop hconv
    have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [mul_zero] using (h1.comp h2).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun k ↦ hbound (a, b, n) (mem_singleton _) k)

/-- Under `0 < Re(2b - a + 2n)` and non-resonant lower parameters, the paired differences are
absolutely summable. -/
theorem summable_norm_fourThreePairTerm {a b n : ℂ}
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) (hconv : 0 < (2 * b - a + 2 * n).re) :
    Summable (fun j : ℕ ↦ ‖fourThreePairTerm a b n j‖) := by
  set δ : ℝ := (2 * b - a + 2 * n).re
  obtain ⟨C, _, hbound⟩ := exists_norm_fourThreePairTerm_le_on_compact (K := {(a, b, n)})
    isCompact_singleton hconv (by simpa using hb) (by simpa using ha2)
    (by simpa using han) (fun p hp ↦ by rw [mem_singleton_iff.mp hp])
  exact (summable_mul_add_one_rpow C (by linarith)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ hbound (a, b, n) (mem_singleton _) j

/-- The partial sums of `₄F₃[a, -n, a/2 + 1, a - b + 1; b, a/2, 1 + a + n; -1]` converge to
`fourThreePairSum a b n` whenever `0 < Re(2b - a + 2n)` and the lower parameters avoid `ℤ≤0`. -/
theorem tendsto_sum_range_fourThree_eq_pairSum {a b n : ℂ}
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) (hconv : 0 < (2 * b - a + 2 * n).re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + n] (-1) k)
      atTop (𝓝 (fourThreePairSum a b n)) := by
  have hsum : Summable (fourThreePairTerm a b n) :=
    (summable_norm_fourThreePairTerm hb ha2 han hconv).of_norm
  have hpair : HasSum (fun j : ℕ ↦ fourThreeTerm a b n (2 * j) - fourThreeTerm a b n (2 * j + 1))
      (fourThreePairSum a b n) := by
    have hfun : fourThreePairTerm a b n =
        fun j ↦ fourThreeTerm a b n (2 * j) - fourThreeTerm a b n (2 * j + 1) :=
      funext (fourThreePairTerm_def a b n)
    rw [fourThreePairSum_def, ← hfun]
    exact hsum.hasSum
  have hlim := tendsto_sum_range_neg_one_pow_of_pair_complex hpair
    (tendsto_fourThreeTerm_zero hb ha2 han hconv)
  refine hlim.congr fun N ↦ sum_congr rfl fun k _ ↦ ?_
  exact (generalizedCoeff_fourThree_neg_one_eq a b n k).symm

/-- When `1 < Re(2b - a + 2n)`, the `₄F₃(-1)` series converges absolutely and has unconditional sum
`fourThreePairSum a b n`. -/
theorem hasSum_fourThree_of_one_lt {a b n : ℂ}
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) (hconv : 1 < (2 * b - a + 2 * n).re) :
    HasSum (Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + n] (-1))
      (fourThreePairSum a b n) := by
  set δ : ℝ := (2 * b - a + 2 * n).re
  obtain ⟨C, _, hbound⟩ := exists_norm_fourThreeTerm_le_on_compact (K := {(a, b, n)})
    isCompact_singleton (by linarith) (by simpa using hb) (by simpa using ha2)
    (by simpa using han) (fun p hp ↦ by rw [mem_singleton_iff.mp hp])
  have hsum_norm : Summable (fun k : ℕ ↦ ‖fourThreeTerm a b n k‖) :=
    (summable_mul_add_one_rpow C (by linarith)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ hbound (a, b, n) (mem_singleton _) k
  have hsum : Summable (Hypergeometric.generalizedCoeff
      ![a, -n, a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + n] (-1)) := by
    refine Summable.of_norm (hsum_norm.congr fun k ↦ ?_)
    rw [generalizedCoeff_fourThree_neg_one_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
  have hlim1 := hsum.hasSum.tendsto_sum_nat
  have hlim2 := tendsto_sum_range_fourThree_eq_pairSum hb ha2 han (by linarith)
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [← heq]
  exact hsum.hasSum

private lemma differentiableOn_ascPochhammer_eval {U : Set ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (k : ℕ) :
    DifferentiableOn ℂ (fun z ↦ (ascPochhammer ℂ k).eval (f z)) U := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (fun z ↦ (ascPochhammer ℂ (k + 1)).eval (f z)) =
        fun z ↦ (ascPochhammer ℂ k).eval (f z) * (f z + (k : ℂ)) := by
      funext z; exact ascPochhammer_succ_eval k (f z)
    rw [h]
    exact ih.mul (hf.add (differentiableOn_const _))

private lemma fourThreeTerm_eq_quotient (a b n : ℂ) (k : ℕ) :
    fourThreeTerm a b n k =
      ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (-n) *
        (ascPochhammer ℂ k).eval (a / 2 + 1) * (ascPochhammer ℂ k).eval (a - b + 1)) /
      ((k.factorial : ℂ) * ((ascPochhammer ℂ k).eval b * (ascPochhammer ℂ k).eval (a / 2) *
        (ascPochhammer ℂ k).eval (1 + a + n))) := by
  rw [fourThreeTerm_def, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]

private lemma fourThreeTerm_denom_ne_zero {a b n : ℂ}
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) (k : ℕ) :
    (k.factorial : ℂ) * ((ascPochhammer ℂ k).eval b * (ascPochhammer ℂ k).eval (a / 2) *
      (ascPochhammer ℂ k).eval (1 + a + n)) ≠ 0 := by
  refine mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero) ?_
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero hb k
  · exact ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero ha2 k
  · exact ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero han k

/-- Holomorphy of `fourThreeTerm a b n k` as a function of `b` away from `{0, -1, -2, ...}`. -/
theorem differentiableOn_fourThreeTerm_b (a n : ℂ) {U : Set ℂ}
    (hb : ∀ b ∈ U, ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) (k : ℕ) :
    DifferentiableOn ℂ (fun b ↦ fourThreeTerm a b n k) U := by
  simp_rw [fourThreeTerm_eq_quotient]
  refine (differentiableOn_const _).mul
      (differentiableOn_ascPochhammer_eval
        (((differentiableOn_const a).sub differentiableOn_id).add (differentiableOn_const 1)) k)
    |>.div ?_ ?_
  · exact (differentiableOn_const _).mul
      (((differentiableOn_ascPochhammer_eval differentiableOn_id k).mul
        (differentiableOn_const _)).mul (differentiableOn_const _))
  · exact fun b hb_mem ↦ fourThreeTerm_denom_ne_zero (hb b hb_mem) ha2 han k

/-- Holomorphy of `fourThreePairSum a b n` in `n` on any open set avoiding lower poles and
satisfying `0 < Re(2b - a + 2n)`. -/
theorem differentiableOn_fourThreePairSum_n {a b : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ n ∈ U, ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0)
    (hconv : ∀ n ∈ U, 0 < (2 * b - a + 2 * n).re) :
    DifferentiableOn ℂ (fun n ↦ fourThreePairSum a b n) U := by
  intro n₀ hn₀
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hU n₀ hn₀
  set δ : ℝ := (2 * b - a + 2 * n₀).re / 2
  have hδ_pos : 0 < δ := half_pos (hconv n₀ hn₀)
  set r : ℝ := min (r₁ / 2) (δ / 4)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (by linarith)
  have hcb_sub : closedBall n₀ r ⊆ U := fun n hn ↦ hr₁ (lt_of_le_of_lt (mem_closedBall.mp hn)
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)))
  let K : Set (ℂ × ℂ × ℂ) := (fun n ↦ (a, b, n)) '' closedBall n₀ r
  have hK : IsCompact K := (isCompact_closedBall n₀ r).image
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hconvK : ∀ p ∈ K, δ ≤ (2 * p.2.1 - p.1 + 2 * p.2.2).re := by
    rintro _ ⟨n, hn, rfl⟩
    have hdist : ‖n - n₀‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hn
    have hre_diff : |n.re - n₀.re| ≤ r := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (n - n₀)).trans hdist
    have h1 : n₀.re - r ≤ n.re := by linarith [(abs_le.mp hre_diff).1]
    have h2 : r ≤ δ / 4 := min_le_right _ _
    dsimp only [δ] at h2 ⊢
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at h2 ⊢
    linarith
  obtain ⟨C, _, hbound⟩ := exists_norm_fourThreePairTerm_le_on_compact hK hδ_pos
    (by rintro _ ⟨_, _, rfl⟩; exact hb)
    (by rintro _ ⟨_, _, rfl⟩; exact ha2)
    (by rintro _ ⟨n, hn, rfl⟩; exact han n (hcb_sub hn))
    hconvK
  have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun n ↦ fourThreeTerm a b n k) (ball n₀ r) := by
    intro k
    simp_rw [fourThreeTerm_eq_quotient]
    refine (((differentiableOn_const _).mul
        (differentiableOn_ascPochhammer_eval differentiableOn_id.neg k)).mul
        (differentiableOn_const _)).mul (differentiableOn_const _)
      |>.div ?_ ?_
    · exact (differentiableOn_const _).mul ((differentiableOn_const _).mul
        (differentiableOn_ascPochhammer_eval
          ((differentiableOn_const _).add differentiableOn_id) k))
    · exact fun n hn ↦
        fourThreeTerm_denom_ne_zero hb ha2 (han n (hcb_sub (ball_subset_closedBall hn))) k
  have hdiff_ball : DifferentiableOn ℂ (fun n ↦ fourThreePairSum a b n) (ball n₀ r) := by
    have heq : (fun n ↦ fourThreePairSum a b n) =
        fun n ↦ ∑' j : ℕ, (fourThreeTerm a b n (2 * j) - fourThreeTerm a b n (2 * j + 1)) := by
      funext n; simp only [fourThreePairSum_def, fourThreePairTerm_def]
    rw [heq]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_mul_add_one_rpow C (s := -1 - δ) (by linarith))
      (fun j ↦ (hterm_diff (2 * j)).sub (hterm_diff (2 * j + 1))) isOpen_ball
      fun j n hn ↦ by
        simpa only [fourThreePairTerm_def] using
          hbound (a, b, n) ⟨n, ball_subset_closedBall hn, rfl⟩ j
  exact (hdiff_ball.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).differentiableWithinAt

/-- Holomorphy of `fourThreePairSum a b n` in `b` on any open set avoiding lower poles and
satisfying `0 < Re(2b - a + 2n)`. -/
theorem differentiableOn_fourThreePairSum_b {a n : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hb : ∀ b ∈ U, ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0)
    (hconv : ∀ b ∈ U, 0 < (2 * b - a + 2 * n).re) :
    DifferentiableOn ℂ (fun b ↦ fourThreePairSum a b n) U := by
  intro b₀ hb₀
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hU b₀ hb₀
  set δ : ℝ := (2 * b₀ - a + 2 * n).re / 2
  have hδ_pos : 0 < δ := half_pos (hconv b₀ hb₀)
  set r : ℝ := min (r₁ / 2) (δ / 4)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (by linarith)
  have hcb_sub : closedBall b₀ r ⊆ U := fun b hb_mem ↦ hr₁ (lt_of_le_of_lt
    (mem_closedBall.mp hb_mem) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)))
  let K : Set (ℂ × ℂ × ℂ) := (fun b ↦ (a, b, n)) '' closedBall b₀ r
  have hK : IsCompact K := (isCompact_closedBall b₀ r).image
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hconvK : ∀ p ∈ K, δ ≤ (2 * p.2.1 - p.1 + 2 * p.2.2).re := by
    rintro _ ⟨b, hb_mem, rfl⟩
    have hdist : ‖b - b₀‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hb_mem
    have hre_diff : |b.re - b₀.re| ≤ r := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (b - b₀)).trans hdist
    have h1 : b₀.re - r ≤ b.re := by linarith [(abs_le.mp hre_diff).1]
    have h2 : r ≤ δ / 4 := min_le_right _ _
    dsimp only [δ] at h2 ⊢
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at h2 ⊢
    linarith
  obtain ⟨C, _, hbound⟩ := exists_norm_fourThreePairTerm_le_on_compact hK hδ_pos
    (by rintro _ ⟨b, hb_mem, rfl⟩; exact hb b (hcb_sub hb_mem))
    (by rintro _ ⟨_, _, rfl⟩; exact ha2)
    (by rintro _ ⟨_, _, rfl⟩; exact han)
    hconvK
  have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun b ↦ fourThreeTerm a b n k) (ball b₀ r) :=
    fun k ↦ differentiableOn_fourThreeTerm_b a n
      (fun b hb_mem ↦ hb b (hcb_sub (ball_subset_closedBall hb_mem))) ha2 han k
  have hdiff_ball : DifferentiableOn ℂ (fun b ↦ fourThreePairSum a b n) (ball b₀ r) := by
    have heq : (fun b ↦ fourThreePairSum a b n) =
        fun b ↦ ∑' j : ℕ, (fourThreeTerm a b n (2 * j) - fourThreeTerm a b n (2 * j + 1)) := by
      funext b; simp only [fourThreePairSum_def, fourThreePairTerm_def]
    rw [heq]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_mul_add_one_rpow C (s := -1 - δ) (by linarith))
      (fun j ↦ (hterm_diff (2 * j)).sub (hterm_diff (2 * j + 1))) isOpen_ball
      fun j b hb_mem ↦ by
        simpa only [fourThreePairTerm_def] using
          hbound (a, b, n) ⟨b, ball_subset_closedBall hb_mem, rfl⟩ j
  exact (hdiff_ball.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).differentiableWithinAt

/-- Holomorphy of `fourThreePairSum a b n` in `a` on any open set avoiding lower poles and
satisfying `0 < Re(2b - a + 2n)`. -/
theorem differentiableOn_fourThreePairSum_a {b n : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0)
    (ha2 : ∀ a ∈ U, ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ a ∈ U, ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0)
    (hconv : ∀ a ∈ U, 0 < (2 * b - a + 2 * n).re) :
    DifferentiableOn ℂ (fun a ↦ fourThreePairSum a b n) U := by
  intro a₀ ha₀
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hU a₀ ha₀
  set δ : ℝ := (2 * b - a₀ + 2 * n).re / 2
  have hδ_pos : 0 < δ := half_pos (hconv a₀ ha₀)
  set r : ℝ := min (r₁ / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hδ_pos)
  have hcb_sub : closedBall a₀ r ⊆ U := fun a ha_mem ↦ hr₁ (lt_of_le_of_lt
    (mem_closedBall.mp ha_mem) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)))
  let K : Set (ℂ × ℂ × ℂ) := (fun a ↦ (a, b, n)) '' closedBall a₀ r
  have hK : IsCompact K := (isCompact_closedBall a₀ r).image
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hconvK : ∀ p ∈ K, δ ≤ (2 * p.2.1 - p.1 + 2 * p.2.2).re := by
    rintro _ ⟨a, ha_mem, rfl⟩
    have hdist : ‖a - a₀‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp ha_mem
    have hre_diff : |a.re - a₀.re| ≤ r := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (a - a₀)).trans hdist
    have h1 : a.re ≤ a₀.re + r := by linarith [(abs_le.mp hre_diff).2]
    have h2 : r ≤ δ / 2 := min_le_right _ _
    dsimp only [δ] at h2 ⊢
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at h2 ⊢
    linarith
  obtain ⟨C, _, hbound⟩ := exists_norm_fourThreePairTerm_le_on_compact hK hδ_pos
    (by rintro _ ⟨_, _, rfl⟩; exact hb)
    (by rintro _ ⟨a, ha_mem, rfl⟩; exact ha2 a (hcb_sub ha_mem))
    (by rintro _ ⟨a, ha_mem, rfl⟩; exact han a (hcb_sub ha_mem))
    hconvK
  have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun a ↦ fourThreeTerm a b n k) (ball a₀ r) := by
    intro k
    simp_rw [fourThreeTerm_eq_quotient]
    refine ((((differentiableOn_ascPochhammer_eval differentiableOn_id k).mul
        (differentiableOn_const _)).mul
        (differentiableOn_ascPochhammer_eval
          ((differentiableOn_id.div_const 2).add (differentiableOn_const 1)) k)).mul
        (differentiableOn_ascPochhammer_eval
          ((differentiableOn_id.sub (differentiableOn_const b)).add (differentiableOn_const 1)) k))
      |>.div ?_ ?_
    · exact (differentiableOn_const _).mul
        (((differentiableOn_const _).mul
          (differentiableOn_ascPochhammer_eval (differentiableOn_id.div_const 2) k)).mul
          (differentiableOn_ascPochhammer_eval
            (((differentiableOn_const 1).add differentiableOn_id).add
              (differentiableOn_const n)) k))
    · exact fun a ha_mem ↦ fourThreeTerm_denom_ne_zero hb
        (ha2 a (hcb_sub (ball_subset_closedBall ha_mem)))
        (han a (hcb_sub (ball_subset_closedBall ha_mem))) k
  have hdiff_ball : DifferentiableOn ℂ (fun a ↦ fourThreePairSum a b n) (ball a₀ r) := by
    have heq : (fun a ↦ fourThreePairSum a b n) =
        fun a ↦ ∑' j : ℕ, (fourThreeTerm a b n (2 * j) - fourThreeTerm a b n (2 * j + 1)) := by
      funext a; simp only [fourThreePairSum_def, fourThreePairTerm_def]
    rw [heq]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_mul_add_one_rpow C (s := -1 - δ) (by linarith))
      (fun j ↦ (hterm_diff (2 * j)).sub (hterm_diff (2 * j + 1))) isOpen_ball
      fun j a ha_mem ↦ by
        simpa only [fourThreePairTerm_def] using
          hbound (a, b, n) ⟨a, ball_subset_closedBall ha_mem, rfl⟩ j
  exact (hdiff_ball.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).differentiableWithinAt

end Papers.arxiv_2212_13305
