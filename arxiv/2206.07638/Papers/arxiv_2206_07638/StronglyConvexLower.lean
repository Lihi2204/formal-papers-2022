module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Mishchenko, Francis Bach,
   Mathieu Even, Blake Woodworth, "Asynchronous SGD Beats Minibatch SGD Under Arbitrary Delays",
   arXiv:2206.07638, https://arxiv.org/abs/2206.07638. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07638.WeightedResidual
public import Papers.arxiv_2206_07638.QuadraticWitness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Positivity

/-!
# Strongly Convex Weighted Stepsize Lower Bound (Lemma 6) and Sign Counterexample

Proves **Lemma 6**:
`max (K * γ_max / 42) ((γ_max / 7) * exp (K * μ * γ_max / 504)) ≤ ∑_{k=1}^K γ̂_k * P̂_k`
for any weight exponent `μ / 2 ≤ r ≤ μ`, together with the concrete non-degenerate witness
`not_gammaP_lower_bound_of_neg_exp` demonstrating that the negative-exponent weight
`P̂_k^{(-)} = exp (-μ ∑_{j=1}^k γ̂_j)` printed on line 1039 of `submission.tex` falsifies
Lemma 6.

## Main declarations

- `Papers.arxiv_2206_07638.strongly_convex_gammaP_lower_bound`: Lemma 6 for `μ / 2 ≤ r ≤ μ`.
- `Papers.arxiv_2206_07638.not_gammaP_lower_bound_of_neg_exp`: concrete counterexample to the
  negative-exponent weight typo.

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Appendix D.2,  (lines 956–1004):
  `strongly_convex_gammaP_lower_bound`, `not_gammaP_lower_bound_of_neg_exp`.
-/

public section

open MeasureTheory ProbabilityTheory Finset BigOperators
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_07638

private lemma three_sevenths_le_exp_neg_three_fourths :
    (3 : ℝ) / 7 ≤ Real.exp (-((3 : ℝ) / 4)) := by
  have hexp_le : Real.exp ((3 : ℝ) / 4) ≤ 7 / 3 := by
    have h4 : Real.exp 3 ≤ 21 := by
      have he := Real.exp_one_lt_d9
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have hpow : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
      nlinarith [hpow]
    have h4p : (Real.exp ((3 : ℝ) / 4)) ^ 4 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h73p : (7 / 3 : ℝ) ^ 4 = 2401 / 81 := by norm_num
    by_contra hlt
    have hgt : 7 / 3 < Real.exp ((3 : ℝ) / 4) := lt_of_not_ge hlt
    have hpow := pow_lt_pow_left₀ hgt (by norm_num) (by decide : 4 ≠ 0)
    rw [h4p, h73p] at hpow
    linarith
  rw [Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)

private theorem strongly_convex_prefix_stepsize_lower_bound
    {M : ℕ} [NeZero M] {K J : ℕ} (hJK : J ≤ K) (hK : 1 ≤ K)
    {L μ B σ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hB : 0 < B) (hσ : 0 < σ)
    (w : ℕ → Fin M) :
    ((J : ℝ) - (M : ℝ)) * stronglyConvexStepMax M K L μ B σ / 14 ≤
      ∑ k ∈ Finset.Icc 1 J, hatStepSize w K (stronglyConvexStepRule K L μ B σ w) k := by
  set γm := stronglyConvexStepMax M K L μ B σ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hγm_nn : 0 ≤ γm := (stronglyConvexStepMax_pos (NeZero.pos M) hK hL hμ hB hσ).le
  have hγm_4ML : γm ≤ 1 / (4 * (M : ℝ) * L) := by
    dsimp only [γm]; rw [stronglyConvexStepMax_def]
    exact (min_le_left _ _).trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hsmall : ∀ n, truncDelay w K n ≤ 3 * M →
      γm / 7 ≤ stronglyConvexStepRule K L μ B σ w n := fun n hn ↦ by
    rw [stronglyConvexStepRule_def]
    refine le_min ?_ (by linarith)
    have hτ_pos : (0 : ℝ) < (truncDelay w K n : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K n)
    have hτ_le : (truncDelay w K n : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hn
    have hexp_ge : (3 : ℝ) / 7 ≤
        Real.exp (-μ * (truncDelay w K n : ℝ) / (4 * (M : ℝ) * L)) := by
      refine three_sevenths_le_exp_neg_three_fourths.trans ?_
      rw [Real.exp_le_exp]
      have h1 : μ * (truncDelay w K n : ℝ) ≤ 3 * (M : ℝ) * L := by
        calc μ * (truncDelay w K n : ℝ) ≤ L * (3 * (M : ℝ)) :=
              mul_le_mul hμL hτ_le (Nat.cast_nonneg _) hL.le
          _ = 3 * (M : ℝ) * L := by ring
      rw [le_div_iff₀ (by positivity : 0 < 4 * (M : ℝ) * L)]
      linarith
    have hden : 1 / (12 * (M : ℝ) * L) ≤ 1 / (4 * L * (truncDelay w K n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hnum : (3 : ℝ) / 7 * (1 / (12 * (M : ℝ) * L)) ≤
        Real.exp (-μ * (truncDelay w K n : ℝ) / (4 * (M : ℝ) * L)) /
          (4 * L * (truncDelay w K n : ℝ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hexp_ge (by simpa [one_div] using hden) (by positivity) (by positivity)
    have hleft : γm / 7 ≤ (3 : ℝ) / 7 * (1 / (12 * (M : ℝ) * L)) := by
      have : γm / 7 = (3 / 7 : ℝ) * (γm / 3) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc γm / 3 ≤ (1 / (4 * (M : ℝ) * L)) / 3 := div_le_div_of_nonneg_right hγm_4ML (by norm_num)
        _ = 1 / (12 * (M : ℝ) * L) := by ring
    exact hleft.trans hnum
  rcases lt_or_ge J M with hJM | hMJ
  · have hneg : ((J : ℝ) - (M : ℝ)) * γm / 14 ≤ 0 := by
      have : (J : ℝ) - (M : ℝ) < 0 := sub_neg.mpr (by exact_mod_cast hJM)
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg this.le hγm_nn)
        (by norm_num)
    exact hneg.trans (Finset.sum_nonneg fun k _ ↦ by
      rw [hatStepSize_def]
      exact stronglyConvexStepRule_nonneg K hL.le hμ.le hB.le hσ.le w _)
  · set C := (Finset.Icc 1 J).filter
      (fun n ↦ 0 < prevIter w n (w n) ∧ iterDelay w n ≤ 3 * M)
    have hsum_ge : (C.card : ℝ) * (γm / 7) ≤
        ∑ k ∈ Finset.Icc 1 J, hatStepSize w K (stronglyConvexStepRule K L μ B σ w) k := by
      calc (C.card : ℝ) * (γm / 7) = ∑ _n ∈ C, (γm / 7) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ C, stronglyConvexStepRule K L μ B σ w n :=
            Finset.sum_le_sum fun n hn ↦ by
              simp only [C, Finset.mem_filter, Finset.mem_Icc] at hn
              exact hsmall n (by
                rw [truncDelay_eq_iterDelay w hn.1.1 (hn.1.2.trans hJK)]; exact hn.2.2)
        _ ≤ ∑ n ∈ (Finset.Icc 1 J).filter (fun n ↦ 0 < prevIter w n (w n)),
              stronglyConvexStepRule K L μ B σ w n :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun n hn ↦ by simp only [C, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
              (fun n _ _ ↦ stronglyConvexStepRule_nonneg K hL.le hμ.le hB.le hσ.le w n)
        _ ≤ ∑ k ∈ Finset.Icc 1 J,
              hatStepSize w K (stronglyConvexStepRule K L μ B σ w) k := by
            set P := (Finset.Icc 1 J).filter (fun n ↦ 0 < prevIter w n (w n))
            have hP_inj : ∀ n₁ ∈ P, ∀ n₂ ∈ P,
                prevIter w n₁ (w n₁) = prevIter w n₂ (w n₂) → n₁ = n₂ := by
              intro n₁ hn₁ n₂ hn₂ heq
              simp only [P, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
              have hw1 : w (prevIter w n₁ (w n₁)) = w n₁ := worker_prevIter_of_pos w hn₁.2
              have hw2 : w (prevIter w n₂ (w n₂)) = w n₂ := worker_prevIter_of_pos w hn₂.2
              have h1 := (nextIter_eq_of_prevIter_eq (K := K) w hn₁.2
                (hn₁.1.2.trans (hJK.trans (Nat.le_succ K))) rfl).1
              have h2 := (nextIter_eq_of_prevIter_eq (K := K) w hn₂.2
                (hn₂.1.2.trans (hJK.trans (Nat.le_succ K))) rfl).1
              rw [nextIter_self w (hn₁.1.2.trans hJK)] at h1
              rw [nextIter_self w (hn₂.1.2.trans hJK)] at h2
              rw [heq] at hw1
              have hnext12 : nextIter w K (prevIter w n₁ (w n₁) + 1) (w (prevIter w n₁ (w n₁))) =
                  nextIter w K (prevIter w n₂ (w n₂) + 1) (w (prevIter w n₂ (w n₂))) := by
                rw [heq]
              exact h1.trans (hnext12.trans h2.symm)
            have hP_eq : ∑ n ∈ P, stronglyConvexStepRule K L μ B σ w n =
                ∑ k ∈ P.image (fun n ↦ prevIter w n (w n)),
                  hatStepSize w K (stronglyConvexStepRule K L μ B σ w) k := by
              symm
              refine Finset.sum_image' _ fun n hn ↦ ?_
              have hn' := hn
              simp only [P, Finset.mem_filter, Finset.mem_Icc] at hn'
              set k := prevIter w n (w n)
              have hwk : w k = w n := worker_prevIter_of_pos w hn'.2
              have hnext := (nextIter_eq_of_prevIter_eq (K := K) w hn'.2
                (hn'.1.2.trans (hJK.trans (Nat.le_succ K))) rfl).1
              have hself : nextIter w K n (w n) = n := nextIter_self w (hn'.1.2.trans hJK)
              have hsum_single : ∑ m ∈ P with prevIter w m (w m) = k,
                  stronglyConvexStepRule K L μ B σ w m =
                  stronglyConvexStepRule K L μ B σ w n := by
                rw [Finset.sum_eq_single n]
                · intro m hm hmn
                  simp only [Finset.mem_filter] at hm
                  exact absurd (hP_inj m hm.1 n hn hm.2) hmn
                · intro hnot
                  exact absurd (Finset.mem_filter.mpr ⟨hn, rfl⟩)
                    (by simpa [k] using hnot)
              have hnext_w : nextIter w K (k + 1) (w k) = n := hnext.symm.trans hself
              rw [hsum_single, hatStepSize_def, hnext_w]
            rw [hP_eq]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ by
              rw [hatStepSize_def]
              exact stronglyConvexStepRule_nonneg K hL.le hμ.le hB.le hσ.le w _)
            intro k hk
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
            simp only [P, Finset.mem_filter, Finset.mem_Icc] at hn
            exact Finset.mem_Icc.mpr ⟨hn.2, (prevIter_lt w hn.1.1 (w n)).le.trans hn.1.2⟩
    have hcard_nat : J - M ≤ 2 * C.card := by
      have hcard := card_prefix_small_delay_ge w J
      dsimp only at hcard
      change J - M - min (J / 3) (J - 3 * M) ≤ C.card at hcard
      omega
    have hcard_real : ((J : ℝ) - (M : ℝ)) / 2 ≤ (C.card : ℝ) := by
      have h1 : (J : ℝ) - (M : ℝ) ≤ 2 * (C.card : ℝ) := by
        rw [← Nat.cast_sub hMJ]
        exact_mod_cast hcard_nat
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcard_real
      (div_nonneg hγm_nn (by norm_num : (0 : ℝ) ≤ 7))
    linarith [hmul, hsum_ge]

/-- **Lemma 6**: for any worker schedule `w`, `3 * M ≤ K`,
`0 < μ ≤ L`, `0 < B`, `0 < σ`, and any weight exponent `r` with `μ / 2 ≤ r`,
`max (K * γ_max / 42) ((γ_max / 7) * exp (K * μ * γ_max / 504)) ≤ ∑_{k=1}^K γ̂_k * P̂_k`.
In particular `r = μ` gives the exact stated bound, and `r = μ / 2` gives the bound needed for
Theorem 3.2 with `P̂_k = exp ((μ / 2) * ∑_{j=1}^k γ̂_j)`. -/
theorem strongly_convex_gammaP_lower_bound
    {M : ℕ} [NeZero M] (w : ℕ → Fin M) {K : ℕ} (hMK : 3 * M ≤ K)
    {L μ B σ r : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hB : 0 < B) (hσ : 0 < σ)
    (hr_lo : μ / 2 ≤ r) :
    let γm := stronglyConvexStepMax M K L μ B σ
    let γHat := hatStepSize w K (stronglyConvexStepRule K L μ B σ w)
    max ((K : ℝ) * γm / 42) ((γm / 7) * Real.exp ((K : ℝ) * μ * γm / 504)) ≤
      ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k := by
  classical
  set γm := stronglyConvexStepMax M K L μ B σ
  set γ := stronglyConvexStepRule K L μ B σ w
  set γHat := hatStepSize w K γ
  have hM1 : 1 ≤ M := NeZero.pos M
  have hK : 1 ≤ K := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hγm_pos : 0 < γm := stronglyConvexStepMax_pos hM1 hK hL hμ hB hσ
  have hr0 : 0 ≤ r := (div_pos hμ zero_lt_two).le.trans hr_lo
  have hγ_nn : ∀ n, 0 ≤ γ n := stronglyConvexStepRule_nonneg K hL.le hμ.le hB.le hσ.le w
  have hγHat_nn : ∀ k, 0 ≤ γHat k := fun k ↦ by
    dsimp only [γHat]; rw [hatStepSize_def]; exact hγ_nn _
  have hγm_4ML : γm ≤ 1 / (4 * (M : ℝ) * L) := by
    dsimp only [γm]; rw [stronglyConvexStepMax_def]
    exact (min_le_left _ _).trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hsmall : ∀ n, truncDelay w K n ≤ 3 * M → γm / 7 ≤ γ n := fun n hn ↦ by
    dsimp only [γ]; rw [stronglyConvexStepRule_def]
    refine le_min ?_ (by linarith)
    have hτ_pos : (0 : ℝ) < (truncDelay w K n : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K n)
    have hτ_le : (truncDelay w K n : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hn
    have hexp_ge : (3 : ℝ) / 7 ≤
        Real.exp (-μ * (truncDelay w K n : ℝ) / (4 * (M : ℝ) * L)) := by
      refine three_sevenths_le_exp_neg_three_fourths.trans ?_
      rw [Real.exp_le_exp]
      have h1 : μ * (truncDelay w K n : ℝ) ≤ 3 * (M : ℝ) * L :=
        (mul_le_mul hμL hτ_le (Nat.cast_nonneg _) hL.le).trans_eq (by ring)
      rw [le_div_iff₀ (by positivity : 0 < 4 * (M : ℝ) * L)]
      linarith
    have hden : 1 / (12 * (M : ℝ) * L) ≤ 1 / (4 * L * (truncDelay w K n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hnum : (3 : ℝ) / 7 * (1 / (12 * (M : ℝ) * L)) ≤
        Real.exp (-μ * (truncDelay w K n : ℝ) / (4 * (M : ℝ) * L)) /
          (4 * L * (truncDelay w K n : ℝ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hexp_ge (by simpa [one_div] using hden) (by positivity) (by positivity)
    have hleft : γm / 7 ≤ (3 : ℝ) / 7 * (1 / (12 * (M : ℝ) * L)) := by
      have : γm / 7 = (3 / 7 : ℝ) * (γm / 3) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc γm / 3 ≤ (1 / (4 * (M : ℝ) * L)) / 3 := div_le_div_of_nonneg_right hγm_4ML (by norm_num)
        _ = 1 / (12 * (M : ℝ) * L) := by ring
    exact hleft.trans hnum
  set C1 := (Finset.Ico 1 K).filter (fun n ↦ 0 < prevIter w n (w n) ∧ iterDelay w n ≤ 3 * M)
  set C2 := Finset.univ.filter (fun m : Fin M ↦ 0 < prevIter w K m ∧ workerDelay w K m ≤ 3 * M)
  have hsum_Icc_split : ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k =
      (∑ k ∈ Finset.Ico 1 K, γ (nextIter w K (k + 1) (w k)) * hatWeight r γHat k) +
        γHat K * hatWeight r γHat K := by
    have hIcc : Finset.Icc 1 K = insert K (Finset.Ico 1 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [γHat]; rw [hatStepSize_def]
  have hpart_eq := sum_Ico_eq_completed_add_active w hK (fun k n ↦ γ n * hatWeight r γHat k)
  have hC1_le : (∑ n ∈ C1, (γm / 7) * hatWeight r γHat (prevIter w n (w n))) ≤
      ∑ n ∈ (Finset.Ico 1 K).filter (fun n ↦ 0 < prevIter w n (w n)),
        γ n * hatWeight r γHat (prevIter w n (w n)) := by
    calc _ ≤ ∑ n ∈ C1, γ n * hatWeight r γHat (prevIter w n (w n)) :=
          Finset.sum_le_sum fun n hn ↦ by
            simp only [C1, Finset.mem_filter, Finset.mem_Ico] at hn
            refine mul_le_mul_of_nonneg_right (hsmall n ?_) (hatWeight_pos _ _ _).le
            rw [truncDelay_eq_iterDelay w hn.1.1 hn.1.2.le]; exact hn.2.2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn ↦ by simp only [C1, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
            (fun n _ _ ↦ mul_nonneg (hγ_nn n) (hatWeight_pos _ _ _).le)
  have hC2_le : (∑ m ∈ C2, (γm / 7) * hatWeight r γHat (prevIter w K m)) ≤
      ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ 0 < prevIter w K m),
        γ (nextIter w K K m) * hatWeight r γHat (prevIter w K m) := by
    calc _ ≤ ∑ m ∈ C2, γ (nextIter w K K m) * hatWeight r γHat (prevIter w K m) :=
          Finset.sum_le_sum fun m hm ↦ by
            simp only [C2, Finset.mem_filter] at hm
            refine mul_le_mul_of_nonneg_right (hsmall _ ?_) (hatWeight_pos _ _ _).le
            rw [truncDelay_nextIter_horizon w hK hm.2.1]; exact hm.2.2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ by simp only [C2, Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩)
            (fun m _ _ ↦ mul_nonneg (hγ_nn _) (hatWeight_pos _ _ _).le)
  have hK_le : (γm / 7) * hatWeight r γHat K ≤ γHat K * hatWeight r γHat K :=
    mul_le_mul_of_nonneg_right
      (by
        dsimp only [γHat]; rw [hatStepSize_def]
        exact hsmall _ (by rw [truncDelay_nextIter_succ_self w hK]; omega))
      (hatWeight_pos _ _ _).le
  set S1 : Finset ℕ := C1.image (fun n ↦ prevIter w n (w n))
  set S2 : Finset ℕ := C2.image (fun m ↦ prevIter w K m)
  have hS1_sub : S1 ⊆ Finset.Ico 1 K := fun k hk ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    simp only [C1, Finset.mem_filter, Finset.mem_Ico] at hn
    exact Finset.mem_Ico.mpr ⟨hn.2.1, (prevIter_lt w hn.1.1 (w n)).trans hn.1.2⟩
  have hS2_sub : S2 ⊆ Finset.Ico 1 K := fun k hk ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    simp only [C2, Finset.mem_filter] at hm
    exact Finset.mem_Ico.mpr ⟨hm.2.1, prevIter_lt w hK m⟩
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk1
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hk2
    simp only [C1, Finset.mem_filter, Finset.mem_Ico] at hn
    simp only [C2, Finset.mem_filter] at hm
    have hw1 : w (prevIter w n (w n)) = w n := worker_prevIter_of_pos w hn.2.1
    have hw2 : w (prevIter w K m) = m := worker_prevIter_of_pos w hm.2.1
    have h1 := (nextIter_eq_of_prevIter_eq (K := K) w hn.2.1
      (hn.1.2.le.trans (Nat.le_succ K)) rfl).1
    have h2 := (nextIter_eq_of_prevIter_eq (K := K) w hm.2.1 (Nat.le_succ K) rfl).1
    have hn_self : nextIter w K n (w n) = n := nextIter_self w hn.1.2.le
    have hnext_eq : nextIter w K (prevIter w n (w n) + 1) (w (prevIter w n (w n))) =
        nextIter w K (prevIter w K m + 1) (w (prevIter w K m)) := by rw [heq]
    have hK_le_n := le_nextIter w K K m
    omega
  have hC1_inj : ∀ n₁ ∈ C1, ∀ n₂ ∈ C1,
      prevIter w n₁ (w n₁) = prevIter w n₂ (w n₂) → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [C1, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have h1 := (nextIter_eq_of_prevIter_eq (K := K) w hn₁.2.1
      (hn₁.1.2.le.trans (Nat.le_succ K)) rfl).1
    have h2 := (nextIter_eq_of_prevIter_eq (K := K) w hn₂.2.1
      (hn₂.1.2.le.trans (Nat.le_succ K)) rfl).1
    rw [nextIter_self w hn₁.1.2.le] at h1
    rw [nextIter_self w hn₂.1.2.le] at h2
    have hnext : nextIter w K (prevIter w n₁ (w n₁) + 1) (w (prevIter w n₁ (w n₁))) =
        nextIter w K (prevIter w n₂ (w n₂) + 1) (w (prevIter w n₂ (w n₂))) := by rw [heq]
    exact h1.trans (hnext.trans h2.symm)
  have hS1_eq : ∑ n ∈ C1, (γm / 7) * hatWeight r γHat (prevIter w n (w n)) =
      ∑ k ∈ S1, (γm / 7) * hatWeight r γHat k := by
    symm
    exact Finset.sum_image fun n₁ hn₁ n₂ hn₂ heq ↦ hC1_inj n₁ hn₁ n₂ hn₂ heq
  have hS2_eq : ∑ m ∈ C2, (γm / 7) * hatWeight r γHat (prevIter w K m) =
      ∑ k ∈ S2, (γm / 7) * hatWeight r γHat k := by
    symm
    refine Finset.sum_image fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
    simp only [C2, Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
    exact prevIter_injective_of_pos w hm₁.2.1 heq
  set S := insert K (S1 ∪ S2)
  have hK_not_S12 : K ∉ S1 ∪ S2 := fun hmem ↦ by
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact absurd (Finset.mem_Ico.mp (hS1_sub h1)).2 (lt_irrefl K)
    · exact absurd (Finset.mem_Ico.mp (hS2_sub h2)).2 (lt_irrefl K)
  have hS_sub : S ⊆ Finset.Icc 1 K := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk12
    · exact Finset.mem_Icc.mpr ⟨hK, le_rfl⟩
    · rcases Finset.mem_union.mp hk12 with h1 | h2
      · have h := Finset.mem_Ico.mp (hS1_sub h1); exact Finset.mem_Icc.mpr ⟨h.1, h.2.le⟩
      · have h := Finset.mem_Ico.mp (hS2_sub h2); exact Finset.mem_Icc.mpr ⟨h.1, h.2.le⟩
  have hS_card : K - 1 - min (K / 3) (K - 3 * M) + 1 ≤ S.card := by
    have hcard_comb := card_completed_add_active_small_delay_ge w hK
    change K - 1 - min (K / 3) (K - 3 * M) ≤ C1.card + C2.card at hcard_comb
    have hS1_c : S1.card = C1.card := Finset.card_image_of_injOn fun n₁ hn₁ n₂ hn₂ heq ↦
      hC1_inj n₁ hn₁ n₂ hn₂ heq
    have hS2_c : S2.card = C2.card := Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq ↦ by
      simp only [C2, Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
      exact prevIter_injective_of_pos w hm₁.2.1 heq
    rw [Finset.card_insert_of_notMem hK_not_S12, Finset.card_union_of_disjoint hdisj12,
      hS1_c, hS2_c]
    omega
  have hsum_S_le : (γm / 7) * ∑ k ∈ S, hatWeight r γHat k ≤
      ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k := by
    calc (γm / 7) * ∑ k ∈ S, hatWeight r γHat k
        = ∑ k ∈ S, (γm / 7) * hatWeight r γHat k := Finset.mul_sum _ _ _
      _ = (∑ k ∈ S1, (γm / 7) * hatWeight r γHat k) +
            (∑ k ∈ S2, (γm / 7) * hatWeight r γHat k) +
            (γm / 7) * hatWeight r γHat K := by
          rw [Finset.sum_insert hK_not_S12, Finset.sum_union hdisj12]; ring
      _ ≤ _ := by linarith [hC1_le, hC2_le, hK_le, hpart_eq, hsum_Icc_split, hS1_eq, hS2_eq]
  set m_card := S.card
  have hm_card_ge_two_thirds : (2 * K) / 3 ≤ m_card := by
    have h := hS_card; omega
  have hprefix_le_S : ∑ k ∈ Finset.Icc 1 m_card, hatWeight r γHat k ≤
      ∑ k ∈ S, hatWeight r γHat k := by
    set A := Finset.Icc 1 m_card \ S
    set B := S \ Finset.Icc 1 m_card
    have hAB_card : A.card = B.card := by
      have h1 : (Finset.Icc 1 m_card ∩ S).card + A.card = (Finset.Icc 1 m_card).card :=
        Finset.card_inter_add_card_sdiff _ _
      have h2 : (Finset.Icc 1 m_card ∩ S).card + B.card = S.card := by
        rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff _ _
      have hcard_Icc : (Finset.Icc 1 m_card).card = m_card := by rw [Nat.card_Icc]; omega
      omega
    have hsplit1 : ∑ k ∈ Finset.Icc 1 m_card, hatWeight r γHat k =
        (∑ k ∈ Finset.Icc 1 m_card ∩ S, hatWeight r γHat k) + ∑ k ∈ A, hatWeight r γHat k := by
      rw [← Finset.sum_inter_add_sum_sdiff (Finset.Icc 1 m_card) S]
    have hsplit2 : ∑ k ∈ S, hatWeight r γHat k =
        (∑ k ∈ Finset.Icc 1 m_card ∩ S, hatWeight r γHat k) + ∑ k ∈ B, hatWeight r γHat k := by
      rw [← Finset.sum_inter_add_sum_sdiff S (Finset.Icc 1 m_card), Finset.inter_comm]
    have hAB : ∑ k ∈ A, hatWeight r γHat k ≤ ∑ k ∈ B, hatWeight r γHat k := by
      calc ∑ k ∈ A, hatWeight r γHat k
          ≤ ∑ _k ∈ A, hatWeight r γHat m_card :=
            Finset.sum_le_sum fun k hk ↦ hatWeight_mono hr0 hγHat_nn
              (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).2
        _ = (A.card : ℝ) * hatWeight r γHat m_card := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (B.card : ℝ) * hatWeight r γHat m_card := by rw [hAB_card]
        _ = ∑ _k ∈ B, hatWeight r γHat m_card := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ B, hatWeight r γHat k :=
            Finset.sum_le_sum fun k hk ↦ by
              have hkB := Finset.mem_sdiff.mp hk
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (hS_sub hkB.1)).1
              have hm_le_k : m_card ≤ k := by
                by_contra hlt
                exact hkB.2 (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
              exact hatWeight_mono hr0 hγHat_nn hm_le_k
    linarith [hsplit1, hsplit2, hAB]
  have hlinear : (K : ℝ) * γm / 42 ≤ ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k := by
    have hm_real : (2 * (K : ℝ)) / 3 ≤ (m_card : ℝ) := by
      have hnat : 2 * K ≤ 3 * m_card := by omega
      have hreal : (2 * (K : ℝ)) ≤ 3 * (m_card : ℝ) := by exact_mod_cast hnat
      linarith
    have hsum1 : (m_card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m_card, hatWeight r γHat k := by
      calc (m_card : ℝ) = ∑ _k ∈ Finset.Icc 1 m_card, (1 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
        _ ≤ ∑ k ∈ Finset.Icc 1 m_card, hatWeight r γHat k :=
            Finset.sum_le_sum fun k _ ↦ hatWeight_ge_one hr0 hγHat_nn k
    have h1 := mul_le_mul_of_nonneg_left (hm_real.trans (hsum1.trans hprefix_le_S))
      (div_nonneg hγm_pos.le (by norm_num : (0 : ℝ) ≤ 7))
    have heq : (γm / 7) * (2 * (K : ℝ) / 3) = (K : ℝ) * γm / 42 * 4 := by ring
    have hnonneg : 0 ≤ (K : ℝ) * γm / 42 := by positivity
    linarith [h1, heq, hsum_S_le, hnonneg]
  have hexponential :
      (γm / 7) * Real.exp ((K : ℝ) * μ * γm / 504) ≤
        ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k := by
    set k0 := (2 * K) / 3
    have hk0_le_m : k0 ≤ m_card := hm_card_ge_two_thirds
    have hk0_le_K : k0 ≤ K := by omega
    have hk0_pos : 1 ≤ k0 := by omega
    have hk0_mem : k0 ∈ Finset.Icc 1 m_card := Finset.mem_Icc.mpr ⟨hk0_pos, hk0_le_m⟩
    have hsingle : hatWeight r γHat k0 ≤ ∑ k ∈ Finset.Icc 1 m_card, hatWeight r γHat k :=
      Finset.single_le_sum (f := fun k ↦ hatWeight r γHat k)
        (fun k _ ↦ (hatWeight_pos r γHat k).le) hk0_mem
    have hpref_k0 : ((k0 : ℝ) - (M : ℝ)) * γm / 14 ≤ ∑ j ∈ Finset.Icc 1 k0, γHat j :=
      strongly_convex_prefix_stepsize_lower_bound hk0_le_K hK hL hμ hμL hB hσ w
    have hgap9 : (K : ℝ) / 9 ≤ (k0 : ℝ) - (M : ℝ) := by
      have hnat : K ≤ 9 * (k0 - M) := by omega
      have hcast : (K : ℝ) ≤ 9 * ((k0 - M : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega)] at hcast
      linarith
    have hexp_arg : (K : ℝ) * μ * γm / 504 ≤ r * ∑ j ∈ Finset.Icc 1 k0, γHat j := by
      have h1 : (K : ℝ) * γm / 126 ≤ ∑ j ∈ Finset.Icc 1 k0, γHat j := by
        calc (K : ℝ) * γm / 126 = ((K : ℝ) / 9) * γm / 14 := by ring
          _ ≤ ((k0 : ℝ) - (M : ℝ)) * γm / 14 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgap9 hγm_pos.le) (by norm_num)
          _ ≤ ∑ j ∈ Finset.Icc 1 k0, γHat j := hpref_k0
      have h2 := mul_le_mul hr_lo h1 (by positivity) hr0
      calc (K : ℝ) * μ * γm / 504 ≤ (K : ℝ) * μ * γm / 252 := by
            have : 0 ≤ (K : ℝ) * μ * γm := by positivity
            linarith
        _ = (μ / 2) * ((K : ℝ) * γm / 126) := by ring
        _ ≤ r * ∑ j ∈ Finset.Icc 1 k0, γHat j := h2
    have hexp_le : Real.exp ((K : ℝ) * μ * γm / 504) ≤ hatWeight r γHat k0 := by
      rw [hatWeight_def, Real.exp_le_exp]; exact hexp_arg
    exact (mul_le_mul_of_nonneg_left (hexp_le.trans (hsingle.trans hprefix_le_S))
      (div_nonneg hγm_pos.le (by norm_num : (0 : ℝ) ≤ 7))).trans hsum_S_le
  exact max_le hlinear hexponential

/-- **Source-errata counterexample (`README.md#formalization-notes`)**: in
`submission.tex` (line 1039), the strongly convex weight is written
with a negative exponent `P̂_k^{(-)} = exp (-μ * ∑_{j=1}^k γ̂_j) = hatWeight (-μ) γHat k`. On a
concrete non-degenerate `AsyncSGDModel` constructed via `exists_quadratic_asyncSGD_witness`
(`M = 2`, `L = μ = 1`, `σ = 1`, `K = 200000`, `B = Real.exp 60`), `hatWeight (-μ) γHat k ≤ 1`
fails Lemma 6 (, line 959) strictly. -/
theorem not_gammaP_lower_bound_of_neg_exp :
    ∃ (Ω Ξ : Type) (mΩ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (mE : MeasurableSpace (EuclideanSpace ℝ (Fin 2)))
      (_ : @BorelSpace (EuclideanSpace ℝ (Fin 2)) _ mE)
      (S : @AsyncSGDModel Ω Ξ (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ mE _ P _ 2 _)
      (xStar : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (L μ B : ℝ),
      1 ≤ K ∧ 3 * 2 ≤ K ∧ 0 < L ∧ 0 < μ ∧ μ ≤ L ∧ 0 < B ∧ 0 < S.σ ∧
      TauCeti.HasLipschitzGrad L quadObj S.gradF ∧
      StrongConvexOn Set.univ μ quadObj ∧
      IsMinOn quadObj Set.univ xStar ∧
      S.stepRule = stronglyConvexStepRule K L μ B S.σ ∧
      ∀ ω,
        ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight (-μ) (S.γHat K ω) k <
          max ((K : ℝ) * stronglyConvexStepMax 2 K L μ B S.σ / 42)
            ((stronglyConvexStepMax 2 K L μ B S.σ / 7) *
              Real.exp ((K : ℝ) * μ * stronglyConvexStepMax 2 K L μ B S.σ / 504)) := by
  let K : ℕ := 200000
  let L : ℝ := 1
  let μ : ℝ := 1
  let B : ℝ := Real.exp 60
  let σ : ℝ := 1
  let γm := stronglyConvexStepMax 2 K L μ B σ
  have hL : 0 < L := zero_lt_one
  have hμ : 0 < μ := zero_lt_one
  have hB : 0 < B := Real.exp_pos 60
  have hσ : 0 < σ := zero_lt_one
  have hK1 : 1 ≤ K := by decide
  obtain ⟨Ω, mΩ, P, _, mE, _, S, _, hsmooth, hstrong, _, hmin, _, hstep_eq, _, hσ_eq, _, _, _, _⟩ :=
    exists_quadratic_asyncSGD_witness (stronglyConvexStepRule K L μ B σ) γm
      (stronglyConvexStepRule_measurable K L μ B σ)
      (fun w k ↦ stronglyConvexStepRule_nonneg K hL.le hμ.le hB.le hσ.le w k)
      (fun w k ↦ (stronglyConvexStepRule_le K L μ B σ w k).2.1)
  have hlog_ge : 120 ≤ Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) := by
    have h120 : Real.exp 120 ≤ Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2 := by
      have hB2 : B ^ 2 = Real.exp 120 := by
        dsimp only [B]; rw [← Real.exp_nat_mul]; norm_num
      have hK2 : (1 : ℝ) ≤ μ ^ 2 * (K : ℝ) ^ 2 / σ ^ 2 := by
        dsimp only [μ, σ, K]; norm_num
      calc Real.exp 120 = 1 * Real.exp 120 := by ring
        _ ≤ (μ ^ 2 * (K : ℝ) ^ 2 / σ ^ 2) * Real.exp 120 :=
            mul_le_mul_of_nonneg_right hK2 (Real.exp_pos _).le
        _ ≤ Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2 := by
            rw [← hB2]; linarith [(Real.exp_pos (1 : ℝ)).le, show (μ ^ 2 * (K : ℝ) ^ 2 / σ ^ 2) *
              B ^ 2 = μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2 by ring]
    calc (120 : ℝ) = Real.log (Real.exp 120) := (Real.log_exp 120).symm
      _ ≤ Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) :=
          Real.log_le_log (Real.exp_pos 120) h120
  have hγm_eq : γm = 1 / 16 := by
    have h1 : (1 : ℝ) / (8 * ((2 : ℕ) : ℝ) * L) = 1 / 16 := by dsimp only [L]; norm_num
    have h2 : (1 : ℝ) / (8 * ((2 : ℕ) : ℝ) * L) ≤
        504 * Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) / (μ * (K : ℝ)) := by
      rw [h1]
      have hnum : (1 : ℝ) / 16 ≤ 504 * 120 / (1 * 200000) := by norm_num
      refine hnum.trans ?_
      have hmul : 504 * (120 : ℝ) ≤
          504 * Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_ge (by norm_num)
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 1 * 200000)
      simpa [μ, K] using hdiv
    calc γm = stronglyConvexStepMax 2 K L μ B σ := rfl
      _ = min (1 / (8 * ((2 : ℕ) : ℝ) * L))
            (504 * Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) / (μ * (K : ℝ))) :=
          stronglyConvexStepMax_def _ _ _ _ _ _
      _ = 1 / (8 * ((2 : ℕ) : ℝ) * L) := min_eq_left h2
      _ = 1 / 16 := h1
  have hstrict : (K : ℝ) * γm < (γm / 7) * Real.exp ((K : ℝ) * μ * γm / 504) := by
    rw [hγm_eq]
    have hK_val : (K : ℝ) = 200000 := by dsimp only [K]; norm_num
    have hμ_val : μ = 1 := rfl
    rw [hK_val, hμ_val]
    have hexp_ge : 1400001 < Real.exp ((200000 : ℝ) * 1 * (1 / 16) / 504) := by
      have harg : (24 : ℝ) ≤ (200000 : ℝ) * 1 * (1 / 16) / 504 := by norm_num
      have h2_24 : (1400001 : ℝ) < (2 : ℝ) ^ 24 := by norm_num
      have hexp24 : (2 : ℝ) ^ 24 < (Real.exp 1) ^ 24 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
      have h24eq : (Real.exp 1) ^ 24 = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
      exact h2_24.trans ((hexp24.trans_eq h24eq).trans_le (Real.exp_le_exp.mpr harg))
    linarith
  refine ⟨Ω, Bool, mΩ, inferInstance, P, inferInstance, mE, inferInstance, S, 0,
    K, L, μ, B, hK1, by decide, hL, hμ, le_rfl, hB, ?_, hsmooth, hstrong, hmin, ?_, fun ω ↦ ?_⟩
  · rw [hσ_eq]; exact zero_lt_one
  · rw [hstep_eq, hσ_eq]
  · have hsum_neg : ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight (-μ) (S.γHat K ω) k ≤
        (K : ℝ) * γm := by
      calc ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight (-μ) (S.γHat K ω) k
          ≤ ∑ _k ∈ Finset.Icc 1 K, γm * 1 := Finset.sum_le_sum fun k _ ↦ by
            have hγk_nn : 0 ≤ S.γHat K ω k := by
              rw [S.γHat_def, hstep_eq]
              exact stronglyConvexStepRule_nonneg K hL.le hμ.le hB.le hσ.le _ _
            have hγk_le : S.γHat K ω k ≤ γm := by
              rw [S.γHat_def, hstep_eq]
              exact (stronglyConvexStepRule_le K L μ B σ _ _).2.1
            have hW_le : hatWeight (-μ) (S.γHat K ω) k ≤ 1 := by
              rw [hatWeight_def, Real.exp_le_one_iff]
              have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 k, S.γHat K ω j :=
                Finset.sum_nonneg fun j _ ↦ by
                  rw [S.γHat_def, hstep_eq]
                  exact stronglyConvexStepRule_nonneg K hL.le hμ.le hB.le hσ.le _ _
              nlinarith
            exact mul_le_mul hγk_le hW_le (hatWeight_pos _ _ _).le (hγk_nn.trans hγk_le)
        _ = (K : ℝ) * γm := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
    rw [hσ_eq]
    exact hsum_neg.trans_lt (hstrict.trans_le (le_max_right _ _))

end Papers.arxiv_2206_07638
