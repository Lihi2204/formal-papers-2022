module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Wang, He Chen, "Age of Information in
   Reservation Multi-Access Networks with Stochastic Arrivals", arXiv:2206.00874 (v1),
   https://arxiv.org/abs/2206.00874. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BallsAndBins.SingletonOccupancy

/-!
# Balls-into-Bins Singleton Occupancy and Rank Symmetry

This module recalls the finite balls-into-bins singleton occupancy and order-rank symmetry API from
`PaperLib.Probability.Combinatorics.BallsAndBins.SingletonOccupancy` in
`namespace Papers.arxiv_2206_00874`, supplying the contention-period combinatorics for framed
slotted ALOHA with reservation mini-slots and data slots under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2206_00874

/-- The finset of bins (`Fin V`) hit by exactly one ball (`Fin r`) under `f`. -/
abbrev singletonBins {r V : ℕ} (f : Fin r → Fin V) : Finset (Fin V) :=
  ProbabilityTheory.singletonBins f

/-- Definitional unfolding of `singletonBins`. -/
theorem singletonBins_def {r V : ℕ} (f : Fin r → Fin V) :
    singletonBins f =
      Finset.univ.filter fun v ↦ (Finset.univ.filter fun i : Fin r ↦ f i = v).card = 1 :=
  ProbabilityTheory.singletonBins_def f

/-- The number of singleton bins under the assignment `f : Fin r → Fin V`. -/
abbrev singletonCount {r V : ℕ} (f : Fin r → Fin V) : ℕ :=
  ProbabilityTheory.singletonCount f

/-- Definitional unfolding of `singletonCount`. -/
theorem singletonCount_def {r V : ℕ} (f : Fin r → Fin V) :
    singletonCount f = (singletonBins f).card :=
  ProbabilityTheory.singletonCount_def f

/-- The zero-based order rank of bin `v` among the singleton bins of `f`. -/
abbrev miniSlotRankOf {r V : ℕ} (f : Fin r → Fin V) (v : Fin V) : ℕ :=
  ProbabilityTheory.miniSlotRankOf f v

/-- Definitional unfolding of `miniSlotRankOf`. -/
theorem miniSlotRankOf_def {r V : ℕ} (f : Fin r → Fin V) (v : Fin V) :
    miniSlotRankOf f v = ((singletonBins f).filter (· < v)).card :=
  ProbabilityTheory.miniSlotRankOf_def f v

/-- User `u` wins rank `k` under `f` when `f u` is a singleton bin of rank `k`. -/
abbrev winsRank {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (k : ℕ) : Prop :=
  ProbabilityTheory.winsRank f u k

/-- Characterization of `winsRank`. -/
theorem winsRank_iff {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (k : ℕ) :
    winsRank f u k ↔ f u ∈ singletonBins f ∧ miniSlotRankOf f (f u) = k :=
  ProbabilityTheory.winsRank_iff f u k

/-- User `u` wins one of the top `K` ranks under `f` when `f u` is a singleton bin of
rank `< K`. -/
abbrev winsTopK {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (K : ℕ) : Prop :=
  ProbabilityTheory.winsTopK f u K

/-- Characterization of `winsTopK`. -/
theorem winsTopK_iff {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (K : ℕ) :
    winsTopK f u K ↔ f u ∈ singletonBins f ∧ miniSlotRankOf f (f u) < K :=
  ProbabilityTheory.winsTopK_iff f u K

/-- Decidability of `winsRank`. -/
abbrev instDecidableWinsRank {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (k : ℕ) :
    Decidable (winsRank f u k) :=
  ProbabilityTheory.instDecidableWinsRank f u k

/-- Decidability of `winsTopK`. -/
abbrev instDecidableWinsTopK {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (K : ℕ) :
    Decidable (winsTopK f u K) :=
  ProbabilityTheory.instDecidableWinsTopK f u K

/-- Szpankowski's inclusion-exclusion probability of observing exactly `n₃` singleton bins when
`r` balls are placed uniformly at random into `V` bins. -/
noncomputable abbrev szpankowskiProb (r V n₃ : ℕ) : ℝ :=
  ProbabilityTheory.szpankowskiProb r V n₃

/-- Definitional unfolding of `szpankowskiProb`. -/
theorem szpankowskiProb_def (r V n₃ : ℕ) :
    szpankowskiProb r V n₃ =
      ((-1 : ℝ) ^ n₃ * (Nat.factorial V : ℝ) * (Nat.factorial r : ℝ) /
          ((V : ℝ) ^ r * (Nat.factorial n₃ : ℝ))) *
        ∑ m ∈ Finset.Icc n₃ (min V r),
          ((-1 : ℝ) ^ m * ((V - m : ℕ) : ℝ) ^ (r - m)) /
            ((Nat.factorial (m - n₃) : ℝ) * (Nat.factorial (V - m) : ℝ) *
              (Nat.factorial (r - m) : ℝ)) :=
  ProbabilityTheory.szpankowskiProb_def r V n₃

/-- Membership characterization for `singletonBins`. -/
theorem mem_singletonBins_iff {r V : ℕ} (f : Fin r → Fin V) (v : Fin V) :
    v ∈ singletonBins f ↔ (Finset.univ.filter fun i : Fin r ↦ f i = v).card = 1 :=
  ProbabilityTheory.mem_singletonBins_iff f v

/-- `f u` is a singleton bin iff `u` is the unique user mapping to `f u`. -/
theorem image_mem_singletonBins_iff {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) :
    f u ∈ singletonBins f ↔ ∀ i : Fin r, f i = f u → i = u :=
  ProbabilityTheory.image_mem_singletonBins_iff f u

/-- The number of singleton bins never exceeds `min V r`. -/
theorem singletonCount_le_min {r V : ℕ} (f : Fin r → Fin V) :
    singletonCount f ≤ min V r :=
  ProbabilityTheory.singletonCount_le_min f

/-- If `v ∈ singletonBins f`, its rank among singleton bins is strictly less than
`singletonCount f`. -/
theorem miniSlotRankOf_lt_singletonCount {r V : ℕ} {f : Fin r → Fin V} {v : Fin V}
    (hv : v ∈ singletonBins f) : miniSlotRankOf f v < singletonCount f :=
  ProbabilityTheory.miniSlotRankOf_lt_singletonCount hv

/-- Szpankowski's exact formula for the probability that a uniform random assignment
`f : Fin r → Fin V` produces exactly `n₃` singleton bins. -/
theorem card_singletonCount_eq (r V n₃ : ℕ) (hV : 1 ≤ V) :
    ((Finset.univ.filter fun f : Fin r → Fin V ↦ singletonCount f = n₃).card : ℝ) /
        (V : ℝ) ^ r = szpankowskiProb r V n₃ :=
  ProbabilityTheory.card_singletonCount_eq r V n₃ hV

/-- Szpankowski's singleton-count probability is nonnegative whenever `1 ≤ V`. -/
theorem szpankowskiProb_nonneg (r V n₃ : ℕ) (hV : 1 ≤ V) :
    0 ≤ szpankowskiProb r V n₃ :=
  ProbabilityTheory.szpankowskiProb_nonneg r V n₃ hV

/-- Szpankowski's singleton-count probability vanishes whenever `min V r < n₃`. -/
theorem szpankowskiProb_eq_zero_of_gt (r V n₃ : ℕ) (h : min V r < n₃) :
    szpankowskiProb r V n₃ = 0 :=
  ProbabilityTheory.szpankowskiProb_eq_zero_of_gt r V n₃ h

/-- Szpankowski's singleton-count probabilities sum to `1` over `0 ≤ n₃ ≤ min V r`. -/
theorem sum_szpankowskiProb (r V : ℕ) (hV : 1 ≤ V) :
    ∑ n₃ ∈ Finset.Icc 0 (min V r), szpankowskiProb r V n₃ = 1 :=
  ProbabilityTheory.sum_szpankowskiProb r V hV

/-- Joint probability that user `u` wins rank `k` and the frame has exactly `n₃` singleton bins. -/
theorem card_winsRank_and_singletonCount (r V n₃ k : ℕ) (u : Fin r) (hV : 1 ≤ V) :
    ((Finset.univ.filter fun f : Fin r → Fin V ↦
        winsRank f u k ∧ singletonCount f = n₃).card : ℝ) / (V : ℝ) ^ r =
      (if k < n₃ then (1 : ℝ) / (r : ℝ) else 0) * szpankowskiProb r V n₃ :=
  ProbabilityTheory.card_winsRank_and_singletonCount r V n₃ k u hV

/-- Marginal probability that user `u` wins rank `k` in contention. -/
theorem card_winsRank (r V k : ℕ) (u : Fin r) (hV : 1 ≤ V) :
    ((Finset.univ.filter fun f : Fin r → Fin V ↦ winsRank f u k).card : ℝ) / (V : ℝ) ^ r =
      ∑ n₃ ∈ Finset.Icc (k + 1) (min V r), ((1 : ℝ) / (r : ℝ)) * szpankowskiProb r V n₃ :=
  ProbabilityTheory.card_winsRank r V k u hV

/-- Probability that user `u` wins one of the top `K` ranks in contention. -/
theorem card_winsTopK (r V K : ℕ) (u : Fin r) (hV : 1 ≤ V) :
    ((Finset.univ.filter fun f : Fin r → Fin V ↦ winsTopK f u K).card : ℝ) / (V : ℝ) ^ r =
      ∑ n₃ ∈ Finset.Icc 1 (min V r),
        ((min n₃ K : ℕ) : ℝ) / (r : ℝ) * szpankowskiProb r V n₃ :=
  ProbabilityTheory.card_winsTopK r V K u hV

/-- Whenever `2 ≤ V` or `r = 1`, there exists an assignment in which user `u` wins rank `0`. -/
theorem exists_winsRank_zero {r V : ℕ} (u : Fin r) (hV : 1 ≤ V) (h : 2 ≤ V ∨ r = 1) :
    ∃ f : Fin r → Fin V, winsRank f u 0 :=
  ProbabilityTheory.exists_winsRank_zero u hV h

/-- Concrete evaluation: throwing `1` ball into `V ≥ 1` bins produces `1` singleton bin with
probability `1`. -/
theorem szpankowskiProb_one_one {V : ℕ} (hV : 1 ≤ V) :
    szpankowskiProb 1 V 1 = 1 :=
  ProbabilityTheory.szpankowskiProb_one_one hV

/-- Concrete evaluation: throwing `2` balls into `1` bin yields `1` singleton bin with
probability `0`. -/
theorem szpankowskiProb_two_one_one : szpankowskiProb 2 1 1 = 0 :=
  ProbabilityTheory.szpankowskiProb_two_one_one

end Papers.arxiv_2206_00874
