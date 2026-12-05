module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laya Ghodrati, Victor M. Panaretos,
   "Minimax Rate for Optimal Transport Regression Between Distributions", arXiv:2206.01447v1,
   https://arxiv.org/abs/2206.01447. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01447.Defs
public import Papers.arxiv_2206_01447.IsotonicEmbedding

import Mathlib.InformationTheory.Hamming

/-!
# Monotone Transport-Map $2\delta$-Packing Construction in $L^2(\mathrm{Unif}([0, 1]))$

Formalization of the $2\delta$-packing construction inside
$\mathcal{T} = \mathrm{optimalTransportMapSet}\;0\;1\;\mathrm{unitIntervalUniform}$ used on
lines 238–240 of `paper.tex` (`arXiv:2206.01447v1`) to establish
$\log M(\mathcal{T}, \delta, \|\cdot\|_{L^2(Q)}) \asymp 1/\delta$ for Fano's minimax lower bound:
1. **Greedy Gilbert–Varshamov binary packing**: for every $k \ge 1$ and block length $m = 10k$,
   each Hamming ball of radius $k$ in $\{0, 1\}^{10k}$ has cardinality at most
   $\sum_{j < k} \binom{10k}{j} \le k \binom{10k}{k} \le 2^{9k}$, yielding an explicit
   $k$-separated binary code of size $M = 2^k$.
2. **$C^1$ polynomial bump embedding into $\mathcal{T}$**: perturbing $x \mapsto \frac{1}{2}x$ on
   each subinterval $[j/m, (j+1)/m]$ by scaled $C^1$ quartic bumps $16 t^2(1-t)^2$ produces
   strictly increasing $C^1$ self-maps of $[0, 1]$ with derivative in $[1/4, 3/4]$, hence elements
   of $\mathcal{T}$.
3. **$L^2(\mathrm{Unif}([0, 1]))$ separation**: disjoint subinterval supports convert Hamming
   separation $k$ into $L^2(\mathrm{Unif}([0, 1]))$ separation at least $2(c_{\mathrm{pack}}/k)$
   for $c_{\mathrm{pack}} = 9 / 51200 > 0$.

## Main declarations

- `exists_isotonic_l2_packing`: existence of $c_{\mathrm{pack}} > 0$ and a $2^k$-element
  $2(c_{\mathrm{pack}} / k)$-separated family in `optimalTransportMapSet 0 1 unitIntervalUniform`
  for every $k \ge 1$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2206.01447v1`), Section 3,
lines 238–240 (`exists_isotonic_l2_packing`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2206_01447

/-! ### 1. Greedy Gilbert–Varshamov Binary Packing -/

section HammingPacking

/-- Open Hamming ball of radius `r` centered at `u` in `Fin m → Bool`. -/
private def hammingBall (m r : ℕ) (u : Fin m → Bool) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun v ↦ hammingDist u v < r

/-- Hamming sphere of radius `j` centered at `u` in `Fin m → Bool`. -/
private def hammingSphere (m j : ℕ) (u : Fin m → Bool) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun v ↦ hammingDist u v = j

/-- Cardinality of a Hamming sphere of radius `j` in `Fin m → Bool` is at most `m.choose j`. -/
private theorem card_hammingSphere_le (m j : ℕ) (u : Fin m → Bool) :
    (hammingSphere m j u).card ≤ Nat.choose m j := by
  let supp : (Fin m → Bool) → Finset (Fin m) := fun v ↦ Finset.univ.filter fun i ↦ u i ≠ v i
  have hinj : Set.InjOn supp (hammingSphere m j u : Set (Fin m → Bool)) := by
    intro v₁ _ v₂ _ heq
    ext i
    have hmem : i ∈ supp v₁ ↔ i ∈ supp v₂ := by rw [heq]
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hu : u i <;> cases hv₁ : v₁ i <;> cases hv₂ : v₂ i <;> simp_all
  have hmaps : Set.MapsTo supp (hammingSphere m j u : Set (Fin m → Bool))
      ((Finset.univ : Finset (Fin m)).powersetCard j : Set (Finset (Fin m))) := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.mem_coe, hammingSphere, Finset.mem_filter] at hv
    simpa [supp, hammingDist] using hv.2
  calc (hammingSphere m j u).card
      ≤ ((Finset.univ : Finset (Fin m)).powersetCard j).card :=
        Finset.card_le_card_of_injOn (f := supp) hmaps hinj
    _ = Nat.choose m j := by simp

/-- Cardinality of `hammingBall m r u` is bounded by `∑ j ∈ Finset.range r, m.choose j`. -/
private theorem card_hammingBall_le_sum (m r : ℕ) (u : Fin m → Bool) :
    (hammingBall m r u).card ≤ ∑ j ∈ Finset.range r, Nat.choose m j := by
  have hsub : hammingBall m r u ⊆ (Finset.range r).biUnion (fun j ↦ hammingSphere m j u) := by
    intro v hv
    rw [hammingBall, Finset.mem_filter] at hv
    rw [Finset.mem_biUnion]
    exact ⟨hammingDist u v, Finset.mem_range.mpr hv.2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  calc (hammingBall m r u).card
      ≤ ((Finset.range r).biUnion (fun j ↦ hammingSphere m j u)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range r, (hammingSphere m j u).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range r, Nat.choose m j :=
        Finset.sum_le_sum fun j _ ↦ card_hammingSphere_le m j u

/-- For `j < k`, `(10 * k).choose j ≤ (10 * k).choose k`. -/
private theorem choose_ten_mul_le_of_lt {k j : ℕ} (hjk : j < k) :
    Nat.choose (10 * k) j ≤ Nat.choose (10 * k) k := by
  have hstep : ∀ d : ℕ, j + d ≤ k → Nat.choose (10 * k) j ≤ Nat.choose (10 * k) (j + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 : Nat.choose (10 * k) (j + d + 1) * (j + d + 1) =
          Nat.choose (10 * k) (j + d) * (10 * k - (j + d)) :=
        Nat.choose_succ_right_eq (10 * k) (j + d)
      have h2 : j + d + 1 ≤ 10 * k - (j + d) := by omega
      have h3 : Nat.choose (10 * k) (j + d) * (j + d + 1) ≤
          Nat.choose (10 * k) (j + d + 1) * (j + d + 1) := by
        rw [h1]
        exact Nat.mul_le_mul_left _ h2
      have h4 : Nat.choose (10 * k) (j + d) ≤ Nat.choose (10 * k) (j + d + 1) :=
        Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos _)
      exact (ih (by omega)).trans h4
  have hkd : j + (k - j) = k := by omega
  simpa [hkd] using hstep (k - j) (by omega)

/-- Elementary bound `k ≤ 4 ^ k` for all `k : ℕ`. -/
private theorem k_le_four_pow (k : ℕ) : k ≤ 4 ^ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    calc k + 1 ≤ 4 ^ k + 4 ^ k := Nat.add_le_add ih hpos
      _ ≤ 4 ^ k * 4 := by omega
      _ = 4 ^ (k + 1) := (pow_succ 4 k).symm

/-- For `1 ≤ k`, each Hamming ball of radius `k` in `Fin (10 * k) → Bool` has size
at most `2 ^ (9 * k)`. -/
private theorem card_hammingBall_ten_mul_le {k : ℕ} (hk : 1 ≤ k) (u : Fin (10 * k) → Bool) :
    (hammingBall (10 * k) k u).card ≤ 2 ^ (9 * k) := by
  have hsum : (hammingBall (10 * k) k u).card ≤ k * Nat.choose (10 * k) k := by
    calc (hammingBall (10 * k) k u).card
        ≤ ∑ j ∈ Finset.range k, Nat.choose (10 * k) j := card_hammingBall_le_sum (10 * k) k u
      _ ≤ ∑ _j ∈ Finset.range k, Nat.choose (10 * k) k :=
          Finset.sum_le_sum fun j hj ↦ choose_ten_mul_le_of_lt (Finset.mem_range.mp hj)
      _ = k * Nat.choose (10 * k) k := by simp
  have hbinom : Nat.choose (10 * k) k * 63 ^ (9 * k) ≤ 64 ^ (10 * k) := by
    have hmem : k ∈ Finset.range (10 * k + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum
      (f := fun i ↦ 1 ^ i * 63 ^ (10 * k - i) * Nat.choose (10 * k) i)
      (fun _ _ ↦ Nat.zero_le _) hmem
    calc Nat.choose (10 * k) k * 63 ^ (9 * k)
        = 1 ^ k * 63 ^ (10 * k - k) * Nat.choose (10 * k) k := by
          rw [one_pow, one_mul, mul_comm, show 10 * k - k = 9 * k by omega]
      _ ≤ ∑ i ∈ Finset.range (10 * k + 1),
            1 ^ i * 63 ^ (10 * k - i) * Nat.choose (10 * k) i := hsingle
      _ = (1 + 63 : ℕ) ^ (10 * k) := (add_pow 1 63 (10 * k)).symm
      _ = 64 ^ (10 * k) := by norm_num
  have hconst : 4 * 64 ^ 10 ≤ 512 * 63 ^ 9 := by decide
  have h512 : 512 ^ k = 2 ^ (9 * k) := by
    rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_mul]
  have hmul : (k * Nat.choose (10 * k) k) * 63 ^ (9 * k) ≤ 2 ^ (9 * k) * 63 ^ (9 * k) := by
    calc (k * Nat.choose (10 * k) k) * 63 ^ (9 * k)
        = k * (Nat.choose (10 * k) k * 63 ^ (9 * k)) := by ring
      _ ≤ k * 64 ^ (10 * k) := Nat.mul_le_mul_left k hbinom
      _ ≤ 4 ^ k * (64 ^ 10) ^ k := by
          rw [← pow_mul]
          exact Nat.mul_le_mul_right _ (k_le_four_pow k)
      _ = (4 * 64 ^ 10) ^ k := (mul_pow 4 (64 ^ 10) k).symm
      _ ≤ (512 * 63 ^ 9) ^ k := Nat.pow_le_pow_left hconst k
      _ = 512 ^ k * (63 ^ 9) ^ k := mul_pow 512 (63 ^ 9) k
      _ = 2 ^ (9 * k) * 63 ^ (9 * k) := by rw [h512, ← pow_mul]
  exact Nat.le_of_mul_le_mul_right (Nat.mul_le_mul_right _ hsum |>.trans hmul)
    (pow_pos (by decide) _)

/-- **Greedy Gilbert–Varshamov binary code**: for every `k ≥ 1`, there exist `2 ^ k` words in
`Fin (10 * k) → Bool` at pairwise Hamming distance at least `k`. -/
private theorem exists_hamming_packing {k : ℕ} (hk : 1 ≤ k) :
    ∃ code : Fin (2 ^ k) → (Fin (10 * k) → Bool),
      ∀ j₁ j₂ : Fin (2 ^ k), j₁ ≠ j₂ → k ≤ hammingDist (code j₁) (code j₂) := by
  suffices h : ∀ n : ℕ, n ≤ 2 ^ k → ∃ code : Fin n → (Fin (10 * k) → Bool),
      ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → k ≤ hammingDist (code j₁) (code j₂) from
    h (2 ^ k) le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun j₁ ↦ Fin.elim0 j₁⟩
  | succ n ih =>
    intro hn
    obtain ⟨code, hcode⟩ := ih (by omega)
    let U : Finset (Fin (10 * k) → Bool) :=
      Finset.univ.biUnion fun i : Fin n ↦ hammingBall (10 * k) k (code i)
    have hU_lt : U.card < (Finset.univ : Finset (Fin (10 * k) → Bool)).card := by
      have hcard : U.card ≤ n * 2 ^ (9 * k) := by
        calc U.card
            ≤ ∑ i : Fin n, (hammingBall (10 * k) k (code i)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin n, 2 ^ (9 * k) :=
              Finset.sum_le_sum fun i _ ↦ card_hammingBall_ten_mul_le hk (code i)
          _ = n * 2 ^ (9 * k) := by simp
      have hpow : 2 ^ k * 2 ^ (9 * k) = 2 ^ (10 * k) := by
        rw [← pow_add]
        congr 1
        omega
      calc U.card
          ≤ n * 2 ^ (9 * k) := hcard
        _ < 2 ^ k * 2 ^ (9 * k) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by decide) _)
        _ = (Finset.univ : Finset (Fin (10 * k) → Bool)).card := by simp [hpow]
    obtain ⟨w, _, hwU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
    have hw_dist : ∀ i : Fin n, k ≤ hammingDist (code i) w := by
      intro i
      have hnot : w ∉ hammingBall (10 * k) k (code i) := fun hmem ↦
        hwU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
      rw [hammingBall, Finset.mem_filter, not_and, not_lt] at hnot
      exact hnot (Finset.mem_univ w)
    refine ⟨Fin.snoc code w, fun j₁ j₂ ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i₁ ↦ ?_) j₁
    · refine Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂
      · intro hne
        exact False.elim (hne rfl)
      · intro _
        rw [Fin.snoc_last, Fin.snoc_castSucc, hammingDist_comm]
        exact hw_dist i₂
    · refine Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂
      · intro _
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hw_dist i₁
      · intro hne
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hcode i₁ i₂ fun h ↦ hne (congrArg Fin.castSucc h)

end HammingPacking

/-! ### 2. Smooth $C^1$ Polynomial Bump Embedding into $\mathcal{T}$ -/

section SmoothBump

/-- Compactly supported $C^1$ quartic bump function
$t \mapsto 16 t^2 (1 - t)^2 \mathbf{1}_{[0, 1]}(t)$. -/
private def bumpPoly (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 then 16 * t ^ 2 * (1 - t) ^ 2 else 0

/-- Derivative formula for `bumpPoly`. -/
private def bumpPolyDeriv (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 then 32 * t * (1 - t) * (1 - 2 * t) else 0

private theorem bumpPoly_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : bumpPoly t = 0 := by
  unfold bumpPoly
  split_ifs with h
  · have ht0 : t = 0 := le_antisymm ht h.1
    subst ht0
    norm_num
  · rfl

private theorem bumpPoly_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpPoly t = 0 := by
  unfold bumpPoly
  split_ifs with h
  · have ht1 : t = 1 := le_antisymm h.2 ht
    subst ht1
    norm_num
  · rfl

private theorem bumpPolyDeriv_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : bumpPolyDeriv t = 0 := by
  unfold bumpPolyDeriv
  split_ifs with h
  · have ht0 : t = 0 := le_antisymm ht h.1
    subst ht0
    norm_num
  · rfl

private theorem bumpPolyDeriv_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpPolyDeriv t = 0 := by
  unfold bumpPolyDeriv
  split_ifs with h
  · have ht1 : t = 1 := le_antisymm h.2 ht
    subst ht1
    norm_num
  · rfl

private theorem hasDerivAt_bumpPoly_raw (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 16 * s ^ 2 * (1 - s) ^ 2)
      (32 * t * (1 - t) * (1 - 2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 16 * s ^ 2) (16 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul 16
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) ((2 : ℕ) * (1 - t) ^ (2 - 1) * (0 - 1)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2
  convert h1.mul h2 using 1
  ring

/-- `bumpPoly` is differentiable everywhere on `ℝ` with derivative `bumpPolyDeriv`. -/
private theorem hasDerivAt_bumpPoly (t : ℝ) : HasDerivAt bumpPoly (bumpPolyDeriv t) t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have heq : bumpPoly =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht_neg) fun s hs ↦
        bumpPoly_eq_zero_of_le_zero (le_of_lt hs)
    rw [bumpPolyDeriv_eq_zero_of_le_zero (le_of_lt ht_neg)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · have hleft : HasDerivWithinAt bumpPoly 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr
        (fun s hs ↦ bumpPoly_eq_zero_of_le_zero hs) (bumpPoly_eq_zero_of_le_zero le_rfl)
    have hraw0 : HasDerivWithinAt (fun s : ℝ ↦ 16 * s ^ 2 * (1 - s) ^ 2) 0 (Set.Ici 0) 0 := by
      simpa using (hasDerivAt_bumpPoly_raw 0).hasDerivWithinAt
    have heq_right : bumpPoly =ᶠ[nhdsWithin 0 (Set.Ici 0)]
        fun s : ℝ ↦ 16 * s ^ 2 * (1 - s) ^ 2 :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE zero_lt_one) fun s hs ↦ by
        simp [bumpPoly, hs.1, hs.2]
    have hright : HasDerivWithinAt bumpPoly 0 (Set.Ici 0) 0 :=
      hraw0.congr_of_eventuallyEq heq_right (by simp [bumpPoly])
    rw [bumpPolyDeriv_eq_zero_of_le_zero le_rfl, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hleft.union hright
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · have heq : bumpPoly =ᶠ[nhds t] fun s : ℝ ↦ 16 * s ^ 2 * (1 - s) ^ 2 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht_pos ht_lt1) fun s hs ↦ by
          simp [bumpPoly, hs.1.le, hs.2.le]
      have hd : bumpPolyDeriv t = 32 * t * (1 - t) * (1 - 2 * t) := by
        simp [bumpPolyDeriv, ht_pos.le, ht_lt1.le]
      rw [hd]
      exact (hasDerivAt_bumpPoly_raw t).congr_of_eventuallyEq heq
    · have hraw1 : HasDerivWithinAt (fun s : ℝ ↦ 16 * s ^ 2 * (1 - s) ^ 2) 0 (Set.Iic 1) 1 := by
        simpa using (hasDerivAt_bumpPoly_raw 1).hasDerivWithinAt (s := Set.Iic 1)
      have heq_left : bumpPoly =ᶠ[nhdsWithin 1 (Set.Iic 1)]
          fun s : ℝ ↦ 16 * s ^ 2 * (1 - s) ^ 2 :=
        Filter.eventuallyEq_of_mem (Icc_mem_nhdsLE zero_lt_one) fun s hs ↦ by
          simp [bumpPoly, hs.1, hs.2]
      have hleft : HasDerivWithinAt bumpPoly 0 (Set.Iic 1) 1 :=
        hraw1.congr_of_eventuallyEq heq_left (by simp [bumpPoly])
      have hright : HasDerivWithinAt bumpPoly 0 (Set.Ici 1) 1 :=
        (hasDerivWithinAt_const 1 (Set.Ici 1) (0 : ℝ)).congr
          (fun s hs ↦ bumpPoly_eq_zero_of_one_le hs) (bumpPoly_eq_zero_of_one_le le_rfl)
      rw [bumpPolyDeriv_eq_zero_of_one_le le_rfl, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      exact hleft.union hright
    · have heq : bumpPoly =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht_gt1) fun s hs ↦
          bumpPoly_eq_zero_of_one_le (le_of_lt hs)
      rw [bumpPolyDeriv_eq_zero_of_one_le (le_of_lt ht_gt1)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq

private theorem differentiable_bumpPoly : Differentiable ℝ bumpPoly :=
  fun t ↦ (hasDerivAt_bumpPoly t).differentiableAt

private theorem deriv_bumpPoly (t : ℝ) : deriv bumpPoly t = bumpPolyDeriv t :=
  (hasDerivAt_bumpPoly t).deriv

private theorem bumpPoly_nonneg (t : ℝ) : 0 ≤ bumpPoly t := by
  unfold bumpPoly
  split_ifs with h
  · positivity
  · exact le_rfl

private theorem bumpPoly_le_one (t : ℝ) : bumpPoly t ≤ 1 := by
  unfold bumpPoly
  split_ifs with h
  · have hq : 0 ≤ 4 * t * (1 - t) ∧ 4 * t * (1 - t) ≤ 1 := by
      constructor
      · nlinarith [h.1, h.2]
      · nlinarith [sq_nonneg (2 * t - 1)]
    nlinarith [sq_nonneg (4 * t * (1 - t) - 1)]
  · exact zero_le_one

private theorem nine_sixteenths_le_bumpPoly {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    9 / 16 ≤ bumpPoly t := by
  have h01 : 0 ≤ t ∧ t ≤ 1 := ⟨by linarith, by linarith⟩
  simp only [bumpPoly, h01, and_self, ↓reduceIte]
  have hsq : (2 * t - 1) ^ 2 ≤ 1 / 4 := by nlinarith
  have hid : 4 * t * (1 - t) = 1 - (2 * t - 1) ^ 2 := by ring
  have hq : 3 / 4 ≤ 4 * t * (1 - t) := by linarith
  nlinarith [sq_nonneg (4 * t * (1 - t) - 3 / 4)]

private theorem abs_deriv_bumpPoly_le (t : ℝ) : |deriv bumpPoly t| ≤ 8 := by
  rw [deriv_bumpPoly]
  unfold bumpPolyDeriv
  split_ifs with h
  · have hq : 0 ≤ 4 * t * (1 - t) ∧ 4 * t * (1 - t) ≤ 1 := by
      constructor
      · nlinarith [h.1, h.2]
      · nlinarith [sq_nonneg (2 * t - 1)]
    have hl : -1 ≤ 1 - 2 * t ∧ 1 - 2 * t ≤ 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [abs_le]
    constructor <;> nlinarith
  · simp

/-- Smooth perturbed affine step function on `ℝ` indexed by `u : Fin m → Bool`. -/
private def smoothStepReal {m : ℕ} (u : Fin m → Bool) (x : ℝ) : ℝ :=
  (1 / 2) * x + (1 / (32 * (m : ℝ))) *
    ∑ j : Fin m, if u j then bumpPoly ((m : ℝ) * x - (j : ℝ)) else 0

private theorem hasDerivAt_smoothStepReal {m : ℕ} (hm : 1 ≤ m) (u : Fin m → Bool) (x : ℝ) :
    HasDerivAt (smoothStepReal u)
      (1 / 2 + (1 / 32) *
        ∑ j : Fin m, if u j then deriv bumpPoly ((m : ℝ) * x - (j : ℝ)) else 0) x := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : Fin m,
      HasDerivAt (fun s : ℝ ↦ if u j then bumpPoly ((m : ℝ) * s - (j : ℝ)) else 0)
        (if u j then deriv bumpPoly ((m : ℝ) * x - (j : ℝ)) * (m : ℝ) else 0) x := by
    intro j
    cases u j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hasDerivAt_const x (0 : ℝ)
    · simp only [↓reduceIte]
      have haff : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * s - (j : ℝ)) (m : ℝ) x := by
        simpa using ((hasDerivAt_id x).const_mul (m : ℝ)).sub_const (j : ℝ)
      exact (differentiable_bumpPoly ((m : ℝ) * x - (j : ℝ))).hasDerivAt.comp x haff
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ j : Fin m, if u j then bumpPoly ((m : ℝ) * s - (j : ℝ)) else 0)
      (∑ j : Fin m, if u j then deriv bumpPoly ((m : ℝ) * x - (j : ℝ)) * (m : ℝ) else 0) x := by
    convert HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j using 1
    ext s
    simp
  have hlin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (1 / 2) x := by
    simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
  have hfactor :
      (∑ j : Fin m, if u j then deriv bumpPoly ((m : ℝ) * x - (j : ℝ)) * (m : ℝ) else 0) =
      (∑ j : Fin m, if u j then deriv bumpPoly ((m : ℝ) * x - (j : ℝ)) else 0) * (m : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hfun : smoothStepReal u = (fun s : ℝ ↦ (1 / 2 : ℝ) * s) +
      (fun s : ℝ ↦ (1 / (32 * (m : ℝ))) *
        ∑ j : Fin m, if u j then bumpPoly ((m : ℝ) * s - (j : ℝ)) else 0) := by
    ext s
    rfl
  rw [hfun]
  convert hlin.add (hsum.const_mul (1 / (32 * (m : ℝ)))) using 1
  rw [hfactor]
  field_simp [hm_ne]

private theorem differentiable_smoothStepReal {m : ℕ} (hm : 1 ≤ m) (u : Fin m → Bool) :
    Differentiable ℝ (smoothStepReal u) :=
  fun x ↦ (hasDerivAt_smoothStepReal hm u x).differentiableAt

private theorem quarter_le_deriv_smoothStepReal {m : ℕ} (hm : 1 ≤ m) (u : Fin m → Bool) (x : ℝ) :
    1 / 4 ≤ deriv (smoothStepReal u) x := by
  rw [(hasDerivAt_smoothStepReal hm u x).deriv]
  have hsupp : ∀ j : Fin m, ¬((j : ℝ) < (m : ℝ) * x ∧ (m : ℝ) * x < (j : ℝ) + 1) →
      (if u j then deriv bumpPoly ((m : ℝ) * x - (j : ℝ)) else 0) = 0 := by
    intro j hj
    split_ifs with hu
    · rw [deriv_bumpPoly]
      rcases le_or_gt ((m : ℝ) * x) (j : ℝ) with hle | hgt
      · exact bumpPolyDeriv_eq_zero_of_le_zero (by linarith)
      · exact bumpPolyDeriv_eq_zero_of_one_le (by linarith [not_and.mp hj hgt])
    · rfl
  have habs_sum :
      |∑ j : Fin m, if u j then deriv bumpPoly ((m : ℝ) * x - (j : ℝ)) else 0| ≤ 8 := by
    by_cases hex : ∃ j₀ : Fin m, (j₀ : ℝ) < (m : ℝ) * x ∧ (m : ℝ) * x < (j₀ : ℝ) + 1
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsingle :
          (∑ j : Fin m, if u j then deriv bumpPoly ((m : ℝ) * x - (j : ℝ)) else 0) =
            if u j₀ then deriv bumpPoly ((m : ℝ) * x - (j₀ : ℝ)) else 0 := by
        refine Finset.sum_eq_single j₀ (fun j _ hjne ↦ hsupp j fun hcon ↦ ?_) (fun hnot ↦ ?_)
        · have hne_nat : (j : ℕ) ≠ (j₀ : ℕ) := Fin.val_ne_of_ne hjne
          rcases lt_or_gt_of_ne hne_nat with hlt | hgt
          · have hle : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith [hcon.2, hj₀.1]
          · have hle : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith [hj₀.2, hcon.1]
        · exact False.elim (hnot (Finset.mem_univ j₀))
      rw [hsingle]
      split_ifs
      · exact abs_deriv_bumpPoly_le _
      · norm_num
    · push Not at hex
      have hzero :
          (∑ j : Fin m, if u j then deriv bumpPoly ((m : ℝ) * x - (j : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hsupp j fun hcon ↦ by linarith [hex j hcon.1, hcon.2]
      rw [hzero]
      norm_num
  have hlow := (abs_le.mp habs_sum).1
  linarith

private theorem monotone_smoothStepReal {m : ℕ} (hm : 1 ≤ m) (u : Fin m → Bool) :
    Monotone (smoothStepReal u) :=
  monotone_of_deriv_nonneg (differentiable_smoothStepReal hm u) fun x ↦
    le_trans (by norm_num) (quarter_le_deriv_smoothStepReal hm u x)

private theorem smoothStepReal_zero {m : ℕ} (u : Fin m → Bool) : smoothStepReal u 0 = 0 := by
  have hsum : (∑ j : Fin m, if u j then bumpPoly ((m : ℝ) * 0 - (j : ℝ)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs
    · have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      exact bumpPoly_eq_zero_of_le_zero (by linarith)
    · rfl
  rw [smoothStepReal, hsum]
  simp

private theorem smoothStepReal_one {m : ℕ} (u : Fin m → Bool) : smoothStepReal u 1 = 1 / 2 := by
  have hsum : (∑ j : Fin m, if u j then bumpPoly ((m : ℝ) * 1 - (j : ℝ)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs
    · have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      exact bumpPoly_eq_zero_of_one_le (by linarith)
    · rfl
  rw [smoothStepReal, hsum]
  simp

private theorem smoothStepReal_mem_Icc {m : ℕ} (hm : 1 ≤ m) (u : Fin m → Bool)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : smoothStepReal u x ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono := monotone_smoothStepReal hm u
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = smoothStepReal u 0 := (smoothStepReal_zero u).symm
      _ ≤ smoothStepReal u x := hmono hx0
  · calc smoothStepReal u x ≤ smoothStepReal u 1 := hmono hx1
      _ = 1 / 2 := smoothStepReal_one u
      _ ≤ 1 := by norm_num

/-- Restriction of `smoothStepReal u` to `DomainInterval 0 1 → DomainInterval 0 1`. -/
private def smoothStepMap {m : ℕ} (hm : 1 ≤ m) (u : Fin m → Bool)
    (x : DomainInterval 0 1) : DomainInterval 0 1 :=
  ⟨smoothStepReal u x, smoothStepReal_mem_Icc hm u x.2.1 x.2.2⟩

/-- Every `smoothStepMap hm u` belongs to `optimalTransportMapSet 0 1 unitIntervalUniform`. -/
private theorem smoothStepMap_mem_optimalTransportMapSet {m : ℕ} (hm : 1 ≤ m) (u : Fin m → Bool) :
    smoothStepMap hm u ∈ optimalTransportMapSet 0 1 unitIntervalUniform := by
  rw [mem_optimalTransportMapSet_iff]
  refine ⟨fun x y hxy ↦ Subtype.coe_le_coe.mp (monotone_smoothStepReal hm u hxy), ?_⟩
  have hsing : ∀ x₀ : DomainInterval 0 1, unitIntervalUniform {x₀} = 0 := by
    intro x₀
    change ((volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val) {x₀} = 0
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ (measurableSet_singleton x₀)]
    have himg : Subtype.val '' ({x₀} : Set (DomainInterval 0 1)) = {(x₀ : ℝ)} := Set.image_singleton
    rw [himg, Measure.restrict_apply (measurableSet_singleton (x₀ : ℝ))]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  let x₀ : DomainInterval 0 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x₁ : DomainInterval 0 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hae : ∀ᵐ x : DomainInterval 0 1 ∂unitIntervalUniform,
      x ∉ ({x₀, x₁} : Set (DomainInterval 0 1)) := by
    rw [ae_iff]
    have hsub : {x : DomainInterval 0 1 | ¬x ∉ ({x₀, x₁} : Set (DomainInterval 0 1))} ⊆
        ({x₀} : Set (DomainInterval 0 1)) ∪ {x₁} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact measure_mono_null hsub (measure_union_null (hsing x₀) (hsing x₁))
  refine hae.mono fun x hx ↦ ?_
  have hx0_ne : (x : ℝ) ≠ 0 := fun h ↦ hx (Or.inl (Subtype.ext h))
  have hx1_ne : (x : ℝ) ≠ 1 := fun h ↦ hx (Or.inr (Subtype.ext h))
  have hx_ioo : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne x.2.1 (Ne.symm hx0_ne), lt_of_le_of_ne x.2.2 hx1_ne⟩
  have heq : extendIntervalMap (smoothStepMap hm u) =ᶠ[nhds (x : ℝ)] smoothStepReal u := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_ioo.1 hx_ioo.2) fun y hy ↦ ?_
    rw [extendIntervalMap_def]
    simp only [zero_le_one, ↓reduceDIte]
    have hy_icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hclamp : (⟨max 0 (min 1 y), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 y)⟩⟩ :
        DomainInterval 0 1) = ⟨y, hy_icc⟩ := by
      ext
      simp [min_eq_right hy.2.le, max_eq_right hy.1.le]
    rw [hclamp]
    rfl
  have hdiff : DifferentiableAt ℝ (extendIntervalMap (smoothStepMap hm u)) (x : ℝ) :=
    (differentiable_smoothStepReal hm u (x : ℝ)).congr_of_eventuallyEq heq
  refine ⟨hdiff.differentiableWithinAt, ?_⟩
  have hdw :
      derivWithin (extendIntervalMap (smoothStepMap hm u)) (Set.Icc (0 : ℝ) 1) (x : ℝ) =
        deriv (extendIntervalMap (smoothStepMap hm u)) (x : ℝ) :=
    hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one (x : ℝ) x.2)
  rw [hdw, heq.deriv_eq]
  exact le_trans (by norm_num) (quarter_le_deriv_smoothStepReal hm u (x : ℝ))

end SmoothBump

/-! ### 3. $L^2(\mathrm{Unif}([0, 1]))$ Separation and Main Packing Theorem -/

section L2Separation

/-- Middle subinterval `[(j + 1/4)/m, (j + 3/4)/m]` of the `j`-th bin `[j/m, (j + 1)/m]`. -/
private def bumpCoreInterval (m : ℕ) (j : Fin m) : Set ℝ :=
  Set.Icc (((j : ℝ) + 1 / 4) / (m : ℝ)) (((j : ℝ) + 3 / 4) / (m : ℝ))

private theorem bumpCoreInterval_subset_Icc {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    bumpCoreInterval m j ⊆ Set.Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  intro x hx
  refine ⟨?_, ?_⟩
  · exact le_trans (by positivity) hx.1
  · refine hx.2.trans ?_
    rw [div_le_one hm_pos]
    linarith

private theorem pairwiseDisjoint_bumpCoreInterval {m : ℕ} (hm : 1 ≤ m) :
    (Set.univ : Set (Fin m)).PairwiseDisjoint (bumpCoreInterval m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  intro j₁ _ j₂ _ hjne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hne_nat : (j₁ : ℕ) ≠ (j₂ : ℕ) := Fin.val_ne_of_ne hjne
  rcases lt_or_gt_of_ne hne_nat with hlt | hgt
  · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hlt_end : ((j₁ : ℝ) + 3 / 4) / (m : ℝ) < ((j₂ : ℝ) + 1 / 4) / (m : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hm_pos
    linarith [hx₁.2, hx₂.1]
  · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hlt_end : ((j₂ : ℝ) + 3 / 4) / (m : ℝ) < ((j₁ : ℝ) + 1 / 4) / (m : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hm_pos
    linarith [hx₂.2, hx₁.1]

private theorem sq_sub_smoothStepReal_ge_on_core {m : ℕ} (hm : 1 ≤ m) {u v : Fin m → Bool}
    {j : Fin m} (huv : u j ≠ v j) {x : ℝ} (hx : x ∈ bumpCoreInterval m j) :
    (9 / (512 * (m : ℝ))) ^ 2 ≤ (smoothStepReal u x - smoothStepReal v x) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : 1 / 4 ≤ (m : ℝ) * x - (j : ℝ) := by
    have h := (div_le_iff₀ hm_pos).mp hx.1
    linarith
  have ht2 : (m : ℝ) * x - (j : ℝ) ≤ 3 / 4 := by
    have h := (le_div_iff₀ hm_pos).mp hx.2
    linarith
  have hother : ∀ (w : Fin m → Bool) (i : Fin m), i ≠ j →
      (if w i then bumpPoly ((m : ℝ) * x - (i : ℝ)) else 0) = 0 := by
    intro w i hine
    split_ifs
    · have hne_nat : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hine
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact bumpPoly_eq_zero_of_one_le (by linarith)
      · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        exact bumpPoly_eq_zero_of_le_zero (by linarith)
    · rfl
  have heval : ∀ w : Fin m → Bool,
      smoothStepReal w x = (1 / 2) * x + (1 / (32 * (m : ℝ))) *
        (if w j then bumpPoly ((m : ℝ) * x - (j : ℝ)) else 0) := by
    intro w
    unfold smoothStepReal
    congr 2
    exact Finset.sum_eq_single j (fun i _ hi ↦ hother w i hi)
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ j)))
  rw [heval u, heval v]
  have hbump : 9 / 16 ≤ bumpPoly ((m : ℝ) * x - (j : ℝ)) :=
    nine_sixteenths_le_bumpPoly ht1 ht2
  have habs : 9 / (512 * (m : ℝ)) ≤
      |((1 / 2) * x + (1 / (32 * (m : ℝ))) *
          (if u j then bumpPoly ((m : ℝ) * x - (j : ℝ)) else 0)) -
        ((1 / 2) * x + (1 / (32 * (m : ℝ))) *
          (if v j then bumpPoly ((m : ℝ) * x - (j : ℝ)) else 0))| := by
    cases hu : u j <;> cases hv : v j
    · exact False.elim (huv (hu.trans hv.symm))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiff : ((1 / 2) * x + (1 / (32 * (m : ℝ))) * 0) -
          ((1 / 2) * x + (1 / (32 * (m : ℝ))) * bumpPoly ((m : ℝ) * x - (j : ℝ))) =
          -(1 / (32 * (m : ℝ)) * bumpPoly ((m : ℝ) * x - (j : ℝ))) := by ring
      rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (bumpPoly_nonneg _))]
      calc 9 / (512 * (m : ℝ)) = (1 / (32 * (m : ℝ))) * (9 / 16) := by ring
        _ ≤ (1 / (32 * (m : ℝ))) * bumpPoly ((m : ℝ) * x - (j : ℝ)) :=
            mul_le_mul_of_nonneg_left hbump (by positivity)
    · simp only [↓reduceIte, Bool.false_eq_true]
      have hdiff : ((1 / 2) * x + (1 / (32 * (m : ℝ))) * bumpPoly ((m : ℝ) * x - (j : ℝ))) -
          ((1 / 2) * x + (1 / (32 * (m : ℝ))) * 0) =
          1 / (32 * (m : ℝ)) * bumpPoly ((m : ℝ) * x - (j : ℝ)) := by ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (by positivity) (bumpPoly_nonneg _))]
      calc 9 / (512 * (m : ℝ)) = (1 / (32 * (m : ℝ))) * (9 / 16) := by ring
        _ ≤ (1 / (32 * (m : ℝ))) * bumpPoly ((m : ℝ) * x - (j : ℝ)) :=
            mul_le_mul_of_nonneg_left hbump (by positivity)
    · exact False.elim (huv (hu.trans hv.symm))
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity)])

private theorem setIntegral_bumpCoreInterval_ge {m : ℕ} (hm : 1 ≤ m) {u v : Fin m → Bool}
    {j : Fin m} (huv : u j ≠ v j) :
    (1 / (2 * (m : ℝ))) * (9 / (512 * (m : ℝ))) ^ 2 ≤
      ∫ x in bumpCoreInterval m j, (smoothStepReal u x - smoothStepReal v x) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcont : Continuous fun x : ℝ ↦ (smoothStepReal u x - smoothStepReal v x) ^ 2 :=
    ((differentiable_smoothStepReal hm u).continuous.sub
      (differentiable_smoothStepReal hm v).continuous).pow 2
  have hvol : volume.real (bumpCoreInterval m j) = 1 / (2 * (m : ℝ)) := by
    rw [bumpCoreInterval, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by
      have hle : ((j : ℝ) + 1 / 4) / (m : ℝ) ≤ ((j : ℝ) + 3 / 4) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hm_pos.le
      linarith)]
    ring
  calc (1 / (2 * (m : ℝ))) * (9 / (512 * (m : ℝ))) ^ 2
      = ∫ _x in bumpCoreInterval m j, (9 / (512 * (m : ℝ))) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, hvol]
    _ ≤ ∫ x in bumpCoreInterval m j, (smoothStepReal u x - smoothStepReal v x) ^ 2 :=
        setIntegral_mono_on (integrableOn_const (μ := volume) (hs := by simp [bumpCoreInterval]))
          hcont.integrableOn_Icc measurableSet_Icc fun x hx ↦
            sq_sub_smoothStepReal_ge_on_core hm huv hx

/-- $L^2(\mathrm{Unif}([0, 1]))$ distance between `smoothStepMap` images of `k`-separated words. -/
private theorem l2IntervalDist_smoothStepMap_ge {k : ℕ} (hk : 1 ≤ k)
    {u v : Fin (10 * k) → Bool} (hdist : k ≤ hammingDist u v) :
    2 * ((9 / 51200 : ℝ) / (k : ℝ)) ≤
      l2IntervalDist unitIntervalUniform
        (smoothStepMap (by omega) u) (smoothStepMap (by omega) v) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 1 ≤ 10 * k := by omega
  let g : ℝ → ℝ := fun x ↦ (smoothStepReal u x - smoothStepReal v x) ^ 2
  have hg_cont : Continuous g :=
    ((differentiable_smoothStepReal hm u).continuous.sub
      (differentiable_smoothStepReal hm v).continuous).pow 2
  have hint_eq :
      (∫ x : DomainInterval 0 1,
          ((smoothStepMap hm u x : ℝ) - (smoothStepMap hm v x : ℝ)) ^ 2 ∂unitIntervalUniform) =
        ∫ x in Set.Icc (0 : ℝ) 1, g x := by
    change (∫ x : DomainInterval 0 1,
      g (x : ℝ) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val)) = _
    rw [MeasureTheory.integral_subtype_comap measurableSet_Icc g,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
  let S : Finset (Fin (10 * k)) := Finset.univ.filter fun j ↦ u j ≠ v j
  have hS_card : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hdist
  have hunion_sub : (⋃ j ∈ S, bumpCoreInterval (10 * k) j) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.iUnion₂_subset fun j _ ↦ bumpCoreInterval_subset_Icc hm j
  have hint_ge :
      (S.card : ℝ) * ((1 / (2 * ((10 * k : ℕ) : ℝ))) * (9 / (512 * ((10 * k : ℕ) : ℝ))) ^ 2) ≤
        ∫ x in Set.Icc (0 : ℝ) 1, g x := by
    calc (S.card : ℝ) * ((1 / (2 * ((10 * k : ℕ) : ℝ))) * (9 / (512 * ((10 * k : ℕ) : ℝ))) ^ 2)
        = ∑ _j ∈ S, (1 / (2 * ((10 * k : ℕ) : ℝ))) * (9 / (512 * ((10 * k : ℕ) : ℝ))) ^ 2 := by
          simp
      _ ≤ ∑ j ∈ S, ∫ x in bumpCoreInterval (10 * k) j, g x :=
          Finset.sum_le_sum fun j hj ↦
            setIntegral_bumpCoreInterval_ge hm (Finset.mem_filter.mp hj).2
      _ = ∫ x in ⋃ j ∈ S, bumpCoreInterval (10 * k) j, g x :=
          (MeasureTheory.integral_biUnion_finset S (fun _ _ ↦ measurableSet_Icc)
            ((pairwiseDisjoint_bumpCoreInterval hm).subset (Set.subset_univ _))
            (fun _ _ ↦ hg_cont.integrableOn_Icc)).symm
      _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, g x :=
          MeasureTheory.setIntegral_mono_set hg_cont.integrableOn_Icc
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall hunion_sub)
  have hsq_bound : (2 * ((9 / 51200 : ℝ) / (k : ℝ))) ^ 2 ≤
      (k : ℝ) * ((1 / (2 * ((10 * k : ℕ) : ℝ))) * (9 / (512 * ((10 * k : ℕ) : ℝ))) ^ 2) := by
    push_cast
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have h_alg : (k : ℝ) * ((1 / (2 * (10 * (k : ℝ)))) * (9 / (512 * (10 * (k : ℝ)))) ^ 2) =
        (81 / 524288000 : ℝ) / (k : ℝ) ^ 2 := by
      field_simp [hk_ne]
      norm_num
    have h_lhs : (2 * ((9 / 51200 : ℝ) / (k : ℝ))) ^ 2 = (81 / 655360000 : ℝ) / (k : ℝ) ^ 2 := by
      field_simp [hk_ne]
      norm_num
    rw [h_alg, h_lhs]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hlower : (2 * ((9 / 51200 : ℝ) / (k : ℝ))) ^ 2 ≤ ∫ x in Set.Icc (0 : ℝ) 1, g x := by
    refine hsq_bound.trans ((mul_le_mul_of_nonneg_right hS_card (by positivity)).trans hint_ge)
  rw [l2IntervalDist_def, hint_eq]
  calc 2 * ((9 / 51200 : ℝ) / (k : ℝ))
      = Real.sqrt ((2 * ((9 / 51200 : ℝ) / (k : ℝ))) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, g x) := Real.sqrt_le_sqrt hlower

end L2Separation

/-! ### 4. Main Packing Theorem (`lines 238–240`) -/

section MainTheorem

/-- **Monotone transport-map $2\delta$-packing construction (lines 238–240)**: there exists a
constant $c_{\mathrm{pack}} > 0$ such that for every $k \ge 1$, there is an explicit family of
$M = 2^k$ maps $\theta : \mathrm{Fin}\,(2^k) \to \mathrm{DomainInterval}\;0\;1 \to
\mathrm{DomainInterval}\;0\;1$ in $\mathcal{T} = \mathrm{optimalTransportMapSet}\;0\;1\;
\mathrm{unitIntervalUniform}$ that is $2(c_{\mathrm{pack}} / k)$-separated in
`l2IntervalDist unitIntervalUniform`. -/
theorem exists_isotonic_l2_packing :
    ∃ c_pack : ℝ, 0 < c_pack ∧ ∀ {k : ℕ}, 1 ≤ k →
      ∃ θ : Fin (2 ^ k) → DomainInterval 0 1 → DomainInterval 0 1,
        (∀ j, θ j ∈ optimalTransportMapSet 0 1 unitIntervalUniform) ∧
        ∀ j₁ j₂ : Fin (2 ^ k), j₁ ≠ j₂ →
          2 * (c_pack / (k : ℝ)) ≤ l2IntervalDist unitIntervalUniform (θ j₁) (θ j₂) := by
  refine ⟨9 / 51200, by norm_num, fun {k} hk ↦ ?_⟩
  obtain ⟨code, hcode⟩ := exists_hamming_packing hk
  refine ⟨fun j ↦ smoothStepMap (by omega) (code j),
    fun j ↦ smoothStepMap_mem_optimalTransportMapSet (by omega) (code j),
    fun j₁ j₂ hne ↦ l2IntervalDist_smoothStepMap_ge hk (hcode j₁ j₂ hne)⟩

end MainTheorem

end Papers.arxiv_2206_01447
