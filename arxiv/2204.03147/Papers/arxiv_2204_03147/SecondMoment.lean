module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Cristian Cobeli,
   Alexandru Zaharescu, "Visibility phenomena in hypercubes", arXiv:2204.03147v1,
   https://arxiv.org/abs/2204.03147v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03147.Defs

import Papers.arxiv_2204_03147.FirstMoment
import Papers.arxiv_2204_03147.OmegaCount

/-!
# Second Moment About the Mean of Squared Distances Between Visible Lattice Points

This module formalizes Section 5 (`\label{SectionM2}`) of *Visibility phenomena in hypercubes*
(`arXiv:2204.03147`), establishing the variance identity for $\mathfrak{M}_{2, \mathrm{vis}}(d, N)$
(`eqM2211`), the asymptotic evaluation of the fourth-moment sum $\Sigma_{\mathrm{vis}}$
(`eqM2a22`–`eqM2a30`), and the effective upper bound `LemmaEstimateM2vis` (`eqAis2`).

## Main declarations

- `secondMomentVis_nonneg`, `secondMomentVis_le`: elementary bounds for
  $\mathfrak{M}_{2, \mathrm{vis}}(d, N)$.
- `secondMomentVis_eq_sub_sq`: variance identity (`eqM2211`).
- `sum_visiblePairs_eucDist_pow_four_bound`: asymptotic estimate for $\Sigma_{\mathrm{vis}}$
  (`eqM2a27`–`eqM2a30`).
- `lemmaEstimateM2vis`: effective upper bound
  $\mathfrak{M}_{2, \mathrm{vis}}(d, N) \le C_2 (d N^4 + d^3 N^3)$ (`LemmaEstimateM2vis`,
  `eqAis2`).

## Source correspondence

- `main.tex` (`arXiv:2204.03147`), Section 5 (`SectionM2`,
  lines 1531–1685).
-/

public section

namespace Papers.arxiv_2204_03147

/-! ### Variance identity and elementary bounds (`eqM2211`) -/

theorem secondMomentVis_nonneg (d N : ℕ) : 0 ≤ secondMomentVis d N := by
  rw [secondMomentVis_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Variance identity for the second moment about the mean (`eqM2211`, `main.tex` line 1581):
$\mathfrak{M}_{2, \mathrm{vis}}(d, N) = \frac{1}{\#\Omega} \sum_{(\mathbf{v}, \mathbf{w}) \in
\Omega} \mathfrak{d}^4(\mathbf{v}, \mathbf{w}) - A_{\mathrm{vis}}(d, N)^2$. -/
theorem secondMomentVis_eq_sub_sq {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    secondMomentVis d N =
      ((visiblePairs d N).card : ℝ)⁻¹ * (∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 4) -
        avgSqDist d N ^ 2 := by
  have hcard_pos : (0 : ℝ) < (visiblePairs d N).card :=
    Nat.cast_pos.mpr (card_visiblePairs_pos hd hN)
  rw [secondMomentVis_def]
  have hexpand :
      ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - avgSqDist d N) ^ 2 =
        (∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 4) -
          2 * avgSqDist d N * (∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 2) +
          ((visiblePairs d N).card : ℝ) * avgSqDist d N ^ 2 := by
    have hterm :
        ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - avgSqDist d N) ^ 2 =
          ∑ p ∈ visiblePairs d N,
            (eucDist p.1 p.2 ^ 4 - 2 * avgSqDist d N * eucDist p.1 p.2 ^ 2 +
              avgSqDist d N ^ 2) :=
      Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  rw [hexpand]
  have havg :
      ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 2 =
        ((visiblePairs d N).card : ℝ) * avgSqDist d N := by
    rw [avgSqDist_def]; field_simp [hcard_pos.ne']
  rw [havg]
  field_simp [hcard_pos.ne']
  ring

theorem secondMomentVis_le (d N : ℕ) : secondMomentVis d N ≤ (d : ℝ) ^ 2 * (N : ℝ) ^ 4 := by
  rw [secondMomentVis_def]
  by_cases hcard : (visiblePairs d N).card = 0
  · rw [hcard]; simp only [Nat.cast_zero, inv_zero, zero_mul]; positivity
  · have hpos : (0 : ℝ) < (visiblePairs d N).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hA0 := avgSqDist_nonneg d N
    have hAle := avgSqDist_le d N
    have hsum :
        ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - avgSqDist d N) ^ 2 ≤
          ((visiblePairs d N).card : ℝ) * ((d : ℝ) ^ 2 * (N : ℝ) ^ 4) := by
      calc
        ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - avgSqDist d N) ^ 2
          ≤ ∑ _p ∈ visiblePairs d N, (d : ℝ) ^ 2 * (N : ℝ) ^ 4 := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp' := mem_visiblePairs.mp hp
              have hd_le := eucDist_sq_le_of_mem_hypercubeLattice hp'.1 hp'.2.1
              have hd_nn : 0 ≤ eucDist p.1 p.2 ^ 2 := sq_nonneg _
              have habs : |eucDist p.1 p.2 ^ 2 - avgSqDist d N| ≤ (d : ℝ) * (N : ℝ) ^ 2 := by
                rw [abs_le]; constructor <;> linarith
              have hsq : (eucDist p.1 p.2 ^ 2 - avgSqDist d N) ^ 2 ≤
                  ((d : ℝ) * (N : ℝ) ^ 2) ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) habs 2
              linarith [show ((d : ℝ) * (N : ℝ) ^ 2) ^ 2 = (d : ℝ) ^ 2 * (N : ℝ) ^ 4 by ring]
        _ = ((visiblePairs d N).card : ℝ) * ((d : ℝ) ^ 2 * (N : ℝ) ^ 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ((visiblePairs d N).card : ℝ)⁻¹ *
          ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - avgSqDist d N) ^ 2
        ≤ ((visiblePairs d N).card : ℝ)⁻¹ *
            (((visiblePairs d N).card : ℝ) * ((d : ℝ) ^ 2 * (N : ℝ) ^ 4)) := by gcongr
      _ = (d : ℝ) ^ 2 * (N : ℝ) ^ 4 := by field_simp [hpos.ne']

/-! ### Off-diagonal and diagonal fourth-moment estimates (`eqM2a22`–`eqM2a30`) -/

private theorem congSqDiffSum_sq_sub_bound {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) :
    |congSqDiffSum N b ^ 2 - (N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2)| ≤
      18 * (N : ℝ) ^ 7 / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hbNR : (b : ℝ) ≤ N := by exact_mod_cast hbN
  have hS_nn : 0 ≤ congSqDiffSum N b := congSqDiffSum_nonneg N b
  have hM_nn : 0 ≤ (N : ℝ) ^ 4 / (6 * (b : ℝ)) := by positivity
  have hdiff := congSqDiffSum_sub_bound hb hbN
  have hS_le : congSqDiffSum N b ≤ (N : ℝ) ^ 4 / (6 * (b : ℝ)) + 4 * (N : ℝ) ^ 3 := by
    linarith [(abs_le.mp hdiff).2]
  have hsum_le : congSqDiffSum N b + (N : ℝ) ^ 4 / (6 * (b : ℝ)) ≤
      (13 / 3 : ℝ) * ((N : ℝ) ^ 4 / (b : ℝ)) := by
    have h4N : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 / (b : ℝ) := by
      rw [le_div_iff₀ hb_pos]
      calc
        (N : ℝ) ^ 3 * (b : ℝ) ≤ (N : ℝ) ^ 3 * (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ 4 := by ring
    have h6 : (N : ℝ) ^ 4 / (6 * (b : ℝ)) = (1 / 6 : ℝ) * ((N : ℝ) ^ 4 / (b : ℝ)) := by ring
    linarith
  have hfac :
      congSqDiffSum N b ^ 2 - (N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2) =
        (congSqDiffSum N b - (N : ℝ) ^ 4 / (6 * (b : ℝ))) *
          (congSqDiffSum N b + (N : ℝ) ^ 4 / (6 * (b : ℝ))) := by ring
  have hsum_nn : 0 ≤ congSqDiffSum N b + (N : ℝ) ^ 4 / (6 * (b : ℝ)) := by positivity
  rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
  calc
    |congSqDiffSum N b - (N : ℝ) ^ 4 / (6 * (b : ℝ))| *
        (congSqDiffSum N b + (N : ℝ) ^ 4 / (6 * (b : ℝ)))
      ≤ (4 * (N : ℝ) ^ 3) * ((13 / 3 : ℝ) * ((N : ℝ) ^ 4 / (b : ℝ))) := by gcongr
    _ = (52 / 3 : ℝ) * ((N : ℝ) ^ 7 / (b : ℝ)) := by ring
    _ ≤ 18 * ((N : ℝ) ^ 7 / (b : ℝ)) := by gcongr; norm_num
    _ = 18 * (N : ℝ) ^ 7 / (b : ℝ) := by ring

private theorem sum_filter_dvd_coord_sq_prod {d N b : ℕ} {j k : Fin d} (hjk : j ≠ k) :
    ∑ p ∈ (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
        (fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
      ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 * ((p.2 k - p.1 k : ℤ) : ℝ) ^ 2 =
    congSqDiffSum N b ^ 2 * (congPairCount N b : ℝ) ^ (d - 2) := by
  let f : Fin d → ℤ × ℤ → ℝ := fun i q ↦
    if i = j then ((q.2 - q.1 : ℤ) : ℝ) ^ 2
    else if i = k then ((q.2 - q.1 : ℤ) : ℝ) ^ 2
    else 1
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  have hlhs :
      ∑ p ∈ (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
          (fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
        ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 * ((p.2 k - p.1 k : ℤ) : ℝ) ^ 2 =
      ∑ p ∈ (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
          (fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
        ∏ i : Fin d, f i (p.1 i, p.2 i) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
    have h1 : f j (p.1 j, p.2 j) = ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 := by simp [f]
    have h2 : f k (p.1 k, p.2 k) = ((p.2 k - p.1 k : ℤ) : ℝ) ^ 2 := by simp [f, hjk.symm]
    have h3 : ∏ i ∈ (Finset.univ.erase j).erase k, f i (p.1 i, p.2 i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [f, hij, hik]
    rw [h1, h2, h3, mul_one]
  rw [hlhs, sum_filter_dvd_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
  have hj :
      ∑ q ∈ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
          (fun q : ℤ × ℤ ↦ (b : ℤ) ∣ q.1 - q.2), f j q =
        congSqDiffSum N b := by simp [f, congSqDiffSum_def]
  have hk :
      ∑ q ∈ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
          (fun q : ℤ × ℤ ↦ (b : ℤ) ∣ q.1 - q.2), f k q =
        congSqDiffSum N b := by simp [f, hjk.symm, congSqDiffSum_def]
  have hrest :
      ∏ i ∈ (Finset.univ.erase j).erase k,
          ∑ q ∈ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
            (fun q : ℤ × ℤ ↦ (b : ℤ) ∣ q.1 - q.2), f i q =
        (congPairCount N b : ℝ) ^ (d - 2) := by
    have hcongr :
        ∏ i ∈ (Finset.univ.erase j).erase k,
            ∑ q ∈ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
              (fun q : ℤ × ℤ ↦ (b : ℤ) ∣ q.1 - q.2), f i q =
          ∏ _i ∈ (Finset.univ.erase j).erase k, (congPairCount N b : ℝ) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [f, hij, hik, congPairCount_def]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hk_mem,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.sub_sub]
  rw [hj, hk, hrest]; ring

private theorem sum_visiblePairs_eucDist_pow_four_eq (d N : ℕ) :
    ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 4 =
      (∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4) +
        ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) *
          ∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) *
            congSqDiffSum N b ^ 2 * (congPairCount N b : ℝ) ^ (d - 2) := by
  have hpow4 (p : (Fin d → ℤ) × (Fin d → ℤ)) :
      eucDist p.1 p.2 ^ 4 =
        ∑ j : Fin d, ∑ k : Fin d,
          ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 * ((p.2 k - p.1 k : ℤ) : ℝ) ^ 2 := by
    rw [show eucDist p.1 p.2 ^ 4 = (eucDist p.1 p.2 ^ 2) ^ 2 by ring, eucDist_sq, sq,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [Int.cast_sub, Int.cast_sub]
  rw [Finset.sum_congr rfl fun p _ ↦ hpow4 p, Finset.sum_comm]
  let S₂ : ℝ := ∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) *
    congSqDiffSum N b ^ 2 * (congPairCount N b : ℝ) ^ (d - 2)
  have hinner (j : Fin d) :
      ∑ p ∈ visiblePairs d N,
          ∑ k : Fin d, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 * ((p.2 k - p.1 k : ℤ) : ℝ) ^ 2 =
        (∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4) +
          ((d - 1 : ℕ) : ℝ) * S₂ := by
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · exact Finset.sum_congr rfl fun p _ ↦ by ring
    · have hoff (k : Fin d) (hk : k ∈ Finset.univ.erase j) :
          ∑ p ∈ visiblePairs d N,
              ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 * ((p.2 k - p.1 k : ℤ) : ℝ) ^ 2 = S₂ := by
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        rw [sum_visiblePairs_eq_sum_moebius
          (fun p ↦ ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 * ((p.2 k - p.1 k : ℤ) : ℝ) ^ 2)
          (fun v ↦ by simp)]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [sum_filter_dvd_coord_sq_prod hjk, mul_assoc]
      rw [Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]

private theorem sum_visiblePairs_coord_fourth_le {d N : ℕ} (hd : 1 ≤ d) (hN : 3 * d ≤ N)
    (j : Fin d) :
    ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4 ≤
      3 * (N : ℝ) ^ (2 * d + 4) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  have hterm :
      ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4 ≤
        ((visiblePairs d N).card : ℝ) * (N : ℝ) ^ 4 := by
    calc
      ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4
        ≤ ∑ _p ∈ visiblePairs d N, (N : ℝ) ^ 4 := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp' := mem_visiblePairs.mp hp
            have hv := (mem_hypercubeLattice.mp hp'.1) j
            have hw := (mem_hypercubeLattice.mp hp'.2.1) j
            have hv0 : (0 : ℝ) ≤ p.1 j := by exact_mod_cast hv.1
            have hvN : (p.1 j : ℝ) ≤ N := by exact_mod_cast hv.2
            have hw0 : (0 : ℝ) ≤ p.2 j := by exact_mod_cast hw.1
            have hwN : (p.2 j : ℝ) ≤ N := by exact_mod_cast hw.2
            have habs : |((p.2 j - p.1 j : ℤ) : ℝ)| ≤ (N : ℝ) := by
              rw [Int.cast_sub, abs_le]; constructor <;> linarith
            have h4 : |((p.2 j - p.1 j : ℤ) : ℝ)| ^ 4 ≤ (N : ℝ) ^ 4 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 4
            rwa [(by decide : Even 4).pow_abs] at h4
      _ = ((visiblePairs d N).card : ℝ) * (N : ℝ) ^ 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((visiblePairs d N).card : ℝ) ≤ ((N : ℝ) + 1) ^ (2 * d) := by
    have hnat : (visiblePairs d N).card ≤ (N + 1) ^ (2 * d) := by
      have hsub : visiblePairs d N ⊆ hypercubeLattice d N ×ˢ hypercubeLattice d N := fun p hp ↦
        Finset.mem_product.mpr ⟨(mem_visiblePairs.mp hp).1, (mem_visiblePairs.mp hp).2.1⟩
      calc
        (visiblePairs d N).card
          ≤ (hypercubeLattice d N ×ˢ hypercubeLattice d N).card := Finset.card_le_card hsub
        _ = (N + 1) ^ d * (N + 1) ^ d := by rw [Finset.card_product, card_hypercubeLattice]
        _ = (N + 1) ^ (2 * d) := by rw [← pow_add, two_mul]
    exact_mod_cast hnat
  have hexp3 : Real.exp (2 / 3 : ℝ) ≤ 3 := by
    have h := Real.add_one_le_exp (-(2 / 3 : ℝ))
    rw [Real.exp_neg] at h
    have h1 : (1 / 3 : ℝ) ≤ (Real.exp (2 / 3 : ℝ))⁻¹ := by linarith
    rw [le_inv_comm₀ (by positivity) (Real.exp_pos _)] at h1
    linarith
  have hpow3 : ((N : ℝ) + 1) ^ (2 * d) ≤ 3 * (N : ℝ) ^ (2 * d) := by
    have hfac : (N : ℝ) + 1 = (N : ℝ) * (1 + 1 / (N : ℝ)) := by field_simp [hN_pos.ne']
    have hratio : (2 * (d : ℝ)) / (N : ℝ) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 3)]
      have : (3 * d : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h1 : (1 + 1 / (N : ℝ)) ^ (2 * d) ≤ 3 := by
      calc
        (1 + 1 / (N : ℝ)) ^ (2 * d)
          ≤ (Real.exp (1 / (N : ℝ))) ^ (2 * d) :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (1 / (N : ℝ))]) (2 * d)
        _ = Real.exp (((2 * d : ℕ) : ℝ) * (1 / (N : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((2 * (d : ℝ)) / (N : ℝ)) := by push_cast; ring_nf
        _ ≤ Real.exp (2 / 3 : ℝ) := Real.exp_le_exp.mpr hratio
        _ ≤ 3 := hexp3
    rw [hfac, mul_pow]
    calc
      (N : ℝ) ^ (2 * d) * (1 + 1 / (N : ℝ)) ^ (2 * d) ≤ (N : ℝ) ^ (2 * d) * 3 := by gcongr
      _ = 3 * (N : ℝ) ^ (2 * d) := by ring
  calc
    ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4
      ≤ ((visiblePairs d N).card : ℝ) * (N : ℝ) ^ 4 := hterm
    _ ≤ ((N : ℝ) + 1) ^ (2 * d) * (N : ℝ) ^ 4 := by gcongr
    _ ≤ (3 * (N : ℝ) ^ (2 * d)) * (N : ℝ) ^ 4 := by gcongr
    _ = 3 * (N : ℝ) ^ (2 * d + 4) := by rw [pow_add]; ring

private theorem congSqDiffSum_sq_mul_pow_sub_bound {d N b : ℕ}
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hbN : b ≤ N) :
    |congSqDiffSum N b ^ 2 * (congPairCount N b : ℝ) ^ (d - 2) -
        (N : ℝ) ^ (2 * d + 4) / (36 * (b : ℝ) ^ d)| ≤
      217 * ((N : ℝ) ^ (2 * d + 4) / 36) *
        ((1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1)) := by
  have hN1 : 1 ≤ N := hb.trans hbN
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  set u : ℝ := 3 * (b : ℝ) / N
  have hu_nn : 0 ≤ u := by positivity
  have hpow_b : (b : ℝ) ^ d = (b : ℝ) ^ 2 * (b : ℝ) ^ (d - 2) := by
    rw [← pow_add]; congr 1; omega
  have hpow_N : (N : ℝ) ^ (2 * d + 4) = (N : ℝ) ^ 8 * (N : ℝ) ^ (2 * (d - 2)) := by
    rw [← pow_add]; congr 1; omega
  have htarget :
      (N : ℝ) ^ (2 * d + 4) / (36 * (b : ℝ) ^ d) =
        ((N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2)) * ((N : ℝ) ^ 2 / (b : ℝ)) ^ (d - 2) := by
    rw [div_pow, ← pow_mul, hpow_N, hpow_b]; ring
  have hsplit :
      congSqDiffSum N b ^ 2 * (congPairCount N b : ℝ) ^ (d - 2) -
          (N : ℝ) ^ (2 * d + 4) / (36 * (b : ℝ) ^ d) =
        (congSqDiffSum N b ^ 2 - (N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2)) *
            (congPairCount N b : ℝ) ^ (d - 2) +
          ((N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2)) *
            ((congPairCount N b : ℝ) ^ (d - 2) - ((N : ℝ) ^ 2 / (b : ℝ)) ^ (d - 2)) := by
    rw [htarget]; ring
  have hH_le :
      (congPairCount N b : ℝ) ^ (d - 2) ≤
        ((N : ℝ) ^ (2 * (d - 2)) / (b : ℝ) ^ (d - 2)) * (1 + u) ^ (d - 2) := by
    have h1 := congPairCount_le hb hbN
    have hfac : (N : ℝ) ^ 2 / (b : ℝ) + 3 * (N : ℝ) = ((N : ℝ) ^ 2 / (b : ℝ)) * (1 + u) := by
      dsimp only [u]; field_simp [hb_pos.ne', hN_pos.ne']
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (d - 2)
    rw [hfac, mul_pow, div_pow, ← pow_mul] at hpow
    exact hpow
  have hH_nn : 0 ≤ (congPairCount N b : ℝ) ^ (d - 2) := pow_nonneg (Nat.cast_nonneg _) _
  have hterm1 :
      |(congSqDiffSum N b ^ 2 - (N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2)) *
          (congPairCount N b : ℝ) ^ (d - 2)| ≤
        216 * ((N : ℝ) ^ (2 * d + 4) / 36) * ((1 : ℝ) / (b : ℝ) ^ d * (((1 + u) ^ d) - 1)) := by
    rw [abs_mul, abs_of_nonneg hH_nn]
    have hA2 := congSqDiffSum_sq_sub_bound hb hbN
    have hu_le : u * (1 + u) ^ (d - 2) ≤ (1 + u) ^ d - 1 := by
      have h1 : (1 + u) ^ (d - 2) ≤ (1 + u) ^ (d - 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc
        u * (1 + u) ^ (d - 2) ≤ u * (1 + u) ^ (d - 1) := by gcongr
        _ ≤ (1 + u) ^ d - 1 := mul_one_add_pow_pred_le hu_nn (by omega)
    calc
      |congSqDiffSum N b ^ 2 - (N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2)| *
          (congPairCount N b : ℝ) ^ (d - 2)
        ≤ (18 * (N : ℝ) ^ 7 / (b : ℝ)) *
            (((N : ℝ) ^ (2 * (d - 2)) / (b : ℝ) ^ (d - 2)) * (1 + u) ^ (d - 2)) := by gcongr
      _ = 216 * ((N : ℝ) ^ (2 * d + 4) / 36) *
            ((1 : ℝ) / (b : ℝ) ^ d * (u * (1 + u) ^ (d - 2))) := by
              dsimp only [u]; rw [hpow_N, hpow_b]; field_simp [hb_pos.ne', hN_pos.ne']; ring
      _ ≤ 216 * ((N : ℝ) ^ (2 * d + 4) / 36) * ((1 : ℝ) / (b : ℝ) ^ d * (((1 + u) ^ d) - 1)) := by
              gcongr
  have hterm2 :
      |((N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2)) *
          ((congPairCount N b : ℝ) ^ (d - 2) - ((N : ℝ) ^ 2 / (b : ℝ)) ^ (d - 2))| ≤
        ((N : ℝ) ^ (2 * d + 4) / 36) * ((1 : ℝ) / (b : ℝ) ^ d * (((1 + u) ^ d) - 1)) := by
    have hpow := congPairCount_pow_sub_bound (d := d - 2) hN1 hb hbN
    have hA_nn : 0 ≤ (N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2) := by positivity
    rw [abs_mul, abs_of_nonneg hA_nn, abs_of_nonneg hpow.1]
    have hpow_le : (1 + u) ^ (d - 2) - 1 ≤ (1 + u) ^ d - 1 := by
      linarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + u) (by omega : d - 2 ≤ d)]
    calc
      ((N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2)) *
          ((congPairCount N b : ℝ) ^ (d - 2) - ((N : ℝ) ^ 2 / (b : ℝ)) ^ (d - 2))
        ≤ ((N : ℝ) ^ 8 / (36 * (b : ℝ) ^ 2)) *
            ((N : ℝ) ^ (2 * (d - 2)) / (b : ℝ) ^ (d - 2) * ((1 + u) ^ (d - 2) - 1)) := by
              gcongr; exact hpow.2
      _ = ((N : ℝ) ^ (2 * d + 4) / 36) * ((1 : ℝ) / (b : ℝ) ^ d * ((1 + u) ^ (d - 2) - 1)) := by
              rw [hpow_N, hpow_b]; field_simp [hb_pos.ne']
      _ ≤ ((N : ℝ) ^ (2 * d + 4) / 36) * ((1 : ℝ) / (b : ℝ) ^ d * (((1 + u) ^ d) - 1)) := by gcongr
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Asymptotic estimate for $\Sigma_{\mathrm{vis}} = \sum_{(\mathbf{v}, \mathbf{w}) \in \Omega}
\mathfrak{d}^4(\mathbf{v}, \mathbf{w})$ (`eqM2a27`–`eqM2a30`, `main.tex` lines 1646–1669): for
$d \ge 3$ and $N \ge 3 d$,
$$\left|\Sigma_{\mathrm{vis}} - \frac{d^2 N^{2d+4}}{36 \zeta(d)}\right|
\le 4 d N^{2d+4} + 700 d^3 N^{2d+3}.$$ -/
theorem sum_visiblePairs_eucDist_pow_four_bound {d N : ℕ} (hd : 3 ≤ d) (hN : 3 * d ≤ N) :
    |∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 4 -
        (d : ℝ) ^ 2 * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)| ≤
      4 * (d : ℝ) * (N : ℝ) ^ (2 * d + 4) + 700 * (d : ℝ) ^ 3 * (N : ℝ) ^ (2 * d + 3) := by
  have hd2 : 2 ≤ d := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hz_gt1 : 1 < realZeta d := one_lt_realZeta hd2
  let S₂ : ℝ := ∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) *
    congSqDiffSum N b ^ 2 * (congPairCount N b : ℝ) ^ (d - 2)
  have hS₂_bound :
      |S₂ - (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)| ≤
        700 * (d : ℝ) * (N : ℝ) ^ (2 * d + 3) := by
    let U₁ : ℝ :=
      ((N : ℝ) ^ (2 * d + 4) / 36) *
        (∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d - (realZeta d)⁻¹)
    let U₂ : ℝ :=
      ∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) *
        (congSqDiffSum N b ^ 2 * (congPairCount N b : ℝ) ^ (d - 2) -
          (N : ℝ) ^ (2 * d + 4) / (36 * (b : ℝ) ^ d))
    have hdecomp : S₂ - (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d) = U₁ + U₂ := by
      dsimp only [S₂, U₁, U₂]
      rw [mul_sub, Finset.mul_sum, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
      have hsum :
          ∑ b ∈ Finset.Icc 1 N,
              ((N : ℝ) ^ (2 * d + 4) / 36 * ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d) +
                (ArithmeticFunction.moebius b : ℝ) *
                  (congSqDiffSum N b ^ 2 * (congPairCount N b : ℝ) ^ (d - 2) -
                    (N : ℝ) ^ (2 * d + 4) / (36 * (b : ℝ) ^ d))) =
            ∑ b ∈ Finset.Icc 1 N,
              (ArithmeticFunction.moebius b : ℝ) * congSqDiffSum N b ^ 2 *
                (congPairCount N b : ℝ) ^ (d - 2) :=
        Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hsum]; ring
    have hne2 : d ≠ 2 := by omega
    have hU₁ : |U₁| ≤ ((N : ℝ) ^ (2 * d + 4) / 36) * ((d : ℝ) / N) := by
      dsimp only [U₁]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have htail := (sum_moebius_div_pow_tail hd2 hN1).trans (inv_sub_one_mul_pow_le hd2 hN)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at htail
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    have hU₂ : |U₂| ≤ 217 * ((N : ℝ) ^ (2 * d + 4) / 36) * (100 * (d : ℝ) / N) := by
      dsimp only [U₂]
      have hbin := sum_binomial_harmonic_bound hd2 hN
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hbin
      calc
        |∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) *
              (congSqDiffSum N b ^ 2 * (congPairCount N b : ℝ) ^ (d - 2) -
                (N : ℝ) ^ (2 * d + 4) / (36 * (b : ℝ) ^ d))|
          ≤ ∑ b ∈ Finset.Icc 1 N,
              |(ArithmeticFunction.moebius b : ℝ) *
                (congSqDiffSum N b ^ 2 * (congPairCount N b : ℝ) ^ (d - 2) -
                  (N : ℝ) ^ (2 * d + 4) / (36 * (b : ℝ) ^ d))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ Finset.Icc 1 N,
              217 * ((N : ℝ) ^ (2 * d + 4) / 36) *
                ((1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1)) := by
              refine Finset.sum_le_sum fun b hb ↦ ?_
              rw [abs_mul]
              have hmu : |(ArithmeticFunction.moebius b : ℝ)| ≤ 1 := by
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)
              have hterm := congSqDiffSum_sq_mul_pow_sub_bound hd2
                (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
              simpa only [one_mul] using mul_le_mul hmu hterm (abs_nonneg _) zero_le_one
        _ = 217 * ((N : ℝ) ^ (2 * d + 4) / 36) *
              ∑ b ∈ Finset.Icc 1 N,
                (1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1) := by
              rw [Finset.mul_sum]
        _ ≤ 217 * ((N : ℝ) ^ (2 * d + 4) / 36) * (100 * (d : ℝ) / N) :=
              mul_le_mul_of_nonneg_left hbin (by positivity)
    have hpow_div : (N : ℝ) ^ (2 * d + 4) / (N : ℝ) = (N : ℝ) ^ (2 * d + 3) := by
      rw [show 2 * d + 4 = (2 * d + 3) + 1 by omega, pow_succ]
      field_simp [hN_pos.ne']
    have hdN_nn : 0 ≤ (d : ℝ) * (N : ℝ) ^ (2 * d + 3) := by positivity
    rw [hdecomp]
    calc
      |U₁ + U₂| ≤ |U₁| + |U₂| := abs_add_le U₁ U₂
      _ ≤ ((N : ℝ) ^ (2 * d + 4) / 36) * ((d : ℝ) / N) +
            217 * ((N : ℝ) ^ (2 * d + 4) / 36) * (100 * (d : ℝ) / N) := add_le_add hU₁ hU₂
      _ = (21701 / 36 : ℝ) * ((d : ℝ) * ((N : ℝ) ^ (2 * d + 4) / (N : ℝ))) := by ring
      _ = (21701 / 36 : ℝ) * ((d : ℝ) * (N : ℝ) ^ (2 * d + 3)) := by rw [hpow_div]
      _ ≤ 700 * ((d : ℝ) * (N : ℝ) ^ (2 * d + 3)) := by gcongr; norm_num
      _ = 700 * (d : ℝ) * (N : ℝ) ^ (2 * d + 3) := by ring
  rw [sum_visiblePairs_eucDist_pow_four_eq,
    show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]]
  have hrewrite :
      (∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4) +
          (d : ℝ) * ((d : ℝ) - 1) * S₂ -
          (d : ℝ) ^ 2 * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d) =
        ((∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4) -
            (d : ℝ) * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)) +
          (d : ℝ) * ((d : ℝ) - 1) * (S₂ - (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)) := by ring
  rw [hrewrite]
  have hdiag_nn :
      0 ≤ ∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hdiag_le :
      ∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4 ≤
        3 * (d : ℝ) * (N : ℝ) ^ (2 * d + 4) := by
    calc
      ∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4
        ≤ ∑ _j : Fin d, 3 * (N : ℝ) ^ (2 * d + 4) :=
            Finset.sum_le_sum fun j _ ↦ sum_visiblePairs_coord_fourth_le (by omega) hN j
      _ = 3 * (d : ℝ) * (N : ℝ) ^ (2 * d + 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsub_le : (d : ℝ) * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d) ≤
      (d : ℝ) * (N : ℝ) ^ (2 * d + 4) :=
    div_le_self (by positivity) (by linarith)
  have hpart1 :
      |(∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4) -
          (d : ℝ) * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)| ≤
        4 * (d : ℝ) * (N : ℝ) ^ (2 * d + 4) := by
    have hsub_nn : 0 ≤ (d : ℝ) * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d) := by positivity
    calc
      |(∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4) -
            (d : ℝ) * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)|
        ≤ |∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4| +
            |(d : ℝ) * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)| := abs_sub _ _
      _ = (∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 4) +
            (d : ℝ) * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d) := by
            rw [abs_of_nonneg hdiag_nn, abs_of_nonneg hsub_nn]
      _ ≤ 4 * (d : ℝ) * (N : ℝ) ^ (2 * d + 4) := by linarith
  have hpart2 :
      |(d : ℝ) * ((d : ℝ) - 1) * (S₂ - (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d))| ≤
        700 * (d : ℝ) ^ 3 * (N : ℝ) ^ (2 * d + 3) := by
    have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      linarith
    have hd_prod : (d : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := by nlinarith
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) hd1_nn)]
    calc
      (d : ℝ) * ((d : ℝ) - 1) * |S₂ - (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)|
        ≤ (d : ℝ) ^ 2 * (700 * (d : ℝ) * (N : ℝ) ^ (2 * d + 3)) := by gcongr
      _ = 700 * (d : ℝ) ^ 3 * (N : ℝ) ^ (2 * d + 3) := by ring
  exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)

/-! ### `LemmaEstimateM2vis` (`eqAis2`) -/

/-- Effective upper bound for the second moment about the mean
$\mathfrak{M}_{2, \mathrm{vis}}(d, N)$ (`LemmaEstimateM2vis`, `eqAis2`, `main.tex` lines
1674–1683): there exists an absolute constant $C_2 > 0$ such that for all $d \ge 2$ and
$N \ge 3 d$, $\mathfrak{M}_{2, \mathrm{vis}}(d, N) \le C_2 (d N^4 + d^3 N^3)$. -/
theorem lemmaEstimateM2vis :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {d N : ℕ}, 2 ≤ d → 3 * d ≤ N →
      secondMomentVis d N ≤ C₂ * ((d : ℝ) * (N : ℝ) ^ 4 + (d : ℝ) ^ 3 * (N : ℝ) ^ 3) := by
  obtain ⟨C₀, hC₀_pos, hOmega⟩ := lemmaEstimateOmega
  obtain ⟨K₀, _hK₀_ge, hOmega_lb⟩ := exists_card_visiblePairs_ge
  obtain ⟨C₁, hC₁_pos, hAvis⟩ := lemmaEstimateAvis
  let C₂ : ℝ := max (K₀ : ℝ) (2800 + C₀ + 2 * C₁) + 2
  have hC₂_pos : 0 < C₂ := by
    have : 0 ≤ max (K₀ : ℝ) (2800 + C₀ + 2 * C₁) := le_max_of_le_left (Nat.cast_nonneg K₀)
    linarith
  have hK₀_le : (K₀ : ℝ) ≤ C₂ := by linarith [le_max_left (K₀ : ℝ) (2800 + C₀ + 2 * C₁)]
  have hbig_le : 2800 + C₀ + 2 * C₁ ≤ C₂ := by
    linarith [le_max_right (K₀ : ℝ) (2800 + C₀ + 2 * C₁)]
  refine ⟨C₂, hC₂_pos, fun {d N} hd hN ↦ ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have htriv := secondMomentVis_le 2 N
    have hN3_nn : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
    have hN4_nn : (0 : ℝ) ≤ (N : ℝ) ^ 4 := by positivity
    have h2_le : (2 : ℝ) ≤ C₂ := by
      have : 0 ≤ max (K₀ : ℝ) (2800 + C₀ + 2 * C₁) := le_max_of_le_left (Nat.cast_nonneg K₀)
      linarith
    calc
      secondMomentVis 2 N ≤ (2 : ℝ) ^ 2 * (N : ℝ) ^ 4 := htriv
      _ ≤ 2 * ((2 : ℝ) * (N : ℝ) ^ 4 + (2 : ℝ) ^ 3 * (N : ℝ) ^ 3) := by nlinarith
      _ ≤ C₂ * ((2 : ℝ) * (N : ℝ) ^ 4 + (2 : ℝ) ^ 3 * (N : ℝ) ^ 3) := by gcongr
  · by_cases hsmall : N < K₀ * d
    · have htriv := secondMomentVis_le d N
      have hNR : (N : ℝ) ≤ (K₀ : ℝ) * (d : ℝ) := by exact_mod_cast hsmall.le
      have hdN4_nn : 0 ≤ (d : ℝ) * (N : ℝ) ^ 4 := by positivity
      calc
        secondMomentVis d N ≤ (d : ℝ) ^ 2 * (N : ℝ) ^ 4 := htriv
        _ = (d : ℝ) ^ 2 * (N : ℝ) * (N : ℝ) ^ 3 := by ring
        _ ≤ (d : ℝ) ^ 2 * ((K₀ : ℝ) * (d : ℝ)) * (N : ℝ) ^ 3 := by gcongr
        _ = (K₀ : ℝ) * ((d : ℝ) ^ 3 * (N : ℝ) ^ 3) := by ring
        _ ≤ (K₀ : ℝ) * ((d : ℝ) * (N : ℝ) ^ 4 + (d : ℝ) ^ 3 * (N : ℝ) ^ 3) := by gcongr; linarith
        _ ≤ C₂ * ((d : ℝ) * (N : ℝ) ^ 4 + (d : ℝ) ^ 3 * (N : ℝ) ^ 3) := by gcongr
    · push Not at hsmall
      have hN1 : 1 ≤ N := by omega
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have hz_pos : 0 < realZeta d := lt_trans zero_lt_one (one_lt_realZeta hd)
      have hz_le : realZeta d ≤ 2 := realZeta_le_two hd
      have hcard_pos : (0 : ℝ) < (visiblePairs d N).card :=
        Nat.cast_pos.mpr (card_visiblePairs_pos (by omega) hN1)
      have hlb4 : (N : ℝ) ^ (2 * d) / 4 ≤ ((visiblePairs d N).card : ℝ) :=
        (by gcongr; linarith : (N : ℝ) ^ (2 * d) / 4 ≤ (N : ℝ) ^ (2 * d) / (2 * realZeta d)).trans
          (hOmega_lb hd hsmall)
      have hinv_le : ((visiblePairs d N).card : ℝ)⁻¹ ≤ 4 / (N : ℝ) ^ (2 * d) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hcard_pos (by positivity)]; linarith
      rw [secondMomentVis_eq_sub_sq (by omega) hN1]
      let S4 : ℝ := ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 4
      have hsplit :
          ((visiblePairs d N).card : ℝ)⁻¹ * S4 - avgSqDist d N ^ 2 =
            ((visiblePairs d N).card : ℝ)⁻¹ *
                (S4 - (d : ℝ) ^ 2 * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)) +
              (((d : ℝ) ^ 2 * (N : ℝ) ^ 4 / (36 * ((visiblePairs d N).card : ℝ))) *
                ((N : ℝ) ^ (2 * d) / realZeta d - ((visiblePairs d N).card : ℝ))) +
              ((d : ℝ) ^ 2 * (N : ℝ) ^ 4 / 36 - avgSqDist d N ^ 2) := by
        rw [show (N : ℝ) ^ (2 * d + 4) = (N : ℝ) ^ (2 * d) * (N : ℝ) ^ 4 by rw [pow_add]]
        field_simp [hcard_pos.ne', hz_pos.ne']; ring
      have hA1 :
          ((visiblePairs d N).card : ℝ)⁻¹ *
              (S4 - (d : ℝ) ^ 2 * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)) ≤
            16 * (d : ℝ) * (N : ℝ) ^ 4 + 2800 * (d : ℝ) ^ 3 * (N : ℝ) ^ 3 := by
        have hS4 := sum_visiblePairs_eucDist_pow_four_bound hd3 hN
        have hpow4 : (N : ℝ) ^ (2 * d + 4) = (N : ℝ) ^ (2 * d) * (N : ℝ) ^ 4 := by rw [pow_add]
        have hpow3 : (N : ℝ) ^ (2 * d + 3) = (N : ℝ) ^ (2 * d) * (N : ℝ) ^ 3 := by rw [pow_add]
        calc
          ((visiblePairs d N).card : ℝ)⁻¹ *
              (S4 - (d : ℝ) ^ 2 * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d))
            ≤ ((visiblePairs d N).card : ℝ)⁻¹ *
                |S4 - (d : ℝ) ^ 2 * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
          _ ≤ (4 / (N : ℝ) ^ (2 * d)) *
                (4 * (d : ℝ) * (N : ℝ) ^ (2 * d + 4) +
                  700 * (d : ℝ) ^ 3 * (N : ℝ) ^ (2 * d + 3)) :=
                mul_le_mul hinv_le hS4 (abs_nonneg _) (by positivity)
          _ = 16 * (d : ℝ) * (N : ℝ) ^ 4 + 2800 * (d : ℝ) ^ 3 * (N : ℝ) ^ 3 := by
                rw [hpow4, hpow3]; field_simp [hN_pos.ne']; ring
      have hne2 : d ≠ 2 := by omega
      have hA2 :
          ((d : ℝ) ^ 2 * (N : ℝ) ^ 4 / (36 * ((visiblePairs d N).card : ℝ))) *
              ((N : ℝ) ^ (2 * d) / realZeta d - ((visiblePairs d N).card : ℝ)) ≤
            C₀ * (d : ℝ) ^ 3 * (N : ℝ) ^ 3 := by
        have hOm := hOmega hd hN
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hOm
        have hpow_eq : (N : ℝ) ^ (2 * d) = (N : ℝ) ^ (2 * d - 1) * (N : ℝ) := by
          have hexp : 2 * d = (2 * d - 1) + 1 := by omega
          conv_lhs => rw [hexp, pow_succ]
        have hcoeff :
            (d : ℝ) ^ 2 * (N : ℝ) ^ 4 / (36 * ((visiblePairs d N).card : ℝ)) ≤
              (d : ℝ) ^ 2 * (N : ℝ) ^ 4 / (9 * (N : ℝ) ^ (2 * d)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hdN_nn : 0 ≤ (d : ℝ) ^ 2 * (N : ℝ) ^ 4 := by positivity
          nlinarith
        have hdiff_le :
            (N : ℝ) ^ (2 * d) / realZeta d - ((visiblePairs d N).card : ℝ) ≤
              |((visiblePairs d N).card : ℝ) - (N : ℝ) ^ (2 * d) / realZeta d| := by
          rw [abs_sub_comm]; exact le_abs_self _
        calc
          ((d : ℝ) ^ 2 * (N : ℝ) ^ 4 / (36 * ((visiblePairs d N).card : ℝ))) *
              ((N : ℝ) ^ (2 * d) / realZeta d - ((visiblePairs d N).card : ℝ))
            ≤ ((d : ℝ) ^ 2 * (N : ℝ) ^ 4 / (36 * ((visiblePairs d N).card : ℝ))) *
                |((visiblePairs d N).card : ℝ) - (N : ℝ) ^ (2 * d) / realZeta d| :=
                mul_le_mul_of_nonneg_left hdiff_le (by positivity)
          _ ≤ ((d : ℝ) ^ 2 * (N : ℝ) ^ 4 / (9 * (N : ℝ) ^ (2 * d))) *
                (C₀ * (d : ℝ) * (N : ℝ) ^ (2 * d - 1)) :=
                mul_le_mul hcoeff hOm (abs_nonneg _) (by positivity)
          _ = (C₀ / 9) * ((d : ℝ) ^ 3 * (N : ℝ) ^ 3) := by
                rw [hpow_eq]; field_simp [hN_pos.ne']
          _ ≤ C₀ * ((d : ℝ) ^ 3 * (N : ℝ) ^ 3) := by gcongr; linarith
          _ = C₀ * (d : ℝ) ^ 3 * (N : ℝ) ^ 3 := by ring
      have hB :
          (d : ℝ) ^ 2 * (N : ℝ) ^ 4 / 36 - avgSqDist d N ^ 2 ≤
            2 * C₁ * (d : ℝ) ^ 3 * (N : ℝ) ^ 3 := by
        have hAv := hAvis hd hN
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hAv
        have hA0 := avgSqDist_nonneg d N
        have hAle := avgSqDist_le d N
        have hfac :
            (d : ℝ) ^ 2 * (N : ℝ) ^ 4 / 36 - avgSqDist d N ^ 2 =
              ((d : ℝ) * (N : ℝ) ^ 2 / 6 - avgSqDist d N) *
                ((d : ℝ) * (N : ℝ) ^ 2 / 6 + avgSqDist d N) := by ring
        rw [hfac]
        have hsub : (d : ℝ) * (N : ℝ) ^ 2 / 6 - avgSqDist d N ≤ C₁ * (d : ℝ) ^ 2 * (N : ℝ) := by
          have : (d : ℝ) * (N : ℝ) ^ 2 / 6 - avgSqDist d N ≤
              |avgSqDist d N - (d : ℝ) * (N : ℝ) ^ 2 / 6| := by
            rw [abs_sub_comm]; exact le_abs_self _
          exact this.trans hAv
        have hsum_le : (d : ℝ) * (N : ℝ) ^ 2 / 6 + avgSqDist d N ≤ 2 * (d : ℝ) * (N : ℝ) ^ 2 := by
          linarith [show (0 : ℝ) ≤ (d : ℝ) * (N : ℝ) ^ 2 by positivity]
        calc
          ((d : ℝ) * (N : ℝ) ^ 2 / 6 - avgSqDist d N) *
              ((d : ℝ) * (N : ℝ) ^ 2 / 6 + avgSqDist d N)
            ≤ (C₁ * (d : ℝ) ^ 2 * (N : ℝ)) * (2 * (d : ℝ) * (N : ℝ) ^ 2) :=
              mul_le_mul hsub hsum_le (by positivity) (by positivity)
          _ = 2 * C₁ * (d : ℝ) ^ 3 * (N : ℝ) ^ 3 := by ring
      rw [hsplit]
      have hdN4_nn : 0 ≤ (d : ℝ) * (N : ℝ) ^ 4 := by positivity
      have hd3N3_nn : 0 ≤ (d : ℝ) ^ 3 * (N : ℝ) ^ 3 := by positivity
      have h16_le : (16 : ℝ) ≤ C₂ := by linarith
      calc
        ((visiblePairs d N).card : ℝ)⁻¹ *
              (S4 - (d : ℝ) ^ 2 * (N : ℝ) ^ (2 * d + 4) / (36 * realZeta d)) +
            ((d : ℝ) ^ 2 * (N : ℝ) ^ 4 / (36 * ((visiblePairs d N).card : ℝ))) *
              ((N : ℝ) ^ (2 * d) / realZeta d - ((visiblePairs d N).card : ℝ)) +
            ((d : ℝ) ^ 2 * (N : ℝ) ^ 4 / 36 - avgSqDist d N ^ 2)
          ≤ 16 * ((d : ℝ) * (N : ℝ) ^ 4) +
              (2800 + C₀ + 2 * C₁) * ((d : ℝ) ^ 3 * (N : ℝ) ^ 3) := by linarith
        _ ≤ C₂ * ((d : ℝ) * (N : ℝ) ^ 4) + C₂ * ((d : ℝ) ^ 3 * (N : ℝ) ^ 3) := by gcongr
        _ = C₂ * ((d : ℝ) * (N : ℝ) ^ 4 + (d : ℝ) ^ 3 * (N : ℝ) ^ 3) := by ring

end Papers.arxiv_2204_03147

end
