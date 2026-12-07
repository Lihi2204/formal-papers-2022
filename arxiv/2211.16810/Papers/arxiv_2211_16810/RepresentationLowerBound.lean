module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang,
   Yutong Xia, "A note on additive complements of the squares", arXiv:2211.16810 (v3),
   https://arxiv.org/abs/2211.16810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SquareComplement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lower Bounds on Sum Representations for Additive Complements of Squares

This module formalizes Section 2 and Theorem 1.1 of Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang, and
Yutong Xia, *A note on additive complements of squares* (`arXiv:2211.16810`), establishing
square-root excess lower bounds for the cumulative representation count
`∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares W n - N` of any additive complement `W ⊆ ℕ` of
`Set.positiveSquares`:

1. **Uniform residue-class excess lemma
   (`Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_one_ge_realCount_sub_two`,
   `Papers.arxiv_2211_16810.eventually_sum_Icc_sumRepCount_sub_one_ge_realCount_sub_two`)**:
   for admissible parameters `δ, δ₀ > 0` satisfying `δ ^ 2 + δ₀ ≤ 1` and
   `(1 / 16) * δ₀ ^ 2 / δ ^ 2 + δ₀ < 1`, and any subset `D ⊆ ℕ` lying in a single residue class
   modulo `4 * ⌊δ * √N⌋₊`, the representation excess over `n ≤ N` (equivalently `1 ≤ n ≤ N`) is
   eventually at least `(D.realCount (δ₀ * N) : ℤ) - 2`, uniformly in `D`.
2. **Parametric and numerical square-root excess bounds
   (`Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge_of_admissible`,
   `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge`,
   `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge_rpow`,
   `Papers.arxiv_2211_16810.eventually_rpow_quarter_mul_log_le_sum_sumRepCount_sub`,
   `Papers.arxiv_2211_16810.exists_pos_rpow_quarter_mul_log_le_sum_sumRepCount_sub`)**:
   partitioning an additive complement `W` into `4 * ⌊δ * √N⌋₊` residue classes and combining the
   Cilleruelo–Habsieger `4 / π` counting bound yields `((4 / π) * √δ₀ - 8 * δ - ε) * √N` excess,
   specialized at `(δ, δ₀) = (0.022, 0.084)` to obtain `0.193 * √N` (`0.193 * N ^ (1 / 2)`) and
   recover Chen–Fang's `N ^ (1 / 4) * log N` growth bound.
3. **Intended-domain non-vacuity on `Set.dyadicSquareComplement`
   (`Papers.arxiv_2211_16810.eventually_sum_sumRepCount_dyadicSquareComplement_sub_ge`,
   `Papers.arxiv_2211_16810.eventually_exists_residue_dyadicSquareComplement_realCount_gt_two`)**:
   instantiates the `0.193 * √N` representation-excess lower bound simultaneously with the
   `25 * √N` sparsity upper bound on `Set.dyadicSquareComplement`, and exhibits a residue-class
   subset `D ⊆ Set.dyadicSquareComplement` modulo `4 * ⌊0.022 * √N⌋₊` with strictly positive
   excess lower bound `(D.realCount (0.084 * N) : ℤ) - 2 > 0`.

## Main declarations

- `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_one_ge_realCount_sub_two`: uniform
  residue-class lower bound over `Finset.Iic N` for `sumRepCount positiveSquares D`.
- `Papers.arxiv_2211_16810.eventually_sum_Icc_sumRepCount_sub_one_ge_realCount_sub_two`:
  equivalent residue-class lower bound over `Finset.Icc 1 N`.
- `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge_of_admissible`: parametric
  `((4 / π) * √δ₀ - 8 * δ - ε) * √N` cumulative representation-excess lower bound for additive
  complements of `Set.positiveSquares`.
- `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge`: concrete `0.193 * √N` cumulative
  representation-excess lower bound for additive complements of `Set.positiveSquares`.
- `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge_rpow`: `0.193 * N ^ (1 / 2)` form
  of Theorem 1.1.
- `Papers.arxiv_2211_16810.eventually_rpow_quarter_mul_log_le_sum_sumRepCount_sub`: corollary
  dominating `C * N ^ (1 / 4) * log N` for every `C : ℝ`.
- `Papers.arxiv_2211_16810.exists_pos_rpow_quarter_mul_log_le_sum_sumRepCount_sub`: existential
  `∃ C > 0, C * N ^ (1 / 4) * log N ≤ ...` form of Chen–Fang's growth bound.
- `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_dyadicSquareComplement_sub_ge`: joint
  `0.193 * √N` excess lower bound and `25 * √N` counting upper bound on
  `Set.dyadicSquareComplement`.
- `Papers.arxiv_2211_16810.eventually_exists_residue_dyadicSquareComplement_realCount_gt_two`:
  existence of a residue-class subset `D ⊆ Set.dyadicSquareComplement` modulo
  `4 * ⌊0.022 * √N⌋₊` with `0 < (D.realCount (0.084 * N) : ℤ) - 2`.

## Source correspondence

Corresponds to Section 1 and Section 2 of
`main.tex`:

-  (including , , ):
  `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_one_ge_realCount_sub_two`,
  `Papers.arxiv_2211_16810.eventually_sum_Icc_sumRepCount_sub_one_ge_realCount_sub_two`
- , , , , :
  `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge_of_admissible`
- :
  `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge`,
  `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge_rpow`
- :
  `Papers.arxiv_2211_16810.eventually_rpow_quarter_mul_log_le_sum_sumRepCount_sub`,
  `Papers.arxiv_2211_16810.exists_pos_rpow_quarter_mul_log_le_sum_sumRepCount_sub`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_16810

open Set

/-! ### 1. Residue-class representation excess lemma -/

section ResidueClassLemma

private lemma filter_Iic_one_le_sumRepCount_positiveSquares_eq (D : Set ℕ) (N : ℕ) :
    (Finset.Iic N).filter (fun n ↦ 1 ≤ sumRepCount positiveSquares D n) =
      (Finset.Icc 1 N).filter (fun n ↦ 1 ≤ sumRepCount positiveSquares D n) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
  constructor
  · rintro ⟨hnN, hrep⟩
    refine ⟨⟨?_, hnN⟩, hrep⟩
    by_contra hn0
    have h0 : n = 0 := by omega
    rw [h0, sumRepCount_positiveSquares_zero_left] at hrep
    omega
  · rintro ⟨⟨_, hnN⟩, hrep⟩
    exact ⟨hnN, hrep⟩

private lemma exists_common_square_rep_of_lt {α : ℝ} {N a b d₁ d : ℕ}
    (hα : 0 ≤ α) (hN : 1 ≤ N) (hb : 1 ≤ b) (hba : b < a) (hd : d = d₁ + 4 * a * b)
    (ha_le : (a : ℝ) ≤ α * Real.sqrt (N : ℝ)) (hαd : α ^ 2 * (N : ℝ) + (d : ℝ) ≤ (N : ℝ)) :
    ∃ n ≤ N, d₁ ≤ n ∧ n - d₁ ∈ positiveSquares ∧ d ≤ n ∧ n - d ∈ positiveSquares := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let x : ℕ := a + b
  let y : ℕ := a - b
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hy_lt : (y : ℝ) < α * Real.sqrt (N : ℝ) :=
    (Nat.cast_lt.mpr (by omega : y < a)).trans_le ha_le
  have hy_sq : (y : ℝ) ^ 2 < α ^ 2 * (N : ℝ) := by
    have hmul : (y : ℝ) ^ 2 < (α * Real.sqrt (N : ℝ)) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg (Nat.cast_nonneg y),
        abs_of_nonneg (by positivity)]; exact hy_lt)
    rwa [mul_pow, Real.sq_sqrt hN_pos.le] at hmul
  have hyd_le : y ^ 2 + d ≤ N := by
    have hlt_real : ((y ^ 2 + d : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
    exact le_of_lt (Nat.cast_lt.mp hlt_real)
  have hxy_eq : x ^ 2 + d₁ = y ^ 2 + d := by
    have hy_cast : (y : ℤ) = (a : ℤ) - (b : ℤ) := Nat.cast_sub hba.le
    have heq_int : ((x ^ 2 + d₁ : ℕ) : ℤ) = ((y ^ 2 + d : ℕ) : ℤ) := by
      dsimp only [x]; rw [hd]; push_cast; rw [hy_cast]; ring
    exact Int.ofNat.inj heq_int
  refine ⟨x ^ 2 + d₁, hxy_eq ▸ hyd_le, Nat.le_add_left _ _, ?_,
    hxy_eq ▸ Nat.le_add_left _ _, ?_⟩
  · rw [Nat.add_sub_cancel]; exact pow_two_mem_positiveSquares hx1
  · rw [hxy_eq, Nat.add_sub_cancel]; exact pow_two_mem_positiveSquares hy1

private lemma exists_common_square_rep_le {δ δ₀ r : ℝ} {N K m d₁ d : ℕ}
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (h1 : δ ^ 2 + δ₀ ≤ 1) (hr1 : r ^ 2 + δ₀ ≤ 1)
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hm : 1 ≤ m) (hmK : m ≠ K) (hd : d = d₁ + 4 * K * m)
    (hK_le : (K : ℝ) ≤ δ * Real.sqrt (N : ℝ)) (hm_lt : (m : ℝ) < r * Real.sqrt (N : ℝ))
    (hd_le : (d : ℝ) ≤ δ₀ * (N : ℝ)) :
    ∃ n ≤ N, d₁ ≤ n ∧ n - d₁ ∈ positiveSquares ∧ d ≤ n ∧ n - d ∈ positiveSquares := by
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rcases lt_or_gt_of_ne hmK with hm_lt_K | hK_lt_m
  · exact exists_common_square_rep_of_lt hδ hN hm hm_lt_K hd hK_le (by nlinarith)
  · exact exists_common_square_rep_of_lt hr hN hK hK_lt_m
      (by linarith [show 4 * K * m = 4 * m * K by ring]) hm_lt.le (by nlinarith)

private lemma card_le_sum_sumRepCount_sub_one {D : Set ℕ} {N d₁ : ℕ} {G : Finset ℕ}
    (hd₁ : d₁ ∈ D) (hG : ∀ d ∈ G, d ∈ D ∧ d₁ < d)
    (hrep : ∀ d ∈ G,
      ∃ n ≤ N, d₁ ≤ n ∧ n - d₁ ∈ positiveSquares ∧ d ≤ n ∧ n - d ∈ positiveSquares) :
    (G.card : ℤ) ≤
      ∑ n ∈ (Finset.Iic N).filter (fun n ↦ 1 ≤ sumRepCount positiveSquares D n),
        ((sumRepCount positiveSquares D n : ℤ) - 1) := by
  classical
  let Spos : Finset ℕ := (Finset.Iic N).filter (fun n ↦ 1 ≤ sumRepCount positiveSquares D n)
  let M : Finset ℕ := (Finset.Iic N).filter (fun n ↦ d₁ ≤ n ∧ n - d₁ ∈ positiveSquares)
  have hM_sub : M ⊆ Spos := by
    intro n hn
    simp only [M, Spos, Finset.mem_filter, Finset.mem_Iic] at hn ⊢
    refine ⟨hn.1, sumRepCount_pos_iff.mpr ⟨n - d₁, hn.2.2, d₁, hd₁, Nat.sub_add_cancel hn.2.1⟩⟩
  have hM_sum_le : ∑ n ∈ M, ((sumRepCount positiveSquares D n : ℤ) - 1) ≤
      ∑ n ∈ Spos, ((sumRepCount positiveSquares D n : ℤ) - 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hM_sub fun n hn _ ↦ ?_
    have hn1 : 1 ≤ sumRepCount positiveSquares D n := (Finset.mem_filter.mp hn).2
    omega
  have hpointwise : ∀ n ∈ M,
      ((G.filter (fun d ↦ d ≤ n ∧ n - d ∈ positiveSquares)).card : ℤ) ≤
        (sumRepCount positiveSquares D n : ℤ) - 1 := by
    intro n hn
    have hnM := (Finset.mem_filter.mp hn).2
    let Rn : Finset ℕ := (Finset.range (n + 1)).filter (fun d ↦ d ∈ D ∧ n - d ∈ positiveSquares)
    have hcard_eq : sumRepCount positiveSquares D n = Rn.card := by
      rw [sumRepCount_comm, sumRepCount_eq_card_filter]
    have hd₁_mem : d₁ ∈ Rn := by
      simp only [Rn, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hnM.1, hd₁, hnM.2⟩
    have hsub_erase : G.filter (fun d ↦ d ≤ n ∧ n - d ∈ positiveSquares) ⊆ Rn.erase d₁ := by
      intro d hd
      simp only [Finset.mem_filter, Rn, Finset.mem_erase, Finset.mem_range] at hd ⊢
      have hdD := hG d hd.1
      exact ⟨by omega, Nat.lt_succ_of_le hd.2.1, hdD.1, hd.2.2⟩
    have hle_nat : (G.filter (fun d ↦ d ≤ n ∧ n - d ∈ positiveSquares)).card ≤ Rn.card - 1 := by
      rw [← Finset.card_erase_of_mem hd₁_mem]
      exact Finset.card_le_card hsub_erase
    have hRn_pos : 1 ≤ Rn.card := Finset.card_pos.mpr ⟨d₁, hd₁_mem⟩
    rw [hcard_eq]
    omega
  have hswap : ∑ n ∈ M, ((G.filter (fun d ↦ d ≤ n ∧ n - d ∈ positiveSquares)).card : ℤ) =
      ∑ d ∈ G, ((M.filter (fun n ↦ d ≤ n ∧ n - d ∈ positiveSquares)).card : ℤ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  have hG_le : (G.card : ℤ) ≤
      ∑ d ∈ G, ((M.filter (fun n ↦ d ≤ n ∧ n - d ∈ positiveSquares)).card : ℤ) := by
    calc (G.card : ℤ)
        = ∑ _d ∈ G, (1 : ℤ) := by simp
      _ ≤ ∑ d ∈ G, ((M.filter (fun n ↦ d ≤ n ∧ n - d ∈ positiveSquares)).card : ℤ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          obtain ⟨n, hnN, hd₁n, hnd₁, hdn, hnd⟩ := hrep d hd
          have hn_mem : n ∈ M.filter (fun n ↦ d ≤ n ∧ n - d ∈ positiveSquares) := by
            simp only [M, Finset.mem_filter, Finset.mem_Iic]
            exact ⟨⟨hnN, hd₁n, hnd₁⟩, hdn, hnd⟩
          exact_mod_cast Finset.card_pos.mpr ⟨n, hn_mem⟩
  exact (hG_le.trans_eq hswap.symm).trans ((Finset.sum_le_sum hpointwise).trans hM_sum_le)

/-- For admissible parameters `δ, δ₀ > 0` satisfying `δ ^ 2 + δ₀ ≤ 1` and
`(1 / 16) * δ₀ ^ 2 / δ ^ 2 + δ₀ < 1`, for all sufficiently large `N : ℕ` and every subset
`D ⊆ ℕ` whose pairwise differences are divisible by `4 * ⌊δ * √N⌋₊`, the representation excess
`∑_{n ≤ N, 1 ≤ sumRepCount positiveSquares D n} (sumRepCount positiveSquares D n - 1)` is at least
`(D.realCount (δ₀ * N) : ℤ) - 2`. -/
theorem eventually_sum_sumRepCount_sub_one_ge_realCount_sub_two {δ δ₀ : ℝ}
    (hδ : 0 < δ) (hδ₀ : 0 < δ₀) (h1 : δ ^ 2 + δ₀ ≤ 1)
    (h2 : (1 / 16) * δ₀ ^ 2 / δ ^ 2 + δ₀ < 1) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ D : Set ℕ,
        (∀ d ∈ D, ∀ d' ∈ D,
          (4 * (⌊δ * Real.sqrt (N : ℝ)⌋₊ : ℤ)) ∣ (d : ℤ) - (d' : ℤ)) →
        (D.realCount (δ₀ * (N : ℝ)) : ℤ) - 2 ≤
          ∑ n ∈ (Finset.Iic N).filter (fun n ↦ 1 ≤ sumRepCount positiveSquares D n),
            ((sumRepCount positiveSquares D n : ℤ) - 1) := by
  classical
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have h1_sub_pos : 0 < 1 - δ₀ := by linarith
  set a := δ₀ / (4 * δ)
  have ha_pos : 0 < a := by positivity
  set b := Real.sqrt (1 - δ₀)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr h1_sub_pos
  have hb_sq : b ^ 2 = 1 - δ₀ := Real.sq_sqrt h1_sub_pos.le
  have ha_sq : a ^ 2 < b ^ 2 := by
    rw [hb_sq]
    have ha_eq : a ^ 2 = (1 / 16) * δ₀ ^ 2 / δ ^ 2 := by
      dsimp only [a]
      ring
    linarith
  have ha_lt_b : a < b := by nlinarith
  set r := (a + b) / 2
  have hr_pos : 0 < r := by positivity
  have ha_lt_r : a < r := by dsimp only [r]; linarith
  have hr_lt_b : r < b := by dsimp only [r]; linarith
  have hr1 : r ^ 2 + δ₀ ≤ 1 := by nlinarith
  set η := 4 * r * δ - δ₀
  have hη_pos : 0 < η := by
    have : 4 * a * δ = δ₀ := by
      dsimp only [a]
      field_simp
    nlinarith
  set T := max (2 / δ) (4 * r / η + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (⌈T ^ 2⌉₊ + 1), fun N hN D hD_dvd ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set t := Real.sqrt (N : ℝ)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hN_pos
  have ht_sq : t ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hT_le_t : T ≤ t := by
    have hsq_le : T ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hN))
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT_pos.le).symm
      _ ≤ t := Real.sqrt_le_sqrt hsq_le
  have h4r_lt_ηt : 4 * r < η * t := by
    have hdiv : 4 * r / η < t :=
      (lt_add_one (4 * r / η)).trans_le ((le_max_right _ _).trans hT_le_t)
    rw [div_lt_iff₀ hη_pos] at hdiv
    linarith
  set K := ⌊δ * t⌋₊
  have hK1 : 1 ≤ K := by
    have hdiv : 2 / δ ≤ t := (le_max_left _ _).trans hT_le_t
    rw [div_le_iff₀ hδ, mul_comm] at hdiv
    have : 2 ≤ K := Nat.le_floor hdiv
    omega
  have hK_le : (K : ℝ) ≤ δ * t := Nat.floor_le (by positivity)
  have hK_gt : δ * t - 1 < (K : ℝ) := Nat.sub_one_lt_floor (δ * t)
  have hδ₀_nonneg : 0 ≤ δ₀ * (N : ℝ) := by positivity
  let F : Finset ℕ := (Finset.Iic ⌊δ₀ * (N : ℝ)⌋₊).filter (· ∈ D)
  have hF_card : F.card = D.realCount (δ₀ * (N : ℝ)) := by
    rw [D.realCount_eq_natCount_floor hδ₀_nonneg, D.natCount_eq_card_filter]
  by_cases hcard_le : F.card ≤ 2
  · rw [← hF_card]
    refine (by omega : (F.card : ℤ) - 2 ≤ 0).trans (Finset.sum_nonneg fun n hn ↦ ?_)
    have hn1 : 1 ≤ sumRepCount positiveSquares D n := (Finset.mem_filter.mp hn).2
    omega
  · push Not at hcard_le
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    let d₁ : ℕ := F.min' hF_ne
    have hd₁_mem_F : d₁ ∈ F := Finset.min'_mem F hF_ne
    have hd₁_D : d₁ ∈ D := (Finset.mem_filter.mp hd₁_mem_F).2
    let G : Finset ℕ := (F.erase d₁).erase (d₁ + 4 * K * K)
    have hG_card : (D.realCount (δ₀ * (N : ℝ)) : ℤ) - 2 ≤ (G.card : ℤ) := by
      have hc1 : (F.erase d₁).card = F.card - 1 := Finset.card_erase_of_mem hd₁_mem_F
      have hc2 : (F.erase d₁).card - 1 ≤ G.card := Finset.pred_card_le_card_erase
      rw [← hF_card]; omega
    have hG_prop : ∀ d ∈ G, d ∈ D ∧ d₁ < d := by
      intro d hd
      have hd_er : d ∈ F.erase d₁ := Finset.mem_of_mem_erase hd
      have hd_F : d ∈ F := Finset.mem_of_mem_erase hd_er
      exact ⟨(Finset.mem_filter.mp hd_F).2,
        lt_of_le_of_ne (Finset.min'_le F d hd_F) (Finset.ne_of_mem_erase hd_er).symm⟩
    refine hG_card.trans (card_le_sum_sumRepCount_sub_one hd₁_D hG_prop fun d hd ↦ ?_)
    obtain ⟨hd_D, hd₁_lt_d⟩ := hG_prop d hd
    have hd_ne_KK : d ≠ d₁ + 4 * K * K := Finset.ne_of_mem_erase hd
    have hd_F : d ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
    have hd_le_real : (d : ℝ) ≤ δ₀ * (N : ℝ) :=
      (Nat.le_floor_iff hδ₀_nonneg).mp (Finset.mem_Iic.mp (Finset.mem_filter.mp hd_F).1)
    have hdvd_nat : (4 * K) ∣ (d - d₁) := by
      have hcast_dvd : ((4 * K : ℕ) : ℤ) ∣ ((d - d₁ : ℕ) : ℤ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd₁_lt_d.le] using
          hD_dvd d hd_D d₁ hd₁_D
      exact Int.ofNat_dvd.mp hcast_dvd
    obtain ⟨m, hm_eq⟩ := hdvd_nat
    have hd_eq : d = d₁ + 4 * K * m := by omega
    have hm1 : 1 ≤ m := by
      by_contra hm0; rw [show m = 0 by omega] at hd_eq; omega
    have hmK : m ≠ K := fun heq ↦ hd_ne_KK (heq ▸ hd_eq)
    have hm_lt : (m : ℝ) < r * t := by
      have h4Km_le : 4 * (K : ℝ) * (m : ℝ) ≤ δ₀ * t ^ 2 := by
        have hle_real : ((4 * K * m : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hle_real; rw [ht_sq]; linarith
      have hδ₀_lt : δ₀ * t ^ 2 < 4 * (K : ℝ) * (r * t) := by
        have h1' : 4 * r * t < η * t * t := mul_lt_mul_of_pos_right h4r_lt_ηt ht_pos
        have h1_eq : η * t * t = 4 * r * δ * t ^ 2 - δ₀ * t ^ 2 := by dsimp only [η]; ring
        have h2' : (δ * t - 1) * (4 * r * t) < (K : ℝ) * (4 * r * t) :=
          mul_lt_mul_of_pos_right hK_gt (by positivity)
        have h2_lhs : (δ * t - 1) * (4 * r * t) = 4 * r * δ * t ^ 2 - 4 * r * t := by ring
        have h2_rhs : (K : ℝ) * (4 * r * t) = 4 * (K : ℝ) * (r * t) := by ring
        linarith
      have hK_pos : 0 < 4 * (K : ℝ) := by positivity
      nlinarith
    exact exists_common_square_rep_le hδ.le hr_pos.le h1 hr1 hN1 hK1 hm1 hmK hd_eq hK_le hm_lt
      hd_le_real

/-- Variant of `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_one_ge_realCount_sub_two`
summing over `Finset.Icc 1 N` rather than `Finset.Iic N`. -/
theorem eventually_sum_Icc_sumRepCount_sub_one_ge_realCount_sub_two {δ δ₀ : ℝ}
    (hδ : 0 < δ) (hδ₀ : 0 < δ₀) (h1 : δ ^ 2 + δ₀ ≤ 1)
    (h2 : (1 / 16) * δ₀ ^ 2 / δ ^ 2 + δ₀ < 1) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ D : Set ℕ,
        (∀ d ∈ D, ∀ d' ∈ D,
          (4 * (⌊δ * Real.sqrt (N : ℝ)⌋₊ : ℤ)) ∣ (d : ℤ) - (d' : ℤ)) →
        (D.realCount (δ₀ * (N : ℝ)) : ℤ) - 2 ≤
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 1 ≤ sumRepCount positiveSquares D n),
            ((sumRepCount positiveSquares D n : ℤ) - 1) := by
  filter_upwards [eventually_sum_sumRepCount_sub_one_ge_realCount_sub_two hδ hδ₀ h1 h2] with N hN
  intro D hD
  rw [← filter_Iic_one_le_sumRepCount_positiveSquares_eq]
  exact hN D hD

end ResidueClassLemma

/-! ### 2. Residue-class partition and parametric square-root excess bound -/

section ParametricBound

private def residueSubset (W : Set ℕ) (M j : ℕ) : Set ℕ :=
  {w : ℕ | w ∈ W ∧ w % M = j}

private lemma mem_residueSubset {W : Set ℕ} {M j w : ℕ} :
    w ∈ residueSubset W M j ↔ w ∈ W ∧ w % M = j := Iff.rfl

private lemma residueSubset_subset (W : Set ℕ) (M j : ℕ) :
    residueSubset W M j ⊆ W :=
  fun _ hw ↦ hw.1

private lemma residueSubset_dvd_sub {W : Set ℕ} {M j d d' : ℕ}
    (hd : d ∈ residueSubset W M j) (hd' : d' ∈ residueSubset W M j) :
    (M : ℤ) ∣ (d : ℤ) - (d' : ℤ) := by
  refine ⟨(d / M : ℤ) - (d' / M : ℤ), ?_⟩
  have h1 := Nat.div_add_mod d M
  have h2 := Nat.div_add_mod d' M
  have hmod : d % M = d' % M := hd.2.trans hd'.2.symm
  zify at h1 h2
  linarith

private lemma sum_card_filter_residueSubset (S : Finset ℕ) (P : ℕ → Prop)
    (f : ℕ → ℕ) (W : Set ℕ) {M : ℕ} (hM : 0 < M) :
    ∑ j ∈ Finset.range M,
        (by classical exact (S.filter (fun a ↦ P a ∧ f a ∈ residueSubset W M j)).card) =
      by classical exact (S.filter (fun a ↦ P a ∧ f a ∈ W)).card := by
  classical
  have hbij : S.filter (fun a ↦ P a ∧ f a ∈ W) =
      (Finset.range M).biUnion
        (fun j ↦ S.filter (fun a ↦ P a ∧ f a ∈ residueSubset W M j)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_residueSubset]
    exact ⟨fun ⟨haS, hPa, hfW⟩ ↦ ⟨f a % M, Nat.mod_lt _ hM, haS, hPa, hfW, rfl⟩,
      fun ⟨_, _, haS, hPa, hfW, _⟩ ↦ ⟨haS, hPa, hfW⟩⟩
  rw [hbij, Finset.card_biUnion]
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro a hai haj
  simp only [Finset.mem_filter, mem_residueSubset] at hai haj
  exact hij (hai.2.2.2.symm.trans haj.2.2.2)

private lemma sum_realCount_residueSubset (W : Set ℕ) {M : ℕ} (hM : 0 < M)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.range M, (residueSubset W M j).realCount x = W.realCount x := by
  classical
  have hmain := sum_card_filter_residueSubset (Finset.Iic ⌊x⌋₊) (fun _ ↦ True) id W hM
  simp only [true_and, id_eq] at hmain
  rw [W.realCount_eq_natCount_floor hx, W.natCount_eq_card_filter, ← hmain]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(residueSubset W M j).realCount_eq_natCount_floor hx,
    (residueSubset W M j).natCount_eq_card_filter]

private lemma sum_sumRepCount_residueSubset (W : Set ℕ) {M : ℕ} (hM : 0 < M) (n : ℕ) :
    ∑ j ∈ Finset.range M, sumRepCount positiveSquares (residueSubset W M j) n =
      sumRepCount positiveSquares W n := by
  classical
  have hmain :=
    sum_card_filter_residueSubset (Finset.range (n + 1)) (· ∈ positiveSquares) (n - ·) W hM
  rw [sumRepCount_eq_card_filter, ← hmain]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sumRepCount_eq_card_filter]

private lemma sum_filter_residueSubset_sub_one_le (W : Set ℕ) {M : ℕ} (hM : 0 < M) (n : ℕ) :
    ∑ j ∈ (Finset.range M).filter
        (fun j ↦ 1 ≤ sumRepCount positiveSquares (residueSubset W M j) n),
      ((sumRepCount positiveSquares (residueSubset W M j) n : ℤ) - 1) ≤
      (sumRepCount positiveSquares W n : ℤ) - 1 +
        if sumRepCount positiveSquares W n = 0 then 1 else 0 := by
  let r : ℕ → ℕ := fun j ↦ sumRepCount positiveSquares (residueSubset W M j) n
  let J : Finset ℕ := (Finset.range M).filter (fun j ↦ 1 ≤ r j)
  have hsum_J : ∑ j ∈ J, r j = sumRepCount positiveSquares W n := by
    rw [← sum_sumRepCount_residueSubset W hM n]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjJ ↦ ?_
    simp only [J, Finset.mem_filter] at hjJ
    have : ¬ 1 ≤ r j := fun h ↦ hjJ ⟨hj, h⟩
    omega
  by_cases h0 : sumRepCount positiveSquares W n = 0
  · have hJ_empty : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have hj1 : 1 ≤ r j := (Finset.mem_filter.mp hj).2
      have hj_le : r j ≤ ∑ i ∈ J, r i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
      omega
    change ∑ j ∈ J, ((r j : ℤ) - 1) ≤ _
    rw [hJ_empty, Finset.sum_empty, h0]; simp
  · have hJ_pos : 1 ≤ J.card := Finset.card_pos.mpr (by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum_J
      exact h0 hsum_J.symm)
    have hsum_cast : ∑ j ∈ J, ((r j : ℤ) - 1) =
        (sumRepCount positiveSquares W n : ℤ) - (J.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum, hsum_J]
    simp only [h0, ↓reduceIte, add_zero]
    change ∑ j ∈ J, ((r j : ℤ) - 1) ≤ (sumRepCount positiveSquares W n : ℤ) - 1
    rw [hsum_cast]; omega

/-- **Parametric cumulative representation-excess lower bound.**
If `W ⊆ ℕ` is an additive complement of `Set.positiveSquares` and `δ, δ₀ > 0` satisfy
`δ ^ 2 + δ₀ ≤ 1` and `(1 / 16) * δ₀ ^ 2 / δ ^ 2 + δ₀ < 1`, then for every `ε > 0` and all
sufficiently large `N : ℕ`,
`((4 / π) * √δ₀ - 8 * δ - ε) * √N ≤ (∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares W n) - N`. -/
theorem eventually_sum_sumRepCount_sub_ge_of_admissible {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) {δ δ₀ ε : ℝ}
    (hδ : 0 < δ) (hδ₀ : 0 < δ₀) (h1 : δ ^ 2 + δ₀ ≤ 1)
    (h2 : (1 / 16) * δ₀ ^ 2 / δ ^ 2 + δ₀ < 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((4 / Real.pi) * Real.sqrt δ₀ - 8 * δ - ε) * Real.sqrt (N : ℝ) ≤
        (∑ n ∈ Finset.Icc 1 N, (sumRepCount positiveSquares W n : ℝ)) - (N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (isAdditiveComplement_iff_eventually_sumRepCount_pos.mp hW.symm)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (eventually_sum_Icc_sumRepCount_sub_one_ge_realCount_sub_two hδ hδ₀ h1 h2)
  have hsδ₀_pos : 0 < Real.sqrt δ₀ := Real.sqrt_pos.mpr hδ₀
  set ε' := (ε / 2) / Real.sqrt δ₀
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (eventually_realCount_ge_of_isAdditiveComplement_positiveSquares hW hε'_pos)
  set T := max (1 / δ) ((N₀ : ℝ) / (ε / 2))
  have hT_nonneg : 0 ≤ T := le_trans (by positivity) (le_max_left _ _)
  rw [Filter.eventually_atTop]
  refine ⟨max (max N₁ 1) (max (⌈T ^ 2⌉₊ + 1) (⌈X₀ / δ₀⌉₊ + 1)), fun N hN ↦ ?_⟩
  have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN1 : 1 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNT : ⌈T ^ 2⌉₊ + 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNX₀ : ⌈X₀ / δ₀⌉₊ + 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hT_le_sN : T ≤ Real.sqrt (N : ℝ) := by
    have hsq_le : T ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hNT)
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT_nonneg).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq_le
  set K := ⌊δ * Real.sqrt (N : ℝ)⌋₊
  have hK1 : 1 ≤ K := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    have hdiv : 1 / δ ≤ Real.sqrt (N : ℝ) := (le_max_left _ _).trans hT_le_sN
    rw [div_le_iff₀ hδ] at hdiv
    linarith
  have hK_le : (K : ℝ) ≤ δ * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
  set M := 4 * K
  have hM_pos : 0 < M := by omega
  have hδ₀N_nonneg : 0 ≤ δ₀ * (N : ℝ) := by positivity
  have hres_sum : (W.realCount (δ₀ * (N : ℝ)) : ℤ) - 8 * (K : ℤ) ≤
      ∑ j ∈ Finset.range M,
        ∑ n ∈ (Finset.Icc 1 N).filter
            (fun n ↦ 1 ≤ sumRepCount positiveSquares (residueSubset W M j) n),
          ((sumRepCount positiveSquares (residueSubset W M j) n : ℤ) - 1) := by
    calc (W.realCount (δ₀ * (N : ℝ)) : ℤ) - 8 * (K : ℤ)
        = (∑ j ∈ Finset.range M, ((residueSubset W M j).realCount (δ₀ * (N : ℝ)) : ℤ)) -
            ∑ _j ∈ Finset.range M, (2 : ℤ) := by
            rw [← Nat.cast_sum, sum_realCount_residueSubset W hM_pos hδ₀N_nonneg,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [M]
            push_cast
            ring
      _ = ∑ j ∈ Finset.range M, (((residueSubset W M j).realCount (δ₀ * (N : ℝ)) : ℤ) - 2) := by
            rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ j ∈ Finset.range M,
            ∑ n ∈ (Finset.Icc 1 N).filter
                (fun n ↦ 1 ≤ sumRepCount positiveSquares (residueSubset W M j) n),
              ((sumRepCount positiveSquares (residueSubset W M j) n : ℤ) - 1) := by
            refine Finset.sum_le_sum fun j _ ↦
              hN₁ N hNN₁ (residueSubset W M j) fun d hd d' hd' ↦ ?_
            exact residueSubset_dvd_sub hd hd'
  have hswap :
      (∑ j ∈ Finset.range M,
        ∑ n ∈ (Finset.Icc 1 N).filter
            (fun n ↦ 1 ≤ sumRepCount positiveSquares (residueSubset W M j) n),
          ((sumRepCount positiveSquares (residueSubset W M j) n : ℤ) - 1)) =
      ∑ n ∈ Finset.Icc 1 N,
        ∑ j ∈ (Finset.range M).filter
            (fun j ↦ 1 ≤ sumRepCount positiveSquares (residueSubset W M j) n),
          ((sumRepCount positiveSquares (residueSubset W M j) n : ℤ) - 1) := by
    simp only [Finset.sum_filter]; exact Finset.sum_comm
  have herr_sum :
      (∑ n ∈ Finset.Icc 1 N,
        (if sumRepCount positiveSquares W n = 0 then (1 : ℤ) else 0)) ≤ (N₀ : ℤ) := by
    have hle_lt : ∑ n ∈ Finset.Icc 1 N, (if sumRepCount positiveSquares W n =
      0 then (1 : ℤ) else 0) ≤
        (((Finset.Icc 1 N).filter (· < N₀)).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      split_ifs with h1 h2 h2 <;> try omega
      exact absurd (hN₀ n (Nat.not_lt.mp h2)) (by omega)
    have hsub : (((Finset.Icc 1 N).filter (· < N₀)).card : ℤ) ≤ (N₀ : ℤ) := by
      have hc : ((Finset.Icc 1 N).filter (· < N₀)).card ≤ (Finset.range N₀).card :=
        Finset.card_le_card fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      simpa using (Nat.cast_le.mpr hc : _ ≤ ((Finset.range N₀).card : ℤ))
    exact hle_lt.trans hsub
  have hub_int :
      (W.realCount (δ₀ * (N : ℝ)) : ℤ) - 8 * (K : ℤ) - (N₀ : ℤ) ≤
        (∑ n ∈ Finset.Icc 1 N, (sumRepCount positiveSquares W n : ℤ)) - (N : ℤ) := by
    have hstep1 :
        (∑ n ∈ Finset.Icc 1 N,
          ∑ j ∈ (Finset.range M).filter
              (fun j ↦ 1 ≤ sumRepCount positiveSquares (residueSubset W M j) n),
            ((sumRepCount positiveSquares (residueSubset W M j) n : ℤ) - 1)) ≤
        (∑ n ∈ Finset.Icc 1 N, ((sumRepCount positiveSquares W n : ℤ) - 1)) +
          ∑ n ∈ Finset.Icc 1 N, (if sumRepCount positiveSquares W n = 0 then (1 : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ ↦ sum_filter_residueSubset_sub_one_le W hM_pos n
    have hIcc_one : ∑ _n ∈ Finset.Icc 1 N, (1 : ℤ) = (N : ℤ) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; omega
    rw [Finset.sum_sub_distrib, hIcc_one] at hstep1
    linarith [hres_sum, hswap]
  have hub_real :
      (W.realCount (δ₀ * (N : ℝ)) : ℝ) - 8 * (K : ℝ) - (N₀ : ℝ) ≤
        (∑ n ∈ Finset.Icc 1 N, (sumRepCount positiveSquares W n : ℝ)) - (N : ℝ) := by
    exact_mod_cast hub_int
  have hX₀_le : X₀ ≤ δ₀ * (N : ℝ) := by
    have hdiv : X₀ / δ₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hNX₀)
    rwa [div_le_iff₀ hδ₀, mul_comm] at hdiv
  have hW_ge : ((4 / Real.pi) * Real.sqrt δ₀ - ε / 2) * Real.sqrt (N : ℝ) ≤
      (W.realCount (δ₀ * (N : ℝ)) : ℝ) := by
    have hrc := hX₀ (δ₀ * (N : ℝ)) hX₀_le
    rw [Real.sqrt_mul hδ₀.le] at hrc
    have hprod : (4 / Real.pi - ε') * (Real.sqrt δ₀ * Real.sqrt (N : ℝ)) =
        ((4 / Real.pi) * Real.sqrt δ₀ - ε / 2) * Real.sqrt (N : ℝ) := by
      dsimp only [ε']; have hs_ne : Real.sqrt δ₀ ≠ 0 := hsδ₀_pos.ne'; field_simp
    rwa [hprod] at hrc
  have hN₀_le : (N₀ : ℝ) ≤ (ε / 2) * Real.sqrt (N : ℝ) := by
    have hdiv : (N₀ : ℝ) / (ε / 2) ≤ Real.sqrt (N : ℝ) := (le_max_right _ _).trans hT_le_sN
    rwa [div_le_iff₀ (half_pos hε), mul_comm] at hdiv
  linarith

end ParametricBound

/-! ### 3. Concrete `0.193 * √N` lower bound and Chen–Fang growth corollary -/

section MainTheorem

private lemma admissible_numerical_bound :
    (0.19301 : ℝ) ≤ (4 / Real.pi) * Real.sqrt (21 / 250 : ℝ) - 8 * (11 / 500 : ℝ) := by
  have hdiv_pi : (4 : ℝ) / 3.1416 ≤ 4 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_d4]
  have hsqrt_ge : (11593 / 40000 : ℝ) ≤ Real.sqrt (21 / 250 : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith

/-- For any additive complement `W ⊆ ℕ` of `Set.positiveSquares` and all sufficiently large
`N : ℕ`, the cumulative representation excess satisfies
`0.193 * √N ≤ (∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares W n) - N`. -/
theorem eventually_sum_sumRepCount_sub_ge {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) :
    ∀ᶠ N : ℕ in Filter.atTop,
      0.193 * Real.sqrt (N : ℝ) ≤
        (∑ n ∈ Finset.Icc 1 N, (sumRepCount positiveSquares W n : ℝ)) - (N : ℝ) := by
  have h_adm := eventually_sum_sumRepCount_sub_ge_of_admissible hW
    (δ := 11 / 500) (δ₀ := 21 / 250) (ε := 1 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h_adm] with N hN
  have hc : (0.193 : ℝ) ≤
      (4 / Real.pi) * Real.sqrt (21 / 250 : ℝ) - 8 * (11 / 500 : ℝ) - 1 / 100000 := by
    linarith [admissible_numerical_bound]
  exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hN

/-- Literal `(N : ℝ) ^ (1 / 2 : ℝ)` formulation of Theorem 1.1: for any
additive complement `W ⊆ ℕ` of `Set.positiveSquares` and all sufficiently large `N : ℕ`,
`0.193 * N ^ (1 / 2) ≤ (∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares W n) - N`. -/
theorem eventually_sum_sumRepCount_sub_ge_rpow {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) :
    ∀ᶠ N : ℕ in Filter.atTop,
      0.193 * (N : ℝ) ^ (1 / 2 : ℝ) ≤
        (∑ n ∈ Finset.Icc 1 N, (sumRepCount positiveSquares W n : ℝ)) - (N : ℝ) := by
  filter_upwards [eventually_sum_sumRepCount_sub_ge hW] with N hN
  rwa [← Real.sqrt_eq_rpow]

/-- For any additive complement `W ⊆ ℕ` of `Set.positiveSquares` and any constant `C : ℝ`,
`C * N ^ (1 / 4) * log N ≤ (∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares W n) - N` holds for
all sufficiently large `N : ℕ`. -/
theorem eventually_rpow_quarter_mul_log_le_sum_sumRepCount_sub {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) (C : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C * (N : ℝ) ^ (1 / 4 : ℝ) * Real.log (N : ℝ) ≤
        (∑ n ∈ Finset.Icc 1 N, (sumRepCount positiveSquares W n : ℝ)) - (N : ℝ) := by
  set M := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  set A := 8 * M / 0.193
  have hA_nonneg : 0 ≤ A := by positivity
  filter_upwards [eventually_sum_sumRepCount_sub_ge hW,
    Filter.Ici_mem_atTop (max 1 (⌈A ^ 8⌉₊ + 1))] with N hrep hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNA : ⌈A ^ 8⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
  set x := (N : ℝ)
  have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast hN1
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  set u := x ^ (1 / 8 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
  have hu_pow (k : ℕ) : u ^ k = x ^ ((k : ℝ) / 8) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; ring_nf
  have hu2 : u ^ 2 = x ^ (1 / 4 : ℝ) := by rw [hu_pow]; norm_num
  have hu4 : u ^ 4 = Real.sqrt x := by rw [hu_pow, Real.sqrt_eq_rpow]; norm_num
  have hu8 : u ^ 8 = x := by rw [hu_pow]; norm_num
  have hA_le_u : A ≤ u := by
    have hA8_le : A ^ 8 ≤ u ^ 8 := by
      rw [hu8]; dsimp only [x]
      exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hNA)
    by_contra hlt; push Not at hlt
    have hpow_lt : u ^ 8 < A ^ 8 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
    linarith
  have h8M_le : 8 * M ≤ 0.193 * u := by
    dsimp only [A] at hA_le_u
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.193)).mp hA_le_u
    linarith
  have hlog_le : Real.log x ≤ 8 * u := by
    have hlog_u : Real.log u = (1 / 8 : ℝ) * Real.log x := Real.log_rpow hx_pos (1 / 8 : ℝ)
    have hu_sub : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hdom : C * x ^ (1 / 4 : ℝ) * Real.log x ≤ 0.193 * Real.sqrt x := by
    rw [← hu2, ← hu4]
    calc C * u ^ 2 * Real.log x
        ≤ M * u ^ 2 * Real.log x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg u)) (Real.log_nonneg hx1)
      _ ≤ M * u ^ 2 * (8 * u) :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hM_nonneg (sq_nonneg u))
      _ = (8 * M) * u ^ 3 := by ring
      _ ≤ (0.193 * u) * u ^ 3 :=
          mul_le_mul_of_nonneg_right h8M_le (pow_nonneg hu_pos.le 3)
      _ = 0.193 * u ^ 4 := by ring
  exact hdom.trans hrep

/-- Existential asymptotic form of Chen–Fang's growth bound: for any additive
complement `W ⊆ ℕ` of `Set.positiveSquares`, there exists `C > 0` such that
`C * N ^ (1 / 4) * log N ≤ (∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares W n) - N` for all
sufficiently large `N : ℕ`. -/
theorem exists_pos_rpow_quarter_mul_log_le_sum_sumRepCount_sub {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        C * (N : ℝ) ^ (1 / 4 : ℝ) * Real.log (N : ℝ) ≤
          (∑ n ∈ Finset.Icc 1 N, (sumRepCount positiveSquares W n : ℝ)) - (N : ℝ) :=
  ⟨1, zero_lt_one, eventually_rpow_quarter_mul_log_le_sum_sumRepCount_sub hW 1⟩

end MainTheorem

/-! ### 4. Intended-domain non-vacuity on `Set.dyadicSquareComplement` -/

section DyadicNonVacuity

/-- On the sparse dyadic square complement `Set.dyadicSquareComplement`, the `0.193 * √N`
representation-excess lower bound and the `25 * √N` counting upper bound hold simultaneously for
all sufficiently large `N : ℕ`. -/
theorem eventually_sum_sumRepCount_dyadicSquareComplement_sub_ge :
    ∀ᶠ N : ℕ in Filter.atTop,
      0.193 * Real.sqrt (N : ℝ) ≤
        (∑ n ∈ Finset.Icc 1 N, (sumRepCount positiveSquares dyadicSquareComplement n : ℝ)) -
          (N : ℝ) ∧
      (dyadicSquareComplement.natCount N : ℝ) ≤ 25 * Real.sqrt (N : ℝ) := by
  filter_upwards [eventually_sum_sumRepCount_sub_ge isAdditiveComplement_dyadicSquareComplement,
    Filter.Ici_mem_atTop 1] with N hrep hN1
  exact ⟨hrep, natCount_dyadicSquareComplement_le hN1⟩

/-- For all sufficiently large `N : ℕ`, there exists a subset `D ⊆ Set.dyadicSquareComplement`
whose pairwise differences are divisible by `4 * ⌊0.022 * √N⌋₊` and whose counting threshold
satisfies `0 < (D.realCount (0.084 * N) : ℤ) - 2`. -/
theorem eventually_exists_residue_dyadicSquareComplement_realCount_gt_two :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ D ⊆ dyadicSquareComplement,
        (∀ d ∈ D, ∀ d' ∈ D,
          (4 * (⌊0.022 * Real.sqrt (N : ℝ)⌋₊ : ℤ)) ∣ (d : ℤ) - (d' : ℤ)) ∧
        0 < (D.realCount (0.084 * (N : ℝ)) : ℤ) - 2 := by
  have hsδ₀_pos : 0 < Real.sqrt (0.084 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  set ε' := (0.01 : ℝ) / Real.sqrt (0.084 : ℝ)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (eventually_realCount_ge_of_isAdditiveComplement_positiveSquares
      isAdditiveComplement_dyadicSquareComplement hε'_pos)
  set T := (1 : ℝ) / 0.022
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (max (⌈T ^ 2⌉₊ + 1) (⌈X₀ / 0.084⌉₊ + 1)), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNT : ⌈T ^ 2⌉₊ + 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNX₀ : ⌈X₀ / 0.084⌉₊ + 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN1)
  have hT_le_sN : T ≤ Real.sqrt (N : ℝ) := by
    have hsq_le : T ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hNT)
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq_le
  set K := ⌊0.022 * Real.sqrt (N : ℝ)⌋₊
  have hK_le : (K : ℝ) ≤ 0.022 * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
  set M := 4 * K
  have hM_pos : 0 < M := by
    have : 1 ≤ K := Nat.le_floor (by dsimp only [T] at hT_le_sN; linarith)
    omega
  have hX₀_le : X₀ ≤ 0.084 * (N : ℝ) := by
    have hdiv : X₀ / 0.084 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hNX₀)
    rw [div_le_iff₀ (by norm_num)] at hdiv; linarith
  have hrc_ge : 0.359 * Real.sqrt (N : ℝ) ≤
      (dyadicSquareComplement.realCount (0.084 * (N : ℝ)) : ℝ) := by
    have hrc := hX₀ (0.084 * (N : ℝ)) hX₀_le
    rw [Real.sqrt_mul (by norm_num)] at hrc
    have hprod : (4 / Real.pi - ε') * (Real.sqrt (0.084 : ℝ) * Real.sqrt (N : ℝ)) =
        ((4 / Real.pi) * Real.sqrt (0.084 : ℝ) - 0.01) * Real.sqrt (N : ℝ) := by
      dsimp only [ε']; have hs_ne : Real.sqrt (0.084 : ℝ) ≠ 0 := hsδ₀_pos.ne'; field_simp
    rw [hprod] at hrc
    have hnum : (0.359 : ℝ) ≤ (4 / Real.pi) * Real.sqrt (0.084 : ℝ) - 0.01 := by
      rw [show (0.084 : ℝ) = (21 / 250 : ℝ) by norm_num]; linarith [admissible_numerical_bound]
    exact (mul_le_mul_of_nonneg_right hnum hsN_pos.le).trans hrc
  have hexists_j : ∃ j ∈ Finset.range M,
      2 < (residueSubset dyadicSquareComplement M j).realCount (0.084 * (N : ℝ)) := by
    by_contra hall; push Not at hall
    have hsum_le : dyadicSquareComplement.realCount (0.084 * (N : ℝ)) ≤ 8 * K := by
      rw [← sum_realCount_residueSubset dyadicSquareComplement hM_pos (by positivity)]
      calc ∑ j ∈ Finset.range M,
              (residueSubset dyadicSquareComplement M j).realCount (0.084 * (N : ℝ))
          ≤ ∑ _j ∈ Finset.range M, 2 := Finset.sum_le_sum hall
        _ = 8 * K := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; dsimp only [M]; omega
    have h1 : (dyadicSquareComplement.realCount (0.084 * (N : ℝ)) : ℝ) ≤ 8 * (K : ℝ) := by
      exact_mod_cast hsum_le
    linarith
  obtain ⟨j, _, hj_gt⟩ := hexists_j
  refine ⟨residueSubset dyadicSquareComplement M j,
    residueSubset_subset dyadicSquareComplement M j,
    fun d hd d' hd' ↦ residueSubset_dvd_sub hd hd', ?_⟩
  omega

end DyadicNonVacuity

end Papers.arxiv_2211_16810
