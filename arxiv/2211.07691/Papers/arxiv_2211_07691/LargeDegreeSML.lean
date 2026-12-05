module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRankUpper
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Large-Degree Set-Multilinear Formula Lower Bound (Appendix E)

Formalization of the lower bound in Appendix E (`app_sml.tex:1-30`) of
`arXiv:2211.07691` (VNP membership of the family is proved in `LargeDegreeSMLVNP.lean`):

- `smlNegSize` and `smlNegSize_spec`: for `h ≥ 15` (`n = 2^h`) and `1 ≤ d ≤ 2^h`, the integer
  `n₀ := ⌊2^{h (1 - 0.9 / √d)}⌋` satisfies `2^{h (1 - 1 / √d)} ≤ n₀ ≤ 2^{h (1 - 0.9 / √d)}`.
- `smlGreedySign`, `SMLVar`, and `smlHardPoly`: greedy word over `{+h, -log₂ n₀}` with prefix sums
  in `[-h, h]` and canonical lexicographic rank-matched set-multilinear polynomial
  `P_{h, d} = ∑_{rank(m_+) = rank(m_-)} m_+ · m_-` over `N ≤ n · d` variables.
- `relRank_smlHardPoly_ge`: `relRank(P_{h, d}) ≥ n^{-1/2}`.
- `relRank_le_of_productDepth_two_sml`: any syntactically set-multilinear formula `C` of
  product-depth `≤ 2` has `relRank(C) ≤ C.nodeCount · n^{-√d / 8}` (LST Claim 14 adapted to
  non-power-of-2 negative set sizes `n₀`).
- `sml_depth_two_lb` and `sml_depth_two_lb_diag`: `n^{√d / 8 - 1/2} ≤ C.nodeCount` for all
  `4 ≤ d ≤ n = 2^h` (`h ≥ 15`), yielding `N^{Ω(N^{1/4})}` at `d = n`.
- `exists_sml_depth_two_witness`: unconditional product-depth-`1` (hence `≤ 2`) set-multilinear
  formula computing `smlHardPoly K h d`.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K]

/-! ### Step 1: Integer negative set size `n₀ ∈ [2^{h(1 - 1/√d)}, 2^{h(1 - 0.9/√d)}]` -/

section NegSetSize

/-- Chosen integer negative block size `n₀ = ⌊2^{h (1 - 9 / (10 √d))}⌋`
(`app_sml.tex:16, 22-29`). -/
noncomputable def smlNegSize (h d : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ ((h : ℝ) * (1 - (9 / 10 : ℝ) / Real.sqrt d))⌋.toNat

/-- **Existence of integer `n₀`** (`app_sml.tex:22-29`): for `h ≥ 15` and `1 ≤ d ≤ 2 ^ h`,
`smlNegSize h d` lies in `[2^{h(1 - 1/√d)}, 2^{h(1 - 0.9/√d)}]` and in `[1, 2^h]`. -/
theorem smlNegSize_spec {h d : ℕ} (hh : 15 ≤ h) (hd1 : 1 ≤ d) (hdn : d ≤ 2 ^ h) :
    (2 : ℝ) ^ ((h : ℝ) * (1 - 1 / Real.sqrt d)) ≤ (smlNegSize h d : ℝ) ∧
    (smlNegSize h d : ℝ) ≤ (2 : ℝ) ^ ((h : ℝ) * (1 - (9 / 10 : ℝ) / Real.sqrt d)) ∧
    1 ≤ smlNegSize h d ∧ smlNegSize h d ≤ 2 ^ h := by
  set L : ℝ := (2 : ℝ) ^ ((h : ℝ) * (1 - 1 / Real.sqrt d))
  set U : ℝ := (2 : ℝ) ^ ((h : ℝ) * (1 - (9 / 10 : ℝ) / Real.sqrt d))
  have hU_pos : 0 < U := Real.rpow_pos_of_pos two_pos _
  have hL_pos : 0 < L := Real.rpow_pos_of_pos two_pos _
  have hn0_cast : (smlNegSize h d : ℝ) = (⌊U⌋ : ℝ) := by
    dsimp only [smlNegSize, U]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hU_pos.le)
  have hU_ub : (smlNegSize h d : ℝ) ≤ U := by rw [hn0_cast]; exact Int.floor_le U
  have hU_le_2h : U ≤ ((2 ^ h : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hsq_nn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    have hdiv_nn : 0 ≤ (9 / 10 : ℝ) / Real.sqrt d := div_nonneg (by norm_num) hsq_nn
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have hn0_le_2h : smlNegSize h d ≤ 2 ^ h := by exact_mod_cast hU_ub.trans hU_le_2h
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd1)
  have hL_ge1 : 1 ≤ L := by
    refine Real.one_le_rpow (by norm_num) ?_
    have h1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd1)
    have h2 : 1 / Real.sqrt d ≤ 1 := by rw [div_le_one hsq_pos]; exact h1
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have hgap : 1 ≤ U - L := by
    have hdiff_eq : U - L = L * ((2 : ℝ) ^ ((h : ℝ) / (10 * Real.sqrt d)) - 1) := by
      dsimp only [U, L]
      conv_rhs => rw [mul_sub, mul_one, ← Real.rpow_add two_pos]
      congr 2
      field_simp [hsq_pos.ne']
      ring
    rw [hdiff_eq]
    have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hexp_ge : (69 / 1000 : ℝ) * (h : ℝ) / Real.sqrt d ≤
        (2 : ℝ) ^ ((h : ℝ) / (10 * Real.sqrt d)) - 1 := by
      have h1 : (2 : ℝ) ^ ((h : ℝ) / (10 * Real.sqrt d)) =
          Real.exp (Real.log 2 * ((h : ℝ) / (10 * Real.sqrt d))) := by
        rw [Real.rpow_def_of_pos two_pos]
      rw [h1]
      have h2 := Real.add_one_le_exp (Real.log 2 * ((h : ℝ) / (10 * Real.sqrt d)))
      have h3 : (69 / 1000 : ℝ) * (h : ℝ) / Real.sqrt d ≤
          Real.log 2 * ((h : ℝ) / (10 * Real.sqrt d)) := by
        have hrew : (69 / 1000 : ℝ) * (h : ℝ) / Real.sqrt d =
            (69 / 100 : ℝ) * ((h : ℝ) / (10 * Real.sqrt d)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
      linarith
    have hhR : (15 : ℝ) ≤ h := by exact_mod_cast hh
    by_cases hd9 : d < 9
    · rcases eq_or_lt_of_le hd1 with rfl | hd2
      · -- `d = 1`: `L = 1`, `h / √1 = h ≥ 15`, `(69 / 1000) * 15 = 1.035 ≥ 1`.
        have hsq1 : Real.sqrt ((1 : ℕ) : ℝ) = 1 := by simp
        have hL1 : L = 1 := by dsimp only [L]; rw [hsq1]; norm_num
        rw [hL1, one_mul, hsq1]
        rw [hsq1, div_one] at hexp_ge
        linarith
      · -- `2 ≤ d < 9`: `7/5 < √d < 3`, `L ≥ 16`, `(69/1000) * 15 / 3 = 0.345`, `16 * 0.345 > 1`.
        have hsq_lo : (7 / 5 : ℝ) ≤ Real.sqrt d := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
          have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
          linarith
        have hsq_hi : Real.sqrt d ≤ 3 := by
          rw [Real.sqrt_le_left (by norm_num)]
          have : (d : ℝ) ≤ 9 := by exact_mod_cast hd9.le
          linarith
        have hL16 : (16 : ℝ) ≤ L := by
          calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
            _ ≤ L := by
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                have hinv : 1 / Real.sqrt d ≤ 5 / 7 := by
                  rw [div_le_div_iff₀ hsq_pos (by norm_num)]; linarith
                nlinarith
        have hfac : (345 / 1000 : ℝ) ≤ (69 / 1000 : ℝ) * (h : ℝ) / Real.sqrt d := by
          rw [le_div_iff₀ hsq_pos]
          nlinarith
        nlinarith
    · -- `9 ≤ d ≤ 2^h`: `3 ≤ √d ≤ 2^(h / 2)`, so `L / √d ≥ 2^(h / 6) ≥ 2^2 = 4`, `4 * 1.035 ≥ 1`.
      push Not at hd9
      have hsq_lo : (3 : ℝ) ≤ Real.sqrt d := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
        have : (9 : ℝ) ≤ d := by exact_mod_cast hd9
        linarith
      have hsq_hi : Real.sqrt d ≤ (2 : ℝ) ^ ((h : ℝ) / 2) := by
        have hdR : (d : ℝ) ≤ (2 : ℝ) ^ (h : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hdn
        calc Real.sqrt d ≤ Real.sqrt ((2 : ℝ) ^ (h : ℝ)) := Real.sqrt_le_sqrt hdR
          _ = (2 : ℝ) ^ ((h : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]; congr 1; ring
      have hL_div : (4 : ℝ) ≤ L / Real.sqrt d := by
        rw [le_div_iff₀ hsq_pos]
        calc (4 : ℝ) * Real.sqrt d ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((h : ℝ) / 2) := by
              have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
              rw [this]; exact mul_le_mul_of_nonneg_left hsq_hi (by positivity)
          _ = (2 : ℝ) ^ (2 + (h : ℝ) / 2) := (Real.rpow_add two_pos _ _).symm
          _ ≤ L := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hinv : 1 / Real.sqrt d ≤ 1 / 3 := by
                rw [div_le_div_iff₀ hsq_pos (by norm_num)]; linarith
              nlinarith
      have h1 : (69 / 1000 : ℝ) * (h : ℝ) * (L / Real.sqrt d) ≤
          L * ((2 : ℝ) ^ ((h : ℝ) / (10 * Real.sqrt d)) - 1) := by
        calc (69 / 1000 : ℝ) * (h : ℝ) * (L / Real.sqrt d)
            = L * ((69 / 1000 : ℝ) * (h : ℝ) / Real.sqrt d) := by ring
          _ ≤ L * ((2 : ℝ) ^ ((h : ℝ) / (10 * Real.sqrt d)) - 1) :=
              mul_le_mul_of_nonneg_left hexp_ge hL_pos.le
      nlinarith
  have hL_le_n0 : L ≤ (smlNegSize h d : ℝ) := by
    rw [hn0_cast]
    linarith [Int.sub_one_lt_floor U]
  have hn0_ge1 : 1 ≤ smlNegSize h d := by exact_mod_cast (hL_ge1.trans hL_le_n0)
  exact ⟨hL_le_n0, hU_ub, hn0_ge1, hn0_le_2h⟩

end NegSetSize

/-! ### Step 2: Greedy real-weighted word, `SMLVar`, and canonical rank-matched polynomial -/

section HardSMLPoly

/-- Greedy prefix sum `∑_{j < i} w_j` over `{+h, -log₂(n₀)}` (`app_sml.tex:16`). -/
noncomputable def smlPrefixSum (h d : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 =>
    let s := smlPrefixSum h d i
    if s ≤ 0 then s + (h : ℝ) else s - Real.logb 2 (smlNegSize h d : ℝ)

/-- Greedy sign `true` (positive, size `2^h`) vs `false` (negative, size `smlNegSize h d`) at
block `i : Fin d` (`app_sml.tex:16`). -/
noncomputable def smlGreedySign (h d : ℕ) (i : Fin d) : Bool :=
  decide (smlPrefixSum h d i.1 ≤ 0)

/-- Block size `2^h` for positive blocks and `smlNegSize h d` for negative blocks. -/
noncomputable def smlBlockSize (h d : ℕ) (i : Fin d) : ℕ :=
  if smlGreedySign h d i then 2 ^ h else smlNegSize h d

/-- Variable type `X = X_1 ⊔ … ⊔ X_d` for Appendix E. -/
abbrev SMLVar (h d : ℕ) : Type := Σ i : Fin d, Fin (smlBlockSize h d i)

/-- Positive blocks `A = { i | smlGreedySign h d i = true }`. -/
noncomputable def smlPosBlocks (h d : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d => smlGreedySign h d i = true

/-- Negative blocks `B = { i | smlGreedySign h d i = false } = Aᶜ`. -/
noncomputable def smlNegBlocks (h d : ℕ) : Finset (Fin d) := (smlPosBlocks h d)ᶜ

theorem smlPrefixSum_bounds {h d : ℕ} (hh : 15 ≤ h) (hd1 : 1 ≤ d) (hdn : d ≤ 2 ^ h) :
    ∀ i, -Real.logb 2 (smlNegSize h d : ℝ) ≤ smlPrefixSum h d i ∧
      smlPrefixSum h d i ≤ (h : ℝ) := by
  obtain ⟨_, _, hn0_1, hn0_le⟩ := smlNegSize_spec hh hd1 hdn
  have hh0_nn : 0 ≤ Real.logb 2 (smlNegSize h d : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn0_1)
  have hh0_le : Real.logb 2 (smlNegSize h d : ℝ) ≤ (h : ℝ) := by
    have hR : (smlNegSize h d : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast hn0_le
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hR
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  intro i
  induction i with
  | zero => simp [smlPrefixSum, hh0_nn]
  | succ i ih =>
    dsimp only [smlPrefixSum]
    split_ifs with hle
    · constructor <;> linarith [ih.1, ih.2]
    · constructor <;> linarith [ih.1, ih.2]

theorem smlPrefixSum_eq_count_diff (h d : ℕ) :
    ∀ k ≤ d, smlPrefixSum h d k =
      ((Finset.univ.filter fun i : Fin d => i.1 < k ∧
        smlGreedySign h d i = true).card : ℝ) * (h : ℝ) -
      ((Finset.univ.filter fun i : Fin d => i.1 < k ∧ smlGreedySign h d i = false).card : ℝ) *
        Real.logb 2 (smlNegSize h d : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _; simp [smlPrefixSum]
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    let fk : Fin d := ⟨k, hk⟩
    have hsplit_t : (Finset.univ.filter fun i : Fin d => i.1 < k + 1 ∧ smlGreedySign h d i = true) =
        (if smlGreedySign h d fk = true then insert fk else id)
          (Finset.univ.filter fun i : Fin d => i.1 < k ∧ smlGreedySign h d i = true) := by
      split_ifs with hsign
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hs⟩
          by_cases heq : i.1 = k
          · left; exact Fin.ext heq
          · right; exact ⟨by omega, hs⟩
        · rintro (rfl | ⟨hlt, hs⟩)
          · exact ⟨by simp [fk], hsign⟩
          · exact ⟨by omega, hs⟩
      · simp only [id_eq]
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hs⟩
          refine ⟨?_, hs⟩
          by_contra hge
          have heq : i = fk := Fin.ext (show i.1 = k by omega)
          subst heq; exact hsign hs
        · rintro ⟨hlt, hs⟩; exact ⟨by omega, hs⟩
    have hsplit_f : (Finset.univ.filter fun i : Fin d => i.1 < k + 1 ∧
      smlGreedySign h d i = false) =
        (if smlGreedySign h d fk = false then insert fk else id)
          (Finset.univ.filter fun i : Fin d => i.1 < k ∧ smlGreedySign h d i = false) := by
      split_ifs with hsign
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hs⟩
          by_cases heq : i.1 = k
          · left; exact Fin.ext heq
          · right; exact ⟨by omega, hs⟩
        · rintro (rfl | ⟨hlt, hs⟩)
          · exact ⟨by simp [fk], hsign⟩
          · exact ⟨by omega, hs⟩
      · simp only [id_eq]
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hs⟩
          refine ⟨?_, hs⟩
          by_contra hge
          have heq : i = fk := Fin.ext (show i.1 = k by omega)
          subst heq; exact hsign hs
        · rintro ⟨hlt, hs⟩; exact ⟨by omega, hs⟩
    have hfk_not_t : fk ∉ Finset.univ.filter (fun i : Fin d => i.1 < k ∧
      smlGreedySign h d i = true) := by
      simp [fk]
    have hfk_not_f : fk ∉ Finset.univ.filter (fun i : Fin d => i.1 < k ∧
      smlGreedySign h d i = false) := by
      simp [fk]
    dsimp only [smlPrefixSum]
    rw [hsplit_t, hsplit_f]
    by_cases hle : smlPrefixSum h d k ≤ 0
    · have ht : smlGreedySign h d fk = true := by simp [smlGreedySign, fk, hle]
      have hf : smlGreedySign h d fk ≠ false := by rw [ht]; decide
      have h1 : (if smlPrefixSum h d k ≤ 0 then smlPrefixSum h d k + (h : ℝ)
          else smlPrefixSum h d k - Real.logb 2 (smlNegSize h d : ℝ)) =
          smlPrefixSum h d k + (h : ℝ) := by split_ifs; rfl
      have h2 : (if smlGreedySign h d fk = true then
          (insert fk : Finset (Fin d) → Finset (Fin d)) else id) = insert fk := by
        split_ifs; rfl
      have h3 : (if smlGreedySign h d fk = false then
          (insert fk : Finset (Fin d) → Finset (Fin d)) else id) = id := by
        split_ifs <;> first | rfl | contradiction
      rw [h1, hih, h2, h3, id_eq, Finset.card_insert_of_notMem hfk_not_t,
        Nat.cast_add, Nat.cast_one]
      ring
    · have hf : smlGreedySign h d fk = false := by simp [smlGreedySign, fk, hle]
      have ht : smlGreedySign h d fk ≠ true := by rw [hf]; decide
      have h1 : (if smlPrefixSum h d k ≤ 0 then smlPrefixSum h d k + (h : ℝ)
          else smlPrefixSum h d k - Real.logb 2 (smlNegSize h d : ℝ)) =
          smlPrefixSum h d k - Real.logb 2 (smlNegSize h d : ℝ) := by
        split_ifs; rfl
      have h2 : (if smlGreedySign h d fk = true then
          (insert fk : Finset (Fin d) → Finset (Fin d)) else id) = id := by
        split_ifs <;> first | rfl | contradiction
      have h3 : (if smlGreedySign h d fk = false then
          (insert fk : Finset (Fin d) → Finset (Fin d)) else id) = insert fk := by
        split_ifs; rfl
      rw [h1, hih, h2, h3, id_eq, Finset.card_insert_of_notMem hfk_not_f,
        Nat.cast_add, Nat.cast_one]
      ring

theorem sml_card_pos_neg_total (h d : ℕ) :
    (smlPosBlocks h d).card * (h : ℝ) -
      (smlNegBlocks h d).card * Real.logb 2 (smlNegSize h d : ℝ) = smlPrefixSum h d d := by
  have h1 := smlPrefixSum_eq_count_diff h d d le_rfl
  have hpos_eq : (Finset.univ.filter fun i : Fin d => i.1 < d ∧ smlGreedySign h d i = true) =
      smlPosBlocks h d := by
    ext i; simp [smlPosBlocks]
  have hneg_eq : (Finset.univ.filter fun i : Fin d => i.1 < d ∧ smlGreedySign h d i = false) =
      smlNegBlocks h d := by
    ext i; simp [smlNegBlocks, smlPosBlocks]
  rw [hpos_eq, hneg_eq] at h1
  exact h1.symm

/-- Big-endian base-`B` mixed-radix rank of a tuple `f : Fin m → Fin B` (exact lexicographic rank,
first coordinate most significant). -/
def baseRank (B : ℕ) : ∀ {m : ℕ}, (Fin m → Fin B) → ℕ
  | 0, _ => 0
  | m + 1, f => baseRank B (fun j : Fin m => f j.castSucc) * B + (f (Fin.last m)).1

theorem baseRank_lt (B : ℕ) : ∀ {m : ℕ} (f : Fin m → Fin B), baseRank B f < B ^ m
  | 0, _ => by simp [baseRank]
  | m + 1, f => by
    rw [baseRank, pow_succ]
    have ih := baseRank_lt B (fun j : Fin m => f j.castSucc)
    have hlast : (f (Fin.last m)).1 < B := (f (Fin.last m)).2
    have h1 : (baseRank B (fun j : Fin m => f j.castSucc) + 1) * B ≤ B ^ m * B :=
      Nat.mul_le_mul_right B ih
    nlinarith

theorem baseRank_injective (B : ℕ) : ∀ {m : ℕ}, Function.Injective (baseRank B (m := m))
  | 0, f, g, _ => funext fun i => i.elim0
  | m + 1, f, g, h => by
    have hB : 0 < B := Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f (Fin.last m)).elim0
    simp only [baseRank] at h
    have hmod : (f (Fin.last m)).1 = (g (Fin.last m)).1 := by
      have hm := congrArg (· % B) h
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (f (Fin.last m)).2, Nat.mod_eq_of_lt (g (Fin.last m)).2] at hm
      exact hm
    have hdiv : baseRank B (fun j : Fin m => f j.castSucc) =
        baseRank B (fun j : Fin m => g j.castSucc) := by
      have hd := congrArg (· / B) h
      rw [mul_comm _ B, mul_comm _ B, Nat.mul_add_div hB, Nat.mul_add_div hB,
        Nat.div_eq_of_lt (f (Fin.last m)).2, Nat.div_eq_of_lt (g (Fin.last m)).2,
        Nat.add_zero, Nat.add_zero] at hd
      exact hd
    have hpref := baseRank_injective B hdiv
    funext i
    refine Fin.lastCases (Fin.ext hmod) (fun j => congrFun hpref j) i

/-- Canonical bijection `(Fin m → Fin B) ≃ Fin (B ^ m)` given by big-endian lexicographic rank. -/
noncomputable def baseRankEquiv (B m : ℕ) : (Fin m → Fin B) ≃ Fin (B ^ m) :=
  Equiv.ofBijective (fun f => ⟨baseRank B f, baseRank_lt B f⟩)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr
      ⟨fun _ _ h => baseRank_injective B (congrArg Fin.val h), by simp⟩)

/-- Canonical ordering of positive blocks `Fin (smlPosBlocks h d).card ≃ smlPosBlocks h d`. -/
noncomputable def posBlockOrder (h d : ℕ) : Fin (smlPosBlocks h d).card ≃ smlPosBlocks h d :=
  (smlPosBlocks h d).orderIsoOfFin rfl |>.toEquiv

/-- Canonical ordering of negative blocks `Fin (smlNegBlocks h d).card ≃ smlNegBlocks h d`. -/
noncomputable def negBlockOrder (h d : ℕ) : Fin (smlNegBlocks h d).card ≃ smlNegBlocks h d :=
  (smlNegBlocks h d).orderIsoOfFin rfl |>.toEquiv

/-- Convert a positive-block choice `BlockChoice Sigma.fst (smlPosBlocks h d)` to a tuple of digits
in `Fin (2 ^ h)`. -/
noncomputable def posChoiceEquiv (h d : ℕ) :
    BlockChoice (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d) ≃
      (Fin (smlPosBlocks h d).card → Fin (2 ^ h)) where
  toFun x p :=
    let i := posBlockOrder h d p
    have hsign : smlGreedySign h d i.1 = true := (Finset.mem_filter.mp i.2).2
    have hsz : smlBlockSize h d (x i).1.1 = 2 ^ h := by rw [(x i).2]; simp [smlBlockSize, hsign]
    (x i).1.2.cast hsz
  invFun f i :=
    let p := (posBlockOrder h d).symm i
    have hsign : smlGreedySign h d i.1 = true := (Finset.mem_filter.mp i.2).2
    have hsz : 2 ^ h = smlBlockSize h d i.1 := by simp [smlBlockSize, hsign]
    ⟨⟨i.1, (f p).cast hsz⟩, rfl⟩
  left_inv x := by
    funext i
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    rcases hx : x i with ⟨⟨j, v⟩, hj⟩
    dsimp only at hj
    subst hj
    exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  right_inv f := by
    funext p
    simp

/-- Convert a negative-block choice `BlockChoice Sigma.fst (smlNegBlocks h d)` to a tuple of digits
in `Fin (smlNegSize h d)`. -/
noncomputable def negChoiceEquiv (h d : ℕ) :
    BlockChoice (Sigma.fst : SMLVar h d → Fin d) (smlNegBlocks h d) ≃
      (Fin (smlNegBlocks h d).card → Fin (smlNegSize h d)) where
  toFun x q :=
    let i := negBlockOrder h d q
    have hsign : smlGreedySign h d i.1 = false := by
      have hnot : i.1 ∉ smlPosBlocks h d := Finset.mem_compl.mp i.2
      simp only [smlPosBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact Bool.eq_false_iff.mpr hnot
    have hsz : smlBlockSize h d (x i).1.1 = smlNegSize h d := by
      rw [(x i).2]; simp [smlBlockSize, hsign]
    (x i).1.2.cast hsz
  invFun f i :=
    let q := (negBlockOrder h d).symm i
    have hsign : smlGreedySign h d i.1 = false := by
      have hnot : i.1 ∉ smlPosBlocks h d := Finset.mem_compl.mp i.2
      simp only [smlPosBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact Bool.eq_false_iff.mpr hnot
    have hsz : smlNegSize h d = smlBlockSize h d i.1 := by simp [smlBlockSize, hsign]
    ⟨⟨i.1, (f q).cast hsz⟩, rfl⟩
  left_inv x := by
    funext i
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    rcases hx : x i with ⟨⟨j, v⟩, hj⟩
    dsimp only at hj
    subst hj
    exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  right_inv f := by
    funext q
    simp

/-- Canonical lexicographic rank bijection for positive monomials. -/
noncomputable def smlPosRank (h d : ℕ) :
    BlockChoice (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d) ≃
      Fin ((2 ^ h) ^ (smlPosBlocks h d).card) :=
  (posChoiceEquiv h d).trans (baseRankEquiv (2 ^ h) (smlPosBlocks h d).card)

/-- Canonical lexicographic rank bijection for negative monomials. -/
noncomputable def smlNegRank (h d : ℕ) :
    BlockChoice (Sigma.fst : SMLVar h d → Fin d) (smlNegBlocks h d) ≃
      Fin ((smlNegSize h d) ^ (smlNegBlocks h d).card) :=
  (negChoiceEquiv h d).trans (baseRankEquiv (smlNegSize h d) (smlNegBlocks h d).card)

/-- **The rank-matched set-multilinear hard polynomial** (`app_sml.tex:19`):
`P_{h, d} = ∑_{rank(m_+) = rank(m_-)} m_+ · m_-`. -/
noncomputable def smlHardPoly (K : Type*) [CommSemiring K] (h d : ℕ) :
    MvPolynomial (SMLVar h d) K :=
  ∑ r : Fin (min ((2 ^ h) ^ (smlPosBlocks h d).card) ((smlNegSize h d) ^ (smlNegBlocks h d).card)),
    monomial
      (blockMonomial (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d)
          ((smlPosRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_left _ _)⟩) +
       blockMonomial (Sigma.fst : SMLVar h d → Fin d) (smlNegBlocks h d)
          ((smlNegRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩))
      (1 : K)

theorem card_smlVar_le {h d : ℕ} (hh : 15 ≤ h) (hd1 : 1 ≤ d) (hdn : d ≤ 2 ^ h) :
    Fintype.card (SMLVar h d) ≤ 2 ^ h * d := by
  have hn0_le := (smlNegSize_spec hh hd1 hdn).2.2.2
  rw [Fintype.card_sigma]
  calc ∑ i : Fin d, Fintype.card (Fin (smlBlockSize h d i))
      = ∑ i : Fin d, smlBlockSize h d i := by simp
    _ ≤ ∑ _i : Fin d, 2 ^ h := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [smlBlockSize]; split_ifs
        · exact le_rfl
        · exact hn0_le
    _ = 2 ^ h * d := by simp [mul_comm]

theorem card_blockChoice_smlPos (h d : ℕ) :
    Fintype.card (BlockChoice (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d)) =
      (2 ^ h) ^ (smlPosBlocks h d).card := by
  simpa using Fintype.card_congr (smlPosRank h d)

theorem card_blockChoice_smlNeg (h d : ℕ) :
    Fintype.card (BlockChoice (Sigma.fst : SMLVar h d → Fin d) (smlNegBlocks h d)) =
      (smlNegSize h d) ^ (smlNegBlocks h d).card := by
  simpa using Fintype.card_congr (smlNegRank h d)

/-- **Relative rank lower bound for `smlHardPoly`** (`app_sml.tex:20`):
`relRank(smlHardPoly K h d) ≥ (2 ^ h) ^ (-1 / 2) = n ^ (-1 / 2)`. -/
theorem relRank_smlHardPoly_ge {h d : ℕ} (hh : 15 ≤ h) (hd1 : 1 ≤ d) (hdn : d ≤ 2 ^ h) :
    ((2 ^ h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      relRank (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d) (smlNegBlocks h d)
        (smlHardPoly K h d) := by
  classical
  set R := (2 ^ h) ^ (smlPosBlocks h d).card
  set C := (smlNegSize h d) ^ (smlNegBlocks h d).card
  set M := min R C
  -- Step 1: The `M × M` submatrix of `relMatrix` along `(smlPosRank.symm r, smlNegRank.symm r)`
  -- is the identity matrix `1 : Matrix (Fin M) (Fin M) K`, hence `rank ≥ M`.
  let rowEmbed : Fin M → BlockChoice (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d) :=
    fun r => (smlPosRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_left _ _)⟩
  let colEmbed : Fin M → BlockChoice (Sigma.fst : SMLVar h d → Fin d) (smlNegBlocks h d) :=
    fun r => (smlNegRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩
  have hsub_id : (relMatrix (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d) (smlNegBlocks h d)
      (smlHardPoly K h d)).submatrix rowEmbed colEmbed = 1 := by
    ext r₁ r₂
    rw [Matrix.submatrix_apply, relMatrix_apply, smlHardPoly, coeff_sum, Matrix.one_apply]
    have hmon_eq : ∀ r : Fin M,
        (blockMonomial Sigma.fst (smlPosBlocks h d) (rowEmbed r) +
          blockMonomial Sigma.fst (smlNegBlocks h d) (colEmbed r) =
         blockMonomial Sigma.fst (smlPosBlocks h d) (rowEmbed r₁) +
          blockMonomial Sigma.fst (smlNegBlocks h d) (colEmbed r₂)) ↔ (r = r₁ ∧ r = r₂) := by
      intro r
      constructor
      · intro heq
        have hpos_eq : blockMonomial Sigma.fst (smlPosBlocks h d) (rowEmbed r) =
            blockMonomial Sigma.fst (smlPosBlocks h d) (rowEmbed r₁) := by
          ext v
          by_cases hv : v.1 ∈ smlPosBlocks h d
          · have hv_not : v.1 ∉ smlNegBlocks h d := by simp [smlNegBlocks, hv]
            have h1 := DFunLike.congr_fun heq v
            simp only [Finsupp.add_apply, blockMonomial_apply_of_notMem _ _ hv_not, add_zero] at h1
            exact h1
          · simp [blockMonomial_apply_of_notMem _ _ hv]
        have hneg_eq : blockMonomial Sigma.fst (smlNegBlocks h d) (colEmbed r) =
            blockMonomial Sigma.fst (smlNegBlocks h d) (colEmbed r₂) := by
          ext v
          by_cases hv : v.1 ∈ smlNegBlocks h d
          · have hv_not : v.1 ∉ smlPosBlocks h d := by simpa [smlNegBlocks] using hv
            have h1 := DFunLike.congr_fun heq v
            simp only [Finsupp.add_apply, blockMonomial_apply_of_notMem _ _ hv_not, zero_add] at h1
            exact h1
          · simp [blockMonomial_apply_of_notMem _ _ hv]
        have hr1 : rowEmbed r = rowEmbed r₁ := blockMonomial_injective _ _ hpos_eq
        have hr2 : colEmbed r = colEmbed r₂ := blockMonomial_injective _ _ hneg_eq
        have h1 : r = r₁ := Fin.ext (by
          have h' := (smlPosRank h d).symm.injective
            (show (smlPosRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_left _ _)⟩ =
              (smlPosRank h d).symm ⟨r₁.1, lt_of_lt_of_le r₁.2 (min_le_left _ _)⟩ from hr1)
          exact Fin.mk.inj h')
        have h2 : r = r₂ := Fin.ext (by
          have h' := (smlNegRank h d).symm.injective
            (show (smlNegRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩ =
              (smlNegRank h d).symm ⟨r₂.1, lt_of_lt_of_le r₂.2 (min_le_right _ _)⟩ from hr2)
          exact Fin.mk.inj h')
        exact ⟨h1, h2⟩
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases h12 : r₁ = r₂
    · subst h12
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r₁]
      · simp [rowEmbed, colEmbed, coeff_monomial]
      · intro r _ hrr
        rw [coeff_monomial]
        split_ifs with h
        · exact absurd ((hmon_eq r).mp h).1 hrr
        · rfl
      · intro h; exact absurd (Finset.mem_univ r₁) h
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [coeff_monomial]
      split_ifs with h
      · exact absurd (((hmon_eq r).mp h).1.symm.trans ((hmon_eq r).mp h).2) h12
      · rfl
  have hrank_ge : M ≤ (relMatrix (Sigma.fst : SMLVar h d → Fin d)
      (smlPosBlocks h d) (smlNegBlocks h d) (smlHardPoly K h d)).rank := by
    have h1 := Matrix.rank_submatrix_le
      (relMatrix (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d) (smlNegBlocks h d)
        (smlHardPoly K h d)) rowEmbed colEmbed
    rw [hsub_id, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1
  -- Step 2: Bound `M / √(R * C) ≥ (2 ^ h) ^ (-1 / 2)` from `|log₂(R / C)| = |smlPrefixSum h d d| ≤
  -- h`.
  obtain ⟨_, _, hn0_1, hn0_le⟩ := smlNegSize_spec hh hd1 hdn
  have hR_pos : (0 : ℝ) < R := by positivity
  have hC_pos : (0 : ℝ) < C := by
    have : 0 < smlNegSize h d := by omega
    positivity
  have hdiff := sml_card_pos_neg_total h d
  have hpref := smlPrefixSum_bounds hh hd1 hdn d
  have hh0_le : Real.logb 2 (smlNegSize h d : ℝ) ≤ (h : ℝ) := by
    have hR : (smlNegSize h d : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast hn0_le
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hR
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  have hR_eq : (R : ℝ) = (2 : ℝ) ^ ((smlPosBlocks h d).card * (h : ℝ)) := by
    dsimp only [R]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm h, ← Real.rpow_natCast]
    push_cast; rfl
  have hC_eq : (C : ℝ) =
    (2 : ℝ) ^ ((smlNegBlocks h d).card * Real.logb 2 (smlNegSize h d : ℝ)) := by
    dsimp only [C]
    rw [Nat.cast_pow, ← Real.rpow_natCast, mul_comm, Real.rpow_mul zero_le_two,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hratio_lo : (2 : ℝ) ^ (-(h : ℝ)) ≤ (R : ℝ) / (C : ℝ) := by
    rw [hR_eq, hC_eq, ← Real.rpow_sub two_pos, hdiff]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hpref.1])
  have hratio_hi : (R : ℝ) / (C : ℝ) ≤ (2 : ℝ) ^ (h : ℝ) := by
    rw [hR_eq, hC_eq, ← Real.rpow_sub two_pos, hdiff]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hpref.2
  have hM_div : ((2 ^ h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (M : ℝ) / Real.sqrt ((R * C : ℕ) : ℝ) := by
    have h2h : ((2 ^ h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-(h : ℝ) / 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    rw [h2h, Nat.cast_mul, Real.sqrt_mul hR_pos.le]
    by_cases hRC : R ≤ C
    · have hMR : M = R := min_eq_left hRC
      rw [hMR]
      have hsq : (R : ℝ) / (Real.sqrt R * Real.sqrt C) = Real.sqrt ((R : ℝ) / (C : ℝ)) := by
        rw [Real.sqrt_div hR_pos.le, div_eq_div_iff (by positivity) (by positivity)]
        have h1 : Real.sqrt R * Real.sqrt R = (R : ℝ) := Real.mul_self_sqrt hR_pos.le
        calc (R : ℝ) * Real.sqrt C = (Real.sqrt R * Real.sqrt R) * Real.sqrt C := by rw [h1]
          _ = Real.sqrt R * (Real.sqrt R * Real.sqrt C) := by ring
      rw [hsq, Real.sqrt_eq_rpow]
      calc (2 : ℝ) ^ (-(h : ℝ) / 2) = ((2 : ℝ) ^ (-(h : ℝ))) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul zero_le_two]; congr 1; ring
        _ ≤ ((R : ℝ) / (C : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hratio_lo (by norm_num)
    · have hMC : M = C := min_eq_right (le_of_not_ge hRC)
      rw [hMC]
      have hsq : (C : ℝ) / (Real.sqrt R * Real.sqrt C) = Real.sqrt ((C : ℝ) / (R : ℝ)) := by
        rw [Real.sqrt_div hC_pos.le, div_eq_div_iff (by positivity) (by positivity)]
        have h1 : Real.sqrt C * Real.sqrt C = (C : ℝ) := Real.mul_self_sqrt hC_pos.le
        calc (C : ℝ) * Real.sqrt R = (Real.sqrt C * Real.sqrt C) * Real.sqrt R := by rw [h1]
          _ = Real.sqrt C * (Real.sqrt R * Real.sqrt C) := by ring
      rw [hsq, Real.sqrt_eq_rpow]
      have hinv : (2 : ℝ) ^ (-(h : ℝ)) ≤ (C : ℝ) / (R : ℝ) := by
        rw [Real.rpow_neg zero_le_two, ← inv_div]
        exact inv_anti₀ (by positivity) hratio_hi
      calc (2 : ℝ) ^ (-(h : ℝ) / 2) = ((2 : ℝ) ^ (-(h : ℝ))) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul zero_le_two]; congr 1; ring
        _ ≤ ((C : ℝ) / (R : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hinv (by norm_num)
  rw [relRank, card_blockChoice_smlPos, card_blockChoice_smlNeg]
  exact hM_div.trans (div_le_div_of_nonneg_right (by exact_mod_cast hrank_ge) (Real.sqrt_nonneg _))

end HardSMLPoly

/-! ### Step 3: Product-depth-2 set-multilinear relative rank upper bound and lower bound -/

section DepthTwoSMLBound

/-- Imbalance bound for any set `S` of blocks under `smlBlockSize h d`:
`relRank blk (A ∩ S) (B ∩ S) f ≤ 2 ^ (-|(|A ∩ S| * h - |B ∩ S| * log₂ n₀)| / 2)`. -/
private theorem relRank_sml_imbalance {h d N : ℕ} (hh : 15 ≤ h) (hd1 : 1 ≤ d) (hdn : d ≤ 2 ^ h)
    {blk : Fin N →
      Fin d} (hblk : ∀ i : Fin d, Fintype.card {x : Fin N // blk x = i} = smlBlockSize h d i)
    (S : Finset (Fin d)) (f : MvPolynomial (Fin N) K) :
    let h0 := Real.logb 2 (smlNegSize h d : ℝ)
    relRank blk (smlPosBlocks h d ∩ S) (smlNegBlocks h d ∩ S) f ≤
      (2 : ℝ) ^ (-|((smlPosBlocks h d ∩ S).card : ℝ) * (h : ℝ) -
        ((smlNegBlocks h d ∩ S).card : ℝ) * h0| / 2) := by
  dsimp only
  obtain ⟨_, _, hn0_1, _⟩ := smlNegSize_spec hh hd1 hdn
  have hn0_pos : (0 : ℝ) < smlNegSize h d := by exact_mod_cast hn0_1
  set h0 := Real.logb 2 (smlNegSize h d : ℝ)
  set a := (smlPosBlocks h d ∩ S).card
  set b := (smlNegBlocks h d ∩ S).card
  have hcard_pos : (Fintype.card (BlockChoice blk (smlPosBlocks h d ∩ S)) : ℝ) =
      (2 : ℝ) ^ ((a : ℝ) * (h : ℝ)) := by
    rw [card_blockChoice]
    have hprod : ∏ i ∈ smlPosBlocks h d ∩ S, Fintype.card {x : Fin N // blk x = i} =
        (2 ^ h) ^ a := by
      calc ∏ i ∈ smlPosBlocks h d ∩ S, Fintype.card {x : Fin N // blk x = i}
          = ∏ i ∈ smlPosBlocks h d ∩ S, 2 ^ h := by
            refine Finset.prod_congr rfl fun i hi => ?_
            rw [hblk i, smlBlockSize]
            have hp : smlGreedySign h d i = true :=
              (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
            simp [hp]
        _ = (2 ^ h) ^ a := by simp [a]
    rw [hprod, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm h,
      ← Real.rpow_natCast]
    push_cast; rfl
  have hcard_neg : (Fintype.card (BlockChoice blk (smlNegBlocks h d ∩ S)) : ℝ) =
      (2 : ℝ) ^ ((b : ℝ) * h0) := by
    rw [card_blockChoice]
    have hprod : ∏ i ∈ smlNegBlocks h d ∩ S, Fintype.card {x : Fin N // blk x = i} =
        (smlNegSize h d) ^ b := by
      calc ∏ i ∈ smlNegBlocks h d ∩ S, Fintype.card {x : Fin N // blk x = i}
          = ∏ i ∈ smlNegBlocks h d ∩ S, smlNegSize h d := by
            refine Finset.prod_congr rfl fun i hi => ?_
            rw [hblk i, smlBlockSize]
            have hnot : i ∉ smlPosBlocks h d := Finset.mem_compl.mp (Finset.mem_inter.mp hi).1
            simp only [smlPosBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            simp [Bool.eq_false_iff.mpr hnot]
        _ = (smlNegSize h d) ^ b := by simp [b]
    rw [hprod, Nat.cast_pow, ← Real.rpow_natCast, mul_comm, Real.rpow_mul zero_le_two,
      Real.rpow_logb (by norm_num) (by norm_num) hn0_pos]
  by_cases hle : (a : ℝ) * (h : ℝ) ≤ (b : ℝ) * h0
  · refine (relRank_le_sqrt_rows_div_cols blk _ _ f).trans ?_
    rw [hcard_pos, hcard_neg, ← Real.rpow_sub two_pos, Real.sqrt_eq_rpow,
      ← Real.rpow_mul zero_le_two, abs_of_nonpos (by linarith)]
    exact le_of_eq (by congr 1; ring)
  · refine (relRank_le_sqrt_cols_div_rows blk _ _ f).trans ?_
    rw [hcard_pos, hcard_neg, ← Real.rpow_sub two_pos, Real.sqrt_eq_rpow,
      ← Real.rpow_mul zero_le_two, abs_of_nonneg (by linarith)]
    exact le_of_eq (by congr 1; ring)

/-- **Product-depth-2 set-multilinear relative rank upper bound** (`app_sml.tex:20`, LST Claim 14
for non-power-of-2 negative set sizes `n₀`): for `h ≥ 15`, `4 ≤ d ≤ 2 ^ h`, any syntactically
set-multilinear formula `F` of product-depth `≤ 2` on all `d` blocks satisfies
`relRank(F.polynomial) ≤ F.nodeCount * (2 ^ h) ^ (-√d / 8)`. -/
theorem relRank_le_of_productDepth_two_sml {h d N : ℕ} (hh : 15 ≤ h) (hd4 : 4 ≤ d) (hdn : d ≤ 2 ^ h)
    {blk : Fin N →
      Fin d} (hblk : ∀ i : Fin d, Fintype.card {x : Fin N // blk x = i} = smlBlockSize h d i)
    {F : SPFormula K N} (hF : F.IsSetMultilinear blk Finset.univ) (hpd : F.productDepth ≤ 2) :
    relRank blk (smlPosBlocks h d) (smlNegBlocks h d) F.polynomial ≤
      (F.nodeCount : ℝ) * ((2 ^ h : ℕ) : ℝ) ^ (-(Real.sqrt d / 8)) := by
  classical
  obtain ⟨hn0_lo, hn0_hi, hn0_1, hn0_le⟩ := smlNegSize_spec hh (by omega) hdn
  set h0 := Real.logb 2 (smlNegSize h d : ℝ)
  have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]; exact_mod_cast hd4
  have h0_lo : (h : ℝ) * (1 - 1 / Real.sqrt d) ≤ h0 := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn0_lo
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have h0_hi : h0 ≤ (h : ℝ) * (1 - (9 / 10 : ℝ) / Real.sqrt d) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn0_hi
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have h0_ge_half : (h : ℝ) / 2 ≤ h0 := by
    have hinv : 1 / Real.sqrt d ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  -- Step 1: Depth-`1` bound: on any set `S`, `relRank(G) ≤ G.nodeCount * 2 ^ (-(|S| * h / 4))`.
  have hdepth1 : ∀ {G : SPFormula K N} {S : Finset (Fin d)},
      G.IsSetMultilinear blk S → G.productDepth ≤ 1 →
      relRank blk (smlPosBlocks h d ∩ S) (smlNegBlocks h d ∩ S) G.polynomial ≤
        (G.nodeCount : ℝ) * (2 : ℝ) ^ (-((S.card : ℝ) * (h : ℝ) / 4)) := by
    intro G S hG hGpd
    have hsmall1 : ∀ U : Finset (Fin d), U.card ≤ 1 → ∀ f : MvPolynomial (Fin N) K,
        relRank blk (smlPosBlocks h d ∩ U) (smlNegBlocks h d ∩ U) f ≤
          (2 : ℝ) ^ (-((U.card : ℝ) * (h : ℝ) / 4)) := by
      intro U hU f
      rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simpa using relRank_le_one blk _ _ f
      · have hU_eq : U = {u} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hu, fun x hx => Finset.card_le_one.mp hU x hx u hu⟩
        subst hU_eq
        refine (relRank_sml_imbalance hh (by omega) hdn hblk {u} f).trans ?_
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        by_cases hup : u ∈ smlPosBlocks h d
        · have hun : u ∉ smlNegBlocks h d := by simp [smlNegBlocks, hup]
          have hA : smlPosBlocks h d ∩ {u} = {u} := by simp [hup]
          have hB : smlNegBlocks h d ∩ {u} = ∅ := by simp [hun]
          rw [hA, hB, Finset.card_singleton, Finset.card_empty]
          have hhh : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
          simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, sub_zero, abs_of_nonneg hhh]
          linarith
        · have hun : u ∈ smlNegBlocks h d := by simp [smlNegBlocks, hup]
          have hA : smlPosBlocks h d ∩ {u} = ∅ := by simp [hup]
          have hB : smlNegBlocks h d ∩ {u} = {u} := by simp [hun]
          rw [hA, hB, Finset.card_singleton, Finset.card_empty]
          have hh0_nn : 0 ≤ h0 := by linarith [h0_ge_half, Nat.cast_nonneg (α := ℝ) h]
          simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_sub, abs_neg]
          rw [abs_of_nonneg hh0_nn]
          linarith
    refine SPFormula.relRank_polynomial_le_nodeCount_mul (smlPosBlocks h d) (smlNegBlocks h d) 1
      (fun U => (2 : ℝ) ^ (-((U.card : ℝ) * (h : ℝ) / 4)))
        (fun _ => by positivity) hsmall1 ?_ hG hGpd
    intro m Gs Ts hTs hGs hGspd
    have hpd0 : ∀ j, (Gs j).productDepth = 0 := fun j => Nat.lt_one_iff.mp (hGspd j)
    by_cases hzero : ∃ j, (Gs j).polynomial = 0
    · obtain ⟨j, hj⟩ := hzero
      rw [SPFormula.polynomial_mul, Finset.prod_eq_zero (Finset.mem_univ j) hj, relRank_zero]
      positivity
    · push Not at hzero
      have hcard_le1 : ∀ j, (Ts j).card ≤ 1 := fun j =>
        ((hGs j).card_le_one_or_polynomial_eq_zero (hpd0 j)).resolve_right (hzero j)
      rw [SPFormula.polynomial_mul]
      have hprod := relRank_prod_le_two_rpow (smlPosBlocks h d) (smlNegBlocks h d) Finset.univ Ts
        (fun j => (Gs j).polynomial) (hTs.set_pairwise _)
        (fun j _ => (hGs j).isSetMultilinear_polynomial) ((h : ℝ) / 4)
        (fun j _ => by
          simpa [mul_div_assoc] using hsmall1 (Ts j) (hcard_le1 j) (Gs j).polynomial)
      have h1 : (1 : ℝ) ≤ (SPFormula.mul Gs).nodeCount := by
        exact_mod_cast Formula.nodeCount_pos (SPFormula.mul Gs)
      calc _ ≤ (2 : ℝ) ^ (-((Finset.univ.biUnion Ts).card * ((h : ℝ) / 4))) := hprod
        _ = 1 * (2 : ℝ) ^ (-(((Finset.univ.biUnion Ts).card : ℝ) * (h : ℝ) / 4)) := by
            rw [one_mul, mul_div_assoc]
        _ ≤ ((SPFormula.mul Gs).nodeCount : ℝ) *
              (2 : ℝ) ^ (-(((Finset.univ.biUnion Ts).card : ℝ) * (h : ℝ) / 4)) := by gcongr
  -- Step 2: Depth-`2` bound via `relRank_polynomial_le_nodeCount_mul` at `S = Finset.univ`!
  -- Actually apply to `β(U) := if U = Finset.univ then 2 ^ (-(h * √d / 8)) else 1`!
  -- Even simpler: direct induction on `hF` for `S = Finset.univ` (since `add` keeps `S =
  -- Finset.univ`,
  -- `input`/`const` can't have `S = Finset.univ` when `d ≥ 4`, and `mul` has children of depth `≤
  -- 1`!).
  have h2h_eq : ((2 ^ h : ℕ) : ℝ) ^ (-(Real.sqrt d / 8)) =
    (2 : ℝ) ^ (-((h : ℝ) * Real.sqrt d / 8)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  rw [h2h_eq]
  have hmain : ∀ {G : SPFormula K N}, G.IsSetMultilinear blk Finset.univ → G.productDepth ≤ 2 →
      relRank blk (smlPosBlocks h d) (smlNegBlocks h d) G.polynomial ≤
        (G.nodeCount : ℝ) * (2 : ℝ) ^ (-((h : ℝ) * Real.sqrt d / 8)) := by
    intro G hG hGpd
    have huniv : ∀ {S : Finset (Fin d)} {H : SPFormula K N},
        H.IsSetMultilinear blk S → S = Finset.univ → H.productDepth ≤ 2 →
        relRank blk (smlPosBlocks h d) (smlNegBlocks h d) H.polynomial ≤
          (H.nodeCount : ℝ) * (2 : ℝ) ^ (-((h : ℝ) * Real.sqrt d / 8)) := by
      intro S H hH
      induction hH with
      | input i =>
        intro hS _
        have hcard := congrArg Finset.card hS
        simp at hcard; omega
      | const a =>
        intro hS _
        have hcard := congrArg Finset.card hS
        simp at hcard; omega
      | add c args S _ ih =>
        intro hS hpd_add
        rw [SPFormula.productDepth_add, Finset.sup_le_iff] at hpd_add
        rw [SPFormula.polynomial_add, Formula.nodeCount_gate]
        calc relRank blk (smlPosBlocks h d) (smlNegBlocks h d) (∑ j, C (c j) * (args j).polynomial)
            ≤ ∑ j, relRank blk (smlPosBlocks h d) (smlNegBlocks h d) (C (c j) * (args j).polynomial)
              :=
              relRank_sum_le _ _ _ _
          _ ≤ ∑ j, ((args j).nodeCount : ℝ) * (2 : ℝ) ^ (-((h : ℝ) * Real.sqrt d / 8)) :=
              Finset.sum_le_sum fun j _ => by
                rw [C_mul']
                exact (relRank_smul_le _ _ _ _ _).trans (ih j hS (hpd_add j (Finset.mem_univ j)))
          _ ≤ (((∑ j, (args j).nodeCount) +
            1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((h : ℝ) * Real.sqrt d / 8)) := by
              rw [← Finset.sum_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      | mul args T hT hargs _ =>
        intro hS hpd_mul
        rw [SPFormula.productDepth_mul] at hpd_mul
        have hchild_pd : ∀ j, (args j).productDepth ≤ 1 := fun j => by
          have := Finset.le_sup (f := fun j => (args j).productDepth) (Finset.mem_univ j)
          omega
        have hinter_A : smlPosBlocks h d = smlPosBlocks h d ∩ Finset.univ.biUnion T := by
          rw [hS, Finset.inter_univ]
        have hinter_B : smlNegBlocks h d = smlNegBlocks h d ∩ Finset.univ.biUnion T := by
          rw [hS, Finset.inter_univ]
        rw [SPFormula.polynomial_mul]
        -- Case split: some factor has `|T j| > √d / 2`, or every factor has `|T j| ≤ √d / 2`.
        by_cases hbig : ∃ j, Real.sqrt d / 2 < ((T j).card : ℝ)
        · obtain ⟨jstar, hjstar⟩ := hbig
          have h1 := relRank_prod_le_of_mem (smlPosBlocks h d) (smlNegBlocks h d) T
            (fun j => (args j).polynomial) (hT.set_pairwise _)
            (fun j _ => (hargs j).isSetMultilinear_polynomial) (Finset.mem_univ jstar)
          rw [← hinter_A, ← hinter_B] at h1
          have h2 := hdepth1 (hargs jstar) (hchild_pd jstar)
          have hnc_le : ((args jstar).nodeCount : ℝ) ≤ ((SPFormula.mul args).nodeCount : ℝ) := by
            have hnat : (args jstar).nodeCount ≤ (SPFormula.mul args).nodeCount := by
              rw [SPFormula.mul, Formula.nodeCount_gate]
              have hle := Finset.single_le_sum (f := fun j => (args j).nodeCount)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ jstar)
              exact hle.trans (Nat.le_succ _)
            exact_mod_cast hnat
          have hexp : -(((T jstar).card : ℝ) * (h : ℝ) / 4) ≤ -((h : ℝ) * Real.sqrt d / 8) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) h]
          calc relRank blk (smlPosBlocks h d) (smlNegBlocks h d) (∏ j, (args j).polynomial)
              ≤ relRank blk (smlPosBlocks h d ∩ T jstar) (smlNegBlocks h d ∩ T jstar)
                  (args jstar).polynomial := h1
            _ ≤ ((args jstar).nodeCount : ℝ) * (2 : ℝ) ^ (-(((T jstar).card : ℝ) * (h : ℝ) / 4)) :=
              h2
            _ ≤ ((SPFormula.mul args).nodeCount : ℝ) * (2 : ℝ) ^ (-((h : ℝ) * Real.sqrt d / 8)) :=
                mul_le_mul hnc_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
                  (by positivity) (Nat.cast_nonneg _)
        · push Not at hbig
          -- Every factor `T j` has `|T j| ≤ √d / 2`, so imbalance gives
          -- `relRank(args j) ≤ 2 ^ (-|T j| * (9 / 40) * h / √d)`.
          have hfac : ∀ j ∈ (Finset.univ : Finset _),
              relRank blk (smlPosBlocks h d ∩ T j) (smlNegBlocks h d ∩ T j) (args j).polynomial ≤
                (2 : ℝ) ^ (-(((T j).card : ℝ) * ((9 / 40 : ℝ) * (h : ℝ) / Real.sqrt d))) := by
            intro j _
            refine (relRank_sml_imbalance hh (by omega) hdn hblk (T j) _).trans ?_
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            set aj := (smlPosBlocks h d ∩ T j).card
            set bj := (smlNegBlocks h d ∩ T j).card
            have hab_sum : aj + bj = (T j).card := by
              have hdisj : Disjoint (smlPosBlocks h d ∩ T j) (smlNegBlocks h d ∩ T j) :=
                Finset.disjoint_left.mpr fun x hx1 hx2 =>
                  (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).1) (Finset.mem_inter.mp hx1).1
              rw [← Finset.card_union_of_disjoint hdisj, ← Finset.union_inter_distrib_right,
                smlNegBlocks, Finset.union_compl, Finset.univ_inter]
            have hTle : ((T j).card : ℝ) ≤ Real.sqrt d / 2 := hbig j
            have hbj_le : (bj : ℝ) ≤ Real.sqrt d / 2 := by
              have : (bj : ℝ) ≤ ((T j).card : ℝ) := by
                exact_mod_cast (show bj ≤ (T j).card by omega)
              linarith
            have hlb : (9 / 20 : ℝ) * ((T j).card : ℝ) * (h : ℝ) / Real.sqrt d ≤
                |(aj : ℝ) * (h : ℝ) - (bj : ℝ) * h0| := by
              by_cases hab : aj = bj
              · rw [hab]
                have hcard_eq : ((T j).card : ℝ) = 2 * (bj : ℝ) := by
                  exact_mod_cast (by omega : (T j).card = 2 * bj)
                have hdiff : (bj : ℝ) * (h : ℝ) - (bj : ℝ) * h0 = (bj : ℝ) * ((h : ℝ) - h0) := by
                  ring
                rw [hdiff, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg bj) (by
                  have : (0 : ℝ) ≤ (9 / 10 : ℝ) / Real.sqrt d := by positivity
                  nlinarith [Nat.cast_nonneg (α := ℝ) h]))]
                have hsub_ge : (9 / 10 : ℝ) * (h : ℝ) / Real.sqrt d ≤ (h : ℝ) - h0 := by
                  have : (h : ℝ) * (1 - (9 / 10 : ℝ) / Real.sqrt d) =
                      (h : ℝ) - (9 / 10 : ℝ) * (h : ℝ) / Real.sqrt d := by ring
                  linarith
                have hmul := mul_le_mul_of_nonneg_left hsub_ge (Nat.cast_nonneg (α := ℝ) bj)
                have hrew : (9 / 20 : ℝ) * (2 * (bj : ℝ)) * (h : ℝ) / Real.sqrt d =
                    (bj : ℝ) * ((9 / 10 : ℝ) * (h : ℝ) / Real.sqrt d) := by ring
                rw [hcard_eq, hrew]; linarith
              · rcases lt_or_gt_of_ne hab with hlt | hgt
                · -- `aj < bj`: `bj - aj ≥ 1`, so `bj * h0 - aj * h ≥ h / 2`.
                  have hdiff1 : (1 : ℝ) ≤ (bj : ℝ) - (aj : ℝ) := by
                    have : aj + 1 ≤ bj := by omega
                    have : (aj : ℝ) + 1 ≤ (bj : ℝ) := by exact_mod_cast this
                    linarith
                  have hbj_div : (bj : ℝ) / Real.sqrt d ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                  have hval : (h : ℝ) / 2 ≤ (bj : ℝ) * h0 - (aj : ℝ) * (h : ℝ) := by
                    have h1 : (bj : ℝ) * ((h : ℝ) * (1 - 1 / Real.sqrt d)) ≤ (bj : ℝ) * h0 :=
                      mul_le_mul_of_nonneg_left h0_lo (Nat.cast_nonneg bj)
                    have h2 : (bj : ℝ) * ((h : ℝ) * (1 - 1 / Real.sqrt d)) - (aj : ℝ) * (h : ℝ) =
                        ((bj : ℝ) - (aj : ℝ) - (bj : ℝ) / Real.sqrt d) * (h : ℝ) := by ring
                    nlinarith [Nat.cast_nonneg (α := ℝ) h]
                  have habs : (h : ℝ) / 2 ≤ |(aj : ℝ) * (h : ℝ) - (bj : ℝ) * h0| := by
                    have hhh : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
                    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
                    exact hval
                  have hT_div : ((T j).card : ℝ) / Real.sqrt d ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                  have hrew : (9 / 20 : ℝ) * ((T j).card : ℝ) * (h : ℝ) / Real.sqrt d =
                      (9 / 20 : ℝ) * (((T j).card : ℝ) / Real.sqrt d) * (h : ℝ) := by ring
                  rw [hrew]
                  nlinarith [Nat.cast_nonneg (α := ℝ) h]
                · -- `bj < aj`: `aj - bj ≥ 1`, `h0 ≤ h`, so `aj * h - bj * h0 ≥ h`.
                  have hdiff1 : (1 : ℝ) ≤ (aj : ℝ) - (bj : ℝ) := by
                    have : bj + 1 ≤ aj := by omega
                    have : (bj : ℝ) + 1 ≤ (aj : ℝ) := by exact_mod_cast this
                    linarith
                  have hh0_le_h : h0 ≤ (h : ℝ) := by
                    have : (0 : ℝ) ≤ (9 / 10 : ℝ) / Real.sqrt d := by positivity
                    nlinarith [Nat.cast_nonneg (α := ℝ) h]
                  have hval : (h : ℝ) ≤ (aj : ℝ) * (h : ℝ) - (bj : ℝ) * h0 := by
                    have : (bj : ℝ) * h0 ≤ (bj : ℝ) * (h : ℝ) :=
                      mul_le_mul_of_nonneg_left hh0_le_h (Nat.cast_nonneg bj)
                    nlinarith [Nat.cast_nonneg (α := ℝ) h]
                  have habs : (h : ℝ) ≤ |(aj : ℝ) * (h : ℝ) - (bj : ℝ) * h0| := by
                    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) h])]; exact hval
                  have hT_div : ((T j).card : ℝ) / Real.sqrt d ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                  have hrew : (9 / 20 : ℝ) * ((T j).card : ℝ) * (h : ℝ) / Real.sqrt d =
                      (9 / 20 : ℝ) * (((T j).card : ℝ) / Real.sqrt d) * (h : ℝ) := by ring
                  rw [hrew]
                  nlinarith [Nat.cast_nonneg (α := ℝ) h]
            have hhalf : ((T j).card : ℝ) * ((9 / 40 : ℝ) * (h : ℝ) / Real.sqrt d) =
                ((9 / 20 : ℝ) * ((T j).card : ℝ) * (h : ℝ) / Real.sqrt d) / 2 := by ring
            linarith
          have hprod := relRank_prod_le_two_rpow (smlPosBlocks h d) (smlNegBlocks h d) Finset.univ T
            (fun j => (args j).polynomial) (hT.set_pairwise _)
            (fun j _ => (hargs j).isSetMultilinear_polynomial)
            ((9 / 40 : ℝ) * (h : ℝ) / Real.sqrt d) hfac
          rw [← hinter_A, ← hinter_B] at hprod
          have hcard_d : ((Finset.univ.biUnion T).card : ℝ) = (d : ℝ) := by
            rw [hS, Finset.card_univ, Fintype.card_fin]
          rw [hcard_d] at hprod
          have hexp : -((d : ℝ) * ((9 / 40 : ℝ) * (h : ℝ) / Real.sqrt d)) ≤
              -((h : ℝ) * Real.sqrt d / 8) := by
            have hd_sq : (d : ℝ) / Real.sqrt d = Real.sqrt d := by
              rw [div_eq_iff (by positivity), Real.mul_self_sqrt (Nat.cast_nonneg d)]
            have hrew : (d : ℝ) * ((9 / 40 : ℝ) * (h : ℝ) / Real.sqrt d) =
                (9 / 40 : ℝ) * (h : ℝ) * ((d : ℝ) / Real.sqrt d) := by ring
            rw [hrew, hd_sq]
            nlinarith [Nat.cast_nonneg (α := ℝ) h, Real.sqrt_nonneg d]
          have hnc1 : (1 : ℝ) ≤ ((SPFormula.mul args).nodeCount : ℝ) := by
            exact_mod_cast Formula.nodeCount_pos (SPFormula.mul args)
          calc _ ≤ (2 : ℝ) ^ (-((d : ℝ) * ((9 / 40 : ℝ) * (h : ℝ) / Real.sqrt d))) := hprod
            _ ≤ 1 * (2 : ℝ) ^ (-((h : ℝ) * Real.sqrt d / 8)) := by
                rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            _ ≤ ((SPFormula.mul args).nodeCount : ℝ) * (2 : ℝ) ^ (-((h : ℝ) * Real.sqrt d / 8))
              := by
                gcongr
    exact huniv hG rfl hGpd
  exact hmain hF hpd

/-- **Appendix E Main Lower Bound (`n^{Ω(√d)}`)** (`app_sml.tex:9-11`):
for `h ≥ 15` (`n = 2 ^ h`), `4 ≤ d ≤ n`, and any syntactically set-multilinear formula `C` of
product-depth `≤ 2` computing `rename e (smlHardPoly K h d)` over any field `K`,
`n ^ (√d / 8 - 1 / 2) ≤ C.nodeCount` (with total variables `Fintype.card (SMLVar h d) ≤ n * d`). -/
theorem sml_depth_two_lb {h d N : ℕ} (hh : 15 ≤ h) (hd4 : 4 ≤ d) (hdn : d ≤ 2 ^ h)
    (e : SMLVar h d ≃ Fin N) (C : SPFormula K N)
    (hC : C.polynomial = rename e (smlHardPoly K h d))
    (hsml : C.IsSetMultilinear (fun v => (e.symm v).1) Finset.univ)
    (hpd : C.productDepth ≤ 2) :
    ((2 ^ h : ℕ) : ℝ) ^ (Real.sqrt d / 8 - 1 / 2) ≤ (C.nodeCount : ℝ) := by
  let blk : Fin N → Fin d := fun v => (e.symm v).1
  have hblk : ∀ i : Fin d, Fintype.card {x : Fin N // blk x = i} = smlBlockSize h d i := fun i => by
    have heq : {x : Fin N // blk x = i} ≃ Fin (smlBlockSize h d i) :=
      (e.symm.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)
    rw [Fintype.card_congr heq, Fintype.card_fin]
  have hub := relRank_le_of_productDepth_two_sml hh hd4 hdn hblk hsml hpd
  have hlb := relRank_smlHardPoly_ge (K := K) hh (by omega) hdn
  have hren : relRank blk (smlPosBlocks h d) (smlNegBlocks h d) C.polynomial =
      relRank (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d) (smlNegBlocks h d)
        (smlHardPoly K h d) := by
    rw [hC]
    exact relRank_rename e (fun x => by simp [blk]) _ _ _
  rw [hren] at hub
  have hcomb : ((2 ^ h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (C.nodeCount : ℝ) * ((2 ^ h : ℕ) : ℝ) ^ (-(Real.sqrt d / 8)) := hlb.trans hub
  have h2h_pos : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (Real.rpow_pos_of_pos h2h_pos (Real.sqrt d / 8)).le
  rw [← Real.rpow_add h2h_pos, mul_assoc, ← Real.rpow_add h2h_pos, neg_add_cancel,
    Real.rpow_zero, mul_one] at hmul
  have hexp : -(1 / 2 : ℝ) + Real.sqrt d / 8 = Real.sqrt d / 8 - 1 / 2 := by ring
  rwa [hexp] at hmul

/-- **Appendix E `N^{Ω(N^{1/4})}` Specialization (`d = n = 2^h`)** (`app_sml.tex:10`):
setting `d = n = 2 ^ h` (`h ≥ 15`), the total variable count satisfies `N ≤ n ^ 2`, and any
syntactically set-multilinear formula of product-depth `≤ 2` computing `smlHardPoly K h (2 ^ h)`
satisfies `(N : ℝ) ^ ((N : ℝ) ^ (1 / 4 : ℝ) / 16 - 1 / 4) ≤ C.nodeCount`. -/
theorem sml_depth_two_lb_diag {h N : ℕ} (hh : 15 ≤ h)
    (e : SMLVar h (2 ^ h) ≃ Fin N) (C : SPFormula K N)
    (hC : C.polynomial = rename e (smlHardPoly K h (2 ^ h)))
    (hsml : C.IsSetMultilinear (fun v => (e.symm v).1) Finset.univ)
    (hpd : C.productDepth ≤ 2) :
    (N : ℝ) ^ ((N : ℝ) ^ (1 / 4 : ℝ) / 16 - 1 / 4) ≤ (C.nodeCount : ℝ) := by
  have hd4 : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right two_pos (by omega)
  have hlb := sml_depth_two_lb hh hd4 le_rfl e C hC hsml hpd
  have hN_le : N ≤ (2 ^ h) ^ 2 := by
    have h1 : N = Fintype.card (SMLVar h (2 ^ h)) := by
      simpa using (Fintype.card_congr e).symm
    rw [h1, sq]
    exact card_smlVar_le hh (by omega) le_rfl
  have hNR_le : (N : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two, ← Nat.cast_pow]; exact_mod_cast hN_le
  have h2h_ge1 : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  have hN4_le : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (2 ^ h : ℕ) := by
    calc (N : ℝ) ^ (1 / 4 : ℝ) ≤ (((2 ^ h : ℕ) : ℝ) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg N) hNR_le (by norm_num)
      _ = ((2 ^ h : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
      _ = Real.sqrt (2 ^ h : ℕ) := (Real.sqrt_eq_rpow _).symm
  have hexp_nn : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) / 16 - 1 / 4 := by
    by_cases hN4 : (N : ℝ) ^ (1 / 4 : ℝ) < 4
    · -- Since `N ≥ 2^h ≥ 2^15 > 256`, we always have `(N : ℝ) ^ (1/4) ≥ 4`.
      exfalso
      have hN_ge : 2 ^ h ≤ N := by
        have h1 : N = Fintype.card (SMLVar h (2 ^ h)) := by simpa using (Fintype.card_congr e).symm
        rw [h1, Fintype.card_sigma]
        let z0 : Fin (2 ^ h) := ⟨0, Nat.two_pow_pos h⟩
        have h0_pos : smlGreedySign h (2 ^ h) z0 = true := by
          simp [smlGreedySign, smlPrefixSum, z0]
        calc 2 ^ h = smlBlockSize h (2 ^ h) z0 := by simp [smlBlockSize, h0_pos]
          _ = Fintype.card (Fin (smlBlockSize h (2 ^ h) z0)) := by simp
          _ ≤ ∑ i : Fin (2 ^ h), Fintype.card (Fin (smlBlockSize h (2 ^ h) i)) :=
              Finset.single_le_sum (f := fun i : Fin (2 ^ h) =>
                Fintype.card (Fin (smlBlockSize h (2 ^ h) i)))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
      have h256 : (256 : ℝ) ≤ (N : ℝ) := by
        have : 256 ≤ 2 ^ h := by
          calc 256 = 2 ^ 8 := by norm_num
            _ ≤ 2 ^ h := Nat.pow_le_pow_right two_pos (by omega)
        exact_mod_cast this.trans hN_ge
      have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ = (256 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
          _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h256 (by norm_num)
      linarith
    · push Not at hN4; linarith
  calc (N : ℝ) ^ ((N : ℝ) ^ (1 / 4 : ℝ) / 16 - 1 / 4)
      ≤ (((2 ^ h : ℕ) : ℝ) ^ (2 : ℝ)) ^ ((N : ℝ) ^ (1 / 4 : ℝ) / 16 - 1 / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hNR_le hexp_nn
    _ = ((2 ^ h : ℕ) : ℝ) ^ ((N : ℝ) ^ (1 / 4 : ℝ) / 8 - 1 / 2) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
    _ ≤ ((2 ^ h : ℕ) : ℝ) ^ (Real.sqrt (2 ^ h : ℕ) / 8 - 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_le h2h_ge1 (by linarith)
    _ ≤ (C.nodeCount : ℝ) := hlb

end DepthTwoSMLBound

/-! ### Public API lemmas and unconditional product-depth-1 set-multilinear witness -/

section SMLApiAndWitness

theorem smlPosBlocks_card_pos {h d : ℕ} (hd1 : 1 ≤ d) : 0 < (smlPosBlocks h d).card := by
  have h0 : smlGreedySign h d ⟨0, by omega⟩ = true := by simp [smlGreedySign, smlPrefixSum]
  exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, by simp [smlPosBlocks, h0]⟩

theorem smlBlockSize_eq_of_mem_pos {h d : ℕ} {i : Fin d} (hi : i ∈ smlPosBlocks h d) :
    smlBlockSize h d i = 2 ^ h := by
  have hp : smlGreedySign h d i = true := (Finset.mem_filter.mp hi).2
  simp [smlBlockSize, hp]

theorem smlBlockSize_eq_of_mem_neg {h d : ℕ} {i : Fin d} (hi : i ∈ smlNegBlocks h d) :
    smlBlockSize h d i = smlNegSize h d := by
  have hnot : i ∉ smlPosBlocks h d := Finset.mem_compl.mp hi
  simp only [smlPosBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
  simp [smlBlockSize, Bool.eq_false_iff.mpr hnot]

theorem baseRank_zero (B : ℕ) (f : Fin 0 → Fin B) : baseRank B f = 0 := by rfl

theorem baseRank_succ (B m : ℕ) (f : Fin (m + 1) → Fin B) :
    baseRank B f = baseRank B (fun j : Fin m => f j.castSucc) * B + (f (Fin.last m)).1 := by rfl

theorem baseRankEquiv_apply (B m : ℕ) (f : Fin m → Fin B) :
    (baseRankEquiv B m f).1 = baseRank B f := by rfl

theorem smlHardPoly_eq_sum (K : Type*) [CommSemiring K] (h d : ℕ) :
    smlHardPoly K h d =
      ∑ r : Fin (min ((2 ^ h) ^ (smlPosBlocks h d).card)
          ((smlNegSize h d) ^ (smlNegBlocks h d).card)),
        monomial
          (blockMonomial (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d)
              ((smlPosRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_left _ _)⟩) +
           blockMonomial (Sigma.fst : SMLVar h d → Fin d) (smlNegBlocks h d)
              ((smlNegRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩))
          (1 : K) := by rfl

private theorem finset_prod_monomial_one {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → σ →₀ ℕ) :
    (∏ i ∈ s, (monomial (f i) (1 : R) : MvPolynomial σ R)) = monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem finsupp_mapDomain_finset_sum {ι α β : Type*}
    (f : α → β) (s : Finset ι) (g : ι → α →₀ ℕ) :
    Finsupp.mapDomain f (∑ i ∈ s, g i) = ∑ i ∈ s, Finsupp.mapDomain f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.mapDomain_add, ih, Finset.sum_insert ha]

theorem baseRank_two_pow_testBit {h a : ℕ} (f : Fin a → Fin (2 ^ h)) (p : Fin a) (t : Fin h) :
    (baseRank (2 ^ h) f).testBit ((a - 1 - p.1) * h + t.1) = (f p).1.testBit t.1 := by
  induction a with
  | zero => exact p.elim0
  | succ a ih =>
    rw [baseRank_succ]
    have hlast_lt : (f (Fin.last a)).1 < 2 ^ h := (f (Fin.last a)).2
    refine Fin.lastCases ?_ ?_ p
    · have hidx : (a + 1 - 1 - (Fin.last a).1) * h + t.1 = t.1 := by simp
      rw [hidx]
      have hdiv : (baseRank (2 ^ h) (fun j : Fin a => f j.castSucc) * 2 ^ h +
          (f (Fin.last a)).1) % 2 ^ h = (f (Fin.last a)).1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlast_lt]
      have htb := Nat.testBit_mod_two_pow
        (baseRank (2 ^ h) (fun j : Fin a => f j.castSucc) * 2 ^ h + (f (Fin.last a)).1) h t.1
      rw [hdiv] at htb
      simp only [t.2, decide_true, Bool.true_and] at htb
      exact htb.symm
    · intro p'
      have hidx : (a + 1 - 1 - p'.castSucc.1) * h + t.1 =
          h + ((a - 1 - p'.1) * h + t.1) := by
        have hp' : p'.1 < a := p'.2
        have h1 : a - p'.1 = (a - 1 - p'.1) + 1 := by omega
        simp only [Fin.val_castSucc]
        rw [Nat.add_sub_cancel, h1, add_mul, one_mul]
        omega
      rw [hidx]
      have hshift : ∀ (q r k : ℕ), r < 2 ^ h →
          (q * 2 ^ h + r).testBit (h + k) = q.testBit k := fun q r k hr => by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          pow_add, ← Nat.div_div_eq_div_mul, mul_comm q (2 ^ h),
          Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt hr, add_zero]
      rw [hshift _ _ _ hlast_lt]
      exact ih (fun j : Fin a => f j.castSucc) p'

theorem prod_X_posChoice {h d N : ℕ} (eX : SMLVar h d ≃ Fin N)
    (r : Fin ((2 ^ h) ^ (smlPosBlocks h d).card)) :
    (∏ p : Fin (smlPosBlocks h d).card,
      (X (eX ⟨(posBlockOrder h d p).1,
        ((baseRankEquiv (2 ^ h) (smlPosBlocks h d).card).symm r p).cast
          (smlBlockSize_eq_of_mem_pos (posBlockOrder h d p).2).symm⟩) : MvPolynomial (Fin N) K)) =
      monomial (Finsupp.mapDomain eX
        (blockMonomial (Sigma.fst : SMLVar h d → Fin d) (smlPosBlocks h d)
          ((smlPosRank h d).symm r))) (1 : K) := by
  classical
  have hX : ∀ v : SMLVar h d, (X (eX v) : MvPolynomial (Fin N) K) =
      monomial (Finsupp.single (eX v) 1) 1 := fun _ => rfl
  simp_rw [hX, finset_prod_monomial_one]
  refine congrArg (fun m => monomial m (1 : K)) ?_
  rw [blockMonomial, finsupp_mapDomain_finset_sum]
  refine Fintype.sum_equiv (posBlockOrder h d) _ _ fun p => ?_
  rw [Finsupp.mapDomain_single]
  congr 1
  dsimp only [smlPosRank, Equiv.symm_trans_apply, Equiv.symm_apply_apply, posChoiceEquiv]
  simp

theorem prod_X_negChoice {h d N : ℕ} (eX : SMLVar h d ≃ Fin N)
    (r : Fin ((smlNegSize h d) ^ (smlNegBlocks h d).card)) :
    (∏ q : Fin (smlNegBlocks h d).card,
      (X (eX ⟨(negBlockOrder h d q).1,
        ((baseRankEquiv (smlNegSize h d) (smlNegBlocks h d).card).symm r q).cast
          (smlBlockSize_eq_of_mem_neg (negBlockOrder h d q).2).symm⟩) : MvPolynomial (Fin N) K)) =
      monomial (Finsupp.mapDomain eX
        (blockMonomial (Sigma.fst : SMLVar h d → Fin d) (smlNegBlocks h d)
          ((smlNegRank h d).symm r))) (1 : K) := by
  classical
  have hX : ∀ v : SMLVar h d, (X (eX v) : MvPolynomial (Fin N) K) =
      monomial (Finsupp.single (eX v) 1) 1 := fun _ => rfl
  simp_rw [hX, finset_prod_monomial_one]
  refine congrArg (fun m => monomial m (1 : K)) ?_
  rw [blockMonomial, finsupp_mapDomain_finset_sum]
  refine Fintype.sum_equiv (negBlockOrder h d) _ _ fun q => ?_
  rw [Finsupp.mapDomain_single]
  congr 1
  dsimp only [smlNegRank, Equiv.symm_trans_apply, Equiv.symm_apply_apply, negChoiceEquiv]
  simp

/-- Unconditional non-vacuity witness for `sml_depth_two_lb` and `sml_depth_two_lb_diag`:
for any `h, d, N` and `e : SMLVar h d ≃ Fin N`, there exists a syntactically set-multilinear
formula `C : SPFormula K N` of product-depth `≤ 2` (in fact `≤ 1`) computing
`rename e (smlHardPoly K h d)`. -/
theorem exists_sml_depth_two_witness {h d N : ℕ} (e : SMLVar h d ≃ Fin N) :
    ∃ C : SPFormula K N,
      C.polynomial = rename e (smlHardPoly K h d) ∧
      C.IsSetMultilinear (fun v => (e.symm v).1) Finset.univ ∧
      C.productDepth ≤ 2 := by
  classical
  set R := (2 ^ h) ^ (smlPosBlocks h d).card
  set Csz := (smlNegSize h d) ^ (smlNegBlocks h d).card
  set M := min R Csz
  let blk : Fin N → Fin d := fun v => (e.symm v).1
  let pickVar (r : Fin M) (i : Fin d) : SMLVar h d :=
    if hi : i ∈ smlPosBlocks h d then
      ((smlPosRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_left _ _)⟩ ⟨i, hi⟩).1
    else
      ((smlNegRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩
        ⟨i, Finset.mem_compl.mpr hi⟩).1
  have hpick_blk : ∀ r i, (pickVar r i).1 = i := fun r i => by
    dsimp only [pickVar]
    split_ifs with hi
    · exact ((smlPosRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_left _ _)⟩ ⟨i, hi⟩).2
    · exact ((smlNegRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩
        ⟨i, Finset.mem_compl.mpr hi⟩).2
  let termForm (r : Fin M) : SPFormula K N :=
    SPFormula.mul (fun i : Fin d => .input (e (pickVar r i)))
  let F : SPFormula K N := SPFormula.add (fun _ : Fin M => (1 : K)) termForm
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [show F = SPFormula.add (fun _ : Fin M => (1 : K)) termForm from rfl,
      SPFormula.polynomial_add, smlHardPoly_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_one, one_mul, termForm, SPFormula.polynomial_mul, SPFormula.polynomial_input,
      rename_monomial]
    have hX : ∀ i : Fin d, (X (e (pickVar r i)) : MvPolynomial (Fin N) K) =
        monomial (Finsupp.single (e (pickVar r i)) 1) 1 := fun _ => rfl
    simp_rw [hX, finset_prod_monomial_one]
    refine congrArg (fun m => monomial m (1 : K)) ?_
    rw [Finsupp.mapDomain_add, blockMonomial, blockMonomial, finsupp_mapDomain_finset_sum,
      finsupp_mapDomain_finset_sum, ← Finset.sum_add_sum_compl (smlPosBlocks h d)]
    congr 1
    · rw [← Finset.sum_coe_sort (smlPosBlocks h d) (fun i => Finsupp.single (e (pickVar r i)) 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.mapDomain_single]
      simp [pickVar, i.2]
    · change ∑ i ∈ smlNegBlocks h d, Finsupp.single (e (pickVar r i)) 1 = _
      rw [← Finset.sum_coe_sort (smlNegBlocks h d) (fun i => Finsupp.single (e (pickVar r i)) 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.mapDomain_single]
      have hnot : i.1 ∉ smlPosBlocks h d := Finset.mem_compl.mp i.2
      simp [pickVar, hnot]
  · refine SPFormula.IsSetMultilinear.add _ _ _ fun r => ?_
    have huniv : Finset.univ = Finset.univ.biUnion (fun i : Fin d => ({i} : Finset (Fin d))) := by
      ext i; simp
    rw [huniv]
    refine SPFormula.IsSetMultilinear.mul _ (fun i => {i})
      (fun i j hij => by simp [hij]) fun i => ?_
    have hbi : ({i} : Finset (Fin d)) = {blk (e (pickVar r i))} := by simp [blk, hpick_blk]
    rw [hbi]
    exact SPFormula.IsSetMultilinear.input (e (pickVar r i))
  · rw [show F = SPFormula.add (fun _ : Fin M => (1 : K)) termForm from rfl,
      SPFormula.productDepth_add, Finset.sup_le_iff]
    intro r _
    simp [termForm]

end SMLApiAndWitness

end Papers.arxiv_2211_07691
