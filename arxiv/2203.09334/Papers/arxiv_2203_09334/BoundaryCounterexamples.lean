module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldon Chung, Kasper Green Larsen, "Stronger
   3SUM-Indexing Lower Bounds", arXiv:2203.09334, https://arxiv.org/abs/2203.09334, DOI:
   https://doi.org/10.1137/1.9781611977554.ch19. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09334.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter-Regime Sharpness Constructions for $3\mathrm{SUM}$-Indexing Theorems

This module constructs explicit cell-probe schemes under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) witnessing the necessity of the implicit parameter-regime
hypotheses clarified for Theorems 1, 2, 3, and 5 in Section 1 of Eldon Chung and Kasper Green
Larsen, *Stronger 3SUM-Indexing Lower Bounds* (`arXiv:2203.09334`, `intro.tex`):
1. **Single-cell large-word packing (`oneCellThreeSumDS`, `oneCellCompactThreeSumDS`)**:
   - `oneCellThreeSumDS` stores the `|G|`-bit indicator vector of `A₁ + A₂` in `S = 1` cell of
     `w = |G|` bits and answers every query in `T = 1` non-adaptive probe.
   - `oneCellCompactThreeSumDS` encodes `(A₁, A₂)` into `S = 1` cell of `w = 2 * n * ⌈log₂ |G|⌉`
     bits and answers every query in `T = 1` non-adaptive probe, demonstrating why Theorems 1, 2,
     and 3 require the linear
     cell-count regime `n ≤ S` stated in the proof body (`butterfly.tex:115`).
2. **Small-universe pigeonhole collapse (`smallGroupZeroProbeDS`)**: whenever `|G| < 2 * n`
   (for instance `G = ZMod n`, where `|G| = n ≤ 4 * n ^ 2`), pigeonhole forces `A₁ + A₂ = G` on
   every input, so `T = 0` probes suffice even with `S = 2 * n ≥ n` and `w ≥ log₂ n`, showing why
   Theorems 1, 2, and 3 require a matching lower bound on `|G|` alongside `m = O(n^2)` or
   `m = O(n^(1 + δ))`.
3. **Two-bit-probe `O(√|G|)`-space grid factoring at `n = 1` (`twoBitProbeSqrtSpaceOneDS`)**: for
   `n = 1` and `|G| ≤ r ^ 2`, storing row and column one-hot indicators of the unique pair sum
   `a₁ + a₂ ∈ G` in `S = 2 * r` single-bit cells solves `threeSumIndexing G 1` in `T = 2`
   non-adaptive bit probes, showing why Theorem 5 requires `n` to grow at
   least logarithmically with `|G|` (`bitprobe.tex:29`).

## Main definitions

* `Papers.arxiv_2203_09334.oneCellThreeSumDS`,
  `Papers.arxiv_2203_09334.oneCellCompactThreeSumDS`: `(1, |G|, 1)` and
  `(1, 2 * n * ⌈log₂ |G|⌉, 1)` non-adaptive cell-probe schemes.
* `Papers.arxiv_2203_09334.smallGroupZeroProbeDS`: zero-probe scheme when `|G| < 2 * n`.
* `Papers.arxiv_2203_09334.twoBitProbeSqrtSpaceOneDS`: `(2 * r, 1, 2)` non-adaptive bit-probe
  scheme at `n = 1` when `|G| ≤ r ^ 2`.

## Main results

* `Papers.arxiv_2203_09334.not_nonAdaptive_threeSum_lowerBound_without_space_ge_n`,
  `Papers.arxiv_2203_09334.not_adaptive_threeSum_lowerBound_without_space_ge_n`,
  `Papers.arxiv_2203_09334.not_smallUniverse_threeSum_lowerBound_without_space_ge_n`: sharpness of
  the `n ≤ S` hypothesis in Theorems 1, 2, and 3.
* `Papers.arxiv_2203_09334.not_threeSum_lowerBound_without_card_lowerBound`: sharpness of the
  universe-size lower bound in Theorems 1 and 2.
* `Papers.arxiv_2203_09334.not_unrestricted_twoBitProbe_linear_space`: sharpness of the
  logarithmic set-size condition in Theorem 5.
-/

public section

namespace Papers.arxiv_2203_09334

open PaperLib PaperLib.CellProbe

/-! ### 1. Single-Cell Large-Word Packing (`S = 1, T = 1`) -/

section OneCellConstructions

/-- Explicit `(1, |G|, 1)` non-adaptive cell-probe scheme storing the full Boolean indicator table
of `A₁ + A₂` in a single `|G|`-bit word and answering each query in `1` probe. -/
noncomputable def oneCellThreeSumDS (G : Type*) [Add G] [Fintype G] [DecidableEq G] (n : ℕ) :
    NonAdaptiveScheme (ThreeSumInput G n) G Bool 1 (Fintype.card G) 1 :=
  NonAdaptiveScheme.ofTuple
    (fun x _ j ↦ threeSumIndexing G n x ((Fintype.equivFin G).symm j))
    (fun _ _ ↦ 0)
    (fun z ρ ↦ ρ 0 (Fintype.equivFin G z))

/-- `oneCellThreeSumDS G n` solves `threeSumIndexing G n`. -/
theorem solves_oneCellThreeSumDS (G : Type*) [Add G] [Fintype G] [DecidableEq G] (n : ℕ) :
    (oneCellThreeSumDS G n).Solves (threeSumIndexing G n) := by
  rw [NonAdaptiveScheme.solves_iff]
  intro x z
  simp [oneCellThreeSumDS]

private lemma choose_le_pow (M : ℕ) : ∀ n : ℕ, Nat.choose M n ≤ M ^ n
  | 0 => by simp
  | k + 1 => by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have ih := choose_le_pow M k
      have hid := Nat.choose_succ_right_eq M k
      have hsub : M - k ≤ M := Nat.sub_le M k
      have hmul : Nat.choose M (k + 1) * (k + 1) ≤ M ^ (k + 1) * (k + 1) := by
        calc
          Nat.choose M (k + 1) * (k + 1) = Nat.choose M k * (M - k) := hid
          _ ≤ M ^ k * M := Nat.mul_le_mul ih hsub
          _ = M ^ (k + 1) * 1 := by rw [pow_succ, mul_one]
          _ ≤ M ^ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos k)
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

/-- All `ThreeSumInput G n` instances inject into a single word of width
`2 * n * Nat.clog 2 (Fintype.card G)` bits. -/
theorem card_threeSumInput_le_card_word (G : Type*) [Fintype G] (n : ℕ) :
    Fintype.card (ThreeSumInput G n) ≤
      Fintype.card (Word (2 * n * Nat.clog 2 (Fintype.card G))) := by
  have hclog : Fintype.card G ≤ 2 ^ Nat.clog 2 (Fintype.card G) :=
    Nat.le_pow_clog (by norm_num) _
  have hchoose : Nat.choose (Fintype.card G) n ≤ (2 ^ Nat.clog 2 (Fintype.card G)) ^ n :=
    (choose_le_pow (Fintype.card G) n).trans (Nat.pow_le_pow_left hclog n)
  rw [card_threeSumInput, card_word]
  calc
    Nat.choose (Fintype.card G) n * Nat.choose (Fintype.card G) n
      ≤ (2 ^ Nat.clog 2 (Fintype.card G)) ^ n * (2 ^ Nat.clog 2 (Fintype.card G)) ^ n :=
        Nat.mul_le_mul hchoose hchoose
    _ = 2 ^ (2 * n * Nat.clog 2 (Fintype.card G)) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring

private noncomputable def compactEncodeThreeSumInput (G : Type*) [Fintype G]
    (n : ℕ) (x : ThreeSumInput G n) : Word (2 * n * Nat.clog 2 (Fintype.card G)) :=
  (Fintype.equivFin (Word (2 * n * Nat.clog 2 (Fintype.card G)))).symm
    (Fin.castLE (card_threeSumInput_le_card_word G n)
      (Fintype.equivFin (ThreeSumInput G n) x))

private lemma injective_compactEncodeThreeSumInput (G : Type*) [Fintype G] (n : ℕ) :
    Function.Injective (compactEncodeThreeSumInput G n) := by
  intro x y hxy
  apply (Fintype.equivFin (ThreeSumInput G n)).injective
  apply Fin.castLE_injective (card_threeSumInput_le_card_word G n)
  exact (Fintype.equivFin (Word (2 * n * Nat.clog 2 (Fintype.card G)))).symm.injective hxy

/-- Explicit `(1, 2 * n * ⌈log₂ |G|⌉, 1)` non-adaptive cell-probe scheme encoding `(A₁, A₂)` into a
single `2 * n * ⌈log₂ |G|⌉`-bit cell and answering every query in `1` probe. -/
noncomputable def oneCellCompactThreeSumDS (G : Type*) [Add G] [Fintype G] [DecidableEq G]
    (n : ℕ) :
    NonAdaptiveScheme (ThreeSumInput G n) G Bool
      1 (2 * n * Nat.clog 2 (Fintype.card G)) 1 :=
  NonAdaptiveScheme.ofTuple
    (fun x _ ↦ compactEncodeThreeSumInput G n x)
    (fun _ _ ↦ 0)
    (fun z ρ ↦
      if h : ∃ x : ThreeSumInput G n, compactEncodeThreeSumInput G n x = ρ 0 then
        threeSumIndexing G n (Classical.choose h) z
      else false)

/-- Pointwise answer evaluation of `oneCellCompactThreeSumDS`. -/
@[simp, grind =]
theorem oneCellCompactThreeSumDS_ans (G : Type*) [Add G] [Fintype G] [DecidableEq G] (n : ℕ)
    (x : ThreeSumInput G n) (z : G) :
    (oneCellCompactThreeSumDS G n).ans x z = threeSumIndexing G n x z := by
  rw [oneCellCompactThreeSumDS, NonAdaptiveScheme.ofTuple_ans]
  dsimp only
  have hex : ∃ x' : ThreeSumInput G n,
      compactEncodeThreeSumInput G n x' = compactEncodeThreeSumInput G n x := ⟨x, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrFun (congrArg (threeSumIndexing G n)
    (injective_compactEncodeThreeSumInput G n (Classical.choose_spec hex))) z

/-- `oneCellCompactThreeSumDS G n` solves `threeSumIndexing G n`. -/
theorem solves_oneCellCompactThreeSumDS (G : Type*) [Add G] [Fintype G] [DecidableEq G] (n : ℕ) :
    (oneCellCompactThreeSumDS G n).Solves (threeSumIndexing G n) := by
  rw [NonAdaptiveScheme.solves_iff]
  exact oneCellCompactThreeSumDS_ans G n

private lemma add_four_sq_le_two_pow : ∀ m : ℕ, (m + 4) ^ 2 ≤ 2 ^ (m + 4)
  | 0 => by norm_num
  | m + 1 => by
    have ih := add_four_sq_le_two_pow m
    have hm_le : 2 * (m + 4) + 1 ≤ (m + 4) ^ 2 := by nlinarith
    calc
      (m + 5) ^ 2 = (m + 4) ^ 2 + (2 * (m + 4) + 1) := by ring
      _ ≤ (m + 4) ^ 2 + (m + 4) ^ 2 := Nat.add_le_add_left hm_le _
      _ = 2 * (m + 4) ^ 2 := (two_mul _).symm
      _ ≤ 2 * 2 ^ (m + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 5) := by ring

private lemma sq_le_two_pow_of_four_le (r : ℕ) (hr : 4 ≤ r) : r ^ 2 ≤ 2 ^ r := by
  have heq : r = (r - 4) + 4 := by omega
  rw [heq]
  exact add_four_sq_le_two_pow (r - 4)

/-- **Sharpness of `n ≤ S` in Theorem 1 (, `intro.tex:39-42`)**: without
`n ≤ S`, `S = 1`, `w = 2 * n * ⌈log₂(4 * n ^ 2)⌉`, `T = 1` achieves
`log₂ n / log₂(S * w / n) = Ω(log n / log log n) → ∞`. -/
theorem not_nonAdaptive_threeSum_lowerBound_without_space_ge_n :
    ¬ (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n S w T : ℕ), N₀ ≤ n →
        [NeZero (4 * n ^ 2)] →
        Real.logb 2 (n : ℝ) ≤ (w : ℝ) →
        (∃ D : NonAdaptiveScheme (ThreeSumInput (ZMod (4 * n ^ 2)) n)
          (ZMod (4 * n ^ 2)) Bool S w T,
          D.Solves (threeSumIndexing (ZMod (4 * n ^ 2)) n)) →
        c * (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ)) := by
  rintro ⟨c, hc, N₀, hbound⟩
  let r : ℕ := max (max 4 N₀) (Nat.ceil (2 / c) + 1)
  have hr4 : 4 ≤ r := (le_max_left 4 N₀).trans (le_max_left _ _)
  have hrN₀ : N₀ ≤ r := (le_max_right 4 N₀).trans (le_max_left _ _)
  have hrc : 2 / c < (r : ℝ) := by
    have h1 : Nat.ceil (2 / c) + 1 ≤ r := le_max_right _ _
    have h2 : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil (2 / c)
    have h3 : (Nat.ceil (2 / c) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
    linarith
  let k : ℕ := 2 ^ r
  let n : ℕ := 2 ^ k
  have hn_ge_N₀ : N₀ ≤ n := by
    have hr_le_k : r ≤ k := Nat.le_of_lt Nat.lt_two_pow_self
    have hk_le_n : k ≤ n := Nat.le_of_lt Nat.lt_two_pow_self
    exact hrN₀.trans (hr_le_k.trans hk_le_n)
  have h4n2_eq : 4 * n ^ 2 = 2 ^ (2 * k + 2) := by
    dsimp [n]
    calc
      4 * (2 ^ k) ^ 2 = 2 ^ 2 * 2 ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]; norm_num
      _ = 2 ^ (2 * k + 2) := by rw [← pow_add, add_comm]
  have : NeZero (4 * n ^ 2) := ⟨by positivity⟩
  have hcard : Fintype.card (ZMod (4 * n ^ 2)) = 2 ^ (2 * k + 2) := by
    rw [ZMod.card, h4n2_eq]
  have hclog : Nat.clog 2 (Fintype.card (ZMod (4 * n ^ 2))) = 2 * k + 2 := by
    rw [hcard, Nat.clog_pow _ _ (by norm_num)]
  let w : ℕ := 2 * n * Nat.clog 2 (Fintype.card (ZMod (4 * n ^ 2)))
  have hlog_n : Real.logb 2 (n : ℝ) = (k : ℝ) := by
    dsimp [n]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hw_ge_log : Real.logb 2 (n : ℝ) ≤ (w : ℝ) := by
    rw [hlog_n]
    have hk_le_w : k ≤ w := by
      dsimp [w]
      rw [hclog]
      have hn_pos : 1 ≤ n := Nat.one_le_two_pow
      nlinarith
    exact_mod_cast hk_le_w
  have hT_le := hbound n 1 w 1 hn_ge_N₀ hw_ge_log
    ⟨oneCellCompactThreeSumDS (ZMod (4 * n ^ 2)) n,
      solves_oneCellCompactThreeSumDS (ZMod (4 * n ^ 2)) n⟩
  have hratio_eq : ((1 : ℕ) : ℝ) * (w : ℝ) / (n : ℝ) = (4 * k + 4 : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp [w]
    rw [hclog]
    push_cast
    field_simp [hn_ne]
    ring
  have h4k4_pos : (0 : ℝ) < (4 * k + 4 : ℝ) := by positivity
  have h4k4_ge2 : (2 : ℝ) ≤ (4 * k + 4 : ℝ) := by
    have hk_pos : 1 ≤ k := Nat.one_le_two_pow
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    linarith
  have h4k4_le_pow : (4 * k + 4 : ℝ) ≤ (2 : ℝ) ^ (r + 3) := by
    have hk_pos : 1 ≤ k := Nat.one_le_two_pow
    have hnat : 4 * k + 4 ≤ 2 ^ (r + 3) := by
      dsimp [k]
      calc
        4 * 2 ^ r + 4 ≤ 4 * 2 ^ r + 4 * 2 ^ r := by omega
        _ = 2 ^ (r + 3) := by ring
    exact_mod_cast hnat
  have hlog_denom_pos : 0 < Real.logb 2 (4 * k + 4 : ℝ) := by
    have hlog2 : (0 : ℝ) < Real.logb 2 2 := by rw [Real.logb_self_eq_one (by norm_num)]; norm_num
    exact lt_of_lt_of_le hlog2 (Real.logb_le_logb_of_le (by norm_num) (by norm_num) h4k4_ge2)
  have hlog_denom_le : Real.logb 2 (4 * k + 4 : ℝ) ≤ (r + 3 : ℝ) := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) h4k4_pos h4k4_le_pow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add,
      Nat.cast_ofNat] at hle
  have hr_add3_le : (r + 3 : ℝ) ≤ 2 * (r : ℝ) := by
    have hr4_real : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    linarith
  have hk_ge_sq : (r : ℝ) ^ 2 ≤ (k : ℝ) := by
    dsimp [k]
    exact_mod_cast sq_le_two_pow_of_four_le r hr4
  rw [hratio_eq, hlog_n] at hT_le
  have hdiv_ge : (r : ℝ) / 2 ≤ (k : ℝ) / Real.logb 2 (4 * k + 4 : ℝ) := by
    rw [le_div_iff₀ hlog_denom_pos]
    calc
      (r : ℝ) / 2 * Real.logb 2 (4 * k + 4 : ℝ) ≤ (r : ℝ) / 2 * (2 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlog_denom_le.trans hr_add3_le) (by positivity)
      _ = (r : ℝ) ^ 2 := by ring
      _ ≤ (k : ℝ) := hk_ge_sq
  have hc_gt_one : (1 : ℝ) < c * ((r : ℝ) / 2) := by
    have := (div_lt_iff₀ hc).mp hrc
    linarith
  have hc_le_one : c * ((r : ℝ) / 2) ≤ (1 : ℝ) := by
    calc
      c * ((r : ℝ) / 2) ≤ c * ((k : ℝ) / Real.logb 2 (4 * k + 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_ge hc.le
      _ ≤ ((1 : ℕ) : ℝ) := hT_le
      _ = 1 := Nat.cast_one
  linarith

/-- **Sharpness of `n ≤ S` in Theorem 2 (, `intro.tex:48-51`, cf.
`butterfly.tex:115`)**: embedding `oneCellCompactThreeSumDS` into `StaticScheme` shows that the
adaptive cyclic-group lower bound requires `n ≤ S`. -/
theorem not_adaptive_threeSum_lowerBound_without_space_ge_n :
    ¬ (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n S w T : ℕ), N₀ ≤ n →
        [NeZero (4 * n ^ 2)] →
        Real.logb 2 (n : ℝ) ≤ (w : ℝ) →
        (∃ D : StaticScheme (ThreeSumInput (ZMod (4 * n ^ 2)) n) (ZMod (4 * n ^ 2)) Bool S w,
          D.Solves (threeSumIndexing (ZMod (4 * n ^ 2)) n) ∧ D.WithinProbes T) →
        c * (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ)) := by
  rintro ⟨c, hc, N₀, hbound⟩
  apply not_nonAdaptive_threeSum_lowerBound_without_space_ge_n
  refine ⟨c, hc, N₀, fun n S w T hn _ hw ⟨D, hSolves⟩ ↦ ?_⟩
  exact hbound n S w T hn hw
    ⟨D.toStaticScheme, D.solves_toStaticScheme_iff.mpr hSolves, D.withinProbes_toStaticScheme⟩

/-- **Sharpness of `n ≤ S` in Theorem 3 (, `intro.tex:58-61`)**: for every
`δ > 0`, the small-universe cyclic-group lower bound with `m ≤ n ^ (1 + δ)` and `w ≥ log₂ n`
requires `n ≤ S`. -/
theorem not_smallUniverse_threeSum_lowerBound_without_space_ge_n {δ : ℝ} (hδ : 0 < δ) :
    ¬ (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n m S w T : ℕ), N₀ ≤ n →
        [NeZero m] →
        (m : ℝ) ≤ (n : ℝ) ^ (1 + δ) →
        Real.logb 2 (n : ℝ) ≤ (w : ℝ) →
        (∃ D : StaticScheme (ThreeSumInput (ZMod m) n) (ZMod m) Bool S w,
          D.Solves (threeSumIndexing (ZMod m) n) ∧ D.WithinProbes T) →
        c * (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ)) := by
  rintro ⟨c, hc, N₀, hbound⟩
  let r : ℕ := max (max 4 N₀) (max (Nat.ceil (2 / c) + 1) (Nat.ceil (1 / δ) + 1))
  have hr4 : 4 ≤ r := (le_max_left 4 N₀).trans (le_max_left _ _)
  have hrN₀ : N₀ ≤ r := (le_max_right 4 N₀).trans (le_max_left _ _)
  have hrc : 2 / c < (r : ℝ) := by
    have h1 : Nat.ceil (2 / c) + 1 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil (2 / c)
    have h3 : (Nat.ceil (2 / c) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
    linarith
  have hrδ : 1 / δ ≤ (r : ℝ) := by
    have h1 : Nat.ceil (1 / δ) + 1 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
    have h3 : (Nat.ceil (1 / δ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
    linarith
  let k : ℕ := 2 ^ r
  let n : ℕ := 2 ^ k
  let m : ℕ := 2 * n
  have hn_ge_N₀ : N₀ ≤ n := by
    have hr_le_k : r ≤ k := Nat.le_of_lt Nat.lt_two_pow_self
    have hk_le_n : k ≤ n := Nat.le_of_lt Nat.lt_two_pow_self
    exact hrN₀.trans (hr_le_k.trans hk_le_n)
  have hm_eq : m = 2 ^ (k + 1) := by
    dsimp [m, n]
    ring
  have : NeZero m := ⟨by positivity⟩
  have hm_le_rpow : (m : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
    have hk_ge_r : (r : ℝ) ≤ (k : ℝ) := by
      have : r ≤ k := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    have hkδ_ge_one : 1 ≤ (k : ℝ) * δ := by
      have h1 : 1 ≤ (r : ℝ) * δ := (div_le_iff₀ hδ).mp hrδ
      nlinarith
    have hn_δ_ge_two : (2 : ℝ) ≤ (n : ℝ) ^ δ := by
      dsimp [n]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hkδ_ge_one
    rw [Real.rpow_add (by positivity : (0 : ℝ) < n), Real.rpow_one]
    dsimp [m]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hn_δ_ge_two (Nat.cast_nonneg (α := ℝ) n)]
  have hcard : Fintype.card (ZMod m) = 2 ^ (k + 1) := by rw [ZMod.card, hm_eq]
  have hclog : Nat.clog 2 (Fintype.card (ZMod m)) = k + 1 := by
    rw [hcard, Nat.clog_pow _ _ (by norm_num)]
  let w : ℕ := 2 * n * Nat.clog 2 (Fintype.card (ZMod m))
  have hlog_n : Real.logb 2 (n : ℝ) = (k : ℝ) := by
    dsimp [n]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hw_ge_log : Real.logb 2 (n : ℝ) ≤ (w : ℝ) := by
    rw [hlog_n]
    have hk_le_w : k ≤ w := by
      dsimp [w]
      rw [hclog]
      have hn_pos : 1 ≤ n := Nat.one_le_two_pow
      nlinarith
    exact_mod_cast hk_le_w
  let D₀ := oneCellCompactThreeSumDS (ZMod m) n
  have hT_le := hbound n m 1 w 1 hn_ge_N₀ hm_le_rpow hw_ge_log
    ⟨D₀.toStaticScheme, D₀.solves_toStaticScheme_iff.mpr (solves_oneCellCompactThreeSumDS _ _),
      D₀.withinProbes_toStaticScheme⟩
  have hratio_eq : ((1 : ℕ) : ℝ) * (w : ℝ) / (n : ℝ) = (2 * k + 2 : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp [w]
    rw [hclog]
    push_cast
    field_simp [hn_ne]
  have h2k2_pos : (0 : ℝ) < (2 * k + 2 : ℝ) := by positivity
  have h2k2_ge2 : (2 : ℝ) ≤ (2 * k + 2 : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ k)
    linarith
  have h2k2_le_pow : (2 * k + 2 : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by
    have hk_pos : 1 ≤ k := Nat.one_le_two_pow
    have hnat : 2 * k + 2 ≤ 2 ^ (r + 2) := by
      dsimp [k]
      calc
        2 * 2 ^ r + 2 ≤ 2 * 2 ^ r + 2 * 2 ^ r := by omega
        _ = 2 ^ (r + 2) := by ring
    exact_mod_cast hnat
  have hlog_denom_pos : 0 < Real.logb 2 (2 * k + 2 : ℝ) := by
    have hlog2 : (0 : ℝ) < Real.logb 2 2 := by rw [Real.logb_self_eq_one (by norm_num)]; norm_num
    exact lt_of_lt_of_le hlog2 (Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2k2_ge2)
  have hlog_denom_le : Real.logb 2 (2 * k + 2 : ℝ) ≤ 2 * (r : ℝ) := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) h2k2_pos h2k2_le_pow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add,
      Nat.cast_ofNat] at hle
    have hr4_real : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    linarith
  have hk_ge_sq : (r : ℝ) ^ 2 ≤ (k : ℝ) := by
    dsimp [k]
    exact_mod_cast sq_le_two_pow_of_four_le r hr4
  rw [hratio_eq, hlog_n] at hT_le
  have hdiv_ge : (r : ℝ) / 2 ≤ (k : ℝ) / Real.logb 2 (2 * k + 2 : ℝ) := by
    rw [le_div_iff₀ hlog_denom_pos]
    calc
      (r : ℝ) / 2 * Real.logb 2 (2 * k + 2 : ℝ) ≤ (r : ℝ) / 2 * (2 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_denom_le (by positivity)
      _ = (r : ℝ) ^ 2 := by ring
      _ ≤ (k : ℝ) := hk_ge_sq
  have hc_gt_one : (1 : ℝ) < c * ((r : ℝ) / 2) := by
    have := (div_lt_iff₀ hc).mp hrc
    linarith
  have hc_le_one : c * ((r : ℝ) / 2) ≤ (1 : ℝ) := by
    calc
      c * ((r : ℝ) / 2) ≤ c * ((k : ℝ) / Real.logb 2 (2 * k + 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_ge hc.le
      _ ≤ ((1 : ℕ) : ℝ) := hT_le
      _ = 1 := Nat.cast_one
  linarith

end OneCellConstructions

/-! ### 2. Small-Universe Pigeonhole Collapse (`|G| < 2 * n ⟹ T = 0`) -/

section SmallGroupZeroProbe

/-- **Small-Universe Pigeonhole Collapse**: in any finite group `G` with `|G| < 2 * n`, every input
pair `x : ThreeSumInput G n` satisfies `x.fst + x.snd = G`, so `threeSumIndexing G n x z = true`
for all `z ∈ G`. -/
theorem threeSumIndexing_eq_true_of_card_lt_two_mul
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hG : Fintype.card G < 2 * n) (x : ThreeSumInput G n) (z : G) :
    threeSumIndexing G n x z = true := by
  rw [threeSumIndexing_eq_true_iff]
  let B : Finset G := x.fst.image (fun a₁ ↦ -a₁ + z)
  have hinj : Function.Injective (fun a₁ : G ↦ -a₁ + z) := by
    intro u v huv
    exact neg_injective (add_right_cancel huv)
  have hB_card : B.card = n := (Finset.card_image_of_injective _ hinj).trans x.card_fst
  have hnot_disj : ¬ Disjoint B x.snd := by
    intro hdisj
    have hcard_le : (B ∪ x.snd).card ≤ Fintype.card G := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hB_card, x.card_snd] at hcard_le
    omega
  obtain ⟨a₂, ha₂B, ha₂_snd⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨a₁, ha₁_fst, rfl⟩ := Finset.mem_image.mp ha₂B
  exact ⟨a₁, ha₁_fst, -a₁ + z, ha₂_snd, add_neg_cancel_left a₁ z⟩

/-- Constant-`true` zero-probe `(S, w, 0)` non-adaptive cell-probe scheme solving
`threeSumIndexing G n` whenever `|G| < 2 * n`. -/
def smallGroupZeroProbeDS (G : Type*) (n S w : ℕ) :
    NonAdaptiveScheme (ThreeSumInput G n) G Bool S w 0 where
  preprocess _ _ _ := false
  probeCells _ := ∅
  card_probeCells_le _ := Nat.zero_le 0
  decode _ _ := true

/-- Whenever `|G| < 2 * n`, `smallGroupZeroProbeDS G n S w` solves `threeSumIndexing G n` using `0`
probes. -/
theorem solves_smallGroupZeroProbeDS {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} (hG : Fintype.card G < 2 * n) (S w : ℕ) :
    (smallGroupZeroProbeDS G n S w).Solves (threeSumIndexing G n) := by
  rw [NonAdaptiveScheme.solves_iff]
  intro x z
  rw [NonAdaptiveScheme.ans_apply]
  exact (threeSumIndexing_eq_true_of_card_lt_two_mul hG x z).symm

/-- **Sharpness of the Universe Lower Bound (`intro.tex:39-51`)**: even when `n ≤ S` and
`w ≥ log₂ n` hold, assuming only an upper bound `m ≤ 4 * n ^ 2` without a matching lower bound on
`m` allows `m = n` (`G = ZMod n`), where `T = 0` probes suffice at `S = 2 * n`. -/
theorem not_threeSum_lowerBound_without_card_lowerBound :
    ¬ (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n m S w T : ℕ), N₀ ≤ n →
        [NeZero m] →
        m ≤ 4 * n ^ 2 →
        n ≤ S →
        Real.logb 2 (n : ℝ) ≤ (w : ℝ) →
        (∃ D : StaticScheme (ThreeSumInput (ZMod m) n) (ZMod m) Bool S w,
          D.Solves (threeSumIndexing (ZMod m) n) ∧ D.WithinProbes T) →
        c * (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ)) := by
  rintro ⟨c, hc, N₀, hbound⟩
  let k : ℕ := max 2 N₀
  let n : ℕ := 2 ^ k
  have hn_ge_N₀ : N₀ ≤ n := (le_max_right 2 N₀).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hk_ge2 : 2 ≤ k := le_max_left 2 N₀
  have hn_pos : 1 ≤ n := Nat.one_le_two_pow
  have : NeZero n := ⟨by positivity⟩
  have hm_le : n ≤ 4 * n ^ 2 := by nlinarith
  have hlog_n : Real.logb 2 (n : ℝ) = (k : ℝ) := by
    dsimp [n]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hw_ge_log : Real.logb 2 (n : ℝ) ≤ (k : ℝ) := hlog_n.le
  have hcard_lt : Fintype.card (ZMod n) < 2 * n := by
    rw [ZMod.card]
    omega
  let D₀ := smallGroupZeroProbeDS (ZMod n) n (2 * n) k
  have hT_le := hbound n n (2 * n) k 0 hn_ge_N₀ hm_le (by omega) hw_ge_log
    ⟨D₀.toStaticScheme,
      D₀.solves_toStaticScheme_iff.mpr (solves_smallGroupZeroProbeDS hcard_lt _ _),
      D₀.withinProbes_toStaticScheme⟩
  have hratio_eq : ((2 * n : ℕ) : ℝ) * (k : ℝ) / (n : ℝ) = 2 * (k : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn_ne]
  rw [hlog_n, hratio_eq, Nat.cast_zero] at hT_le
  have h2k_gt_one : (1 : ℝ) < 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
    linarith
  have hlog_2k_pos : 0 < Real.logb 2 (2 * (k : ℝ)) :=
    Real.logb_pos (by norm_num) h2k_gt_one
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlhs_pos : 0 < c * ((k : ℝ) / Real.logb 2 (2 * (k : ℝ))) :=
    mul_pos hc (div_pos hk_pos hlog_2k_pos)
  linarith

end SmallGroupZeroProbe

/-! ### 3. Two-Bit-Probe `O(√|G|)`-Space Scheme at `n = 1` (Theorem 5 Sharpness) -/

section TwoBitProbeSqrtSpace

private noncomputable def gridCoords {G : Type*} [Fintype G] {r : ℕ}
    (hG : Fintype.card G ≤ r ^ 2) (g : G) : Fin r × Fin r :=
  finProdFinEquiv.symm (Fin.cast (sq r) (Fin.castLE hG (Fintype.equivFin G g)))

private lemma injective_gridCoords {G : Type*} [Fintype G] {r : ℕ}
    (hG : Fintype.card G ≤ r ^ 2) :
    Function.Injective (gridCoords hG) := by
  intro u v huv
  apply (Fintype.equivFin G).injective
  apply Fin.castLE_injective hG
  apply (Fin.castOrderIso (sq r)).injective
  exact finProdFinEquiv.symm.injective huv

private noncomputable def uniquePairSum {G : Type*} [Add G]
    (x : ThreeSumInput G 1) : G :=
  Classical.choose (Finset.card_eq_one.mp x.card_fst) +
    Classical.choose (Finset.card_eq_one.mp x.card_snd)

private lemma threeSumIndexing_one_eq_decide_uniquePairSum
    {G : Type*} [Add G] [DecidableEq G] (x : ThreeSumInput G 1) (z : G) :
    threeSumIndexing G 1 x z = decide (uniquePairSum x = z) := by
  have h₁ := Classical.choose_spec (Finset.card_eq_one.mp x.card_fst)
  have h₂ := Classical.choose_spec (Finset.card_eq_one.mp x.card_snd)
  apply Bool.eq_iff_iff.mpr
  rw [threeSumIndexing_eq_true_iff, h₁, h₂, decide_eq_true_iff]
  simp [uniquePairSum]

/-- Explicit `(2 * r, 1, 2)` non-adaptive bit-probe scheme solving `threeSumIndexing G 1` whenever
`|G| ≤ r ^ 2`, storing row and column one-hot indicators of the unique pair sum `a₁ + a₂ ∈ G` in
`2 * r` bits and taking the logical conjunction of `2` non-adaptive bit probes. -/
noncomputable def twoBitProbeSqrtSpaceOneDS (G : Type*) [Add G] [Fintype G]
    {r : ℕ} (hG : Fintype.card G ≤ r ^ 2) :
    NonAdaptiveScheme (ThreeSumInput G 1) G Bool (2 * r) 1 2 :=
  NonAdaptiveScheme.ofTuple
    (fun x c _ ↦
      if c.1 < r then
        decide ((gridCoords hG (uniquePairSum x)).1.1 = c.1)
      else
        decide ((gridCoords hG (uniquePairSum x)).2.1 = c.1 - r))
    (fun z j ↦
      if j.1 = 0 then
        ⟨(gridCoords hG z).1.1, by have := (gridCoords hG z).1.2; omega⟩
      else
        ⟨r + (gridCoords hG z).2.1, by have := (gridCoords hG z).2.2; omega⟩)
    (fun _ ρ ↦ ρ 0 0 && ρ 1 0)

/-- Pointwise answer evaluation of `twoBitProbeSqrtSpaceOneDS`. -/
@[simp, grind =]
theorem twoBitProbeSqrtSpaceOneDS_ans (G : Type*) [Add G] [Fintype G] [DecidableEq G]
    {r : ℕ} (hG : Fintype.card G ≤ r ^ 2) (x : ThreeSumInput G 1) (z : G) :
    (twoBitProbeSqrtSpaceOneDS G hG).ans x z = threeSumIndexing G 1 x z := by
  rw [twoBitProbeSqrtSpaceOneDS, NonAdaptiveScheme.ofTuple_ans]
  have hrow_lt : (gridCoords hG z).1.1 < r := (gridCoords hG z).1.2
  have hcol_not_lt : ¬ (r + (gridCoords hG z).2.1 < r) := by omega
  have hcol_sub : r + (gridCoords hG z).2.1 - r = (gridCoords hG z).2.1 := by omega
  simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, hrow_lt, hcol_not_lt, hcol_sub]
  rw [threeSumIndexing_one_eq_decide_uniquePairSum]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hprod : gridCoords hG (uniquePairSum x) = gridCoords hG z :=
      Prod.ext (Fin.ext h1) (Fin.ext h2)
    exact injective_gridCoords hG hprod
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- `twoBitProbeSqrtSpaceOneDS G hG` solves `threeSumIndexing G 1`. -/
theorem solves_twoBitProbeSqrtSpaceOneDS (G : Type*) [Add G] [Fintype G] [DecidableEq G]
    {r : ℕ} (hG : Fintype.card G ≤ r ^ 2) :
    (twoBitProbeSqrtSpaceOneDS G hG).Solves (threeSumIndexing G 1) := by
  rw [NonAdaptiveScheme.solves_iff]
  exact twoBitProbeSqrtSpaceOneDS_ans G hG

/-- **Sharpness of Set-Size Growth in Theorem 5 (, `intro.tex:78-81`, cf.
`bitprobe.tex:29`)**: without requiring `n` to grow at least logarithmically with `|G|`, at `n = 1`
on `G = ZMod (r ^ 2)`, `S = 2 * r = O(√|G|)` bits suffice in `T = 2` non-adaptive bit probes. -/
theorem not_unrestricted_twoBitProbe_linear_space :
    ¬ (∃ c : ℝ, 0 < c ∧
        ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (n S : ℕ),
          1 ≤ n →
          (∃ D : NonAdaptiveScheme (ThreeSumInput G n) G Bool S 1 2,
            D.Solves (threeSumIndexing G n)) →
          c * (Fintype.card G : ℝ) ≤ (S : ℝ)) := by
  rintro ⟨c, hc, hbound⟩
  let r : ℕ := Nat.ceil (2 / c) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have : NeZero (r ^ 2) := ⟨by positivity⟩
  have hrc : 2 / c < (r : ℝ) := by
    have h1 : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil (2 / c)
    have h2 : (r : ℝ) = (Nat.ceil (2 / c) : ℝ) + 1 := by dsimp [r]; push_cast; rfl
    linarith
  have hcard : Fintype.card (ZMod (r ^ 2)) = r ^ 2 := ZMod.card (r ^ 2)
  have hle := hbound (ZMod (r ^ 2)) 1 (2 * r) le_rfl
    ⟨twoBitProbeSqrtSpaceOneDS (ZMod (r ^ 2)) hcard.le,
      solves_twoBitProbeSqrtSpaceOneDS (ZMod (r ^ 2)) hcard.le⟩
  rw [hcard] at hle
  push_cast at hle
  have hgt : 2 < (r : ℝ) * c := (div_lt_iff₀ hc).mp hrc
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  nlinarith only [hle, hgt, hr_real_pos]

end TwoBitProbeSqrtSpace

end Papers.arxiv_2203_09334
