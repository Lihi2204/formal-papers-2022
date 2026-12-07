module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.AlgorithmConvexity

/-!
# `L1` Endpoint, Uniform `V2` Elimination, and `kStar` Minimizer Bounds

This module completes the classification of the Section 4 objective `algoCost n k` for all
$n \ge 5$: it characterizes the lower locus endpoint `L1 n`, proves
`algoCost n k < ⊤ ↔ inV1Locus n k`, uniformly eliminates the `V2` branch against `v1Cost` for
$k > L_1(n)$ (and at $k = L_1(n)$ when $L_1(n) < \lfloor n / 3 \rfloor$), and defines the smallest
minimizer `kStar n` of `v1Cost n` on `[L1 n, n / 3]` along with its global convexity
consequences.

## Main declarations

- `L1`, `L1_spec`: exact lower endpoint of `inV1Locus n`.
- `algoCost_lt_top_iff`, `algoCost_eq_top_iff`: finiteness classification for all $n \ge 5$.
- `v1Cost_lt_V2_of_gt_L1`, `algoCost_L1_eq_v1Cost_of_lt`: uniform `V2` domination by `v1Cost`.
- `kStar`, `kStar_spec`, `kStar_le_of_mem`, `v1Cost_lt_of_lt_kStar`,
  `v1Cost_strict_mono_above_kStar`: smallest minimizer of `v1Cost n` on `[L1 n, n / 3]`.
- `algoCost_eq_v1Cost_of_le_kStar`, `algoCost_kStar_le`, `algoCost_kStar_lt_of_ne_succ`:
  global optimality of `kStar n` for `algoCost n`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4 (Definition 4.6 and Subsection 4.9, lines 868–908): global branch domination and
    uniqueness of the minimum of `F(k, m)` across $k$ for all $n \ge 5$.

## Formalization Notes

- For $n = 9$ and $n = 12$ (where $L_1(n) = \lfloor n / 3 \rfloor$), `V2` attains a strictly smaller
  distortion than `V1` at the unique admissible count `k = L1 n`; for every $n \ge 5$ with
  $L_1(n) < \lfloor n / 3 \rfloor$ (including all $n \ge 27$), `V1` strictly dominates `V2` at
  $k = L_1(n)$ as well as at every $k > L_1(n)$ against `k - 1`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

private lemma linearRemXY_eq (X Y c : ℝ) :
    linearRemXY X Y c =
      -(8 * X ^ 2 * c - 5 * X ^ 2 - 16 * Y ^ 2 * c + 4 * Y ^ 2 + 72 * c - 27) /
        (96 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)) := rfl

private lemma v1RatXY_eq (X Y : ℝ) :
    v1RatXY X Y =
      (X ^ 4 * Y ^ 2 + 2 * X ^ 4 + 4 * X ^ 2 * Y ^ 4 - 20 * X ^ 2 * Y ^ 2 + 54 * X ^ 2 -
          4 * Y ^ 4 + 27 * Y ^ 2) /
        (96 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 2) := rfl

private lemma v1IrrXY_eq (X Y : ℝ) :
    v1IrrXY X Y =
      X * Y * (X ^ 2 - 2 * Y ^ 2 + 9) /
        (48 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 2) := rfl

private lemma v1Cost_eq (n k : ℕ) :
    v1Cost n k =
      let X : ℝ := 2 * (k : ℝ) + 1
      let Y : ℝ := (n : ℝ) - 2 * (k : ℝ) - 1
      v1RatXY X Y - v1IrrXY X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := rfl

/-! ### `L1`, `V2` Exhaustion, and `algoCost` Classification -/

private def inV1LocusB (n k : ℕ) : Bool :=
  (1 ≤ k) && (k < n / 2) && (3 * k ≤ n) && (2 * (n - 2 * k - 1) ^ 2 < (2 * k + 1) ^ 2)

private lemma inV1LocusB_eq_true_iff (n k : ℕ) : inV1LocusB n k = true ↔ inV1Locus n k := by
  simp only [inV1LocusB, Bool.and_eq_true, decide_eq_true_eq, inV1Locus_def, and_assoc]

/-- Smallest left-interval count `k ≥ 1` in `inV1Locus n` (when `5 ≤ n`). -/
def L1 (n : ℕ) : ℕ :=
  let S := (Finset.Ico 1 (n / 2)).filter fun k ↦ inV1LocusB n k
  if h : S.Nonempty then S.min' h else 0

/-- Exact locus characterization of `L1 n` for all `n ≥ 5`. -/
theorem L1_spec {n : ℕ} (hn : 5 ≤ n) :
    1 ≤ L1 n ∧ L1 n ≤ n / 3 ∧ inV1Locus n (L1 n) ∧
      (∀ k, inV1Locus n k ↔ L1 n ≤ k ∧ k ≤ n / 3) := by
  let S := (Finset.Ico 1 (n / 2)).filter fun k ↦ inV1LocusB n k
  have hdiv3 : inV1Locus n (n / 3) := inV1Locus_div_three hn
  have hS : S.Nonempty := ⟨n / 3, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hdiv3.1, hdiv3.2.1⟩, (inV1LocusB_eq_true_iff n (n / 3)).mpr hdiv3⟩⟩
  have hL1_eq : L1 n = S.min' hS := by simp only [L1, S, hS, ↓reduceDIte]
  have hL1_mem : L1 n ∈ S := hL1_eq ▸ S.min'_mem hS
  have hL1_in : inV1Locus n (L1 n) :=
    (inV1LocusB_eq_true_iff n (L1 n)).mp (Finset.mem_filter.mp hL1_mem).2
  have hL1_le_div3 : L1 n ≤ n / 3 := (Nat.le_div_iff_mul_le (by norm_num)).mpr
    (by linarith [hL1_in.2.2.1])
  refine ⟨hL1_in.1, hL1_le_div3, hL1_in, fun k ↦ ⟨fun hk ↦ ?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩⟩
  · have hk_mem : k ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hk.1, hk.2.1⟩, (inV1LocusB_eq_true_iff n k).mpr hk⟩
    exact ⟨hL1_eq ▸ S.min'_le k hk_mem,
      (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith [hk.2.2.1])⟩
  · exact inV1Locus_interval hL1_in hdiv3 hk1 hk2

private lemma straddleQuad_neg_above_div_three {p D : ℕ} (hp : 1 ≤ p) (hD : 2 ≤ D)
    (hgt : D ≤ p) {c : ℝ} (hc12 : c ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)) :
    straddleQuad p D c ≠ 0 := by
  let X : ℝ := 2 * (p : ℝ) + 1
  let Y : ℝ := (D : ℝ) + 1
  have hX3 : 3 ≤ X := by have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; dsimp only [X]; linarith
  have hY3 : 3 ≤ Y := by have : (2 : ℝ) ≤ D := Nat.cast_le.mpr hD; dsimp only [Y]; linarith
  have hX2Y : 2 * Y - 1 ≤ X := by
    have : 2 * D + 1 ≤ 2 * p + 1 := by omega
    have hr : 2 * (D : ℝ) + 1 ≤ 2 * (p : ℝ) + 1 := by exact_mod_cast this
    dsimp only [X, Y]; linarith
  have hD_pos : (0 : ℝ) < D := by positivity
  let c₀ : ℝ := (2 * (D : ℝ) - 1) / (4 * (D : ℝ))
  have hc₀_le : c₀ ≤ c := by
    have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hD1] at hv12
    dsimp only [c₀]; rw [div_le_iff₀ (by positivity)]; linarith
  have hc₀_lt : c₀ < 1 / 2 := by
    dsimp only [c₀]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let A : ℝ := 8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)
  let B : ℝ := -8 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2)
  let C : ℝ := 2 * X ^ 2 * Y ^ 2 - 9 * X ^ 2
  have hA_pos : 0 < A := by
    have hY2m : 0 < Y ^ 2 - 2 := by nlinarith
    have hX2p : 0 < X ^ 2 := by positivity
    have h1 : 0 < X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by positivity
    have h2 : X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 = X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by ring
    dsimp only [A]; linarith
  have hQ_half : A * (1 / 2) ^ 2 + B * (1 / 2) + C < 0 := by
    have hid : A * (1 / 2) ^ 2 + B * (1 / 2) + C = 2 * Y ^ 2 - X ^ 2 := by
      dsimp only [A, B, C]; ring
    have hsq : (2 * Y - 1) ^ 2 ≤ X ^ 2 := by nlinarith
    rw [hid]
    have h2Y2 : 2 * Y ^ 2 < (2 * Y - 1) ^ 2 := by nlinarith
    linarith
  have hQ_c₀ : A * c₀ ^ 2 + B * c₀ + C < 0 := by
    let u₀ : ℝ := (X - 1) * c₀ / X
    have hX_ne : X ≠ 0 := by linarith
    have hu₀_lt : 2 * u₀ < 1 := by
      have h1 : 2 * (X - 1) * c₀ < X := by nlinarith [hc₀_lt]
      rw [show 2 * u₀ = (2 * (X - 1) * c₀) / X by dsimp only [u₀]; ring, div_lt_iff₀ (by linarith)]
      linarith
    have hc₀_eq : c₀ = (2 * Y - 3) / (4 * (Y - 1)) := by
      dsimp only [c₀, Y]; rw [div_eq_div_iff (by positivity) (by linarith)]; ring
    have hlin : 4 * c₀ - 1 - 2 * u₀ < 0 := by
      dsimp only [u₀]; rw [hc₀_eq]
      have hid : 4 * ((2 * Y - 3) / (4 * (Y - 1))) - 1 -
          2 * ((X - 1) * ((2 * Y - 3) / (4 * (Y - 1))) / X) =
          -(X - 2 * Y + 3) / (2 * X * (Y - 1)) := by
        field_simp [hX_ne, show Y - 1 ≠ 0 by linarith]; ring
      have hY1_pos : 0 < Y - 1 := by linarith
      rw [hid, div_neg_iff]
      right; exact ⟨by linarith, by positivity⟩
    have hid : A * c₀ ^ 2 + B * c₀ + C =
        2 * X ^ 2 * Y ^ 2 * ((1 - 2 * u₀) * (4 * c₀ - 1 - 2 * u₀)) := by
      have hY_ne : Y ≠ 0 := by linarith
      dsimp only [A, B, C, u₀]
      rw [hc₀_eq]; field_simp [hX_ne, show Y - 1 ≠ 0 by linarith, hY_ne]; ring
    rw [hid]
    have hfac : 0 < 2 * X ^ 2 * Y ^ 2 := by positivity
    have hprod : (1 - 2 * u₀) * (4 * c₀ - 1 - 2 * u₀) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hlin
    exact mul_neg_of_pos_of_neg hfac hprod
  have hQ_neg : A * c ^ 2 + B * c + C < 0 := by
    let f : ℝ → ℝ := fun t ↦ A * t ^ 2 + B * t + C
    have hconv : (1 / 2 - c₀) * f c + A * (1 / 2 - c₀) * (c - c₀) * (1 / 2 - c) =
        (1 / 2 - c) * f c₀ + (c - c₀) * f (1 / 2) := by
      dsimp only [f]; ring
    have hnn : 0 ≤ A * (1 / 2 - c₀) * (c - c₀) * (1 / 2 - c) := by
      have h1 : 0 < 1 / 2 - c₀ := sub_pos.mpr hc₀_lt
      have h2 : 0 ≤ c - c₀ := sub_nonneg.mpr hc₀_le
      have h3 : 0 ≤ 1 / 2 - c := sub_nonneg.mpr hc12
      positivity
    have hR : (1 / 2 - c) * f c₀ + (c - c₀) * f (1 / 2) < 0 := by
      rcases eq_or_lt_of_le hc12 with rfl | hlt
      · have hid_r : (1 / 2 - (1 / 2 : ℝ)) * f c₀ + ((1 / 2 : ℝ) - c₀) * f (1 / 2) =
            (1 / 2 - c₀) * f (1 / 2) := by ring
        rw [hid_r]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hc₀_lt) hQ_half
      · have h1 : (1 / 2 - c) * f c₀ < 0 := mul_neg_of_pos_of_neg (by linarith) hQ_c₀
        have h2 : (c - c₀) * f (1 / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hQ_half.le
        linarith
    have hL : (1 / 2 - c₀) * f c < 0 := by linarith
    by_contra hge
    have hfc_nn : 0 ≤ f c := not_lt.mp hge
    have : 0 ≤ (1 / 2 - c₀) * f c := mul_nonneg (by linarith) hfc_nn
    linarith
  intro hq
  have hzero := straddleQuad_XY_eq (p := p) (D := D) c
  rw [hq, mul_zero] at hzero
  have heq : 8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) * c ^ 2 -
      8 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) * c + (2 * X ^ 2 * Y ^ 2 - 9 * X ^ 2) =
      A * c ^ 2 + B * c + C := by
    dsimp only [A, B, C, X, Y]; ring
  have hX_eq : 2 * (p : ℝ) + 1 = X := rfl
  have hY_eq : (D : ℝ) + 1 = Y := rfl
  rw [hX_eq, hY_eq, heq] at hzero
  linarith

private lemma straddleQuad_no_real_root_below_L1 {n k : ℕ} (hk2 : 2 ≤ k) (hk_le : k ≤ n / 3)
    (hnot : ¬ inV1Locus n k) (c : ℝ) :
    straddleQuad (k - 1) (n - 2 * k) c ≠ 0 := by
  have hk3 : 3 * k ≤ n := by omega
  have hkN : k < n / 2 := by omega
  have hsq : (2 * k + 1) ^ 2 ≤ 2 * (n - 2 * k - 1) ^ 2 := by
    by_contra hlt
    exact hnot ⟨by omega, hkN, hk3, not_le.mp hlt⟩
  let X₁ : ℝ := 2 * (k : ℝ) + 1
  let Y₁ : ℝ := ((n - 2 * k - 1 : ℕ) : ℝ)
  have hX₁5 : 5 ≤ X₁ := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk2; dsimp only [X₁]; linarith
  have hsq_r : X₁ ^ 2 ≤ 2 * Y₁ ^ 2 := by
    have h1 : ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((n - 2 * k - 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hsq
    push_cast at h1; exact h1
  have hY₁4 : 4 ≤ Y₁ := by
    have h25 : (25 : ℝ) ≤ 2 * Y₁ ^ 2 := by nlinarith
    have h16 : 4 ≤ n - 2 * k - 1 := by
      by_contra hlt
      have hle3 : n - 2 * k - 1 ≤ 3 := by omega
      have hY3 : Y₁ ≤ 3 := by dsimp only [Y₁]; exact_mod_cast hle3
      nlinarith
    dsimp only [Y₁]; exact_mod_cast h16
  let p : ℕ := k - 1
  let D : ℕ := n - 2 * k
  let X : ℝ := 2 * (p : ℝ) + 1
  let Y : ℝ := (D : ℝ) + 1
  have hX_eq : X = X₁ - 2 := by
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only [X, X₁, p]; linarith
  have hY_eq : Y = Y₁ + 2 := by
    have hD_nat : D = (n - 2 * k - 1) + 1 := by dsimp only [D]; omega
    dsimp only [Y, Y₁]; rw [hD_nat]; push_cast; ring
  have hneg : 9 < 2 * Y ^ 2 - X ^ 2 := by
    have hid : 2 * Y ^ 2 - X ^ 2 - 9 = (2 * Y₁ ^ 2 - X₁ ^ 2) + 8 * Y₁ + 4 * X₁ - 5 := by
      rw [hX_eq, hY_eq]; ring
    linarith
  have hX3 : 3 ≤ X := by linarith
  have hY2 : 2 ≤ Y := by linarith
  let A : ℝ := 8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)
  let B : ℝ := -8 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2)
  let C : ℝ := 2 * X ^ 2 * Y ^ 2 - 9 * X ^ 2
  have hA_pos : 0 < A := by
    have hY2m : 0 < Y ^ 2 - 2 := by nlinarith
    have hX2p : 0 < X ^ 2 := by positivity
    have h1 : 0 < X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by positivity
    have h2 : X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 = X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by ring
    dsimp only [A]; linarith
  have hdisc : B ^ 2 - 4 * A * C < 0 := by
    have hid : B ^ 2 - 4 * A * C = 32 * X ^ 2 * Y ^ 2 * (X ^ 2 - 2 * Y ^ 2 + 9) := by
      dsimp only [A, B, C]; ring
    rw [hid]
    have hpos : 0 < 32 * X ^ 2 * Y ^ 2 := by positivity
    nlinarith
  intro hq
  have hzero := straddleQuad_XY_eq (p := p) (D := D) c
  rw [hq, mul_zero] at hzero
  have hQ0 : A * c ^ 2 + B * c + C = 0 := by
    have hX' : 2 * (p : ℝ) + 1 = X := rfl
    have hY' : (D : ℝ) + 1 = Y := rfl
    rw [hX', hY'] at hzero
    dsimp only [A, B, C]; linarith
  have heq : 4 * A * (A * c ^ 2 + B * c + C) = (2 * A * c + B) ^ 2 - (B ^ 2 - 4 * A * C) := by
    ring
  rw [hQ0, mul_zero] at heq
  nlinarith [sq_nonneg (2 * A * c + B)]

private lemma V2_empty_of_not_inV1Locus {n k : ℕ} (_hn : 5 ≤ n) (hk1 : 1 ≤ k) (hkN : k < n / 2)
    (hnot : ¬ inV1Locus n k) :
    (Even n → V2EvenSet k (n / 2 - k) = ∅) ∧ (¬ Even n → V2OddSet k (n / 2 - k) = ∅) := by
  have hk_or : k = 1 ∨ 2 ≤ k := by omega
  rcases hk_or with rfl | hk2
  · exact ⟨fun _ ↦ V2EvenSet_one_eq_empty _, fun _ ↦ V2OddSet_one_eq_empty _⟩
  · constructor
    · intro hnE
      rw [Set.eq_empty_iff_forall_notMem]
      intro d hd
      obtain ⟨_, c, _, hc12, _, _, hv12, _, _, hq, _⟩ :=
        mem_V2EvenSet_to_straddle hk1 (by omega : 1 ≤ n / 2 - k) hd
      have hD : 2 * (n / 2 - k) = n - 2 * k := by obtain ⟨r, rfl⟩ := hnE; omega
      rw [hD] at hv12 hq
      by_cases hk3 : k ≤ n / 3
      · exact straddleQuad_no_real_root_below_L1 hk2 hk3 hnot c hq
      · exact straddleQuad_neg_above_div_three (p := k - 1) (D := n - 2 * k)
          (by omega) (by omega) (by omega) hc12 hv12 hq
    · intro hnO
      rw [Set.eq_empty_iff_forall_notMem]
      intro d hd
      obtain ⟨_, c, _, hc12, _, _, hv12, _, _, hq, _⟩ :=
        mem_V2OddSet_to_straddle hk1 (by omega : 1 ≤ n / 2 - k) hd
      have hD : 2 * (n / 2 - k) + 1 = n - 2 * k := by
        rcases Nat.even_or_odd n with h | ⟨r, rfl⟩
        · exact absurd h hnO
        · omega
      rw [hD] at hv12 hq
      by_cases hk3 : k ≤ n / 3
      · exact straddleQuad_no_real_root_below_L1 hk2 hk3 hnot c hq
      · exact straddleQuad_neg_above_div_three (p := k - 1) (D := n - 2 * k)
          (by omega) (by omega) (by omega) hc12 hv12 hq

/-- Complete classification of finiteness of `algoCost n k` for all `n ≥ 5`:
`algoCost n k < ⊤ ↔ inV1Locus n k` (equivalently `L1 n ≤ k ∧ k ≤ n / 3`). -/
theorem algoCost_lt_top_iff {n k : ℕ} (hn : 5 ≤ n) :
    algoCost n k < ⊤ ↔ inV1Locus n k := by
  constructor
  · intro hlt
    by_contra hnot
    by_cases hgood : 1 ≤ k ∧ k < n / 2
    · obtain ⟨hk1, hkN⟩ := hgood
      have hV1 := v1_optSetVal_eq_top_of_not_inV1Locus hk1 hkN hnot
      have hV2 := V2_empty_of_not_inV1Locus hn hk1 hkN hnot
      by_cases hnE : Even n
      · rw [algoCost_even hnE hk1 hkN, FEven_def, hV1.1 hnE,
          optSetVal_of_empty (hV2.1 hnE), min_self] at hlt
        exact (lt_irrefl ⊤) hlt
      · rw [algoCost_odd hnE hk1 hkN, FOdd_def, hV1.2 hnE,
          optSetVal_of_empty (hV2.2 hnE), min_self] at hlt
        exact (lt_irrefl ⊤) hlt
    · rw [algoCost_eq_top_of_not_mem hgood] at hlt; exact (lt_irrefl ⊤) hlt
  · intro hin
    exact (algoCost_le_v1Cost hin).trans_lt (WithTop.coe_lt_top _)

/-- Equivalence `algoCost n k = ⊤ ↔ ¬ inV1Locus n k` for all `n ≥ 5`. -/
theorem algoCost_eq_top_iff {n k : ℕ} (hn : 5 ≤ n) :
    algoCost n k = ⊤ ↔ ¬ inV1Locus n k := by
  rw [← algoCost_lt_top_iff hn, lt_top_iff_ne_top, not_not]

/-! ### Uniform `V2` Domination by `v1Cost` -/

private lemma v1Cost_lt_linearRemXY_of_inV1 {X Y c r v1Val : ℝ} (hX : 3 ≤ X) (hY : 2 ≤ Y)
    (hXY : 2 * Y ^ 2 < X ^ 2) (hc_le : c ≤ 1 / 2) (hr_gt : 1 / 2 < r)
    (hv1 : v1Val = linearRemXY X Y r) :
    v1Val < linearRemXY X Y c := by
  rw [hv1]
  have hY2m : 0 < Y ^ 2 - 2 := by nlinarith
  have hX2p : 0 < X ^ 2 := by positivity
  have h1 : 0 < X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by positivity
  have hden : 0 < X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 := by
    have h2 : X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 = X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by ring
    linarith
  have hdiff : linearRemXY X Y c - linearRemXY X Y r =
      (r - c) * (X ^ 2 - 2 * Y ^ 2 + 9) / (12 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)) := by
    rw [linearRemXY_eq, linearRemXY_eq]
    field_simp [hden.ne']; ring
  have hnum : 0 < (r - c) * (X ^ 2 - 2 * Y ^ 2 + 9) := by nlinarith
  have hpos : 0 < linearRemXY X Y c - linearRemXY X Y r := by
    rw [hdiff]; positivity
  linarith

/-- For every `n ≥ 5` and `L1 n < k ≤ n / 3`, `(v1Cost n (k - 1) : WithTop ℝ)` strictly
precedes the `V2(n, k)` branch distortion. -/
theorem v1Cost_lt_V2_of_gt_L1 {n k : ℕ} (hn : 5 ≤ n) (hkL : L1 n < k) (hk3 : k ≤ n / 3) :
    (Even n → (v1Cost n (k - 1) : WithTop ℝ) < optSetVal (V2EvenSet k (n / 2 - k))) ∧
      (¬ Even n → (v1Cost n (k - 1) : WithTop ℝ) < optSetVal (V2OddSet k (n / 2 - k))) := by
  have hk1 : 1 ≤ k := by have := (L1_spec hn).1; omega
  have hk_pred_in : inV1Locus n (k - 1) := (L1_spec hn).2.2.2 (k - 1) |>.mpr ⟨by omega, by omega⟩
  have hp : 1 ≤ k - 1 := hk_pred_in.1
  have hpN : k - 1 < n / 2 := hk_pred_in.2.1
  have hk_div : 3 * k ≤ n := by omega
  let X' : ℝ := 2 * ((k - 1 : ℕ) : ℝ) + 1
  let Y' : ℝ := (n : ℝ) - 2 * ((k - 1 : ℕ) : ℝ) - 1
  have hX3 : 3 ≤ X' := by
    have : (1 : ℝ) ≤ (k - 1 : ℕ) := Nat.one_le_cast.mpr hp; dsimp only [X']; linarith
  have hY_eq : Y' = ((n - 2 * k : ℕ) : ℝ) + 1 := by
    have : n - 2 * (k - 1) - 1 = (n - 2 * k) + 1 := by omega
    have h1 : ((n - 2 * (k - 1) - 1 : ℕ) : ℝ) = ((n - 2 * k : ℕ) : ℝ) + 1 := by exact_mod_cast this
    have h2 : ((n - 2 * (k - 1) - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * ((k - 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    dsimp only [Y']; linarith
  have hY2_r : 2 ≤ Y' := by
    rw [hY_eq]
    have : (1 : ℝ) ≤ (n - 2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - 2 * k)
    linarith
  have hden : 0 < X' ^ 2 * Y' ^ 2 - 2 * X' ^ 2 + Y' ^ 2 := by
    have hY2m : 0 < Y' ^ 2 - 2 := by nlinarith
    have hX2p : 0 < X' ^ 2 := by positivity
    have h1 : 0 < X' ^ 2 * (Y' ^ 2 - 2) + Y' ^ 2 := by positivity
    have h2 : X' ^ 2 * Y' ^ 2 - 2 * X' ^ 2 + Y' ^ 2 = X' ^ 2 * (Y' ^ 2 - 2) + Y' ^ 2 := by ring
    linarith
  have hXY_gt : 2 * Y' ^ 2 < X' ^ 2 := by
    have h1 : ((2 * (n - 2 * (k - 1) - 1) ^ 2 : ℕ) : ℝ) < ((2 * (k - 1) + 1) ^ 2 : ℕ) :=
      Nat.cast_lt.mpr hk_pred_in.2.2.2
    push_cast at h1
    have h2 : ((n - 2 * (k - 1) - 1 : ℕ) : ℝ) = Y' := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
    rwa [h2] at h1
  have hc_gt : 1 / 2 < v1Root n (k - 1) := ((straddleQuad_v1_iff hp hpN).2 hk_pred_in).1
  have hv1_eq : linearRemXY X' Y' (v1Root n (k - 1)) = v1Cost n (k - 1) :=
    linearRemXY_sub_rat_irr hden.ne' rfl
  have hpt : ∀ (D : ℕ) (hD_eq : Y' = (D : ℝ) + 1),
      ∀ c : ℝ, 0 < c → c ≤ 1 / 2 →
      let u := 2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      u ≤ 1 / 2 → 1 / 2 ≤ v → straddleQuad (k - 1) D c = 0 →
      v1Cost n (k - 1) < 2 * straddleHalfCost (k - 1) D u v := by
    intro D hD_eq c hc0 hc12 u v hu12 hv12 hq
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hv34 : v ≤ 3 / 4 := by
      dsimp only [v]; rw [div_le_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ D by positivity]
    have huv : u < v := by
      have huc : u < c := by dsimp only [u]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hcv : c < v := by dsimp only [v]; rw [lt_div_iff₀ (by positivity)]; linarith
      exact huc.trans hcv
    rw [straddleCost_eq_linearRemXY hp hu0 hu12 hv12 hv34 huv hq, ← hD_eq]
    exact v1Cost_lt_linearRemXY_of_inV1 hX3 hY2_r hXY_gt hc12 hc_gt hv1_eq.symm
  constructor
  · intro hnE
    refine lt_optSetVal_V2Even_of_forall_lt hk1 (by omega : 1 ≤ n / 2 - k)
      fun c hc0 hc12 hu12 hv12 hq ↦ ?_
    have hD_eq : 2 * (n / 2 - k) = n - 2 * k := by obtain ⟨r, rfl⟩ := hnE; omega
    have hD_real : Y' = ((2 * (n / 2 - k) : ℕ) : ℝ) + 1 := by rw [hD_eq, ← hY_eq]
    exact hpt (2 * (n / 2 - k)) hD_real c hc0 hc12 hu12 hv12 hq
  · intro hnO
    refine lt_optSetVal_V2Odd_of_forall_lt hk1 (by omega : 1 ≤ n / 2 - k)
      fun c hc0 hc12 hu12 hv12 hq ↦ ?_
    have hD_eq : 2 * (n / 2 - k) + 1 = n - 2 * k := by
      rcases Nat.even_or_odd n with h | ⟨r, rfl⟩
      · exact absurd h hnO
      · omega
    have hD_real : Y' = ((2 * (n / 2 - k) + 1 : ℕ) : ℝ) + 1 := by rw [hD_eq, ← hY_eq]
    exact hpt (2 * (n / 2 - k) + 1) hD_real c hc0 hc12 hu12 hv12 hq

private noncomputable def l1LargeA (t r : ℝ) : ℝ :=
  32 * t ^ 8 + 4480 * t ^ 7 + (273632 - 16 * r) * t ^ 6 + (9520256 - 1568 * r) * t ^ 5 +
    (206281848 - 63128 * r) * t ^ 4 + (2848970656 - 1331200 * r - 32 * r ^ 2) * t ^ 3 +
    (24477544392 - 15415528 * r - 1696 * r ^ 2) * t ^ 2 +
    (119525710064 - 92068944 * r - 29984 * r ^ 2) * t +
    (253737205232 - 217890768 * r - 176800 * r ^ 2)

private noncomputable def l1LargeB (t r : ℝ) : ℝ :=
  -(32 * t ^ 9 + 5152 * t ^ 8 + (369296 - 48 * r) * t ^ 7 +
      (15472120 - 6088 * r) * t ^ 6 + (417640984 - 331600 * r + 24 * r ^ 2) * t ^ 5 +
      (7534077724 - 10055360 * r + 2180 * r ^ 2) * t ^ 4 +
      (90850476396 - 183346092 * r + 79300 * r ^ 2 - 4 * r ^ 3) * t ^ 3 +
      (706299860280 - 2010257516 * r + 1443912 * r ^ 2 - 212 * r ^ 3) * t ^ 2 +
      (3212898715460 - 12272132252 * r + 13159292 * r ^ 2 - 3748 * r ^ 3) * t +
      (6516554335852 - 32178772604 * r + 48019172 * r ^ 2 - 22100 * r ^ 3))

private lemma l1LargeA_pos {t r : ℝ} (ht : 0 ≤ t) (hr0 : 0 ≤ r) (hr9 : r ≤ 9) :
    0 < l1LargeA t r := by
  let L : ℝ := 32 * t ^ 8 + 4480 * t ^ 7 + 273488 * t ^ 6 + 9506144 * t ^ 5 + 205713696 * t ^ 4 +
    2836987264 * t ^ 3 + 24338667264 * t ^ 2 + 118694660864 * t + 251761867520
  let R : ℝ := (9 - r) * (16 * t ^ 6 + 1568 * t ^ 5 + 63128 * t ^ 4 + 1331200 * t ^ 3 +
      15415528 * t ^ 2 + 92068944 * t + 217890768) +
    (81 - r ^ 2) * (32 * t ^ 3 + 1696 * t ^ 2 + 29984 * t + 176800)
  have hdiff : l1LargeA t r = L + R := by
    rw [l1LargeA]; dsimp only [L, R]; ring
  have hL : 0 < L := by dsimp only [L]; positivity
  have hr9_nn : 0 ≤ 9 - r := sub_nonneg.mpr hr9
  have hr81_nn : 0 ≤ 81 - r ^ 2 := by nlinarith only [hr0, hr9]
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  rw [hdiff]
  exact add_pos_of_pos_of_nonneg hL hR

private lemma l1LargeP_pos {t r : ℝ} (ht : 0 ≤ t) (hr0 : 0 ≤ r) (hr9 : r ≤ 9) :
    0 < 7 * (t + 19) * l1LargeA t r + 5 * l1LargeB t r := by
  let L : ℝ := 64 * t ^ 9 + 9856 * t ^ 8 + 664784 * t ^ 7 + 25674248 * t ^ 6 + 621952344 * t ^ 5 +
    9706990712 * t ^ 4 + 95970103144 * t ^ 3 + 560074016888 * t ^ 2 +
    1602833521344 * t + 1142924185536
  let R : ℝ := (81 - r ^ 2) * (120 * t ^ 5 + 11124 * t ^ 4 + 412628 * t ^ 3 + 7655016 * t ^ 2 +
      71021932 * t + 263610260) +
    r * (128 * t ^ 7 + 17336 * t ^ 6 + 1007560 * t ^ 5 + 32562376 * t ^ 4 +
      631772164 * t ^ 3 + 7356539748 * t ^ 2 + 47590256332 * t + 131914390876) +
    r ^ 3 * (20 * t ^ 3 + 1060 * t ^ 2 + 18740 * t + 110500)
  have hPid : 7 * (t + 19) * l1LargeA t r + 5 * l1LargeB t r = L + R := by
    rw [l1LargeA, l1LargeB]; dsimp only [L, R]; ring
  have hr81_nn : 0 ≤ 81 - r ^ 2 := by nlinarith only [hr0, hr9]
  have hL : 0 < L := by dsimp only [L]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  rw [hPid]
  exact add_pos_of_pos_of_nonneg hL hR

private lemma algoCost_L1_large_num_id {X Y r t : ℝ}
    (hY : Y = t + 19) (hX2 : X ^ 2 = 2 * Y ^ 2 - r) :
    (X ^ 2 + 4 * Y ^ 2 - 9) * ((X + 2) ^ 2 * (Y - 2) ^ 2 - 2 * (X + 2) ^ 2 + (Y - 2) ^ 2) ^ 2 -
      ((X + 2) ^ 4 * (Y - 2) ^ 2 + 2 * (X + 2) ^ 4 + 4 * (X + 2) ^ 2 * (Y - 2) ^ 4 -
        20 * (X + 2) ^ 2 * (Y - 2) ^ 2 + 54 * (X + 2) ^ 2 - 4 * (Y - 2) ^ 4 +
        27 * (Y - 2) ^ 2) * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) =
      l1LargeA t r * X + l1LargeB t r := by
  let Q : ℝ :=
    X ^ 4 * (-4 * t ^ 3 - 212 * t ^ 2 - 3748 * t - 22100) +
      X ^ 3 * (-32 * t ^ 3 - 1696 * t ^ 2 - 29984 * t - 176800) +
      X ^ 2 * (r * (4 * t ^ 3 + 212 * t ^ 2 + 3748 * t + 22100) - 8 * t ^ 5 - 724 * t ^ 4 -
        26308 * t ^ 3 - 479688 * t ^ 2 - 4387980 * t - 16106772) +
      X * (r * (32 * t ^ 3 + 1696 * t ^ 2 + 29984 * t + 176800) + 16 * t ^ 6 + 1632 * t ^ 5 +
        68952 * t ^ 4 + 1543168 * t ^ 3 + 19272424 * t ^ 2 + 127154192 * t + 345540368) +
      r ^ 2 * (-4 * t ^ 3 - 212 * t ^ 2 - 3748 * t - 22100) +
      r * (16 * t ^ 5 + 1452 * t ^ 4 + 52804 * t ^ 3 + 961800 * t ^ 2 + 8773636 * t + 32062972) -
      16 * t ^ 7 - 1968 * t ^ 6 - 104088 * t ^ 5 - 3070312 * t ^ 4 - 54577532 * t ^ 3 -
      584915636 * t ^ 2 - 3500781188 * t - 9029306820
  have hid :
      (X ^ 2 + 4 * Y ^ 2 - 9) *
          ((X + 2) ^ 2 * (Y - 2) ^ 2 - 2 * (X + 2) ^ 2 + (Y - 2) ^ 2) ^ 2 -
        ((X + 2) ^ 4 * (Y - 2) ^ 2 + 2 * (X + 2) ^ 4 + 4 * (X + 2) ^ 2 * (Y - 2) ^ 4 -
          20 * (X + 2) ^ 2 * (Y - 2) ^ 2 + 54 * (X + 2) ^ 2 - 4 * (Y - 2) ^ 4 +
          27 * (Y - 2) ^ 2) * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) =
      (l1LargeA t r * X + l1LargeB t r) + Q * (X ^ 2 - (2 * Y ^ 2 - r)) := by
    subst hY
    rw [l1LargeA, l1LargeB]
    dsimp only [Q]
    ring
  rw [hid, hX2, sub_self, mul_zero, add_zero]

private lemma algoCost_L1_large_aux {X Y r : ℝ} (hY : 19 ≤ Y) (hr0 : 0 ≤ r) (hr9 : r ≤ 9)
    (hX_pos : 0 < X) (hX2 : X ^ 2 = 2 * Y ^ 2 - r) :
    v1RatXY (X + 2) (Y - 2) <
      (X ^ 2 + 4 * Y ^ 2 - 9) / (96 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)) := by
  have hY2 : 2 ≤ Y - 2 := by linarith only [hY]
  have hX_lb : 3 ≤ X := by nlinarith only [hY, hr9, hX_pos, hX2]
  have hden1 : 0 < (X + 2) ^ 2 * (Y - 2) ^ 2 - 2 * (X + 2) ^ 2 + (Y - 2) ^ 2 := by
    have hYm : 0 < (Y - 2) ^ 2 - 2 := by nlinarith only [hY2]
    have hXp : 0 < (X + 2) ^ 2 := by positivity
    have hY2p : 0 < (Y - 2) ^ 2 := by positivity
    have h1 : 0 < (X + 2) ^ 2 * ((Y - 2) ^ 2 - 2) + (Y - 2) ^ 2 := by positivity
    have h2 : (X + 2) ^ 2 * (Y - 2) ^ 2 - 2 * (X + 2) ^ 2 + (Y - 2) ^ 2 =
        (X + 2) ^ 2 * ((Y - 2) ^ 2 - 2) + (Y - 2) ^ 2 := by ring
    linarith only [h1, h2]
  have hden0 : 0 < X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 := by
    have hYm : 0 < Y ^ 2 - 2 := by nlinarith only [hY]
    have hXp : 0 < X ^ 2 := by positivity
    have h1 : 0 < X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by positivity
    have h2 : X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 = X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by ring
    linarith only [h1, h2]
  have h5X : 7 * Y < 5 * X := by
    have hsq : (7 * Y) ^ 2 < (5 * X) ^ 2 := by nlinarith only [hY, hr9, hX2]
    nlinarith only [hsq, hY, hX_pos]
  let t : ℝ := Y - 19
  have ht : 0 ≤ t := by dsimp only [t]; linarith only [hY]
  have hA_pos : 0 < l1LargeA t r := l1LargeA_pos ht hr0 hr9
  have hP_pos : 0 < 7 * Y * l1LargeA t r + 5 * l1LargeB t r := by
    rw [show Y = t + 19 by dsimp only [t]; ring]
    exact l1LargeP_pos ht hr0 hr9
  have h5AB : 0 < 5 * (l1LargeA t r * X + l1LargeB t r) := by
    have hid : 5 * (l1LargeA t r * X + l1LargeB t r) =
        l1LargeA t r * (5 * X - 7 * Y) + (7 * Y * l1LargeA t r + 5 * l1LargeB t r) := by ring
    rw [hid]
    have h1 : 0 < l1LargeA t r * (5 * X - 7 * Y) := mul_pos hA_pos (sub_pos.mpr h5X)
    exact add_pos h1 hP_pos
  have hAB : 0 < l1LargeA t r * X + l1LargeB t r := by linarith only [h5AB]
  have hnum_eq := algoCost_L1_large_num_id (show Y = t + 19 by dsimp only [t]; ring) hX2
  have hnum_pos :
      0 < (X ^ 2 + 4 * Y ^ 2 - 9) *
          ((X + 2) ^ 2 * (Y - 2) ^ 2 - 2 * (X + 2) ^ 2 + (Y - 2) ^ 2) ^ 2 -
        ((X + 2) ^ 4 * (Y - 2) ^ 2 + 2 * (X + 2) ^ 4 + 4 * (X + 2) ^ 2 * (Y - 2) ^ 4 -
          20 * (X + 2) ^ 2 * (Y - 2) ^ 2 + 54 * (X + 2) ^ 2 - 4 * (Y - 2) ^ 4 +
          27 * (Y - 2) ^ 2) * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) := by
    rw [hnum_eq]; exact hAB
  rw [v1RatXY_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h96 :
      ((X ^ 2 + 4 * Y ^ 2 - 9) *
          (96 * ((X + 2) ^ 2 * (Y - 2) ^ 2 - 2 * (X + 2) ^ 2 + (Y - 2) ^ 2) ^ 2) -
        ((X + 2) ^ 4 * (Y - 2) ^ 2 + 2 * (X + 2) ^ 4 + 4 * (X + 2) ^ 2 * (Y - 2) ^ 4 -
          20 * (X + 2) ^ 2 * (Y - 2) ^ 2 + 54 * (X + 2) ^ 2 - 4 * (Y - 2) ^ 4 +
          27 * (Y - 2) ^ 2) * (96 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2))) =
      96 * ((X ^ 2 + 4 * Y ^ 2 - 9) *
          ((X + 2) ^ 2 * (Y - 2) ^ 2 - 2 * (X + 2) ^ 2 + (Y - 2) ^ 2) ^ 2 -
        ((X + 2) ^ 4 * (Y - 2) ^ 2 + 2 * (X + 2) ^ 4 + 4 * (X + 2) ^ 2 * (Y - 2) ^ 4 -
          20 * (X + 2) ^ 2 * (Y - 2) ^ 2 + 54 * (X + 2) ^ 2 - 4 * (Y - 2) ^ 4 +
          27 * (Y - 2) ^ 2) * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)) := by
    ring
  linarith only [hnum_pos, h96]

private lemma small_L1_unique_36 :
    ∀ n ∈ Finset.range 50, ∀ k ∈ Finset.range 16,
      2 ≤ k → 3 * (k + 1) ≤ n → n - 2 * k + 1 < 19 →
        (2 * (k - 1) + 1) ^ 2 ≤ 2 * (n - 2 * k + 1) ^ 2 →
        2 * (n - 2 * k + 1) ^ 2 ≤ (2 * (k - 1) + 1) ^ 2 + 9 →
        2 * (n - 2 * k - 1) ^ 2 < (2 * k + 1) ^ 2 → n = 36 ∧ k = 11 := by
  decide

private lemma disc_nonneg_imp_r_le_nine {X Y c : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hQ : 8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) * c ^ 2 -
        8 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) * c + (2 * X ^ 2 * Y ^ 2 - 9 * X ^ 2) = 0) :
    2 * Y ^ 2 - X ^ 2 ≤ 9 := by
  let A : ℝ := 8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)
  let B : ℝ := -8 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2)
  let C : ℝ := 2 * X ^ 2 * Y ^ 2 - 9 * X ^ 2
  have hQ0 : A * c ^ 2 + B * c + C = 0 := by dsimp only [A, B, C]; linarith
  have hsq : (2 * A * c + B) ^ 2 = B ^ 2 - 4 * A * C := by linear_combination 4 * A * hQ0
  have hdisc : B ^ 2 - 4 * A * C = 32 * X ^ 2 * Y ^ 2 * (X ^ 2 - 2 * Y ^ 2 + 9) := by
    dsimp only [A, B, C]; ring
  have hnn : 0 ≤ 32 * X ^ 2 * Y ^ 2 * (X ^ 2 - 2 * Y ^ 2 + 9) := by
    rw [← hdisc, ← hsq]; exact sq_nonneg _
  have hpos : 0 < 32 * X ^ 2 * Y ^ 2 := by positivity
  by_contra hbad
  have hlt : X ^ 2 - 2 * Y ^ 2 + 9 < 0 := by linarith
  have hneg : 32 * X ^ 2 * Y ^ 2 * (X ^ 2 - 2 * Y ^ 2 + 9) < 0 := mul_neg_of_pos_of_neg hpos hlt
  linarith

/-- For every `n ≥ 5` with `L1 n < n / 3`, `algoCost n (L1 n) = (v1Cost n (L1 n) : WithTop ℝ)`. -/
theorem algoCost_L1_eq_v1Cost_of_lt {n : ℕ} (hn : 5 ≤ n) (hlt : L1 n < n / 3) :
    algoCost n (L1 n) = (v1Cost n (L1 n) : WithTop ℝ) := by
  set k := L1 n
  have hspec := L1_spec hn
  have hk1 : 1 ≤ k := hspec.1
  have hk_in : inV1Locus n k := hspec.2.2.1
  have hkN : k < n / 2 := hk_in.2.1
  suffices hV2 : (Even n → (v1Cost n k : WithTop ℝ) < optSetVal (V2EvenSet k (n / 2 - k))) ∧
      (¬ Even n → (v1Cost n k : WithTop ℝ) < optSetVal (V2OddSet k (n / 2 - k))) by
    by_cases hnE : Even n
    · have hlt2 := hV2.1 hnE
      rw [algoCost_even hnE hk1 hkN, FEven_def, V1EvenSet_eq_singleton_of_inV1Locus hnE hk_in,
        optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton, min_eq_left hlt2.le]
    · have hlt2 := hV2.2 hnE
      rw [algoCost_odd hnE hk1 hkN, FOdd_def, V1OddSet_eq_singleton_of_inV1Locus hnE hk_in,
        optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton, min_eq_left hlt2.le]
  by_cases hk_eq1 : k = 1
  · rw [hk_eq1]
    exact ⟨fun _ ↦ by
        rw [V2EvenSet_one_eq_empty, optSetVal_of_empty rfl]; exact WithTop.coe_lt_top _,
      fun _ ↦ by
        rw [V2OddSet_one_eq_empty, optSetVal_of_empty rfl]; exact WithTop.coe_lt_top _⟩
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 * (k + 1) ≤ n := by omega
  have hnot_pred : ¬ inV1Locus n (k - 1) := by
    intro h
    have := (hspec.2.2.2 (k - 1)).mp h
    omega
  have hr_nat0 : (2 * (k - 1) + 1) ^ 2 ≤ 2 * (n - 2 * k + 1) ^ 2 := by
    by_contra hbad
    exact hnot_pred ⟨by omega, by omega, by omega, by
      have : n - 2 * (k - 1) - 1 = n - 2 * k + 1 := by omega
      rw [this]; exact not_le.mp hbad⟩
  let X' : ℝ := 2 * ((k - 1 : ℕ) : ℝ) + 1
  let Y' : ℝ := (n : ℝ) - 2 * ((k - 1 : ℕ) : ℝ) - 1
  have hX'Yn : X' = ((2 * (k - 1) + 1 : ℕ) : ℝ) ∧ Y' = ((n - 2 * k + 1 : ℕ) : ℝ) := by
    refine ⟨by push_cast; rfl, ?_⟩
    have : n - 2 * k + 1 = n - 2 * (k - 1) - 1 := by omega
    have h1 : ((n - 2 * k + 1 : ℕ) : ℝ) = ((n - 2 * (k - 1) - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [h1, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hX3 : 3 ≤ X' := by
    have : (1 : ℝ) ≤ (k - 1 : ℕ) := Nat.one_le_cast.mpr (by omega)
    dsimp only [X']; linarith
  have hY6 : 6 ≤ Y' := by
    rw [hX'Yn.2]; exact_mod_cast (by omega : 6 ≤ n - 2 * k + 1)
  have hden' : 0 < X' ^ 2 * Y' ^ 2 - 2 * X' ^ 2 + Y' ^ 2 := by
    have hY2m : 0 < Y' ^ 2 - 2 := by nlinarith
    have hX2p : 0 < X' ^ 2 := by positivity
    have h1 : 0 < X' ^ 2 * (Y' ^ 2 - 2) + Y' ^ 2 := by positivity
    have h2 : X' ^ 2 * Y' ^ 2 - 2 * X' ^ 2 + Y' ^ 2 = X' ^ 2 * (Y' ^ 2 - 2) + Y' ^ 2 := by ring
    linarith
  have hr0 : 0 ≤ 2 * Y' ^ 2 - X' ^ 2 := by
    have h1 : ((2 * (k - 1) + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((n - 2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hr_nat0
    rw [← hX'Yn.1, ← hX'Yn.2] at h1; linarith
  have hpt : ∀ (D : ℕ) (hD_eq : Y' = (D : ℝ) + 1),
      ∀ c : ℝ, 0 < c → c ≤ 1 / 2 →
      let u := 2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      u ≤ 1 / 2 → 1 / 2 ≤ v → straddleQuad (k - 1) D c = 0 →
      v1Cost n k < 2 * straddleHalfCost (k - 1) D u v := by
    intro D hD_eq c hc0 hc12 u v hu12 hv12 hq
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hv34 : v ≤ 3 / 4 := by
      dsimp only [v]; rw [div_le_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ D by positivity]
    have huv : u < v := by
      have huc : u < c := by dsimp only [u]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hcv : c < v := by dsimp only [v]; rw [lt_div_iff₀ (by positivity)]; linarith
      exact huc.trans hcv
    rw [straddleCost_eq_linearRemXY (by omega) hu0 hu12 hv12 hv34 huv hq, ← hD_eq]
    have hr9 : 2 * Y' ^ 2 - X' ^ 2 ≤ 9 := by
      have hzero := straddleQuad_XY_eq (p := k - 1) (D := D) c
      rw [hq, mul_zero, ← hD_eq] at hzero
      have hX_eq : 2 * ((k - 1 : ℕ) : ℝ) + 1 = X' := rfl
      rw [hX_eq] at hzero
      exact disc_nonneg_imp_r_le_nine (by linarith) (by linarith) hzero.symm
    have hlrh_le : linearRemXY X' Y' (1 / 2) ≤ linearRemXY X' Y' c := by
      have hid : linearRemXY X' Y' c - linearRemXY X' Y' (1 / 2) =
          (1 / 2 - c) * (9 - (2 * Y' ^ 2 - X' ^ 2)) /
            (12 * (X' ^ 2 * Y' ^ 2 - 2 * X' ^ 2 + Y' ^ 2)) := by
        rw [linearRemXY_eq, linearRemXY_eq]; field_simp [hden'.ne']; ring
      have h1 : 0 ≤ 1 / 2 - c := sub_nonneg.mpr hc12
      have h2 : 0 ≤ 9 - (2 * Y' ^ 2 - X' ^ 2) := sub_nonneg.mpr hr9
      have hpos : 0 ≤ linearRemXY X' Y' c - linearRemXY X' Y' (1 / 2) := by
        rw [hid]; positivity
      linarith
    have hlrh_eq : linearRemXY X' Y' (1 / 2) =
        (X' ^ 2 + 4 * Y' ^ 2 - 9) / (96 * (X' ^ 2 * Y' ^ 2 - 2 * X' ^ 2 + Y' ^ 2)) := by
      rw [linearRemXY_eq]; ring
    have hv1_lt : v1Cost n k < linearRemXY X' Y' (1 / 2) := by
      rw [hlrh_eq]
      by_cases hY19 : n - 2 * k + 1 < 19
      · have hr_nat9 : 2 * (n - 2 * k + 1) ^ 2 ≤ (2 * (k - 1) + 1) ^ 2 + 9 := by
          have h1 : (2 * ((n - 2 * k + 1 : ℕ) : ℝ) ^ 2) ≤
              ((2 * (k - 1) + 1 : ℕ) : ℝ) ^ 2 + 9 := by
            rw [← hX'Yn.2, ← hX'Yn.1]; linarith
          exact_mod_cast h1
        have hk16 : k < 16 := by
          by_contra hge
          have h16 : 16 ≤ k := by omega
          have h2 : (2 * 15 + 1) ^ 2 ≤ (2 * (k - 1) + 1) ^ 2 := by gcongr; omega
          have h3 : 2 * (n - 2 * k + 1) ^ 2 ≤ 2 * 18 ^ 2 := by gcongr; omega
          omega
        have hn50 : n < 50 := by omega
        obtain ⟨hn36, hk11⟩ := small_L1_unique_36 n (Finset.mem_range.mpr hn50) k
          (Finset.mem_range.mpr hk16) hk2 hk3 hY19 hr_nat0 hr_nat9 hk_in.2.2.2
        have hX_val : X' = 21 := by dsimp only [X']; rw [hk11]; norm_num
        have hY_val : Y' = 15 := by dsimp only [Y']; rw [hn36, hk11]; norm_num
        have h400 : Real.sqrt (2 * ((2 * (11 : ℝ) + 1) ^ 2 -
            2 * ((36 : ℝ) - 2 * 11 - 1) ^ 2 + 9)) = 20 := by
          rw [show (2 : ℝ) * ((2 * (11 : ℝ) + 1) ^ 2 -
            2 * ((36 : ℝ) - 2 * 11 - 1) ^ 2 + 9) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hv36 : v1Cost n k = v1Cost 36 11 := by rw [hn36, hk11]
        rw [hv36, v1Cost_eq]
        push_cast
        rw [h400, hX_val, hY_val, v1RatXY_eq, v1IrrXY_eq]
        norm_num
      · have hY19_r : 19 ≤ Y' := by
          rw [hX'Yn.2]; exact_mod_cast (by omega : 19 ≤ n - 2 * k + 1)
        have hX1_eq : 2 * (k : ℝ) + 1 = X' + 2 := by
          have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          dsimp only [X']; linarith
        have hY1_eq : (n : ℝ) - 2 * (k : ℝ) - 1 = Y' - 2 := by
          have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          dsimp only [Y']; linarith
        have hXY1 : 2 * (Y' - 2) ^ 2 < (X' + 2) ^ 2 := by
          have h1 : ((2 * (n - 2 * k - 1) ^ 2 : ℕ) : ℝ) < ((2 * k + 1) ^ 2 : ℕ) :=
            Nat.cast_lt.mpr hk_in.2.2.2
          push_cast at h1
          have hsub : ((n - 2 * k - 1 : ℕ) : ℝ) = Y' - 2 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
          rwa [hsub, hX1_eq] at h1
        have hirr_pos : 0 < v1IrrXY (X' + 2) (Y' - 2) *
            Real.sqrt (2 * ((X' + 2) ^ 2 - 2 * (Y' - 2) ^ 2 + 9)) := by
          have hX2p : 0 < X' + 2 := by linarith
          have hY2p : 0 < Y' - 2 := by linarith
          have hYm : 0 < (Y' - 2) ^ 2 - 2 := by nlinarith
          have hXp : 0 < (X' + 2) ^ 2 := by positivity
          have h1 : 0 < (X' + 2) ^ 2 * ((Y' - 2) ^ 2 - 2) + (Y' - 2) ^ 2 := by positivity
          have hden1 : 0 < (X' + 2) ^ 2 * (Y' - 2) ^ 2 - 2 * (X' + 2) ^ 2 + (Y' - 2) ^ 2 := by
            have h2 : (X' + 2) ^ 2 * (Y' - 2) ^ 2 - 2 * (X' + 2) ^ 2 + (Y' - 2) ^ 2 =
                (X' + 2) ^ 2 * ((Y' - 2) ^ 2 - 2) + (Y' - 2) ^ 2 := by ring
            linarith
          have hrad : 0 < 2 * ((X' + 2) ^ 2 - 2 * (Y' - 2) ^ 2 + 9) := by linarith
          have hquad : 0 < (X' + 2) ^ 2 - 2 * (Y' - 2) ^ 2 + 9 := by linarith
          have hi : 0 < v1IrrXY (X' + 2) (Y' - 2) := by rw [v1IrrXY_eq]; positivity
          exact mul_pos hi (Real.sqrt_pos.mpr hrad)
        have hv1_rat : v1Cost n k < v1RatXY (X' + 2) (Y' - 2) := by
          have heq : v1Cost n k = v1RatXY (X' + 2) (Y' - 2) -
              v1IrrXY (X' + 2) (Y' - 2) *
                Real.sqrt (2 * ((X' + 2) ^ 2 - 2 * (Y' - 2) ^ 2 + 9)) := by
            rw [v1Cost_eq, hX1_eq, hY1_eq]
          linarith only [heq, hirr_pos]
        exact hv1_rat.trans (algoCost_L1_large_aux hY19_r hr0 hr9 (by linarith) (by ring))
    exact hv1_lt.trans_le hlrh_le
  constructor
  · intro hnE
    refine lt_optSetVal_V2Even_of_forall_lt hk1 (by omega : 1 ≤ n / 2 - k)
      fun c hc0 hc12 hu12 hv12 hq ↦ ?_
    have hD_eq : 2 * (n / 2 - k) = n - 2 * k := by obtain ⟨r, rfl⟩ := hnE; omega
    have hD_real : Y' = ((2 * (n / 2 - k) : ℕ) : ℝ) + 1 := by
      rw [hX'Yn.2, hD_eq]; push_cast; ring
    exact hpt (2 * (n / 2 - k)) hD_real c hc0 hc12 hu12 hv12 hq
  · intro hnO
    refine lt_optSetVal_V2Odd_of_forall_lt hk1 (by omega : 1 ≤ n / 2 - k)
      fun c hc0 hc12 hu12 hv12 hq ↦ ?_
    have hD_eq : 2 * (n / 2 - k) + 1 = n - 2 * k := by
      rcases Nat.even_or_odd n with h | ⟨r, rfl⟩
      · exact absurd h hnO
      · omega
    have hD_real : Y' = ((2 * (n / 2 - k) + 1 : ℕ) : ℝ) + 1 := by
      rw [hX'Yn.2, hD_eq]; push_cast; ring
    exact hpt (2 * (n / 2 - k) + 1) hD_real c hc0 hc12 hu12 hv12 hq

/-! ### `kStar` Minimizer, Convex Monotonicity, and Global `algoCost` Optimality -/

/-- Smallest left-interval count in `inV1Locus n` minimizing `v1Cost n`. -/
noncomputable def kStar (n : ℕ) : ℕ :=
  let I := Finset.Icc (L1 n) (n / 3)
  let S := I.filter fun k ↦ ∀ j ∈ I, v1Cost n k ≤ v1Cost n j
  if h : S.Nonempty then S.min' h else 0

/-- Basic specification of `kStar n` for all `n ≥ 5`. -/
theorem kStar_spec {n : ℕ} (hn : 5 ≤ n) :
    L1 n ≤ kStar n ∧ kStar n ≤ n / 3 ∧ inV1Locus n (kStar n) ∧
      (∀ k, inV1Locus n k → v1Cost n (kStar n) ≤ v1Cost n k) ∧
      (L1 n < kStar n → v1Cost n (kStar n) < v1Cost n (kStar n - 1)) := by
  have hspec := L1_spec hn
  let I := Finset.Icc (L1 n) (n / 3)
  let S := I.filter fun k ↦ ∀ j ∈ I, v1Cost n k ≤ v1Cost n j
  have hI_ne : I.Nonempty := ⟨n / 3, Finset.mem_Icc.mpr ⟨hspec.2.1, le_rfl⟩⟩
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := I.exists_min_image (v1Cost n) hI_ne
  have hS_ne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀_mem, hk₀_min⟩⟩
  have hkS_eq : kStar n = S.min' hS_ne := by simp only [kStar, I, S, hS_ne, ↓reduceDIte]
  have hkS_mem : kStar n ∈ S := hkS_eq ▸ S.min'_mem hS_ne
  have hkS_I : kStar n ∈ I := (Finset.mem_filter.mp hkS_mem).1
  have hkS_min : ∀ j ∈ I, v1Cost n (kStar n) ≤ v1Cost n j := (Finset.mem_filter.mp hkS_mem).2
  have hkS_lo : L1 n ≤ kStar n := (Finset.mem_Icc.mp hkS_I).1
  have hkS_hi : kStar n ≤ n / 3 := (Finset.mem_Icc.mp hkS_I).2
  refine ⟨hkS_lo, hkS_hi, (hspec.2.2.2 _).mpr ⟨hkS_lo, hkS_hi⟩, fun k hk ↦ ?_, fun hlt ↦ ?_⟩
  · exact hkS_min k (Finset.mem_Icc.mpr ((hspec.2.2.2 k).mp hk))
  · have hpred_I : kStar n - 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hlt_min : ¬ kStar n - 1 ∈ S := fun h ↦ by
      have hle := S.min'_le (kStar n - 1) h
      rw [← hkS_eq] at hle
      omega
    have hnot_all : ¬ ∀ j ∈ I, v1Cost n (kStar n - 1) ≤ v1Cost n j := fun h ↦
      hlt_min (Finset.mem_filter.mpr ⟨hpred_I, h⟩)
    push Not at hnot_all
    obtain ⟨j, hj, hjlt⟩ := hnot_all
    exact (hkS_min j hj).trans_lt hjlt

/-- On `inV1Locus n`, `v1Cost n` strictly decreases for all `j < kStar n`. -/
theorem v1Cost_strict_dec_below_kStar {n : ℕ} (hn : 5 ≤ n) :
    ∀ j, L1 n ≤ j → j < kStar n → v1Cost n (j + 1) < v1Cost n j := by
  have hkS := kStar_spec hn
  have hspec := L1_spec hn
  intro j hj1 hj2
  have hstep : ∀ d, d ≤ kStar n - 1 - L1 n →
      v1Cost n (kStar n - d) < v1Cost n (kStar n - d - 1) := by
    intro d hd
    induction d with
    | zero =>
      have hlt : L1 n < kStar n := by omega
      simpa using hkS.2.2.2.2 hlt
    | succ d ih =>
      have ih' := ih (by omega)
      have hin0 : inV1Locus n (kStar n - (d + 1) - 1) :=
        (hspec.2.2.2 _).mpr ⟨by omega, by omega⟩
      have hin2 : inV1Locus n (kStar n - (d + 1) - 1 + 2) :=
        (hspec.2.2.2 _).mpr ⟨by omega, by omega⟩
      have hconv := v1Cost_strict_midpoint_convex hin0 hin2
      have hmid : kStar n - (d + 1) - 1 + 1 = kStar n - (d + 1) := by omega
      have htop : kStar n - (d + 1) - 1 + 2 = kStar n - d := by omega
      rw [hmid, htop] at hconv
      have heq : kStar n - d - 1 = kStar n - (d + 1) := by omega
      rw [heq] at ih'
      linarith
  have hd : kStar n - (j + 1) ≤ kStar n - 1 - L1 n := by omega
  have h := hstep (kStar n - (j + 1)) hd
  rwa [show kStar n - (kStar n - (j + 1)) = j + 1 by omega,
    show j + 1 - 1 = j by omega] at h

/-- On `inV1Locus n`, `v1Cost n` strictly increases for all `j > kStar n`. -/
theorem v1Cost_strict_inc_above_kStar {n : ℕ} (hn : 5 ≤ n) :
    ∀ j, kStar n < j → j < n / 3 → v1Cost n j < v1Cost n (j + 1) := by
  have hkS := kStar_spec hn
  have hspec := L1_spec hn
  intro j hj1 hj2
  have hstep : ∀ d, kStar n + 1 + d < n / 3 →
      v1Cost n (kStar n + 1 + d) < v1Cost n (kStar n + 1 + d + 1) := by
    intro d hd
    induction d with
    | zero =>
      have hin0 : inV1Locus n (kStar n) := hkS.2.2.1
      have hin2 : inV1Locus n (kStar n + 2) := (hspec.2.2.2 _).mpr ⟨by omega, by omega⟩
      have hconv := v1Cost_strict_midpoint_convex hin0 hin2
      have hle : v1Cost n (kStar n) ≤ v1Cost n (kStar n + 1) :=
        hkS.2.2.2.1 _ ((hspec.2.2.2 _).mpr ⟨by omega, by omega⟩)
      linarith
    | succ d ih =>
      have ih' := ih (by omega)
      have hin0 : inV1Locus n (kStar n + 1 + d) := (hspec.2.2.2 _).mpr ⟨by omega, by omega⟩
      have hin2 : inV1Locus n (kStar n + 1 + d + 2) := (hspec.2.2.2 _).mpr ⟨by omega, by omega⟩
      have hconv := v1Cost_strict_midpoint_convex hin0 hin2
      have hs1 : kStar n + 1 + (d + 1) = kStar n + 1 + d + 1 := by omega
      have hs2 : kStar n + 1 + (d + 1) + 1 = kStar n + 1 + d + 2 := by omega
      rw [hs2, hs1]
      linarith only [ih', hconv]
  have := hstep (j - (kStar n + 1)) (by omega)
  rwa [show kStar n + 1 + (j - (kStar n + 1)) = j by omega] at this

/-- If `L1 n < n / 3`, then `algoCost n j = v1Cost n j` for every `L1 n ≤ j ≤ kStar n`. -/
theorem algoCost_eq_v1Cost_of_le_kStar {n j : ℕ} (hn : 5 ≤ n) (hlt : L1 n < n / 3)
    (hj1 : L1 n ≤ j) (hj2 : j ≤ kStar n) :
    algoCost n j = (v1Cost n j : WithTop ℝ) := by
  rcases eq_or_lt_of_le hj1 with rfl | hjL
  · exact algoCost_L1_eq_v1Cost_of_lt hn hlt
  · have hspec := L1_spec hn
    have hkS := kStar_spec hn
    have hin : inV1Locus n j := (hspec.2.2.2 j).mpr ⟨hj1, hj2.trans hkS.2.1⟩
    have hV2 := v1Cost_lt_V2_of_gt_L1 hn hjL (hj2.trans hkS.2.1)
    have hdec : v1Cost n j < v1Cost n (j - 1) := by
      have h := v1Cost_strict_dec_below_kStar hn (j - 1) (by omega) (by omega)
      rwa [show j - 1 + 1 = j by omega] at h
    have hlt_V2_even : Even n → (v1Cost n j : WithTop ℝ) < optSetVal (V2EvenSet j (n / 2 - j)) :=
      fun hnE ↦ (WithTop.coe_lt_coe.mpr hdec).trans (hV2.1 hnE)
    have hlt_V2_odd : ¬ Even n → (v1Cost n j : WithTop ℝ) < optSetVal (V2OddSet j (n / 2 - j)) :=
      fun hnO ↦ (WithTop.coe_lt_coe.mpr hdec).trans (hV2.2 hnO)
    by_cases hnE : Even n
    · rw [algoCost_even hnE hin.1 hin.2.1, FEven_def,
        V1EvenSet_eq_singleton_of_inV1Locus hnE hin,
        optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton,
        min_eq_left (hlt_V2_even hnE).le]
    · rw [algoCost_odd hnE hin.1 hin.2.1, FOdd_def,
        V1OddSet_eq_singleton_of_inV1Locus hnE hin,
        optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton,
        min_eq_left (hlt_V2_odd hnE).le]

/-- Finiteness of `algoCost n (kStar n)` for all `n ≥ 5`. -/
theorem algoCost_kStar_lt_top {n : ℕ} (hn : 5 ≤ n) : algoCost n (kStar n) < ⊤ :=
  (algoCost_lt_top_iff hn).mpr (kStar_spec hn).2.2.1

/-- Global optimality of `kStar n` for `algoCost n` (with strict inequality against all `k`
outside `{kStar n, kStar n + 1}`, and also against `kStar n + 1` whenever `L1 n = n / 3` or
`v1Cost n (kStar n) ≠ v1Cost n (kStar n + 1)`). -/
theorem algoCost_kStar_le_and_lt {n : ℕ} (hn : 5 ≤ n) :
    (∀ k, algoCost n (kStar n) ≤ algoCost n k) ∧
    (∀ k, k ≠ kStar n → k ≠ kStar n + 1 → algoCost n (kStar n) < algoCost n k) ∧
    ((L1 n = n / 3 ∨ v1Cost n (kStar n) ≠ v1Cost n (kStar n + 1)) →
      ∀ k, k ≠ kStar n → algoCost n (kStar n) < algoCost n k) := by
  have hspec := L1_spec hn
  have hkS := kStar_spec hn
  rcases eq_or_lt_of_le hspec.2.1 with hL_eq | hL_lt
  · have hkS_eq : kStar n = n / 3 := by omega
    have hlt_all : ∀ k, k ≠ kStar n → algoCost n (kStar n) < algoCost n k := fun k hne ↦ by
      have hnot : ¬ inV1Locus n k := fun hk ↦ by
        have := (hspec.2.2.2 k).mp hk; omega
      rw [(algoCost_eq_top_iff hn).mpr hnot]
      exact algoCost_kStar_lt_top hn
    refine ⟨fun k ↦ ?_, fun k hne _ ↦ hlt_all k hne, fun _ ↦ hlt_all⟩
    by_cases h : k = kStar n
    · rw [h]
    · exact (hlt_all k h).le
  · have hkS_eq_v1 : algoCost n (kStar n) = (v1Cost n (kStar n) : WithTop ℝ) :=
      algoCost_eq_v1Cost_of_le_kStar hn hL_lt hkS.1 le_rfl
    have hne_succ : ∀ k, k ≠ kStar n → k ≠ kStar n + 1 → algoCost n (kStar n) < algoCost n k := by
      intro k hne1 hne2
      by_cases hin : inV1Locus n k
      · have hk_range := (hspec.2.2.2 k).mp hin
        rcases lt_trichotomy k (kStar n) with hk_lt | rfl | hk_gt
        · rw [hkS_eq_v1, algoCost_eq_v1Cost_of_le_kStar hn hL_lt hk_range.1 hk_lt.le,
            WithTop.coe_lt_coe]
          have hdec : ∀ d, d ≤ kStar n - L1 n - 1 →
              v1Cost n (kStar n) < v1Cost n (kStar n - d - 1) := by
            intro d hd
            induction d with
            | zero => simpa using hkS.2.2.2.2 (by omega)
            | succ d ih =>
              have h1 := ih (by omega)
              have h2 := v1Cost_strict_dec_below_kStar hn (kStar n - (d + 1) - 1)
                (by omega) (by omega)
              rw [show kStar n - (d + 1) - 1 + 1 = kStar n - d - 1 by omega] at h2
              linarith
          have h := hdec (kStar n - k - 1) (by omega)
          rwa [show kStar n - (kStar n - k - 1) - 1 = k by omega] at h
        · exact absurd rfl hne1
        · have hk_ge2 : kStar n + 2 ≤ k := by omega
          have hV1_lt : v1Cost n (kStar n) < v1Cost n k := by
            have h1 : v1Cost n (kStar n) ≤ v1Cost n (kStar n + 1) :=
              hkS.2.2.2.1 _ ((hspec.2.2.2 _).mpr ⟨by omega, by omega⟩)
            have hinc : ∀ d, kStar n + 2 + d ≤ n / 3 →
                v1Cost n (kStar n + 1) < v1Cost n (kStar n + 2 + d) := by
              intro d hd
              induction d with
              | zero =>
                exact v1Cost_strict_inc_above_kStar hn (kStar n + 1) (by omega) (by omega)
              | succ d ih =>
                have h1' := ih (by omega)
                have h2' := v1Cost_strict_inc_above_kStar hn (kStar n + 2 + d)
                  (by omega) (by omega)
                rw [show kStar n + 2 + (d + 1) = kStar n + 2 + d + 1 by omega]
                linarith
            have h2 := hinc (k - (kStar n + 2)) (by omega)
            rw [show kStar n + 2 + (k - (kStar n + 2)) = k by omega] at h2
            linarith
          have hV2 := v1Cost_lt_V2_of_gt_L1 hn (by omega : L1 n < k) hk_range.2
          have hv_pred : v1Cost n (kStar n) ≤ v1Cost n (k - 1) :=
            hkS.2.2.2.1 _ ((hspec.2.2.2 _).mpr ⟨by omega, by omega⟩)
          rw [hkS_eq_v1]
          by_cases hnE : Even n
          · rw [algoCost_even hnE hin.1 hin.2.1, FEven_def,
              V1EvenSet_eq_singleton_of_inV1Locus hnE hin,
              optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton]
            exact lt_min (WithTop.coe_lt_coe.mpr hV1_lt)
              ((WithTop.coe_le_coe.mpr hv_pred).trans_lt (hV2.1 hnE))
          · rw [algoCost_odd hnE hin.1 hin.2.1, FOdd_def,
              V1OddSet_eq_singleton_of_inV1Locus hnE hin,
              optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton]
            exact lt_min (WithTop.coe_lt_coe.mpr hV1_lt)
              ((WithTop.coe_le_coe.mpr hv_pred).trans_lt (hV2.2 hnE))
      · rw [(algoCost_eq_top_iff hn).mpr hin]
        exact algoCost_kStar_lt_top hn
    have hsucc_le : algoCost n (kStar n) ≤ algoCost n (kStar n + 1) := by
      by_cases hin : inV1Locus n (kStar n + 1)
      · have hk_range := (hspec.2.2.2 (kStar n + 1)).mp hin
        have hV1_le : v1Cost n (kStar n) ≤ v1Cost n (kStar n + 1) := hkS.2.2.2.1 _ hin
        have hV2 := v1Cost_lt_V2_of_gt_L1 hn (by omega : L1 n < kStar n + 1) hk_range.2
        rw [hkS_eq_v1]
        by_cases hnE : Even n
        · rw [algoCost_even hnE hin.1 hin.2.1, FEven_def,
            V1EvenSet_eq_singleton_of_inV1Locus hnE hin,
            optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton]
          exact le_min (WithTop.coe_le_coe.mpr hV1_le) (hV2.1 hnE).le
        · rw [algoCost_odd hnE hin.1 hin.2.1, FOdd_def,
            V1OddSet_eq_singleton_of_inV1Locus hnE hin,
            optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton]
          exact le_min (WithTop.coe_le_coe.mpr hV1_le) (hV2.2 hnE).le
      · rw [(algoCost_eq_top_iff hn).mpr hin]
        exact le_top
    have hle_all : ∀ k, algoCost n (kStar n) ≤ algoCost n k := fun k ↦ by
      by_cases h1 : k = kStar n
      · rw [h1]
      · by_cases h2 : k = kStar n + 1
        · rw [h2]; exact hsucc_le
        · exact (hne_succ k h1 h2).le
    refine ⟨hle_all, hne_succ, fun hcond k hne ↦ ?_⟩
    by_cases h2 : k = kStar n + 1
    · subst h2
      by_cases hin : inV1Locus n (kStar n + 1)
      · have hk_range := (hspec.2.2.2 (kStar n + 1)).mp hin
        have hne_v1 : v1Cost n (kStar n) ≠ v1Cost n (kStar n + 1) :=
          hcond.resolve_left (by omega)
        have hV1_lt : v1Cost n (kStar n) < v1Cost n (kStar n + 1) :=
          lt_of_le_of_ne (hkS.2.2.2.1 _ hin) hne_v1
        have hV2 := v1Cost_lt_V2_of_gt_L1 hn (by omega : L1 n < kStar n + 1) hk_range.2
        rw [hkS_eq_v1]
        by_cases hnE : Even n
        · rw [algoCost_even hnE hin.1 hin.2.1, FEven_def,
            V1EvenSet_eq_singleton_of_inV1Locus hnE hin,
            optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton]
          exact lt_min (WithTop.coe_lt_coe.mpr hV1_lt) (hV2.1 hnE)
        · rw [algoCost_odd hnE hin.1 hin.2.1, FOdd_def,
            V1OddSet_eq_singleton_of_inV1Locus hnE hin,
            optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton]
          exact lt_min (WithTop.coe_lt_coe.mpr hV1_lt) (hV2.2 hnE)
      · rw [(algoCost_eq_top_iff hn).mpr hin]
        exact algoCost_kStar_lt_top hn
    · exact hne_succ k hne h2

end Papers.arxiv_2207_14152
