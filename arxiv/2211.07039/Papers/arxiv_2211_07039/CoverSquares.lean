module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07039.CanonicalSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Most Significant Separators and Canonical Square Coverings (`arXiv:2211.07039`)

Formalizes most significant dyadic separators (`main.tex:390`), exact canonical cover levels,
Lemma `lemma:split_constant` (`main.tex:393-396`, Appendix A `main.tex:692-721`), the key
push-down ancestor theorem `exists_cover_ancestor`, and the formalization note witness
`appendixA_separator_level_note` for `main.tex:708`.

## Main definitions

- `Papers.arxiv_2211_07039.IsMostSignificantSep1D`: most significant dyadic separator `k / 2^i`
  of an interval `[a, b]`.
- `Papers.arxiv_2211_07039.targetLevel`: exact canonical subdivision level `L` with
  `1 / 2^L ≤ len < 1 / 2^(L - 1)`.
- `Papers.arxiv_2211_07039.Segment.InOpenUnitSquareQs`: predicate that `s` is non-degenerate
  and `Q_s ⊂ (0, 1)²`.
- `Papers.arxiv_2211_07039.coverCanonicalSquares`: constructive cover `𝒞_s` of `Q_s` by at most
  `121` pairwise disjoint canonical squares of exact level `targetLevel |s|`.

## Main results

- `Papers.arxiv_2211_07039.exists_mostSignificantSep1D`,
  `Papers.arxiv_2211_07039.mostSignificantSep1D_dist_lt`,
  `Papers.arxiv_2211_07039.mostSignificantSep1D_unique`: existence, proximity, and uniqueness of
  most significant dyadic separators.
- `Papers.arxiv_2211_07039.lemma_split_constant`: Lemma `lemma:split_constant`
  (`main.tex:393-396`, Appendix A `main.tex:692-721`).
- `Papers.arxiv_2211_07039.exists_cover_ancestor`: ancestor property driving quadtree push-down.
- `Papers.arxiv_2211_07039.appendixA_separator_level_note`: witness for the Appendix A
  exponent observation (`main.tex:708`).
-/

public section

namespace Papers.arxiv_2211_07039

/-! ### Most Significant Separators -/

/-- `k / 2^i` (`i ≥ 1`, `Odd k`) is the most significant dyadic separator of `[a, b]`
(`main.tex:390`). -/
def IsMostSignificantSep1D (a b : ℝ) (i k : ℕ) : Prop :=
  1 ≤ i ∧ Odd k ∧ a ≤ (k : ℝ) / (2 : ℝ) ^ i ∧ (k : ℝ) / (2 : ℝ) ^ i ≤ b ∧
    ∀ (i' k' : ℕ), 1 ≤ i' → Odd k' → a ≤ (k' : ℝ) / (2 : ℝ) ^ i' →
      (k' : ℝ) / (2 : ℝ) ^ i' ≤ b → i ≤ i'

lemma isMostSignificantSep1D_iff (a b : ℝ) (i k : ℕ) :
    IsMostSignificantSep1D a b i k ↔
      1 ≤ i ∧ Odd k ∧ a ≤ (k : ℝ) / (2 : ℝ) ^ i ∧ (k : ℝ) / (2 : ℝ) ^ i ≤ b ∧
        ∀ (i' k' : ℕ), 1 ≤ i' → Odd k' → a ≤ (k' : ℝ) / (2 : ℝ) ^ i' →
          (k' : ℝ) / (2 : ℝ) ^ i' ≤ b → i ≤ i' := by
  rfl

lemma dyadic_odd_reduce {m i : ℕ} (hm : 0 < m) (hmlt : m < 2 ^ i) :
    ∃ (j k : ℕ), 1 ≤ j ∧ j ≤ i ∧ Odd k ∧ (k : ℝ) / (2 : ℝ) ^ j = (m : ℝ) / (2 : ℝ) ^ i := by
  induction i generalizing m with
  | zero => simp at hmlt; omega
  | succ n ih =>
    by_cases hodd : Odd m
    · exact ⟨n + 1, m, by omega, le_rfl, hodd, rfl⟩
    · have hev : Even m := Nat.not_odd_iff_even.mp hodd
      rcases hev with ⟨r, hr⟩
      have hr_pos : 0 < r := by omega
      have hr_lt : r < 2 ^ n := by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
        omega
      rcases ih hr_pos hr_lt with ⟨j, k, hj1, hjn, hk, heq⟩
      refine ⟨j, k, hj1, by omega, hk, ?_⟩
      rw [heq, hr, pow_succ']
      push_cast
      have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      field_simp [hp.ne']
      ring

private lemma exists_sep_level {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ i : ℕ, 1 ≤ i ∧ ∃ k : ℕ, Odd k ∧ a ≤ (k : ℝ) / (2 : ℝ) ^ i ∧ (k : ℝ) / (2 : ℝ) ^ i ≤ b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (b - a))
  let i := n + 1
  have hi2 : 2 / (b - a) < (2 : ℝ) ^ i := by
    have h1 : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
      have : n < 2 ^ (n + 1) := lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
      exact_mod_cast this
    linarith
  have hgap : (2 : ℝ) < (b - a) * (2 : ℝ) ^ i := by
    have hpos : 0 < b - a := sub_pos.mpr hab
    have := (div_lt_iff₀ hpos).mp hi2
    linarith
  let m : ℕ := Nat.ceil (a * (2 : ℝ) ^ i)
  have hm_ge : a * (2 : ℝ) ^ i ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < a * (2 : ℝ) ^ i + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  by_cases hodd : Odd m
  · refine ⟨i, by omega, m, hodd, ?_, ?_⟩
    · exact (le_div_iff₀ hp).mpr hm_ge
    · exact (div_le_iff₀ hp).mpr (by linarith)
  · have hodd1 : Odd (m + 1) := by
      rcases Nat.not_odd_iff_even.mp hodd with ⟨r, hr⟩
      exact ⟨r, by omega⟩
    refine ⟨i, by omega, m + 1, hodd1, ?_, ?_⟩
    · exact (le_div_iff₀ hp).mpr (by push_cast; linarith)
    · exact (div_le_iff₀ hp).mpr (by push_cast; linarith)

/-- Existence of a most significant dyadic separator in any interval `[a, b] ⊂ (0, 1)` (`a < b`).
-/
theorem exists_mostSignificantSep1D {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ i k, IsMostSignificantSep1D a b i k := by
  classical
  have hex := exists_sep_level ha hab
  let i := Nat.find hex
  have hi := Nat.find_spec hex
  rcases hi with ⟨hi1, k, hodd, hlo, hhi⟩
  refine ⟨i, k, hi1, hodd, hlo, hhi, ?_⟩
  intro i' k' hi'1 hk' hlo' hhi'
  exact Nat.find_min' hex ⟨hi'1, k', hk', hlo', hhi'⟩

/-- Any most significant separator `k / 2^i` of `[a, b] ⊂ (0, 1)` lies strictly within distance
`1 / 2^i` of both endpoints `a` and `b`. -/
theorem mostSignificantSep1D_dist_lt {a b : ℝ} {i k : ℕ} (ha : 0 < a) (hb : b < 1)
    (hsep : IsMostSignificantSep1D a b i k) :
    b - (k : ℝ) / (2 : ℝ) ^ i < (1 : ℝ) / (2 : ℝ) ^ i ∧
      (k : ℝ) / (2 : ℝ) ^ i - a < (1 : ℝ) / (2 : ℝ) ^ i ∧
      1 ≤ k ∧ k < 2 ^ i := by
  rcases hsep with ⟨hi1, hodd, hlo, hhi, hmin⟩
  have hp : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hk_pos : 1 ≤ k := by
    rcases hodd with ⟨r, rfl⟩
    omega
  have hk_lt : k < 2 ^ i := by
    have hlt : (k : ℝ) < (2 : ℝ) ^ i := by
      have : (k : ℝ) / (2 : ℝ) ^ i < 1 := lt_of_le_of_lt hhi hb
      exact (div_lt_one hp).mp this
    exact_mod_cast hlt
  refine ⟨?_, ?_, hk_pos, hk_lt⟩
  · by_contra hge
    push Not at hge
    have hkp1_le : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i ≤ b := by
      have : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i = (k : ℝ) / (2 : ℝ) ^ i + 1 / (2 : ℝ) ^ i := by
        push_cast; ring
      linarith
    have hkp1_lt : k + 1 < 2 ^ i := by
      have : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i < 1 := lt_of_le_of_lt hkp1_le hb
      have h1 : ((k + 1 : ℕ) : ℝ) < (2 : ℝ) ^ i := (div_lt_one hp).mp this
      exact_mod_cast h1
    rcases hodd with ⟨r, rfl⟩
    have hm_pos : 0 < r + 1 := by omega
    have hm_lt : r + 1 < 2 ^ (i - 1) := by
      have hpow : 2 ^ i = 2 * 2 ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
      omega
    rcases dyadic_odd_reduce hm_pos hm_lt with ⟨j, k', hj1, hji, hk'odd, heq⟩
    have hval : (k' : ℝ) / (2 : ℝ) ^ j = ((2 * r + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i := by
      rw [heq]
      have hpow : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
      rw [hpow]
      have hp' : (0 : ℝ) < (2 : ℝ) ^ (i - 1) := by positivity
      push_cast
      field_simp [hp'.ne']
      ring
    have hge_a : a ≤ (k' : ℝ) / (2 : ℝ) ^ j := by
      rw [hval]
      have : ((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i ≤ ((2 * r + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i := by
        apply div_le_div_of_nonneg_right _ hp.le
        exact_mod_cast Nat.le_succ (2 * r + 1)
      linarith
    have hle_b : (k' : ℝ) / (2 : ℝ) ^ j ≤ b := by rw [hval]; exact hkp1_le
    have hij := hmin j k' hj1 hk'odd hge_a hle_b
    omega
  · by_contra hge
    push Not at hge
    have hkm1_ge : a ≤ ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ i := by
      have : ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ i = (k : ℝ) / (2 : ℝ) ^ i - 1 / (2 : ℝ) ^ i := by
        have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk_pos
        rw [hkcast]; ring
      linarith
    rcases hodd with ⟨r, rfl⟩
    by_cases hr0 : r = 0
    · subst hr0
      simp at hkm1_ge
      linarith
    · have hm_pos : 0 < r := by omega
      have hm_lt : r < 2 ^ (i - 1) := by
        have hpow : 2 ^ i = 2 * 2 ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
        omega
      rcases dyadic_odd_reduce hm_pos hm_lt with ⟨j, k', hj1, hji, hk'odd, heq⟩
      have hval : (k' : ℝ) / (2 : ℝ) ^ j = ((2 * r : ℕ) : ℝ) / (2 : ℝ) ^ i := by
        rw [heq]
        have hpow : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
        rw [hpow]
        have hp' : (0 : ℝ) < (2 : ℝ) ^ (i - 1) := by positivity
        push_cast
        field_simp [hp'.ne']
      have hge_a : a ≤ (k' : ℝ) / (2 : ℝ) ^ j := by
        rw [hval]
        simpa using hkm1_ge
      have hle_b : (k' : ℝ) / (2 : ℝ) ^ j ≤ b := by
        rw [hval]
        have : ((2 * r : ℕ) : ℝ) / (2 : ℝ) ^ i ≤ ((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i := by
          apply div_le_div_of_nonneg_right _ hp.le
          exact_mod_cast Nat.le_succ (2 * r)
        linarith
      have hij := hmin j k' hj1 hk'odd hge_a hle_b
      omega

/-- Uniqueness of the most significant dyadic separator of `[a, b] ⊂ (0, 1)` (`main.tex:390`). -/
theorem mostSignificantSep1D_unique {a b : ℝ} {i₁ k₁ i₂ k₂ : ℕ} (ha : 0 < a) (hb : b < 1)
    (h1 : IsMostSignificantSep1D a b i₁ k₁) (h2 : IsMostSignificantSep1D a b i₂ k₂) :
    i₁ = i₂ ∧ k₁ = k₂ := by
  have hi : i₁ = i₂ := le_antisymm
    (h1.2.2.2.2 i₂ k₂ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1)
    (h2.2.2.2.2 i₁ k₁ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1)
  subst hi
  have hd1 := mostSignificantSep1D_dist_lt ha hb h1
  have hd2 := mostSignificantSep1D_dist_lt ha hb h2
  have hp : (0 : ℝ) < (2 : ℝ) ^ i₁ := by positivity
  have hdiff1 : ((k₁ : ℝ) - (k₂ : ℝ)) / (2 : ℝ) ^ i₁ < 1 / (2 : ℝ) ^ i₁ := by
    rw [sub_div]
    linarith [h1.2.2.2.1, hd2.1]
  have hdiff2 : ((k₂ : ℝ) - (k₁ : ℝ)) / (2 : ℝ) ^ i₁ < 1 / (2 : ℝ) ^ i₁ := by
    rw [sub_div]
    linarith [h2.2.2.2.1, hd1.1]
  have hlt1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by
    have := (div_lt_div_iff_of_pos_right hp).mp hdiff1
    linarith
  have hlt2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by
    have := (div_lt_div_iff_of_pos_right hp).mp hdiff2
    linarith
  have hn1 : k₁ < k₂ + 1 := by exact_mod_cast hlt1
  have hn2 : k₂ < k₁ + 1 := by exact_mod_cast hlt2
  exact ⟨rfl, by omega⟩

/-! ### Exact Canonical Level and Lemma `lemma:split_constant` -/

private lemma exists_pow_two_inv_le {len : ℝ} (hlen : 0 < len) :
    ∃ L : ℕ, (1 : ℝ) / (2 : ℝ) ^ L ≤ len := by
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / len)
  refine ⟨L, ?_⟩
  have h1 : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self (n := L)
  have h2 : 1 / len < (2 : ℝ) ^ L := lt_trans hL h1
  have hp : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  rw [div_le_iff₀ hp]
  have := (div_lt_iff₀ hlen).mp h2
  linarith

/-- Exact canonical subdivision level `targetLevel len` such that `1 / 2^L ≤ len < 1 / 2^(L - 1)`.
-/
noncomputable def targetLevel (len : ℝ) (hlen : 0 < len) : ℕ := by
  classical
  exact Nat.find (exists_pow_two_inv_le hlen)

lemma pow_two_inv_targetLevel_le {len : ℝ} (hlen : 0 < len) :
    (1 : ℝ) / (2 : ℝ) ^ targetLevel len hlen ≤ len := by
  classical
  exact Nat.find_spec (exists_pow_two_inv_le hlen)

lemma targetLevel_le_of_inv_le {len : ℝ} (hlen : 0 < len) {L : ℕ}
    (hL : (1 : ℝ) / (2 : ℝ) ^ L ≤ len) : targetLevel len hlen ≤ L := by
  classical
  exact Nat.find_min' (exists_pow_two_inv_le hlen) hL

lemma targetLevel_antitone {len₁ len₂ : ℝ} (h1 : 0 < len₁) (h2 : 0 < len₂) (hle : len₁ ≤ len₂) :
    targetLevel len₂ h2 ≤ targetLevel len₁ h1 :=
  targetLevel_le_of_inv_le h2 ((pow_two_inv_targetLevel_le h1).trans hle)

lemma targetLevel_pos_of_lt_one {len : ℝ} (hlen : 0 < len) (hlt : len < 1) :
    1 ≤ targetLevel len hlen := by
  by_contra h0
  have hz : targetLevel len hlen = 0 := by omega
  have hspec := pow_two_inv_targetLevel_le hlen
  rw [hz, pow_zero, div_one] at hspec
  linarith

lemma half_lt_pow_two_inv_targetLevel {len : ℝ} (hlen : 0 < len) (hlt : len < 1) :
    len / 2 < (1 : ℝ) / (2 : ℝ) ^ targetLevel len hlen := by
  classical
  have hpos := targetLevel_pos_of_lt_one hlen hlt
  have hnot := Nat.find_min (exists_pow_two_inv_le hlen)
    (show targetLevel len hlen - 1 < targetLevel len hlen by omega)
  push Not at hnot
  have hpow : (2 : ℝ) ^ targetLevel len hlen = 2 * (2 : ℝ) ^ (targetLevel len hlen - 1) := by
    conv_lhs => rw [show targetLevel len hlen = (targetLevel len hlen - 1) + 1 by omega, pow_succ']
  rw [hpow]
  have : (1 : ℝ) / (2 * (2 : ℝ) ^ (targetLevel len hlen - 1)) =
      ((1 : ℝ) / (2 : ℝ) ^ (targetLevel len hlen - 1)) / 2 := by ring
  rw [this]
  linarith

/-- Predicate capturing that a segment is non-degenerate and its square `Q_s` lies strictly inside
the open unit square `(0, 1)²` (as ensured by `exists_scaling_Qs_subset_openUnitSquare`). -/
def Segment.InOpenUnitSquareQs (s : Segment) : Prop :=
  s.IsNonDegenerate ∧
    squareQs s ⊆ {p : Point | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}

lemma Segment.inOpenUnitSquareQs_iff (s : Segment) :
    s.InOpenUnitSquareQs ↔
      s.IsNonDegenerate ∧
        squareQs s ⊆ {p : Point | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1} := by
  rfl

lemma Segment.length_lt_one_fifth {s : Segment} (h : s.InOpenUnitSquareQs) :
    s.length < 1 / 5 := by
  have h' := (Segment.inOpenUnitSquareQs_iff s).mp h
  have hpos := (Segment.isNonDegenerate_iff s).mp h'.1
  have hleft : mkPoint (s.midpoint 0 - (5 / 2 : ℝ) * s.length) (s.midpoint 1) ∈ squareQs s := by
    rw [mem_squareQs_iff]
    simp only [mkPoint_zero, mkPoint_one, sub_self, abs_zero]
    exact ⟨by rw [show s.midpoint 0 - 5 / 2 * s.length - s.midpoint 0 = -(5 / 2 * s.length) by ring,
      abs_neg, abs_of_nonneg (by positivity)], by positivity⟩
  have hright : mkPoint (s.midpoint 0 + (5 / 2 : ℝ) * s.length) (s.midpoint 1) ∈ squareQs s := by
    rw [mem_squareQs_iff]
    simp only [mkPoint_zero, mkPoint_one, sub_self, abs_zero]
    exact ⟨by rw [show s.midpoint 0 + 5 / 2 * s.length - s.midpoint 0 = 5 / 2 * s.length by ring,
      abs_of_nonneg (by positivity)], by positivity⟩
  have hl := h'.2 hleft
  have hr := h'.2 hright
  simp only [Set.mem_ofPred_eq, mkPoint_zero] at hl hr
  linarith

private noncomputable def coverRange (L iMin iMax jMin jMax : ℕ)
    (hiMax : iMax < 2 ^ L) (hjMax : jMax < 2 ^ L) (hi : iMin ≤ iMax) (hj : jMin ≤ jMax) :
    List CanonicalSquare :=
  (List.finRange (iMax - iMin + 1)).flatMap fun dx ↦
    (List.finRange (jMax - jMin + 1)).map fun dy ↦
      ⟨L, iMin + dx.val, jMin + dy.val, by omega, by omega⟩

private lemma coverRange_nodup {L iMin iMax jMin jMax : ℕ}
    (hiMax : iMax < 2 ^ L) (hjMax : jMax < 2 ^ L) (hi : iMin ≤ iMax) (hj : jMin ≤ jMax) :
    (coverRange L iMin iMax jMin jMax hiMax hjMax hi hj).Nodup := by
  unfold coverRange
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro dx _
    exact (List.nodup_finRange _).map fun dy₁ dy₂ heq ↦ by
      have := congrArg CanonicalSquare.iy heq
      simp only at this
      exact Fin.ext (by omega)
  · exact (List.nodup_finRange _).imp fun {dx₁ dx₂} hne sq h1 h2 ↦ by
      simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2
      rcases h1 with ⟨_, rfl⟩
      rcases h2 with ⟨_, heq⟩
      have := congrArg CanonicalSquare.ix heq
      simp only at this
      exact hne (Fin.ext (by omega))

private lemma coverRange_length {L iMin iMax jMin jMax : ℕ}
    (hiMax : iMax < 2 ^ L) (hjMax : jMax < 2 ^ L) (hi : iMin ≤ iMax) (hj : jMin ≤ jMax) :
    (coverRange L iMin iMax jMin jMax hiMax hjMax hi hj).length =
      (iMax - iMin + 1) * (jMax - jMin + 1) := by
  simp only [coverRange, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

private lemma mem_coverRange_iff {L iMin iMax jMin jMax : ℕ}
    (hiMax : iMax < 2 ^ L) (hjMax : jMax < 2 ^ L) (hi : iMin ≤ iMax) (hj : jMin ≤ jMax)
    {c : CanonicalSquare} :
    c ∈ coverRange L iMin iMax jMin jMax hiMax hjMax hi hj ↔
      c.level = L ∧ iMin ≤ c.ix ∧ c.ix ≤ iMax ∧ jMin ≤ c.iy ∧ c.iy ≤ jMax := by
  simp only [coverRange, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨dx, dy, rfl⟩
    dsimp only
    exact ⟨rfl, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hl, hx1, hx2, hy1, hy2⟩
    refine ⟨⟨c.ix - iMin, by omega⟩, ⟨c.iy - jMin, by omega⟩, ?_⟩
    ext <;> dsimp only <;> omega

private lemma segment_Qs_bounds {s : Segment} (h : s.InOpenUnitSquareQs) :
    0 < s.midpoint 0 - (5 / 2 : ℝ) * s.length ∧
      s.midpoint 0 + (5 / 2 : ℝ) * s.length < 1 ∧
      0 < s.midpoint 1 - (5 / 2 : ℝ) * s.length ∧
      s.midpoint 1 + (5 / 2 : ℝ) * s.length < 1 := by
  have h' := (Segment.inOpenUnitSquareQs_iff s).mp h
  have hpos := (Segment.isNonDegenerate_iff s).mp h'.1
  have h1 : mkPoint (s.midpoint 0 - (5 / 2 : ℝ) * s.length) (s.midpoint 1) ∈ squareQs s := by
    rw [mem_squareQs_iff]; simp only [mkPoint_zero, mkPoint_one, sub_self, abs_zero]
    exact ⟨by rw [show s.midpoint 0 - 5 / 2 * s.length - s.midpoint 0 = -(5 / 2 * s.length) by ring,
      abs_neg, abs_of_nonneg (by positivity)], by positivity⟩
  have h2 : mkPoint (s.midpoint 0 + (5 / 2 : ℝ) * s.length) (s.midpoint 1) ∈ squareQs s := by
    rw [mem_squareQs_iff]; simp only [mkPoint_zero, mkPoint_one, sub_self, abs_zero]
    exact ⟨by rw [show s.midpoint 0 + 5 / 2 * s.length - s.midpoint 0 = 5 / 2 * s.length by ring,
      abs_of_nonneg (by positivity)], by positivity⟩
  have h3 : mkPoint (s.midpoint 0) (s.midpoint 1 - (5 / 2 : ℝ) * s.length) ∈ squareQs s := by
    rw [mem_squareQs_iff]; simp only [mkPoint_zero, mkPoint_one, sub_self, abs_zero]
    exact ⟨by positivity, by rw [show s.midpoint 1 - 5 / 2 * s.length - s.midpoint 1 =
      -(5 / 2 * s.length) by ring, abs_neg, abs_of_nonneg (by positivity)]⟩
  have h4 : mkPoint (s.midpoint 0) (s.midpoint 1 + (5 / 2 : ℝ) * s.length) ∈ squareQs s := by
    rw [mem_squareQs_iff]; simp only [mkPoint_zero, mkPoint_one, sub_self, abs_zero]
    exact ⟨by positivity, by rw [show s.midpoint 1 + 5 / 2 * s.length - s.midpoint 1 =
      5 / 2 * s.length by ring, abs_of_nonneg (by positivity)]⟩
  exact ⟨by simpa only [mkPoint_zero] using (h'.2 h1).1,
    by simpa only [mkPoint_zero] using (h'.2 h2).2.1,
    by simpa only [mkPoint_one] using (h'.2 h3).2.2.1,
    by simpa only [mkPoint_one] using (h'.2 h4).2.2.2⟩

private lemma floor_mul_two_pow_lt {x : ℝ} {L : ℕ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Nat.floor (x * (2 : ℝ) ^ L) < 2 ^ L := by
  have hpL : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hlt : x * (2 : ℝ) ^ L < ((2 ^ L : ℕ) : ℝ) := by
    push_cast
    exact mul_lt_of_lt_one_left hpL hx1
  exact Nat.cast_lt.mp (lt_of_le_of_lt (Nat.floor_le (mul_nonneg hx0 hpL.le)) hlt)

/-- Constructive cover `𝒞_s` of `Q_s` by at most `121` pairwise disjoint canonical squares of
exact level `targetLevel s.length` (`main.tex:393-396`, Appendix A `main.tex:692-721`). -/
noncomputable def coverCanonicalSquares (s : Segment) (h : s.InOpenUnitSquareQs) :
    List CanonicalSquare := by
  have hpos := (Segment.isNonDegenerate_iff s).mp ((Segment.inOpenUnitSquareQs_iff s).mp h).1
  have hb := segment_Qs_bounds h
  let L := targetLevel s.length hpos
  let ax := s.midpoint 0 - (5 / 2 : ℝ) * s.length
  let bx := s.midpoint 0 + (5 / 2 : ℝ) * s.length
  let ay := s.midpoint 1 - (5 / 2 : ℝ) * s.length
  let by_ := s.midpoint 1 + (5 / 2 : ℝ) * s.length
  have hpL : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hbx_pos : 0 < bx := by dsimp only [bx]; linarith [hb.1]
  have hby_pos : 0 < by_ := by dsimp only [by_]; linarith [hb.2.2.1]
  have hiMax_lt : Nat.floor (bx * (2 : ℝ) ^ L) < 2 ^ L :=
    floor_mul_two_pow_lt hbx_pos.le hb.2.1
  have hjMax_lt : Nat.floor (by_ * (2 : ℝ) ^ L) < 2 ^ L :=
    floor_mul_two_pow_lt hby_pos.le hb.2.2.2
  have hi_le : Nat.floor (ax * (2 : ℝ) ^ L) ≤ Nat.floor (bx * (2 : ℝ) ^ L) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by dsimp only [ax, bx]; linarith) hpL.le)
  have hj_le : Nat.floor (ay * (2 : ℝ) ^ L) ≤ Nat.floor (by_ * (2 : ℝ) ^ L) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by dsimp only [ay, by_]; linarith) hpL.le)
  exact coverRange L (Nat.floor (ax * (2 : ℝ) ^ L)) (Nat.floor (bx * (2 : ℝ) ^ L))
    (Nat.floor (ay * (2 : ℝ) ^ L)) (Nat.floor (by_ * (2 : ℝ) ^ L))
    hiMax_lt hjMax_lt hi_le hj_le

private lemma floor_mul_inv_gt {a : ℝ} {L : ℕ} :
    a - 1 / (2 : ℝ) ^ L < (Nat.floor (a * (2 : ℝ) ^ L) : ℝ) * (1 / (2 : ℝ) ^ L) := by
  have hpL : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hs_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ L := by positivity
  have hlt : a * (2 : ℝ) ^ L - 1 < (Nat.floor (a * (2 : ℝ) ^ L) : ℝ) := by
    have := Nat.lt_floor_add_one (a * (2 : ℝ) ^ L)
    linarith
  have hmul := mul_lt_mul_of_pos_right hlt hs_pos
  have heq : (a * (2 : ℝ) ^ L - 1) * (1 / (2 : ℝ) ^ L) = a - 1 / (2 : ℝ) ^ L := by
    field_simp [hpL.ne']
  linarith

private lemma floor_succ_mul_inv_le {b : ℝ} {L : ℕ} (hb : 0 ≤ b) :
    ((Nat.floor (b * (2 : ℝ) ^ L) + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ L) ≤ b + 1 / (2 : ℝ) ^ L := by
  have hpL : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hs_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ L := by positivity
  have hle : ((Nat.floor (b * (2 : ℝ) ^ L) + 1 : ℕ) : ℝ) ≤ b * (2 : ℝ) ^ L + 1 := by
    push_cast
    linarith [Nat.floor_le (mul_nonneg hb hpL.le)]
  have hmul := mul_le_mul_of_nonneg_right hle hs_pos.le
  have heq : (b * (2 : ℝ) ^ L + 1) * (1 / (2 : ℝ) ^ L) = b + 1 / (2 : ℝ) ^ L := by
    field_simp [hpL.ne']
  linarith

/-- Lemma `lemma:split_constant` (`main.tex:393-396`, Appendix A `main.tex:692-721`): for every
non-degenerate segment `s` whose square `Q_s` lies in `(0, 1)²`, `coverCanonicalSquares s h`
consists of at most `121` (`O(1)`) pairwise disjoint distinct canonical squares of exact side
length `1 / 2^(targetLevel |s|) ∈ (|s|/2, |s|]` covering `Q_s` and contained inside a
`7|s| × 7|s|` square centered at `s.midpoint`. -/
theorem lemma_split_constant (s : Segment) (h : s.InOpenUnitSquareQs) :
    let hpos := (Segment.isNonDegenerate_iff s).mp ((Segment.inOpenUnitSquareQs_iff s).mp h).1
    let C := coverCanonicalSquares s h
    C.Nodup ∧
      C.length ≤ 121 ∧
      (∀ c ∈ C, c.level = targetLevel s.length hpos ∧
        c.side ≤ s.length ∧ s.length / 2 < c.side) ∧
      (squareQs s ⊆ ⋃ c ∈ C, c.toSet) ∧
      (∀ c ∈ C, c.toSet ⊆
        axisRect (s.midpoint 0 - (7 / 2 : ℝ) * s.length)
          (s.midpoint 1 - (7 / 2 : ℝ) * s.length) (7 * s.length) (7 * s.length)) := by
  dsimp only
  have hpos := (Segment.isNonDegenerate_iff s).mp ((Segment.inOpenUnitSquareQs_iff s).mp h).1
  have hlt1 : s.length < 1 := lt_trans (Segment.length_lt_one_fifth h) (by norm_num)
  have hb := segment_Qs_bounds h
  let L := targetLevel s.length hpos
  have hinv_le : (1 : ℝ) / (2 : ℝ) ^ L ≤ s.length := pow_two_inv_targetLevel_le hpos
  have hhalf_lt : s.length / 2 < (1 : ℝ) / (2 : ℝ) ^ L :=
    half_lt_pow_two_inv_targetLevel hpos hlt1
  have hpL : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hpow_lt : s.length * (2 : ℝ) ^ L < 2 := by
    have h1 := (lt_div_iff₀ hpL).mp hhalf_lt
    linarith
  let ax := s.midpoint 0 - (5 / 2 : ℝ) * s.length
  let bx := s.midpoint 0 + (5 / 2 : ℝ) * s.length
  let ay := s.midpoint 1 - (5 / 2 : ℝ) * s.length
  let by_ := s.midpoint 1 + (5 / 2 : ℝ) * s.length
  have hbx_pos : 0 < bx := by dsimp only [bx]; linarith [hb.1]
  have hby_pos : 0 < by_ := by dsimp only [by_]; linarith [hb.2.2.1]
  let iMin := Nat.floor (ax * (2 : ℝ) ^ L)
  let iMax := Nat.floor (bx * (2 : ℝ) ^ L)
  let jMin := Nat.floor (ay * (2 : ℝ) ^ L)
  let jMax := Nat.floor (by_ * (2 : ℝ) ^ L)
  have hix_diff : iMax - iMin + 1 ≤ 11 := by
    have h1 : (iMax : ℝ) ≤ bx * (2 : ℝ) ^ L := Nat.floor_le (mul_nonneg hbx_pos.le hpL.le)
    have h2 : ax * (2 : ℝ) ^ L < (iMin : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (bx - ax) * (2 : ℝ) ^ L = 5 * (s.length * (2 : ℝ) ^ L) := by
      dsimp only [ax, bx]; ring
    have hlt : (iMax : ℝ) < ((iMin + 11 : ℕ) : ℝ) := by push_cast; linarith
    have hn : iMax < iMin + 11 := Nat.cast_lt.mp hlt
    omega
  have hjy_diff : jMax - jMin + 1 ≤ 11 := by
    have h1 : (jMax : ℝ) ≤ by_ * (2 : ℝ) ^ L := Nat.floor_le (mul_nonneg hby_pos.le hpL.le)
    have h2 : ay * (2 : ℝ) ^ L < (jMin : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (by_ - ay) * (2 : ℝ) ^ L = 5 * (s.length * (2 : ℝ) ^ L) := by
      dsimp only [ay, by_]; ring
    have hlt : (jMax : ℝ) < ((jMin + 11 : ℕ) : ℝ) := by push_cast; linarith
    have hn : jMax < jMin + 11 := Nat.cast_lt.mp hlt
    omega
  have hiMax_lt : iMax < 2 ^ L := floor_mul_two_pow_lt hbx_pos.le hb.2.1
  have hjMax_lt : jMax < 2 ^ L := floor_mul_two_pow_lt hby_pos.le hb.2.2.2
  have hi_le : iMin ≤ iMax :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by dsimp only [ax, bx]; linarith) hpL.le)
  have hj_le : jMin ≤ jMax :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by dsimp only [ay, by_]; linarith) hpL.le)
  have hCeq : coverCanonicalSquares s h =
      coverRange L iMin iMax jMin jMax hiMax_lt hjMax_lt hi_le hj_le := rfl
  rw [hCeq]
  refine ⟨coverRange_nodup .., ?_, ?_, ?_, ?_⟩
  · rw [coverRange_length]
    calc (iMax - iMin + 1) * (jMax - jMin + 1)
        ≤ 11 * 11 := Nat.mul_le_mul hix_diff hjy_diff
      _ = 121 := by norm_num
  · intro c hc
    have hmem := (mem_coverRange_iff hiMax_lt hjMax_lt hi_le hj_le).mp hc
    refine ⟨hmem.1, ?_, ?_⟩
    · rw [CanonicalSquare.side_eq, hmem.1]; exact hinv_le
    · rw [CanonicalSquare.side_eq, hmem.1]; exact hhalf_lt
  · intro p hp
    have hpQ := (mem_squareQs_iff s p).mp hp
    have hp0 := abs_le.mp hpQ.1
    have hp1 := abs_le.mp hpQ.2
    have hpx_lo : ax ≤ p 0 := by dsimp only [ax]; linarith
    have hpx_hi : p 0 ≤ bx := by dsimp only [bx]; linarith
    have hpy_lo : ay ≤ p 1 := by dsimp only [ay]; linarith
    have hpy_hi : p 1 ≤ by_ := by dsimp only [by_]; linarith
    let ix := Nat.floor (p 0 * (2 : ℝ) ^ L)
    let iy := Nat.floor (p 1 * (2 : ℝ) ^ L)
    have hix_ge : iMin ≤ ix := Nat.floor_mono (mul_le_mul_of_nonneg_right hpx_lo hpL.le)
    have hix_le : ix ≤ iMax := Nat.floor_mono (mul_le_mul_of_nonneg_right hpx_hi hpL.le)
    have hiy_ge : jMin ≤ iy := Nat.floor_mono (mul_le_mul_of_nonneg_right hpy_lo hpL.le)
    have hiy_le : iy ≤ jMax := Nat.floor_mono (mul_le_mul_of_nonneg_right hpy_hi hpL.le)
    let sq : CanonicalSquare := ⟨L, ix, iy, by omega, by omega⟩
    refine Set.mem_iUnion₂.mpr ⟨sq, ?_, ?_⟩
    · exact (mem_coverRange_iff hiMax_lt hjMax_lt hi_le hj_le).mpr
        ⟨rfl, hix_ge, hix_le, hiy_ge, hiy_le⟩
    · rw [CanonicalSquare.mem_toSet_iff]
      simp only [sq, CanonicalSquare.side_eq, mul_one_div]
      have hp0_pos : 0 ≤ p 0 := by linarith [hb.1]
      have hp1_pos : 0 ≤ p 1 := by linarith [hb.2.2.1]
      have hx1 : (ix : ℝ) ≤ p 0 * (2 : ℝ) ^ L := Nat.floor_le (mul_nonneg hp0_pos hpL.le)
      have hx2 : p 0 * (2 : ℝ) ^ L < (ix : ℝ) + 1 := Nat.lt_floor_add_one _
      have hy1 : (iy : ℝ) ≤ p 1 * (2 : ℝ) ^ L := Nat.floor_le (mul_nonneg hp1_pos hpL.le)
      have hy2 : p 1 * (2 : ℝ) ^ L < (iy : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨(div_le_iff₀ hpL).mpr hx1, (lt_div_iff₀ hpL).mpr (by push_cast; exact hx2),
        (div_le_iff₀ hpL).mpr hy1, (lt_div_iff₀ hpL).mpr (by push_cast; exact hy2)⟩
  · intro c hc p hp
    have hmem := (mem_coverRange_iff hiMax_lt hjMax_lt hi_le hj_le).mp hc
    rw [CanonicalSquare.mem_toSet_iff] at hp
    rw [mem_axisRect_iff]
    rw [CanonicalSquare.side_eq, hmem.1] at hp
    have hs_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ L := by positivity
    have hx_lo : (iMin : ℝ) * (1 / (2 : ℝ) ^ L) ≤ p 0 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmem.2.1) hs_pos.le) hp.1
    have hx_hi : p 0 < ((iMax + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ L) :=
      lt_of_lt_of_le hp.2.1
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show c.ix + 1 ≤ iMax + 1 by omega)) hs_pos.le)
    have hy_lo : (jMin : ℝ) * (1 / (2 : ℝ) ^ L) ≤ p 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmem.2.2.2.1) hs_pos.le) hp.2.2.1
    have hy_hi : p 1 < ((jMax + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ L) :=
      lt_of_lt_of_le hp.2.2.2
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show c.iy + 1 ≤ jMax + 1 by omega)) hs_pos.le)
    have hax_sub : ax - 1 / (2 : ℝ) ^ L < (iMin : ℝ) * (1 / (2 : ℝ) ^ L) := floor_mul_inv_gt
    have hbx_add : ((iMax + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ L) ≤ bx + 1 / (2 : ℝ) ^ L :=
      floor_succ_mul_inv_le hbx_pos.le
    have hay_sub : ay - 1 / (2 : ℝ) ^ L < (jMin : ℝ) * (1 / (2 : ℝ) ^ L) := floor_mul_inv_gt
    have hby_add : ((jMax + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ L) ≤ by_ + 1 / (2 : ℝ) ^ L :=
      floor_succ_mul_inv_le hby_pos.le
    dsimp only [ax, bx, ay, by_] at hax_sub hbx_add hay_sub hby_add
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Key push-down ancestor property: if `s₁, s₂` lie in the open unit square with `|s₁| ≤ |s₂|`,
and `s₂` intersects a canonical square `c₁ ∈ 𝒞_{s₁}`, then `s₂` intersects some `c₂ ∈ 𝒞_{s₂}`
that contains `c₁` (i.e. `c₂.toPath <+: c₁.toPath`). -/
theorem exists_cover_ancestor {s₁ s₂ : Segment} (h1 : s₁.InOpenUnitSquareQs)
    (h2 : s₂.InOpenUnitSquareQs) (hlen : s₁.length ≤ s₂.length) {c₁ : CanonicalSquare}
    (hc₁ : c₁ ∈ coverCanonicalSquares s₁ h1) (hinter : (s₂.points ∩ c₁.toSet).Nonempty) :
    ∃ c₂ ∈ coverCanonicalSquares s₂ h2,
      (s₂.points ∩ c₂.toSet).Nonempty ∧ c₁.toSet ⊆ c₂.toSet ∧ c₂.toPath <+: c₁.toPath := by
  rcases hinter with ⟨p, hps₂, hpc₁⟩
  have hcov2 := (lemma_split_constant s₂ h2).2.2.2.1 (segment_points_subset_squareQs s₂ hps₂)
  rcases Set.mem_iUnion₂.mp hcov2 with ⟨c₂, hc₂, hpc₂⟩
  have hl1 := ((lemma_split_constant s₁ h1).2.2.1 c₁ hc₁).1
  have hl2 := ((lemma_split_constant s₂ h2).2.2.1 c₂ hc₂).1
  have hlev : c₂.level ≤ c₁.level := by
    rw [hl1, hl2]
    exact targetLevel_antitone
      ((Segment.isNonDegenerate_iff s₁).mp ((Segment.inOpenUnitSquareQs_iff s₁).mp h1).1)
      ((Segment.isNonDegenerate_iff s₂).mp ((Segment.inOpenUnitSquareQs_iff s₂).mp h2).1) hlen
  have hsub : c₁.toSet ⊆ c₂.toSet := CanonicalSquare.laminar ⟨p, hpc₁, hpc₂⟩ hlev
  exact ⟨c₂, hc₂, ⟨p, hps₂, hpc₂⟩, hsub, CanonicalSquare.toSet_subset_iff_isPrefix.mp hsub⟩

/-- Formalization note witness (Appendix A, `main.tex:708`): when the vertical and horizontal most
significant separators of a square `Q` have different levels `i ≠ j`, the exponent
`c = -⌈log₂(max(M_x, M_y))⌉` can satisfy `c < max(i, j)` (witnessed by `[0.05, 0.45] × [0.48, 0.88]`
where `i = 2`, `j = 1`, and `max = 0.38 ∈ (1/4, 1/2)` gives `c = 1 < 2`). -/
theorem appendixA_separator_level_note :
    IsMostSignificantSep1D (1 / 20 : ℝ) (9 / 20 : ℝ) 2 1 ∧
      IsMostSignificantSep1D (12 / 25 : ℝ) (22 / 25 : ℝ) 1 1 ∧
      (1 : ℝ) / (2 : ℝ) ^ 2 < (22 / 25 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 1 := by
  refine ⟨⟨by omega, ⟨0, rfl⟩, by norm_num, by norm_num, ?_⟩,
    ⟨by omega, ⟨0, rfl⟩, by norm_num, by norm_num, ?_⟩, by norm_num⟩
  · intro i' k' hi' hk' _ hhi
    by_contra hlt
    have hi1 : i' = 1 := by omega
    subst hi1
    rcases hk' with ⟨r, rfl⟩
    have hle : ((2 * r + 1 : ℕ) : ℝ) ≤ 9 / 10 := by linarith
    have hge : (1 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * r)
    linarith
  · intro i' _ hi' _ _ _
    omega

end Papers.arxiv_2211_07039
