module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, "Correlated Boolean Operators for Uncertainty Logic",
   arXiv:2207.10583, https://arxiv.org/abs/2207.10583, DOI:
   https://doi.org/10.1007/978-3-031-08971-8_64. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10583.TankPBoxModel

import Mathlib.Tactic

/-!
# Certified Binomial Tail Evaluators and Table 6 Knots (Section 5.2)

Provides kernel-certified natural-number pair (`ℕ × ℕ`) arithmetic bridged to `knLowerQ`,
`knLowerUpperQ`, and `knUpperLowerQ` for the pressure-tank p-box scenario in Section 5.2 (Table 6),
together with Abel summation bounds (`abel_sum_ge`) and the 22-knot mixed-dependence certificate
(`mixed_knots_certified`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_10583

/-! ### 1. Pure Natural-Number Rational Evaluators and Knot Data -/

private def nfNorm (n d : ℕ) : ℕ × ℕ :=
  let g := n.gcd d
  (n / g, d / g)

private def nfAdd (a b : ℕ × ℕ) : ℕ × ℕ := nfNorm (a.1 * b.2 + b.1 * a.2) (a.2 * b.2)
private def nfMul (a b : ℕ × ℕ) : ℕ × ℕ := nfNorm (a.1 * b.1) (a.2 * b.2)
private def nfPow (a : ℕ × ℕ) (k : ℕ) : ℕ × ℕ := (a.1 ^ k, a.2 ^ k)
private def nfInv (a : ℕ × ℕ) : ℕ × ℕ := (a.2, a.1)
private def nfOneSubMul (q : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.2 - min p.2 (q * p.1), p.2)

private def chooseN (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseN n k * (n - k) / (k + 1)

private def nfSumUpTo (f : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => nfAdd (nfSumUpTo f n) (f n)

private def nfOnePlusPowTrunc (q d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  nfSumUpTo (fun i ↦ nfMul (chooseN q i, 1) (nfPow p i)) (min (d + 1) (q + 1))

private def nfOneSubPowUpper (m chunks d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  nfPow (nfInv (nfOnePlusPowTrunc (m / chunks) d p)) chunks

private def nfOneSubPowLower (m chunks : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  nfMul (nfPow (nfOneSubMul (m / chunks) p) chunks) (nfOneSubMul (m % chunks) p)

private def nfKnTailUpper (m n chunks d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  nfSumUpTo
    (fun j ↦ nfMul (chooseN n j, 1) (nfMul (nfPow p j) (nfOneSubPowUpper (n - j) chunks d p)))
    m

private def nfKnTailLower (m n chunks : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  nfSumUpTo
    (fun j ↦ nfMul (chooseN n j, 1) (nfMul (nfPow p j) (nfOneSubPowLower (n - j) chunks p)))
    m

private def nfLe (a b : ℕ × ℕ) : Bool := decide (a.1 * b.2 ≤ b.1 * a.2)
private def nfLt (a b : ℕ × ℕ) : Bool := decide (a.1 * b.2 < b.1 * a.2)

private def allUpTo (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allUpTo p n && p n

private lemma allUpTo_eq_true {p : ℕ → Bool} {n : ℕ} :
    allUpTo p n = true → ∀ i < n, p i = true := by
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    simp only [allUpTo, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.1 i hlt
    · exact h.2

private def mixedKnotU_N : ℕ → ℕ
  | 0 => 6 | 1 => 9 | 2 => 12 | 3 => 15 | 4 => 18 | 5 => 21 | 6 => 24 | 7 => 27
  | 8 => 30 | 9 => 33 | 10 => 36 | 11 => 40 | 12 => 44 | 13 => 48 | 14 => 53 | 15 => 58
  | 16 => 64 | 17 => 70 | 18 => 78 | 19 => 88 | 20 => 102 | 21 => 125 | _ => 0

private def mixedKnotK_N : ℕ → ℕ
  | 0 => 76 | 1 => 73 | 2 => 71 | 3 => 69 | 4 => 67 | 5 => 65 | 6 => 63 | 7 => 62
  | 8 => 60 | 9 => 59 | 10 => 57 | 11 => 56 | 12 => 54 | 13 => 52 | 14 => 50 | 15 => 48
  | 16 => 46 | 17 => 44 | 18 => 41 | 19 => 38 | 20 => 34 | 21 => 28 | _ => 0

private def mixedKnotR2_N : ℕ → ℕ
  | 0 => 1194 | 1 => 1370 | 2 => 1525 | 3 => 1666 | 4 => 1796 | 5 => 1917
  | 6 => 2031 | 7 => 2139 | 8 => 2242 | 9 => 2340 | 10 => 2434 | 11 => 2554
  | 12 => 2669 | 13 => 2779 | 14 => 2911 | 15 => 3037 | 16 => 3181 | 17 => 3319
  | 18 => 3495 | 19 => 3703 | 20 => 3976 | 21 => 4388 | _ => 0

private def mixedKnotFu_N : ℕ → ℕ
  | 0 => 10329 | 1 => 22235 | 2 => 33617 | 3 => 44160 | 4 => 53664 | 5 => 61986
  | 6 => 69104 | 7 => 75085 | 8 => 80039 | 9 => 84098 | 10 => 87393 | 11 => 90810
  | 12 => 93343 | 13 => 95204 | 14 => 96837 | 15 => 97927 | 16 => 98760 | 17 => 99263
  | 18 => 99634 | 19 => 99849 | 20 => 99957 | 21 => 99994 | _ => 0

private def mixedKnotFk_N : ℕ → ℕ
  | 0 => 94437 | 1 => 93233 | 2 => 92304 | 3 => 91261 | 4 => 90093 | 5 => 88789
  | 6 => 87336 | 7 => 86551 | 8 => 84854 | 9 => 83939 | 10 => 81970 | 11 => 80913
  | 12 => 78646 | 13 => 76169 | 14 => 73473 | 15 => 70554 | 16 => 67406 | 17 => 64033
  | 18 => 58560 | 19 => 52631 | 20 => 44145 | 21 => 30789 | _ => 0

private def mixedKnotOkN (i : ℕ) : Bool :=
  let u := mixedKnotU_N i
  let k := mixedKnotK_N i
  let r2 := mixedKnotR2_N i
  let fu := mixedKnotFu_N i
  let fk := mixedKnotFk_N i
  let e4 := 10 * u + 35
  let sR := nfKnTailUpper 2 10000 8 5 (u, 100000)
  let sK1 := nfKnTailUpper 4 100000 8 5 (u, 100000)
  let sK2 := nfKnTailUpper 4 100000 8 5 (k, 1000000)
  decide (u ≤ 200) && decide (k ≤ 1000000) && decide (e4 ≤ 1000000) &&
  decide (e4 * (1000000 - e4) * 15 * 99985 ≤ 100000000 * r2 ^ 2) &&
  decide (100000 * k + e4 * 15 + 1500 * r2 + 550000 ≤ 10000000) &&
  decide (sR.1 ≤ sR.2) && decide (sK1.1 ≤ sK1.2) &&
  decide (fu * sR.2 * sK1.2 ≤ 100000 * (sR.2 - sR.1) * (sK1.2 - sK1.1)) &&
  decide (sK2.1 ≤ sK2.2) && decide (fk * sK2.2 ≤ 100000 * (sK2.2 - sK2.1))

private def mixedKnotAdjOkN (j : ℕ) : Bool :=
  decide (mixedKnotU_N j ≤ mixedKnotU_N (j + 1)) &&
  decide (mixedKnotFu_N j ≤ mixedKnotFu_N (j + 1)) &&
  decide (mixedKnotFk_N (j + 1) ≤ mixedKnotFk_N j)

private def sumUpToN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumUpToN f n + f n

private def mixedKnotAbelN : ℕ :=
  mixedKnotFu_N 0 * mixedKnotFk_N 0 +
    sumUpToN (fun j ↦ (mixedKnotFu_N (j + 1) - mixedKnotFu_N j) * mixedKnotFk_N (j + 1)) 21

private def mixedAllKnotsOkN : Bool :=
  allUpTo mixedKnotOkN 22 && allUpTo mixedKnotAdjOkN 21 &&
  decide (8800000000 ≤ mixedKnotAbelN)

noncomputable section

/-! ### 2. Soundness of `nf*` Evaluators -/

private noncomputable def nfVal (x : ℕ × ℕ) : ℝ := (x.1 : ℝ) / (x.2 : ℝ)

private lemma nfVal_nonneg (x : ℕ × ℕ) : 0 ≤ nfVal x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma nfNorm_pos {n d : ℕ} (hd : 0 < d) : 0 < (nfNorm n d).2 := by
  have hg : 0 < n.gcd d := Nat.gcd_pos_of_pos_right n hd
  exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right n d)) hg

private lemma nfVal_nfNorm {n d : ℕ} (hd : 0 < d) : nfVal (nfNorm n d) = (n : ℝ) / (d : ℝ) := by
  simp only [nfVal, nfNorm]
  have hg : 0 < n.gcd d := Nat.gcd_pos_of_pos_right n hd
  have hg_r : ((n.gcd d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  rw [Nat.cast_div (Nat.gcd_dvd_left n d) hg_r, Nat.cast_div (Nat.gcd_dvd_right n d) hg_r,
    div_div_div_cancel_right₀ hg_r]

private lemma nfAdd_pos {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (nfAdd a b).2 :=
  nfNorm_pos (Nat.mul_pos ha hb)

private lemma nfVal_nfAdd {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) :
    nfVal (nfAdd a b) = nfVal a + nfVal b := by
  rw [nfAdd, nfVal_nfNorm (Nat.mul_pos ha hb)]
  have ha' : (a.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  simp only [nfVal, Nat.cast_add, Nat.cast_mul]; field_simp

private lemma nfMul_pos {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (nfMul a b).2 :=
  nfNorm_pos (Nat.mul_pos ha hb)

private lemma nfVal_nfMul {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) :
    nfVal (nfMul a b) = nfVal a * nfVal b := by
  rw [nfMul, nfVal_nfNorm (Nat.mul_pos ha hb)]
  simp only [nfVal, Nat.cast_mul]; ring

private lemma nfPow_pos {a : ℕ × ℕ} (ha : 0 < a.2) (k : ℕ) : 0 < (nfPow a k).2 :=
  Nat.pow_pos ha

private lemma nfVal_nfPow (a : ℕ × ℕ) (k : ℕ) : nfVal (nfPow a k) = nfVal a ^ k := by
  simp [nfVal, nfPow, div_pow]

private lemma nfOneSubMul_pos (q : ℕ) {p : ℕ × ℕ} (hp : 0 < p.2) :
    0 < (nfOneSubMul q p).2 := hp

private lemma nfVal_nfOneSubMul (q : ℕ) {p : ℕ × ℕ} (hp : 0 < p.2) :
    nfVal (nfOneSubMul q p) = max 0 (1 - (q : ℝ) * nfVal p) := by
  have hp' : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hp_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp
  simp only [nfVal, nfOneSubMul]
  rw [Nat.cast_sub (min_le_left _ _), Nat.cast_min, Nat.cast_mul]
  rcases le_total (p.2 : ℝ) ((q : ℝ) * p.1) with h | h
  · rw [min_eq_left h, sub_self, zero_div, eq_comm, max_eq_left]
    have : 1 ≤ (q : ℝ) * (p.1 : ℝ) / p.2 := (one_le_div hp_pos).mpr h
    linarith [show (q : ℝ) * ((p.1 : ℝ) / p.2) = (q : ℝ) * p.1 / p.2 by ring]
  · rw [min_eq_right h, sub_div, div_self hp', eq_comm, max_eq_right]
    · ring
    · have : (q : ℝ) * (p.1 : ℝ) / p.2 ≤ 1 := (div_le_one hp_pos).mpr h
      linarith [show (q : ℝ) * ((p.1 : ℝ) / p.2) = (q : ℝ) * p.1 / p.2 by ring]

private lemma chooseN_eq_choose (n k : ℕ) : chooseN n k = n.choose k := by
  induction k with
  | zero => simp [chooseN]
  | succ k ih =>
    rw [chooseN, ih]
    exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos k) (Nat.choose_succ_right_eq n k).symm

private lemma sumUpToN_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    sumUpToN f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumUpToN]
  | succ n ih => rw [sumUpToN, ih, Finset.sum_range_succ]

private lemma nfSumUpTo_spec (f : ℕ → ℕ × ℕ) (hf : ∀ i, 0 < (f i).2) (n : ℕ) :
    0 < (nfSumUpTo f n).2 ∧ nfVal (nfSumUpTo f n) = ∑ i ∈ Finset.range n, nfVal (f i) := by
  induction n with
  | zero => simp [nfSumUpTo, nfVal]
  | succ n ih =>
    rw [nfSumUpTo, Finset.sum_range_succ]
    exact ⟨nfAdd_pos ih.1 (hf n), by rw [nfVal_nfAdd ih.1 (hf n), ih.2]⟩

private lemma nfOnePlusPowTrunc_spec (q d : ℕ) {p : ℕ × ℕ} (hp : 0 < p.2) :
    0 < (nfOnePlusPowTrunc q d p).2 ∧
    1 ≤ nfVal (nfOnePlusPowTrunc q d p) ∧
    nfVal (nfOnePlusPowTrunc q d p) =
      ∑ i ∈ Finset.range (min (d + 1) (q + 1)), (q.choose i : ℝ) * nfVal p ^ i := by
  have hspec := nfSumUpTo_spec (fun i ↦ nfMul (chooseN q i, 1) (nfPow p i))
    (fun i ↦ nfMul_pos Nat.one_pos (nfPow_pos hp i)) (min (d + 1) (q + 1))
  have hsum : nfVal (nfOnePlusPowTrunc q d p) =
      ∑ i ∈ Finset.range (min (d + 1) (q + 1)), (q.choose i : ℝ) * nfVal p ^ i := by
    rw [nfOnePlusPowTrunc, hspec.2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nfVal_nfMul Nat.one_pos (nfPow_pos hp i), nfVal_nfPow, chooseN_eq_choose]
    simp [nfVal]
  have hge1 : 1 ≤ nfVal (nfOnePlusPowTrunc q d p) := by
    rw [hsum]
    have h0 : 0 ∈ Finset.range (min (d + 1) (q + 1)) :=
      Finset.mem_range.mpr (lt_min (Nat.succ_pos _) (Nat.succ_pos _))
    calc (1 : ℝ) = (q.choose 0 : ℝ) * nfVal p ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range (min (d + 1) (q + 1)), (q.choose i : ℝ) * nfVal p ^ i :=
          Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (nfVal_nonneg p) i)) h0
  exact ⟨hspec.1, hge1, hsum⟩

private lemma nfOneSubPowUpper_spec (m chunks d : ℕ) {p : ℕ × ℕ} (hp : 0 < p.2)
    {pq : ℚ} (hpq : (pq : ℝ) = nfVal p) :
    0 < (nfOneSubPowUpper m chunks d p).2 ∧
    nfVal (nfOneSubPowUpper m chunks d p) = (oneSubPowUpperQ m chunks d pq : ℝ) := by
  have hT := nfOnePlusPowTrunc_spec (m / chunks) d hp
  have ht_pos : 0 < (nfOnePlusPowTrunc (m / chunks) d p).1 := by
    by_contra h0
    have hz : (nfOnePlusPowTrunc (m / chunks) d p).1 = 0 := by omega
    have hv : nfVal (nfOnePlusPowTrunc (m / chunks) d p) = 0 := by simp [nfVal, hz]
    linarith [hT.2.1]
  have hp_pos : 0 < (nfOneSubPowUpper m chunks d p).2 := nfPow_pos ht_pos chunks
  have htrunc_eq : nfVal (nfOnePlusPowTrunc (m / chunks) d p) =
      (onePlusPowTrunc (m / chunks) d pq : ℝ) := by
    rw [hT.2.2, onePlusPowTrunc_def, sumUpToQ_eq_sum_range]
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, chooseQ_eq_choose, hpq]
  have hval : nfVal (nfOneSubPowUpper m chunks d p) = (oneSubPowUpperQ m chunks d pq : ℝ) := by
    rw [nfOneSubPowUpper, nfVal_nfPow, oneSubPowUpperQ_def]
    have hinv : nfVal (nfInv (nfOnePlusPowTrunc (m / chunks) d p)) =
        1 / nfVal (nfOnePlusPowTrunc (m / chunks) d p) := by
      simp [nfVal, nfInv, one_div, inv_div]
    rw [hinv, htrunc_eq]
    push_cast; rfl
  exact ⟨hp_pos, hval⟩

private lemma nfOneSubPowLower_spec (m chunks : ℕ) {p : ℕ × ℕ} (hp : 0 < p.2)
    {pq : ℚ} (hpq : (pq : ℝ) = nfVal p) :
    0 < (nfOneSubPowLower m chunks p).2 ∧
    nfVal (nfOneSubPowLower m chunks p) = (oneSubPowLowerQ m chunks pq : ℝ) := by
  have h1 := nfPow_pos (nfOneSubMul_pos (m / chunks) hp) chunks
  have h2 := nfOneSubMul_pos (m % chunks) hp
  refine ⟨nfMul_pos h1 h2, ?_⟩
  rw [nfOneSubPowLower, nfVal_nfMul h1 h2, nfVal_nfPow,
    nfVal_nfOneSubMul (m / chunks) hp, nfVal_nfOneSubMul (m % chunks) hp,
    oneSubPowLowerQ_def, ← hpq]
  push_cast; rfl

private lemma nfKnTailUpper_spec (m n chunks d : ℕ) {p : ℕ × ℕ} (hp : 0 < p.2)
    {pq : ℚ} (hpq : (pq : ℝ) = nfVal p) :
    0 < (nfKnTailUpper m n chunks d p).2 ∧
    nfVal (nfKnTailUpper m n chunks d p) =
      (sumUpToQ (fun j ↦ chooseQ n j * pq ^ j * oneSubPowUpperQ (n - j) chunks d pq) m : ℝ) := by
  have hpow : ∀ j, 0 < (nfOneSubPowUpper (n - j) chunks d p).2 :=
    fun j ↦ (nfOneSubPowUpper_spec (n - j) chunks d hp hpq).1
  have hf : ∀ j, 0 < (nfMul (chooseN n j, 1)
      (nfMul (nfPow p j) (nfOneSubPowUpper (n - j) chunks d p))).2 :=
    fun j ↦ nfMul_pos Nat.one_pos (nfMul_pos (nfPow_pos hp j) (hpow j))
  have hs := nfSumUpTo_spec _ hf m
  refine ⟨hs.1, ?_⟩
  rw [nfKnTailUpper, hs.2, sumUpToQ_eq_sum_range, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nfVal_nfMul Nat.one_pos (nfMul_pos (nfPow_pos hp j) (hpow j)),
    nfVal_nfMul (nfPow_pos hp j) (hpow j), nfVal_nfPow, chooseN_eq_choose,
    (nfOneSubPowUpper_spec (n - j) chunks d hp hpq).2]
  simp only [nfVal, Nat.cast_one, div_one, Rat.cast_mul, Rat.cast_pow, chooseQ_eq_choose, hpq,
    mul_assoc]

private lemma nfKnTailLower_spec (m n chunks : ℕ) {p : ℕ × ℕ} (hp : 0 < p.2)
    {pq : ℚ} (hpq : (pq : ℝ) = nfVal p) :
    0 < (nfKnTailLower m n chunks p).2 ∧
    nfVal (nfKnTailLower m n chunks p) =
      (sumUpToQ (fun j ↦ chooseQ n j * pq ^ j * oneSubPowLowerQ (n - j) chunks pq) m : ℝ) := by
  have hpow : ∀ j, 0 < (nfOneSubPowLower (n - j) chunks p).2 :=
    fun j ↦ (nfOneSubPowLower_spec (n - j) chunks hp hpq).1
  have hf : ∀ j, 0 < (nfMul (chooseN n j, 1)
      (nfMul (nfPow p j) (nfOneSubPowLower (n - j) chunks p))).2 :=
    fun j ↦ nfMul_pos Nat.one_pos (nfMul_pos (nfPow_pos hp j) (hpow j))
  have hs := nfSumUpTo_spec _ hf m
  refine ⟨hs.1, ?_⟩
  rw [nfKnTailLower, hs.2, sumUpToQ_eq_sum_range, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nfVal_nfMul Nat.one_pos (nfMul_pos (nfPow_pos hp j) (hpow j)),
    nfVal_nfMul (nfPow_pos hp j) (hpow j), nfVal_nfPow, chooseN_eq_choose,
    (nfOneSubPowLower_spec (n - j) chunks hp hpq).2]
  simp only [nfVal, Nat.cast_one, div_one, Rat.cast_mul, Rat.cast_pow, chooseQ_eq_choose, hpq,
    mul_assoc]

private lemma nfLe_sound {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) (h : nfLe a b = true) :
    nfVal a ≤ nfVal b := by
  simp only [nfLe, decide_eq_true_eq] at h
  have h' : (a.1 : ℝ) * b.2 ≤ (b.1 : ℝ) * a.2 := by exact_mod_cast h
  rw [nfVal, nfVal, div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  exact h'

private lemma nfLt_sound {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) (h : nfLt a b = true) :
    nfVal a < nfVal b := by
  simp only [nfLt, decide_eq_true_eq] at h
  have h' : (a.1 : ℝ) * b.2 < (b.1 : ℝ) * a.2 := by exact_mod_cast h
  rw [nfVal, nfVal, div_lt_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  exact h'

private lemma knLowerQ_eq_one_sub_nf {k n chunks d : ℕ} {p : ℕ × ℕ} (hp : 0 < p.2)
    {pq : ℚ} (hpq : (pq : ℝ) = nfVal p) :
    (knLowerQ k n chunks d pq : ℝ) = 1 - nfVal (nfKnTailUpper (k + 1) n chunks d p) := by
  rw [(nfKnTailUpper_spec (k + 1) n chunks d hp hpq).2, knLowerQ_def]
  push_cast; rfl

private lemma knUpperLowerQ_eq_one_sub_nf {k n chunks d : ℕ} {p : ℕ × ℕ} (hp : 0 < p.2)
    {pq : ℚ} (hpq : (pq : ℝ) = nfVal p) :
    (knUpperLowerQ k n chunks d pq : ℝ) = 1 - nfVal (nfKnTailUpper k n chunks d p) := by
  rw [(nfKnTailUpper_spec k n chunks d hp hpq).2, knUpperLowerQ_def]
  push_cast; rfl

private lemma knLowerUpperQ_eq_one_sub_nf {k n chunks : ℕ} {p : ℕ × ℕ} (hp : 0 < p.2)
    {pq : ℚ} (hpq : (pq : ℝ) = nfVal p) :
    (knLowerUpperQ k n chunks pq : ℝ) = 1 - nfVal (nfKnTailLower (k + 1) n chunks p) := by
  rw [(nfKnTailLower_spec (k + 1) n chunks hp hpq).2, knLowerUpperQ_def]
  push_cast; rfl

/-! ### 3. Abel Summation & Certified Table 6 Numerical Bounds -/

private lemma abel_telescope_succ (h g : ℕ → ℝ) (m : ℕ) :
    h 0 * g 0 + ∑ i ∈ Finset.Ico 1 (m + 1), (h i - h (i - 1)) * g i =
      h m * g m + ∑ i ∈ Finset.range m, h i * (g i - g (i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega), Nat.add_sub_cancel, Finset.sum_range_succ]
    linarith

/-- Discrete Abel summation comparison for finite nondecreasing/nonincreasing sequences. -/
theorem abel_sum_ge {N : ℕ} (hN : 0 < N) (f F g : ℕ → ℝ)
    (hfg : ∀ i < N, f i ≤ F i) (hganti : ∀ i < N - 1, g (i + 1) ≤ g i) (hg0 : 0 ≤ g (N - 1)) :
    f 0 * g 0 + ∑ i ∈ Finset.Ico 1 N, (f i - f (i - 1)) * g i ≤
      F 0 * g 0 + ∑ i ∈ Finset.Ico 1 N, (F i - F (i - 1)) * g i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [abel_telescope_succ f g m, abel_telescope_succ F g m]
  refine add_le_add (mul_le_mul_of_nonneg_right (hfg m (by omega)) hg0)
    (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi' : i < m := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_right (hfg i (by omega)) (sub_nonneg.mpr (hganti i hi'))

/-- Independence lower tail certificate (`0.969 ≤ ...`) for Table 6. -/
theorem indep_knCBox_lower_969 :
    (969 / 1000 : ℝ) ≤ (knCBox 1 10000).lower (2 / 1000 : ℝ) +
      (knCBox 3 100000).lower (2 / 1000 : ℝ) +
      (knCBox 3 100000).lower (914 / 10000000 : ℝ) - 2 := by
  let s1 := nfKnTailUpper 2 10000 8 5 (2, 1000)
  let s2 := nfKnTailUpper 4 100000 8 5 (2, 1000)
  let s3 := nfKnTailUpper 4 100000 8 5 (914, 10000000)
  have h1 := nfKnTailUpper_spec 2 10000 8 5 (p := (2, 1000)) (Nat.succ_pos _) (pq := 2 / 1000)
    (by norm_num [nfVal])
  have h2 := nfKnTailUpper_spec 4 100000 8 5 (p := (2, 1000)) (Nat.succ_pos _) (pq := 2 / 1000)
    (by norm_num [nfVal])
  have h3 := nfKnTailUpper_spec 4 100000 8 5 (p := (914, 10000000)) (Nat.succ_pos _)
    (pq := 914 / 10000000) (by norm_num [nfVal])
  have hle := nfLe_sound (nfAdd_pos h1.1 (nfAdd_pos h2.1 h3.1)) (Nat.succ_pos _)
    (by decide : nfLe (nfAdd s1 (nfAdd s2 s3)) (31, 1000) = true)
  rw [nfVal_nfAdd h1.1 (nfAdd_pos h2.1 h3.1), nfVal_nfAdd h2.1 h3.1] at hle
  have he1 := knLowerQ_eq_one_sub_nf (k := 1) (n := 10000) (chunks := 8) (d := 5)
    (p := (2, 1000)) (Nat.succ_pos _) (pq := 2 / 1000) (by norm_num [nfVal])
  have he2 := knLowerQ_eq_one_sub_nf (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (p := (2, 1000)) (Nat.succ_pos _) (pq := 2 / 1000) (by norm_num [nfVal])
  have he3 := knLowerQ_eq_one_sub_nf (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (p := (914, 10000000)) (Nat.succ_pos _) (pq := 914 / 10000000) (by norm_num [nfVal])
  have kb1 := knLowerQ_le_knCBox_lower (k := 1) (n := 10000) (chunks := 8) (d := 5)
    (by decide) (p := 2 / 1000) (by norm_num) (by norm_num)
  have kb2 := knLowerQ_le_knCBox_lower (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (by decide) (p := 2 / 1000) (by norm_num) (by norm_num)
  have kb3 := knLowerQ_le_knCBox_lower (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (by decide) (p := 914 / 10000000) (by norm_num) (by norm_num)
  have hv : nfVal (31, 1000) = (31 / 1000 : ℝ) := by norm_num [nfVal]
  push_cast at kb1 kb2 kb3
  linarith

/-- Unconditional mixed-dependence tail certificate (`0.70 ≤ ...`) for Table 6. -/
theorem mixed_dep_knCBox_lower_70 :
    (70 / 100 : ℝ) ≤ (knCBox 1 10000).lower (5 / 10000 : ℝ) +
      (knCBox 3 100000).lower (5 / 10000 : ℝ) +
      (knCBox 3 100000).lower (51 / 1000000 : ℝ) - 2 := by
  let s1 := nfKnTailUpper 2 10000 8 5 (5, 10000)
  let s2 := nfKnTailUpper 4 100000 8 5 (5, 10000)
  let s3 := nfKnTailUpper 4 100000 8 5 (51, 1000000)
  have h1 := nfKnTailUpper_spec 2 10000 8 5 (p := (5, 10000)) (Nat.succ_pos _) (pq := 5 / 10000)
    (by norm_num [nfVal])
  have h2 := nfKnTailUpper_spec 4 100000 8 5 (p := (5, 10000)) (Nat.succ_pos _) (pq := 5 / 10000)
    (by norm_num [nfVal])
  have h3 := nfKnTailUpper_spec 4 100000 8 5 (p := (51, 1000000)) (Nat.succ_pos _)
    (pq := 51 / 1000000) (by norm_num [nfVal])
  have hle := nfLe_sound (nfAdd_pos h1.1 (nfAdd_pos h2.1 h3.1)) (Nat.succ_pos _)
    (by decide : nfLe (nfAdd s1 (nfAdd s2 s3)) (30, 100) = true)
  rw [nfVal_nfAdd h1.1 (nfAdd_pos h2.1 h3.1), nfVal_nfAdd h2.1 h3.1] at hle
  have he1 := knLowerQ_eq_one_sub_nf (k := 1) (n := 10000) (chunks := 8) (d := 5)
    (p := (5, 10000)) (Nat.succ_pos _) (pq := 5 / 10000) (by norm_num [nfVal])
  have he2 := knLowerQ_eq_one_sub_nf (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (p := (5, 10000)) (Nat.succ_pos _) (pq := 5 / 10000) (by norm_num [nfVal])
  have he3 := knLowerQ_eq_one_sub_nf (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (p := (51, 1000000)) (Nat.succ_pos _) (pq := 51 / 1000000) (by norm_num [nfVal])
  have kb1 := knLowerQ_le_knCBox_lower (k := 1) (n := 10000) (chunks := 8) (d := 5)
    (by decide) (p := 5 / 10000) (by norm_num) (by norm_num)
  have kb2 := knLowerQ_le_knCBox_lower (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (by decide) (p := 5 / 10000) (by norm_num) (by norm_num)
  have kb3 := knLowerQ_le_knCBox_lower (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (by decide) (p := 51 / 1000000) (by norm_num) (by norm_num)
  have hv : nfVal (30, 100) = (30 / 100 : ℝ) := by norm_num [nfVal]
  push_cast at kb1 kb2 kb3
  linarith

/-- Upper-witness binomial product certificate (`0.995 ≤ ...`) for Table 6. -/
theorem witness_knCBox_upper_995 :
    (995 / 1000 : ℝ) ≤ (knCBox 1 10000).upper (2 / 1000 : ℝ) *
      ((knCBox 3 100000).upper (2 / 1000 : ℝ) * (knCBox 3 100000).upper (94 / 1000000 : ℝ)) := by
  let s1 := nfKnTailUpper 1 10000 8 5 (2, 1000)
  let s2 := nfKnTailUpper 3 100000 8 5 (2, 1000)
  let s3 := nfKnTailUpper 3 100000 8 5 (94, 1000000)
  have h1 := nfKnTailUpper_spec 1 10000 8 5 (p := (2, 1000)) (Nat.succ_pos _) (pq := 2 / 1000)
    (by norm_num [nfVal])
  have h2 := nfKnTailUpper_spec 3 100000 8 5 (p := (2, 1000)) (Nat.succ_pos _) (pq := 2 / 1000)
    (by norm_num [nfVal])
  have h3 := nfKnTailUpper_spec 3 100000 8 5 (p := (94, 1000000)) (Nat.succ_pos _)
    (pq := 94 / 1000000) (by norm_num [nfVal])
  have hle := nfLe_sound (nfAdd_pos h1.1 (nfAdd_pos h2.1 h3.1)) (Nat.succ_pos _)
    (by decide : nfLe (nfAdd s1 (nfAdd s2 s3)) (5, 1000) = true)
  rw [nfVal_nfAdd h1.1 (nfAdd_pos h2.1 h3.1), nfVal_nfAdd h2.1 h3.1] at hle
  have he1 := knUpperLowerQ_eq_one_sub_nf (k := 1) (n := 10000) (chunks := 8) (d := 5)
    (p := (2, 1000)) (Nat.succ_pos _) (pq := 2 / 1000) (by norm_num [nfVal])
  have he2 := knUpperLowerQ_eq_one_sub_nf (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (p := (2, 1000)) (Nat.succ_pos _) (pq := 2 / 1000) (by norm_num [nfVal])
  have he3 := knUpperLowerQ_eq_one_sub_nf (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (p := (94, 1000000)) (Nat.succ_pos _) (pq := 94 / 1000000) (by norm_num [nfVal])
  have kb1 := knUpperLowerQ_le_knCBox_upper (k := 1) (n := 10000) (chunks := 8) (d := 5)
    (by decide) (by decide) (p := 2 / 1000) (by norm_num) (by norm_num)
  have kb2 := knUpperLowerQ_le_knCBox_upper (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (by decide) (by decide) (p := 2 / 1000) (by norm_num) (by norm_num)
  have kb3 := knUpperLowerQ_le_knCBox_upper (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (by decide) (by decide) (p := 94 / 1000000) (by norm_num) (by norm_num)
  have hb1 := (isUnitProbBox_def _).mp (isUnitProbBox_knCBox (k := 1) (n := 10000) (by decide))
  have hb3 := (isUnitProbBox_def _).mp (isUnitProbBox_knCBox (k := 3) (n := 100000) (by decide))
  have u1 := hb1.2.2.mem_Icc (2 / 1000)
  have u2 := hb3.2.2.mem_Icc (2 / 1000)
  have u3 := hb3.2.2.mem_Icc (94 / 1000000)
  have u23_le : (knCBox 3 100000).upper (2 / 1000) * (knCBox 3 100000).upper (94 / 1000000) ≤ 1 :=
    (mul_le_mul_of_nonneg_left u3.2 u2.1).trans (by linarith [u2.2])
  have h23 : (knCBox 3 100000).upper (2 / 1000) + (knCBox 3 100000).upper (94 / 1000000) - 1 ≤
      (knCBox 3 100000).upper (2 / 1000) * (knCBox 3 100000).upper (94 / 1000000) := by
    nlinarith [u2.1, u2.2, u3.1, u3.2]
  have h123 : (knCBox 1 10000).upper (2 / 1000) +
      (knCBox 3 100000).upper (2 / 1000) * (knCBox 3 100000).upper (94 / 1000000) - 1 ≤
      (knCBox 1 10000).upper (2 / 1000) *
        ((knCBox 3 100000).upper (2 / 1000) * (knCBox 3 100000).upper (94 / 1000000)) := by
    nlinarith [u1.1, u1.2, mul_nonneg u2.1 u3.1, u23_le]
  have hv : nfVal (5, 1000) = (5 / 1000 : ℝ) := by norm_num [nfVal]
  push_cast at kb1 kb2 kb3
  linarith

/-- Lower-tail upper bounds for the antithetic quantile witness (`pboxScenario_unknown_table6`). -/
theorem antithetic_knCBox_lower_certs :
    (knCBox 3 100000).lower (6 / 100000 : ℝ) < 89 / 100 ∧
    (knCBox 1 10000).lower (44 / 1000000 : ℝ) < 11 / 100 ∧
    (knCBox 3 100000).lower (16 / 1000000 : ℝ) < 11 / 100 := by
  have hlt1 : nfLt (11, 100) (nfKnTailLower 4 100000 64 (3, 50000)) = true := by decide
  have hlt2 : nfLt (89, 100) (nfKnTailLower 2 10000 64 (11, 250000)) = true := by decide
  have hlt3 : nfLt (89, 100) (nfKnTailLower 4 100000 64 (1, 62500)) = true := by decide
  refine ⟨?_, ?_, ?_⟩
  · have h1 := knCBox_lower_le_knLowerUpperQ (k := 3) (n := 100000) (chunks := 64)
      (by decide) (p := 6 / 100000) (by norm_num) (by norm_num)
    have h2 := nfLt_sound (Nat.succ_pos _)
      (nfKnTailLower_spec 4 100000 64 (p := (3, 50000)) (Nat.succ_pos _) (pq := 6 / 100000)
        (by norm_num [nfVal])).1 hlt1
    have h3 := knLowerUpperQ_eq_one_sub_nf (k := 3) (n := 100000) (chunks := 64)
      (p := (3, 50000)) (Nat.succ_pos _) (pq := 6 / 100000) (by norm_num [nfVal])
    have hv : nfVal (11, 100) = (11 / 100 : ℝ) := by norm_num [nfVal]
    push_cast at h1 h3; linarith
  · have h1 := knCBox_lower_le_knLowerUpperQ (k := 1) (n := 10000) (chunks := 64)
      (by decide) (p := 44 / 1000000) (by norm_num) (by norm_num)
    have h2 := nfLt_sound (Nat.succ_pos _)
      (nfKnTailLower_spec 2 10000 64 (p := (11, 250000)) (Nat.succ_pos _) (pq := 44 / 1000000)
        (by norm_num [nfVal])).1 hlt2
    have h3 := knLowerUpperQ_eq_one_sub_nf (k := 1) (n := 10000) (chunks := 64)
      (p := (11, 250000)) (Nat.succ_pos _) (pq := 44 / 1000000) (by norm_num [nfVal])
    have hv : nfVal (89, 100) = (89 / 100 : ℝ) := by norm_num [nfVal]
    push_cast at h1 h3; linarith
  · have h1 := knCBox_lower_le_knLowerUpperQ (k := 3) (n := 100000) (chunks := 64)
      (by decide) (p := 16 / 1000000) (by norm_num) (by norm_num)
    have h2 := nfLt_sound (Nat.succ_pos _)
      (nfKnTailLower_spec 4 100000 64 (p := (1, 62500)) (Nat.succ_pos _) (pq := 16 / 1000000)
        (by norm_num [nfVal])).1 hlt3
    have h3 := knLowerUpperQ_eq_one_sub_nf (k := 3) (n := 100000) (chunks := 64)
      (p := (1, 62500)) (Nat.succ_pos _) (pq := 16 / 1000000) (by norm_num [nfVal])
    have hv : nfVal (89, 100) = (89 / 100 : ℝ) := by norm_num [nfVal]
    push_cast at h1 h3; linarith

private lemma mixedKnotOkN_spec {i : ℕ} (h : mixedKnotOkN i = true) :
    let u : ℝ := (mixedKnotU_N i : ℝ) / 100000
    let k : ℝ := (mixedKnotK_N i : ℝ) / 1000000
    let r2 : ℚ := (mixedKnotR2_N i : ℚ) / 10000000
    let fu : ℝ := (mixedKnotFu_N i : ℝ) / 100000
    let fk : ℝ := (mixedKnotFk_N i : ℝ) / 100000
    0 ≤ u ∧ u ≤ 1 / 500 ∧ 0 ≤ k ∧ k ≤ 1 / 10000 ∧ 0 ≤ (r2 : ℝ) ∧
    (u + tankS1Hi) * (1 - (u + tankS1Hi)) * tankSHi * (1 - tankSHi) ≤ (r2 : ℝ) ^ 2 ∧
    k + (u + tankS1Hi) * tankSHi + (3 / 20 : ℝ) * r2 + tankTHi ≤ 1 / 10000 ∧
    0 ≤ (knCBox 1 10000).lower u ∧ 0 ≤ (knCBox 3 100000).lower u ∧
    fu ≤ (knCBox 1 10000).lower u * (knCBox 3 100000).lower u ∧
    fk ≤ (knCBox 3 100000).lower k := by
  simp only [mixedKnotOkN, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, _hk1⟩, he4⟩, hrad⟩, hsum⟩, hsR1⟩, hsK1⟩, hfu⟩, hsK2⟩, hfk⟩
  let uN := mixedKnotU_N i
  let kN := mixedKnotK_N i
  let r2N := mixedKnotR2_N i
  let fuN := mixedKnotFu_N i
  let fkN := mixedKnotFk_N i
  let sR := nfKnTailUpper 2 10000 8 5 (uN, 100000)
  let sK1 := nfKnTailUpper 4 100000 8 5 (uN, 100000)
  let sK2 := nfKnTailUpper 4 100000 8 5 (kN, 1000000)
  have hsR_pos : 0 < sR.2 := (nfKnTailUpper_spec 2 10000 8 5 (p := (uN, 100000))
    (Nat.succ_pos _) (pq := (uN : ℚ) / 100000) (by push_cast; rfl)).1
  have hsK1_pos : 0 < sK1.2 := (nfKnTailUpper_spec 4 100000 8 5 (p := (uN, 100000))
    (Nat.succ_pos _) (pq := (uN : ℚ) / 100000) (by push_cast; rfl)).1
  have hsK2_pos : 0 < sK2.2 := (nfKnTailUpper_spec 4 100000 8 5 (p := (kN, 1000000))
    (Nat.succ_pos _) (pq := (kN : ℚ) / 1000000) (by push_cast; rfl)).1
  have heR := knLowerQ_eq_one_sub_nf (k := 1) (n := 10000) (chunks := 8) (d := 5)
    (p := (uN, 100000)) (Nat.succ_pos _) (pq := (uN : ℚ) / 100000) (by push_cast; rfl)
  have heK1 := knLowerQ_eq_one_sub_nf (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (p := (uN, 100000)) (Nat.succ_pos _) (pq := (uN : ℚ) / 100000) (by push_cast; rfl)
  have heK2 := knLowerQ_eq_one_sub_nf (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (p := (kN, 1000000)) (Nat.succ_pos _) (pq := (kN : ℚ) / 1000000) (by push_cast; rfl)
  have h1sR : (0 : ℝ) ≤ 1 - nfVal sR := by
    rw [nfVal, sub_nonneg, div_le_one (Nat.cast_pos.mpr hsR_pos)]; exact_mod_cast hsR1
  have h1sK1 : (0 : ℝ) ≤ 1 - nfVal sK1 := by
    rw [nfVal, sub_nonneg, div_le_one (Nat.cast_pos.mpr hsK1_pos)]; exact_mod_cast hsK1
  have h1sK2 : (0 : ℝ) ≤ 1 - nfVal sK2 := by
    rw [nfVal, sub_nonneg, div_le_one (Nat.cast_pos.mpr hsK2_pos)]; exact_mod_cast hsK2
  have hfu_le : ((fuN : ℝ) / 100000) ≤ (1 - nfVal sR) * (1 - nfVal sK1) := by
    have hq : (fuN : ℝ) * sR.2 * sK1.2 ≤
        100000 * ((sR.2 : ℝ) - sR.1) * ((sK1.2 : ℝ) - sK1.1) := by
      rw [← Nat.cast_sub hsR1, ← Nat.cast_sub hsK1]
      exact_mod_cast hfu
    have hdR : (0 : ℝ) < sR.2 := Nat.cast_pos.mpr hsR_pos
    have hdK1 : (0 : ℝ) < sK1.2 := Nat.cast_pos.mpr hsK1_pos
    rw [nfVal, nfVal]
    calc (fuN : ℝ) / 100000
        ≤ (((sR.2 : ℝ) - sR.1) * ((sK1.2 : ℝ) - sK1.1)) / (sR.2 * sK1.2) := by
          rw [div_le_div_iff₀ (by norm_num) (mul_pos hdR hdK1)]; linarith
      _ = ((sR.2 : ℝ) - sR.1) / sR.2 * (((sK1.2 : ℝ) - sK1.1) / sK1.2) := by
          rw [div_mul_div_comm]
      _ = (1 - (sR.1 : ℝ) / sR.2) * (1 - (sK1.1 : ℝ) / sK1.2) := by
          rw [sub_div, sub_div, div_self hdR.ne', div_self hdK1.ne']
  have hfk_le : ((fkN : ℝ) / 100000) ≤ 1 - nfVal sK2 := by
    have hq : (fkN : ℝ) * sK2.2 ≤ 100000 * ((sK2.2 : ℝ) - sK2.1) := by
      rw [← Nat.cast_sub hsK2]; exact_mod_cast hfk
    have hdK2 : (0 : ℝ) < sK2.2 := Nat.cast_pos.mpr hsK2_pos
    rw [nfVal]
    calc (fkN : ℝ) / 100000 ≤ ((sK2.2 : ℝ) - sK2.1) / sK2.2 := by
          rw [div_le_div_iff₀ (by norm_num) hdK2]; linarith
      _ = 1 - (sK2.1 : ℝ) / sK2.2 := by rw [sub_div, div_self hdK2.ne']
  have hrad_r : ((uN : ℝ) / 100000 + tankS1Hi) *
      (1 - ((uN : ℝ) / 100000 + tankS1Hi)) * tankSHi * (1 - tankSHi) ≤
      (((r2N : ℚ) / 10000000 : ℚ) : ℝ) ^ 2 := by
    have hq : ((10 * uN + 35 : ℕ) : ℝ) * ((1000000 - (10 * uN + 35) : ℕ) : ℝ) * 15 * 99985 ≤
        100000000 * (r2N : ℝ) ^ 2 := by exact_mod_cast hrad
    rw [Nat.cast_sub he4, Nat.cast_add, Nat.cast_mul] at hq
    push_cast at hq ⊢
    rw [tankS1Hi_def, tankSHi_def]
    linarith
  have hsum_r : (kN : ℝ) / 1000000 + ((uN : ℝ) / 100000 + tankS1Hi) * tankSHi +
      (3 / 20 : ℝ) * (((r2N : ℚ) / 10000000 : ℚ) : ℝ) + tankTHi ≤ 1 / 10000 := by
    have hq : 100000 * (kN : ℝ) + (10 * (uN : ℝ) + 35) * 15 + 1500 * (r2N : ℝ) + 550000 ≤
        10000000 := by exact_mod_cast hsum
    rw [tankS1Hi_def, tankSHi_def, tankTHi_def]; push_cast; linarith
  have hu_le200 : (uN : ℝ) ≤ 200 := by exact_mod_cast hu
  have hk_sum : (kN : ℝ) ≤ 100 := by
    have hq : 100000 * (kN : ℝ) + (10 * (uN : ℝ) + 35) * 15 + 1500 * (r2N : ℝ) + 550000 ≤
        10000000 := by exact_mod_cast hsum
    have hu0 : (0 : ℝ) ≤ uN := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r2N := Nat.cast_nonneg _
    linarith
  have hqR_lo := knLowerQ_le_knCBox_lower (k := 1) (n := 10000) (chunks := 8) (d := 5)
    (by decide) (p := (uN : ℚ) / 100000) (by positivity) (by push_cast; linarith)
  have hqK1_lo := knLowerQ_le_knCBox_lower (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (by decide) (p := (uN : ℚ) / 100000) (by positivity) (by push_cast; linarith)
  have hqK2_lo := knLowerQ_le_knCBox_lower (k := 3) (n := 100000) (chunks := 8) (d := 5)
    (by decide) (p := (kN : ℚ) / 1000000) (by positivity) (by push_cast; linarith)
  push_cast at hqR_lo hqK1_lo hqK2_lo heR heK1 heK2
  have hR_nn : 0 ≤ (knCBox 1 10000).lower ((uN : ℝ) / 100000) := by linarith
  have hK1_nn : 0 ≤ (knCBox 3 100000).lower ((uN : ℝ) / 100000) := by linarith
  refine ⟨by positivity, by linarith, by positivity, by linarith, by positivity, hrad_r, hsum_r,
    hR_nn, hK1_nn, ?_, by linarith⟩
  calc ((fuN : ℝ) / 100000) ≤ (1 - nfVal sR) * (1 - nfVal sK1) := hfu_le
    _ = (knLowerQ 1 10000 8 5 ((uN : ℚ) / 100000) : ℝ) *
          (knLowerQ 3 100000 8 5 ((uN : ℚ) / 100000) : ℝ) := by rw [heR, heK1]
    _ ≤ (knCBox 1 10000).lower ((uN : ℝ) / 100000) *
          (knCBox 3 100000).lower ((uN : ℝ) / 100000) :=
        mul_le_mul hqR_lo hqK1_lo (by linarith) hR_nn

/-- Certified 22-knot Abel summation witness for the mixed-dependence p-box bound `0.88 ≤ ...`
in Table 6 (`samplepaper.tex:495-505`). -/
theorem mixed_knots_certified :
    ∃ (u k fu fk : ℕ → ℝ) (r2 : ℕ → ℚ),
      (∀ i j : ℕ, i ≤ j → j < 22 → u i ≤ u j) ∧
      (∀ i < 21, fk (i + 1) ≤ fk i) ∧
      (0 ≤ fk 21) ∧
      (∀ i < 22,
        0 ≤ u i ∧ u i ≤ 1 / 500 ∧ 0 ≤ k i ∧ k i ≤ 1 / 10000 ∧ 0 ≤ (r2 i : ℝ) ∧
        (u i + tankS1Hi) * (1 - (u i + tankS1Hi)) * tankSHi * (1 - tankSHi) ≤ (r2 i : ℝ) ^ 2 ∧
        k i + (u i + tankS1Hi) * tankSHi + (3 / 20 : ℝ) * r2 i + tankTHi ≤ 1 / 10000 ∧
        0 ≤ (knCBox 1 10000).lower (u i) ∧ 0 ≤ (knCBox 3 100000).lower (u i) ∧
        fu i ≤ (knCBox 1 10000).lower (u i) * (knCBox 3 100000).lower (u i) ∧
        fk i ≤ (knCBox 3 100000).lower (k i)) ∧
      ((88 / 100 : ℝ) ≤ fu 0 * fk 0 + ∑ i ∈ Finset.Ico 1 22, (fu i - fu (i - 1)) * fk i) := by
  have hknots_ok : mixedAllKnotsOkN = true := by decide
  simp only [mixedAllKnotsOkN, Bool.and_eq_true, decide_eq_true_eq] at hknots_ok
  have h_each := allUpTo_eq_true hknots_ok.1.1
  have h_adj := allUpTo_eq_true hknots_ok.1.2
  let u : ℕ → ℝ := fun i ↦ (mixedKnotU_N i : ℝ) / 100000
  let k : ℕ → ℝ := fun i ↦ (mixedKnotK_N i : ℝ) / 1000000
  let r2 : ℕ → ℚ := fun i ↦ (mixedKnotR2_N i : ℚ) / 10000000
  let fu : ℕ → ℝ := fun i ↦ (mixedKnotFu_N i : ℝ) / 100000
  let fk : ℕ → ℝ := fun i ↦ (mixedKnotFk_N i : ℝ) / 100000
  refine ⟨u, k, fu, fk, r2, ?_, ?_, ?_, fun i hi ↦ mixedKnotOkN_spec (h_each i hi), ?_⟩
  · intro i j hij hj
    induction hij with
    | refl => exact le_rfl
    | @step m hm ih =>
      have hadj := h_adj m (by omega)
      simp only [mixedKnotAdjOkN, Bool.and_eq_true, decide_eq_true_eq] at hadj
      refine (ih (by omega)).trans ?_
      have hqm : (mixedKnotU_N m : ℝ) ≤ mixedKnotU_N (m + 1) := by exact_mod_cast hadj.1.1
      dsimp only [u]; linarith
  · intro i hi
    have hadj := h_adj i hi
    simp only [mixedKnotAdjOkN, Bool.and_eq_true, decide_eq_true_eq] at hadj
    have hqm : (mixedKnotFk_N (i + 1) : ℝ) ≤ mixedKnotFk_N i := by exact_mod_cast hadj.2
    dsimp only [fk]; linarith
  · dsimp only [fk]; positivity
  · have h_abel_q : (88 : ℝ) / 100 ≤ (mixedKnotAbelN : ℝ) / 10000000000 := by
      have hq : (8800000000 : ℝ) ≤ mixedKnotAbelN := by exact_mod_cast hknots_ok.2
      linarith
    have habel_eq : (mixedKnotAbelN : ℝ) / 10000000000 = fu 0 * fk 0 +
        ∑ i ∈ Finset.Ico 1 22, (fu i - fu (i - 1)) * fk i := by
      have hfu_adj : ∀ j ∈ Finset.range 21, mixedKnotFu_N j ≤ mixedKnotFu_N (j + 1) := by
        intro j hj
        have hadj := h_adj j (Finset.mem_range.mp hj)
        simp only [mixedKnotAdjOkN, Bool.and_eq_true, decide_eq_true_eq] at hadj
        exact hadj.1.2
      rw [mixedKnotAbelN, sumUpToN_eq_sum_range, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
        add_div, Finset.sum_div, Finset.sum_Ico_eq_sum_range]
      congr 1
      · dsimp only [fu, fk]; ring
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle := hfu_adj j hj
        rw [Nat.cast_mul, Nat.cast_sub hle]
        dsimp only [fu, fk]
        rw [add_comm 1 j, Nat.add_sub_cancel]
        ring
    linarith

end

end Papers.arxiv_2207_10583
