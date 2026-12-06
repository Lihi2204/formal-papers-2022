module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On some nested floor functions
   and their jump discontinuities", arXiv:2203.16333 (v1), https://arxiv.org/abs/2203.16333.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16333.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump Discontinuities of $f_1$ and $f_2$

Formalization of Section 3 (through Subsection 3.1) of Luca Onnis,
*"On some nested floor functions and their jump discontinuities"* (`arXiv:2203.16333v1`).

## Main declarations

- `Papers.arxiv_2203_16333.tendsto_nestedFloor_nhdsGT_nat`: right-hand limit
  $\lim_{x \to k^+} f_n(x) = k^n$ for all $k \ge 1$ and $n \ge 1$.
- `Papers.arxiv_2203_16333.jumpLength_nestedFloor_nat`: jump length
  $|J(k, f_n)| = \frac{k^n - 1}{k - 1}$ for $k \ge 2$ and $n \ge 1$ (with
  `jumpLength_nestedFloor_one` giving $|J(1, f_n)| = 1$ and
  `jumpLength_nestedFloor_nat_one_ne` refuting the literal formula at $k = 1$).
- `Papers.arxiv_2203_16333.discontSet_one_eq`: Section 3 Remark identifying
  $P(f_1) = \mathbb{Z}^+$ with jump $1$ at every point.
- `Papers.arxiv_2203_16333.discontSet_two_eq`: Theorem `t4`, identifying
  $P(f_2) = \bigcup_{k=1}^{\infty} \bigcup_{r=0}^{k-1} \{k + r/k\}$ and its jump lengths.
- `Papers.arxiv_2203_16333.discontSetIco_two_four_five`: explicit classification and jump
  limits for $P(4, 5, f_2) = \{4, 17/4, 9/2, 19/4\}$.
- `Papers.arxiv_2203_16333.mk_discontSet_two_eq_aleph0` and
  `Papers.arxiv_2203_16333.finite_and_ncard_discontSetIco_two_one_h`: Subsection 3.1 results
  proving $\#P(f_2) = \aleph_0$ and $|P(1, h, f_2)| = \frac{h(h-1)}{2}$ for $h \ge 1$.

## Source correspondence

- `main.tex` lines 193–200: `tendsto_nestedFloor_nhdsGT_nat`, `tendsto_nestedFloor_nhdsLT_one`,
  `nat_mem_discontSet`, `jumpLength_nestedFloor_nat`, `jumpLength_nestedFloor_one`, and
  `jumpLength_nestedFloor_nat_one_ne`.
- `main.tex` lines 201–208: `tendsto_nestedFloor_two_ten_thirds`.
- `main.tex` lines 223–232 (Remark): `discontSet_one_eq` and `jump_nestedFloor_one_nat`.
- `main.tex` lines 233–346: `nestedFloor_two_eq_on_Ico`,
  `jumpLength_nestedFloor_two_nat`, `jumpLength_nestedFloor_two_nat_one_ne`,
  `jumpLength_nestedFloor_two_rat`, `discontSet_two_eq`, and `discontSet_two_eq_iUnion_Ico`.
- `main.tex` lines 251–277 (Examples): `discontSetIco_two_four_five`.
- `main.tex` lines 347–359 (Subsection 3.1): `countable_discontSet_two`,
  `infinite_discontSet_two`, `mk_discontSet_two_eq_aleph0`, and
  `finite_and_ncard_discontSetIco_two_one_h`.

## Formalization Notes

In `main.tex` lines 195–199 and Theorem `t4` line 244, the left-hand limit formula and jump
formulas $|J(k, f_n)| = \frac{k^n - 1}{k - 1}$ and $|J(k, f_2)| = k + 1$ are stated for all
$k \in \mathbb{Z}^+$, whereas at $k = 1$ the denominator $k - 1$ vanishes,
$\lim_{x \to 1^-} f_n(x) = 0$, and the actual jump is $|J(1, f_n)| = 1 - 0 = 1$. Both the
sharp $k \ge 2$ formulas and the $k = 1$ boundary values and counterexamples are proved here;
see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_16333

open Filter Topology

/-! ### Right-hand limits and jumps at positive integers -/

/-- Constant value of `nestedFloor n` on `[k, k + 1 / k ^ n)` for integers `k ≥ 1` and `n ≥ 1`. -/
theorem nestedFloor_eq_pow_on_Ico_right {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∀ x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1 / (k : ℝ) ^ n),
      nestedFloor n x = ((k ^ n : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero =>
    intro x hx
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hinv_le : 1 / (k : ℝ) ^ 1 ≤ 1 := by
      rw [pow_one, div_le_one hk_pos]
      exact Nat.one_le_cast.mpr hk
    have hx2 : x < (k : ℝ) + 1 := by
      have : x < (k : ℝ) + 1 / (k : ℝ) ^ 1 := hx.2
      linarith
    rw [pow_one, nestedFloor_one]
    exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx.1, by exact_mod_cast hx2⟩
  | succ m ih =>
    intro x hx
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hpow_le : (k : ℝ) ^ (m + 1) ≤ (k : ℝ) ^ (m + 2) :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hk) (Nat.le_succ _)
    have hinv_le : 1 / (k : ℝ) ^ (m + 2) ≤ 1 / (k : ℝ) ^ (m + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hpow_le
    have hx2_curr : x < (k : ℝ) + 1 / (k : ℝ) ^ (m + 2) := hx.2
    have hx_prev : x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1 / (k : ℝ) ^ (m + 1)) :=
      ⟨hx.1, by linarith⟩
    have hprev := ih (Nat.succ_pos m) x hx_prev
    rw [nestedFloor_succ, hprev, Int.cast_natCast, Nat.cast_pow]
    have hlower : ((k ^ (m + 2) : ℕ) : ℝ) ≤ x * (k : ℝ) ^ (m + 1) := by
      push_cast
      calc (k : ℝ) ^ (m + 2) = (k : ℝ) * (k : ℝ) ^ (m + 1) := by ring
        _ ≤ x * (k : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_right hx.1 (by positivity)
    have hupper : x * (k : ℝ) ^ (m + 1) < ((k ^ (m + 2) : ℕ) : ℝ) + 1 := by
      push_cast
      have hmul : x * (k : ℝ) ^ (m + 1) <
          ((k : ℝ) + 1 / (k : ℝ) ^ (m + 2)) * (k : ℝ) ^ (m + 1) :=
        mul_lt_mul_of_pos_right hx2_curr (by positivity)
      have hident : ((k : ℝ) + 1 / (k : ℝ) ^ (m + 2)) * (k : ℝ) ^ (m + 1) =
          (k : ℝ) ^ (m + 2) + 1 / (k : ℝ) := by
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp [hk_ne]
        ring
      have hinv1 : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.one_le_cast.mpr hk)
      linarith
    exact Int.floor_eq_iff.mpr ⟨hlower, hupper⟩

/-- Right-hand limit at positive integers (`main.tex` line 195):
$\lim_{x \to k^+} f_n(x) = k^n$ for all $k \ge 1$ and $n \ge 1$. -/
theorem tendsto_nestedFloor_nhdsGT_nat {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Tendsto (nestedFloorReal n) (𝓝[>] (k : ℝ)) (nhds ((k : ℝ) ^ n)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlt : (k : ℝ) < (k : ℝ) + 1 / (k : ℝ) ^ n := by
    have : 0 < 1 / (k : ℝ) ^ n := by positivity
    linarith
  have hev : ∀ᶠ x in 𝓝[>] (k : ℝ), nestedFloorReal n x = (k : ℝ) ^ n := by
    filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
    have hval := nestedFloor_eq_pow_on_Ico_right hk hn x ⟨hx.1.le, hx.2⟩
    simp [nestedFloorReal_def, hval]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-- Left-hand limit at $x = 1$: $\lim_{x \to 1^-} f_n(x) = 0$ for every $n \ge 1$. -/
theorem tendsto_nestedFloor_nhdsLT_one {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (nestedFloorReal n) (𝓝[<] (1 : ℝ)) (nhds 0) := by
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), nestedFloorReal n x = 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp [nestedFloorReal_def, nestedFloor_eq_zero_of_Ioo_zero_one hn hx]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-- Every positive integer $k \ge 1$ belongs to $P(f_n)$ for all $n \ge 1$. -/
theorem nat_mem_discontSet {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (k : ℝ) ∈ discontSet n := by
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hright := tendsto_nestedFloor_nhdsGT_nat hk hn
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hleft := tendsto_nestedFloor_nhdsLT_one hn
    exact mem_discontSet_of_tendsto_ne hk_ge (by simpa using hleft) (by simpa using hright)
      (by norm_num)
  · have hleft := tendsto_nestedFloor_nhdsLT_nat hk2 hn
    refine mem_discontSet_of_tendsto_ne hk_ge hleft hright ?_
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    intro heq
    have hmul : (((k : ℝ) - 2) * (k : ℝ) ^ n + 1) = (k : ℝ) ^ n * ((k : ℝ) - 1) :=
      (div_eq_iff hk1_pos.ne').mp heq
    have hpow_ge : (2 : ℝ) ≤ (k : ℝ) ^ n := by
      calc (2 : ℝ) ≤ (k : ℝ) ^ 1 := by simpa using hk_real
        _ ≤ (k : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn
    linarith

/-- Jump length at $x = k$ for $k \ge 2$ and $n \ge 1$ (`main.tex` line 199):
$|J(k, f_n)| = \frac{k^n - 1}{k - 1}$. -/
theorem jumpLength_nestedFloor_nat {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    jumpLength (nestedFloorReal n) (k : ℝ) = ((k : ℝ) ^ n - 1) / ((k : ℝ) - 1) := by
  have hleft := tendsto_nestedFloor_nhdsLT_nat hk hn
  have hright := tendsto_nestedFloor_nhdsGT_nat (k := k) (by omega) hn
  rw [jumpLength_eq_of_tendsto hleft hright]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hdiff : (k : ℝ) ^ n - (((k : ℝ) - 2) * (k : ℝ) ^ n + 1) / ((k : ℝ) - 1) =
      ((k : ℝ) ^ n - 1) / ((k : ℝ) - 1) := by
    field_simp [hk1_pos.ne']
    ring
  rw [hdiff, abs_of_pos]
  have hpow_gt : (1 : ℝ) < (k : ℝ) ^ n := by
    calc (1 : ℝ) < 2 := by norm_num
      _ ≤ (k : ℝ) ^ 1 := by simpa using hk_real
      _ ≤ (k : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn
  exact div_pos (by linarith) hk1_pos

/-- Boundary jump length at $k = 1$: $|J(1, f_n)| = 1$ for every $n \ge 1$. -/
theorem jumpLength_nestedFloor_one {n : ℕ} (hn : 1 ≤ n) :
    jumpLength (nestedFloorReal n) 1 = 1 := by
  have hleft := tendsto_nestedFloor_nhdsLT_one hn
  have hright : Tendsto (nestedFloorReal n) (𝓝[>] (1 : ℝ)) (nhds 1) := by
    simpa using tendsto_nestedFloor_nhdsGT_nat (k := 1) (by omega) hn
  rw [jumpLength_eq_of_tendsto hleft hright]
  norm_num

/-- Counterexample at $k = 1$ to the literal $\forall k \in \mathbb{Z}^+$ jump formula of
Section 3 (`main.tex` lines 195–199): for every $n \ge 1$, $|J(1, f_n)| = 1$ whereas the
totalized expression $(1^n - 1) / (1 - 1)$ evaluates to $0$ (zero denominator). -/
theorem jumpLength_nestedFloor_nat_one_ne {n : ℕ} (hn : 1 ≤ n) :
    jumpLength (nestedFloorReal n) (1 : ℝ) ≠ ((1 : ℝ) ^ n - 1) / ((1 : ℝ) - 1) := by
  rw [jumpLength_nestedFloor_one hn]
  norm_num

/-! ### Example at $x = 10 / 3$ (`main.tex` lines 201–208) -/

/-- Left-hand and right-hand limits of $f_2$ at $x = 10/3$ (`main.tex` lines 205–208):
$\lim_{x \to (10/3)^-} f_2(x) = 9$, $\lim_{x \to (10/3)^+} f_2(x) = 10$, and
$|J(10/3, f_2)| = 1$. -/
theorem tendsto_nestedFloor_two_ten_thirds :
    Tendsto (nestedFloorReal 2) (𝓝[<] (10 / 3 : ℝ)) (nhds 9) ∧
    Tendsto (nestedFloorReal 2) (𝓝[>] (10 / 3 : ℝ)) (nhds 10) ∧
    (10 / 3 : ℝ) ∈ discontSet 2 ∧
    jumpLength (nestedFloorReal 2) (10 / 3 : ℝ) = 1 := by
  have hleft : Tendsto (nestedFloorReal 2) (𝓝[<] (10 / 3 : ℝ)) (nhds 9) := by
    have hev : ∀ᶠ x in 𝓝[<] (10 / 3 : ℝ), nestedFloorReal 2 x = 9 := by
      filter_upwards [Ioo_mem_nhdsLT (show (3 : ℝ) < 10 / 3 by norm_num)] with x hx
      have h1 : ⌊x⌋ = 3 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
      have h2 : ⌊x * 3⌋ = 9 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
      simp [nestedFloorReal_def, h1, h2]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hright : Tendsto (nestedFloorReal 2) (𝓝[>] (10 / 3 : ℝ)) (nhds 10) := by
    have hev : ∀ᶠ x in 𝓝[>] (10 / 3 : ℝ), nestedFloorReal 2 x = 10 := by
      filter_upwards [Ioo_mem_nhdsGT (show (10 / 3 : ℝ) < 11 / 3 by norm_num)] with x hx
      have h1 : ⌊x⌋ = 3 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
      have h2 : ⌊x * 3⌋ = 10 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
      simp [nestedFloorReal_def, h1, h2]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  refine ⟨hleft, hright,
    mem_discontSet_of_tendsto_ne (by norm_num) hleft hright (by norm_num), ?_⟩
  rw [jumpLength_eq_of_tendsto hleft hright]
  norm_num

/-! ### Section 3 Remark: Discontinuities of $f_1$ (`main.tex` lines 223–232) -/

/-- Section 3 Remark (`main.tex` lines 223–232): $P(f_1) = \mathbb{Z}^+$ over $x \ge 1$. -/
theorem discontSet_one_eq :
    discontSet 1 = {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = (k : ℝ)} := by
  ext x
  simp only [mem_discontSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx1, hnotcont⟩
    set k : ℕ := ⌊x⌋₊
    have hk1 : 1 ≤ k := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ x by simpa using hx1)
    have hkx_le : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    refine ⟨k, hk1, ?_⟩
    by_contra hne
    have hgt : (k : ℝ) < x := lt_of_le_of_ne hkx_le (Ne.symm hne)
    exact not_mem_discontSet_of_const_on_Ioo (n := 1) (a := (k : ℝ)) (b := (k : ℝ) + 1)
      (z := (k : ℤ)) ⟨hgt, hx_lt⟩
      (fun y hy => by
        rw [nestedFloor_one]
        exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hy.1.le, by exact_mod_cast hy.2⟩)
      (mem_discontSet_iff.mpr ⟨hx1, hnotcont⟩)
  · rintro ⟨k, hk, rfl⟩
    exact mem_discontSet_iff.mp (nat_mem_discontSet hk (by omega))

/-- Section 3 Remark (`main.tex` line 230): $J(k, f_1) = 1$ for every $k \in \mathbb{Z}^+$. -/
theorem jump_nestedFloor_one_nat {k : ℕ} (hk : 1 ≤ k) :
    jump (nestedFloorReal 1) (k : ℝ) = 1 := by
  have hright : Tendsto (nestedFloorReal 1) (𝓝[>] (k : ℝ)) (nhds (k : ℝ)) := by
    simpa using tendsto_nestedFloor_nhdsGT_nat hk (n := 1) (by omega)
  have hleft : Tendsto (nestedFloorReal 1) (𝓝[<] (k : ℝ)) (nhds ((k : ℝ) - 1)) := by
    have hev : ∀ᶠ x in 𝓝[<] (k : ℝ), nestedFloorReal 1 x = (k : ℝ) - 1 := by
      filter_upwards [Ioo_mem_nhdsLT (sub_one_lt (k : ℝ))] with x hx
      have hfl : ⌊x⌋ = (k : ℤ) - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
      simp [nestedFloorReal_def, hfl]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  rw [jump_eq_of_tendsto hleft hright]
  ring

/-! ### Theorem `t4`: Discontinuities and jumps of $f_2$ (`main.tex` lines 233–346) -/

/-- Constant value of `nestedFloor 2` on `[k + i / k, k + (i + 1) / k)` for `k ≥ 1` and `i < k`
(`main.tex` lines 332–337 with $r = i + 1$). -/
theorem nestedFloor_two_eq_on_Ico {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    ∀ x ∈ Set.Ico ((k : ℝ) + (i : ℝ) / (k : ℝ)) ((k : ℝ) + ((i : ℝ) + 1) / (k : ℝ)),
      nestedFloor 2 x = ((k ^ 2 + i : ℕ) : ℤ) := by
  intro x hx
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi1_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hi
  have hx_ge_k : (k : ℝ) ≤ x := by
    have : (0 : ℝ) ≤ (i : ℝ) / (k : ℝ) := div_nonneg hi_nonneg hk_pos.le
    linarith [hx.1]
  have hx_lt_k1 : x < (k : ℝ) + 1 := by
    have : ((i : ℝ) + 1) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hi1_le
    linarith [hx.2]
  have h1 : ⌊x⌋ = (k : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx_ge_k, by exact_mod_cast hx_lt_k1⟩
  have hlower : ((k ^ 2 + i : ℕ) : ℝ) ≤ x * (k : ℝ) := by
    push_cast
    have hmul : ((k : ℝ) + (i : ℝ) / (k : ℝ)) * (k : ℝ) ≤ x * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hx.1 hk_pos.le
    have hident : ((k : ℝ) + (i : ℝ) / (k : ℝ)) * (k : ℝ) = (k : ℝ) ^ 2 + (i : ℝ) := by
      field_simp [hk_pos.ne']
    linarith
  have hupper : x * (k : ℝ) < ((k ^ 2 + i : ℕ) : ℝ) + 1 := by
    push_cast
    have hmul : x * (k : ℝ) < ((k : ℝ) + ((i : ℝ) + 1) / (k : ℝ)) * (k : ℝ) :=
      mul_lt_mul_of_pos_right hx.2 hk_pos
    have hident : ((k : ℝ) + ((i : ℝ) + 1) / (k : ℝ)) * (k : ℝ) =
        (k : ℝ) ^ 2 + (i : ℝ) + 1 := by
      field_simp [hk_pos.ne']
      ring
    linarith
  rw [nestedFloor_succ, nestedFloor_one, h1]
  exact Int.floor_eq_iff.mpr ⟨hlower, hupper⟩

/-- Left-hand limit of $f_2$ at $k + r / k$ for $1 \le r < k$ (`main.tex` line 300):
$\lim_{x \to (k + r / k)^-} f_2(x) = k^2 + r - 1$. -/
theorem tendsto_nestedFloor_two_rat_nhdsLT {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hr2 : r < k) :
    Tendsto (nestedFloorReal 2) (𝓝[<] ((k : ℝ) + (r : ℝ) / (k : ℝ)))
      (nhds ((k : ℝ) ^ 2 + (r : ℝ) - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm1_lt : r - 1 < r := Nat.sub_lt hr1 Nat.one_pos
  have hlt : (k : ℝ) + ((r - 1 : ℕ) : ℝ) / (k : ℝ) < (k : ℝ) + (r : ℝ) / (k : ℝ) := by
    gcongr
  have hval_cast : (((k ^ 2 + (r - 1) : ℕ) : ℝ)) = (k : ℝ) ^ 2 + (r : ℝ) - 1 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hr1, Nat.cast_one]
    ring
  rw [← hval_cast]
  have hev : ∀ᶠ x in 𝓝[<] ((k : ℝ) + (r : ℝ) / (k : ℝ)),
      nestedFloorReal 2 x = ((k ^ 2 + (r - 1) : ℕ) : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
    have hfl := nestedFloor_two_eq_on_Ico (i := r - 1) (by omega) (by omega) x
      ⟨hx.1.le, by
        have hsub : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
          rw [Nat.cast_sub hr1, Nat.cast_one]; ring
        rw [hsub]
        exact hx.2⟩
    rw [nestedFloorReal_def, hfl, Int.cast_natCast]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-- Right-hand limit of $f_2$ at $k + r / k$ for $1 \le r < k$ (`main.tex` line 300):
$\lim_{x \to (k + r / k)^+} f_2(x) = k^2 + r$. -/
theorem tendsto_nestedFloor_two_rat_nhdsGT {k r : ℕ} (hk : 2 ≤ k) (hr2 : r < k) :
    Tendsto (nestedFloorReal 2) (𝓝[>] ((k : ℝ) + (r : ℝ) / (k : ℝ)))
      (nhds ((k : ℝ) ^ 2 + (r : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (k : ℝ) + (r : ℝ) / (k : ℝ) < (k : ℝ) + ((r : ℝ) + 1) / (k : ℝ) := by
    gcongr
    linarith
  have hval_cast : (((k ^ 2 + r : ℕ) : ℝ)) = (k : ℝ) ^ 2 + (r : ℝ) := by
    push_cast; ring
  rw [← hval_cast]
  have hev : ∀ᶠ x in 𝓝[>] ((k : ℝ) + (r : ℝ) / (k : ℝ)),
      nestedFloorReal 2 x = ((k ^ 2 + r : ℕ) : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
    have hfl := nestedFloor_two_eq_on_Ico (i := r) (by omega) hr2 x ⟨hx.1.le, hx.2⟩
    rw [nestedFloorReal_def, hfl, Int.cast_natCast]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-- Jump length of $f_2$ at $k + r / k$ for $1 \le r < k$ (`main.tex` line 248):
$|J(k + r / k, f_2)| = 1$. -/
theorem jumpLength_nestedFloor_two_rat {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hr2 : r < k) :
    jumpLength (nestedFloorReal 2) ((k : ℝ) + (r : ℝ) / (k : ℝ)) = 1 := by
  have hleft := tendsto_nestedFloor_two_rat_nhdsLT hk hr1 hr2
  have hright := tendsto_nestedFloor_two_rat_nhdsGT hk hr2
  rw [jumpLength_eq_of_tendsto hleft hright]
  have : ((k : ℝ) ^ 2 + (r : ℝ)) - ((k : ℝ) ^ 2 + (r : ℝ) - 1) = 1 := by ring
  rw [this, abs_one]

/-- Jump length of $f_2$ at $k \ge 2$ (`main.tex` line 244): $|J(k, f_2)| = k + 1$. -/
theorem jumpLength_nestedFloor_two_nat {k : ℕ} (hk : 2 ≤ k) :
    jumpLength (nestedFloorReal 2) (k : ℝ) = (k : ℝ) + 1 := by
  have h := jumpLength_nestedFloor_nat hk (n := 2) (by omega)
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  rw [h]
  field_simp [hk1_ne]
  ring

/-- Counterexample at $k = 1$ to the literal $\forall k \in \mathbb{Z}^+$ jump formula of
Theorem `t4` (`main.tex` line 244): $|J(1, f_2)| = 1 \ne 1 + 1$. -/
theorem jumpLength_nestedFloor_two_nat_one_ne :
    jumpLength (nestedFloorReal 2) (1 : ℝ) ≠ (1 : ℝ) + 1 := by
  rw [jumpLength_nestedFloor_one (n := 2) (by omega)]
  norm_num

/-- Theorem `t4` (`main.tex` lines 233–250):
$P(f_2) = \bigcup_{k=1}^{\infty} \bigcup_{r=0}^{k-1} \{k + \frac{r}{k}\}$. -/
theorem discontSet_two_eq :
    discontSet 2 =
      {x : ℝ | ∃ (k r : ℕ), 1 ≤ k ∧ r < k ∧ x = (k : ℝ) + (r : ℝ) / (k : ℝ)} := by
  ext x
  simp only [mem_discontSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx1, hnotcont⟩
    set k : ℕ := ⌊x⌋₊
    have hk1 : 1 ≤ k := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ x by simpa using hx1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hkx_le : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    set i : ℕ := ⌊(k : ℝ) * (x - (k : ℝ))⌋₊
    have hi_lt : i < k := by
      rw [Nat.floor_lt (mul_nonneg hk_pos.le (by linarith))]
      nlinarith
    have hi_le : (i : ℝ) ≤ (x - (k : ℝ)) * (k : ℝ) := by
      have := Nat.floor_le (a := (k : ℝ) * (x - (k : ℝ))) (mul_nonneg hk_pos.le (by linarith))
      linarith
    have hxi_lt : (x - (k : ℝ)) * (k : ℝ) < (i : ℝ) + 1 := by
      have := Nat.lt_floor_add_one ((k : ℝ) * (x - (k : ℝ)))
      linarith
    have hleft_le : (k : ℝ) + (i : ℝ) / (k : ℝ) ≤ x := by
      have : (i : ℝ) / (k : ℝ) ≤ x - (k : ℝ) := (div_le_iff₀ hk_pos).mpr hi_le
      linarith
    have hright_lt : x < (k : ℝ) + ((i : ℝ) + 1) / (k : ℝ) := by
      have : x - (k : ℝ) < ((i : ℝ) + 1) / (k : ℝ) := (lt_div_iff₀ hk_pos).mpr hxi_lt
      linarith
    refine ⟨k, i, hk1, hi_lt, ?_⟩
    by_contra hne
    have hgt : (k : ℝ) + (i : ℝ) / (k : ℝ) < x := lt_of_le_of_ne hleft_le (Ne.symm hne)
    exact not_mem_discontSet_of_const_on_Ioo (n := 2)
      (a := (k : ℝ) + (i : ℝ) / (k : ℝ)) (b := (k : ℝ) + ((i : ℝ) + 1) / (k : ℝ))
      (z := ((k ^ 2 + i : ℕ) : ℤ)) ⟨hgt, hright_lt⟩
      (fun y hy => nestedFloor_two_eq_on_Ico hk1 hi_lt y ⟨hy.1.le, hy.2⟩)
      (mem_discontSet_iff.mpr ⟨hx1, hnotcont⟩)
  · rintro ⟨k, r, hk1, hr_lt, rfl⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp only [Nat.cast_zero, zero_div, add_zero]
      exact mem_discontSet_iff.mp (nat_mem_discontSet hk1 (by omega))
    · have hk2 : 2 ≤ k := by omega
      have hge1 : (1 : ℝ) ≤ (k : ℝ) + (r : ℝ) / (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        have : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := by positivity
        linarith
      exact mem_discontSet_iff.mp <| mem_discontSet_of_tendsto_ne hge1
        (tendsto_nestedFloor_two_rat_nhdsLT hk2 hr1 hr_lt)
        (tendsto_nestedFloor_two_rat_nhdsGT hk2 hr_lt)
        (by linarith)

/-- Exact description of $P(k, k + 1, f_2)$ for $k \ge 1$ (`main.tex` line 236). -/
theorem discontSetIco_two_nat_eq {k : ℕ} (hk : 1 ≤ k) :
    discontSetIco (k : ℝ) ((k : ℝ) + 1) 2 =
      {x : ℝ | ∃ r : ℕ, r < k ∧ x = (k : ℝ) + (r : ℝ) / (k : ℝ)} := by
  ext x
  simp only [mem_discontSetIco_iff, discontSet_two_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k', r, hk', hr, rfl⟩, hge, hlt⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'
    have hfrac_nonneg : (0 : ℝ) ≤ (r : ℝ) / (k' : ℝ) := div_nonneg (Nat.cast_nonneg r) hk'_pos.le
    have hfrac_lt : (r : ℝ) / (k' : ℝ) < 1 := (div_lt_one hk'_pos).mpr (Nat.cast_lt.mpr hr)
    have hkk' : k = k' := by
      have h1 : (k : ℝ) < (k' : ℝ) + 1 := by linarith
      have h2 : (k' : ℝ) < (k : ℝ) + 1 := by linarith
      have h1' : k < k' + 1 := by exact_mod_cast h1
      have h2' : k' < k + 1 := by exact_mod_cast h2
      omega
    subst hkk'
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    refine ⟨⟨k, r, hk, hr, rfl⟩, ?_, ?_⟩
    · have : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg r) hk_pos.le
      linarith
    · have : (r : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hr)
      linarith

/-- Partition identity $P(f_2) = \bigcup_{k=1}^{\infty} P(k, k + 1, f_2)$ (`main.tex` line 236). -/
theorem discontSet_two_eq_iUnion_Ico :
    discontSet 2 = ⋃ (k : ℕ) (_ : 1 ≤ k), discontSetIco (k : ℝ) ((k : ℝ) + 1) 2 := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    rw [discontSet_two_eq] at hx
    obtain ⟨k, r, hk, hr, rfl⟩ := hx
    refine ⟨k, hk, ?_⟩
    rw [discontSetIco_two_nat_eq hk]
    exact ⟨r, hr, rfl⟩
  · rintro ⟨k, hk, hx⟩
    exact (mem_discontSetIco_iff.mp hx).1

/-! ### Examples on `[4, 5)` (`main.tex` lines 251–277) -/

/-- Examples (`main.tex` lines 251–277): $P(4, 5, f_2) = \{4, 17/4, 9/2, 19/4\}$ with jumps
$5, 1, 1, 1$. -/
theorem discontSetIco_two_four_five :
    discontSetIco 4 5 2 = {4, 17 / 4, 9 / 2, 19 / 4} ∧
    jumpLength (nestedFloorReal 2) 4 = 5 ∧
    jumpLength (nestedFloorReal 2) (17 / 4) = 1 ∧
    jumpLength (nestedFloorReal 2) (9 / 2) = 1 ∧
    jumpLength (nestedFloorReal 2) (19 / 4) = 1 := by
  have hset : discontSetIco 4 5 2 = {4, 17 / 4, 9 / 2, 19 / 4} := by
    have h4 : discontSetIco (4 : ℝ) ((4 : ℝ) + 1) 2 =
        {x : ℝ | ∃ r : ℕ, r < 4 ∧ x = 4 + (r : ℝ) / 4} := by
      simpa using discontSetIco_two_nat_eq (k := 4) (by omega)
    norm_num at h4
    rw [h4]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      interval_cases r <;> norm_num
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, by norm_num⟩
      · exact ⟨1, by omega, by norm_num⟩
      · exact ⟨2, by omega, by norm_num⟩
      · exact ⟨3, by omega, by norm_num⟩
  have hj4 : jumpLength (nestedFloorReal 2) 4 = 5 := by
    have h := jumpLength_nestedFloor_two_nat (k := 4) (by omega)
    norm_num at h
    exact h
  have hj17 : jumpLength (nestedFloorReal 2) (17 / 4) = 1 := by
    have h := jumpLength_nestedFloor_two_rat (k := 4) (r := 1) (by omega) (by omega) (by omega)
    norm_num at h
    exact h
  have hj9 : jumpLength (nestedFloorReal 2) (9 / 2) = 1 := by
    have h := jumpLength_nestedFloor_two_rat (k := 4) (r := 2) (by omega) (by omega) (by omega)
    norm_num at h
    exact h
  have hj19 : jumpLength (nestedFloorReal 2) (19 / 4) = 1 := by
    have h := jumpLength_nestedFloor_two_rat (k := 4) (r := 3) (by omega) (by omega) (by omega)
    norm_num at h
    exact h
  exact ⟨hset, hj4, hj17, hj9, hj19⟩

/-! ### Subsection 3.1: Countability and finite interval counts (`main.tex` lines 347–359) -/

/-- Subsection 3.1 (`main.tex` line 348): $P(f_2)$ is countable. -/
theorem countable_discontSet_two : (discontSet 2).Countable := by
  have heq : discontSet 2 =
      Set.range (fun p : ℕ × ℕ => (p.1 : ℝ) + (p.2 : ℝ) / (p.1 : ℝ)) ∩
        {x : ℝ | ∃ (k r : ℕ), 1 ≤ k ∧ r < k ∧ x = (k : ℝ) + (r : ℝ) / (k : ℝ)} := by
    rw [discontSet_two_eq]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Prod.exists, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, r, hk, hr, hx⟩ => ⟨⟨k, r, hx.symm⟩, k, r, hk, hr, hx⟩, fun h => h.2⟩
  rw [heq]
  exact (Set.countable_range _).mono Set.inter_subset_left

/-- Subsection 3.1: $P(f_2)$ is infinite. -/
theorem infinite_discontSet_two : (discontSet 2).Infinite := by
  refine Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (f := fun k : ℕ => ((k + 1 : ℕ) : ℝ))
      (fun a b h => Nat.add_right_cancel (Nat.cast_injective h)))
  rintro _ ⟨k, rfl⟩
  exact nat_mem_discontSet (by omega) (by omega)

/-- Subsection 3.1 (`main.tex` line 350): $\#P(f_2) = \aleph_0$. -/
theorem mk_discontSet_two_eq_aleph0 : Cardinal.mk (discontSet 2) = Cardinal.aleph0 := by
  have : Countable (discontSet 2) := countable_discontSet_two.to_subtype
  have : Infinite (discontSet 2) := infinite_discontSet_two.to_subtype
  exact Cardinal.mk_eq_aleph0 (discontSet 2)

private noncomputable def sigmaToRat (p : (_ : ℕ) × ℕ) : ℝ :=
  (p.1 : ℝ) + (p.2 : ℝ) / (p.1 : ℝ)

private lemma sigmaToRat_injOn :
    Set.InjOn sigmaToRat {p : (_ : ℕ) × ℕ | 1 ≤ p.1 ∧ p.2 < p.1} := by
  rintro ⟨k₁, r₁⟩ ⟨hk₁, hr₁⟩ ⟨k₂, r₂⟩ ⟨hk₂, hr₂⟩ heq
  dsimp [sigmaToRat] at heq
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr hk₂
  have hf₁_nonneg : (0 : ℝ) ≤ (r₁ : ℝ) / (k₁ : ℝ) := div_nonneg (Nat.cast_nonneg r₁) hk₁_pos.le
  have hf₂_nonneg : (0 : ℝ) ≤ (r₂ : ℝ) / (k₂ : ℝ) := div_nonneg (Nat.cast_nonneg r₂) hk₂_pos.le
  have hf₁_lt : (r₁ : ℝ) / (k₁ : ℝ) < 1 := (div_lt_one hk₁_pos).mpr (Nat.cast_lt.mpr hr₁)
  have hf₂_lt : (r₂ : ℝ) / (k₂ : ℝ) < 1 := (div_lt_one hk₂_pos).mpr (Nat.cast_lt.mpr hr₂)
  have hkk : k₁ = k₂ := by
    have h1 : k₁ < k₂ + 1 := by exact_mod_cast (show (k₁ : ℝ) < (k₂ : ℝ) + 1 by linarith)
    have h2 : k₂ < k₁ + 1 := by exact_mod_cast (show (k₂ : ℝ) < (k₁ : ℝ) + 1 by linarith)
    omega
  subst hkk
  have hdiv : (r₁ : ℝ) / (k₁ : ℝ) = (r₂ : ℝ) / (k₁ : ℝ) := by linarith
  have hr_eq : (r₁ : ℝ) = (r₂ : ℝ) := (div_left_inj₀ hk₁_pos.ne').mp hdiv
  have hr : r₁ = r₂ := Nat.cast_injective hr_eq
  subst hr
  rfl

/-- Subsection 3.1 (`main.tex` lines 352–359): for every integer $h \ge 1$, $P(1, h, f_2)$ is
finite and $|P(1, h, f_2)| = \frac{h(h - 1)}{2}$. -/
theorem finite_and_ncard_discontSetIco_two_one_h {h : ℕ} (hh : 1 ≤ h) :
    (discontSetIco 1 (h : ℝ) 2).Finite ∧
    (discontSetIco 1 (h : ℝ) 2).ncard = h * (h - 1) / 2 := by
  let S : Finset ((_ : ℕ) × ℕ) := (Finset.Ico 1 h).sigma (fun k => Finset.range k)
  have himage : discontSetIco 1 (h : ℝ) 2 = sigmaToRat '' (S : Set ((_ : ℕ) × ℕ)) := by
    ext x
    simp only [mem_discontSetIco_iff, discontSet_two_eq, Set.mem_ofPred_eq, Set.mem_image,
      Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range, sigmaToRat]
    constructor
    · rintro ⟨⟨k, r, hk1, hr, rfl⟩, hx1, hxh⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hfrac_nonneg : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg r) hk_pos.le
      have hkh : k < h := by
        exact_mod_cast (show (k : ℝ) < (h : ℝ) by linarith)
      exact ⟨⟨k, r⟩, ⟨⟨hk1, hkh⟩, hr⟩, rfl⟩
    · rintro ⟨⟨k, r⟩, ⟨⟨hk1, hkh⟩, hr⟩, rfl⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hfrac_nonneg : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg r) hk_pos.le
      have hfrac_lt : (r : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hr)
      have hkh_real : (k : ℝ) + 1 ≤ (h : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hkh)
      refine ⟨⟨k, r, hk1, hr, rfl⟩, ?_, ?_⟩
      · have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        linarith
      · linarith
  have hinj : Set.InjOn sigmaToRat (S : Set ((_ : ℕ) × ℕ)) := by
    refine sigmaToRat_injOn.mono ?_
    intro ⟨k, r⟩ hp
    simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp
    exact ⟨hp.1.1, hp.2⟩
  rw [himage]
  refine ⟨(Finset.finite_toSet S).image sigmaToRat, ?_⟩
  rw [hinj.ncard_image, Set.ncard_coe_finset]
  have hcard : S.card = h * (h - 1) / 2 := by
    simp only [S, Finset.card_sigma, Finset.card_range]
    clear himage hinj S
    induction h with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · simp
      · have hsplit : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : m ∉ Finset.Ico 1 m := by simp
        rw [hsplit, Finset.sum_insert hnotmem, ih hm]
        have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hm1]
        have hdvd1 : 2 ∣ m * (m - 1) := by
          rcases Nat.even_or_odd m with ⟨c, rfl⟩ | ⟨c, rfl⟩
          · exact ⟨c * (c + c - 1), by ring⟩
          · have hc1 : 2 * c + 1 - 1 = 2 * c := Nat.add_sub_cancel (2 * c) 1
            rw [hc1]
            exact ⟨(2 * c + 1) * c, by ring⟩
        have hdvd2 : 2 ∣ (m + 1) * m := by
          rcases Nat.even_or_odd m with ⟨c, rfl⟩ | ⟨c, rfl⟩
          · exact ⟨(c + c + 1) * c, by ring⟩
          · exact ⟨(c + 1) * (2 * c + 1), by ring⟩
        have hq1 := Nat.mul_div_cancel' hdvd1
        have hq2 := Nat.mul_div_cancel' hdvd2
        have halg : 2 * m + m * (m - 1) = (m + 1) * m := by
          zify [hm]
          ring
        omega
  exact hcard

end Papers.arxiv_2203_16333

end
