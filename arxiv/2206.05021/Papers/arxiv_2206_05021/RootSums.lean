module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Generalization and Alternative
   Proof of Two Identities Posed by Sun", arXiv:2206.05021 (v3),
   https://arxiv.org/abs/2206.05021v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Root-of-Unity Trigonometric Sums

This module formalizes the trigonometric root-of-unity summation identities used in both
proofs of Sun's derangement identities.

## Main declarations

- `Papers.arxiv_2206_05021.sum_pow_div_one_sub_inv_pow`: evaluates
  $\sum_{j=1}^{n-1} \zeta^{js} / (1 - \zeta^{-j}) = (n - 1)/2 - s$ for $0 \le s < n$.
- `Papers.arxiv_2206_05021.sum_pow_div_one_sub_pow`: evaluates
  $\sum_{j=1}^{n-1} \zeta^{js} / (1 - \zeta^j)$ for $0 \le s < n$.
- `Papers.arxiv_2206_05021.sum_pow_div_one_sub_pow_sub`: evaluates
  $\sum_{j=1, j \neq k}^{n-1} \zeta^{js} / (1 - \zeta^{k-j})$ for $0 \le s < n$ and $1 \le k < n$.
- `Papers.arxiv_2206_05021.sum_pow_div_one_sub_pow_sub_symm`: evaluates
  $\sum_{j=1, j \neq k}^{n-1} \zeta^{js} / (1 - \zeta^{j-k})$ for $0 \le s < n$ and $1 \le k < n$.

## Source correspondence

- `main.tex` Section 4 (Appendix), Lemma `\label{lem:lm1}`, Equations `\eqref{eqn:l1}`,
  `\eqref{eqn:l2}`, `\eqref{eqn:s1}`, `\eqref{eqn:s2}`, and `\eqref{eqn:eigenV1}`
  (`arXiv:2206.05021v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_05021

section RootSums

variable {n : ℕ} {ζ : ℂ}

/-- If $\zeta^n = 1$ and $a \equiv b \pmod n$ in $\mathbb{Z}$, then $\zeta^a = \zeta^b$. -/
lemma zpow_eq_zpow_of_modEq (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) {a b : ℤ}
    (hab : a ≡ b [ZMOD n]) :
    ζ ^ a = ζ ^ b := by
  have hz0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  obtain ⟨q, hq⟩ := hab.dvd
  have hba : b = a + (n : ℤ) * q := by linarith
  rw [hba, zpow_add₀ hz0, zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]

/-- If $\zeta$ is a primitive $n$-th root of unity and $1 \le m < n$, then $1 - \zeta^m \neq 0$. -/
lemma one_sub_pow_ne_zero (hζ : IsPrimitiveRoot ζ n) {m : ℕ} (hm0 : 0 < m) (hmn : m < n) :
    1 - ζ ^ m ≠ 0 := by
  intro h
  exact hζ.pow_ne_one_of_pos_of_lt hm0.ne' hmn (sub_eq_zero.mp h).symm

/-- If $\zeta$ is a primitive $n$-th root of unity and $1 \le m < n$, then
$1 - \zeta^{-(m : \mathbb{Z})} \neq 0$. -/
lemma one_sub_zpow_neg_ne_zero (hζ : IsPrimitiveRoot ζ n) {m : ℕ} (hm0 : 0 < m) (hmn : m < n) :
    1 - ζ ^ (-(m : ℤ)) ≠ 0 := by
  intro h
  have h1 : ζ ^ (-(m : ℤ)) = 1 := (sub_eq_zero.mp h).symm
  have h2 : ζ ^ m = 1 := by
    have hinv := congrArg Inv.inv h1
    simpa [zpow_neg, zpow_natCast] using hinv
  exact hζ.pow_ne_one_of_pos_of_lt hm0.ne' hmn h2

/-- If $\zeta$ is a primitive $n$-th root of unity and $n \nmid m$ in $\mathbb{Z}$, then
$1 - \zeta^m \neq 0$. -/
lemma one_sub_zpow_ne_zero (hζ : IsPrimitiveRoot ζ n) {m : ℤ} (hm : ¬ ((n : ℤ) ∣ m)) :
    1 - ζ ^ m ≠ 0 := by
  intro h
  exact hm ((hζ.zpow_eq_one_iff_dvd m).mp (sub_eq_zero.mp h).symm)

/-- Reflection symmetry $\zeta^{n - j} = \zeta^{-(j : \mathbb{Z})}$ for $j \le n$ when
$\zeta^n = 1$. -/
lemma pow_sub_eq_zpow_neg (hζ : IsPrimitiveRoot ζ n) {j : ℕ} (hjn : j ≤ n) :
    ζ ^ (n - j) = ζ ^ (-(j : ℤ)) := by
  have hmul : ζ ^ (n - j) * ζ ^ (j : ℤ) = 1 := by
    rw [zpow_natCast, ← pow_add, Nat.sub_add_cancel hjn, hζ.pow_eq_one]
  exact (eq_inv_of_mul_eq_one_left hmul).trans (zpow_neg ζ j).symm

/-- Pair cancellation $(1 - \zeta^j)^{-1} + (1 - \zeta^{-(j : \mathbb{Z})})^{-1} = 1$ for
$1 \le j < n$. -/
lemma inv_one_sub_pow_add_inv_one_sub_zpow_neg (hζ : IsPrimitiveRoot ζ n) {j : ℕ} (hj0 : 0 < j)
    (hjn : j < n) :
    (1 - ζ ^ j)⁻¹ + (1 - ζ ^ (-(j : ℤ)))⁻¹ = 1 := by
  have h1 : 1 - ζ ^ j ≠ 0 := one_sub_pow_ne_zero hζ hj0 hjn
  have h2 : 1 - ζ ^ (-(j : ℤ)) ≠ 0 := one_sub_zpow_neg_ne_zero hζ hj0 hjn
  have hz : ζ ^ j * ζ ^ (-(j : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero j (hζ.ne_zero (by omega)))]
  field_simp [h1, h2]
  calc
    (1 - ζ ^ (-(j : ℤ))) + (1 - ζ ^ j) = 2 - ζ ^ j - ζ ^ (-(j : ℤ)) := by ring
    _ = 1 - ζ ^ j - ζ ^ (-(j : ℤ)) + ζ ^ j * ζ ^ (-(j : ℤ)) := by rw [hz]; ring
    _ = (1 - ζ ^ j) * (1 - ζ ^ (-(j : ℤ))) := by ring

private lemma sum_ico_refl_inv :
    ∑ j ∈ Finset.Ico 1 n, (1 - ζ ^ (n - j))⁻¹ = ∑ j ∈ Finset.Ico 1 n, (1 - ζ ^ j)⁻¹ := by
  refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_Ico] at hj₁ hj₂
    omega
  · intro b hb
    simp only [Finset.mem_Ico] at hb
    exact ⟨n - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

/-- Base case $s = 0$: $\sum_{j=1}^{n-1} \frac{1}{1 - \zeta^j} = \frac{n - 1}{2}$. -/
theorem sum_inv_one_sub_pow (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) :
    ∑ j ∈ Finset.Ico 1 n, (1 - ζ ^ j)⁻¹ = ((n : ℂ) - 1) / 2 := by
  have hpair : ∑ j ∈ Finset.Ico 1 n, ((1 - ζ ^ j)⁻¹ + (1 - ζ ^ (n - j))⁻¹) = ((n : ℂ) - 1) := by
    have hterm : ∀ j ∈ Finset.Ico 1 n, (1 - ζ ^ j)⁻¹ + (1 - ζ ^ (n - j))⁻¹ = 1 := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      rw [pow_sub_eq_zpow_neg hζ (le_of_lt hj.2)]
      exact inv_one_sub_pow_add_inv_one_sub_zpow_neg hζ hj.1 hj.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub (le_of_lt hn), Nat.cast_one]
  rw [Finset.sum_add_distrib, sum_ico_refl_inv] at hpair
  linear_combination hpair / 2

/-- Base case $s = 0$ with negative exponent:
$\sum_{j=1}^{n-1} \frac{1}{1 - \zeta^{-j}} = \frac{n - 1}{2}$. -/
theorem sum_inv_one_sub_zpow_neg (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) :
    ∑ j ∈ Finset.Ico 1 n, (1 - ζ ^ (-(j : ℤ)))⁻¹ = ((n : ℂ) - 1) / 2 := by
  have hterm : ∀ j ∈ Finset.Ico 1 n, (1 - ζ ^ (-(j : ℤ)))⁻¹ = (1 - ζ ^ (n - j))⁻¹ := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    rw [pow_sub_eq_zpow_neg hζ (le_of_lt hj.2)]
  rw [Finset.sum_congr rfl hterm, sum_ico_refl_inv, sum_inv_one_sub_pow hn hζ]

private lemma sum_ico_pow_eq_neg_one (hζ : IsPrimitiveRoot ζ n) {r : ℕ} (hr0 : 0 < r)
    (hrn : r < n) :
    ∑ j ∈ Finset.Ico 1 n, (ζ ^ r) ^ j = -1 := by
  have hr_ne : ζ ^ r ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hr0.ne' hrn
  have hgeom : ∑ j ∈ Finset.range n, (ζ ^ r) ^ j = 0 := by
    rw [geom_sum_eq hr_ne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]
  have hsplit : ∑ j ∈ Finset.range n, (ζ ^ r) ^ j =
      (ζ ^ r) ^ 0 + ∑ j ∈ Finset.Ico 1 n, (ζ ^ r) ^ j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hsplit, pow_zero] at hgeom
  linear_combination hgeom

/-- Equation `(eqn:s1)`: for $0 \le s < n$,
$\sum_{j=1}^{n-1} \frac{\zeta^{js}}{1 - \zeta^{-j}} = \frac{n - 1}{2} - s$. -/
theorem sum_pow_div_one_sub_inv_pow (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) {s : ℕ} (hs : s < n) :
    ∑ j ∈ Finset.Ico 1 n, ζ ^ (j * s) / (1 - ζ ^ (-(j : ℤ))) = ((n : ℂ) - 1) / 2 - (s : ℂ) := by
  induction s with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, one_div, Nat.cast_zero, sub_zero]
    exact sum_inv_one_sub_zpow_neg hn hζ
  | succ s ih =>
    have hs' : s < n := Nat.lt_of_succ_lt hs
    have hstep : ∀ j ∈ Finset.Ico 1 n,
        ζ ^ (j * (s + 1)) / (1 - ζ ^ (-(j : ℤ))) =
          ζ ^ (j * s) / (1 - ζ ^ (-(j : ℤ))) + (ζ ^ (s + 1)) ^ j := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hden : 1 - ζ ^ (-(j : ℤ)) ≠ 0 := one_sub_zpow_neg_ne_zero hζ hj.1 hj.2
      have hpow : ζ ^ (j * (s + 1)) = ζ ^ (j * s) * ζ ^ j := by
        rw [Nat.mul_succ, pow_add]
      have hz : ζ ^ j * ζ ^ (-(j : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero j (hζ.ne_zero (by omega)))]
      have hpow' : (ζ ^ (s + 1)) ^ j = ζ ^ (j * (s + 1)) := by
        rw [← pow_mul, mul_comm]
      rw [hpow', div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden, hpow]
      calc
        ζ ^ (j * s) * ζ ^ j =
            ζ ^ (j * s) + ζ ^ (j * s) * ζ ^ j -
              ζ ^ (j * s) * (ζ ^ j * ζ ^ (-(j : ℤ))) := by rw [hz]; ring
        _ = ζ ^ (j * s) + ζ ^ (j * s) * ζ ^ j * (1 - ζ ^ (-(j : ℤ))) := by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih hs',
      sum_ico_pow_eq_neg_one hζ (Nat.succ_pos s) hs, Nat.cast_succ]
    ring

/-- Equation `(eqn:s2)`: for $1 \le s < n$,
$\sum_{j=1}^{n-1} \frac{\zeta^{js}}{1 - \zeta^j} = s - \frac{n + 1}{2}$. -/
theorem sum_pow_div_one_sub_pow (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) {s : ℕ} (hs0 : 0 < s)
    (hs : s < n) :
    ∑ j ∈ Finset.Ico 1 n, ζ ^ (j * s) / (1 - ζ ^ j) = (s : ℂ) - ((n : ℂ) + 1) / 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0.ne'
  induction r with
  | zero =>
    have hstep : ∀ j ∈ Finset.Ico 1 n,
        ζ ^ (j * 1) / (1 - ζ ^ j) = (1 - ζ ^ j)⁻¹ - 1 := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hden : 1 - ζ ^ j ≠ 0 := one_sub_pow_ne_zero hζ hj.1 hj.2
      rw [mul_one]
      field_simp [hden]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, sum_inv_one_sub_pow hn hζ,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (le_of_lt hn),
      Nat.cast_one]
    ring
  | succ r ih =>
    have hr1 : r + 1 < n := Nat.lt_of_succ_lt hs
    have hstep : ∀ j ∈ Finset.Ico 1 n,
        ζ ^ (j * (r + 1 + 1)) / (1 - ζ ^ j) =
          ζ ^ (j * (r + 1)) / (1 - ζ ^ j) - (ζ ^ (r + 1)) ^ j := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hden : 1 - ζ ^ j ≠ 0 := one_sub_pow_ne_zero hζ hj.1 hj.2
      have hpow : ζ ^ (j * (r + 1 + 1)) = ζ ^ (j * (r + 1)) * ζ ^ j := by
        rw [Nat.mul_succ, pow_add]
      have hpow' : (ζ ^ (r + 1)) ^ j = ζ ^ (j * (r + 1)) := by
        rw [← pow_mul, mul_comm]
      rw [hpow', div_eq_iff hden, sub_mul, div_mul_cancel₀ _ hden, hpow]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ih (Nat.succ_pos r) hr1,
      sum_ico_pow_eq_neg_one hζ (Nat.succ_pos r) hr1]
    push_cast
    ring

private lemma mod_diff_shift_mem_erase (hn : 1 < n) {k j : ℕ} (hjk : j ≠ k) (hj1 : 1 ≤ j)
    (hjn : j < n) (hk0 : 0 < k) (hkn : k < n) :
    (n + j - k) % n ∈ (Finset.Ico 1 n).erase (n - k) := by
  simp only [Finset.mem_erase, Finset.mem_Ico]
  have hmod : (n + j - k) % n ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
    rcases q with _ | _ | q
    · omega
    · omega
    · have : 2 * n ≤ n * (q + 1 + 1) := by nlinarith
      omega
  refine ⟨?_, Nat.pos_of_ne_zero hmod, Nat.mod_lt _ (by omega)⟩
  intro heq
  by_cases hlt : j < k
  · have hsub : n + j - k < n := by omega
    rw [Nat.mod_eq_of_lt hsub] at heq
    omega
  · have hsub : n + j - k = n + (j - k) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at heq
    omega

private lemma mod_add_shift_mem_erase (hn : 1 < n) {r k : ℕ} (hrnk : r ≠ n - k) (hr1 : 1 ≤ r)
    (hrn : r < n) (hk0 : 0 < k) (hkn : k < n) :
    (n + k + r) % n ∈ (Finset.Ico 1 n).erase k := by
  simp only [Finset.mem_erase, Finset.mem_Ico]
  have hmod : (n + k + r) % n ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
    rcases q with _ | _ | _ | q
    · omega
    · omega
    · omega
    · have : 3 * n ≤ n * (q + 1 + 1 + 1) := by nlinarith
      omega
  refine ⟨?_, Nat.pos_of_ne_zero hmod, Nat.mod_lt _ (by omega)⟩
  intro heq
  by_cases hlt : k + r < n
  · have hsub : n + k + r = n + (k + r) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt] at heq
    omega
  · have hsub : n + k + r = 2 * n + (k + r - n) := by omega
    rw [hsub, show 2 * n + (k + r - n) = (k + r - n) + n * 2 by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)] at heq
    omega

private lemma mod_add_shift_left_inv (hn : 1 < n) {j k : ℕ} (hjn : j < n) (hkn : k < n) :
    (n + k + (n + j - k) % n) % n = j := by
  have hlt1 : (n + j - k) % n < n := Nat.mod_lt _ (by omega)
  have h1 : (((n + j - k) % n : ℕ) : ℤ) ≡ ((n + j - k : ℕ) : ℤ) [ZMOD n] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have h2 : ((n + k + (n + j - k) % n : ℕ) : ℤ) ≡ (j : ℤ) [ZMOD n] := by
    have hsub1 : ((n + k + (n + j - k) % n : ℕ) : ℤ) =
        (n : ℤ) + (k : ℤ) + (((n + j - k) % n : ℕ) : ℤ) := by omega
    rw [hsub1]
    have h3 : (n : ℤ) + (k : ℤ) + (((n + j - k) % n : ℕ) : ℤ) ≡
        (n : ℤ) + (k : ℤ) + ((n + j - k : ℕ) : ℤ) [ZMOD n] :=
      Int.ModEq.add rfl h1
    have h4 : (n : ℤ) + (k : ℤ) + ((n + j - k : ℕ) : ℤ) = 2 * (n : ℤ) + (j : ℤ) := by omega
    have h5 : 2 * (n : ℤ) + (j : ℤ) ≡ (j : ℤ) [ZMOD n] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-2, by ring⟩
    exact h3.trans (h4 ▸ h5)
  have h6 : (n + k + (n + j - k) % n) ≡ j [MOD n] := Int.natCast_modEq_iff.mp h2
  exact Eq.trans h6 (Nat.mod_eq_of_lt hjn)

private lemma mod_add_shift_right_inv (hn : 1 < n) {r k : ℕ} (hrn : r < n) (hkn : k < n) :
    (n + (n + k + r) % n - k) % n = r := by
  have hlt1 : (n + k + r) % n < n := Nat.mod_lt _ (by omega)
  have h1 : (((n + k + r) % n : ℕ) : ℤ) ≡ ((n + k + r : ℕ) : ℤ) [ZMOD n] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have h2 : ((n + (n + k + r) % n - k : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD n] := by
    have hsub1 : ((n + (n + k + r) % n - k : ℕ) : ℤ) =
        (n : ℤ) + (((n + k + r) % n : ℕ) : ℤ) - (k : ℤ) := by omega
    rw [hsub1]
    have h3 : (n : ℤ) + (((n + k + r) % n : ℕ) : ℤ) - (k : ℤ) ≡
        (n : ℤ) + ((n + k + r : ℕ) : ℤ) - (k : ℤ) [ZMOD n] :=
      Int.ModEq.sub (Int.ModEq.add rfl h1) rfl
    have h4 : (n : ℤ) + ((n + k + r : ℕ) : ℤ) - (k : ℤ) = 2 * (n : ℤ) + (r : ℤ) := by
      push_cast; ring
    have h5 : 2 * (n : ℤ) + (r : ℤ) ≡ (r : ℤ) [ZMOD n] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-2, by ring⟩
    exact h3.trans (h4 ▸ h5)
  have h6 : (n + (n + k + r) % n - k) ≡ r [MOD n] := Int.natCast_modEq_iff.mp h2
  exact Eq.trans h6 (Nat.mod_eq_of_lt hrn)

private lemma zpow_mod_diff_rel (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) {s k j : ℕ}
    (hkn : k < n) :
    let r := (n + j - k) % n
    ζ ^ (j * s) = ζ ^ (k * s) * ζ ^ (r * s) ∧
      ζ ^ ((j : ℤ) - (k : ℤ)) = ζ ^ r ∧
      ζ ^ ((k : ℤ) - (j : ℤ)) = ζ ^ (-(r : ℤ)) := by
  intro r
  have hr_mod : (r : ℤ) ≡ (n : ℤ) + (j : ℤ) - (k : ℤ) [ZMOD n] := by
    have h1 : (r : ℤ) ≡ ((n + j - k : ℕ) : ℤ) [ZMOD n] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    have hsub : ((n + j - k : ℕ) : ℤ) = (n : ℤ) + (j : ℤ) - (k : ℤ) := by omega
    rwa [hsub] at h1
  have hjk_mod : (r : ℤ) ≡ (j : ℤ) - (k : ℤ) [ZMOD n] := by
    refine hr_mod.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hζ.ne_zero (by omega))]
    refine zpow_eq_zpow_of_modEq hζ (by omega) ?_
    have hj_mod : (j : ℤ) ≡ (k : ℤ) + (r : ℤ) [ZMOD n] := by
      have h1 := Int.ModEq.add (rfl : (k : ℤ) ≡ (k : ℤ) [ZMOD n]) hjk_mod.symm
      convert h1 using 1
      ring
    simpa [Nat.cast_add, Nat.cast_mul, add_mul] using hj_mod.mul_right (s : ℤ)
  · rw [← zpow_natCast]
    exact zpow_eq_zpow_of_modEq hζ (by omega) hjk_mod.symm
  · refine zpow_eq_zpow_of_modEq hζ (by omega) ?_
    have hneg := hjk_mod.neg.symm
    convert hneg using 1
    ring

/-- Lemma `lem:lm1`, Equation `(eqn:l1)`: for $0 \le s < n$ and $1 \le k < n$,
$\sum_{j=1, j \neq k}^{n-1} \frac{\zeta^{js}}{1 - \zeta^{k - j}} =
\left(\frac{n - 1}{2} - s\right)\zeta^{ks} - \frac{1}{1 - \zeta^k}$. -/
theorem sum_pow_div_one_sub_pow_sub (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) {s k : ℕ}
    (hs : s < n) (hk0 : 0 < k) (hkn : k < n) :
    ∑ j ∈ (Finset.Ico 1 n).erase k,
        ζ ^ (j * s) / (1 - ζ ^ ((k : ℤ) - (j : ℤ))) =
      (((n : ℂ) - 1) / 2 - (s : ℂ)) * ζ ^ (k * s) - (1 - ζ ^ k)⁻¹ := by
  have hbij : ∑ j ∈ (Finset.Ico 1 n).erase k, ζ ^ (j * s) / (1 - ζ ^ ((k : ℤ) - (j : ℤ))) =
      ∑ r ∈ (Finset.Ico 1 n).erase (n - k),
        ζ ^ (k * s) * (ζ ^ (r * s) / (1 - ζ ^ (-(r : ℤ)))) := by
    refine Finset.sum_bij (fun j _ ↦ (n + j - k) % n) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj
      exact mod_diff_shift_mem_erase hn hj.1 hj.2.1 hj.2.2 hk0 hkn
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj₁ hj₂
      have h1 := congrArg (fun x ↦ (n + k + x) % n) heq
      rwa [mod_add_shift_left_inv hn hj₁.2.2 hkn, mod_add_shift_left_inv hn hj₂.2.2 hkn] at h1
    · intro r hr
      simp only [Finset.mem_erase, Finset.mem_Ico] at hr
      exact ⟨(n + k + r) % n, mod_add_shift_mem_erase hn hr.1 hr.2.1 hr.2.2 hk0 hkn,
        mod_add_shift_right_inv hn hr.2.2 hkn⟩
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj
      rcases zpow_mod_diff_rel hζ hn (s := s) hkn with ⟨hz_num, _, hz_den⟩
      rw [hz_num, hz_den, mul_div_assoc]
  have hmem_nk : n - k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have herase := eq_sub_of_add_eq' (Finset.add_sum_erase (Finset.Ico 1 n)
    (fun r ↦ ζ ^ (r * s) / (1 - ζ ^ (-(r : ℤ)))) hmem_nk)
  rw [hbij, ← Finset.mul_sum, herase, sum_pow_div_one_sub_inv_pow hn hζ hs]
  have hterm_nk : ζ ^ (k * s) * (ζ ^ ((n - k) * s) / (1 - ζ ^ (-((n - k : ℕ) : ℤ)))) =
      (1 - ζ ^ k)⁻¹ := by
    have hp1 : ζ ^ (k * s) * ζ ^ ((n - k) * s) = 1 := by
      rw [← pow_add, ← add_mul, Nat.add_sub_of_le (le_of_lt hkn), pow_mul,
        hζ.pow_eq_one, one_pow]
    have hp2 : ζ ^ (-((n - k : ℕ) : ℤ)) = ζ ^ k := by
      rw [← zpow_natCast]
      refine zpow_eq_zpow_of_modEq hζ (by omega) ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by omega⟩
    rw [hp2, mul_div_assoc', hp1, one_div]
  rw [mul_sub, hterm_nk]
  ring

/-- Lemma `lem:lm1`, Equation `(eqn:l2)`: for $0 \le s < n$ and $1 \le k < n$,
$\sum_{j=1, j \neq k}^{n-1} \frac{\zeta^{js}}{1 - \zeta^{j - k}}$ equals
$(s - \frac{n + 1}{2})\zeta^{ks} - \frac{1}{1 - \zeta^{-k}}$ when $s > 0$, and
$\frac{n - 1}{2} - \frac{1}{1 - \zeta^{-k}}$ when $s = 0$. -/
theorem sum_pow_div_one_sub_pow_sub_symm (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) {s k : ℕ}
    (hs : s < n) (hk0 : 0 < k) (hkn : k < n) :
    ∑ j ∈ (Finset.Ico 1 n).erase k,
        ζ ^ (j * s) / (1 - ζ ^ ((j : ℤ) - (k : ℤ))) =
      if 0 < s then ((s : ℂ) - ((n : ℂ) + 1) / 2) * ζ ^ (k * s) - (1 - ζ ^ (-(k : ℤ)))⁻¹
      else ((n : ℂ) - 1) / 2 - (1 - ζ ^ (-(k : ℤ)))⁻¹ := by
  have hbij : ∑ j ∈ (Finset.Ico 1 n).erase k, ζ ^ (j * s) / (1 - ζ ^ ((j : ℤ) - (k : ℤ))) =
      ∑ r ∈ (Finset.Ico 1 n).erase (n - k),
        ζ ^ (k * s) * (ζ ^ (r * s) / (1 - ζ ^ r)) := by
    refine Finset.sum_bij (fun j _ ↦ (n + j - k) % n) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj
      exact mod_diff_shift_mem_erase hn hj.1 hj.2.1 hj.2.2 hk0 hkn
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj₁ hj₂
      have h1 := congrArg (fun x ↦ (n + k + x) % n) heq
      rwa [mod_add_shift_left_inv hn hj₁.2.2 hkn, mod_add_shift_left_inv hn hj₂.2.2 hkn] at h1
    · intro r hr
      simp only [Finset.mem_erase, Finset.mem_Ico] at hr
      exact ⟨(n + k + r) % n, mod_add_shift_mem_erase hn hr.1 hr.2.1 hr.2.2 hk0 hkn,
        mod_add_shift_right_inv hn hr.2.2 hkn⟩
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj
      rcases zpow_mod_diff_rel hζ hn (s := s) hkn with ⟨hz_num, hz_den, _⟩
      rw [hz_num, hz_den, mul_div_assoc]
  have hmem_nk : n - k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have herase := eq_sub_of_add_eq' (Finset.add_sum_erase (Finset.Ico 1 n)
    (fun r ↦ ζ ^ (r * s) / (1 - ζ ^ r)) hmem_nk)
  rw [hbij, ← Finset.mul_sum, herase]
  have hterm_nk : ζ ^ (k * s) * (ζ ^ ((n - k) * s) / (1 - ζ ^ (n - k))) =
      (1 - ζ ^ (-(k : ℤ)))⁻¹ := by
    have hp1 : ζ ^ (k * s) * ζ ^ ((n - k) * s) = 1 := by
      rw [← pow_add, ← add_mul, Nat.add_sub_of_le (le_of_lt hkn), pow_mul,
        hζ.pow_eq_one, one_pow]
    rw [pow_sub_eq_zpow_neg hζ (le_of_lt hkn), mul_div_assoc', hp1, one_div]
  split_ifs with hs0
  · rw [sum_pow_div_one_sub_pow hn hζ hs0 hs, mul_sub, hterm_nk]
    ring
  · obtain rfl : s = 0 := Nat.eq_zero_of_not_pos hs0
    simp only [Nat.mul_zero, pow_zero, one_div, one_mul]
    rw [sum_inv_one_sub_pow hn hζ, pow_sub_eq_zpow_neg hζ (le_of_lt hkn)]

end RootSums

end Papers.arxiv_2206_05021
