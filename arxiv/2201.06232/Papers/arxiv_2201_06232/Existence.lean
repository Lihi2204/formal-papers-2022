module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Hammonds, Seoyoung Kim, Steven J.
   Miller, Arjun Nigam, Kyle Onghai, Dishant Saikia, Lalit M. Sharma, "$k$-Diophantine
   $m$-tuples in Finite Fields", arXiv:2201.06232v1, https://arxiv.org/abs/2201.06232. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2201_06232.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2201_06232.WeilCharacterBound

/-!
# Existence of $k$-Diophantine $m$-Tuples in Finite Fields

This module formalizes under standard Lean axioms the existence theorems for $k$-Diophantine
$m$-tuples in prime finite fields $\mathbb{F}_p$ from Sections 1 and 3.1 of Hammonds, Kim, Miller,
Nigam, Onghai, Saikia, and Sharma, *$k$-Diophantine $m$-tuples in Finite Fields*
(`arXiv:2201.06232v1`):

1. **Inductive extension step**: given any $k$-Diophantine $m$-tuple $S \subseteq \mathbb{F}_p$
   ($1 \le k \le m$), deduplicating the inverse $(k - 1)$-subset products
   $B = \{(\prod_{a \in I} a)^{-1} : I \in \binom{S}{k - 1}\}$ and applying the monotonic
   Lidl--Niederreiter quadratic sign-pattern lower bound yields a fresh nonzero element
   $x \in \mathbb{F}_p \setminus (S \cup \{0\})$ extending $S$ to a $k$-Diophantine
   $(m + 1)$-tuple whenever $p > 4^{\binom{m}{k - 1} + 1} (\binom{m}{k - 1} / 2 + m + 1)^2$.
2. **Existence of $3$-Diophantine $m$-tuples**: for $m \ge 3$ and any prime
   $p > 2^{m^2 - m - 2}(m^2 + 3m + 4)^2$, starting from $\{2, 3, 4\}$ and inducting on $m$.
3. **Diagonal existence of $k$-Diophantine $k$-tuples**: for $k \ge 1$ and any prime
   $p > 4^k (3k + 2)^2$, starting from $\{3\}$ ($k = 1$) and $\{1, 3\}$ ($k = 2$) and inducting
   on $k$.
4. **General existence theorem**: for $1 \le k \le m$ and any prime
   $p > 4^{\binom{m}{k - 1} + 1} (\binom{m}{k - 1} / 2 + m + 1)^2$, there exists a $k$-Diophantine
   $m$-tuple in $\mathbb{Z}/p\mathbb{Z}$.
5. **Elliptic curve extension remark, boundary sharpness at $k = 0$, and non-vacuity**:
   the cubic product condition $y^2 = (a b x + 1)(a c x + 1)(b c x + 1)$ for extending a
   $3$-Diophantine triple, nonexistence of $0$-Diophantine $m$-tuples for primes
   $p \equiv \pm 3 \pmod{8}$, and concrete plus universal non-vacuity checks.

## Main declarations

- `Papers.arxiv_2201_06232.IsKDiophantineTuple.exists_insert_of_bound`: inductive extension of a
  $k$-Diophantine $m$-tuple under the prime lower bound.
- `Papers.arxiv_2201_06232.exists_threeDiophantineTuple`: existence of $3$-Diophantine
  $m$-tuples for $m \ge 3$ and prime $p > 2^{m^2 - m - 2}(m^2 + 3m + 4)^2$.
- `Papers.arxiv_2201_06232.exists_kDiophantineKTuple`: diagonal existence of $k$-Diophantine
  $k$-tuples for $k \ge 1$ and prime $p > 4^k (3k + 2)^2$.
- `Papers.arxiv_2201_06232.exists_kDiophantineTuple`,
  `Papers.arxiv_2201_06232.exists_kDiophantineTuple_nat`: existence of $k$-Diophantine
  $m$-tuples for $1 \le k \le m$ and prime
  $p > 4^{\binom{m}{k - 1} + 1}(\binom{m}{k - 1} / 2 + m + 1)^2$.
- `Papers.arxiv_2201_06232.exists_sq_elliptic_of_isKDiophantineTuple_three_insert`:
  elliptic-curve square product condition for extending a $3$-Diophantine triple.
- `Papers.arxiv_2201_06232.not_exists_zeroDiophantineTuple_of_mod_eight`: sharpness of $1 \le k$
  at $k = 0$ for primes $p \equiv \pm 3 \pmod{8}$.

## Source correspondence

- `Diophantine_m_tuples_in_finite_fields10.tex.tex`
  (`arXiv:2201.06232v1`):
  - Section 1, lines 157--160 (elliptic curve extension of a $3$-Diophantine triple):
    `exists_sq_elliptic_of_isKDiophantineTuple_three_insert`.
  - Section 1, Theorem 1.3 (, lines 168--171) & Section 3.1 (lines
    413--457): `exists_kDiophantineKTuple`, `IsKDiophantineTuple.exists_insert_of_bound`,
    `exists_kDiophantineTuple`, `exists_kDiophantineTuple_nat`.
  - Section 3.1, Theorem 3.1 (lines 374--410): `exists_threeDiophantineTuple`.

## Formalization Notes

None (the tacit requirement $k \ge 1$, ensuring $k - 1 \in \mathbb{N}$ in $\binom{m}{k - 1}$ and
indexing $1 \le i_1 < \dots < i_k \le m$ in Definition 1.2, is stated explicitly as `1 ≤ k`, with
sharpness verified at $k = 0$ in `not_exists_zeroDiophantineTuple_of_mod_eight`).
-/

public section

namespace Papers.arxiv_2201_06232

/-! ### 1. Arithmetic bound conversions and monotonicity -/

private lemma bound_real_eq_nat (R m : ℕ) :
    (4 : ℝ) ^ (R + 1) * (((R : ℝ) / 2 + (m : ℝ) + 1) ^ 2) =
      ((4 ^ R * (R + 2 * m + 2) ^ 2 : ℕ) : ℝ) := by
  have hpow : (4 : ℝ) ^ (R + 1) = (4 : ℝ) ^ R * 4 := by rw [pow_succ]
  rw [hpow]
  push_cast
  ring

private lemma three_bound_eq_general_bound {m : ℕ} (hm : 3 ≤ m) :
    ((2 ^ (m ^ 2 - m - 2) * (m ^ 2 + 3 * m + 4) ^ 2 : ℕ) : ℝ) =
      (4 : ℝ) ^ (m.choose 2 + 1) * (((m.choose 2 : ℝ) / 2 + (m : ℝ) + 1) ^ 2) := by
  have hR : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have h2R : 2 * m.choose 2 = m ^ 2 - m := by
    have hmle : m ≤ m ^ 2 := by nlinarith
    rw [hR]
    zify [show 1 ≤ m by omega, hmle]
    ring
  have hm2 : 2 ≤ m ^ 2 - m := by
    have hsub : 2 ≤ m - 1 := by omega
    have : 6 ≤ m * (m - 1) := by nlinarith
    omega
  have hR_pos : 1 ≤ m.choose 2 := by omega
  have hnat : 2 ^ (m ^ 2 - m - 2) * (m ^ 2 + 3 * m + 4) ^ 2 =
      4 ^ m.choose 2 * (m.choose 2 + 2 * m + 2) ^ 2 := by
    have hexp : m ^ 2 - m - 2 = 2 * (m.choose 2 - 1) := by omega
    have h4pow : 4 ^ m.choose 2 = 4 * 2 ^ (2 * (m.choose 2 - 1)) := by
      have hsub : m.choose 2 - 1 + 1 = m.choose 2 := Nat.sub_add_cancel hR_pos
      calc 4 ^ m.choose 2 = 4 ^ (m.choose 2 - 1 + 1) := by rw [hsub]
        _ = 4 * 4 ^ (m.choose 2 - 1) := pow_succ' 4 _
        _ = 4 * (2 ^ 2) ^ (m.choose 2 - 1) := by rw [show (2 : ℕ) ^ 2 = 4 by decide]
        _ = 4 * 2 ^ (2 * (m.choose 2 - 1)) := by rw [← pow_mul]
    have hlin : m ^ 2 + 3 * m + 4 = 2 * (m.choose 2 + 2 * m + 2) := by omega
    rw [hexp, h4pow, hlin, mul_pow]
    ring
  rw [bound_real_eq_nat, hnat]

private lemma choose_bound_mono {k m : ℕ} :
    4 ^ m.choose (k - 1) * (m.choose (k - 1) + 2 * m + 2) ^ 2 ≤
      4 ^ (m + 1).choose (k - 1) * ((m + 1).choose (k - 1) + 2 * (m + 1) + 2) ^ 2 := by
  have hch : m.choose (k - 1) ≤ (m + 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (Nat.le_succ m)
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hch) (Nat.pow_le_pow_left ?_ 2)
  omega

private lemma three_bound_mono {m : ℕ} (hm : 3 ≤ m) :
    2 ^ (m ^ 2 - m - 2) * (m ^ 2 + 3 * m + 4) ^ 2 ≤
      2 ^ ((m + 1) ^ 2 - (m + 1) - 2) * ((m + 1) ^ 2 + 3 * (m + 1) + 4) ^ 2 := by
  have hexp : m ^ 2 - m - 2 ≤ (m + 1) ^ 2 - (m + 1) - 2 := by
    have h1 : m + 2 ≤ m ^ 2 := by nlinarith
    have h2 : (m + 1) ^ 2 = m ^ 2 + m + (m + 1) := by ring
    omega
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hexp) (Nat.pow_le_pow_left ?_ 2)
  nlinarith

private lemma diag_bound_mono (k : ℕ) :
    4 ^ k * (3 * k + 2) ^ 2 ≤ 4 ^ (k + 1) * (3 * (k + 1) + 2) ^ 2 :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    (Nat.pow_le_pow_left (by omega) 2)

private lemma prime_gt_four_and_ne_two {R m p : ℕ}
    (hbound : (4 : ℝ) ^ (R + 1) * (((R : ℝ) / 2 + (m : ℝ) + 1) ^ 2) < (p : ℝ)) :
    4 < p ∧ p ≠ 2 := by
  have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ (R + 1) := by
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ R := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  have hm_ge : (1 : ℝ) ≤ ((R : ℝ) / 2 + (m : ℝ) + 1) ^ 2 := by
    have hlin : (1 : ℝ) ≤ (R : ℝ) / 2 + (m : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (R : ℝ) / 2 + (m : ℝ) by positivity]
    nlinarith
  have hlt : (4 : ℝ) < (p : ℝ) := lt_of_le_of_lt (by nlinarith) hbound
  have hnat : 4 < p := by exact_mod_cast hlt
  exact ⟨hnat, by omega⟩

private lemma real_pattern_gap_gt_succ {R m p : ℕ} (hR : 1 ≤ R)
    (hbound : (4 : ℝ) ^ (R + 1) * (((R : ℝ) / 2 + (m : ℝ) + 1) ^ 2) < (p : ℝ)) :
    (m : ℝ) + 1 <
      (p : ℝ) / (2 : ℝ) ^ R -
        ((((R : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ R) * Real.sqrt p) - (R : ℝ) / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_le_of_lt (by positivity) hbound
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (R + 1) := by positivity
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  have hpow4 : (4 : ℝ) ^ (R + 1) = ((2 : ℝ) ^ (R + 1)) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 (R + 1)]
  have hsq_lt : ((2 : ℝ) ^ (R + 1) * ((R : ℝ) / 2 + (m : ℝ) + 1)) ^ 2 <
      (Real.sqrt p) ^ 2 := by
    rw [mul_pow, ← hpow4, Real.sq_sqrt hp_pos.le]
    exact hbound
  have hsqrt_gt : (2 : ℝ) ^ (R + 1) * ((R : ℝ) / 2 + (m : ℝ) + 1) < Real.sqrt p := by
    nlinarith [Real.sqrt_nonneg (p : ℝ), show (0 : ℝ) ≤ (2 : ℝ) ^ (R + 1) *
      ((R : ℝ) / 2 + (m : ℝ) + 1) by positivity]
  have hterm1 : (R : ℝ) / 2 + (m : ℝ) + 1 < Real.sqrt p / (2 : ℝ) ^ (R + 1) :=
    (lt_div_iff₀' h2_pos).mpr hsqrt_gt
  have hpow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (R + 1) := by
    have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (R + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hfrac_lt : 1 / (2 : ℝ) ^ R + 1 / (2 : ℝ) ^ (R + 1) < 1 := by
    have h2R1 : (2 : ℝ) ^ (R + 1) = 2 * (2 : ℝ) ^ R := by rw [pow_succ']
    rw [h2R1]
    have hsum : 1 / (2 : ℝ) ^ R + 1 / (2 * (2 : ℝ) ^ R) = 3 / (2 * (2 : ℝ) ^ R) := by
      field_simp
      ring
    rw [hsum, div_lt_one (by linarith [h2R1])]
    linarith [hpow_ge4, h2R1]
  have hcoef_lt : ((R : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ R + 1 / (2 : ℝ) ^ (R + 1) <
      (R : ℝ) / 2 := by
    linarith
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hstep1 : (((R : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ R) * Real.sqrt p + (R : ℝ) / 2 + (m : ℝ) + 1 <
      ((R : ℝ) / 2) * Real.sqrt p := by
    have h1 : (((R : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ R) * Real.sqrt p +
        ((R : ℝ) / 2 + (m : ℝ) + 1) <
        (((R : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ R) * Real.sqrt p +
          Real.sqrt p / (2 : ℝ) ^ (R + 1) := by
      linarith [hterm1]
    have h2 : (((R : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ R) * Real.sqrt p +
        Real.sqrt p / (2 : ℝ) ^ (R + 1) =
        (((R : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ R + 1 / (2 : ℝ) ^ (R + 1)) * Real.sqrt p := by
      ring
    have h3 : (((R : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ R + 1 / (2 : ℝ) ^ (R + 1)) * Real.sqrt p <
        ((R : ℝ) / 2) * Real.sqrt p := mul_lt_mul_of_pos_right hcoef_lt hsqrt_pos
    linarith
  have hstep2 : ((R : ℝ) / 2) * Real.sqrt p < (p : ℝ) / (2 : ℝ) ^ R := by
    have hR_lt : (R : ℝ) / 2 < (R : ℝ) / 2 + (m : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hmul_lt :
        (2 : ℝ) ^ R * ((R : ℝ) / 2) <
          (2 : ℝ) ^ (R + 1) * ((R : ℝ) / 2 + (m : ℝ) + 1) := by
      have h2R1 : (2 : ℝ) ^ (R + 1) = 2 * (2 : ℝ) ^ R := by rw [pow_succ']
      rw [h2R1]
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ R * ((R : ℝ) / 2) := by
        have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
        positivity
      nlinarith
    have hsqrt_gt2 : (2 : ℝ) ^ R * ((R : ℝ) / 2) < Real.sqrt p := hmul_lt.trans hsqrt_gt
    have hmul_sq : (2 : ℝ) ^ R * ((R : ℝ) / 2) * Real.sqrt p < Real.sqrt p * Real.sqrt p :=
      mul_lt_mul_of_pos_right hsqrt_gt2 hsqrt_pos
    rw [Real.mul_self_sqrt hp_pos.le] at hmul_sq
    rw [lt_div_iff₀ h2R_pos]
    linarith
  linarith

/-! ### 2. Inductive single-element extension step -/

/-- Inductive extension step for $k$-Diophantine $m$-tuples over $\mathbb{Z}/p\mathbb{Z}$:
for $1 \le k \le m$ and a prime $p > 4^{\binom{m}{k - 1} + 1}(\binom{m}{k - 1} / 2 + m + 1)^2$,
any $k$-Diophantine $m$-tuple $S \subseteq \mathbb{Z}/p\mathbb{Z}$ extends by some element
$x \notin S$ to a $k$-Diophantine $(m + 1)$-tuple `insert x S`. -/
theorem IsKDiophantineTuple.exists_insert_of_bound {k m p : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hp : p.Prime)
    (hbound :
      (4 : ℝ) ^ (m.choose (k - 1) + 1) *
        (((m.choose (k - 1) : ℝ) / 2 + (m : ℝ) + 1) ^ 2) < (p : ℝ))
    {S : Finset (ZMod p)} (hS : IsKDiophantineTuple k m S) :
    ∃ x : ZMod p, x ∉ S ∧ IsKDiophantineTuple k (m + 1) (insert x S) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, hp2⟩ := prime_gt_four_and_ne_two hbound
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hodd : Odd (Fintype.card (ZMod p)) :=
    odd_card_iff_ringChar_ne_two.mpr hchar
  set R : ℕ := m.choose (k - 1)
  have hR_pos : 1 ≤ R := Nat.choose_pos (by omega)
  let B : Finset (ZMod p) := (S.powersetCard (k - 1)).image fun I ↦ (∏ a ∈ I, a)⁻¹
  have hpow_ne : (S.powersetCard (k - 1)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, hS.card_eq]
    exact hR_pos
  have hB_ne : B.Nonempty := hpow_ne.image _
  have hB_card : B.card ≤ R := by
    calc B.card ≤ (S.powersetCard (k - 1)).card := Finset.card_image_le
      _ = R := by rw [Finset.card_powersetCard, hS.card_eq]
  have hB_ne_zero : ∀ b ∈ B, b ≠ 0 := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨I, hI, rfl⟩
    have hIS := (Finset.mem_powersetCard.mp hI).1
    have hP_ne : (∏ a ∈ I, a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha ↦ hS.ne_zero_of_mem (hIS ha)
    exact inv_ne_zero hP_ne
  let ε : ZMod p → ℤ := fun b ↦ quadraticChar (ZMod p) b
  have hε : ∀ b ∈ B, ε b = 1 ∨ ε b = -1 := fun b hb ↦
    quadraticChar_dichotomy (hB_ne_zero b hb)
  have hlow := card_filter_quadraticChar_add_eq_ge hodd hB_ne hB_card hε
  rw [ZMod.card] at hlow
  have hgap := real_pattern_gap_gt_succ hR_pos hbound
  set G : Finset (ZMod p) :=
    Finset.univ.filter fun x : ZMod p ↦ ∀ b ∈ B, quadraticChar (ZMod p) (x + b) = ε b
  have hcard_gt : m + 1 < G.card := by
    have hRlt : ((m + 1 : ℕ) : ℝ) < (G.card : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hRlt
  have hexcl_le : (insert (0 : ZMod p) S).card ≤ m + 1 :=
    (Finset.card_insert_le 0 S).trans (by rw [hS.card_eq])
  obtain ⟨x, hxG, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (hexcl_le.trans_lt hcard_gt)
  rw [Finset.mem_insert, not_or] at hxnot
  obtain ⟨hx0, hxS⟩ := hxnot
  refine ⟨x, hxS, (isKDiophantineTuple_insert_iff hk hxS).mpr ⟨hS, hx0, fun I hI ↦ ?_⟩⟩
  have hIS := (Finset.mem_powersetCard.mp hI).1
  have hP_ne : (∏ a ∈ I, a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha ↦ hS.ne_zero_of_mem (hIS ha)
  have hb_mem : (∏ a ∈ I, a)⁻¹ ∈ B := Finset.mem_image_of_mem _ hI
  have hx_cond := (Finset.mem_filter.mp hxG).2 (∏ a ∈ I, a)⁻¹ hb_mem
  have hprod_eq : (∏ a ∈ I, a) * x + 1 = (∏ a ∈ I, a) * (x + (∏ a ∈ I, a)⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ hP_ne]
  have hchar_one : quadraticChar (ZMod p) ((∏ a ∈ I, a) * x + 1) = 1 := by
    rw [hprod_eq, map_mul, hx_cond]
    dsimp only [ε]
    rw [← map_mul, mul_inv_cancel₀ hP_ne, map_one]
  have hPx_ne : (∏ a ∈ I, a) * x + 1 ≠ 0 := fun h0 ↦ by
    rw [h0, quadraticChar_zero] at hchar_one
    norm_num at hchar_one
  exact (quadraticChar_one_iff_isSquare hPx_ne).mp hchar_one

/-! ### 3. Existence for $k = 3$ (Theorem 3.1) -/

/-- **Existence of $3$-Diophantine $m$-tuples**: for every $m \ge 3$ and every prime
$p > 2^{m^2 - m - 2}(m^2 + 3m + 4)^2$, there exists at least one $3$-Diophantine $m$-tuple in
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_threeDiophantineTuple {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime)
    (hbound : 2 ^ (m ^ 2 - m - 2) * (m ^ 2 + 3 * m + 4) ^ 2 < p) :
    ∃ S : Finset (ZMod p), IsKDiophantineTuple 3 m S := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hp5 : 5 ≤ p := by
      have h3 : 2 ^ (3 ^ 2 - 3 - 2) * (3 ^ 2 + 3 * 3 + 4) ^ 2 = 7744 := by decide
      omega
    exact ⟨{2, 3, 4}, isKDiophantineTuple_two_three_four hp5⟩
  | succ n hn ih =>
    have hprev : 2 ^ (n ^ 2 - n - 2) * (n ^ 2 + 3 * n + 4) ^ 2 < p :=
      lt_of_le_of_lt (three_bound_mono hn) hbound
    obtain ⟨S, hS⟩ := ih hprev
    have hreal : (4 : ℝ) ^ (n.choose 2 + 1) * (((n.choose 2 : ℝ) / 2 + (n : ℝ) + 1) ^ 2) <
        (p : ℝ) := by
      rw [← three_bound_eq_general_bound hn]
      exact_mod_cast hprev
    obtain ⟨x, _, hx⟩ := hS.exists_insert_of_bound (by decide) hn hp hreal
    exact ⟨insert x S, hx⟩

/-! ### 4. Diagonal existence ($m = k$) and general existence theorem -/

/-- **Diagonal existence of $k$-Diophantine $k$-tuples**: for every $k \ge 1$ and every prime
$p > 4^k (3k + 2)^2$, there exists at least one $k$-Diophantine $k$-tuple in
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_kDiophantineKTuple {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hbound : 4 ^ k * (3 * k + 2) ^ 2 < p) :
    ∃ S : Finset (ZMod p), IsKDiophantineTuple k k S := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hp4 : 4 ≤ p := by
      have h1 : 4 ^ 1 * (3 * 1 + 2) ^ 2 = 100 := by decide
      omega
    refine ⟨{3}, isKDiophantineTuple_self_iff.mpr ⟨?_, by simp, ⟨2, by norm_num⟩⟩⟩
    rw [Finset.mem_singleton]
    intro h0
    have hval : (0 : ℕ) = ((3 : ℕ) : ZMod p).val := by simpa using congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : 3 < p)] at hval
    omega
  · have hk2' : 2 ≤ k := hk2
    clear hk hk2
    induction k, hk2' using Nat.le_induction with
    | base =>
      have hp5 : 5 ≤ p := by
        have h2 : 4 ^ 2 * (3 * 2 + 2) ^ 2 = 1024 := by decide
        omega
      exact ⟨{1, 3}, isKDiophantineTuple_one_three hp5⟩
    | succ n hn ih =>
      classical
      have hprev : 4 ^ n * (3 * n + 2) ^ 2 < p := lt_of_le_of_lt (diag_bound_mono n) hbound
      obtain ⟨S, hS⟩ := ih hprev
      have hp_gt : 7744 < p := by
        have h3 : 4 ^ 3 * (3 * 3 + 2) ^ 2 = 7744 := by decide
        have h3_le : 4 ^ 3 * (3 * 3 + 2) ^ 2 ≤ 4 ^ (n + 1) * (3 * (n + 1) + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
            (Nat.pow_le_pow_left (by omega) 2)
        omega
      let _ : Fact p.Prime := ⟨hp⟩
      have hp2 : p ≠ 2 := by omega
      have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
      have hodd : Odd (Fintype.card (ZMod p)) := odd_card_iff_ringChar_ne_two.mpr hchar
      set P : ZMod p := ∏ a ∈ S, a
      have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha ↦ hS.ne_zero_of_mem ha
      have hcnt :=
        quadPatternCount_fin_one_eq hodd P⁻¹ (quadraticChar_dichotomy (inv_ne_zero hP_ne))
      rw [quadPatternCount_def, ZMod.card] at hcnt
      set G : Finset (ZMod p) :=
        Finset.univ.filter fun x : ZMod p ↦
          ∀ _j : Fin 1, quadraticChar (ZMod p) (x + P⁻¹) = quadraticChar (ZMod p) P⁻¹
      have h4_le : 4 ≤ 4 ^ (n + 1) := by
        calc 4 = 4 ^ 1 := (pow_one 4).symm
          _ ≤ 4 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hlin_gt : 2 * n + 5 < p := by
        have hsq_ge : 3 * (n + 1) + 2 ≤ (3 * (n + 1) + 2) ^ 2 := Nat.le_self_pow (by decide) _
        have hmul : 4 * (3 * (n + 1) + 2) ≤ 4 ^ (n + 1) * (3 * (n + 1) + 2) ^ 2 :=
          Nat.mul_le_mul h4_le hsq_ge
        omega
      have hcard_gt : n + 1 < G.card := by
        omega
      have hexcl_le : (insert (0 : ZMod p) S).card ≤ n + 1 :=
        (Finset.card_insert_le 0 S).trans (by rw [hS.card_eq])
      obtain ⟨x, hxG, hxnot⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (hexcl_le.trans_lt hcard_gt)
      rw [Finset.mem_insert, not_or] at hxnot
      obtain ⟨hx0, hxS⟩ := hxnot
      have hx_cond := (Finset.mem_filter.mp hxG).2 0
      have hchar_one : quadraticChar (ZMod p) (P * x + 1) = 1 := by
        have hprod_eq : P * x + 1 = P * (x + P⁻¹) := by rw [mul_add, mul_inv_cancel₀ hP_ne]
        rw [hprod_eq, map_mul, hx_cond, ← map_mul, mul_inv_cancel₀ hP_ne, map_one]
      have hPx_ne : P * x + 1 ≠ 0 := fun h0 ↦ by
        rw [h0, quadraticChar_zero] at hchar_one
        norm_num at hchar_one
      have hsq : IsSquare (P * x + 1) := (quadraticChar_one_iff_isSquare hPx_ne).mp hchar_one
      exact ⟨insert x S,
        isKDiophantineTuple_succ_insert_of_card_eq hS.zero_notMem hS.card_eq hxS hx0 hsq⟩

/-- **Existence of $k$-Diophantine $m$-tuples in finite fields**: for all integers
$1 \le k \le m$ and every prime $p > 4^{\binom{m}{k - 1} + 1}(\binom{m}{k - 1} / 2 + m + 1)^2$,
there exists at least one $k$-Diophantine $m$-tuple in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_kDiophantineTuple {k m p : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hp : p.Prime)
    (hbound :
      (4 : ℝ) ^ (m.choose (k - 1) + 1) *
        (((m.choose (k - 1) : ℝ) / 2 + (m : ℝ) + 1) ^ 2) < (p : ℝ)) :
    ∃ S : Finset (ZMod p), IsKDiophantineTuple k m S := by
  induction m, hkm using Nat.le_induction with
  | base =>
    have hbound_nat : 4 ^ k.choose (k - 1) * (k.choose (k - 1) + 2 * k + 2) ^ 2 < p := by
      rw [bound_real_eq_nat] at hbound
      exact_mod_cast hbound
    have hch : k.choose (k - 1) = k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.choose_succ_self_right]
    rw [hch] at hbound_nat
    have hdiag : 4 ^ k * (3 * k + 2) ^ 2 < p := by
      simpa [show k + 2 * k + 2 = 3 * k + 2 by omega] using hbound_nat
    exact exists_kDiophantineKTuple hk hp hdiag
  | succ n hn ih =>
    have hbound_nat :
        4 ^ (n + 1).choose (k - 1) * ((n + 1).choose (k - 1) + 2 * (n + 1) + 2) ^ 2 < p := by
      rw [bound_real_eq_nat] at hbound
      exact_mod_cast hbound
    have hprev_nat : 4 ^ n.choose (k - 1) * (n.choose (k - 1) + 2 * n + 2) ^ 2 < p :=
      lt_of_le_of_lt choose_bound_mono hbound_nat
    have hprev_real :
        (4 : ℝ) ^ (n.choose (k - 1) + 1) *
          (((n.choose (k - 1) : ℝ) / 2 + (n : ℝ) + 1) ^ 2) < (p : ℝ) := by
      rw [bound_real_eq_nat]
      exact_mod_cast hprev_nat
    obtain ⟨S, hS⟩ := ih hprev_real
    obtain ⟨x, _, hx⟩ := hS.exists_insert_of_bound hk hn hp hprev_real
    exact ⟨insert x S, hx⟩

/-- Integer-cleared equivalent of `exists_kDiophantineTuple`: for $1 \le k \le m$ and any prime
$p > 4^{\binom{m}{k - 1}}(\binom{m}{k - 1} + 2m + 2)^2$, there exists a $k$-Diophantine $m$-tuple
in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_kDiophantineTuple_nat {k m p : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hp : p.Prime)
    (hbound : 4 ^ m.choose (k - 1) * (m.choose (k - 1) + 2 * m + 2) ^ 2 < p) :
    ∃ S : Finset (ZMod p), IsKDiophantineTuple k m S :=
  exists_kDiophantineTuple hk hkm hp (by rw [bound_real_eq_nat]; exact_mod_cast hbound)

/-! ### 5. Elliptic-curve extension condition, $k = 0$ sharpness, and non-vacuity -/

/-- Extending a $3$-Diophantine triple $\{a, b, c\}$ in a commutative ring $R$ by a fresh element
$x \notin \{a, b, c\}$ implies that $(a b x + 1)(a c x + 1)(b c x + 1)$ is a square in $R$,
connecting $3$-Diophantine quadruple extensions to the curve
$y^2 = (a b x + 1)(a c x + 1)(b c x + 1)$. -/
theorem exists_sq_elliptic_of_isKDiophantineTuple_three_insert {R : Type*} [CommRing R]
    [DecidableEq R] {a b c x : R} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x ∉ ({a, b, c} : Finset R))
    (hext : IsKDiophantineTuple 3 4 (insert x ({a, b, c} : Finset R))) :
    ∃ y : R, y ^ 2 = (a * b * x + 1) * (a * c * x + 1) * (b * c * x + 1) := by
  have hcond := ((isKDiophantineTuple_insert_iff (by decide : 1 ≤ 3) hx).mp hext).2.2
  have hSub : ∀ u v : R, u ∈ ({a, b, c} : Finset R) → v ∈ ({a, b, c} : Finset R) → u ≠ v →
      IsSquare (u * v * x + 1) := by
    intro u v hu hv huv
    have hmem : ({u, v} : Finset R) ∈ ({a, b, c} : Finset R).powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv), Finset.card_pair huv⟩
    simpa [Finset.prod_pair huv] using hcond {u, v} hmem
  obtain ⟨r, hr⟩ := hSub a b (by simp) (by simp) hab
  obtain ⟨s, hs⟩ := hSub a c (by simp) (by simp) hac
  obtain ⟨t, ht⟩ := hSub b c (by simp) (by simp) hbc
  refine ⟨r * s * t, ?_⟩
  rw [hr, hs, ht]
  ring

/-- Sharpness of $1 \le k$ in `exists_kDiophantineTuple`: for every prime $p \equiv \pm 3 \pmod 8$,
there is no $0$-Diophantine $m$-tuple in $\mathbb{Z}/p\mathbb{Z}$ for any $m \in \mathbb{N}$
(even when $p > 4^{\binom{m}{0} + 1}(\binom{m}{0} / 2 + m + 1)^2$). -/
theorem not_exists_zeroDiophantineTuple_of_mod_eight {p : ℕ} [hp : Fact p.Prime]
    (hmod : p % 8 = 3 ∨ p % 8 = 5) (m : ℕ) :
    ¬ ∃ S : Finset (ZMod p), IsKDiophantineTuple 0 m S := by
  rintro ⟨S, ⟨_, hpow⟩, _⟩
  have h0 : (∅ : Finset (ZMod p)) ∈ S.powersetCard 0 := by simp
  have hsq : IsSquare (2 : ZMod p) := by
    simpa [one_add_one_eq_two] using hpow ∅ h0
  have hp2 : p ≠ 2 := by omega
  rw [ZMod.exists_sq_eq_two_iff hp2] at hsq
  omega

/-- Concrete non-vacuity of `exists_kDiophantineTuple` at $k = 2, m = 2, p = 1031$
($1031 > 4^3 (1 + 2 + 1)^2 = 1024$). -/
theorem nonvacuity_exists_kDiophantineTuple_two_two :
    ∃ S : Finset (ZMod 1031), IsKDiophantineTuple 2 2 S := by
  have hp : Nat.Prime 1031 := by norm_num
  have hbound : (4 : ℝ) ^ ((2 : ℕ).choose (2 - 1) + 1) *
      ((((2 : ℕ).choose (2 - 1) : ℝ) / 2 + (2 : ℝ) + 1) ^ 2) < (1031 : ℝ) := by
    norm_num
  exact exists_kDiophantineTuple (by decide) (by decide) hp hbound

/-- Concrete non-vacuity of `exists_threeDiophantineTuple` at $m = 3, p = 7753$
($7753 > 2^{3^2 - 3 - 2}(3^2 + 3 \cdot 3 + 4)^2 = 7744$). -/
theorem nonvacuity_exists_threeDiophantineTuple_three :
    ∃ S : Finset (ZMod 7753), IsKDiophantineTuple 3 3 S := by
  have hp : Nat.Prime 7753 := by norm_num
  exact exists_threeDiophantineTuple (by decide) hp (by decide)

/-- Universal non-vacuity of `exists_kDiophantineTuple`: for every $1 \le k \le m$, there exist
primes satisfying all hypotheses of `exists_kDiophantineTuple` simultaneously, yielding a
$k$-Diophantine $m$-tuple in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem nonvacuity_exists_kDiophantineTuple_forall {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ p : ℕ, p.Prime ∧
      ((4 : ℝ) ^ (m.choose (k - 1) + 1) *
        (((m.choose (k - 1) : ℝ) / 2 + (m : ℝ) + 1) ^ 2) < (p : ℝ)) ∧
      ∃ S : Finset (ZMod p), IsKDiophantineTuple k m S := by
  obtain ⟨p, hge, hp⟩ :=
    Nat.exists_infinite_primes (4 ^ m.choose (k - 1) * (m.choose (k - 1) + 2 * m + 2) ^ 2 + 1)
  have hbound : (4 : ℝ) ^ (m.choose (k - 1) + 1) *
      (((m.choose (k - 1) : ℝ) / 2 + (m : ℝ) + 1) ^ 2) < (p : ℝ) := by
    rw [bound_real_eq_nat]
    exact_mod_cast (by omega : 4 ^ m.choose (k - 1) * (m.choose (k - 1) + 2 * m + 2) ^ 2 < p)
  exact ⟨p, hp, hbound, exists_kDiophantineTuple hk hkm hp hbound⟩

end Papers.arxiv_2201_06232
