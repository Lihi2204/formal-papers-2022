module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baian Liu, JiaYan Yap, "Longest and
   Shortest Factorizations in Embedding Dimension Three", arXiv:2209.12113,
   https://arxiv.org/abs/2209.12113, DOI: https://doi.org/10.2140/involve.2023.16.673. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12113.Reduction

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): At Most Two Betti Elements (`Thm:2Betti`) and Dichotomy Proposition

This file formalizes the second half of Section 3 of Baian Liu and JiaYan Yap, *Longest and
Shortest Factorizations in Embedding Dimension Three* (`arXiv:2209.12113`, *Involve* 16 (2023)
673–688):

- Exact factorization structure for `S = ⟨a m₁, a m₂, b m₁ + c m₂⟩` with `|Betti(S)| ≤ 2`:
  characterizations of `Z(a m₁ m₂)` and `Z(a (b m₁ + c m₂))`, and exact formulas for `α(S)` and
  `β(S)` in every generator ordering.
- §3 Theorem 3.8 (`Thm:2Betti`): all four longest-factorization cases (`L1`–`L4`) and all four
  shortest-factorization cases (`l1`–`l4`). Cases `L1`, `L2`, `l2`, `l3` match the paper verbatim;
  cases `L3`, `L4`, `l1`, `l4` are proved in their repaired general forms covering the `b = 0` /
  `c = 0` multi-step regime (`k ∈ {1, ..., ⌊g m₁ / c⌋}` resp. `{1, ..., ⌊g m₂ / b⌋}`), together
  with corollaries giving the paper's stated formulas when `b ≠ 0` / `c ≠ 0` or `k_max = 1`
  (see `README.md#formalization-notes` Item 4).
- §3 Proposition 3.15: `forall_maxLength_or_forall_minimalLength_of_embeddingDimension_eq_three`,
  proving that every numerical semigroup `S = ⟨n_0, n_1, n_2⟩` of embedding dimension `3` satisfies
  `(∀ x ∈ S, L(x + n_0) = L(x) + 1) ∨ (∀ x ∈ S, ℓ(x + n_2) = ℓ(x) + 1)`.
-/

@[expose] public section

open AddSubmonoid

namespace Papers.arxiv_2209_12113

/-! ### Arithmetic helpers for `⟨a m₁, a m₂, b m₁ + c m₂⟩` -/

section TwoBettiHelpers

private lemma fin3_sum_tb {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    (f : Fin S.embeddingDimension → ℕ) :
    (∑ i : Fin S.embeddingDimension, f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr h3.symm), Fin.sum_univ_three]
  rfl

private lemma mkFact3_mem_tb {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    {x0 x1 x2 y : ℕ}
    (hsum : x0 * S.orderedMinGen ⟨0, by omega⟩ + x1 * S.orderedMinGen ⟨1, by omega⟩ +
      x2 * S.orderedMinGen ⟨2, by omega⟩ = y) :
    (Pi.single ⟨0, by omega⟩ x0 + Pi.single ⟨1, by omega⟩ x1 + Pi.single ⟨2, by omega⟩ x2 :
      Fin S.embeddingDimension → ℕ) ∈ S.orderedFactorizations y := by
  let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
  let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
  let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
  have h01 : e0 ≠ e1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e1] at hv; omega
  have h02 : e0 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e2] at hv; omega
  have h12 : e1 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e1, e2] at hv; omega
  rw [mem_orderedFactorizations_iff, fin3_sum_tb h3]
  change ((Pi.single e0 x0 + Pi.single e1 x1 + Pi.single e2 x2 : Fin S.embeddingDimension → ℕ) e0) *
      S.orderedMinGen e0 +
    ((Pi.single e0 x0 + Pi.single e1 x1 + Pi.single e2 x2 : Fin S.embeddingDimension → ℕ) e1) *
      S.orderedMinGen e1 +
    ((Pi.single e0 x0 + Pi.single e1 x1 + Pi.single e2 x2 : Fin S.embeddingDimension → ℕ) e2) *
      S.orderedMinGen e2 = y
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm,
    Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12,
    Pi.single_eq_of_ne h12.symm, add_zero, zero_add]
  exact hsum

private lemma mkFact3_apply_tb {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3) (x0 x1 x2 : ℕ) :
    let f : Fin S.embeddingDimension → ℕ :=
      Pi.single ⟨0, by omega⟩ x0 + Pi.single ⟨1, by omega⟩ x1 + Pi.single ⟨2, by omega⟩ x2
    f ⟨0, by omega⟩ = x0 ∧ f ⟨1, by omega⟩ = x1 ∧ f ⟨2, by omega⟩ = x2 := by
  let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
  let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
  let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
  have h01 : e0 ≠ e1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e1] at hv; omega
  have h02 : e0 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e0, e2] at hv; omega
  have h12 : e1 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e1, e2] at hv; omega
  refine ⟨?_, ?_, ?_⟩
  · change (Pi.single e0 x0 + Pi.single e1 x1 + Pi.single e2 x2 :
      Fin S.embeddingDimension → ℕ) e0 = x0
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02,
      add_zero]
  · change (Pi.single e0 x0 + Pi.single e1 x1 + Pi.single e2 x2 :
      Fin S.embeddingDimension → ℕ) e1 = x1
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm,
      Pi.single_eq_of_ne h12, zero_add, add_zero]
  · change (Pi.single e0 x0 + Pi.single e1 x1 + Pi.single e2 x2 :
      Fin S.embeddingDimension → ℕ) e2 = x2
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h02.symm,
      Pi.single_eq_of_ne h12.symm, zero_add]

/-- Coprime 2-variable linear relation in `ℕ`: if `gcd(m₁, m₂) = 1` and
`u * m₁ + v * m₂ = w * m₁`, then there exists `g : ℕ` with `u + g * m₂ = w` and `v = g * m₁`. -/
private lemma coprime_lin_comb_left {m₁ m₂ u v w : ℕ} (hcop : m₁.Coprime m₂)
    (hm1 : 0 < m₁) (heq : u * m₁ + v * m₂ = w * m₁) :
    ∃ g : ℕ, u + g * m₂ = w ∧ v = g * m₁ := by
  have hdvd : m₁ ∣ v * m₂ := ⟨w - u, by
    have hle : u ≤ w := by nlinarith
    rw [Nat.mul_sub]
    have h1 : m₁ * w = w * m₁ := mul_comm _ _
    have h2 : m₁ * u = u * m₁ := mul_comm _ _
    omega⟩
  obtain ⟨g, hg⟩ := hcop.dvd_of_dvd_mul_right hdvd
  refine ⟨g, ?_, by rw [hg, mul_comm]⟩
  have h1 : (u + g * m₂) * m₁ = w * m₁ := by rw [add_mul]; rw [hg] at heq; linarith
  exact Nat.eq_of_mul_eq_mul_right hm1 h1

/-- Symmetric coprime 2-variable linear relation in `ℕ`: if `gcd(m₁, m₂) = 1` and
`u * m₁ + v * m₂ = w * m₂`, then there exists `g : ℕ` with `v + g * m₁ = w` and `u = g * m₂`. -/
private lemma coprime_lin_comb_right {m₁ m₂ u v w : ℕ} (hcop : m₁.Coprime m₂)
    (hm2 : 0 < m₂) (heq : u * m₁ + v * m₂ = w * m₂) :
    ∃ g : ℕ, v + g * m₁ = w ∧ u = g * m₂ := by
  have h := coprime_lin_comb_left hcop.symm hm2 (by linarith : v * m₂ + u * m₁ = w * m₂)
  exact h

/-- Ceiling division `(n + d - 1) / d` characterization for `0 < d`. -/
private lemma ceilDiv_le_iff {n d g : ℕ} (hd : 0 < d) :
    (n + d - 1) / d ≤ g ↔ n ≤ g * d := by
  constructor
  · intro h
    have h1 : (n + d - 1) / d * d ≤ g * d := Nat.mul_le_mul_right d h
    have h2 : n + d - 1 = d * ((n + d - 1) / d) + (n + d - 1) % d := (Nat.div_add_mod _ _).symm
    have h3 : (n + d - 1) % d < d := Nat.mod_lt _ hd
    have h4 : d * ((n + d - 1) / d) = (n + d - 1) / d * d := mul_comm _ _
    omega
  · intro h
    rw [Nat.div_le_iff_le_mul_add_pred hd]
    have h1 : d * g = g * d := mul_comm _ _
    omega

/-- Ceiling division `(n + d - 1) / d` times `d` is at least `n`. -/
private lemma le_ceilDiv_mul {n d : ℕ} (hd : 0 < d) :
    n ≤ (n + d - 1) / d * d :=
  (ceilDiv_le_iff hd).mp le_rfl

/-- Parameter predicate for a numerical semigroup `S = ⟨a m₁, a m₂, b m₁ + c m₂⟩` of embedding
dimension `3` with at most two Betti elements: `1 < m₁ < m₂`, `gcd(m₁, m₂) = 1`, `2 ≤ a`,
`2 ≤ b + c`, and `gcd(a, b m₁ + c m₂) = 1`. -/
def IsTwoBettiParam (S : AddSubmonoid ℕ) (a b c m₁ m₂ : ℕ) : Prop :=
  1 < m₁ ∧ m₁ < m₂ ∧ m₁.Coprime m₂ ∧ 2 ≤ a ∧ 2 ≤ b + c ∧
  a.Coprime (b * m₁ + c * m₂) ∧
  S.minimalGenerators = {a * m₁, a * m₂, b * m₁ + c * m₂}

private lemma mem_closure_twoBetti {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂) :
    a * m₁ ∈ S ∧ a * m₂ ∈ S ∧ b * m₁ + c * m₂ ∈ S := by
  have h1 : a * m₁ ∈ S.minimalGenerators := by rw [hp.2.2.2.2.2.2]; simp
  have h2 : a * m₂ ∈ S.minimalGenerators := by rw [hp.2.2.2.2.2.2]; simp
  have h3 : b * m₁ + c * m₂ ∈ S.minimalGenerators := by rw [hp.2.2.2.2.2.2]; simp
  exact ⟨minimalGenerators_subset S h1, minimalGenerators_subset S h2,
    minimalGenerators_subset S h3⟩

/-- If `a m₁ < a m₂ < b m₁ + c m₂`, then the ordered minimal generators of `S` are
`a m₁`, `a m₂`, `b m₁ + c m₂`. -/
private lemma minGen_order_one {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord : a * m₂ < b * m₁ + c * m₂) :
    ∃ h3 : S.embeddingDimension = 3,
      S.orderedMinGen ⟨0, by omega⟩ = a * m₁ ∧
      S.orderedMinGen ⟨1, by omega⟩ = a * m₂ ∧
      S.orderedMinGen ⟨2, by omega⟩ = b * m₁ + c * m₂ := by
  have ha_pos : 0 < a := by have := hp.2.2.2.1; omega
  have hlt1 : a * m₁ < a * m₂ := Nat.mul_lt_mul_of_pos_left hp.2.1 ha_pos
  exact minGen_eq_of_minimalGenerators_eq_three hp.2.2.2.2.2.2 hlt1 hord

/-- If `a m₁ < b m₁ + c m₂ < a m₂`, then the ordered minimal generators of `S` are
`a m₁`, `b m₁ + c m₂`, `a m₂`. -/
private lemma minGen_order_two {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord1 : a * m₁ < b * m₁ + c * m₂) (hord2 : b * m₁ + c * m₂ < a * m₂) :
    ∃ h3 : S.embeddingDimension = 3,
      S.orderedMinGen ⟨0, by omega⟩ = a * m₁ ∧
      S.orderedMinGen ⟨1, by omega⟩ = b * m₁ + c * m₂ ∧
      S.orderedMinGen ⟨2, by omega⟩ = a * m₂ := by
  have hmin : S.minimalGenerators = {a * m₁, b * m₁ + c * m₂, a * m₂} := by
    rw [hp.2.2.2.2.2.2]; ext x; simp; tauto
  exact minGen_eq_of_minimalGenerators_eq_three hmin hord1 hord2

/-- If `b m₁ + c m₂ < a m₁ < a m₂`, then the ordered minimal generators of `S` are
`b m₁ + c m₂`, `a m₁`, `a m₂`. -/
private lemma minGen_order_three {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord : b * m₁ + c * m₂ < a * m₁) :
    ∃ h3 : S.embeddingDimension = 3,
      S.orderedMinGen ⟨0, by omega⟩ = b * m₁ + c * m₂ ∧
      S.orderedMinGen ⟨1, by omega⟩ = a * m₁ ∧
      S.orderedMinGen ⟨2, by omega⟩ = a * m₂ := by
  have ha_pos : 0 < a := by have := hp.2.2.2.1; omega
  have hlt2 : a * m₁ < a * m₂ := Nat.mul_lt_mul_of_pos_left hp.2.1 ha_pos
  have hmin : S.minimalGenerators = {b * m₁ + c * m₂, a * m₁, a * m₂} := by
    rw [hp.2.2.2.2.2.2]; ext x; simp; tauto
  exact minGen_eq_of_minimalGenerators_eq_three hmin hord hlt2

/-- Characterization of factorizations `(x, y)` of `a (b m₁ + c m₂)` using only `a m₁` and `a m₂`
(i.e. `x * (a m₁) + y * (a m₂) = a * (b m₁ + c m₂)`): every such pair satisfies
`x + y ≤ b + c + (c / m₁) * (m₂ - m₁)` and `b + c - (b / m₂) * (m₂ - m₁) ≤ x + y`,
and both bounds are attained. -/
private lemma twoBetti_abcm_fact_bounds {a b c m₁ m₂ x y : ℕ}
    (hm1 : 1 < m₁) (hm12 : m₁ < m₂) (hcop : m₁.Coprime m₂) (ha : 2 ≤ a)
    (heq : x * (a * m₁) + y * (a * m₂) = a * (b * m₁ + c * m₂)) :
    x + y ≤ b + c + (c / m₁) * (m₂ - m₁) ∧
      ((b : ℤ) + c + (b / m₂ : ℕ) * ((m₁ : ℤ) - m₂)) ≤ (x : ℤ) + y := by
  have ha_pos : 0 < a := by omega
  have hcancel : x * m₁ + y * m₂ = b * m₁ + c * m₂ := by
    apply Nat.eq_of_mul_eq_mul_left ha_pos
    linarith
  have hz : ((x : ℤ) - b) * m₁ = ((c : ℤ) - y) * m₂ := by
    have h : (x : ℤ) * m₁ + (y : ℤ) * m₂ = (b : ℤ) * m₁ + (c : ℤ) * m₂ := by exact_mod_cast hcancel
    linarith
  have hdvd : (m₁ : ℤ) ∣ ((c : ℤ) - y) := by
    have hcop_z : IsCoprime (m₁ : ℤ) (m₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have h1 : (m₁ : ℤ) ∣ ((c : ℤ) - y) * m₂ := ⟨(x : ℤ) - b, by linarith⟩
    exact hcop_z.dvd_of_dvd_mul_right h1
  obtain ⟨t, ht⟩ := hdvd
  have hx_eq : (x : ℤ) = b + t * m₂ := by
    have h1 : ((x : ℤ) - b - t * m₂) * m₁ = 0 := by rw [ht] at hz; linarith
    have hm1_ne : (m₁ : ℤ) ≠ 0 := by omega
    have := (mul_eq_zero.mp h1).resolve_right hm1_ne
    linarith
  have hy_eq : (y : ℤ) = c - t * m₁ := by linarith
  have ht_le : t ≤ (c / m₁ : ℕ) := by
    have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg y
    have htm : t * (m₁ : ℤ) ≤ c := by linarith
    have hdiv : (c : ℤ) < ((c / m₁ : ℕ) + 1) * (m₁ : ℤ) := by
      have := Nat.div_add_mod c m₁
      have := Nat.mod_lt c (show 0 < m₁ by omega)
      have h1 : c < (c / m₁ + 1) * m₁ := by nlinarith
      exact_mod_cast h1
    nlinarith
  have ht_ge : -((b / m₂ : ℕ) : ℤ) ≤ t := by
    have hx0 : (0 : ℤ) ≤ x := Nat.cast_nonneg x
    have htm : -(b : ℤ) ≤ t * (m₂ : ℤ) := by linarith
    have hdiv : (b : ℤ) < ((b / m₂ : ℕ) + 1) * (m₂ : ℤ) := by
      have := Nat.div_add_mod b m₂
      have := Nat.mod_lt b (show 0 < m₂ by omega)
      have h1 : b < (b / m₂ + 1) * m₂ := by nlinarith
      exact_mod_cast h1
    nlinarith
  have hsum_z : (x : ℤ) + y = b + c + t * ((m₂ : ℤ) - m₁) := by linarith
  have hdiff_pos : (0 : ℤ) < (m₂ : ℤ) - m₁ := by omega
  constructor
  · have h1 : (x : ℤ) + y ≤ b + c + (c / m₁ : ℕ) * ((m₂ : ℤ) - m₁) := by nlinarith
    have h2 : ((b + c + (c / m₁) * (m₂ - m₁) : ℕ) : ℤ) =
        b + c + (c / m₁ : ℕ) * ((m₂ : ℤ) - m₁) := by
      push_cast; rw [Nat.cast_sub (le_of_lt hm12)]
    omega
  · nlinarith

end TwoBettiHelpers

/-! ### Longest Factorization Lengths for `|Betti(S)| ≤ 2` (`Thm:2Betti`, Cases L1–L4) -/

section TwoBettiLongest

/-- If `a m₁ < a m₂ < b m₁ + c m₂`, then `L(x + n_0) = L(x) + 1` holds for all `x ∈ S`. -/
theorem twoBetti_maxLength_case1 {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord : a * m₂ < b * m₁ + c * m₂) :
    ∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0, by
      obtain ⟨h3, _⟩ := minGen_order_one hp hord; omega⟩) = S.maxFactLength x + 1 := by
  obtain ⟨h3, hm0, hm1, hm2⟩ := minGen_order_one hp hord
  obtain ⟨hm1_gt, hm12, hcop_m, ha2, hbc2, hcop_a, _⟩ := hp
  have hal_eq : alpha S = m₁ := by
    apply le_antisymm
    · refine alpha_le h3 ?_ ?_
      · rw [hm0, hm1]; nlinarith
      · rw [hm0, hm1]
        have hsub : m₁ * (a * m₂) - a * m₁ = (m₂ - 1) * (a * m₁) := by
          rw [Nat.sub_mul, one_mul]; ring_nf
        rw [hsub, ← hm0, ← smul_eq_mul]
        exact nsmul_mem (S.orderedMinGen_mem _) _
    · obtain ⟨hal_le, hal_mem⟩ := alpha_spec h3
      obtain ⟨f, hf⟩ := (S.nonempty_orderedFactorizations_iff).mpr hal_mem
      have hf1 := alpha_fact_mid_eq_zero h3 hf
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hm0, hm1, hm2] at hsum
      have hfull : (f ⟨0, by omega⟩ + 1) * (a * m₁) + f ⟨2, by omega⟩ * (b * m₁ + c * m₂) =
          alpha S * (a * m₂) := by
        rw [add_mul, one_mul]; rw [hm0, hm1] at hal_le; omega
      have hdvd_a : a ∣ f ⟨2, by omega⟩ := by
        have h1 : a ∣ f ⟨2, by omega⟩ * (b * m₁ + c * m₂) := by
          refine ⟨alpha S * m₂ - (f ⟨0, by omega⟩ + 1) * m₁, ?_⟩
          have hle : (f ⟨0, by omega⟩ + 1) * m₁ ≤ alpha S * m₂ := by nlinarith
          rw [Nat.mul_sub]
          have : a * ((f ⟨0, by omega⟩ + 1) * m₁) = (f ⟨0, by omega⟩ + 1) * (a * m₁) := by ring
          have : a * (alpha S * m₂) = alpha S * (a * m₂) := by ring
          omega
        exact hcop_a.dvd_of_dvd_mul_right h1
      obtain ⟨k, hk⟩ := hdvd_a
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [hk, mul_zero, zero_mul, add_zero] at hfull
        have hdiv : (f ⟨0, by omega⟩ + 1) * m₁ = alpha S * m₂ :=
          Nat.eq_of_mul_eq_mul_left (show 0 < a by omega) (by linarith)
        have hm1_dvd : m₁ ∣ alpha S :=
          hcop_m.dvd_of_dvd_mul_right ⟨f ⟨0, by omega⟩ + 1, by linarith⟩
        have hal_pos : 0 < alpha S := by have := two_le_alpha h3; omega
        exact Nat.le_of_dvd hal_pos hm1_dvd
      · by_cases hlt : alpha S < m₁
        · have hcancel : (f ⟨0, by omega⟩ + 1) * m₁ + k * (b * m₁ + c * m₂) = alpha S * m₂ :=
            Nat.eq_of_mul_eq_mul_left (show 0 < a by omega) (by rw [hk] at hfull; linarith)
          have hrewrite : (f ⟨0, by omega⟩ + 1 + k * b) * m₁ + (k * c) * m₂ = alpha S * m₂ := by
            linarith
          obtain ⟨g, hg1, hg2⟩ := coprime_lin_comb_right hcop_m (by omega) hrewrite
          have hg_pos : 0 < g := by
            rcases Nat.eq_zero_or_pos g with rfl | hpos
            · omega
            · exact hpos
          have : m₁ ≤ g * m₁ := Nat.le_mul_of_pos_left _ hg_pos
          omega
        · omega
  rw [← Classical.not_not (a := ∀ x ∈ S, _)]
  intro hnot
  have hex : ∃ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0,
      by omega⟩) ≠ S.maxFactLength x + 1 := by
    push Not at hnot; exact hnot
  have hall := (maxLength_alpha_ne_iff h3).mp ((exists_maxLength_ne_iff_alpha h3).mp hex)
  let g : Fin S.embeddingDimension → ℕ :=
    Pi.single ⟨0, by omega⟩ m₂ + Pi.single ⟨1, by omega⟩ 0 + Pi.single ⟨2, by omega⟩ 0
  have hg : g ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) :=
    mkFact3_mem_tb h3 (by rw [hal_eq, hm0, hm1]; ring)
  have hga := mkFact3_apply_tb h3 m₂ 0 0
  have hlt := hall g hg hga.2.1
  dsimp only [g] at hlt
  rw [hga.1, hga.2.2, hal_eq] at hlt
  omega

/-- If `a m₁ < b m₁ + c m₂ < a m₂` and `b ≠ 0`, then `L(x + n_0) = L(x) + 1` holds for all
`x ∈ S` if and only if `a ≤ b + c + (c / m₁) * (m₂ - m₁)`. -/
theorem twoBetti_maxLength_case2 {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord1 : a * m₁ < b * m₁ + c * m₂) (hord2 : b * m₁ + c * m₂ < a * m₂)
    (hb : b ≠ 0) :
    (∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0, by
      obtain ⟨h3, _⟩ := minGen_order_two hp hord1 hord2; omega⟩) = S.maxFactLength x + 1) ↔
      a ≤ b + c + (c / m₁) * (m₂ - m₁) := by
  obtain ⟨h3, hm0, hm1, hm2⟩ := minGen_order_two hp hord1 hord2
  obtain ⟨hm1_gt, hm12, hcop_m, ha2, hbc2, hcop_a, _⟩ := hp
  have hal_eq : alpha S = a := by
    apply le_antisymm
    · refine alpha_le h3 ?_ ?_
      · rw [hm0, hm1]; nlinarith
      · rw [hm0, hm1]
        have hsub : a * (b * m₁ + c * m₂) - a * m₁ = (b - 1) * (a * m₁) + c * (a * m₂) := by
          rw [Nat.sub_mul, one_mul]
          have : a * m₁ ≤ b * (a * m₁) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hb)
          have h1 : a * (b * m₁ + c * m₂) = b * (a * m₁) + c * (a * m₂) := by ring
          omega
        rw [hsub, ← hm0, ← hm2]
        exact add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
          (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
    · obtain ⟨hal_le, hal_mem⟩ := alpha_spec h3
      obtain ⟨f, hf⟩ := (S.nonempty_orderedFactorizations_iff).mpr hal_mem
      have hf1 := alpha_fact_mid_eq_zero h3 hf
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hm0, hm1, hm2] at hsum
      have hfull : (f ⟨0, by omega⟩ + 1) * (a * m₁) + f ⟨2, by omega⟩ * (a * m₂) =
          alpha S * (b * m₁ + c * m₂) := by
        rw [add_mul, one_mul]; rw [hm0, hm1] at hal_le; omega
      have hdvd : a ∣ alpha S * (b * m₁ + c * m₂) :=
        ⟨(f ⟨0, by omega⟩ + 1) * m₁ + f ⟨2, by omega⟩ * m₂, by linarith⟩
      have ha_dvd := hcop_a.dvd_of_dvd_mul_right hdvd
      have hal_pos : 0 < alpha S := by have := two_le_alpha h3; omega
      exact Nat.le_of_dvd hal_pos ha_dvd
  have hiff : (∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0,
      by omega⟩) = S.maxFactLength x + 1) ↔
      ¬ (∀ f ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩),
        f ⟨1, by omega⟩ = 0 → f ⟨0, by omega⟩ + f ⟨2, by omega⟩ < alpha S) := by
    rw [← maxLength_alpha_ne_iff h3, ← exists_maxLength_ne_iff_alpha h3]
    push Not; rfl
  rw [hiff]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨f, hf, hf1, hge⟩ := hnot
    have hsum := (mem_orderedFactorizations_iff S).mp hf
    rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hal_eq, hm0, hm1, hm2] at hsum
    have hbd := (twoBetti_abcm_fact_bounds hm1_gt hm12 hcop_m ha2 hsum).1
    omega
  · intro hle hall
    let x0 := b + (c / m₁) * m₂
    let z0 := c - (c / m₁) * m₁
    let g : Fin S.embeddingDimension → ℕ :=
      Pi.single ⟨0, by omega⟩ x0 + Pi.single ⟨1, by omega⟩ 0 + Pi.single ⟨2, by omega⟩ z0
    have hdiv_le : (c / m₁) * m₁ ≤ c := Nat.div_mul_le_self c m₁
    have hg : g ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) := by
      refine mkFact3_mem_tb h3 ?_
      rw [hal_eq, hm0, hm1, hm2, zero_mul, add_zero]
      have h1 : z0 * (a * m₂) + (c / m₁) * m₁ * (a * m₂) = c * (a * m₂) := by
        rw [← add_mul, Nat.sub_add_cancel hdiv_le]
      have h2 : x0 * (a * m₁) = b * (a * m₁) + (c / m₁) * m₁ * (a * m₂) := by
        dsimp only [x0]; ring
      linarith
    have hga := mkFact3_apply_tb h3 x0 0 z0
    have hlt := hall g hg hga.2.1
    dsimp only [g] at hlt
    rw [hga.1, hga.2.2, hal_eq] at hlt
    have hlen : x0 + z0 = b + c + (c / m₁) * (m₂ - m₁) := by
      dsimp only [x0, z0]
      rw [Nat.mul_sub]
      have : (c / m₁) * m₁ ≤ (c / m₁) * m₂ := Nat.mul_le_mul_left _ (le_of_lt hm12)
      omega
    omega

/-- If `b m₁ + c m₂ < a m₁ < a m₂`, let `g = ⌈c / m₁⌉ = (c + m₁ - 1) / m₁`. Then
`α(S) = b + g * m₂`, and:
- when `b ≠ 0`, `L(x + n_0) = L(x) + 1` for all `x ∈ S` iff `b + g * m₂ ≤ a + g * m₁ - c`;
- when `b = 0` (so `c > 0` and `c < a`), `L(x + n_0) = L(x) + 1` for all `x ∈ S` iff
  `g * m₂ ≤ g * m₁ + ((g * m₁) / c) * (a - c)` (see `README.md#formalization-notes` Item 4). -/
theorem twoBetti_maxLength_case3_general {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord : b * m₁ + c * m₂ < a * m₁) :
    let g := (c + m₁ - 1) / m₁
    alpha S = b + g * m₂ ∧
    ((∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0, by
      obtain ⟨h3, _⟩ := minGen_order_three hp hord; omega⟩) = S.maxFactLength x + 1) ↔
      if b = 0 then
        g * m₂ ≤ g * m₁ + ((g * m₁) / c) * (a - c)
      else
        b + g * m₂ ≤ a + g * m₁ - c) := by
  intro g
  obtain ⟨h3, hm0, hm1, hm2⟩ := minGen_order_three hp hord
  obtain ⟨hm1_gt, hm12, hcop_m, ha2, hbc2, hcop_a, _⟩ := hp
  have hm1_pos : 0 < m₁ := by omega
  have hg_mul : c ≤ g * m₁ := le_ceilDiv_mul hm1_pos
  have hal_eq : alpha S = b + g * m₂ := by
    apply le_antisymm
    · refine alpha_le h3 ?_ ?_
      · rw [hm0, hm1]
        have : a * (b * m₁ + c * m₂) = b * (a * m₁) + c * (a * m₂) := by ring
        have h1 : c * m₂ ≤ g * m₁ * m₂ := Nat.mul_le_mul_right m₂ hg_mul
        have h2 : a * (b * m₁ + c * m₂) ≤ (b + g * m₂) * (a * m₁) := by nlinarith
        have : b * m₁ + c * m₂ ≤ a * (b * m₁ + c * m₂) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rw [hm0, hm1]
        have hsub : (b + g * m₂) * (a * m₁) - (b * m₁ + c * m₂) =
            (a - 1) * (b * m₁ + c * m₂) + (g * m₁ - c) * (a * m₂) := by
          rw [Nat.sub_mul, Nat.sub_mul, one_mul]
          have h1 : b * m₁ + c * m₂ ≤ a * (b * m₁ + c * m₂) :=
            Nat.le_mul_of_pos_left _ (by omega)
          have h2 : c * (a * m₂) ≤ g * m₁ * (a * m₂) := Nat.mul_le_mul_right _ hg_mul
          have h3' : a * (b * m₁ + c * m₂) + g * m₁ * (a * m₂) =
              (b + g * m₂) * (a * m₁) + c * (a * m₂) := by ring
          omega
        rw [hsub, ← hm0, ← hm2]
        exact add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
          (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
    · obtain ⟨hal_le, hal_mem⟩ := alpha_spec h3
      obtain ⟨f, hf⟩ := (S.nonempty_orderedFactorizations_iff).mpr hal_mem
      have hf1 := alpha_fact_mid_eq_zero h3 hf
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hm0, hm1, hm2] at hsum
      have hfull : (f ⟨0, by omega⟩ + 1) * (b * m₁ + c * m₂) + f ⟨2, by omega⟩ * (a * m₂) =
          alpha S * (a * m₁) := by
        rw [add_mul, one_mul]; rw [hm0, hm1] at hal_le; omega
      have hdvd : a ∣ (f ⟨0, by omega⟩ + 1) * (b * m₁ + c * m₂) := by
        refine ⟨alpha S * m₁ - f ⟨2, by omega⟩ * m₂, ?_⟩
        have hle : f ⟨2, by omega⟩ * m₂ ≤ alpha S * m₁ := by nlinarith
        rw [Nat.mul_sub]
        have : a * (alpha S * m₁) = alpha S * (a * m₁) := by ring
        have : a * (f ⟨2, by omega⟩ * m₂) = f ⟨2, by omega⟩ * (a * m₂) := by ring
        omega
      obtain ⟨k, hk⟩ := hcop_a.dvd_of_dvd_mul_right hdvd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · omega
        · exact hpos
      have hcancel : k * b * m₁ + (k * c + f ⟨2, by omega⟩) * m₂ = alpha S * m₁ := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < a by omega)
        rw [hk] at hfull; linarith
      obtain ⟨g', hg'1, hg'2⟩ := coprime_lin_comb_left hcop_m hm1_pos hcancel
      have hg_le : g ≤ g' := by
        rw [ceilDiv_le_iff hm1_pos]
        have : c ≤ k * c := Nat.le_mul_of_pos_left _ hk_pos
        omega
      have : b ≤ k * b := Nat.le_mul_of_pos_left _ hk_pos
      have : g * m₂ ≤ g' * m₂ := Nat.mul_le_mul_right m₂ hg_le
      omega
  refine ⟨hal_eq, ?_⟩
  have hiff : (∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0,
      by omega⟩) = S.maxFactLength x + 1) ↔
      ¬ (∀ f ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩),
        f ⟨1, by omega⟩ = 0 → f ⟨0, by omega⟩ + f ⟨2, by omega⟩ < alpha S) := by
    rw [← maxLength_alpha_ne_iff h3, ← exists_maxLength_ne_iff_alpha h3]
    push Not; rfl
  rw [hiff]
  split_ifs with hb0
  · subst hb0
    have hc_pos : 0 < c := by omega
    have hca : c < a := by nlinarith
    have hkc_le : ((g * m₁) / c) * c ≤ g * m₁ := Nat.div_mul_le_self (g * m₁) c
    constructor
    · intro hnot
      push Not at hnot
      obtain ⟨f, hf, hf1, hge⟩ := hnot
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hal_eq, hm0, hm1, hm2, zero_mul, zero_add,
        zero_add] at hsum
      have hdvd : a ∣ f ⟨0, by omega⟩ * (c * m₂) := by
        refine ⟨g * m₂ * m₁ - f ⟨2, by omega⟩ * m₂, ?_⟩
        have h1 : a * (g * m₂ * m₁) = g * m₂ * (a * m₁) := by ring
        have h2 : a * (f ⟨2, by omega⟩ * m₂) = f ⟨2, by omega⟩ * (a * m₂) := by ring
        have hle : f ⟨2, by omega⟩ * m₂ ≤ g * m₂ * m₁ :=
          Nat.le_of_mul_le_mul_left (by omega) (show 0 < a by omega)
        rw [Nat.mul_sub]
        omega
      have hcop_ac : a.Coprime (c * m₂) := by simpa using hcop_a
      obtain ⟨k, hk⟩ := hcop_ac.dvd_of_dvd_mul_right hdvd
      have hcancel : (k * c + f ⟨2, by omega⟩) * m₂ = g * m₁ * m₂ := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < a by omega)
        rw [hk] at hsum; linarith
      have hkc : k * c + f ⟨2, by omega⟩ = g * m₁ :=
        Nat.eq_of_mul_eq_mul_right (show 0 < m₂ by omega) hcancel
      have hk_le : k ≤ (g * m₁) / c := by
        rw [Nat.le_div_iff_mul_le hc_pos]; omega
      have hlen_le : f ⟨0, by omega⟩ + f ⟨2, by omega⟩ ≤ g * m₁ + ((g * m₁) / c) * (a - c) := by
        rw [hk]
        have hka : a * k = k * a := mul_comm a k
        have h1 : k * a + f ⟨2, by omega⟩ = g * m₁ + k * (a - c) := by
          rw [Nat.mul_sub]
          have : k * c ≤ k * a := Nat.mul_le_mul_left _ (le_of_lt hca)
          omega
        have h2 : k * (a - c) ≤ ((g * m₁) / c) * (a - c) := Nat.mul_le_mul_right _ hk_le
        omega
      rw [hal_eq, zero_add] at hge
      omega
    · intro hle hall
      let kmax := (g * m₁) / c
      let x0 := kmax * a
      let z0 := g * m₁ - kmax * c
      let f0 : Fin S.embeddingDimension → ℕ :=
        Pi.single ⟨0, by omega⟩ x0 + Pi.single ⟨1, by omega⟩ 0 + Pi.single ⟨2, by omega⟩ z0
      have hf0 : f0 ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) := by
        refine mkFact3_mem_tb h3 ?_
        rw [hal_eq, hm0, hm1, hm2, zero_mul, zero_add, zero_add, zero_mul, add_zero]
        have h1 : z0 * (a * m₂) + kmax * c * (a * m₂) = g * m₁ * (a * m₂) := by
          rw [← add_mul, Nat.sub_add_cancel hkc_le]
        have h2 : x0 * (c * m₂) = kmax * c * (a * m₂) := by dsimp only [x0]; ring
        have h3' : g * m₂ * (a * m₁) = g * m₁ * (a * m₂) := by ring
        linarith
      have hfa := mkFact3_apply_tb h3 x0 0 z0
      have hlt := hall f0 hf0 hfa.2.1
      dsimp only [f0] at hlt
      rw [hfa.1, hfa.2.2, hal_eq, zero_add] at hlt
      have hlen : x0 + z0 = g * m₁ + ((g * m₁) / c) * (a - c) := by
        dsimp only [x0, z0, kmax]
        rw [Nat.mul_sub]
        have : ((g * m₁) / c) * c ≤ ((g * m₁) / c) * a := Nat.mul_le_mul_left _ (le_of_lt hca)
        omega
      omega
  · constructor
    · intro hnot
      push Not at hnot
      obtain ⟨f, hf, hf1, hge⟩ := hnot
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hal_eq, hm0, hm1, hm2] at hsum
      have hdvd : a ∣ f ⟨0, by omega⟩ * (b * m₁ + c * m₂) := by
        refine ⟨(b + g * m₂) * m₁ - f ⟨2, by omega⟩ * m₂, ?_⟩
        have h1 : a * ((b + g * m₂) * m₁) = (b + g * m₂) * (a * m₁) := by ring
        have h2 : a * (f ⟨2, by omega⟩ * m₂) = f ⟨2, by omega⟩ * (a * m₂) := by ring
        have hle : f ⟨2, by omega⟩ * m₂ ≤ (b + g * m₂) * m₁ :=
          Nat.le_of_mul_le_mul_left (by omega) (show 0 < a by omega)
        rw [Nat.mul_sub]
        omega
      obtain ⟨k, hk⟩ := hcop_a.dvd_of_dvd_mul_right hdvd
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [mul_zero] at hk
        rw [hk, zero_mul, zero_add] at hsum
        have hlt : f ⟨2, by omega⟩ < b + g * m₂ := by
          have hbg_pos : 0 < b + g * m₂ := by omega
          have hlt1 : (b + g * m₂) * (a * m₁) < (b + g * m₂) * (a * m₂) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hm12 (by omega)) hbg_pos
          exact Nat.lt_of_mul_lt_mul_right
            (by omega : f ⟨2, by omega⟩ * (a * m₂) < (b + g * m₂) * (a * m₂))
        rw [hk, zero_add, hal_eq] at hge
        omega
      · have hcancel : k * b * m₁ + (k * c + f ⟨2, by omega⟩) * m₂ = (b + g * m₂) * m₁ := by
          apply Nat.eq_of_mul_eq_mul_left (show 0 < a by omega)
          rw [hk] at hsum; linarith
        obtain ⟨g', hg'1, hg'2⟩ := coprime_lin_comb_left hcop_m hm1_pos hcancel
        have hg_le : g ≤ g' := by
          rw [ceilDiv_le_iff hm1_pos]
          have : c ≤ k * c := Nat.le_mul_of_pos_left _ hk_pos
          omega
        have hk1 : k = 1 := by
          have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
          have hgm2 : g * m₂ ≤ g' * m₂ := Nat.mul_le_mul_right m₂ hg_le
          by_contra hne1
          have hk2 : 2 ≤ k := by omega
          have h2b : 2 * b ≤ k * b := Nat.mul_le_mul_right b hk2
          omega
        subst hk1
        have hg_eq : g' = g := by
          have : g' * m₂ = g * m₂ := by omega
          exact Nat.eq_of_mul_eq_mul_right (show 0 < m₂ by omega) this
        subst hg_eq
        rw [mul_one] at hk
        rw [one_mul] at hg'2
        rw [hk, hal_eq] at hge
        omega
    · intro hle hall
      let f0 : Fin S.embeddingDimension → ℕ :=
        Pi.single ⟨0, by omega⟩ a + Pi.single ⟨1, by omega⟩ 0 +
          Pi.single ⟨2, by omega⟩ (g * m₁ - c)
      have hf0 : f0 ∈ S.orderedFactorizations (alpha S * S.orderedMinGen ⟨1, by omega⟩) := by
        refine mkFact3_mem_tb h3 ?_
        rw [hal_eq, hm0, hm1, hm2, zero_mul, add_zero]
        have h1 : (g * m₁ - c) * (a * m₂) + c * (a * m₂) = g * m₁ * (a * m₂) := by
          rw [← add_mul, Nat.sub_add_cancel hg_mul]
        have h2 : a * (b * m₁ + c * m₂) + g * m₁ * (a * m₂) =
            (b + g * m₂) * (a * m₁) + c * (a * m₂) := by ring
        linarith
      have hfa := mkFact3_apply_tb h3 a 0 (g * m₁ - c)
      have hlt := hall f0 hf0 hfa.2.1
      dsimp only [f0] at hlt
      rw [hfa.1, hfa.2.2, hal_eq] at hlt
      omega

/-- When `b m₁ + c m₂ < a m₁ < a m₂` and `b ≠ 0`, `L(x + n_0) = L(x) + 1` holds for all `x ∈ S`
if and only if `b + ⌈c / m₁⌉ m₂ ≤ a + ⌈c / m₁⌉ m₁ - c`. -/
theorem twoBetti_maxLength_case3_of_ne_zero {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord : b * m₁ + c * m₂ < a * m₁) (hb : b ≠ 0) :
    let g := (c + m₁ - 1) / m₁
    (∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0, by
      obtain ⟨h3, _⟩ := minGen_order_three hp hord; omega⟩) = S.maxFactLength x + 1) ↔
      b + g * m₂ ≤ a + g * m₁ - c := by
  have h := (twoBetti_maxLength_case3_general hp hord).2
  simpa [hb] using h

/-- If `a m₁ < b m₁ + c m₂ < a m₂` and `b = 0`, let `g = ⌈m₁ / c⌉ = (m₁ + c - 1) / c` and
`k_max = (g * c) / m₁`. Then `L(x + n_0) = L(x) + 1` for all `x ∈ S` iff
`g * a ≤ g * c + k_max * (m₂ - m₁)` (see `README.md#formalization-notes` Item 4). -/
theorem twoBetti_maxLength_case4_general {S : AddSubmonoid ℕ} {a c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a 0 c m₁ m₂)
    (hord1 : a * m₁ < 0 * m₁ + c * m₂) (hord2 : 0 * m₁ + c * m₂ < a * m₂) :
    let g := (m₁ + c - 1) / c
    (∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0, by
      obtain ⟨h3, _⟩ := minGen_order_two hp hord1 hord2; omega⟩) = S.maxFactLength x + 1) ↔
      g * a ≤ g * c + ((g * c) / m₁) * (m₂ - m₁) := by
  intro g
  obtain ⟨hm1_gt, hm12, hcop_m, ha2, hbc2, hcop_a, hmin⟩ := hp
  have hc_ge2 : 2 ≤ c := by omega
  have hca : c < a := by nlinarith
  have hcop_ca : c.Coprime a := by
    have : a.Coprime (c * m₂) := by simpa using hcop_a
    exact this.coprime_mul_right_right.symm
  have hcop_m2_am1 : m₂.Coprime (m₁ * a) := by
    have : a.Coprime (c * m₂) := by simpa using hcop_a
    exact hcop_m.symm.mul_right (this.coprime_mul_left_right.symm)
  have hp' : IsTwoBettiParam S m₂ 0 m₁ c a := by
    refine ⟨by omega, hca, hcop_ca, by omega, by omega, by simpa using hcop_m2_am1, ?_⟩
    rw [hmin]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, zero_mul, zero_add]
    have h1 : m₂ * c = c * m₂ := mul_comm _ _
    have h2 : m₂ * a = a * m₂ := mul_comm _ _
    have h3' : m₁ * a = a * m₁ := mul_comm _ _
    rw [h1, h2, h3']
    tauto
  have hord' : 0 * c + m₁ * a < m₂ * c := by nlinarith
  have hres := (twoBetti_maxLength_case3_general hp' hord').2
  simpa only [↓reduceIte] using hres

/-- When `a m₁ < c m₂ < a m₂`, `b = 0`, and `((⌈m₁ / c⌉ * c) / m₁) = 1` (in particular whenever
`c < 2 * m₁`), `L(x + n_0) = L(x) + 1` holds for all `x ∈ S` if and only if
`⌈m₁ / c⌉ * a ≤ ⌈m₁ / c⌉ * c + m₂ - m₁`. -/
theorem twoBetti_maxLength_case4_of_kmax_eq_one {S : AddSubmonoid ℕ} {a c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a 0 c m₁ m₂)
    (hord1 : a * m₁ < 0 * m₁ + c * m₂) (hord2 : 0 * m₁ + c * m₂ < a * m₂)
    (hk1 : ((m₁ + c - 1) / c * c) / m₁ = 1) :
    let g := (m₁ + c - 1) / c
    (∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0, by
      obtain ⟨h3, _⟩ := minGen_order_two hp hord1 hord2; omega⟩) = S.maxFactLength x + 1) ↔
      g * a ≤ g * c + m₂ - m₁ := by
  intro g
  have h := twoBetti_maxLength_case4_general hp hord1 hord2
  change (∀ x ∈ S, _) ↔ g * a ≤ g * c + ((g * c) / m₁) * (m₂ - m₁) at h
  rw [hk1, one_mul] at h
  have hm12 := hp.2.1
  rw [h]
  omega

end TwoBettiLongest

/-! ### Shortest Factorization Lengths for `|Betti(S)| ≤ 2` (`Thm:2Betti`, Cases l1–l4) -/

section TwoBettiShortest

/-- If `a m₁ < a m₂ < b m₁ + c m₂`, let `g = ⌈b / m₂⌉ = (b + m₂ - 1) / m₂`. Then
`β(S) = c + g * m₁`, and:
- when `c ≠ 0`, `ℓ(x + n_2) = ℓ(x) + 1` for all `x ∈ S` iff
  `g * m₂ - b + a ≤ c + g * m₁`;
- when `c = 0` (so `b > a`), `ℓ(x + n_2) = ℓ(x) + 1` for all `x ∈ S` iff
  `(g * m₂ : ℤ) - ((g * m₂) / b : ℕ) * ((b : ℤ) - a) ≤ g * m₁` (see `README.md#formalization-notes`
  Item 4). -/
theorem twoBetti_minimalLength_case1_general {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord : a * m₂ < b * m₁ + c * m₂) :
    let g := (b + m₂ - 1) / m₂
    beta S = c + g * m₁ ∧
    ((∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2, by
      obtain ⟨h3, _⟩ := minGen_order_one hp hord; omega⟩) = S.minimalLength x + 1) ↔
      if c = 0 then
        (g * m₂ : ℤ) - ((g * m₂) / b : ℕ) * ((b : ℤ) - a) ≤ (g * m₁ : ℤ)
      else
        g * m₂ - b + a ≤ c + g * m₁) := by
  intro g
  obtain ⟨h3, hm0, hm1, hm2⟩ := minGen_order_one hp hord
  obtain ⟨hm1_gt, hm12, hcop_m, ha2, hbc2, hcop_a, _⟩ := hp
  have hm2_pos : 0 < m₂ := by omega
  have hg_mul : b ≤ g * m₂ := le_ceilDiv_mul hm2_pos
  have hbe_eq : beta S = c + g * m₁ := by
    apply le_antisymm
    · refine beta_le h3 ?_ ?_
      · rw [hm1, hm2]
        have h1 : a * (b * m₁ + c * m₂) ≤ (c + g * m₁) * (a * m₂) := by nlinarith
        have h2 : b * m₁ + c * m₂ ≤ a * (b * m₁ + c * m₂) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rw [hm1, hm2]
        have hsub : (c + g * m₁) * (a * m₂) - (b * m₁ + c * m₂) =
            (g * m₂ - b) * (a * m₁) + (a - 1) * (b * m₁ + c * m₂) := by
          rw [Nat.sub_mul, Nat.sub_mul, one_mul]
          have h1 : b * m₁ + c * m₂ ≤ a * (b * m₁ + c * m₂) :=
            Nat.le_mul_of_pos_left _ (by omega)
          have h2 : b * (a * m₁) ≤ g * m₂ * (a * m₁) := Nat.mul_le_mul_right _ hg_mul
          have h3' : a * (b * m₁ + c * m₂) + g * m₂ * (a * m₁) =
              (c + g * m₁) * (a * m₂) + b * (a * m₁) := by ring
          omega
        rw [hsub, ← hm0, ← hm2]
        exact add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
          (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
    · obtain ⟨hbe_le, hbe_mem⟩ := beta_spec h3
      obtain ⟨f, hf⟩ := (S.nonempty_orderedFactorizations_iff).mpr hbe_mem
      have hf1 := beta_fact_mid_eq_zero h3 hf
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hm0, hm1, hm2] at hsum
      have hfull : f ⟨0, by omega⟩ * (a * m₁) + (f ⟨2, by omega⟩ + 1) * (b * m₁ + c * m₂) =
          beta S * (a * m₂) := by
        rw [add_mul, one_mul]; rw [hm1, hm2] at hbe_le; omega
      have hdvd : a ∣ (f ⟨2, by omega⟩ + 1) * (b * m₁ + c * m₂) := by
        refine ⟨beta S * m₂ - f ⟨0, by omega⟩ * m₁, ?_⟩
        have hle : f ⟨0, by omega⟩ * m₁ ≤ beta S * m₂ := by nlinarith
        rw [Nat.mul_sub]
        have : a * (beta S * m₂) = beta S * (a * m₂) := by ring
        have : a * (f ⟨0, by omega⟩ * m₁) = f ⟨0, by omega⟩ * (a * m₁) := by ring
        omega
      obtain ⟨k, hk⟩ := hcop_a.dvd_of_dvd_mul_right hdvd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · omega
        · exact hpos
      have hcancel : (f ⟨0, by omega⟩ + k * b) * m₁ + k * c * m₂ = beta S * m₂ := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < a by omega)
        rw [hk] at hfull; linarith
      obtain ⟨g', hg'1, hg'2⟩ := coprime_lin_comb_right hcop_m hm2_pos hcancel
      have hg_le : g ≤ g' := by
        rw [ceilDiv_le_iff hm2_pos]
        have : b ≤ k * b := Nat.le_mul_of_pos_left _ hk_pos
        omega
      have : c ≤ k * c := Nat.le_mul_of_pos_left _ hk_pos
      have : g * m₁ ≤ g' * m₁ := Nat.mul_le_mul_right m₁ hg_le
      omega
  refine ⟨hbe_eq, ?_⟩
  have hiff : (∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2,
      by omega⟩) = S.minimalLength x + 1) ↔
      ¬ (∀ f ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩),
        f ⟨1, by omega⟩ = 0 → beta S < f ⟨0, by omega⟩ + f ⟨2, by omega⟩) := by
    rw [← minimalLength_beta_ne_iff h3, ← exists_minimalLength_ne_iff_beta h3]
    push Not; rfl
  rw [hiff]
  split_ifs with hc0
  · subst hc0
    have hb_pos : 0 < b := by omega
    have hab : a < b := by nlinarith
    have hkb_le : ((g * m₂) / b) * b ≤ g * m₂ := Nat.div_mul_le_self (g * m₂) b
    constructor
    · intro hnot
      push Not at hnot
      obtain ⟨f, hf, hf1, hle⟩ := hnot
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hbe_eq, hm0, hm1, hm2, zero_mul, add_zero,
        zero_add] at hsum
      have hdvd : a ∣ f ⟨2, by omega⟩ * (b * m₁) := by
        refine ⟨g * m₁ * m₂ - f ⟨0, by omega⟩ * m₁, ?_⟩
        have hle' : f ⟨0, by omega⟩ * m₁ ≤ g * m₁ * m₂ := by nlinarith
        rw [Nat.mul_sub]
        have h1 : a * (g * m₁ * m₂) = g * m₁ * (a * m₂) := by ring
        have h2 : a * (f ⟨0, by omega⟩ * m₁) = f ⟨0, by omega⟩ * (a * m₁) := by ring
        omega
      have hcop_ab : a.Coprime (b * m₁) := by simpa using hcop_a
      obtain ⟨k, hk⟩ := hcop_ab.dvd_of_dvd_mul_right hdvd
      have hcancel : (f ⟨0, by omega⟩ + k * b) * m₁ = g * m₂ * m₁ := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < a by omega)
        rw [hk] at hsum; linarith
      have hkb : f ⟨0, by omega⟩ + k * b = g * m₂ :=
        Nat.eq_of_mul_eq_mul_right (show 0 < m₁ by omega) hcancel
      have hk_le : k ≤ (g * m₂) / b := by
        rw [Nat.le_div_iff_mul_le hb_pos]; omega
      rw [hbe_eq, zero_add] at hle
      have h1 : (f ⟨0, by omega⟩ : ℤ) + f ⟨2, by omega⟩ =
          (g * m₂ : ℤ) - (k : ℤ) * ((b : ℤ) - a) := by
        have hkb_z : (f ⟨0, by omega⟩ : ℤ) + (k : ℤ) * b = g * m₂ := by exact_mod_cast hkb
        have hk_z : (f ⟨2, by omega⟩ : ℤ) = (a : ℤ) * k := by exact_mod_cast hk
        linarith
      have h2 : (k : ℤ) * ((b : ℤ) - a) ≤ ((g * m₂) / b : ℕ) * ((b : ℤ) - a) := by
        have hk_z : (k : ℤ) ≤ ((g * m₂) / b : ℕ) := by exact_mod_cast hk_le
        have hba : (0 : ℤ) ≤ (b : ℤ) - a := by omega
        exact mul_le_mul_of_nonneg_right hk_z hba
      have hle_z : (f ⟨0, by omega⟩ : ℤ) + f ⟨2, by omega⟩ ≤ (g * m₁ : ℤ) := by exact_mod_cast hle
      linarith
    · intro hle hall
      let kmax := (g * m₂) / b
      let x0 := g * m₂ - kmax * b
      let z0 := kmax * a
      let f0 : Fin S.embeddingDimension → ℕ :=
        Pi.single ⟨0, by omega⟩ x0 + Pi.single ⟨1, by omega⟩ 0 + Pi.single ⟨2, by omega⟩ z0
      have hf0 : f0 ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩) := by
        refine mkFact3_mem_tb h3 ?_
        rw [hbe_eq, hm0, hm1, hm2, zero_mul, add_zero, zero_add, zero_mul, add_zero]
        have h1 : x0 * (a * m₁) + kmax * b * (a * m₁) = g * m₂ * (a * m₁) := by
          rw [← add_mul, Nat.sub_add_cancel hkb_le]
        have h2 : z0 * (b * m₁) = kmax * b * (a * m₁) := by dsimp only [z0]; ring
        have h3' : g * m₁ * (a * m₂) = g * m₂ * (a * m₁) := by ring
        linarith
      have hfa := mkFact3_apply_tb h3 x0 0 z0
      have hlt := hall f0 hf0 hfa.2.1
      dsimp only [f0] at hlt
      rw [hfa.1, hfa.2.2, hbe_eq, zero_add] at hlt
      have hlen_z : (x0 : ℤ) + z0 = (g * m₂ : ℤ) - (kmax : ℤ) * ((b : ℤ) - a) := by
        have h1 : (x0 : ℤ) = (g * m₂ : ℤ) - (kmax : ℤ) * b := by
          have : kmax * b ≤ g * m₂ := hkb_le
          dsimp only [x0]; rw [Nat.cast_sub this]; push_cast; ring
        have h2 : (z0 : ℤ) = (kmax : ℤ) * a := by dsimp only [z0]; push_cast; ring
        linarith
      have hlt_z : (g * m₁ : ℤ) < (x0 : ℤ) + z0 := by exact_mod_cast hlt
      linarith
  · constructor
    · intro hnot
      push Not at hnot
      obtain ⟨f, hf, hf1, hle⟩ := hnot
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hbe_eq, hm0, hm1, hm2] at hsum
      have hdvd : a ∣ f ⟨2, by omega⟩ * (b * m₁ + c * m₂) := by
        refine ⟨(c + g * m₁) * m₂ - f ⟨0, by omega⟩ * m₁, ?_⟩
        have h1 : a * ((c + g * m₁) * m₂) = (c + g * m₁) * (a * m₂) := by ring
        have h2 : a * (f ⟨0, by omega⟩ * m₁) = f ⟨0, by omega⟩ * (a * m₁) := by ring
        have hle' : f ⟨0, by omega⟩ * m₁ ≤ (c + g * m₁) * m₂ :=
          Nat.le_of_mul_le_mul_left (by omega) (show 0 < a by omega)
        rw [Nat.mul_sub]
        omega
      obtain ⟨k, hk⟩ := hcop_a.dvd_of_dvd_mul_right hdvd
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [mul_zero] at hk
        rw [hk, zero_mul, add_zero] at hsum
        have hgt : c + g * m₁ < f ⟨0, by omega⟩ := by
          have hpos : 0 < c + g * m₁ := by omega
          have hlt1 : (c + g * m₁) * (a * m₁) < (c + g * m₁) * (a * m₂) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hm12 (by omega)) hpos
          exact Nat.lt_of_mul_lt_mul_right
            (by omega : (c + g * m₁) * (a * m₁) < f ⟨0, by omega⟩ * (a * m₁))
        rw [hk, add_zero, hbe_eq] at hle
        omega
      · have hcancel : (f ⟨0, by omega⟩ + k * b) * m₁ + k * c * m₂ = (c + g * m₁) * m₂ := by
          apply Nat.eq_of_mul_eq_mul_left (show 0 < a by omega)
          rw [hk] at hsum; linarith
        obtain ⟨g', hg'1, hg'2⟩ := coprime_lin_comb_right hcop_m hm2_pos hcancel
        have hg_le : g ≤ g' := by
          rw [ceilDiv_le_iff hm2_pos]
          have : b ≤ k * b := Nat.le_mul_of_pos_left _ hk_pos
          omega
        have hk1 : k = 1 := by
          have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
          have hgm1 : g * m₁ ≤ g' * m₁ := Nat.mul_le_mul_right m₁ hg_le
          by_contra hne1
          have hk2 : 2 ≤ k := by omega
          have h2c : 2 * c ≤ k * c := Nat.mul_le_mul_right c hk2
          omega
        subst hk1
        have hg_eq : g' = g := by
          have : g' * m₁ = g * m₁ := by omega
          exact Nat.eq_of_mul_eq_mul_right (show 0 < m₁ by omega) this
        subst hg_eq
        rw [mul_one] at hk
        rw [one_mul] at hg'2
        rw [hk, hbe_eq] at hle
        omega
    · intro hle hall
      let f0 : Fin S.embeddingDimension → ℕ :=
        Pi.single ⟨0, by omega⟩ (g * m₂ - b) + Pi.single ⟨1, by omega⟩ 0 +
          Pi.single ⟨2, by omega⟩ a
      have hf0 : f0 ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩) := by
        refine mkFact3_mem_tb h3 ?_
        rw [hbe_eq, hm0, hm1, hm2, zero_mul, add_zero]
        have h1 : (g * m₂ - b) * (a * m₁) + b * (a * m₁) = g * m₂ * (a * m₁) := by
          rw [← add_mul, Nat.sub_add_cancel hg_mul]
        have h2 : a * (b * m₁ + c * m₂) + g * m₂ * (a * m₁) =
            (c + g * m₁) * (a * m₂) + b * (a * m₁) := by ring
        linarith
      have hfa := mkFact3_apply_tb h3 (g * m₂ - b) 0 a
      have hlt := hall f0 hf0 hfa.2.1
      dsimp only [f0] at hlt
      rw [hfa.1, hfa.2.2, hbe_eq] at hlt
      omega

/-- When `a m₁ < a m₂ < b m₁ + c m₂` and `c ≠ 0`, `ℓ(x + n_2) = ℓ(x) + 1` holds for all `x ∈ S`
if and only if `⌈b / m₂⌉ m₂ - b + a ≤ c + ⌈b / m₂⌉ m₁`. -/
theorem twoBetti_minimalLength_case1_of_ne_zero {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord : a * m₂ < b * m₁ + c * m₂) (hc : c ≠ 0) :
    let g := (b + m₂ - 1) / m₂
    (∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2, by
      obtain ⟨h3, _⟩ := minGen_order_one hp hord; omega⟩) = S.minimalLength x + 1) ↔
      g * m₂ - b + a ≤ c + g * m₁ := by
  have h := (twoBetti_minimalLength_case1_general hp hord).2
  simpa [hc] using h

/-- If `a m₁ < b m₁ + c m₂ < a m₂` and `c ≠ 0`, then `ℓ(x + n_2) = ℓ(x) + 1` holds for all
`x ∈ S` if and only if `(b : ℤ) + c + (b / m₂) * ((m₁ : ℤ) - m₂) ≤ a` (stated in `ℤ` to avoid
`ℕ` truncation of `m₁ - m₂`). -/
theorem twoBetti_minimalLength_case2 {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord1 : a * m₁ < b * m₁ + c * m₂) (hord2 : b * m₁ + c * m₂ < a * m₂)
    (hc : c ≠ 0) :
    (∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2, by
      obtain ⟨h3, _⟩ := minGen_order_two hp hord1 hord2; omega⟩) = S.minimalLength x + 1) ↔
      (b : ℤ) + c + (b / m₂ : ℕ) * ((m₁ : ℤ) - m₂) ≤ a := by
  obtain ⟨h3, hm0, hm1, hm2⟩ := minGen_order_two hp hord1 hord2
  obtain ⟨hm1_gt, hm12, hcop_m, ha2, hbc2, hcop_a, _⟩ := hp
  have hbe_eq : beta S = a := by
    apply le_antisymm
    · refine beta_le h3 ?_ ?_
      · rw [hm1, hm2]
        have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero hc
        have : m₂ ≤ b * m₁ + c * m₂ := by nlinarith
        exact Nat.mul_le_mul_left a this
      · rw [hm1, hm2]
        have hsub : a * (b * m₁ + c * m₂) - a * m₂ = b * (a * m₁) + (c - 1) * (a * m₂) := by
          rw [Nat.sub_mul, one_mul]
          have : a * m₂ ≤ c * (a * m₂) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc)
          have h1 : a * (b * m₁ + c * m₂) = b * (a * m₁) + c * (a * m₂) := by ring
          omega
        rw [hsub, ← hm0, ← hm2]
        exact add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
          (by rw [← smul_eq_mul]; exact nsmul_mem (S.orderedMinGen_mem _) _)
    · obtain ⟨hbe_le, hbe_mem⟩ := beta_spec h3
      obtain ⟨f, hf⟩ := (S.nonempty_orderedFactorizations_iff).mpr hbe_mem
      have hf1 := beta_fact_mid_eq_zero h3 hf
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hm0, hm1, hm2] at hsum
      have hfull : f ⟨0, by omega⟩ * (a * m₁) + (f ⟨2, by omega⟩ + 1) * (a * m₂) =
          beta S * (b * m₁ + c * m₂) := by
        rw [add_mul, one_mul]; rw [hm1, hm2] at hbe_le; omega
      have hdvd : a ∣ beta S * (b * m₁ + c * m₂) :=
        ⟨f ⟨0, by omega⟩ * m₁ + (f ⟨2, by omega⟩ + 1) * m₂, by linarith⟩
      have ha_dvd := hcop_a.dvd_of_dvd_mul_right hdvd
      have hbe_pos : 0 < beta S := by have := two_le_beta h3; omega
      exact Nat.le_of_dvd hbe_pos ha_dvd
  have hiff : (∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2,
      by omega⟩) = S.minimalLength x + 1) ↔
      ¬ (∀ f ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩),
        f ⟨1, by omega⟩ = 0 → beta S < f ⟨0, by omega⟩ + f ⟨2, by omega⟩) := by
    rw [← minimalLength_beta_ne_iff h3, ← exists_minimalLength_ne_iff_beta h3]
    push Not; rfl
  rw [hiff]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨f, hf, hf1, hle⟩ := hnot
    have hsum := (mem_orderedFactorizations_iff S).mp hf
    rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hbe_eq, hm0, hm1, hm2] at hsum
    have hbd := (twoBetti_abcm_fact_bounds hm1_gt hm12 hcop_m ha2 hsum).2
    rw [hbe_eq] at hle
    have hle_z : (f ⟨0, by omega⟩ : ℤ) + f ⟨2, by omega⟩ ≤ a := by exact_mod_cast hle
    linarith
  · intro hle hall
    let x0 := b - (b / m₂) * m₂
    let z0 := c + (b / m₂) * m₁
    let g : Fin S.embeddingDimension → ℕ :=
      Pi.single ⟨0, by omega⟩ x0 + Pi.single ⟨1, by omega⟩ 0 + Pi.single ⟨2, by omega⟩ z0
    have hdiv_le : (b / m₂) * m₂ ≤ b := Nat.div_mul_le_self b m₂
    have hg : g ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩) := by
      refine mkFact3_mem_tb h3 ?_
      rw [hbe_eq, hm0, hm1, hm2, zero_mul, add_zero]
      have h1 : x0 * (a * m₁) + (b / m₂) * m₂ * (a * m₁) = b * (a * m₁) := by
        rw [← add_mul, Nat.sub_add_cancel hdiv_le]
      have h2 : z0 * (a * m₂) = c * (a * m₂) + (b / m₂) * m₂ * (a * m₁) := by
        dsimp only [z0]; ring
      linarith
    have hga := mkFact3_apply_tb h3 x0 0 z0
    have hlt := hall g hg hga.2.1
    dsimp only [g] at hlt
    rw [hga.1, hga.2.2, hbe_eq] at hlt
    have hlen_z : (x0 : ℤ) + z0 = (b : ℤ) + c + (b / m₂ : ℕ) * ((m₁ : ℤ) - m₂) := by
      have hx : (x0 : ℤ) = (b : ℤ) - (b / m₂ : ℕ) * m₂ := by
        dsimp only [x0]; rw [Nat.cast_sub hdiv_le]; push_cast; ring
      have hz : (z0 : ℤ) = (c : ℤ) + (b / m₂ : ℕ) * m₁ := by dsimp only [z0]; push_cast; ring
      linarith
    have hlt_z : (a : ℤ) < (x0 : ℤ) + z0 := by exact_mod_cast hlt
    linarith

/-- If `b m₁ + c m₂ < a m₁ < a m₂`, then `ℓ(x + n_2) = ℓ(x) + 1` holds for all `x ∈ S`. -/
theorem twoBetti_minimalLength_case3 {S : AddSubmonoid ℕ} {a b c m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b c m₁ m₂)
    (hord : b * m₁ + c * m₂ < a * m₁) :
    ∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2, by
      obtain ⟨h3, _⟩ := minGen_order_three hp hord; omega⟩) = S.minimalLength x + 1 := by
  obtain ⟨h3, hm0, hm1, hm2⟩ := minGen_order_three hp hord
  obtain ⟨hm1_gt, hm12, hcop_m, ha2, hbc2, hcop_a, _⟩ := hp
  have hbe_eq : beta S = m₂ := by
    apply le_antisymm
    · refine beta_le h3 ?_ ?_
      · rw [hm1, hm2]; nlinarith
      · rw [hm1, hm2]
        have hsub : m₂ * (a * m₁) - a * m₂ = (m₁ - 1) * (a * m₂) := by
          rw [Nat.sub_mul, one_mul]; ring_nf
        rw [hsub, ← hm2, ← smul_eq_mul]
        exact nsmul_mem (S.orderedMinGen_mem _) _
    · obtain ⟨hbe_le, hbe_mem⟩ := beta_spec h3
      obtain ⟨f, hf⟩ := (S.nonempty_orderedFactorizations_iff).mpr hbe_mem
      have hf1 := beta_fact_mid_eq_zero h3 hf
      have hsum := (mem_orderedFactorizations_iff S).mp hf
      rw [fin3_sum_tb h3, hf1, zero_mul, add_zero, hm0, hm1, hm2] at hsum
      have hfull : f ⟨0, by omega⟩ * (b * m₁ + c * m₂) + (f ⟨2, by omega⟩ + 1) * (a * m₂) =
          beta S * (a * m₁) := by
        rw [add_mul, one_mul]; rw [hm1, hm2] at hbe_le; omega
      have hdvd : a ∣ f ⟨0, by omega⟩ * (b * m₁ + c * m₂) := by
        refine ⟨beta S * m₁ - (f ⟨2, by omega⟩ + 1) * m₂, ?_⟩
        have hle : (f ⟨2, by omega⟩ + 1) * m₂ ≤ beta S * m₁ := by nlinarith
        rw [Nat.mul_sub]
        have : a * (beta S * m₁) = beta S * (a * m₁) := by ring
        have : a * ((f ⟨2, by omega⟩ + 1) * m₂) = (f ⟨2, by omega⟩ + 1) * (a * m₂) := by ring
        omega
      obtain ⟨k, hk⟩ := hcop_a.dvd_of_dvd_mul_right hdvd
      have hcancel : k * b * m₁ + (k * c + f ⟨2, by omega⟩ + 1) * m₂ = beta S * m₁ := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < a by omega)
        rw [hk] at hfull; linarith
      obtain ⟨g, hg1, hg2⟩ := coprime_lin_comb_left hcop_m (by omega) hcancel
      have hg_pos : 0 < g := by
        rcases Nat.eq_zero_or_pos g with rfl | hpos
        · omega
        · exact hpos
      have : m₂ ≤ g * m₂ := Nat.le_mul_of_pos_left _ hg_pos
      omega
  rw [← Classical.not_not (a := ∀ x ∈ S, _)]
  intro hnot
  have hex : ∃ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2,
      by omega⟩) ≠ S.minimalLength x + 1 := by
    push Not at hnot; exact hnot
  have hall := (minimalLength_beta_ne_iff h3).mp ((exists_minimalLength_ne_iff_beta h3).mp hex)
  let g : Fin S.embeddingDimension → ℕ :=
    Pi.single ⟨0, by omega⟩ 0 + Pi.single ⟨1, by omega⟩ 0 + Pi.single ⟨2, by omega⟩ m₁
  have hg : g ∈ S.orderedFactorizations (beta S * S.orderedMinGen ⟨1, by omega⟩) :=
    mkFact3_mem_tb h3 (by rw [hbe_eq, hm1, hm2]; ring)
  have hga := mkFact3_apply_tb h3 0 0 m₁
  have hlt := hall g hg hga.2.1
  dsimp only [g] at hlt
  rw [hga.1, hga.2.2, hbe_eq] at hlt
  omega

/-- If `a m₁ < b m₁ + c m₂ < a m₂` and `c = 0`, let `g = ⌈m₂ / b⌉ = (m₂ + b - 1) / b` and
`k_max = (g * b) / m₂`. Then `ℓ(x + n_2) = ℓ(x) + 1` for all `x ∈ S` iff
`(g * b : ℤ) - (k_max : ℕ) * ((m₂ : ℤ) - m₁) ≤ g * a` (see `README.md#formalization-notes` Item
4). -/
theorem twoBetti_minimalLength_case4_general {S : AddSubmonoid ℕ} {a b m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b 0 m₁ m₂)
    (hord1 : a * m₁ < b * m₁ + 0 * m₂) (hord2 : b * m₁ + 0 * m₂ < a * m₂) :
    let g := (m₂ + b - 1) / b
    (∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2, by
      obtain ⟨h3, _⟩ := minGen_order_two hp hord1 hord2; omega⟩) = S.minimalLength x + 1) ↔
      (g * b : ℤ) - ((g * b) / m₂ : ℕ) * ((m₂ : ℤ) - m₁) ≤ (g * a : ℤ) := by
  intro g
  obtain ⟨hm1_gt, hm12, hcop_m, ha2, hbc2, hcop_a, hmin⟩ := hp
  have hab : a < b := by nlinarith
  have hcop_ab : a.Coprime b := by
    have : a.Coprime (b * m₁) := by simpa using hcop_a
    exact this.coprime_mul_right_right
  have hcop_m1_am2 : m₁.Coprime (m₂ * a) := by
    have : a.Coprime (b * m₁) := by simpa using hcop_a
    exact hcop_m.mul_right (this.coprime_mul_left_right.symm)
  have hp' : IsTwoBettiParam S m₁ m₂ 0 a b := by
    refine ⟨ha2, hab, hcop_ab, by omega, by omega, by simpa using hcop_m1_am2, ?_⟩
    rw [hmin]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, zero_mul, add_zero]
    have h1 : m₁ * a = a * m₁ := mul_comm _ _
    have h2 : m₁ * b = b * m₁ := mul_comm _ _
    have h3' : m₂ * a = a * m₂ := mul_comm _ _
    rw [h1, h2, h3']
    tauto
  have hord' : m₁ * b < m₂ * a + 0 * b := by nlinarith
  have hres := (twoBetti_minimalLength_case1_general hp' hord').2
  simpa only [↓reduceIte] using hres

/-- When `a m₁ < b m₁ < a m₂`, `c = 0`, and `((⌈m₂ / b⌉ * b) / m₂) = 1` (in particular whenever
`b < 2 * m₂`), `ℓ(x + n_2) = ℓ(x) + 1` holds for all `x ∈ S` if and only if
`(⌈m₂ / b⌉ * b : ℤ) - m₂ + m₁ ≤ ⌈m₂ / b⌉ * a`. -/
theorem twoBetti_minimalLength_case4_of_kmax_eq_one {S : AddSubmonoid ℕ} {a b m₁ m₂ : ℕ}
    (hp : IsTwoBettiParam S a b 0 m₁ m₂)
    (hord1 : a * m₁ < b * m₁ + 0 * m₂) (hord2 : b * m₁ + 0 * m₂ < a * m₂)
    (hk1 : ((m₂ + b - 1) / b * b) / m₂ = 1) :
    let g := (m₂ + b - 1) / b
    (∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2, by
      obtain ⟨h3, _⟩ := minGen_order_two hp hord1 hord2; omega⟩) = S.minimalLength x + 1) ↔
      (g * b : ℤ) - m₂ + m₁ ≤ g * a := by
  intro g
  have h := twoBetti_minimalLength_case4_general hp hord1 hord2
  change (∀ x ∈ S, _) ↔ (g * b : ℤ) - ((g * b) / m₂ : ℕ) * ((m₂ : ℤ) - m₁) ≤ (g * a : ℤ) at h
  rw [hk1] at h
  rw [h]
  push_cast
  constructor <;> intro hi <;> linarith

end TwoBettiShortest

/-! ### Dichotomy Proposition: At Most One Extreme Formula Can Have Exceptions -/

section FinalProposition

/-- For every numerical semigroup `S = ⟨n_0, n_1, n_2⟩` of embedding dimension `3`, either
`L(x + n_0) = L(x) + 1` holds for all `x ∈ S`, or `ℓ(x + n_2) = ℓ(x) + 1` holds for all
`x ∈ S`. -/
theorem forall_maxLength_or_forall_minimalLength_of_embeddingDimension_eq_three
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (h3 : S.embeddingDimension = 3) :
    (∀ x ∈ S, S.maxFactLength (x + S.orderedMinGen ⟨0, by omega⟩) = S.maxFactLength x + 1) ∨
      (∀ x ∈ S, S.minimalLength (x + S.orderedMinGen ⟨2, by omega⟩) = S.minimalLength x + 1) := by
  have hle3 : S.factBettiElements.ncard ≤ 3 := by
    rw [factBettiElements_eq_of_embeddingDimension_eq_three h3]
    exact (Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
  by_cases hB3 : S.factBettiElements.ncard = 3
  · have hS3 : IsThreeBettiEdimThree S := ⟨hS, h3, hB3⟩
    have hL := forall_maxLength_eq_iff_zeroMatrix hS3
    have hl := forall_minimalLength_eq_iff_zeroMatrix hS3
    rcases le_total (associatedZeroMatrix hS3 0 1 + associatedZeroMatrix hS3 2 1)
        (associatedZeroMatrix hS3 1 0 + associatedZeroMatrix hS3 1 2) with hle | hge
    · exact Or.inl (hL.mpr hle)
    · exact Or.inr (hl.mpr hge)
  · have hBle2 : S.factBettiElements.ncard ≤ 2 := by omega
    obtain ⟨a, b, c, m₁, m₂, hm1, hm12, hcop_m, ha2, hbc2, hcop_a, hmin⟩ :=
      (card_factBettiElements_le_two_iff hS h3).mp hBle2
    have hp : IsTwoBettiParam S a b c m₁ m₂ := ⟨hm1, hm12, hcop_m, ha2, hbc2, hcop_a, hmin⟩
    have hcard_eq : ({a * m₁, a * m₂, b * m₁ + c * m₂} : Set ℕ).ncard = 3 := by
      rw [← hmin, ← embeddingDimension_def]; exact h3
    have hne1 : b * m₁ + c * m₂ ≠ a * m₁ := by
      intro heq
      rw [heq] at hcard_eq
      have hsub : ({a * m₁, a * m₂, a * m₁} : Set ℕ) = {a * m₁, a * m₂} := by
        ext x; simp; tauto
      rw [hsub] at hcard_eq
      have hle : ({a * m₁, a * m₂} : Set ℕ).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
      omega
    have hne2 : b * m₁ + c * m₂ ≠ a * m₂ := by
      intro heq
      rw [heq] at hcard_eq
      have hsub : ({a * m₁, a * m₂, a * m₂} : Set ℕ) = {a * m₁, a * m₂} := by
        ext x; simp
      rw [hsub] at hcard_eq
      have hle : ({a * m₁, a * m₂} : Set ℕ).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
      omega
    rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
    · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · exact Or.inr (twoBetti_minimalLength_case3 hp hlt1)
      · by_cases hb0 : b = 0
        · subst hb0
          have hc0 : c ≠ 0 := by omega
          by_contra hnot
          push Not at hnot
          obtain ⟨hnotL, hnotl⟩ := hnot
          have hL4 := (twoBetti_maxLength_case4_general hp hgt1 hlt2).not.mp (by
            push Not; exact hnotL)
          have hl2 := (twoBetti_minimalLength_case2 hp hgt1 hlt2 hc0).not.mp (by
            push Not; exact hnotl)
          set g := (m₁ + c - 1) / c
          have hgm : m₁ ≤ g * c := le_ceilDiv_mul (show 0 < c by omega)
          have hk_ge : 1 ≤ (g * c) / m₁ := by
            rw [Nat.le_div_iff_mul_le (show 0 < m₁ by omega)]; omega
          have hlt_a : (a : ℤ) < c := by
            simp only [Nat.cast_zero, zero_add, Nat.zero_div, zero_mul, add_zero] at hl2
            omega
          have hgt_a : g * c < g * a := by
            have : 0 < ((g * c) / m₁) * (m₂ - m₁) := Nat.mul_pos hk_ge (by omega)
            omega
          have hca : c < a := by nlinarith
          omega
        · by_cases hc0 : c = 0
          · subst hc0
            by_contra hnot
            push Not at hnot
            obtain ⟨hnotL, hnotl⟩ := hnot
            have hL2 := (twoBetti_maxLength_case2 hp hgt1 hlt2 hb0).not.mp (by
              push Not; exact hnotL)
            have hl4 := (twoBetti_minimalLength_case4_general hp hgt1 hlt2).not.mp (by
              push Not; exact hnotl)
            set g := (m₂ + b - 1) / b
            have hgb : m₂ ≤ g * b := le_ceilDiv_mul (Nat.pos_of_ne_zero hb0)
            have hk_ge : 1 ≤ (g * b) / m₂ := by
              rw [Nat.le_div_iff_mul_le (show 0 < m₂ by omega)]; omega
            have hba : b < a := by simp only [add_zero, Nat.zero_div, zero_mul] at hL2; omega
            have h1 : (0 : ℤ) < ((g * b) / m₂ : ℕ) * ((m₂ : ℤ) - m₁) := by
              have h1' : (0 : ℤ) < ((g * b) / m₂ : ℕ) := by exact_mod_cast hk_ge
              have h2' : (0 : ℤ) < (m₂ : ℤ) - m₁ := by omega
              exact mul_pos h1' h2'
            have hab : (g * a : ℤ) < (g * b : ℤ) := by linarith
            have hab' : a < b := by nlinarith
            omega
          · by_contra hnot
            push Not at hnot
            obtain ⟨hnotL, hnotl⟩ := hnot
            have hL2 := (twoBetti_maxLength_case2 hp hgt1 hlt2 hb0).not.mp (by
              push Not; exact hnotL)
            have hl2 := (twoBetti_minimalLength_case2 hp hgt1 hlt2 hc0).not.mp (by
              push Not; exact hnotl)
            have h1 : (0 : ℤ) ≤ (c / m₁ : ℕ) * ((m₂ : ℤ) - m₁) :=
              mul_nonneg (Nat.cast_nonneg _) (by omega)
            have h2 : (b / m₂ : ℕ) * ((m₁ : ℤ) - m₂) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by omega)
            have hL2_z : (b : ℤ) + c + (c / m₁ : ℕ) * ((m₂ : ℤ) - m₁) < a := by
              have hlt : b + c + (c / m₁) * (m₂ - m₁) < a := by omega
              have hcast : ((b + c + (c / m₁) * (m₂ - m₁) : ℕ) : ℤ) =
                  (b : ℤ) + c + (c / m₁ : ℕ) * ((m₂ : ℤ) - m₁) := by
                push_cast; rw [Nat.cast_sub (le_of_lt hm12)]
              omega
            linarith
    · exact Or.inl (twoBetti_maxLength_case1 hp hgt2)

end FinalProposition

end Papers.arxiv_2209_12113
