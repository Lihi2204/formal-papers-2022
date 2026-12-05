module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, "A note on class number of
   certain real cyclotomic field", arXiv:2205.07016 (v1), https://arxiv.org/abs/2205.07016.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07016.PeriodicSqrtCF
public import Papers.arxiv_2205_07016.ContinuedFractionFamily
public import Mathlib.Data.Nat.Squarefree

import PaperLib.NumberTheory.Sieve.PellSquarefree
import Mathlib.Tactic

/-!
# Infinitude of Squarefree Values in the Continued-Fraction Family and Forward Counterexample

Formalization in Lean with standard axioms of the large-square Pell sieve for $x^2 - 1 = r y^2$,
the infinitude of squarefree parameters $d(n) \equiv 3 \pmod 4$ for every `F : CFFamily`, and
the forward-direction counterexample at $a = [1, 2, 1]$ to the parity criterion of
`Proposition \ref{p1}` for `arXiv:2205.07016v1`.

## Main declarations

- `pellSubOne_gap_of_sq_sub_one_eq`, `card_filter_exists_large_sq_dvd_sub_one_le`:
  Brahmagupta--Pell gap inequality for $x^2 - 1 = r y^2$ and large-square-divisor sieve bound
- `exists_ge_squarefree_of_pell_sieve`, `infinite_squarefree_of_pell_sieve`: general squarefree
  sieve for quadratic sequences with $q^2 g(k) = (u k + v)^2 - 1$ and $g(k) \equiv 3 \pmod 4$
- `exists_ge_squarefree_d`, `infinite_squarefree_d`, `infinite_squarefree_d_values`:
  infinitude of squarefree indices $n \ge 1$ and squarefree values $d(n) \equiv 3 \pmod 4$ for
  any `F : CFFamily`
- `prop1_parity_iff_forward_counterexample`: forward-direction counterexample to
  `Proposition \ref{p1}` at $a = [1, 2, 1]$ ($q_3 = 4$ even, $q_2 q_1 = 3$ odd, yet infinitely
  many squarefree $d \equiv 3 \pmod 4$ satisfy `HasPeriodicSqrtCF [1, 2, 1] d z`)
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

/-! ### Large-Square Pell Gap Bound for $x^2 - 1 = r y^2$ -/

/-- For ordered positive integer solutions $(x_1, y_1)$ and $(x_2, y_2)$ to $x^2 - 1 = r y^2$
with $1 \le r$, $2 \le x_1 < x_2$, and $1 \le y_1, y_2$, the Brahmagupta--Pell composition
$(A', B') = (x_1 x_2 - r y_1 y_2, x_1 y_2 - x_2 y_1)$ satisfies $A'^2 - r B'^2 = 1$,
$1 \le B'$, $2 \le A'$, $x_2 = x_1 A' + r y_1 B'$, and $y_1 < x_1 < x_2 - x_1$. -/
theorem pellSubOne_gap_of_sq_sub_one_eq {r x₁ y₁ x₂ y₂ : ℤ}
    (hr : 1 ≤ r) (hx₁ : 2 ≤ x₁) (hx : x₁ < x₂) (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂)
    (h₁ : x₁ ^ 2 - 1 = r * y₁ ^ 2) (h₂ : x₂ ^ 2 - 1 = r * y₂ ^ 2) :
    (x₁ * x₂ - r * y₁ * y₂) ^ 2 - r * (x₁ * y₂ - x₂ * y₁) ^ 2 = 1 ∧
      1 ≤ x₁ * y₂ - x₂ * y₁ ∧ 2 ≤ x₁ * x₂ - r * y₁ * y₂ ∧
      x₂ = x₁ * (x₁ * x₂ - r * y₁ * y₂) + r * y₁ * (x₁ * y₂ - x₂ * y₁) ∧
      y₁ < x₁ ∧ x₁ < x₂ - x₁ := by
  have hnorm : (x₁ * x₂ - r * y₁ * y₂) ^ 2 - r * (x₁ * y₂ - x₂ * y₁) ^ 2 = 1 := by
    linear_combination (x₂ ^ 2 - r * y₂ ^ 2) * h₁ + h₂
  have hBid : (x₁ * y₂ - x₂ * y₁) * (r * (x₁ * y₂ + x₂ * y₁)) = x₂ ^ 2 - x₁ ^ 2 := by
    linear_combination -x₁ ^ 2 * h₂ + x₂ ^ 2 * h₁
  have hsq : x₁ ^ 2 < x₂ ^ 2 := by nlinarith
  have hxy : 0 < x₁ * y₂ + x₂ * y₁ := by nlinarith
  have hrsum : 0 < r * (x₁ * y₂ + x₂ * y₁) := mul_pos (by omega) hxy
  have hB : 1 ≤ x₁ * y₂ - x₂ * y₁ := by nlinarith
  have hAid : y₂ * (x₁ * x₂ - r * y₁ * y₂) = x₂ * (x₁ * y₂ - x₂ * y₁) + y₁ := by
    linear_combination y₁ * h₂
  have hA_pos : 1 ≤ x₁ * x₂ - r * y₁ * y₂ := by nlinarith
  have hA_sq : 2 ≤ (x₁ * x₂ - r * y₁ * y₂) ^ 2 := by nlinarith
  have hA : 2 ≤ x₁ * x₂ - r * y₁ * y₂ := by nlinarith
  have hx2 : x₂ = x₁ * (x₁ * x₂ - r * y₁ * y₂) + r * y₁ * (x₁ * y₂ - x₂ * y₁) := by
    linear_combination -x₂ * h₁
  have hyx : y₁ < x₁ := by
    have hsq_lt : y₁ ^ 2 < x₁ ^ 2 := by nlinarith
    nlinarith
  have hgap : x₁ < x₂ - x₁ := by
    have hrem : x₂ - x₁ =
        x₁ * (x₁ * x₂ - r * y₁ * y₂ - 1) + r * y₁ * (x₁ * y₂ - x₂ * y₁) := by
      linear_combination hx2
    nlinarith
  exact ⟨hnorm, hB, hA, hx2, hyx, hgap⟩

private lemma div_lt_div_of_sq_sub_one_eq_mul_sq {x₁ x₂ r y₁ y₂ P₀ : ℕ}
    (hr : 1 ≤ r) (hx₁ : 2 ≤ x₁) (hx : x₁ < x₂) (hP : 1 ≤ P₀) (hy₁ : P₀ ≤ y₁) (hy₂ : P₀ ≤ y₂)
    (h₁ : x₁ ^ 2 - 1 = r * y₁ ^ 2) (h₂ : x₂ ^ 2 - 1 = r * y₂ ^ 2) :
    x₁ / P₀ < x₂ / P₀ := by
  have h₁' : (x₁ : ℤ) ^ 2 - 1 = (r : ℤ) * (y₁ : ℤ) ^ 2 := by
    have hx_sq : 1 ≤ x₁ ^ 2 := by nlinarith
    zify [hx_sq] at h₁; exact h₁
  have h₂' : (x₂ : ℤ) ^ 2 - 1 = (r : ℤ) * (y₂ : ℤ) ^ 2 := by
    have hx_sq : 1 ≤ x₂ ^ 2 := by nlinarith
    zify [hx_sq] at h₂; exact h₂
  have hgap := pellSubOne_gap_of_sq_sub_one_eq (by omega) (by omega)
    (by exact_mod_cast hx) (by omega) (by omega) h₁' h₂'
  have hadd_le : x₁ + P₀ ≤ x₂ := by
    have hlt_sub : (y₁ : ℤ) < (x₂ : ℤ) - (x₁ : ℤ) :=
      lt_trans hgap.2.2.2.2.1 hgap.2.2.2.2.2
    omega
  have hdiv := Nat.div_le_div_right (c := P₀) hadd_le
  rw [Nat.add_div_right _ hP] at hdiv
  omega

/-- Pell large-square sieve bound for sequences satisfying $q^2 g(k) = (u k + v)^2 - 1$: any
finite subset $S \subseteq [1, M]$ of indices $k$ admitting $y \ge P_0$ with $y^2 \mid g(k)$ has
cardinality at most $\lfloor (X_M^2 - 1) / P_0^2 \rfloor \cdot (\lfloor X_M / P_0 \rfloor + 1)$,
where $X_M = |u M + v|$. -/
theorem card_filter_exists_large_sq_dvd_sub_one_le
    {g : ℕ → ℕ} {u v : ℤ} {q M P₀ : ℕ} (S : Finset ℕ)
    (hq : 1 ≤ q) (hu : 1 ≤ u) (hP : 1 ≤ P₀)
    (hg : ∀ k : ℕ, 1 ≤ k → 2 ≤ u * (k : ℤ) + v ∧
      (q : ℤ) ^ 2 * (g k : ℤ) = (u * (k : ℤ) + v) ^ 2 - 1)
    (hS : ∀ k ∈ S, k ∈ Finset.Icc 1 M ∧ ∃ y : ℕ, P₀ ≤ y ∧ y ^ 2 ∣ g k) :
    S.card ≤ (((u * (M : ℤ) + v).natAbs ^ 2 - 1) / P₀ ^ 2) *
      ((u * (M : ℤ) + v).natAbs / P₀ + 1) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp
  have hk₀_mem := Finset.mem_Icc.mp (hS k₀ hk₀).1
  have hM1 : 1 ≤ M := le_trans hk₀_mem.1 hk₀_mem.2
  have hXM_ge : 2 ≤ u * (M : ℤ) + v := (hg M hM1).1
  set X : ℕ := (u * (M : ℤ) + v).natAbs
  have hX_coe : (X : ℤ) = u * (M : ℤ) + v := Int.natAbs_of_nonneg (by omega)
  set R : ℕ := (X ^ 2 - 1) / P₀ ^ 2
  set Q : ℕ := X / P₀
  have hcard : ((Finset.Icc 1 R) ×ˢ (Finset.Icc 0 Q)).card = R * (Q + 1) := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel_right, Nat.sub_zero]
  rw [← hcard]
  let x (k : ℕ) : ℕ := (u * (k : ℤ) + v).natAbs
  let getY (k : ℕ) : ℕ :=
    if h : ∃ y : ℕ, P₀ ≤ y ∧ y ^ 2 ∣ g k then Classical.choose h else P₀
  let getR (k : ℕ) : ℕ := q ^ 2 * (g k / (getY k) ^ 2)
  have hx_spec {k : ℕ} (hk : 1 ≤ k) :
      (x k : ℤ) = u * (k : ℤ) + v ∧ 2 ≤ x k ∧ q ^ 2 * g k = (x k) ^ 2 - 1 := by
    obtain ⟨hge, heq⟩ := hg k hk
    have hxc : (x k : ℤ) = u * (k : ℤ) + v := Int.natAbs_of_nonneg (by omega)
    have hx2 : 2 ≤ x k := by omega
    have hsq1 : 1 ≤ (x k) ^ 2 := by nlinarith
    have hnat : q ^ 2 * g k = (x k) ^ 2 - 1 := by
      zify [hsq1]; rw [hxc]; exact heq
    exact ⟨hxc, hx2, hnat⟩
  have hY_spec {k : ℕ} (hk : k ∈ S) : P₀ ≤ getY k ∧ (getY k) ^ 2 ∣ g k := by
    dsimp only [getY]; rw [dite_eq_left_of_eq_true (eq_true (hS k hk).2)]
    exact Classical.choose_spec (hS k hk).2
  have hR_spec {k : ℕ} (hk : k ∈ S) :
      1 ≤ getR k ∧ getR k * (getY k) ^ 2 = (x k) ^ 2 - 1 := by
    have hk_mem := Finset.mem_Icc.mp (hS k hk).1
    obtain ⟨_, hx2, hnat⟩ := hx_spec hk_mem.1
    have hmul_g : (g k / (getY k) ^ 2) * (getY k) ^ 2 = g k :=
      Nat.div_mul_cancel (hY_spec hk).2
    have hmul : getR k * (getY k) ^ 2 = (x k) ^ 2 - 1 := by
      dsimp only [getR]; rw [mul_assoc, hmul_g, hnat]
    have hsq4 : 4 ≤ (x k) ^ 2 := by nlinarith
    have hg1 : 1 ≤ g k := by
      by_contra hg0
      have : g k = 0 := by omega
      rw [this, mul_zero] at hnat; omega
    have hdiv_pos : 1 ≤ g k / (getY k) ^ 2 :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul_g; omega
    exact ⟨Nat.mul_pos (Nat.pow_pos hq) hdiv_pos, hmul⟩
  apply Finset.card_le_card_of_injOn (fun k : ℕ ↦ (getR k, x k / P₀))
  · intro k hk
    have hk_mem := Finset.mem_Icc.mp (hS k hk).1
    obtain ⟨hxc, _, _⟩ := hx_spec hk_mem.1
    have hx_le : x k ≤ X := by
      have : u * (k : ℤ) + v ≤ u * (M : ℤ) + v := by nlinarith
      omega
    have hP2_pos : 0 < P₀ ^ 2 := Nat.pow_pos hP
    have hR_le : getR k ≤ R := by
      have hdiv_eq : getR k = ((x k) ^ 2 - 1) / (getY k) ^ 2 := by
        rw [← (hR_spec hk).2, Nat.mul_div_cancel _ (Nat.pow_pos (le_trans hP (hY_spec hk).1))]
      rw [hdiv_eq]
      exact le_trans (Nat.div_le_div_left (Nat.pow_le_pow_left (hY_spec hk).1 2) hP2_pos)
        (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_left hx_le 2) 1))
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨(hR_spec hk).1, hR_le⟩, ⟨Nat.zero_le _, Nat.div_le_div_right hx_le⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_s := Finset.mem_coe.mp hk₁
    have hk₂_s := Finset.mem_coe.mp hk₂
    have hr_eq : getR k₁ = getR k₂ := (Prod.ext_iff.mp heq).1
    have hq_eq : x k₁ / P₀ = x k₂ / P₀ := (Prod.ext_iff.mp heq).2
    have hstep : ∀ a b : ℕ, a ∈ S → b ∈ S → a < b →
        getR a = getR b → x a / P₀ = x b / P₀ → False := by
      intro a b ha hb hlt hr_ab hq_ab
      have ha_mem := Finset.mem_Icc.mp (hS a ha).1
      have hb_mem := Finset.mem_Icc.mp (hS b hb).1
      obtain ⟨hac, ha2, _⟩ := hx_spec ha_mem.1
      obtain ⟨hbc, _, _⟩ := hx_spec hb_mem.1
      have hxa_lt : x a < x b := by
        have hltZ : (x a : ℤ) < (x b : ℤ) := by
          rw [hac, hbc]
          have : (a : ℤ) < b := by exact_mod_cast hlt
          nlinarith
        exact_mod_cast hltZ
      exact (div_lt_div_of_sq_sub_one_eq_mul_sq (hR_spec ha).1 ha2 hxa_lt hP
        (hY_spec ha).1 (hY_spec hb).1 (hR_spec ha).2.symm (hr_ab ▸ (hR_spec hb).2.symm)).ne
        hq_ab
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim (hstep k₁ k₂ hk₁_s hk₂_s hlt hr_eq hq_eq)
    · rfl
    · exact False.elim (hstep k₂ k₁ hk₂_s hk₁_s hgt hr_eq.symm hq_eq.symm)

/-! ### General Quadratic Sieve for $q^2 g(k) = (u k + v)^2 - 1$ -/

/-- General squarefree sieve: if $g : \mathbb{N} \to \mathbb{N}$ satisfies
$g(k) \equiv 3 \pmod 4$, $q^2 g(k) = (u k + v)^2 - 1$ with $u k + v \ge 2$ for all $k \ge 1$,
and at most $2(\lfloor M / p^2 \rfloor + 1)$ values $k \in [1, M]$ satisfy $p^2 \mid g(k)$ for
every odd prime $p \ge 3$, then arbitrarily large indices $k \ge N$ ($k \ge 1$) have squarefree
$g(k)$. -/
theorem exists_ge_squarefree_of_pell_sieve
    {g : ℕ → ℕ} {u v : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hu : 1 ≤ u)
    (hmod4 : ∀ k : ℕ, 1 ≤ k → g k % 4 = 3)
    (hg : ∀ k : ℕ, 1 ≤ k → 2 ≤ u * (k : ℤ) + v ∧
      (q : ℤ) ^ 2 * (g k : ℤ) = (u * (k : ℤ) + v) ^ 2 - 1)
    (hlocal : ∀ p M : ℕ, p.Prime → 3 ≤ p →
      ((Finset.Icc 1 M).filter (fun k : ℕ ↦ p ^ 2 ∣ g k)).card ≤ 2 * (M / p ^ 2 + 1))
    (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ Squarefree (g k) := by
  classical
  set C : ℕ := u.natAbs + v.natAbs
  have hu_abs : 1 ≤ u.natAbs := by omega
  have hC1 : 1 ≤ C := by omega
  set N₁ : ℕ := max N (100 * C ^ 3)
  have hC3 : 1 ≤ C ^ 3 := Nat.one_le_pow 3 C hC1
  have hN₁_C : 100 * C ^ 3 ≤ N₁ := le_max_right N (100 * C ^ 3)
  have hN₁ : 100 ≤ N₁ := by nlinarith
  set P₀ : ℕ := N₁ ^ 4
  set M : ℕ := N₁ ^ 5
  have hP1 : 1 ≤ P₀ := Nat.one_le_pow 4 N₁ (by omega)
  have hN₁_le_P : N₁ ≤ P₀ := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (n := N₁) (by omega) (i := 1) (j := 4) (by omega)
  have hP₀ : 5 ≤ P₀ := by omega
  have hM1 : 1 ≤ M := Nat.one_le_pow 5 N₁ (by omega)
  set B₀ : Finset ℕ := Finset.Icc 1 (N₁ - 1)
  set B₁ : Finset ℕ := ((Finset.Ico 3 P₀).filter Nat.Prime).biUnion
    (fun p : ℕ ↦ (Finset.Icc 1 M).filter (fun k : ℕ ↦ p ^ 2 ∣ g k))
  set B₂ : Finset ℕ := ((Finset.Icc 1 M).filter (fun k : ℕ ↦ ¬ Squarefree (g k))) \ B₁
  have hB₀_card : B₀.card ≤ N₁ := by rw [Nat.card_Icc]; omega
  have hB₁_card : B₁.card ≤ 2 * (M / 9 + 1) + 2 * (M / 4 + P₀) := by
    have hsub : (Finset.Ico 3 P₀).filter Nat.Prime ⊆ insert 3 (Finset.Ico 5 P₀) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ico] at hp
      rw [Finset.mem_insert, Finset.mem_Ico]
      by_cases hp3 : p = 3
      · exact Or.inl hp3
      · have hp4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp.2) (by decide)
        exact Or.inr ⟨by omega, hp.1.2⟩
    have h_sum_tail : ∑ p ∈ Finset.Ico 5 P₀, (M / p ^ 2 + 1) ≤ M / 4 + P₀ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      have := Nat.sum_Ico_div_sq_le M hP₀; omega
    calc B₁.card
      _ ≤ ∑ p ∈ (Finset.Ico 3 P₀).filter Nat.Prime,
            ((Finset.Icc 1 M).filter (fun k : ℕ ↦ p ^ 2 ∣ g k)).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ (Finset.Ico 3 P₀).filter Nat.Prime, 2 * (M / p ^ 2 + 1) :=
          Finset.sum_le_sum fun p hp ↦ by
            rw [Finset.mem_filter, Finset.mem_Ico] at hp
            exact hlocal p M hp.2 hp.1.1
      _ ≤ ∑ p ∈ insert 3 (Finset.Ico 5 P₀), 2 * (M / p ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 * (M / 9 + 1) + ∑ p ∈ Finset.Ico 5 P₀, 2 * (M / p ^ 2 + 1) := by
          rw [Finset.sum_insert (by simp)]; norm_num
      _ ≤ 2 * (M / 9 + 1) + 2 * (M / 4 + P₀) := by
          rw [← Finset.mul_sum]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 h_sum_tail) _
  have hB₂_card : B₂.card ≤ P₀ := by
    have hbound := card_filter_exists_large_sq_dvd_sub_one_le B₂ hq hu hP1 hg fun k hk ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter] at hk
      refine ⟨hk.1.1, ?_⟩
      have hk_mem := Finset.mem_Icc.mp hk.1.1
      have hnsqf : ¬ Squarefree (g k) := hk.1.2
      rw [Nat.squarefree_iff_prime_squarefree] at hnsqf
      push Not at hnsqf
      obtain ⟨p, hp, hdvd⟩ := hnsqf
      have hp2 : p ≠ 2 := by
        rintro rfl
        have h4 : 4 ∣ g k := by simpa using hdvd
        have hm4 := hmod4 k hk_mem.1
        omega
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      refine ⟨p, ?_, by simpa only [sq] using hdvd⟩
      by_contra hlt; push Not at hlt
      exact hk.2 <| Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp3, hlt⟩, hp⟩,
          Finset.mem_filter.mpr ⟨hk.1.1, by simpa only [sq] using hdvd⟩⟩
    set X : ℕ := (u * (M : ℤ) + v).natAbs
    have hX_le : X ≤ C * M := by
      have hu_le : (u * (M : ℤ)).natAbs = u.natAbs * M := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : X ≤ u.natAbs * M + v.natAbs :=
        (Int.natAbs_add_le (u * (M : ℤ)) v).trans_eq (by rw [hu_le])
      have h2 : v.natAbs ≤ v.natAbs * M := Nat.le_mul_of_pos_right _ hM1
      calc X ≤ u.natAbs * M + v.natAbs * M := by omega
        _ = C * M := by dsimp [C]; ring
    have hX_P : X ≤ P₀ * (C * N₁) := by
      calc X ≤ C * M := hX_le
        _ = P₀ * (C * N₁) := by dsimp [P₀, M]; ring
    have hQ_le : X / P₀ + 1 ≤ 2 * C * N₁ := by
      have hdiv : X / P₀ ≤ C * N₁ := Nat.div_le_of_le_mul hX_P
      have hCN : 1 ≤ C * N₁ := Nat.mul_pos hC1 (by omega)
      linarith
    have hR_le : (X ^ 2 - 1) / P₀ ^ 2 ≤ C ^ 2 * N₁ ^ 2 := by
      have hX2 : X ^ 2 - 1 ≤ P₀ ^ 2 * (C ^ 2 * N₁ ^ 2) := by
        have hsq := Nat.pow_le_pow_left hX_le 2
        have heq : (C * M) ^ 2 = P₀ ^ 2 * (C ^ 2 * N₁ ^ 2) := by dsimp [P₀, M]; ring
        omega
      exact Nat.div_le_of_le_mul hX2
    have hprod : ((X ^ 2 - 1) / P₀ ^ 2) * (X / P₀ + 1) ≤ P₀ := by
      calc ((X ^ 2 - 1) / P₀ ^ 2) * (X / P₀ + 1)
        _ ≤ (C ^ 2 * N₁ ^ 2) * (2 * C * N₁) := Nat.mul_le_mul hR_le hQ_le
        _ = (2 * C ^ 3) * N₁ ^ 3 := by ring
        _ ≤ N₁ * N₁ ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = P₀ := by dsimp [P₀]; ring
    exact le_trans hbound hprod
  have hunion_card : (B₀ ∪ B₁ ∪ B₂).card < (Finset.Icc 1 M).card := by
    have hcard_le := le_trans (Finset.card_union_le (B₀ ∪ B₁) B₂)
      (Nat.add_le_add_right (Finset.card_union_le B₀ B₁) _)
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h9 : 9 * (M / 9) ≤ M := Nat.mul_div_le M 9
    have h4 : 4 * (M / 4) ≤ M := Nat.mul_div_le M 4
    have h100P : 100 * P₀ ≤ M :=
      (show M = N₁ * P₀ by dsimp [P₀, M]; ring) ▸ Nat.mul_le_mul_right P₀ hN₁
    have hP_ge : 100 ≤ P₀ := le_trans hN₁ hN₁_le_P
    omega
  obtain ⟨k, hkI, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_card
  simp only [Finset.mem_union, not_or] at hk_not
  have hk_mem := Finset.mem_Icc.mp hkI
  have hk_ge_N₁ : N₁ ≤ k := by
    have : ¬ (1 ≤ k ∧ k ≤ N₁ - 1) := by simpa only [B₀, Finset.mem_Icc] using hk_not.1.1
    omega
  refine ⟨k, le_trans (le_max_left N _) hk_ge_N₁, hk_mem.1, by_contra fun hnsqf ↦ ?_⟩
  have hk_filt : k ∈ (Finset.Icc 1 M).filter (fun k : ℕ ↦ ¬ Squarefree (g k)) :=
    Finset.mem_filter.mpr ⟨hkI, hnsqf⟩
  exact if hkB₁ : k ∈ B₁ then hk_not.1.2 hkB₁
    else hk_not.2 (Finset.mem_sdiff.mpr ⟨hk_filt, hkB₁⟩)

/-- Infinitude of indices $k \ge 1$ with squarefree $g(k)$ under the hypotheses of
`exists_ge_squarefree_of_pell_sieve`. -/
theorem infinite_squarefree_of_pell_sieve
    {g : ℕ → ℕ} {u v : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hu : 1 ≤ u)
    (hmod4 : ∀ k : ℕ, 1 ≤ k → g k % 4 = 3)
    (hg : ∀ k : ℕ, 1 ≤ k → 2 ≤ u * (k : ℤ) + v ∧
      (q : ℤ) ^ 2 * (g k : ℤ) = (u * (k : ℤ) + v) ^ 2 - 1)
    (hlocal : ∀ p M : ℕ, p.Prime → 3 ≤ p →
      ((Finset.Icc 1 M).filter (fun k : ℕ ↦ p ^ 2 ∣ g k)).card ≤ 2 * (M / p ^ 2 + 1)) :
    {k : ℕ | 1 ≤ k ∧ Squarefree (g k)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨k, hnk, hk1, hsqf⟩ :=
    exists_ge_squarefree_of_pell_sieve hq hu hmod4 hg hlocal (n + 1)
  exact ⟨k, ⟨hk1, hsqf⟩, by omega⟩

/-! ### Squarefree Values in `CFFamily` -/

private lemma eq_of_dvd_sub_of_div_eq_nat {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hdvd : (m : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ))) (hdiv : k₁ / m = k₂ / m) : k₁ = k₂ := by
  rcases hdvd with ⟨q, hq⟩
  have h1 := Nat.div_add_mod k₁ m
  have h2 := Nat.div_add_mod k₂ m
  rw [hdiv] at h1
  have h3 : k₁ % m < m := Nat.mod_lt k₁ hm
  have h4 : k₂ % m < m := Nat.mod_lt k₂ hm
  have hlt1 : (k₁ : ℤ) - (k₂ : ℤ) < m := by omega
  have hlt2 : -(m : ℤ) < (k₁ : ℤ) - (k₂ : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  have hzero : (k₁ : ℤ) - (k₂ : ℤ) = 0 := by rw [hq, hq0, mul_zero]
  omega

private lemma cff_alpha_beta_eq (F : CFFamily) :
    F.alpha = 4 * (F.q : ℤ) ^ 2 ∧ F.beta = 4 * ((F.q : ℤ) * F.mu + F.R) := by
  have hq_ne : (F.q : ℤ) ^ 2 ≠ 0 := by have := F.q_pos; positivity
  have hpoly : ∀ k : ℕ, 1 ≤ k →
      F.alpha * (k : ℤ) ^ 2 + F.beta * (k : ℤ) =
        4 * (F.q : ℤ) ^ 2 * (k : ℤ) ^ 2 + 4 * ((F.q : ℤ) * F.mu + F.R) * (k : ℤ) := by
    intro k hk
    have h1 : (F.q : ℤ) ^ 2 * (F.alpha * (k : ℤ) ^ 2 + F.beta * (k : ℤ) + F.gamma) =
        (F.p k) ^ 2 - 1 := by
      rw [← F.d_eq hk]; linear_combination -F.pell_eq hk
    have h2 : (F.p k) ^ 2 - 1 =
        (F.q : ℤ) ^ 2 *
          (4 * (F.q : ℤ) ^ 2 * (k : ℤ) ^ 2 + 4 * ((F.q : ℤ) * F.mu + F.R) * (k : ℤ) +
            F.gamma) := by
      rw [F.p_linear hk]; linear_combination -F.q_sq_mul_gamma
    have h3 := mul_left_cancel₀ hq_ne (h1.trans h2)
    linarith
  have hk1 := hpoly 1 le_rfl
  have hk2 := hpoly 2 (by omega)
  norm_num at hk1 hk2
  exact ⟨by linarith, by linarith⟩

private lemma cff_two_le_p (F : CFFamily) {k : ℕ} (hk : 1 ≤ k) : 2 ≤ F.p k := by
  have halpha := (cff_alpha_beta_eq F).1
  have hsq : F.eta ^ 2 = (2 * (F.q : ℤ)) ^ 2 := by
    rw [← F.alpha_eq_eta_sq, halpha]; ring
  have hdiff : (F.eta - 2 * (F.q : ℤ)) * (F.eta + 2 * (F.q : ℤ)) = 0 := by
    linear_combination hsq
  have heta_pos := F.eta_pos
  have hq_pos := F.q_pos
  have heta : F.eta = 2 * (F.q : ℤ) := by
    rcases mul_eq_zero.mp hdiff with h | h
    · linarith
    · exfalso; omega
  have hz1 : (1 : ℤ) ≤ F.z 1 := by exact_mod_cast F.z_pos le_rfl
  have hzeq := F.z_eq le_rfl
  rw [heta, Nat.cast_one, mul_one] at hzeq
  have hmu_ge : 1 - 2 * (F.q : ℤ) ≤ F.mu := by linarith
  have hR_pos := F.R_pos
  rw [F.p_linear hk]
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith

private lemma card_filter_prime_sq_dvd_d_le (F : CFFamily) (p M : ℕ)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    ((Finset.Icc 1 M).filter (fun k : ℕ ↦ p ^ 2 ∣ F.d k)).card ≤ 2 * (M / p ^ 2 + 1) := by
  classical
  have hp2 : p ≠ 2 := by omega
  obtain ⟨halpha_eq, hbeta_eq⟩ := cff_alpha_beta_eq F
  by_cases hpq : p ∣ F.q
  · have halpha_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ F.alpha := by
      obtain ⟨c, hc⟩ := hpq
      refine ⟨4 * (c : ℤ) ^ 2, ?_⟩
      rw [halpha_eq, hc]; push_cast; ring
    have hbeta_ndvd : ¬ (p : ℤ) ∣ F.beta := by
      intro hpb
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      have hmul : (p : ℤ) ∣ (4 : ℤ) * ((F.q : ℤ) * F.mu + F.R) := by
        rwa [← hbeta_eq]
      rcases hpZ.dvd_or_dvd hmul with hp4 | hpRmu
      · have hp4_nat : p ∣ 4 := Int.ofNat_dvd.mp hp4
        have hp_le4 : p ≤ 4 := Nat.le_of_dvd (by decide) hp4_nat
        have hp_cases : p = 3 ∨ p = 4 := by omega
        rcases hp_cases with rfl | rfl
        · exact absurd hp4_nat (by decide)
        · exact absurd hp (by decide)
      · have hpQ : (p : ℤ) ∣ (F.q : ℤ) := Int.ofNat_dvd.mpr hpq
        have hpR : (p : ℤ) ∣ F.R := (dvd_add_right (dvd_mul_of_dvd_left hpQ F.mu)).mp hpRmu
        have hneg1 : (p : ℤ) ∣ (-1 : ℤ) :=
          F.det_eq_neg_one ▸ dvd_sub (dvd_mul_of_dvd_left hpQ F.S) (dvd_pow hpR two_ne_zero)
        exact hp.not_dvd_one (Int.ofNat_dvd.mp (Int.dvd_neg.mp hneg1))
    have hcop_beta : IsCoprime ((p ^ 2 : ℕ) : ℤ) F.beta := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      have hnot : ¬ p ∣ F.beta.natAbs := fun hd ↦ hbeta_ndvd (Int.ofNat_dvd_left.mpr hd)
      exact (hp.coprime_iff_not_dvd.mpr hnot).pow_left 2
    have hcard : (Finset.Icc 0 (M / p ^ 2)).card = M / p ^ 2 + 1 := by
      rw [Nat.card_Icc, Nat.sub_zero]
    have hle : ((Finset.Icc 1 M).filter (fun k : ℕ ↦ p ^ 2 ∣ F.d k)).card ≤
        (Finset.Icc 0 (M / p ^ 2)).card := by
      apply Finset.card_le_card_of_injOn (fun k : ℕ ↦ k / p ^ 2)
      · intro k hk
        have hk_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ?_)
        exact ⟨Nat.zero_le _, Nat.div_le_div_right hk_mem.2⟩
      · intro k₁ hk₁ k₂ hk₂ hdiv
        have hk₁_f := Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)
        have hk₂_f := Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)
        have hk₁_1 : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁_f.1).1
        have hk₂_1 : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂_f.1).1
        have hd₁ : ((p ^ 2 : ℕ) : ℤ) ∣ (F.d k₁ : ℤ) := Int.ofNat_dvd.mpr hk₁_f.2
        have hd₂ : ((p ^ 2 : ℕ) : ℤ) ∣ (F.d k₂ : ℤ) := Int.ofNat_dvd.mpr hk₂_f.2
        have hsub : ((p ^ 2 : ℕ) : ℤ) ∣ ((F.d k₁ : ℤ) - (F.d k₂ : ℤ)) := dvd_sub hd₁ hd₂
        have hid : (F.d k₁ : ℤ) - (F.d k₂ : ℤ) =
            F.alpha * ((k₁ : ℤ) ^ 2 - (k₂ : ℤ) ^ 2) + F.beta * ((k₁ : ℤ) - (k₂ : ℤ)) := by
          rw [F.d_eq hk₁_1, F.d_eq hk₂_1]; ring
        rw [hid] at hsub
        have hdvd_beta : ((p ^ 2 : ℕ) : ℤ) ∣ F.beta * ((k₁ : ℤ) - (k₂ : ℤ)) :=
          (dvd_add_right (dvd_mul_of_dvd_left halpha_dvd _)).mp hsub
        have hdvd_k : ((p ^ 2 : ℕ) : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) :=
          hcop_beta.dvd_of_dvd_mul_left hdvd_beta
        exact eq_of_dvd_sub_of_div_eq_nat (Nat.pow_pos hp.pos) hdvd_k hdiv
    omega
  · have hpu : ¬ (p : ℤ) ∣ (2 * (F.q : ℤ) ^ 2) := by
      intro hd
      have hnat : p ∣ 2 * F.q ^ 2 := Int.ofNat_dvd.mp hd
      rcases hp.dvd_mul.mp hnat with hp_two | hp_q2
      · have := Nat.le_of_dvd (by decide) hp_two; omega
      · exact hpq (hp.dvd_of_dvd_pow hp_q2)
    have hpc : ¬ (p : ℤ) ∣ (-1 : ℤ) :=
      fun hd ↦ hp.not_dvd_one (Int.ofNat_dvd.mp (Int.dvd_neg.mp hd))
    have hle := Int.card_filter_dvd_sq_add_le
      (2 * (F.q : ℤ) ^ 2) ((F.q : ℤ) * F.mu + F.R) (-1) M hp hp2 hpu hpc
    refine le_trans (Finset.card_le_card fun k hk ↦ ?_) hle
    rw [Finset.mem_filter] at hk ⊢
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk.1).1
    refine ⟨hk.1, ?_⟩
    have hd_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ (F.d k : ℤ) := Int.ofNat_dvd.mpr hk.2
    have hmul : (F.q : ℤ) ^ 2 * (F.d k : ℤ) =
        (2 * (F.q : ℤ) ^ 2 * (k : ℤ) + ((F.q : ℤ) * F.mu + F.R)) ^ 2 + (-1) := by
      rw [← F.p_linear hk1]; linear_combination -F.pell_eq hk1
    rw [← hmul]
    exact dvd_mul_of_dvd_right hd_dvd ((F.q : ℤ) ^ 2)

/-- For every `F : CFFamily` and every $N \in \mathbb{N}$, there exists $n \ge \max N 1$ such that
`F.d n` is squarefree. -/
theorem exists_ge_squarefree_d (F : CFFamily) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ Squarefree (F.d n) := by
  have hu : (1 : ℤ) ≤ 2 * (F.q : ℤ) ^ 2 := by have := F.q_pos; nlinarith
  refine exists_ge_squarefree_of_pell_sieve (u := 2 * (F.q : ℤ) ^ 2)
    (v := (F.q : ℤ) * F.mu + F.R) F.q_pos hu
    (fun k hk ↦ F.d_mod_four hk) (fun k hk ↦ ?_) (fun p M hp hp3 ↦ ?_) N
  · refine ⟨?_, ?_⟩
    · rw [← F.p_linear hk]; exact cff_two_le_p F hk
    · rw [← F.p_linear hk]; linear_combination -F.pell_eq hk
  · exact card_filter_prime_sq_dvd_d_le F p M hp hp3

/-- For every `F : CFFamily`, infinitely many indices $n \ge 1$ yield squarefree `F.d n`. -/
theorem infinite_squarefree_d (F : CFFamily) :
    {n : ℕ | 1 ≤ n ∧ Squarefree (F.d n)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨k, hnk, hk1, hsqf⟩ := exists_ge_squarefree_d F (n + 1)
  exact ⟨k, ⟨hk1, hsqf⟩, by omega⟩

private lemma not_isSquare_of_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) : ¬ IsSquare d := by
  rintro ⟨u, rfl⟩
  have h : (u * u) % 4 = (u % 4) * (u % 4) % 4 := Nat.mul_mod u u 4
  have hlt : u % 4 < 4 := Nat.mod_lt u (by decide)
  interval_cases hm : u % 4 <;> omega

private lemma d_strictMonoOn_ge_one (F : CFFamily) {n m : ℕ} (hn : 1 ≤ n) (hlt : n < m) :
    F.d n < F.d m := by
  have hm : 1 ≤ m := by omega
  have hq : (1 : ℤ) ≤ F.q := by exact_mod_cast F.q_pos
  have hp_lt : F.p n < F.p m := by
    rw [F.p_linear hn, F.p_linear hm]
    have hnm : (n : ℤ) < m := by exact_mod_cast hlt
    nlinarith
  have hp_pos : 2 ≤ F.p n := cff_two_le_p F hn
  have hsq_lt : (F.p n) ^ 2 - 1 < (F.p m) ^ 2 - 1 := by nlinarith
  have heq1 : (F.d n : ℤ) * (F.q : ℤ) ^ 2 = (F.p n) ^ 2 - 1 := by
    linear_combination -F.pell_eq hn
  have heq2 : (F.d m : ℤ) * (F.q : ℤ) ^ 2 = (F.p m) ^ 2 - 1 := by
    linear_combination -F.pell_eq hm
  have hd_mul_lt : (F.d n : ℤ) * (F.q : ℤ) ^ 2 < (F.d m : ℤ) * (F.q : ℤ) ^ 2 := by
    linarith
  have hq2_pos : (0 : ℤ) < (F.q : ℤ) ^ 2 := by positivity
  have hd_lt_Z : (F.d n : ℤ) < (F.d m : ℤ) :=
    lt_of_mul_lt_mul_right hd_mul_lt hq2_pos.le
  exact_mod_cast hd_lt_Z

/-- For every `F : CFFamily`, there are infinitely many squarefree integers $d \equiv 3 \pmod 4$
in the family `{F.d n | n ≥ 1}`, each having periodic continued fraction
`HasPeriodicSqrtCF F.a d (F.z n)`. -/
theorem infinite_squarefree_d_values (F : CFFamily) :
    {d : ℕ | ∃ n : ℕ, 1 ≤ n ∧ d = F.d n ∧ Squarefree d ∧ d % 4 = 3 ∧
      ¬ IsSquare d ∧ HasPeriodicSqrtCF F.a d (F.z n)}.Infinite := by
  have hinj : Set.InjOn F.d {n : ℕ | 1 ≤ n ∧ Squarefree (F.d n)} := by
    intro n hn m hm heq
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (d_strictMonoOn_ge_one F hn.1 hlt))
    · rfl
    · exact absurd heq.symm (ne_of_lt (d_strictMonoOn_ge_one F hm.1 hgt))
  refine ((infinite_squarefree_d F).image hinj).mono ?_
  rintro d ⟨n, ⟨hn1, hsqf⟩, rfl⟩
  have hd4 : F.d n % 4 = 3 := F.d_mod_four hn1
  have hnsq : ¬ IsSquare (F.d n) := not_isSquare_of_mod_four_eq_three hd4
  exact ⟨n, hn1, rfl, hsqf, hd4, hnsq, F.hasPeriodicSqrtCF hn1 hnsq⟩

/-! ### Forward Counterexample to `Proposition \ref{p1}` Parity Condition -/

/-- Forward parity counterexample: the symmetric positive list `a = [1, 2, 1]` has
`qSeq [1, 2, 1] 3 = 4` even and `qSeq [1, 2, 1] 2 * qSeq [1, 2, 1] 1 = 3` odd, violating
`Odd (qSeq a a.length) ∨ (Even (qSeq a a.length) ∧ Even (qSeq a (a.length - 1) * qSeq a ...))`,
yet infinitely many squarefree integers `d ≡ 2, 3 (mod 4)` satisfy
`HasPeriodicSqrtCF [1, 2, 1] d z` (with `d = (16 * m + 3) * (4 * m + 1)`, `z = 8 * m + 1`). -/
theorem prop1_parity_iff_forward_counterexample :
    (∀ x ∈ ([1, 2, 1] : List ℕ), 0 < x) ∧ ([1, 2, 1] : List ℕ).reverse = [1, 2, 1] ∧
      Even (qSeq [1, 2, 1] 3) ∧ Odd (qSeq [1, 2, 1] 2 * qSeq [1, 2, 1] 1) ∧
      ¬ (Odd (qSeq [1, 2, 1] 3) ∨
        (Even (qSeq [1, 2, 1] 3) ∧ Even (qSeq [1, 2, 1] 2 * qSeq [1, 2, 1] 1))) ∧
      {d : ℕ | ∃ z : ℕ, 1 ≤ z ∧ ¬ IsSquare d ∧ Squarefree d ∧
        (d % 4 = 2 ∨ d % 4 = 3) ∧ HasPeriodicSqrtCF [1, 2, 1] d z}.Infinite := by
  have hpos : ∀ x ∈ ([1, 2, 1] : List ℕ), 0 < x := by decide
  have hsymm : ([1, 2, 1] : List ℕ).reverse = [1, 2, 1] := by decide
  have hq3 : qSeq [1, 2, 1] 3 = 4 := by decide
  have hq2 : qSeq [1, 2, 1] 2 = 3 := by decide
  have hq1 : qSeq [1, 2, 1] 1 = 1 := by decide
  have hr2 : rSeq [1, 2, 1] 2 = 2 := by decide
  have hEven3 : Even (qSeq [1, 2, 1] 3) := by rw [hq3]; exact ⟨2, by decide⟩
  have hOdd21 : Odd (qSeq [1, 2, 1] 2 * qSeq [1, 2, 1] 1) := by
    rw [hq2, hq1]; exact ⟨1, by decide⟩
  have hnot : ¬ (Odd (qSeq [1, 2, 1] 3) ∨
      (Even (qSeq [1, 2, 1] 3) ∧ Even (qSeq [1, 2, 1] 2 * qSeq [1, 2, 1] 1))) := by
    rw [hq3, hq2, hq1]; decide
  let g : ℕ → ℕ := fun m ↦ (16 * m + 3) * (4 * m + 1)
  have hmod4 : ∀ m : ℕ, 1 ≤ m → g m % 4 = 3 := fun m _ ↦ by
    have : g m = 4 * (16 * m ^ 2 + 7 * m) + 3 := by dsimp [g]; ring
    omega
  have hg : ∀ m : ℕ, 1 ≤ m → 2 ≤ (32 : ℤ) * (m : ℤ) + 7 ∧
      (4 : ℤ) ^ 2 * (g m : ℤ) = ((32 : ℤ) * (m : ℤ) + 7) ^ 2 - 1 := fun m _ ↦ by
    refine ⟨by omega, ?_⟩
    dsimp only [g]; push_cast; ring
  have hlocal : ∀ p M : ℕ, p.Prime → 3 ≤ p →
      ((Finset.Icc 1 M).filter (fun m : ℕ ↦ p ^ 2 ∣ g m)).card ≤ 2 * (M / p ^ 2 + 1) := by
    intro p M hp hp3
    have hp2 : p ≠ 2 := by omega
    have hpu : ¬ (p : ℤ) ∣ (32 : ℤ) := by
      intro hd
      have hnat : p ∣ 2 ^ 5 := by simpa using Int.ofNat_dvd.mp hd
      have : p ≤ 2 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hnat)
      omega
    have hpc : ¬ (p : ℤ) ∣ (-1 : ℤ) :=
      fun hd ↦ hp.not_dvd_one (Int.ofNat_dvd.mp (Int.dvd_neg.mp hd))
    have hle := Int.card_filter_dvd_sq_add_le 32 7 (-1) M hp hp2 hpu hpc
    refine le_trans (Finset.card_le_card fun m hm ↦ ?_) hle
    rw [Finset.mem_filter] at hm ⊢
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm.1).1
    refine ⟨hm.1, ?_⟩
    have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ (g m : ℤ) := Int.ofNat_dvd.mpr hm.2
    have hid : (4 : ℤ) ^ 2 * (g m : ℤ) = ((32 : ℤ) * (m : ℤ) + 7) ^ 2 + (-1) := by
      linear_combination (hg m hm1).2
    rw [← hid]
    exact dvd_mul_of_dvd_right hdvd ((4 : ℤ) ^ 2)
  have hinf_m : {m : ℕ | 1 ≤ m ∧ Squarefree (g m)}.Infinite :=
    infinite_squarefree_of_pell_sieve (by decide) (by decide) hmod4 hg hlocal
  have hinj : Set.InjOn g {m : ℕ | 1 ≤ m ∧ Squarefree (g m)} := by
    intro m₁ _ m₂ _ heq
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have : g m₁ < g m₂ := by dsimp [g]; nlinarith
      omega
    · rfl
    · have : g m₂ < g m₁ := by dsimp [g]; nlinarith
      omega
  refine ⟨hpos, hsymm, hEven3, hOdd21, hnot, (hinf_m.image hinj).mono ?_⟩
  rintro d ⟨m, ⟨hm1, hsqf⟩, rfl⟩
  have hd4 : g m % 4 = 3 := hmod4 m hm1
  have hnsq : ¬ IsSquare (g m) := not_isSquare_of_mod_four_eq_three hd4
  have hquad : qSeq [1, 2, 1] ([1, 2, 1] : List ℕ).length * (g m : ℤ) =
      qSeq [1, 2, 1] ([1, 2, 1] : List ℕ).length * (8 * m + 1 : ℕ) ^ 2 +
        2 * qSeq [1, 2, 1] ((([1, 2, 1] : List ℕ).length : ℤ) - 1) * (8 * m + 1 : ℕ) +
        rSeq [1, 2, 1] ((([1, 2, 1] : List ℕ).length : ℤ) - 1) := by
    rw [show ([1, 2, 1] : List ℕ).length = 3 by rfl]
    norm_num [hq3, hq2, hr2]
    dsimp [g]; ring
  have hcf : HasPeriodicSqrtCF [1, 2, 1] (g m) (8 * m + 1) :=
    (hasPeriodicSqrtCF_iff_quadratic hpos hsymm (by omega) hnsq).mpr hquad
  exact ⟨8 * m + 1, by omega, hnsq, hsqf, Or.inr hd4, hcf⟩

end Papers.arxiv_2205_07016
