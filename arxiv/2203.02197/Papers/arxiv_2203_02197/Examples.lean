module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubham, "The 2-adic valuation of the general degree 2 polynomial in 2 variables",
arXiv:2203.02197 (2022-03-04), https://arxiv.org/abs/2203.02197,
DOI: 10.7546/nntdm.2023.29.4.737-751. Original paper copyright (c) 2022 Shubham, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumberTheory.Padics.BivariateValuationTree
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Tactic

/-!
# Examples of Bivariate 2-adic Valuation Trees and Infinite Branches

This module formalizes Sections 2 and 3 of Shubham, *The 2-adic valuation of the general degree 2
polynomial in 2 variables* (`arXiv:2203.02197v1`). It verifies the explicit 2-adic valuation
trees and branching theorems for $x^2 + y^2$, $x^2 + y^2 + xy + x + y$, and $xy + x + y + 1$,
establishes the general terminal-class valuation lemmas and the correspondence between infinite
nonterminal branches and roots in $\mathbb{Q}_p^2$, and exhibits explicit branches, $\mathbb{Q}_2^2$
roots, and unbounded 2-adic valuations for all three polynomials.

## Main declarations

- `Papers.arxiv_2203_02197.bivariatePolyEx21`, `Papers.arxiv_2203_02197.bivariatePolyEx21_def`,
  `Papers.arxiv_2203_02197.eval_bivariatePolyEx21`,
  `Papers.arxiv_2203_02197.aeval_bivariatePolyEx21`: the polynomial $X_0^2 + X_1^2 \in
  \mathbb{Z}[X_0, X_1]$ and
  evaluation lemmas.
- `Papers.arxiv_2203_02197.example2_1_tikz_tree`, `Papers.arxiv_2203_02197.theorem2_1_sum_sq`:
  explicit levels 1–3 of the 2-adic
  valuation tree of $X_0^2 + X_1^2$ and the full branching/termination theorem for dyadic-zero
  prefixes.
- `Papers.arxiv_2203_02197.bivariatePolyEx22`, `Papers.arxiv_2203_02197.bivariatePolyEx22_def`,
  `Papers.arxiv_2203_02197.eval_bivariatePolyEx22`,
  `Papers.arxiv_2203_02197.aeval_bivariatePolyEx22`: the polynomial
  $X_0^2 + X_1^2 + X_0 X_1 + X_0 + X_1 \in \mathbb{Z}[X_0, X_1]$ and evaluation lemmas.
- `Papers.arxiv_2203_02197.example2_2_tikz_tree`, `Papers.arxiv_2203_02197.theorem2_2_ex22`:
  explicit levels 1–2 of the 2-adic
  valuation tree of $X_0^2 + X_1^2 + X_0 X_1 + X_0 + X_1$ and the 3/1 root split and 2/2 child
  splitting theorem.
- `Papers.arxiv_2203_02197.bivariatePolyEx23`, `Papers.arxiv_2203_02197.bivariatePolyEx23_def`,
  `Papers.arxiv_2203_02197.eval_bivariatePolyEx23`,
  `Papers.arxiv_2203_02197.aeval_bivariatePolyEx23`: the polynomial
  $X_0 X_1 + X_0 + X_1 + 1 \in \mathbb{Z}[X_0, X_1]$ and evaluation lemmas.
- `Papers.arxiv_2203_02197.example2_3_tikz_tree`,
  `Papers.arxiv_2203_02197.theorem2_3_ex23_repaired`: explicit levels 1–3 of the 2-adic
  valuation tree of $X_0 X_1 + X_0 + X_1 + 1$ and the repaired branching theorem with witnesses for
  every regime.
- `Papers.arxiv_2203_02197.lemma3_1_terminal_zero`,
  `Papers.arxiv_2203_02197.lemma3_2_terminal_one`,
  `Papers.arxiv_2203_02197.lemma3_3_terminal_n`: constant $p$-adic valuation across terminal
  congruence classes at levels 1, 2, and $n + 1$.
- `Papers.arxiv_2203_02197.theorem3_1_branch_to_padic_root`,
  `Papers.arxiv_2203_02197.corollary3_1_bounded_of_no_padic_root`,
  `Papers.arxiv_2203_02197.examples2_1_to_2_3_roots_and_unbounded`: convergence of infinite
  branches to roots in
  $\mathbb{Z}_p^2 \subseteq \mathbb{Q}_p^2$, uniform boundedness when no $\mathbb{Q}_p^2$ root
  exists, and explicit branches, $\mathbb{Q}_2^2$ roots, and unbounded 2-adic valuations for all
  three Section 2 polynomials.

## Source correspondence

- `main.tex` (`arXiv:2203.02197v1`, Sections 2 and 3):
  - Section 2, Example 2.1: `Papers.arxiv_2203_02197.bivariatePolyEx21`,
    `Papers.arxiv_2203_02197.example2_1_tikz_tree`.
  - Section 2, Theorem 2.1: `Papers.arxiv_2203_02197.theorem2_1_sum_sq`.
  - Section 2, Example 2.2: `Papers.arxiv_2203_02197.bivariatePolyEx22`,
    `Papers.arxiv_2203_02197.example2_2_tikz_tree`.
  - Section 2, Theorem 2.2: `Papers.arxiv_2203_02197.theorem2_2_ex22`.
  - Section 2, Example 2.3: `Papers.arxiv_2203_02197.bivariatePolyEx23`,
    `Papers.arxiv_2203_02197.example2_3_tikz_tree`.
  - Section 2, Theorem 2.3 (repaired): `Papers.arxiv_2203_02197.theorem2_3_ex23_repaired`.
  - Section 3, Lemma 3.1: `Papers.arxiv_2203_02197.lemma3_1_terminal_zero`.
  - Section 3, Lemma 3.2: `Papers.arxiv_2203_02197.lemma3_2_terminal_one`.
  - Section 3, Lemma 3.3 (repaired congruence): `Papers.arxiv_2203_02197.lemma3_3_terminal_n`.
  - Section 3, Theorem 3.1: `Papers.arxiv_2203_02197.theorem3_1_branch_to_padic_root`.
  - Section 3, Corollary 3.1: `Papers.arxiv_2203_02197.corollary3_1_bounded_of_no_padic_root`,
    `Papers.arxiv_2203_02197.examples2_1_to_2_3_roots_and_unbounded`.

## Formalization Notes

- Section 2, Theorem 2.3 (`arXiv:2203.02197v1`, lines 322–327): the theorem statement asserts that
  the root vertex splits into four vertices labelled `*` and that in case `(1)` with
  `(i₀, j₀) = (1, 1)` the four children at level `k + 1` are labelled `*` or `k + 1`. As shown in
  Example 2.3's TikZ tree (lines 282, 303–307) and the proof itself (line 344), the root splits
  into three `*` vertices and one terminal `0` vertex at `(0, 0)`, and a terminal level-`(k + 1)`
  child carries valuation label `k`, not `k + 1` (at `k = 2`, `(1, 1)` splits into four `2`s).
  Formalized in `Papers.arxiv_2203_02197.theorem2_3_ex23_repaired`.
- Section 3, Lemma 3.3 (`arXiv:2203.02197v1`, lines 354–356): line 355 duplicates the level-2
  congruence from line 354, and line 356 writes `f(a₀, b₀) ≡ 0 mod p^(n+1)` where the
  level-`n` hypothesis is `p^n ∣ f(a₀, b₀)`. Formalized with the sharp `p^n ∣ f(a₀, b₀)`
  hypothesis in `Papers.arxiv_2203_02197.lemma3_3_terminal_n`.
-/

public section

namespace Papers.arxiv_2203_02197

open Padic

open Filter
open scoped Topology

/-! ### Helper lemmas -/

private lemma card_filter_range2_eq {P : ℕ × ℕ → Prop} (dec : DecidablePred P)
    {Q : ℕ × ℕ → Bool} (hiff : ∀ i < 2, ∀ j < 2, P (i, j) ↔ Q (i, j) = true) :
    (@Finset.filter (ℕ × ℕ) P dec (Finset.range 2 ×ˢ Finset.range 2)).card =
      ((Finset.range 2 ×ˢ Finset.range 2).filter (fun ij ↦ Q ij = true)).card := by
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact and_congr_right fun ⟨hi, hj⟩ ↦ hiff i hi j hj

private lemma int_two_pow_dvd_mul_odd_iff {m n : ℕ} (hm : m ≤ n) {c : ℤ} (hc : c % 2 = 1) :
    ((2 : ℤ) ^ n) ∣ ((2 : ℤ) ^ m * c) ↔ n = m := by
  constructor
  · intro hdvd
    by_contra hne
    have hlt : m + 1 ≤ n := by omega
    have hpow : (2 : ℤ) ^ (m + 1) ∣ (2 : ℤ) ^ n := pow_dvd_pow 2 hlt
    have hdvd1 : (2 : ℤ) ^ (m + 1) ∣ (2 : ℤ) ^ m * c := hpow.trans hdvd
    rw [pow_succ] at hdvd1
    have h2pos : (0 : ℤ) < 2 ^ m := by positivity
    have h2dvd : (2 : ℤ) ∣ c := (mul_dvd_mul_iff_left h2pos.ne').mp hdvd1
    omega
  · rintro rfl
    exact dvd_mul_right _ _

private lemma padicValInt_two_pow_mul_odd {m : ℕ} {c : ℤ} (hc : c % 2 = 1) :
    (2 : ℤ) ^ m * c ≠ 0 ∧ padicValInt 2 ((2 : ℤ) ^ m * c) = m := by
  have hne : (2 : ℤ) ^ m * c ≠ 0 := by
    have h2 : (2 : ℤ) ^ m ≠ 0 := by positivity
    have hc0 : c ≠ 0 := by omega
    exact mul_ne_zero h2 hc0
  have hdvd : (2 : ℤ) ^ m ∣ (2 : ℤ) ^ m * c := dvd_mul_right _ _
  have hndvd : ¬ ((2 : ℤ) ^ (m + 1) ∣ (2 : ℤ) ^ m * c) := by
    rw [int_two_pow_dvd_mul_odd_iff (Nat.le_succ m) hc]
    omega
  have hle : m ≤ padicValInt 2 ((2 : ℤ) ^ m * c) :=
    ((padicValInt_dvd_iff_of_ne_one (by decide : 2 ≠ 1) m _).mp hdvd).resolve_left hne
  have hlt : padicValInt 2 ((2 : ℤ) ^ m * c) < m + 1 := lt_of_not_ge fun hge ↦
    hndvd ((padicValInt_dvd_iff_of_ne_one (by decide : 2 ≠ 1) (m + 1) _).mpr (Or.inr hge))
  exact ⟨hne, by omega⟩

private lemma two_step_card_pair {f : MvPolynomial (Fin 2) ℤ} {k a b : ℕ} {q : ℤ}
    (hstep_iff : ∀ i j : ℕ,
      ((2 : ℤ) ^ (k + 1)) ∣ f.eval
        ![((bivariateChild 2 k a b i j).1 : ℤ), ((bivariateChild 2 k a b i j).2 : ℤ)] ↔
        (q + (i : ℤ) * ((b : ℤ) + 1) + (j : ℤ) * ((a : ℤ) + 1)) % 2 = 0)
    (hnot11 : ¬ (a % 2 = 1 ∧ b % 2 = 1)) :
    (@Finset.filter (ℕ × ℕ)
      (fun ij ↦ let w := bivariateChild 2 k a b ij.1 ij.2
        bivariateLabel f 2 (k + 1) w.1 w.2 = .nonterminal)
      (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 2 ∧
    (@Finset.filter (ℕ × ℕ)
      (fun ij ↦ let w := bivariateChild 2 k a b ij.1 ij.2
        bivariateLabel f 2 (k + 1) w.1 w.2 = .terminal k)
      (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 2 := by
  have ha_mod : (a : ℤ) % 2 = 0 ∨ (a : ℤ) % 2 = 1 := by omega
  have hb_mod : (b : ℤ) % 2 = 0 ∨ (b : ℤ) % 2 = 1 := by omega
  have hq_mod : q % 2 = 0 ∨ q % 2 = 1 := by omega
  have haux : ∀ a₀ b₀ q₀ : ℤ,
      (a₀ = 0 ∨ a₀ = 1) → (b₀ = 0 ∨ b₀ = 1) → (q₀ = 0 ∨ q₀ = 1) → ¬ (a₀ = 1 ∧ b₀ = 1) →
      (a : ℤ) % 2 = a₀ → (b : ℤ) % 2 = b₀ → q % 2 = q₀ →
      (@Finset.filter (ℕ × ℕ)
        (fun ij ↦ let w := bivariateChild 2 k a b ij.1 ij.2
          bivariateLabel f 2 (k + 1) w.1 w.2 = .nonterminal)
        (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 2 ∧
      (@Finset.filter (ℕ × ℕ)
        (fun ij ↦ let w := bivariateChild 2 k a b ij.1 ij.2
          bivariateLabel f 2 (k + 1) w.1 w.2 = .terminal k)
        (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 2 := by
    intro a₀ b₀ q₀ ha₀ hb₀ hq₀ hne11 ha_eq hb_eq hq_eq
    have hcongr_mod : ∀ i j : ℕ,
        (q + (i : ℤ) * ((b : ℤ) + 1) + (j : ℤ) * ((a : ℤ) + 1)) % 2 =
          (q₀ + (i : ℤ) * (b₀ + 1) + (j : ℤ) * (a₀ + 1)) % 2 := fun i j ↦ by
      have hdiff : (q + (i : ℤ) * ((b : ℤ) + 1) + (j : ℤ) * ((a : ℤ) + 1)) -
          (q₀ + (i : ℤ) * (b₀ + 1) + (j : ℤ) * (a₀ + 1)) =
          (q - q₀) + (i : ℤ) * ((b : ℤ) - b₀) + (j : ℤ) * ((a : ℤ) - a₀) := by ring
      have hdvd : (2 : ℤ) ∣ (q - q₀) + (i : ℤ) * ((b : ℤ) - b₀) + (j : ℤ) * ((a : ℤ) - a₀) :=
        dvd_add (dvd_add (by omega) (dvd_mul_of_dvd_right (by omega) _))
          (dvd_mul_of_dvd_right (by omega) _)
      omega
    constructor
    · rw [card_filter_range2_eq (Q := fun ij ↦
          decide ((q₀ + (ij.1 : ℤ) * (b₀ + 1) + (ij.2 : ℤ) * (a₀ + 1)) % 2 = 0))
        _ (fun i _ j _ ↦ by
          dsimp only
          rw [bivariateLabel_eq_nonterminal_iff]
          simpa only [Nat.cast_ofNat, decide_eq_true_eq] using
            (hstep_iff i j).trans (by rw [hcongr_mod i j]))]
      rcases ha₀ with rfl | rfl <;> rcases hb₀ with rfl | rfl <;> rcases hq₀ with rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exfalso; exact hne11 ⟨rfl, rfl⟩
      · exfalso; exact hne11 ⟨rfl, rfl⟩
    · rw [card_filter_range2_eq (Q := fun ij ↦
          decide ((q₀ + (ij.1 : ℤ) * (b₀ + 1) + (ij.2 : ℤ) * (a₀ + 1)) % 2 ≠ 0))
        _ (fun i _ j _ ↦ by
          dsimp only
          rw [bivariateLabel_eq_terminal_iff]
          simpa only [Nat.cast_ofNat, Nat.add_sub_cancel, and_true, decide_eq_true_eq] using
            (not_congr (hstep_iff i j)).trans (by rw [hcongr_mod i j]))]
      rcases ha₀ with rfl | rfl <;> rcases hb₀ with rfl | rfl <;> rcases hq₀ with rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exfalso; exact hne11 ⟨rfl, rfl⟩
      · exfalso; exact hne11 ⟨rfl, rfl⟩
  rcases ha_mod with ha0 | ha1 <;> rcases hb_mod with hb0 | hb1
  · rcases hq_mod with hq0 | hq1
    · exact haux 0 0 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by decide) ha0 hb0 hq0
    · exact haux 0 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by decide) ha0 hb0 hq1
  · rcases hq_mod with hq0 | hq1
    · exact haux 0 1 0 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by decide) ha0 hb1 hq0
    · exact haux 0 1 1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (by decide) ha0 hb1 hq1
  · rcases hq_mod with hq0 | hq1
    · exact haux 1 0 0 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by decide) ha1 hb0 hq0
    · exact haux 1 0 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (by decide) ha1 hb0 hq1
  · exfalso; apply hnot11; constructor <;> omega

/-! ### Example 2.1 and Theorem 2.1: $x^2 + y^2$ -/

/-- The bivariate polynomial $X_0^2 + X_1^2 \in \mathbb{Z}[X_0, X_1]$ from Example 2.1. -/
noncomputable def bivariatePolyEx21 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

theorem bivariatePolyEx21_def :
    bivariatePolyEx21 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
  rw [bivariatePolyEx21]

@[simp, grind =] theorem eval_bivariatePolyEx21 (x y : ℤ) :
    bivariatePolyEx21.eval ![x, y] = x ^ 2 + y ^ 2 := by
  simp [bivariatePolyEx21_def]

@[simp, grind =] theorem aeval_bivariatePolyEx21 {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.aeval ![x, y] bivariatePolyEx21 = x ^ 2 + y ^ 2 := by
  simp [bivariatePolyEx21_def]

/-- Exact verification of levels 1, 2, and 3 of the 2-adic valuation tree of $X_0^2 + X_1^2$. -/
theorem example2_1_tikz_tree :
    (∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx21 2 1 ↔ w.1 < 2 ∧ w.2 < 2) ∧
    bivariateLabel bivariatePolyEx21 2 1 0 0 = .nonterminal ∧
    bivariateLabel bivariatePolyEx21 2 1 0 1 = .terminal 0 ∧
    bivariateLabel bivariatePolyEx21 2 1 1 0 = .terminal 0 ∧
    bivariateLabel bivariatePolyEx21 2 1 1 1 = .nonterminal ∧
    (∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx21 2 2 ↔
      w ∈ ({(0, 0), (0, 2), (2, 0), (2, 2), (1, 1), (1, 3), (3, 1), (3, 3)} : Set (ℕ × ℕ))) ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx21 2 2 (0 + 2 * i) (0 + 2 * j) = .nonterminal) ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx21 2 2 (1 + 2 * i) (1 + 2 * j) = .terminal 1) ∧
    (∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx21 2 3 ↔
      w.1 < 8 ∧ w.2 < 8 ∧ w.1 % 2 = 0 ∧ w.2 % 2 = 0) ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx21 2 3 (0 + 4 * i) (0 + 4 * j) = .nonterminal) ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx21 2 3 (0 + 4 * i) (2 + 4 * j) = .terminal 2) ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx21 2 3 (2 + 4 * i) (0 + 4 * j) = .terminal 2) ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx21 2 3 (2 + 4 * i) (2 + 4 * j) = .nonterminal) := by
  have h1 : ∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx21 2 1 ↔ w.1 < 2 ∧ w.2 < 2 := by
    intro ⟨a, b⟩
    rw [mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) le_rfl]
    simp only [pow_one]
    constructor
    · rintro ⟨ha, hb, _⟩; exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩; exact ⟨ha, hb, fun r hr1 hrlt ↦ by omega⟩
  have h2 : ∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx21 2 2 ↔
      w ∈ ({(0, 0), (0, 2), (2, 0), (2, 2), (1, 1), (1, 3), (3, 1), (3, 3)} : Set (ℕ × ℕ)) := by
    intro ⟨a, b⟩
    rw [mem_bivariateTreeVertices_two_add_iff (k := 0) (by decide : 1 ≤ 2)]
    simp only [eval_bivariatePolyEx21, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb, hdvd⟩
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
        norm_num at hdvd <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  have h3 : ∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx21 2 3 ↔
      w.1 < 8 ∧ w.2 < 8 ∧ w.1 % 2 = 0 ∧ w.2 % 2 = 0 := by
    intro ⟨a, b⟩
    rw [mem_bivariateTreeVertices_two_add_iff (k := 1) (by decide : 1 ≤ 2)]
    simp only [eval_bivariatePolyEx21]
    constructor
    · rintro ⟨ha, hb, hdvd⟩
      refine ⟨ha, hb, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · exact ⟨ha0, hb0⟩
      · exfalso
        have hae : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) := by omega
        have hbo : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) + 1 := by omega
        rw [hae, hbo] at hdvd
        have hodd : (2 * ((a / 2 : ℕ) : ℤ)) ^ 2 + (2 * ((b / 2 : ℕ) : ℤ) + 1) ^ 2 =
            4 * (((a / 2 : ℕ) : ℤ) ^ 2 + ((b / 2 : ℕ) : ℤ) ^ 2 + ((b / 2 : ℕ) : ℤ)) + 1 := by
          ring
        rw [hodd] at hdvd
        have hdvd1 : (4 : ℤ) ∣ 1 := (dvd_add_right (dvd_mul_right (4 : ℤ) _)).mp hdvd
        omega
      · exfalso
        have hao : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) + 1 := by omega
        have hbe : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) := by omega
        rw [hao, hbe] at hdvd
        have hodd : (2 * ((a / 2 : ℕ) : ℤ) + 1) ^ 2 + (2 * ((b / 2 : ℕ) : ℤ)) ^ 2 =
            4 * (((a / 2 : ℕ) : ℤ) ^ 2 + ((a / 2 : ℕ) : ℤ) + ((b / 2 : ℕ) : ℤ) ^ 2) + 1 := by
          ring
        rw [hodd] at hdvd
        have hdvd1 : (4 : ℤ) ∣ 1 := (dvd_add_right (dvd_mul_right (4 : ℤ) _)).mp hdvd
        omega
      · exfalso
        have hao : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) + 1 := by omega
        have hbo : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) + 1 := by omega
        rw [hao, hbo] at hdvd
        have h2mod4 : (2 * ((a / 2 : ℕ) : ℤ) + 1) ^ 2 + (2 * ((b / 2 : ℕ) : ℤ) + 1) ^ 2 =
            4 * (((a / 2 : ℕ) : ℤ) ^ 2 + ((a / 2 : ℕ) : ℤ) +
              ((b / 2 : ℕ) : ℤ) ^ 2 + ((b / 2 : ℕ) : ℤ)) + 2 := by
          ring
        rw [h2mod4] at hdvd
        have hdvd2 : (4 : ℤ) ∣ 2 := (dvd_add_right (dvd_mul_right (4 : ℤ) _)).mp hdvd
        omega
    · rintro ⟨ha, hb, ha0, hb0⟩
      refine ⟨ha, hb, ?_⟩
      have hae : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) := by omega
      have hbe : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) := by omega
      rw [hae, hbe]
      refine ⟨((a / 2 : ℕ) : ℤ) ^ 2 + ((b / 2 : ℕ) : ℤ) ^ 2, by ring⟩
  refine ⟨h1, ?_, ?_, ?_, ?_, h2, ?_, ?_, h3, ?_, ?_, ?_, ?_⟩
  · simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_nonterminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_terminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_nonterminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_terminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_terminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_nonterminal_iff]

private lemma sum_sq_congr_form {k i' j' b c u v : ℕ} (hk : 1 ≤ k)
    (hb : b = 2 ^ (k - 1) * i') (hc : c = 2 ^ (k - 1) * j')
    (hub : u ≡ b [MOD 2 ^ k]) (hvc : v ≡ c [MOD 2 ^ k])
    (hblt : b < 2 ^ k) (hclt : c < 2 ^ k) :
    ∃ m n : ℤ,
      bivariatePolyEx21.eval ![(u : ℤ), (v : ℤ)] =
        (2 : ℤ) ^ (2 * k - 2) * (((i' : ℤ) + 2 * m) ^ 2 + ((j' : ℤ) + 2 * n) ^ 2) := by
  have hub_mod : u % 2 ^ k = b := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hblt] at hub
  have hvc_mod : v % 2 ^ k = c := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hclt] at hvc
  have hu_eq : (u : ℤ) = (2 : ℤ) ^ (k - 1) * ((i' : ℤ) + 2 * ((u / 2 ^ k : ℕ) : ℤ)) := by
    have hnat : u = b + 2 ^ k * (u / 2 ^ k) := by
      rw [← hub_mod]; exact (Nat.mod_add_div u (2 ^ k)).symm
    have hpow : (2 : ℤ) ^ k = (2 : ℤ) ^ (k - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have hcast : (u : ℤ) = (b : ℤ) + (2 : ℤ) ^ k * ((u / 2 ^ k : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [hcast, hb, hpow]; push_cast; ring
  have hv_eq : (v : ℤ) = (2 : ℤ) ^ (k - 1) * ((j' : ℤ) + 2 * ((v / 2 ^ k : ℕ) : ℤ)) := by
    have hnat : v = c + 2 ^ k * (v / 2 ^ k) := by
      rw [← hvc_mod]; exact (Nat.mod_add_div v (2 ^ k)).symm
    have hpow : (2 : ℤ) ^ k = (2 : ℤ) ^ (k - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have hcast : (v : ℤ) = (c : ℤ) + (2 : ℤ) ^ k * ((v / 2 ^ k : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [hcast, hc, hpow]; push_cast; ring
  refine ⟨((u / 2 ^ k : ℕ) : ℤ), ((v / 2 ^ k : ℕ) : ℤ), ?_⟩
  rw [eval_bivariatePolyEx21, hu_eq, hv_eq]
  have hpow2 : (2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ (2 * k - 2) := by
    rw [← pow_add, show k - 1 + (k - 1) = 2 * k - 2 by omega]
  calc
    ((2 : ℤ) ^ (k - 1) * ((i' : ℤ) + 2 * ((u / 2 ^ k : ℕ) : ℤ))) ^ 2 +
        ((2 : ℤ) ^ (k - 1) * ((j' : ℤ) + 2 * ((v / 2 ^ k : ℕ) : ℤ))) ^ 2
      = (2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (k - 1) *
          (((i' : ℤ) + 2 * ((u / 2 ^ k : ℕ) : ℤ)) ^ 2 +
            ((j' : ℤ) + 2 * ((v / 2 ^ k : ℕ) : ℤ)) ^ 2) := by ring
    _ = (2 : ℤ) ^ (2 * k - 2) *
          (((i' : ℤ) + 2 * ((u / 2 ^ k : ℕ) : ℤ)) ^ 2 +
            ((j' : ℤ) + 2 * ((v / 2 ^ k : ℕ) : ℤ)) ^ 2) := by rw [hpow2]

/-- Structure theorem for the 2-adic valuation tree of $X_0^2 + X_1^2$: at level $k \ge 1$, any
vertex $(b, c)$ whose first $k - 1$ binary digits vanish splits according to its top digit pair
$(b / 2^{k-1}, c / 2^{k-1}) \in \{0, 1\}^2$. -/
theorem theorem2_1_sum_sq {k b c : ℕ} (hk : 1 ≤ k)
    (hmem : (b, c) ∈ bivariateTreeVertices bivariatePolyEx21 2 k)
    (hb_dvd : 2 ^ (k - 1) ∣ b) (hc_dvd : 2 ^ (k - 1) ∣ c) :
    b / 2 ^ (k - 1) < 2 ∧ c / 2 ^ (k - 1) < 2 ∧
    ((b / 2 ^ (k - 1) = 0 ∧ c / 2 ^ (k - 1) = 0 →
      ∀ i < 2, ∀ j < 2,
        let w := bivariateChild 2 k b c i j
        w ∈ bivariateTreeVertices bivariatePolyEx21 2 (k + 1) ∧
          bivariateLabel bivariatePolyEx21 2 (k + 1) w.1 w.2 = .nonterminal) ∧
     (b / 2 ^ (k - 1) = 1 ∧ c / 2 ^ (k - 1) = 1 →
      (∀ l ∈ Finset.Icc (k + 1) (2 * k - 1),
        ∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices bivariatePolyEx21 2 l →
          u ≡ b [MOD 2 ^ k] → v ≡ c [MOD 2 ^ k] →
            bivariateLabel bivariatePolyEx21 2 l u v = .nonterminal) ∧
      (∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices bivariatePolyEx21 2 (2 * k) →
        u ≡ b [MOD 2 ^ k] → v ≡ c [MOD 2 ^ k] →
          bivariateLabel bivariatePolyEx21 2 (2 * k) u v = .terminal (2 * k - 1)) ∧
      (∀ l ∈ Finset.Icc (k + 1) (2 * k),
        ∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices bivariatePolyEx21 2 l ∧
          u ≡ b [MOD 2 ^ k] ∧ v ≡ c [MOD 2 ^ k])) ∧
     ((b / 2 ^ (k - 1) = 1 ∧ c / 2 ^ (k - 1) = 0 ∨
       b / 2 ^ (k - 1) = 0 ∧ c / 2 ^ (k - 1) = 1) →
      (k = 1 → bivariateLabel bivariatePolyEx21 2 1 b c = .terminal 0) ∧
      (∀ l ∈ Finset.Icc (k + 1) (2 * k - 2),
        ∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices bivariatePolyEx21 2 l →
          u ≡ b [MOD 2 ^ k] → v ≡ c [MOD 2 ^ k] →
            bivariateLabel bivariatePolyEx21 2 l u v = .nonterminal) ∧
      (∀ u v : ℕ, (u, v) ∈ bivariateTreeVertices bivariatePolyEx21 2 (2 * k - 1) →
        u ≡ b [MOD 2 ^ k] → v ≡ c [MOD 2 ^ k] →
          bivariateLabel bivariatePolyEx21 2 (2 * k - 1) u v = .terminal (2 * k - 2)) ∧
      (2 ≤ k → ∀ l ∈ Finset.Icc (k + 1) (2 * k - 1),
        ∃ u v : ℕ, (u, v) ∈ bivariateTreeVertices bivariatePolyEx21 2 l ∧
          u ≡ b [MOD 2 ^ k] ∧ v ≡ c [MOD 2 ^ k]))) := by
  rcases lt_of_mem_bivariateTreeVertices hmem with ⟨hblt, hclt⟩
  have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hb_eq : b = 2 ^ (k - 1) * (b / 2 ^ (k - 1)) := (Nat.mul_div_cancel' hb_dvd).symm
  have hc_eq : c = 2 ^ (k - 1) * (c / 2 ^ (k - 1)) := (Nat.mul_div_cancel' hc_dvd).symm
  have hi'_lt : b / 2 ^ (k - 1) < 2 := by
    rw [hb_eq, h2k] at hblt
    exact Nat.lt_of_mul_lt_mul_left hblt
  have hj'_lt : c / 2 ^ (k - 1) < 2 := by
    rw [hc_eq, h2k] at hclt
    exact Nat.lt_of_mul_lt_mul_left hclt
  refine ⟨hi'_lt, hj'_lt, ?_, ?_, ?_⟩
  · rintro ⟨hi0, hj0⟩ i hi j hj
    have hb0 : b = 0 := by rw [hb_eq, hi0, mul_zero]
    have hc0 : c = 0 := by rw [hc_eq, hj0, mul_zero]
    have hdvd_k : (2 : ℤ) ^ k ∣ bivariatePolyEx21.eval ![(b : ℤ), (c : ℤ)] := by
      simp [hb0, hc0]
    refine ⟨mem_bivariateTreeVertices_succ_of_bivariateChild hmem hdvd_k hi hj, ?_⟩
    rw [bivariateLabel_eq_nonterminal_iff, bivariateChild_def, eval_bivariatePolyEx21, hb0, hc0]
    have heval : ((0 + 2 ^ k * i : ℕ) : ℤ) ^ 2 + ((0 + 2 ^ k * j : ℕ) : ℤ) ^ 2 =
        (2 : ℤ) ^ (k + 1) * ((2 : ℤ) ^ (k - 1) * ((i : ℤ) ^ 2 + (j : ℤ) ^ 2)) := by
      have h2 : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ k * (2 : ℤ) ^ k := by
        rw [← pow_add, ← pow_add, show k + 1 + (k - 1) = k + k by omega]
      push_cast
      calc
        ((0 + (2 : ℤ) ^ k * (i : ℤ)) ^ 2 + (0 + (2 : ℤ) ^ k * (j : ℤ)) ^ 2)
          = (2 : ℤ) ^ k * (2 : ℤ) ^ k * ((i : ℤ) ^ 2 + (j : ℤ) ^ 2) := by ring
        _ = (2 : ℤ) ^ (k + 1) * ((2 : ℤ) ^ (k - 1) * ((i : ℤ) ^ 2 + (j : ℤ) ^ 2)) := by
          rw [← h2]; ring
    rw [heval]
    exact dvd_mul_right _ _
  · rintro ⟨hi1, hj1⟩
    have hb1 : b = 2 ^ (k - 1) := by rw [hb_eq, hi1, mul_one]
    have hc1 : c = 2 ^ (k - 1) := by rw [hc_eq, hj1, mul_one]
    have heval_form : ∀ u v : ℕ, u ≡ b [MOD 2 ^ k] → v ≡ c [MOD 2 ^ k] →
        ∃ q : ℤ, q % 2 = 1 ∧
          bivariatePolyEx21.eval ![(u : ℤ), (v : ℤ)] = (2 : ℤ) ^ (2 * k - 1) * q := by
      intro u v hub hvc
      obtain ⟨m, n, hform⟩ := sum_sq_congr_form hk (by rw [hb1, mul_one]) (by rw [hc1, mul_one])
        hub hvc hblt hclt
      refine ⟨1 + 2 * (m + m ^ 2 + n + n ^ 2), by omega, ?_⟩
      rw [hform]
      have hpow : (2 : ℤ) ^ (2 * k - 1) = (2 : ℤ) ^ (2 * k - 2) * 2 := by
        conv_lhs => rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ]
      rw [hpow]
      push_cast
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro l hl u v _ hub hvc
      rw [Finset.mem_Icc] at hl
      obtain ⟨q, _, hq⟩ := heval_form u v hub hvc
      rw [bivariateLabel_eq_nonterminal_iff, hq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hl.2) q
    · intro u v _ hub hvc
      obtain ⟨q, hqodd, hq⟩ := heval_form u v hub hvc
      rw [bivariateLabel_eq_terminal_iff, hq]
      refine ⟨?_, rfl⟩
      intro hdiv
      have hdiv' : ((2 : ℤ) ^ (2 * k)) ∣ ((2 : ℤ) ^ (2 * k - 1) * q) := by
        simpa using hdiv
      rw [int_two_pow_dvd_mul_odd_iff (by omega : 2 * k - 1 ≤ 2 * k) hqodd] at hdiv'
      omega
    · intro l hl
      rw [Finset.mem_Icc] at hl
      refine ⟨b, c, ?_, Nat.ModEq.refl _, Nat.ModEq.refl _⟩
      rw [mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by omega)]
      refine ⟨lt_of_lt_of_le hblt (Nat.pow_le_pow_right (by decide) (by omega)),
        lt_of_lt_of_le hclt (Nat.pow_le_pow_right (by decide) (by omega)), fun r hr1 hrl ↦ ?_⟩
      obtain ⟨q, _, hq⟩ := heval_form b c (Nat.ModEq.refl _) (Nat.ModEq.refl _)
      rw [hq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) q
  · intro hpair
    have heval_form : ∀ u v : ℕ, u ≡ b [MOD 2 ^ k] → v ≡ c [MOD 2 ^ k] →
        ∃ q : ℤ, q % 2 = 1 ∧
          bivariatePolyEx21.eval ![(u : ℤ), (v : ℤ)] = (2 : ℤ) ^ (2 * k - 2) * q := by
      intro u v hub hvc
      rcases hpair with ⟨hi1, hj0⟩ | ⟨hi0, hj1⟩
      · obtain ⟨m, n, hform⟩ := sum_sq_congr_form hk
          (by rw [hb_eq, hi1]) (by rw [hc_eq, hj0]) hub hvc hblt hclt
        refine ⟨1 + 2 * (2 * m + 2 * m ^ 2 + 2 * n ^ 2), by omega, ?_⟩
        rw [hform]; push_cast; ring
      · obtain ⟨m, n, hform⟩ := sum_sq_congr_form hk
          (by rw [hb_eq, hi0]) (by rw [hc_eq, hj1]) hub hvc hblt hclt
        refine ⟨1 + 2 * (2 * m ^ 2 + 2 * n + 2 * n ^ 2), by omega, ?_⟩
        rw [hform]; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      obtain ⟨q, hqodd, hq⟩ := heval_form b c (Nat.ModEq.refl _) (Nat.ModEq.refl _)
      rw [bivariateLabel_eq_terminal_iff, hq]
      refine ⟨?_, rfl⟩
      simpa using int_two_pow_dvd_mul_odd_iff (by omega : 0 ≤ 1) hqodd
    · intro l hl u v _ hub hvc
      rw [Finset.mem_Icc] at hl
      obtain ⟨q, _, hq⟩ := heval_form u v hub hvc
      rw [bivariateLabel_eq_nonterminal_iff, hq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hl.2) q
    · intro u v _ hub hvc
      obtain ⟨q, hqodd, hq⟩ := heval_form u v hub hvc
      rw [bivariateLabel_eq_terminal_iff, hq]
      refine ⟨?_, by omega⟩
      intro hdiv
      have hdiv' : ((2 : ℤ) ^ (2 * k - 1)) ∣ ((2 : ℤ) ^ (2 * k - 2) * q) := by
        simpa using hdiv
      rw [int_two_pow_dvd_mul_odd_iff (by omega : 2 * k - 2 ≤ 2 * k - 1) hqodd] at hdiv'
      omega
    · intro hk2 l hl
      rw [Finset.mem_Icc] at hl
      refine ⟨b, c, ?_, Nat.ModEq.refl _, Nat.ModEq.refl _⟩
      rw [mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (by omega)]
      refine ⟨lt_of_lt_of_le hblt (Nat.pow_le_pow_right (by decide) (by omega)),
        lt_of_lt_of_le hclt (Nat.pow_le_pow_right (by decide) (by omega)), fun r hr1 hrl ↦ ?_⟩
      obtain ⟨q, _, hq⟩ := heval_form b c (Nat.ModEq.refl _) (Nat.ModEq.refl _)
      rw [hq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) q

/-! ### Example 2.2 and Theorem 2.2: $x^2 + y^2 + xy + x + y$ -/

/-- The bivariate polynomial $X_0^2 + X_1^2 + X_0 X_1 + X_0 + X_1 \in \mathbb{Z}[X_0, X_1]$
from Example 2.2. -/
noncomputable def bivariatePolyEx22 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
    MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1

theorem bivariatePolyEx22_def :
    bivariatePolyEx22 =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [bivariatePolyEx22]

@[simp, grind =] theorem eval_bivariatePolyEx22 (x y : ℤ) :
    bivariatePolyEx22.eval ![x, y] = x ^ 2 + y ^ 2 + x * y + x + y := by
  simp [bivariatePolyEx22_def]

@[simp, grind =] theorem aeval_bivariatePolyEx22 {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.aeval ![x, y] bivariatePolyEx22 = x ^ 2 + y ^ 2 + x * y + x + y := by
  simp [bivariatePolyEx22_def]

/-- Exact verification of levels 1 and 2 of the 2-adic valuation tree of
$X_0^2 + X_1^2 + X_0 X_1 + X_0 + X_1$. -/
theorem example2_2_tikz_tree :
    (∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx22 2 1 ↔ w.1 < 2 ∧ w.2 < 2) ∧
    bivariateLabel bivariatePolyEx22 2 1 0 0 = .nonterminal ∧
    bivariateLabel bivariatePolyEx22 2 1 0 1 = .nonterminal ∧
    bivariateLabel bivariatePolyEx22 2 1 1 0 = .nonterminal ∧
    bivariateLabel bivariatePolyEx22 2 1 1 1 = .terminal 0 ∧
    (∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx22 2 2 ↔
      w.1 < 4 ∧ w.2 < 4 ∧ ¬ (w.1 % 2 = 1 ∧ w.2 % 2 = 1)) ∧
    bivariateLabel bivariatePolyEx22 2 2 0 0 = .nonterminal ∧
    bivariateLabel bivariatePolyEx22 2 2 0 2 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx22 2 2 2 0 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx22 2 2 2 2 = .nonterminal ∧
    bivariateLabel bivariatePolyEx22 2 2 0 1 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx22 2 2 2 1 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx22 2 2 0 3 = .nonterminal ∧
    bivariateLabel bivariatePolyEx22 2 2 2 3 = .nonterminal ∧
    bivariateLabel bivariatePolyEx22 2 2 1 0 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx22 2 2 1 2 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx22 2 2 3 0 = .nonterminal ∧
    bivariateLabel bivariatePolyEx22 2 2 3 2 = .nonterminal := by
  have h1 : ∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx22 2 1 ↔ w.1 < 2 ∧ w.2 < 2 := by
    intro ⟨a, b⟩
    rw [mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) le_rfl]
    simp only [pow_one]
    constructor
    · rintro ⟨ha, hb, _⟩; exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩; exact ⟨ha, hb, fun r hr1 hrlt ↦ by omega⟩
  have h2 : ∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx22 2 2 ↔
      w.1 < 4 ∧ w.2 < 4 ∧ ¬ (w.1 % 2 = 1 ∧ w.2 % 2 = 1) := by
    intro ⟨a, b⟩
    rw [mem_bivariateTreeVertices_two_add_iff (k := 0) (by decide : 1 ≤ 2)]
    simp only [eval_bivariatePolyEx22]
    constructor
    · rintro ⟨ha, hb, hdvd⟩
      refine ⟨ha, hb, ?_⟩
      rintro ⟨ha1, hb1⟩
      have ha' : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) + 1 := by omega
      have hb' : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) + 1 := by omega
      rw [ha', hb'] at hdvd
      have hid : (2 * ((a / 2 : ℕ) : ℤ) + 1) ^ 2 + (2 * ((b / 2 : ℕ) : ℤ) + 1) ^ 2 +
          (2 * ((a / 2 : ℕ) : ℤ) + 1) * (2 * ((b / 2 : ℕ) : ℤ) + 1) +
          (2 * ((a / 2 : ℕ) : ℤ) + 1) + (2 * ((b / 2 : ℕ) : ℤ) + 1) =
          2 * (2 * ((a / 2 : ℕ) : ℤ) ^ 2 + 2 * ((b / 2 : ℕ) : ℤ) ^ 2 +
            2 * ((a / 2 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ) +
            4 * ((a / 2 : ℕ) : ℤ) + 4 * ((b / 2 : ℕ) : ℤ) + 2) + 1 := by ring
      rw [hid] at hdvd
      omega
    · rintro ⟨ha, hb, hnot⟩
      refine ⟨ha, hb, ?_⟩
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exfalso; exact hnot ⟨rfl, rfl⟩
      · norm_num
      · exfalso; exact hnot ⟨rfl, rfl⟩
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exfalso; exact hnot ⟨rfl, rfl⟩
      · norm_num
      · exfalso; exact hnot ⟨rfl, rfl⟩
  refine ⟨h1, ?_, ?_, ?_, ?_, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyEx22]; norm_num)
    | (rw [bivariateLabel_eq_terminal_iff, eval_bivariatePolyEx22]; norm_num)

/-- Branching structure of the 2-adic valuation tree of $X_0^2 + X_1^2 + X_0 X_1 + X_0 + X_1$:
the root splits into three nonterminal vertices and one terminal `0` vertex, and every nonterminal
vertex at level $k \ge 1$ splits into two nonterminal children and two terminal `k` children. -/
theorem theorem2_2_ex22 :
    (@Finset.filter (ℕ × ℕ)
      (fun ij ↦ bivariateLabel bivariatePolyEx22 2 1 ij.1 ij.2 = .nonterminal)
      (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 3 ∧
    (@Finset.filter (ℕ × ℕ)
      (fun ij ↦ bivariateLabel bivariatePolyEx22 2 1 ij.1 ij.2 = .terminal 0)
      (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 1 ∧
    (∀ k a b : ℕ, 1 ≤ k →
      (a, b) ∈ bivariateTreeVertices bivariatePolyEx22 2 k →
      bivariateLabel bivariatePolyEx22 2 k a b = .nonterminal →
      (∀ i < 2, ∀ j < 2,
        bivariateChild 2 k a b i j ∈ bivariateTreeVertices bivariatePolyEx22 2 (k + 1)) ∧
      (@Finset.filter (ℕ × ℕ)
        (fun ij ↦ let w := bivariateChild 2 k a b ij.1 ij.2
          bivariateLabel bivariatePolyEx22 2 (k + 1) w.1 w.2 = .nonterminal)
        (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 2 ∧
      (@Finset.filter (ℕ × ℕ)
        (fun ij ↦ let w := bivariateChild 2 k a b ij.1 ij.2
          bivariateLabel bivariatePolyEx22 2 (k + 1) w.1 w.2 = .terminal k)
        (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 2) ∧
    (∀ k : ℕ, 1 ≤ k →
      (0, 0) ∈ bivariateTreeVertices bivariatePolyEx22 2 k ∧
        bivariateLabel bivariatePolyEx22 2 k 0 0 = .nonterminal) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_filter_range2_eq (Q := fun ij ↦
        decide ((2 : ℤ) ∣ (ij.1 : ℤ) ^ 2 + (ij.2 : ℤ) ^ 2 +
          (ij.1 : ℤ) * (ij.2 : ℤ) + (ij.1 : ℤ) + (ij.2 : ℤ)))
      _ (fun i _ j _ ↦ by
        simp [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyEx22])]
    decide
  · rw [card_filter_range2_eq (Q := fun ij ↦
        decide (¬ ((2 : ℤ) ∣ (ij.1 : ℤ) ^ 2 + (ij.2 : ℤ) ^ 2 +
          (ij.1 : ℤ) * (ij.2 : ℤ) + (ij.1 : ℤ) + (ij.2 : ℤ))))
      _ (fun i _ j _ ↦ by
        simp [bivariateLabel_eq_terminal_iff, eval_bivariatePolyEx22])]
    decide
  · intro k a b hk hmem hnon
    have hdvd : (2 : ℤ) ^ k ∣ bivariatePolyEx22.eval ![(a : ℤ), (b : ℤ)] :=
      (bivariateLabel_eq_nonterminal_iff _ _ _ _ _).mp hnon
    have hchild : ∀ i < 2, ∀ j < 2,
        bivariateChild 2 k a b i j ∈ bivariateTreeVertices bivariatePolyEx22 2 (k + 1) :=
      fun i hi j hj ↦ mem_bivariateTreeVertices_succ_of_bivariateChild hmem hdvd hi hj
    rcases hdvd with ⟨q, hq⟩
    have hnot11 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
      rintro ⟨ha1, hb1⟩
      have hdvd2 : (2 : ℤ) ∣ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) := by
        have hpow : (2 : ℤ) ∣ (2 : ℤ) ^ k := pow_dvd_pow 2 hk
        have hev : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) =
            (2 : ℤ) ^ k * q := by
          simpa [eval_bivariatePolyEx22] using hq
        rw [hev]
        exact dvd_mul_of_dvd_left hpow q
      have ha_eq : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) + 1 := by omega
      have hb_eq : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) + 1 := by omega
      rw [ha_eq, hb_eq] at hdvd2
      have h5 : (2 * ((a / 2 : ℕ) : ℤ) + 1) ^ 2 + (2 * ((b / 2 : ℕ) : ℤ) + 1) ^ 2 +
          (2 * ((a / 2 : ℕ) : ℤ) + 1) * (2 * ((b / 2 : ℕ) : ℤ) + 1) +
          (2 * ((a / 2 : ℕ) : ℤ) + 1) + (2 * ((b / 2 : ℕ) : ℤ) + 1) =
          2 * (2 * ((a / 2 : ℕ) : ℤ) ^ 2 + 2 * ((b / 2 : ℕ) : ℤ) ^ 2 +
            2 * ((a / 2 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ) +
            4 * ((a / 2 : ℕ) : ℤ) + 4 * ((b / 2 : ℕ) : ℤ) + 2) + 1 := by ring
      rw [h5] at hdvd2
      omega
    have hstep_iff : ∀ i j : ℕ,
        ((2 : ℤ) ^ (k + 1)) ∣ bivariatePolyEx22.eval
          ![((bivariateChild 2 k a b i j).1 : ℤ), ((bivariateChild 2 k a b i j).2 : ℤ)] ↔
          (q + (i : ℤ) * ((b : ℤ) + 1) + (j : ℤ) * ((a : ℤ) + 1)) % 2 = 0 := by
      intro i j
      rw [bivariateChild_def, eval_bivariatePolyEx22]
      have h2k_even : (2 : ℤ) ∣ (2 : ℤ) ^ k := pow_dvd_pow 2 hk
      rcases h2k_even with ⟨t, ht⟩
      have heval_exp : ((a + 2 ^ k * i : ℕ) : ℤ) ^ 2 + ((b + 2 ^ k * j : ℕ) : ℤ) ^ 2 +
          ((a + 2 ^ k * i : ℕ) : ℤ) * ((b + 2 ^ k * j : ℕ) : ℤ) +
          ((a + 2 ^ k * i : ℕ) : ℤ) + ((b + 2 ^ k * j : ℕ) : ℤ) =
          (2 : ℤ) ^ k * (q + (i : ℤ) * ((b : ℤ) + 1) + (j : ℤ) * ((a : ℤ) + 1) +
            2 * (t * (i : ℤ) ^ 2 + t * (j : ℤ) ^ 2 + t * (i : ℤ) * (j : ℤ) +
              (a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ))) := by
        have hq' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) =
            (2 : ℤ) ^ k * q := by
          simpa [eval_bivariatePolyEx22] using hq
        push_cast
        linear_combination hq' +
          ((i : ℤ) ^ 2 + (j : ℤ) ^ 2 + (i : ℤ) * (j : ℤ)) * (2 : ℤ) ^ k * ht
      rw [heval_exp, pow_succ]
      have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      rw [mul_dvd_mul_iff_left h2k_pos.ne']
      omega
    exact ⟨hchild, two_step_card_pair hstep_iff hnot11⟩
  · intro k hk
    refine ⟨?_, ?_⟩
    · rw [mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) hk]
      simp [pow_pos (by decide : 0 < 2)]
    · simp [bivariateLabel_eq_nonterminal_iff]

/-! ### Example 2.3 and Repaired Theorem 2.3: $xy + x + y + 1$ -/

/-- The bivariate polynomial $X_0 X_1 + X_0 + X_1 + 1 \in \mathbb{Z}[X_0, X_1]$ from Example 2.3. -/
noncomputable def bivariatePolyEx23 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 + 1

theorem bivariatePolyEx23_def :
    bivariatePolyEx23 =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 + 1 := by
  rw [bivariatePolyEx23]

@[simp, grind =] theorem eval_bivariatePolyEx23 (x y : ℤ) :
    bivariatePolyEx23.eval ![x, y] = x * y + x + y + 1 := by
  simp [bivariatePolyEx23_def]

@[simp, grind =] theorem aeval_bivariatePolyEx23 {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.aeval ![x, y] bivariatePolyEx23 = x * y + x + y + 1 := by
  simp [bivariatePolyEx23_def]

/-- Exact verification of levels 1, 2, and 3 of the 2-adic valuation tree of
$X_0 X_1 + X_0 + X_1 + 1$. -/
theorem example2_3_tikz_tree :
    (∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx23 2 1 ↔ w.1 < 2 ∧ w.2 < 2) ∧
    bivariateLabel bivariatePolyEx23 2 1 0 0 = .terminal 0 ∧
    bivariateLabel bivariatePolyEx23 2 1 1 0 = .nonterminal ∧
    bivariateLabel bivariatePolyEx23 2 1 0 1 = .nonterminal ∧
    bivariateLabel bivariatePolyEx23 2 1 1 1 = .nonterminal ∧
    (∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx23 2 2 ↔
      w.1 < 4 ∧ w.2 < 4 ∧ ¬ (w.1 % 2 = 0 ∧ w.2 % 2 = 0)) ∧
    bivariateLabel bivariatePolyEx23 2 2 1 0 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx23 2 2 3 0 = .nonterminal ∧
    bivariateLabel bivariatePolyEx23 2 2 1 2 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx23 2 2 3 2 = .nonterminal ∧
    bivariateLabel bivariatePolyEx23 2 2 0 1 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx23 2 2 0 3 = .nonterminal ∧
    bivariateLabel bivariatePolyEx23 2 2 2 1 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx23 2 2 2 3 = .nonterminal ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx23 2 2 (1 + 2 * i) (1 + 2 * j) = .nonterminal) ∧
    (∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx23 2 3 ↔
      w.1 < 8 ∧ w.2 < 8 ∧ (4 : ℤ) ∣ ((w.1 : ℤ) + 1) * ((w.2 : ℤ) + 1)) ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx23 2 3 (1 + 4 * i) (1 + 4 * j) = .terminal 2) ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx23 2 3 (1 + 4 * i) (3 + 4 * j) = .nonterminal) ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx23 2 3 (3 + 4 * i) (1 + 4 * j) = .nonterminal) ∧
    (∀ i < 2, ∀ j < 2,
      bivariateLabel bivariatePolyEx23 2 3 (3 + 4 * i) (3 + 4 * j) = .nonterminal) ∧
    bivariateLabel bivariatePolyEx23 2 3 3 0 = .terminal 2 ∧
    bivariateLabel bivariatePolyEx23 2 3 7 0 = .nonterminal ∧
    bivariateLabel bivariatePolyEx23 2 3 3 4 = .terminal 2 ∧
    bivariateLabel bivariatePolyEx23 2 3 7 4 = .nonterminal ∧
    bivariateLabel bivariatePolyEx23 2 3 3 2 = .terminal 2 ∧
    bivariateLabel bivariatePolyEx23 2 3 7 2 = .nonterminal ∧
    bivariateLabel bivariatePolyEx23 2 3 3 6 = .terminal 2 ∧
    bivariateLabel bivariatePolyEx23 2 3 7 6 = .nonterminal := by
  have h1 : ∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx23 2 1 ↔ w.1 < 2 ∧ w.2 < 2 := by
    intro ⟨a, b⟩
    rw [mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) le_rfl]
    simp only [pow_one]
    constructor
    · rintro ⟨ha, hb, _⟩; exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩; exact ⟨ha, hb, fun r hr1 hrlt ↦ by omega⟩
  have h2 : ∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx23 2 2 ↔
      w.1 < 4 ∧ w.2 < 4 ∧ ¬ (w.1 % 2 = 0 ∧ w.2 % 2 = 0) := by
    intro ⟨a, b⟩
    rw [mem_bivariateTreeVertices_two_add_iff (k := 0) (by decide : 1 ≤ 2)]
    simp only [eval_bivariatePolyEx23]
    constructor
    · rintro ⟨ha, hb, hdvd⟩
      refine ⟨ha, hb, ?_⟩
      rintro ⟨ha0, hb0⟩
      have ha' : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) := by omega
      have hb' : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) := by omega
      rw [ha', hb'] at hdvd
      have hid : (2 * ((a / 2 : ℕ) : ℤ)) * (2 * ((b / 2 : ℕ) : ℤ)) +
          2 * ((a / 2 : ℕ) : ℤ) + 2 * ((b / 2 : ℕ) : ℤ) + 1 =
          2 * (2 * ((a / 2 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ) +
            ((a / 2 : ℕ) : ℤ) + ((b / 2 : ℕ) : ℤ)) + 1 := by ring
      rw [hid] at hdvd
      omega
    · rintro ⟨ha, hb, hnot⟩
      refine ⟨ha, hb, ?_⟩
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl
      · exfalso; exact hnot ⟨rfl, rfl⟩
      · norm_num
      · exfalso; exact hnot ⟨rfl, rfl⟩
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exfalso; exact hnot ⟨rfl, rfl⟩
      · norm_num
      · exfalso; exact hnot ⟨rfl, rfl⟩
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
  have h3 : ∀ w : ℕ × ℕ, w ∈ bivariateTreeVertices bivariatePolyEx23 2 3 ↔
      w.1 < 8 ∧ w.2 < 8 ∧ (4 : ℤ) ∣ ((w.1 : ℤ) + 1) * ((w.2 : ℤ) + 1) := by
    intro ⟨a, b⟩
    rw [mem_bivariateTreeVertices_two_add_iff (k := 1) (by decide : 1 ≤ 2)]
    simp only [eval_bivariatePolyEx23]
    have hfac : (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) + 1 = ((a : ℤ) + 1) * ((b : ℤ) + 1) := by
      ring
    rw [hfac]
    norm_num
  refine ⟨h1, ?_, ?_, ?_, ?_, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h3,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_nonterminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_terminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_nonterminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_nonterminal_iff]
  · intro i hi j hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]
  · simp [bivariateLabel_eq_terminal_iff]
  · simp [bivariateLabel_eq_nonterminal_iff]

/-- Repaired branching theorem for $X_0 X_1 + X_0 + X_1 + 1$: the root splits into three
nonterminal vertices and one terminal `0` vertex at `(0, 0)`, and every nonterminal vertex `(a, b)`
at level $k \ge 1$ satisfies `(a % 2, b % 2) ≠ (0, 0)`, splits uniformly into either four
nonterminal children or four terminal `k` children when `(a % 2, b % 2) = (1, 1)`, and splits into
two nonterminal children and two terminal `k` children otherwise, with explicit witnesses for each
regime. -/
theorem theorem2_3_ex23_repaired :
    (@Finset.filter (ℕ × ℕ)
      (fun ij ↦ bivariateLabel bivariatePolyEx23 2 1 ij.1 ij.2 = .nonterminal)
      (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 3 ∧
    (@Finset.filter (ℕ × ℕ)
      (fun ij ↦ bivariateLabel bivariatePolyEx23 2 1 ij.1 ij.2 = .terminal 0)
      (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 1 ∧
    (∀ k a b : ℕ, 1 ≤ k →
      (a, b) ∈ bivariateTreeVertices bivariatePolyEx23 2 k →
      bivariateLabel bivariatePolyEx23 2 k a b = .nonterminal →
      (∀ i < 2, ∀ j < 2,
        bivariateChild 2 k a b i j ∈ bivariateTreeVertices bivariatePolyEx23 2 (k + 1)) ∧
      (a % 2, b % 2) ≠ (0, 0) ∧
      ((a % 2, b % 2) = (1, 1) →
        (∀ i < 2, ∀ j < 2,
          let w := bivariateChild 2 k a b i j
          bivariateLabel bivariatePolyEx23 2 (k + 1) w.1 w.2 = .nonterminal) ∨
        (∀ i < 2, ∀ j < 2,
          let w := bivariateChild 2 k a b i j
          bivariateLabel bivariatePolyEx23 2 (k + 1) w.1 w.2 = .terminal k)) ∧
      ((a % 2, b % 2) = (1, 0) ∨ (a % 2, b % 2) = (0, 1) ∨ (a % 2, b % 2) = (0, 0) →
        (@Finset.filter (ℕ × ℕ)
          (fun ij ↦ let w := bivariateChild 2 k a b ij.1 ij.2
            bivariateLabel bivariatePolyEx23 2 (k + 1) w.1 w.2 = .nonterminal)
          (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 2 ∧
        (@Finset.filter (ℕ × ℕ)
          (fun ij ↦ let w := bivariateChild 2 k a b ij.1 ij.2
            bivariateLabel bivariatePolyEx23 2 (k + 1) w.1 w.2 = .terminal k)
          (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 2)) ∧
    ((1, 1) ∈ bivariateTreeVertices bivariatePolyEx23 2 2 ∧
      bivariateLabel bivariatePolyEx23 2 2 1 1 = .nonterminal ∧
      (∀ i < 2, ∀ j < 2,
        let w := bivariateChild 2 2 1 1 i j
        bivariateLabel bivariatePolyEx23 2 3 w.1 w.2 = .terminal 2 ∧
          bivariateLabel bivariatePolyEx23 2 3 w.1 w.2 ≠ .terminal 3)) ∧
    ((3, 1) ∈ bivariateTreeVertices bivariatePolyEx23 2 2 ∧
      bivariateLabel bivariatePolyEx23 2 2 3 1 = .nonterminal ∧
      (∀ i < 2, ∀ j < 2,
        let w := bivariateChild 2 2 3 1 i j
        bivariateLabel bivariatePolyEx23 2 3 w.1 w.2 = .nonterminal)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (2 ^ k - 1, 0) ∈ bivariateTreeVertices bivariatePolyEx23 2 k ∧
        bivariateLabel bivariatePolyEx23 2 k (2 ^ k - 1) 0 = .nonterminal ∧
        ((2 ^ k - 1) % 2, 0 % 2) = (1, 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_filter_range2_eq (Q := fun ij ↦
        decide ((2 : ℤ) ∣ (ij.1 : ℤ) * (ij.2 : ℤ) + (ij.1 : ℤ) + (ij.2 : ℤ) + 1))
      _ (fun i _ j _ ↦ by
        simp [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyEx23])]
    decide
  · rw [card_filter_range2_eq (Q := fun ij ↦
        decide (¬ ((2 : ℤ) ∣ (ij.1 : ℤ) * (ij.2 : ℤ) + (ij.1 : ℤ) + (ij.2 : ℤ) + 1)))
      _ (fun i _ j _ ↦ by
        simp [bivariateLabel_eq_terminal_iff, eval_bivariatePolyEx23])]
    decide
  · intro k a b hk hmem hnon
    have hdvd : (2 : ℤ) ^ k ∣ bivariatePolyEx23.eval ![(a : ℤ), (b : ℤ)] :=
      (bivariateLabel_eq_nonterminal_iff _ _ _ _ _).mp hnon
    have hchild : ∀ i < 2, ∀ j < 2,
        bivariateChild 2 k a b i j ∈ bivariateTreeVertices bivariatePolyEx23 2 (k + 1) :=
      fun i hi j hj ↦ mem_bivariateTreeVertices_succ_of_bivariateChild hmem hdvd hi hj
    rcases hdvd with ⟨q, hq⟩
    have hnot00 : (a % 2, b % 2) ≠ (0, 0) := by
      intro h00
      simp only [Prod.mk.injEq] at h00
      have hdvd2 : (2 : ℤ) ∣ (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) + 1 := by
        have hpow : (2 : ℤ) ∣ (2 : ℤ) ^ k := pow_dvd_pow 2 hk
        have hev : (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) + 1 = (2 : ℤ) ^ k * q := by
          simpa [eval_bivariatePolyEx23] using hq
        rw [hev]
        exact dvd_mul_of_dvd_left hpow q
      have ha_eq : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) := by omega
      have hb_eq : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) := by omega
      rw [ha_eq, hb_eq] at hdvd2
      have h1 : (2 * ((a / 2 : ℕ) : ℤ)) * (2 * ((b / 2 : ℕ) : ℤ)) +
          2 * ((a / 2 : ℕ) : ℤ) + 2 * ((b / 2 : ℕ) : ℤ) + 1 =
          2 * (2 * ((a / 2 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ) +
            ((a / 2 : ℕ) : ℤ) + ((b / 2 : ℕ) : ℤ)) + 1 := by ring
      rw [h1] at hdvd2
      omega
    have hstep_iff : ∀ i j : ℕ,
        ((2 : ℤ) ^ (k + 1)) ∣ bivariatePolyEx23.eval
          ![((bivariateChild 2 k a b i j).1 : ℤ), ((bivariateChild 2 k a b i j).2 : ℤ)] ↔
          (q + (i : ℤ) * ((b : ℤ) + 1) + (j : ℤ) * ((a : ℤ) + 1)) % 2 = 0 := by
      intro i j
      rw [bivariateChild_def, eval_bivariatePolyEx23]
      have h2k_even : (2 : ℤ) ∣ (2 : ℤ) ^ k := pow_dvd_pow 2 hk
      rcases h2k_even with ⟨t, ht⟩
      have heval_exp : ((a + 2 ^ k * i : ℕ) : ℤ) * ((b + 2 ^ k * j : ℕ) : ℤ) +
          ((a + 2 ^ k * i : ℕ) : ℤ) + ((b + 2 ^ k * j : ℕ) : ℤ) + 1 =
          (2 : ℤ) ^ k * (q + (i : ℤ) * ((b : ℤ) + 1) + (j : ℤ) * ((a : ℤ) + 1) +
            2 * (t * (i : ℤ) * (j : ℤ))) := by
        have hq' : (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) + 1 = (2 : ℤ) ^ k * q := by
          simpa [eval_bivariatePolyEx23] using hq
        push_cast
        linear_combination hq' + ((i : ℤ) * (j : ℤ)) * (2 : ℤ) ^ k * ht
      rw [heval_exp, pow_succ]
      have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      rw [mul_dvd_mul_iff_left h2k_pos.ne']
      omega
    have hq_mod : q % 2 = 0 ∨ q % 2 = 1 := by omega
    refine ⟨hchild, hnot00, ?_, ?_⟩
    · intro h11
      simp only [Prod.mk.injEq] at h11
      rcases hq_mod with hq0 | hq1
      · left
        intro i _ j _
        dsimp only
        rw [bivariateLabel_eq_nonterminal_iff]
        have hmod : (q + (i : ℤ) * ((b : ℤ) + 1) + (j : ℤ) * ((a : ℤ) + 1)) % 2 = 0 := by
          have hba : (b : ℤ) + 1 = 2 * (((b / 2 : ℕ) : ℤ) + 1) := by omega
          have haa : (a : ℤ) + 1 = 2 * (((a / 2 : ℕ) : ℤ) + 1) := by omega
          rw [hba, haa]
          have heq : q + (i : ℤ) * (2 * (((b / 2 : ℕ) : ℤ) + 1)) +
              (j : ℤ) * (2 * (((a / 2 : ℕ) : ℤ) + 1)) =
              q + 2 * ((i : ℤ) * (((b / 2 : ℕ) : ℤ) + 1) +
                (j : ℤ) * (((a / 2 : ℕ) : ℤ) + 1)) := by ring
          rw [heq]
          omega
        exact (hstep_iff i j).mpr hmod
      · right
        intro i _ j _
        dsimp only
        rw [bivariateLabel_eq_terminal_iff]
        refine ⟨?_, Nat.add_sub_cancel k 1⟩
        have hmod : (q + (i : ℤ) * ((b : ℤ) + 1) + (j : ℤ) * ((a : ℤ) + 1)) % 2 ≠ 0 := by
          have hba : (b : ℤ) + 1 = 2 * (((b / 2 : ℕ) : ℤ) + 1) := by omega
          have haa : (a : ℤ) + 1 = 2 * (((a / 2 : ℕ) : ℤ) + 1) := by omega
          rw [hba, haa]
          have heq : q + (i : ℤ) * (2 * (((b / 2 : ℕ) : ℤ) + 1)) +
              (j : ℤ) * (2 * (((a / 2 : ℕ) : ℤ) + 1)) =
              q + 2 * ((i : ℤ) * (((b / 2 : ℕ) : ℤ) + 1) +
                (j : ℤ) * (((a / 2 : ℕ) : ℤ) + 1)) := by ring
          rw [heq]
          omega
        exact mt (hstep_iff i j).mp hmod
    · intro hother
      have hnot11 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
        rintro ⟨ha1, hb1⟩
        rcases hother with h10 | h01 | h00
        · simp only [Prod.mk.injEq] at h10; omega
        · simp only [Prod.mk.injEq] at h01; omega
        · simp only [Prod.mk.injEq] at h00; omega
      exact two_step_card_pair hstep_iff hnot11
  · refine ⟨?_, ?_, ?_⟩
    · rw [mem_bivariateTreeVertices_two_add_iff (k := 0) (by decide : 1 ≤ 2)]
      simp only [eval_bivariatePolyEx23]; norm_num
    · rw [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyEx23]; norm_num
    · intro i hi j hj
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp [bivariateChild_def, bivariateLabel_eq_terminal_iff]
  · refine ⟨?_, ?_, ?_⟩
    · rw [mem_bivariateTreeVertices_two_add_iff (k := 0) (by decide : 1 ≤ 2)]
      simp only [eval_bivariatePolyEx23]; norm_num
    · rw [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyEx23]; norm_num
    · intro i hi j hj
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp [bivariateChild_def, bivariateLabel_eq_nonterminal_iff]
  · intro k hk
    have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow_even : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have heval : bivariatePolyEx23.eval ![((2 ^ k - 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] = (2 : ℤ) ^ k := by
      rw [eval_bivariatePolyEx23, Nat.cast_sub hpow_ge]
      push_cast
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) hk]
      refine ⟨by omega, by positivity, fun r _ hrl ↦ ?_⟩
      rw [heval]
      exact pow_dvd_pow 2 hrl.le
    · rw [bivariateLabel_eq_nonterminal_iff, heval]
      exact dvd_refl _
    · rcases hpow_even with ⟨m, hm⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
        rw [hm0, mul_zero] at hm
        omega
      have hsub : 2 ^ k - 1 = 2 * (m - 1) + 1 := by omega
      rw [hsub]
      simp

/-! ### Section 3: Terminal congruence lemmas, branch-root correspondence, and unboundedness -/

/-- Level-1 terminal valuation lemma: if $(i_0, j_0) \in \{0, \dots, p - 1\}^2$ satisfies
$p \nmid f(i_0, j_0)$, then $(i_0, j_0)$ is a terminal level-1 vertex with label `0` and every
$(i, j) \equiv (i_0, j_0) \pmod{p}$ satisfies $f(i, j) \neq 0$ and $v_p(f(i, j)) = 0$. -/
theorem lemma3_1_terminal_zero {p : ℕ} (hp : p.Prime) (f : MvPolynomial (Fin 2) ℤ)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < p) (hj₀ : j₀ < p)
    (hndvd : ¬ ((p : ℤ) ∣ f.eval ![(i₀ : ℤ), (j₀ : ℤ)]))
    {i j : ℤ} (hi : i ≡ (i₀ : ℤ) [ZMOD (p : ℤ)]) (hj : j ≡ (j₀ : ℤ) [ZMOD (p : ℤ)]) :
    (i₀, j₀) ∈ bivariateTreeVertices f p 1 ∧
      bivariateLabel f p 1 i₀ j₀ = .terminal 0 ∧
      f.eval ![i, j] ≠ 0 ∧ padicValInt p (f.eval ![i, j]) = 0 := by
  have hmem : (i₀, j₀) ∈ bivariateTreeVertices f p 1 := by
    rw [mem_bivariateTreeVertices_iff hp.one_lt.le le_rfl]
    refine ⟨by simpa using hi₀, by simpa using hj₀, fun r hr1 hrlt ↦ by omega⟩
  have hlab : bivariateLabel f p 1 i₀ j₀ = .terminal 0 :=
    (bivariateLabel_eq_terminal_iff f p 1 i₀ j₀ 0).mpr ⟨by simpa using hndvd, rfl⟩
  have hval := padicValInt_eval_eq_of_bivariateLabel_terminal hp le_rfl hmem hlab
    (by simpa using hi) (by simpa using hj)
  exact ⟨hmem, hlab, hval⟩

/-- Level-2 terminal valuation lemma: if $i_0, j_0, i_1, j_1 \in \{0, \dots, p - 1\}$ satisfy
$p \mid f(i_0, j_0)$ and $p^2 \nmid f(i_0 + p i_1, j_0 + p j_1)$, then $(i_0 + p i_1, j_0 + p j_1)$
is a terminal level-2 vertex with label `1` and every
$(i, j) \equiv (i_0 + p i_1, j_0 + p j_1) \pmod{p^2}$ satisfies $f(i, j) \neq 0$ and
$v_p(f(i, j)) = 1$. -/
theorem lemma3_2_terminal_one {p : ℕ} (hp : p.Prime) (f : MvPolynomial (Fin 2) ℤ)
    {i₀ j₀ i₁ j₁ : ℕ} (hi₀ : i₀ < p) (hj₀ : j₀ < p) (hi₁ : i₁ < p) (hj₁ : j₁ < p)
    (hdvd : (p : ℤ) ∣ f.eval ![(i₀ : ℤ), (j₀ : ℤ)])
    (hndvd : ¬ ((p : ℤ) ^ 2 ∣ f.eval ![((i₀ + p * i₁ : ℕ) : ℤ), ((j₀ + p * j₁ : ℕ) : ℤ)]))
    {i j : ℤ}
    (hi : i ≡ ((i₀ + p * i₁ : ℕ) : ℤ) [ZMOD (p : ℤ) ^ 2])
    (hj : j ≡ ((j₀ + p * j₁ : ℕ) : ℤ) [ZMOD (p : ℤ) ^ 2]) :
    (i₀ + p * i₁, j₀ + p * j₁) ∈ bivariateTreeVertices f p 2 ∧
      bivariateLabel f p 2 (i₀ + p * i₁) (j₀ + p * j₁) = .terminal 1 ∧
      f.eval ![i, j] ≠ 0 ∧ padicValInt p (f.eval ![i, j]) = 1 := by
  have hmem1 : (i₀, j₀) ∈ bivariateTreeVertices f p 1 := by
    rw [mem_bivariateTreeVertices_iff hp.one_lt.le le_rfl]
    refine ⟨by simpa using hi₀, by simpa using hj₀, fun r hr1 hrlt ↦ by omega⟩
  have hmem2 : (i₀ + p * i₁, j₀ + p * j₁) ∈ bivariateTreeVertices f p 2 := by
    simpa [bivariateChild_def] using
      mem_bivariateTreeVertices_succ_of_bivariateChild hmem1 (by simpa using hdvd) hi₁ hj₁
  have hlab : bivariateLabel f p 2 (i₀ + p * i₁) (j₀ + p * j₁) = .terminal 1 :=
    (bivariateLabel_eq_terminal_iff f p 2 (i₀ + p * i₁) (j₀ + p * j₁) 1).mpr ⟨hndvd, rfl⟩
  have hval :=
    padicValInt_eval_eq_of_bivariateLabel_terminal hp (by decide : 1 ≤ 2) hmem2 hlab hi hj
  exact ⟨hmem2, hlab, hval⟩

private lemma base_p_sum_lt {p : ℕ} (hp : 1 ≤ p) (d : ℕ → ℕ) :
    ∀ n : ℕ, (∀ r ≤ n, d r < p) → ∑ r ∈ Finset.range (n + 1), d r * p ^ r < p ^ (n + 1)
  | 0, hd => by simpa using hd 0 le_rfl
  | n + 1, hd => by
    rw [Finset.sum_range_succ]
    have hih := base_p_sum_lt hp d n fun r hr ↦ hd r (Nat.le_succ_of_le hr)
    have hdn : d (n + 1) < p := hd (n + 1) le_rfl
    calc
      ∑ r ∈ Finset.range (n + 1), d r * p ^ r + d (n + 1) * p ^ (n + 1)
        < p ^ (n + 1) + d (n + 1) * p ^ (n + 1) := Nat.add_lt_add_right hih _
      _ = (d (n + 1) + 1) * p ^ (n + 1) := by ring
      _ ≤ p * p ^ (n + 1) := Nat.mul_le_mul_right _ hdn
      _ = p ^ (n + 2) := by ring

/-- General level-$(n + 1)$ terminal valuation lemma: for base-$p$ digit prefixes
`a₀, b₀` of length $n$ and `a₁, b₁` of length $n + 1$, if $p^n \mid f(a_0, b_0)$ and
$p^{n+1} \nmid f(a_1, b_1)$, then $(a_1, b_1)$ lies in $\{0, \dots, p^{n+1} - 1\}^2$, carries
label `terminal n`, and every $(i, j) \equiv (a_1, b_1) \pmod{p^{n+1}}$ satisfies
$f(i, j) \neq 0$ and $v_p(f(i, j)) = n$. -/
theorem lemma3_3_terminal_n {p : ℕ} (hp : p.Prime) (f : MvPolynomial (Fin 2) ℤ) (n : ℕ)
    (iDigit jDigit : ℕ → ℕ)
    (hiDigit : ∀ r ≤ n, iDigit r < p) (hjDigit : ∀ r ≤ n, jDigit r < p)
    (hdvd : (p : ℤ) ^ n ∣
      f.eval ![((∑ r ∈ Finset.range n, iDigit r * p ^ r : ℕ) : ℤ),
               ((∑ r ∈ Finset.range n, jDigit r * p ^ r : ℕ) : ℤ)])
    (hndvd : ¬ ((p : ℤ) ^ (n + 1) ∣
      f.eval ![((∑ r ∈ Finset.range (n + 1), iDigit r * p ^ r : ℕ) : ℤ),
               ((∑ r ∈ Finset.range (n + 1), jDigit r * p ^ r : ℕ) : ℤ)]))
    {i j : ℤ}
    (hi : i ≡ ((∑ r ∈ Finset.range (n + 1), iDigit r * p ^ r : ℕ) : ℤ) [ZMOD (p : ℤ) ^ (n + 1)])
    (hj : j ≡ ((∑ r ∈ Finset.range (n + 1), jDigit r * p ^ r : ℕ) : ℤ) [ZMOD (p : ℤ) ^ (n + 1)]) :
    let a₁ := ∑ r ∈ Finset.range (n + 1), iDigit r * p ^ r
    let b₁ := ∑ r ∈ Finset.range (n + 1), jDigit r * p ^ r
    a₁ < p ^ (n + 1) ∧ b₁ < p ^ (n + 1) ∧
      bivariateLabel f p (n + 1) a₁ b₁ = .terminal n ∧
      f.eval ![i, j] ≠ 0 ∧ padicValInt p (f.eval ![i, j]) = n := by
  intro a₁ b₁
  let a₀ := ∑ r ∈ Finset.range n, iDigit r * p ^ r
  let b₀ := ∑ r ∈ Finset.range n, jDigit r * p ^ r
  have ha₁_eq : (a₁ : ℤ) = (a₀ : ℤ) + (iDigit n : ℤ) * (p : ℤ) ^ n := by
    have hnat : a₁ = a₀ + iDigit n * p ^ n := Finset.sum_range_succ _ n
    exact_mod_cast hnat
  have hb₁_eq : (b₁ : ℤ) = (b₀ : ℤ) + (jDigit n : ℤ) * (p : ℤ) ^ n := by
    have hnat : b₁ = b₀ + jDigit n * p ^ n := Finset.sum_range_succ _ n
    exact_mod_cast hnat
  have ha_mod : (a₁ : ℤ) ≡ (a₀ : ℤ) [ZMOD (p : ℤ) ^ n] := by
    rw [Int.modEq_iff_dvd, ha₁_eq]
    exact ⟨-(iDigit n : ℤ), by ring⟩
  have hb_mod : (b₁ : ℤ) ≡ (b₀ : ℤ) [ZMOD (p : ℤ) ^ n] := by
    rw [Int.modEq_iff_dvd, hb₁_eq]
    exact ⟨-(jDigit n : ℤ), by ring⟩
  have hlt1 : a₁ < p ^ (n + 1) := base_p_sum_lt hp.one_lt.le iDigit n hiDigit
  have hlt2 : b₁ < p ^ (n + 1) := base_p_sum_lt hp.one_lt.le jDigit n hjDigit
  have hlab : bivariateLabel f p (n + 1) a₁ b₁ = .terminal n :=
    (bivariateLabel_eq_terminal_iff f p (n + 1) a₁ b₁ n).mpr ⟨hndvd, Nat.add_sub_cancel n 1⟩
  have hval := padicValInt_eval_eq_of_dvd_of_not_dvd hp hdvd hndvd ha_mod hb_mod hi hj
  exact ⟨hlt1, hlt2, hlab, hval⟩

private lemma coe_aeval_padicInt_ex {p : ℕ} [Fact p.Prime] (f : MvPolynomial (Fin 2) ℤ)
    (x y : ℤ_[p]) :
    MvPolynomial.aeval ![(x : ℚ_[p]), (y : ℚ_[p])] f =
      ((MvPolynomial.aeval ![x, y] f : ℤ_[p]) : ℚ_[p]) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [PadicInt.coe_intCast]
  | add g h hg hh => simp only [map_add, hg, hh, PadicInt.coe_add]
  | mul_X g i hg => fin_cases i <;> simp [hg, PadicInt.coe_mul]

/-- Any infinite nonterminal branch `seq` in the $p$-adic valuation tree of $f$ converges
componentwise in $\mathbb{Z}_p$ to its canonical zero `isBivariateBranchEquivPadicIntZeroSet f p`,
which is a root of $f$ in both $\mathbb{Z}_p^2$ and $\mathbb{Q}_p^2$. -/
theorem theorem3_1_branch_to_padic_root {p : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) ℤ) {seq : ℕ → ℕ × ℕ} (hseq : IsBivariateBranch f p seq) :
    let z := isBivariateBranchEquivPadicIntZeroSet f p ⟨seq, hseq⟩
    Tendsto (fun k ↦ ((seq k).1 : ℤ_[p])) atTop (𝓝 z.1.1) ∧
      Tendsto (fun k ↦ ((seq k).2 : ℤ_[p])) atTop (𝓝 z.1.2) ∧
      MvPolynomial.aeval ![z.1.1, z.1.2] f = 0 ∧
      MvPolynomial.aeval ![(z.1.1 : ℚ_[p]), (z.1.2 : ℚ_[p])] f = 0 := by
  intro z
  have ht1 := tendsto_fst_isBivariateBranchEquivPadicIntZeroSet f p ⟨seq, hseq⟩
  have ht2 := tendsto_snd_isBivariateBranchEquivPadicIntZeroSet f p ⟨seq, hseq⟩
  have hzeroZ : MvPolynomial.aeval ![z.1.1, z.1.2] f = 0 := z.2
  have hzeroQ : MvPolynomial.aeval ![(z.1.1 : ℚ_[p]), (z.1.2 : ℚ_[p])] f = 0 := by
    rw [coe_aeval_padicInt_ex, hzeroZ, PadicInt.coe_zero]
  exact ⟨ht1, ht2, hzeroZ, hzeroQ⟩

/-- If $f \in \mathbb{Z}[X_0, X_1]$ has no roots in $\mathbb{Q}_p^2$, then its $p$-adic valuation
tree terminates uniformly by some finite level $M \ge 1$ and $v_p(f(x, y)) < M$ for all
$(x, y) \in \mathbb{Z}^2$. -/
theorem corollary3_1_bounded_of_no_padic_root {p : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) ℤ)
    (hno : ¬ ∃ x y : ℚ_[p], MvPolynomial.aeval ![x, y] f = 0) :
    ∃ M : ℕ, 1 ≤ M ∧
      (∀ v ∈ bivariateTreeVertices f p M, bivariateLabel f p M v.1 v.2 ≠ .nonterminal) ∧
      (∀ x y : ℤ, f.eval ![x, y] ≠ 0 ∧ padicValInt p (f.eval ![x, y]) < M) :=
  exists_bound_of_no_padic_root hno

/-- All three polynomials $X_0^2 + X_1^2$, $X_0^2 + X_1^2 + X_0 X_1 + X_0 + X_1$, and
$X_0 X_1 + X_0 + X_1 + 1$ admit explicit infinite nonterminal branches, roots in $\mathbb{Q}_2^2$,
and arbitrarily large 2-adic valuations at nonzero integer evaluations. -/
theorem examples2_1_to_2_3_roots_and_unbounded :
    (IsBivariateBranch bivariatePolyEx21 2 (fun _ ↦ (0, 0)) ∧
      (∃ x y : ℚ_[2], MvPolynomial.aeval ![x, y] bivariatePolyEx21 = 0) ∧
      (∀ M : ℕ, ∃ x y : ℤ, bivariatePolyEx21.eval ![x, y] ≠ 0 ∧
        M ≤ padicValInt 2 (bivariatePolyEx21.eval ![x, y]))) ∧
    (IsBivariateBranch bivariatePolyEx22 2 (fun _ ↦ (0, 0)) ∧
      (∃ x y : ℚ_[2], MvPolynomial.aeval ![x, y] bivariatePolyEx22 = 0) ∧
      (∀ M : ℕ, ∃ x y : ℤ, bivariatePolyEx22.eval ![x, y] ≠ 0 ∧
        M ≤ padicValInt 2 (bivariatePolyEx22.eval ![x, y]))) ∧
    (IsBivariateBranch bivariatePolyEx23 2 (fun k ↦ (2 ^ k - 1, 0)) ∧
      (∃ x y : ℚ_[2], MvPolynomial.aeval ![x, y] bivariatePolyEx23 = 0) ∧
      (∀ M : ℕ, ∃ x y : ℤ, bivariatePolyEx23.eval ![x, y] ≠ 0 ∧
        M ≤ padicValInt 2 (bivariatePolyEx23.eval ![x, y]))) := by
  have hconst00 : ∀ {f : MvPolynomial (Fin 2) ℤ}, f.eval ![(0 : ℤ), 0] = 0 →
      IsBivariateBranch f 2 (fun _ ↦ (0, 0)) := by
    intro f hf0
    rw [isBivariateBranch_iff]
    refine ⟨rfl, fun k ↦ ⟨?_, ?_, 0, by omega, 0, by omega, by simp⟩⟩
    · induction k with
      | zero => simp
      | succ k ih =>
        rw [bivariateTreeVertices_succ]
        exact ⟨0, 0, ih, by simp [hf0], 0, by omega, 0, by omega, by simp⟩
    · simp [hf0]
  have hbranch21 : IsBivariateBranch bivariatePolyEx21 2 (fun _ ↦ (0, 0)) :=
    hconst00 (by simp)
  have hbranch22 : IsBivariateBranch bivariatePolyEx22 2 (fun _ ↦ (0, 0)) :=
    hconst00 (by simp)
  have hbranch23 : IsBivariateBranch bivariatePolyEx23 2 (fun k ↦ (2 ^ k - 1, 0)) := by
    rw [isBivariateBranch_iff]
    refine ⟨by simp, fun k ↦ ?_⟩
    have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have heval : bivariatePolyEx23.eval ![((2 ^ k - 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] = (2 : ℤ) ^ k := by
      rw [eval_bivariatePolyEx23, Nat.cast_sub hpow_ge]
      push_cast
      ring
    have hmem : (2 ^ k - 1, 0) ∈ bivariateTreeVertices bivariatePolyEx23 2 k := by
      cases k with
      | zero => simp
      | succ m =>
        have hpow_ge' : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
        rw [mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) (Nat.le_add_left 1 m)]
        refine ⟨by omega, by positivity, fun r _ hrl ↦ ?_⟩
        rw [heval]
        exact pow_dvd_pow 2 hrl.le
    have hstep : (2 ^ (k + 1) - 1, 0) = bivariateChild 2 k (2 ^ k - 1) 0 1 0 := by
      rw [bivariateChild_def, Prod.mk.injEq]
      refine ⟨?_, by simp⟩
      have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    refine ⟨hmem, ?_, 1, by decide, 0, by decide, hstep⟩
    exact heval ▸ dvd_refl ((2 : ℤ) ^ k)
  refine ⟨⟨hbranch21, ⟨0, 0, by simp⟩, fun M ↦ ?_⟩,
      ⟨hbranch22, ⟨0, 0, by simp⟩, fun M ↦ ?_⟩,
      ⟨hbranch23, ⟨-1, 0, by simp⟩, fun M ↦ ?_⟩⟩
  · refine ⟨(2 : ℤ) ^ M, 0, ?_⟩
    have hev : bivariatePolyEx21.eval ![(2 : ℤ) ^ M, 0] = (2 : ℤ) ^ (2 * M) * 1 := by
      rw [eval_bivariatePolyEx21]; ring
    rw [hev]
    rcases padicValInt_two_pow_mul_odd (m := 2 * M) (c := 1) (by decide) with ⟨hne, hval⟩
    exact ⟨hne, by omega⟩
  · refine ⟨(2 : ℤ) ^ (M + 1), 0, ?_⟩
    have hev : bivariatePolyEx22.eval ![(2 : ℤ) ^ (M + 1), 0] =
        (2 : ℤ) ^ (M + 1) * ((2 : ℤ) ^ (M + 1) + 1) := by
      rw [eval_bivariatePolyEx22]; ring
    rw [hev]
    have hodd : ((2 : ℤ) ^ (M + 1) + 1) % 2 = 1 := by
      have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ (M + 1) := by
        simp [pow_succ]
      rcases h2 with ⟨t, ht⟩
      have hev2 : (2 : ℤ) ^ (M + 1) + 1 = 2 * t + 1 := by rw [ht]
      rw [hev2]
      omega
    rcases padicValInt_two_pow_mul_odd (m := M + 1) hodd with ⟨hne, hval⟩
    exact ⟨hne, by omega⟩
  · refine ⟨(2 : ℤ) ^ M - 1, 0, ?_⟩
    have hev : bivariatePolyEx23.eval ![(2 : ℤ) ^ M - 1, 0] = (2 : ℤ) ^ M * 1 := by
      rw [eval_bivariatePolyEx23]; ring
    rw [hev]
    rcases padicValInt_two_pow_mul_odd (m := M) (c := 1) (by decide) with ⟨hne, hval⟩
    exact ⟨hne, by omega⟩

end Papers.arxiv_2203_02197
