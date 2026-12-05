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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The $2$-Adic Valuation Tree of $x^2 y + 5$

This module formalizes Section 6 of Shubham's paper on the $2$-adic valuation tree of the degree-3
bivariate polynomial $f(x, y) = x^2 y + 5$, giving both the direct dyadic congruence proof and the
generalized Hensel / Newton iteration proof on $\mathbb{Z}_2$ and $\mathbb{Q}_2$.

## Main declarations

- `Papers.arxiv_2203_02197.bivariatePolyCubic`,
  `Papers.arxiv_2203_02197.bivariatePolyCubic_def`,
  `Papers.arxiv_2203_02197.eval_bivariatePolyCubic`,
  `Papers.arxiv_2203_02197.aeval_bivariatePolyCubic`: the polynomial $X_0^2 X_1 + 5 \in
  \mathbb{Z}[X_0, X_1]$ and its
  evaluation identities.
- `Papers.arxiv_2203_02197.cubic_tikz_tree`: exact verification of levels 1 and 2 of the $2$-adic
  valuation tree of
  $x^2 y + 5$.
- `Papers.arxiv_2203_02197.theorem6_1_xSqYAddFive`: root split (3 terminal-0, 1 nonterminal) and
  level-$k$ ($k \ge 1$)
  splitting (2 nonterminal, 2 terminal-$k$ children, with exact parity characterization).
- `Papers.arxiv_2203_02197.cubic_hensel_roots_and_branches`: zero loci of $(x^2 y + 5, x + 1)$ and
  $(x^2 y + 5, y + 5)$ in $\mathbb{Z}_2^2$, the Jacobian determinant formula $-x^2$ and norms at
  $(1, 1)$, and the two corresponding infinite nonterminal branches.
- `Papers.arxiv_2203_02197.cubic_newton_hensel_slice`: convergence of `PadicInt.newtonIter` to a
  unique root of
  $x_0^2 y + 5 = 0$ on a vertical slice with $x_0 \in \mathbb{Z}_2^\times$.
- `Papers.arxiv_2203_02197.cubic_two_nonterminal_children_via_hensel`: deduction of two distinct
  nonterminal level
  $k + 1$ children from any nonterminal level-$k$ vertex ($k \ge 1$) via vertical-slice Newton
  lifting and `PadicInt.appr`.

## Source correspondence

- `main.tex` (Section 6, lines 455-525):
  - $f(x, y) = x^2 y + 5$: `Papers.arxiv_2203_02197.bivariatePolyCubic`,
    `Papers.arxiv_2203_02197.bivariatePolyCubic_def`,
    `Papers.arxiv_2203_02197.eval_bivariatePolyCubic`,
    `Papers.arxiv_2203_02197.aeval_bivariatePolyCubic`.
  - Level 1-2 valuation tree diagram: `Papers.arxiv_2203_02197.cubic_tikz_tree`.
  - Theorem 6.1 and Proof 1 (congruence proof): `Papers.arxiv_2203_02197.theorem6_1_xSqYAddFive`.
  - Proof 2 (generalized Hensel lemma on $(x^2 y + 5, x + 1)$ and $(x^2 y + 5, y + 5)$):
    `Papers.arxiv_2203_02197.cubic_hensel_roots_and_branches`.
  - Analytic Newton / Hensel slice lifting on $\mathbb{Z}_2$:
    `Papers.arxiv_2203_02197.cubic_newton_hensel_slice`,
    `Papers.arxiv_2203_02197.cubic_two_nonterminal_children_via_hensel`.
-/

public section

namespace Papers.arxiv_2203_02197

open Padic

open Filter
open scoped Topology

/-- The bivariate degree-3 integer polynomial $X_0^2 X_1 + 5 \in \mathbb{Z}[X_0, X_1]$. -/
@[expose] noncomputable def bivariatePolyCubic : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 5

/-- Defining formula for `Papers.arxiv_2203_02197.bivariatePolyCubic`. -/
theorem bivariatePolyCubic_def :
    bivariatePolyCubic = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 5 := rfl

@[simp, grind =] theorem eval_bivariatePolyCubic (x y : ℤ) :
    bivariatePolyCubic.eval ![x, y] = x ^ 2 * y + 5 := by
  simp [bivariatePolyCubic_def]

@[simp, grind =] theorem aeval_bivariatePolyCubic {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.aeval ![x, y] bivariatePolyCubic = x ^ 2 * y + 5 := by
  simp [bivariatePolyCubic_def]

/-- Exact verification of levels 1 and 2 of the $2$-adic valuation tree of $x^2 y + 5$:
at level 1, $(0,0)$, $(1,0)$, and $(0,1)$ are `.terminal 0` while $(1,1)$ is `.nonterminal`;
at level 2, the four children of $(1,1)$ are $(1,1)$ and $(3,1)$ (`.terminal 1`) together with
$(1,3)$ and $(3,3)$ (`.nonterminal`). -/
theorem cubic_tikz_tree :
    ((0, 0) ∈ bivariateTreeVertices bivariatePolyCubic 2 1 ∧
      bivariateLabel bivariatePolyCubic 2 1 0 0 = .terminal 0) ∧
    ((1, 0) ∈ bivariateTreeVertices bivariatePolyCubic 2 1 ∧
      bivariateLabel bivariatePolyCubic 2 1 1 0 = .terminal 0) ∧
    ((0, 1) ∈ bivariateTreeVertices bivariatePolyCubic 2 1 ∧
      bivariateLabel bivariatePolyCubic 2 1 0 1 = .terminal 0) ∧
    ((1, 1) ∈ bivariateTreeVertices bivariatePolyCubic 2 1 ∧
      bivariateLabel bivariatePolyCubic 2 1 1 1 = .nonterminal) ∧
    ((1, 1) ∈ bivariateTreeVertices bivariatePolyCubic 2 2 ∧
      bivariateLabel bivariatePolyCubic 2 2 1 1 = .terminal 1) ∧
    ((3, 1) ∈ bivariateTreeVertices bivariatePolyCubic 2 2 ∧
      bivariateLabel bivariatePolyCubic 2 2 3 1 = .terminal 1) ∧
    ((1, 3) ∈ bivariateTreeVertices bivariatePolyCubic 2 2 ∧
      bivariateLabel bivariatePolyCubic 2 2 1 3 = .nonterminal) ∧
    ((3, 3) ∈ bivariateTreeVertices bivariatePolyCubic 2 2 ∧
      bivariateLabel bivariatePolyCubic 2 2 3 3 = .nonterminal) := by
  have h1 : ∀ a b : ℕ, a < 2 → b < 2 → (a, b) ∈ bivariateTreeVertices bivariatePolyCubic 2 1 :=
    fun a b ha hb ↦ (mem_bivariateTreeVertices_iff (by decide) (by decide)).mpr
      ⟨by simpa using ha, by simpa using hb, fun r hr1 hrlt ↦ by omega⟩
  have h2 : ∀ a b : ℕ, a < 4 → b < 4 →
      (2 : ℤ) ∣ (a : ℤ) ^ 2 * (b : ℤ) + 5 →
      (a, b) ∈ bivariateTreeVertices bivariatePolyCubic 2 2 :=
    fun a b ha hb hd ↦ (mem_bivariateTreeVertices_two_add_iff (f := bivariatePolyCubic)
      (p := 2) (k := 0) (by decide)).mpr ⟨ha, hb, by simpa using hd⟩
  refine ⟨⟨h1 0 0 (by decide) (by decide), ?_⟩, ⟨h1 1 0 (by decide) (by decide), ?_⟩,
    ⟨h1 0 1 (by decide) (by decide), ?_⟩, ⟨h1 1 1 (by decide) (by decide), ?_⟩,
    ⟨h2 1 1 (by decide) (by decide) (by decide), ?_⟩,
    ⟨h2 3 1 (by decide) (by decide) (by decide), ?_⟩,
    ⟨h2 1 3 (by decide) (by decide) (by decide), ?_⟩,
    ⟨h2 3 3 (by decide) (by decide) (by decide), ?_⟩⟩
  · rw [bivariateLabel_eq_terminal_iff, eval_bivariatePolyCubic]; decide
  · rw [bivariateLabel_eq_terminal_iff, eval_bivariatePolyCubic]; decide
  · rw [bivariateLabel_eq_terminal_iff, eval_bivariatePolyCubic]; decide
  · rw [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyCubic]; decide
  · rw [bivariateLabel_eq_terminal_iff, eval_bivariatePolyCubic]; decide
  · rw [bivariateLabel_eq_terminal_iff, eval_bivariatePolyCubic]; decide
  · rw [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyCubic]; decide
  · rw [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyCubic]; decide

private lemma odd_of_two_pow_dvd_sq_mul_add_five {k : ℕ} (hk : 1 ≤ k) {b₀ c₀ : ℕ}
    (hdvd : (2 : ℤ) ^ k ∣ (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5) : Odd (b₀ : ℤ) := by
  have h2dvd : (2 : ℤ) ∣ (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5 :=
    dvd_trans (by simpa using pow_dvd_pow (2 : ℤ) hk) hdvd
  rcases Int.even_or_odd (b₀ : ℤ) with ⟨m, hm⟩ | hodd
  · rw [hm] at h2dvd
    rcases h2dvd with ⟨q, hq⟩
    have h1 : (2 : ℤ) * (2 * m ^ 2 * (c₀ : ℤ) + 2 - q) = -1 := by linarith
    omega
  · exact hodd

private lemma cubic_child_eval_mod (k b₀ c₀ i j : ℕ) (hk : 1 ≤ k) :
    ∃ t : ℤ,
      ((b₀ : ℤ) + (2 : ℤ) ^ k * (i : ℤ)) ^ 2 * ((c₀ : ℤ) + (2 : ℤ) ^ k * (j : ℤ)) + 5 =
        ((b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5 + (2 : ℤ) ^ k * (j : ℤ) * (b₀ : ℤ) ^ 2) +
          (2 : ℤ) ^ (k + 1) * t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h2k : (2 : ℤ) ^ (2 * (m + 1)) = (2 : ℤ) ^ (m + 2) * (2 : ℤ) ^ m := by
    rw [← pow_add]; congr 1; omega
  refine ⟨(b₀ : ℤ) * (i : ℤ) * (c₀ : ℤ) + (b₀ : ℤ) * (i : ℤ) * (2 : ℤ) ^ (m + 1) * (j : ℤ) +
    (2 : ℤ) ^ m * (i : ℤ) ^ 2 * ((c₀ : ℤ) + (2 : ℤ) ^ (m + 1) * (j : ℤ)), ?_⟩
  have hsq : ((2 : ℤ) ^ (m + 1) * (i : ℤ)) ^ 2 = (2 : ℤ) ^ (2 * (m + 1)) * (i : ℤ) ^ 2 := by
    ring
  calc
    ((b₀ : ℤ) + (2 : ℤ) ^ (m + 1) * (i : ℤ)) ^ 2 *
        ((c₀ : ℤ) + (2 : ℤ) ^ (m + 1) * (j : ℤ)) + 5
      = (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5 + (2 : ℤ) ^ (m + 1) * (j : ℤ) * (b₀ : ℤ) ^ 2 +
          2 * (2 : ℤ) ^ (m + 1) * ((b₀ : ℤ) * (i : ℤ) * (c₀ : ℤ) +
            (b₀ : ℤ) * (i : ℤ) * (2 : ℤ) ^ (m + 1) * (j : ℤ)) +
          ((2 : ℤ) ^ (m + 1) * (i : ℤ)) ^ 2 * ((c₀ : ℤ) + (2 : ℤ) ^ (m + 1) * (j : ℤ)) := by
        ring
    _ = ((b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5 + (2 : ℤ) ^ (m + 1) * (j : ℤ) * (b₀ : ℤ) ^ 2) +
          (2 : ℤ) ^ (m + 1 + 1) * ((b₀ : ℤ) * (i : ℤ) * (c₀ : ℤ) +
            (b₀ : ℤ) * (i : ℤ) * (2 : ℤ) ^ (m + 1) * (j : ℤ) +
            (2 : ℤ) ^ m * (i : ℤ) ^ 2 * ((c₀ : ℤ) + (2 : ℤ) ^ (m + 1) * (j : ℤ))) := by
        rw [hsq, h2k, pow_succ (2 : ℤ) (m + 1)]
        ring

/-- Root and level-$k$ ($k \ge 1$) splitting theorem for the $2$-adic valuation tree of
$x^2 y + 5$: the root splits into 3 vertices with label `.terminal 0` and 1 vertex with label
`.nonterminal`; every level-$k$ ($k \ge 1$) nonterminal vertex $(b_0, c_0)$ has odd $b_0$ and
splits into 4 level-$(k + 1)$ children, exactly 2 `.nonterminal` and 2 `.terminal k`, determined
by whether $2^{k + 1} \mid b_0^2 c_0 + 5$. -/
theorem theorem6_1_xSqYAddFive :
    (((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
      bivariateLabel bivariatePolyCubic 2 1
        (bivariateChild 2 0 0 0 ij.1 ij.2).1 (bivariateChild 2 0 0 0 ij.1 ij.2).2 =
        .terminal 0).card = 3 ∧
    ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
      bivariateLabel bivariatePolyCubic 2 1
        (bivariateChild 2 0 0 0 ij.1 ij.2).1 (bivariateChild 2 0 0 0 ij.1 ij.2).2 =
        .nonterminal).card = 1) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ b₀ c₀ : ℕ,
      (b₀, c₀) ∈ bivariateTreeVertices bivariatePolyCubic 2 k →
      bivariateLabel bivariatePolyCubic 2 k b₀ c₀ = .nonterminal →
      Odd (b₀ : ℤ) ∧
      (∀ i < 2, ∀ j < 2,
        bivariateChild 2 k b₀ c₀ i j ∈ bivariateTreeVertices bivariatePolyCubic 2 (k + 1)) ∧
      ((2 : ℤ) ^ (k + 1) ∣ (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5 →
        ∀ i < 2,
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ i 0).1 (bivariateChild 2 k b₀ c₀ i 0).2 = .nonterminal ∧
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ i 1).1 (bivariateChild 2 k b₀ c₀ i 1).2 = .terminal k) ∧
      (¬ ((2 : ℤ) ^ (k + 1) ∣ (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5) →
        ∀ i < 2,
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ i 1).1 (bivariateChild 2 k b₀ c₀ i 1).2 = .nonterminal ∧
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ i 0).1 (bivariateChild 2 k b₀ c₀ i 0).2 = .terminal k) ∧
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
        bivariateLabel bivariatePolyCubic 2 (k + 1)
          (bivariateChild 2 k b₀ c₀ ij.1 ij.2).1 (bivariateChild 2 k b₀ c₀ ij.1 ij.2).2 =
          .nonterminal).card = 2 ∧
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
        bivariateLabel bivariatePolyCubic 2 (k + 1)
          (bivariateChild 2 k b₀ c₀ ij.1 ij.2).1 (bivariateChild 2 k b₀ c₀ ij.1 ij.2).2 =
          .terminal k).card = 2) := by
  constructor
  · have hterm : ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
        bivariateLabel bivariatePolyCubic 2 1
          (bivariateChild 2 0 0 0 ij.1 ij.2).1 (bivariateChild 2 0 0 0 ij.1 ij.2).2 =
          .terminal 0) = {(0, 0), (1, 0), (0, 1)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, bivariateChild_def,
        pow_zero, one_mul, zero_add, bivariateLabel_eq_terminal_iff, eval_bivariatePolyCubic,
        pow_one, Nat.sub_self, and_true, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hndvd⟩
        interval_cases i <;> interval_cases j <;> simp at hndvd ⊢
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨by decide, by decide⟩, by decide⟩
        · exact ⟨⟨by decide, by decide⟩, by decide⟩
        · exact ⟨⟨by decide, by decide⟩, by decide⟩
    have hnon : ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
        bivariateLabel bivariatePolyCubic 2 1
          (bivariateChild 2 0 0 0 ij.1 ij.2).1 (bivariateChild 2 0 0 0 ij.1 ij.2).2 =
          .nonterminal) = {(1, 1)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, bivariateChild_def,
        pow_zero, one_mul, zero_add, bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyCubic,
        pow_one, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hdvd⟩
        interval_cases i <;> interval_cases j <;> simp at hdvd ⊢
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨by decide, by decide⟩, by decide⟩
    rw [hterm, hnon]
    decide
  · intro k hk b₀ c₀ hmem hlab
    have hdvd_k : (2 : ℤ) ^ k ∣ (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5 := by
      simpa [eval_bivariatePolyCubic] using (bivariateLabel_eq_nonterminal_iff _ _ _ _ _).mp hlab
    have hodd : Odd (b₀ : ℤ) := odd_of_two_pow_dvd_sq_mul_add_five hk hdvd_k
    have hmem_children : ∀ i < 2, ∀ j < 2,
        bivariateChild 2 k b₀ c₀ i j ∈ bivariateTreeVertices bivariatePolyCubic 2 (k + 1) :=
      fun i hi j hj ↦ mem_bivariateTreeVertices_succ_of_bivariateChild hmem
        ((bivariateLabel_eq_nonterminal_iff _ _ _ _ _).mp hlab) hi hj
    obtain ⟨a, ha⟩ := hdvd_k
    have hdvd_iff : ∀ i j : ℕ,
        ((2 : ℕ) : ℤ) ^ (k + 1) ∣
          bivariatePolyCubic.eval
            ![((bivariateChild 2 k b₀ c₀ i j).1 : ℤ),
              ((bivariateChild 2 k b₀ c₀ i j).2 : ℤ)] ↔
          (2 : ℤ) ∣ a + (j : ℤ) := fun i j ↦ by
      rw [bivariateChild_def, eval_bivariatePolyCubic]
      push_cast
      obtain ⟨t, ht⟩ := cubic_child_eval_mod k b₀ c₀ i j hk
      rw [ht, ha]
      have hpow_ne : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have hrew : ((2 : ℤ) ^ k * a + (2 : ℤ) ^ k * (j : ℤ) * (b₀ : ℤ) ^ 2) +
          (2 : ℤ) ^ (k + 1) * t =
          (2 : ℤ) ^ k * (a + (j : ℤ) * (b₀ : ℤ) ^ 2 + 2 * t) := by
        rw [pow_succ (2 : ℤ) k]; ring
      rw [hrew, pow_succ (2 : ℤ) k, mul_dvd_mul_iff_left hpow_ne]
      rcases hodd with ⟨m, hm⟩
      have hsq_odd : (b₀ : ℤ) ^ 2 = 1 + 2 * (2 * m ^ 2 + 2 * m) := by rw [hm]; ring
      have hsplit : a + (j : ℤ) * (b₀ : ℤ) ^ 2 + 2 * t =
          (a + (j : ℤ)) + 2 * ((j : ℤ) * (2 * m ^ 2 + 2 * m) + t) := by
        rw [hsq_odd]; ring
      rw [hsplit]
      exact Int.dvd_add_left (dvd_mul_right 2 _)
    have ha_even_iff : (2 : ℤ) ^ (k + 1) ∣ (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5 ↔ (2 : ℤ) ∣ a := by
      rw [ha, pow_succ (2 : ℤ) k, mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))]
    have hcase1 : (2 : ℤ) ^ (k + 1) ∣ (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5 →
        ∀ i < 2,
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ i 0).1 (bivariateChild 2 k b₀ c₀ i 0).2 = .nonterminal ∧
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ i 1).1 (bivariateChild 2 k b₀ c₀ i 1).2 = .terminal k := by
      intro hdiv i _
      have ha2 : (2 : ℤ) ∣ a := ha_even_iff.mp hdiv
      refine ⟨?_, ?_⟩
      · rw [bivariateLabel_eq_nonterminal_iff, hdvd_iff i 0]
        simp [ha2]
      · rw [bivariateLabel_eq_terminal_iff, hdvd_iff i 1]
        refine ⟨fun h1 ↦ ?_, by omega⟩
        have h21 : (2 : ℤ) ∣ (1 : ℤ) := by
          have hsub := dvd_sub h1 ha2
          simp at hsub
        omega
    have hcase2 : ¬ ((2 : ℤ) ^ (k + 1) ∣ (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5) →
        ∀ i < 2,
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ i 1).1 (bivariateChild 2 k b₀ c₀ i 1).2 = .nonterminal ∧
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ i 0).1 (bivariateChild 2 k b₀ c₀ i 0).2 = .terminal k := by
      intro hndiv i _
      have hna2 : ¬ ((2 : ℤ) ∣ a) := mt ha_even_iff.mpr hndiv
      rcases Int.even_or_odd a with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact absurd ⟨q, by omega⟩ hna2
      · refine ⟨?_, ?_⟩
        · rw [bivariateLabel_eq_nonterminal_iff, hdvd_iff i 1]
          exact ⟨q + 1, by omega⟩
        · rw [bivariateLabel_eq_terminal_iff, hdvd_iff i 0]
          exact ⟨by simpa using hna2, by omega⟩
    refine ⟨hodd, hmem_children, hcase1, hcase2, ?_⟩
    by_cases hdiv : (2 : ℤ) ^ (k + 1) ∣ (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5
    · have hnon : ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ ij.1 ij.2).1 (bivariateChild 2 k b₀ c₀ ij.1 ij.2).2 =
            .nonterminal) = {(0, 0), (1, 0)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, hj⟩, hnt⟩
          interval_cases j
          · interval_cases i <;> simp
          · exfalso
            have ht := (hcase1 hdiv i hi).2
            rw [ht] at hnt
            cases hnt
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨by decide, by decide⟩, (hcase1 hdiv 0 (by decide)).1⟩
          · exact ⟨⟨by decide, by decide⟩, (hcase1 hdiv 1 (by decide)).1⟩
      have hterm : ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ ij.1 ij.2).1 (bivariateChild 2 k b₀ c₀ ij.1 ij.2).2 =
            .terminal k) = {(0, 1), (1, 1)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, hj⟩, htk⟩
          interval_cases j
          · exfalso
            have hnt := (hcase1 hdiv i hi).1
            rw [hnt] at htk
            cases htk
          · interval_cases i <;> simp
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨by decide, by decide⟩, (hcase1 hdiv 0 (by decide)).2⟩
          · exact ⟨⟨by decide, by decide⟩, (hcase1 hdiv 1 (by decide)).2⟩
      rw [hnon, hterm]
      decide
    · have hnon : ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ ij.1 ij.2).1 (bivariateChild 2 k b₀ c₀ ij.1 ij.2).2 =
            .nonterminal) = {(0, 1), (1, 1)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, hj⟩, hnt⟩
          interval_cases j
          · exfalso
            have ht := (hcase2 hdiv i hi).2
            rw [ht] at hnt
            cases hnt
          · interval_cases i <;> simp
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨by decide, by decide⟩, (hcase2 hdiv 0 (by decide)).1⟩
          · exact ⟨⟨by decide, by decide⟩, (hcase2 hdiv 1 (by decide)).1⟩
      have hterm : ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
          bivariateLabel bivariatePolyCubic 2 (k + 1)
            (bivariateChild 2 k b₀ c₀ ij.1 ij.2).1 (bivariateChild 2 k b₀ c₀ ij.1 ij.2).2 =
            .terminal k) = {(0, 0), (1, 0)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, hj⟩, htk⟩
          interval_cases j
          · interval_cases i <;> simp
          · exfalso
            have hnt := (hcase2 hdiv i hi).1
            rw [hnt] at htk
            cases htk
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨by decide, by decide⟩, (hcase2 hdiv 0 (by decide)).2⟩
          · exact ⟨⟨by decide, by decide⟩, (hcase2 hdiv 1 (by decide)).2⟩
      rw [hnon, hterm]
      decide

/-- Generalized Hensel witness for $x^2 y + 5$ via the auxiliary systems $(x^2 y + 5, x + 1)$ and
$(x^2 y + 5, y + 5)$ in $\mathbb{Z}_2^2$: verifies the concrete roots $(-1, -5)$ and $(1, -5)$,
the Jacobian determinant $-x^2$ and $2$-adic norm estimates at $(1, 1)$, and constructs both
explicit infinite nonterminal branches via `PadicInt.isBivariateBranchEquivPadicIntZeroSet`. -/
theorem cubic_hensel_roots_and_branches :
    (MvPolynomial.aeval ![(-1 : ℤ_[2]), (-5 : ℤ_[2])] bivariatePolyCubic = 0 ∧
      (-1 : ℤ_[2]) + 1 = 0 ∧
      ∀ x y : ℤ_[2], MvPolynomial.aeval ![x, y] bivariatePolyCubic = 0 → x + 1 = 0 →
        x = -1 ∧ y = -5) ∧
    (MvPolynomial.aeval ![(1 : ℤ_[2]), (-5 : ℤ_[2])] bivariatePolyCubic = 0 ∧
      (-5 : ℤ_[2]) + 5 = 0 ∧
      ∀ x y : ℤ_[2], MvPolynomial.aeval ![x, y] bivariatePolyCubic = 0 → y + 5 = 0 →
        (x = 1 ∨ x = -1) ∧ y = -5) ∧
    (∀ x y : ℚ_[2],
      Matrix.det (Matrix.of ![![2 * x * y, x ^ 2], ![(1 : ℚ_[2]), 0]]) = -x ^ 2) ∧
    Matrix.det (Matrix.of ![![2 * (1 : ℚ_[2]) * 1, (1 : ℚ_[2]) ^ 2], ![(1 : ℚ_[2]), 0]]) =
      (-1 : ℚ_[2]) ∧
    ‖(6 : ℚ_[2])‖ = 1 / 2 ∧ ‖(2 : ℚ_[2])‖ = 1 / 2 ∧ ‖(-1 : ℚ_[2])‖ = 1 ∧
    ((1 / 2 : ℝ) ^ 2 < 1) ∧
    IsBivariateBranch bivariatePolyCubic 2
      ((isBivariateBranchEquivPadicIntZeroSet bivariatePolyCubic 2).symm
        ⟨((-1 : ℤ_[2]), (-5 : ℤ_[2])), by simp⟩).1 ∧
    IsBivariateBranch bivariatePolyCubic 2
      ((isBivariateBranchEquivPadicIntZeroSet bivariatePolyCubic 2).symm
        ⟨((1 : ℤ_[2]), (-5 : ℤ_[2])), by simp⟩).1 ∧
    ((isBivariateBranchEquivPadicIntZeroSet bivariatePolyCubic 2).symm
      ⟨((-1 : ℤ_[2]), (-5 : ℤ_[2])), by simp⟩).1 2 = (3, 3) ∧
    ((isBivariateBranchEquivPadicIntZeroSet bivariatePolyCubic 2).symm
      ⟨((1 : ℤ_[2]), (-5 : ℤ_[2])), by simp⟩).1 2 = (1, 3) := by
  have hr1 : MvPolynomial.aeval ![(-1 : ℤ_[2]), (-5 : ℤ_[2])] bivariatePolyCubic = 0 := by
    simp only [aeval_bivariatePolyCubic]
    norm_num
  have hr2 : MvPolynomial.aeval ![(1 : ℤ_[2]), (-5 : ℤ_[2])] bivariatePolyCubic = 0 := by
    simp only [aeval_bivariatePolyCubic]
    norm_num
  have huniq1 : ∀ x y : ℤ_[2], MvPolynomial.aeval ![x, y] bivariatePolyCubic = 0 → x + 1 = 0 →
      x = -1 ∧ y = -5 := by
    intro x y hxy hx
    have hx' : x = -1 := eq_neg_of_add_eq_zero_left hx
    subst hx'
    simp only [aeval_bivariatePolyCubic, neg_sq] at hxy
    exact ⟨rfl, eq_neg_of_add_eq_zero_left (by simpa using hxy)⟩
  have huniq2 : ∀ x y : ℤ_[2], MvPolynomial.aeval ![x, y] bivariatePolyCubic = 0 → y + 5 = 0 →
      (x = 1 ∨ x = -1) ∧ y = -5 := by
    intro x y hxy hy
    have hy' : y = -5 := eq_neg_of_add_eq_zero_left hy
    subst hy'
    simp only [aeval_bivariatePolyCubic] at hxy
    have hfac : (5 : ℤ_[2]) * ((1 - x) * (1 + x)) = 0 := calc
      (5 : ℤ_[2]) * ((1 - x) * (1 + x)) = x ^ 2 * (-5) + 5 := by ring
      _ = 0 := hxy
    have h5ne : (5 : ℤ_[2]) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp (mul_left_cancel₀ h5ne (by simpa [mul_zero] using hfac)) with h1 | h2
    · exact ⟨Or.inl (sub_eq_zero.mp h1).symm, rfl⟩
    · exact ⟨Or.inr (eq_neg_of_add_eq_zero_right h2), rfl⟩
  have hdet : ∀ x y : ℚ_[2],
      Matrix.det (Matrix.of ![![2 * x * y, x ^ 2], ![(1 : ℚ_[2]), 0]]) = -x ^ 2 := by
    intro x y
    rw [Matrix.det_fin_two]
    simp
  have hdet11 : Matrix.det (Matrix.of ![![2 * (1 : ℚ_[2]) * 1, (1 : ℚ_[2]) ^ 2],
      ![(1 : ℚ_[2]), 0]]) = (-1 : ℚ_[2]) := by
    rw [hdet]; norm_num
  have hnorm2 : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
    rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
    norm_num
  have hnorm6 : ‖(6 : ℚ_[2])‖ = 1 / 2 := by
    have h3 : ‖(3 : ℚ_[2])‖ = 1 := by
      have h3coe : (((3 : ℕ) : ℤ_[2]) : ℚ_[2]) = 3 := by rw [PadicInt.coe_natCast]; norm_num
      rw [← h3coe, PadicInt.norm_coe]
      exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_natCast_of_coprime (by decide))
    rw [show (6 : ℚ_[2]) = 2 * 3 by norm_num, norm_mul, hnorm2, h3, mul_one]
  have hb1 := ((isBivariateBranchEquivPadicIntZeroSet bivariatePolyCubic 2).symm
    ⟨((-1 : ℤ_[2]), (-5 : ℤ_[2])), hr1⟩).2
  have hb2 := ((isBivariateBranchEquivPadicIntZeroSet bivariatePolyCubic 2).symm
    ⟨((1 : ℤ_[2]), (-5 : ℤ_[2])), hr2⟩).2
  have happr_neg1 : (-1 : ℤ_[2]).appr 2 = 3 := by
    refine (PadicInt.appr_eq_iff_norm_sub_le (p := 2) (x := (-1 : ℤ_[2])) (k := 3) (n := 2)
      (by decide)).mpr ?_
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    refine ⟨-1, ?_⟩
    norm_num
  have happr_neg5 : (-5 : ℤ_[2]).appr 2 = 3 := by
    refine (PadicInt.appr_eq_iff_norm_sub_le (p := 2) (x := (-5 : ℤ_[2])) (k := 3) (n := 2)
      (by decide)).mpr ?_
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    refine ⟨-2, ?_⟩
    norm_num
  have happr_1 : (1 : ℤ_[2]).appr 2 = 1 := by
    refine (PadicInt.appr_eq_iff_norm_sub_le (p := 2) (x := (1 : ℤ_[2])) (k := 1) (n := 2)
      (by decide)).mpr ?_
    simp
  refine ⟨⟨hr1, by norm_num, huniq1⟩, ⟨hr2, by norm_num, huniq2⟩, hdet, hdet11,
    hnorm6, hnorm2, by simp, by norm_num, hb1, hb2, ?_, ?_⟩
  · simp [isBivariateBranchEquivPadicIntZeroSet_symm_apply_coe, happr_neg1, happr_neg5]
  · simp [isBivariateBranchEquivPadicIntZeroSet_symm_apply_coe, happr_1, happr_neg5]

/-- For any $2$-adic unit $x_0 \in \mathbb{Z}_2$ (`‖x₀‖ = 1`), any $k \in \mathbb{N}$ (in
particular $k \ge 1$), and any $y_0 \in \mathbb{Z}_2$ with $2^k \mid x_0^2 y_0 + 5$, Clarke's
analytic Hensel/Newton iteration `PadicInt.newtonIter` on the vertical slice
$y \mapsto x_0^2 y + 5$ converges $2$-adically to a unique root $y \in \mathbb{Z}_2$ of
`bivariatePolyCubic` at $(x_0, y)$ satisfying `‖y - y₀‖ ≤ (2 : ℝ) ^ (-(k : ℤ))`. -/
theorem cubic_newton_hensel_slice {x₀ y₀ : ℤ_[2]} (hx₀ : ‖x₀‖ = 1) (k : ℕ)
    (hdvd : (2 : ℤ_[2]) ^ k ∣ x₀ ^ 2 * y₀ + 5) :
    let g : ℤ_[2] → ℚ_[2] := fun y ↦ MvPolynomial.aeval ![(x₀ : ℚ_[2]), (y : ℚ_[2])]
      bivariatePolyCubic
    let g' : ℤ_[2] → ℚ_[2] := fun _ ↦ (x₀ : ℚ_[2]) ^ 2
    ∃ y : ℤ_[2], ‖y - y₀‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) ∧
      MvPolynomial.aeval ![x₀, y] bivariatePolyCubic = 0 ∧
      Tendsto (PadicInt.newtonIter g g' y₀) atTop (𝓝 y) ∧
      ∀ y' : ℤ_[2], MvPolynomial.aeval ![x₀, y'] bivariatePolyCubic = 0 → y' = y := by
  intro g g'
  have hx₀_ne : (x₀ : ℚ_[2]) ≠ 0 := by
    intro h0
    have hnorm0 : ‖x₀‖ = 0 := by
      rw [← PadicInt.norm_coe, h0, norm_zero]
    linarith
  have hd0 : g' y₀ ≠ 0 := pow_ne_zero 2 hx₀_ne
  have hnorm_d : ‖g' y₀‖ = 1 := by
    dsimp only [g']
    rw [norm_pow, PadicInt.norm_coe, hx₀, one_pow]
  have hbound : ∀ x h : ℤ_[2], ‖x - y₀‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) → ‖h‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) →
      ‖PadicInt.secondOrderQuotient g g' x h‖ ≤ 0 := by
    intro x h _ _
    by_cases hh : h = 0
    · simp [hh]
    · rw [PadicInt.secondOrderQuotient_of_ne_zero hh]
      have hnum : g (x + h) - g x - (h : ℚ_[2]) * g' x = 0 := by
        dsimp only [g, g']
        simp only [aeval_bivariatePolyCubic, PadicInt.coe_add]
        ring
      rw [hnum, zero_div, norm_zero]
  have hstep : ‖g y₀‖ ≤ ‖g' y₀‖ * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [hnorm_d, one_mul]
    have hg0 : g y₀ = ((x₀ ^ 2 * y₀ + 5 : ℤ_[2]) : ℚ_[2]) := by
      dsimp only [g]
      simp [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow]
      norm_cast
    rw [hg0, PadicInt.norm_coe]
    simpa only [Nat.cast_ofNat] using
      (PadicInt.norm_le_pow_iff_mem_span_pow (x₀ ^ 2 * y₀ + 5) k).mpr
        (Ideal.mem_span_singleton.mpr hdvd)
  have hquad : (0 : ℝ) * ‖g y₀‖ < ‖g' y₀‖ ^ 2 := by
    rw [zero_mul, hnorm_d, one_pow]
    norm_num
  obtain ⟨y, hy_ball, hgy, _, _, _, hlim, _⟩ :=
    PadicInt.existsUnique_root_of_secondOrderQuotient_le (p := 2) (c := y₀) (x₀ := y₀)
      (k := k) (C := 0) (by simp) (by simpa using hbound) hd0 (by simpa using hstep) hquad
  have hy_root : MvPolynomial.aeval ![x₀, y] bivariatePolyCubic = 0 := by
    apply PadicInt.coe_inj.mp
    dsimp only [g] at hgy
    simp only [aeval_bivariatePolyCubic, PadicInt.coe_add, PadicInt.coe_mul,
      PadicInt.coe_pow] at hgy ⊢
    exact_mod_cast hgy
  refine ⟨y, hy_ball, hy_root, hlim, fun y' hy' ↦ ?_⟩
  have hsub : x₀ ^ 2 * (y' - y) = 0 := by
    have h1 : x₀ ^ 2 * y' + 5 = 0 := by simpa using hy'
    have h2 : x₀ ^ 2 * y + 5 = 0 := by simpa using hy_root
    linear_combination h1 - h2
  have hx₀_sq_ne : x₀ ^ 2 ≠ 0 := by
    intro h0
    apply hx₀_ne
    have hq : (x₀ : ℚ_[2]) ^ 2 = 0 := by
      simpa [PadicInt.coe_pow] using congrArg (fun z : ℤ_[2] ↦ (z : ℚ_[2])) h0
    exact sq_eq_zero_iff.mp hq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hx₀_sq_ne)

/-- Analytic Hensel deduction of two distinct nonterminal children: starting from any nonterminal
level-$k$ vertex $(b_0, c_0)$ ($k \ge 1$) of the $2$-adic valuation tree of $x^2 y + 5$, solving
the vertical slices $x = b_0$ and $x = b_0 + 2^k$ in $\mathbb{Z}_2$ via `cubic_newton_hensel_slice`
yields two distinct nonterminal level-$(k + 1)$ children via `PadicInt.appr`. -/
theorem cubic_two_nonterminal_children_via_hensel {k b₀ c₀ : ℕ} (hk : 1 ≤ k)
    (hmem : (b₀, c₀) ∈ bivariateTreeVertices bivariatePolyCubic 2 k)
    (hlab : bivariateLabel bivariatePolyCubic 2 k b₀ c₀ = .nonterminal) :
    ∃ y₁ y₂ : ℤ_[2], ∃ j₁ < 2, ∃ j₂ < 2,
      MvPolynomial.aeval ![(b₀ : ℤ_[2]), y₁] bivariatePolyCubic = 0 ∧
      MvPolynomial.aeval ![((b₀ + 2 ^ k : ℕ) : ℤ_[2]), y₂] bivariatePolyCubic = 0 ∧
      ((b₀ : ℤ_[2]).appr (k + 1), y₁.appr (k + 1)) = bivariateChild 2 k b₀ c₀ 0 j₁ ∧
      (((b₀ + 2 ^ k : ℕ) : ℤ_[2]).appr (k + 1), y₂.appr (k + 1)) =
        bivariateChild 2 k b₀ c₀ 1 j₂ ∧
      bivariateChild 2 k b₀ c₀ 0 j₁ ∈ bivariateTreeVertices bivariatePolyCubic 2 (k + 1) ∧
      bivariateChild 2 k b₀ c₀ 1 j₂ ∈ bivariateTreeVertices bivariatePolyCubic 2 (k + 1) ∧
      bivariateLabel bivariatePolyCubic 2 (k + 1)
        (bivariateChild 2 k b₀ c₀ 0 j₁).1 (bivariateChild 2 k b₀ c₀ 0 j₁).2 = .nonterminal ∧
      bivariateLabel bivariatePolyCubic 2 (k + 1)
        (bivariateChild 2 k b₀ c₀ 1 j₂).1 (bivariateChild 2 k b₀ c₀ 1 j₂).2 = .nonterminal ∧
      bivariateChild 2 k b₀ c₀ 0 j₁ ≠ bivariateChild 2 k b₀ c₀ 1 j₂ := by
  have hdvd_Z : (2 : ℤ) ^ k ∣ (b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5 := by
    simpa [eval_bivariatePolyCubic] using (bivariateLabel_eq_nonterminal_iff _ _ _ _ _).mp hlab
  have hodd1 : Odd (b₀ : ℤ) := odd_of_two_pow_dvd_sq_mul_add_five hk hdvd_Z
  have hnorm1 : ‖(b₀ : ℤ_[2])‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    rw [show (b₀ : ℤ_[2]) = ((b₀ : ℤ) : ℤ_[2]) by norm_cast]
    exact PadicInt.isUnit_intCast_iff.mpr (fun h2 ↦ by
      rcases hodd1 with ⟨m, hm⟩
      rcases h2 with ⟨q, hq⟩
      omega)
  have hodd2 : Odd ((b₀ + 2 ^ k : ℕ) : ℤ) := by
    rcases hodd1 with ⟨m, hm⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine ⟨m + (2 : ℤ) ^ m', ?_⟩
    push_cast
    rw [hm, pow_succ']
    ring
  have hnorm2 : ‖((b₀ + 2 ^ k : ℕ) : ℤ_[2])‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    rw [show ((b₀ + 2 ^ k : ℕ) : ℤ_[2]) = (((b₀ + 2 ^ k : ℕ) : ℤ) : ℤ_[2]) by norm_cast]
    exact PadicInt.isUnit_intCast_iff.mpr (fun h2 ↦ by
      rcases hodd2 with ⟨m, hm⟩
      rcases h2 with ⟨q, hq⟩
      omega)
  have hdvd1 : (2 : ℤ_[2]) ^ k ∣ (b₀ : ℤ_[2]) ^ 2 * (c₀ : ℤ_[2]) + 5 := by
    have hcast : (((b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5 : ℤ) : ℤ_[2]) =
        (b₀ : ℤ_[2]) ^ 2 * (c₀ : ℤ_[2]) + 5 := by
      push_cast; ring
    rw [← hcast]
    simpa using (PadicInt.pow_p_dvd_int_iff (p := 2) k ((b₀ : ℤ) ^ 2 * (c₀ : ℤ) + 5)).mpr hdvd_Z
  have hdvd2 : (2 : ℤ_[2]) ^ k ∣ ((b₀ + 2 ^ k : ℕ) : ℤ_[2]) ^ 2 * (c₀ : ℤ_[2]) + 5 := by
    have hrew : ((b₀ + 2 ^ k : ℕ) : ℤ_[2]) ^ 2 * (c₀ : ℤ_[2]) + 5 =
        ((b₀ : ℤ_[2]) ^ 2 * (c₀ : ℤ_[2]) + 5) +
          (2 : ℤ_[2]) ^ k * ((2 * (b₀ : ℤ_[2]) + (2 : ℤ_[2]) ^ k) * (c₀ : ℤ_[2])) := by
      push_cast; ring
    rw [hrew]
    exact dvd_add hdvd1 (dvd_mul_right _ _)
  obtain ⟨y₁, hy₁_ball, hy₁_root, _, _⟩ := cubic_newton_hensel_slice hnorm1 k hdvd1
  obtain ⟨y₂, hy₂_ball, hy₂_root, _, _⟩ := cubic_newton_hensel_slice hnorm2 k hdvd2
  rcases lt_of_mem_bivariateTreeVertices hmem with ⟨hb₀_lt, hc₀_lt⟩
  have hb₀_lt_succ : b₀ < 2 ^ (k + 1) :=
    hb₀_lt.trans (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self k))
  have hb₀_add_lt_succ : b₀ + 2 ^ k < 2 ^ (k + 1) := by
    rw [pow_succ']
    omega
  have happr_x1 : (b₀ : ℤ_[2]).appr (k + 1) = b₀ :=
    (PadicInt.appr_eq_iff_norm_sub_le (p := 2) (x := (b₀ : ℤ_[2])) (k := b₀) (n := k + 1)
      hb₀_lt_succ).mpr (by rw [sub_self, norm_zero]; positivity)
  have happr_x2 : ((b₀ + 2 ^ k : ℕ) : ℤ_[2]).appr (k + 1) = b₀ + 2 ^ k :=
    (PadicInt.appr_eq_iff_norm_sub_le (p := 2) (x := ((b₀ + 2 ^ k : ℕ) : ℤ_[2]))
      (k := b₀ + 2 ^ k) (n := k + 1) hb₀_add_lt_succ).mpr (by rw [sub_self, norm_zero]; positivity)
  have happr_y : ∀ y : ℤ_[2], ‖y - (c₀ : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) →
      ∃ j < 2, y.appr (k + 1) = c₀ + 2 ^ k * j := by
    intro y hy_ball
    have hyk : y.appr k = c₀ :=
      (PadicInt.appr_eq_iff_norm_sub_le (p := 2) (x := y) (k := c₀) (n := k) hc₀_lt).mpr hy_ball
    obtain ⟨j, hj_eq⟩ := y.dvd_appr_sub_appr k (k + 1) (Nat.le_succ k)
    have hle : y.appr k ≤ y.appr (k + 1) := y.appr_mono (Nat.le_succ k)
    have hadd : y.appr (k + 1) = c₀ + 2 ^ k * j := by rw [← hyk]; omega
    have hj_lt : j < 2 := by
      by_contra hge
      push Not at hge
      have hbad : 2 ^ (k + 1) ≤ y.appr (k + 1) := calc
        2 ^ (k + 1) = 2 ^ k * 2 := by ring
        _ ≤ 2 ^ k * j := Nat.mul_le_mul_left _ hge
        _ ≤ c₀ + 2 ^ k * j := Nat.le_add_left _ _
        _ = y.appr (k + 1) := hadd.symm
      exact absurd hbad (not_le_of_gt (y.appr_lt (k + 1)))
    exact ⟨j, hj_lt, hadd⟩
  obtain ⟨j₁, hj₁_lt, hj₁_eq⟩ := happr_y y₁ hy₁_ball
  obtain ⟨j₂, hj₂_lt, hj₂_eq⟩ := happr_y y₂ hy₂_ball
  have hbranch1 := ((isBivariateBranchEquivPadicIntZeroSet bivariatePolyCubic 2).symm
    ⟨((b₀ : ℤ_[2]), y₁), hy₁_root⟩).2
  have hbranch2 := ((isBivariateBranchEquivPadicIntZeroSet bivariatePolyCubic 2).symm
    ⟨(((b₀ + 2 ^ k : ℕ) : ℤ_[2]), y₂), hy₂_root⟩).2
  rw [isBivariateBranch_iff] at hbranch1 hbranch2
  have hstep1 := hbranch1.2 (k + 1)
  have hstep2 := hbranch2.2 (k + 1)
  simp only [isBivariateBranchEquivPadicIntZeroSet_symm_apply_coe] at hstep1 hstep2
  have hchild1_eq : ((b₀ : ℤ_[2]).appr (k + 1), y₁.appr (k + 1)) = bivariateChild 2 k b₀ c₀ 0 j₁ :=
    Prod.ext (by rw [happr_x1, bivariateChild_def]; simp)
      (by rw [hj₁_eq, bivariateChild_def])
  have hchild2_eq : (((b₀ + 2 ^ k : ℕ) : ℤ_[2]).appr (k + 1), y₂.appr (k + 1)) =
      bivariateChild 2 k b₀ c₀ 1 j₂ :=
    Prod.ext (by rw [happr_x2, bivariateChild_def]; simp)
      (by rw [hj₂_eq, bivariateChild_def])
  have hmem1 : bivariateChild 2 k b₀ c₀ 0 j₁ ∈ bivariateTreeVertices bivariatePolyCubic 2 (k + 1) :=
    hchild1_eq ▸ hstep1.1
  have hmem2 : bivariateChild 2 k b₀ c₀ 1 j₂ ∈ bivariateTreeVertices bivariatePolyCubic 2 (k + 1) :=
    hchild2_eq ▸ hstep2.1
  have hlab1 : bivariateLabel bivariatePolyCubic 2 (k + 1)
      (bivariateChild 2 k b₀ c₀ 0 j₁).1 (bivariateChild 2 k b₀ c₀ 0 j₁).2 = .nonterminal := by
    rw [bivariateLabel_eq_nonterminal_iff, ← hchild1_eq]
    exact hstep1.2.1
  have hlab2 : bivariateLabel bivariatePolyCubic 2 (k + 1)
      (bivariateChild 2 k b₀ c₀ 1 j₂).1 (bivariateChild 2 k b₀ c₀ 1 j₂).2 = .nonterminal := by
    rw [bivariateLabel_eq_nonterminal_iff, ← hchild2_eq]
    exact hstep2.2.1
  have hne : bivariateChild 2 k b₀ c₀ 0 j₁ ≠ bivariateChild 2 k b₀ c₀ 1 j₂ := by
    intro heq
    have hfst := congrArg Prod.fst heq
    simp only [bivariateChild_def, mul_zero, add_zero, mul_one] at hfst
    have hpow_pos : 0 < 2 ^ k := pow_pos (by decide) k
    omega
  exact ⟨y₁, y₂, j₁, hj₁_lt, j₂, hj₂_lt, hy₁_root, hy₂_root, hchild1_eq, hchild2_eq,
    hmem1, hmem2, hlab1, hlab2, hne⟩

end Papers.arxiv_2203_02197
