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

import Mathlib.Tactic

/-!
# 2-adic Valuation Tree of the General Degree-2 Bivariate Polynomial

This module formalizes Section 5 of arXiv:2203.02197 (`main.tex`),
analyzing the $2$-adic valuation tree of the general degree-2 bivariate integer polynomial
$f(x, y) = a x^2 + b y^2 + c x y + d x + e y + g$ over `MvPolynomial (Fin 2) ℤ` and the
bivariate $p$-adic valuation tree infrastructure from
`PaperLib.NumberTheory.Padics.BivariateValuationTree`.

## Main declarations

- `Papers.arxiv_2203_02197.bivariatePolyGenQuad`,
  `Papers.arxiv_2203_02197.bivariatePolyGenQuad_def`,
  `Papers.arxiv_2203_02197.eval_bivariatePolyGenQuad`: the general degree-2 bivariate integer
  polynomial
  $a X_0^2 + b X_1^2 + c X_0 X_1 + d X_0 + e X_1 + g$ and its evaluation API.
- `Papers.arxiv_2203_02197.bivariateLabel_genQuad_succ_iff`: exact child-level nonterminality
  parity criterion
  at level `k + 1` for any `k ≥ 1`.
- `Papers.arxiv_2203_02197.theorem5_1_genQuad_repaired`: repaired branching dichotomy for any
  nonterminal vertex at
  level `k ≥ 1`, showing `ntCard + termCard = 4` and `ntCard ∈ {0, 2, 4}` with exact
  necessary and sufficient conditions for each count.
- `Papers.arxiv_2203_02197.genQuad_root_split_criterion`,
  `Papers.arxiv_2203_02197.genQuad_level1_all_counts`,
  `Papers.arxiv_2203_02197.genQuad_level2_all_counts`: root-splitting criterion at level `1` and
  concrete witnesses
  realizing every level-1 nonterminal count `0, 1, 2, 3, 4` and every level-2 (`k > 1`)
  nonterminal count `0, 2, 4`.
- `Papers.arxiv_2203_02197.table51GenQuadExpectedLabel`,
  `Papers.arxiv_2203_02197.table51GenQuadExpectedLabel_def`,
  `Papers.arxiv_2203_02197.table51GenQuadExpectedLabel_true`,
  `Papers.arxiv_2203_02197.table5_1_corrected`,
  `Papers.arxiv_2203_02197.table5_1_corrected_alpha_even`,
  `Papers.arxiv_2203_02197.table5_1_corrected_alpha_odd`,
  `Papers.arxiv_2203_02197.table5_1_rows_00`, `Papers.arxiv_2203_02197.table5_1_rows_10`,
  `Papers.arxiv_2203_02197.table5_1_rows_01`,
  `Papers.arxiv_2203_02197.table5_1_rows_11`: corrected 25-row Table 5.1 classification for both
  even and odd
  $\alpha = f(b_0, c_0) / 2^k$, and explicit row-by-row verification.

## Source correspondence

- `main.tex` (Section 5):
  - General polynomial `f(x, y) = ax^2 + by^2 + cxy + dx + ey + g`:
    `Papers.arxiv_2203_02197.bivariatePolyGenQuad`.
  - Parity congruence $\alpha + i_k (c j_0 + d) + j_k (c i_0 + e) \equiv 0 \pmod{2}$:
    `Papers.arxiv_2203_02197.bivariateLabel_genQuad_succ_iff`.
  - Theorem 5.1 (repaired): `Papers.arxiv_2203_02197.theorem5_1_genQuad_repaired`,
    `Papers.arxiv_2203_02197.genQuad_root_split_criterion`,
    `Papers.arxiv_2203_02197.genQuad_level1_all_counts`,
    `Papers.arxiv_2203_02197.genQuad_level2_all_counts`.
  - Table 5.1 and its $\alpha \equiv 1 \pmod 2$ dual:
    `Papers.arxiv_2203_02197.table51GenQuadExpectedLabel`,
    `Papers.arxiv_2203_02197.table51GenQuadExpectedLabel_true`,
    `Papers.arxiv_2203_02197.table5_1_corrected`,
    `Papers.arxiv_2203_02197.table5_1_corrected_alpha_even`,
    `Papers.arxiv_2203_02197.table5_1_corrected_alpha_odd`,
    `Papers.arxiv_2203_02197.table5_1_rows_00`,
    `Papers.arxiv_2203_02197.table5_1_rows_10`, `Papers.arxiv_2203_02197.table5_1_rows_01`,
    `Papers.arxiv_2203_02197.table5_1_rows_11`.

## Formalization Notes

1. **Theorem 5.1 (missing 0-child case and level offset)**: The source theorem states that a
   nonterminal vertex at level $k > 1$ splits into either $2$ or $4$ nonterminal children, omitting
   the $0$-nonterminal-child case (`ntCard = 0`). Zero nonterminal children occurs whenever
   $c j_0 + d$ and $c i_0 + e$ are both even and $\alpha = f(b_0, c_0) / 2^k$ is odd (matching the
   source paper's own parity-flip rule for $\alpha \equiv 1 \pmod 2$ applied to rows 1, 7, 13, 24
   of Table 5.1). Moreover, the `{0, 2, 4}` dichotomy holds already for all $k \ge 1$ (including
   $k = 1$ splitting into level-$2$ children), while arbitrary counts `{0, 1, 2, 3, 4}` occur at
   the root $k = 0$ splitting into level-$1$ vertices (`genQuad_root_split_criterion`).
2. **Table 5.1, rows 10–11**: For $(i_k, j_k) = (0, 1)$ with $c$ odd and $e$ even, the parity
   condition $\alpha + (c i_0 + e) \equiv \alpha + i_0 \pmod 2$ depends on $i_0$ rather than
   $j_0$. When $\alpha$ is even, $(i_0, j_0) \in \{(0, 0), (0, 1)\}$ yields `*` (`.nonterminal`)
   and $(i_0, j_0) \in \{(1, 0), (1, 1)\}$ yields $k$ (`.terminal k`), whereas rows 10–11 of the
   source table swap `(0, 1)` and `(1, 0)`.
3. **Minor typographic omissions**: Section 5 omits $e$ in the coefficient list and $+ g$ in the
   displayed proof formula for $f(x, y)$; this formalization uses the full six-parameter polynomial
   $a x^2 + b y^2 + c x y + d x + e y + g$ throughout.
-/

public section

namespace Papers.arxiv_2203_02197

open Padic

open MvPolynomial

/-- The general degree-2 bivariate integer polynomial
`a * X 0 ^ 2 + b * X 1 ^ 2 + c * X 0 * X 1 + d * X 0 + e * X 1 + g`. -/
noncomputable def bivariatePolyGenQuad (a b c d e g : ℤ) : MvPolynomial (Fin 2) ℤ :=
  C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 0 * X 1 + C d * X 0 + C e * X 1 + C g

theorem bivariatePolyGenQuad_def (a b c d e g : ℤ) :
    bivariatePolyGenQuad a b c d e g =
      C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 0 * X 1 + C d * X 0 + C e * X 1 + C g := by
  rfl

@[simp, grind =] theorem eval_bivariatePolyGenQuad (a b c d e g : ℤ) (v : Fin 2 → ℤ) :
    (bivariatePolyGenQuad a b c d e g).eval v =
      a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 0 * v 1 + d * v 0 + e * v 1 + g := by
  simp [bivariatePolyGenQuad_def]

/-! ### Child-level parity criterion -/

private lemma genQuad_eval_child_eq (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (b₀ c₀ i_k j_k : ℕ)
    (hdvd : (2 : ℤ) ^ k ∣ (bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)]) :
    let f := bivariatePolyGenQuad a b c d e g
    let q := f.eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ k
    f.eval ![((b₀ + 2 ^ k * i_k : ℕ) : ℤ), ((c₀ + 2 ^ k * j_k : ℕ) : ℤ)] =
      (2 : ℤ) ^ k * (q + (i_k : ℤ) * (c * ((c₀ % 2 : ℕ) : ℤ) + d) +
        (j_k : ℤ) * (c * ((b₀ % 2 : ℕ) : ℤ) + e)) +
      (2 : ℤ) ^ (k + 1) * (a * (2 : ℤ) ^ (k - 1) * (i_k : ℤ) ^ 2 +
        b * (2 : ℤ) ^ (k - 1) * (j_k : ℤ) ^ 2 +
        c * (2 : ℤ) ^ (k - 1) * (i_k : ℤ) * (j_k : ℤ) +
        a * (b₀ : ℤ) * (i_k : ℤ) + b * (c₀ : ℤ) * (j_k : ℤ) +
        c * (i_k : ℤ) * ((c₀ / 2 : ℕ) : ℤ) + c * (j_k : ℤ) * ((b₀ / 2 : ℕ) : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hq_mul : (2 : ℤ) ^ (m + 1) *
      ((bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ (m + 1)) =
      (bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] :=
    Int.mul_ediv_cancel' hdvd
  have hb₀ : (b₀ : ℤ) = 2 * ((b₀ / 2 : ℕ) : ℤ) + ((b₀ % 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod b₀ 2).symm
  have hc₀ : (c₀ : ℤ) = 2 * ((c₀ / 2 : ℕ) : ℤ) + ((c₀ % 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod c₀ 2).symm
  have hpow : ((2 : ℤ) ^ (m + 1)) ^ 2 = (2 : ℤ) ^ (m + 1 + 1) * (2 : ℤ) ^ m := by ring
  simp only [eval_bivariatePolyGenQuad, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hq_mul ⊢
  linear_combination -hq_mul +
    (a * (i_k : ℤ) ^ 2 + b * (j_k : ℤ) ^ 2 + c * (i_k : ℤ) * (j_k : ℤ)) * hpow +
    ((2 : ℤ) ^ (m + 1) * c * (j_k : ℤ)) * hb₀ +
    ((2 : ℤ) ^ (m + 1) * c * (i_k : ℤ)) * hc₀

/-- Child-level nonterminality parity criterion for the general degree-2 polynomial: for any
`a b c d e g : ℤ`, `k ≥ 1`, and `b₀ c₀ : ℕ` with `(2 : ℤ) ^ k ∣ f(b₀, c₀)`, the `(i_k, j_k)`-th
child `(b₀ + 2 ^ k * i_k, c₀ + 2 ^ k * j_k)` is nonterminal at level `k + 1` if and only if
`2 ∣ q + i_k * (c * (c₀ % 2) + d) + j_k * (c * (b₀ % 2) + e)`, where `q = f(b₀, c₀) / 2 ^ k`. -/
theorem bivariateLabel_genQuad_succ_iff (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (b₀ c₀ i_k j_k : ℕ)
    (hdvd : (2 : ℤ) ^ k ∣ (bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)]) :
    bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 (k + 1)
        (b₀ + 2 ^ k * i_k) (c₀ + 2 ^ k * j_k) = .nonterminal ↔
      (2 : ℤ) ∣ (bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ k +
        (i_k : ℤ) * (c * ((c₀ % 2 : ℕ) : ℤ) + d) +
        (j_k : ℤ) * (c * ((b₀ % 2 : ℕ) : ℤ) + e) := by
  rw [bivariateLabel_eq_nonterminal_iff]
  norm_num only
  rw [genQuad_eval_child_eq a b c d e g hk b₀ c₀ i_k j_k hdvd]
  rw [Int.dvd_add_left (dvd_mul_right _ _)]
  rw [show (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * 2 by ring]
  exact Int.mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))

/-! ### Repaired Theorem 5.1 and root-splitting witnesses -/

private lemma parity_filter_card_cases (q₀ A₀ B₀ : ℤ)
    (hq : q₀ = 0 ∨ q₀ = 1) (hA : A₀ = 0 ∨ A₀ = 1) (hB : B₀ = 0 ∨ B₀ = 1) :
    let S := (Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
      (q₀ + (ij.1 : ℤ) * A₀ + (ij.2 : ℤ) * B₀) % 2 = 0
    (S.card = 0 ∨ S.card = 2 ∨ S.card = 4) ∧
      (S.card = 2 ↔ ¬ (A₀ = 0 ∧ B₀ = 0)) ∧
      (S.card = 4 ↔ A₀ = 0 ∧ B₀ = 0 ∧ q₀ = 0) ∧
      (S.card = 0 ↔ A₀ = 0 ∧ B₀ = 0 ∧ q₀ ≠ 0) := by
  rcases hq with rfl | rfl <;> rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> decide

private lemma dvd_two_linear_iff_mod (q A B : ℤ) (i j : ℕ) :
    ((2 : ℤ) ∣ q + (i : ℤ) * A + (j : ℤ) * B) ↔
      (q % 2 + (i : ℤ) * (A % 2) + (j : ℤ) * (B % 2)) % 2 = 0 := by
  rw [Int.dvd_iff_emod_eq_zero]
  have hq : 2 * (q / 2) + q % 2 = q := Int.mul_ediv_add_emod q 2
  have hA : 2 * (A / 2) + A % 2 = A := Int.mul_ediv_add_emod A 2
  have hB : 2 * (B / 2) + B % 2 = B := Int.mul_ediv_add_emod B 2
  have heq : q + (i : ℤ) * A + (j : ℤ) * B =
      (q % 2 + (i : ℤ) * (A % 2) + (j : ℤ) * (B % 2)) +
      2 * (q / 2 + (i : ℤ) * (A / 2) + (j : ℤ) * (B / 2)) := by
    linear_combination -hq - (i : ℤ) * hA - (j : ℤ) * hB
  rw [heq, Int.add_mul_emod_self_left]

/-- Repaired Theorem 5.1 for the general degree-2 bivariate polynomial: for any `k ≥ 1`
(generalizing `k > 1`) and any nonterminal level-`k` vertex `(b₀, c₀)`, its four children at
level `k + 1` satisfy `ntCard + termCard = 4` and `ntCard ∈ {0, 2, 4}`, with exact necessary and
sufficient characterizations of `ntCard = 2`, `ntCard = 4`, and `ntCard = 0`. -/
theorem theorem5_1_genQuad_repaired (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k) (b₀ c₀ : ℕ)
    (hmem : (b₀, c₀) ∈ bivariateTreeVertices (bivariatePolyGenQuad a b c d e g) 2 k)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 k b₀ c₀ = .nonterminal) :
    let f := bivariatePolyGenQuad a b c d e g
    let q := f.eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ k
    let A := c * ((c₀ % 2 : ℕ) : ℤ) + d
    let B := c * ((b₀ % 2 : ℕ) : ℤ) + e
    let ntCard :=
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
        bivariateLabel f 2 (k + 1) (b₀ + 2 ^ k * ij.1) (c₀ + 2 ^ k * ij.2) = .nonterminal).card
    let termCard :=
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
        bivariateLabel f 2 (k + 1) (b₀ + 2 ^ k * ij.1) (c₀ + 2 ^ k * ij.2) = .terminal k).card
    (∀ ij ∈ Finset.range 2 ×ˢ Finset.range 2,
      (b₀ + 2 ^ k * ij.1, c₀ + 2 ^ k * ij.2) ∈ bivariateTreeVertices f 2 (k + 1)) ∧
      ntCard + termCard = 4 ∧
      (ntCard = 0 ∨ ntCard = 2 ∨ ntCard = 4) ∧
      (ntCard = 2 ↔ ¬ ((2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B)) ∧
      (ntCard = 4 ↔ (2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B ∧ (2 : ℤ) ∣ q) ∧
      (ntCard = 0 ↔ (2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B ∧ ¬ ((2 : ℤ) ∣ q)) := by
  classical
  intro f q A B ntCard termCard
  have hdvd : (2 : ℤ) ^ k ∣ f.eval ![(b₀ : ℤ), (c₀ : ℤ)] := by
    simpa only [bivariateLabel_eq_nonterminal_iff, Nat.cast_ofNat] using hnt
  have hchildren : ∀ ij ∈ Finset.range 2 ×ˢ Finset.range 2,
      (b₀ + 2 ^ k * ij.1, c₀ + 2 ^ k * ij.2) ∈ bivariateTreeVertices f 2 (k + 1) := by
    intro ij hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    simpa only [bivariateChild_def] using mem_bivariateTreeVertices_succ_of_bivariateChild hmem
      (by simpa only [Nat.cast_ofNat] using hdvd) hij.1 hij.2
  have hsum : ntCard + termCard = 4 := by
    have hterm_eq :
        ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
          bivariateLabel f 2 (k + 1) (b₀ + 2 ^ k * ij.1) (c₀ + 2 ^ k * ij.2) = .terminal k) =
        ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
          ¬ (bivariateLabel f 2 (k + 1) (b₀ + 2 ^ k * ij.1) (c₀ + 2 ^ k * ij.2) =
            .nonterminal)) := by
      ext ij
      simp [bivariateLabel_eq_terminal_iff, bivariateLabel_eq_nonterminal_iff]
    dsimp only [ntCard, termCard]
    rw [hterm_eq, Finset.card_filter_add_card_filter_not]
    decide
  have hnt_eq : ntCard =
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij : ℕ × ℕ ↦
        (q % 2 + (ij.1 : ℤ) * (A % 2) + (ij.2 : ℤ) * (B % 2)) % 2 = 0).card := by
    dsimp only [ntCard]
    congr 1
    ext ij
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [bivariateLabel_genQuad_succ_iff a b c d e g hk b₀ c₀ ij.1 ij.2 hdvd]
    exact dvd_two_linear_iff_mod q A B ij.1 ij.2
  have hcases := parity_filter_card_cases (q % 2) (A % 2) (B % 2)
    (Int.emod_two_eq_zero_or_one q) (Int.emod_two_eq_zero_or_one A)
    (Int.emod_two_eq_zero_or_one B)
  dsimp only at hcases
  rw [← hnt_eq] at hcases
  simp only [ne_eq, ← Int.dvd_iff_emod_eq_zero] at hcases
  exact ⟨hchildren, hsum, hcases⟩

/-- Root-splitting criterion (`k = 0` splitting into level-1 children): the four level-1 children
`(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)` of the root `(0, 0)` of `bivariatePolyGenQuad a b c d e g`
are nonterminal if and only if `g`, `a + d + g`, `b + e + g`, and `a + b + c + d + e + g` are
even, respectively. -/
theorem genQuad_root_split_criterion (a b c d e g : ℤ) :
    let f := bivariatePolyGenQuad a b c d e g
    (bivariateLabel f 2 1 0 0 = .nonterminal ↔ (2 : ℤ) ∣ g) ∧
      (bivariateLabel f 2 1 1 0 = .nonterminal ↔ (2 : ℤ) ∣ a + d + g) ∧
      (bivariateLabel f 2 1 0 1 = .nonterminal ↔ (2 : ℤ) ∣ b + e + g) ∧
      (bivariateLabel f 2 1 1 1 = .nonterminal ↔ (2 : ℤ) ∣ a + b + c + d + e + g) := by
  simp only [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyGenQuad, pow_one,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show a * 0 ^ 2 + b * 0 ^ 2 + c * 0 * 0 + d * 0 + e * 0 + g = g by ring,
    show a * 1 ^ 2 + b * 0 ^ 2 + c * 1 * 0 + d * 1 + e * 0 + g = a + d + g by ring,
    show a * 0 ^ 2 + b * 1 ^ 2 + c * 0 * 1 + d * 0 + e * 1 + g = b + e + g by ring,
    show a * 1 ^ 2 + b * 1 ^ 2 + c * 1 * 1 + d * 1 + e * 1 + g =
      a + b + c + d + e + g by ring]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

private lemma level1_card_eq_of_parities (a b c d e g : ℤ)
    (h00 : (bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 1 0 0 = .nonterminal) ↔
      (2 : ℤ) ∣ g)
    (h10 : (bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 1 1 0 = .nonterminal) ↔
      (2 : ℤ) ∣ a + d + g)
    (h01 : (bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 1 0 1 = .nonterminal) ↔
      (2 : ℤ) ∣ b + e + g)
    (h11 : (bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 1 1 1 = .nonterminal) ↔
      (2 : ℤ) ∣ a + b + c + d + e + g) :
    let f := bivariatePolyGenQuad a b c d e g
    ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
      bivariateLabel f 2 1 ij.1 ij.2 = .nonterminal).card =
      (if (2 : ℤ) ∣ g then 1 else 0) + (if (2 : ℤ) ∣ a + d + g then 1 else 0) +
        (if (2 : ℤ) ∣ b + e + g then 1 else 0) +
        (if (2 : ℤ) ∣ a + b + c + d + e + g then 1 else 0) := by
  classical
  dsimp only
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [h00, h10, h01, h11]
  ring

/-- Every level-1 nonterminal count `0, 1, 2, 3, 4` is achieved by an explicit general degree-2
bivariate integer polynomial. -/
theorem genQuad_level1_all_counts :
    ∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ∃ a b c d e g : ℤ,
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
        bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 1 ij.1 ij.2 = .nonterminal).card =
          n := by
  intro n hn
  have witness : ∀ a b c d e g : ℤ,
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
        bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 1 ij.1 ij.2 = .nonterminal).card =
        (if (2 : ℤ) ∣ g then 1 else 0) + (if (2 : ℤ) ∣ a + d + g then 1 else 0) +
          (if (2 : ℤ) ∣ b + e + g then 1 else 0) +
          (if (2 : ℤ) ∣ a + b + c + d + e + g then 1 else 0) := by
    intro a b c d e g
    rcases genQuad_root_split_criterion a b c d e g with ⟨h00, h10, h01, h11⟩
    exact level1_card_eq_of_parities a b c d e g h00 h10 h01 h11
  fin_cases hn
  · exact ⟨0, 0, 0, 0, 0, 1, by rw [witness]; decide⟩
  · exact ⟨1, 1, 1, 0, 0, 0, by rw [witness]; decide⟩
  · exact ⟨0, 1, 0, 0, 0, 0, by rw [witness]; decide⟩
  · exact ⟨0, 0, 1, 0, 0, 0, by rw [witness]; decide⟩
  · exact ⟨1, 1, 0, 1, 1, 2, by rw [witness]; decide⟩

private lemma level2_zero_witness_count (a b c d e g : ℤ)
    (hmem : (0, 0) ∈ bivariateTreeVertices (bivariatePolyGenQuad a b c d e g) 2 2)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 2 0 0 = .nonterminal)
    (hA : (2 : ℤ) ∣ d) (hB : (2 : ℤ) ∣ e)
    (hq : ¬ ((2 : ℤ) ∣ (bivariatePolyGenQuad a b c d e g).eval ![0, 0] / 4)) :
    ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
      bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 3 (0 + 2 ^ 2 * ij.1)
        (0 + 2 ^ 2 * ij.2) = .nonterminal).card = 0 := by
  have hthm := theorem5_1_genQuad_repaired a b c d e g (by decide : 1 ≤ 2) 0 0 hmem hnt
  exact hthm.2.2.2.2.2.mpr ⟨by simpa using hA, by simpa using hB, by simpa using hq⟩

private lemma level2_two_witness_count (a b c d e g : ℤ)
    (hmem : (0, 0) ∈ bivariateTreeVertices (bivariatePolyGenQuad a b c d e g) 2 2)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 2 0 0 = .nonterminal)
    (hodd : ¬ ((2 : ℤ) ∣ d ∧ (2 : ℤ) ∣ e)) :
    ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
      bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 3 (0 + 2 ^ 2 * ij.1)
        (0 + 2 ^ 2 * ij.2) = .nonterminal).card = 2 := by
  have hthm := theorem5_1_genQuad_repaired a b c d e g (by decide : 1 ≤ 2) 0 0 hmem hnt
  exact hthm.2.2.2.1.mpr (by simpa using hodd)

private lemma level2_four_witness_count (a b c d e g : ℤ)
    (hmem : (0, 0) ∈ bivariateTreeVertices (bivariatePolyGenQuad a b c d e g) 2 2)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 2 0 0 = .nonterminal)
    (hA : (2 : ℤ) ∣ d) (hB : (2 : ℤ) ∣ e)
    (hq : (2 : ℤ) ∣ (bivariatePolyGenQuad a b c d e g).eval ![0, 0] / 4) :
    ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
      bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 3 (0 + 2 ^ 2 * ij.1)
        (0 + 2 ^ 2 * ij.2) = .nonterminal).card = 4 := by
  have hthm := theorem5_1_genQuad_repaired a b c d e g (by decide : 1 ≤ 2) 0 0 hmem hnt
  exact hthm.2.2.2.2.1.mpr ⟨by simpa using hA, by simpa using hB, by simpa using hq⟩

/-- All three level-2 (`k > 1`) nonterminal child counts `0, 2, 4` are realized by explicit
general degree-2 bivariate integer polynomials. -/
theorem genQuad_level2_all_counts :
    ∀ n ∈ ({0, 2, 4} : Finset ℕ), ∃ a b c d e g : ℤ, ∃ b₀ c₀ : ℕ,
      (b₀, c₀) ∈ bivariateTreeVertices (bivariatePolyGenQuad a b c d e g) 2 2 ∧
      bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 2 b₀ c₀ = .nonterminal ∧
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
        bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 3
          (b₀ + 2 ^ 2 * ij.1) (c₀ + 2 ^ 2 * ij.2) = .nonterminal).card = n := by
  have hmem00 : ∀ a b c d e g : ℤ, (4 : ℤ) ∣ g →
      (0, 0) ∈ bivariateTreeVertices (bivariatePolyGenQuad a b c d e g) 2 2 ∧
      bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 2 0 0 = .nonterminal := by
    intro a b c d e g hg
    refine ⟨(mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mpr
      ⟨by decide, by decide, ?_⟩, ?_⟩
    · simp only [eval_bivariatePolyGenQuad, pow_one, Nat.cast_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, zero_add, Nat.cast_ofNat]
      exact dvd_trans (by decide : (2 : ℤ) ∣ 4) hg
    · simp [bivariateLabel_eq_nonterminal_iff, hg]
  intro n hn
  fin_cases hn
  · obtain ⟨hm, hl⟩ := hmem00 1 1 0 0 0 4 (by decide)
    refine ⟨1, 1, 0, 0, 0, 4, 0, 0, hm, hl,
      level2_zero_witness_count 1 1 0 0 0 4 hm hl (by decide) (by decide) ?_⟩
    simp [eval_bivariatePolyGenQuad]
  · obtain ⟨hm, hl⟩ := hmem00 1 1 0 1 0 0 (by decide)
    exact ⟨1, 1, 0, 1, 0, 0, 0, 0, hm, hl,
      level2_two_witness_count 1 1 0 1 0 0 hm hl (by decide)⟩
  · obtain ⟨hm, hl⟩ := hmem00 1 1 0 0 0 0 (by decide)
    refine ⟨1, 1, 0, 0, 0, 0, 0, 0, hm, hl,
      level2_four_witness_count 1 1 0 0 0 0 hm hl (by decide) (by decide) ?_⟩
    simp [eval_bivariatePolyGenQuad]

/-! ### Corrected Table 5.1 -/

/-- Corrected Table 5.1 label lookup for the `(ik, jk)`-th child at level `k + 1` of a
nonterminal level-`k` vertex `(b₀, c₀)` with base-2 least-significant bits `(i0, j0)`, polynomial
coefficients `c, d, e`, and parity flag `alphaOdd` for `α = f(b₀, c₀) / 2 ^ k`. Rows 10–11
(for `(ik, jk) = (0, 1)`, `c` odd, `e` even) are corrected to depend on `i0` rather than `j0`. -/
def table51GenQuadExpectedLabel (ik jk : ℕ) (c d e i0 j0 : ℤ) (k : ℕ)
    (alphaOdd : Bool) : BivariateLabel :=
  let evenLabel : BivariateLabel :=
    if ik = 0 ∧ jk = 0 then .nonterminal
    else if ik = 1 ∧ jk = 0 then
      if c % 2 = 0 then
        if d % 2 = 0 then .nonterminal else .terminal k
      else if d % 2 = 0 then
        if j0 % 2 = 0 then .nonterminal else .terminal k
      else if j0 % 2 = 0 then .terminal k else .nonterminal
    else if ik = 0 ∧ jk = 1 then
      if c % 2 = 0 then
        if e % 2 = 0 then .nonterminal else .terminal k
      else if e % 2 = 0 then
        if i0 % 2 = 0 then .nonterminal else .terminal k
      else if i0 % 2 = 0 then .terminal k else .nonterminal
    else if ik = 1 ∧ jk = 1 then
      if c % 2 = 0 then
        if d % 2 = 0 then
          if e % 2 = 0 then .nonterminal else .terminal k
        else if e % 2 = 0 then .terminal k else .nonterminal
      else if d % 2 = 0 then
        if e % 2 = 0 then
          if (i0 % 2 = 0) ↔ (j0 % 2 = 0) then .nonterminal else .terminal k
        else if (i0 % 2 = 0) ↔ (j0 % 2 = 0) then .terminal k else .nonterminal
      else if e % 2 = 0 then
        if (i0 % 2 = 0) ↔ (j0 % 2 = 0) then .terminal k else .nonterminal
      else if (i0 % 2 = 0) ↔ (j0 % 2 = 0) then .nonterminal else .terminal k
    else .terminal k
  if alphaOdd then
    if evenLabel = .nonterminal then .terminal k else .nonterminal
  else evenLabel

theorem table51GenQuadExpectedLabel_def (ik jk : ℕ) (c d e i0 j0 : ℤ) (k : ℕ)
    (alphaOdd : Bool) :
    table51GenQuadExpectedLabel ik jk c d e i0 j0 k alphaOdd =
      let evenLabel : BivariateLabel :=
        if ik = 0 ∧ jk = 0 then .nonterminal
        else if ik = 1 ∧ jk = 0 then
          if c % 2 = 0 then
            if d % 2 = 0 then .nonterminal else .terminal k
          else if d % 2 = 0 then
            if j0 % 2 = 0 then .nonterminal else .terminal k
          else if j0 % 2 = 0 then .terminal k else .nonterminal
        else if ik = 0 ∧ jk = 1 then
          if c % 2 = 0 then
            if e % 2 = 0 then .nonterminal else .terminal k
          else if e % 2 = 0 then
            if i0 % 2 = 0 then .nonterminal else .terminal k
          else if i0 % 2 = 0 then .terminal k else .nonterminal
        else if ik = 1 ∧ jk = 1 then
          if c % 2 = 0 then
            if d % 2 = 0 then
              if e % 2 = 0 then .nonterminal else .terminal k
            else if e % 2 = 0 then .terminal k else .nonterminal
          else if d % 2 = 0 then
            if e % 2 = 0 then
              if (i0 % 2 = 0) ↔ (j0 % 2 = 0) then .nonterminal else .terminal k
            else if (i0 % 2 = 0) ↔ (j0 % 2 = 0) then .terminal k else .nonterminal
          else if e % 2 = 0 then
            if (i0 % 2 = 0) ↔ (j0 % 2 = 0) then .terminal k else .nonterminal
          else if (i0 % 2 = 0) ↔ (j0 % 2 = 0) then .nonterminal else .terminal k
        else .terminal k
      if alphaOdd then
        if evenLabel = .nonterminal then .terminal k else .nonterminal
      else evenLabel := by
  rfl

/-- For `α` odd (`alphaOdd = true`), Table 5.1 is obtained from the even-`α` table (`false`) by
exchanging `.nonterminal` and `.terminal k`. -/
theorem table51GenQuadExpectedLabel_true (ik jk : ℕ) (c d e i0 j0 : ℤ) (k : ℕ) :
    table51GenQuadExpectedLabel ik jk c d e i0 j0 k true =
      if table51GenQuadExpectedLabel ik jk c d e i0 j0 k false = .nonterminal then
        .terminal k
      else .nonterminal := by
  simp [table51GenQuadExpectedLabel_def]

private lemma table51_cases_00 (c d e : ℤ) (i0 j0 k : ℕ) (alphaOdd : Bool) :
    (table51GenQuadExpectedLabel 0 0 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .nonterminal ↔
      (if alphaOdd then (1 : ℤ) else 0) % 2 = 0) ∧
      (table51GenQuadExpectedLabel 0 0 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .nonterminal ∨
        table51GenQuadExpectedLabel 0 0 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .terminal k) := by
  cases alphaOdd <;> simp [table51GenQuadExpectedLabel_def]

private lemma table51_cases_10 (c d e : ℤ) (i0 j0 : ℕ) (hj0 : j0 < 2) (k : ℕ)
    (alphaOdd : Bool) :
    (table51GenQuadExpectedLabel 1 0 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .nonterminal ↔
      ((if alphaOdd then (1 : ℤ) else 0) + (c * (j0 : ℤ) + d)) % 2 = 0) ∧
      (table51GenQuadExpectedLabel 1 0 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .nonterminal ∨
        table51GenQuadExpectedLabel 1 0 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .terminal k) := by
  have hj0' : j0 = 0 ∨ j0 = 1 := by omega
  rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
    rcases Int.emod_two_eq_zero_or_one d with hd | hd <;>
    rcases hj0' with rfl | rfl <;>
    cases alphaOdd <;>
    simp [table51GenQuadExpectedLabel_def, hc, hd] <;>
    omega

private lemma table51_cases_01 (c d e : ℤ) (i0 j0 : ℕ) (hi0 : i0 < 2) (k : ℕ)
    (alphaOdd : Bool) :
    (table51GenQuadExpectedLabel 0 1 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .nonterminal ↔
      ((if alphaOdd then (1 : ℤ) else 0) + (c * (i0 : ℤ) + e)) % 2 = 0) ∧
      (table51GenQuadExpectedLabel 0 1 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .nonterminal ∨
        table51GenQuadExpectedLabel 0 1 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .terminal k) := by
  have hi0' : i0 = 0 ∨ i0 = 1 := by omega
  rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
    rcases Int.emod_two_eq_zero_or_one e with he | he <;>
    rcases hi0' with rfl | rfl <;>
    cases alphaOdd <;>
    simp [table51GenQuadExpectedLabel_def, hc, he] <;>
    omega

private lemma table51_cases_11 (c d e : ℤ) (i0 j0 : ℕ) (hi0 : i0 < 2) (hj0 : j0 < 2)
    (k : ℕ) (alphaOdd : Bool) :
    (table51GenQuadExpectedLabel 1 1 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .nonterminal ↔
      ((if alphaOdd then (1 : ℤ) else 0) +
        (c * (j0 : ℤ) + d) + (c * (i0 : ℤ) + e)) % 2 = 0) ∧
      (table51GenQuadExpectedLabel 1 1 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .nonterminal ∨
        table51GenQuadExpectedLabel 1 1 c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .terminal k) := by
  have hi0' : i0 = 0 ∨ i0 = 1 := by omega
  have hj0' : j0 = 0 ∨ j0 = 1 := by omega
  rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
    rcases Int.emod_two_eq_zero_or_one d with hd | hd <;>
    rcases Int.emod_two_eq_zero_or_one e with he | he <;>
    rcases hi0' with rfl | rfl <;>
    rcases hj0' with rfl | rfl <;>
    cases alphaOdd <;>
    simp [table51GenQuadExpectedLabel_def, hc, hd, he] <;>
    omega

private lemma table51_eq_iff_and_dichotomy {ik jk : ℕ} (hik : ik < 2) (hjk : jk < 2)
    (c d e : ℤ) (i0 j0 : ℕ) (hi0 : i0 < 2) (hj0 : j0 < 2) (k : ℕ) (alphaOdd : Bool) :
    (table51GenQuadExpectedLabel ik jk c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .nonterminal ↔
      ((if alphaOdd then (1 : ℤ) else 0) + (ik : ℤ) * (c * (j0 : ℤ) + d) +
        (jk : ℤ) * (c * (i0 : ℤ) + e)) % 2 = 0) ∧
      (table51GenQuadExpectedLabel ik jk c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .nonterminal ∨
        table51GenQuadExpectedLabel ik jk c d e (i0 : ℤ) (j0 : ℤ) k alphaOdd = .terminal k) := by
  have hik' : ik = 0 ∨ ik = 1 := by omega
  have hjk' : jk = 0 ∨ jk = 1 := by omega
  rcases hik' with rfl | rfl <;> rcases hjk' with rfl | rfl
  · simpa using table51_cases_00 c d e i0 j0 k alphaOdd
  · simpa using table51_cases_01 c d e i0 j0 hi0 k alphaOdd
  · simpa using table51_cases_10 c d e i0 j0 hj0 k alphaOdd
  · simpa using table51_cases_11 c d e i0 j0 hi0 hj0 k alphaOdd

private lemma bivariateLabel_eq_table51_of_alphaOdd (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (b₀ c₀ ik jk : ℕ) (hik : ik < 2) (hjk : jk < 2)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 k b₀ c₀ = .nonterminal)
    (alphaOdd : Bool)
    (halpha : (bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ k % 2 =
      if alphaOdd then 1 else 0) :
    bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 (k + 1)
        (b₀ + 2 ^ k * ik) (c₀ + 2 ^ k * jk) =
      table51GenQuadExpectedLabel ik jk c d e ((b₀ % 2 : ℕ) : ℤ) ((c₀ % 2 : ℕ) : ℤ) k
        alphaOdd := by
  set f := bivariatePolyGenQuad a b c d e g
  have hdvd : (2 : ℤ) ^ k ∣ f.eval ![(b₀ : ℤ), (c₀ : ℤ)] := by
    simpa only [bivariateLabel_eq_nonterminal_iff, Nat.cast_ofNat] using hnt
  have htab := table51_eq_iff_and_dichotomy hik hjk c d e (b₀ % 2) (c₀ % 2)
    (Nat.mod_lt b₀ (by decide)) (Nat.mod_lt c₀ (by decide)) k alphaOdd
  have hnt_iff : bivariateLabel f 2 (k + 1) (b₀ + 2 ^ k * ik) (c₀ + 2 ^ k * jk) = .nonterminal ↔
      table51GenQuadExpectedLabel ik jk c d e ((b₀ % 2 : ℕ) : ℤ) ((c₀ % 2 : ℕ) : ℤ) k
        alphaOdd = .nonterminal := by
    rw [bivariateLabel_genQuad_succ_iff a b c d e g hk b₀ c₀ ik jk hdvd, Int.dvd_iff_emod_eq_zero,
      htab.1]
    set q := f.eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ k
    set A := c * ((c₀ % 2 : ℕ) : ℤ) + d
    set B := c * ((b₀ % 2 : ℕ) : ℤ) + e
    have hq_mod : q % 2 = if alphaOdd then 1 else 0 := halpha
    have hq_eq : 2 * (q / 2) + (if alphaOdd then 1 else 0) = q := by
      rw [← hq_mod]
      exact Int.mul_ediv_add_emod q 2
    have heq : q + (ik : ℤ) * A + (jk : ℤ) * B =
        ((if alphaOdd then (1 : ℤ) else 0) + (ik : ℤ) * A + (jk : ℤ) * B) + 2 * (q / 2) := by
      linear_combination -hq_eq
    rw [heq, Int.add_mul_emod_self_left]
  rcases htab.2 with htab_nt | htab_term
  · rw [htab_nt]
    exact hnt_iff.mpr htab_nt
  · rw [htab_term]
    have hnot_nt : bivariateLabel f 2 (k + 1) (b₀ + 2 ^ k * ik) (c₀ + 2 ^ k * jk) ≠
        .nonterminal := by
      intro hcontra
      have hbad := hnt_iff.mp hcontra
      rw [htab_term] at hbad
      cases hbad
    rw [bivariateLabel_eq_terminal_iff]
    refine ⟨?_, by omega⟩
    simpa [bivariateLabel_eq_nonterminal_iff] using hnot_nt

/-- Corrected Table 5.1 classification for all `a b c d e g : ℤ`, `k ≥ 1`, nonterminal
level-`k` vertex `(b₀, c₀)`, and child offsets `ik, jk < 2`. -/
theorem table5_1_corrected (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (b₀ c₀ ik jk : ℕ) (hik : ik < 2) (hjk : jk < 2)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 k b₀ c₀ = .nonterminal) :
    bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 (k + 1)
        (b₀ + 2 ^ k * ik) (c₀ + 2 ^ k * jk) =
      table51GenQuadExpectedLabel ik jk c d e ((b₀ % 2 : ℕ) : ℤ) ((c₀ % 2 : ℕ) : ℤ) k
        (decide ((bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] /
          (2 : ℤ) ^ k % 2 = 1)) := by
  refine bivariateLabel_eq_table51_of_alphaOdd a b c d e g hk b₀ c₀ ik jk hik hjk hnt _ ?_
  set q := (bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ k
  rcases Int.emod_two_eq_zero_or_one q with hq | hq <;> simp [hq]

/-- Corrected Table 5.1 for even `α = f(b₀, c₀) / 2 ^ k`: for all `a b c d e g : ℤ`, `k ≥ 1`,
nonterminal level-`k` vertex `(b₀, c₀)`, and `ik, jk < 2`, the child label at level `k + 1` matches
`table51GenQuadExpectedLabel ik jk c d e (b₀ % 2) (c₀ % 2) k false`. -/
theorem table5_1_corrected_alpha_even (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (b₀ c₀ ik jk : ℕ) (hik : ik < 2) (hjk : jk < 2)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 k b₀ c₀ = .nonterminal)
    (heven : Even ((bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ k)) :
    bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 (k + 1)
        (b₀ + 2 ^ k * ik) (c₀ + 2 ^ k * jk) =
      table51GenQuadExpectedLabel ik jk c d e ((b₀ % 2 : ℕ) : ℤ) ((c₀ % 2 : ℕ) : ℤ) k false := by
  refine bivariateLabel_eq_table51_of_alphaOdd a b c d e g hk b₀ c₀ ik jk hik hjk hnt false ?_
  simpa [Int.even_iff] using heven

/-- Corrected Table 5.1 for odd `α = f(b₀, c₀) / 2 ^ k`: for all `a b c d e g : ℤ`, `k ≥ 1`,
nonterminal level-`k` vertex `(b₀, c₀)`, and `ik, jk < 2`, the child label at level `k + 1` matches
`table51GenQuadExpectedLabel ik jk c d e (b₀ % 2) (c₀ % 2) k true` (exchanging `.nonterminal`
and `.terminal k` in the even-`α` table). -/
theorem table5_1_corrected_alpha_odd (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (b₀ c₀ ik jk : ℕ) (hik : ik < 2) (hjk : jk < 2)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 k b₀ c₀ = .nonterminal)
    (hodd : Odd ((bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ k)) :
    bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 (k + 1)
        (b₀ + 2 ^ k * ik) (c₀ + 2 ^ k * jk) =
      table51GenQuadExpectedLabel ik jk c d e ((b₀ % 2 : ℕ) : ℤ) ((c₀ % 2 : ℕ) : ℤ) k true := by
  refine bivariateLabel_eq_table51_of_alphaOdd a b c d e g hk b₀ c₀ ik jk hik hjk hnt true ?_
  simpa [Int.odd_iff] using hodd

/-- Explicit verification of Row 1 of Table 5.1 (`(ik, jk) = (0, 0)`) for both even and odd
`α = f(b₀, c₀) / 2 ^ k`. -/
theorem table5_1_rows_00 (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k) (b₀ c₀ : ℕ)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 k b₀ c₀ = .nonterminal) :
    (Even ((bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ k) →
      bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 (k + 1)
        (b₀ + 2 ^ k * 0) (c₀ + 2 ^ k * 0) = .nonterminal) ∧
    (Odd ((bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] / (2 : ℤ) ^ k) →
      bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 (k + 1)
        (b₀ + 2 ^ k * 0) (c₀ + 2 ^ k * 0) = .terminal k) := by
  constructor <;> intro h
  · rw [table5_1_corrected_alpha_even a b c d e g hk b₀ c₀ 0 0 (by decide) (by decide) hnt h]
    simp [table51GenQuadExpectedLabel_def]
  · rw [table5_1_corrected_alpha_odd a b c d e g hk b₀ c₀ 0 0 (by decide) (by decide) hnt h]
    simp [table51GenQuadExpectedLabel_def]

/-- Explicit verification of Rows 2–7 of Table 5.1 (`(ik, jk) = (1, 0)`) when `α` is even (and by
`table51GenQuadExpectedLabel_true`, flipping labels when `α` is odd). -/
theorem table5_1_rows_10 (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k) (b₀ c₀ : ℕ)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 k b₀ c₀ = .nonterminal)
    (heven : Even ((bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] /
      (2 : ℤ) ^ k)) :
    let lab := bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 (k + 1)
      (b₀ + 2 ^ k * 1) (c₀ + 2 ^ k * 0)
    (c % 2 = 1 → d % 2 = 1 → c₀ % 2 = 0 → lab = .terminal k) ∧
      (c % 2 = 1 → d % 2 = 1 → c₀ % 2 = 1 → lab = .nonterminal) ∧
      (c % 2 = 1 → d % 2 = 0 → c₀ % 2 = 0 → lab = .nonterminal) ∧
      (c % 2 = 1 → d % 2 = 0 → c₀ % 2 = 1 → lab = .terminal k) ∧
      (c % 2 = 0 → d % 2 = 1 → lab = .terminal k) ∧
      (c % 2 = 0 → d % 2 = 0 → lab = .nonterminal) := by
  have heq := table5_1_corrected_alpha_even a b c d e g hk b₀ c₀ 1 0
    (by decide) (by decide) hnt heven
  dsimp only
  rw [heq, table51GenQuadExpectedLabel_def]
  rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
    rcases Int.emod_two_eq_zero_or_one d with hd | hd <;>
    rcases Nat.mod_two_eq_zero_or_one c₀ with hc₀ | hc₀ <;>
    simp [hc, hd, hc₀]

/-- Explicit verification of corrected Rows 8–13 of Table 5.1 (`(ik, jk) = (0, 1)`) when `α` is
even, including corrected Rows 10–11 where `c` is odd and `e` is even (`b₀ % 2 = 0` yields
`.nonterminal`, `b₀ % 2 = 1` yields `.terminal k`). -/
theorem table5_1_rows_01 (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k) (b₀ c₀ : ℕ)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 k b₀ c₀ = .nonterminal)
    (heven : Even ((bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] /
      (2 : ℤ) ^ k)) :
    let lab := bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 (k + 1)
      (b₀ + 2 ^ k * 0) (c₀ + 2 ^ k * 1)
    (c % 2 = 1 → e % 2 = 1 → b₀ % 2 = 0 → lab = .terminal k) ∧
      (c % 2 = 1 → e % 2 = 1 → b₀ % 2 = 1 → lab = .nonterminal) ∧
      (c % 2 = 1 → e % 2 = 0 → b₀ % 2 = 0 → lab = .nonterminal) ∧
      (c % 2 = 1 → e % 2 = 0 → b₀ % 2 = 1 → lab = .terminal k) ∧
      (c % 2 = 0 → e % 2 = 1 → lab = .terminal k) ∧
      (c % 2 = 0 → e % 2 = 0 → lab = .nonterminal) := by
  have heq := table5_1_corrected_alpha_even a b c d e g hk b₀ c₀ 0 1
    (by decide) (by decide) hnt heven
  dsimp only
  rw [heq, table51GenQuadExpectedLabel_def]
  rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
    rcases Int.emod_two_eq_zero_or_one e with he | he <;>
    rcases Nat.mod_two_eq_zero_or_one b₀ with hb₀ | hb₀ <;>
    simp [hc, he, hb₀]

/-- Explicit verification of Rows 14–25 of Table 5.1 (`(ik, jk) = (1, 1)`) when `α` is even. -/
theorem table5_1_rows_11 (a b c d e g : ℤ) {k : ℕ} (hk : 1 ≤ k) (b₀ c₀ : ℕ)
    (hnt : bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 k b₀ c₀ = .nonterminal)
    (heven : Even ((bivariatePolyGenQuad a b c d e g).eval ![(b₀ : ℤ), (c₀ : ℤ)] /
      (2 : ℤ) ^ k)) :
    let lab := bivariateLabel (bivariatePolyGenQuad a b c d e g) 2 (k + 1)
      (b₀ + 2 ^ k * 1) (c₀ + 2 ^ k * 1)
    (c % 2 = 1 → d % 2 = 1 → e % 2 = 0 → b₀ % 2 = c₀ % 2 → lab = .terminal k) ∧
      (c % 2 = 1 → d % 2 = 1 → e % 2 = 0 → b₀ % 2 ≠ c₀ % 2 → lab = .nonterminal) ∧
      (c % 2 = 1 → d % 2 = 1 → e % 2 = 1 → b₀ % 2 = c₀ % 2 → lab = .nonterminal) ∧
      (c % 2 = 1 → d % 2 = 1 → e % 2 = 1 → b₀ % 2 ≠ c₀ % 2 → lab = .terminal k) ∧
      (c % 2 = 1 → d % 2 = 0 → e % 2 = 0 → b₀ % 2 = c₀ % 2 → lab = .nonterminal) ∧
      (c % 2 = 1 → d % 2 = 0 → e % 2 = 0 → b₀ % 2 ≠ c₀ % 2 → lab = .terminal k) ∧
      (c % 2 = 1 → d % 2 = 0 → e % 2 = 1 → b₀ % 2 = c₀ % 2 → lab = .terminal k) ∧
      (c % 2 = 1 → d % 2 = 0 → e % 2 = 1 → b₀ % 2 ≠ c₀ % 2 → lab = .nonterminal) ∧
      (c % 2 = 0 → d % 2 = 1 → e % 2 = 0 → lab = .terminal k) ∧
      (c % 2 = 0 → d % 2 = 1 → e % 2 = 1 → lab = .nonterminal) ∧
      (c % 2 = 0 → d % 2 = 0 → e % 2 = 0 → lab = .nonterminal) ∧
      (c % 2 = 0 → d % 2 = 0 → e % 2 = 1 → lab = .terminal k) := by
  have heq := table5_1_corrected_alpha_even a b c d e g hk b₀ c₀ 1 1
    (by decide) (by decide) hnt heven
  dsimp only
  rw [heq, table51GenQuadExpectedLabel_def]
  rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
    rcases Int.emod_two_eq_zero_or_one d with hd | hd <;>
    rcases Int.emod_two_eq_zero_or_one e with he | he <;>
    rcases Nat.mod_two_eq_zero_or_one b₀ with hb₀ | hb₀ <;>
    rcases Nat.mod_two_eq_zero_or_one c₀ with hc₀ | hc₀ <;>
    simp [hc, hd, he, hb₀, hc₀]

end Papers.arxiv_2203_02197
