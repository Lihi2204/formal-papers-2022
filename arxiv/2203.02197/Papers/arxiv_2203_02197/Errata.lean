module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubham, "The 2-adic valuation of the general degree 2 polynomial in 2 variables",
arXiv:2203.02197 (2022-03-04), https://arxiv.org/abs/2203.02197,
DOI: 10.7546/nntdm.2023.29.4.737-751. Original paper copyright (c) 2022 Shubham, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2203_02197.DiagonalQuadratic
public import Papers.arxiv_2203_02197.Examples
public import Papers.arxiv_2203_02197.GeneralQuadratic
public import Papers.arxiv_2203_02197.Introduction

import Mathlib.Tactic

/-!
# Compiled-Source Statement Discrepancies and Repaired Bounds for `arXiv:2203.02197v1`

This module formalizes four compiling counterexamples on genuine mathematical carriers satisfying
all standing assumptions of Shubham, *The $2$-adic valuation of the general degree $2$ polynomial
in $2$ variables* (`arXiv:2203.02197v1`), together with the corresponding sharp repaired theorems:

1. **Section 1, Theorem 1.1 (`main.tex` lines 89--91, $n^2 + 7$)**:
   `Papers.arxiv_2203_02197.counterexample_theorem1_1_nSqAddSeven`.
2. **Section 2, Theorem 2.3 (`main.tex` lines 322--327, $xy + x + y + 1$)**:
   `Papers.arxiv_2203_02197.counterexample_theorem2_3_ex23`.
3. **Section 4, Theorem 4.1 (`main.tex` lines 378--383, $ax^2 + by^2$)**:
   `Papers.arxiv_2203_02197.counterexample_theorem4_1_diagQuad`.
4. **Section 5, Theorem 5.1 and Table 5.1 (`main.tex` lines 406, 434--435)**:
   `Papers.arxiv_2203_02197.counterexample_theorem5_1_and_table5_1`.

## Main declarations

- `Papers.arxiv_2203_02197.counterexample_theorem1_1_nSqAddSeven`: refutes both the $k = 1$ split
  of
  `X ^ 2 + 7` and the level-$k$ vs $(k + 1)$ valuation shift at $k = 2$, and connects to
  `Papers.arxiv_2203_02197.theorem1_1_nSqAddSeven_repaired`.
- `Papers.arxiv_2203_02197.counterexample_theorem2_3_ex23`: refutes the claim of four `*` root
  children and the
  `k + 1` terminal label at `(i₀, j₀) = (1, 1)` on $xy + x + y + 1$, and connects to
  `Papers.arxiv_2203_02197.theorem2_3_ex23_repaired`.
- `Papers.arxiv_2203_02197.counterexample_theorem4_1_diagQuad`: witnesses the omitted side
  conditions `m = n` and
  `¬ (4 ∣ α + β)` on $x^2 + 2y^2$, $x^2 + 3y^2$, $x^2 + 4y^2$, and $x^2 + y^2$, and connects to
  `Papers.arxiv_2203_02197.theorem4_1_diagQuad_repaired`.
- `Papers.arxiv_2203_02197.counterexample_theorem5_1_and_table5_1`: witnesses the `0`-nonterminal
  child case for
  $k > 1$ on $x^2 + y^2$ and $x^2 + y^2 + 4$, and refutes the swapped `(0, 1)` / `(1, 0)` rows
  10--11 of Table 5.1 on $xy$, connecting to `Papers.arxiv_2203_02197.theorem5_1_genQuad_repaired`
  and
  `Papers.arxiv_2203_02197.table5_1_rows_01`.

## Source correspondence

- `main.tex` (`arXiv:2203.02197v1`):
  - Theorem 1.1 (lines 89--91): `Papers.arxiv_2203_02197.counterexample_theorem1_1_nSqAddSeven`.
  - Theorem 2.3 (lines 322--327): `Papers.arxiv_2203_02197.counterexample_theorem2_3_ex23`.
  - Theorem 4.1 (lines 378--383): `Papers.arxiv_2203_02197.counterexample_theorem4_1_diagQuad`.
  - Theorem 5.1 and Table 5.1 (lines 406, 434--435):
    `Papers.arxiv_2203_02197.counterexample_theorem5_1_and_table5_1`.

## Formalization Notes

See `README.md#formalization-notes` for detailed documentation of all four discrepancies
formalized here.
-/

public section

namespace Papers.arxiv_2203_02197

open Padic

private lemma padicValInt_two_of_dvd_of_not_dvd {e : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hd : (2 : ℤ) ^ e ∣ z) (hnd : ¬ (2 : ℤ) ^ (e + 1) ∣ z) : padicValInt 2 z = e := by
  have hle : e ≤ padicValInt 2 z :=
    ((padicValInt_dvd_iff_of_ne_one (by decide : 2 ≠ 1) e z).mp hd).resolve_left hz
  have hlt : padicValInt 2 z < e + 1 := lt_of_not_ge fun hge ↦
    hnd ((padicValInt_dvd_iff_of_ne_one (by decide : 2 ≠ 1) (e + 1) z).mpr (Or.inr hge))
  omega

/-- Discrepancy 1 (Section 1, Theorem 1.1 of `arXiv:2203.02197v1`, lines 89--91):
at $k = 1$, vertex `1` of $n^2 + 7$ is nonterminal and splits into level-2 children `{1, 3}`,
both of which are nonterminal (`padicValInt 2 (eval 1) = 3`, `eval 5 = 32` with valuation `5`,
`eval 3 = 16` with valuation `4`, `eval 7 = 56` with valuation `3`), so neither terminates with
valuation `1`. At $k = 2$, nonterminal vertex `1` splits into `{1, 5}` where `1` is terminal with
valuation `3 = k + 1` (not `k = 2`) and `5` is nonterminal with valuation `≥ 4`, matching
`Papers.arxiv_2203_02197.theorem1_1_nSqAddSeven_repaired`. -/
theorem counterexample_theorem1_1_nSqAddSeven :
    let f := univariatePolySqAddSeven
    (1 ∈ univariateTreeVertices f 1 ∧ ¬ IsUnivariateTerminal f 1 1 ∧
      1 ∈ univariateTreeVertices f 2 ∧ 3 ∈ univariateTreeVertices f 2 ∧
      ¬ IsUnivariateTerminal f 2 1 ∧ ¬ IsUnivariateTerminal f 2 3 ∧
      ¬ ∃ j ∈ ({1, 3} : Set ℕ), IsUnivariateTerminal f 2 j) ∧
    (padicValInt 2 (f.eval 1) = 3 ∧ padicValInt 2 (f.eval 5) = 5 ∧
      padicValInt 2 (f.eval 3) = 4 ∧ padicValInt 2 (f.eval 7) = 3) ∧
    (¬ IsUnivariateTerminal f 2 1 ∧
      (∀ r ∈ ({1, 5} : Set ℕ), r ∈ univariateTreeVertices f 3) ∧
      ¬ ∃ r ∈ ({1, 5} : Set ℕ),
        ∀ n ∈ univariateResidueClass 3 r, f.eval (n : ℤ) ≠ 0 ∧ padicValInt 2 (f.eval (n : ℤ)) = 2) ∧
    (IsUnivariateTerminal f 3 1 ∧
      (∀ n ∈ univariateResidueClass 3 1, f.eval (n : ℤ) ≠ 0 ∧ padicValInt 2 (f.eval (n : ℤ)) = 3) ∧
      ¬ IsUnivariateTerminal f 3 5 ∧
      (∀ i : ℕ, f.eval ((2 ^ 3 * i + 5 : ℕ) : ℤ) ≠ 0 ∧
        4 ≤ padicValInt 2 (f.eval ((2 ^ 3 * i + 5 : ℕ) : ℤ)))) ∧
    (∀ k ≥ 2, ∀ j ∈ univariateTreeVertices f k, ¬ IsUnivariateTerminal f k j →
      j ∈ univariateTreeVertices f (k + 1) ∧
      j + 2 ^ k ∈ univariateTreeVertices f (k + 1)) := by
  intro f
  rcases nSqAddSeven_level_zero_and_one with
    ⟨_, _, hl1, _, _, hnt11, hl2, _, hnt21, hnt23⟩
  have h1_mem1 : 1 ∈ univariateTreeVertices f 1 := by rw [hl1]; simp
  have h1_mem2 : 1 ∈ univariateTreeVertices f 2 := by rw [hl2]; simp
  have h3_mem2 : 3 ∈ univariateTreeVertices f 2 := by rw [hl2]; simp
  have hnot_13 : ¬ ∃ j ∈ ({1, 3} : Set ℕ), IsUnivariateTerminal f 2 j := by
    rintro ⟨j, rfl | rfl, hj⟩
    · exact hnt21 hj
    · exact hnt23 hj
  have hv1 : padicValInt 2 (f.eval 1) = 3 := by
    rw [univariatePolySqAddSeven_eval]
    exact padicValInt_two_of_dvd_of_not_dvd (e := 3) (by decide) (by decide) (by decide)
  have hv5 : padicValInt 2 (f.eval 5) = 5 := by
    rw [univariatePolySqAddSeven_eval]
    exact padicValInt_two_of_dvd_of_not_dvd (e := 5) (by decide) (by decide) (by decide)
  have hv3 : padicValInt 2 (f.eval 3) = 4 := by
    rw [univariatePolySqAddSeven_eval]
    exact padicValInt_two_of_dvd_of_not_dvd (e := 4) (by decide) (by decide) (by decide)
  have hv7 : padicValInt 2 (f.eval 7) = 3 := by
    rw [univariatePolySqAddSeven_eval]
    exact padicValInt_two_of_dvd_of_not_dvd (e := 3) (by decide) (by decide) (by decide)
  have hrep2 := theorem1_1_nSqAddSeven_repaired 2 (le_refl 2) 1 h1_mem2 hnt21
  have h15_split : (IsUnivariateTerminal f 3 1 ∧
      (∀ n ∈ univariateResidueClass 3 1, f.eval (n : ℤ) ≠ 0 ∧ padicValInt 2 (f.eval (n : ℤ)) = 3) ∧
      ¬ IsUnivariateTerminal f 3 5 ∧
      (∀ i : ℕ, f.eval ((2 ^ 3 * i + 5 : ℕ) : ℤ) ≠ 0 ∧
        4 ≤ padicValInt 2 (f.eval ((2 ^ 3 * i + 5 : ℕ) : ℤ)))) := by
    rcases hrep2.2.2 with hleft | hright
    · exact hleft
    · exfalso
      have h5_mem : 5 ∈ univariateResidueClass (2 + 1) (1 + 2 ^ 2) :=
        mem_univariateResidueClass_iff.mpr ⟨0, by norm_num⟩
      have h5_bad : padicValInt 2 (f.eval 5) = 3 := by
        simpa [f] using (hright.2.1 5 h5_mem).2
      omega
  have hno2 : ¬ ∃ r ∈ ({1, 5} : Set ℕ),
      ∀ n ∈ univariateResidueClass 3 r, f.eval (n : ℤ) ≠ 0 ∧
        padicValInt 2 (f.eval (n : ℤ)) = 2 := by
    rintro ⟨r, rfl | rfl, hr⟩
    · have h1_mem : 1 ∈ univariateResidueClass 3 1 :=
        mem_univariateResidueClass_iff.mpr ⟨0, by norm_num⟩
      have h1_bad : padicValInt 2 (f.eval 1) = 2 := by
        simpa using (hr 1 h1_mem).2
      omega
    · have h5_mem : 5 ∈ univariateResidueClass 3 5 :=
        mem_univariateResidueClass_iff.mpr ⟨0, by norm_num⟩
      have h5_bad : padicValInt 2 (f.eval 5) = 2 := by
        simpa using (hr 5 h5_mem).2
      omega
  refine ⟨⟨h1_mem1, hnt11, h1_mem2, h3_mem2, hnt21, hnt23, hnot_13⟩,
    ⟨hv1, hv5, hv3, hv7⟩,
    ⟨hnt21, fun r hr ↦ ?_, hno2⟩, h15_split, fun k hk j hj hnt ↦ ?_⟩
  · rcases hr with rfl | rfl
    · exact hrep2.1
    · exact hrep2.2.1
  · have hkrep := theorem1_1_nSqAddSeven_repaired k hk j hj hnt
    exact ⟨hkrep.1, hkrep.2.1⟩

/-- Discrepancy 2 (Section 2, Theorem 2.3 of `arXiv:2203.02197v1`, lines 322--327):
on $f(x, y) = xy + x + y + 1$, the root child `(0, 0)` carries label `.terminal 0` (not `*`,
leaving 3 nonterminal level-1 vertices rather than 4); at level $k = 2$, `(1, 1)` is nonterminal
with `(i₀, j₀) = (1, 1)`, yet all 4 children at level $k + 1 = 3$ carry `.terminal 2` (valuation
$k = 2$, not $k + 1 = 3$); and no vertex with `(a % 2, b % 2) = (0, 0)` is nonterminal for any
$k \ge 1$. Verified alongside the sharp repair `Papers.arxiv_2203_02197.theorem2_3_ex23_repaired`.
-/
theorem counterexample_theorem2_3_ex23 :
    let f := bivariatePolyEx23
    bivariateLabel f 2 1 0 0 = .terminal 0 ∧
    bivariateLabel f 2 1 0 0 ≠ .nonterminal ∧
    (@Finset.filter (ℕ × ℕ) (fun ij ↦ bivariateLabel f 2 1 ij.1 ij.2 = .nonterminal)
      (Classical.decPred _) (Finset.range 2 ×ˢ Finset.range 2)).card = 3 ∧
    ((1, 1) ∈ bivariateTreeVertices f 2 2 ∧
      bivariateLabel f 2 2 1 1 = .nonterminal ∧
      (1 % 2, 1 % 2) = (1, 1) ∧
      ∀ i < 2, ∀ j < 2,
        let w := bivariateChild 2 2 1 1 i j
        bivariateLabel f 2 3 w.1 w.2 = .terminal 2 ∧
          bivariateLabel f 2 3 w.1 w.2 ≠ .terminal 3 ∧
          bivariateLabel f 2 3 w.1 w.2 ≠ .nonterminal) ∧
    (∀ k a b : ℕ, 1 ≤ k → (a, b) ∈ bivariateTreeVertices f 2 k →
      bivariateLabel f 2 k a b = .nonterminal → (a % 2, b % 2) ≠ (0, 0)) := by
  intro f
  rcases example2_3_tikz_tree with ⟨_, h00, _⟩
  rcases theorem2_3_ex23_repaired with ⟨hroot, _, hgen, h11_2, _⟩
  refine ⟨h00, by rw [h00]; simp, ?_,
    ⟨h11_2.1, h11_2.2.1, rfl, fun i hi j hj ↦ ?_⟩, fun k a b hk hm hn ↦ (hgen k a b hk hm hn).2.1⟩
  · simpa [f] using hroot
  · have hw := h11_2.2.2 i hi j hj
    exact ⟨hw.1, hw.2, by rw [hw.1]; simp⟩

/-- Discrepancy 3 (Section 4, Theorem 4.1 of `arXiv:2203.02197v1`, lines 378--383):
without the side conditions `m = n` and `¬ ((4 : ℤ) ∣ α + β)` (plus `2 ≤ k + γ` in part (3)),
parts (2) and (3) fail on explicit genuine diagonal quadratics:
1. On $x^2 + 2y^2$ (`n = 0, m = 1, γ = 0, α = β = 1`), at $k = 2$, `(2, 2)` terminates already at
   level $3 = 2k + \gamma - 1$ with `.terminal 2` (and `padicValInt 2 (eval ![2, 2]) = 2 ≠ 3`),
   and level $4 = 2k + \gamma$ has no congruent vertices.
2. On $x^2 + 3y^2$ (`n = m = 0, γ = 0, α = 1, β = 3`, so `4 ∣ α + β`), at $k = 1$, `(1, 1)` has all
   4 level-$2 = 2k + \gamma$ children `.nonterminal` (`≠ .terminal 1`).
3. On $x^2 + 4y^2$ (`n = 0, m = 2, γ = 0, α = β = 1`), at $k = 2$, `(0, 2)` has level-$3$
   (`2k + γ - 1`) children `(0, 2)` and `(4, 2)` labelled `.nonterminal` (`≠ .terminal 2`).
4. On $x^2 + y^2$ (`k = 1, γ = 0`), `(1, 0)` and `(0, 1)` are already `.terminal 0` at level $1$. -/
theorem counterexample_theorem4_1_diagQuad :
    (let f := bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 1 * 1);
      (2, 2) ∈ bivariateTreeVertices f 2 2 ∧
      bivariateLabel f 2 3 2 2 = .terminal 2 ∧
      bivariateLabel f 2 3 2 2 ≠ .nonterminal ∧
      padicValInt 2 (f.eval ![(2 : ℤ), 2]) = 2 ∧
      (∀ u v : ℕ, u ≡ 2 [MOD 4] → v ≡ 2 [MOD 4] → (u, v) ∉ bivariateTreeVertices f 2 4)) ∧
    (let f := bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 3);
      (1, 1) ∈ bivariateTreeVertices f 2 1 ∧
      ∀ i < 2, ∀ j < 2,
        let w := bivariateChild 2 1 1 1 i j
        w ∈ bivariateTreeVertices f 2 2 ∧
          bivariateLabel f 2 2 w.1 w.2 = .nonterminal ∧
          bivariateLabel f 2 2 w.1 w.2 ≠ .terminal 1) ∧
    (let f := bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 2 * 1);
      (0, 2) ∈ bivariateTreeVertices f 2 2 ∧
      (0, 2) ∈ bivariateTreeVertices f 2 3 ∧
      bivariateLabel f 2 3 0 2 = .nonterminal ∧
      bivariateLabel f 2 3 0 2 ≠ .terminal 2 ∧
      (4, 2) ∈ bivariateTreeVertices f 2 3 ∧
      bivariateLabel f 2 3 4 2 = .nonterminal) ∧
    (let f := bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 1);
      (1, 0) ∈ bivariateTreeVertices f 2 1 ∧ bivariateLabel f 2 1 1 0 = .terminal 0 ∧
      (0, 1) ∈ bivariateTreeVertices f 2 1 ∧ bivariateLabel f 2 1 0 1 = .terminal 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hmem2 : (2, 2) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 1 * 1)) 2 2 := by
      rw [mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)]
      refine ⟨by decide, by decide, ?_⟩
      simp only [bivariatePolyDiagQuad_eval, pow_zero, one_mul, pow_one, Nat.cast_ofNat]
      norm_num
    have hlab3 :
        bivariateLabel (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 1 * 1)) 2 3 2 2 =
        .terminal 2 := by
      rw [bivariateLabel_eq_terminal_iff, bivariatePolyDiagQuad_eval]
      norm_num
    have hval2 : padicValInt 2
        ((bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 1 * 1)).eval ![(2 : ℤ), 2]) = 2 := by
      rw [bivariatePolyDiagQuad_eval]
      norm_num only
      exact padicValInt_two_of_dvd_of_not_dvd (e := 2) (by decide) (by decide) (by decide)
    have hno4 : ∀ u v : ℕ, u ≡ 2 [MOD 4] → v ≡ 2 [MOD 4] →
        (u, v) ∉ bivariateTreeVertices
          (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 1 * 1)) 2 4 := by
      intro u v hu hv hmem4
      have hdvd8 : (8 : ℤ) ∣ (u : ℤ) ^ 2 + 2 * (v : ℤ) ^ 2 := by
        have h := ((mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)).mp hmem4).2.2
        simpa [bivariatePolyDiagQuad_eval] using h
      have hu4 : (u : ℤ) = 2 + 4 * ((u / 4 : ℕ) : ℤ) := by
        have hm : u % 4 = 2 := hu
        have hnat : u = 2 + 4 * (u / 4) := by have := Nat.mod_add_div u 4; omega
        exact_mod_cast hnat
      have hv4 : (v : ℤ) = 2 + 4 * ((v / 4 : ℕ) : ℤ) := by
        have hm : v % 4 = 2 := hv
        have hnat : v = 2 + 4 * (v / 4) := by have := Nat.mod_add_div v 4; omega
        exact_mod_cast hnat
      rw [hu4, hv4] at hdvd8
      have hexp : (2 + 4 * ((u / 4 : ℕ) : ℤ)) ^ 2 + 2 * (2 + 4 * ((v / 4 : ℕ) : ℤ)) ^ 2 =
          8 * (2 * ((u / 4 : ℕ) : ℤ) ^ 2 + 2 * ((u / 4 : ℕ) : ℤ) +
            4 * ((v / 4 : ℕ) : ℤ) ^ 2 + 4 * ((v / 4 : ℕ) : ℤ) + 1) + 4 := by ring
      rw [hexp] at hdvd8
      rcases hdvd8 with ⟨q, hq⟩
      omega
    exact ⟨hmem2, hlab3, by rw [hlab3]; simp, hval2, hno4⟩
  · dsimp only
    have hmem1 : (1, 1) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 3)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) le_rfl).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hdvd11 : ((2 : ℕ) : ℤ) ^ 1 ∣
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 3)).eval ![((1 : ℕ) : ℤ), 1] := by
      simp only [bivariatePolyDiagQuad_eval, pow_zero, one_mul, pow_one, Nat.cast_one,
        Nat.cast_ofNat]
      norm_num
    refine ⟨hmem1, fun i hi j hj ↦ ?_⟩
    have hw_mem : bivariateChild 2 1 1 1 i j ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 3)) 2 2 :=
      mem_bivariateTreeVertices_succ_of_bivariateChild hmem1 hdvd11 hi hj
    have hw_lab : bivariateLabel (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 3)) 2 2
        (bivariateChild 2 1 1 1 i j).1 (bivariateChild 2 1 1 1 i j).2 = .nonterminal := by
      interval_cases i <;> interval_cases j <;>
        (rw [bivariateLabel_eq_nonterminal_iff]; simp [bivariateChild_def])
    exact ⟨hw_mem, hw_lab, by rw [hw_lab]; simp⟩
  · dsimp only
    have hmem2 : (0, 2) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 2 * 1)) 2 2 := by
      rw [mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)]
      refine ⟨by decide, by decide, ?_⟩
      simp only [bivariatePolyDiagQuad_eval]
      norm_num
    have hmem3a : (0, 2) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 2 * 1)) 2 3 := by
      rw [mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)]
      refine ⟨by decide, by decide, ?_⟩
      simp only [bivariatePolyDiagQuad_eval]
      norm_num
    have hlab3a :
        bivariateLabel (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 2 * 1)) 2 3 0 2 =
        .nonterminal := by
      rw [bivariateLabel_eq_nonterminal_iff, bivariatePolyDiagQuad_eval]; norm_num
    have hmem3b : (4, 2) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 2 * 1)) 2 3 := by
      rw [mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)]
      refine ⟨by decide, by decide, ?_⟩
      simp only [bivariatePolyDiagQuad_eval]
      norm_num
    have hlab3b :
        bivariateLabel (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 2 * 1)) 2 3 4 2 =
        .nonterminal := by
      rw [bivariateLabel_eq_nonterminal_iff, bivariatePolyDiagQuad_eval]; norm_num
    exact ⟨hmem2, hmem3a, hlab3a, by rw [hlab3a]; simp, hmem3b, hlab3b⟩
  · dsimp only
    have hmem10 : (1, 0) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 1)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) le_rfl).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hmem01 : (0, 1) ∈ bivariateTreeVertices
        (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 1)) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) le_rfl).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hlab10 :
        bivariateLabel (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 1)) 2 1 1 0 =
        .terminal 0 := by
      rw [bivariateLabel_eq_terminal_iff, bivariatePolyDiagQuad_eval]; norm_num
    have hlab01 :
        bivariateLabel (bivariatePolyDiagQuad ((2 : ℤ) ^ 0 * 1) ((2 : ℤ) ^ 0 * 1)) 2 1 0 1 =
        .terminal 0 := by
      rw [bivariateLabel_eq_terminal_iff, bivariatePolyDiagQuad_eval]; norm_num
    exact ⟨hmem10, hlab10, hmem01, hlab01⟩

/-- Discrepancy 4 (Section 5, Theorem 5.1 and Table 5.1 of `arXiv:2203.02197v1`, lines 406,
434--435):
1. Theorem 5.1 omits the `0`-nonterminal-child branch at level $k > 1$: on $x^2 + y^2$ at
   level $k = 2$, `(0, 2)` is nonterminal, yet all 4 level-3 children carry `.terminal 2` (count
   `0`, neither `2` nor `4`); similarly on $x^2 + y^2 + 4$ at level $k = 2$, `(0, 0)` has `0`
   nonterminal children at level 3 (`Papers.arxiv_2203_02197.theorem5_1_genQuad_repaired`).
2. Table 5.1 rows 10--11 (`(i_k, j_k) = (0, 1)`, $c$ odd, $e$ even) swap `(1, 0)` and `(0, 1)`:
   on $f(x, y) = xy$ (`c = 1` odd, `e = 0` even), at level $k = 1$ with $\alpha = 0$ even,
   `(b₀, c₀) = (1, 0)` has child `(0, 1)` = `(1, 2)` carrying `.terminal 1` (row 10 predicts `*`),
   while `(b₀, c₀) = (0, 1)` has child `(0, 1)` = `(0, 3)` carrying `.nonterminal` (row 11
   predicts `1`), matching `Papers.arxiv_2203_02197.table5_1_rows_01`. -/
theorem counterexample_theorem5_1_and_table5_1 :
    (let f := bivariatePolyGenQuad 1 1 0 0 0 0;
      (0, 2) ∈ bivariateTreeVertices f 2 2 ∧
      bivariateLabel f 2 2 0 2 = .nonterminal ∧
      (∀ i < 2, ∀ j < 2,
        let w := bivariateChild 2 2 0 2 i j
        bivariateLabel f 2 3 w.1 w.2 = .terminal 2) ∧
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
        bivariateLabel f 2 3 (0 + 2 ^ 2 * ij.1) (2 + 2 ^ 2 * ij.2) = .nonterminal).card = 0) ∧
    (let f := bivariatePolyGenQuad 1 1 0 0 0 4;
      (0, 0) ∈ bivariateTreeVertices f 2 2 ∧
      bivariateLabel f 2 2 0 0 = .nonterminal ∧
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
        bivariateLabel f 2 3 (0 + 2 ^ 2 * ij.1) (0 + 2 ^ 2 * ij.2) = .nonterminal).card = 0) ∧
    (let f := bivariatePolyGenQuad 0 0 1 0 0 0;
      (1, 0) ∈ bivariateTreeVertices f 2 1 ∧
      bivariateLabel f 2 1 1 0 = .nonterminal ∧
      Even (f.eval ![(1 : ℤ), 0] / 2 ^ 1) ∧
      bivariateLabel f 2 2 (1 + 2 ^ 1 * 0) (0 + 2 ^ 1 * 1) = .terminal 1 ∧
      bivariateLabel f 2 2 (1 + 2 ^ 1 * 0) (0 + 2 ^ 1 * 1) ≠ .nonterminal ∧
      (0, 1) ∈ bivariateTreeVertices f 2 1 ∧
      bivariateLabel f 2 1 0 1 = .nonterminal ∧
      Even (f.eval ![(0 : ℤ), 1] / 2 ^ 1) ∧
      bivariateLabel f 2 2 (0 + 2 ^ 1 * 0) (1 + 2 ^ 1 * 1) = .nonterminal ∧
      bivariateLabel f 2 2 (0 + 2 ^ 1 * 0) (1 + 2 ^ 1 * 1) ≠ .terminal 1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hmem02 : (0, 2) ∈ bivariateTreeVertices (bivariatePolyGenQuad 1 1 0 0 0 0) 2 2 := by
      rw [mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)]
      refine ⟨by decide, by decide, ?_⟩
      simp only [eval_bivariatePolyGenQuad]
      norm_num
    have hnt02 : bivariateLabel (bivariatePolyGenQuad 1 1 0 0 0 0) 2 2 0 2 = .nonterminal := by
      rw [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyGenQuad]; norm_num
    have hthm := theorem5_1_genQuad_repaired 1 1 0 0 0 0 (by decide : 1 ≤ 2) 0 2 hmem02 hnt02
    have hcard0 : ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
        bivariateLabel (bivariatePolyGenQuad 1 1 0 0 0 0) 2 3 (0 + 2 ^ 2 * ij.1)
          (2 + 2 ^ 2 * ij.2) = .nonterminal).card = 0 :=
      hthm.2.2.2.2.2.mpr ⟨by decide, by decide, by simp⟩
    refine ⟨hmem02, hnt02, fun i hi j hj ↦ ?_, hcard0⟩
    interval_cases i <;> interval_cases j <;>
      (rw [bivariateLabel_eq_terminal_iff, bivariateChild_def, eval_bivariatePolyGenQuad]; norm_num)
  · dsimp only
    have hmem00 : (0, 0) ∈ bivariateTreeVertices (bivariatePolyGenQuad 1 1 0 0 0 4) 2 2 := by
      rw [mem_bivariateTreeVertices_two_add_iff (by decide : 1 ≤ 2)]
      refine ⟨by decide, by decide, ?_⟩
      simp only [eval_bivariatePolyGenQuad]
      norm_num
    have hnt00 : bivariateLabel (bivariatePolyGenQuad 1 1 0 0 0 4) 2 2 0 0 = .nonterminal := by
      rw [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyGenQuad]; norm_num
    have hthm := theorem5_1_genQuad_repaired 1 1 0 0 0 4 (by decide : 1 ≤ 2) 0 0 hmem00 hnt00
    have hcard0 : ((Finset.range 2 ×ˢ Finset.range 2).filter fun ij ↦
        bivariateLabel (bivariatePolyGenQuad 1 1 0 0 0 4) 2 3 (0 + 2 ^ 2 * ij.1)
          (0 + 2 ^ 2 * ij.2) = .nonterminal).card = 0 :=
      hthm.2.2.2.2.2.mpr ⟨by decide, by decide, by simp⟩
    exact ⟨hmem00, hnt00, hcard0⟩
  · dsimp only
    have hmem10 : (1, 0) ∈ bivariateTreeVertices (bivariatePolyGenQuad 0 0 1 0 0 0) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) le_rfl).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hnt10 : bivariateLabel (bivariatePolyGenQuad 0 0 1 0 0 0) 2 1 1 0 = .nonterminal := by
      rw [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyGenQuad]; norm_num
    have hev10 : Even ((bivariatePolyGenQuad 0 0 1 0 0 0).eval ![(1 : ℤ), 0] / 2 ^ 1) := by
      simp [eval_bivariatePolyGenQuad]
    have hlab10 : bivariateLabel (bivariatePolyGenQuad 0 0 1 0 0 0) 2 2
        (1 + 2 ^ 1 * 0) (0 + 2 ^ 1 * 1) = .terminal 1 :=
      (table5_1_rows_01 0 0 1 0 0 0 (le_refl 1) 1 0 hnt10 hev10).2.2.2.1
        (by decide) (by decide) (by decide)
    have hmem01 : (0, 1) ∈ bivariateTreeVertices (bivariatePolyGenQuad 0 0 1 0 0 0) 2 1 :=
      (mem_bivariateTreeVertices_iff (by decide : 1 ≤ 2) le_rfl).mpr
        ⟨by decide, by decide, fun r hr1 hrl ↦ by omega⟩
    have hnt01 : bivariateLabel (bivariatePolyGenQuad 0 0 1 0 0 0) 2 1 0 1 = .nonterminal := by
      rw [bivariateLabel_eq_nonterminal_iff, eval_bivariatePolyGenQuad]; norm_num
    have hev01 : Even ((bivariatePolyGenQuad 0 0 1 0 0 0).eval ![(0 : ℤ), 1] / 2 ^ 1) := by
      simp [eval_bivariatePolyGenQuad]
    have hlab01 : bivariateLabel (bivariatePolyGenQuad 0 0 1 0 0 0) 2 2
        (0 + 2 ^ 1 * 0) (1 + 2 ^ 1 * 1) = .nonterminal :=
      (table5_1_rows_01 0 0 1 0 0 0 (le_refl 1) 0 1 hnt01 hev01).2.2.1
        (by decide) (by decide) (by decide)
    exact ⟨hmem10, hnt10, hev10, hlab10, by rw [hlab10]; simp,
      hmem01, hnt01, hev01, hlab01, by rw [hlab01]; simp⟩

end Papers.arxiv_2203_02197
