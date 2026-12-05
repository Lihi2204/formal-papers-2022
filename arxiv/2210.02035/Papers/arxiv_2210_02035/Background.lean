module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, Shivam Nadimpalli, Bhargav
   Narayanan, "A Counterexample to a Directed KKL Inequality", arXiv:2210.02035 (v1),
   https://arxiv.org/abs/2210.02035. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.DirectedIsoperimetry
public import PaperLib.Analysis.BooleanFunction.SensitivityPillars

/-!
# Introductory Background Inequalities on the Boolean Hypercube

Background isoperimetric and sensitivity inequalities on the Boolean hypercube $\{0, 1\}^n$ recalled
in Section 1 of Dubroff–Nadimpalli–Narayanan (*A Counterexample to a Directed KKL Inequality*,
`arXiv:2210.02035v1`), proved under standard Lean axioms from
`PaperLib.Analysis.BooleanFunction.DirectedIsoperimetry` and
`PaperLib.Analysis.BooleanFunction.SensitivityPillars`:

- Average sensitivity identity (`totalInf_eq_expect_sensitivity`) and the undirected Boolean
  Poincaré inequality (`poincare_inequality`).
- Talagrand's undirected $\sqrt{\mathrm{sens}}$ inequality (`talagrand_inequality`,
  ).
- The $\{0, 1\}$-valued Kahn–Kalai–Linial maximal-influence inequality (`kkl_inequality`,
  ).
- The Eldan–Gross sensitivity–influence inequality (`eldan_gross_inequality`, ).
- The Khot–Minzer–Safra / Pallavoor–Raskhodnikova–Waingarten directed Talagrand inequality
  (`directed_talagrand_inequality`, ) and the
  Goldreich–Goldwasser–Lehman–Ron–Samorodnitsky directed Poincaré inequality
  (`directed_poincare_inequality`).

## Main declarations

- `Papers.arxiv_2210_02035.totalInf_eq_expect_sensitivity`: average sensitivity identity
  $\mathrm{Inf}(f) = \mathbb{E}_x[\mathrm{sens}_f(x)]$.
- `Papers.arxiv_2210_02035.poincare_inequality`: undirected Boolean Poincaré inequality
  $\mathrm{Var}_{0, 1}(f) \le \mathrm{Inf}(f)$.
- `Papers.arxiv_2210_02035.talagrand_inequality`: Talagrand's undirected sensitivity inequality
  $\Omega(\mathrm{Var}_{0, 1}(f)) \le \mathbb{E}_x[\sqrt{\mathrm{sens}_f(x)}]$.
- `Papers.arxiv_2210_02035.kkl_inequality`: Kahn–Kalai–Linial maximal-influence inequality
  $\Omega(\mathrm{Var}_{0, 1}(f) (\log n) / n) \le \max_i \mathrm{Inf}_i(f)$.
- `Papers.arxiv_2210_02035.eldan_gross_inequality`: Eldan–Gross sensitivity–influence inequality.
- `Papers.arxiv_2210_02035.directed_talagrand_inequality`: directed Talagrand negative-sensitivity
  inequality $\Omega(\varepsilon(f)) \le \mathbb{E}_x[\sqrt{\mathrm{sens}^-_f(x)}]$.
- `Papers.arxiv_2210_02035.directed_poincare_inequality`: directed Boolean Poincaré inequality
  $\varepsilon(f) \le \mathrm{Inf}^-(f)$.

## Source correspondence

- `directed-kkl-is-false.tex` (Section 1, Introduction):
  - Line 98: `Papers.arxiv_2210_02035.totalInf_eq_expect_sensitivity`.
  - Line 101: `Papers.arxiv_2210_02035.poincare_inequality`.
  - Theorem 1 (, lines 104–107):
    `Papers.arxiv_2210_02035.talagrand_inequality`.
  - Theorem 2 (, lines 111–114):
    `Papers.arxiv_2210_02035.kkl_inequality`.
  - Theorem 3 (, lines 118–121):
    `Papers.arxiv_2210_02035.eldan_gross_inequality`.
  - Theorem 4 (, lines 132–137):
    `Papers.arxiv_2210_02035.directed_talagrand_inequality`.
  - Line 139: `Papers.arxiv_2210_02035.directed_poincare_inequality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02035

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Undirected Isoperimetric and Sensitivity Inequalities -/

section UndirectedBackground

/-- **Average Sensitivity Identity**: for every $n \in \mathbb{N}$ and every Boolean function
$f : \{0, 1\}^n \to \{0, 1\}$, the total influence equals the expected pointwise sensitivity,
$\mathrm{Inf}(f) = \mathbb{E}_x[\mathrm{sens}_f(x)]$. -/
theorem totalInf_eq_expect_sensitivity (n : ℕ) (f : (Fin n → Bool) → Bool) :
    boolTotalInf f = cubeExpect (fun x ↦ (pointwiseSensitivity f x : ℝ)) :=
  boolTotalInf_eq_cubeExpect_pointwiseSensitivity f

/-- **Undirected Boolean Poincaré Inequality**: for every $n \in \mathbb{N}$ and every Boolean
function $f : \{0, 1\}^n \to \{0, 1\}$, $\mathrm{Var}_{0, 1}(f) \le \mathrm{Inf}(f)$. -/
theorem poincare_inequality (n : ℕ) (f : (Fin n → Bool) → Bool) :
    boolVar f ≤ boolTotalInf f :=
  boolVar_le_boolTotalInf f

/-- **Talagrand's Undirected Sensitivity Inequality**: there
exists an absolute constant $c > 0$ such that for every $n \in \mathbb{N}$ and every Boolean
function $f : \{0, 1\}^n \to \{0, 1\}$,
$c\,\mathrm{Var}_{0, 1}(f) \le \mathbb{E}_x\bigl[\sqrt{\mathrm{sens}_f(x)}\bigr]$. -/
theorem talagrand_inequality :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
        c * boolVar f ≤ cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) :=
  talagrand_sensitivity

/-- **Kahn–Kalai–Linial Maximal-Influence Inequality**: there exists an
absolute constant $c > 0$ such that for every $n \ge 1$ and every Boolean function
$f : \{0, 1\}^n \to \{0, 1\}$, some coordinate $i \in \mathrm{Fin}\,n$ satisfies
$c\,\bigl(\mathrm{Var}_{0, 1}(f)\,\frac{\log n}{n}\bigr) \le \mathrm{Inf}_i(f)$. -/
theorem kkl_inequality :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
        ∃ i : Fin n,
          c * (boolVar f * (Real.log (n : ℝ) / (n : ℝ))) ≤ boolCoordInf i f :=
  exists_boolCoordInf_ge_kkl_fin

/-- **Eldan–Gross Sensitivity–Influence Inequality**: there exists an absolute
constant $c > 0$ such that for every $n \in \mathbb{N}$ and every non-constant Boolean function
$f : \{0, 1\}^n \to \{0, 1\}$ ($0 < \mathrm{Var}_{0, 1}(f)$),
$c\,\bigl(\mathrm{Var}_{0, 1}(f)\,\sqrt{\log(2 + e / \sum_{i} \mathrm{Inf}_i(f)^2)}\bigr) \le
\mathbb{E}_x\bigl[\sqrt{\mathrm{sens}_f(x)}\bigr]$. -/
theorem eldan_gross_inequality :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 0 < boolVar f →
        c * (boolVar f *
          Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, boolCoordInf i f ^ 2))) ≤
          cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) :=
  eldan_gross_sensitivity

end UndirectedBackground

/-! ### Directed Sensitivity and Poincaré Inequalities -/

section DirectedBackground

/-- **Directed Talagrand Inequality**: there exists an absolute constant
$c > 0$ such that for every $n \in \mathbb{N}$ and every Boolean function
$f : \{0, 1\}^n \to \{0, 1\}$,
$c\,\varepsilon(f) \le \mathbb{E}_x\bigl[\sqrt{\mathrm{sens}^-_f(x)}\bigr]$. -/
theorem directed_talagrand_inequality :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
        c * monoDist f ≤ cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) :=
  directed_talagrand_sensitivity

/-- **Directed Boolean Poincaré Inequality**: for every $n \in \mathbb{N}$ and every Boolean
function $f : \{0, 1\}^n \to \{0, 1\}$, $\varepsilon(f) \le \mathrm{Inf}^-(f)$. -/
theorem directed_poincare_inequality (n : ℕ) (f : (Fin n → Bool) → Bool) :
    monoDist f ≤ negTotalInf f :=
  monoDist_le_negTotalInf f

end DirectedBackground

end Papers.arxiv_2210_02035
