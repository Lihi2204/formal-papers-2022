module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horst Alzer, Semyon Yakubovich, "Identities
   for combinatorial sums involving trigonometric functions", arXiv:2212.14841,
   https://arxiv.org/abs/2212.14841. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Combinatorial Trigonometric Sums: Definitions

Defines the combinatorial trigonometric sums `A m n a`, `B m n a`, `C m n`, and the generating
function `G n a x` studied by Alzer and Yakubovich (`arXiv:2212.14841`).

## Main declarations

* `Papers.arxiv_2212_14841.A`, `Papers.arxiv_2212_14841.A_def`: the sum
  $A_{m,n}(a) = \sum_{j=0}^m (-4)^j \binom{m+j}{2j} \sum_{k=0}^{n-1} \sin(a + 2k\pi/n)
  \cos^{2j}(a + 2k\pi/n)$.
* `Papers.arxiv_2212_14841.B`, `Papers.arxiv_2212_14841.B_def`: the sum
  $B_{m,n}(a) = \sum_{j=0}^m (-4)^j \binom{m+j+1}{2j+1} \sum_{k=0}^{n-1} \sin(a + 2k\pi/n)
  \cos^{2j+1}(a + 2k\pi/n)$.
* `Papers.arxiv_2212_14841.C`, `Papers.arxiv_2212_14841.C_def`: the integrated sum
  $C_{m,n} = \sum_{j=0}^m \frac{(-4)^j}{2j+1} \binom{m+j}{2j} \sum_{k=0}^{n-1}
  (\sin^{2j+1}(2k\pi/n) + \cos^{2j+1}(2k\pi/n))$.
* `Papers.arxiv_2212_14841.G`, `Papers.arxiv_2212_14841.G_def`: the rational trigonometric
  generating function $G_{n,a}(x) = \frac{n x^{n-1} \sin(na)}{1 + x^{2n} - 2x^n \cos(na)}$.

## Source correspondence

* `main.tex` (`arXiv:2212.14841`):
  - Section 1, equations for $A_{m,n}(a)$, $B_{m,n}(a)$, `(1.2)` ($G_{n,a}(x)$), and $C_{m,n}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_14841

open Finset

/-- The combinatorial trigonometric sum
$A_{m,n}(a) = \sum_{j=0}^m (-4)^j \binom{m+j}{2j} \sum_{k=0}^{n-1} \sin(a + 2k\pi/n)
\cos^{2j}(a + 2k\pi/n)$. -/
noncomputable def A (m n : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ range (m + 1),
    (-4 : ℝ) ^ j * ((m + j).choose (2 * j) : ℝ) *
      ∑ k ∈ range n,
        Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
          Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j)

/-- Definitional unfolding of `A`. -/
theorem A_def (m n : ℕ) (a : ℝ) :
    A m n a =
      ∑ j ∈ range (m + 1),
        (-4 : ℝ) ^ j * ((m + j).choose (2 * j) : ℝ) *
          ∑ k ∈ range n,
            Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
              Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j) := by rfl

/-- The combinatorial trigonometric sum
$B_{m,n}(a) = \sum_{j=0}^m (-4)^j \binom{m+j+1}{2j+1} \sum_{k=0}^{n-1} \sin(a + 2k\pi/n)
\cos^{2j+1}(a + 2k\pi/n)$. -/
noncomputable def B (m n : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ range (m + 1),
    (-4 : ℝ) ^ j * ((m + j + 1).choose (2 * j + 1) : ℝ) *
      ∑ k ∈ range n,
        Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
          Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j + 1)

/-- Definitional unfolding of `B`. -/
theorem B_def (m n : ℕ) (a : ℝ) :
    B m n a =
      ∑ j ∈ range (m + 1),
        (-4 : ℝ) ^ j * ((m + j + 1).choose (2 * j + 1) : ℝ) *
          ∑ k ∈ range n,
            Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
              Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j + 1) := by rfl

/-- The integrated combinatorial trigonometric sum
$C_{m,n} = \sum_{j=0}^m \frac{(-4)^j}{2j+1} \binom{m+j}{2j} \sum_{k=0}^{n-1}
(\sin^{2j+1}(2k\pi/n) + \cos^{2j+1}(2k\pi/n))$. -/
noncomputable def C (m n : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1),
    (-4 : ℝ) ^ j / (2 * (j : ℝ) + 1) * ((m + j).choose (2 * j) : ℝ) *
      ∑ k ∈ range n,
        (Real.sin (2 * (k : ℝ) * Real.pi / n) ^ (2 * j + 1) +
          Real.cos (2 * (k : ℝ) * Real.pi / n) ^ (2 * j + 1))

/-- Definitional unfolding of `C`. -/
theorem C_def (m n : ℕ) :
    C m n =
      ∑ j ∈ range (m + 1),
        (-4 : ℝ) ^ j / (2 * (j : ℝ) + 1) * ((m + j).choose (2 * j) : ℝ) *
          ∑ k ∈ range n,
            (Real.sin (2 * (k : ℝ) * Real.pi / n) ^ (2 * j + 1) +
              Real.cos (2 * (k : ℝ) * Real.pi / n) ^ (2 * j + 1)) := by rfl

/-- The rational trigonometric generating function
$G_{n,a}(x) = \frac{n x^{n-1} \sin(na)}{1 + x^{2n} - 2x^n \cos(na)}$. -/
noncomputable def G (n : ℕ) (a x : ℝ) : ℝ :=
  (n : ℝ) * x ^ (n - 1) * Real.sin (n * a) /
    (1 + x ^ (2 * n) - 2 * x ^ n * Real.cos (n * a))

/-- Definitional unfolding of `G`. -/
theorem G_def (n : ℕ) (a x : ℝ) :
    G n a x =
      (n : ℝ) * x ^ (n - 1) * Real.sin (n * a) /
        (1 + x ^ (2 * n) - 2 * x ^ n * Real.cos (n * a)) := by rfl

end Papers.arxiv_2212_14841
