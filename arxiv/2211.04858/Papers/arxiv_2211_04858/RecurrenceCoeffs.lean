module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nearest-Neighbor Recurrence Coefficients for Exponential-Integral MOPs

Defines the shared nearest-neighbor recurrence coefficients `a_{n,m}`, `b_{n,m}`, `c_{n,m}`, and
`d_{n,m}` appearing in both the type I nearest-neighbor recurrence relations
(Section 2.3, Theorem `NNRR_coeff`) and the type II nearest-neighbor recurrence relations
(Section 3.3, `\eqref{NNRR_II_1}`–`\eqref{NNRR_II_2}`) of Van Assche–Wolfs (`arXiv:2211.04858`),
together with their definitional equations, partial-fraction decomposition, and difference
identities.

## Main declarations

* `nnrrA`, `nnrrB`, `nnrrC`, `nnrrD`: the recurrence coefficients `a_{n,m}`, `b_{n,m}`, `c_{n,m}`,
  and `d_{n,m}`.
* `nnrrA_eq_partial_fraction`: partial-fraction decomposition of `a_{n,m}`.
* `nnrrC_sub_nnrrD`: difference `c_{n,m} - d_{n,m} = a_{n+1,m} - a_{n,m+1}`.
* `nnrrC_pred_sub_nnrrD_pred`: shifted difference `c_{n-1,m} - d_{n,m-1}`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 2.3, Theorem `\label{NNRR_coeff}` (lines 369–377) & line 437:
    `nnrrA`, `nnrrB`, `nnrrC`, `nnrrD`, `nnrrA_eq_partial_fraction`.
  - Section 3.3, `\eqref{NNRR_II_1}`–`\eqref{NNRR_II_2}` (lines 549–553):
    shared coefficients `nnrrA`, `nnrrB`, `nnrrC`, `nnrrD`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

/-- Nearest-neighbor recurrence coefficient `a_{n,m}`:
$$a_{n,m} = \frac{(n+m)(n+m+\alpha)(n+m+\alpha+\nu)}{n+2m+\alpha+\nu}.$$ -/
def nnrrA (α ν : ℝ) (n m : ℕ) : ℝ :=
  ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α) * (((n + m : ℕ) : ℝ) + α + ν) /
    (((n + 2 * m : ℕ) : ℝ) + α + ν)

/-- Definitional expansion of `nnrrA`. -/
theorem nnrrA_def (α ν : ℝ) (n m : ℕ) :
    nnrrA α ν n m =
      ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α) * (((n + m : ℕ) : ℝ) + α + ν) /
        (((n + 2 * m : ℕ) : ℝ) + α + ν) := by
  rfl

/-- Nearest-neighbor recurrence coefficient `b_{n,m}`:
$$b_{n,m} = -\frac{(n+m)(n+m+\alpha)(n+m+\alpha+\nu)m(m+\nu)(m+\alpha+\nu)}
  {(n+2m+\alpha+\nu-1)(n+2m+\alpha+\nu)^2(n+2m+\alpha+\nu+1)}.$$ -/
def nnrrB (α ν : ℝ) (n m : ℕ) : ℝ :=
  -(((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α) * (((n + m : ℕ) : ℝ) + α + ν) *
      (m : ℝ) * ((m : ℝ) + ν) * ((m : ℝ) + α + ν)) /
    ((((n + 2 * m : ℕ) : ℝ) + α + ν - 1) * ((((n + 2 * m : ℕ) : ℝ) + α + ν) ^ 2) *
      (((n + 2 * m : ℕ) : ℝ) + α + ν + 1))

/-- Definitional expansion of `nnrrB`. -/
theorem nnrrB_def (α ν : ℝ) (n m : ℕ) :
    nnrrB α ν n m =
      -(((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α) * (((n + m : ℕ) : ℝ) + α + ν) *
          (m : ℝ) * ((m : ℝ) + ν) * ((m : ℝ) + α + ν)) /
        ((((n + 2 * m : ℕ) : ℝ) + α + ν - 1) * ((((n + 2 * m : ℕ) : ℝ) + α + ν) ^ 2) *
          (((n + 2 * m : ℕ) : ℝ) + α + ν + 1)) := by
  rfl

/-- Nearest-neighbor recurrence coefficient `c_{n,m} = a_{n+1,m} - a_{n,m}`. -/
def nnrrC (α ν : ℝ) (n m : ℕ) : ℝ :=
  nnrrA α ν (n + 1) m - nnrrA α ν n m

/-- Definitional expansion of `nnrrC`. -/
theorem nnrrC_def (α ν : ℝ) (n m : ℕ) :
    nnrrC α ν n m = nnrrA α ν (n + 1) m - nnrrA α ν n m := by
  rfl

/-- Nearest-neighbor recurrence coefficient `d_{n,m} = a_{n,m+1} - a_{n,m}`. -/
def nnrrD (α ν : ℝ) (n m : ℕ) : ℝ :=
  nnrrA α ν n (m + 1) - nnrrA α ν n m

/-- Definitional expansion of `nnrrD`. -/
theorem nnrrD_def (α ν : ℝ) (n m : ℕ) :
    nnrrD α ν n m = nnrrA α ν n (m + 1) - nnrrA α ν n m := by
  rfl

/-- Shifted identity `c_{n-1,m} = a_{n,m} - a_{n-1,m}` for `1 ≤ n`. -/
theorem nnrrC_sub_one (α ν : ℝ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    nnrrC α ν (n - 1) m = nnrrA α ν n m - nnrrA α ν (n - 1) m := by
  rw [nnrrC_def, Nat.sub_add_cancel hn]

/-- Shifted identity `d_{n,m-1} = a_{n,m} - a_{n,m-1}` for `1 ≤ m`. -/
theorem nnrrD_sub_one (α ν : ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    nnrrD α ν n (m - 1) = nnrrA α ν n m - nnrrA α ν n (m - 1) := by
  rw [nnrrD_def, Nat.sub_add_cancel hm]

/-- Partial-fraction decomposition of `a_{n,m}`:
$$a_{n,m} = (n+m)(n+\alpha) + \frac{(n+m)m(m+\nu)}{n+2m+\alpha+\nu}.$$ -/
theorem nnrrA_eq_partial_fraction (α ν : ℝ) (n m : ℕ)
    (hden : ((n + 2 * m : ℕ) : ℝ) + α + ν ≠ 0) :
    nnrrA α ν n m =
      ((n + m : ℕ) : ℝ) * ((n : ℝ) + α) +
        ((n + m : ℕ) : ℝ) * (m : ℝ) * ((m : ℝ) + ν) / (((n + 2 * m : ℕ) : ℝ) + α + ν) := by
  rw [nnrrA_def]
  field_simp [hden]
  push_cast
  ring

/-- Difference `c_{n,m} - d_{n,m}` matching the type II connection coefficient:
$$c_{n,m} - d_{n,m} = \frac{(n+m+1)(n+m+\alpha+1)(n+m+\alpha+\nu+1)}
  {(n+2m+\alpha+\nu+1)(n+2m+\alpha+\nu+2)}.$$ -/
theorem nnrrC_sub_nnrrD (α ν : ℝ) (n m : ℕ)
    (hd1 : ((n + 2 * m : ℕ) : ℝ) + α + ν + 1 ≠ 0)
    (hd2 : ((n + 2 * m : ℕ) : ℝ) + α + ν + 2 ≠ 0) :
    nnrrC α ν n m - nnrrD α ν n m =
      (((n + m + 1 : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α + 1) *
          (((n + m : ℕ) : ℝ) + α + ν + 1)) /
        ((((n + 2 * m : ℕ) : ℝ) + α + ν + 1) * (((n + 2 * m : ℕ) : ℝ) + α + ν + 2)) := by
  have hsub : nnrrC α ν n m - nnrrD α ν n m = nnrrA α ν (n + 1) m - nnrrA α ν n (m + 1) := by
    rw [nnrrC_def, nnrrD_def]; ring
  rw [hsub, nnrrA_def, nnrrA_def]
  have h1 : (((n + 1 + 2 * m : ℕ) : ℝ) + α + ν) = ((n + 2 * m : ℕ) : ℝ) + α + ν + 1 := by
    push_cast; ring
  have h2 : (((n + 2 * (m + 1) : ℕ) : ℝ) + α + ν) = ((n + 2 * m : ℕ) : ℝ) + α + ν + 2 := by
    push_cast; ring
  rw [h1, h2]
  field_simp [hd1, hd2]
  push_cast
  ring

/-- Shifted difference `c_{n-1,m} - d_{n,m-1}` matching the type I connection coefficient:
$$c_{n-1,m} - d_{n,m-1} = \frac{(n+m-1)(n+m+\alpha-1)(n+m+\alpha+\nu-1)}
  {(n+2m+\alpha+\nu-2)(n+2m+\alpha+\nu-1)}.$$ -/
theorem nnrrC_pred_sub_nnrrD_pred (α ν : ℝ) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hd1 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 2 ≠ 0)
    (hd2 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 ≠ 0) :
    nnrrC α ν (n - 1) m - nnrrD α ν n (m - 1) =
      (((n + m - 1 : ℕ) : ℝ) * (((n + m - 1 : ℕ) : ℝ) + α) *
          (((n + m - 1 : ℕ) : ℝ) + α + ν)) /
        ((((n + 2 * m : ℕ) : ℝ) + α + ν - 2) * (((n + 2 * m : ℕ) : ℝ) + α + ν - 1)) := by
  have hsub : nnrrC α ν (n - 1) m - nnrrD α ν n (m - 1) =
      nnrrA α ν n (m - 1) - nnrrA α ν (n - 1) m := by
    rw [nnrrC_sub_one α ν hn m, nnrrD_sub_one α ν n hm]; ring
  rw [hsub, nnrrA_def, nnrrA_def]
  have hn' : (n - 1 : ℕ) + m = n + m - 1 := by omega
  have hm' : n + (m - 1 : ℕ) = n + m - 1 := by omega
  have h1 : (((n - 1 + 2 * m : ℕ) : ℝ) + α + ν) = ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 := by
    have : n - 1 + 2 * m + 1 = n + 2 * m := by omega
    have hcast : ((n - 1 + 2 * m : ℕ) : ℝ) + 1 = ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h2 : (((n + 2 * (m - 1) : ℕ) : ℝ) + α + ν) = ((n + 2 * m : ℕ) : ℝ) + α + ν - 2 := by
    have : n + 2 * (m - 1) + 2 = n + 2 * m := by omega
    have hcast : ((n + 2 * (m - 1) : ℕ) : ℝ) + 2 = ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  rw [hn', hm', h1, h2]
  field_simp [hd1, hd2]
  ring

end Papers.arxiv_2211_04858

end
