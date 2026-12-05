/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08368.HomogeneousKernel

/-!
# Split-Monotonicity Witness for Hardy–Littlewood–Pólya Theorem 318

This module provides a concrete non-antitone witness satisfying the split-monotonicity hypothesis
$(iii')$ of Hardy–Littlewood–Pólya Theorem 318 (`IsSplitMonotoneOnIoi`) on $(0, \infty)$ while
failing global antitonicity.

## Main declarations

* `Papers.arxiv_2207_08368.isSplitMonotoneOnIoi_witness`: concrete non-antitone witness for
  `IsSplitMonotoneOnIoi` with split point $\xi = 1/2$.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Lemma 2.1 (, `main.tex:124-144`): split monotonicity condition $(iii')$ of
  Hardy–Littlewood–Pólya Theorem 318 (`isSplitMonotoneOnIoi_witness`).

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08368

open Set

/-- **Split-monotonicity witness**: the function equal to $|x - 1/2|$ on $(0, 1)$, $0$ at $1$,
and $1/x$ on $(1, \infty)$ satisfies the split-monotonicity condition $(iii')$
`IsSplitMonotoneOnIoi` with split point $\xi = 1/2$, while failing global antitonicity on
$(0, \infty)$. -/
theorem isSplitMonotoneOnIoi_witness :
    let f : ℝ → ℝ := fun x ↦ if x < 1 then |x - 1 / 2| else if x = 1 then 0 else 1 / x
    IsSplitMonotoneOnIoi f ∧ ¬ AntitoneOn f (Set.Ioi (0 : ℝ)) ∧ f 1 = 0 ∧ ∀ x > 0, 0 ≤ f x := by
  intro f
  rw [isSplitMonotoneOnIoi_iff]
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx1 : x < 1 := hx.1.2
    have hy1 : y < 1 := hy.1.2
    have hx2 : x ≤ 1 / 2 := hx.2
    have hy2 : y ≤ 1 / 2 := hy.2
    simp only [f, hx1, hy1, ↓reduceIte, abs_of_nonpos (by linarith : x - 1 / 2 ≤ 0),
      abs_of_nonpos (by linarith : y - 1 / 2 ≤ 0)]
    linarith
  · intro x hx y hy hxy
    have hx1 : x < 1 := hx.1.2
    have hy1 : y < 1 := hy.1.2
    have hx2 : 1 / 2 ≤ x := hx.2
    have hy2 : 1 / 2 ≤ y := hy.2
    simp only [f, hx1, hy1, ↓reduceIte, abs_of_nonneg (by linarith : 0 ≤ x - 1 / 2),
      abs_of_nonneg (by linarith : 0 ≤ y - 1 / 2)]
    linarith
  · intro x hx y hy hxy
    have hx' : 1 < x := hx
    have hy' : 1 < y := hy
    simp only [f, not_lt.mpr hx'.le, not_lt.mpr hy'.le, hx'.ne', hy'.ne', ↓reduceIte]
    exact one_div_le_one_div_of_le (zero_lt_one.trans hx') hxy
  · intro hanti
    have hle := hanti (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (3 / 4 : ℝ) ∈ Set.Ioi 0) (by norm_num)
    dsimp only [f] at hle
    norm_num at hle
  · dsimp only [f]
    norm_num
  · intro x hx
    dsimp only [f]
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
    · exact one_div_nonneg.mpr hx.le

end Papers.arxiv_2207_08368
