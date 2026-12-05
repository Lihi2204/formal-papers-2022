module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Dmitriev, "Feynman Checkers with
   Absorption", arXiv:2204.07861 (v1), https://arxiv.org/abs/2204.07861. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_07861.CatalanRecurrence

/-!
# Proof-Step Index Bound and Figure Value Notes

This module records compiling counterexamples and repaired bounds for minor source
discrepancies in `arXiv:2204.07861v1`.

## Main declarations

* `Papers.arxiv_2204_07861.errata_first_return_upper_bound_counterexample`: explicit checker
  path `p ∈ bypassPaths 0 6 0` (`n = 3 > 2`) showing that the proof-prose assertion
  `1 ≤ j ≤ n - 2` for the first-return index `(1, 2 * j + 1)` on `x = 1` does not hold in
  general (here `j = 2 = n - 1`).
* `Papers.arxiv_2204_07861.exists_return_index_in_Icc`: sharp repaired statement proving that
  every path `p ∈ bypassPaths 0 (2 * n) 0` with `n ≥ 2` attains `(1, 2 * j + 1)` for some
  `j ∈ Finset.Icc 1 (n - 1)`.
* `Papers.arxiv_2204_07861.bypassAmplitude_zero_four_ne_imag`: witnesses that the `(0, 4)`
  entry `i / (2 * √2)` displayed in Figure  (`geogebra-export2222.png`) differs
  from `a(0, 4 bypass 0) = 1 / (2 * √2)` evaluated from Definition .

## Source correspondence

* `article.tex` (`arXiv:2204.07861v1`), L313 (`j` from `1` to
  `n - 2`) vs L328 & L334 (`j` from `1` to `n - 1`), and Figure  (`L138–140`,
  `geogebra-export2222.png`) at `(0, 4)`.

## Formalization notes

* Proof-step upper bound `1 ≤ j ≤ n - 2` at `article.tex:313` (counterexample at `n = 3`,
  repaired to `1 ≤ j ≤ n - 1`).
* Figure  (`geogebra-export2222.png`, `article.tex:138–140`) prints `i / (2 * √2)`
  at `(0, 4)` rather than `1 / (2 * √2)`.
-/

public section

namespace Papers.arxiv_2204_07861

/-- Counterexample witnessing that the index bound `1 ≤ j ≤ n - 2` stated in the proof prose at
`article.tex:313` (`arXiv:2204.07861v1`) can fail: for `n = 3` (`t = 6`), the admissible path
`(0,0) → (1,1) → (2,2) → (3,3) → (2,4) → (1,5) → (0,6)` lies in `bypassPaths 0 (2 * 3) 0` and
visits `x = 1` after `(1, 1)` only at `(1, 5)` (`j = 2 = 3 - 1`), so no `j ∈ Finset.Icc 1 (3 - 2)`
satisfies `(1, 2 * j + 1) ∈ p.pts`. -/
theorem errata_first_return_upper_bound_counterexample :
    ∃ p ∈ bypassPaths 0 (2 * (3 : ℤ)) 0,
      ∀ j ∈ Finset.Icc 1 (3 - 2), ((1 : ℤ), 2 * (j : ℤ) + 1) ∉ p.pts := by
  let p : CheckerPath :=
    ((((((singletonPath (0, 0)).snocStep (1, 1) isCheckerStep_one_one).snocStep
      (1, 1) isCheckerStep_one_one).snocStep (1, 1) isCheckerStep_one_one).snocStep
      (-1, 1) isCheckerStep_neg_one_one).snocStep (-1, 1) isCheckerStep_neg_one_one).snocStep
      (-1, 1) isCheckerStep_neg_one_one
  refine ⟨p, ?_, ?_⟩
  · rw [mem_bypassPaths, isBypassPath_def]
    refine ⟨by simp [p], by simp [p], by simp [p], ?_⟩
    rintro ⟨a, b⟩ hab ha0 ha6
    simp [p] at hab ha0 ha6
    omega
  · intro j hj
    have hj1 : j = 1 := by
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      omega
    subst hj1
    simp [p]

/-- Sharp repaired existence bound (`article.tex:328`): for every `n ≥ 2` and every path
`p ∈ bypassPaths 0 (2 * n) 0`, there exists an index `j ∈ Finset.Icc 1 (n - 1)` such that
`p` passes through `(1, 2 * j + 1)`. -/
theorem exists_return_index_in_Icc {n : ℕ} (hn : 2 ≤ n) {p : CheckerPath}
    (hp : p ∈ bypassPaths 0 (2 * (n : ℤ)) 0) :
    ∃ j ∈ Finset.Icc 1 (n - 1), ((1 : ℤ), 2 * (j : ℤ) + 1) ∈ p.pts := by
  have hbp := (mem_bypassPaths 0 (2 * (n : ℤ)) 0 p).mp hp
  have hsc : p.stepsCount = 2 * n := by
    have := hbp.stepsCount_eq
    omega
  have hidx_lt : 2 * n - 1 < p.pts.length := by
    rw [p.length_pts_eq, hsc]
    omega
  have hlen1 : 1 < p.pts.length := by
    rw [p.length_pts_eq, hsc]
    omega
  rcases (isBypassPath_iff_getElem 0 (2 * (n : ℤ)) 0 p).mp hbp with ⟨h0, hend, ⟨hk1, hp1⟩, hbyp⟩
  have hstep_end := (p.valid_step (2 * n - 1) (by rw [p.length_pts_eq, hsc]; omega)).fst_cases
  have hlast_eq : p.pts[2 * n - 1 + 1]'(by rw [p.length_pts_eq, hsc]; omega) =
      (0, 2 * (n : ℤ)) := by
    have hidx_eq : 2 * n - 1 + 1 = p.stepsCount := by omega
    simp only [hidx_eq, ← p.endPt_eq_getElem_stepsCount, hend]
  have hp_ge_one : 1 ≤ (p.pts[2 * n - 1]'hidx_lt).1 := by
    have hiff := p.fst_lt_iff_of_forall_ne (a := 1) (b := 2 * n - 1) (x₀ := 0)
      (by omega) hidx_lt fun k hk hak hkb ↦ hbyp k hk (by omega) (by omega)
    have h1 : ¬ (p.pts[1]'hk1).1 < 0 := by rw [hp1]; omega
    have hne : (p.pts[2 * n - 1]'hidx_lt).1 ≠ 0 := hbyp (2 * n - 1) hidx_lt (by omega) (by omega)
    have hge0 : ¬ (p.pts[2 * n - 1]'hidx_lt).1 < 0 := fun h ↦ h1 (hiff.mpr h)
    omega
  have hfst_prev : (p.pts[2 * n - 1]'hidx_lt).1 = 1 := by
    have h1 := congrArg Prod.fst hlast_eq
    simp only [Prod.fst_sub] at hstep_end
    omega
  have hsnd_prev : (p.pts[2 * n - 1]'hidx_lt).2 = 2 * ((n - 1 : ℕ) : ℤ) + 1 := by
    rw [p.pts_snd_eq (2 * n - 1) hidx_lt, h0, zero_add]
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    omega
  refine ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, ?_⟩
  have hpt : p.pts[2 * n - 1]'hidx_lt = (1, 2 * ((n - 1 : ℕ) : ℤ) + 1) :=
    Prod.ext hfst_prev hsnd_prev
  rw [← hpt]
  exact List.getElem_mem hidx_lt

/-- Witnessing that the `(0, 4)` entry `i / (2 * √2)` printed in Figure
(`geogebra-export2222.png`, `article.tex:138–140`) differs from the exact amplitude
`a(0, 4 bypass 0) = 1 / (2 * √2)` given by Definition . -/
theorem bypassAmplitude_zero_four_ne_imag :
    bypassAmplitude 0 4 0 ≠ Complex.I / (2 * (Real.sqrt 2 : ℂ)) := by
  rw [bypassAmplitude_zero_four]
  intro h
  have hden : (2 * (Real.sqrt 2 : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr two_pos)
  have h1 : (1 : ℂ) = Complex.I := by
    field_simp [hden] at h
    exact h
  have hre := congrArg Complex.re h1
  simp at hre

end Papers.arxiv_2204_07861
