module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Dunajski, "Maximising the number of
   regions when embedding a N-cycle graph", arXiv:2208.02324, https://arxiv.org/abs/2208.02324.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_02324.SmallCases

/-!
# Maximal Enclosed Regions of Straight-Line `N`-Cycle Embeddings

Proves the unified main theorem of Adam Dunajski, "Maximising the number of regions
when embedding a N-cycle graph" (`arXiv:2208.02324`), establishing the exact maximal enclosed region
count `f(N)` across all straight-line drawings of `SimpleGraph.cycleGraph N` in `ℂ` for every
`N ≥ 3`, proves `IsGreatest` attainment by simple straight-line drawings, proves that any drawing
with a triple (or higher-multiplicity) interior crossing encloses strictly fewer than
`maxCycleRegions N` regions (together with an explicit regular-`6`-gon triple-crossing witness), and
evaluates the benchmark values `f(5) = 6`, `f(6) = 8`, and `f(10) = 32` highlighted in `main.tex`.

## Main declarations

- Unified maximal enclosed region formula:
  `maxCycleRegions_eq`, `maxCycleRegions_eq_sub`, `maxCycleRegions_eq_real`,
  `exists_optimal_straightLineCycleDrawing`, `isGreatest_enclosedRegionCount`.
- Strict suboptimality of triple crossings and regular-`6`-gon witness:
  `IsStraightLineCycleDrawing.enclosedRegionCount_lt_maxCycleRegions_of_not_isSimple`,
  `IsStraightLineCycleDrawing.isSimpleDrawing_of_enclosedRegionCount_eq_maxCycleRegions`,
  `regularHexagonVertex`, `regularHexagonVertex_def`, `regularHexagonTriplePlacement`,
  `regularHexagonTriplePlacement_def`, `isStraightLineCycleDrawing_regularHexagonTriplePlacement`,
  `zero_mem_triple_inter_regularHexagonTriplePlacement`,
  `not_isSimpleDrawing_regularHexagonTriplePlacement`,
  `enclosedRegionCount_lt_maxCycleRegions_regularHexagonTriplePlacement`.
- Concrete benchmark evaluations:
  `maxCycleRegions_five`, `enclosedRegionCount_oddStarPlacement_five`, `maxCycleRegions_six`,
  `maxCycleRegions_ten`, `enclosedRegionCount_evenOptPlacement_five`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`):
- Lines 62–69: `maxCycleRegions_eq`,
  `maxCycleRegions_eq_sub`, `maxCycleRegions_eq_real`, `exists_optimal_straightLineCycleDrawing`,
  and `isGreatest_enclosedRegionCount`.
- Lines 58 and 122 (triple intersections on regular `N`-gons strictly reduce the number of enclosed
  regions): `IsStraightLineCycleDrawing.enclosedRegionCount_lt_maxCycleRegions_of_not_isSimple`,
  `regularHexagonTriplePlacement`, and
  `enclosedRegionCount_lt_maxCycleRegions_regularHexagonTriplePlacement`.
- Lines 86 and 123–128 (`N = 5` pentagram and `N = 10` arrangement ):
  `maxCycleRegions_five`, `enclosedRegionCount_oddStarPlacement_five`, `maxCycleRegions_ten`, and
  `enclosedRegionCount_evenOptPlacement_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. Unified Main Formula -/

section MainTheorem

/-- **Maximal Enclosed Region Count (, `ℕ` form)**: for every `N ≥ 3`, the maximal
number of bounded enclosed regions of a straight-line drawing of `SimpleGraph.cycleGraph N` in `ℂ`
is `N ^ 2 / 2 - 2 * N + 2` for even `N` and `(N - 1) * (N - 2) / 2` for odd `N`. -/
theorem maxCycleRegions_eq {N : ℕ} (hN : 3 ≤ N) :
    maxCycleRegions N =
      if Even N then N ^ 2 / 2 - 2 * N + 2 else (N - 1) * (N - 2) / 2 := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have ⟨k, hk⟩ := hEven
    have hN4 : 4 ≤ N := by omega
    simp only [hEven, ↓reduceIte]
    exact maxCycleRegions_even hEven hN4
  · have hnotEven : ¬ Even N := Nat.not_even_iff_odd.mpr hOdd
    simp only [hnotEven, ↓reduceIte]
    exact maxCycleRegions_odd hOdd hN

/-- **Maximal Enclosed Region Count (, expanded `ℕ` form)**: for every `N ≥ 3`,
`maxCycleRegions N = if Even N then N ^ 2 / 2 - 2 * N + 2 else (N ^ 2 - 3 * N) / 2 + 1`. -/
theorem maxCycleRegions_eq_sub {N : ℕ} (hN : 3 ≤ N) :
    maxCycleRegions N =
      if Even N then N ^ 2 / 2 - 2 * N + 2 else (N ^ 2 - 3 * N) / 2 + 1 := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have ⟨k, hk⟩ := hEven
    have hN4 : 4 ≤ N := by omega
    simp only [hEven, ↓reduceIte]
    exact maxCycleRegions_even hEven hN4
  · have hnotEven : ¬ Even N := Nat.not_even_iff_odd.mpr hOdd
    simp only [hnotEven, ↓reduceIte]
    exact maxCycleRegions_odd_eq_sub hOdd hN

/-- **Maximal Enclosed Region Count (, `ℝ` polynomial form)**: for every `N ≥ 3`,
`(maxCycleRegions N : ℝ)` equals `(1 / 2) * N ^ 2 - 2 * N + 2` for even `N` and
`(1 / 2) * N ^ 2 - (3 / 2) * N + 1` for odd `N`. -/
theorem maxCycleRegions_eq_real {N : ℕ} (hN : 3 ≤ N) :
    (maxCycleRegions N : ℝ) =
      if Even N then (1 / 2 : ℝ) * (N : ℝ) ^ 2 - 2 * (N : ℝ) + 2
      else (1 / 2 : ℝ) * (N : ℝ) ^ 2 - (3 / 2 : ℝ) * (N : ℝ) + 1 := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have ⟨k, hk⟩ := hEven
    have hN4 : 4 ≤ N := by omega
    simp only [hEven, ↓reduceIte]
    exact maxCycleRegions_even_real hEven hN4
  · have hnotEven : ¬ Even N := Nat.not_even_iff_odd.mpr hOdd
    simp only [hnotEven, ↓reduceIte]
    exact maxCycleRegions_odd_real hOdd hN

/-- For every `N ≥ 3`, there exists a simple straight-line drawing of `cycleGraph N` achieving
`maxCycleRegions N` enclosed regions. -/
theorem exists_optimal_straightLineCycleDrawing {N : ℕ} (hN : 3 ≤ N) :
    ∃ ν : Fin N → ℂ, IsStraightLineCycleDrawing N ν ∧
      (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν) ∧
      enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) = maxCycleRegions N := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have ⟨k, hk⟩ := hEven
    have hN4 : 4 ≤ N := by omega
    obtain ⟨ν, hD, hS, -, -, hF⟩ := exists_even_optimal_drawing hEven hN4
    exact ⟨ν, hD, hS, hF.trans (maxCycleRegions_even hEven hN4).symm⟩
  · exact ⟨oddStarPlacement N, isStraightLineCycleDrawing_oddStarPlacement hOdd hN,
      isSimpleDrawing_oddStarPlacement hOdd hN,
      (enclosedRegionCount_oddStarPlacement hOdd hN).trans (maxCycleRegions_odd hOdd hN).symm⟩

/-- `maxCycleRegions N` is the greatest element (`IsGreatest`) of the set of enclosed region counts
realized by straight-line drawings of `cycleGraph N` in `ℂ` for every `N ≥ 3`. -/
theorem isGreatest_enclosedRegionCount {N : ℕ} (hN : 3 ≤ N) :
    IsGreatest {F : ℕ | ∃ ν : Fin N → ℂ, IsStraightLineCycleDrawing N ν ∧
      enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) = F} (maxCycleRegions N) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ν, hD, -, hF⟩ := exists_optimal_straightLineCycleDrawing hN
    exact ⟨ν, hD, hF⟩
  · rintro _ ⟨ν, hD, rfl⟩
    exact hD.le_maxCycleRegions'

end MainTheorem

/-! ### 2. Strict Suboptimality of Triple Crossings and Regular-`6`-gon Witness -/

section TripleCrossings

/-- **Strict Suboptimality of Triple Crossings** (`main.tex:58, 122`): any straight-line drawing of
`cycleGraph N` (`N ≥ 3`) with a triple (or higher-multiplicity) interior crossing encloses strictly
fewer than `maxCycleRegions N` bounded regions. -/
theorem IsStraightLineCycleDrawing.enclosedRegionCount_lt_maxCycleRegions_of_not_isSimple {N : ℕ}
    {ν : Fin N → ℂ} (hD : IsStraightLineCycleDrawing N ν)
    (hnot : ¬ (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν)) :
    enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) < maxCycleRegions N := by
  have hlt := hD.enclosedRegionCount_add_lt_intersectingEdgePairs_of_not_isSimple hnot
  have hN := hD.three_le
  rcases Nat.even_or_odd N with hEven | hOdd
  · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hEven
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    have hinter := ncard_intersectingEdgePairs_le_of_even hD ⟨m + 2, by omega⟩ (by omega)
    have hinter' : 2 * (intersectingEdgePairs (2 * (m + 2)) ν).ncard ≤
        2 * (2 * m ^ 2 + 6 * m + 5) := by
      have hmul : (2 * (m + 2)) * (2 * (m + 2) - 2) + 2 = 2 * (2 * m ^ 2 + 6 * m + 5) := by
        rw [show 2 * (m + 2) - 2 = 2 * m + 2 by omega]; ring
      linarith
    have hmax := maxCycleRegions_even (N := 2 * (m + 2)) ⟨m + 2, by omega⟩ (by omega)
    have hpow : (2 * (m + 2)) ^ 2 / 2 = 2 * (m + 2) ^ 2 := by
      rw [show (2 * (m + 2)) ^ 2 = 2 * (2 * (m + 2) ^ 2) by ring,
        Nat.mul_div_cancel_left _ (by omega)]
    have hsub : 2 * (m + 2) ^ 2 - 2 * (2 * (m + 2)) = 2 * m ^ 2 + 4 * m := by
      have h1 : 2 * (m + 2) ^ 2 = (2 * m ^ 2 + 4 * m) + 2 * (2 * (m + 2)) := by ring
      omega
    rw [hmax, hpow, hsub]
    omega
  · have hI := hD.ncard_intersectingEdgePairs_le
    have hmax := maxCycleRegions_odd hOdd hN
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 3 := ⟨N - 3, by omega⟩
    rw [Nat.choose_two_right, show m + 3 - 1 = m + 2 from rfl] at hI
    rw [hmax, show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl]
    have hdiv1 : (m + 3) * (m + 2) / 2 * 2 = (m + 3) * (m + 2) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [show (r + r + 3) * (r + r + 2) = 2 * ((r + r + 3) * (r + 1)) by ring,
          Nat.mul_div_cancel_left _ (by omega)]; ring
      · rw [show (2 * r + 1 + 3) * (2 * r + 1 + 2) = 2 * ((r + 2) * (2 * r + 3)) by ring,
          Nat.mul_div_cancel_left _ (by omega)]; ring
    have hdiv2 : (m + 2) * (m + 1) / 2 * 2 = (m + 2) * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [show (r + r + 2) * (r + r + 1) = 2 * ((r + 1) * (r + r + 1)) by ring,
          Nat.mul_div_cancel_left _ (by omega)]; ring
      · rw [show (2 * r + 1 + 2) * (2 * r + 1 + 1) = 2 * ((2 * r + 3) * (r + 1)) by ring,
          Nat.mul_div_cancel_left _ (by omega)]; ring
    have hrel : (m + 3) * (m + 2) = (m + 2) * (m + 1) + 2 * (m + 2) := by ring
    omega

/-- Every region-maximizing straight-line drawing of `cycleGraph N` is simple (free of triple
interior crossings). -/
theorem IsStraightLineCycleDrawing.isSimpleDrawing_of_enclosedRegionCount_eq_maxCycleRegions
    {N : ℕ} {ν : Fin N → ℂ} (hD : IsStraightLineCycleDrawing N ν)
    (hopt : enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) = maxCycleRegions N) :
    (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν) := by
  by_contra hnot
  exact (hD.enclosedRegionCount_lt_maxCycleRegions_of_not_isSimple hnot).ne hopt

/-- `m`-th vertex `exp(2πi m / 6)` of the regular `6`-gon on the unit circle `S¹ ⊆ ℂ`. -/
noncomputable def regularHexagonVertex (m : ℕ) : ℂ :=
  Complex.exp ((((m : ℝ) * (2 * Real.pi / 6) : ℝ) : ℂ) * Complex.I)

/-- Definitional expansion of `regularHexagonVertex`. -/
theorem regularHexagonVertex_def (m : ℕ) :
    regularHexagonVertex m =
      Complex.exp ((((m : ℝ) * (2 * Real.pi / 6) : ℝ) : ℂ) * Complex.I) := by
  rfl

private lemma norm_regularHexagonVertex (m : ℕ) : ‖regularHexagonVertex m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma regularHexagonVertex_add_three (m : ℕ) :
    regularHexagonVertex (m + 3) = -regularHexagonVertex m := by
  rw [regularHexagonVertex_def, regularHexagonVertex_def]
  have harg : ((((m + 3 : ℕ) : ℝ) * (2 * Real.pi / 6) : ℝ) : ℂ) * Complex.I =
      (((m : ℝ) * (2 * Real.pi / 6) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma regularHexagonVertex_injOn {a b : ℕ} (ha : a < 6) (hb : b < 6)
    (heq : regularHexagonVertex a = regularHexagonVertex b) : a = b := by
  rw [regularHexagonVertex_def, regularHexagonVertex_def,
    Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨n, hn⟩ := heq
  have him := congrArg Complex.im hn
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, Complex.re_ofNat, Complex.im_ofNat] at him
  have hpi : (0 : ℝ) < 2 * Real.pi / 6 := div_pos Real.two_pi_pos (by norm_num)
  have hsub : ((a : ℝ) - (b : ℝ)) * (2 * Real.pi / 6) =
      ((n : ℝ) * 6) * (2 * Real.pi / 6) := by
    calc ((a : ℝ) - (b : ℝ)) * (2 * Real.pi / 6)
        = (a : ℝ) * (2 * Real.pi / 6) - (b : ℝ) * (2 * Real.pi / 6) := by ring
      _ = (n : ℝ) * (2 * Real.pi) := by linarith
      _ = ((n : ℝ) * 6) * (2 * Real.pi / 6) := by ring
  have hab_int : (a : ℤ) - (b : ℤ) = n * 6 := by
    exact_mod_cast mul_right_cancel₀ hpi.ne' hsub
  omega

/-- Explicit `6`-cycle corner placement `[0, 3, 1, 4, 2, 5]` on the vertices of the regular `6`-gon
whose three diameter edges `s(0, 1)`, `s(2, 3)`, and `s(4, 5)` meet in a triple crossing at `0`. -/
noncomputable def regularHexagonTriplePlacement : Fin 6 → ℂ
  | 0 => regularHexagonVertex 0
  | 1 => regularHexagonVertex 3
  | 2 => regularHexagonVertex 1
  | 3 => regularHexagonVertex 4
  | 4 => regularHexagonVertex 2
  | 5 => regularHexagonVertex 5

/-- Definitional expansion of `regularHexagonTriplePlacement`. -/
theorem regularHexagonTriplePlacement_def :
    regularHexagonTriplePlacement = fun
      | 0 => regularHexagonVertex 0
      | 1 => regularHexagonVertex 3
      | 2 => regularHexagonVertex 1
      | 3 => regularHexagonVertex 4
      | 4 => regularHexagonVertex 2
      | 5 => regularHexagonVertex 5 := by
  rfl

private lemma norm_regularHexagonTriplePlacement (i : Fin 6) :
    ‖regularHexagonTriplePlacement i‖ = 1 := by
  fin_cases i <;> exact norm_regularHexagonVertex _

private lemma injective_regularHexagonTriplePlacement :
    Injective regularHexagonTriplePlacement := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [regularHexagonTriplePlacement] at hij <;>
    first
    | rfl
    | (exfalso; have := regularHexagonVertex_injOn (by omega) (by omega) hij; omega)

/-- `regularHexagonTriplePlacement` is a valid straight-line drawing of `cycleGraph 6` with corners
on the regular `6`-gon. -/
theorem isStraightLineCycleDrawing_regularHexagonTriplePlacement :
    IsStraightLineCycleDrawing 6 regularHexagonTriplePlacement :=
  isStraightLineCycleDrawing_of_norm_eq_one (by omega) injective_regularHexagonTriplePlacement
    norm_regularHexagonTriplePlacement

private lemma zero_mem_openEdgeSegment_antipodal {u v : Fin 6}
    (hanti : regularHexagonTriplePlacement v = -regularHexagonTriplePlacement u) :
    (0 : ℂ) ∈ openEdgeSegment regularHexagonTriplePlacement s(u, v) := by
  rw [openEdgeSegment_mk, openSegment_eq_image_lineMap]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module, hanti, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- The origin `0 : ℂ` lies in the open interiors of all three diameter cycle edges `s(0, 1)`,
`s(2, 3)`, and `s(4, 5)` of `regularHexagonTriplePlacement`. -/
theorem zero_mem_triple_inter_regularHexagonTriplePlacement :
    (0 : ℂ) ∈ openEdgeSegment regularHexagonTriplePlacement s(0, 1) ∧
      (0 : ℂ) ∈ openEdgeSegment regularHexagonTriplePlacement s(2, 3) ∧
      (0 : ℂ) ∈ openEdgeSegment regularHexagonTriplePlacement s(4, 5) :=
  ⟨zero_mem_openEdgeSegment_antipodal (regularHexagonVertex_add_three 0),
    zero_mem_openEdgeSegment_antipodal (regularHexagonVertex_add_three 1),
    zero_mem_openEdgeSegment_antipodal (regularHexagonVertex_add_three 2)⟩

/-- `regularHexagonTriplePlacement` has a triple interior crossing and is therefore not a simple
drawing (`main.tex:58`). -/
theorem not_isSimpleDrawing_regularHexagonTriplePlacement :
    ¬ (cycleGraph 6).IsSimpleDrawing regularHexagonTriplePlacement
        (straightLineArc regularHexagonTriplePlacement) := by
  intro hS
  have h1 : (cycleGraph 6).Adj 0 1 := by decide
  have h2 : (cycleGraph 6).Adj 2 3 := by decide
  have h3 : (cycleGraph 6).Adj 4 5 := by decide
  have hempty := (isSimpleDrawing_iff.mp hS).2.2 h1 h2 h3 (by decide) (by decide) (by decide)
  obtain ⟨hz1, hz2, hz3⟩ := zero_mem_triple_inter_regularHexagonTriplePlacement
  rw [openEdgeSegment_mk, ← straightLineArc_image_Ioo regularHexagonTriplePlacement h1] at hz1
  rw [openEdgeSegment_mk, ← straightLineArc_image_Ioo regularHexagonTriplePlacement h2] at hz2
  rw [openEdgeSegment_mk, ← straightLineArc_image_Ioo regularHexagonTriplePlacement h3] at hz3
  have hmem : (0 : ℂ) ∈
      (straightLineArc regularHexagonTriplePlacement h1 '' Ioo (0 : I) 1) ∩
      (straightLineArc regularHexagonTriplePlacement h2 '' Ioo (0 : I) 1) ∩
      (straightLineArc regularHexagonTriplePlacement h3 '' Ioo (0 : I) 1) :=
    ⟨⟨hz1, hz2⟩, hz3⟩
  rw [hempty] at hmem
  exact hmem

/-- Because of its triple crossing at `0`, `regularHexagonTriplePlacement` encloses strictly fewer
than `maxCycleRegions 6` bounded regions (`main.tex:58`). -/
theorem enclosedRegionCount_lt_maxCycleRegions_regularHexagonTriplePlacement :
    enclosedRegionCount (cycleGraph 6) regularHexagonTriplePlacement
      (straightLineArc regularHexagonTriplePlacement) < maxCycleRegions 6 := by
  have hD := isStraightLineCycleDrawing_regularHexagonTriplePlacement
  exact hD.enclosedRegionCount_lt_maxCycleRegions_of_not_isSimple
    not_isSimpleDrawing_regularHexagonTriplePlacement

end TripleCrossings

/-! ### 3. Concrete Benchmark Values Highlighted in `main.tex` (`N = 5, 6, 10`) -/

section Benchmarks

/-- Exact value `f(5) = 6` for the pentagram `5`-cycle (`main.tex:86`). -/
theorem maxCycleRegions_five : maxCycleRegions 5 = 6 := by
  simpa using maxCycleRegions_odd (N := 5) ⟨2, rfl⟩ (by omega)

/-- The pentagram construction `oddStarPlacement 5` encloses `6` bounded regions (`main.tex:86`). -/
theorem enclosedRegionCount_oddStarPlacement_five :
    enclosedRegionCount (cycleGraph 5) (oddStarPlacement 5)
      (straightLineArc (oddStarPlacement 5)) = 6 := by
  simpa using enclosedRegionCount_oddStarPlacement (N := 5) ⟨2, rfl⟩ (by omega)

/-- Exact value `f(6) = 8`. -/
theorem maxCycleRegions_six : maxCycleRegions 6 = 8 := by
  simpa using maxCycleRegions_even (N := 6) ⟨3, rfl⟩ (by omega)

/-- Exact value `f(10) = 32` (`main.tex:123–128`). -/
theorem maxCycleRegions_ten : maxCycleRegions 10 = 32 := by
  simpa using maxCycleRegions_even (N := 10) ⟨5, rfl⟩ (by omega)

/-- The `N = 10` (`k = 5`) arrangement `evenOptPlacement 5 (by omega)` encloses `32` bounded
regions (`main.tex:123–128`). -/
theorem enclosedRegionCount_evenOptPlacement_five :
    enclosedRegionCount (cycleGraph 10) (evenOptPlacement 5 (by omega))
      (straightLineArc (evenOptPlacement 5 (by omega))) = 32 := by
  simpa using enclosedRegionCount_evenOptPlacement 5 (by omega)

end Benchmarks

end Papers.arxiv_2208_02324

end
