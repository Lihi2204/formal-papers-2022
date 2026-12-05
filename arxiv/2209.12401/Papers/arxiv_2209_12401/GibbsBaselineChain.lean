module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Cao, Benjamin Lu Davis, Wanchaloem
   Wunkaew, Xinyu Chang, "Elevator Optimization: Application of Spatial Process and Gibbs Random
   Field Approaches for Dumbwaiter Modeling and Multi-Dumbwaiter Systems", arXiv:2209.12401,
   https://arxiv.org/abs/2209.12401v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12401.Defs
public import PaperLib.Probability.MarkovChain.HarmonicHittingTime
public import PaperLib.Probability.MarkovChain.KernelInterop.MatrixKernelEquiv
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Markov Chain Baseline Model and First Hitting Times

Formalizes Sections 6.1–6.2 (`Gibbs Random Field Approach — Notations and Baseline model`,
`main.tex:294-330`) of Cao, Davis, Wunkaew, and Chang (`arXiv:2209.12401`) on canonical
`Mathlib`, `TauCeti`, and `PaperLib` Markov-chain carriers:
- the `N`-floor reflective nearest-neighbor elevator transition matrix
  `IsBaselineElevatorMatrix` (`Papers.arxiv_2209_12401.Defs`), interior and boundary
  transition-probability sum identities, multi-step reachability along shortest paths, and
  canonical `Matrix.IsIrreducible` irreducibility (`main.tex:327`);
- finiteness and harmonic Poisson-equation identification of `Matrix.meanSetHittingTime` via
  `Matrix.IsHarmonicHittingTime`, together with the canonical Ionescu–Tulcea path law
  `baselineMarkovLaw` and `ProbabilityTheory.hittingAfter` integral representation;
- a concrete symmetric lazy reflective random walk witness `uniformReflectiveTransitionMatrix`
  for all `1 ≤ N`, closed-form 2-floor expected hitting times `twoFloor_expectedHittingTime`
  (`main.tex:329`), and 2- and 3-floor non-vacuity witnesses `twoFloor_uniformReflective_witness`
  and `threeFloor_uniformReflective_witness`.

## Main declarations

- `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.numFloors_pos`,
  `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.isStochasticMatrix`,
  `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.eq_zero_of_one_lt_dist`,
  `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.pos_of_dist_eq_one`: projections for the
  baseline `N`-floor reflective elevator transition matrix.
- `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.interior_step_sum_eq_one`,
  `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.reflective_bottom_sum_eq_one`,
  `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.reflective_top_sum_eq_one`: interior and
  reflective boundary transition probability identities (`main.tex:323-324`).
- `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.pos_pow_natAbs_sub`,
  `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.isIrreducible`: shortest-path reachability
  and canonical irreducibility (`main.tex:327`).
- `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.meanHittingTime_ne_top`,
  `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.isHarmonicHittingTime_toReal`,
  `Papers.arxiv_2209_12401.IsBaselineElevatorMatrix.meanHittingTime_eq_ofReal`: finiteness and
  harmonic system characterization of expected first hitting times (`main.tex:307-312`).
- `Papers.arxiv_2209_12401.baselineMarkovLaw`,
  `Papers.arxiv_2209_12401.isProbabilityMeasure_baselineMarkovLaw`,
  `Papers.arxiv_2209_12401.baselineMeanHittingTime_eq_lintegral_hittingAfter`: canonical path
  measure and `ProbabilityTheory.hittingAfter` integral identity.
- `Papers.arxiv_2209_12401.uniformReflectiveTransitionMatrix`,
  `Papers.arxiv_2209_12401.isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix`,
  `Papers.arxiv_2209_12401.twoFloor_expectedHittingTime`,
  `Papers.arxiv_2209_12401.twoFloor_uniformReflective_witness`,
  `Papers.arxiv_2209_12401.threeFloor_uniformReflective_witness`: symmetric reflective walk
  witness, analytical 2-floor hitting times (`main.tex:329`), and 3-floor interior witness.

## Source correspondence

`main.tex` (`arXiv:2209.12401`):
- Section 6.1 (`main.tex:307-312`, Notations): `IsBaselineElevatorMatrix.meanHittingTime_ne_top`,
  `IsBaselineElevatorMatrix.isHarmonicHittingTime_toReal`,
  `IsBaselineElevatorMatrix.meanHittingTime_eq_ofReal`, `baselineMarkovLaw`,
  `baselineMeanHittingTime_eq_lintegral_hittingAfter`.
- Section 6.2 (`main.tex:313-330`, Baseline model): `IsBaselineElevatorMatrix.numFloors_pos`,
  `IsBaselineElevatorMatrix.isStochasticMatrix`,
  `IsBaselineElevatorMatrix.eq_zero_of_one_lt_dist`,
  `IsBaselineElevatorMatrix.pos_of_dist_eq_one`,
  `IsBaselineElevatorMatrix.interior_step_sum_eq_one`,
  `IsBaselineElevatorMatrix.reflective_bottom_sum_eq_one`,
  `IsBaselineElevatorMatrix.reflective_top_sum_eq_one`,
  `IsBaselineElevatorMatrix.pos_pow_natAbs_sub`, `IsBaselineElevatorMatrix.isIrreducible`,
  `uniformReflectiveTransitionMatrix`, `twoFloor_expectedHittingTime`,
  `twoFloor_uniformReflective_witness`, `threeFloor_uniformReflective_witness`.
-/

public section

namespace Papers.arxiv_2209_12401

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Section 6.2: Baseline `N`-Floor Reflective Nearest-Neighbor Elevator Chain -/

section BaselineElevatorChain

/-- Number of floors `N` is strictly positive (`main.tex:316`). -/
theorem IsBaselineElevatorMatrix.numFloors_pos {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P) :
    0 < N :=
  ((isBaselineElevatorMatrix_iff P).mp hP).1

/-- Transition matrix `P` is row-stochastic (`main.tex:318`). -/
theorem IsBaselineElevatorMatrix.isStochasticMatrix {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P) :
    ProbabilityTheory.IsStochasticMatrix P :=
  ((isBaselineElevatorMatrix_iff P).mp hP).2.1

/-- Reflective boundaries and single-step adjacency: `P_{a, b} = 0` whenever `|b - a| > 1`
(`main.tex:322-324`). -/
theorem IsBaselineElevatorMatrix.eq_zero_of_one_lt_dist {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P)
    {a b : Fin N} (hab : 1 < Int.natAbs ((b : ℤ) - (a : ℤ))) :
    P a b = 0 :=
  ((isBaselineElevatorMatrix_iff P).mp hP).2.2.1 a b hab

/-- Adjacent-floor transitions are strictly positive: `P_{a, b} > 0` whenever `|b - a| = 1`
(`main.tex:327`). -/
theorem IsBaselineElevatorMatrix.pos_of_dist_eq_one {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P)
    {a b : Fin N} (hab : Int.natAbs ((b : ℤ) - (a : ℤ)) = 1) :
    0 < P a b :=
  ((isBaselineElevatorMatrix_iff P).mp hP).2.2.2 a b hab

/-- Interior floor transition sum (`main.tex:324`): for any interior floor `x` (`1 ≤ x` and
`x + 1 < N`), `P_{x, x-1} + P_{x, x} + P_{x, x+1} = 1`. -/
theorem IsBaselineElevatorMatrix.interior_step_sum_eq_one {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P)
    (x : Fin N) (hx0 : 0 < (x : ℕ)) (hxN : (x : ℕ) + 1 < N) :
    P x ⟨(x : ℕ) - 1, by omega⟩ + P x x + P x ⟨(x : ℕ) + 1, hxN⟩ = 1 := by
  let xm : Fin N := ⟨(x : ℕ) - 1, by omega⟩
  let xp : Fin N := ⟨(x : ℕ) + 1, hxN⟩
  have hrow := hP.isStochasticMatrix.row_sum x
  have hsub : ({xm, x, xp} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ b ∈ (Finset.univ : Finset (Fin N)),
      b ∉ ({xm, x, xp} : Finset (Fin N)) → P x b = 0 := by
    intro b _ hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hb
    dsimp only [xm, xp] at hb
    refine hP.eq_zero_of_one_lt_dist ?_
    omega
  rw [← Finset.sum_subset hsub hzero] at hrow
  have hne1 : xm ≠ x := fun h ↦ by have := congrArg Fin.val h; dsimp only [xm] at this; omega
  have hne2 : xm ≠ xp := fun h ↦ by have := congrArg Fin.val h; dsimp only [xm, xp] at this; omega
  have hne3 : x ≠ xp := fun h ↦ by have := congrArg Fin.val h; dsimp only [xp] at this; omega
  have hnotmem1 : xm ∉ ({x, xp} : Finset (Fin N)) := by simp [hne1, hne2]
  have hnotmem2 : x ∉ ({xp} : Finset (Fin N)) := by simp [hne3]
  rw [Finset.sum_insert hnotmem1, Finset.sum_insert hnotmem2, Finset.sum_singleton] at hrow
  linarith

/-- Reflective bottom boundary sum (`main.tex:323`): for `2 ≤ N`, `P_{0, 0} + P_{0, 1} = 1`. -/
theorem IsBaselineElevatorMatrix.reflective_bottom_sum_eq_one {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P) (hN : 2 ≤ N) :
    P ⟨0, by omega⟩ ⟨0, by omega⟩ + P ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
  let f0 : Fin N := ⟨0, by omega⟩
  let f1 : Fin N := ⟨1, by omega⟩
  have hrow := hP.isStochasticMatrix.row_sum f0
  have hzero : ∀ b ∈ (Finset.univ : Finset (Fin N)),
      b ∉ ({f0, f1} : Finset (Fin N)) → P f0 b = 0 := by
    intro b _ hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hb
    dsimp only [f0, f1] at hb
    refine hP.eq_zero_of_one_lt_dist ?_
    dsimp only [f0]
    omega
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero] at hrow
  have hne : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  rw [Finset.sum_pair hne] at hrow
  exact hrow

/-- Reflective top boundary sum (`main.tex:323`): for `2 ≤ N`,
`P_{N-1, N-2} + P_{N-1, N-1} = 1`. -/
theorem IsBaselineElevatorMatrix.reflective_top_sum_eq_one {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P) (hN : 2 ≤ N) :
    P ⟨N - 1, by omega⟩ ⟨N - 2, by omega⟩ + P ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ = 1 := by
  let ft : Fin N := ⟨N - 1, by omega⟩
  let fp : Fin N := ⟨N - 2, by omega⟩
  have hrow := hP.isStochasticMatrix.row_sum ft
  have hzero : ∀ b ∈ (Finset.univ : Finset (Fin N)),
      b ∉ ({fp, ft} : Finset (Fin N)) → P ft b = 0 := by
    intro b _ hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hb
    dsimp only [fp, ft] at hb
    refine hP.eq_zero_of_one_lt_dist ?_
    dsimp only [ft]
    omega
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero] at hrow
  have hne : fp ≠ ft := fun h ↦ by have := congrArg Fin.val h; dsimp only [fp, ft] at this; omega
  rw [Finset.sum_pair hne] at hrow
  exact hrow

private theorem pow_nonneg_of_isStochasticMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) :
    ∀ (d : ℕ) (x y : S), 0 ≤ (P ^ d) x y
  | 0, x, y => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | d + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦
      mul_nonneg (pow_nonneg_of_isStochasticMatrix hP d x z) (hP.nonneg z y)

/-- Multi-step reachability along shortest paths: `(P ^ |b - a|)_{a, b} > 0` for all floors
`a, b : Fin N`. -/
theorem IsBaselineElevatorMatrix.pos_pow_natAbs_sub {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P) :
    ∀ (d : ℕ) (a b : Fin N), Int.natAbs ((b : ℤ) - (a : ℤ)) = d → 0 < (P ^ d) a b
  | 0, a, b, hd => by
    have hab : a = b := by
      ext
      omega
    subst hab
    simp
  | d + 1, a, b, hd => by
    rw [pow_succ', Matrix.mul_apply]
    have hlt_or_gt : (a : ℕ) < (b : ℕ) ∨ (b : ℕ) < (a : ℕ) := by omega
    rcases hlt_or_gt with hlt | hgt
    · let c : Fin N := ⟨(a : ℕ) + 1, by omega⟩
      have h1 : 0 < P a c := hP.pos_of_dist_eq_one (by dsimp only [c]; omega)
      have h2 : 0 < (P ^ d) c b :=
        hP.pos_pow_natAbs_sub d c b (by dsimp only [c]; omega)
      have hterm : 0 < P a c * (P ^ d) c b := mul_pos h1 h2
      have hle : P a c * (P ^ d) c b ≤ ∑ z : Fin N, P a z * (P ^ d) z b :=
        Finset.single_le_sum
          (fun z _ ↦ mul_nonneg (hP.isStochasticMatrix.nonneg a z)
            (pow_nonneg_of_isStochasticMatrix hP.isStochasticMatrix d z b))
          (Finset.mem_univ c)
      linarith
    · let c : Fin N := ⟨(a : ℕ) - 1, by omega⟩
      have h1 : 0 < P a c := hP.pos_of_dist_eq_one (by dsimp only [c]; omega)
      have h2 : 0 < (P ^ d) c b :=
        hP.pos_pow_natAbs_sub d c b (by dsimp only [c]; omega)
      have hterm : 0 < P a c * (P ^ d) c b := mul_pos h1 h2
      have hle : P a c * (P ^ d) c b ≤ ∑ z : Fin N, P a z * (P ^ d) z b :=
        Finset.single_le_sum
          (fun z _ ↦ mul_nonneg (hP.isStochasticMatrix.nonneg a z)
            (pow_nonneg_of_isStochasticMatrix hP.isStochasticMatrix d z b))
          (Finset.mem_univ c)
      linarith

/-- **Irreducibility Theorem (`main.tex:327`)**: every baseline `N`-floor reflective elevator
transition matrix is irreducible in the canonical sense `Matrix.IsIrreducible`. -/
theorem IsBaselineElevatorMatrix.isIrreducible {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P) :
    P.IsIrreducible := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hP.numFloors_pos
  rw [Matrix.isIrreducible_iff_exists_pow_pos]
  · intro a b
    by_cases hab : a = b
    · subst hab
      by_cases hN1 : N = 1
      · subst hN1
        rw [Subsingleton.elim a 0]
        refine ⟨1, Nat.one_pos, ?_⟩
        have hrow := hP.isStochasticMatrix.row_sum 0
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hrow
        simp [hrow]
      · have hN2 : 2 ≤ N := by have := hP.numFloors_pos; omega
        have hex_adj : ∃ c : Fin N,
            Int.natAbs ((c : ℤ) - (a : ℤ)) = 1 ∧ Int.natAbs ((a : ℤ) - (c : ℤ)) = 1 := by
          by_cases ha0 : (a : ℕ) = 0
          · exact ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
          · exact ⟨⟨(a : ℕ) - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
        obtain ⟨c, hac, hca⟩ := hex_adj
        refine ⟨2, by decide, ?_⟩
        rw [pow_two, Matrix.mul_apply]
        have hterm : 0 < P a c * P c a :=
          mul_pos (hP.pos_of_dist_eq_one hac) (hP.pos_of_dist_eq_one hca)
        have hle : P a c * P c a ≤ ∑ z : Fin N, P a z * P z a :=
          Finset.single_le_sum
            (fun z _ ↦ mul_nonneg (hP.isStochasticMatrix.nonneg a z)
              (hP.isStochasticMatrix.nonneg z a))
            (Finset.mem_univ c)
        linarith
    · have hpos : 0 < Int.natAbs ((b : ℤ) - (a : ℤ)) := by
        have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
        omega
      exact ⟨Int.natAbs ((b : ℤ) - (a : ℤ)), hpos, hP.pos_pow_natAbs_sub _ a b rfl⟩
  · exact fun i j ↦ hP.isStochasticMatrix.nonneg i j

/-! ### Section 6.1: Expected First Hitting Times and Canonical Path Law -/

/-- Finiteness of the extended-real expected first hitting time `P.meanSetHittingTime` to any
target floor `target : Fin N` from any initial floor `x : Fin N` (`main.tex:307-312`). -/
theorem IsBaselineElevatorMatrix.meanHittingTime_ne_top {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P) (target x : Fin N) :
    P.meanSetHittingTime hP.isStochasticMatrix {target} x ≠ ⊤ :=
  hP.isIrreducible.meanSetHittingTime_ne_top hP.isStochasticMatrix
    (Set.singleton_nonempty target) x

/-- The real-valued expected first hitting time vector `x ↦ (𝔼_x[τ_{target}]).toReal` solves the
harmonic Poisson linear system `Matrix.IsHarmonicHittingTime P {target}` (`main.tex:307-312`). -/
theorem IsBaselineElevatorMatrix.isHarmonicHittingTime_toReal {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P) (target : Fin N) :
    Matrix.IsHarmonicHittingTime P {target}
      (fun x ↦ (P.meanSetHittingTime hP.isStochasticMatrix {target} x).toReal) :=
  hP.isIrreducible.isHarmonicHittingTime_toReal_meanSetHittingTime hP.isStochasticMatrix
    (Set.singleton_nonempty target)

/-- Any solution `h : Fin N → ℝ` to `Matrix.IsHarmonicHittingTime P {target}` identifies the
expected first hitting time
`P.meanSetHittingTime hP.isStochasticMatrix {target} x =
  ENNReal.ofReal (h x)` (`main.tex:307-312`). -/
theorem IsBaselineElevatorMatrix.meanHittingTime_eq_ofReal {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P)
    {target : Fin N} {h : Fin N → ℝ}
    (hh : Matrix.IsHarmonicHittingTime P {target} h) (x : Fin N) :
    P.meanSetHittingTime hP.isStochasticMatrix {target} x = ENNReal.ofReal (h x) :=
  hP.isIrreducible.meanSetHittingTime_eq_ofReal_of_isHarmonicHittingTime hP.isStochasticMatrix hh x

/-- Canonical discrete-time Markov chain trajectory law on `ℕ → Fin N` started at floor `x`
with transition matrix `P` (`main.tex:296-306`). -/
noncomputable def baselineMarkovLaw {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsBaselineElevatorMatrix P) (x : Fin N) : Measure (ℕ → Fin N) :=
  let _ : IsMarkovKernel (MarkovKernelInterop.stochasticMatrixToKernel P) :=
    MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hP.isStochasticMatrix
  TauCeti.Probability.markovChainLaw (Measure.dirac x)
    (MarkovKernelInterop.stochasticMatrixToKernel P)

theorem baselineMarkovLaw_def {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsBaselineElevatorMatrix P) (x : Fin N) :
    baselineMarkovLaw hP x =
      let _ : IsMarkovKernel (MarkovKernelInterop.stochasticMatrixToKernel P) :=
        MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hP.isStochasticMatrix
      TauCeti.Probability.markovChainLaw (Measure.dirac x)
        (MarkovKernelInterop.stochasticMatrixToKernel P) := by
  unfold baselineMarkovLaw; rfl

/-- The canonical path measure `baselineMarkovLaw hP x` is a probability measure. -/
theorem isProbabilityMeasure_baselineMarkovLaw {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsBaselineElevatorMatrix P) (x : Fin N) :
    IsProbabilityMeasure (baselineMarkovLaw hP x) := by
  rw [baselineMarkovLaw_def]
  let _ : IsMarkovKernel (MarkovKernelInterop.stochasticMatrixToKernel P) :=
    MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hP.isStochasticMatrix
  infer_instance

/-- Identification of the matrix mean hitting time `P.meanSetHittingTime` with the Lebesgue
integral of `ProbabilityTheory.hittingAfter` under `baselineMarkovLaw hP x`
(`main.tex:307-312`). -/
theorem baselineMeanHittingTime_eq_lintegral_hittingAfter {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P) (target x : Fin N) :
    P.meanSetHittingTime hP.isStochasticMatrix {target} x =
      ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {target} 0 ω)
        ∂baselineMarkovLaw hP x := by
  rw [Matrix.meanSetHittingTime_eq_kernel]
  have hker :
      rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix) =
        MarkovKernelInterop.stochasticMatrixToKernel P := by
    simpa using
      (MarkovKernelInterop.stochasticMatrixToKernel_eq_rowStochastic_toKernel
        (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)).symm
  simp only [hker]
  let _ : IsMarkovKernel (MarkovKernelInterop.stochasticMatrixToKernel P) :=
    MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hP.isStochasticMatrix
  rw [Kernel.meanSetHittingTime_def, baselineMarkovLaw_def]

/-! ### Symmetric Reflective Witness and 2-Floor Analytical Hitting Times (`main.tex:329`) -/

/-- Concrete symmetric lazy reflective random walk transition matrix on `N` floors (`1 ≤ N`):
probability `1/2` to stay or step inward at the boundaries `0` and `N - 1`, and `1/3` each to
step down, stay, or step up at interior floors. -/
noncomputable def uniformReflectiveTransitionMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun a b ↦
    if N = 1 then 1
    else if Int.natAbs ((b : ℤ) - (a : ℤ)) ≤ 1 then
      if (a : ℕ) = 0 ∨ (a : ℕ) = N - 1 then 1 / 2 else 1 / 3
    else 0

theorem uniformReflectiveTransitionMatrix_def (N : ℕ) :
    uniformReflectiveTransitionMatrix N = fun (a b : Fin N) ↦
      if N = 1 then 1
      else if Int.natAbs ((b : ℤ) - (a : ℤ)) ≤ 1 then
        if (a : ℕ) = 0 ∨ (a : ℕ) = N - 1 then 1 / 2 else 1 / 3
      else 0 := by
  unfold uniformReflectiveTransitionMatrix; rfl

@[simp]
theorem uniformReflectiveTransitionMatrix_apply (N : ℕ) (a b : Fin N) :
    uniformReflectiveTransitionMatrix N a b =
      if N = 1 then 1
      else if Int.natAbs ((b : ℤ) - (a : ℤ)) ≤ 1 then
        if (a : ℕ) = 0 ∨ (a : ℕ) = N - 1 then 1 / 2 else 1 / 3
      else 0 := by
  unfold uniformReflectiveTransitionMatrix; rfl

/-- Non-vacuity witness: for every building with `1 ≤ N` floors,
`uniformReflectiveTransitionMatrix N` satisfies `IsBaselineElevatorMatrix`. -/
theorem isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix {N : ℕ} (hN : 1 ≤ N) :
    IsBaselineElevatorMatrix (uniformReflectiveTransitionMatrix N) := by
  rw [isBaselineElevatorMatrix_iff]
  refine ⟨by omega, ⟨fun a b ↦ ?_, fun a ↦ ?_⟩, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · simp only [uniformReflectiveTransitionMatrix_apply]
    by_cases h1 : N = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : Int.natAbs ((b : ℤ) - (a : ℤ)) ≤ 1
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (a : ℕ) = 0 ∨ (a : ℕ) = N - 1 <;> simp [h3]
      · simp [h2]
  · by_cases hN1 : N = 1
    · subst hN1
      simp [uniformReflectiveTransitionMatrix_apply]
    · by_cases ha0 : (a : ℕ) = 0
      · let f0 : Fin N := ⟨0, by omega⟩
        let f1 : Fin N := ⟨1, by omega⟩
        have hha : a = f0 := Fin.ext ha0
        rw [hha]
        have hzero : ∀ b ∈ (Finset.univ : Finset (Fin N)),
            b ∉ ({f0, f1} : Finset (Fin N)) → uniformReflectiveTransitionMatrix N f0 b = 0 := by
          intro b _ hb
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hb
          dsimp only [f0, f1] at hb
          have hdist : ¬ Int.natAbs ((b : ℤ) - ((f0 : ℕ) : ℤ)) ≤ 1 := by
            dsimp only [f0]; omega
          simp only [uniformReflectiveTransitionMatrix_apply, hN1, ↓reduceIte, hdist]
        rw [← Finset.sum_subset (Finset.subset_univ _) hzero,
          Finset.sum_pair (by simp [f0, f1, Fin.ext_iff])]
        have hd0 : Int.natAbs (((f0 : ℕ) : ℤ) - ((f0 : ℕ) : ℤ)) ≤ 1 := by simp
        have hd1 : Int.natAbs (((f1 : ℕ) : ℤ) - ((f0 : ℕ) : ℤ)) ≤ 1 := by
          dsimp only [f0, f1]; omega
        simp only [uniformReflectiveTransitionMatrix_apply, hN1, ↓reduceIte, hd0, hd1, f0, true_or]
        norm_num
      · by_cases haTop : (a : ℕ) = N - 1
        · let ft : Fin N := ⟨N - 1, by omega⟩
          let fp : Fin N := ⟨N - 2, by omega⟩
          have hha : a = ft := Fin.ext haTop
          rw [hha]
          have hzero : ∀ b ∈ (Finset.univ : Finset (Fin N)),
              b ∉ ({fp, ft} : Finset (Fin N)) → uniformReflectiveTransitionMatrix N ft b = 0 := by
            intro b _ hb
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hb
            dsimp only [fp, ft] at hb
            have hdist : ¬ Int.natAbs ((b : ℤ) - ((ft : ℕ) : ℤ)) ≤ 1 := by
              dsimp only [ft]; omega
            simp [uniformReflectiveTransitionMatrix_apply, hN1, hdist]
          rw [← Finset.sum_subset (Finset.subset_univ _) hzero,
            Finset.sum_pair
              (fun h ↦ by have := congrArg Fin.val h; dsimp only [fp, ft] at this; omega)]
          have hfp_dist : Int.natAbs (((fp : ℕ) : ℤ) - ((ft : ℕ) : ℤ)) ≤ 1 := by
            dsimp only [fp, ft]; omega
          have hft_dist : Int.natAbs (((ft : ℕ) : ℤ) - ((ft : ℕ) : ℤ)) ≤ 1 := by simp
          simp only [uniformReflectiveTransitionMatrix_apply, hN1, ↓reduceIte, hfp_dist, hft_dist,
            ft, or_true]
          norm_num
        · let xm : Fin N := ⟨(a : ℕ) - 1, by omega⟩
          let xp : Fin N := ⟨(a : ℕ) + 1, by omega⟩
          have hzero : ∀ b ∈ (Finset.univ : Finset (Fin N)),
              b ∉ ({xm, a, xp} : Finset (Fin N)) → uniformReflectiveTransitionMatrix N a b = 0 := by
            intro b _ hb
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hb
            dsimp only [xm, xp] at hb
            have hdist : ¬ Int.natAbs ((b : ℤ) - ((a : ℕ) : ℤ)) ≤ 1 := by omega
            simp [uniformReflectiveTransitionMatrix_apply, hN1, hdist]
          rw [← Finset.sum_subset (Finset.subset_univ _) hzero]
          have hne1 : xm ≠ a := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [xm] at this; omega
          have hne2 : xm ≠ xp := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [xm, xp] at this; omega
          have hne3 : a ≠ xp := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [xp] at this; omega
          rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
            Finset.sum_singleton]
          have hxm_d : Int.natAbs (((xm : ℕ) : ℤ) - ((a : ℕ) : ℤ)) ≤ 1 := by
            dsimp only [xm]; omega
          have ha_d : Int.natAbs (((a : ℕ) : ℤ) - ((a : ℕ) : ℤ)) ≤ 1 := by simp
          have hxp_d : Int.natAbs (((xp : ℕ) : ℤ) - ((a : ℕ) : ℤ)) ≤ 1 := by
            dsimp only [xp]; omega
          simp only [uniformReflectiveTransitionMatrix_apply, hN1, ↓reduceIte, hxm_d, ha_d, hxp_d,
            ha0, haTop, or_self]
          norm_num
  · have hN1 : N ≠ 1 := by omega
    have hle : ¬ Int.natAbs ((b : ℤ) - (a : ℤ)) ≤ 1 := by omega
    simp [uniformReflectiveTransitionMatrix_apply, hN1, hle]
  · have hN1 : N ≠ 1 := by omega
    have hle : Int.natAbs ((b : ℤ) - (a : ℤ)) ≤ 1 := by omega
    simp only [uniformReflectiveTransitionMatrix_apply, hN1, ↓reduceIte, hle]
    by_cases h3 : (a : ℕ) = 0 ∨ (a : ℕ) = N - 1 <;> simp [h3]

/-- **Analytical 2-Floor Hitting Time (`main.tex:329`)**: for a 2-floor baseline elevator chain
`P`, the harmonic vectors `![1 / P 0 1, 0]` and `![0, 1 / P 1 0]` solve
`Matrix.IsHarmonicHittingTime` and equal `P.meanSetHittingTime` from floor `0` to `1` and from
floor `1` to `0`, respectively. -/
theorem twoFloor_expectedHittingTime {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsBaselineElevatorMatrix P) :
    Matrix.IsHarmonicHittingTime P {1} ![1 / P 0 1, 0] ∧
      Matrix.IsHarmonicHittingTime P {0} ![0, 1 / P 1 0] ∧
      P.meanSetHittingTime hP.isStochasticMatrix {1} 0 = ENNReal.ofReal (1 / P 0 1) ∧
      (P.meanSetHittingTime hP.isStochasticMatrix {1} 0).toReal = 1 / P 0 1 ∧
      P.meanSetHittingTime hP.isStochasticMatrix {0} 1 = ENNReal.ofReal (1 / P 1 0) ∧
      (P.meanSetHittingTime hP.isStochasticMatrix {0} 1).toReal = 1 / P 1 0 := by
  have hp01 : 0 < P 0 1 := hP.pos_of_dist_eq_one (by decide)
  have hp10 : 0 < P 1 0 := hP.pos_of_dist_eq_one (by decide)
  have hrow0 : P 0 0 + P 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using hP.isStochasticMatrix.row_sum 0
  have hrow1 : P 1 0 + P 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using hP.isStochasticMatrix.row_sum 1
  have hh1 : Matrix.IsHarmonicHittingTime P {1} ![1 / P 0 1, 0] := by
    rw [Matrix.isHarmonicHittingTime_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      simp
    · fin_cases x
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.sum_univ_two,
          Matrix.cons_val_one, mul_zero, add_zero]
        field_simp [ne_of_gt hp01]
        linarith
      · exact absurd rfl hx
  have hh0 : Matrix.IsHarmonicHittingTime P {0} ![0, 1 / P 1 0] := by
    rw [Matrix.isHarmonicHittingTime_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      simp
    · fin_cases x
      · exact absurd rfl hx
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Fin.sum_univ_two,
          Matrix.cons_val_zero, mul_zero, zero_add]
        field_simp [ne_of_gt hp10]
        linarith
  have hm01 : P.meanSetHittingTime hP.isStochasticMatrix {1} 0 = ENNReal.ofReal (1 / P 0 1) := by
    simpa using hP.meanHittingTime_eq_ofReal hh1 0
  have hm10 : P.meanSetHittingTime hP.isStochasticMatrix {0} 1 = ENNReal.ofReal (1 / P 1 0) := by
    simpa using hP.meanHittingTime_eq_ofReal hh0 1
  refine ⟨hh1, hh0, hm01, ?_, hm10, ?_⟩
  · rw [hm01, ENNReal.toReal_ofReal (div_nonneg zero_le_one (le_of_lt hp01))]
  · rw [hm10, ENNReal.toReal_ofReal (div_nonneg zero_le_one (le_of_lt hp10))]

/-- Non-vacuity witness on `Fin 2`: the symmetric lazy reflective walk
`uniformReflectiveTransitionMatrix 2` satisfies `IsBaselineElevatorMatrix` and has expected
first hitting time `2` between floor `0` and floor `1`. -/
theorem twoFloor_uniformReflective_witness :
    IsBaselineElevatorMatrix (uniformReflectiveTransitionMatrix 2) ∧
      (uniformReflectiveTransitionMatrix 2).meanSetHittingTime
          (isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix
            (by decide)).isStochasticMatrix {1} 0 = ENNReal.ofReal 2 ∧
      ((uniformReflectiveTransitionMatrix 2).meanSetHittingTime
          (isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix
            (by decide)).isStochasticMatrix {1} 0).toReal = 2 ∧
      (uniformReflectiveTransitionMatrix 2).meanSetHittingTime
          (isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix
            (by decide)).isStochasticMatrix {0} 1 = ENNReal.ofReal 2 ∧
      ((uniformReflectiveTransitionMatrix 2).meanSetHittingTime
          (isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix
            (by decide)).isStochasticMatrix {0} 1).toReal = 2 := by
  have hP := isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix (N := 2) (by decide)
  have h2 := twoFloor_expectedHittingTime hP
  have hp01 : uniformReflectiveTransitionMatrix 2 0 1 = 1 / 2 := by
    simp [uniformReflectiveTransitionMatrix_apply]
  have hp10 : uniformReflectiveTransitionMatrix 2 1 0 = 1 / 2 := by
    simp [uniformReflectiveTransitionMatrix_apply]
  have hdiv01 : 1 / uniformReflectiveTransitionMatrix 2 0 1 = 2 := by
    rw [hp01]; norm_num
  have hdiv10 : 1 / uniformReflectiveTransitionMatrix 2 1 0 = 2 := by
    rw [hp10]; norm_num
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · simpa [hdiv01] using h2.2.2.1
  · simpa [hdiv01] using h2.2.2.2.1
  · simpa [hdiv10] using h2.2.2.2.2.1
  · simpa [hdiv10] using h2.2.2.2.2.2

/-- Non-vacuity and interior-floor witness on `Fin 3`: `uniformReflectiveTransitionMatrix 3`
satisfies `IsBaselineElevatorMatrix`, satisfies the interior-floor transition sum at floor `1`,
and has harmonic expected first hitting times `7` and `5` to floor `2` from floors `0` and `1`. -/
theorem threeFloor_uniformReflective_witness :
    IsBaselineElevatorMatrix (uniformReflectiveTransitionMatrix 3) ∧
      uniformReflectiveTransitionMatrix 3 1 0 +
        uniformReflectiveTransitionMatrix 3 1 1 +
        uniformReflectiveTransitionMatrix 3 1 2 = 1 ∧
      Matrix.IsHarmonicHittingTime (uniformReflectiveTransitionMatrix 3) {2} ![7, 5, 0] ∧
      (uniformReflectiveTransitionMatrix 3).meanSetHittingTime
          (isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix
            (by decide)).isStochasticMatrix {2} 0 = ENNReal.ofReal 7 ∧
      (uniformReflectiveTransitionMatrix 3).meanSetHittingTime
          (isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix
            (by decide)).isStochasticMatrix {2} 1 = ENNReal.ofReal 5 := by
  have hP := isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix (N := 3) (by decide)
  have hinterior :
      uniformReflectiveTransitionMatrix 3 1 0 +
        uniformReflectiveTransitionMatrix 3 1 1 +
        uniformReflectiveTransitionMatrix 3 1 2 = 1 := by
    simpa using hP.interior_step_sum_eq_one 1 (by decide) (by decide)
  have hh : Matrix.IsHarmonicHittingTime (uniformReflectiveTransitionMatrix 3) {2} ![7, 5, 0] := by
    rw [Matrix.isHarmonicHittingTime_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      simp
    · have hp00 : uniformReflectiveTransitionMatrix 3 0 0 = 1 / 2 := by
        simp [uniformReflectiveTransitionMatrix_apply]
      have hp01 : uniformReflectiveTransitionMatrix 3 0 1 = 1 / 2 := by
        simp [uniformReflectiveTransitionMatrix_apply]
      have hp02 : uniformReflectiveTransitionMatrix 3 0 2 = 0 := by
        simp [uniformReflectiveTransitionMatrix_apply]
      have hp10 : uniformReflectiveTransitionMatrix 3 1 0 = 1 / 3 := by
        simp [uniformReflectiveTransitionMatrix_apply]
      have hp11 : uniformReflectiveTransitionMatrix 3 1 1 = 1 / 3 := by
        simp [uniformReflectiveTransitionMatrix_apply]
      have hp12 : uniformReflectiveTransitionMatrix 3 1 2 = 1 / 3 := by
        simp [uniformReflectiveTransitionMatrix_apply]
      fin_cases x
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.sum_univ_three,
          Matrix.cons_val_one, Matrix.cons_val_two]
        rw [hp00, hp01, hp02]
        norm_num
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_two]
        rw [hp10, hp11, hp12]
        norm_num
      · exact False.elim (hx (Set.mem_singleton _))
  refine ⟨hP, hinterior, hh, ?_, ?_⟩
  · simpa using hP.meanHittingTime_eq_ofReal hh 0
  · simpa using hP.meanHittingTime_eq_ofReal hh 1

end BaselineElevatorChain

end Papers.arxiv_2209_12401
