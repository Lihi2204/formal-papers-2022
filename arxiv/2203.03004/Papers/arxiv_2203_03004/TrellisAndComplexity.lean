module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasaman Omid, S. M. Mahdi Shahabi, Cunhua
   Pan, Yansha Deng, Arumugam Nallanathan, "Low-Complexity Beamforming Design for IRS-Aided NOMA
   Communication System with Imperfect CSI", arXiv:2203.03004 (v1),
   https://arxiv.org/abs/2203.03004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2203_03004.SystemModel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Trellis Phase-Shift Optimization and Computational Complexity Analysis

Formalization of the discrete IRS phase-shift trellis reformulation, trellis dynamic programming
algorithm, comparison counts, and Section IV computational complexity asymptotics and numerical
comparisons from `arXiv:2203.03004v1`.

## Main declarations

* `Papers.arxiv_2203_03004.discretePhaseVec`, `Papers.arxiv_2203_03004.discreteCodeVec`,
  `Papers.arxiv_2203_03004.quadPhaseObj`, `Papers.arxiv_2203_03004.trellisObjective`,
  `Papers.arxiv_2203_03004.quadPhaseObj_eq_trace_add_two_mul_trellisObjective`.
* `Papers.arxiv_2203_03004.IsTBanded`, `Papers.arxiv_2203_03004.trellisStateCount`,
  `Papers.arxiv_2203_03004.trellisComparisonCount`,
  `Papers.arxiv_2203_03004.exhaustiveComparisonCount`,
  `Papers.arxiv_2203_03004.trellisComparisonCount_le_exhaustive`,
  `Papers.arxiv_2203_03004.trellisComparisonCount_lt_exhaustive`,
* `Papers.arxiv_2203_03004.trellisInitCost`, `Papers.arxiv_2203_03004.trellisShiftState`,
  `Papers.arxiv_2203_03004.trellisDPTable`, `Papers.arxiv_2203_03004.trellisOptimalVec`,
  `Papers.arxiv_2203_03004.trellisDP_optimal_of_banded`.
* `Papers.arxiv_2203_03004.contPddComplexity`, `Papers.arxiv_2203_03004.muBenchComplexity`,
  `Papers.arxiv_2203_03004.discPddComplexity`, `Papers.arxiv_2203_03004.quantPddComplexity`,
  `Papers.arxiv_2203_03004.exhPddComplexity`,
  `Papers.arxiv_2203_03004.contPddComplexity_isLittleO_muBenchComplexity_M`,
  `Papers.arxiv_2203_03004.contPddComplexity_isTheta_N_cube`,
  `Papers.arxiv_2203_03004.muBenchComplexity_isBigO_N_rpow`,
  `Papers.arxiv_2203_03004.muBenchComplexity_isLittleO_contPddComplexity_N`,
  `Papers.arxiv_2203_03004.contPddComplexity_num_ratio_gt_100`,
  `Papers.arxiv_2203_03004.complexity_largeN_prose_counterexample`,
  `Papers.arxiv_2203_03004.discPddComplexity_num_ratios`.

## Source correspondence

* Section III.B (`main.tex:635-679`, Algorithm 2, Figure 2
  `Images/trellis_new.png`): quadratic phase objective (44), trellis objective (45),
  shift-register state space `(θ_n, ..., θ_{n+T-1})`, Viterbi DP transitions, and optimality.
* Section IV (`main.tex:681-716`, Figure 3
  `Images/complexity.jpg`): continuous complexity (46), benchmark complexity (47), discrete
  trellis complexity (48), comparison counts, asymptotics, and numerical ratios.

## Formalization Notes

* **Large-`N` scaling remark (`main.tex:701`)**: The prose claims that the benchmark complexity
  (47) rises with `N` and remains strictly larger than the `O(N^3)` continuous-PDD complexity (46)
  even for large `N`. In fact (47) grows as `Θ(N^{3/2}) = o(N^3)`
  (`muBenchComplexity_isLittleO_contPddComplexity_N`), so for sufficiently large `N` (already at
  `K = 2, M = 50, μc = 0.1, N = 100`), `muBenchComplexity < contPddComplexity`
  (`complexity_largeN_prose_counterexample`).
-/

public section

noncomputable section

open Complex Filter Asymptotics
open scoped BigOperators

namespace Papers.arxiv_2203_03004

/-! ### 1. Discrete IRS Phase-Shift Vectors and Trellis Reformulation -/

/-- Set of `M`-element discrete IRS phase-shift vectors in `discretePhaseSet M_IRS`. -/
def discretePhaseVec (M M_IRS : ℕ) : Set (Fin M → ℂ) :=
  {v : Fin M → ℂ | ∀ m, v m ∈ discretePhaseSet M_IRS}

/-- Definitional unfolding of `discretePhaseVec`. -/
theorem discretePhaseVec_def (M : ℕ) :
    discretePhaseVec M = fun M_IRS ↦ {v : Fin M → ℂ | ∀ m, v m ∈ discretePhaseSet M_IRS} :=
  (rfl)

/-- Membership characterization for `discretePhaseVec`. -/
@[simp]
theorem mem_discretePhaseVec_iff {M M_IRS : ℕ} (v : Fin M → ℂ) :
    v ∈ discretePhaseVec M M_IRS ↔ ∀ m, v m ∈ discretePhaseSet M_IRS := Iff.rfl

/-- Every discrete IRS phase-shift vector lies in `continuousPhaseVec M`. -/
theorem discretePhaseVec_subset_continuousPhaseVec (M M_IRS : ℕ) :
    discretePhaseVec M M_IRS ⊆ continuousPhaseVec M := fun _ hv ↦
  (mem_continuousPhaseVec_iff _).mpr fun m ↦
    (mem_continuousPhaseSet_iff _).mp (discretePhaseSet_subset_continuousPhaseSet M_IRS (hv m))

/-- Discrete IRS phase-shift vector decoded from codeword indices `x : Fin M → Fin M_IRS`. -/
def discreteCodeVec {M M_IRS : ℕ} (x : Fin M → Fin M_IRS) : Fin M → ℂ :=
  fun m ↦ discretePhaseElem M_IRS ((x m).val + 1)

/-- Definitional unfolding of `discreteCodeVec`. -/
theorem discreteCodeVec_def {M M_IRS : ℕ} :
    @discreteCodeVec M M_IRS = fun x m ↦ discretePhaseElem M_IRS ((x m).val + 1) := (rfl)

/-- Entrywise evaluation of `discreteCodeVec`. -/
@[simp]
theorem discreteCodeVec_apply {M M_IRS : ℕ} (x : Fin M → Fin M_IRS) (m : Fin M) :
    discreteCodeVec x m = discretePhaseElem M_IRS ((x m).val + 1) := (rfl)

/-- Every decoded discrete codeword vector belongs to `discretePhaseVec M M_IRS`. -/
theorem discreteCodeVec_mem_discretePhaseVec {M M_IRS : ℕ} (x : Fin M → Fin M_IRS) :
    discreteCodeVec x ∈ discretePhaseVec M M_IRS := fun m ↦ by
  rw [discretePhaseSet_def]; exact ⟨x m, discreteCodeVec_apply x m⟩

/-- Every vector in `discretePhaseVec M M_IRS` is encoded by some `x : Fin M → Fin M_IRS`. -/
theorem exists_discreteCodeVec_of_mem_discretePhaseVec {M M_IRS : ℕ} {v : Fin M → ℂ}
    (hv : v ∈ discretePhaseVec M M_IRS) : ∃ x : Fin M → Fin M_IRS, v = discreteCodeVec x := by
  have hc : ∀ m : Fin M, ∃ k : Fin M_IRS, v m = discretePhaseElem M_IRS (k.val + 1) := fun m ↦ by
    have hm := hv m; rwa [discretePhaseSet_def] at hm
  choose x hx using hc; exact ⟨x, funext hx⟩

/-- Quadratic IRS phase-shift minimization objective `Re(v A v^H) - 2 Re(c v^H)`. -/
def quadPhaseObj {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) : ℝ :=
  (∑ i : Fin M, ∑ j : Fin M, (v i * A i j * star (v j)).re) -
    2 * ∑ j : Fin M, (c j * star (v j)).re

/-- Definitional unfolding of `quadPhaseObj`. -/
theorem quadPhaseObj_def {M : ℕ} : @quadPhaseObj M = fun A c v ↦
    (∑ i : Fin M, ∑ j : Fin M, (v i * A i j * star (v j)).re) -
      2 * ∑ j : Fin M, (c j * star (v j)).re := (rfl)

/-- Evaluation of `quadPhaseObj`. -/
@[simp]
theorem quadPhaseObj_apply {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) :
    quadPhaseObj A c v = (∑ i : Fin M, ∑ j : Fin M, (v i * A i j * star (v j)).re) -
      2 * ∑ j : Fin M, (c j * star (v j)).re := (rfl)

/-- For Hermitian `A`, the quadratic form `∑ i, ∑ j, v i * A i j * star (v j)` is real. -/
theorem quadPhaseForm_im_eq_zero {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian)
    (v : Fin M → ℂ) : (∑ i : Fin M, ∑ j : Fin M, v i * A i j * star (v j)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  calc star (∑ i : Fin M, ∑ j : Fin M, v i * A i j * star (v j))
      = ∑ i : Fin M, ∑ j : Fin M, star (v i * A i j * star (v j)) := by simp only [star_sum]
    _ = ∑ i : Fin M, ∑ j : Fin M, v j * A j i * star (v i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            simp only [star_mul, star_star, hA.apply j i]; ring
    _ = ∑ j : Fin M, ∑ i : Fin M, v j * A j i * star (v i) := Finset.sum_comm

/-- Trellis phase-shift minimization objective
`∑ j, Re((∑_{i < j} θ_j^* a_{ij} θ_i) - c_j θ_j^*)`. -/
def trellisObjective {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) : ℝ :=
  ∑ j : Fin M, ((∑ i ∈ Finset.univ.filter (· < j), star (v j) * A i j * v i) -
    c j * star (v j)).re

/-- Definitional unfolding of `trellisObjective`. -/
theorem trellisObjective_def {M : ℕ} : @trellisObjective M = fun A c v ↦
    ∑ j : Fin M, ((∑ i ∈ Finset.univ.filter (· < j), star (v j) * A i j * v i) -
      c j * star (v j)).re := (rfl)

/-- Evaluation of `trellisObjective`. -/
@[simp]
theorem trellisObjective_apply {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) :
    trellisObjective A c v = ∑ j : Fin M,
      ((∑ i ∈ Finset.univ.filter (· < j), star (v j) * A i j * v i) - c j * star (v j)).re :=
  (rfl)

/-- Exact identity relating the quadratic IRS phase objective and the trellis objective:
for Hermitian `A` and unit-modulus `v ∈ continuousPhaseVec M`,
`quadPhaseObj A c v = (∑ j, (A j j).re) + 2 * trellisObjective A c v`. -/
theorem quadPhaseObj_eq_trace_add_two_mul_trellisObjective {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) (c : Fin M → ℂ)
    {v : Fin M → ℂ} (hv : v ∈ continuousPhaseVec M) :
    quadPhaseObj A c v = (∑ j : Fin M, (A j j).re) + 2 * trellisObjective A c v := by
  let f : Fin M → Fin M → ℝ := fun i j ↦ (v i * A i j * star (v j)).re
  have hf_symm : ∀ i j : Fin M, f j i = f i j := fun i j ↦ by
    have hst : star (v j * A j i * star (v i)) = v i * A i j * star (v j) := by
      simp only [star_mul, star_star, hA.apply i j]; ring
    dsimp only [f]; rw [← hst, Complex.star_def, Complex.conj_re]
  have hf_diag : ∀ j : Fin M, f j j = (A j j).re := fun j ↦ by
    have hvj : ‖v j‖ = 1 := (mem_continuousPhaseVec_iff v).mp hv j
    have hmul : v j * star (v j) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hvj, one_pow,
        Complex.ofReal_one]
    dsimp only [f]
    rw [show v j * A j j * star (v j) = (v j * star (v j)) * A j j by ring, hmul, one_mul]
  have h1 : (∑ i : Fin M, ∑ j : Fin M, f i j) =
      (∑ i : Fin M, ∑ j : Fin M, if i < j then f i j else 0) +
        (∑ i : Fin M, ∑ j : Fin M, if i = j then f i j else 0) +
        (∑ i : Fin M, ∑ j : Fin M, if j < i then f i j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, not_lt.mpr hij.le]
    · simp
    · simp [hji, hji.ne', not_lt.mpr hji.le]
  have hlt : (∑ i : Fin M, ∑ j : Fin M, if i < j then f i j else 0) =
      ∑ j : Fin M, ∑ i ∈ Finset.univ.filter (· < j), f i j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
  have heq : (∑ i : Fin M, ∑ j : Fin M, if i = j then f i j else 0) =
      ∑ j : Fin M, (A j j).re := by simp [hf_diag]
  have hgt : (∑ i : Fin M, ∑ j : Fin M, if j < i then f i j else 0) =
      ∑ j : Fin M, ∑ i ∈ Finset.univ.filter (· < j), f i j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs; exacts [hf_symm _ _, rfl]
  have htrellis : trellisObjective A c v =
      (∑ j : Fin M, ∑ i ∈ Finset.univ.filter (· < j), f i j) -
        ∑ j : Fin M, (c j * star (v j)).re := by
    rw [trellisObjective_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.sub_re, Complex.re_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [f]; rw [show star (v j) * A i j * v i = v i * A i j * star (v j) by ring]
  rw [quadPhaseObj_apply, htrellis]
  change (∑ i : Fin M, ∑ j : Fin M, f i j) - 2 * ∑ j : Fin M, (c j * star (v j)).re = _
  rw [h1, hlt, heq, hgt]; ring

/-! ### 2. Trellis Structure, Comparison Counts, and Dynamic Programming Optimality -/

/-- `T`-bandedness of a matrix `A`: entries with column-minus-row index exceeding `T` vanish. -/
def IsTBanded {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (T : ℕ) : Prop :=
  ∀ i j : Fin M, T < (j : ℕ) - (i : ℕ) → A i j = 0

/-- Definitional unfolding of `IsTBanded`. -/
theorem isTBanded_def {M : ℕ} :
    @IsTBanded M = fun A T ↦ ∀ i j : Fin M, T < (j : ℕ) - (i : ℕ) → A i j = 0 := (rfl)

/-- Characterization of `IsTBanded`. -/
theorem isTBanded_iff {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (T : ℕ) :
    IsTBanded A T ↔ ∀ i j : Fin M, T < (j : ℕ) - (i : ℕ) → A i j = 0 := Iff.rfl

/-- Every `M × M` matrix is `T`-banded whenever `M - 1 ≤ T`. -/
theorem isTBanded_of_sub_one_le {M T : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (hT : M - 1 ≤ T) :
    IsTBanded A T := fun _ _ _ ↦ by omega

/-- Number of trellis states `(M_IRS)^T` for phase resolution `M_IRS` and memory `T`. -/
def trellisStateCount (M_IRS T : ℕ) : ℕ := M_IRS ^ T

/-- Definitional unfolding of `trellisStateCount`. -/
theorem trellisStateCount_def : trellisStateCount = fun M_IRS T ↦ M_IRS ^ T := (rfl)

/-- Evaluation of `trellisStateCount`. -/
@[simp]
theorem trellisStateCount_apply (M_IRS T : ℕ) : trellisStateCount M_IRS T = M_IRS ^ T := (rfl)

/-- Exact cardinality of the shift-register trellis state space `Fin T → Fin M_IRS`. -/
theorem card_trellisState (M_IRS T : ℕ) :
    Fintype.card (Fin T → Fin M_IRS) = trellisStateCount M_IRS T := by simp

/-- Number of branch comparisons `(M - T) * M_IRS ^ (T + 1)` in the trellis algorithm. -/
def trellisComparisonCount (M T M_IRS : ℕ) : ℕ := (M - T) * M_IRS ^ (T + 1)

/-- Definitional unfolding of `trellisComparisonCount`. -/
theorem trellisComparisonCount_def :
    trellisComparisonCount = fun M T M_IRS ↦ (M - T) * M_IRS ^ (T + 1) := (rfl)

/-- Evaluation of `trellisComparisonCount`. -/
@[simp]
theorem trellisComparisonCount_apply (M T M_IRS : ℕ) :
    trellisComparisonCount M T M_IRS = (M - T) * M_IRS ^ (T + 1) := (rfl)

/-- Number of discrete phase vectors evaluated by exhaustive search `M_IRS ^ M`. -/
def exhaustiveComparisonCount (M M_IRS : ℕ) : ℕ := M_IRS ^ M

/-- Definitional unfolding of `exhaustiveComparisonCount`. -/
theorem exhaustiveComparisonCount_def :
    exhaustiveComparisonCount = fun M M_IRS ↦ M_IRS ^ M := (rfl)

/-- Evaluation of `exhaustiveComparisonCount`. -/
@[simp]
theorem exhaustiveComparisonCount_apply (M M_IRS : ℕ) :
    exhaustiveComparisonCount M M_IRS = M_IRS ^ M := (rfl)

/-- Exact cardinality of the exhaustive search space `Fin M → Fin M_IRS`. -/
theorem card_exhaustiveChoices (M M_IRS : ℕ) :
    Fintype.card (Fin M → Fin M_IRS) = exhaustiveComparisonCount M M_IRS := by simp

private lemma nat_lt_two_pow_sub_one : ∀ k : ℕ, 3 ≤ k → k < 2 ^ (k - 1)
  | 0, hk | 1, hk | 2, hk => by omega
  | 3, _ => by norm_num
  | k + 4, _ => by
      have ih := nat_lt_two_pow_sub_one (k + 3) (by omega)
      calc k + 4 < 2 * (k + 3) := by omega
        _ < 2 * 2 ^ (k + 3 - 1) := by gcongr
        _ = 2 ^ (k + 4 - 1) := by rw [show k + 4 - 1 = (k + 3 - 1) + 1 by omega, pow_succ']

private lemma nat_le_two_pow_sub_one (k : ℕ) (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  rcases Nat.lt_trichotomy k 3 with hk3 | rfl | hk3
  · interval_cases k <;> norm_num
  · norm_num
  · exact (nat_lt_two_pow_sub_one k hk3.le).le

/-- Trellis comparisons never exceed exhaustive search comparisons whenever `2 ≤ M_IRS`. -/
theorem trellisComparisonCount_le_exhaustive (M T : ℕ) {M_IRS : ℕ} (hM : 2 ≤ M_IRS) :
    trellisComparisonCount M T M_IRS ≤ exhaustiveComparisonCount M M_IRS := by
  rw [trellisComparisonCount_apply, exhaustiveComparisonCount_apply]
  by_cases hMT : T < M
  · have hpow := (nat_le_two_pow_sub_one (M - T) (by omega)).trans
      (Nat.pow_le_pow_left hM (M - T - 1))
    calc (M - T) * M_IRS ^ (T + 1)
        ≤ M_IRS ^ (M - T - 1) * M_IRS ^ (T + 1) := Nat.mul_le_mul_right _ hpow
      _ = M_IRS ^ (M - T - 1 + (T + 1)) := (pow_add M_IRS _ _).symm
      _ = M_IRS ^ M := by congr 1; omega
  · simp [Nat.sub_eq_zero_of_le (not_lt.mp hMT)]

/-- Trellis comparisons are strictly fewer than exhaustive comparisons when `T + 2 < M` and
`2 ≤ M_IRS`. -/
theorem trellisComparisonCount_lt_exhaustive {M T M_IRS : ℕ} (hT : T + 2 < M) (hM : 2 ≤ M_IRS) :
    trellisComparisonCount M T M_IRS < exhaustiveComparisonCount M M_IRS := by
  rw [trellisComparisonCount_apply, exhaustiveComparisonCount_apply]
  have hpow := lt_of_lt_of_le (nat_lt_two_pow_sub_one (M - T) (by omega))
    (Nat.pow_le_pow_left hM (M - T - 1))
  calc (M - T) * M_IRS ^ (T + 1)
      < M_IRS ^ (M - T - 1) * M_IRS ^ (T + 1) :=
          Nat.mul_lt_mul_of_pos_right hpow (pow_pos (by omega) _)
    _ = M_IRS ^ (M - T - 1 + (T + 1)) := (pow_add M_IRS _ _).symm
    _ = M_IRS ^ M := by congr 1; omega

/-- Trellis comparisons are strictly fewer than exhaustive comparisons when `T + 1 < M` and
`3 ≤ M_IRS`. -/
theorem trellisComparisonCount_lt_exhaustive_of_three_le {M T M_IRS : ℕ} (hT : T + 1 < M)
    (hM : 3 ≤ M_IRS) :
    trellisComparisonCount M T M_IRS < exhaustiveComparisonCount M M_IRS := by
  rw [trellisComparisonCount_apply, exhaustiveComparisonCount_apply]
  have hpow : M - T < M_IRS ^ (M - T - 1) := by
    by_cases hk : M - T = 2
    · rw [hk]; simp; omega
    · exact lt_of_lt_of_le (nat_lt_two_pow_sub_one (M - T) (by omega))
        (Nat.pow_le_pow_left (by omega : 2 ≤ M_IRS) (M - T - 1))
  calc (M - T) * M_IRS ^ (T + 1)
      < M_IRS ^ (M - T - 1) * M_IRS ^ (T + 1) :=
          Nat.mul_lt_mul_of_pos_right hpow (pow_pos (by omega) _)
    _ = M_IRS ^ (M - T - 1 + (T + 1)) := (pow_add M_IRS _ _).symm
    _ = M_IRS ^ M := by congr 1; omega

/-- Shift-register trellis state transition: shifting `(θ_n, ..., θ_{n+T-1})` left by one and
appending the new choice `b = θ_{n+T}`. -/
def trellisShiftState {T M_IRS : ℕ} (s : Fin T → Fin M_IRS) (b : Fin M_IRS) :
    Fin T → Fin M_IRS := fun r ↦ if hr : r.val + 1 < T then s ⟨r.val + 1, hr⟩ else b

/-- Definitional unfolding of `trellisShiftState`. -/
theorem trellisShiftState_def {T M_IRS : ℕ} : @trellisShiftState T M_IRS =
    fun s b r ↦ if hr : r.val + 1 < T then s ⟨r.val + 1, hr⟩ else b := (rfl)

/-- Componentwise evaluation of `trellisShiftState`. -/
@[simp]
theorem trellisShiftState_apply {T M_IRS : ℕ} (s : Fin T → Fin M_IRS) (b : Fin M_IRS)
    (r : Fin T) :
    trellisShiftState s b r = if hr : r.val + 1 < T then s ⟨r.val + 1, hr⟩ else b := (rfl)

private def trellisPredState {T M_IRS : ℕ} (p : Fin M_IRS) (s' : Fin T → Fin M_IRS) :
    Fin T → Fin M_IRS := fun r ↦ if r.val = 0 then p else s' ⟨r.val - 1, by omega⟩

private def trellisBranchChoice {T M_IRS : ℕ} (p : Fin M_IRS) (s' : Fin T → Fin M_IRS) :
    Fin M_IRS := if hT : 0 < T then s' ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩ else p

private lemma trellisShiftState_pred_choice {T M_IRS : ℕ} (p : Fin M_IRS)
    (s' : Fin T → Fin M_IRS) :
    trellisShiftState (trellisPredState p s') (trellisBranchChoice p s') = s' := by
  ext r
  by_cases hT : 0 < T
  · by_cases hr : r.val + 1 < T
    · simp [trellisPredState, hr]
    · have hrT : r.val = T - 1 := by omega
      have hnot : ¬ (T - 1 + 1 < T) := by omega
      simp only [trellisShiftState_apply, trellisBranchChoice, hT, ↓reduceDIte, hrT, hnot]
      congr 2; exact Fin.ext hrT.symm
  · exact absurd (lt_of_le_of_lt (Nat.zero_le _) r.isLt) hT

/-- Initial cumulative trellis benchmark over the first `min T M` IRS phase elements for state
`s`. -/
def trellisInitCost {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (T M_IRS : ℕ) (s : Fin T → Fin M_IRS) : ℝ :=
  ∑ j : Fin (min T M),
    let jM : Fin M := ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right T M)⟩
    let θj := discretePhaseElem M_IRS
      ((s ⟨j.val, lt_of_lt_of_le j.isLt (min_le_left T M)⟩).val + 1)
    ((∑ i : Fin j.val,
        let iM : Fin M := ⟨i.val, lt_trans i.isLt jM.isLt⟩
        let θi := discretePhaseElem M_IRS
          ((s ⟨i.val, lt_trans i.isLt (lt_of_lt_of_le j.isLt (min_le_left T M))⟩).val + 1)
        star θj * A iM jM * θi) - c jM * star θj).re

/-- Definitional unfolding of `trellisInitCost`. -/
theorem trellisInitCost_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (T M_IRS : ℕ) (s : Fin T → Fin M_IRS) :
    trellisInitCost A c T M_IRS s =
      ∑ j : Fin (min T M),
        let jM : Fin M := ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right T M)⟩
        let θj := discretePhaseElem M_IRS
          ((s ⟨j.val, lt_of_lt_of_le j.isLt (min_le_left T M)⟩).val + 1)
        ((∑ i : Fin j.val,
            let iM : Fin M := ⟨i.val, lt_trans i.isLt jM.isLt⟩
            let θi := discretePhaseElem M_IRS
              ((s ⟨i.val, lt_trans i.isLt (lt_of_lt_of_le j.isLt (min_le_left T M))⟩).val + 1)
            star θj * A iM jM * θi) - c jM * star θj).re :=
  (rfl)

/-- Branch benchmark at stage `k` (variable index `T + k < M`) from state `s` with choice `b`. -/
def trellisBranchCost {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (T M_IRS k : ℕ) (hk : T + k < M) (s : Fin T → Fin M_IRS) (b : Fin M_IRS) : ℝ :=
  let θb := discretePhaseElem M_IRS (b.val + 1); let j : Fin M := ⟨T + k, hk⟩
  ((∑ r : Fin T,
      star θb * A ⟨k + r.val, by omega⟩ j * discretePhaseElem M_IRS ((s r).val + 1)) -
    c j * star θb).re

/-- Definitional unfolding of `trellisBranchCost`. -/
theorem trellisBranchCost_def {M : ℕ} : @trellisBranchCost M = fun A c T M_IRS k hk s b ↦
    let θb := discretePhaseElem M_IRS (b.val + 1); let j : Fin M := ⟨T + k, hk⟩
    ((∑ r : Fin T,
        star θb * A ⟨k + r.val, by omega⟩ j * discretePhaseElem M_IRS ((s r).val + 1)) -
      c j * star θb).re := (rfl)

/-- Evaluation of `trellisBranchCost`. -/
@[simp]
theorem trellisBranchCost_apply {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (T M_IRS k : ℕ) (hk : T + k < M) (s : Fin T → Fin M_IRS) (b : Fin M_IRS) :
    trellisBranchCost A c T M_IRS k hk s b =
      let θb := discretePhaseElem M_IRS (b.val + 1); let j : Fin M := ⟨T + k, hk⟩
      ((∑ r : Fin T,
          star θb * A ⟨k + r.val, by omega⟩ j * discretePhaseElem M_IRS ((s r).val + 1)) -
        c j * star θb).re := (rfl)

private def argminFin {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : Fin n :=
  Classical.choose (Finset.exists_min_image Finset.univ f ⟨⟨0, hn⟩, Finset.mem_univ _⟩)

private lemma argminFin_le {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (i : Fin n) :
    f (argminFin hn f) ≤ f i :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ f ⟨⟨0, hn⟩, Finset.mem_univ _⟩)).2 i (Finset.mem_univ i)

/-- Trellis dynamic programming table at stage `k`, mapping each shift-register state
`s : Fin T → Fin M_IRS` to `(minCost, optimalPrefixPath)`. -/
def trellisDPTable {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) {M_IRS : ℕ}
    (hM_IRS : 0 < M_IRS) (T : ℕ) : ℕ → (Fin T → Fin M_IRS) → ℝ × (Fin M → Fin M_IRS)
  | 0, s => (trellisInitCost A c T M_IRS s,
      fun i : Fin M ↦ if hi : i.val < T then s ⟨i.val, hi⟩ else ⟨0, hM_IRS⟩)
  | k + 1, s' =>
      if hk : T + k < M then
        let prev := trellisDPTable A c hM_IRS T k
        let cand : Fin M_IRS → ℝ := fun p ↦
          let sp := trellisPredState p s'
          (prev sp).1 + trellisBranchCost A c T M_IRS k hk sp (trellisBranchChoice p s')
        let pBest := argminFin hM_IRS cand
        (cand pBest, Function.update (prev (trellisPredState pBest s')).2
          ⟨T + k, hk⟩ (trellisBranchChoice pBest s'))
      else trellisDPTable A c hM_IRS T k s'

/-- Base-stage unfolding of `trellisDPTable`. -/
@[simp]
theorem trellisDPTable_zero {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) {M_IRS : ℕ}
    (hM_IRS : 0 < M_IRS) (T : ℕ) (s : Fin T → Fin M_IRS) :
    trellisDPTable A c hM_IRS T 0 s = (trellisInitCost A c T M_IRS s,
      fun i : Fin M ↦ if hi : i.val < T then s ⟨i.val, hi⟩ else ⟨0, hM_IRS⟩) := (rfl)

private lemma trellisDPTable_succ_of_lt {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    {M_IRS : ℕ} (hM_IRS : 0 < M_IRS) (T k : ℕ) (hk : T + k < M) (s' : Fin T → Fin M_IRS) :
    trellisDPTable A c hM_IRS T (k + 1) s' =
      let prev := trellisDPTable A c hM_IRS T k
      let cand : Fin M_IRS → ℝ := fun p ↦
        let sp := trellisPredState p s'
        (prev sp).1 + trellisBranchCost A c T M_IRS k hk sp (trellisBranchChoice p s')
      let pBest := argminFin hM_IRS cand
      (cand pBest, Function.update (prev (trellisPredState pBest s')).2
        ⟨T + k, hk⟩ (trellisBranchChoice pBest s')) := by
  dsimp only [trellisDPTable]; split_ifs; rfl

/-- Optimal discrete codeword vector selected at the end of `M - T` trellis DP stages. -/
def trellisOptimalChoices {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) {M_IRS : ℕ}
    (hM_IRS : 0 < M_IRS) (T : ℕ) : Fin M → Fin M_IRS :=
  let finalTable := trellisDPTable A c hM_IRS T (M - T)
  let eqv := Fintype.equivFin (Fin T → Fin M_IRS)
  have hcard : 0 < Fintype.card (Fin T → Fin M_IRS) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact pow_pos hM_IRS T
  (finalTable (eqv.symm (argminFin hcard (fun idx ↦ (finalTable (eqv.symm idx)).1)))).2

/-- Optimal discrete phase-shift vector `v` returned by the trellis DP algorithm. -/
def trellisOptimalVec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) {M_IRS : ℕ}
    (hM_IRS : 0 < M_IRS) (T : ℕ) : Fin M → ℂ :=
  discreteCodeVec (trellisOptimalChoices A c hM_IRS T)

/-- Definitional unfolding of `trellisOptimalVec`. -/
theorem trellisOptimalVec_def {M M_IRS : ℕ} (hM_IRS : 0 < M_IRS) :
    (fun (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (T : ℕ) ↦
        trellisOptimalVec A c hM_IRS T) =
      fun A c T ↦ discreteCodeVec (trellisOptimalChoices A c hM_IRS T) := (rfl)

/-- Evaluation of `trellisOptimalVec`. -/
@[simp]
theorem trellisOptimalVec_apply {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    {M_IRS : ℕ} (hM_IRS : 0 < M_IRS) (T : ℕ) :
    trellisOptimalVec A c hM_IRS T = discreteCodeVec (trellisOptimalChoices A c hM_IRS T) := (rfl)

/-- The trellis DP output vector always belongs to `discretePhaseVec M M_IRS`. -/
theorem trellisOptimalVec_mem_discretePhaseVec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (c : Fin M → ℂ) {M_IRS : ℕ} (hM_IRS : 0 < M_IRS) (T : ℕ) :
    trellisOptimalVec A c hM_IRS T ∈ discretePhaseVec M M_IRS :=
  discreteCodeVec_mem_discretePhaseVec _

/-- The trellis DP output vector always satisfies the unit-modulus constraint. -/
theorem trellisOptimalVec_mem_continuousPhaseVec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (c : Fin M → ℂ) {M_IRS : ℕ} (hM_IRS : 0 < M_IRS) (T : ℕ) :
    trellisOptimalVec A c hM_IRS T ∈ continuousPhaseVec M :=
  discretePhaseVec_subset_continuousPhaseVec M M_IRS
    (trellisOptimalVec_mem_discretePhaseVec A c hM_IRS T)

private def stageTerm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) (j : Fin M) :
    ℝ :=
  ((∑ i ∈ Finset.univ.filter (· < j), star (v j) * A i j * v i) - c j * star (v j)).re

private def partialTrellisObj {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ)
    (m : ℕ) : ℝ := ∑ j : Fin M, if (j : ℕ) < m then stageTerm A c v j else 0

private lemma partialTrellisObj_of_le {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ)
    {m : ℕ} (hm : M ≤ m) : partialTrellisObj A c v m = trellisObjective A c v := by
  rw [partialTrellisObj, trellisObjective_apply]
  exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦
    absurd (lt_of_lt_of_le j.isLt hm) h

private lemma partialTrellisObj_succ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ)
    (m : ℕ) : partialTrellisObj A c v (m + 1) = partialTrellisObj A c v m +
      if hm : m < M then stageTerm A c v ⟨m, hm⟩ else 0 := by
  dsimp only [partialTrellisObj]
  have h1 : ∀ j : Fin M,
      (if (j : ℕ) < m + 1 then stageTerm A c v j else 0) =
        (if (j : ℕ) < m then stageTerm A c v j else 0) +
          (if (j : ℕ) = m then stageTerm A c v j else 0) := fun j ↦ by
    rcases Nat.lt_trichotomy j.val m with hj | hj | hj
    · simp [hj, Nat.lt_succ_of_lt hj, hj.ne]
    · simp [hj]
    · simp [hj.ne', not_lt.mpr hj.le, show ¬ j.val < m + 1 by omega]
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib]; congr 1
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    · intro j _ hne; exact ite_eq_right_iff.mpr fun (h : (j : ℕ) = m) ↦ absurd (Fin.ext h) hne
    · intro h; exact absurd (Finset.mem_univ (⟨m, hm⟩ : Fin M)) h
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.isLt) hm

private lemma partialTrellisObj_congr {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    {v₁ v₂ : Fin M → ℂ} (m : ℕ) (hv : ∀ j : Fin M, (j : ℕ) < m → v₁ j = v₂ j) :
    partialTrellisObj A c v₁ m = partialTrellisObj A c v₂ m := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · simp only [stageTerm, hv j hj]; congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hv i (lt_trans (Finset.mem_filter.mp hi).2 hj)]
  · rfl

private lemma trellisInitCost_eq_partial {M T M_IRS m : ℕ} (hm : m = min T M)
    (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (s : Fin T → Fin M_IRS)
    (x : Fin M → Fin M_IRS)
    (hx : ∀ j : Fin M, (j : ℕ) < m → ∃ hj : (j : ℕ) < T, x j = s ⟨j.val, hj⟩) :
    trellisInitCost A c T M_IRS s = partialTrellisObj A c (discreteCodeVec x) m := by
  subst hm; dsimp only [trellisInitCost, partialTrellisObj]; rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (min_le_right T M)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩) (fun j hj ↦ ?_)
  have hjlt : (j : ℕ) < min T M := (Finset.mem_filter.mp hj).2
  obtain ⟨_, hxj⟩ := hx j hjlt
  simp only [stageTerm, discreteCodeVec_apply, hxj]; congr 2; symm
  refine Finset.sum_bij (fun i _ ↦ ⟨i.val, lt_trans i.isLt j.isLt⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ ↦ ?_)
  obtain ⟨_, hxi⟩ := hx ⟨i.val, lt_trans i.isLt j.isLt⟩ (lt_trans i.isLt hjlt); simp only [hxi]

private lemma trellisBranchCost_eq_term {M T M_IRS k : ℕ} (hk : T + k < M)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : IsTBanded A T) (c : Fin M → ℂ)
    (s : Fin T → Fin M_IRS) (b : Fin M_IRS) (x : Fin M → Fin M_IRS)
    (hx_win : ∀ r : Fin T, x ⟨k + r.val, by omega⟩ = s r) (hx_last : x ⟨T + k, hk⟩ = b) :
    trellisBranchCost A c T M_IRS k hk s b = stageTerm A c (discreteCodeVec x) ⟨T + k, hk⟩ := by
  rw [trellisBranchCost_apply, stageTerm]; dsimp only
  simp only [discreteCodeVec_apply, hx_last]; congr 2
  let g : Fin T → Fin M := fun r ↦ ⟨k + r.val, by omega⟩
  have hg_inj : Function.Injective g := fun r₁ r₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp only [g] at this; omega)
  have hsub : Finset.univ.image g ⊆ Finset.univ.filter (· < ⟨T + k, hk⟩) := by
    intro i hi; rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.lt_def.mpr (by dsimp [g]; have := r.isLt; omega)⟩
  have hzero : ∀ i ∈ Finset.univ.filter (· < ⟨T + k, hk⟩), i ∉ Finset.univ.image g →
      star (discretePhaseElem M_IRS (b.val + 1)) * A i ⟨T + k, hk⟩ *
        discretePhaseElem M_IRS ((x i).val + 1) = 0 := fun i hi hni ↦ by
    have hilt : i.val < T + k := (Finset.mem_filter.mp hi).2
    have hik : i.val < k := by
      by_contra hge
      exact hni (Finset.mem_image.mpr ⟨⟨i.val - k, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [g]; omega)⟩)
    have hjv : ((⟨T + k, hk⟩ : Fin M) : ℕ) = T + k := rfl
    simp [hA i ⟨T + k, hk⟩ (by rw [hjv]; omega)]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)]
  exact Finset.sum_congr rfl fun r _ ↦ by dsimp [g]; rw [hx_win r]

private lemma trellisDPTable_invariant {M T M_IRS : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsTBanded A T) (c : Fin M → ℂ) (hM_IRS : 0 < M_IRS) :
    ∀ (k : ℕ) (_hk : T + k ≤ M) (s : Fin T → Fin M_IRS),
      let res := trellisDPTable A c hM_IRS T k s
      res.1 = partialTrellisObj A c (discreteCodeVec res.2) (T + k) ∧
      (∀ r : Fin T, res.2 ⟨k + r.val, by omega⟩ = s r) ∧
      (∀ x : Fin M → Fin M_IRS, (∀ r : Fin T, x ⟨k + r.val, by omega⟩ = s r) →
        res.1 ≤ partialTrellisObj A c (discreteCodeVec x) (T + k))
  | 0, hk, s => by
      have hmin : T = min T M := (min_eq_left hk).symm
      have hwin : ∀ r : Fin T,
          (trellisDPTable A c hM_IRS T 0 s).2 ⟨0 + r.val, by omega⟩ = s r := fun r ↦ by
        rw [trellisDPTable_zero]; dsimp only; split_ifs with hlt
        · congr 1; exact Fin.ext (Nat.zero_add r.val)
        · exact absurd (by omega : 0 + r.val < T) hlt
      have hcost : (trellisDPTable A c hM_IRS T 0 s).1 =
          partialTrellisObj A c (discreteCodeVec (trellisDPTable A c hM_IRS T 0 s).2)
            (T + 0) := by
        rw [trellisDPTable_zero, Nat.add_zero]; dsimp only
        exact trellisInitCost_eq_partial hmin A c s _ fun j hj ↦
          ⟨hj, by split_ifs; rfl⟩
      refine ⟨hcost, hwin, fun x hx ↦ ?_⟩
      rw [trellisDPTable_zero, Nat.add_zero]; dsimp only
      refine (trellisInitCost_eq_partial hmin A c s x fun j hj ↦ ?_).le
      have h := hx ⟨j.val, hj⟩
      rw [show (⟨0 + j.val, _⟩ : Fin M) = j from Fin.ext (Nat.zero_add j.val)] at h
      exact ⟨hj, h⟩
  | k + 1, hk, s' => by
      have hk_lt : T + k < M := by omega
      have ih := trellisDPTable_invariant hA c hM_IRS k hk_lt.le
      rw [trellisDPTable_succ_of_lt A c hM_IRS T k hk_lt s']; dsimp only
      set prev := trellisDPTable A c hM_IRS T k
      set cand : Fin M_IRS → ℝ := fun p ↦ let sp := trellisPredState p s'
        (prev sp).1 + trellisBranchCost A c T M_IRS k hk_lt sp (trellisBranchChoice p s')
      set pBest := argminFin hM_IRS cand
      set sPrev := trellisPredState pBest s'
      set bBest := trellisBranchChoice pBest s'
      set newPath := Function.update (prev sPrev).2 ⟨T + k, hk_lt⟩ bBest
      obtain ⟨ih_cost, ih_win, _⟩ := ih sPrev
      have hagree : ∀ j : Fin M, (j : ℕ) < T + k →
          discreteCodeVec newPath j = discreteCodeVec (prev sPrev).2 j := fun j hj ↦ by
        have hne : j ≠ ⟨T + k, hk_lt⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [discreteCodeVec_apply, newPath, Function.update_of_ne hne]
      have hnew_win : ∀ r : Fin T, newPath ⟨(k + 1) + r.val, by omega⟩ = s' r := fun r ↦ by
        by_cases hr : r.val + 1 < T
        · have hne : (⟨(k + 1) + r.val, by omega⟩ : Fin M) ≠ ⟨T + k, hk_lt⟩ := by
            simp [Fin.ext_iff]; omega
          dsimp only [newPath]
          rw [Function.update_of_ne hne, show (⟨(k + 1) + r.val, by omega⟩ : Fin M) =
            ⟨k + (r.val + 1), by omega⟩ from Fin.ext (by dsimp; omega)]
          have hw := ih_win ⟨r.val + 1, hr⟩; dsimp at hw
          rw [hw]; simp [sPrev, trellisPredState]
        · have hrT : r.val = T - 1 := by omega
          dsimp only [newPath]
          rw [show (⟨(k + 1) + r.val, by omega⟩ : Fin M) = ⟨T + k, hk_lt⟩
            from Fin.ext (by dsimp; omega), Function.update_self]
          simp only [bBest, trellisBranchChoice, show 0 < T by omega, ↓reduceDIte]
          congr 1; exact Fin.ext hrT.symm
      have hterm := trellisBranchCost_eq_term hk_lt hA c sPrev bBest newPath (fun r ↦ by
          have hne : (⟨k + r.val, by omega⟩ : Fin M) ≠ ⟨T + k, hk_lt⟩ := by
            simp [Fin.ext_iff]; omega
          dsimp only [newPath]; rw [Function.update_of_ne hne, ih_win r])
        (Function.update_self ⟨T + k, hk_lt⟩ bBest (prev sPrev).2)
      have hcost : cand pBest =
          partialTrellisObj A c (discreteCodeVec newPath) (T + (k + 1)) := by
        rw [show T + (k + 1) = (T + k) + 1 by omega, partialTrellisObj_succ]
        split_ifs; rw [partialTrellisObj_congr A c (T + k) hagree, ← ih_cost, ← hterm]
      refine ⟨hcost, hnew_win, fun x hx ↦ ?_⟩
      let p₀ : Fin M_IRS := if hT : 0 < T then x ⟨k, by omega⟩ else x ⟨T + k, hk_lt⟩
      have hx_prev : ∀ r : Fin T, x ⟨k + r.val, by omega⟩ = trellisPredState p₀ s' r := fun r ↦ by
        by_cases hr0 : r.val = 0
        · rw [show (⟨k + r.val, by omega⟩ : Fin M) = ⟨k, by omega⟩ from Fin.ext (by dsimp; omega)]
          simp [p₀, trellisPredState, show 0 < T by omega, hr0]
        · rw [show (⟨k + r.val, by omega⟩ : Fin M) = ⟨(k + 1) + (r.val - 1), by omega⟩
              from Fin.ext (by dsimp; omega), hx ⟨r.val - 1, by omega⟩]
          simp [trellisPredState, hr0]
      have hx_last : x ⟨T + k, hk_lt⟩ = trellisBranchChoice p₀ s' := by
        by_cases hT : 0 < T
        · rw [show (⟨T + k, hk_lt⟩ : Fin M) = ⟨(k + 1) + (T - 1), by omega⟩
              from Fin.ext (by dsimp; omega), hx ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩]
          simp [trellisBranchChoice, hT]
        · simp [p₀, trellisBranchChoice, hT]
      have hx_term := trellisBranchCost_eq_term hk_lt hA c
        (trellisPredState p₀ s') (trellisBranchChoice p₀ s') x hx_prev hx_last
      rw [show T + (k + 1) = (T + k) + 1 by omega, partialTrellisObj_succ]; split_ifs
      exact (argminFin_le hM_IRS cand p₀).trans
        (add_le_add ((ih (trellisPredState p₀ s')).2.2 x hx_prev) hx_term.le)

/-- **Viterbi Dynamic Programming Optimality**: when `A` is `T`-banded, `trellisOptimalVec`
achieves the exact global minimum of `trellisObjective A c` over all `M_IRS ^ M` discrete phase
vectors in `discretePhaseVec M M_IRS`. -/
theorem trellisDP_optimal_of_banded {M T M_IRS : ℕ} (hM_IRS : 0 < M_IRS)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : IsTBanded A T) (c : Fin M → ℂ) :
    trellisOptimalVec A c hM_IRS T ∈ discretePhaseVec M M_IRS ∧
      ∀ v ∈ discretePhaseVec M M_IRS,
        trellisObjective A c (trellisOptimalVec A c hM_IRS T) ≤ trellisObjective A c v := by
  refine ⟨trellisOptimalVec_mem_discretePhaseVec A c hM_IRS T, fun v hv ↦ ?_⟩
  obtain ⟨x, rfl⟩ := exists_discreteCodeVec_of_mem_discretePhaseVec hv
  rw [trellisOptimalVec_apply]
  let finalTable := trellisDPTable A c hM_IRS T (M - T)
  let eqv := Fintype.equivFin (Fin T → Fin M_IRS)
  have hcard : 0 < Fintype.card (Fin T → Fin M_IRS) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact pow_pos hM_IRS T
  let sBest := eqv.symm (argminFin hcard (fun idx ↦ (finalTable (eqv.symm idx)).1))
  change trellisObjective A c (discreteCodeVec (finalTable sBest).2) ≤
    trellisObjective A c (discreteCodeVec x)
  by_cases hTM : T ≤ M
  · have hk : T + (M - T) ≤ M := by omega
    have hcost : (finalTable sBest).1 =
        trellisObjective A c (discreteCodeVec (finalTable sBest).2) := by
      rw [(trellisDPTable_invariant hA c hM_IRS (M - T) hk sBest).1,
        partialTrellisObj_of_le A c _ (by omega : M ≤ T + (M - T))]
    let sx : Fin T → Fin M_IRS := fun r ↦ x ⟨(M - T) + r.val, by omega⟩
    have hle_sx : (finalTable sx).1 ≤ trellisObjective A c (discreteCodeVec x) := by
      rw [← partialTrellisObj_of_le A c (discreteCodeVec x) (by omega : M ≤ T + (M - T))]
      exact (trellisDPTable_invariant hA c hM_IRS (M - T) hk sx).2.2 x fun _ ↦ rfl
    have hle_best : (finalTable sBest).1 ≤ (finalTable sx).1 := by
      simpa [sBest] using argminFin_le hcard (fun idx ↦ (finalTable (eqv.symm idx)).1) (eqv sx)
    linarith
  · have hzero : M - T = 0 := Nat.sub_eq_zero_of_le (not_le.mp hTM).le
    have hmin : M = min T M := (min_eq_right (not_le.mp hTM).le).symm
    have hbest_eq : (finalTable sBest).1 =
        trellisObjective A c (discreteCodeVec (finalTable sBest).2) := by
      dsimp only [finalTable]
      rw [hzero, trellisDPTable_zero, ← partialTrellisObj_of_le A c _ le_rfl]; dsimp only
      exact trellisInitCost_eq_partial hmin A c sBest _ fun j hj ↦ by
        have hjT : (j : ℕ) < T := lt_of_lt_of_le hj (not_le.mp hTM).le
        exact ⟨hjT, by split_ifs; rfl⟩
    let sx : Fin T → Fin M_IRS :=
      fun r ↦ if hr : r.val < M then x ⟨r.val, hr⟩ else ⟨0, hM_IRS⟩
    have hsx_eq : (finalTable sx).1 = trellisObjective A c (discreteCodeVec x) := by
      dsimp only [finalTable]
      rw [hzero, trellisDPTable_zero, ← partialTrellisObj_of_le A c _ le_rfl]; dsimp only
      exact trellisInitCost_eq_partial hmin A c sx x fun j hj ↦
        ⟨lt_of_lt_of_le hj (not_le.mp hTM).le, by simp [sx, hj]⟩
    have hle_best : (finalTable sBest).1 ≤ (finalTable sx).1 := by
      simpa [sBest] using argminFin_le hcard (fun idx ↦ (finalTable (eqv.symm idx)).1) (eqv sx)
    linarith

/-- Whenever `M - 1 ≤ T`, `trellisOptimalVec` achieves the exact global minimum of
`trellisObjective A c` over `discretePhaseVec M M_IRS` for any matrix `A`. -/
theorem trellisDP_optimal_of_sub_one_le {M T M_IRS : ℕ} (hM_IRS : 0 < M_IRS) (hT : M - 1 ≤ T)
    (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) :
    trellisOptimalVec A c hM_IRS T ∈ discretePhaseVec M M_IRS ∧
      ∀ v ∈ discretePhaseVec M M_IRS,
        trellisObjective A c (trellisOptimalVec A c hM_IRS T) ≤ trellisObjective A c v :=
  trellisDP_optimal_of_banded hM_IRS (isTBanded_of_sub_one_le A hT) c

/-- For Hermitian `T`-banded `A`, `trellisOptimalVec` globally minimizes `quadPhaseObj A c`
over all discrete phase-shift vectors in `discretePhaseVec M M_IRS`. -/
theorem trellisDP_quadPhaseObj_optimal_of_banded {M T M_IRS : ℕ} (hM_IRS : 0 < M_IRS)
    {A : Matrix (Fin M) (Fin M) ℂ} (hHerm : A.IsHermitian) (hA : IsTBanded A T)
    (c : Fin M → ℂ) {v : Fin M → ℂ} (hv : v ∈ discretePhaseVec M M_IRS) :
    quadPhaseObj A c (trellisOptimalVec A c hM_IRS T) ≤ quadPhaseObj A c v := by
  have hopt := (trellisDP_optimal_of_banded hM_IRS hA c).2 v hv
  rw [quadPhaseObj_eq_trace_add_two_mul_trellisObjective hHerm c
      (trellisOptimalVec_mem_continuousPhaseVec A c hM_IRS T),
    quadPhaseObj_eq_trace_add_two_mul_trellisObjective hHerm c
      (discretePhaseVec_subset_continuousPhaseVec M M_IRS hv)]
  linarith

/-! ### 3. Section IV Complexity Formulas, Asymptotics, and Numerical Ratio Bounds -/

/-- Per-iteration computational complexity expression of continuous-IRS PDD-BSUM for `K = 2`. -/
def contPddComplexity (M N : ℝ) : ℝ :=
  6 * M ^ 2 + (2 * N ^ 2 + 8 * N) * M + 2 * N ^ 3 + 21 * N ^ 2 + 157 * N

/-- Definitional unfolding of `contPddComplexity`. -/
theorem contPddComplexity_def : contPddComplexity = fun M N ↦
    6 * M ^ 2 + (2 * N ^ 2 + 8 * N) * M + 2 * N ^ 3 + 21 * N ^ 2 + 157 * N := (rfl)

/-- Evaluation of `contPddComplexity`. -/
@[simp]
theorem contPddComplexity_apply (M N : ℝ) : contPddComplexity M N =
    6 * M ^ 2 + (2 * N ^ 2 + 8 * N) * M + 2 * N ^ 3 + 21 * N ^ 2 + 157 * N := (rfl)

/-- Per-iteration computational complexity of the interior-point benchmark algorithm. -/
def muBenchComplexity (K M N μc : ℝ) : ℝ :=
  max N (3 * K * (K - 1) ^ 4) * Real.sqrt N * Real.log (1 / μc) +
    (3 * K ^ 2 + M) ^ ((7 : ℝ) / 2)

/-- Definitional unfolding of `muBenchComplexity`. -/
theorem muBenchComplexity_def : muBenchComplexity = fun K M N μc ↦
    max N (3 * K * (K - 1) ^ 4) * Real.sqrt N * Real.log (1 / μc) +
      (3 * K ^ 2 + M) ^ ((7 : ℝ) / 2) := (rfl)

/-- Evaluation of `muBenchComplexity`. -/
@[simp]
theorem muBenchComplexity_apply (K M N μc : ℝ) : muBenchComplexity K M N μc =
    max N (3 * K * (K - 1) ^ 4) * Real.sqrt N * Real.log (1 / μc) +
      (3 * K ^ 2 + M) ^ ((7 : ℝ) / 2) := (rfl)

/-- Per-iteration computational complexity expression of discrete-IRS PDD using trellis search. -/
def discPddComplexity (M N T M_IRS : ℝ) : ℝ :=
  2 * M ^ 2 + 4 * N * M + 2 * N ^ 3 + 20 * N ^ 2 + 150 * N + (M - T) * M_IRS ^ (T + 1)

/-- Definitional unfolding of `discPddComplexity`. -/
theorem discPddComplexity_def : discPddComplexity = fun M N T M_IRS ↦
    2 * M ^ 2 + 4 * N * M + 2 * N ^ 3 + 20 * N ^ 2 + 150 * N + (M - T) * M_IRS ^ (T + 1) := (rfl)

/-- Evaluation of `discPddComplexity`. -/
@[simp]
theorem discPddComplexity_apply (M N T M_IRS : ℝ) : discPddComplexity M N T M_IRS =
    2 * M ^ 2 + 4 * N * M + 2 * N ^ 3 + 20 * N ^ 2 + 150 * N + (M - T) * M_IRS ^ (T + 1) := (rfl)

/-- Per-iteration computational complexity expression of discrete-IRS PDD using quantization. -/
def quantPddComplexity (M N : ℝ) : ℝ :=
  2 * M ^ 2 + 4 * N * M + 2 * N ^ 3 + 20 * N ^ 2 + 150 * N + M

/-- Definitional unfolding of `quantPddComplexity`. -/
theorem quantPddComplexity_def : quantPddComplexity = fun M N ↦
    2 * M ^ 2 + 4 * N * M + 2 * N ^ 3 + 20 * N ^ 2 + 150 * N + M := (rfl)

/-- Evaluation of `quantPddComplexity`. -/
@[simp]
theorem quantPddComplexity_apply (M N : ℝ) : quantPddComplexity M N =
    2 * M ^ 2 + 4 * N * M + 2 * N ^ 3 + 20 * N ^ 2 + 150 * N + M := (rfl)

/-- Per-iteration computational complexity expression of discrete-IRS PDD using exhaustive search.
-/
def exhPddComplexity (M N M_IRS : ℝ) : ℝ :=
  2 * M ^ 2 + 4 * N * M + 2 * N ^ 3 + 20 * N ^ 2 + 150 * N + M_IRS ^ M

/-- Definitional unfolding of `exhPddComplexity`. -/
theorem exhPddComplexity_def : exhPddComplexity = fun M N M_IRS ↦
    2 * M ^ 2 + 4 * N * M + 2 * N ^ 3 + 20 * N ^ 2 + 150 * N + M_IRS ^ M := (rfl)

/-- Evaluation of `exhPddComplexity`. -/
@[simp]
theorem exhPddComplexity_apply (M N M_IRS : ℝ) : exhPddComplexity M N M_IRS =
    2 * M ^ 2 + 4 * N * M + 2 * N ^ 3 + 20 * N ^ 2 + 150 * N + M_IRS ^ M := (rfl)

private lemma quadratic_isTheta_sq {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (fun M : ℝ ↦ a * M ^ 2 + b * M + c) =Θ[atTop] (fun M : ℝ ↦ M ^ 2) := by
  have hM0 : ∀ᶠ M : ℝ in atTop, max (max (4 * |b| / a) (4 * |c| / a)) 1 ≤ M :=
    eventually_ge_atTop _
  refine ⟨IsBigO.of_bound (a + |b| + |c|) (hM0.mono fun M hM ↦ ?_),
    IsBigO.of_bound (2 / a) (hM0.mono fun M hM ↦ ?_)⟩
  · have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have hMle : M ≤ M ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg M)]
    calc |a * M ^ 2 + b * M + c|
        ≤ |a * M ^ 2| + |b * M| + |c| := by
            simpa only [add_assoc] using abs_add_three (a * M ^ 2) (b * M) c
      _ = a * M ^ 2 + |b| * M + |c| := by
            rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by linarith : 0 ≤ M)]
      _ ≤ (a + |b| + |c|) * M ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hMle (abs_nonneg b),
              le_mul_of_one_le_right (abs_nonneg c) hM2]
  · have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hbM : 4 * |b| / a ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have hcM2 : 4 * |c| / a ≤ M ^ 2 :=
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM).trans (by nlinarith)
    have hb_bd : |b| ≤ a / 4 * M := by rw [div_le_iff₀ ha] at hbM; linarith
    have hc_bd : |c| ≤ a / 4 * M ^ 2 := by rw [div_le_iff₀ ha] at hcM2; linarith
    have hb_low : -(a / 4 * M ^ 2) ≤ b * M := by have := neg_abs_le b; nlinarith [sq_nonneg M]
    have hc_low : -(a / 4 * M ^ 2) ≤ c := by linarith [neg_abs_le c]
    have hlow : (a / 2) * M ^ 2 ≤ a * M ^ 2 + b * M + c := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg M),
      abs_of_nonneg (le_trans (by positivity) hlow)]
    have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2 / a by positivity)
    have h2 : (2 / a) * ((a / 2) * M ^ 2) = M ^ 2 := by field_simp
    linarith

/-- For fixed `N : ℝ`, `contPddComplexity M N` grows quadratically `Θ(M ^ 2)` as `M → ∞`. -/
theorem contPddComplexity_isTheta_M_sq (N : ℝ) :
    (fun M : ℝ ↦ contPddComplexity M N) =Θ[atTop] (fun M : ℝ ↦ M ^ 2) := by
  have heq : (fun M : ℝ ↦ contPddComplexity M N) = fun M ↦
      6 * M ^ 2 + (2 * N ^ 2 + 8 * N) * M + (2 * N ^ 3 + 21 * N ^ 2 + 157 * N) := by
    funext M; rw [contPddComplexity_apply]; ring
  rw [heq]; exact quadratic_isTheta_sq (by norm_num : (0 : ℝ) < 6) _ _

/-- Continuous-IRS PDD complexity is strictly asymptotically smaller (`o`) in `M` than the
interior-point benchmark complexity (`M^2 = o(M^(7/2))`). -/
theorem contPddComplexity_isLittleO_muBenchComplexity_M {K N μc : ℝ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hμ₀ : 0 < μc) (hμ₁ : μc < 1) :
    (fun M : ℝ ↦ contPddComplexity M N) =o[atTop] (fun M : ℝ ↦ muBenchComplexity K M N μc) := by
  have hsq_rpow : (fun M : ℝ ↦ M ^ 2) =o[atTop] (fun M : ℝ ↦ M ^ ((7 : ℝ) / 2)) := by
    refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM hz
      exact absurd hz (Real.rpow_pos_of_pos hM _).ne'
    · refine (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      rw [← Real.rpow_natCast M 2, ← Real.rpow_sub hM]; norm_num
  have hrpow_bench :
      (fun M : ℝ ↦ M ^ ((7 : ℝ) / 2)) =O[atTop] (fun M : ℝ ↦ muBenchComplexity K M N μc) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    have hlog : 0 < Real.log (1 / μc) := Real.log_pos (one_lt_div hμ₀ |>.mpr hμ₁)
    have hmax : 0 ≤ max N (3 * K * (K - 1) ^ 4) := le_trans (by linarith) (le_max_left _ _)
    have hK2 : 3 ≤ 3 * K ^ 2 := by nlinarith
    have hfirst : 0 ≤ max N (3 * K * (K - 1) ^ 4) * Real.sqrt N * Real.log (1 / μc) := by
      positivity
    have hle : M ^ ((7 : ℝ) / 2) ≤ muBenchComplexity K M N μc := by
      rw [muBenchComplexity_apply]
      linarith [Real.rpow_le_rpow hM (by linarith : M ≤ 3 * K ^ 2 + M)
        (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hM _),
      abs_of_nonneg (le_trans (Real.rpow_nonneg hM _) hle), one_mul]
    exact hle
  exact ((contPddComplexity_isTheta_M_sq N).trans_isLittleO hsq_rpow).trans_isBigO hrpow_bench

/-- For fixed `M ≥ 0`, continuous-IRS PDD complexity grows cubically `Θ(N ^ 3)` as `N → ∞`. -/
theorem contPddComplexity_isTheta_N_cube {M : ℝ} (hM : 0 ≤ M) :
    contPddComplexity M =Θ[atTop] (fun N : ℝ ↦ N ^ 3) := by
  refine ⟨IsBigO.of_bound (6 * M ^ 2 + 10 * M + 180) ?_, IsBigO.of_bound (1 / 2) ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    have hN0 : 0 ≤ N := le_trans zero_le_one hN
    have h1leN2 : 1 ≤ N ^ 2 := by nlinarith
    have h1leN3 : 1 ≤ N ^ 3 := by nlinarith
    have hNleN3 : N ≤ N ^ 3 := by nlinarith
    have hN2leN3 : N ^ 2 ≤ N ^ 3 := by nlinarith
    have hpos : 0 ≤ contPddComplexity M N := by rw [contPddComplexity_apply]; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos,
      abs_of_nonneg (pow_nonneg hN0 3), contPddComplexity_apply]
    nlinarith [mul_le_mul_of_nonneg_left h1leN3 (sq_nonneg M),
      mul_le_mul_of_nonneg_left hN2leN3 hM, mul_le_mul_of_nonneg_left hNleN3 hM]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
    have hlow : 2 * N ^ 3 ≤ contPddComplexity M N := by
      rw [contPddComplexity_apply]
      linarith [show 0 ≤ 6 * M ^ 2 + (2 * N ^ 2 + 8 * N) * M + 21 * N ^ 2 + 157 * N by positivity]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hN 3),
      abs_of_nonneg (le_trans (by positivity) hlow)]
    linarith

/-- For fixed `K ≥ 1`, `M ≥ 0`, and `0 < μc < 1`, `muBenchComplexity` grows as `Θ(N ^ (3/2))`
as `N → ∞`. -/
theorem muBenchComplexity_isTheta_N_rpow {K M μc : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hμ₀ : 0 < μc) (hμ₁ : μc < 1) :
    (fun N : ℝ ↦ muBenchComplexity K M N μc) =Θ[atTop] (fun N : ℝ ↦ N ^ ((3 : ℝ) / 2)) := by
  let L := Real.log (1 / μc); have hL : 0 < L := Real.log_pos (one_lt_div hμ₀ |>.mpr hμ₁)
  let A := 3 * K * (K - 1) ^ 4; let B := (3 * K ^ 2 + M) ^ ((7 : ℝ) / 2)
  have hB : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hthresh : ∀ᶠ N : ℝ in atTop, max (max A 1) B ≤ N := eventually_ge_atTop _
  have hform : ∀ N : ℝ, max (max A 1) B ≤ N →
      muBenchComplexity K M N μc = L * N ^ ((3 : ℝ) / 2) + B ∧
        N ≤ N ^ ((3 : ℝ) / 2) ∧ 0 ≤ N := fun N hN ↦ by
    have hNA : A ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hsqrt : N * Real.sqrt N = N ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]; nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hN1)]; norm_num
    have hNle : N ≤ N ^ ((3 : ℝ) / 2) := by
      nth_rw 1 [← Real.rpow_one N]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact ⟨by rw [muBenchComplexity_apply, max_eq_left hNA, hsqrt, mul_comm L],
      hNle, le_trans zero_le_one hN1⟩
  refine ⟨IsBigO.of_bound (L + 1) (hthresh.mono fun N hN ↦ ?_),
    IsBigO.of_bound (1 / L) (hthresh.mono fun N hN ↦ ?_)⟩
  · obtain ⟨heq, hNle, hN0⟩ := hform N hN
    have hNB : B ≤ N := le_trans (le_max_right _ _) hN
    have hpos : 0 ≤ muBenchComplexity K M N μc := by rw [heq]; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos,
      abs_of_nonneg (Real.rpow_nonneg hN0 _), heq]; linarith
  · obtain ⟨heq, _, hN0⟩ := hform N hN
    have hpos : 0 ≤ muBenchComplexity K M N μc := by rw [heq]; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hN0 _),
      abs_of_nonneg hpos, heq]
    have hLmul : N ^ ((3 : ℝ) / 2) ≤ (1 / L) * (L * N ^ ((3 : ℝ) / 2)) := by
      rw [← mul_assoc, one_div_mul_cancel hL.ne', one_mul]
    linarith [mul_nonneg (one_div_nonneg.mpr hL.le) hB]

/-- For fixed `K ≥ 1`, `M ≥ 0`, and `0 < μc < 1`, `muBenchComplexity` is `O(N ^ (3/2))` in `N`. -/
theorem muBenchComplexity_isBigO_N_rpow {K M μc : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hμ₀ : 0 < μc) (hμ₁ : μc < 1) :
    (fun N : ℝ ↦ muBenchComplexity K M N μc) =O[atTop] (fun N : ℝ ↦ N ^ ((3 : ℝ) / 2)) :=
  (muBenchComplexity_isTheta_N_rpow hK hM hμ₀ hμ₁).isBigO

/-- For fixed `K ≥ 1`, `M ≥ 0`, and `0 < μc < 1`, the benchmark complexity (47) grows as
`Θ(N^(3/2))` and is therefore `o(contPddComplexity M N)` as `N → ∞`. -/
theorem muBenchComplexity_isLittleO_contPddComplexity_N {K M μc : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hμ₀ : 0 < μc) (hμ₁ : μc < 1) :
    (fun N : ℝ ↦ muBenchComplexity K M N μc) =o[atTop] contPddComplexity M := by
  have hrpow_cube : (fun N : ℝ ↦ N ^ ((3 : ℝ) / 2)) =o[atTop] (fun N : ℝ ↦ N ^ 3) := by
    refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN hz
      exact absurd hz (pow_pos hN 3).ne'
    · refine (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      rw [← Real.rpow_natCast N 3, ← Real.rpow_sub hN]
      norm_num
  exact ((muBenchComplexity_isBigO_N_rpow hK hM hμ₀ hμ₁).trans_isLittleO
    hrpow_cube).trans_isBigO (contPddComplexity_isTheta_N_cube hM).symm.isBigO

/-- For fixed `N, T, M_IRS`, discrete trellis PDD complexity grows quadratically `Θ(M ^ 2)` in
`M`. -/
theorem discPddComplexity_isTheta_M_sq (N T M_IRS : ℝ) :
    (fun M : ℝ ↦ discPddComplexity M N T M_IRS) =Θ[atTop] (fun M : ℝ ↦ M ^ 2) := by
  have heq : (fun M : ℝ ↦ discPddComplexity M N T M_IRS) =
      fun M : ℝ ↦ 2 * M ^ 2 + (4 * N + M_IRS ^ (T + 1)) * M +
        (2 * N ^ 3 + 20 * N ^ 2 + 150 * N - T * M_IRS ^ (T + 1)) := by
    funext M; rw [discPddComplexity_apply]; ring
  rw [heq]; exact quadratic_isTheta_sq (by norm_num : (0 : ℝ) < 2) _ _

/-- For `1 < M_IRS` and `0 ≤ N`, discrete trellis PDD complexity is `o` in `M` of exhaustive
search complexity. -/
theorem discPddComplexity_isLittleO_exhPddComplexity_M {N M_IRS : ℝ} (T : ℝ)
    (hN : 0 ≤ N) (hM_IRS : 1 < M_IRS) :
    (fun M : ℝ ↦ discPddComplexity M N T M_IRS) =o[atTop]
      (fun M : ℝ ↦ exhPddComplexity M N M_IRS) := by
  have hpow_exp : (fun M : ℝ ↦ M ^ 2) =o[atTop] (fun M : ℝ ↦ M_IRS ^ M) :=
    (isLittleO_pow_exp_pos_mul_atTop 2 (Real.log_pos hM_IRS)).congr' EventuallyEq.rfl <| by
      filter_upwards with M; rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hM_IRS), mul_comm]
  have hexp_exh : (fun M : ℝ ↦ M_IRS ^ M) =O[atTop] (fun M : ℝ ↦ exhPddComplexity M N M_IRS) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    have hnonneg : 0 ≤ 2 * M ^ 2 + 4 * N * M + 2 * N ^ 3 + 20 * N ^ 2 + 150 * N := by positivity
    have hpow0 : 0 ≤ M_IRS ^ M := Real.rpow_nonneg (by linarith) M
    have hle : M_IRS ^ M ≤ exhPddComplexity M N M_IRS := by rw [exhPddComplexity_apply]; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow0,
      abs_of_nonneg (le_trans hpow0 hle), one_mul]; exact hle
  exact ((discPddComplexity_isTheta_M_sq N T M_IRS).trans_isLittleO hpow_exp).trans_isBigO
    hexp_exh

/-- Numerical verification for `N = 2, K = 2, M = 50, μc = 1/10`: the benchmark complexity
exceeds `100` times the continuous PDD complexity. -/
theorem contPddComplexity_num_ratio_gt_100 :
    100 * contPddComplexity 50 2 < muBenchComplexity 2 50 2 (1 / 10) ∧
      100 < muBenchComplexity 2 50 2 (1 / 10) / contPddComplexity 50 2 := by
  have hcont : contPddComplexity 50 2 = 16614 := by rw [contPddComplexity_apply]; norm_num
  have hlog : 0 < Real.log (1 / (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
  have hsqrt : 7 < Real.sqrt 62 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hrpow : (62 : ℝ) ^ ((7 : ℝ) / 2) = 62 ^ 3 * Real.sqrt 62 := by
    rw [show (7 : ℝ) / 2 = (3 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hbench : 1668296 < muBenchComplexity 2 50 2 (1 / 10) := by
    rw [muBenchComplexity_apply, show (3 * 2 ^ 2 + 50 : ℝ) = 62 by norm_num, hrpow]
    have hmax : (0 : ℝ) ≤
        max 2 (3 * 2 * (2 - 1) ^ 4) * Real.sqrt 2 * Real.log (1 / (1 / 10)) := by positivity
    nlinarith
  have hmul : 100 * contPddComplexity 50 2 < muBenchComplexity 2 50 2 (1 / 10) := by
    rw [hcont]; linarith
  exact ⟨hmul, (lt_div_iff₀ (by rw [hcont]; norm_num)).mpr hmul⟩

/-- **Case 1 Erratum (`main.tex:701` large-`N` complexity claim)**: at `K = 2, M = 50, μc = 1/10,
N = 100`, the benchmark complexity (47) is strictly smaller than `contPddComplexity 50 100`. -/
theorem complexity_largeN_prose_counterexample :
    muBenchComplexity 2 50 100 (1 / 10) < contPddComplexity 50 100 := by
  have hcont : contPddComplexity 50 100 = 3280700 := by
    rw [contPddComplexity_apply]; norm_num
  have hlog : Real.log (1 / (1 / 10 : ℝ)) ≤ 9 := by
    rw [show (1 : ℝ) / (1 / 10) = 10 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hsqrt62 : Real.sqrt 62 < 8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrpow : (62 : ℝ) ^ ((7 : ℝ) / 2) = 62 ^ 3 * Real.sqrt 62 := by
    rw [show (7 : ℝ) / 2 = (3 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsqrt100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [muBenchComplexity_apply, hcont, show (3 * 2 ^ 2 + 50 : ℝ) = 62 by norm_num, hrpow,
    hsqrt100, show max (100 : ℝ) (3 * 2 * (2 - 1) ^ 4) = 100 by norm_num]
  nlinarith

/-- Numerical verification for `M = 20, N = 2, T = 3, M_IRS = 4`: the trellis-to-quantization
complexity ratio `5708 / 1376` lies in `(4.1, 4.2)` and the trellis-to-exhaustive ratio is
below `6 * 10^(-9)`. -/
theorem discPddComplexity_num_ratios :
    discPddComplexity 20 2 3 4 / quantPddComplexity 20 2 ∈ Set.Ioo (4.1 : ℝ) 4.2 ∧
      discPddComplexity 20 2 3 4 / exhPddComplexity 20 2 4 < 6 * (10 : ℝ) ^ (-9 : ℤ) := by
  have hdisc : discPddComplexity 20 2 3 4 = 5708 := by
    rw [discPddComplexity_apply, show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hquant : quantPddComplexity 20 2 = 1376 := by rw [quantPddComplexity_apply]; norm_num
  have hexh : exhPddComplexity 20 2 4 = 1099511629132 := by
    rw [exhPddComplexity_apply, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hdisc, hquant, hexh]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num

end Papers.arxiv_2203_03004
