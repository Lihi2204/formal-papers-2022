module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Nasir, Khadija Al Hasani, "Analysis
   of a new type of fractional linear multistep method of order two with improved stability",
   arXiv:2201.09103 (v1), https://arxiv.org/abs/2201.09103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09103.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# FLMM Implementation Algorithms, Nonlinear Benchmark FIVP, and Convergence Order

Formalizes the discrete implementation of the order-two fractional linear multistep method
(NFLMM2), the linear and nonlinear time-stepping algorithms, the nonlinear benchmark problem,
exact solution regularity and uniqueness, and computational order of convergence from Sections 3.1
and 4 of H. M. Nasir and Khadija Al Hasani, *Analysis of a new type of fractional linear multistep
method of order two with improved stability*, `arXiv:2201.09103v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_09103.vecConv`, `Papers.arxiv_2201_09103.tailConv`,
  `Papers.arxiv_2201_09103.vecConv_eq_head_add_tailConv`:
  finite discrete vector-slice convolution and head-tail decomposition.
- `Papers.arxiv_2201_09103.nflmm2LinearStep`, `Papers.arxiv_2201_09103.nflmm2LinearSeq`,
  `Papers.arxiv_2201_09103.nflmm2LinearSeq_solves_and_unique`,
  `Papers.arxiv_2201_09103.nflmm2LinearSeqComplex`,
  `Papers.arxiv_2201_09103.nflmm2LinearSeqComplex_solves_and_unique`,
  `Papers.arxiv_2201_09103.nflmm2LinearSeq_stray_lam_ne`:
  linear FIVP step-by-step solver (real and complex variants) with denominator positivity and
  existence-uniqueness for all steps `n ≥ 1`.
- `Papers.arxiv_2201_09103.nflmm2StageConst`,
  `Papers.arxiv_2201_09103.nflmm2StageResidual`,
  `Papers.arxiv_2201_09103.nflmm2StageJacobian`,
  `Papers.arxiv_2201_09103.nflmm2NewtonStep`, `Papers.arxiv_2201_09103.nflmm2NewtonIter`,
  `Papers.arxiv_2201_09103.nflmm2StageResidual_eq_zero_of_tendsto_newtonIter`,
  `Papers.arxiv_2201_09103.existsUnique_nflmm2StageResidual_eq_zero_of_lipschitz`:
  nonlinear FIVP Newton–Raphson stage solver, exact derivative, limit soundness, and contractive
  unique stage solvability under a step-size Lipschitz threshold.
- `Papers.arxiv_2201_09103.testSource`, `Papers.arxiv_2201_09103.testExactSol`,
  `Papers.arxiv_2201_09103.contDiff_nat_posRpow`,
  `Papers.arxiv_2201_09103.contDiff_four_testExactSol`,
  `Papers.arxiv_2201_09103.rlDeriv_testExactSol`,
  `Papers.arxiv_2201_09103.caputoDerivAt_testExactSol`,
  `Papers.arxiv_2201_09103.solvesHomogOriginRLFIVP_testExactSol`,
  `Papers.arxiv_2201_09103.solvesCaputoFIVP_testExactSol`,
  `Papers.arxiv_2201_09103.testExactSol_tested_orders`,
  `Papers.arxiv_2201_09103.solvesCaputoFIVP_testSource_unique`:
  nonlinear benchmark problem on `[0, 1]`, global $C^4(\mathbb{R})$ regularity, exact Caputo and
  Riemann–Liouville fractional derivative verification across `0 < β ≤ 1` (and the four tested
  orders `0.4, 0.6, 0.8, 1.0`), and uniqueness among bounded $C^1$ solutions.
- `Papers.arxiv_2201_09103.dyadicMeshCount`, `Papers.arxiv_2201_09103.dyadicStep`,
  `Papers.arxiv_2201_09103.maxGridError`, `Papers.arxiv_2201_09103.computationalOrder`,
  `Papers.arxiv_2201_09103.computationalOrder_eq_of_exact_power`,
  `Papers.arxiv_2201_09103.tendsto_computationalOrder_of_asymp`:
  dyadic mesh refinement, maximum nodal error, computational convergence order, exact power
  recovery, and asymptotic order convergence.

## Source correspondence

- `Nasir_Katheejah_21.tex` (`arXiv:2201.09103v1`):
  - Section 3.1 (, Algorithm 1, Algorithm 2, lines 529–588):
    `vecConv`, `tailConv`, `vecConv_eq_head_add_tailConv`, `nflmm2LinearStep`, `nflmm2LinearSeq`,
    `nflmm2LinearSeqComplex`, `nflmm2LinearSeq_stray_lam_ne`, `nflmm2StageConst`,
    `nflmm2StageResidual`, `nflmm2StageJacobian`, `nflmm2NewtonStep`, `nflmm2NewtonIter`, and their
    well-posedness and convergence theorems.
  - Section 4 (, , lines 590–641):
    `testSource`, `testExactSol`, `contDiff_four_testExactSol`, `rlDeriv_testExactSol`,
    `caputoDerivAt_testExactSol`, `solvesHomogOriginRLFIVP_testExactSol`,
    `solvesCaputoFIVP_testExactSol`, `testExactSol_tested_orders`,
    `solvesCaputoFIVP_testSource_unique`, `dyadicMeshCount`, `dyadicStep`, `maxGridError`,
    `computationalOrder`, `computationalOrder_eq_of_exact_power`,
    `tendsto_computationalOrder_of_asymp`.

## Formalization Notes

- In Section 3.1 (line 541 of `arXiv:2201.09103v1`, equation ), the
  right-hand side prints a stray factor $\lambda$, reading `= \lambda h^\beta f_n` instead of
  `= h^\beta f_n` as specified by the scheme definition (lines 323 and 454) and used directly in
  Algorithms 1 and 2 (lines 550 and 582); witnessed by `nflmm2LinearSeq_stray_lam_ne`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2201_09103

/-! ### 1. Discrete Convolution and Linear FIVP Solver -/

section DiscreteConvolution

/-- Finite discrete convolution `(a * b)_n = ∑_{k=0}^n a_k b_{n-k}` of two sequences over a
semiring `R`. -/
def vecConv {R : Type*} [Semiring R] (a b : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

lemma vecConv_def {R : Type*} [Semiring R] (a b : ℕ → R) (n : ℕ) :
    vecConv a b n = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by rfl

@[simp, grind =]
theorem vecConv_zero {R : Type*} [Semiring R] (a b : ℕ → R) :
    vecConv a b 0 = a 0 * b 0 := by
  simp [vecConv_def]

/-- Shifted tail convolution `∑_{k=1}^n w_k y_{n-k}` representing the vector slice convolution
`w_{1,n} * y_{0,n-1}` (and `0` at `n = 0`). -/
def tailConv {R : Type*} [Semiring R] (w y : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 n, w k * y (n - k)

lemma tailConv_def {R : Type*} [Semiring R] (w y : ℕ → R) (n : ℕ) :
    tailConv w y n = ∑ k ∈ Finset.Icc 1 n, w k * y (n - k) := by rfl

@[simp, grind =]
theorem tailConv_zero {R : Type*} [Semiring R] (w y : ℕ → R) :
    tailConv w y 0 = 0 := by
  simp [tailConv_def]

/-- At successor index `n + 1`, `tailConv w y (n + 1)` equals the `n + 1`-term range sum
`∑_{k=0}^n w_{k+1} y_{n-k}`. -/
@[simp, grind =]
theorem tailConv_succ {R : Type*} [Semiring R] (w y : ℕ → R) (n : ℕ) :
    tailConv w y (n + 1) = ∑ k ∈ Finset.range (n + 1), w (k + 1) * y (n - k) := by
  rw [tailConv_def]
  have him : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hk1, hkn⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [him, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.add_sub_add_right]

/-- Congruence of `tailConv w y n` in `y` depending only on indices strictly below `n`. -/
theorem tailConv_congr_right {R : Type*} [Semiring R] (w : ℕ → R) {y₁ y₂ : ℕ → R} {n : ℕ}
    (h : ∀ k < n, y₁ k = y₂ k) :
    tailConv w y₁ n = tailConv w y₂ n := by
  rw [tailConv_def, tailConv_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [h (n - k) (by omega)]

/-- Head-tail decomposition of the discrete convolution:
`vecConv w y n = w 0 * y n + tailConv w y n`. -/
theorem vecConv_eq_head_add_tailConv {R : Type*} [Semiring R] (w y : ℕ → R) (n : ℕ) :
    vecConv w y n = w 0 * y n + tailConv w y n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [vecConv_def, Finset.sum_range_succ', tailConv_succ, Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_add_right]

end DiscreteConvolution

section LinearSolver

/-- One step of the linear FIVP solver for `f(t, y) = lam * y + s(t)` at grid point
`t_n = t₀ + n * h`, using history values `yPrev`. -/
noncomputable def nflmm2LinearStep (β h t₀ lam : ℝ) (s : ℝ → ℝ) (yPrev : ℕ → ℝ) (n : ℕ) : ℝ :=
  (h ^ β * s (t₀ + (n : ℝ) * h) - tailConv (nflmm2Weight β) yPrev n) /
    (nflmm2Weight β 0 - lam * h ^ β)

lemma nflmm2LinearStep_def (β h t₀ lam : ℝ) (s : ℝ → ℝ) (yPrev : ℕ → ℝ) (n : ℕ) :
    nflmm2LinearStep β h t₀ lam s yPrev n =
      (h ^ β * s (t₀ + (n : ℝ) * h) - tailConv (nflmm2Weight β) yPrev n) /
        (nflmm2Weight β 0 - lam * h ^ β) := by rfl

/-- Recursive solution sequence produced by the linear FIVP solver starting from `y₀`. -/
noncomputable def nflmm2LinearSeq (β h t₀ lam : ℝ) (s : ℝ → ℝ) (y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | n + 1 =>
    let prev : ℕ → ℝ := fun k ↦
      if k < n + 1 then nflmm2LinearSeq β h t₀ lam s y₀ k else 0
    nflmm2LinearStep β h t₀ lam s prev (n + 1)
termination_by n => n

@[simp, grind =]
theorem nflmm2LinearSeq_zero (β h t₀ lam : ℝ) (s : ℝ → ℝ) (y₀ : ℝ) :
    nflmm2LinearSeq β h t₀ lam s y₀ 0 = y₀ := by
  rw [nflmm2LinearSeq]

/-- Unfolding of `nflmm2LinearSeq` at `n + 1` in terms of `nflmm2LinearStep`. -/
theorem nflmm2LinearSeq_succ (β h t₀ lam : ℝ) (s : ℝ → ℝ) (y₀ : ℝ) (n : ℕ) :
    nflmm2LinearSeq β h t₀ lam s y₀ (n + 1) =
      nflmm2LinearStep β h t₀ lam s (nflmm2LinearSeq β h t₀ lam s y₀) (n + 1) := by
  rw [nflmm2LinearSeq]
  dsimp only [nflmm2LinearStep]
  congr 2
  refine tailConv_congr_right (nflmm2Weight β) fun k hk ↦ ?_
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hk)

/-- Non-vanishing of the linear solver denominator `w_0 - lam * h ^ β` whenever
`lam * h ^ β ≠ 1 + β / 2`. -/
theorem nflmm2Weight_zero_sub_ne_zero {β h lam : ℝ} (hne : lam * h ^ β ≠ 1 + β / 2) :
    nflmm2Weight β 0 - lam * h ^ β ≠ 0 := by
  rw [nflmm2Weight_zero]
  exact sub_ne_zero.mpr hne.symm

/-- Strict positivity of the linear solver denominator `w_0 - lam * h ^ β` for `0 ≤ β`, `0 ≤ h`,
and `lam ≤ 0`. -/
theorem nflmm2Weight_zero_sub_pos {β h lam : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (hlam : lam ≤ 0) :
    0 < nflmm2Weight β 0 - lam * h ^ β := by
  rw [nflmm2Weight_zero]
  have hp : 0 ≤ h ^ β := Real.rpow_nonneg hh β
  have hmul : lam * h ^ β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam hp
  linarith

private lemma linearStep_iff_vecConv {β h t₀ lam : ℝ} {s : ℝ → ℝ} {y : ℕ → ℝ}
    (hdenom : nflmm2Weight β 0 ≠ lam * h ^ β) (n : ℕ) :
    y n = nflmm2LinearStep β h t₀ lam s y n ↔
      vecConv (nflmm2Weight β) y n = h ^ β * (lam * y n + s (t₀ + (n : ℝ) * h)) := by
  have hd : nflmm2Weight β 0 - lam * h ^ β ≠ 0 := sub_ne_zero.mpr hdenom
  rw [nflmm2LinearStep_def, vecConv_eq_head_add_tailConv]
  constructor
  · intro hy
    have hmul : (nflmm2Weight β 0 - lam * h ^ β) * y n =
        h ^ β * s (t₀ + (n : ℝ) * h) - tailConv (nflmm2Weight β) y n := by
      rw [hy, mul_div_cancel₀ _ hd]
    linarith
  · intro hvec
    rw [eq_div_iff hd]
    linarith

/-- `nflmm2LinearSeq` satisfies the discrete linear FIVP scheme at every step `n ≥ 1`. -/
theorem nflmm2LinearSeq_solves {β h t₀ lam : ℝ} (hdenom : nflmm2Weight β 0 ≠ lam * h ^ β)
    (s : ℝ → ℝ) (y₀ : ℝ) :
    ∀ n ≥ 1,
      vecConv (nflmm2Weight β) (nflmm2LinearSeq β h t₀ lam s y₀) n =
        h ^ β * (lam * nflmm2LinearSeq β h t₀ lam s y₀ n + s (t₀ + (n : ℝ) * h)) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact (linearStep_iff_vecConv hdenom (m + 1)).mp (nflmm2LinearSeq_succ β h t₀ lam s y₀ m)

/-- Finite-horizon uniqueness: any sequence matching `y₀` at `0` and solving the linear scheme on
`Finset.Icc 1 N` agrees with `nflmm2LinearSeq` on `0 ≤ n ≤ N`. -/
theorem nflmm2LinearSeq_unique_le {β h t₀ lam : ℝ} (hdenom : nflmm2Weight β 0 ≠ lam * h ^ β)
    {s : ℝ → ℝ} {y₀ : ℝ} {N : ℕ} {y : ℕ → ℝ} (hy₀ : y 0 = y₀)
    (hy : ∀ n ∈ Finset.Icc 1 N,
      vecConv (nflmm2Weight β) y n = h ^ β * (lam * y n + s (t₀ + (n : ℝ) * h))) :
    ∀ n ≤ N, y n = nflmm2LinearSeq β h t₀ lam s y₀ n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hy₀, nflmm2LinearSeq_zero]
    | succ m =>
      have hm_mem : m + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hn⟩
      have hstep := (linearStep_iff_vecConv hdenom (m + 1)).mpr (hy (m + 1) hm_mem)
      rw [hstep, nflmm2LinearSeq_succ]
      dsimp only [nflmm2LinearStep]
      congr 2
      exact tailConv_congr_right (nflmm2Weight β) fun k hk ↦ ih k hk (by omega)

/-- Global uniqueness of any sequence satisfying `y 0 = y₀` and the linear scheme for all
`n ≥ 1`. -/
theorem nflmm2LinearSeq_unique {β h t₀ lam : ℝ} (hdenom : nflmm2Weight β 0 ≠ lam * h ^ β)
    {s : ℝ → ℝ} {y₀ : ℝ} {y : ℕ → ℝ} (hy₀ : y 0 = y₀)
    (hy : ∀ n ≥ 1,
      vecConv (nflmm2Weight β) y n = h ^ β * (lam * y n + s (t₀ + (n : ℝ) * h))) (n : ℕ) :
    y n = nflmm2LinearSeq β h t₀ lam s y₀ n :=
  nflmm2LinearSeq_unique_le hdenom hy₀ (fun m hm ↦ hy m (Finset.mem_Icc.mp hm).1) n le_rfl

/-- Existence and uniqueness for the linear FIVP solver: whenever `nflmm2Weight β 0 ≠ lam * h ^ β`,
`nflmm2LinearSeq β h t₀ lam s y₀` is the unique sequence starting at `y₀` and satisfying the
discrete linear scheme for all `n ≥ 1`. -/
theorem nflmm2LinearSeq_solves_and_unique {β h t₀ lam : ℝ}
    (hdenom : nflmm2Weight β 0 ≠ lam * h ^ β) (s : ℝ → ℝ) (y₀ : ℝ) :
    ∃! y : ℕ → ℝ, y 0 = y₀ ∧
      ∀ n ≥ 1, vecConv (nflmm2Weight β) y n = h ^ β * (lam * y n + s (t₀ + (n : ℝ) * h)) :=
  ⟨nflmm2LinearSeq β h t₀ lam s y₀,
    ⟨nflmm2LinearSeq_zero _ _ _ _ _ _, nflmm2LinearSeq_solves hdenom s y₀⟩,
    fun _ ⟨hy₀, hy⟩ ↦ funext (nflmm2LinearSeq_unique hdenom hy₀ hy)⟩

/-- Finite-horizon specialization of the linear solver to `n ∈ Finset.Icc 1 N`. -/
theorem nflmm2LinearSeq_solves_on_Icc {β h t₀ lam : ℝ}
    (hdenom : nflmm2Weight β 0 ≠ lam * h ^ β) (s : ℝ → ℝ) (y₀ : ℝ) (N : ℕ) :
    ∀ n ∈ Finset.Icc 1 N,
      vecConv (nflmm2Weight β) (nflmm2LinearSeq β h t₀ lam s y₀) n =
        h ^ β * (lam * nflmm2LinearSeq β h t₀ lam s y₀ n + s (t₀ + (n : ℝ) * h)) :=
  fun n hn ↦ nflmm2LinearSeq_solves hdenom s y₀ n (Finset.mem_Icc.mp hn).1

/-- One step of the complex-valued linear FIVP solver for complex `lam : ℂ` (used in linear
stability analysis). -/
noncomputable def nflmm2LinearStepComplex (β h t₀ : ℝ) (lam : ℂ) (s : ℝ → ℂ)
    (yPrev : ℕ → ℂ) (n : ℕ) : ℂ :=
  (((h ^ β : ℝ) : ℂ) * s (t₀ + (n : ℝ) * h) -
      tailConv (fun k ↦ (nflmm2Weight β k : ℂ)) yPrev n) /
    ((nflmm2Weight β 0 : ℂ) - lam * ((h ^ β : ℝ) : ℂ))

lemma nflmm2LinearStepComplex_def (β h t₀ : ℝ) (lam : ℂ) (s : ℝ → ℂ)
    (yPrev : ℕ → ℂ) (n : ℕ) :
    nflmm2LinearStepComplex β h t₀ lam s yPrev n =
      (((h ^ β : ℝ) : ℂ) * s (t₀ + (n : ℝ) * h) -
          tailConv (fun k ↦ (nflmm2Weight β k : ℂ)) yPrev n) /
        ((nflmm2Weight β 0 : ℂ) - lam * ((h ^ β : ℝ) : ℂ)) := by rfl

/-- Recursive complex-valued sequence produced by the linear FIVP solver starting from
`y₀ : ℂ`. -/
noncomputable def nflmm2LinearSeqComplex (β h t₀ : ℝ) (lam : ℂ) (s : ℝ → ℂ) (y₀ : ℂ) :
    ℕ → ℂ
  | 0 => y₀
  | n + 1 =>
    let prev : ℕ → ℂ := fun k ↦
      if k < n + 1 then nflmm2LinearSeqComplex β h t₀ lam s y₀ k else 0
    nflmm2LinearStepComplex β h t₀ lam s prev (n + 1)
termination_by n => n

@[simp, grind =]
theorem nflmm2LinearSeqComplex_zero (β h t₀ : ℝ) (lam : ℂ) (s : ℝ → ℂ) (y₀ : ℂ) :
    nflmm2LinearSeqComplex β h t₀ lam s y₀ 0 = y₀ := by
  rw [nflmm2LinearSeqComplex]

/-- Unfolding of `nflmm2LinearSeqComplex` at `n + 1` in terms of `nflmm2LinearStepComplex`. -/
theorem nflmm2LinearSeqComplex_succ (β h t₀ : ℝ) (lam : ℂ) (s : ℝ → ℂ) (y₀ : ℂ) (n : ℕ) :
    nflmm2LinearSeqComplex β h t₀ lam s y₀ (n + 1) =
      nflmm2LinearStepComplex β h t₀ lam s (nflmm2LinearSeqComplex β h t₀ lam s y₀) (n + 1) := by
  rw [nflmm2LinearSeqComplex]
  dsimp only [nflmm2LinearStepComplex]
  congr 2
  refine tailConv_congr_right (fun k ↦ (nflmm2Weight β k : ℂ)) fun k hk ↦ ?_
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hk)

/-- For real parameters `lam`, `s`, and `y₀`, the complex linear solver coincides with the real
linear solver coerced to `ℂ`. -/
theorem nflmm2LinearSeqComplex_ofReal (β h t₀ lam : ℝ) (s : ℝ → ℝ) (y₀ : ℝ) (n : ℕ) :
    nflmm2LinearSeqComplex β h t₀ (lam : ℂ) (fun t ↦ (s t : ℂ)) (y₀ : ℂ) n =
      (nflmm2LinearSeq β h t₀ lam s y₀ n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [nflmm2LinearSeqComplex_succ, nflmm2LinearSeq_succ, nflmm2LinearStepComplex_def,
        nflmm2LinearStep_def]
      have htail : tailConv (fun k ↦ (nflmm2Weight β k : ℂ))
          (nflmm2LinearSeqComplex β h t₀ (lam : ℂ) (fun t ↦ (s t : ℂ)) (y₀ : ℂ)) (m + 1) =
          ((tailConv (nflmm2Weight β) (nflmm2LinearSeq β h t₀ lam s y₀) (m + 1) : ℝ) : ℂ) := by
        rw [tailConv_succ, tailConv_succ, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.ofReal_mul, ih (m - k) (by omega)]
      rw [htail]
      push_cast
      rfl

private lemma linearStepComplex_iff_vecConv {β h t₀ : ℝ} {lam : ℂ} {s : ℝ → ℂ} {y : ℕ → ℂ}
    (hdenom : (nflmm2Weight β 0 : ℂ) ≠ lam * ((h ^ β : ℝ) : ℂ)) (n : ℕ) :
    y n = nflmm2LinearStepComplex β h t₀ lam s y n ↔
      vecConv (fun k ↦ (nflmm2Weight β k : ℂ)) y n =
        ((h ^ β : ℝ) : ℂ) * (lam * y n + s (t₀ + (n : ℝ) * h)) := by
  have hd : (nflmm2Weight β 0 : ℂ) - lam * ((h ^ β : ℝ) : ℂ) ≠ 0 := sub_ne_zero.mpr hdenom
  rw [nflmm2LinearStepComplex_def, vecConv_eq_head_add_tailConv]
  constructor
  · intro hy
    have hmul : ((nflmm2Weight β 0 : ℂ) - lam * ((h ^ β : ℝ) : ℂ)) * y n =
        ((h ^ β : ℝ) : ℂ) * s (t₀ + (n : ℝ) * h) -
          tailConv (fun k ↦ (nflmm2Weight β k : ℂ)) y n := by
      rw [hy, mul_div_cancel₀ _ hd]
    calc
      (nflmm2Weight β 0 : ℂ) * y n + tailConv (fun k ↦ (nflmm2Weight β k : ℂ)) y n
          = ((nflmm2Weight β 0 : ℂ) - lam * ((h ^ β : ℝ) : ℂ)) * y n +
              tailConv (fun k ↦ (nflmm2Weight β k : ℂ)) y n +
              lam * ((h ^ β : ℝ) : ℂ) * y n := by ring
      _ = ((h ^ β : ℝ) : ℂ) * (lam * y n + s (t₀ + (n : ℝ) * h)) := by
          rw [hmul]; ring
  · intro hvec
    rw [eq_div_iff hd]
    calc
      y n * ((nflmm2Weight β 0 : ℂ) - lam * ((h ^ β : ℝ) : ℂ))
          = ((nflmm2Weight β 0 : ℂ) * y n + tailConv (fun k ↦ (nflmm2Weight β k : ℂ)) y n) -
              tailConv (fun k ↦ (nflmm2Weight β k : ℂ)) y n -
              lam * ((h ^ β : ℝ) : ℂ) * y n := by ring
      _ = ((h ^ β : ℝ) : ℂ) * s (t₀ + (n : ℝ) * h) -
            tailConv (fun k ↦ (nflmm2Weight β k : ℂ)) y n := by
          rw [hvec]; ring

/-- Existence and uniqueness for the complex linear FIVP solver whenever
`(nflmm2Weight β 0 : ℂ) ≠ lam * ((h ^ β : ℝ) : ℂ)`. -/
theorem nflmm2LinearSeqComplex_solves_and_unique {β h t₀ : ℝ} {lam : ℂ}
    (hdenom : (nflmm2Weight β 0 : ℂ) ≠ lam * ((h ^ β : ℝ) : ℂ))
    (s : ℝ → ℂ) (y₀ : ℂ) :
    ∃! y : ℕ → ℂ, y 0 = y₀ ∧
      ∀ n ≥ 1, vecConv (fun k ↦ (nflmm2Weight β k : ℂ)) y n =
        ((h ^ β : ℝ) : ℂ) * (lam * y n + s (t₀ + (n : ℝ) * h)) := by
  refine ⟨nflmm2LinearSeqComplex β h t₀ lam s y₀, ⟨nflmm2LinearSeqComplex_zero _ _ _ _ _ _, ?_⟩, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    exact (linearStepComplex_iff_vecConv hdenom (m + 1)).mp
      (nflmm2LinearSeqComplex_succ β h t₀ lam s y₀ m)
  · intro y ⟨hy₀, hy⟩
    ext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [hy₀, nflmm2LinearSeqComplex_zero]
      | succ m =>
        have hstep := (linearStepComplex_iff_vecConv hdenom (m + 1)).mpr (hy (m + 1) (by omega))
        rw [hstep, nflmm2LinearSeqComplex_succ, nflmm2LinearStepComplex_def]
        congr 2
        exact tailConv_congr_right (fun k ↦ (nflmm2Weight β k : ℂ)) fun k hk ↦ ih k hk

/-- Concrete dissipative linear test instance (`β = 1`, `h = 1`, `t₀ = 0`, `lam = -1`, `s = 0`,
`y₀ = 1`) witnessing that the first step of `nflmm2LinearSeq` satisfies the discrete scheme
right-hand side `h ^ β * (lam * y 1)` and differs from the expression multiplied by an extra
factor of `lam`. -/
theorem nflmm2LinearSeq_stray_lam_ne :
    vecConv (nflmm2Weight 1) (nflmm2LinearSeq 1 1 0 (-1) 0 1) 1 =
      (1 : ℝ) ^ (1 : ℝ) * ((-1) * nflmm2LinearSeq 1 1 0 (-1) 0 1 1) ∧
    vecConv (nflmm2Weight 1) (nflmm2LinearSeq 1 1 0 (-1) 0 1) 1 ≠
      (-1) * (1 : ℝ) ^ (1 : ℝ) * ((-1) * nflmm2LinearSeq 1 1 0 (-1) 0 1 1) := by
  have hdenom : nflmm2Weight 1 0 ≠ (-1 : ℝ) * (1 : ℝ) ^ (1 : ℝ) := by
    rw [nflmm2Weight_zero, Real.one_rpow]
    norm_num
  have hsol : vecConv (nflmm2Weight 1) (nflmm2LinearSeq 1 1 0 (-1) 0 1) 1 =
      (1 : ℝ) ^ (1 : ℝ) * ((-1) * nflmm2LinearSeq 1 1 0 (-1) 0 1 1) := by
    simpa using nflmm2LinearSeq_solves hdenom (0 : ℝ → ℝ) 1 1 le_rfl
  have hy1 : nflmm2LinearSeq 1 1 0 (-1) 0 1 1 = 4 / 5 := by
    rw [nflmm2LinearSeq_succ 1 1 0 (-1) 0 1 0, nflmm2LinearStep_def, tailConv_succ,
      Finset.sum_range_one, Nat.sub_zero, nflmm2LinearSeq_zero, nflmm2Weight_zero,
      nflmm2Weight_one, Pi.zero_apply, Real.one_rpow]
    norm_num
  refine ⟨hsol, ?_⟩
  rw [hsol, hy1, Real.one_rpow]
  norm_num

end LinearSolver

/-! ### 2. Nonlinear FIVP Newton–Raphson Stage Solver and Contractive Solvability -/

section NonlinearSolver

/-- Stage history constant `c_n = w_{1,n} * y_{0,n-1}` in the nonlinear implicit stage equation.
-/
noncomputable def nflmm2StageConst (β : ℝ) (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  tailConv (nflmm2Weight β) y n

lemma nflmm2StageConst_def (β : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    nflmm2StageConst β y n = tailConv (nflmm2Weight β) y n := by rfl

@[simp, grind =]
theorem nflmm2StageConst_zero (β : ℝ) (y : ℕ → ℝ) :
    nflmm2StageConst β y 0 = 0 :=
  tailConv_zero _ _

@[simp, grind =]
theorem nflmm2StageConst_succ (β : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    nflmm2StageConst β y (n + 1) =
      ∑ k ∈ Finset.range (n + 1), nflmm2Weight β (k + 1) * y (n - k) :=
  tailConv_succ _ _ _

/-- Stage residual `F(u) = w_0 u - h^β f(t_n, u) + c_n` for a single implicit nonlinear FLMM step.
-/
noncomputable def nflmm2StageResidual (β h tₙ cₙ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  nflmm2Weight β 0 * u - h ^ β * f tₙ u + cₙ

lemma nflmm2StageResidual_def (β h tₙ cₙ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ) :
    nflmm2StageResidual β h tₙ cₙ f u = nflmm2Weight β 0 * u - h ^ β * f tₙ u + cₙ := by rfl

/-- Stage derivative `JF(u) = w_0 - h^β f_y(t_n, u)` for Newton–Raphson iteration. -/
noncomputable def nflmm2StageJacobian (β h tₙ : ℝ) (f_y : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  nflmm2Weight β 0 - h ^ β * f_y tₙ u

lemma nflmm2StageJacobian_def (β h tₙ : ℝ) (f_y : ℝ → ℝ → ℝ) (u : ℝ) :
    nflmm2StageJacobian β h tₙ f_y u = nflmm2Weight β 0 - h ^ β * f_y tₙ u := by rfl

/-- Root equivalence: the stage residual at `y n` with `cₙ = tailConv (nflmm2Weight β) y n` vanishes
if and only if `vecConv (nflmm2Weight β) y n = h^β f(t₀ + n h, y n)`. -/
theorem nflmm2StageResidual_eq_zero_iff (β h t₀ : ℝ) (f : ℝ → ℝ → ℝ) (y : ℕ → ℝ) (n : ℕ) :
    nflmm2StageResidual β h (t₀ + (n : ℝ) * h) (tailConv (nflmm2Weight β) y n) f (y n) = 0 ↔
      vecConv (nflmm2Weight β) y n = h ^ β * f (t₀ + (n : ℝ) * h) (y n) := by
  rw [nflmm2StageResidual_def, vecConv_eq_head_add_tailConv]
  constructor <;> intro h0 <;> linarith

/-- Exact scalar derivative of the stage residual `nflmm2StageResidual` at `u` when `f tₙ` has
derivative `f_y tₙ u` at `u`. -/
theorem hasDerivAt_nflmm2StageResidual {β h tₙ cₙ u : ℝ} {f f_y : ℝ → ℝ → ℝ}
    (hf : HasDerivAt (f tₙ) (f_y tₙ u) u) :
    HasDerivAt (nflmm2StageResidual β h tₙ cₙ f) (nflmm2StageJacobian β h tₙ f_y u) u := by
  have hd : HasDerivAt (fun x ↦ nflmm2Weight β 0 * x - h ^ β * f tₙ x + cₙ)
      (nflmm2Weight β 0 * 1 - h ^ β * f_y tₙ u) u :=
    (((hasDerivAt_id u).const_mul (nflmm2Weight β 0)).sub (hf.const_mul (h ^ β))).add_const cₙ
  refine hd.congr_deriv ?_
  rw [nflmm2StageJacobian_def, mul_one]

/-- Single Newton–Raphson update `u - F(u) / JF(u)` for the nonlinear stage equation. -/
noncomputable def nflmm2NewtonStep (β h tₙ cₙ : ℝ) (f f_y : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  u - nflmm2StageResidual β h tₙ cₙ f u / nflmm2StageJacobian β h tₙ f_y u

lemma nflmm2NewtonStep_def (β h tₙ cₙ : ℝ) (f f_y : ℝ → ℝ → ℝ) (u : ℝ) :
    nflmm2NewtonStep β h tₙ cₙ f f_y u =
      u - nflmm2StageResidual β h tₙ cₙ f u / nflmm2StageJacobian β h tₙ f_y u := by rfl

/-- Newton–Raphson iterate sequence starting from seed `ySeed` (chosen as `y_{n-1}` at stage `n`).
-/
noncomputable def nflmm2NewtonIter (β h tₙ cₙ : ℝ) (f f_y : ℝ → ℝ → ℝ) (ySeed : ℝ) : ℕ → ℝ
  | 0 => ySeed
  | k + 1 => nflmm2NewtonStep β h tₙ cₙ f f_y (nflmm2NewtonIter β h tₙ cₙ f f_y ySeed k)

@[simp, grind =]
theorem nflmm2NewtonIter_zero (β h tₙ cₙ : ℝ) (f f_y : ℝ → ℝ → ℝ) (ySeed : ℝ) :
    nflmm2NewtonIter β h tₙ cₙ f f_y ySeed 0 = ySeed := by rfl

@[simp, grind =]
theorem nflmm2NewtonIter_succ (β h tₙ cₙ : ℝ) (f f_y : ℝ → ℝ → ℝ) (ySeed : ℝ) (k : ℕ) :
    nflmm2NewtonIter β h tₙ cₙ f f_y ySeed (k + 1) =
      nflmm2NewtonStep β h tₙ cₙ f f_y (nflmm2NewtonIter β h tₙ cₙ f f_y ySeed k) := by rfl

/-- When the stage Jacobian is nonzero at `u`, `u` is a fixed point of `nflmm2NewtonStep` if and
only if it solves `nflmm2StageResidual ... u = 0`. -/
theorem nflmm2StageResidual_eq_zero_of_newton_fixedPoint {β h tₙ cₙ u : ℝ} {f f_y : ℝ → ℝ → ℝ}
    (hJ : nflmm2StageJacobian β h tₙ f_y u ≠ 0) :
    nflmm2NewtonStep β h tₙ cₙ f f_y u = u ↔ nflmm2StageResidual β h tₙ cₙ f u = 0 := by
  rw [nflmm2NewtonStep_def, sub_eq_self, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hJ, Or.inl⟩

/-- Limit soundness of Newton–Raphson iteration: any convergent sequence of iterates whose limit
`u*` is a point of continuity of `f tₙ` and `f_y tₙ` with nonzero Jacobian satisfies the stage
residual equation `nflmm2StageResidual ... u* = 0`. -/
theorem nflmm2StageResidual_eq_zero_of_tendsto_newtonIter {β h tₙ cₙ ySeed uStar : ℝ}
    {f f_y : ℝ → ℝ → ℝ}
    (hlim : Tendsto (nflmm2NewtonIter β h tₙ cₙ f f_y ySeed) atTop (𝓝 uStar))
    (hf : ContinuousAt (f tₙ) uStar) (hf_y : ContinuousAt (f_y tₙ) uStar)
    (hJ : nflmm2StageJacobian β h tₙ f_y uStar ≠ 0) :
    nflmm2StageResidual β h tₙ cₙ f uStar = 0 := by
  have hF_cont : ContinuousAt (nflmm2StageResidual β h tₙ cₙ f) uStar :=
    ((continuousAt_id.const_mul (nflmm2Weight β 0)).sub (hf.const_mul (h ^ β))).add
      continuousAt_const
  have hJ_cont : ContinuousAt (nflmm2StageJacobian β h tₙ f_y) uStar :=
    continuousAt_const.sub (hf_y.const_mul (h ^ β))
  have hStep_cont : ContinuousAt (nflmm2NewtonStep β h tₙ cₙ f f_y) uStar :=
    continuousAt_id.sub (hF_cont.div hJ_cont hJ)
  have h1 : Tendsto (fun k ↦ nflmm2NewtonIter β h tₙ cₙ f f_y ySeed (k + 1)) atTop
      (𝓝 (nflmm2NewtonStep β h tₙ cₙ f f_y uStar)) :=
    hStep_cont.tendsto.comp hlim
  have h2 : Tendsto (fun k ↦ nflmm2NewtonIter β h tₙ cₙ f f_y ySeed (k + 1)) atTop (𝓝 uStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hfix : nflmm2NewtonStep β h tₙ cₙ f f_y uStar = uStar := tendsto_nhds_unique h1 h2
  exact (nflmm2StageResidual_eq_zero_of_newton_fixedPoint hJ).mp hfix

/-- Fixed-point iteration operator `u ↦ (h^β f(t_n, u) - c_n) / (1 + β / 2)` associated with the
nonlinear implicit stage equation. -/
noncomputable def nflmm2StageFixedPoint (β h tₙ cₙ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  (h ^ β * f tₙ u - cₙ) / (1 + β / 2)

lemma nflmm2StageFixedPoint_def (β h tₙ cₙ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ) :
    nflmm2StageFixedPoint β h tₙ cₙ f u = (h ^ β * f tₙ u - cₙ) / (1 + β / 2) := by rfl

/-- Equivalence between fixed points of `nflmm2StageFixedPoint` and zeros of `nflmm2StageResidual`
when `1 + β / 2 ≠ 0`. -/
theorem nflmm2StageFixedPoint_eq_self_iff {β h tₙ cₙ u : ℝ} (hβ : 1 + β / 2 ≠ 0)
    (f : ℝ → ℝ → ℝ) :
    nflmm2StageFixedPoint β h tₙ cₙ f u = u ↔ nflmm2StageResidual β h tₙ cₙ f u = 0 := by
  rw [nflmm2StageFixedPoint_def, nflmm2StageResidual_def, nflmm2Weight_zero, div_eq_iff hβ]
  constructor <;> intro h <;> linarith

/-- Under `0 ≤ β`, `0 ≤ h`, and `LipschitzWith L (f tₙ)` with `h ^ β * L < 1 + β / 2`, the stage
fixed-point operator `nflmm2StageFixedPoint` is a strict contraction on `ℝ`. -/
theorem contractingWith_nflmm2StageFixedPoint {β h tₙ cₙ : ℝ} {L : ℝ≥0} {f : ℝ → ℝ → ℝ}
    (hβ : 0 ≤ β) (hh : 0 ≤ h) (hLip : LipschitzWith L (f tₙ))
    (hcond : h ^ β * (L : ℝ) < 1 + β / 2) :
    ContractingWith
      ⟨h ^ β * (L : ℝ) / (1 + β / 2),
        div_nonneg (mul_nonneg (Real.rpow_nonneg hh β) L.coe_nonneg) (by linarith)⟩
      (nflmm2StageFixedPoint β h tₙ cₙ f) := by
  have hden : 0 < 1 + β / 2 := by linarith
  have hp : 0 ≤ h ^ β := Real.rpow_nonneg hh β
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  · change h ^ β * (L : ℝ) / (1 + β / 2) < 1
    exact (div_lt_one hden).mpr hcond
  · change |nflmm2StageFixedPoint β h tₙ cₙ f u - nflmm2StageFixedPoint β h tₙ cₙ f v| ≤
      (h ^ β * (L : ℝ) / (1 + β / 2)) * |u - v|
    have hdiff : nflmm2StageFixedPoint β h tₙ cₙ f u - nflmm2StageFixedPoint β h tₙ cₙ f v =
        (h ^ β / (1 + β / 2)) * (f tₙ u - f tₙ v) := by
      simp only [nflmm2StageFixedPoint_def]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hp hden.le)]
    have hdist : |f tₙ u - f tₙ v| ≤ (L : ℝ) * |u - v| := by
      simpa [Real.dist_eq] using hLip.dist_le_mul u v
    calc
      (h ^ β / (1 + β / 2)) * |f tₙ u - f tₙ v|
          ≤ (h ^ β / (1 + β / 2)) * ((L : ℝ) * |u - v|) :=
        mul_le_mul_of_nonneg_left hdist (div_nonneg hp hden.le)
      _ = (h ^ β * (L : ℝ) / (1 + β / 2)) * |u - v| := by ring

/-- Unique stage solvability via the Banach fixed-point theorem: for `0 ≤ β`, `0 ≤ h`, and
`LipschitzWith L (f tₙ)` satisfying `h ^ β * L < 1 + β / 2`, there exists a unique `u* : ℝ` with
`nflmm2StageResidual β h tₙ cₙ f u* = 0`. -/
theorem existsUnique_nflmm2StageResidual_eq_zero_of_lipschitz {β h tₙ cₙ : ℝ} {L : ℝ≥0}
    {f : ℝ → ℝ → ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (hLip : LipschitzWith L (f tₙ))
    (hcond : h ^ β * (L : ℝ) < 1 + β / 2) :
    ∃! uStar : ℝ, nflmm2StageResidual β h tₙ cₙ f uStar = 0 := by
  have hc := contractingWith_nflmm2StageFixedPoint (cₙ := cₙ) hβ hh hLip hcond
  have hden : 1 + β / 2 ≠ 0 := by linarith
  refine ⟨hc.fixedPoint _, (nflmm2StageFixedPoint_eq_self_iff hden f).mp hc.fixedPoint_isFixedPt,
    fun u hu ↦ ?_⟩
  exact hc.fixedPoint_unique ((nflmm2StageFixedPoint_eq_self_iff hden f).mpr hu)

end NonlinearSolver

/-! ### 3. Nonlinear Benchmark Problem, $C^4$ Regularity, and Exact Solution Verification -/

section NumericalBenchmark

/-- Causal source function `f(t, y)` for the nonlinear benchmark fractional initial value problem
on `[0, 1]`. -/
noncomputable def testSource (β t y : ℝ) : ℝ :=
  if 0 ≤ t then
    (Real.Gamma (2 * β + 5) / Real.Gamma (β + 5)) * t ^ (β + 4) -
      (240 / Real.Gamma (6 - β)) * t ^ (5 - β) + (t ^ (2 * β + 4) - 2 * t ^ 5) ^ 2 - y ^ 2
  else -y ^ 2

lemma testSource_def (β t y : ℝ) :
    testSource β t y =
      if 0 ≤ t then
        (Real.Gamma (2 * β + 5) / Real.Gamma (β + 5)) * t ^ (β + 4) -
          (240 / Real.Gamma (6 - β)) * t ^ (5 - β) + (t ^ (2 * β + 4) - 2 * t ^ 5) ^ 2 - y ^ 2
      else -y ^ 2 := by rfl

@[simp, grind =]
theorem testSource_of_nonneg {β t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    testSource β t y =
      (Real.Gamma (2 * β + 5) / Real.Gamma (β + 5)) * t ^ (β + 4) -
        (240 / Real.Gamma (6 - β)) * t ^ (5 - β) + (t ^ (2 * β + 4) - 2 * t ^ 5) ^ 2 - y ^ 2 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

@[simp, grind =]
theorem testSource_of_lt {β t : ℝ} (ht : t < 0) (y : ℝ) : testSource β t y = -y ^ 2 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt ht h)

/-- Causal zero-extended exact solution `y(t) = t^{2β + 4} - 2 t^5` (`t ≥ 0`), `0` (`t < 0`) of
the nonlinear benchmark problem. -/
noncomputable def testExactSol (β t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ (2 * β + 4) - 2 * t ^ 5 else 0

lemma testExactSol_def (β t : ℝ) :
    testExactSol β t = if 0 ≤ t then t ^ (2 * β + 4) - 2 * t ^ 5 else 0 := by rfl

@[simp, grind =]
theorem testExactSol_of_nonneg {β t : ℝ} (ht : 0 ≤ t) :
    testExactSol β t = t ^ (2 * β + 4) - 2 * t ^ 5 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

/-- For `β > 0` and `τ ≤ 0`, `testExactSol β τ = 0`. -/
theorem testExactSol_of_le_zero {β τ : ℝ} (hβ : 0 < β) (hτ : τ ≤ 0) :
    testExactSol β τ = 0 := by
  rcases lt_or_eq_of_le hτ with hlt | rfl
  · exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hlt h)
  · rw [testExactSol_of_nonneg le_rfl, Real.zero_rpow (by linarith)]
    norm_num

@[grind =]
theorem testExactSol_zero {β : ℝ} (hβ : 0 < β) : testExactSol β 0 = 0 :=
  testExactSol_of_le_zero hβ le_rfl

/-- Evaluation of `testSource β t` along the exact trajectory `testExactSol β t` for `t ≥ 0`. -/
theorem testSource_eval_testExactSol {β t : ℝ} (ht : 0 ≤ t) :
    testSource β t (testExactSol β t) =
      (Real.Gamma (2 * β + 5) / Real.Gamma (β + 5)) * t ^ (β + 4) -
        (240 / Real.Gamma (6 - β)) * t ^ (5 - β) := by
  rw [testSource_of_nonneg ht, testExactSol_of_nonneg ht]
  ring

private lemma hasDerivAt_posRpow {γ : ℝ} (hγ : 1 < γ) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if 0 ≤ s then s ^ γ else 0)
      (γ * (if 0 ≤ τ then τ ^ (γ - 1) else 0)) τ := by
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · have hev : (fun s : ℝ ↦ if 0 ≤ s then s ^ γ else 0) =ᶠ[𝓝 τ] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hneg] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hs h)
    simpa [not_le_of_gt hneg] using (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : γ * (if (0 : ℝ) ≤ 0 then (0 : ℝ) ^ (γ - 1) else 0) = 0 := by
      simp [Real.zero_rpow (sub_pos.mpr hγ).ne']
    rw [h0]
    have hlim : Tendsto (fun u : ℝ ↦ |u| ^ (γ - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ |x| ^ (γ - 1)) 0 :=
        (continuous_abs.continuousAt).rpow_const (Or.inr (sub_pos.mpr hγ).le)
      simpa [Real.zero_rpow (sub_pos.mpr hγ).ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    simp only [zero_add, Real.zero_rpow (by linarith : γ ≠ 0), le_refl, ↓reduceIte, sub_zero,
      smul_eq_mul, Real.norm_eq_abs]
    split_ifs with hu0
    · have hupos : 0 < u := lt_of_le_of_ne hu0 hu.symm
      rw [abs_of_pos hupos,
        show u⁻¹ * u ^ γ = u ^ (γ - 1) by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hupos]; congr 1; ring,
        abs_of_pos (Real.rpow_pos_of_pos hupos _)]
    · rw [mul_zero, abs_zero]
      exact Real.rpow_nonneg (abs_nonneg u) _
  · have hev : (fun s : ℝ ↦ if 0 ≤ s then s ^ γ else 0) =ᶠ[𝓝 τ] fun s ↦ s ^ γ := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_Ioi.mp hs).le)
    have hd_pos : HasDerivAt (fun s : ℝ ↦ s ^ γ) (γ * τ ^ (γ - 1)) τ := by
      simpa using (hasDerivAt_id' τ).rpow_const (p := γ) (Or.inl hpos.ne')
    simpa [hpos.le] using hd_pos.congr_of_eventuallyEq hev

/-- Global $C^n(\mathbb{R})$ regularity of the zero-extended power function `t ↦ max(t, 0)^γ`
across `t = 0` whenever `(n : ℝ) < γ`. -/
theorem contDiff_nat_posRpow {n : ℕ} {γ : ℝ} (hγ : (n : ℝ) < γ) :
    ContDiff ℝ n (fun t : ℝ ↦ if 0 ≤ t then t ^ γ else 0) := by
  induction n generalizing γ with
  | zero =>
    rw [Nat.cast_zero] at hγ ⊢
    rw [contDiff_zero]
    refine Continuous.if_le (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hγ.le)
      continuous_const continuous_const continuous_id fun x hx ↦ ?_
    subst hx
    simp [Real.zero_rpow hγ.ne']
  | succ n ih =>
    have hγ1 : 1 < γ := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact h1.trans_lt hγ
    have hγ_sub : (n : ℝ) < γ - 1 := by
      rw [Nat.cast_succ] at hγ
      linarith
    have hd : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ if 0 ≤ s then s ^ γ else 0)
        (γ * (if 0 ≤ τ then τ ^ (γ - 1) else 0)) τ := fun τ ↦ hasDerivAt_posRpow hγ1 τ
    have hdiff : Differentiable ℝ (fun s : ℝ ↦ if 0 ≤ s then s ^ γ else 0) :=
      fun τ ↦ (hd τ).differentiableAt
    have hder_eq : deriv (fun s : ℝ ↦ if 0 ≤ s then s ^ γ else 0) =
        fun τ ↦ γ * (if 0 ≤ τ then τ ^ (γ - 1) else 0) :=
      funext fun τ ↦ (hd τ).deriv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
    rw [hder_eq]
    exact contDiff_const.mul (ih hγ_sub)

private lemma testExactSol_eq_posRpow_sub (β : ℝ) :
    testExactSol β =
      (fun t : ℝ ↦ if 0 ≤ t then t ^ (2 * β + 4) else 0) -
        (2 : ℝ) • (fun t : ℝ ↦ if 0 ≤ t then t ^ (5 : ℝ) else 0) := by
  ext t
  change testExactSol β t =
    (if 0 ≤ t then t ^ (2 * β + 4) else 0) - 2 * (if 0 ≤ t then t ^ (5 : ℝ) else 0)
  by_cases ht : 0 ≤ t
  · rw [testExactSol_of_nonneg ht, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ht),
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · rw [testExactSol_def, ite_eq_right_iff.mpr fun h ↦ False.elim (ht h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (ht h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)]
    ring

/-- Global $C^4(\mathbb{R})$ regularity of `testExactSol β` across `t = 0` for every `β > 0`. -/
theorem contDiff_four_testExactSol {β : ℝ} (hβ : 0 < β) : ContDiff ℝ 4 (testExactSol β) := by
  rw [testExactSol_eq_posRpow_sub]
  have h1 : ContDiff ℝ 4 (fun t : ℝ ↦ if 0 ≤ t then t ^ (2 * β + 4) else 0) :=
    contDiff_nat_posRpow (n := 4) (by norm_num; linarith)
  have h2 : ContDiff ℝ 4 (fun t : ℝ ↦ if 0 ≤ t then t ^ (5 : ℝ) else 0) :=
    contDiff_nat_posRpow (n := 4) (by norm_num)
  exact h1.sub ((contDiff_const (c := (2 : ℝ))).smul h2)

private lemma deriv_testExactSol_zero {β : ℝ} (hβ : 0 < β) :
    deriv (testExactSol β) 0 = 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ if 0 ≤ s then s ^ (2 * β + 4) else 0) 0 0 := by
    simpa [Real.zero_rpow (by linarith : 2 * β + 4 - 1 ≠ 0)] using
      hasDerivAt_posRpow (γ := 2 * β + 4) (by linarith) 0
  have h2 : HasDerivAt (fun s : ℝ ↦ if 0 ≤ s then s ^ (5 : ℝ) else 0) 0 0 := by
    simpa [Real.zero_rpow (by norm_num : (5 : ℝ) - 1 ≠ 0)] using
      hasDerivAt_posRpow (γ := 5) (by norm_num) 0
  have hsub : HasDerivAt (testExactSol β) (0 - 2 * 0) 0 := by
    rw [testExactSol_eq_posRpow_sub]
    exact h1.sub (h2.const_mul 2)
  simpa using hsub.deriv

private lemma caputoDerivAt_testExactSol_of_pos {β t : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (ht : 0 < t) :
    caputoDerivAt β 0 (testExactSol β) t =
      (Real.Gamma (2 * β + 5) / Real.Gamma (β + 5)) * t ^ (β + 4) -
        (240 / Real.Gamma (6 - β)) * t ^ (5 - β) := by
  let u₁ : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then τ ^ (2 * β + 4) else 0
  let u₂ : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then τ ^ (5 : ℝ) else 0
  have hu₁_cd : ContDiff ℝ 1 u₁ := contDiff_one_posRpow (by linarith)
  have hu₂_cd : ContDiff ℝ 1 u₂ := contDiff_one_posRpow (by norm_num)
  have hsol_eq : testExactSol β = u₁ - (2 : ℝ) • u₂ := testExactSol_eq_posRpow_sub β
  have hder_eq : deriv (testExactSol β) = deriv u₁ - (2 : ℝ) • deriv u₂ := by
    rw [hsol_eq]
    ext τ
    have hd1 : DifferentiableAt ℝ u₁ τ := hu₁_cd.differentiable one_ne_zero τ
    have hd2 : DifferentiableAt ℝ u₂ τ := hu₂_cd.differentiable one_ne_zero τ
    change deriv (u₁ - fun s ↦ 2 * u₂ s) τ = deriv u₁ τ - 2 * deriv u₂ τ
    rw [deriv_sub hd1 (hd2.const_mul 2), deriv_const_mul 2 hd2]
  have hceil : ⌈β⌉₊ = 1 := ceil_eq_one_of_mem_Ioc hβ₀ hβ₁
  have hsplit : caputoDerivAt β 0 (testExactSol β) t =
      caputoDerivAt β 0 u₁ t - 2 * caputoDerivAt β 0 u₂ t := by
    rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
    · simp only [caputoDerivAt_one, hder_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [caputoDerivAt_def, hceil, Nat.cast_one, iteratedDeriv_one,
        rlIntegral_of_pos (sub_pos.mpr hβ_lt), hder_eq]
      have hα : 0 < 1 - β := sub_pos.mpr hβ_lt
      have hd₁_cont : Continuous (deriv u₁) := hu₁_cd.continuous_deriv le_rfl
      have hd₂_cont : Continuous (deriv u₂) := hu₂_cd.continuous_deriv le_rfl
      have hi₁ := ContinuousOn.riemannLiouvilleIntegrable (a := 0) (x := t) hα hd₁_cont.continuousOn
      have hi₂ := ContinuousOn.riemannLiouvilleIntegrable (a := 0) (x := t) hα
        (hd₂_cont.const_smul (2 : ℝ)).continuousOn
      rw [MeasureTheory.riemannLiouvilleIntegral_sub hi₁ hi₂,
        MeasureTheory.riemannLiouvilleIntegral_const_smul]
      rfl
  have hG6 : Real.Gamma 6 = 120 := by
    rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hc1 := caputoDerivAt_posRpow_zero hβ₀ hβ₁ (by linarith : 0 < 2 * β + 4) ht
  have hc2 := caputoDerivAt_posRpow_zero hβ₀ hβ₁ (by norm_num : (0 : ℝ) < 5) ht
  rw [hsplit]
  change caputoDerivAt β 0 u₁ t - 2 * caputoDerivAt β 0 u₂ t = _
  rw [hc1, hc2]
  rw [show 2 * β + 4 + 1 = 2 * β + 5 by ring,
    show 2 * β + 4 - β + 1 = β + 5 by ring,
    show 2 * β + 4 - β = β + 4 by ring,
    show (5 : ℝ) + 1 = 6 by norm_num,
    show (5 : ℝ) - β + 1 = 6 - β by ring, hG6]
  ring

private lemma deriv_rlIntegral_testExactSol_zero {β : ℝ} (hβ₀ : 0 < β) (hβ_lt : β < 1) :
    deriv (rlIntegral (1 - β) 0 (testExactSol β)) 0 = 0 := by
  let g : ℝ → ℝ := rlIntegral (1 - β) 0 (testExactSol β)
  have hα : 0 < 1 - β := sub_pos.mpr hβ_lt
  have hd : HasDerivAt g 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hg0 : g 0 = 0 := rlIntegral_same hα 0 _
    rw [hg0]
    have hlim : Tendsto (fun u : ℝ ↦ (3 / Real.Gamma (2 - β)) * |u| ^ (1 - β))
        (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (3 / Real.Gamma (2 - β)) * |x| ^ (1 - β)) 0 :=
        continuousAt_const.mul ((continuous_abs.continuousAt).rpow_const (Or.inr hα.le))
      simpa [Real.zero_rpow hα.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)]
      with u (hu_ne : u ≠ 0) hu_Ioo
    simp only [zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · have hgu : g u = 0 := rlIntegral_of_le hα hu_neg.le _
      rw [hgu, mul_zero, abs_zero]
      have hG2 : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
      exact mul_nonneg (div_nonneg (by norm_num) hG2.le) (Real.rpow_nonneg (abs_nonneg u) _)
    · have hu_le : u ≤ 1 := hu_Ioo.2.le
      have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos hα
      have hG2 : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
      have hconst_int : IntegrableOn
          (fun τ : ℝ ↦ ((u - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * (3 * u)) (Ioo 0 u) := by
        have h1 := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable
          (a := 0) (x := u) hα (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (3 * u)) (Icc 0 u))
        rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
        simpa [smul_eq_mul] using h1
      have hgu_le : |g u| ≤ (3 * u) * (u ^ (1 - β) / Real.Gamma (2 - β)) := by
        have hgu_eq : g u =
            ∫ τ in Ioo 0 u, ((u - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * testExactSol β τ := by
          dsimp [g]
          rw [rlIntegral_of_pos hα, MeasureTheory.riemannLiouvilleIntegral_def]
          rfl
        have hnorm : |g u| ≤
            ∫ τ in Ioo 0 u, ((u - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * (3 * u) := by
          rw [hgu_eq, ← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hconst_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hτ_pos : 0 < τ := hτ.1
          have hτ_lt : τ < u := hτ.2
          have hτ_le1 : τ ≤ 1 := hτ_lt.le.trans hu_le
          have h1 : τ ^ (2 * β + 4) ≤ u := by
            have hpow : τ ^ (2 * β + 4) ≤ τ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by linarith)
            rw [Real.rpow_one] at hpow
            exact hpow.trans hτ_lt.le
          have h2 : τ ^ 5 ≤ u := by
            have hpow : τ ^ 5 ≤ τ := by
              rw [show τ ^ 5 = τ * τ ^ 4 by ring]
              exact mul_le_of_le_one_right hτ_pos.le (pow_le_one₀ hτ_pos.le hτ_le1)
            exact hpow.trans hτ_lt.le
          have hsol_le : |testExactSol β τ| ≤ 3 * u := by
            rw [testExactSol_of_nonneg hτ_pos.le]
            have hpow1_nn : 0 ≤ τ ^ (2 * β + 4) := Real.rpow_nonneg hτ_pos.le _
            have hpow2_nn : 0 ≤ τ ^ 5 := pow_nonneg hτ_pos.le 5
            rw [abs_le]
            constructor <;> linarith
          rw [Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hτ_lt) _), abs_of_pos hG1]
          exact mul_le_mul_of_nonneg_left hsol_le (by positivity)
        have hint_val :
            (∫ τ in Ioo 0 u, ((u - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * (3 * u)) =
              (3 * u) * (u ^ (1 - β) / Real.Gamma (2 - β)) := by
          have hrpow := MeasureTheory.riemannLiouvilleIntegral_sub_rpow
            (α := 1 - β) (β := 0) (a := 0) (x := u) hα (by norm_num) hu_pos
          simp only [sub_zero, Real.rpow_zero, zero_add, Real.Gamma_one, one_div] at hrpow
          rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrpow
          have hrhs :
              (∫ τ in Ioo 0 u, ((u - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * (3 * u)) =
                (3 * u) *
                  ∫ τ in Ioo 0 u, ((u - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • (1 : ℝ) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
            simp only [smul_eq_mul, mul_one]; ring
          rw [hrhs, hrpow, add_zero, show 1 - β + 1 = 2 - β by ring, inv_eq_one_div]
          ring
        exact hnorm.trans_eq hint_val
      rw [abs_mul, abs_inv, abs_of_pos hu_pos]
      calc
        u⁻¹ * |g u| ≤ u⁻¹ * ((3 * u) * (u ^ (1 - β) / Real.Gamma (2 - β))) :=
          mul_le_mul_of_nonneg_left hgu_le (inv_nonneg.mpr hu_pos.le)
        _ = (3 / Real.Gamma (2 - β)) * u ^ (1 - β) := by
          field_simp [hu_pos.ne']
  exact hd.deriv

/-- Exact Riemann–Liouville fractional derivative of `testExactSol β` for all `0 < β ≤ 1` and
all `t ≥ 0`. -/
theorem rlDeriv_testExactSol {β t : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) :
    rlDeriv β 0 (testExactSol β) t =
      (Real.Gamma (2 * β + 5) / Real.Gamma (β + 5)) * t ^ (β + 4) -
        (240 / Real.Gamma (6 - β)) * t ^ (5 - β) := by
  have hcd : ContDiff ℝ ⌈β⌉₊ (testExactSol β) :=
    (contDiff_four_testExactSol hβ₀).of_le
      (by rw [ceil_eq_one_of_mem_Ioc hβ₀ hβ₁]; decide)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hrhs : (Real.Gamma (2 * β + 5) / Real.Gamma (β + 5)) * (0 : ℝ) ^ (β + 4) -
        (240 / Real.Gamma (6 - β)) * (0 : ℝ) ^ (5 - β) = 0 := by
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      ring
    rw [hrhs]
    rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
    · rw [rlDeriv_one]
      exact deriv_testExactSol_zero one_pos
    · rw [rlDeriv_def, ceil_eq_one_of_mem_Ioc hβ₀ hβ₁, Nat.cast_one, iteratedDeriv_one]
      exact deriv_rlIntegral_testExactSol_zero hβ₀ hβ_lt
  · have hzero : ∀ k < ⌈β⌉₊, iteratedDeriv k (testExactSol β) 0 = 0 := by
      rw [ceil_eq_one_of_mem_Ioc hβ₀ hβ₁]
      intro k hk
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      simpa using testExactSol_zero hβ₀
    rw [rlDeriv_eq_caputoDerivAt_of_iteratedDeriv_eq_zero hβ₀ ht_pos hcd hzero]
    exact caputoDerivAt_testExactSol_of_pos hβ₀ hβ₁ ht_pos

/-- Coincidence of the Caputo and Riemann–Liouville fractional derivatives of `testExactSol β` for
all `0 < β ≤ 1` and all `t ≥ 0`. -/
theorem caputoDerivAt_testExactSol {β t : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) :
    caputoDerivAt β 0 (testExactSol β) t = rlDeriv β 0 (testExactSol β) t := by
  rw [rlDeriv_testExactSol hβ₀ hβ₁ ht]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero, mul_zero, sub_zero]
    rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
    · rw [caputoDerivAt_one]
      exact deriv_testExactSol_zero one_pos
    · rw [caputoDerivAt_def, ceil_eq_one_of_mem_Ioc hβ₀ hβ₁, Nat.cast_one]
      exact rlIntegral_same (sub_pos.mpr hβ_lt) 0 _
  · exact caputoDerivAt_testExactSol_of_pos hβ₀ hβ₁ ht_pos

/-- Exact pointwise FIVP equation satisfied by `testExactSol β` for `0 < β ≤ 1` and `t ≥ 0`. -/
theorem caputoDerivAt_testExactSol_eq_testSource {β t : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (ht : 0 ≤ t) :
    caputoDerivAt β 0 (testExactSol β) t = testSource β t (testExactSol β t) := by
  rw [caputoDerivAt_testExactSol hβ₀ hβ₁ ht, rlDeriv_testExactSol hβ₀ hβ₁ ht,
    testSource_eval_testExactSol ht]

/-- `testExactSol β` satisfies the homogeneous origin Riemann–Liouville FIVP on `[0, 1]` for all
`0 < β ≤ 1`. -/
theorem solvesHomogOriginRLFIVP_testExactSol {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    SolvesHomogOriginRLFIVP β 1 (testSource β) (testExactSol β) := by
  rw [solvesHomogOriginRLFIVP_def, ceil_eq_one_of_mem_Ioc hβ₀ hβ₁]
  refine ⟨fun t ht ↦ ?_, fun k hk ↦ ?_⟩
  · rw [rlDeriv_testExactSol hβ₀ hβ₁ ht.1.le, testSource_eval_testExactSol ht.1.le]
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simpa using testExactSol_zero hβ₀

/-- `testExactSol β` satisfies the Caputo FIVP on `[0, 1]` with `y(0) = 0` for all `0 < β ≤ 1`.
-/
theorem solvesCaputoFIVP_testExactSol {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    SolvesCaputoFIVP β 0 1 (testSource β) 0 (testExactSol β) := by
  rw [solvesCaputoFIVP_def]
  exact ⟨fun t ht ↦ caputoDerivAt_testExactSol_eq_testSource hβ₀ hβ₁ ht.1.le,
    testExactSol_zero hβ₀⟩

/-- Specialization of regularity and FIVP solvability to the four tested benchmark orders
`β ∈ {2/5, 3/5, 4/5, 1}` (`0.4, 0.6, 0.8, 1.0`). -/
theorem testExactSol_tested_orders {β : ℝ}
    (hβ : β ∈ ({2 / 5, 3 / 5, 4 / 5, 1} : Set ℝ)) :
    ContDiff ℝ 4 (testExactSol β) ∧
      SolvesHomogOriginRLFIVP β 1 (testSource β) (testExactSol β) ∧
      SolvesCaputoFIVP β 0 1 (testSource β) 0 (testExactSol β) := by
  have hmem : 0 < β ∧ β ≤ 1 := by
    rcases hβ with rfl | rfl | rfl | rfl <;> norm_num
  exact ⟨contDiff_four_testExactSol hmem.1,
    solvesHomogOriginRLFIVP_testExactSol hmem.1 hmem.2,
    solvesCaputoFIVP_testExactSol hmem.1 hmem.2⟩

/-- Local Lipschitz continuity of `testSource β t` on bounded state intervals `[-R, R]`. -/
theorem abs_testSource_sub_le {β t R u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |testSource β t u - testSource β t v| ≤ (2 * R) * |u - v| := by
  have hdiff : testSource β t u - testSource β t v = -(u + v) * (u - v) := by
    by_cases ht : 0 ≤ t
    · rw [testSource_of_nonneg ht, testSource_of_nonneg ht]; ring
    · rw [testSource_of_lt (lt_of_not_ge ht), testSource_of_lt (lt_of_not_ge ht)]; ring
  rw [hdiff, abs_mul, abs_neg]
  have huv : |u + v| ≤ 2 * R := by
    calc
      |u + v| ≤ |u| + |v| := abs_add_le u v
      _ ≤ R + R := add_le_add hu hv
      _ = 2 * R := by ring
  exact mul_le_mul_of_nonneg_right huv (abs_nonneg _)

/-- Uniform bound `|testExactSol β t| ≤ 2` on `[0, 1]` for `0 < β`. -/
theorem abs_testExactSol_le_two {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Icc 0 1) :
    |testExactSol β t| ≤ 2 := by
  rw [testExactSol_of_nonneg ht.1]
  have h1_nn : 0 ≤ t ^ (2 * β + 4) := Real.rpow_nonneg ht.1 _
  have h1_le : t ^ (2 * β + 4) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (by linarith)
  have h2_nn : 0 ≤ t ^ 5 := pow_nonneg ht.1 5
  have h2_le : t ^ 5 ≤ 1 := pow_le_one₀ ht.1 ht.2
  rw [abs_le]
  constructor <;> linarith

/-- Uniqueness of `testExactSol β` on `[0, 1]` among all `C^1` solutions of the benchmark Caputo
FIVP bounded in absolute value by `R` on `[0, 1]`. -/
theorem solvesCaputoFIVP_testSource_unique {β R : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y) (hsol : SolvesCaputoFIVP β 0 1 (testSource β) 0 y)
    (hbd : ∀ t ∈ Icc 0 1, |y t| ≤ R) :
    EqOn y (testExactSol β) (Icc 0 1) := by
  let M : ℝ := max R 2
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_right R 2)
  let clamp : ℝ → ℝ := fun u ↦ max (-M) (min M u)
  let fClamp : ℝ → ℝ → ℝ := fun t u ↦ testSource β t (clamp u)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_bd : ∀ u : ℝ, |clamp u| ≤ M := fun u ↦ by
    dsimp [clamp]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ u : ℝ, |u| ≤ M → clamp u = u := fun u hu ↦ by
    dsimp [clamp]
    rw [abs_le] at hu
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hclamp_lip : ∀ u v : ℝ, |clamp u - clamp v| ≤ |u - v| := fun u v ↦ by
    dsimp [clamp]
    calc
      |max (-M) (min M u) - max (-M) (min M v)|
          = |max (min M u) (-M) - max (min M v) (-M)| := by
        rw [max_comm (-M) (min M u), max_comm (-M) (min M v)]
      _ ≤ |min M u - min M v| := abs_max_sub_max_le_abs _ _ _
      _ ≤ max |M - M| |u - v| := abs_min_sub_min_le_max M u M v
      _ = |u - v| := by simp
  have hf_cont : Continuous (Function.uncurry (testSource β)) := by
    let g₁ : ℝ → ℝ := fun t ↦
      (Real.Gamma (2 * β + 5) / Real.Gamma (β + 5)) * t ^ (β + 4) -
        (240 / Real.Gamma (6 - β)) * t ^ (5 - β) + (t ^ (2 * β + 4) - 2 * t ^ 5) ^ 2
    have hg₁_cont : Continuous g₁ := by
      have hp1 : Continuous (fun t : ℝ ↦ t ^ (β + 4)) :=
        Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)
      have hp2 : Continuous (fun t : ℝ ↦ t ^ (5 - β)) :=
        Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)
      have hp3 : Continuous (fun t : ℝ ↦ t ^ (2 * β + 4)) :=
        Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)
      exact ((continuous_const.mul hp1).sub (continuous_const.mul hp2)).add
        ((hp3.sub (continuous_const.mul (continuous_id.pow 5))).pow 2)
    have hbranch : Continuous (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then g₁ p.1 - p.2 ^ 2 else -p.2 ^ 2) := by
      refine Continuous.if_le ((hg₁_cont.comp continuous_fst).sub (continuous_snd.pow 2))
        (continuous_snd.pow 2).neg continuous_const continuous_fst fun p hp ↦ ?_
      have hp0 : p.1 = 0 := hp.symm
      simp [g₁, hp0, Real.zero_rpow (by linarith : β + 4 ≠ 0),
        Real.zero_rpow (by linarith : 5 - β ≠ 0), Real.zero_rpow (by linarith : 2 * β + 4 ≠ 0)]
    refine hbranch.congr fun ⟨t, u⟩ ↦ ?_
    dsimp only [Function.uncurry]
    by_cases ht : 0 ≤ t
    · simp [ht, g₁]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ht h), testSource_of_lt (lt_of_not_ge ht)]
  have hfClamp_cont : Continuous (Function.uncurry fClamp) :=
    hf_cont.comp (continuous_fst.prodMk (hclamp_cont.comp continuous_snd))
  have hfClamp_lip : ∃ L ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : ℝ,
      |fClamp t u - fClamp t v| ≤ L * |u - v| := by
    refine ⟨2 * M, mul_nonneg (by norm_num) hM, fun t _ u v ↦ ?_⟩
    exact (abs_testSource_sub_le (hclamp_bd u) (hclamp_bd v)).trans
      (mul_le_mul_of_nonneg_left (hclamp_lip u v) (mul_nonneg (by norm_num) hM))
  rw [solvesCaputoFIVP_def] at hsol
  have hsol_y : SolvesCaputoFIVP β 0 1 fClamp 0 y := by
    rw [solvesCaputoFIVP_def]
    refine ⟨fun t ht ↦ ?_, hsol.2⟩
    rw [hsol.1 t ht]
    dsimp [fClamp]
    rw [hclamp_eq (y t) ((hbd t (Ioc_subset_Icc_self ht)).trans (le_max_left R 2))]
  have hsol_exact := solvesCaputoFIVP_testExactSol hβ₀ hβ₁
  rw [solvesCaputoFIVP_def] at hsol_exact
  have hsol_ex : SolvesCaputoFIVP β 0 1 fClamp 0 (testExactSol β) := by
    rw [solvesCaputoFIVP_def]
    refine ⟨fun t ht ↦ ?_, hsol_exact.2⟩
    rw [hsol_exact.1 t ht]
    dsimp [fClamp]
    rw [hclamp_eq (testExactSol β t)
      ((abs_testExactSol_le_two hβ₀ (Ioc_subset_Icc_self ht)).trans (le_max_right R 2))]
  have hex_cd : ContDiff ℝ 1 (testExactSol β) :=
    (contDiff_four_testExactSol hβ₀).of_le (by decide)
  exact solvesCaputoFIVP_unique_on_Icc hβ₀ hβ₁ one_pos hfClamp_cont hfClamp_lip
    hy hex_cd hsol_y hsol_ex

end NumericalBenchmark

/-! ### 4. Dyadic Grid Refinement and Computational Convergence Order -/

section ComputationalOrder

/-- Number of subintervals `M = 2^j` at dyadic refinement level `j`. -/
def dyadicMeshCount (j : ℕ) : ℕ := 2 ^ j

lemma dyadicMeshCount_def (j : ℕ) : dyadicMeshCount j = 2 ^ j := by rfl

theorem dyadicMeshCount_pos (j : ℕ) : 0 < dyadicMeshCount j :=
  pow_pos (by norm_num) j

/-- Dyadic grid step size `h_j = 1 / 2^j` on `[0, 1]`. -/
noncomputable def dyadicStep (j : ℕ) : ℝ := 1 / (2 ^ j : ℝ)

lemma dyadicStep_def (j : ℕ) : dyadicStep j = 1 / (2 ^ j : ℝ) := by rfl

theorem dyadicStep_pos (j : ℕ) : 0 < dyadicStep j := by
  rw [dyadicStep_def]
  positivity

theorem dyadicStep_eq_inv_dyadicMeshCount (j : ℕ) :
    dyadicStep j = 1 / (dyadicMeshCount j : ℝ) := by
  rw [dyadicStep_def, dyadicMeshCount_def, Nat.cast_pow, Nat.cast_ofNat]

@[simp, grind =]
theorem dyadicStep_div (j : ℕ) : dyadicStep (j + 1) / dyadicStep j = 1 / 2 := by
  rw [dyadicStep_def, dyadicStep_def, pow_succ]
  field_simp

/-- Maximum absolute nodal error `max_{0 ≤ n ≤ M} |yExact(n / M) - yApprox(n)|` on the uniform
`M`-subinterval grid over `[0, 1]`. -/
noncomputable def maxGridError (yExact : ℝ → ℝ) (M : ℕ) (yApprox : ℕ → ℝ) : ℝ :=
  Finset.sup' (Finset.range (M + 1)) Finset.nonempty_range_add_one
    (fun n ↦ |yExact ((n : ℝ) / (M : ℝ)) - yApprox n|)

lemma maxGridError_def (yExact : ℝ → ℝ) (M : ℕ) (yApprox : ℕ → ℝ) :
    maxGridError yExact M yApprox =
      Finset.sup' (Finset.range (M + 1)) Finset.nonempty_range_add_one
        (fun n ↦ |yExact ((n : ℝ) / (M : ℝ)) - yApprox n|) := by rfl

theorem abs_sub_le_maxGridError (yExact : ℝ → ℝ) {M n : ℕ} (yApprox : ℕ → ℝ) (hn : n ≤ M) :
    |yExact ((n : ℝ) / (M : ℝ)) - yApprox n| ≤ maxGridError yExact M yApprox :=
  Finset.le_sup' (fun k : ℕ ↦ |yExact ((k : ℝ) / (M : ℝ)) - yApprox k|)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem maxGridError_nonneg (yExact : ℝ → ℝ) (M : ℕ) (yApprox : ℕ → ℝ) :
    0 ≤ maxGridError yExact M yApprox :=
  (abs_nonneg _).trans (abs_sub_le_maxGridError yExact yApprox (Nat.zero_le M))

/-- Computational order of convergence `log(E(j + 1) / E(j)) / log(h(j + 1) / h(j))` between
consecutive refinement levels `j` and `j + 1`. -/
noncomputable def computationalOrder (E h : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.log (E (j + 1) / E j) / Real.log (h (j + 1) / h j)

lemma computationalOrder_def (E h : ℕ → ℝ) (j : ℕ) :
    computationalOrder E h j = Real.log (E (j + 1) / E j) / Real.log (h (j + 1) / h j) := by rfl

/-- Specialization of `computationalOrder` to dyadic mesh refinement `h_j = 1 / 2^j`. -/
theorem computationalOrder_dyadicStep (E : ℕ → ℝ) (j : ℕ) :
    computationalOrder E dyadicStep j = -Real.log (E (j + 1) / E j) / Real.log 2 := by
  rw [computationalOrder_def, dyadicStep_div, one_div, Real.log_inv, div_neg, neg_div]

/-- Exact recovery of convergence order `p` for a pure power error sequence
`E(j) = C * (dyadicStep j)^p` with `C > 0`. -/
theorem computationalOrder_eq_of_exact_power {E : ℕ → ℝ} {C p : ℝ} (hC : 0 < C)
    (hE : ∀ j : ℕ, E j = C * (dyadicStep j) ^ p) (j : ℕ) :
    computationalOrder E dyadicStep j = p := by
  rw [computationalOrder_dyadicStep, hE (j + 1), hE j]
  have hdiv : (C * (dyadicStep (j + 1)) ^ p) / (C * (dyadicStep j) ^ p) =
      ((2 : ℝ)⁻¹) ^ p := by
    rw [mul_div_mul_left _ _ hC.ne', ← Real.div_rpow (dyadicStep_pos _).le (dyadicStep_pos _).le,
      dyadicStep_div, one_div]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [hdiv, Real.log_rpow (by positivity), Real.log_inv, mul_neg, neg_neg]
  field_simp [hlog2]

/-- Asymptotic convergence of the computational order to `p` whenever `E(j) > 0` eventually and
`E(j) / (C * (dyadicStep j)^p) → 1` with `C > 0`. -/
theorem tendsto_computationalOrder_of_asymp {E : ℕ → ℝ} {C p : ℝ} (hC : 0 < C)
    (hE_pos : ∀ᶠ j in atTop, 0 < E j)
    (hasymp : Tendsto (fun j ↦ E j / (C * (dyadicStep j) ^ p)) atTop (𝓝 1)) :
    Tendsto (fun j ↦ computationalOrder E dyadicStep j) atTop (𝓝 p) := by
  simp_rw [computationalOrder_dyadicStep]
  let r : ℕ → ℝ := fun j ↦ E j / (C * (dyadicStep j) ^ p)
  have hr_pos : ∀ᶠ j in atTop, 0 < r j := by
    filter_upwards [hE_pos] with j hj
    exact div_pos hj (mul_pos hC (Real.rpow_pos_of_pos (dyadicStep_pos j) p))
  have hr1_pos : ∀ᶠ j in atTop, 0 < r (j + 1) := (tendsto_add_atTop_nat 1).eventually hr_pos
  have hr1 : Tendsto (fun j ↦ r (j + 1)) atTop (𝓝 1) :=
    (tendsto_add_atTop_iff_nat 1).mpr hasymp
  have hr_div : Tendsto (fun j ↦ r (j + 1) / r j) atTop (𝓝 (1 / 1)) :=
    hr1.div hasymp one_ne_zero
  rw [div_one] at hr_div
  have hpow_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ p := Real.rpow_pos_of_pos (by positivity) p
  have hratio_eq : ∀ j : ℕ, E (j + 1) / E j = (r (j + 1) / r j) * ((2⁻¹ : ℝ) ^ p) := fun j ↦ by
    have hd1 : C * (dyadicStep (j + 1)) ^ p ≠ 0 :=
      (mul_pos hC (Real.rpow_pos_of_pos (dyadicStep_pos _) p)).ne'
    have hd0 : C * (dyadicStep j) ^ p ≠ 0 :=
      (mul_pos hC (Real.rpow_pos_of_pos (dyadicStep_pos _) p)).ne'
    have hE1 : E (j + 1) = r (j + 1) * (C * (dyadicStep (j + 1)) ^ p) :=
      (div_mul_cancel₀ _ hd1).symm
    have hE0 : E j = r j * (C * (dyadicStep j) ^ p) := (div_mul_cancel₀ _ hd0).symm
    rw [hE1, hE0]
    have hstep_div : (C * (dyadicStep (j + 1)) ^ p) / (C * (dyadicStep j) ^ p) =
        (2⁻¹ : ℝ) ^ p := by
      rw [mul_div_mul_left _ _ hC.ne', ← Real.div_rpow (dyadicStep_pos _).le (dyadicStep_pos _).le,
        dyadicStep_div, one_div]
    calc
      (r (j + 1) * (C * (dyadicStep (j + 1)) ^ p)) / (r j * (C * (dyadicStep j) ^ p))
          = (r (j + 1) / r j) * ((C * (dyadicStep (j + 1)) ^ p) / (C * (dyadicStep j) ^ p)) := by
        ring
      _ = (r (j + 1) / r j) * ((2⁻¹ : ℝ) ^ p) := by rw [hstep_div]
  have hlog_ev : (fun j ↦ Real.log (r (j + 1) / r j) + Real.log ((2⁻¹ : ℝ) ^ p)) =ᶠ[atTop]
      fun j ↦ Real.log (E (j + 1) / E j) := by
    filter_upwards [hr_pos, hr1_pos] with j hj0 hj1
    rw [hratio_eq j, Real.log_mul (div_pos hj1 hj0).ne' hpow_pos.ne']
  have hlog_add : Tendsto (fun j ↦ Real.log (r (j + 1) / r j) + Real.log ((2⁻¹ : ℝ) ^ p))
      atTop (𝓝 (0 + Real.log ((2⁻¹ : ℝ) ^ p))) := by
    have hlog_r : Tendsto (fun j ↦ Real.log (r (j + 1) / r j)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hr_div
    rw [Real.log_one] at hlog_r
    exact hlog_r.add tendsto_const_nhds
  have hlog : Tendsto (fun j ↦ Real.log (E (j + 1) / E j)) atTop
      (𝓝 (Real.log ((2⁻¹ : ℝ) ^ p))) := by
    rw [zero_add] at hlog_add
    exact hlog_add.congr' hlog_ev
  have hlog_val : -Real.log ((2⁻¹ : ℝ) ^ p) / Real.log 2 = p := by
    have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    rw [Real.log_rpow (by positivity), Real.log_inv, mul_neg, neg_neg]
    field_simp [hlog2]
  simpa [hlog_val] using (hlog.neg).div_const (Real.log 2)

/-- Specialization of asymptotic computational order convergence to second order (`p = 2`). -/
theorem tendsto_computationalOrder_two_of_asymp {E : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hE_pos : ∀ᶠ j in atTop, 0 < E j)
    (hasymp : Tendsto (fun j ↦ E j / (C * (dyadicStep j) ^ (2 : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun j ↦ computationalOrder E dyadicStep j) atTop (𝓝 2) :=
  tendsto_computationalOrder_of_asymp hC hE_pos hasymp

end ComputationalOrder

end Papers.arxiv_2201_09103
