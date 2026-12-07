module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Octavian Puiu, "Randomized
   K-FACs: Speeding up K-FAC with Randomized Numerical Linear Algebra", arXiv:2206.15397 (v3),
   https://arxiv.org/abs/2206.15397. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Matrix.WeylInequalities
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Exponential Moving Average Kronecker Factors and Eigenvalue Decay (Proposition 3.1)

Formalization of the exponential moving average (EMA) Kronecker-factor recurrence (Algorithm 1),
its infinite-horizon matrix series representation (Equation (6)), the worst-case eigenspectrum
decay bound (Proposition 3.1), and the numerical mode-retention bounds from Sections 2.1, 3, and
4.3 of Constantin Octavian Puiu, *Randomized K-FACs: Speeding up K-FAC with Randomized Numerical
Linear Algebra* (`arXiv:2206.15397v3`).

## Main declarations

- `Papers.arxiv_2206_15397.emaFiniteStep`, `Papers.arxiv_2206_15397.emaFiniteStep_eq_sum`,
  `Papers.arxiv_2206_15397.emaFiniteStep_posSemidef`: finite-horizon EMA recurrence
  `ℳ̄_k = ρ • ℳ̄_{k-1} + (1 - ρ) • (M_k * M_kᵀ)` initialized at `ℳ̄_{-1} = 1` (Algorithm 1) and
  its closed-form partial-sum expansion.
- `Papers.arxiv_2206_15397.emaInfiniteSeries`,
  `Papers.arxiv_2206_15397.summable_emaTerms`,
  `Papers.arxiv_2206_15397.emaInfiniteSeries_posSemidef`,
  `Papers.arxiv_2206_15397.emaInfiniteSeries_recurrence`: infinite-horizon EMA matrix series
  `ℳ̄_k = (1 - ρ) • ∑' m : ℕ, ρ ^ m • (M (k - m) * (M (k - m))ᵀ)` (Equation (6)), entrywise
  and matrix summability under uniform singular-value bounds, positive semidefiniteness, and
  stationarity under the EMA recurrence.
- `Papers.arxiv_2206_15397.emaOld`, `Papers.arxiv_2206_15397.emaNew`,
  `Papers.arxiv_2206_15397.emaInfiniteSeries_eq_emaOld_add_emaNew`,
  `Papers.arxiv_2206_15397.emaOld_eigenvalues₀_le`,
  `Papers.arxiv_2206_15397.emaNew_rank_le`,
  `Papers.arxiv_2206_15397.emaNew_eigenvalues₀_eq_zero_of_ge`: decomposition
  `ℳ̄_k = ℳ̄_old(r) + ℳ̄_new(r)`, geometric tail operator-norm and eigenvalue bound
  `λ_max(ℳ̄_old(r)) ≤ σ_M ^ 2 * ρ ^ r`, and rank bound `rank(ℳ̄_new(r)) ≤ r * n_M`.
- `Papers.arxiv_2206_15397.decayCutoffIndex`,
  `Papers.arxiv_2206_15397.decayCutoffIndex_pos`,
  `Papers.arxiv_2206_15397.pow_decayCutoffIndex_le`,
  `Papers.arxiv_2206_15397.proposition_3_1_eigenvalue_decay_bound`: **Proposition 3.1** proving
  that for `r_ε = ⌈log(α * ε) / log(ρ)⌉`, at most `min (r_ε * n_M) d_M` eigenvalues of `ℳ̄_k`
  strictly exceed `ε * λ_M` (independently of `d_M` once `d_M ≥ r_ε * n_M`).

## Source correspondence

Compiled source `Randomized_KFACS_arxiv_v3.tex`
(`arXiv:2206.15397v3`):
- Section 2.1, Algorithm 1 (`\textsc{k-fac}`, lines 4 and 8): `emaFiniteStep`,
  `emaFiniteStep_eq_sum`, `emaFiniteStep_posSemidef`.
- Section 3 (Equation (6), Proposition 3.1, Equations (7)–(9)):
  `emaInfiniteSeries`, `summable_emaTerms`, `emaInfiniteSeries_posSemidef`,
  `emaInfiniteSeries_recurrence`, `emaOld`, `emaNew`, `emaInfiniteSeries_eq_emaOld_add_emaNew`,
  `emaOld_opNorm_le`, `emaOld_eigenvalues₀_le`, `emaNew_rank_le`,
  `emaNew_eigenvalues₀_eq_zero_of_ge`, `decayCutoffIndex`, `decayCutoffIndex_pos`,
  `pow_decayCutoffIndex_le`, `proposition_3_1_eigenvalue_decay_bound`.
- Numerical cutoff instantiations (`29184` and `2304`) and a non-degenerate `3 × 3` witness are
  formalized in `Papers/arxiv_2206_15397/SpectralDecayExamples.lean`. See
  `README.md#formalization-notes` for discussion of the strict versus non-strict threshold
  inequality in Proposition 3.1.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_15397

/-! ### 1. Finite-Horizon EMA Recurrence (Algorithm 1) -/

section FiniteEma

/-- Finite-horizon exponential moving average `ℳ̄_k` initialized at `ℳ̄_{-1} = 1` and updated via
`ℳ̄_k = ρ • ℳ̄_{k-1} + (1 - ρ) • (M_k * M_kᵀ)` for `k : ℕ` (Algorithm 1, lines 4 and 8). -/
def emaFiniteStep {d n : ℕ} (ρ : ℝ) (M : ℕ → Matrix (Fin d) (Fin n) ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => ρ • (1 : Matrix (Fin d) (Fin d) ℝ) + (1 - ρ) • (M 0 * (M 0)ᵀ)
  | k + 1 => ρ • emaFiniteStep ρ M k + (1 - ρ) • (M (k + 1) * (M (k + 1))ᵀ)

/-- Closed-form unrolling of `emaFiniteStep`:
`ℳ̄_k = ρ ^ (k + 1) • 1 + (1 - ρ) • ∑ i ∈ range (k + 1), ρ ^ (k - i) • (M i * M iᵀ)`. -/
theorem emaFiniteStep_eq_sum {d n : ℕ} (ρ : ℝ) (M : ℕ → Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    emaFiniteStep ρ M k =
      ρ ^ (k + 1) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 - ρ) • ∑ i ∈ Finset.range (k + 1), ρ ^ (k - i) • (M i * (M i)ᵀ) := by
  induction k with
  | zero =>
    simp [emaFiniteStep, pow_one]
  | succ k ih =>
    rw [emaFiniteStep, ih, smul_add, smul_smul, ← pow_succ', add_assoc]
    congr 1
    rw [Finset.sum_range_succ (n := k + 1), Nat.sub_self, pow_zero, one_smul, smul_add]
    congr 1
    ext a b
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum (R := ℝ), Finset.mul_sum (R := ℝ) (a := 1 - ρ),
      Finset.mul_sum (R := ℝ) (a := ρ)]
    refine Finset.sum_congr (M := ℝ) rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [Nat.succ_sub hik, pow_succ']
    ring

/-- For `0 ≤ ρ` and `ρ ≤ 1`, every finite-horizon EMA iterate `emaFiniteStep ρ M k` is symmetric
positive semidefinite. -/
theorem emaFiniteStep_posSemidef {d n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (M : ℕ → Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    (emaFiniteStep ρ M k).PosSemidef := by
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  induction k with
  | zero =>
    have hG : (M 0 * (M 0)ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (M 0)
    exact ((Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul hρ0).add (hG.smul h1mρ)
  | succ k ih =>
    have hG : (M (k + 1) * (M (k + 1))ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (M (k + 1))
    exact (ih.smul hρ0).add (hG.smul h1mρ)

end FiniteEma

/-! ### 2. Infinite-Horizon EMA Series, Decomposition, and Norm/Rank Bounds (Section 3) -/

section InfiniteEma

/-- Infinite-horizon exponential moving average Kronecker factor (Equation (6)):
`ℳ̄_k = (1 - ρ) • ∑' m : ℕ, ρ ^ m • (M (k - m) * (M (k - m))ᵀ)`. -/
def emaInfiniteSeries {d n : ℕ} (ρ : ℝ) (M : ℤ → Matrix (Fin d) (Fin n) ℝ) (k : ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 - ρ) • ∑' m : ℕ, ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)

/-- Definitional expansion of `emaInfiniteSeries`. -/
theorem emaInfiniteSeries_def {d n : ℕ} (ρ : ℝ) (M : ℤ → Matrix (Fin d) (Fin n) ℝ) (k : ℤ) :
    emaInfiniteSeries ρ M k =
      (1 - ρ) • ∑' m : ℕ, ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ) :=
  rfl

/-- Tail series `ℳ̄_old(r) = (1 - ρ) • ∑' m : ℕ, ρ ^ (r + m) • (M (k - (r + m)) * ...ᵀ)`
(Proof of Proposition 3.1). -/
def emaOld {d n : ℕ} (ρ : ℝ) (M : ℤ → Matrix (Fin d) (Fin n) ℝ) (k : ℤ) (r : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 - ρ) • ∑' m : ℕ, ρ ^ (r + m) • (M (k - ((r + m : ℕ) : ℤ)) * (M (k - ((r + m : ℕ) : ℤ)))ᵀ)

/-- Recent-window finite sum `ℳ̄_new(r) = (1 - ρ) • ∑ m ∈ range r, ρ ^ m • (M (k - m) * ...ᵀ)`
(Proof of Proposition 3.1). -/
def emaNew {d n : ℕ} (ρ : ℝ) (M : ℤ → Matrix (Fin d) (Fin n) ℝ) (k : ℤ) (r : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 - ρ) • ∑ m ∈ Finset.range r, ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)

private lemma l2_opNorm_mul_transpose_le_sq {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ}
    {σ_M : ℝ} (hσ : 0 ≤ σ_M) (hA : ‖A‖ ≤ σ_M) :
    ‖A * Aᵀ‖ ≤ σ_M ^ 2 := by
  have hAt : ‖Aᵀ‖ = ‖A‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose A
  calc ‖A * Aᵀ‖ ≤ ‖A‖ * ‖Aᵀ‖ := Matrix.l2_opNorm_mul A Aᵀ
    _ = ‖A‖ ^ 2 := by rw [hAt, sq]
    _ ≤ σ_M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg A), abs_of_nonneg hσ])

/-- Norm summability of the geometric-weighted Gram series `ρ ^ m • (M (k - m) * (M (k - m))ᵀ)`
when `0 ≤ ρ`, `ρ < 1`, and `‖M (k - m)‖ ≤ σ_M`. -/
theorem summable_norm_emaTerms {d n : ℕ} {ρ σ_M : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hσ : 0 ≤ σ_M) {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) :
    Summable fun m : ℕ ↦ ‖ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)‖ := by
  have hgeom : Summable fun m : ℕ ↦ σ_M ^ 2 * ρ ^ m :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left (σ_M ^ 2)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hρ0 m), mul_comm]
  exact mul_le_mul_of_nonneg_right (l2_opNorm_mul_transpose_le_sq hσ (hM_sv m))
    (pow_nonneg hρ0 m)

/-- Matrix summability of `fun m ↦ ρ ^ m • (M (k - m) * (M (k - m))ᵀ)`. -/
theorem summable_emaTerms {d n : ℕ} {ρ σ_M : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hσ : 0 ≤ σ_M) {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) :
    Summable fun m : ℕ ↦ ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ) :=
  (summable_norm_emaTerms hρ0 hρ1 hσ hM_sv).of_norm

/-- Entrywise summability of the EMA matrix series. -/
theorem summable_emaTerms_entry {d n : ℕ} {ρ σ_M : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hσ : 0 ≤ σ_M) {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) (a b : Fin d) :
    Summable fun m : ℕ ↦ ρ ^ m * (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ) a b := by
  let ψ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    ((LinearMap.proj (b, a)) ∘ₗ (Matrix.vecLinearEquiv ℝ (Fin d) (Fin d)).toLinearMap
      ).toContinuousLinearMap
  have h := ψ.summable (summable_emaTerms hρ0 hρ1 hσ hM_sv)
  simpa [ψ, Matrix.vecLinearEquiv_def] using h

/-- Exact decomposition `ℳ̄_k = ℳ̄_old(r) + ℳ̄_new(r)` for every truncation index `r : ℕ`
(Proof of Proposition 3.1). -/
theorem emaInfiniteSeries_eq_emaOld_add_emaNew {d n : ℕ} {ρ σ_M : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 ≤ σ_M)
    {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) (r : ℕ) :
    emaInfiniteSeries ρ M k = emaOld ρ M k r + emaNew ρ M k r := by
  have hsum := (summable_emaTerms hρ0 hρ1 hσ hM_sv).sum_add_tsum_nat_add r
  rw [emaInfiniteSeries, emaOld, emaNew, ← smul_add, add_comm]
  congr 1
  have hrewrite :
      (∑' m : ℕ, ρ ^ (r + m) • (M (k - ((r + m : ℕ) : ℤ)) * (M (k - ((r + m : ℕ) : ℤ)))ᵀ)) =
        ∑' i : ℕ, ρ ^ (i + r) • (M (k - ((i + r : ℕ) : ℤ)) * (M (k - ((i + r : ℕ) : ℤ)))ᵀ) := by
    refine tsum_congr fun i ↦ ?_
    rw [Nat.add_comm r i]
  rw [hrewrite, hsum]

/-- Stationarity of the infinite-horizon EMA series under the Algorithm 1 recurrence:
`ℳ̄_k = ρ • ℳ̄_{k - 1} + (1 - ρ) • (M_k * M_kᵀ)`. -/
theorem emaInfiniteSeries_recurrence {d n : ℕ} {ρ σ_M : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 ≤ σ_M)
    {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) :
    emaInfiniteSeries ρ M k =
      ρ • emaInfiniteSeries ρ M (k - 1) + (1 - ρ) • (M k * (M k)ᵀ) := by
  have hsum := (summable_emaTerms hρ0 hρ1 hσ hM_sv).sum_add_tsum_nat_add 1
  rw [emaInfiniteSeries, ← hsum, Finset.sum_range_one, Nat.cast_zero, sub_zero, pow_zero,
    one_smul, smul_add, add_comm]
  congr 1
  rw [emaInfiniteSeries, smul_comm ρ (1 - ρ)]
  congr 1
  have hshift :
      (∑' i : ℕ, ρ ^ (i + 1) • (M (k - ((i + 1 : ℕ) : ℤ)) * (M (k - ((i + 1 : ℕ) : ℤ)))ᵀ)) =
        ∑' m : ℕ, ρ • (ρ ^ m • (M ((k - 1) - (m : ℤ)) * (M ((k - 1) - (m : ℤ)))ᵀ)) := by
    refine tsum_congr fun m ↦ ?_
    have hk : k - ((m + 1 : ℕ) : ℤ) = (k - 1) - (m : ℤ) := by push_cast; ring
    rw [pow_succ', smul_smul, hk]
  rw [hshift]
  have hM_prev : ∀ m : ℕ, ‖M ((k - 1) - (m : ℤ))‖ ≤ σ_M := fun m ↦ by
    have hk : (k - 1) - (m : ℤ) = k - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hk]
    exact hM_sv (m + 1)
  exact (summable_emaTerms hρ0 hρ1 hσ hM_prev).tsum_const_smul ρ

/-- The infinite-horizon EMA matrix `emaInfiniteSeries ρ M k` is symmetric positive semidefinite. -/
theorem emaInfiniteSeries_posSemidef {d n : ℕ} {ρ σ_M : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 ≤ σ_M)
    {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) :
    (emaInfiniteSeries ρ M k).PosSemidef := by
  have hsum := summable_emaTerms hρ0 hρ1 hσ hM_sv
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1.le
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    let ψ_ba : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      ((LinearMap.proj (a, b)) ∘ₗ (Matrix.vecLinearEquiv ℝ (Fin d) (Fin d)).toLinearMap
        ).toContinuousLinearMap
    let ψ_ab : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      ((LinearMap.proj (b, a)) ∘ₗ (Matrix.vecLinearEquiv ℝ (Fin d) (Fin d)).toLinearMap
        ).toContinuousLinearMap
    have htsum_eq :
        (∑' m : ℕ, ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)) b a =
          (∑' m : ℕ, ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)) a b := by
      have hb' :
          (∑' m : ℕ, ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)) b a =
            ∑' m : ℕ, ρ ^ m * (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ) b a := by
        simpa [ψ_ba, Matrix.vecLinearEquiv_def] using ψ_ba.map_tsum hsum
      have ha' :
          (∑' m : ℕ, ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)) a b =
            ∑' m : ℕ, ρ ^ m * (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ) a b := by
        simpa [ψ_ab, Matrix.vecLinearEquiv_def] using ψ_ab.map_tsum hsum
      rw [hb', ha']
      refine tsum_congr fun m ↦ ?_
      have hsymm : (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ) b a =
          (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ) a b := by
        simp [Matrix.mul_apply, mul_comm]
      rw [hsymm]
    simp [emaInfiniteSeries, htsum_eq]
  · let y : Fin d → ℝ := x
    let φ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ y ⬝ᵥ (A *ᵥ y)
          map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun c A ↦ by
            rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply, smul_eq_mul] }
    have hquad_eq : ∀ A : Matrix (Fin d) (Fin d) ℝ,
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) = φ A := by
      intro A
      rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
      have hinner : ∀ i : Fin d, (x.sum fun j xj ↦ star (x i) * A i j * xj) =
          ∑ j : Fin d, x i * A i j * x j := fun i ↦ by
        rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
        simp only [star_trivial]
      simp only [hinner]
      simp only [φ, y, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hquad_eq (emaInfiniteSeries ρ M k), emaInfiniteSeries, map_smul, smul_eq_mul,
      φ.map_tsum hsum]
    refine mul_nonneg h1mρ (tsum_nonneg fun m ↦ ?_)
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (pow_nonneg hρ0 m) ?_
    have hG : (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (M (k - (m : ℤ)))
    rw [← hquad_eq]
    exact hG.2 x

/-- Scaling identity `emaOld ρ M k r = ρ ^ r • emaInfiniteSeries ρ M (k - r)`. -/
theorem emaOld_eq_rpow_smul {d n : ℕ} {ρ σ_M : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 ≤ σ_M)
    {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) (r : ℕ) :
    emaOld ρ M k r = ρ ^ r • emaInfiniteSeries ρ M (k - (r : ℤ)) := by
  have hM_shift : ∀ m : ℕ, ‖M ((k - (r : ℤ)) - (m : ℤ))‖ ≤ σ_M := fun m ↦ by
    have hk : (k - (r : ℤ)) - (m : ℤ) = k - ((r + m : ℕ) : ℤ) := by push_cast; ring
    rw [hk]
    exact hM_sv (r + m)
  rw [emaOld, emaInfiniteSeries, smul_comm]
  congr 1
  have hrewrite :
      (∑' m : ℕ, ρ ^ (r + m) • (M (k - ((r + m : ℕ) : ℤ)) * (M (k - ((r + m : ℕ) : ℤ)))ᵀ)) =
        ∑' m : ℕ, ρ ^ r • (ρ ^ m • (M ((k - (r : ℤ)) - (m : ℤ)) *
          (M ((k - (r : ℤ)) - (m : ℤ)))ᵀ)) := by
    refine tsum_congr fun m ↦ ?_
    have hk : k - ((r + m : ℕ) : ℤ) = (k - (r : ℤ)) - (m : ℤ) := by push_cast; ring
    rw [pow_add, smul_smul, hk]
  rw [hrewrite, (summable_emaTerms hρ0 hρ1 hσ hM_shift).tsum_const_smul (ρ ^ r)]

/-- `emaOld ρ M k r` is symmetric positive semidefinite. -/
theorem emaOld_posSemidef {d n : ℕ} {ρ σ_M : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 ≤ σ_M)
    {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) (r : ℕ) :
    (emaOld ρ M k r).PosSemidef := by
  have hM_shift : ∀ m : ℕ, ‖M ((k - (r : ℤ)) - (m : ℤ))‖ ≤ σ_M := fun m ↦ by
    have hk : (k - (r : ℤ)) - (m : ℤ) = k - ((r + m : ℕ) : ℤ) := by push_cast; ring
    rw [hk]
    exact hM_sv (r + m)
  rw [emaOld_eq_rpow_smul hρ0 hρ1 hσ hM_sv r]
  exact (emaInfiniteSeries_posSemidef hρ0 hρ1 hσ hM_shift).smul (pow_nonneg hρ0 r)

/-- `emaNew ρ M k r` is symmetric positive semidefinite. -/
theorem emaNew_posSemidef {d n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (M : ℤ → Matrix (Fin d) (Fin n) ℝ) (k : ℤ) (r : ℕ) :
    (emaNew ρ M k r).PosSemidef := by
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  rw [emaNew]
  suffices hsum :
      (∑ m ∈ Finset.range r, ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)).PosSemidef from
    hsum.smul h1mρ
  classical
  induction Finset.range r using Finset.induction_on with
  | empty =>
    simpa using Matrix.PosSemidef.zero (n := Fin d) (R := ℝ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hG : (M (k - (a : ℤ)) * (M (k - (a : ℤ)))ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (M (k - (a : ℤ)))
    exact (hG.smul (pow_nonneg hρ0 a)).add ih

/-- Euclidean operator norm bound `‖emaInfiniteSeries ρ M k‖ ≤ σ_M ^ 2`. -/
theorem emaInfiniteSeries_opNorm_le {d n : ℕ} {ρ σ_M : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 ≤ σ_M)
    {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) :
    ‖emaInfiniteSeries ρ M k‖ ≤ σ_M ^ 2 := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hnorm_sum := summable_norm_emaTerms hρ0 hρ1 hσ hM_sv
  rw [emaInfiniteSeries, norm_smul, Real.norm_eq_abs, abs_of_pos h1mρ]
  have htsum :
      (∑' m : ℕ, ‖ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)‖) ≤
        ∑' m : ℕ, σ_M ^ 2 * ρ ^ m := by
    refine hnorm_sum.tsum_le_tsum (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (σ_M ^ 2))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hρ0 m), mul_comm]
    exact mul_le_mul_of_nonneg_right (l2_opNorm_mul_transpose_le_sq hσ (hM_sv m))
      (pow_nonneg hρ0 m)
  calc (1 - ρ) * ‖∑' m : ℕ, ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)‖
      ≤ (1 - ρ) * ∑' m : ℕ, ‖ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_sum) h1mρ.le
    _ ≤ (1 - ρ) * ∑' m : ℕ, σ_M ^ 2 * ρ ^ m :=
        mul_le_mul_of_nonneg_left htsum h1mρ.le
    _ = (1 - ρ) * (σ_M ^ 2 * (1 - ρ)⁻¹) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    _ = σ_M ^ 2 := by
        field_simp [h1mρ.ne']

/-- **Tail operator-norm bound (Equation (9))**:
`‖emaOld ρ M k r‖ ≤ σ_M ^ 2 * ρ ^ r`. -/
theorem emaOld_opNorm_le {d n : ℕ} {ρ σ_M : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 ≤ σ_M)
    {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) (r : ℕ) :
    ‖emaOld ρ M k r‖ ≤ σ_M ^ 2 * ρ ^ r := by
  have hM_shift : ∀ m : ℕ, ‖M ((k - (r : ℤ)) - (m : ℤ))‖ ≤ σ_M := fun m ↦ by
    have hk : (k - (r : ℤ)) - (m : ℤ) = k - ((r + m : ℕ) : ℤ) := by push_cast; ring
    rw [hk]
    exact hM_sv (r + m)
  rw [emaOld_eq_rpow_smul hρ0 hρ1 hσ hM_sv r, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hρ0 r), mul_comm]
  exact mul_le_mul_of_nonneg_right (emaInfiniteSeries_opNorm_le hρ0 hρ1 hσ hM_shift)
    (pow_nonneg hρ0 r)

/-- **Tail maximum eigenvalue bound (Equations (8)–(9))**: every eigenvalue of `emaOld ρ M k r`
(in particular its maximum eigenvalue `eigenvalues₀ 0`) is at most `σ_M ^ 2 * ρ ^ r`. -/
theorem emaOld_eigenvalues₀_le {d n : ℕ} {ρ σ_M : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 ≤ σ_M)
    {M : ℤ → Matrix (Fin d) (Fin n) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M) (r : ℕ)
    (hOld : (emaOld ρ M k r).PosSemidef) (i : Fin (Fintype.card (Fin d))) :
    hOld.isHermitian.eigenvalues₀ i ≤ σ_M ^ 2 * ρ ^ r := by
  let i₀ : Fin d := Fintype.equivOfCardEq (Fintype.card_fin _) i
  have heig_eq : hOld.isHermitian.eigenvalues i₀ = hOld.isHermitian.eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, i₀]
  have hnonneg : 0 ≤ hOld.isHermitian.eigenvalues₀ i := by
    rw [← heig_eq]
    exact hOld.eigenvalues_nonneg i₀
  have hv_ne : (⇑(hOld.isHermitian.eigenvectorBasis i₀) : Fin d → ℝ) ≠ 0 := by
    intro hzero
    have hnorm := hOld.isHermitian.eigenvectorBasis.orthonormal.1 i₀
    have hv0 : hOld.isHermitian.eigenvectorBasis i₀ = 0 :=
      WithLp.ofLp_injective (p := 2) (V := Fin d → ℝ) hzero
    rw [hv0, norm_zero] at hnorm
    norm_num at hnorm
  have heig_vec : emaOld ρ M k r *ᵥ ⇑(hOld.isHermitian.eigenvectorBasis i₀) =
      hOld.isHermitian.eigenvalues₀ i • ⇑(hOld.isHermitian.eigenvectorBasis i₀) := by
    rw [← heig_eq]
    exact hOld.isHermitian.mulVec_eigenvectorBasis i₀
  have hnorm_le := Matrix.norm_le_l2OpNorm_of_mulVec_eq_smul hv_ne heig_vec
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Matrix.l2_opNorm_toEuclideanCLM] at hnorm_le
  exact hnorm_le.trans (emaOld_opNorm_le hρ0 hρ1 hσ hM_sv r)

private lemma rank_smul_le_self {m n : Type*} [Fintype n] (c : ℝ)
    (A : Matrix m n ℝ) : (c • A).rank ≤ A.rank := by
  rw [Matrix.rank, Matrix.rank]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨c • x, ?_⟩
  ext j
  simp [Matrix.mulVec, dotProduct]

private lemma rank_add_le_self {m n : Type*} [Fintype n]
    (A B : Matrix m n ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      ext i
      simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup : Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ≤
      Module.finrank ℝ ↥(LinearMap.range A.mulVecLin) +
        Module.finrank ℝ ↥(LinearMap.range B.mulVecLin) := by
    linarith [Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)]
  exact (Submodule.finrank_mono hsub).trans hsup

private lemma rank_finset_sum_le {ι m n : Type*} [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le_self (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma rank_le_card_cols_self {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) : A.rank ≤ Fintype.card n := by
  rw [Matrix.rank]
  exact (LinearMap.finrank_range_le A.mulVecLin).trans (by simp)

/-- **Recent-window rank bound (Proof of Proposition 3.1)**:
`rank (emaNew ρ M k r) ≤ r * n`. -/
theorem emaNew_rank_le {d n : ℕ} (ρ : ℝ) (M : ℤ → Matrix (Fin d) (Fin n) ℝ)
    (k : ℤ) (r : ℕ) :
    (emaNew ρ M k r).rank ≤ r * n := by
  rw [emaNew]
  refine (rank_smul_le_self (1 - ρ) _).trans ?_
  calc (∑ m ∈ Finset.range r, ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)).rank
      ≤ ∑ m ∈ Finset.range r, (ρ ^ m • (M (k - (m : ℤ)) * (M (k - (m : ℤ)))ᵀ)).rank :=
        rank_finset_sum_le (Finset.range r) _
    _ ≤ ∑ _m ∈ Finset.range r, n := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        refine (rank_smul_le_self (ρ ^ m) _).trans ?_
        refine (Matrix.rank_mul_le_left (M (k - (m : ℤ))) (M (k - (m : ℤ)))ᵀ).trans ?_
        simpa using rank_le_card_cols_self (M (k - (m : ℤ)))
    _ = r * n := by simp

/-- Every descending eigenvalue of `emaNew ρ M k r` at index `j ≥ r * n` vanishes. -/
theorem emaNew_eigenvalues₀_eq_zero_of_ge {d n : ℕ} (ρ : ℝ)
    (M : ℤ → Matrix (Fin d) (Fin n) ℝ) (k : ℤ) (r : ℕ)
    (hNew : (emaNew ρ M k r).PosSemidef) {j : Fin (Fintype.card (Fin d))}
    (hj : r * n ≤ j.val) :
    hNew.isHermitian.eigenvalues₀ j = 0 := by
  by_contra hne
  have hnonneg : 0 ≤ hNew.isHermitian.eigenvalues₀ j := by
    have heq : hNew.isHermitian.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) j) =
        hNew.isHermitian.eigenvalues₀ j := by
      simp [Matrix.IsHermitian.eigenvalues]
    rw [← heq]
    exact hNew.eigenvalues_nonneg _
  have hpos : 0 < hNew.isHermitian.eigenvalues₀ j :=
    lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i : Fin (Fintype.card (Fin d)) ↦
      hNew.isHermitian.eigenvalues₀ i ≠ 0 := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    have hle : hNew.isHermitian.eigenvalues₀ j ≤ hNew.isHermitian.eigenvalues₀ i :=
      hNew.isHermitian.eigenvalues₀_antitone (Finset.mem_Iic.mp hi)
    exact (lt_of_lt_of_le hpos hle).ne'
  have hcard_eq :
      Fintype.card {i : Fin (Fintype.card (Fin d)) // hNew.isHermitian.eigenvalues₀ i ≠ 0} =
        Fintype.card {i : Fin d // hNew.isHermitian.eigenvalues i ≠ 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquiv (Fintype.equivOfCardEq (Fintype.card_fin _))
      fun i ↦ ?_)
    simp [Matrix.IsHermitian.eigenvalues]
  have hcard_le : (Finset.Iic j).card ≤ (emaNew ρ M k r).rank := by
    calc (Finset.Iic j).card
        ≤ (Finset.univ.filter fun i : Fin (Fintype.card (Fin d)) ↦
            hNew.isHermitian.eigenvalues₀ i ≠ 0).card :=
          Finset.card_le_card hsub
      _ = Fintype.card {i : Fin (Fintype.card (Fin d)) //
            hNew.isHermitian.eigenvalues₀ i ≠ 0} :=
          (Fintype.card_subtype _).symm
      _ = Fintype.card {i : Fin d // hNew.isHermitian.eigenvalues i ≠ 0} := hcard_eq
      _ = (emaNew ρ M k r).rank := hNew.isHermitian.rank_eq_card_non_zero_eigs.symm
  rw [Fin.card_Iic] at hcard_le
  have hrank := emaNew_rank_le ρ M k r
  omega

end InfiniteEma

/-! ### 3. Proposition 3.1: Decaying Eigenspectrum of EMA K-Factors -/

section Proposition31

/-- Cutoff window length `r_ε = ⌈log(α * ε) / log(ρ)⌉` from Equation (7).
-/
def decayCutoffIndex (ρ α ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (α * ε) / Real.log ρ)

/-- Definitional expansion of `decayCutoffIndex`. -/
theorem decayCutoffIndex_def (ρ α ε : ℝ) :
    decayCutoffIndex ρ α ε = Nat.ceil (Real.log (α * ε) / Real.log ρ) :=
  rfl

/-- For `ρ, α, ε ∈ (0, 1)`, `decayCutoffIndex ρ α ε ≥ 1`. -/
theorem decayCutoffIndex_pos {ρ α ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ decayCutoffIndex ρ α ε := by
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hαε_pos : 0 < α * ε := mul_pos hα0 hε0
  have hαε_lt_one : α * ε < 1 := by
    calc α * ε < 1 * ε := mul_lt_mul_of_pos_right hα1 hε0
      _ = ε := one_mul ε
      _ < 1 := hε1
  have hlogαε_neg : Real.log (α * ε) < 0 := Real.log_neg hαε_pos hαε_lt_one
  have hdiv_pos : 0 < Real.log (α * ε) / Real.log ρ := div_pos_of_neg_of_neg hlogαε_neg hlogρ_neg
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'

/-- Key geometric decay inequality `ρ ^ decayCutoffIndex ρ α ε ≤ α * ε` for `0 < ρ < 1`,
`0 < α`, `0 < ε` (Equation (8)). -/
theorem pow_decayCutoffIndex_le {ρ α ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hε0 : 0 < ε) :
    ρ ^ decayCutoffIndex ρ α ε ≤ α * ε := by
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hαε_pos : 0 < α * ε := mul_pos hα0 hε0
  have hceil : Real.log (α * ε) / Real.log ρ ≤ (decayCutoffIndex ρ α ε : ℝ) :=
    Nat.le_ceil _
  have hmul : (decayCutoffIndex ρ α ε : ℝ) * Real.log ρ ≤ Real.log (α * ε) := by
    have h1 := mul_le_mul_of_nonpos_right hceil hlogρ_neg.le
    rwa [div_mul_cancel₀ _ hlogρ_neg.ne] at h1
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_nat_mul, Real.exp_log hρ0, Real.exp_log hαε_pos] at hexp
  exact hexp

/-- **Proposition 3.1 (`\label{Proposition_3_1}`, Equation (7))**:
Let `ℳ̄_k = (1 - ρ) ∑_{i = -∞}^k ρ^{k - i} M_i M_iᵀ` with `M_i ∈ ℝ^{d_M × n_M}`, `ρ, α, ε ∈ (0, 1)`,
and `σ_M ≥ 0`. Assume `‖M_i‖₂ ≤ σ_M` for all `i ≤ k` and that the maximum eigenvalue
`λ_M = λ_0(ℳ̄_k)` satisfies `λ_M ≥ α σ_M^2`. Then for `r_ε = ⌈log(α ε) / log(ρ)⌉`:
1. Every descending eigenvalue `λ_j(ℳ̄_k)` with `j ≥ r_ε * n_M` satisfies `λ_j(ℳ̄_k) ≤ ε * λ_M`.
2. At most `min (r_ε * n_M) d_M` eigenvalues of `ℳ̄_k` strictly exceed `ε * λ_M`. -/
theorem proposition_3_1_eigenvalue_decay_bound {d_M n_M : ℕ} {ρ α ε σ_M : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hε0 : 0 < ε)
    (hσ : 0 ≤ σ_M) {M : ℤ → Matrix (Fin d_M) (Fin n_M) ℝ} {k : ℤ}
    (hM_sv : ∀ m : ℕ, ‖M (k - (m : ℤ))‖ ≤ σ_M)
    (hMk : (emaInfiniteSeries ρ M k).PosSemidef) (hd : 0 < Fintype.card (Fin d_M))
    (hlam_max : α * σ_M ^ 2 ≤ hMk.isHermitian.eigenvalues₀ ⟨0, hd⟩) :
    (∀ j : Fin (Fintype.card (Fin d_M)), decayCutoffIndex ρ α ε * n_M ≤ j.val →
      hMk.isHermitian.eigenvalues₀ j ≤ ε * hMk.isHermitian.eigenvalues₀ ⟨0, hd⟩) ∧
    (Finset.univ.filter fun j : Fin (Fintype.card (Fin d_M)) ↦
      ε * hMk.isHermitian.eigenvalues₀ ⟨0, hd⟩ < hMk.isHermitian.eigenvalues₀ j).card ≤
        min (decayCutoffIndex ρ α ε * n_M) d_M := by
  set r := decayCutoffIndex ρ α ε
  have hOld := emaOld_posSemidef hρ0.le hρ1 hσ hM_sv r
  have hNew := emaNew_posSemidef hρ0.le hρ1.le M k r
  have hsplit := emaInfiniteSeries_eq_emaOld_add_emaNew hρ0.le hρ1 hσ hM_sv r
  have htail_bound : hOld.isHermitian.eigenvalues₀ ⟨0, hd⟩ ≤
      ε * hMk.isHermitian.eigenvalues₀ ⟨0, hd⟩ := by
    calc hOld.isHermitian.eigenvalues₀ ⟨0, hd⟩
        ≤ σ_M ^ 2 * ρ ^ r := emaOld_eigenvalues₀_le hρ0.le hρ1 hσ hM_sv r hOld ⟨0, hd⟩
      _ ≤ σ_M ^ 2 * (α * ε) :=
          mul_le_mul_of_nonneg_left (pow_decayCutoffIndex_le hρ0 hρ1 hα0 hε0) (sq_nonneg σ_M)
      _ = ε * (α * σ_M ^ 2) := by ring
      _ ≤ ε * hMk.isHermitian.eigenvalues₀ ⟨0, hd⟩ :=
          mul_le_mul_of_nonneg_left hlam_max hε0.le
  have htail_eigs : ∀ j : Fin (Fintype.card (Fin d_M)), r * n_M ≤ j.val →
      hMk.isHermitian.eigenvalues₀ j ≤ ε * hMk.isHermitian.eigenvalues₀ ⟨0, hd⟩ := by
    intro j hj
    have hweyl := hOld.isHermitian.eigenvalues₀_add_le hNew.isHermitian
      (i := ⟨0, hd⟩) (j := j) (k := j) (by simp)
    have hcongr : (hOld.isHermitian.add hNew.isHermitian).eigenvalues₀ j =
        hMk.isHermitian.eigenvalues₀ j := by
      have heq : (hOld.isHermitian.add hNew.isHermitian).eigenvalues₀ =
          hMk.isHermitian.eigenvalues₀ :=
        List.ofFn_inj.mp (by
          simp_rw [← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, hsplit])
      exact congrFun heq j
    rw [hcongr, emaNew_eigenvalues₀_eq_zero_of_ge ρ M k r hNew hj, add_zero] at hweyl
    exact hweyl.trans htail_bound
  refine ⟨htail_eigs, ?_⟩
  have hsub : (Finset.univ.filter fun j : Fin (Fintype.card (Fin d_M)) ↦
      ε * hMk.isHermitian.eigenvalues₀ ⟨0, hd⟩ < hMk.isHermitian.eigenvalues₀ j) ⊆
      Finset.univ.filter fun j : Fin (Fintype.card (Fin d_M)) ↦ j.val < r * n_M := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hge
    exact not_lt_of_ge (htail_eigs j (Nat.not_lt.mp hge)) hj.2
  calc (Finset.univ.filter fun j : Fin (Fintype.card (Fin d_M)) ↦
        ε * hMk.isHermitian.eigenvalues₀ ⟨0, hd⟩ < hMk.isHermitian.eigenvalues₀ j).card
      ≤ (Finset.univ.filter fun j : Fin (Fintype.card (Fin d_M)) ↦ j.val < r * n_M).card :=
        Finset.card_le_card hsub
    _ = min (r * n_M) d_M := by
        simp [Fin.card_filter_val_lt, min_comm]

end Proposition31

end Papers.arxiv_2206_15397
