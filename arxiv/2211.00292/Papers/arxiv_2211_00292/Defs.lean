module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v1), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

/-!
# Vector Norms, Network Alignment, and Extremal Eigenvalues for the Generalized Elastic Net

This module formalizes `ℓ_∞` and `ℓ_q` coordinate functionals, superlevel threshold sets,
coordinate subset restrictions `vecRestrict`/`vecRestrictCompl`, hard jump-sparsity and soft `ℓ_q`
network alignment predicates on `EuclideanSpace.l0Norm`/`EuclideanSpace.l1Norm` (reused from
`PaperLib.Optimization.SparseSphere.Basic`), totalized extremal eigenvalue functionals
`gammaMax` and `gammaMin` delegating to `Matrix.IsHermitian.maxEigenvalue`/`minEigenvalue` from
`PaperLib.Analysis.Matrix.HermitianInverse`, Rayleigh and Loewner projector bounds, and the
covariance square-root quadratic-form identity from `arXiv:2211.00292v1`.

## Main declarations

- `Papers.arxiv_2211_00292.linftyNorm`, `Papers.arxiv_2211_00292.lqSum`,
  `Papers.arxiv_2211_00292.aboveThreshold`, `Papers.arxiv_2211_00292.vecRestrict`,
  `Papers.arxiv_2211_00292.vecRestrictCompl`: `ℓ_∞` norm, `ℓ_q` power sum, superlevel
  threshold support, and coordinate subset restrictions on `EuclideanSpace ℝ (Fin k)`.
- `Papers.arxiv_2211_00292.IsJumpSparse`, `Papers.arxiv_2211_00292.IsLqAligned`: sparse jump
  and `ℓ_q` network-alignment conditions.
- `Papers.arxiv_2211_00292.gammaMax`, `Papers.arxiv_2211_00292.gammaMin`: maximum and minimum
  eigenvalue functionals of symmetric/Hermitian real matrices, Rayleigh bounds, Loewner
  monotonicity and projector dominance, shift equivariance, and `CFC.sqrt` quadratic-form identity.

## Source correspondence

- `arXiv:2211.00292v1`, Section 1.1 `\label{eq:2}`, `\label{eq:3}`: `IsJumpSparse`, `IsLqAligned`.
- `arXiv:2211.00292v1`, Section 1.5 `\label{subsection:def}`: `linftyNorm`, `lqSum`,
  `vecRestrict`, `vecRestrictCompl`, `gammaMax`, `gammaMin`, `norm_cfcSqrt_toEuclideanLin_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_00292

open scoped BigOperators InnerProductSpace Matrix MatrixOrder
open Finset Matrix

/-! ### 1. Vector Norms, Support, Restrictions & Network Alignment -/

/-- Coordinatewise `ℓ_∞` norm `‖v‖_∞` on `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def linftyNorm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : ℝ := ‖v.ofLp‖

theorem linftyNorm_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    linftyNorm v = ‖v.ofLp‖ := by unfold linftyNorm; rfl
theorem linftyNorm_nonneg {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : 0 ≤ linftyNorm v :=
  norm_nonneg v.ofLp
@[simp] theorem linftyNorm_zero {k : ℕ} : linftyNorm (0 : EuclideanSpace ℝ (Fin k)) = 0 := by
  simp [linftyNorm]
@[simp] theorem linftyNorm_eq_zero_iff {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} :
    linftyNorm v = 0 ↔ v = 0 := by simp [linftyNorm]
@[simp] theorem linftyNorm_neg {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    linftyNorm (-v) = linftyNorm v := by simp [linftyNorm]
theorem linftyNorm_sub_comm {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    linftyNorm (u - v) = linftyNorm (v - u) := by rw [← linftyNorm_neg, neg_sub]
@[simp] theorem linftyNorm_smul {k : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    linftyNorm (c • v) = |c| * linftyNorm v := by simp [linftyNorm, norm_smul]
theorem linftyNorm_add_le {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    linftyNorm (u + v) ≤ linftyNorm u + linftyNorm v := norm_add_le u.ofLp v.ofLp
theorem abs_apply_le_linftyNorm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    |v j| ≤ linftyNorm v := EuclideanSpace.abs_apply_le_pi_norm v j

/-- `linftyNorm v` is bounded above by the Euclidean norm `‖v‖`. -/
theorem linftyNorm_le_norm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : linftyNorm v ≤ ‖v‖ :=
  EuclideanSpace.pi_norm_le_norm v

/-- Upper-bound characterization of `linftyNorm` for nonnegative thresholds. -/
theorem linftyNorm_le_iff {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} {c : ℝ} (hc : 0 ≤ c) :
    linftyNorm v ≤ c ↔ ∀ j : Fin k, |v j| ≤ c := pi_norm_le_iff_of_nonneg hc

/-- Explicit maximum formula for `linftyNorm` when `1 ≤ k`. -/
theorem linftyNorm_eq_sup' {k : ℕ} (hk : 1 ≤ k) (v : EuclideanSpace ℝ (Fin k)) :
    linftyNorm v =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j : Fin k ↦ |v j|) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  apply le_antisymm
  · rw [linftyNorm_le_iff (le_trans (abs_nonneg (v ⟨0, hk⟩))
      (Finset.le_sup' (fun j : Fin k ↦ |v j|) (Finset.mem_univ ⟨0, hk⟩)))]
    exact fun j ↦ Finset.le_sup' (fun i : Fin k ↦ |v i|) (Finset.mem_univ j)
  · exact Finset.sup'_le hne _ fun j _ ↦ abs_apply_le_linftyNorm v j

/-- Continuity of `linftyNorm` on `EuclideanSpace ℝ (Fin k)`. -/
theorem continuous_linftyNorm {k : ℕ} : Continuous (linftyNorm (k := k)) :=
  continuous_norm.comp (PiLp.continuous_ofLp 2 fun _ : Fin k ↦ ℝ)

/-- Hölder `(∞, 1)` inequality `|⟪u, v⟫| ≤ ‖u‖_∞ ‖v‖₁` on `EuclideanSpace ℝ (Fin k)`. -/
theorem abs_inner_le_linftyNorm_mul_l1Norm {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    |⟪u, v⟫_ℝ| ≤ linftyNorm u * EuclideanSpace.l1Norm v := by
  rw [PiLp.inner_apply]
  calc |∑ j : Fin k, v j * u j|
      ≤ ∑ j : Fin k, |v j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin k, |u j| * |v j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, mul_comm]
    _ ≤ ∑ j : Fin k, linftyNorm u * |v j| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (abs_apply_le_linftyNorm u j) (abs_nonneg (v j))
    _ = linftyNorm u * EuclideanSpace.l1Norm v := by
        rw [← Finset.mul_sum, EuclideanSpace.l1Norm_def]

/-- Signed Hölder `(∞, 1)` bound `⟪u, v⟫ ≤ ‖u‖_∞ ‖v‖₁` on `EuclideanSpace ℝ (Fin k)`. -/
theorem inner_le_linftyNorm_mul_l1Norm {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, v⟫_ℝ ≤ linftyNorm u * EuclideanSpace.l1Norm v :=
  le_trans (le_abs_self _) (abs_inner_le_linftyNorm_mul_l1Norm u v)

/-- Coordinatewise `ℓ_q` quasi-norm power sum `∑ j, |v j| ^ q`. -/
noncomputable def lqSum {k : ℕ} (q : ℝ) (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ j : Fin k, |v j| ^ q

theorem lqSum_def {k : ℕ} (q : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    lqSum q v = ∑ j : Fin k, |v j| ^ q := by unfold lqSum; rfl
theorem lqSum_nonneg {k : ℕ} (q : ℝ) (v : EuclideanSpace ℝ (Fin k)) : 0 ≤ lqSum q v :=
  Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (v j)) q
@[simp] theorem lqSum_one {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    lqSum 1 v = EuclideanSpace.l1Norm v := by
  simp [lqSum, EuclideanSpace.l1Norm_def]
@[simp] theorem lqSum_neg {k : ℕ} (q : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    lqSum q (-v) = lqSum q v := by simp [lqSum]

/-- Coordinate restriction `v_S` zeroing coordinates outside `S ⊆ Fin k`. -/
noncomputable def vecRestrict {k : ℕ} (S : Finset (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j ↦ if j ∈ S then v j else 0

/-- Complementary coordinate restriction `v_{-S} = v_{Sᶜ}`. -/
noncomputable abbrev vecRestrictCompl {k : ℕ} (S : Finset (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  vecRestrict Sᶜ v

theorem vecRestrict_def {k : ℕ} (S : Finset (Fin k)) (v : EuclideanSpace ℝ (Fin k)) :
    vecRestrict S v = WithLp.toLp 2 fun j ↦ if j ∈ S then v j else 0 := by
  unfold vecRestrict; rfl
@[simp] theorem vecRestrict_apply {k : ℕ} (S : Finset (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    vecRestrict S v j = if j ∈ S then v j else 0 := by unfold vecRestrict; rfl
@[simp] theorem vecRestrict_empty {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    vecRestrict ∅ v = 0 := by ext j; simp
@[simp] theorem vecRestrict_univ {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    vecRestrict Finset.univ v = v := by ext j; simp
@[simp] theorem vecRestrict_zero {k : ℕ} (S : Finset (Fin k)) :
    vecRestrict S (0 : EuclideanSpace ℝ (Fin k)) = 0 := by ext j; simp
@[simp] theorem vecRestrict_neg {k : ℕ} (S : Finset (Fin k)) (v : EuclideanSpace ℝ (Fin k)) :
    vecRestrict S (-v) = -vecRestrict S v := by ext j; by_cases hj : j ∈ S <;> simp [hj]
@[simp] theorem vecRestrict_add {k : ℕ} (S : Finset (Fin k)) (u v : EuclideanSpace ℝ (Fin k)) :
    vecRestrict S (u + v) = vecRestrict S u + vecRestrict S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]
@[simp] theorem vecRestrict_sub {k : ℕ} (S : Finset (Fin k)) (u v : EuclideanSpace ℝ (Fin k)) :
    vecRestrict S (u - v) = vecRestrict S u - vecRestrict S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]
@[simp] theorem vecRestrict_smul {k : ℕ} (S : Finset (Fin k)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    vecRestrict S (c • v) = c • vecRestrict S v := by ext j; by_cases hj : j ∈ S <;> simp [hj]
@[simp] theorem vecRestrict_idem {k : ℕ} (S : Finset (Fin k)) (v : EuclideanSpace ℝ (Fin k)) :
    vecRestrict S (vecRestrict S v) = vecRestrict S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]
theorem vecRestrictCompl_empty {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    vecRestrictCompl ∅ v = v := by simp [vecRestrictCompl]

/-- Decomposition `v_S + v_{-S} = v`. -/
theorem vecRestrict_add_vecRestrictCompl {k : ℕ} (S : Finset (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) :
    vecRestrict S v + vecRestrictCompl S v = v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

/-- `EuclideanSpace.l1Norm` of `vecRestrict S v` equals the sum of `|v j|` over `j ∈ S`. -/
theorem l1Norm_vecRestrict {k : ℕ} (S : Finset (Fin k)) (v : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace.l1Norm (vecRestrict S v) = ∑ j ∈ S, |v j| := by
  simp only [EuclideanSpace.l1Norm_def, vecRestrict_apply, apply_ite abs, abs_zero]
  rw [← Finset.sum_filter]; congr 1; ext j; simp

theorem l1Norm_vecRestrictCompl {k : ℕ} (S : Finset (Fin k)) (v : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace.l1Norm (vecRestrictCompl S v) = ∑ j ∈ Sᶜ, |v j| :=
  l1Norm_vecRestrict Sᶜ v

/-- Disjoint `ℓ₁` decomposition `‖v‖₁ = ‖v_S‖₁ + ‖v_{-S}‖₁`. -/
theorem l1Norm_eq_add_vecRestrict {k : ℕ} (S : Finset (Fin k)) (v : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace.l1Norm v =
      EuclideanSpace.l1Norm (vecRestrict S v) + EuclideanSpace.l1Norm (vecRestrictCompl S v) := by
  rw [l1Norm_vecRestrict, l1Norm_vecRestrictCompl, Finset.sum_add_sum_compl,
    EuclideanSpace.l1Norm_def]

/-- Restricting `v` to the complement of its nonzero support yields `0`. -/
theorem vecRestrictCompl_filter_ne_zero {k : ℕ} (v : EuclideanSpace ℝ (Fin k))
    [DecidablePred fun j : Fin k ↦ v j ≠ 0] :
    vecRestrictCompl (Finset.univ.filter fun j : Fin k ↦ v j ≠ 0) v = 0 := by
  ext j; by_cases hj : v j = 0 <;> simp [hj]

/-- Cauchy-Schwarz inequality `‖v_S‖₁ ≤ √|S| ‖v‖₂` for restricted vectors. -/
theorem l1Norm_vecRestrict_le_sqrt_card_mul_norm {k : ℕ} (S : Finset (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace.l1Norm (vecRestrict S v) ≤ Real.sqrt S.card * ‖v‖ := by
  rw [l1Norm_vecRestrict]
  have hcs : (∑ j ∈ S, (1 : ℝ) * |v j|) ^ 2 ≤
      (∑ j ∈ S, (1 : ℝ) ^ 2) * ∑ j ∈ S, |v j| ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun j ↦ |v j|)
  have hsub : ∑ j ∈ S, |v j| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs] using
      Finset.sum_le_univ_sum_of_nonneg (fun j : Fin k ↦ sq_nonneg |v j|)
  have hsq : (∑ j ∈ S, |v j|) ^ 2 ≤ (Real.sqrt S.card * ‖v‖) ^ 2 := by
    calc (∑ j ∈ S, |v j|) ^ 2 = (∑ j ∈ S, (1 : ℝ) * |v j|) ^ 2 := by simp
      _ ≤ (∑ j ∈ S, (1 : ℝ) ^ 2) * ∑ j ∈ S, |v j| ^ 2 := hcs
      _ = (S.card : ℝ) * ∑ j ∈ S, |v j| ^ 2 := by simp
      _ ≤ (S.card : ℝ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
      _ = (Real.sqrt S.card * ‖v‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq

/-- Superlevel coordinate set `{j | τ < |v j|}` for `ℓ_q` truncation arguments. -/
noncomputable def aboveThreshold {k : ℕ} (τ : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    Finset (Fin k) :=
  @Finset.filter (Fin k) (fun j ↦ τ < |v j|) (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp] theorem mem_aboveThreshold_iff {k : ℕ} {τ : ℝ} {v : EuclideanSpace ℝ (Fin k)}
    {j : Fin k} :
    j ∈ aboveThreshold τ v ↔ τ < |v j| := by simp [aboveThreshold]

/-- Markov/Chebyshev bound `|aboveThreshold τ v| * τ ^ q ≤ lqSum q v` for `0 ≤ q` and `0 ≤ τ`. -/
theorem card_aboveThreshold_mul_rpow_le_lqSum {k : ℕ} {q τ : ℝ} (hq : 0 ≤ q) (hτ : 0 ≤ τ)
    (v : EuclideanSpace ℝ (Fin k)) :
    ((aboveThreshold τ v).card : ℝ) * τ ^ q ≤ lqSum q v := by
  calc ((aboveThreshold τ v).card : ℝ) * τ ^ q
      = ∑ _j ∈ aboveThreshold τ v, τ ^ q := by simp
    _ ≤ ∑ j ∈ aboveThreshold τ v, |v j| ^ q :=
        Finset.sum_le_sum fun j hj ↦
          Real.rpow_le_rpow hτ (le_of_lt (mem_aboveThreshold_iff.mp hj)) hq
    _ ≤ ∑ j : Fin k, |v j| ^ q :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ Real.rpow_nonneg (abs_nonneg (v j)) q
    _ = lqSum q v := (lqSum_def q v).symm

/-- Tail `ℓ₁` bound `‖v_{-S_τ}‖₁ ≤ lqSum q v * τ ^ (1 - q)` for `0 < q ≤ 1` and `0 ≤ τ`. -/
theorem l1Norm_vecRestrictCompl_aboveThreshold_le {k : ℕ} {q τ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hτ : 0 ≤ τ) (v : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace.l1Norm (vecRestrictCompl (aboveThreshold τ v) v) ≤ lqSum q v * τ ^ (1 - q) := by
  rw [l1Norm_vecRestrictCompl, lqSum_def, Finset.sum_mul]
  calc ∑ j ∈ (aboveThreshold τ v)ᶜ, |v j|
      ≤ ∑ j ∈ (aboveThreshold τ v)ᶜ, |v j| ^ q * τ ^ (1 - q) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hle : |v j| ≤ τ := not_lt.mp (by simpa using hj)
        by_cases hv0 : v j = 0
        · simp [hv0, Real.zero_rpow (ne_of_gt hq0)]
        · have hpos : 0 < |v j| := abs_pos.mpr hv0
          have hexp : q + (1 - q) = 1 := add_sub_cancel q 1
          calc |v j| = |v j| ^ (1 : ℝ) := (Real.rpow_one |v j|).symm
            _ = |v j| ^ (q + (1 - q)) := by rw [hexp]
            _ = |v j| ^ q * |v j| ^ (1 - q) := Real.rpow_add hpos q (1 - q)
            _ ≤ |v j| ^ q * τ ^ (1 - q) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (le_of_lt hpos) hle (sub_nonneg.mpr hq1))
                  (Real.rpow_nonneg (le_of_lt hpos) q)
    _ ≤ ∑ j : Fin k, |v j| ^ q * τ ^ (1 - q) :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg hτ (1 - q))

/-- Hard jump-sparsity network alignment `‖Γ β*‖₀ ≤ s`. -/
def IsJumpSparse {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) (s : ℕ) : Prop :=
  EuclideanSpace.l0Norm (Γ.toEuclideanLin βStar) ≤ s

theorem isJumpSparse_def {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) (s : ℕ) :
    IsJumpSparse Γ βStar s ↔ EuclideanSpace.l0Norm (Γ.toEuclideanLin βStar) ≤ s := by
  unfold IsJumpSparse; rfl
@[simp] theorem isJumpSparse_iff {m p : ℕ} {Γ : Matrix (Fin m) (Fin p) ℝ}
    {βStar : EuclideanSpace ℝ (Fin p)} {s : ℕ} :
    IsJumpSparse Γ βStar s ↔ EuclideanSpace.l0Norm (Γ.toEuclideanLin βStar) ≤ s := by
  unfold IsJumpSparse; rfl

/-- Soft `ℓ_q` network alignment `∑ j, |(Γ β*)_j| ^ q ≤ R_q`. -/
def IsLqAligned {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) (q Rq : ℝ) : Prop :=
  lqSum q (Γ.toEuclideanLin βStar) ≤ Rq

theorem isLqAligned_def {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) (q Rq : ℝ) :
    IsLqAligned Γ βStar q Rq ↔ lqSum q (Γ.toEuclideanLin βStar) ≤ Rq := by
  unfold IsLqAligned; rfl
@[simp] theorem isLqAligned_iff {m p : ℕ} {Γ : Matrix (Fin m) (Fin p) ℝ}
    {βStar : EuclideanSpace ℝ (Fin p)} {q Rq : ℝ} :
    IsLqAligned Γ βStar q Rq ↔ lqSum q (Γ.toEuclideanLin βStar) ≤ Rq := by
  unfold IsLqAligned; rfl

/-! ### 2. Eigenvalue Extrema & Covariance Square-Root -/

private lemma toEuclideanLin_one {p : ℕ} :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin = LinearMap.id := by ext v i; simp
private lemma toEuclideanLin_mul_apply {l m p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Adjointness of `Matrix.toEuclideanLin` with respect to transposition over `ℝ`. -/
theorem inner_toEuclideanLin_left {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin u, w⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin w⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  calc ∑ i : Fin m, w i * ∑ j : Fin p, A i j * u j
      = ∑ i : Fin m, ∑ j : Fin p, w i * (A i j * u j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : Fin p, ∑ i : Fin m, A i j * w i * u j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j : Fin p, (∑ i : Fin m, A i j * w i) * u j :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

/-- Maximum eigenvalue `γ_max(M)` of a real `p × p` matrix (`0` if `p = 0` or non-Hermitian),
delegating to `Matrix.IsHermitian.maxEigenvalue`. -/
noncomputable def gammaMax {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  @dite ℝ (M.IsHermitian ∧ 0 < p) (Classical.propDecidable _)
    (fun h ↦ @Matrix.IsHermitian.maxEigenvalue ℝ (Fin p) _ _ _ ⟨⟨0, h.2⟩⟩ M h.1)
    (fun _ ↦ 0)

/-- Minimum eigenvalue `γ_min(M)` of a real `p × p` matrix (`0` if `p = 0` or non-Hermitian),
delegating to `Matrix.IsHermitian.minEigenvalue`. -/
noncomputable def gammaMin {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  @dite ℝ (M.IsHermitian ∧ 0 < p) (Classical.propDecidable _)
    (fun h ↦ @Matrix.IsHermitian.minEigenvalue ℝ (Fin p) _ _ _ ⟨⟨0, h.2⟩⟩ M h.1)
    (fun _ ↦ 0)

/-- Evaluation of `gammaMax M` via `Matrix.IsHermitian.maxEigenvalue` when `Nonempty (Fin p)`. -/
theorem gammaMax_eq_maxEigenvalue {p : ℕ} [Nonempty (Fin p)] {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) : gammaMax M = hM.maxEigenvalue := by
  unfold gammaMax; split_ifs with h
  · rfl
  · exact False.elim (h ⟨hM, Fin.pos (Classical.arbitrary (Fin p))⟩)

/-- Evaluation of `gammaMin M` via `Matrix.IsHermitian.minEigenvalue` when `Nonempty (Fin p)`. -/
theorem gammaMin_eq_minEigenvalue {p : ℕ} [Nonempty (Fin p)] {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) : gammaMin M = hM.minEigenvalue := by
  unfold gammaMin; split_ifs with h
  · rfl
  · exact False.elim (h ⟨hM, Fin.pos (Classical.arbitrary (Fin p))⟩)

/-- Lower Rayleigh bound `γ_min(M) ‖v‖₂² ≤ ⟪v, M v⟫` for Hermitian `M`. -/
theorem gammaMin_mul_norm_sq_le_inner {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (v : EuclideanSpace ℝ (Fin p)) :
    gammaMin M * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  by_cases hp : 0 < p
  · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    rw [gammaMin_eq_minEigenvalue hM]
    simpa using hM.minEigenvalue_mul_norm_sq_le_re_inner v
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0; simp [Subsingleton.elim v 0]

/-- Upper Rayleigh bound `⟪v, M v⟫ ≤ γ_max(M) ‖v‖₂²` for Hermitian `M`. -/
theorem inner_le_gammaMax_mul_norm_sq {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪v, M.toEuclideanLin v⟫_ℝ ≤ gammaMax M * ‖v‖ ^ 2 := by
  by_cases hp : 0 < p
  · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    rw [gammaMax_eq_maxEigenvalue hM]
    simpa using hM.re_inner_le_maxEigenvalue_mul_norm_sq v
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0; simp [Subsingleton.elim v 0]

/-- Ordering `γ_min(M) ≤ γ_max(M)` for every Hermitian matrix `M`. -/
theorem gammaMin_le_gammaMax {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) :
    gammaMin M ≤ gammaMax M := by
  by_cases hp : 0 < p
  · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    rw [gammaMin_eq_minEigenvalue hM, gammaMax_eq_maxEigenvalue hM]
    exact hM.minEigenvalue_le_maxEigenvalue
  · simp [gammaMin, gammaMax, hp]

/-- Nonnegativity `0 ≤ γ_min(M)` for positive semidefinite `M`. -/
theorem gammaMin_nonneg_of_posSemidef {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) : 0 ≤ gammaMin M := by
  by_cases hp : 0 < p
  · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    rw [gammaMin_eq_minEigenvalue hM.isHermitian]
    exact hM.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hM
  · simp [gammaMin, hp]

/-- Nonnegativity `0 ≤ γ_max(M)` for positive semidefinite `M`. -/
theorem gammaMax_nonneg_of_posSemidef {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) : 0 ≤ gammaMax M :=
  le_trans (gammaMin_nonneg_of_posSemidef hM) (gammaMin_le_gammaMax hM.isHermitian)

private lemma dotProduct_mulVec_eq_inner {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Positive semidefiniteness of `γ_max(M) • I - M` for Hermitian `M`. -/
theorem posSemidef_gammaMax_smul_one_sub {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) :
    (gammaMax M • (1 : Matrix (Fin p) (Fin p) ℝ) - M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (gammaMax M • (1 : Matrix (Fin p) (Fin p) ℝ) - M).IsHermitian := by
    have h1 : (gammaMax M • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := by
      simp [Matrix.IsHermitian]
    exact h1.sub hM
  refine ⟨hH, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have hle := inner_le_gammaMax_mul_norm_sq hM v
  rw [star_trivial, dotProduct_mulVec_eq_inner]
  change 0 ≤ ⟪v, (gammaMax M • (1 : Matrix (Fin p) (Fin p) ℝ) - M).toEuclideanLin v⟫_ℝ
  rw [map_sub, map_smul, toEuclideanLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- Positive semidefiniteness of `γ_max(M) • P - P * M * P` for a symmetric idempotent `P`. -/
theorem posSemidef_gammaMax_smul_proj_sub {p : ℕ} {M P : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (hPs : P.IsSymm) (hPi : P * P = P) :
    (gammaMax M • P - P * M * P).PosSemidef := by
  have hEq : gammaMax M • P - P * M * P =
      Pᴴ * (gammaMax M • (1 : Matrix (Fin p) (Fin p) ℝ) - M) * P := by
    have hPh : Pᴴ = P := hPs
    rw [hPh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPi]
  rw [hEq]
  exact (posSemidef_gammaMax_smul_one_sub hM).conjTranspose_mul_mul_same P

/-- Quadratic-form identity `‖covMat^{1/2} v‖₂² = ⟪v, covMat v⟫` for positive semidefinite
`covMat`. -/
theorem norm_cfcSqrt_toEuclideanLin_sq {p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosSemidef) (v : EuclideanSpace ℝ (Fin p)) :
    ‖(CFC.sqrt covMat).toEuclideanLin v‖ ^ 2 = ⟪v, covMat.toEuclideanLin v⟫_ℝ := by
  have h0 : (0 : Matrix (Fin p) (Fin p) ℝ) ≤ covMat := Matrix.nonneg_iff_posSemidef.mpr hCov
  have hS : (CFC.sqrt covMat).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg covMat)
  have hsymm : (CFC.sqrt covMat)ᵀ = CFC.sqrt covMat := hS.isHermitian.eq
  calc ‖(CFC.sqrt covMat).toEuclideanLin v‖ ^ 2
      = ⟪(CFC.sqrt covMat).toEuclideanLin v, (CFC.sqrt covMat).toEuclideanLin v⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq]
    _ = ⟪v, (CFC.sqrt covMat)ᵀ.toEuclideanLin ((CFC.sqrt covMat).toEuclideanLin v)⟫_ℝ :=
          inner_toEuclideanLin_left (CFC.sqrt covMat) v _
    _ = ⟪v, ((CFC.sqrt covMat) * (CFC.sqrt covMat)).toEuclideanLin v⟫_ℝ := by
          rw [hsymm, toEuclideanLin_mul_apply]
    _ = ⟪v, covMat.toEuclideanLin v⟫_ℝ := by rw [CFC.sqrt_mul_sqrt_self covMat h0]

/-- Loewner monotonicity `γ_min(A) ≤ γ_min(B)` for Hermitian matrices with `(B - A).PosSemidef`. -/
theorem gammaMin_mono_of_sub_posSemidef {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef) :
    gammaMin A ≤ gammaMin B := by
  by_cases hp : 0 < p
  · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    rw [gammaMin_eq_minEigenvalue hA, gammaMin_eq_minEigenvalue hB]
    have h0 : 0 ≤ hBA.isHermitian.minEigenvalue :=
      hBA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hBA
    have hadd := hA.le_minEigenvalue_add hBA.isHermitian
    rw [(hA.add hBA.isHermitian).minEigenvalue_congr (add_sub_cancel A B) hB] at hadd
    linarith
  · simp [gammaMin, hp]

private lemma minEigenvalue_smul_one {p : ℕ} [Nonempty (Fin p)] (c : ℝ) :
    (by simp [Matrix.IsHermitian] :
      (c • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian).minEigenvalue = c := by
  have hC : (c • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := by simp [Matrix.IsHermitian]
  obtain ⟨i, hi⟩ := hC.isLeast_range_eigenvalues_minEigenvalue.1
  have hv := hC.mulVec_eigenvectorBasis i
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  have hne : (hC.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have hnorm := hC.eigenvectorBasis.norm_eq_one i
    rw [show hC.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact hi.symm.trans (smul_left_injective ℝ hne hv).symm

/-- Shift equivariance `γ_min(M + c • I) = γ_min(M) + c` when `0 < p`. -/
theorem gammaMin_add_smul_one {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (hp : 0 < p) (c : ℝ) :
    gammaMin (M + c • (1 : Matrix (Fin p) (Fin p) ℝ)) = gammaMin M + c := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hC : (c • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := by simp [Matrix.IsHermitian]
  have hnC : ((-c) • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian]
  have hMc : (M + c • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := hM.add hC
  have h1 := hM.le_minEigenvalue_add hC
  have h2 := hMc.le_minEigenvalue_add hnC
  rw [(hMc.add hnC).minEigenvalue_congr
    (by ext i j; simp [add_assoc]) hM] at h2
  rw [minEigenvalue_smul_one c] at h1
  rw [minEigenvalue_smul_one (-c)] at h2
  rw [gammaMin_eq_minEigenvalue hMc, gammaMin_eq_minEigenvalue hM]
  linarith

/-- For positive semidefinite `M` and `0 < p`, `c ≤ γ_min(M + c • I)`. -/
theorem le_gammaMin_add_smul_one_of_posSemidef {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) (hp : 0 < p) (c : ℝ) :
    c ≤ gammaMin (M + c • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  rw [gammaMin_add_smul_one hM.isHermitian hp c]
  linarith [gammaMin_nonneg_of_posSemidef hM]

end Papers.arxiv_2211_00292
