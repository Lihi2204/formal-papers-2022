module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v2, 2023-04-19),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2208_12094.Examples
public import Papers.arxiv_2208_12094.FullyLinear
public import Papers.arxiv_2208_12094.Optimality
public import Papers.arxiv_2208_12094.Subproblems

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sequences

/-!
# Convergence of Quasi-Stationary Limit Points to Multi-Objective KKT Points

Formalization of convergence of quasi-stationary limit points to multi-objective KKT points under
MFCQ from Manuel Berkemeier and Sebastian Peitz, *Multi-Objective Trust-Region Filter Method for
Nonlinear Constraints using Inexact Gradients* (`arXiv:2208.12094v2`):

1. **True-objective criticality transfer**:
   pointwise Lipschitz comparison of `critVal` under gradient perturbation
   (`abs_critVal_sub_critVal_le`, `abs_critVal_sub_of_isFullyLinearVecOn`) and convergence of the
   true-objective criticality measure whenever the model criticality and trust-region radius tend
   to zero (`true_objective_criticality`).
2. **Normalized LP dual multiplier extraction (`Matrix.farkas_affine`)**: extracting nonnegative
   normalized objective weights `∑ l, y3 l = 1` and constraint multipliers `(y4, y5)` from the
   `ℓ∞` criticality linear program (`exists_normalized_dual_multipliers`,
   `forall_primal_le_critVal_normInf`).
3. **Multiplier boundedness under MFCQ**: compactness and contradiction argument on the unit
   sphere of `(Fin M → ℝ) × (Fin P → ℝ)` showing that normalized dual multipliers `(y4_k, y5_k)`
   stay uniformly bounded when MFCQ holds at the limit (`bdd_dual_multipliers_of_hasMFCQ`).
4. **Main KKT convergence theorem**: automatic convergence `n_k → 0` for minimum-norm normal steps
   under MFCQ (`tendsto_normalStep_zero_of_hasMFCQ`), literal Lemma 21 under global `C^2` data
   and `(ITRN^k)` (`kkt_of_algorithmic_quasiStationary_limit`), and modular KKT convergence
   (`kkt_of_quasiStationary_limit`, `kkt_of_inexact_quasiStationary_limit`).
5. **Unnormalized dual illustration**: concrete verification on `twoParabolasProblem` at `(2, 0)`
   that `(0, β)` (`β > 0`) is infeasible for `(P')` and that unnormalized duals (`1 ≤ ∑ l, y3 l`)
   admit an unbounded dual-optimal sequence whose normalized limit has nonzero `y^3`
   (`unnormalized_dual_counterexample`).

## Main declarations

- `Papers.arxiv_2208_12094.abs_critVal_sub_critVal_le`,
  `Papers.arxiv_2208_12094.abs_critVal_sub_of_isFullyLinearVecOn`,
  `Papers.arxiv_2208_12094.true_objective_criticality`.
- `Papers.arxiv_2208_12094.exists_normalized_dual_multipliers`,
  `Papers.arxiv_2208_12094.forall_primal_le_critVal_normInf`.
- `Papers.arxiv_2208_12094.bdd_dual_multipliers_of_hasMFCQ`.
- `Papers.arxiv_2208_12094.tendsto_normalStep_zero_of_hasMFCQ`,
  `Papers.arxiv_2208_12094.kkt_of_algorithmic_quasiStationary_limit`,
  `Papers.arxiv_2208_12094.kkt_of_quasiStationary_limit`,
  `Papers.arxiv_2208_12094.kkt_of_inexact_quasiStationary_limit`.
- `Papers.arxiv_2208_12094.unnormalized_dual_counterexample`.

## Source correspondence

Anchored to (`arXiv:2208.12094v2`):
`multiobjective_trust_region_filter_method_for_nonlinear_constraints_using_inexact_gradients.tex`

- Lemma 20 (`.tex:3726-3747`): `abs_critVal_sub_critVal_le`,
  `abs_critVal_sub_of_isFullyLinearVecOn`, `true_objective_criticality`.
- Dual LP `(D_k)` and strong duality (Lemma 21 proof, `.tex:3805-4243`):
  `exists_normalized_dual_multipliers`, `forall_primal_le_critVal_normInf`.
- Boundedness of Lagrange multipliers under MFCQ: `bdd_dual_multipliers_of_hasMFCQ`.
- Lemma 21 (`.tex:3781-3803`): `tendsto_normalStep_zero_of_hasMFCQ`,
  `kkt_of_algorithmic_quasiStationary_limit`, `kkt_of_quasiStationary_limit`,
  `kkt_of_inexact_quasiStationary_limit`.
- Unnormalized dual counterexample: `unnormalized_dual_counterexample`.

## Formalization Notes

1. **Literal Lemma 21 and modular local-`C^2` forms**:
   the compiled statement of Lemma 21 (`.tex:3781-3803`) does not list Assumption 5 among its
   hypotheses (though the proof invokes it at `.tex:3818` for `n_k → 0`) and evaluates criticality
   at `x_n^k` while the proof writes `x^k` (and `J_h` for `g`'s Jacobian at `.tex:3824`). Under
   `(MOP)`'s global `C^2` regularity (`.tex:469`), `IsNormalStep` (`(ITRN^k)`), full linearity with
   interpolation, and MFCQ at `xBar`, `tendsto_normalStep_zero_of_hasMFCQ` derives `n_k → 0`
   directly without Assumption 5, yielding `kkt_of_algorithmic_quasiStationary_limit` literally in
   `normInfSeminorm`. `kkt_of_quasiStationary_limit` and `kkt_of_inexact_quasiStationary_limit`
   retain local `C^2` smoothness near `xBar` and explicit `hn_lim` for callers along algorithm
   subsequences.
2. **Lemma 21 proof-notation typos**:
   compiled `arXiv:2208.12094v2` already enforces `1_K^T y^3 = 1` in `(D_k)` (`.tex:3902`) and
   selects `(d, β)` with `d` adhering to MFCQ in `(P')` (`.tex:4178-4181`). Minor typos in the
   `.tex` proof are a dropped minus sign on `-I_n` in the scaled dual matrices at `.tex:4031` and
   `.tex:4128` (affecting only `ỹ^1, ỹ^2 → 0`) and stray `k`-subscripts on the limit
   multipliers `ȳ_k^3, ȳ_k^4, ȳ_k^5` at `.tex:4202` and `.tex:4238`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology Matrix

namespace Papers.arxiv_2208_12094

/-! ### 1. True-Objective Criticality Transfer -/

section TrueObjectiveCriticality

variable {n K : ℕ} [NeZero K]

private lemma abs_sup'_inner_sub_le {g₁ g₂ : Fin K → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n)} {C : ℝ} (hd : ‖d‖ ≤ 1)
    (hdiff : ∀ l : Fin K, ‖g₁ l - g₂ l‖ ≤ C) :
    |(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪g₁ l, d⟫_ℝ) -
      (Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪g₂ l, d⟫_ℝ)| ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hdiff 0)
  have hterm : ∀ l : Fin K, |⟪g₁ l, d⟫_ℝ - ⟪g₂ l, d⟫_ℝ| ≤ C := fun l ↦ by
    rw [← inner_sub_left]
    calc |⟪g₁ l - g₂ l, d⟫_ℝ| ≤ ‖g₁ l - g₂ l‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ C * 1 := mul_le_mul (hdiff l) hd (norm_nonneg d) hC
      _ = C := mul_one C
  have h1 : (Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪g₁ l, d⟫_ℝ) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪g₂ l, d⟫_ℝ) + C :=
    Finset.sup'_le _ _ fun l _ ↦ by
      linarith [(abs_sub_le_iff.mp (hterm l)).1,
        Finset.le_sup' (fun j ↦ ⟪g₂ j, d⟫_ℝ) (Finset.mem_univ l)]
  have h2 : (Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪g₂ l, d⟫_ℝ) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪g₁ l, d⟫_ℝ) + C :=
    Finset.sup'_le _ _ fun l _ ↦ by
      linarith [(abs_sub_le_iff.mp (hterm l)).2,
        Finset.le_sup' (fun j ↦ ⟪g₁ j, d⟫_ℝ) (Finset.mem_univ l)]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Pointwise sensitivity of the Euclidean criticality value under uniform objective gradient
perturbation: if `‖∇(f l) y - ∇(mf l) y‖ ≤ eDot * Δ` for every objective `l`, then
`|critVal mf y L ‖·‖₂ - critVal f y L ‖·‖₂| ≤ eDot * Δ`. -/
theorem abs_critVal_sub_critVal_le
    {f mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {L : Set (EuclideanSpace ℝ (Fin n))}
    {eDot Δ : ℝ} (hy : y ∈ L) (hL : IsClosed L)
    (hgrad : ∀ l : Fin K, ‖gradient (f l) y - gradient (mf l) y‖ ≤ eDot * Δ) :
    |critVal mf y L (normTwoSeminorm n) - critVal f y L (normTwoSeminorm n)| ≤ eDot * Δ := by
  have hν := isEquivNorm_normTwoSeminorm n
  obtain ⟨d₁, hd₁L, hd₁ν, hd₁eq⟩ :=
    exists_critRadiusVal_minimizer (mf := mf) hy hL hν zero_le_one
  obtain ⟨d₂, hd₂L, hd₂ν, hd₂eq⟩ :=
    exists_critRadiusVal_minimizer (mf := f) hy hL hν zero_le_one
  have hle₁ := neg_max_inner_le_critRadiusVal (mf := f) hν hd₁L hd₁ν
  have hle₂ := neg_max_inner_le_critRadiusVal (mf := mf) hν hd₂L hd₂ν
  have hgap₁ := abs_sup'_inner_sub_le (d := d₁) (by simpa using hd₁ν) hgrad
  have hgap₂ := abs_sup'_inner_sub_le (d := d₂) (by simpa using hd₂ν) hgrad
  rw [critVal_def, critVal_def]
  exact abs_sub_le_iff.mpr
    ⟨by linarith [(abs_sub_le_iff.mp hgap₁).1], by linarith [(abs_sub_le_iff.mp hgap₂).2]⟩

/-- Specialization of `abs_critVal_sub_critVal_le` to a fully linear vector objective model on
`trustRegionBall νTr x Δ ∩ S`. -/
theorem abs_critVal_sub_of_isFullyLinearVecOn
    {f mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {S L : Set (EuclideanSpace ℝ (Fin n))} {x y : EuclideanSpace ℝ (Fin n)}
    {Δ ef edotF LhatF : ℝ} {νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hfl : IsFullyLinearVecOn f mf S x Δ νTr ef edotF LhatF)
    (hyBall : y ∈ trustRegionBall νTr x Δ ∩ S) (hyL : y ∈ L) (hL : IsClosed L) :
    |critVal mf y L (normTwoSeminorm n) - critVal f y L (normTwoSeminorm n)| ≤ edotF * Δ :=
  abs_critVal_sub_critVal_le hyL hL fun l ↦
    (((isFullyLinearVecOn_def ..).mp hfl).2.2.2 l).gradient_error_le hyBall

/-- **True-objective criticality transfer**: if a
sequence of objective surrogates `mf k` is fully linear on `B_{νTr k}(x_k; Δ_k) ∩ S`,
`y_k ∈ B_{νTr k}(x_k; Δ_k) ∩ S`, `y_k ∈ L_k` with `L_k` closed, `Δ_k → 0`, and the surrogate
criticality values converge to `0`, then the true-objective criticality values also converge to
`0`. -/
theorem true_objective_criticality
    {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {ΔSeq : ℕ → ℝ}
    {νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {LSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ef edotF LhatF : ℝ}
    (hfl : ∀ k, IsFullyLinearVecOn f (mf k) S (xSeq k) (ΔSeq k) (νTr k) ef edotF LhatF)
    (hyBall : ∀ k, ySeq k ∈ trustRegionBall (νTr k) (xSeq k) (ΔSeq k) ∩ S)
    (hyL : ∀ k, ySeq k ∈ LSeq k)
    (hL : ∀ k, IsClosed (LSeq k))
    (hΔ : Tendsto ΔSeq atTop (𝓝 0))
    (hcrit : Tendsto (fun k ↦ critVal (mf k) (ySeq k) (LSeq k) (normTwoSeminorm n))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ critVal f (ySeq k) (LSeq k) (normTwoSeminorm n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ critVal_nonneg (hyL k) (isEquivNorm_normTwoSeminorm n)) (fun k ↦ ?_)
    (by simpa using hcrit.add (hΔ.const_mul edotF))
  have hdiff := abs_critVal_sub_of_isFullyLinearVecOn (hfl k) (hyBall k) (hyL k) (hL k)
  linarith [(abs_sub_le_iff.mp hdiff).2]

end TrueObjectiveCriticality

/-! ### 2. Normalized LP Dual Multiplier Extraction -/

section DualMultiplierExtraction

variable {n K M P : ℕ}

private abbrev DualRow (n K M P : ℕ) :=
  Fin n ⊕ Fin n ⊕ Fin K ⊕ Fin M ⊕ Fin M ⊕ Fin P ⊕ Unit

private lemma euclidean_sum_mul_eq_inner (u v : EuclideanSpace ℝ (Fin n)) :
    (∑ m : Fin n, u m * v m) = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- **LP strong duality with normalized objective weights**: whenever the primal `ℓ∞` linearized
criticality LP with data `(DF, DmH, DmG, gSub)` (`gSub ≤ 0`) has value at most `ω ≥ 0`, affine
Farkas duality yields nonnegative dual multipliers `(y1, y2, y3, y5)` and equality multipliers
`y4` with normalized weights `∑ l, y3 l = 1`, dual stationarity
`∑ l, y3 l • DF l + ∑ i, y4 i • DmH i + ∑ j, y5 j • DmG j = toLp 2 (y1 - y2)`, and dual
objective value at most `ω`. -/
theorem exists_normalized_dual_multipliers
    {DF : Fin K → EuclideanSpace ℝ (Fin n)}
    {DmH : Fin M → EuclideanSpace ℝ (Fin n)}
    {DmG : Fin P → EuclideanSpace ℝ (Fin n)}
    {gSub : Fin P → ℝ} (hgSub : ∀ j, gSub j ≤ 0) {ω : ℝ} (hω : 0 ≤ ω)
    (hprimal : ∀ (d : EuclideanSpace ℝ (Fin n)) (β : ℝ),
      0 ≤ β → normInfSeminorm n d ≤ 1 → (∀ i, ⟪DmH i, d⟫_ℝ = 0) →
      (∀ j, gSub j + ⟪DmG j, d⟫_ℝ ≤ 0) → (∀ l, ⟪DF l, d⟫_ℝ + β ≤ 0) → β ≤ ω) :
    ∃ (y1 y2 : Fin n → ℝ) (y3 : Fin K → ℝ) (y4 : Fin M → ℝ) (y5 : Fin P → ℝ),
      (∀ m, 0 ≤ y1 m) ∧ (∀ m, 0 ≤ y2 m) ∧ (∀ l, 0 ≤ y3 l) ∧ (∀ j, 0 ≤ y5 j) ∧
      (∑ l, y3 l = 1) ∧
      (∑ l, y3 l • DF l + ∑ i, y4 i • DmH i + ∑ j, y5 j • DmG j =
        WithLp.toLp 2 (fun m ↦ y1 m - y2 m)) ∧
      ((∑ m, y1 m) + (∑ m, y2 m) + ∑ j, y5 j * (-gSub j) ≤ ω) := by
  classical
  let A : Matrix (DualRow n K M P) (Fin n ⊕ Unit) ℝ := Matrix.of fun r c ↦
    match r, c with
    | .inl m, .inl j => if m = j then (-1 : ℝ) else 0
    | .inl _, .inr () => 0
    | .inr (.inl m), .inl j => if m = j then (1 : ℝ) else 0
    | .inr (.inl _), .inr () => 0
    | .inr (.inr (.inl l)), .inl j => DF l j
    | .inr (.inr (.inl _)), .inr () => 1
    | .inr (.inr (.inr (.inl i))), .inl j => DmH i j
    | .inr (.inr (.inr (.inl _))), .inr () => 0
    | .inr (.inr (.inr (.inr (.inl i)))), .inl j => -(DmH i j)
    | .inr (.inr (.inr (.inr (.inl _)))), .inr () => 0
    | .inr (.inr (.inr (.inr (.inr (.inl j'))))), .inl j => DmG j' j
    | .inr (.inr (.inr (.inr (.inr (.inl _))))), .inr () => 0
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))), .inl _ => 0
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))), .inr () => -1
  let b : DualRow n K M P → ℝ := fun r ↦
    match r with
    | .inl _ => 1
    | .inr (.inl _) => 1
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (.inl _))) => 0
    | .inr (.inr (.inr (.inr (.inl _)))) => 0
    | .inr (.inr (.inr (.inr (.inr (.inl j))))) => -gSub j
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => 0
  let objVec : Fin n ⊕ Unit → ℝ := Sum.elim 0 (fun _ ↦ 1)
  have hne : ∃ z : Fin n ⊕ Unit → ℝ, A *ᵥ z ≤ b := by
    refine ⟨0, fun r ↦ ?_⟩
    rw [Matrix.mulVec_zero]
    rcases r with m | m | l | i | i | j | _ <;> simp [b, hgSub]
  have hbound : ∀ z : Fin n ⊕ Unit → ℝ, A *ᵥ z ≤ b → objVec ⬝ᵥ z ≤ ω := by
    intro z hz
    let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun m ↦ z (Sum.inl m))
    let β : ℝ := z (Sum.inr ())
    have hobj_eq : objVec ⬝ᵥ z = β := by simp [objVec, β, dotProduct, Fintype.sum_sum_type]
    rw [hobj_eq]
    have hβ : 0 ≤ β := by
      have hu := hz (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul] at hu
      linarith
    have hd_inf : normInfSeminorm n d ≤ 1 := by
      rw [normInfSeminorm_apply, pi_norm_le_iff_of_nonneg zero_le_one]
      intro m
      have hm1 := hz (.inl m); have hm2 := hz (.inr (.inl m))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, zero_mul, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hm1 hm2
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdH : ∀ i, ⟪DmH i, d⟫_ℝ = 0 := fun i ↦ by
      have hi1 := hz (.inr (.inr (.inr (.inl i))))
      have hi2 := hz (.inr (.inr (.inr (.inr (.inl i)))))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, zero_mul, add_zero, neg_mul, Finset.sum_neg_distrib] at hi1 hi2
      have hdot : (∑ m : Fin n, DmH i m * z (.inl m)) = ⟪DmH i, d⟫_ℝ :=
        euclidean_sum_mul_eq_inner (DmH i) d
      linarith
    have hdG : ∀ j, gSub j + ⟪DmG j, d⟫_ℝ ≤ 0 := fun j ↦ by
      have hj := hz (.inr (.inr (.inr (.inr (.inr (.inl j))))))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, zero_mul, add_zero] at hj
      have hdot : (∑ m : Fin n, DmG j m * z (.inl m)) = ⟪DmG j, d⟫_ℝ :=
        euclidean_sum_mul_eq_inner (DmG j) d
      linarith
    have hdF : ∀ l, ⟪DF l, d⟫_ℝ + β ≤ 0 := fun l ↦ by
      have hl := hz (.inr (.inr (.inl l)))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, one_mul] at hl
      have hdot : (∑ m : Fin n, DF l m * z (.inl m)) = ⟪DF l, d⟫_ℝ :=
        euclidean_sum_mul_eq_inner (DF l) d
      linarith
    exact hprimal d β hβ hd_inf hdH hdG hdF
  obtain ⟨u, hu0, hAu, hub⟩ := (A.farkas_affine hne objVec ω).mp hbound
  let r1 : Fin n → ℝ := fun m ↦ u (.inl m)
  let r2 : Fin n → ℝ := fun m ↦ u (.inr (.inl m))
  let r3 : Fin K → ℝ := fun l ↦ u (.inr (.inr (.inl l)))
  let r4 : Fin M → ℝ := fun i ↦ u (.inr (.inr (.inr (.inl i)))) -
    u (.inr (.inr (.inr (.inr (.inl i)))))
  let r5 : Fin P → ℝ := fun j ↦ u (.inr (.inr (.inr (.inr (.inr (.inl j))))))
  let S : ℝ := ∑ l, r3 l
  have hS_ge1 : 1 ≤ S := by
    have hunit := congrFun hAu (.inr ())
    simp only [A, objVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add,
      one_mul, neg_mul, Sum.elim_inr] at hunit
    have huβ : 0 ≤ u (.inr (.inr (.inr (.inr (.inr (.inr ())))))) := hu0 _
    dsimp only [S, r3]; linarith
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hub_exp : (∑ m, r1 m) + (∑ m, r2 m) + ∑ j, r5 j * (-gSub j) ≤ ω := by
    simpa [b, r1, r2, r5, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, add_assoc] using hub
  refine ⟨fun m ↦ r1 m / S, fun m ↦ r2 m / S, fun l ↦ r3 l / S, fun i ↦ r4 i / S,
    fun j ↦ r5 j / S, fun _ ↦ div_nonneg (hu0 _) hS_pos.le,
    fun _ ↦ div_nonneg (hu0 _) hS_pos.le, fun _ ↦ div_nonneg (hu0 _) hS_pos.le,
    fun _ ↦ div_nonneg (hu0 _) hS_pos.le,
    by rw [← Finset.sum_div, div_self hS_pos.ne'], ?_, ?_⟩
  · ext m
    have hm := congrFun hAu (.inl m)
    simp only [A, objVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, add_zero, ite_mul, neg_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib, Sum.elim_inl,
      Pi.zero_apply] at hm
    have hraw : (∑ l, r3 l * DF l m) + (∑ i, r4 i * DmH i m) + (∑ j, r5 j * DmG j m) =
        r1 m - r2 m := by
      have hr4_eq : (∑ i, r4 i * DmH i m) =
          (∑ i, DmH i m * u (.inr (.inr (.inr (.inl i))))) -
          (∑ i, DmH i m * u (.inr (.inr (.inr (.inr (.inl i)))))) := by
        simp [r4, sub_mul, Finset.sum_sub_distrib, mul_comm]
      have hcomm1 : (∑ l, r3 l * DF l m) = ∑ l, DF l m * u (.inr (.inr (.inl l))) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hcomm2 : (∑ j, r5 j * DmG j m) =
          ∑ j, DmG j m * u (.inr (.inr (.inr (.inr (.inr (.inl j)))))) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      dsimp only [r1, r2]; linarith
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (∑ l, (r3 l / S) * DF l m) + (∑ i, (r4 i / S) * DmH i m) +
        (∑ j, (r5 j / S) * DmG j m) =
        ((∑ l, r3 l * DF l m) + (∑ i, r4 i * DmH i m) + (∑ j, r5 j * DmG j m)) / S by
        simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div],
      hraw, sub_div]
  · calc (∑ m, r1 m / S) + (∑ m, r2 m / S) + ∑ j, (r5 j / S) * (-gSub j)
        = ((∑ m, r1 m) + (∑ m, r2 m) + ∑ j, r5 j * (-gSub j)) / S := by
          simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
      _ ≤ ω / S := div_le_div_of_nonneg_right hub_exp hS_pos.le
      _ ≤ ω := div_le_self hω hS_ge1

/-- Primal LP upper-bound bridge: whenever `x + nStep ∈ approxLinearizedFeasibleSet mh mg x`,
the shifted inequality values `gSub j := mg j x + ⟪∇(mg j) x, nStep⟫` are nonpositive and every
primal feasible `(d, β)` for the shifted `ℓ∞` LP satisfies
`β ≤ critVal f (x + nStep) (approxLinearizedFeasibleSet mh mg x) (normInfSeminorm n)`. -/
theorem forall_primal_le_critVal_normInf [NeZero K]
    {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ}
    {x nStep : EuclideanSpace ℝ (Fin n)}
    (hn : x + nStep ∈ approxLinearizedFeasibleSet mh mg x) :
    (∀ j, mg j x + ⟪gradient (mg j) x, nStep⟫_ℝ ≤ 0) ∧
      ∀ (d : EuclideanSpace ℝ (Fin n)) (β : ℝ),
        normInfSeminorm n d ≤ 1 →
        (∀ i, ⟪gradient (mh i) x, d⟫_ℝ = 0) →
        (∀ j, (mg j x + ⟪gradient (mg j) x, nStep⟫_ℝ) + ⟪gradient (mg j) x, d⟫_ℝ ≤ 0) →
        (∀ l, ⟪gradient (f l) (x + nStep), d⟫_ℝ + β ≤ 0) →
        β ≤ critVal f (x + nStep) (approxLinearizedFeasibleSet mh mg x) (normInfSeminorm n) := by
  rw [add_mem_approxLinearizedFeasibleSet_iff] at hn
  refine ⟨hn.2, fun d β hd_inf hdH hdG hdF ↦ ?_⟩
  have hdL : (x + nStep) + d ∈ approxLinearizedFeasibleSet mh mg x := by
    rw [mem_approxLinearizedFeasibleSet_iff, show (x + nStep) + d - x = nStep + d by abel]
    refine ⟨fun i ↦ by rw [inner_add_right, ← add_assoc, hn.1 i, hdH i, add_zero],
      fun j ↦ by rw [inner_add_right, ← add_assoc]; exact hdG j⟩
  have hβ_le : β ≤ -(Finset.univ.sup' Finset.univ_nonempty
      fun l ↦ ⟪gradient (f l) (x + nStep), d⟫_ℝ) := by
    rw [le_neg, Finset.sup'_le_iff]; intro l _; linarith [hdF l]
  rw [critVal_def]
  exact hβ_le.trans
    (neg_max_inner_le_critRadiusVal (mf := f) (isEquivNorm_normInfSeminorm n) hdL hd_inf)

end DualMultiplierExtraction

/-! ### 3. Boundedness of Normalized Dual Multipliers Under MFCQ -/

section DualBoundednessMFCQ

variable {n K M P : ℕ}

private lemma dual_obj_term_le {y1 y2 : Fin n → ℝ} {y5 gSub : Fin P → ℝ} {ω : ℝ}
    (hy1 : ∀ m, 0 ≤ y1 m) (hy2 : ∀ m, 0 ≤ y2 m) (hy5 : ∀ j, 0 ≤ y5 j) (hg : ∀ j, gSub j ≤ 0)
    (hobj : (∑ m, y1 m) + (∑ m, y2 m) + ∑ j, y5 j * (-gSub j) ≤ ω) :
    (∀ m, y1 m ≤ ω) ∧ (∀ m, y2 m ≤ ω) ∧ (∀ j, y5 j * (-gSub j) ≤ ω) := by
  have hs1 : 0 ≤ ∑ m, y1 m := Finset.sum_nonneg fun m _ ↦ hy1 m
  have hs2 : 0 ≤ ∑ m, y2 m := Finset.sum_nonneg fun m _ ↦ hy2 m
  have hs5 : 0 ≤ ∑ j, y5 j * (-gSub j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy5 j) (neg_nonneg.mpr (hg j))
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun j ↦ ?_⟩
  · linarith [Finset.single_le_sum (f := y1) (fun a _ ↦ hy1 a) (Finset.mem_univ m)]
  · linarith [Finset.single_le_sum (f := y2) (fun a _ ↦ hy2 a) (Finset.mem_univ m)]
  · linarith [Finset.single_le_sum (f := fun a ↦ y5 a * (-gSub a))
      (fun a _ ↦ mul_nonneg (hy5 a) (neg_nonneg.mpr (hg a))) (Finset.mem_univ j)]

private lemma tendsto_toLp_zero_of_coord {fSeq : ℕ → Fin n → ℝ}
    (h : ∀ m, Tendsto (fun k ↦ fSeq k m) atTop (𝓝 0)) :
    Tendsto (fun k ↦ WithLp.toLp 2 (fSeq k)) atTop (𝓝 0) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto 0).comp (tendsto_pi_nhds.mpr h)

private lemma exists_subseq_norm_gt {α : Type*} [SeminormedAddCommGroup α]
    {z : ℕ → α} (hunbdd : ∀ R : ℝ, ∃ k, R < ‖z k‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r : ℕ, (r + 1 : ℝ) < ‖z (φ r)‖ := by
  have hstep : ∀ (N : ℕ) (R : ℝ), ∃ k, N < k ∧ R < ‖z k‖ := fun N R ↦ by
    let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun k ↦ ‖z k‖
    obtain ⟨k, hk⟩ := hunbdd (max R M₀)
    refine ⟨k, ?_, (le_max_left R M₀).trans_lt hk⟩
    by_contra hle; push Not at hle
    have hk_le : ‖z k‖ ≤ M₀ :=
      Finset.le_sup' (fun j ↦ ‖z j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    linarith [le_max_right R M₀]
  choose k0 hk0 using hunbdd 1
  choose next hnext_lt hnext_norm using hstep
  let φ : ℕ → ℕ := Nat.rec k0 (fun r cur ↦ next cur (r + 2 : ℝ))
  refine ⟨φ, strictMono_nat_of_lt_succ fun r ↦ hnext_lt (φ r) (r + 2 : ℝ), fun r ↦ ?_⟩
  cases r with
  | zero => simpa [φ] using hk0
  | succ r =>
    have hlt := hnext_norm (φ r) (r + 2 : ℝ)
    simp only [φ, Nat.cast_succ]; linarith

/-- **Uniform boundedness of normalized dual constraint multipliers under MFCQ**: if the gradient
and shifted inequality data converge to `(DF, DmH, DmG, g)` satisfying MFCQ and the dual objective
bounds `ω_k` converge to `0`, then any sequence of normalized dual multipliers (`∑ l, y3_k l = 1`)
has uniformly bounded constraint multipliers `(y4_k, y5_k)`. -/
theorem bdd_dual_multipliers_of_hasMFCQ
    {DFSeq : ℕ → Fin K → EuclideanSpace ℝ (Fin n)} {DF : Fin K → EuclideanSpace ℝ (Fin n)}
    {DmHSeq : ℕ → Fin M → EuclideanSpace ℝ (Fin n)} {DmH : Fin M → EuclideanSpace ℝ (Fin n)}
    {DmGSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin n)} {DmG : Fin P → EuclideanSpace ℝ (Fin n)}
    {gSubSeq : ℕ → Fin P → ℝ} {g : Fin P → ℝ} {ωSeq : ℕ → ℝ}
    {y1Seq y2Seq : ℕ → Fin n → ℝ} {y3Seq : ℕ → Fin K → ℝ}
    {y4Seq : ℕ → Fin M → ℝ} {y5Seq : ℕ → Fin P → ℝ}
    (hDF : ∀ l, Tendsto (fun k ↦ DFSeq k l) atTop (𝓝 (DF l)))
    (hDmH : ∀ i, Tendsto (fun k ↦ DmHSeq k i) atTop (𝓝 (DmH i)))
    (hDmG : ∀ j, Tendsto (fun k ↦ DmGSeq k j) atTop (𝓝 (DmG j)))
    (hgSub_le : ∀ k j, gSubSeq k j ≤ 0)
    (hgSub : ∀ j, Tendsto (fun k ↦ gSubSeq k j) atTop (𝓝 (g j)))
    (hω : Tendsto ωSeq atTop (𝓝 0))
    (hy1_nn : ∀ k m, 0 ≤ y1Seq k m)
    (hy2_nn : ∀ k m, 0 ≤ y2Seq k m)
    (hy3_nn : ∀ k l, 0 ≤ y3Seq k l)
    (hy3_sum : ∀ k, ∑ l, y3Seq k l = 1)
    (hy5_nn : ∀ k j, 0 ≤ y5Seq k j)
    (hstat : ∀ k, ∑ l, y3Seq k l • DFSeq k l + ∑ i, y4Seq k i • DmHSeq k i +
      ∑ j, y5Seq k j • DmGSeq k j = WithLp.toLp 2 (fun m ↦ y1Seq k m - y2Seq k m))
    (hobj : ∀ k, (∑ m, y1Seq k m) + (∑ m, y2Seq k m) +
      ∑ j, y5Seq k j * (-gSubSeq k j) ≤ ωSeq k)
    (hLI : LinearIndependent ℝ DmH)
    (hMF : ∃ dMF : EuclideanSpace ℝ (Fin n),
      (∀ i, ⟪DmH i, dMF⟫_ℝ = 0) ∧ (∀ j, g j = 0 → ⟪DmG j, dMF⟫_ℝ < 0)) :
    ∃ R : ℝ, ∀ k, (∀ i, |y4Seq k i| ≤ R) ∧ (∀ j, |y5Seq k j| ≤ R) := by
  by_contra hnot
  let Z := (Fin M → ℝ) × (Fin P → ℝ)
  have hunbdd : ∀ R : ℝ, ∃ k, R < ‖((y4Seq k, y5Seq k) : Z)‖ := fun R ↦ by
    have hnotR : ¬ ∀ k, (∀ i, |y4Seq k i| ≤ max R 0) ∧ (∀ j, |y5Seq k j| ≤ max R 0) :=
      fun h ↦ hnot ⟨max R 0, h⟩
    push Not at hnotR
    obtain ⟨k, hk⟩ := hnotR
    refine ⟨k, ?_⟩
    by_contra hle; push Not at hle
    have hmax : ‖((y4Seq k, y5Seq k) : Z)‖ ≤ max R 0 := hle.trans (le_max_left R 0)
    rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (le_max_right R 0),
      pi_norm_le_iff_of_nonneg (le_max_right R 0)] at hmax
    rcases hk (fun i ↦ by simpa [Real.norm_eq_abs] using hmax.1 i) with ⟨j, hj⟩
    linarith [show |y5Seq k j| ≤ max R 0 by simpa [Real.norm_eq_abs] using hmax.2 j]
  obtain ⟨φ, hφ_mono, hφ_gt⟩ := exists_subseq_norm_gt hunbdd
  let ν : ℕ → ℝ := fun r ↦ ‖((y4Seq (φ r), y5Seq (φ r)) : Z)‖
  have hν_pos : ∀ r, 0 < ν r := fun r ↦ lt_trans (by positivity) (hφ_gt r)
  let z : ℕ → Z := fun r ↦ (ν r)⁻¹ • (y4Seq (φ r), y5Seq (φ r))
  have hz_mem : ∀ r, z r ∈ Metric.sphere (0 : Z) 1 := fun r ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
      (hν_pos r).le), inv_mul_cancel₀ (hν_pos r).ne']
  obtain ⟨⟨y4Bar, y5Bar⟩, hzBar_mem, ψ, hψ_mono, hz_lim⟩ :=
    (isCompact_sphere (0 : Z) 1).tendsto_subseq hz_mem
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ_top : Tendsto σ atTop atTop := hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
  let ν' : ℕ → ℝ := fun r ↦ ν (ψ r)
  have hν'_pos : ∀ r, 0 < ν' r := fun r ↦ hν_pos (ψ r)
  have hν'_top : Tendsto ν' atTop atTop :=
    tendsto_atTop_mono (fun r ↦ ((by exact_mod_cast Nat.le_add_right (ψ r) 1 :
      (ψ r : ℝ) ≤ (ψ r : ℝ) + 1).trans (hφ_gt (ψ r)).le))
      (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop)
  have hinv_lim : Tendsto (fun r ↦ (ν' r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hν'_top
  have hy4_lim : ∀ i, Tendsto (fun r ↦ y4Seq (σ r) i / ν' r) atTop (𝓝 (y4Bar i)) := fun i ↦ by
    simpa [Function.comp_def, z, σ, ν', div_eq_inv_mul] using
      ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hz_lim
  have hy5_lim : ∀ j, Tendsto (fun r ↦ y5Seq (σ r) j / ν' r) atTop (𝓝 (y5Bar j)) := fun j ↦ by
    simpa [Function.comp_def, z, σ, ν', div_eq_inv_mul] using
      ((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hz_lim
  have hy5Bar_nn : ∀ j, 0 ≤ y5Bar j := fun j ↦
    ge_of_tendsto (hy5_lim j) (Eventually.of_forall fun r ↦ div_nonneg (hy5_nn _ j) (hν'_pos r).le)
  have hobj_parts := fun k ↦ dual_obj_term_le (hy1_nn k) (hy2_nn k) (hy5_nn k) (hgSub_le k) (hobj k)
  have hy3_div_lim : ∀ l, Tendsto (fun r ↦ y3Seq (σ r) l / ν' r) atTop (𝓝 0) := fun l ↦
    squeeze_zero (fun r ↦ div_nonneg (hy3_nn _ l) (hν'_pos r).le) (fun r ↦ by
      have hl1 : y3Seq (σ r) l ≤ 1 := by
        rw [← hy3_sum (σ r)]
        exact Finset.single_le_sum (fun a _ ↦ hy3_nn _ a) (Finset.mem_univ l)
      simpa [one_div] using div_le_div_of_nonneg_right hl1 (hν'_pos r).le) hinv_lim
  have hy12_lim : ∀ m, Tendsto (fun r ↦ (y1Seq (σ r) m - y2Seq (σ r) m) / ν' r) atTop (𝓝 0) :=
    fun m ↦ by
      have h1 : Tendsto (fun r ↦ y1Seq (σ r) m) atTop (𝓝 0) :=
        squeeze_zero (fun r ↦ hy1_nn _ m) (fun r ↦ (hobj_parts (σ r)).1 m) (hω.comp hσ_top)
      have h2 : Tendsto (fun r ↦ y2Seq (σ r) m) atTop (𝓝 0) :=
        squeeze_zero (fun r ↦ hy2_nn _ m) (fun r ↦ (hobj_parts (σ r)).2.1 m) (hω.comp hσ_top)
      simpa [div_eq_mul_inv] using (h1.sub h2).mul hinv_lim
  have hstat_lim : ∑ i, y4Bar i • DmH i + ∑ j, y5Bar j • DmG j = 0 := by
    have hlhs : Tendsto (fun r ↦ ∑ l, (y3Seq (σ r) l / ν' r) • DFSeq (σ r) l +
        ∑ i, (y4Seq (σ r) i / ν' r) • DmHSeq (σ r) i +
        ∑ j, (y5Seq (σ r) j / ν' r) • DmGSeq (σ r) j) atTop
        (𝓝 (∑ i, y4Bar i • DmH i + ∑ j, y5Bar j • DmG j)) := by
      have h3 : Tendsto (fun r ↦ ∑ l, (y3Seq (σ r) l / ν' r) • DFSeq (σ r) l) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun l _ ↦
          (hy3_div_lim l).smul ((hDF l).comp hσ_top)
      have h4 := tendsto_finsetSum Finset.univ fun i _ ↦ (hy4_lim i).smul ((hDmH i).comp hσ_top)
      have h5 := tendsto_finsetSum Finset.univ fun j _ ↦ (hy5_lim j).smul ((hDmG j).comp hσ_top)
      simpa using (h3.add h4).add h5
    have hrhs : Tendsto (fun r ↦
        WithLp.toLp 2 (fun m ↦ (y1Seq (σ r) m - y2Seq (σ r) m) / ν' r)) atTop (𝓝 0) :=
      tendsto_toLp_zero_of_coord hy12_lim
    have heq : ∀ r, ∑ l, (y3Seq (σ r) l / ν' r) • DFSeq (σ r) l +
        ∑ i, (y4Seq (σ r) i / ν' r) • DmHSeq (σ r) i +
        ∑ j, (y5Seq (σ r) j / ν' r) • DmGSeq (σ r) j =
        WithLp.toLp 2 (fun m ↦ (y1Seq (σ r) m - y2Seq (σ r) m) / ν' r) := fun r ↦ by
      have hsc := congrArg ((ν' r)⁻¹ • ·) (hstat (σ r))
      simp only [smul_add, Finset.smul_sum, smul_smul, ← div_eq_inv_mul] at hsc
      rw [hsc]; ext m; simp [div_eq_inv_mul]
    exact tendsto_nhds_unique hlhs (by simpa only [← heq] using hrhs)
  have hcomp : ∀ j, y5Bar j * g j = 0 := fun j ↦ by
    have hprod_lim : Tendsto (fun r ↦ (y5Seq (σ r) j / ν' r) * (-gSubSeq (σ r) j)) atTop
        (𝓝 (y5Bar j * (-g j))) := (hy5_lim j).mul ((hgSub j).comp hσ_top).neg
    have hprod_zero : Tendsto (fun r ↦ (y5Seq (σ r) j / ν' r) * (-gSubSeq (σ r) j))
        atTop (𝓝 0) := by
      refine squeeze_zero
        (fun r ↦ mul_nonneg (div_nonneg (hy5_nn _ j) (hν'_pos r).le)
          (neg_nonneg.mpr (hgSub_le _ j)))
        (fun r ↦ ?_)
        (by simpa [div_eq_mul_inv] using (hω.comp hσ_top).mul hinv_lim)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((hobj_parts (σ r)).2.2 j) (hν'_pos r).le
    linarith [tendsto_nhds_unique hprod_lim hprod_zero]
  obtain ⟨dMF, hdMF_H, hdMF_G⟩ := hMF
  have hinner_zero : ∑ j, -(y5Bar j * ⟪DmG j, dMF⟫_ℝ) = 0 := by
    have h0 : ⟪∑ i, y4Bar i • DmH i + ∑ j, y5Bar j • DmG j, dMF⟫_ℝ = 0 := by
      rw [hstat_lim, inner_zero_left]
    rw [inner_add_left, sum_inner, sum_inner] at h0
    have hH0 : ∑ i, ⟪y4Bar i • DmH i, dMF⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_left, hdMF_H i, mul_zero]
    rw [hH0, zero_add] at h0
    have hG0 : ∑ j, y5Bar j * ⟪DmG j, dMF⟫_ℝ = 0 := by simpa [inner_smul_left] using h0
    rw [Finset.sum_neg_distrib, hG0, neg_zero]
  have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin P)), 0 ≤ -(y5Bar j * ⟪DmG j, dMF⟫_ℝ) :=
    fun j _ ↦ by
      by_cases hj : g j = 0
      · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hy5Bar_nn j) (hdMF_G j hj).le)
      · simp [(mul_eq_zero.mp (hcomp j)).resolve_right hj]
  have hy5Bar_zero : y5Bar = 0 := by
    ext j
    by_cases hj : g j = 0
    · have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hinner_zero j (Finset.mem_univ j)
      exact (mul_eq_zero.mp (by linarith)).resolve_right (hdMF_G j hj).ne
    · exact (mul_eq_zero.mp (hcomp j)).resolve_right hj
  have hy4Bar_zero : y4Bar = 0 := by
    rw [hy5Bar_zero] at hstat_lim
    ext i; exact Fintype.linearIndependent_iff.mp hLI y4Bar (by simpa using hstat_lim) i
  rw [Metric.mem_sphere, dist_zero_right, hy4Bar_zero, hy5Bar_zero, Prod.norm_def,
    norm_zero, norm_zero, max_self] at hzBar_mem
  norm_num at hzBar_mem

end DualBoundednessMFCQ

/-! ### 4. Main KKT Convergence Theorem -/

section MainKKTConvergence

variable {n K M P : ℕ}

private lemma continuousAt_gradient_of_contDiffOn {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {xBar : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hxBar : xBar ∈ U) (hφ : ContDiffOn ℝ 2 φ U) :
    ContinuousAt (gradient φ) xBar := by
  have hfderiv : ContinuousAt (fderiv ℝ φ) xBar :=
    (hφ.continuousOn_fderiv_of_isOpen hU (by norm_num)).continuousAt (hU.mem_nhds hxBar)
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt).comp
    hfderiv

private lemma tendsto_surrogate_grad {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {mSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ΔSeq : ℕ → ℝ}
    {νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {xBar : EuclideanSpace ℝ (Fin n)}
    {e edot Lhat : ℝ}
    (hcont : ContinuousAt (gradient φ) xBar)
    (hx_mem : ∀ k, xSeq k ∈ S) (hΔ_nn : ∀ k, 0 ≤ ΔSeq k)
    (hfl : ∀ k, IsFullyLinearOn φ (mSeq k) S (xSeq k) (ΔSeq k) (νTr k) e edot Lhat)
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) (hΔ_lim : Tendsto ΔSeq atTop (𝓝 0)) :
    Tendsto (fun k ↦ gradient (mSeq k) (xSeq k)) atTop (𝓝 (gradient φ xBar)) := by
  have hdiff_lim : Tendsto (fun k ↦ gradient φ (xSeq k) - gradient (mSeq k) (xSeq k))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hfl k).gradient_error_le
      ⟨self_mem_trustRegionBall (νTr k) (xSeq k) (hΔ_nn k), hx_mem k⟩)
      (by simpa using hΔ_lim.const_mul edot)
  simpa using (hcont.tendsto.comp hx_lim).sub hdiff_lim

/-- **Main KKT convergence theorem**: if a sequence `(x_k, n_k, Δ_k)` has `x_k → xBar` with
`xBar` feasible and satisfying MFCQ, `n_k → 0`, `Δ_k → 0`, fully linear constraint surrogates
`(mg_k, mh_k)`, `x_k + n_k ∈ L_k`, local `C^2` smoothness on an open neighborhood of `xBar`, and
true-objective criticality `ω(x_k + n_k; f, L_k, ‖·‖₂) → 0`, then `xBar` is a multi-objective
KKT point of `prob`. -/
theorem kkt_of_quasiStationary_limit [NeZero K]
    {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq nSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ΔSeq : ℕ → ℝ}
    {νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ}
    {mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    {eg edotG LhatG eh edotH LhatH : ℝ}
    (hSmooth : ∃ U, IsOpen U ∧ xBar ∈ U ∧
      (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧
      (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
      (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U))
    (hx_mem : ∀ k, xSeq k ∈ S)
    (hΔ_nonneg : ∀ k, 0 ≤ ΔSeq k)
    (hfl_g : ∀ k, IsFullyLinearVecOn prob.ineqCon (mg k) S (xSeq k) (ΔSeq k) (νTr k)
      eg edotG LhatG)
    (hfl_h : ∀ k, IsFullyLinearVecOn prob.eqCon (mh k) S (xSeq k) (ΔSeq k) (νTr k)
      eh edotH LhatH)
    (hn_mem : ∀ k, xSeq k + nSeq k ∈ approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k))
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar))
    (hn_lim : Tendsto nSeq atTop (𝓝 0))
    (hΔ_lim : Tendsto ΔSeq atTop (𝓝 0))
    (hfeas : prob.IsFeasible xBar)
    (hcrit_lim : Tendsto (fun k ↦ critVal prob.obj (xSeq k + nSeq k)
      (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k)) (normTwoSeminorm n)) atTop (𝓝 0))
    (hmfcq : prob.HasMFCQ xBar) :
    prob.IsMultiobjectiveKKT xBar := by
  obtain ⟨U, hU, hxBarU, hCf, hCh, hCg⟩ := hSmooth
  have hxN_lim : Tendsto (fun k ↦ xSeq k + nSeq k) atTop (𝓝 xBar) := by
    simpa using hx_lim.add hn_lim
  let DFSeq : ℕ → Fin K → EuclideanSpace ℝ (Fin n) :=
    fun k l ↦ gradient (prob.obj l) (xSeq k + nSeq k)
  let DmHSeq : ℕ → Fin M → EuclideanSpace ℝ (Fin n) := fun k i ↦ gradient (mh k i) (xSeq k)
  let DmGSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin n) := fun k j ↦ gradient (mg k j) (xSeq k)
  let gSubSeq : ℕ → Fin P → ℝ := fun k j ↦ mg k j (xSeq k) + ⟪DmGSeq k j, nSeq k⟫_ℝ
  let ωInfSeq : ℕ → ℝ := fun k ↦ critVal prob.obj (xSeq k + nSeq k)
    (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k)) (normInfSeminorm n)
  have hDF_lim : ∀ l, Tendsto (fun k ↦ DFSeq k l) atTop (𝓝 (gradient (prob.obj l) xBar)) :=
    fun l ↦ (continuousAt_gradient_of_contDiffOn hU hxBarU (hCf l)).tendsto.comp hxN_lim
  have hDmH_lim : ∀ i, Tendsto (fun k ↦ DmHSeq k i) atTop (𝓝 (gradient (prob.eqCon i) xBar)) :=
    fun i ↦ tendsto_surrogate_grad (continuousAt_gradient_of_contDiffOn hU hxBarU (hCh i))
      hx_mem hΔ_nonneg (fun k ↦ ((isFullyLinearVecOn_def ..).mp (hfl_h k)).2.2.2 i)
      hx_lim hΔ_lim
  have hDmG_lim : ∀ j, Tendsto (fun k ↦ DmGSeq k j) atTop (𝓝 (gradient (prob.ineqCon j) xBar)) :=
    fun j ↦ tendsto_surrogate_grad (continuousAt_gradient_of_contDiffOn hU hxBarU (hCg j))
      hx_mem hΔ_nonneg (fun k ↦ ((isFullyLinearVecOn_def ..).mp (hfl_g k)).2.2.2 j)
      hx_lim hΔ_lim
  have hgSub_lim : ∀ j, Tendsto (fun k ↦ gSubSeq k j) atTop (𝓝 (prob.ineqCon j xBar)) := fun j ↦ by
    have hval_diff : Tendsto (fun k ↦ prob.ineqCon j (xSeq k) - mg k j (xSeq k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (hΔ_lim.pow 2).const_mul eg)
      rw [Real.norm_eq_abs]
      exact (((isFullyLinearVecOn_def ..).mp (hfl_g k)).2.2.2 j).value_error_le
        ⟨self_mem_trustRegionBall (νTr k) (xSeq k) (hΔ_nonneg k), hx_mem k⟩
    have hmg_lim : Tendsto (fun k ↦ mg k j (xSeq k)) atTop (𝓝 (prob.ineqCon j xBar)) := by
      have hcont := (hCg j).continuousOn.continuousAt (hU.mem_nhds hxBarU)
      simpa using (hcont.tendsto.comp hx_lim).sub hval_diff
    simpa [gSubSeq] using hmg_lim.add ((hDmG_lim j).inner hn_lim)
  have hωInf_lim : Tendsto ωInfSeq atTop (𝓝 0) := by
    let cInf : ℝ := max 1 (Real.sqrt n)
    have hcInf_pos : 0 < cInf := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    refine squeeze_zero (fun k ↦ critVal_nonneg (hn_mem k) (isEquivNorm_normInfSeminorm n))
      (fun k ↦ ?_) (by simpa using hcrit_lim.const_mul cInf)
    have heq := (critVal_equiv_normTwo_sharp (mf := prob.obj) (hn_mem k)
      (convex_approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k))
      (isEquivNorm_normInfSeminorm n)).1
    have hmul := mul_le_mul_of_nonneg_left heq hcInf_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hcInf_pos.ne', one_mul] at hmul
  have hgSub_le : ∀ k j, gSubSeq k j ≤ 0 :=
    fun k ↦ (forall_primal_le_critVal_normInf (f := prob.obj) (hn_mem k)).1
  have hdual : ∀ k, ∃ (y1 y2 : Fin n → ℝ) (y3 : Fin K → ℝ) (y4 : Fin M → ℝ) (y5 : Fin P → ℝ),
      (∀ m, 0 ≤ y1 m) ∧ (∀ m, 0 ≤ y2 m) ∧ (∀ l, 0 ≤ y3 l) ∧ (∀ j, 0 ≤ y5 j) ∧
      (∑ l, y3 l = 1) ∧
      (∑ l, y3 l • DFSeq k l + ∑ i, y4 i • DmHSeq k i + ∑ j, y5 j • DmGSeq k j =
        WithLp.toLp 2 (fun m ↦ y1 m - y2 m)) ∧
      ((∑ m, y1 m) + (∑ m, y2 m) + ∑ j, y5 j * (-gSubSeq k j) ≤ ωInfSeq k) := fun k ↦
    exists_normalized_dual_multipliers (hgSub_le k)
      (critVal_nonneg (hn_mem k) (isEquivNorm_normInfSeminorm n))
      fun d β _ hd_inf hdH hdG hdF ↦
        (forall_primal_le_critVal_normInf (hn_mem k)).2 d β hd_inf hdH hdG hdF
  choose y1Seq y2Seq y3Seq y4Seq y5Seq hy1_nn hy2_nn hy3_nn hy5_nn hy3_sum hstat hobj using hdual
  rw [prob.hasMFCQ_iff] at hmfcq
  obtain ⟨R, hR⟩ := bdd_dual_multipliers_of_hasMFCQ hDF_lim hDmH_lim hDmG_lim hgSub_le hgSub_lim
    hωInf_lim hy1_nn hy2_nn hy3_nn hy3_sum hy5_nn hstat hobj hmfcq.1
    (by simpa only [prob.mem_activeSet_iff] using hmfcq.2)
  let W := (Fin K → ℝ) × (Fin M → ℝ) × (Fin P → ℝ)
  let R' : ℝ := max R 1
  have hR'_nn : 0 ≤ R' := le_trans zero_le_one (le_max_right R 1)
  have hw_ball : ∀ k, ((y3Seq k, y4Seq k, y5Seq k) : W) ∈ Metric.closedBall (0 : W) R' := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, max_le_iff,
      max_le_iff, pi_norm_le_iff_of_nonneg hR'_nn, pi_norm_le_iff_of_nonneg hR'_nn,
      pi_norm_le_iff_of_nonneg hR'_nn]
    refine ⟨fun l ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (hy3_nn k l)]
      exact ((Finset.single_le_sum (fun a _ ↦ hy3_nn k a) (Finset.mem_univ l)).trans_eq
        (hy3_sum k)).trans (le_max_right R 1)
    · rw [Real.norm_eq_abs]; exact ((hR k).1 i).trans (le_max_left R 1)
    · rw [Real.norm_eq_abs]; exact ((hR k).2 j).trans (le_max_left R 1)
  obtain ⟨⟨w, μ, lam⟩, -, ψ, hψ_mono, hw_lim⟩ :=
    (isCompact_closedBall (0 : W) R').tendsto_subseq hw_ball
  have hψ_top : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
  have hw_l : ∀ l, Tendsto (fun r ↦ y3Seq (ψ r) l) atTop (𝓝 (w l)) := fun l ↦
    ((continuous_apply l).comp continuous_fst).continuousAt.tendsto.comp hw_lim
  have hμ_i : ∀ i, Tendsto (fun r ↦ y4Seq (ψ r) i) atTop (𝓝 (μ i)) := fun i ↦
    ((continuous_apply i).comp
      (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hw_lim
  have hlam_j : ∀ j, Tendsto (fun r ↦ y5Seq (ψ r) j) atTop (𝓝 (lam j)) := fun j ↦
    ((continuous_apply j).comp
      (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hw_lim
  have hobj_le := fun k ↦ dual_obj_term_le (hy1_nn k) (hy2_nn k) (hy5_nn k) (hgSub_le k) (hobj k)
  rw [prob.isMultiobjectiveKKT_iff]
  refine ⟨hfeas,
    fun l ↦ ((hCf l).contDiffAt (hU.mem_nhds hxBarU)).differentiableAt (by norm_num),
    fun i ↦ ((hCh i).contDiffAt (hU.mem_nhds hxBarU)).differentiableAt (by norm_num),
    fun j ↦ ((hCg j).contDiffAt (hU.mem_nhds hxBarU)).differentiableAt (by norm_num),
    w, μ, lam,
    fun l ↦ ge_of_tendsto (hw_l l) (Eventually.of_forall fun r ↦ hy3_nn (ψ r) l),
    tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun l _ ↦ hw_l l) (by simp [hy3_sum]),
    fun j ↦ ge_of_tendsto (hlam_j j) (Eventually.of_forall fun r ↦ hy5_nn (ψ r) j),
    fun j ↦ ?_, ?_⟩
  · have hprod_lim := (hlam_j j).mul ((hgSub_lim j).comp hψ_top).neg
    have hprod_zero : Tendsto (fun r ↦ y5Seq (ψ r) j * (-gSubSeq (ψ r) j)) atTop (𝓝 0) :=
      squeeze_zero (fun r ↦ mul_nonneg (hy5_nn _ j) (neg_nonneg.mpr (hgSub_le _ j)))
        (fun r ↦ (hobj_le (ψ r)).2.2 j) (hωInf_lim.comp hψ_top)
    linarith [tendsto_nhds_unique hprod_lim hprod_zero]
  · have hlhs := ((tendsto_finsetSum Finset.univ fun l _ ↦
        (hw_l l).smul ((hDF_lim l).comp hψ_top)).add
      (tendsto_finsetSum Finset.univ fun i _ ↦ (hμ_i i).smul ((hDmH_lim i).comp hψ_top))).add
      (tendsto_finsetSum Finset.univ fun j _ ↦ (hlam_j j).smul ((hDmG_lim j).comp hψ_top))
    have hrhs : Tendsto (fun r ↦ WithLp.toLp 2 (fun m ↦ y1Seq (ψ r) m - y2Seq (ψ r) m))
        atTop (𝓝 0) := by
      refine tendsto_toLp_zero_of_coord fun m ↦ ?_
      have h1 := squeeze_zero (fun r ↦ hy1_nn _ m) (fun r ↦ (hobj_le (ψ r)).1 m)
        (hωInf_lim.comp hψ_top)
      have h2 := squeeze_zero (fun r ↦ hy2_nn _ m) (fun r ↦ (hobj_le (ψ r)).2.1 m)
        (hωInf_lim.comp hψ_top)
      simpa using h1.sub h2
    exact tendsto_nhds_unique (hlhs.congr fun r ↦ hstat (ψ r)) hrhs

/-- **Combined KKT convergence from inexact-objective criticality**: combines true-objective
criticality transfer (`true_objective_criticality`) with KKT limit recovery
(`kkt_of_quasiStationary_limit`) directly when surrogate criticality
`ω(x_k + n_k; mf_k, L_k, ‖·‖₂) → 0` and `x_k + n_k ∈ B_{νTr k}(x_k; Δ_k) ∩ S` with fully
linear objective surrogates `mf_k`. -/
theorem kkt_of_inexact_quasiStationary_limit [NeZero K]
    {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq nSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ΔSeq : ℕ → ℝ}
    {νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ}
    {mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    {ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ}
    (hSmooth : ∃ U, IsOpen U ∧ xBar ∈ U ∧
      (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧
      (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
      (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U))
    (hx_mem : ∀ k, xSeq k ∈ S)
    (hxN_ball : ∀ k, xSeq k + nSeq k ∈ trustRegionBall (νTr k) (xSeq k) (ΔSeq k) ∩ S)
    (hfl_f : ∀ k, IsFullyLinearVecOn prob.obj (mf k) S (xSeq k) (ΔSeq k) (νTr k)
      ef edotF LhatF)
    (hfl_g : ∀ k, IsFullyLinearVecOn prob.ineqCon (mg k) S (xSeq k) (ΔSeq k) (νTr k)
      eg edotG LhatG)
    (hfl_h : ∀ k, IsFullyLinearVecOn prob.eqCon (mh k) S (xSeq k) (ΔSeq k) (νTr k)
      eh edotH LhatH)
    (hn_mem : ∀ k, xSeq k + nSeq k ∈ approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k))
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar))
    (hn_lim : Tendsto nSeq atTop (𝓝 0))
    (hΔ_lim : Tendsto ΔSeq atTop (𝓝 0))
    (hfeas : prob.IsFeasible xBar)
    (hcrit_lim : Tendsto (fun k ↦ critVal (mf k) (xSeq k + nSeq k)
      (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k)) (normTwoSeminorm n)) atTop (𝓝 0))
    (hmfcq : prob.HasMFCQ xBar) :
    prob.IsMultiobjectiveKKT xBar :=
  kkt_of_quasiStationary_limit hSmooth hx_mem
    (fun k ↦ (apply_nonneg (νTr k) _).trans ((mem_trustRegionBall_iff ..).mp (hxN_ball k).1))
    hfl_g hfl_h hn_mem hx_lim hn_lim hΔ_lim hfeas
    (true_objective_criticality hfl_f hxN_ball hn_mem
      (fun k ↦ isClosed_approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k)) hΔ_lim hcrit_lim)
    hmfcq

/-- **Automatic normal-step convergence under MFCQ**: whenever `x_k → xBar` (`xBar` feasible
satisfying `HasMFCQ xBar`), `Δ_k → 0`, `(mg_k, mh_k)` are fully linear and interpolating at `x_k`,
the problem constraints are locally `C^2` near `xBar`, and each `n_k` is a minimum-norm normal step
for `(ITRN^k)` (`IsNormalStep`), the normal steps automatically converge to `0` (`n_k → 0`)
without needing Assumption 5 (`NormalStepsBounded`). -/
theorem tendsto_normalStep_zero_of_hasMFCQ
    {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq nSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ΔSeq : ℕ → ℝ}
    {νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ}
    {mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    {eg edotG LhatG eh edotH LhatH : ℝ}
    (hSmooth : ∃ U, IsOpen U ∧ xBar ∈ U ∧
      (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
      (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U))
    (hx_mem : ∀ k, xSeq k ∈ S)
    (hΔ_nonneg : ∀ k, 0 ≤ ΔSeq k)
    (hfl_g : ∀ k, IsFullyLinearVecOn prob.ineqCon (mg k) S (xSeq k) (ΔSeq k) (νTr k)
      eg edotG LhatG)
    (hfl_h : ∀ k, IsFullyLinearVecOn prob.eqCon (mh k) S (xSeq k) (ΔSeq k) (νTr k)
      eh edotH LhatH)
    (hint_g : ∀ k, IsInterpolatingVecAt prob.ineqCon (mg k) (xSeq k))
    (hint_h : ∀ k, IsInterpolatingVecAt prob.eqCon (mh k) (xSeq k))
    (hn_step : ∀ k, IsNormalStep (mh k) (mg k) (xSeq k) (nSeq k))
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar))
    (hΔ_lim : Tendsto ΔSeq atTop (𝓝 0))
    (hfeas : prob.IsFeasible xBar)
    (hmfcq : prob.HasMFCQ xBar) :
    Tendsto nSeq atTop (𝓝 0) := by
  classical
  obtain ⟨U, hU, hxBarU, hCh, hCg⟩ := hSmooth
  rw [prob.hasMFCQ_iff] at hmfcq
  obtain ⟨hLI, dMF, hdMF_H, hdMF_G⟩ := hmfcq
  let DH : Fin M → EuclideanSpace ℝ (Fin n) := fun i ↦ gradient (prob.eqCon i) xBar
  let DG : Fin P → EuclideanSpace ℝ (Fin n) := fun j ↦ gradient (prob.ineqCon j) xBar
  let DmH : ℕ → Fin M → EuclideanSpace ℝ (Fin n) := fun k i ↦ gradient (mh k i) (xSeq k)
  let DmG : ℕ → Fin P → EuclideanSpace ℝ (Fin n) := fun k j ↦ gradient (mg k j) (xSeq k)
  have hDmH_lim : ∀ i, Tendsto (fun k ↦ DmH k i) atTop (𝓝 (DH i)) := fun i ↦
    tendsto_surrogate_grad (continuousAt_gradient_of_contDiffOn hU hxBarU (hCh i))
      hx_mem hΔ_nonneg (fun k ↦ ((isFullyLinearVecOn_def ..).mp (hfl_h k)).2.2.2 i)
      hx_lim hΔ_lim
  have hDmG_lim : ∀ j, Tendsto (fun k ↦ DmG k j) atTop (𝓝 (DG j)) := fun j ↦
    tendsto_surrogate_grad (continuousAt_gradient_of_contDiffOn hU hxBarU (hCg j))
      hx_mem hΔ_nonneg (fun k ↦ ((isFullyLinearVecOn_def ..).mp (hfl_g k)).2.2.2 j)
      hx_lim hΔ_lim
  have hmh_val : ∀ i, Tendsto (fun k ↦ mh k i (xSeq k)) atTop (𝓝 0) := fun i ↦ by
    have hcont := (hCh i).continuousOn.continuousAt (hU.mem_nhds hxBarU)
    have hfun : (fun k ↦ mh k i (xSeq k)) = fun k ↦ prob.eqCon i (xSeq k) :=
      funext fun k ↦ (isInterpolatingVecAt_def ..).mp (hint_h k) i
    rw [hfun, ← ((prob.isFeasible_iff xBar).mp hfeas).1 i]
    exact hcont.tendsto.comp hx_lim
  have hmg_val : ∀ j, Tendsto (fun k ↦ mg k j (xSeq k)) atTop (𝓝 (prob.ineqCon j xBar)) :=
    fun j ↦ by
      have hcont := (hCg j).continuousOn.continuousAt (hU.mem_nhds hxBarU)
      have hfun : (fun k ↦ mg k j (xSeq k)) = fun k ↦ prob.ineqCon j (xSeq k) :=
        funext fun k ↦ (isInterpolatingVecAt_def ..).mp (hint_g k) j
      rw [hfun]
      exact hcont.tendsto.comp hx_lim
  let G₀ : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i₁ i₂ ↦ ⟪DH i₁, DH i₂⟫_ℝ
  let G : ℕ → Matrix (Fin M) (Fin M) ℝ :=
    fun k ↦ Matrix.of fun i₁ i₂ ↦ ⟪DmH k i₁, DmH k i₂⟫_ℝ
  have hG₀_det : G₀.det ≠ 0 := by
    intro hdet
    obtain ⟨c, hc_ne, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hinner0 : ⟪∑ i, c i • DH i, ∑ i, c i • DH i⟫_ℝ = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
      rw [inner_smul_left, inner_sum]
      have hi₁ : (∑ i₂, ⟪DH i₁, c i₂ • DH i₂⟫_ℝ) = (G₀ *ᵥ c) i₁ := by
        simp only [G₀, Matrix.mulVec, dotProduct, Matrix.of_apply, inner_smul_right, mul_comm]
      rw [hi₁, congrFun hGc i₁, Pi.zero_apply, mul_zero]
    have hcomb0 : ∑ i, c i • DH i = 0 := inner_self_eq_zero.mp hinner0
    exact hc_ne (funext fun i ↦ Fintype.linearIndependent_iff.mp hLI c hcomb0 i)
  have hG_lim : Tendsto G atTop (𝓝 G₀) := tendsto_pi_nhds.mpr fun i₁ ↦
    tendsto_pi_nhds.mpr fun i₂ ↦ (hDmH_lim i₁).inner (hDmH_lim i₂)
  have hdet_lim : Tendsto (fun k ↦ (G k).det) atTop (𝓝 G₀.det) :=
    (continuous_id.matrix_det.tendsto G₀).comp hG_lim
  have hG_det_ev : ∀ᶠ k in atTop, (G k).det ≠ 0 := hdet_lim.eventually_ne hG₀_det
  have hGinv_lim : Tendsto (fun k ↦ (G k)⁻¹) atTop (𝓝 G₀⁻¹) := by
    have hadj_lim := (continuous_id.matrix_adjugate.tendsto G₀).comp hG_lim
    simpa [Matrix.inv_def] using (hdet_lim.inv₀ hG₀_det).smul hadj_lim
  have hmulVec_lim : ∀ {v : ℕ → Fin M → ℝ} {v₀ : Fin M → ℝ},
      Tendsto v atTop (𝓝 v₀) →
      Tendsto (fun k ↦ (G k)⁻¹ *ᵥ v k) atTop (𝓝 (G₀⁻¹ *ᵥ v₀)) := by
    intro v v₀ hv
    refine tendsto_pi_nhds.mpr fun i₁ ↦ ?_
    simpa [Matrix.mulVec, dotProduct] using tendsto_finsetSum Finset.univ fun i₂ _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hGinv_lim i₁) i₂).mul (tendsto_pi_nhds.mp hv i₂))
  let mhVal : ℕ → Fin M → ℝ := fun k i ↦ mh k i (xSeq k)
  let cEq : ℕ → Fin M → ℝ := fun k ↦ (G k)⁻¹ *ᵥ (-mhVal k)
  let vEq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ∑ i, cEq k i • DmH k i
  have hcEq_lim : Tendsto cEq atTop (𝓝 0) := by
    simpa [Matrix.mulVec_zero] using hmulVec_lim (v := fun k ↦ -mhVal k) (v₀ := 0)
      (tendsto_pi_nhds.mpr fun i ↦ by simpa using (hmh_val i).neg)
  have hvEq_lim : Tendsto vEq atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_pi_nhds.mp hcEq_lim i).smul (hDmH_lim i)
  let bMF : ℕ → Fin M → ℝ := fun k i ↦ ⟪DmH k i, dMF⟫_ℝ
  let cMF : ℕ → Fin M → ℝ := fun k ↦ (G k)⁻¹ *ᵥ bMF k
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ dMF - ∑ i, cMF k i • DmH k i
  have hbMF_lim : Tendsto bMF atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i ↦ by
    have h : Tendsto (fun k ↦ ⟪DmH k i, dMF⟫_ℝ) atTop (𝓝 ⟪DH i, dMF⟫_ℝ) :=
      (hDmH_lim i).inner tendsto_const_nhds
    rwa [hdMF_H i] at h
  have hcMF_lim : Tendsto cMF atTop (𝓝 0) := by
    simpa [Matrix.mulVec_zero] using hmulVec_lim hbMF_lim
  have hd_lim : Tendsto d atTop (𝓝 dMF) := by
    have hproj_lim : Tendsto (fun k ↦ ∑ i, cMF k i • DmH k i) atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_pi_nhds.mp hcMF_lim i).smul (hDmH_lim i)
    simpa only [sub_zero] using tendsto_const_nhds.sub hproj_lim
  let t : ℕ → ℝ := fun k ↦ ∑ j : Fin P,
    if j ∈ prob.activeSet xBar ∧ ⟪DmG k j, d k⟫_ℝ < 0 then
      max 0 (mg k j (xSeq k) + ⟪DmG k j, vEq k⟫_ℝ) / (-⟪DmG k j, d k⟫_ℝ)
    else 0
  have ht_nonneg : ∀ k, 0 ≤ t k := fun k ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs with h
    · exact div_nonneg (le_max_left _ _) (neg_pos.mpr h.2).le
    · exact le_rfl
  have ht_term : ∀ j : Fin P, Tendsto (fun k ↦
      if j ∈ prob.activeSet xBar ∧ ⟪DmG k j, d k⟫_ℝ < 0 then
        max 0 (mg k j (xSeq k) + ⟪DmG k j, vEq k⟫_ℝ) / (-⟪DmG k j, d k⟫_ℝ)
      else 0) atTop (𝓝 0) := fun j ↦ by
    by_cases hj : j ∈ prob.activeSet xBar
    · have hj0 : prob.ineqCon j xBar = 0 := (prob.mem_activeSet_iff).mp hj
      have hdot_lim : Tendsto (fun k ↦ ⟪DmG k j, d k⟫_ℝ) atTop (𝓝 ⟪DG j, dMF⟫_ℝ) :=
        (hDmG_lim j).inner hd_lim
      have hdot_neg : ∀ᶠ k in atTop, ⟪DmG k j, d k⟫_ℝ < 0 :=
        hdot_lim.eventually (Iio_mem_nhds (hdMF_G j hj))
      have hnum_lim : Tendsto (fun k ↦ max 0 (mg k j (xSeq k) + ⟪DmG k j, vEq k⟫_ℝ))
          atTop (𝓝 0) := by
        have hadd := (hmg_val j).add ((hDmG_lim j).inner hvEq_lim)
        simpa [hj0] using (tendsto_const_nhds (x := (0 : ℝ))).max hadd
      have hratio : Tendsto (fun k ↦
          max 0 (mg k j (xSeq k) + ⟪DmG k j, vEq k⟫_ℝ) / (-⟪DmG k j, d k⟫_ℝ))
          atTop (𝓝 0) := by
        convert hnum_lim.div hdot_lim.neg (neg_ne_zero.mpr (hdMF_G j hj).ne) using 1
        rw [zero_div]
      refine hratio.congr' (hdot_neg.mono fun k hk ↦ ?_)
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd ⟨hj, hk⟩ h
    · simp [hj]
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    simpa only [t, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun j _ ↦ ht_term j
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ vEq k + t k • d k
  have hv_mem_ev : ∀ᶠ k in atTop,
      xSeq k + v k ∈ approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k) := by
    have heq_ev : ∀ᶠ k in atTop, ∀ i : Fin M, mh k i (xSeq k) + ⟪DmH k i, v k⟫_ℝ = 0 :=
      hG_det_ev.mono fun k hdet i₁ ↦ by
        have hinv : G k *ᵥ ((G k)⁻¹ *ᵥ (-mhVal k)) = -mhVal k := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (G k) (isUnit_iff_ne_zero.mpr hdet),
            Matrix.one_mulVec]
        have hinv_mf : G k *ᵥ ((G k)⁻¹ *ᵥ bMF k) = bMF k := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (G k) (isUnit_iff_ne_zero.mpr hdet),
            Matrix.one_mulVec]
        have hvEq_i : mh k i₁ (xSeq k) + ⟪DmH k i₁, vEq k⟫_ℝ = 0 := by
          have hrow : ⟪DmH k i₁, vEq k⟫_ℝ = (G k *ᵥ cEq k) i₁ := by
            simp only [vEq, G, Matrix.mulVec, dotProduct, Matrix.of_apply, inner_sum,
              inner_smul_right]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          rw [hrow]; change mhVal k i₁ + (G k *ᵥ cEq k) i₁ = 0
          rw [show G k *ᵥ cEq k = -mhVal k from hinv]; simp
        have hd_i : ⟪DmH k i₁, d k⟫_ℝ = 0 := by
          have hrow : ⟪DmH k i₁, ∑ i₂, cMF k i₂ • DmH k i₂⟫_ℝ = (G k *ᵥ cMF k) i₁ := by
            simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply, inner_sum, inner_smul_right]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          rw [inner_sub_right, hrow]
          change bMF k i₁ - (G k *ᵥ cMF k) i₁ = 0
          rw [show G k *ᵥ cMF k = bMF k from hinv_mf, sub_self]
        simp only [v, inner_add_right, inner_smul_right, hd_i, mul_zero, add_zero, hvEq_i]
    have hineq_ev : ∀ᶠ k in atTop, ∀ j : Fin P, mg k j (xSeq k) + ⟪DmG k j, v k⟫_ℝ ≤ 0 := by
      refine eventually_all.mpr fun j ↦ ?_
      by_cases hj : j ∈ prob.activeSet xBar
      · have hdot_lim : Tendsto (fun k ↦ ⟪DmG k j, d k⟫_ℝ) atTop (𝓝 ⟪DG j, dMF⟫_ℝ) :=
          (hDmG_lim j).inner hd_lim
        refine (hdot_lim.eventually (Iio_mem_nhds (hdMF_G j hj))).mono fun k hk ↦ ?_
        have hterm_le :
            max 0 (mg k j (xSeq k) + ⟪DmG k j, vEq k⟫_ℝ) / (-⟪DmG k j, d k⟫_ℝ) ≤ t k := by
          have hs := Finset.single_le_sum (f := fun j' : Fin P ↦
            if j' ∈ prob.activeSet xBar ∧ ⟪DmG k j', d k⟫_ℝ < 0 then
              max 0 (mg k j' (xSeq k) + ⟪DmG k j', vEq k⟫_ℝ) / (-⟪DmG k j', d k⟫_ℝ)
            else 0) (fun j' _ ↦ by
              split_ifs with h'
              · exact div_nonneg (le_max_left _ _) (neg_pos.mpr h'.2).le
              · exact le_rfl) (Finset.mem_univ j)
          split_ifs at hs with h
          · exact hs
          · exact absurd ⟨hj, hk⟩ h
        have hmul :
            t k * (-⟪DmG k j, d k⟫_ℝ) ≥ max 0 (mg k j (xSeq k) + ⟪DmG k j, vEq k⟫_ℝ) := by
          have hd_pos : 0 < -⟪DmG k j, d k⟫_ℝ := neg_pos.mpr hk
          exact (div_le_iff₀ hd_pos).mp hterm_le
        have hle_max : mg k j (xSeq k) + ⟪DmG k j, vEq k⟫_ℝ ≤
            max 0 (mg k j (xSeq k) + ⟪DmG k j, vEq k⟫_ℝ) := le_max_right _ _
        simp only [v, inner_add_right, inner_smul_right]
        linarith
      · have hj_lt : prob.ineqCon j xBar < 0 :=
          lt_of_le_of_ne (hfeas.ineqCon_nonpos j)
            (by simpa [MultiobjectiveProblem.mem_activeSet_iff] using hj)
        have hval_lim : Tendsto (fun k ↦ mg k j (xSeq k) + ⟪DmG k j, v k⟫_ℝ) atTop
            (𝓝 (prob.ineqCon j xBar)) := by
          have hv_lim : Tendsto v atTop (𝓝 0) := by
            simpa only [v, zero_smul, add_zero] using hvEq_lim.add (ht_lim.smul hd_lim)
          simpa using (hmg_val j).add ((hDmG_lim j).inner hv_lim)
        exact (hval_lim.eventually (Iio_mem_nhds hj_lt)).mono fun _ hk ↦ hk.le
    refine (heq_ev.and hineq_ev).mono fun k ⟨heq, hineq⟩ ↦ ?_
    rw [add_mem_approxLinearizedFeasibleSet_iff]
    exact ⟨heq, hineq⟩
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    simpa only [v, zero_smul, add_zero] using hvEq_lim.add (ht_lim.smul hd_lim)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hv_mem_ev.mono fun k hk ↦ (hn_step k).norm_le hk) (by simpa using hv_lim.norm)

/-- **Literal Lemma 21 for algorithmic sequences**: if `(x_k, n_k, Δ_k)` satisfies `x_k → xBar`
with `xBar` feasible and satisfying `HasMFCQ xBar`, `n_k` solves `(ITRN^k)` (`IsNormalStep`),
`Δ_k → 0`, `(mg_k, mh_k)` are fully linear and interpolating at `x_k` on `S`, the `(MOP)` functions
are `C^2`, and `ω(x_k + n_k; f, L̂_k, ‖·‖_∞) → 0`, then `n_k → 0` automatically and `xBar` is a
multi-objective KKT point of `prob`. -/
theorem kkt_of_algorithmic_quasiStationary_limit [NeZero K]
    {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq nSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ΔSeq : ℕ → ℝ}
    {νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ}
    {mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    {eg edotG LhatG eh edotH LhatH : ℝ}
    (hCf : ∀ l, ContDiff ℝ 2 (prob.obj l))
    (hCh : ∀ i, ContDiff ℝ 2 (prob.eqCon i))
    (hCg : ∀ j, ContDiff ℝ 2 (prob.ineqCon j))
    (hx_mem : ∀ k, xSeq k ∈ S)
    (hΔ_nonneg : ∀ k, 0 ≤ ΔSeq k)
    (hfl_g : ∀ k, IsFullyLinearVecOn prob.ineqCon (mg k) S (xSeq k) (ΔSeq k) (νTr k)
      eg edotG LhatG)
    (hfl_h : ∀ k, IsFullyLinearVecOn prob.eqCon (mh k) S (xSeq k) (ΔSeq k) (νTr k)
      eh edotH LhatH)
    (hint_g : ∀ k, IsInterpolatingVecAt prob.ineqCon (mg k) (xSeq k))
    (hint_h : ∀ k, IsInterpolatingVecAt prob.eqCon (mh k) (xSeq k))
    (hn_step : ∀ k, IsNormalStep (mh k) (mg k) (xSeq k) (nSeq k))
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar))
    (hΔ_lim : Tendsto ΔSeq atTop (𝓝 0))
    (hfeas : prob.IsFeasible xBar)
    (hcrit_lim : Tendsto (fun k ↦ critVal prob.obj (xSeq k + nSeq k)
      (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k)) (normInfSeminorm n)) atTop (𝓝 0))
    (hmfcq : prob.HasMFCQ xBar) :
    prob.IsMultiobjectiveKKT xBar := by
  have hSmooth : ∃ U, IsOpen U ∧ xBar ∈ U ∧
      (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧
      (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
      (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U) :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ _,
      fun l ↦ (hCf l).contDiffOn, fun i ↦ (hCh i).contDiffOn, fun j ↦ (hCg j).contDiffOn⟩
  have hn_lim := tendsto_normalStep_zero_of_hasMFCQ
    ⟨Set.univ, isOpen_univ, Set.mem_univ _,
      fun i ↦ (hCh i).contDiffOn, fun j ↦ (hCg j).contDiffOn⟩
    hx_mem hΔ_nonneg hfl_g hfl_h hint_g hint_h hn_step hx_lim hΔ_lim hfeas hmfcq
  let cInf : ℝ := max 1 (Real.sqrt n)
  have hcInf_pos : 0 < cInf := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hcrit2_lim : Tendsto (fun k ↦ critVal prob.obj (xSeq k + nSeq k)
      (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k)) (normTwoSeminorm n)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ critVal_nonneg (hn_step k).mem (isEquivNorm_normTwoSeminorm n))
      (fun k ↦ (critVal_equiv_normTwo_sharp (mf := prob.obj) (hn_step k).mem
        (convex_approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k))
        (isEquivNorm_normInfSeminorm n)).2)
      (by simpa using hcrit_lim.const_mul cInf)
  exact kkt_of_quasiStationary_limit hSmooth hx_mem hΔ_nonneg hfl_g hfl_h
    (fun k ↦ (hn_step k).mem) hx_lim hn_lim hΔ_lim hfeas hcrit2_lim hmfcq

end MainKKTConvergence

/-! ### 5. Counterexample to the Unnormalized Dual Proof Step -/

section UnnormalizedDualCounterexample

/-- **Counterexample to the unnormalized dual argument**: at the feasible, MFCQ, KKT, and
globally Pareto-optimal point
`x = (2, 0)` of `twoParabolasProblem`:
1. `(0, β)` with `β > 0` violates `⟪∇ f_l(x), 0⟫ + β ≤ 0`, so it is infeasible for `(P')`.
2. The scaled weights `y3 k = ((k + 1) / 2) • ![1, 1]` together with `y1 = y2 = 0`, `y5 = 0` are
   feasible for the unnormalized dual `(D_k)` (`1 ≤ ∑ l, y3 k l`) with dual objective value `0`
   (matching the primal optimal value `critVal = 0`), yet `‖y3 k‖ → ∞` and the normalized sequence
   `(max 1 ‖y3 k‖)⁻¹ • y3 k` converges to `![1, 1] ≠ 0`. -/
theorem unnormalized_dual_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let y3 : ℕ → Fin 2 → ℝ := fun k _ ↦ ((k : ℝ) + 1) / 2
    twoParabolasProblem.IsFeasible x ∧
      twoParabolasProblem.HasMFCQ x ∧
      twoParabolasProblem.IsMultiobjectiveKKT x ∧
      critVal twoParabolasProblem.obj x (twoParabolasProblem.linearizedFeasibleSet x)
        (normInfSeminorm 2) = 0 ∧
      (∀ β > 0, ¬ ∀ l : Fin 2, ⟪gradient (twoParabolasProblem.obj l) x, 0⟫_ℝ + β ≤ 0) ∧
      (∀ k : ℕ,
        (∀ l, 0 ≤ y3 k l) ∧
        1 ≤ ∑ l, y3 k l ∧
        (∑ l, y3 k l • gradient (twoParabolasProblem.obj l) x +
          ∑ i, (Fin.elim0 i : ℝ) • gradient (twoParabolasProblem.eqCon i) x +
          ∑ j, (0 : ℝ) • gradient (twoParabolasProblem.ineqCon j) x = 0) ∧
        ((∑ _m : Fin 2, (0 : ℝ)) + (∑ _m : Fin 2, (0 : ℝ)) +
          ∑ j : Fin 1, (0 : ℝ) * (-twoParabolasProblem.ineqCon j x) = 0)) ∧
      (∀ (y1 y2 : Fin 2 → ℝ) (y5 : Fin 1 → ℝ),
        (∀ m, 0 ≤ y1 m) → (∀ m, 0 ≤ y2 m) → (∀ j, 0 ≤ y5 j) →
        0 ≤ (∑ m, y1 m) + (∑ m, y2 m) + ∑ j, y5 j * (-twoParabolasProblem.ineqCon j x)) ∧
      Tendsto (fun k ↦ ‖y3 k‖) atTop atTop ∧
      (∃ y3Bar : Fin 2 → ℝ, y3Bar ≠ 0 ∧
        Tendsto (fun k ↦ (max 1 ‖y3 k‖)⁻¹ • y3 k) atTop (𝓝 y3Bar)) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let y3 : ℕ → Fin 2 → ℝ := fun k _ ↦ ((k : ℝ) + 1) / 2
  obtain ⟨hfeas, hmfcq, hkkt, -, -⟩ := twoParabolasProblem_x20_properties
  have hcrit : critVal twoParabolasProblem.obj x (twoParabolasProblem.linearizedFeasibleSet x)
      (normInfSeminorm 2) = 0 := by
    rw [critVal_eq_exactLinSubproblemValue]
    exact exactLinSubproblemValue_eq_zero_of_isMultiobjectiveKKT hkkt _
  have hnorm_y3 : ∀ k : ℕ, ‖y3 k‖ = ((k : ℝ) + 1) / 2 := fun k ↦ by
    have hnn : 0 ≤ ((k : ℝ) + 1) / 2 := by positivity
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hnn]
      intro l; rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    · calc ((k : ℝ) + 1) / 2 = ‖y3 k 0‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        _ ≤ ‖y3 k‖ := norm_le_pi_norm (y3 k) 0
  have hnorm_top : Tendsto (fun k ↦ ‖y3 k‖) atTop atTop := by
    simp_rw [hnorm_y3]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const zero_lt_two
  refine ⟨hfeas, hmfcq, hkkt, hcrit, fun β hβ hall ↦ ?_, fun k ↦ ?_,
    fun y1 y2 y5 hy1 hy2 hy5 ↦ ?_, hnorm_top, fun _ ↦ 1, ?_, ?_⟩
  · have h0 := hall 0; rw [inner_zero_right, zero_add] at h0; linarith
  · refine ⟨fun _ ↦ by positivity, ?_, ?_, by simp⟩
    · simp only [Fin.sum_univ_two]; linarith [Nat.cast_nonneg (α := ℝ) k]
    · ext m
      fin_cases m <;>
        simp [Fin.sum_univ_two, gradient_twoParabolasProblem_obj_zero,
          gradient_twoParabolasProblem_obj_one]
  · exact add_nonneg (add_nonneg (Finset.sum_nonneg fun m _ ↦ hy1 m)
      (Finset.sum_nonneg fun m _ ↦ hy2 m))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy5 j) (neg_nonneg.mpr (hfeas.ineqCon_nonpos j)))
  · intro h0; have := congrFun h0 0; norm_num at this
  · refine tendsto_const_nhds.congr' ?_
    refine (eventually_ge_atTop 1).mono fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) / 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      linarith
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) / 2 := lt_of_lt_of_le zero_lt_one hk1
    ext l
    change (1 : ℝ) = (max 1 ‖y3 k‖)⁻¹ * y3 k l
    rw [hnorm_y3 k, max_eq_right hk1]
    exact (inv_mul_cancel₀ hpos.ne').symm

end UnnormalizedDualCounterexample

end Papers.arxiv_2208_12094
