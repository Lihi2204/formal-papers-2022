module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinícius S. Borges, Marcio Eisencraft, "A
   filtered H\'enon map", arXiv:2211.16964, https://arxiv.org/abs/2211.16964, DOI:
   https://doi.org/10.1016/j.chaos.2022.112865. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16964.PeriodThreeAndEscape
public import Papers.arxiv_2211_16964.PeriodTwoAndDecoupling
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Lyapunov Exponents and Chaotic vs. Periodic Regimes

Formalization of the Lyapunov exponent framework and Section 1 / Section 3.2 dynamical analysis
(`line 67`, `\eqref{eq::lyap}`, `lines 183–240`) of Vinícius S. Borges and Marcio Eisencraft,
*A filtered Hénon map* (`CSF-Vinicius-Marcio-Final.tex`,
`arXiv:2211.16964`):

1. **Tangent cocycle and `n`-step Fréchet chain rule** (`lines 185–191`).
2. **Extended-real Lyapunov exponents & singular-value bridge** (`\eqref{eq::lyap}`).
3. **Analytical Lyapunov exponent theorems** (fixed-point, eigenvector, and basin bounds).
4. **Chaos predicates & filtered Hénon regimes** (`line 67`, `line 192`, Figs. 1–4).

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_16964`:

* `tangentMatrixCocycle`, `filteredHenonTangentCocycle`,
  `hasFDerivAt_iterate_eq_tangentMatrixCocycle`, `fderiv_iterate_eq_tangentMatrixCocycle`,
  `fderiv_iterate_filteredHenonMap_eq`, `tangentMatrixCocycle_fixedPt`, `tangentMatrixCocycle_add`,
  `tangentMatrixCocycle_periodicPt_mul`.
* `guardedLogNormRate`, `guardedOpNormRate`, `lyapunovExponentAlong`, `largestLyapunovExponent`,
  `HasLyapunovExponentAlong`, `HasLargestLyapunovExponent`,
  `HasLargestLyapunovExponent.largestLyapunovExponent_eq`,
  `HasLyapunovExponentAlong.lyapunovExponentAlong_eq`,
  `lyapunovExponentAlong_le_largestLyapunovExponent`, `finiteTimeSingularExponent`,
  `opNorm_tangentCocycle_sq_eq_eigenvalues₀`, `log_opNorm_div_eq_finiteTimeSingularExponent`,
  `hasLargestLyapunovExponent_fixedPt`, `hasLyapunovExponentAlong_of_real_eigenvector`,
  `largestLyapunovExponent_lt_zero_of_expStable_basin`,
  `largestLyapunovExponent_lt_zero_of_periodic_basin`.
* `IsBoundedOrbit`, `IsAperiodicOrbit`, `HasSensitiveDependenceOn`, `IsChaoticTrajectory`,
  `not_isChaoticTrajectory_of_largestLyapunovExponent_lt_zero`,
  `not_isAperiodicOrbit_of_isPeriodicPt`, `largestLyapunovExponent_neg_in_P2_basin`,
  `largestLyapunovExponent_neg_P2_half_half`, `hasLargestLyapunovExponent_degFixedPoint_bisector`,
  `largestLyapunovExponent_pos_fixedPoint2_one_zero`, `largestLyapunovExponent_pos_fixedPoint1`,
  `largestLyapunovExponent_neg_periodTwo_07_02`, `largestLyapunovExponent_neg_periodThree_05_0708`,
  `largestLyapunovExponent_neg_periodThree_05_0707`,
  `largestLyapunovExponent_neg_periodFour_0_09`, `no_real_eigenvector_half_half_P2`.

## Source correspondence

* `CSF-Vinicius-Marcio-Final.tex`: Section 1 (`line 67`),
  Section 3.2 (`\label{eq::lyap}`, `lines 185–192`, `lines 205–238`, Figs. 1–4).

## Formalization Notes

* Section 3.2 (`lines 185–191`, `arXiv:2211.16964`): at `(1 / 2, 1 / 2)` and
  `P₂` (Fig. 1(b)), the Jacobian has no nonzero real eigenvectors `u_k ∈ ℝ²`
  (`no_real_eigenvector_half_half_P2`), whereas the operator-norm / singular-value exponent
  converges to `Real.log (maxEigModulus ...) < 0` (`largestLyapunovExponent_neg_P2_half_half`).
* Section 3.2 (`line 238`, Fig. 3(d), `arXiv:2211.16964`): at `(0, 9 / 10)`, `P₂` has positive
  largest Lyapunov exponent while a neighborhood of `periodFourPoint09` has negative largest
  Lyapunov exponent (`largestLyapunovExponent_neg_periodFour_0_09`).
-/

@[expose] public section

namespace Papers.arxiv_2211_16964

open Filter
open scoped Matrix Topology

/-! ### 1. Tangent Cocycle and `n`-Step Fréchet Chain Rule -/

section TangentCocycle

/-- Matrix tangent cocycle `DF (F^[n-1] x₀) * ⋯ * DF x₀` along the forward orbit of `x₀`. -/
def tangentMatrixCocycle (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | n + 1, x₀ => DF (F^[n] x₀) * tangentMatrixCocycle F DF n x₀

/-- Definitional unfolding of `tangentMatrixCocycle`. -/
lemma tangentMatrixCocycle_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : tangentMatrixCocycle F DF n x₀ =
      match n with | 0 => 1 | k + 1 => DF (F^[k] x₀) * tangentMatrixCocycle F DF k x₀ := by
  cases n <;> rfl
@[simp, grind =] lemma tangentMatrixCocycle_zero
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    tangentMatrixCocycle F DF 0 x₀ = 1 := rfl
@[simp, grind =] lemma tangentMatrixCocycle_succ
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    tangentMatrixCocycle F DF (n + 1) x₀ = DF (F^[n] x₀) * tangentMatrixCocycle F DF n x₀ := rfl

/-- Tangent matrix cocycle specialized to `filteredHenonMap α β c₀ c₁`. -/
def filteredHenonTangentCocycle (α β c₀ c₁ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  tangentMatrixCocycle (filteredHenonMap α β c₀ c₁) (filteredHenonJacobian β c₀ c₁)
/-- Definitional unfolding of `filteredHenonTangentCocycle`. -/
lemma filteredHenonTangentCocycle_def (α β c₀ c₁ : ℝ) : filteredHenonTangentCocycle α β c₀ c₁ =
    tangentMatrixCocycle (filteredHenonMap α β c₀ c₁) (filteredHenonJacobian β c₀ c₁) := rfl
@[simp, grind =] lemma filteredHenonTangentCocycle_zero (α β c₀ c₁ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : filteredHenonTangentCocycle α β c₀ c₁ 0 x₀ = 1 := rfl
@[simp, grind =] lemma filteredHenonTangentCocycle_succ (α β c₀ c₁ : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : filteredHenonTangentCocycle α β c₀ c₁ (n + 1) x₀ =
      filteredHenonJacobian β c₀ c₁ ((filteredHenonMap α β c₀ c₁)^[n] x₀) *
        filteredHenonTangentCocycle α β c₀ c₁ n x₀ := rfl

/-- The `n`-step Fréchet chain rule for `F^[n]` in terms of `tangentMatrixCocycle`. -/
theorem hasFDerivAt_iterate_eq_tangentMatrixCocycle
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF x)) x) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt (F^[n])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF n x₀)) x₀ := by
  induction n with
  | zero => rw [tangentMatrixCocycle_zero, map_one]; exact hasFDerivAt_id x₀
  | succ n ih =>
    rw [Function.iterate_succ', tangentMatrixCocycle_succ, map_mul]
    exact (hF (F^[n] x₀)).comp x₀ ih

/-- Exact `fderiv` representation of `F^[n]` via `tangentMatrixCocycle`. -/
theorem fderiv_iterate_eq_tangentMatrixCocycle
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF x)) x) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (F^[n]) x₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF n x₀) :=
  (hasFDerivAt_iterate_eq_tangentMatrixCocycle hF n x₀).fderiv

/-- `n`-step Fréchet derivative of `filteredHenonMap α β c₀ c₁` as a `HasFDerivAt` statement. -/
theorem hasFDerivAt_iterate_filteredHenonMap (α β c₀ c₁ : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt ((filteredHenonMap α β c₀ c₁)^[n])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (filteredHenonTangentCocycle α β c₀ c₁ n x₀)) x₀ :=
  hasFDerivAt_iterate_eq_tangentMatrixCocycle (hasFDerivAt_filteredHenonMap α β c₀ c₁) n x₀

/-- Exact `fderiv` representation of `(filteredHenonMap α β c₀ c₁)^[n]` via
`filteredHenonTangentCocycle`. -/
theorem fderiv_iterate_filteredHenonMap_eq (α β c₀ c₁ : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ ((filteredHenonMap α β c₀ c₁)^[n]) x₀ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (filteredHenonTangentCocycle α β c₀ c₁ n x₀) :=
  (hasFDerivAt_iterate_filteredHenonMap α β c₀ c₁ n x₀).fderiv

/-- At a fixed point `F p = p`, the `n`-step tangent cocycle reduces to `(DF p) ^ n`. -/
theorem tangentMatrixCocycle_fixedPt {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : F p = p) : ∀ n : ℕ, tangentMatrixCocycle F DF n p = (DF p) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [tangentMatrixCocycle_succ, (Function.IsFixedPt.iterate hp n).eq,
      tangentMatrixCocycle_fixedPt DF hp n, pow_succ']

/-- Cocycle composition law `J^{a + b}(x₀) = J^a(F^[b] x₀) * J^b(x₀)`. -/
theorem tangentMatrixCocycle_add (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (a b : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : tangentMatrixCocycle F DF (a + b) x₀ =
      tangentMatrixCocycle F DF a (F^[b] x₀) * tangentMatrixCocycle F DF b x₀ := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, tangentMatrixCocycle_succ, tangentMatrixCocycle_succ, ih,
      Function.iterate_add_apply, mul_assoc]

/-- Along a periodic point `F^[m] p = p`, the `(k * m)`-step tangent cocycle reduces to the `k`-th
power of the `m`-step cocycle. -/
theorem tangentMatrixCocycle_periodicPt_mul
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) {m : ℕ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : F^[m] p = p) :
    ∀ k : ℕ, tangentMatrixCocycle F DF (k * m) p = (tangentMatrixCocycle F DF m p) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.succ_mul, add_comm, tangentMatrixCocycle_add, (Function.IsPeriodicPt.const_mul hp k).eq,
      tangentMatrixCocycle_periodicPt_mul DF hp k, pow_succ']

private lemma continuous_filteredHenonJacobian (β c₀ c₁ : ℝ) :
    Continuous (filteredHenonJacobian β c₀ c₁) := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · change Continuous fun x ↦ filteredHenonJacobian β c₀ c₁ x 0 0
    simp_rw [filteredHenonJacobian_zero_zero]
    exact continuous_const.mul ((continuous_const.mul h0).add (continuous_const.mul h1))
  · change Continuous fun x ↦ filteredHenonJacobian β c₀ c₁ x 0 1
    simp_rw [filteredHenonJacobian_zero_one]
    exact (continuous_const.mul ((continuous_const.mul h0).add (continuous_const.mul h1))).add
      continuous_const
  · change Continuous fun x ↦ filteredHenonJacobian β c₀ c₁ x 1 0
    simp_rw [filteredHenonJacobian_one_zero]; exact continuous_const
  · change Continuous fun x ↦ filteredHenonJacobian β c₀ c₁ x 1 1
    simp_rw [filteredHenonJacobian_one_one]; exact continuous_const

private lemma continuous_tangentMatrixCocycle
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : Continuous F) (hDF : Continuous DF) :
    ∀ n : ℕ, Continuous (tangentMatrixCocycle F DF n)
  | 0 => by change Continuous fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ); exact continuous_const
  | n + 1 => (hDF.comp (hF.iterate n)).mul (continuous_tangentMatrixCocycle hF hDF n)

end TangentCocycle

/-! ### 2. Lyapunov Exponents and Singular-Value Bridge -/

section LyapunovDefs

attribute [local instance] Classical.propDecidable

/-- Guarded directional exponential growth rate `log ‖v‖ / n` returning `⊥` when `v = 0`. -/
noncomputable def guardedLogNormRate (v : EuclideanSpace ℝ (Fin 2)) (n : ℕ) : EReal :=
  if v = 0 then ⊥ else ((Real.log ‖v‖ / (n : ℝ) : ℝ) : EReal)
/-- Definitional unfolding of `guardedLogNormRate`. -/
lemma guardedLogNormRate_def (v : EuclideanSpace ℝ (Fin 2)) (n : ℕ) : guardedLogNormRate v n =
    if v = 0 then ⊥ else ((Real.log ‖v‖ / (n : ℝ) : ℝ) : EReal) := rfl
@[simp] lemma guardedLogNormRate_zero (n : ℕ) : guardedLogNormRate 0 n = ⊥ := by
  simp [guardedLogNormRate_def]
lemma guardedLogNormRate_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (n : ℕ) :
    guardedLogNormRate v n = ((Real.log ‖v‖ / (n : ℝ) : ℝ) : EReal) := by
  simp [guardedLogNormRate_def, hv]

/-- Guarded operator-norm exponential growth rate `log ‖T‖ / n` returning `⊥` when `T = 0`. -/
noncomputable def guardedOpNormRate
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (n : ℕ) : EReal :=
  if T = 0 then ⊥ else ((Real.log ‖T‖ / (n : ℝ) : ℝ) : EReal)
/-- Definitional unfolding of `guardedOpNormRate`. -/
lemma guardedOpNormRate_def (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    guardedOpNormRate T n = if T = 0 then ⊥ else ((Real.log ‖T‖ / (n : ℝ) : ℝ) : EReal) := rfl
@[simp] lemma guardedOpNormRate_zero (n : ℕ) : guardedOpNormRate 0 n = ⊥ := by
  simp [guardedOpNormRate_def]
lemma guardedOpNormRate_of_ne_zero
    {T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hT : T ≠ 0) (n : ℕ) :
    guardedOpNormRate T n = ((Real.log ‖T‖ / (n : ℝ) : ℝ) : EReal) := by
  simp [guardedOpNormRate_def, hT]

/-- Upper directional Lyapunov exponent (`\eqref{eq::lyap}`) of `F` at `x₀` along direction `u`. -/
noncomputable def lyapunovExponentAlong (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ u : EuclideanSpace ℝ (Fin 2)) : EReal :=
  Filter.limsup (fun n : ℕ ↦ guardedLogNormRate (fderiv ℝ (F^[n]) x₀ u) n) Filter.atTop
/-- Definitional unfolding of `lyapunovExponentAlong`. -/
lemma lyapunovExponentAlong_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ u : EuclideanSpace ℝ (Fin 2)) : lyapunovExponentAlong F x₀ u =
      Filter.limsup (fun n : ℕ ↦ guardedLogNormRate (fderiv ℝ (F^[n]) x₀ u) n) Filter.atTop := rfl

/-- Largest Lyapunov exponent (`h = h₀`, `\eqref{eq::lyap}`) of `F` at `x₀`. -/
noncomputable def largestLyapunovExponent (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) : EReal :=
  Filter.limsup (fun n : ℕ ↦ guardedOpNormRate (fderiv ℝ (F^[n]) x₀) n) Filter.atTop
/-- Definitional unfolding of `largestLyapunovExponent`. -/
lemma largestLyapunovExponent_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) : largestLyapunovExponent F x₀ =
      Filter.limsup (fun n : ℕ ↦ guardedOpNormRate (fderiv ℝ (F^[n]) x₀) n) Filter.atTop := rfl

/-- Convergence of the directional Lyapunov exponent of `F` at `x₀` along `u` to `h : ℝ`. -/
def HasLyapunovExponentAlong (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ u : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : Prop :=
  (∀ᶠ n : ℕ in Filter.atTop, fderiv ℝ (F^[n]) x₀ u ≠ 0) ∧
    Filter.Tendsto (fun n : ℕ ↦ Real.log ‖fderiv ℝ (F^[n]) x₀ u‖ / (n : ℝ)) Filter.atTop (𝓝 h)
/-- Definitional unfolding of `HasLyapunovExponentAlong`. -/
lemma HasLyapunovExponentAlong_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ u : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : HasLyapunovExponentAlong F x₀ u h =
      ((∀ᶠ n : ℕ in Filter.atTop, fderiv ℝ (F^[n]) x₀ u ≠ 0) ∧ Filter.Tendsto
        (fun n : ℕ ↦ Real.log ‖fderiv ℝ (F^[n]) x₀ u‖ / (n : ℝ)) Filter.atTop (𝓝 h)) := rfl
@[simp, grind =] lemma hasLyapunovExponentAlong_iff
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ u : EuclideanSpace ℝ (Fin 2))
    (h : ℝ) : HasLyapunovExponentAlong F x₀ u h ↔
      (∀ᶠ n : ℕ in Filter.atTop, fderiv ℝ (F^[n]) x₀ u ≠ 0) ∧ Filter.Tendsto
        (fun n : ℕ ↦ Real.log ‖fderiv ℝ (F^[n]) x₀ u‖ / (n : ℝ)) Filter.atTop (𝓝 h) := Iff.rfl

/-- Convergence of the largest Lyapunov exponent of `F` at `x₀` to `h : ℝ`. -/
def HasLargestLyapunovExponent (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : Prop :=
  (∀ᶠ n : ℕ in Filter.atTop, fderiv ℝ (F^[n]) x₀ ≠ 0) ∧
    Filter.Tendsto (fun n : ℕ ↦ Real.log ‖fderiv ℝ (F^[n]) x₀‖ / (n : ℝ)) Filter.atTop (𝓝 h)
/-- Definitional unfolding of `HasLargestLyapunovExponent`. -/
lemma HasLargestLyapunovExponent_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : HasLargestLyapunovExponent F x₀ h =
      ((∀ᶠ n : ℕ in Filter.atTop, fderiv ℝ (F^[n]) x₀ ≠ 0) ∧ Filter.Tendsto
        (fun n : ℕ ↦ Real.log ‖fderiv ℝ (F^[n]) x₀‖ / (n : ℝ)) Filter.atTop (𝓝 h)) := rfl
@[simp, grind =] lemma hasLargestLyapunovExponent_iff
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
    (h : ℝ) : HasLargestLyapunovExponent F x₀ h ↔
      (∀ᶠ n : ℕ in Filter.atTop, fderiv ℝ (F^[n]) x₀ ≠ 0) ∧ Filter.Tendsto
        (fun n : ℕ ↦ Real.log ‖fderiv ℝ (F^[n]) x₀‖ / (n : ℝ)) Filter.atTop (𝓝 h) := Iff.rfl

/-- When `HasLargestLyapunovExponent F x₀ h` holds, `largestLyapunovExponent F x₀ = (h : EReal)`. -/
theorem HasLargestLyapunovExponent.largestLyapunovExponent_eq
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {h : ℝ} (hL : HasLargestLyapunovExponent F x₀ h) : largestLyapunovExponent F x₀ = (h : EReal) :=
  ((EReal.tendsto_coe.mpr hL.2).congr'
    (hL.1.mono fun n hn ↦ (guardedOpNormRate_of_ne_zero hn n).symm)).limsup_eq

/-- When `HasLyapunovExponentAlong F x₀ u h` holds, `lyapunovExponentAlong F x₀ u = (h : EReal)`. -/
theorem HasLyapunovExponentAlong.lyapunovExponentAlong_eq
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x₀ u : EuclideanSpace ℝ (Fin 2)}
    {h : ℝ} (hL : HasLyapunovExponentAlong F x₀ u h) : lyapunovExponentAlong F x₀ u = (h : EReal) :=
  ((EReal.tendsto_coe.mpr hL.2).congr'
    (hL.1.mono fun n hn ↦ (guardedLogNormRate_of_ne_zero hn n).symm)).limsup_eq

/-- Every nonzero directional Lyapunov exponent is bounded above by `largestLyapunovExponent`. -/
theorem lyapunovExponentAlong_le_largestLyapunovExponent
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    lyapunovExponentAlong F x₀ u ≤ largestLyapunovExponent F x₀ := by
  let corr : ℕ → EReal := fun n ↦ ((Real.log ‖u‖ / (n : ℝ) : ℝ) : EReal)
  have hbound : ∀ᶠ n : ℕ in atTop, guardedLogNormRate (fderiv ℝ (F^[n]) x₀ u) n ≤
      guardedOpNormRate (fderiv ℝ (F^[n]) x₀) n + corr n := by
    filter_upwards [eventually_ge_atTop 1] with n _
    let T := fderiv ℝ (F^[n]) x₀
    by_cases hT : T = 0
    · simp [T, hT]
    · by_cases hTu : T u = 0
      · simp [T, hTu]
      · rw [guardedLogNormRate_of_ne_zero hTu, guardedOpNormRate_of_ne_zero hT]
        dsimp [corr]; rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div]
        exact div_le_div_of_nonneg_right ((Real.log_le_log (norm_pos_iff.mpr hTu)
          (T.le_opNorm u)).trans_eq (Real.log_mul (norm_pos_iff.mpr hT).ne'
            (norm_pos_iff.mpr hu).ne')) (Nat.cast_nonneg n)
  have hcorr_sup : limsup corr atTop = (0 : EReal) :=
    (EReal.tendsto_coe.mpr (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).limsup_eq
  calc lyapunovExponentAlong F x₀ u
      ≤ limsup (fun n ↦ guardedOpNormRate (fderiv ℝ (F^[n]) x₀) n + corr n) atTop :=
        limsup_le_limsup hbound
    _ ≤ largestLyapunovExponent F x₀ + limsup corr atTop := EReal.limsup_add_le
        (Or.inr (hcorr_sup ▸ EReal.zero_ne_top)) (Or.inr (hcorr_sup ▸ EReal.zero_ne_bot))
    _ = largestLyapunovExponent F x₀ := by rw [hcorr_sup, add_zero]

/-- Finite-time singular-value Lyapunov exponent `(1 / (2 n)) log λ_k(Mᵀ M)` of a `2 × 2` real
matrix `M`. Guard with `M ≠ 0` and `0 < n`. -/
noncomputable def finiteTimeSingularExponent (M : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (k : Fin 2) : ℝ :=
  Real.log ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀ k) / (2 * (n : ℝ))
/-- Definitional unfolding of `finiteTimeSingularExponent`. -/
lemma finiteTimeSingularExponent_def (M : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (k : Fin 2) :
    finiteTimeSingularExponent M n k =
      Real.log ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀ k) / (2 * n) := rfl

/-- Squared Euclidean operator norm of `Matrix.toEuclideanCLM (𝕜 := ℝ) M` equals the leading Gram
eigenvalue `(Mᴴ * M).eigenvalues₀ (0 : Fin 2)`. -/
theorem opNorm_toEuclideanCLM_sq_eq_eigenvalues₀ (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀ (0 : Fin 2) := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  exact Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self M

/-- Squared Euclidean operator norm of `fderiv ℝ (F^[n]) x₀` equals the leading Gram eigenvalue
of `tangentMatrixCocycle F DF n x₀`. -/
theorem opNorm_tangentCocycle_sq_eq_eigenvalues₀
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF x)) x) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ‖fderiv ℝ (F^[n]) x₀‖ ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self (tangentMatrixCocycle F DF n x₀)).eigenvalues₀
        (0 : Fin 2) :=
  (fderiv_iterate_eq_tangentMatrixCocycle hF n x₀) ▸ opNorm_toEuclideanCLM_sq_eq_eigenvalues₀ _

/-- Logarithmic operator-norm growth rate of a nonzero `2 × 2` real matrix equals its leading
finite-time singular-value exponent. -/
theorem log_opNorm_div_eq_finiteTimeSingularExponent {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ / (n : ℝ) = finiteTimeSingularExponent M n 0 := by
  have hpos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := norm_pos_iff.mpr
    (mt (fun h ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)).injective (by simpa using h)) hM)
  rw [finiteTimeSingularExponent_def]
  change Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ / (n : ℝ) =
    Real.log ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀ (0 : Fin 2)) / (2 * n)
  rw [← opNorm_toEuclideanCLM_sq_eq_eigenvalues₀ M, pow_two, Real.log_mul hpos.ne' hpos.ne']
  field_simp [(Nat.cast_pos.mpr hn).ne']; ring

/-- Logarithmic operator-norm growth rate of `fderiv ℝ (F^[n]) x₀` equals the leading finite-time
singular-value exponent of `tangentMatrixCocycle F DF n x₀`. -/
theorem log_opNorm_fderiv_iterate_div_eq_finiteTimeSingularExponent
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF x)) x) {n : ℕ} (hn : 0 < n)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hM : tangentMatrixCocycle F DF n x₀ ≠ 0) :
    Real.log ‖fderiv ℝ (F^[n]) x₀‖ / (n : ℝ) =
      finiteTimeSingularExponent (tangentMatrixCocycle F DF n x₀) n 0 :=
  (fderiv_iterate_eq_tangentMatrixCocycle hF n x₀) ▸
    log_opNorm_div_eq_finiteTimeSingularExponent hM hn

end LyapunovDefs

/-! ### 3. Analytical Lyapunov Exponent Theorems -/

section AnalyticalTheorems

private lemma pow_toEuclideanCLM_ne_zero_of_matrixMaxEigModulus_pos
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : 0 < matrixMaxEigModulus M) (n : ℕ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M) ^ n ≠ 0 := by
  intro hpow
  have hMat : M ^ n = 0 :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)).injective (by rwa [map_pow, map_zero])
  have hmap : (M ^ n).map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ)) ^ n :=
    map_pow ((algebraMap ℝ ℂ).mapMatrix) M n
  have hMpow : (M.map (algebraMap ℝ ℂ)) ^ n = 0 := by rw [← hmap, hMat]; simp
  have hroot_zero (z : ℂ) (hz : z = quadRootPlus (-M.trace) M.det ∨
      z = quadRootMinus (-M.trace) M.det) : z = 0 := by
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      ((matrix_charpoly_fin_two_eq_zero_iff M z).mpr hz)
    have hAv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
      exact hv_eq.symm
    have hApow (k : ℕ) : ((M.map (algebraMap ℝ ℂ)) ^ k) *ᵥ v = (z ^ k) • v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
    exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp
      ((hApow n).symm.trans (by rw [hMpow, Matrix.zero_mulVec]))).resolve_right hv_ne)
  have hzero : matrixMaxEigModulus M = 0 := by
    rw [matrixMaxEigModulus_def, quadSpectralRadius_def, hroot_zero _ (Or.inl rfl),
      hroot_zero _ (Or.inr rfl), norm_zero, max_self]
  linarith

/-- At a fixed point `F p = p` whose Jacobian has strictly positive spectral radius, the largest
Lyapunov exponent exists and equals `Real.log (matrixMaxEigModulus (DF p))`. -/
theorem hasLargestLyapunovExponent_fixedPt
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF x)) x) (hp : F p = p)
    (hρ : 0 < matrixMaxEigModulus (DF p)) :
    HasLargestLyapunovExponent F p (Real.log (matrixMaxEigModulus (DF p))) := by
  have hfderiv (n : ℕ) : fderiv ℝ (F^[n]) p = (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF p)) ^ n := by
    rw [fderiv_iterate_eq_tangentMatrixCocycle hF n p, tangentMatrixCocycle_fixedPt DF hp n,
      map_pow]
  rw [hasLargestLyapunovExponent_iff]
  exact ⟨Eventually.of_forall fun n ↦
      hfderiv n ▸ pow_toEuclideanCLM_ne_zero_of_matrixMaxEigModulus_pos hρ n,
    by simpa only [hfderiv] using tendsto_log_opNorm_pow_div hρ⟩

private lemma largestLyapunovExponent_pos_of_one_lt_matrixMaxEigModulus
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF x)) x) (hp : F p = p)
    (hρ : 1 < matrixMaxEigModulus (DF p)) : (0 : EReal) < largestLyapunovExponent F p := by
  rw [(hasLargestLyapunovExponent_fixedPt hF hp (zero_lt_one.trans hρ)).largestLyapunovExponent_eq]
  exact EReal.coe_lt_coe_iff.mpr (Real.log_pos hρ)

/-- At a fixed point `F p = p`, any nonzero real eigenvector `u` of `DF p` with nonzero
eigenvalue `μ` yields a convergent directional Lyapunov exponent equal to `Real.log |μ|`. -/
theorem hasLyapunovExponentAlong_of_real_eigenvector
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {p u : EuclideanSpace ℝ (Fin 2)}
    {μ : ℝ} (hF : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF x)) x) (hp : F p = p)
    (hu : u ≠ 0) (hμ : μ ≠ 0) (heig : DF p *ᵥ u.ofLp = μ • u.ofLp) :
    HasLyapunovExponentAlong F p u (Real.log |μ|) := by
  have hT : Matrix.toEuclideanCLM (𝕜 := ℝ) (DF p) u = μ • u :=
    WithLp.ofLp_injective 2 (by simpa [Matrix.ofLp_toEuclideanCLM] using heig)
  have hpow (n : ℕ) : fderiv ℝ (F^[n]) p u = (μ ^ n) • u := by
    rw [fderiv_iterate_eq_tangentMatrixCocycle hF n p, tangentMatrixCocycle_fixedPt DF hp n,
      map_pow]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]; change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (DF p)) ^ n)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF p) u) = _; rw [hT, map_smul, ih, smul_smul, ← pow_succ']
  rw [hasLyapunovExponentAlong_iff]
  refine ⟨Eventually.of_forall fun n ↦ hpow n ▸ smul_ne_zero (pow_ne_zero n hμ) hu, ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ Real.log |μ| + Real.log ‖u‖ / (n : ℝ)) atTop
      (𝓝 (Real.log |μ|)) := by
    simpa using (tendsto_const_nhds (x := Real.log |μ|)).add
      ((tendsto_const_nhds (x := Real.log ‖u‖)).div_atTop tendsto_natCast_atTop_atTop)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnorm : ‖fderiv ℝ (F^[n]) p u‖ = |μ| ^ n * ‖u‖ := by
    rw [hpow n, norm_smul, Real.norm_eq_abs, abs_pow]
  rw [hnorm, Real.log_mul (pow_ne_zero n (abs_ne_zero.mpr hμ)) (norm_ne_zero_iff.mpr hu),
    Real.log_pow, add_div, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']

private lemma exists_nat_range_bound (k : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∃ A : ℝ, 0 < A ∧ ∀ j < k, g j ≤ A :=
  ⟨1 + ∑ j ∈ Finset.range k, g j,
    by linarith [Finset.sum_nonneg (s := Finset.range k) fun i _ ↦ hg i],
    fun _ hj ↦ by linarith [Finset.single_le_sum (fun i _ ↦ hg i) (Finset.mem_range.mpr hj)]⟩

private lemma opNorm_cocycle_mul_le_pow
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) {K : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (y : EuclideanSpace ℝ (Fin 2))
    (hstep : ∀ s : ℕ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF K (F^[s * K] y))‖ ≤ q) :
    ∀ s : ℕ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF (s * K) y)‖ ≤ q ^ s
  | 0 => by simp
  | s + 1 => by
    rw [Nat.succ_mul, add_comm, tangentMatrixCocycle_add, map_mul, pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hstep s) (opNorm_cocycle_mul_le_pow F DF hq y hstep s) (norm_nonneg _) hq)

private lemma limsup_guardedOpNormRate_le_of_eventually_pow_le
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {C r : ℝ} {N : ℕ} (hC : 0 < C) (hr0 : 0 < r) (hr1 : r < 1)
    (hbound : ∀ n ≥ N, ‖fderiv ℝ (F^[n]) x₀‖ ≤ C * r ^ n) :
    largestLyapunovExponent F x₀ ≤ (Real.log r : EReal) ∧ largestLyapunovExponent F x₀ < 0 := by
  let g : ℕ → EReal := fun n ↦ ((Real.log C / (n : ℝ) + Real.log r : ℝ) : EReal)
  have hev : ∀ᶠ n : ℕ in atTop, guardedOpNormRate (fderiv ℝ (F^[n]) x₀) n ≤ g n := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    let T := fderiv ℝ (F^[n]) x₀
    by_cases hT : T = 0
    · simp [T, hT]
    · rw [guardedOpNormRate_of_ne_zero hT]; dsimp [g]; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
      have hlog : Real.log ‖T‖ ≤ Real.log C + (n : ℝ) * Real.log r :=
        (Real.log_le_log (norm_pos_iff.mpr hT) (hbound n ((le_max_left N 1).trans hn))).trans_eq
          (by rw [Real.log_mul hC.ne' (pow_ne_zero n hr0.ne'), Real.log_pow])
      exact (div_le_div_of_nonneg_right hlog hn_pos.le).trans_eq
        (by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne'])
  have hrlim : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ) + Real.log r) atTop (𝓝 (Real.log r)) := by
    simpa using ((tendsto_const_nhds (x := Real.log C)).div_atTop
      tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := Real.log r))
  have hle : largestLyapunovExponent F x₀ ≤ (Real.log r : EReal) := by
    rw [largestLyapunovExponent_def, ← (by simpa [g] using EReal.tendsto_coe.mpr hrlim :
      Tendsto g atTop (𝓝 (Real.log r : EReal))).limsup_eq]
    exact limsup_le_limsup hev
  exact ⟨hle, hle.trans_lt (EReal.coe_lt_coe_iff.mpr (Real.log_neg hr0 hr1))⟩

/-- If `p` is a periodic point of period `m > 0` whose `m`-step tangent cocycle has spectral
radius strictly less than `1`, then `largestLyapunovExponent F x₀ ≤ Real.log r < 0` uniformly on
an open neighborhood `Metric.ball p δ`. -/
theorem largestLyapunovExponent_lt_zero_of_periodic_basin
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {m : ℕ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF x)) x) (hDF : Continuous DF)
    (hm : 0 < m) (hp : F^[m] p = p)
    (hspec : matrixMaxEigModulus (tangentMatrixCocycle F DF m p) < 1) :
    ∃ δ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x₀ ∈ Metric.ball p δ,
      largestLyapunovExponent F x₀ ≤ (Real.log r : EReal) ∧
        largestLyapunovExponent F x₀ < 0 := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  obtain ⟨δ, hδ, hconv⟩ := (isDiscreteExpStable_of_matrixMaxEigModulus_lt_one hp
    (hasFDerivAt_iterate_eq_tangentMatrixCocycle hF m p) hspec).tendsto_iterate
  obtain ⟨k, hk_pos, _⟩ := exists_pow_opNorm_lt_half_of_matrixMaxEigModulus_lt_one hspec
  let K : ℕ := k * m
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.mul_pos hk_pos hm)
  have hK_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF K p)‖ < 3 / 4 := by
    rw [show K = k * m from rfl, tangentMatrixCocycle_periodicPt_mul DF hp k, map_pow]; linarith
  obtain ⟨ε₀, hε₀, hball_ε₀⟩ := Metric.mem_nhds_iff.mp ((continuous_norm.comp
    (Matrix.continuous_toEuclideanCLM.comp (continuous_tangentMatrixCocycle hF_cont
      hDF K))).continuousAt.tendsto.eventually (gt_mem_nhds hK_norm))
  let r : ℝ := (3 / 4 : ℝ) ^ ((K : ℝ)⁻¹)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hK_real)
  have hrK : r ^ K = 3 / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hK_real.ne',
      Real.rpow_one]
  refine ⟨δ, hδ, r, hr0, hr1, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_conv : Tendsto (fun q : ℕ ↦ F^[q * m] x₀) atTop (𝓝 p) := by
    simpa only [← Function.iterate_mul, mul_comm] using hconv x₀ hx₀
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (hx₀_conv.eventually (Metric.ball_mem_nhds p hε₀))
  have hrem_bdd (rem : ℕ) : ∃ B : ℝ, ∀ t : ℕ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF rem (F^[t * m] x₀))‖ ≤ B :=
    ((continuous_norm.comp (Matrix.continuous_toEuclideanCLM.comp
      (continuous_tangentMatrixCocycle hF_cont hDF rem))).continuousAt.tendsto.comp
        hx₀_conv).bddAbove_range.imp fun B hB t ↦ hB ⟨t, rfl⟩
  choose B_fn hB_fn using hrem_bdd
  obtain ⟨B, hB_pos, hB_le⟩ := exists_nat_range_bound m (fun rem ↦ max (B_fn rem) 0)
    fun _ ↦ le_max_right _ _
  obtain ⟨A, hA_pos, hA_le⟩ := exists_nat_range_bound k (fun j ↦
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF ((Q₀ + j) * m) x₀)‖)
    fun _ ↦ norm_nonneg _
  let E : ℕ := (Q₀ + k) * m + m
  refine limsup_guardedOpNormRate_le_of_eventually_pow_le (N := Q₀ * m)
    (div_pos (mul_pos hB_pos hA_pos) (pow_pos hr0 E)) hr0 hr1 fun n hn ↦ ?_
  rw [fderiv_iterate_eq_tangentMatrixCocycle hF n x₀]
  let t : ℕ := n / m; let rem : ℕ := n % m
  have hrem : rem < m := Nat.mod_lt n hm
  have hnt : n = rem + t * m := by dsimp [t, rem]; linarith [Nat.div_add_mod n m]
  have htQ : Q₀ ≤ t := (Nat.le_div_iff_mul_le hm).mpr hn
  let s : ℕ := (t - Q₀) / k; let j : ℕ := (t - Q₀) % k
  have hj : j < k := Nat.mod_lt (t - Q₀) hk_pos
  have hts : t = s * k + (Q₀ + j) := by
    dsimp [s, j]; have hdiv := Nat.div_add_mod (t - Q₀) k
    rw [mul_comm k ((t - Q₀) / k)] at hdiv; omega
  have htm : t * m = s * K + (Q₀ + j) * m := by
    rw [hts, add_mul, show s * k * m = s * K from by dsimp [K]; ring]
  have hs_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (tangentMatrixCocycle F DF (s * K) (F^[(Q₀ + j) * m] x₀))‖ ≤ r ^ (s * K) := by
    have hpow := opNorm_cocycle_mul_le_pow F DF (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (F^[(Q₀ + j) * m] x₀) (fun u ↦ by
        rw [← Function.iterate_add_apply,
          show u * K + (Q₀ + j) * m = (u * k + Q₀ + j) * m from by dsimp [K]; ring]
        exact (hball_ε₀ (hQ₀ (u * k + Q₀ + j) (by omega))).le) s
    rwa [← hrK, ← pow_mul, mul_comm K s] at hpow
  have hsplit : tangentMatrixCocycle F DF n x₀ = tangentMatrixCocycle F DF rem (F^[t * m] x₀) *
      (tangentMatrixCocycle F DF (s * K) (F^[(Q₀ + j) * m] x₀) *
        tangentMatrixCocycle F DF ((Q₀ + j) * m) x₀) := by
    rw [hnt, tangentMatrixCocycle_add, htm, tangentMatrixCocycle_add]
  have hr_pow : r ^ (s * K) ≤ r ^ n / r ^ E := by
    have hm_le : (Q₀ + j) * m ≤ (Q₀ + k) * m := Nat.mul_le_mul_right m (by omega)
    rw [le_div_iff₀ (pow_pos hr0 E), ← pow_add]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  rw [hsplit, map_mul, map_mul]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF rem (F^[t * m] x₀)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF (s * K)
              (F^[(Q₀ + j) * m] x₀)) *
            Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF ((Q₀ + j) * m) x₀))‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF rem (F^[t * m] x₀))‖ *
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF (s * K)
              (F^[(Q₀ + j) * m] x₀))‖ *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentMatrixCocycle F DF ((Q₀ + j) * m) x₀)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ B * (r ^ (s * K) * A) := mul_le_mul ((hB_fn rem t).trans ((le_max_left _ _).trans
        (hB_le rem hrem))) (mul_le_mul hs_norm (hA_le j hj) (norm_nonneg _)
        (pow_nonneg hr0.le _)) (by positivity) hB_pos.le
    _ ≤ B * ((r ^ n / r ^ E) * A) := by gcongr
    _ = (B * A / r ^ E) * r ^ n := by ring

/-- If `F p = p` and `matrixMaxEigModulus (DF p) < 1`, then `largestLyapunovExponent F x₀ ≤
Real.log r < 0` uniformly on an open neighborhood `Metric.ball p δ`. -/
theorem largestLyapunovExponent_lt_zero_of_expStable_basin
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (DF x)) x) (hDF : Continuous DF)
    (hp : F p = p) (hspec : matrixMaxEigModulus (DF p) < 1) :
    ∃ δ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x₀ ∈ Metric.ball p δ,
      largestLyapunovExponent F x₀ ≤ (Real.log r : EReal) ∧
        largestLyapunovExponent F x₀ < 0 :=
  largestLyapunovExponent_lt_zero_of_periodic_basin hF hDF one_pos (by simpa using hp)
    (by rw [tangentMatrixCocycle_fixedPt DF hp 1, pow_one]; exact hspec)

private lemma matrixMaxEigModulus_lt_one_of_isDiscreteExpStable
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hF : HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) M) p) (hstab : IsDiscreteExpStable F p) :
    matrixMaxEigModulus M < 1 := by
  rcases hstab with ⟨hp, δ, hδ, C, hC, r, hr0, hr1, hbound⟩
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hF_pow (n : ℕ) : HasFDerivAt (F^[n]) (T ^ n) p := by
    induction n with
    | zero => rw [pow_zero]; exact hasFDerivAt_id p
    | succ n ih =>
      rw [Function.iterate_succ', pow_succ']
      exact ((Function.IsFixedPt.iterate hp n).eq.symm ▸ hF).comp p ih
  have hT_pow (n : ℕ) : ‖T ^ n‖ ≤ C * r ^ n := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ', hδ', hball'⟩ :=
        Metric.mem_nhds_iff.mp ((hF_pow n).isLittleO.bound (div_pos hε hv_pos))
      let t : ℝ := min (δ / 2) (δ' / 2) / ‖v‖
      have ht_pos : 0 < t := div_pos (lt_min (half_pos hδ) (half_pos hδ')) hv_pos
      let y : EuclideanSpace ℝ (Fin 2) := p + t • v
      have hy_sub : ‖y - p‖ = t * ‖v‖ := by simp [y, norm_smul, abs_of_pos ht_pos]
      have hyp : ‖y - p‖ = min (δ / 2) (δ' / 2) := by
        rw [hy_sub]; dsimp [t]; exact div_mul_cancel₀ _ hv_pos.ne'
      have hy_δ : y ∈ Metric.ball p δ := Metric.mem_ball.mpr
        (by rw [dist_eq_norm, hyp]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
      have hy_δ' : y ∈ Metric.ball p δ' := Metric.mem_ball.mpr
        (by rw [dist_eq_norm, hyp]; exact (min_le_right _ _).trans_lt (half_lt_self hδ'))
      have hp_n : F^[n] p = p := (Function.IsFixedPt.iterate hp n).eq
      have h1 : ‖(T ^ n) (y - p)‖ = t * ‖(T ^ n) v‖ := by
        simp [y, map_smul, norm_smul, abs_of_pos ht_pos]
      have h2 := hbound y hy_δ n
      have h3 : ‖F^[n] y - F^[n] p - (T ^ n) (y - p)‖ ≤ (ε / ‖v‖) * ‖y - p‖ := hball' hy_δ'
      rw [hy_sub] at h2 h3
      have h4 : ‖(T ^ n) (y - p)‖ ≤ ‖F^[n] y - p‖ + ‖F^[n] y - F^[n] p - (T ^ n) (y - p)‖ := by
        rw [hp_n]
        simpa [sub_sub_cancel] using norm_sub_le (F^[n] y - p) (F^[n] y - p - (T ^ n) (y - p))
      have hdiv : ‖(T ^ n) v‖ ≤ (C * r ^ n + ε / ‖v‖) * ‖v‖ :=
        le_of_mul_le_mul_left (by linarith : t * ‖(T ^ n) v‖ ≤ t * ((C * r ^ n + ε / ‖v‖) * ‖v‖))
          ht_pos
      simpa [add_mul, div_mul_cancel₀ _ hv_pos.ne'] using hdiv
  by_cases hM : matrixMaxEigModulus M = 0
  · linarith
  · have hM_pos : 0 < matrixMaxEigModulus M :=
      lt_of_le_of_ne (matrixMaxEigModulus_nonneg M) (Ne.symm hM)
    have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le hr0 with rfl | hrp
      · have hT1 := hT_pow 1; simp only [pow_one, mul_zero, norm_le_zero_iff] at hT1
        exact False.elim (pow_toEuclideanCLM_ne_zero_of_matrixMaxEigModulus_pos hM_pos 1
          (by rw [pow_one]; exact hT1))
      · exact hrp
    have hrhs : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ) + Real.log r) atTop (𝓝 (Real.log r)) :=
      by simpa using ((tendsto_const_nhds (x := Real.log C)).div_atTop
        tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := Real.log r))
    have hlog_le : Real.log (matrixMaxEigModulus M) ≤ Real.log r := by
      refine le_of_tendsto_of_tendsto (tendsto_log_opNorm_pow_div hM_pos) hrhs ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog : Real.log ‖T ^ n‖ ≤ Real.log C + (n : ℝ) * Real.log r :=
        (Real.log_le_log (norm_pos_iff.mpr
          (pow_toEuclideanCLM_ne_zero_of_matrixMaxEigModulus_pos hM_pos n))
          (hT_pow n)).trans_eq
          (by rw [Real.log_mul (by linarith) (pow_ne_zero n hr_pos.ne'), Real.log_pow])
      exact (div_le_div_of_nonneg_right hlog hn_pos.le).trans_eq
        (by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne'])
    exact ((Real.log_le_log_iff hM_pos hr_pos).mp hlog_le).trans_lt hr1

end AnalyticalTheorems

/-! ### 4. Chaos Predicates and Filtered Hénon Regimes -/

section ChaosAndExamples

/-- An orbit `n ↦ F^[n] x₀` is bounded if `Set.range (fun n ↦ ‖F^[n] x₀‖)` is bounded above. -/
def IsBoundedOrbit {E : Type*} [Norm E] (F : E → E) (x₀ : E) : Prop :=
  BddAbove (Set.range (fun n : ℕ ↦ ‖F^[n] x₀‖))
/-- Definitional unfolding of `IsBoundedOrbit`. -/
lemma IsBoundedOrbit_def {E : Type*} [Norm E] (F : E → E) (x₀ : E) :
    IsBoundedOrbit F x₀ = BddAbove (Set.range (fun n : ℕ ↦ ‖F^[n] x₀‖)) := rfl
@[simp, grind =] lemma isBoundedOrbit_iff {E : Type*} [Norm E] (F : E → E) (x₀ : E) :
    IsBoundedOrbit F x₀ ↔ BddAbove (Set.range (fun n : ℕ ↦ ‖F^[n] x₀‖)) := Iff.rfl

/-- An orbit `n ↦ F^[n] x₀` is aperiodic if `F^[k + m] x₀ ≠ F^[k] x₀` for all `k` and `m > 0`. -/
def IsAperiodicOrbit {E : Type*} (F : E → E) (x₀ : E) : Prop :=
  ∀ k m : ℕ, 0 < m → F^[k + m] x₀ ≠ F^[k] x₀
/-- Definitional unfolding of `IsAperiodicOrbit`. -/
lemma IsAperiodicOrbit_def {E : Type*} (F : E → E) (x₀ : E) :
    IsAperiodicOrbit F x₀ = (∀ k m : ℕ, 0 < m → F^[k + m] x₀ ≠ F^[k] x₀) := rfl
@[simp, grind =] lemma isAperiodicOrbit_iff {E : Type*} (F : E → E) (x₀ : E) :
    IsAperiodicOrbit F x₀ ↔ ∀ k m : ℕ, 0 < m → F^[k + m] x₀ ≠ F^[k] x₀ := Iff.rfl

/-- Sensitive dependence on initial conditions (SDIC, `line 67`) of `F` on `S`. -/
def HasSensitiveDependenceOn {E : Type*} [Dist E] (F : E → E) (S : Set E) : Prop :=
  ∃ δ > 0, ∀ x ∈ S, ∀ ε > 0, ∃ y ∈ S, dist x y < ε ∧ ∃ n : ℕ, δ ≤ dist (F^[n] x) (F^[n] y)
/-- Definitional unfolding of `HasSensitiveDependenceOn`. -/
lemma HasSensitiveDependenceOn_def {E : Type*} [Dist E] (F : E → E) (S : Set E) :
    HasSensitiveDependenceOn F S = (∃ δ > 0, ∀ x ∈ S, ∀ ε > 0,
      ∃ y ∈ S, dist x y < ε ∧ ∃ n : ℕ, δ ≤ dist (F^[n] x) (F^[n] y)) := rfl
@[simp, grind =] lemma hasSensitiveDependenceOn_iff {E : Type*} [Dist E] (F : E → E) (S : Set E) :
    HasSensitiveDependenceOn F S ↔ ∃ δ > 0, ∀ x ∈ S, ∀ ε > 0,
      ∃ y ∈ S, dist x y < ε ∧ ∃ n : ℕ, δ ≤ dist (F^[n] x) (F^[n] y) := Iff.rfl

/-- Chaotic trajectory predicate (`line 67`, `line 192`): bounded, aperiodic, with strictly
positive largest Lyapunov exponent. -/
def IsChaoticTrajectory (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsBoundedOrbit F x₀ ∧ IsAperiodicOrbit F x₀ ∧ (0 : EReal) < largestLyapunovExponent F x₀
/-- Definitional unfolding of `IsChaoticTrajectory`. -/
lemma IsChaoticTrajectory_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) : IsChaoticTrajectory F x₀ = (IsBoundedOrbit F x₀ ∧
      IsAperiodicOrbit F x₀ ∧ (0 : EReal) < largestLyapunovExponent F x₀) := rfl
@[simp, grind =] lemma isChaoticTrajectory_iff
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsChaoticTrajectory F x₀ ↔ IsBoundedOrbit F x₀ ∧ IsAperiodicOrbit F x₀ ∧
      (0 : EReal) < largestLyapunovExponent F x₀ := Iff.rfl

/-- A strictly negative largest Lyapunov exponent rules out a chaotic trajectory. -/
theorem not_isChaoticTrajectory_of_largestLyapunovExponent_lt_zero
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (h : largestLyapunovExponent F x₀ < 0) : ¬ IsChaoticTrajectory F x₀ :=
  fun ⟨_, _, hpos⟩ ↦ h.not_gt hpos

/-- Any periodic point of positive period fails `IsAperiodicOrbit`. -/
theorem not_isAperiodicOrbit_of_isPeriodicPt {E : Type*} {F : E → E} {x₀ : E} {m : ℕ}
    (hm : 0 < m) (hp : Function.IsPeriodicPt F m x₀) : ¬ IsAperiodicOrbit F x₀ :=
  fun ha ↦ ha 0 m hm (by simpa using hp.eq)

/-- Inside `inP2StabilityRegion α β c₀ c₁` (Fig. 1(a), Fig. 2 blue region), an open ball around
`fixedPoint2` has uniformly negative `largestLyapunovExponent`. -/
theorem largestLyapunovExponent_neg_in_P2_basin {α β c₀ c₁ : ℝ}
    (h : inP2StabilityRegion α β c₀ c₁) :
    ∃ δ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x₀ ∈ Metric.ball (fixedPoint2 α β c₀ c₁) δ,
      largestLyapunovExponent (filteredHenonMap α β c₀ c₁) x₀ ≤ (Real.log r : EReal) ∧
        largestLyapunovExponent (filteredHenonMap α β c₀ c₁) x₀ < 0 := by
  obtain ⟨hc, hd, hmax⟩ := (inP2StabilityRegion_iff α β c₀ c₁).mp h
  have hfp := Function.mem_fixedPoints_iff.mp (fixedPoint2_mem_fixedPoints hc hd.le)
  have hspec :
      matrixMaxEigModulus (filteredHenonJacobian β c₀ c₁ (fixedPoint2 α β c₀ c₁)) < 1 := by
    rwa [fixedPoint2_def, ← maxEigModulus_eq_matrixMaxEigModulus]
  exact largestLyapunovExponent_lt_zero_of_expStable_basin (hasFDerivAt_filteredHenonMap α β c₀ c₁)
    (continuous_filteredHenonJacobian β c₀ c₁) hfp hspec

/-- Fig. 1(b) witness at `(1 / 2, 1 / 2)`: an open ball around `fixedPoint2` has uniformly
negative `largestLyapunovExponent`. -/
theorem largestLyapunovExponent_neg_P2_half_half :
    ∃ δ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ x₀ ∈ Metric.ball (fixedPoint2 paperAlpha paperBeta (1 / 2) (1 / 2)) δ,
        largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta (1 / 2) (1 / 2)) x₀ ≤
            (Real.log r : EReal) ∧
          largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta (1 / 2) (1 / 2)) x₀ < 0 :=
  largestLyapunovExponent_neg_in_P2_basin inP2StabilityRegion_half_half

/-- Along the bisector `c₀ + c₁ = 0` (Fig. 2), at `planeDiag 2` the largest Lyapunov exponent
converges to `Real.log (Real.sqrt (3 / 10)) < 0`, and an open ball around `planeDiag 2` has
uniformly negative `largestLyapunovExponent`. -/
theorem hasLargestLyapunovExponent_degFixedPoint_bisector {c₀ c₁ : ℝ} (hc : c₀ + c₁ = 0) :
    HasLargestLyapunovExponent (filteredHenonMap paperAlpha paperBeta c₀ c₁) (planeDiag 2)
        (Real.log (Real.sqrt (3 / 10))) ∧
      Real.log (Real.sqrt (3 / 10)) < 0 ∧
      ∃ δ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x₀ ∈ Metric.ball (planeDiag 2) δ,
        largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta c₀ c₁) x₀ ≤
            (Real.log r : EReal) ∧
          largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta c₀ c₁) x₀ < 0 := by
  have hfp : filteredHenonMap paperAlpha paperBeta c₀ c₁ (planeDiag 2) = planeDiag 2 :=
    Function.mem_fixedPoints_iff.mp (by
      rw [(fixedPoints_filteredHenonMap_paper_eq_singleton_iff c₀ c₁).mpr hc]
      exact Set.mem_singleton _)
  have hmod : matrixMaxEigModulus (filteredHenonJacobian paperBeta c₀ c₁ (planeDiag 2)) =
      Real.sqrt (3 / 10) := by
    rw [← maxEigModulus_eq_matrixMaxEigModulus, maxEigModulus_sum_eq_zero hc, paperBeta_def]
    norm_num
  have hpos : 0 < Real.sqrt (3 / 10) := Real.sqrt_pos.mpr (by norm_num)
  have hlt1 : Real.sqrt (3 / 10) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
  exact ⟨hmod ▸ hasLargestLyapunovExponent_fixedPt
      (hasFDerivAt_filteredHenonMap paperAlpha paperBeta c₀ c₁) hfp (hmod ▸ hpos),
    Real.log_neg hpos hlt1, largestLyapunovExponent_lt_zero_of_expStable_basin
      (hasFDerivAt_filteredHenonMap paperAlpha paperBeta c₀ c₁)
      (continuous_filteredHenonJacobian paperBeta c₀ c₁) hfp (hmod ▸ hlt1)⟩

/-- Classical Hénon map (`(1, 0)`, Fig. 1(c)) at `fixedPoint2`: the largest Lyapunov exponent is
strictly positive. -/
theorem largestLyapunovExponent_pos_fixedPoint2_one_zero :
    (0 : EReal) < largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta 1 0)
      (fixedPoint2 paperAlpha paperBeta 1 0) := by
  have hspec : 1 < matrixMaxEigModulus
      (filteredHenonJacobian paperBeta 1 0 (fixedPoint2 paperAlpha paperBeta 1 0)) := by
    rw [fixedPoint2_def, ← maxEigModulus_eq_matrixMaxEigModulus]
    exact one_lt_maxEigModulus_fixedPoint2_one_zero
  exact largestLyapunovExponent_pos_of_one_lt_matrixMaxEigModulus
    (hasFDerivAt_filteredHenonMap paperAlpha paperBeta 1 0)
    (Function.mem_fixedPoints_iff.mp (fixedPoint2_mem_fixedPoints (α := paperAlpha)
      (β := paperBeta) (by norm_num) (fixedPointDisc_paper_pos 1 0).le)) hspec

/-- For every `(c₀, c₁)` with `c₀ + c₁ ≠ 0`, `fixedPoint1` has strictly positive largest Lyapunov
exponent. -/
theorem largestLyapunovExponent_pos_fixedPoint1 {c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0) :
    (0 : EReal) < largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta c₀ c₁)
      (fixedPoint1 paperAlpha paperBeta c₀ c₁) := by
  have hspec : 1 < matrixMaxEigModulus
      (filteredHenonJacobian paperBeta c₀ c₁ (fixedPoint1 paperAlpha paperBeta c₀ c₁)) := by
    rw [fixedPoint1_def, ← maxEigModulus_eq_matrixMaxEigModulus]
    exact one_lt_maxEigModulus_fixedPoint1 hc (fixedPointDisc_paper_pos c₀ c₁)
  exact largestLyapunovExponent_pos_of_one_lt_matrixMaxEigModulus
    (hasFDerivAt_filteredHenonMap paperAlpha paperBeta c₀ c₁)
    (Function.mem_fixedPoints_iff.mp
      (fixedPoint1_mem_fixedPoints hc (fixedPointDisc_paper_pos c₀ c₁).le)) hspec

/-- Fig. 3(b) period-2 basin at `(7 / 10, 1 / 5)`: an open neighborhood of `periodTwoPoint0702`
has uniformly negative `largestLyapunovExponent`. -/
theorem largestLyapunovExponent_neg_periodTwo_07_02 :
    ∃ δ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x₀ ∈ Metric.ball periodTwoPoint0702 δ,
      largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5)) x₀ ≤
          (Real.log r : EReal) ∧
        largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5))
          x₀ < 0 := by
  have hper : (filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5))^[2] periodTwoPoint0702 =
      periodTwoPoint0702 := by
    have hp := Function.isPeriodicPt_minimalPeriod
      (filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5)) periodTwoPoint0702
    rwa [minimalPeriod_periodTwoPoint0702] at hp
  have hspec : matrixMaxEigModulus (tangentMatrixCocycle
      (filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5))
      (filteredHenonJacobian paperBeta (7 / 10) (1 / 5)) 2 periodTwoPoint0702) < 1 := by
    rw [show tangentMatrixCocycle (filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5))
        (filteredHenonJacobian paperBeta (7 / 10) (1 / 5)) 2 periodTwoPoint0702 =
        periodTwoJacobian0702 by rw [periodTwoJacobian0702_def]; simp]
    exact matrixMaxEigModulus_periodTwoJacobian0702_lt_one
  exact largestLyapunovExponent_lt_zero_of_periodic_basin
    (hasFDerivAt_filteredHenonMap paperAlpha paperBeta (7 / 10) (1 / 5))
    (continuous_filteredHenonJacobian paperBeta (7 / 10) (1 / 5)) (by norm_num) hper hspec

private lemma largestLyapunovExponent_neg_periodThree_of_exists {c₁ : ℝ}
    {center : EuclideanSpace ℝ (Fin 2)}
    (hex : ∃ pstar ∈ Metric.closedBall center (1 / 10000),
      Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁) pstar = 3 ∧
      IsDiscreteExpStable ((filteredHenonMap paperAlpha paperBeta (1 / 2) c₁)^[3]) pstar) :
    ∃ pstar ∈ Metric.closedBall center (1 / 10000),
      Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁) pstar = 3 ∧
        ∃ δ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x₀ ∈ Metric.ball pstar δ,
          largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁) x₀ ≤
              (Real.log r : EReal) ∧
            largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁) x₀ < 0 := by
  obtain ⟨pstar, hmem, hmin, hstab⟩ := hex
  have hper : (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁)^[3] pstar = pstar := by
    have hp := Function.isPeriodicPt_minimalPeriod
      (filteredHenonMap paperAlpha paperBeta (1 / 2) c₁) pstar; rwa [hmin] at hp
  exact ⟨pstar, hmem, hmin, largestLyapunovExponent_lt_zero_of_periodic_basin
    (hasFDerivAt_filteredHenonMap paperAlpha paperBeta (1 / 2) c₁)
    (continuous_filteredHenonJacobian paperBeta (1 / 2) c₁) (by norm_num) hper
    (matrixMaxEigModulus_lt_one_of_isDiscreteExpStable (hasFDerivAt_iterate_eq_tangentMatrixCocycle
      (hasFDerivAt_filteredHenonMap paperAlpha paperBeta (1 / 2) c₁) 3 pstar) hstab)⟩

/-- Fig. 4(c) (`(1 / 2, 708 / 1000)`): the period-3 attractor admits an open ball with uniformly
negative `largestLyapunovExponent`. -/
theorem largestLyapunovExponent_neg_periodThree_05_0708 :
    ∃ pstar ∈ Metric.closedBall (planeVec (1667621 / 1000000) (-1053833 / 1000000)) (1 / 10000),
      Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta (1 / 2) (708 / 1000)) pstar =
          3 ∧
        ∃ δ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x₀ ∈ Metric.ball pstar δ,
          largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta (1 / 2) (708 / 1000)) x₀ ≤
              (Real.log r : EReal) ∧
            largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta (1 / 2) (708 / 1000))
              x₀ < 0 :=
  largestLyapunovExponent_neg_periodThree_of_exists exists_stable_periodThree_05_0708

/-- Fig. 4(b) (`(1 / 2, 707 / 1000)`): the coexisting period-3 attractor admits an open ball with
uniformly negative `largestLyapunovExponent`. -/
theorem largestLyapunovExponent_neg_periodThree_05_0707 :
    ∃ pstar ∈ Metric.closedBall (planeVec (1666639 / 1000000) (-1047667 / 1000000)) (1 / 10000),
      Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta (1 / 2) (707 / 1000)) pstar =
          3 ∧
        ∃ δ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x₀ ∈ Metric.ball pstar δ,
          largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta (1 / 2) (707 / 1000)) x₀ ≤
              (Real.log r : EReal) ∧
            largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta (1 / 2) (707 / 1000))
              x₀ < 0 :=
  largestLyapunovExponent_neg_periodThree_of_exists exists_stable_periodThree_05_0707

/-- Fig. 3(d) (`(0, 9 / 10)`): `fixedPoint2` has strictly positive largest Lyapunov exponent while
an open neighborhood of `periodFourPoint09` has uniformly negative `largestLyapunovExponent`. -/
theorem largestLyapunovExponent_neg_periodFour_0_09 :
    (0 : EReal) < largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta 0 (9 / 10))
        (fixedPoint2 paperAlpha paperBeta 0 (9 / 10)) ∧
      Function.minimalPeriod (filteredHenonMap paperAlpha paperBeta 0 (9 / 10))
          periodFourPoint09 = 4 ∧
      ∃ δ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x₀ ∈ Metric.ball periodFourPoint09 δ,
        largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta 0 (9 / 10)) x₀ ≤
            (Real.log r : EReal) ∧
          largestLyapunovExponent (filteredHenonMap paperAlpha paperBeta 0 (9 / 10)) x₀ < 0 := by
  obtain ⟨hspec_p2, _, _, _, _, _, hmin4, hfd4, _, _⟩ := erratum_line238_stable_periodFour_c0_zero
  have hpos_p2 := largestLyapunovExponent_pos_of_one_lt_matrixMaxEigModulus
    (hasFDerivAt_filteredHenonMap paperAlpha paperBeta 0 (9 / 10))
    (Function.mem_fixedPoints_iff.mp (fixedPoint2_mem_fixedPoints (α := paperAlpha)
      (β := paperBeta) (by norm_num) (fixedPointDisc_paper_pos 0 (9 / 10)).le)) hspec_p2
  have hper4 : (filteredHenonMap paperAlpha paperBeta 0 (9 / 10))^[4] periodFourPoint09 =
      periodFourPoint09 := by
    have hp := Function.isPeriodicPt_minimalPeriod
      (filteredHenonMap paperAlpha paperBeta 0 (9 / 10)) periodFourPoint09; rwa [hmin4] at hp
  have hcoc_eq : tangentMatrixCocycle (filteredHenonMap paperAlpha paperBeta 0 (9 / 10))
        (filteredHenonJacobian paperBeta 0 (9 / 10)) 4 periodFourPoint09 =
      (4 * (1 - ((9 / 10) ^ 2 * paperAlpha + paperBeta ^ 2 / 4 - paperBeta / 2))) • 1 :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)).injective
      ((hasFDerivAt_iterate_eq_tangentMatrixCocycle
        (hasFDerivAt_filteredHenonMap paperAlpha paperBeta 0 (9 / 10)) 4
        periodFourPoint09).unique hfd4)
  exact ⟨hpos_p2, hmin4, largestLyapunovExponent_lt_zero_of_periodic_basin
    (hasFDerivAt_filteredHenonMap paperAlpha paperBeta 0 (9 / 10))
    (continuous_filteredHenonJacobian paperBeta 0 (9 / 10)) (by norm_num) hper4
    (by rwa [hcoc_eq])⟩

private lemma no_real_eigenvector_of_trace_sq_sub_four_det_neg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 - 4 * M.det < 0) :
    ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → ∀ μ : ℝ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) M u ≠ μ • u := by
  intro u hu μ heq
  have hcoord (i : Fin 2) : M i 0 * u.ofLp 0 + M i 1 * u.ofLp 1 = μ * u.ofLp i := by
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) heq
    simpa [Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
  have h0 := hcoord 0; have h1 := hcoord 1
  have hchar0 : (μ ^ 2 - M.trace * μ + M.det) * u.ofLp 0 = 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    linear_combination -(μ - M 1 1) * h0 - M 0 1 * h1
  have hchar1 : (μ ^ 2 - M.trace * μ + M.det) * u.ofLp 1 = 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    linear_combination -M 1 0 * h0 - (μ - M 0 0) * h1
  have hquad : μ ^ 2 - M.trace * μ + M.det = 0 := by
    by_contra hne
    exact hu (by ext i; fin_cases i <;> simp [(mul_eq_zero.mp hchar0).resolve_left hne,
      (mul_eq_zero.mp hchar1).resolve_left hne])
  have hsq : (2 * μ - M.trace) ^ 2 = M.trace ^ 2 - 4 * M.det := by linear_combination 4 * hquad
  linarith [sq_nonneg (2 * μ - M.trace)]

/-- Fig. 1(b) `(1 / 2, 1 / 2)` at `P₂`: the Jacobian has no nonzero real eigenvectors
(`\eqref{eq::lyap}`). -/
theorem no_real_eigenvector_half_half_P2 :
    ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → ∀ μ : ℝ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (filteredHenonJacobian paperBeta (1 / 2) (1 / 2)
        (fixedPoint2 paperAlpha paperBeta (1 / 2) (1 / 2))) u ≠ μ • u := by
  set p := fixedPoint2Coord paperAlpha paperBeta (1 / 2) (1 / 2)
  have hp_gt : 4 / 5 < p := by
    dsimp [p]; rw [fixedPoint2Coord_def, fixedPointDisc_def, paperAlpha_def, paperBeta_def]
    have hsqrt := Real.lt_sqrt_of_sq_lt (by norm_num :
      (23 / 10 : ℝ) ^ 2 < (1 - 3 / 10) ^ 2 + 4 * (7 / 5) * (1 / 2 + 1 / 2) ^ 2); linarith
  have hp_sq : p ^ 2 + (7 / 10) * p - 7 / 5 = 0 := by
    have hq := sq_mul_fixedPoint2Coord_eq (α := paperAlpha) (β := paperBeta) (c₀ := 1 / 2)
      (c₁ := 1 / 2) (by norm_num) (fixedPointDisc_paper_pos (1 / 2) (1 / 2)).le
    change (1 / 2 + 1 / 2) ^ 2 * p ^ 2 + (1 - paperBeta) * p - paperAlpha = 0 at hq
    rw [paperAlpha_def, paperBeta_def] at hq; linarith
  have hdisc : (filteredHenonJacobian paperBeta (1 / 2) (1 / 2)
        (fixedPoint2 paperAlpha paperBeta (1 / 2) (1 / 2))).trace ^ 2 -
      4 * (filteredHenonJacobian paperBeta (1 / 2) (1 / 2)
        (fixedPoint2 paperAlpha paperBeta (1 / 2) (1 / 2))).det < 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, filteredHenonJacobian_zero_zero,
      filteredHenonJacobian_zero_one, filteredHenonJacobian_one_zero, filteredHenonJacobian_one_one,
      fixedPoint2_zero, fixedPoint2_one]
    change (-2 * (1 / 2) * (1 / 2 * p + 1 / 2 * p) + 0) ^ 2 - 4 * (-2 * (1 / 2) *
      (1 / 2 * p + 1 / 2 * p) * 0 - (-2 * (1 / 2) * (1 / 2 * p + 1 / 2 * p) + paperBeta) * 1) < 0
    rw [paperBeta_def]; linarith [hp_sq, hp_gt]
  exact no_real_eigenvector_of_trace_sq_sub_four_det_neg hdisc

end ChaosAndExamples

end Papers.arxiv_2211_16964
