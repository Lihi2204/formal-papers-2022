module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cipolla, S. Pozza, M. Redivo-Zaglia, N.
   Van Buggenhout, "A Lanczos-type procedure for tensors", arXiv:2206.03730 (v1),
   https://arxiv.org/abs/2206.03730. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2206_03730.StarAlgebra
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Time-Ordered Exponential, Equispaced ODE Discretization, and Analytical Examples

This file formalizes the time-ordered exponential solving `U'(t) = A(t) U(t)` with `U(a) = I_N`,
the commuting-generator integral-exponential formula, the equispaced lower-triangular 4-mode tensor
discretization, and the two closed-form analytical benchmarks of `arXiv:2206.03730v1`, under
standard Lean axioms, together with statement repairs and counterexamples for two displayed
sign/prefactor discrepancies.

## Main declarations

* `Papers.arxiv_2206_03730.timeOrderedExp`, `Papers.arxiv_2206_03730.hasDerivAt_timeOrderedExp`,
  `Papers.arxiv_2206_03730.eq_timeOrderedExp_of_hasDerivAt`,
  `Papers.arxiv_2206_03730.timeOrderedExp_const`,
  `Papers.arxiv_2206_03730.timeOrderedExp_eq_exp_intervalIntegral`,
  `Papers.arxiv_2206_03730.timeOrderedBilinearForm`: time-ordered exponential propagator via
  `TauCeti.dysonSeriesLeft`, ODE existence/uniqueness/invertibility, commuting integral-exponential
  formula, and sesquilinear form `wᴴ U(t) v`.
* `Papers.arxiv_2206_03730.meshStep`, `Papers.arxiv_2206_03730.equispacedMesh`,
  `Papers.arxiv_2206_03730.heavisideTheta`, `Papers.arxiv_2206_03730.discretizeMatrixODE`,
  `Papers.arxiv_2206_03730.exactSampledSolution`: equispaced grid, scaled lower-triangular
  Heaviside matrix `θ`, 4-mode ODE discretization tensor, and sampled exact solution vector `ŝ`.
* `Papers.arxiv_2206_03730.constExampleMatrix`,
  `Papers.arxiv_2206_03730.constExampleMatrix_timeOrderedExp_zero_zero`,
  `Papers.arxiv_2206_03730.constExample_discretization_sign_discrepancy`,
  `Papers.arxiv_2206_03730.masWeakHamiltonian`, `Papers.arxiv_2206_03730.schrodingerGenerator`,
  `Papers.arxiv_2206_03730.timeOrderedExp_masWeakHamiltonian`,
  `Papers.arxiv_2206_03730.masWeakHamiltonian_unscaled_formula_not_solution`: exact analytical
  propagators and discrepancy repairs for the constant `3 × 3` and diagonal MAS NMR benchmarks.

## Source correspondence

* Section 1 (`eq:ODE`, lines 121–126 in `arXiv:2206.03730v1`) & Section 5 (lines 527–543):
  `timeOrderedExp`, `hasDerivAt_timeOrderedExp`, `eq_timeOrderedExp_of_hasDerivAt`,
  `timeOrderedExp_eq_exp_intervalIntegral`, `timeOrderedBilinearForm`.
* Section 3.4 (`sec:num_prop`, `eq:mesh`, `eq:block_matrix_formulation`, lines 461–475) & Section 5
  (`eq:heavisideDiscr`, lines 547–568): `meshStep`, `equispacedMesh`, `heavisideTheta`,
  `discretizeMatrixODE`, `exactSampledSolution`.
* Section 5.2.1 (lines 643–666, 721–728) & Section 5.3.1 (lines 833–853): `constExampleMatrix`,
  `constExampleMatrix_timeOrderedExp_zero_zero`, `constExample_discretization_sign_discrepancy`,
  `masWeakHamiltonian`, `schrodingerGenerator`, `timeOrderedExp_masWeakHamiltonian`,
  `masWeakHamiltonian_unscaled_formula_not_solution`.

## Formalization Notes

* Section 5.2.1 (lines 659–663 of `arXiv:2206.03730v1`) displays `+θ` on `(1, 1), (3, 3)` and `-θ`
  off-diagonally for the constant `3 × 3` matrix `A` on line 646; under
  `eq:block_matrix_formulation` (lines 467–474), `A_{1,1} = A_{3,3} = -1` and `A_{k,l} = +1`
  (`k ≠ l`) give `-θ` on `(1, 1), (3, 3)` and `+θ` off-diagonally
  (`discretizeMatrixODE_constExampleMatrix`, `constExample_discretization_sign_discrepancy`), while
  the displayed signs correspond to `-A`.
* Section 5.3.1 (line 852 of `arXiv:2206.03730v1`) omits the outer `2π` factor from
  `A(t) = -i 2π H(t)` (lines 834, 850), solving `U'(t) = -i H(t) U(t)`
  (`hasDerivAt_masWeakDisplayedPropagator`) rather than `U'(t) = -i 2π H(t) U(t)`
  (`masWeakHamiltonian_unscaled_formula_not_solution`); the exact propagator is proved in
  `timeOrderedExp_masWeakHamiltonian`.
-/

public section

namespace Papers.arxiv_2206_03730

open scoped Matrix Matrix.Norms.Frobenius

/-! ### Time-Ordered Exponential and Non-Autonomous Matrix ODE -/

section TimeOrderedExp

attribute [-instance] instTopologicalSpaceMatrix in
private noncomputable def evalMatrixCLM {N : ℕ} (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by change ‖M i j‖ ≤ 1 * ‖M‖; simpa using Matrix.norm_apply_le_frobenius_norm M i j

private lemma single_eq_smul_one {N : ℕ} (i j : Fin N) (c : ℂ) :
    Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by ext a b; simp [Matrix.single]

attribute [-instance] instTopologicalSpaceMatrix in
private lemma continuous_sum_single_frobenius {N : ℕ} :
    Continuous fun f : Fin N → Fin N → ℂ ↦
      ∑ i : Fin N, ∑ j : Fin N, f i j • Matrix.single i j (1 : ℂ) := by fun_prop

private lemma frobenius_topologicalSpace_eq {N : ℕ} :
    (Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N)
      (α := ℂ)).toUniformSpace.toTopologicalSpace = instTopologicalSpaceMatrix := by
  let tF := (Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N)
    (α := ℂ)).toUniformSpace.toTopologicalSpace
  refine le_antisymm (continuous_id_iff_le.1 ?_) (continuous_id_iff_le.1 ?_)
  · exact (@continuous_matrixOf (Matrix (Fin N) (Fin N) ℂ) (Fin N) (Fin N) ℂ _ tF
      fun M i j ↦ M i j).2 (continuous_pi fun i ↦ continuous_pi fun j ↦
        (evalMatrixCLM i j).continuous)
  · have hid : (id : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) =
        (fun f : Fin N → Fin N → ℂ ↦
          ∑ i : Fin N, ∑ j : Fin N, f i j • Matrix.single i j (1 : ℂ)) ∘
        fun M i j ↦ M i j := by
      ext M a b
      simpa [Function.comp_apply, ← single_eq_smul_one] using
        congrArg (fun X ↦ X a b) (Matrix.matrix_eq_sum_single M)
    rw [hid]
    exact continuous_sum_single_frobenius.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j)

attribute [-instance] instTopologicalSpaceMatrix in
private def HasDerivAtFrob {N : ℕ} (f : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (f' : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : Prop := HasDerivAt f f' t

private lemma hasDerivAtFrob_iff {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {f' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ} :
    HasDerivAtFrob f f' t ↔ HasDerivAt f f' t := by
  unfold HasDerivAtFrob; convert Iff.rfl; exact frobenius_topologicalSpace_eq

attribute [-instance] instTopologicalSpaceMatrix in
private noncomputable def expFrob {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp M

private lemma expFrob_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    expFrob M = NormedSpace.exp M := by
  unfold expFrob; convert rfl; exact frobenius_topologicalSpace_eq

private lemma hasDerivAt_matrix_apply {N : ℕ} {F : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {F' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ} (hF : HasDerivAt F F' t) (i j : Fin N) :
    HasDerivAt (fun s ↦ F s i j) (F' i j) t :=
  (evalMatrixCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAtFrob_iff.2 hF)

/-- The time-ordered exponential `U(t)` solving the non-autonomous matrix initial-value problem
`U'(t) = A(t) U(t)` with `U(a) = I_N`, defined via the left Dyson series shifted to initial time
`a`. -/
noncomputable def timeOrderedExp {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (a t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  TauCeti.dysonSeriesLeft (fun s ↦ A (a + s)) (t - a)

theorem timeOrderedExp_def {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (a t : ℝ) :
    timeOrderedExp A a t = TauCeti.dysonSeriesLeft (fun s ↦ A (a + s)) (t - a) := by rfl

@[simp, grind =]
theorem timeOrderedExp_self {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (a : ℝ) :
    timeOrderedExp A a a = 1 := by simp [timeOrderedExp]

attribute [-instance] instTopologicalSpaceMatrix in
private lemma hasDerivAtFrob_timeOrderedExp {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hA : Continuous A) (a t : ℝ) :
    HasDerivAtFrob (timeOrderedExp A a) (A t * timeOrderedExp A a t) t := by
  unfold HasDerivAtFrob
  rw [funext (timeOrderedExp_def A a)]
  have hshift : Continuous fun s ↦ A (a + s) := hA.comp (continuous_const.add continuous_id)
  simpa [timeOrderedExp_def, add_sub_cancel] using
    (TauCeti.hasDerivAt_dysonSeriesLeft hshift (t - a)).comp_sub_const t a

/-- For a continuous matrix path `A`, `t ↦ timeOrderedExp A a t` solves `U'(t) = A(t) U(t)` at
every `t : ℝ`. -/
theorem hasDerivAt_timeOrderedExp {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A)
    (a t : ℝ) : HasDerivAt (timeOrderedExp A a) (A t * timeOrderedExp A a t) t := by
  rw [← frobenius_topologicalSpace_eq] at hA
  exact hasDerivAtFrob_iff.1 (hasDerivAtFrob_timeOrderedExp hA a t)

/-- Continuity of the time-ordered exponential `t ↦ timeOrderedExp A a t` for continuous `A`. -/
theorem continuous_timeOrderedExp {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A)
    (a : ℝ) : Continuous (timeOrderedExp A a) := by
  exact continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_timeOrderedExp hA a t).continuousAt

/-- Invertibility of `timeOrderedExp A a t` at every time `t` when `A` is continuous. -/
theorem isUnit_timeOrderedExp {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A)
    (a t : ℝ) : IsUnit (timeOrderedExp A a t) := by
  rw [← frobenius_topologicalSpace_eq] at hA
  exact TauCeti.isUnit_dysonSeriesLeft (hA.comp (continuous_const.add continuous_id)) (t - a)

attribute [-instance] instTopologicalSpaceMatrix in
private lemma eq_timeOrderedExp_of_hasDerivAtFrob {N : ℕ}
    {A : ℝ → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A)
    {U : ℝ → Matrix (Fin N) (Fin N) ℂ} {a : ℝ} (hUa : U a = 1)
    (hU : ∀ t, HasDerivAtFrob U (A t * U t) t) (t : ℝ) :
    U t = timeOrderedExp A a t := by
  have hshift : Continuous fun s ↦ A (a + s) := hA.comp (continuous_const.add continuous_id)
  have hf : ∀ s, HasDerivAt (fun r ↦ U (a + r)) (A (a + s) * U (a + s)) s := fun s ↦ by
    have hs : HasDerivAt U (A (s + a) * U (s + a)) (s + a) := hU (s + a)
    simpa [add_comm] using hs.comp_add_const s a
  simpa [timeOrderedExp, add_sub_cancel, hUa] using TauCeti.eq_dysonSeriesLeft_mul hshift hf (t - a)

/-- Uniqueness of the time-ordered exponential: any differentiable matrix path `U` satisfying
`U(a) = I_N` and `U'(t) = A(t) U(t)` for all `t` equals `timeOrderedExp A a`. -/
theorem eq_timeOrderedExp_of_hasDerivAt {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hA : Continuous A) {U : ℝ → Matrix (Fin N) (Fin N) ℂ} {a : ℝ} (hUa : U a = 1)
    (hU : ∀ t, HasDerivAt U (A t * U t) t) (t : ℝ) : U t = timeOrderedExp A a t := by
  rw [← frobenius_topologicalSpace_eq] at hA
  exact eq_timeOrderedExp_of_hasDerivAtFrob hA hUa (fun s ↦ hasDerivAtFrob_iff.2 (hU s)) t

/-- For a time-independent matrix `B`, the time-ordered exponential from `a` to `t` reduces to the
matrix exponential `exp((t - a) • B)`. -/
theorem timeOrderedExp_const {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (a t : ℝ) :
    timeOrderedExp (fun _ ↦ B) a t = NormedSpace.exp ((t - a) • B) := by
  rw [timeOrderedExp, TauCeti.dysonSeriesLeft_const, ← expFrob_eq]
  rfl

attribute [-instance] instTopologicalSpaceMatrix in
private lemma commute_intervalIntegral_right {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hA : Continuous A) (X : Matrix (Fin N) (Fin N) ℂ) (hX : ∀ τ, Commute X (A τ)) (a t : ℝ) :
    Commute X (∫ τ in a..t, A τ) := by
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ) X -
      (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).flip X
  have hL : L (∫ τ in a..t, A τ) = 0 := by
    rw [← L.intervalIntegral_comp_comm (hA.intervalIntegrable a t)]
    have hzero : ∀ τ, L (A τ) = 0 := fun τ ↦ sub_eq_zero.2 (hX τ).eq
    simp [hzero]
  exact sub_eq_zero.1 hL

attribute [-instance] instTopologicalSpaceMatrix in
private lemma timeOrderedExp_eq_exp_intervalIntegral_frobenius {N : ℕ}
    {A : ℝ → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A)
    (hcomm : ∀ τ₁ τ₂ : ℝ, Commute (A τ₁) (A τ₂)) (a t : ℝ) :
    timeOrderedExp A a t = expFrob (∫ τ in a..t, A τ) := by
  let B : ℝ → Matrix (Fin N) (Fin N) ℂ := fun r ↦ ∫ τ in a..r, A τ
  have hB_deriv : ∀ r, HasDerivAt B (A r) r := fun r ↦
    (hA.integral_hasStrictDerivAt a r).hasDerivAt
  have hAB : ∀ r, Commute (B r) (A r) := fun r ↦
    (commute_intervalIntegral_right hA (A r) (fun τ ↦ hcomm r τ) a r).symm
  have hF_deriv : ∀ r, HasDerivAtFrob (fun u ↦ NormedSpace.exp (B u))
      (A r * NormedSpace.exp (B r)) r := fun r ↦ by
    refine ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (B r)).comp_hasDerivAt r
      (hB_deriv r)).congr_deriv ?_
    rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ) (B r) (A r)]
    have hint : ∀ s : ℝ,
        NormedSpace.exp ((1 - s) • B r) * A r * NormedSpace.exp (s • B r) =
          A r * NormedSpace.exp (B r) := fun s ↦ by
      have hc₁ : Commute (NormedSpace.exp ((1 - s) • B r)) (A r) :=
        ((hAB r).smul_left (1 - s)).exp_left
      have hc₂ : Commute ((1 - s) • B r) (s • B r) :=
        ((Commute.refl (B r)).smul_left (1 - s)).smul_right s
      rw [hc₁.eq, mul_assoc, ← NormedSpace.exp_add_of_commute hc₂, ← add_smul, sub_add_cancel,
        one_smul]
    simp only [hint, intervalIntegral.integral_const, sub_zero, one_smul]
  have hF0 : NormedSpace.exp (B a) = 1 := by simp [B]
  exact (eq_timeOrderedExp_of_hasDerivAtFrob hA hF0 hF_deriv t).symm

/-- When a continuous matrix path `A` satisfies `Commute (A τ₁) (A τ₂)` for all `τ₁, τ₂ : ℝ`, its
time-ordered exponential equals `exp(∫ τ in a..t, A τ)`. -/
theorem timeOrderedExp_eq_exp_intervalIntegral {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hA : Continuous A) (hcomm : ∀ τ₁ τ₂ : ℝ, Commute (A τ₁) (A τ₂)) (a t : ℝ) :
    timeOrderedExp A a t = NormedSpace.exp (∫ τ in a..t, A τ) := by
  rw [← frobenius_topologicalSpace_eq] at hA
  rw [timeOrderedExp_eq_exp_intervalIntegral_frobenius hA hcomm a t, expFrob_eq]

attribute [-instance] instTopologicalSpaceMatrix in
private lemma dysonTerm_congr_Icc {N : ℕ}
    {p₁ p₂ : ℝ → (Matrix (Fin N) (Fin N) ℂ)ᵐᵒᵖ} {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ s ∈ Set.Icc 0 r, p₁ s = p₂ s) :
    ∀ n : ℕ, ∀ s ∈ Set.Icc 0 r, TauCeti.dysonTerm p₁ n s = TauCeti.dysonTerm p₂ n s
  | 0, s, _ => by simp
  | n + 1, s, hs => by
    rw [TauCeti.dysonTerm_succ, TauCeti.dysonTerm_succ]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hu
    have hu' : u ∈ Set.Icc 0 r := ⟨hu.1, hu.2.trans hs.2⟩
    rw [dysonTerm_congr_Icc hr hp n u hu', hp u hu']

attribute [-instance] instTopologicalSpaceMatrix in
private lemma timeOrderedExp_congr_Icc_frobenius {N : ℕ}
    {A₁ A₂ : ℝ → Matrix (Fin N) (Fin N) ℂ} (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    {a b t : ℝ} (ht : t ∈ Set.Icc a b) (heq_on : ∀ τ ∈ Set.Icc a b, A₁ τ = A₂ τ) :
    timeOrderedExp A₁ a t = timeOrderedExp A₂ a t := by
  apply MulOpposite.op_injective
  rw [timeOrderedExp_def, timeOrderedExp_def, TauCeti.op_dysonSeriesLeft,
    TauCeti.op_dysonSeriesLeft]
  let p₁ : ℝ → (Matrix (Fin N) (Fin N) ℂ)ᵐᵒᵖ := fun s ↦ MulOpposite.op (A₁ (a + s))
  let p₂ : ℝ → (Matrix (Fin N) (Fin N) ℂ)ᵐᵒᵖ := fun s ↦ MulOpposite.op (A₂ (a + s))
  have hp₁ : Continuous p₁ :=
    MulOpposite.continuous_op.comp (hA₁.comp (continuous_const.add continuous_id))
  have hp₂ : Continuous p₂ :=
    MulOpposite.continuous_op.comp (hA₂.comp (continuous_const.add continuous_id))
  have hterm : ∀ n, TauCeti.dysonTerm p₁ n (t - a) = TauCeti.dysonTerm p₂ n (t - a) := fun n ↦ by
    refine dysonTerm_congr_Icc (sub_nonneg.2 ht.1) (fun s hs ↦ ?_) n (t - a)
      ⟨sub_nonneg.2 ht.1, le_rfl⟩
    simp only [p₁, p₂]
    rw [heq_on (a + s) ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩]
  exact (TauCeti.hasSum_dysonSeries hp₁ (t - a)).unique
    (by simpa only [← hterm] using TauCeti.hasSum_dysonSeries hp₂ (t - a))

/-- Interval-restricted commuting formula: when `A` is continuous and `Commute (A τ₁) (A τ₂)` holds
for all `τ₁, τ₂ ∈ Set.Icc a b`, `timeOrderedExp A a t = exp(∫ τ in a..t, A τ)` for all
`t ∈ Set.Icc a b`. -/
theorem timeOrderedExp_eq_exp_intervalIntegral_of_mem_Icc {N : ℕ}
    {A : ℝ → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A) {a b t : ℝ}
    (hcomm : ∀ τ₁ ∈ Set.Icc a b, ∀ τ₂ ∈ Set.Icc a b, Commute (A τ₁) (A τ₂))
    (ht : t ∈ Set.Icc a b) :
    timeOrderedExp A a t = NormedSpace.exp (∫ τ in a..t, A τ) := by
  have hab : a ≤ b := ht.1.trans ht.2
  let clamp : ℝ → ℝ := fun τ ↦ max a (min b τ)
  have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ Set.Icc a b := fun τ ↦
    ⟨le_max_left a (min b τ), max_le hab (min_le_left b τ)⟩
  have hclamp_eq : ∀ τ ∈ Set.Icc a b, clamp τ = τ := fun τ hτ ↦ by
    simp [clamp, min_eq_right hτ.2, max_eq_right hτ.1]
  let A' : ℝ → Matrix (Fin N) (Fin N) ℂ := fun τ ↦ A (clamp τ)
  have hA' : Continuous A' :=
    hA.comp (continuous_const.max (continuous_const.min continuous_id))
  have hcomm' : ∀ τ₁ τ₂ : ℝ, Commute (A' τ₁) (A' τ₂) := fun τ₁ τ₂ ↦
    hcomm _ (hclamp_mem τ₁) _ (hclamp_mem τ₂)
  have hAF := frobenius_topologicalSpace_eq (N := N) ▸ hA
  have hA'F := frobenius_topologicalSpace_eq (N := N) ▸ hA'
  have heq : timeOrderedExp A a t = timeOrderedExp A' a t :=
    timeOrderedExp_congr_Icc_frobenius hAF hA'F ht fun τ hτ ↦ by simp [A', hclamp_eq τ hτ]
  have hint : (∫ τ in a..t, A' τ) = ∫ τ in a..t, A τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hτ
    simp only [A', hclamp_eq τ ⟨hτ.1, hτ.2.trans ht.2⟩]
  rw [heq, timeOrderedExp_eq_exp_intervalIntegral hA' hcomm' a t, hint]

/-- The sesquilinear scalar form `wᴴ U(t) v` associated with the time-ordered exponential
`U(t) = timeOrderedExp A a t` and vectors `w, v ∈ ℂ^N`. -/
noncomputable def timeOrderedBilinearForm {N : ℕ} (w : Fin N → ℂ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (a t : ℝ) : ℂ :=
  star w ⬝ᵥ (timeOrderedExp A a t *ᵥ v)

theorem timeOrderedBilinearForm_def {N : ℕ} (w : Fin N → ℂ) (A : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N → ℂ) (a t : ℝ) :
    timeOrderedBilinearForm w A v a t = star w ⬝ᵥ (timeOrderedExp A a t *ᵥ v) := by rfl

@[simp, grind =]
theorem timeOrderedBilinearForm_self {N : ℕ} (w : Fin N → ℂ) (A : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N → ℂ) (a : ℝ) :
    timeOrderedBilinearForm w A v a a = star w ⬝ᵥ v := by simp [timeOrderedBilinearForm]

end TimeOrderedExp

/-! ### Equispaced Mesh and Lower-Triangular 4-Mode ODE Discretization -/

section Discretization

/-- Step size `h = (b - a) / (M - 1)` of the `M`-point equispaced mesh on `[a, b]`. -/
noncomputable def meshStep (a b : ℝ) (M : ℕ) : ℝ := (b - a) / ((M : ℝ) - 1)

theorem meshStep_def (a b : ℝ) (M : ℕ) : meshStep a b M = (b - a) / ((M : ℝ) - 1) := by rfl

/-- For `a < b` and `2 ≤ M`, the equispaced mesh step `meshStep a b M` is strictly positive. -/
theorem meshStep_pos {a b : ℝ} {M : ℕ} (hab : a < b) (hM : 2 ≤ M) : 0 < meshStep a b M := by
  have hM' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  exact div_pos (sub_pos.2 hab) (by linarith)

/-- For `a ≠ b` and `2 ≤ M`, the equispaced mesh step `meshStep a b M` is nonzero. -/
theorem meshStep_ne_zero {a b : ℝ} {M : ℕ} (hab : a ≠ b) (hM : 2 ≤ M) : meshStep a b M ≠ 0 := by
  have hM' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  exact div_ne_zero (sub_ne_zero.2 hab.symm) (by linarith)

/-- The `i`-th equispaced node `τ_i = h · i + a` (`i : Fin M`) on `[a, b]`, matching the 1-indexed
mesh `τ_i = h (i - 1) + a` for `i = 1, ..., M`. -/
noncomputable def equispacedMesh (a b : ℝ) (M : ℕ) (i : Fin M) : ℝ :=
  meshStep a b M * (i.1 : ℝ) + a

@[simp, grind =]
theorem equispacedMesh_apply (a b : ℝ) (M : ℕ) (i : Fin M) :
    equispacedMesh a b M i = meshStep a b M * (i.1 : ℝ) + a := by rfl

/-- The initial node of a nonempty equispaced mesh equals the left endpoint `a`. -/
theorem equispacedMesh_zero (a b : ℝ) {M : ℕ} (hM : 0 < M) :
    equispacedMesh a b M ⟨0, hM⟩ = a := by simp

/-- For `2 ≤ M`, the final node `i = M - 1` of the equispaced mesh equals the right endpoint `b`. -/
theorem equispacedMesh_last (a b : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    equispacedMesh a b M ⟨M - 1, by omega⟩ = b := by
  have hM_ne : (M : ℝ) - 1 ≠ 0 := by
    have hM' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  simp only [equispacedMesh_apply, meshStep_def, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  rw [div_mul_cancel₀ _ hM_ne, sub_add_cancel]

/-- Every node of the `M`-point equispaced mesh lies in `[a, b]` whenever `a ≤ b` and `2 ≤ M`. -/
theorem equispacedMesh_mem_Icc {a b : ℝ} {M : ℕ} (hab : a ≤ b) (hM : 2 ≤ M) (i : Fin M) :
    equispacedMesh a b M i ∈ Set.Icc a b := by
  have hM' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hstep : 0 ≤ meshStep a b M := div_nonneg (sub_nonneg.2 hab) (by linarith)
  have hi_le : (i.1 : ℝ) ≤ (M : ℝ) - 1 := by
    have hiR : (i.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
    linarith
  refine ⟨by simp only [equispacedMesh_apply]; linarith [mul_nonneg hstep (Nat.cast_nonneg i.1)],
    ?_⟩
  calc
    equispacedMesh a b M i = meshStep a b M * (i.1 : ℝ) + a := rfl
    _ ≤ meshStep a b M * ((M : ℝ) - 1) + a := by gcongr
    _ = b := by rw [meshStep_def, div_mul_cancel₀ _ (by linarith), sub_add_cancel]

/-- The lower-triangular `M × M` scaled Heaviside matrix `θ` with entry `h` on and below the main
diagonal (`j ≤ i`) and `0` strictly above (`i < j`). -/
def heavisideTheta {R : Type*} [Zero R] (M : ℕ) (h : R) : Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i j ↦ if j ≤ i then h else 0

theorem heavisideTheta_def {R : Type*} [Zero R] (M : ℕ) (h : R) :
    heavisideTheta M h = Matrix.of fun i j ↦ if j ≤ i then h else 0 := by rfl

@[simp, grind =]
theorem heavisideTheta_apply {R : Type*} [Zero R] (M : ℕ) (h : R) (i j : Fin M) :
    heavisideTheta M h i j = if j ≤ i then h else 0 := by rfl

/-- Strict upper-triangular entries (`i < j`) of `heavisideTheta M h` vanish. -/
theorem heavisideTheta_apply_of_lt {R : Type*} [Zero R] (M : ℕ) (h : R) {i j : Fin M}
    (hij : i < j) : heavisideTheta M h i j = 0 := by simp [not_le.2 hij]

/-- Over a semiring, `heavisideTheta M h` factors as `h • heavisideTheta M 1`. -/
theorem heavisideTheta_eq_smul {R : Type*} [Semiring R] (M : ℕ) (h : R) :
    heavisideTheta M h = h • heavisideTheta M (1 : R) := by
  ext i j; by_cases hij : j ≤ i <;> simp [hij]

/-- The 4-mode discretization tensor `𝒜 : Tensor4 ℂ N N M` of a matrix path `A` on `[a, b]`, whose
`(k, l)` slice is the lower-triangular `M × M` matrix with `(i, j)` entry `A(τ_i)_{k,l} h` for
`j ≤ i` and `0` for `i < j`. -/
noncomputable def discretizeMatrixODE {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (a b : ℝ)
    (M : ℕ) : Tensor4 ℂ N N M :=
  Matrix.of fun k l ↦ Matrix.of fun i j ↦
    if j ≤ i then A (equispacedMesh a b M i) k l * (meshStep a b M : ℂ) else 0

theorem discretizeMatrixODE_def {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (a b : ℝ) (M : ℕ) :
    discretizeMatrixODE A a b M =
      Matrix.of fun k l ↦ Matrix.of fun i j ↦
        if j ≤ i then A (equispacedMesh a b M i) k l * (meshStep a b M : ℂ) else 0 := by rfl

@[simp, grind =]
theorem discretizeMatrixODE_apply {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (a b : ℝ) (M : ℕ)
    (k l : Fin N) (i j : Fin M) :
    discretizeMatrixODE A a b M k l i j =
      if j ≤ i then A (equispacedMesh a b M i) k l * (meshStep a b M : ℂ) else 0 := by rfl

/-- Every `(k, l)` slice of `discretizeMatrixODE A a b M` is lower triangular (`0` for `i < j`). -/
theorem discretizeMatrixODE_apply_of_lt {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (a b : ℝ)
    (M : ℕ) (k l : Fin N) {i j : Fin M} (hij : i < j) :
    discretizeMatrixODE A a b M k l i j = 0 := by simp [not_le.2 hij]

/-- For a constant matrix `B`, each `(k, l)` slice of `discretizeMatrixODE (fun _ ↦ B) a b M`
factors as `B k l • heavisideTheta M (meshStep a b M : ℂ)`. -/
theorem discretizeMatrixODE_const {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (a b : ℝ) (M : ℕ)
    (k l : Fin N) :
    discretizeMatrixODE (fun _ ↦ B) a b M k l = B k l • heavisideTheta M (meshStep a b M : ℂ) := by
  ext i j; by_cases hij : j ≤ i <;> simp [hij]

/-- The exact sampled solution vector `ŝ ∈ ℂ^M` obtained by evaluating `wᴴ U(t) v` at the `M`
equispaced mesh nodes `τ_i`. -/
noncomputable def exactSampledSolution {N : ℕ} (w : Fin N → ℂ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (a b : ℝ) (M : ℕ) : Fin M → ℂ :=
  fun i ↦ timeOrderedBilinearForm w A v a (equispacedMesh a b M i)

@[simp, grind =]
theorem exactSampledSolution_apply {N : ℕ} (w : Fin N → ℂ) (A : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N → ℂ) (a b : ℝ) (M : ℕ) (i : Fin M) :
    exactSampledSolution w A v a b M i =
      timeOrderedBilinearForm w A v a (equispacedMesh a b M i) := by rfl

end Discretization

/-! ### Constant `3 × 3` Matrix Benchmark and Discretization Sign Discrepancy -/

section ConstantBenchmark

/-- The symmetric `3 × 3` time-independent benchmark matrix `A` with rows
`[-1, 1, 1]`, `[1, 0, 1]`, and `[1, 1, -1]`. -/
def constExampleMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(-1 : ℂ), 1, 1], ![1, 0, 1], ![1, 1, -1]]

theorem constExampleMatrix_def :
    constExampleMatrix = Matrix.of ![![(-1 : ℂ), 1, 1], ![1, 0, 1], ![1, 1, -1]] := by rfl

private noncomputable def constProj1 : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℂ) • Matrix.vecMulVec ![1, 0, -1] ![1, 0, -1]

private noncomputable def constProj2 : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 4 : ℂ) • Matrix.vecMulVec ![1, (Real.sqrt 2 : ℂ), 1] ![1, (Real.sqrt 2 : ℂ), 1]

private noncomputable def constProj3 : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 4 : ℂ) • Matrix.vecMulVec ![1, -(Real.sqrt 2 : ℂ), 1] ![1, -(Real.sqrt 2 : ℂ), 1]

private lemma sq_sqrt_two_complex : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma cube_sqrt_two_complex : ((Real.sqrt 2 : ℂ)) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by
  linear_combination (Real.sqrt 2 : ℂ) * sq_sqrt_two_complex

private lemma constProj_sum_eq_one : constProj1 + constProj2 + constProj3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [constProj1, constProj2, constProj3, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  all_goals first | (ring; done) | (ring_nf; simp only [sq_sqrt_two_complex]; ring)

private lemma constExampleMatrix_mul_constProj :
    constExampleMatrix * constProj1 = (-2 : ℂ) • constProj1 ∧
    constExampleMatrix * constProj2 = (Real.sqrt 2 : ℂ) • constProj2 ∧
    constExampleMatrix * constProj3 = (-(Real.sqrt 2 : ℂ)) • constProj3 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [constExampleMatrix, constProj1, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [constExampleMatrix, constProj2, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    all_goals first | (ring; done) |
      (ring_nf; simp only [sq_sqrt_two_complex, cube_sqrt_two_complex]; ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [constExampleMatrix, constProj3, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    all_goals first | (ring; done) |
      (ring_nf; simp only [sq_sqrt_two_complex, cube_sqrt_two_complex]; ring)

attribute [-instance] instTopologicalSpaceMatrix in
private lemma hasDerivAtFrob_constExample_explicit (t : ℝ) :
    let U : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun s ↦
      Real.exp ((-2) * s) • constProj1 + Real.exp (Real.sqrt 2 * s) • constProj2 +
        Real.exp ((-Real.sqrt 2) * s) • constProj3
    HasDerivAtFrob U (constExampleMatrix * U t) t := by
  intro U
  obtain ⟨hP₁, hP₂, hP₃⟩ := constExampleMatrix_mul_constProj
  have hsmul : ∀ (r : ℝ) (P : Matrix (Fin 3) (Fin 3) ℂ),
      HasDerivAt (fun s ↦ Real.exp (r * s) • P) (Real.exp (r * t) • ((r : ℂ) • P)) t := by
    intro r P
    have hd : HasDerivAt (fun s ↦ Real.exp (r * s)) (Real.exp (r * t) * r) t := by
      simpa using ((hasDerivAt_id' t).const_mul r).exp
    exact (hd.smul_const P).congr_deriv (by ext i j; simp [Complex.real_smul, mul_assoc])
  refine (((hsmul (-2) constProj1).add (hsmul (Real.sqrt 2) constProj2)).add
    (hsmul (-Real.sqrt 2) constProj3)).congr_deriv ?_
  have hm₁ : ((↑(-2 : ℝ) : ℂ) • constProj1) = constExampleMatrix * constProj1 := by
    simpa using hP₁.symm
  have hm₃ : ((↑(-Real.sqrt 2) : ℂ) • constProj3) = constExampleMatrix * constProj3 := by
    simpa using hP₃.symm
  rw [hm₁, hP₂.symm, hm₃]
  simp only [U, Matrix.mul_add, Matrix.mul_smul]

/-- Closed-form `(0, 0)` entry of `timeOrderedExp (fun _ ↦ constExampleMatrix) 0 t = exp(t • A)`:
`(exp(t A))_{0,0} = -(1 / 2) sinh(2t) + (1 / 2) cosh(2t) + (1 / 2) cosh(√2 t)`. -/
theorem constExampleMatrix_timeOrderedExp_zero_zero (t : ℝ) :
    timeOrderedExp (fun _ ↦ constExampleMatrix) 0 t 0 0 =
      ((-1 / 2 : ℝ) * Real.sinh (2 * t) + (1 / 2 : ℝ) * Real.cosh (2 * t) +
        (1 / 2 : ℝ) * Real.cosh (Real.sqrt 2 * t) : ℝ) := by
  let U : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun s ↦
    Real.exp ((-2) * s) • constProj1 + Real.exp (Real.sqrt 2 * s) • constProj2 +
      Real.exp ((-Real.sqrt 2) * s) • constProj3
  have hU0 : U 0 = 1 := by simpa [U] using constProj_sum_eq_one
  have hU_deriv : ∀ s, HasDerivAt U (constExampleMatrix * U s) s := fun s ↦
    hasDerivAtFrob_iff.1 (hasDerivAtFrob_constExample_explicit s)
  rw [(eq_timeOrderedExp_of_hasDerivAt continuous_const hU0 hU_deriv t).symm]
  have hn₁ : (-2 : ℝ) * t = -(2 * t) := by ring
  have hn₂ : (-Real.sqrt 2) * t = -(Real.sqrt 2 * t) := by ring
  simp only [U, hn₁, hn₂, constProj1, constProj2, constProj3, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.cons_val_zero, Complex.real_smul, Real.sinh_eq, Real.cosh_eq]
  push_cast
  ring

/-- For starting vectors `w = v = [1, 0, 0]ᵀ`, the time-ordered sesquilinear form of
`constExampleMatrix` equals `-(1 / 2) sinh(2t) + (1 / 2) cosh(2t) + (1 / 2) cosh(√2 t)`. -/
theorem constExampleMatrix_timeOrderedBilinearForm (t : ℝ) :
    timeOrderedBilinearForm ![1, 0, 0] (fun _ ↦ constExampleMatrix) ![1, 0, 0] 0 t =
      ((-1 / 2 : ℝ) * Real.sinh (2 * t) + (1 / 2 : ℝ) * Real.cosh (2 * t) +
        (1 / 2 : ℝ) * Real.cosh (Real.sqrt 2 * t) : ℝ) := by
  have h : timeOrderedBilinearForm ![1, 0, 0] (fun _ ↦ constExampleMatrix) ![1, 0, 0] 0 t =
      timeOrderedExp (fun _ ↦ constExampleMatrix) 0 t 0 0 := by
    simp [timeOrderedBilinearForm, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rw [h, constExampleMatrix_timeOrderedExp_zero_zero]

/-- The piecewise 4-mode tensor displayed in the constant-matrix example with `+θ` on `(0, 0)` and
`(2, 2)`, `0` on `(1, 1)`, and `-θ` off the diagonal. -/
noncomputable def constExampleDiscretizationDisplayed (a b : ℝ) (M : ℕ) : Tensor4 ℂ 3 3 M :=
  Matrix.of fun i₁ i₂ ↦
    if (i₁ = 0 ∧ i₂ = 0) ∨ (i₁ = 2 ∧ i₂ = 2) then heavisideTheta M (meshStep a b M : ℂ)
    else if i₁ = 1 ∧ i₂ = 1 then 0
    else -heavisideTheta M (meshStep a b M : ℂ)

/-- Exact piecewise characterization of `discretizeMatrixODE (fun _ ↦ constExampleMatrix) a b M`:
`-θ` on `(0, 0)` and `(2, 2)`, `0` on `(1, 1)`, and `+θ` off the diagonal, equal to the negation of
`constExampleDiscretizationDisplayed a b M` (i.e., `discretizeMatrixODE` of `-constExampleMatrix`).
-/
theorem discretizeMatrixODE_constExampleMatrix (a b : ℝ) (M : ℕ) :
    discretizeMatrixODE (fun _ ↦ constExampleMatrix) a b M =
      -constExampleDiscretizationDisplayed a b M ∧
    constExampleDiscretizationDisplayed a b M =
      discretizeMatrixODE (fun _ ↦ -constExampleMatrix) a b M := by
  constructor <;>
  · ext i₁ i₂ j₁ j₂
    fin_cases i₁ <;> fin_cases i₂ <;> by_cases hj : j₂ ≤ j₁ <;>
      simp [constExampleMatrix, constExampleDiscretizationDisplayed, hj]

/-- Sign discrepancy for the constant `3 × 3` discretization: for `a < b` and `2 ≤ M`,
`discretizeMatrixODE (fun _ ↦ constExampleMatrix) a b M` has `-θ` on `(0, 0)` and `(2, 2)`, `0` on
`(1, 1)`, and `+θ` on `(0, 1)`, and therefore differs from `constExampleDiscretizationDisplayed`. -/
theorem constExample_discretization_sign_discrepancy {a b : ℝ} {M : ℕ} (hab : a < b)
    (hM : 2 ≤ M) :
    let θ := heavisideTheta M (meshStep a b M : ℂ)
    discretizeMatrixODE (fun _ ↦ constExampleMatrix) a b M 0 0 = -θ ∧
    discretizeMatrixODE (fun _ ↦ constExampleMatrix) a b M 2 2 = -θ ∧
    discretizeMatrixODE (fun _ ↦ constExampleMatrix) a b M 1 1 = 0 ∧
    discretizeMatrixODE (fun _ ↦ constExampleMatrix) a b M 0 1 = θ ∧
    discretizeMatrixODE (fun _ ↦ constExampleMatrix) a b M ≠
      constExampleDiscretizationDisplayed a b M := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [constExampleMatrix] using discretizeMatrixODE_const constExampleMatrix a b M 0 0
  · simpa [constExampleMatrix] using discretizeMatrixODE_const constExampleMatrix a b M 2 2
  · simpa [constExampleMatrix] using discretizeMatrixODE_const constExampleMatrix a b M 1 1
  · simpa [constExampleMatrix] using discretizeMatrixODE_const constExampleMatrix a b M 0 1
  · intro heq
    let idx0 : Fin M := ⟨0, by omega⟩
    have hre := congrArg (fun 𝒜 : Tensor4 ℂ 3 3 M ↦ (𝒜 0 0 idx0 idx0).re) heq
    simp only [discretizeMatrixODE_apply, le_refl, ↓reduceIte, constExampleMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, neg_one_mul, constExampleDiscretizationDisplayed, true_and, true_or,
      heavisideTheta_apply, Complex.neg_re, Complex.ofReal_re] at hre
    linarith [meshStep_pos hab hM]

end ConstantBenchmark

/-! ### Magic-Angle Spinning (MAS) NMR Diagonal Hamiltonian and `2π` Prefactor Discrepancy -/

section MASWeakCoupling

/-- The magic-angle spinning (MAS) weak-coupling diagonal Hamiltonian
`H(t) = diag(α_k + β_k cos(2π ν t) + γ_k cos(4π ν t))`. -/
noncomputable def masWeakHamiltonian {N : ℕ} (α β γ : Fin N → ℝ) (ν t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k ↦
    ((α k + β k * Real.cos (2 * Real.pi * ν * t) + γ k * Real.cos (4 * Real.pi * ν * t) : ℝ) : ℂ)

theorem masWeakHamiltonian_def {N : ℕ} (α β γ : Fin N → ℝ) (ν t : ℝ) :
    masWeakHamiltonian α β γ ν t =
      Matrix.diagonal fun k ↦
        ((α k + β k * Real.cos (2 * Real.pi * ν * t) +
          γ k * Real.cos (4 * Real.pi * ν * t) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem masWeakHamiltonian_apply_same {N : ℕ} (α β γ : Fin N → ℝ) (ν t : ℝ) (k : Fin N) :
    masWeakHamiltonian α β γ ν t k k =
      ((α k + β k * Real.cos (2 * Real.pi * ν * t) +
        γ k * Real.cos (4 * Real.pi * ν * t) : ℝ) : ℂ) := by simp [masWeakHamiltonian]

/-- Diagonal MAS Hamiltonians commute pairwise at all times `τ₁, τ₂ : ℝ`. -/
theorem commute_masWeakHamiltonian {N : ℕ} (α β γ : Fin N → ℝ) (ν τ₁ τ₂ : ℝ) :
    Commute (masWeakHamiltonian α β γ ν τ₁) (masWeakHamiltonian α β γ ν τ₂) := by
  simp [Commute, SemiconjBy, masWeakHamiltonian, Matrix.diagonal_mul_diagonal, mul_comm]

/-- The Schrödinger ODE generator `A(t) = (-2π i) • H(t)` governing `U'(t) = -i 2π H(t) U(t)`. -/
noncomputable def schrodingerGenerator {N : ℕ} (H : ℝ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (-(2 * Real.pi : ℝ) * Complex.I) • H t

theorem schrodingerGenerator_def {N : ℕ} (H : ℝ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    schrodingerGenerator H t = (-(2 * Real.pi : ℝ) * Complex.I) • H t := by rfl

@[simp, grind =]
theorem schrodingerGenerator_apply {N : ℕ} (H : ℝ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    (j k : Fin N) :
    schrodingerGenerator H t j k = -(2 * Real.pi : ℂ) * Complex.I * H t j k := by
  simp [schrodingerGenerator]

private lemma diagonal_eq_sum_single {N : ℕ} (d : Fin N → ℂ) :
    Matrix.diagonal d = ∑ k : Fin N, d k • Matrix.single k k (1 : ℂ) := by
  rw [Matrix.matrix_eq_sum_single (Matrix.diagonal d)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq, single_eq_smul_one]
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma continuous_masWeakHamiltonian {N : ℕ} (α β γ : Fin N → ℝ) (ν : ℝ) :
    Continuous (masWeakHamiltonian α β γ ν) := by
  exact Continuous.matrix_diagonal (continuous_pi fun k ↦ by fun_prop)

attribute [-instance] instTopologicalSpaceMatrix in
private lemma hasDerivAtFrob_masExpDiag {N : ℕ} (c : ℂ) (α β γ : Fin N → ℝ) {ν : ℝ} (hν : ν ≠ 0)
    (t : ℝ) :
    let U := fun s ↦ Matrix.diagonal fun k ↦
      Complex.exp (c * ((α k * s + β k / (2 * Real.pi * ν) * Real.sin (2 * Real.pi * ν * s) +
        γ k / (4 * Real.pi * ν) * Real.sin (4 * Real.pi * ν * s) : ℝ) : ℂ))
    HasDerivAtFrob U ((c • masWeakHamiltonian α β γ ν t) * U t) t := by
  intro U
  have h₂ : 2 * Real.pi * ν ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hν
  have h₄ : 4 * Real.pi * ν ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hν
  have hd : ∀ k : Fin N, HasDerivAt
      (fun s ↦ Complex.exp (c *
        ((α k * s + β k / (2 * Real.pi * ν) * Real.sin (2 * Real.pi * ν * s) +
          γ k / (4 * Real.pi * ν) * Real.sin (4 * Real.pi * ν * s) : ℝ) : ℂ)))
      ((c * ((α k + β k * Real.cos (2 * Real.pi * ν * t) +
        γ k * Real.cos (4 * Real.pi * ν * t) : ℝ) : ℂ)) *
        Complex.exp (c *
          ((α k * t + β k / (2 * Real.pi * ν) * Real.sin (2 * Real.pi * ν * t) +
            γ k / (4 * Real.pi * ν) * Real.sin (4 * Real.pi * ν * t) : ℝ) : ℂ))) t := by
    intro k
    have hd₁ : HasDerivAt (fun s ↦ α k * s) (α k) t := by
      simpa using (hasDerivAt_id' t).const_mul (α k)
    have hd₂ : HasDerivAt (fun s ↦ β k / (2 * Real.pi * ν) * Real.sin (2 * Real.pi * ν * s))
        (β k * Real.cos (2 * Real.pi * ν * t)) t := by
      refine ((((hasDerivAt_id' t).const_mul (2 * Real.pi * ν)).sin).const_mul
        (β k / (2 * Real.pi * ν))).congr_deriv (by field_simp [h₂])
    have hd₃ : HasDerivAt (fun s ↦ γ k / (4 * Real.pi * ν) * Real.sin (4 * Real.pi * ν * s))
        (γ k * Real.cos (4 * Real.pi * ν * t)) t := by
      refine ((((hasDerivAt_id' t).const_mul (4 * Real.pi * ν)).sin).const_mul
        (γ k / (4 * Real.pi * ν))).congr_deriv (by field_simp [h₄])
    simpa [mul_comm] using ((((hd₁.add hd₂).add hd₃).ofReal_comp).const_mul c).cexp
  have hfn : U = fun s ↦ ∑ k : Fin N,
      Complex.exp (c * ((α k * s + β k / (2 * Real.pi * ν) * Real.sin (2 * Real.pi * ν * s) +
        γ k / (4 * Real.pi * ν) * Real.sin (4 * Real.pi * ν * s) : ℝ) : ℂ)) •
        Matrix.single k k (1 : ℂ) := funext fun s ↦ diagonal_eq_sum_single _
  refine ((hfn ▸ HasDerivAt.fun_sum fun k _ ↦
      (hd k).smul_const (Matrix.single k k (1 : ℂ)))).congr_deriv ?_
  rw [← diagonal_eq_sum_single]
  ext i j
  by_cases hij : i = j <;> simp [U, masWeakHamiltonian, hij, mul_assoc]

/-- Exact time-ordered exponential of the Schrödinger generator `A(t) = (-2π i) • H(t)` for the
diagonal MAS weak-coupling Hamiltonian `H(t)` with nonzero spinning frequency `ν ≠ 0`. -/
theorem timeOrderedExp_masWeakHamiltonian {N : ℕ} (α β γ : Fin N → ℝ) {ν : ℝ} (hν : ν ≠ 0)
    (t : ℝ) :
    timeOrderedExp (schrodingerGenerator (masWeakHamiltonian α β γ ν)) 0 t =
      Matrix.diagonal fun k ↦
        Complex.exp (-(2 * Real.pi : ℝ) * Complex.I *
          ((α k * t + β k / (2 * Real.pi * ν) * Real.sin (2 * Real.pi * ν * t) +
            γ k / (4 * Real.pi * ν) * Real.sin (4 * Real.pi * ν * t) : ℝ) : ℂ)) := by
  let U : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦
    Matrix.diagonal fun k ↦
      Complex.exp (-(2 * Real.pi : ℝ) * Complex.I *
        ((α k * s + β k / (2 * Real.pi * ν) * Real.sin (2 * Real.pi * ν * s) +
          γ k / (4 * Real.pi * ν) * Real.sin (4 * Real.pi * ν * s) : ℝ) : ℂ))
  have hA_cont : Continuous (schrodingerGenerator (masWeakHamiltonian α β γ ν)) :=
    (continuous_masWeakHamiltonian α β γ ν).const_smul (-(2 * Real.pi : ℝ) * Complex.I)
  have hU0 : U 0 = 1 := by simp [U, Matrix.diagonal_one]
  refine (eq_timeOrderedExp_of_hasDerivAt (U := U) hA_cont hU0 (fun s ↦ ?_) t).symm
  exact hasDerivAtFrob_iff.1 (hasDerivAtFrob_masExpDiag (-(2 * Real.pi : ℝ) * Complex.I) α β γ hν s)

/-- The unscaled diagonal formula `diag(exp(-i α_k t - i (β_k / (2π ν)) sin(2π ν t) -
i (γ_k / (4π ν)) sin(4π ν t)))`, which omits the outer `2π` factor of `A(t) = -i 2π H(t)`. -/
noncomputable def masWeakDisplayedPropagator {N : ℕ} (α β γ : Fin N → ℝ) (ν t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k ↦
    Complex.exp (-Complex.I *
      ((α k * t + β k / (2 * Real.pi * ν) * Real.sin (2 * Real.pi * ν * t) +
        γ k / (4 * Real.pi * ν) * Real.sin (4 * Real.pi * ν * t) : ℝ) : ℂ))

/-- For `ν ≠ 0`, `masWeakDisplayedPropagator` solves the unscaled ODE `U'(t) = -i H(t) U(t)`
without the `2π` cycle-to-angular frequency factor. -/
theorem hasDerivAt_masWeakDisplayedPropagator {N : ℕ} (α β γ : Fin N → ℝ) {ν : ℝ} (hν : ν ≠ 0)
    (t : ℝ) :
    HasDerivAt (masWeakDisplayedPropagator α β γ ν)
      (((-Complex.I) • masWeakHamiltonian α β γ ν t) * masWeakDisplayedPropagator α β γ ν t) t := by
  exact hasDerivAtFrob_iff.1 (hasDerivAtFrob_masExpDiag (-Complex.I) α β γ hν t)

private lemma re_cexp_neg_I_mul (x : ℝ) :
    (Complex.exp (-Complex.I * (x : ℂ))).re = Real.cos x := by
  have hexp : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero, Real.cos_neg]

/-- Counterexample on the `16 × 16` four-spin carrier (`ν = 10000`) showing that
`masWeakDisplayedPropagator` fails the Schrödinger ODE `U'(t) = -i 2π H(t) U(t)` at `t = 0` and
differs from the true propagator `timeOrderedExp` at `t = 1 / 4`. -/
theorem masWeakHamiltonian_unscaled_formula_not_solution :
    let α : Fin 16 → ℝ := fun _ ↦ 1
    let β : Fin 16 → ℝ := 0
    let γ : Fin 16 → ℝ := 0
    let ν : ℝ := 10000
    let A := schrodingerGenerator (masWeakHamiltonian α β γ ν)
    let U := masWeakDisplayedPropagator α β γ ν
    ¬ HasDerivAt U (A 0 * U 0) 0 ∧ U (1 / 4) ≠ timeOrderedExp A 0 (1 / 4) := by
  dsimp only
  have hν : (10000 : ℝ) ≠ 0 := by norm_num
  constructor
  · intro hderiv
    have heq := (hasDerivAt_matrix_apply hderiv 0 0).unique
      (hasDerivAt_matrix_apply
        (hasDerivAt_masWeakDisplayedPropagator (fun _ : Fin 16 ↦ 1) 0 0 hν 0) 0 0)
    simp only [schrodingerGenerator, masWeakHamiltonian, masWeakDisplayedPropagator, Pi.zero_apply,
      mul_zero, zero_div, Real.sin_zero, Real.cos_zero, add_zero, Complex.ofReal_zero,
      Complex.exp_zero, Matrix.diagonal_one, mul_one, Matrix.smul_apply, Complex.ofReal_one,
      smul_eq_mul, Matrix.one_apply_eq] at heq
    have him := congrArg Complex.im heq
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, neg_zero] at him
    linarith [Real.two_le_pi]
  · intro heq
    rw [timeOrderedExp_masWeakHamiltonian _ _ _ hν (1 / 4)] at heq
    have h00 := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℂ ↦ (M 0 0).re) heq
    simp only [masWeakDisplayedPropagator, Matrix.diagonal_apply_eq, Pi.zero_apply, zero_div,
      zero_mul, add_zero, one_mul] at h00
    have hrw : -(2 * Real.pi : ℝ) * Complex.I * ((1 / 4 : ℝ) : ℂ) =
        -Complex.I * (((Real.pi / 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [re_cexp_neg_I_mul (1 / 4), hrw, re_cexp_neg_I_mul (Real.pi / 2), Real.cos_pi_div_two] at h00
    have hcos_pos : 0 < Real.cos (1 / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    linarith

end MASWeakCoupling

end Papers.arxiv_2206_03730
