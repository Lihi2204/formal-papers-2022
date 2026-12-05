module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Farida Kachapova and Ilias Kachapov, "Formalizing Elements of Probabilistic Mechanics",
arXiv:2203.01390 (v1, 2022-03-02), https://arxiv.org/abs/2203.01390. Original paper copyright (c)
2022 Farida Kachapova and Ilias Kachapov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2203_01390.ProbabilitySpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Independence.InfinitePi

/-!
# Trace Variance and Three-Dimensional Lattice Random Walk

This module formalizes Section 3 of `arXiv:2203.01390v1`
(`Ilias12.tex`): trace variance `traceVar` on
`EuclideanSpace ℝ (Fin 3)`, the three-dimensional lattice $\varepsilon \mathbb{Z}^3$ and seven
discrete step vectors `stepVec`, the random step process `stepRV` and particle walk `particleWalk`
on `ℕ → Fin 7`, independence and step laws, variance bounds, and discrete velocity and
acceleration.

## Main declarations

- `Papers.arxiv_2203_01390.traceVar`: sum of component variances on `EuclideanSpace ℝ (Fin 3)`
  (`traceVar_eq_integral_inner`, `traceVar_eq_integral_norm_sq_sub`, `traceVar_sum_of_iIndepFun`).
- `Papers.arxiv_2203_01390.stdBasis3`, `Papers.arxiv_2203_01390.posDir`,
  `Papers.arxiv_2203_01390.negDir`, `Papers.arxiv_2203_01390.lattice`,
  `Papers.arxiv_2203_01390.stepVec`: standard basis, lattice $\varepsilon\mathbb{Z}^3$, and the
  seven step displacements $\mathbf{s}(0), \ldots, \mathbf{s}(6)$.
- `Papers.arxiv_2203_01390.traceVar_le_sq_of_mem_range_stepVec`: variance bound
  $Tr(\mathbf{X}) \le \varepsilon^2$ for step-valued random vectors.
- `Papers.arxiv_2203_01390.stepRV`, `Papers.arxiv_2203_01390.particleWalk`: step vectors
  $\mathbf{S}_n$ and walk $\mathbf{R}_n = \sum_{k < n} \mathbf{S}_k$, with step laws
  (`trajProbMeasure_real_stepRV_eq`), independence (`iIndepFun_stepRV`), and variance bound
  (`traceVar_particleWalk_le`).
- `Papers.arxiv_2203_01390.velocity`, `Papers.arxiv_2203_01390.acceleration`: discrete velocity
  and acceleration with component formulas (`velocity_eq_sum`, `velocity_eq_c_smul`).

## Source correspondence

Formalized from `arXiv:2203.01390v1` (`Ilias12.tex`, Section 3):

- Notation 3.1 and : `traceVar`, `traceVar_eq_integral_inner`,
  `traceVar_eq_integral_norm_sq_sub`.
- Notation 3.3: `stdBasis3`, `posDir`, `negDir`, `stepSign`, `lattice`, `stepVec`.
-  / : `traceVar_le_sq_of_mem_range_stepVec`.
- : `stepRV`, `particleWalk`.
-  / : `preimage_stepRV_singleton`,
  `trajProbMeasure_stepRV_eq`, `trajProbMeasure_real_stepRV_eq`, `iIndepFun_stepRV`.
-  and : `velocity`, `acceleration`,
  `velocity_eq_sum`, `velocity_eq_c_smul`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2203_01390

/-! ### Trace variance for 3-dimensional random vectors -/

section TraceVar

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Trace of the covariance matrix of a 3-dimensional random vector
`X : Ω → EuclideanSpace ℝ (Fin 3)`, defined as `∑ i : Fin 3, Var[fun ω ↦ X ω i; μ]`. -/
noncomputable def traceVar (X : Ω → EuclideanSpace ℝ (Fin 3)) (μ : Measure Ω) : ℝ :=
  ∑ i : Fin 3, ProbabilityTheory.variance (fun ω ↦ X ω i) μ

/-- Definitional unfolding of `traceVar`. -/
theorem traceVar_def (X : Ω → EuclideanSpace ℝ (Fin 3)) (μ : Measure Ω) :
    traceVar X μ = ∑ i : Fin 3, ProbabilityTheory.variance (fun ω ↦ X ω i) μ :=
  rfl

/-- `traceVar X μ` is always nonnegative. -/
theorem traceVar_nonneg (X : Ω → EuclideanSpace ℝ (Fin 3)) (μ : Measure Ω) :
    0 ≤ traceVar X μ :=
  Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _

/-- For a square-integrable 3-dimensional random vector `X`, `traceVar X μ` equals the expected
squared norm `E[⟪X - E[X], X - E[X]⟫]`. -/
theorem traceVar_eq_integral_inner {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin 3)} (hX : MemLp X 2 μ) :
    traceVar X μ =
      ∫ ω, inner ℝ (X ω - ∫ ω', X ω' ∂μ) (X ω - ∫ ω', X ω' ∂μ) ∂μ := by
  have hcoord : ∀ i : Fin 3, MemLp (fun ω ↦ X ω i) 2 μ := fun i ↦ hX.eval_piLp i
  have hmean : ∀ i : Fin 3, (∫ ω, X ω ∂μ) i = ∫ ω, X ω i ∂μ := fun i ↦
    eval_integral_piLp (fun j ↦ (hcoord j).integrable one_le_two) i
  have hint : ∀ i : Fin 3, Integrable (fun ω ↦ (X ω i - (∫ ω', X ω' ∂μ) i) ^ 2) μ := fun i ↦ by
    have hsub : MemLp (fun ω ↦ X ω i - (∫ ω', X ω' ∂μ) i) 2 μ :=
      (hcoord i).sub (memLp_const _)
    simpa [sq] using hsub.integrable_sq
  have hpt : (fun ω ↦ inner ℝ (X ω - ∫ ω', X ω' ∂μ) (X ω - ∫ ω', X ω' ∂μ)) =
      fun ω ↦ ∑ i : Fin 3, (X ω i - (∫ ω', X ω' ∂μ) i) ^ 2 := by
    ext ω
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simp
  rw [traceVar_def, hpt, integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_eq_integral (hcoord i).aestronglyMeasurable.aemeasurable, hmean i]

/-- Second-moment decomposition `traceVar X μ = E[‖X‖²] - ‖E[X]‖²` for square-integrable `X`. -/
theorem traceVar_eq_integral_norm_sq_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin 3)} (hX : MemLp X 2 μ) :
    traceVar X μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖∫ ω, X ω ∂μ‖ ^ 2 := by
  have hcoord : ∀ i : Fin 3, MemLp (fun ω ↦ X ω i) 2 μ := fun i ↦ hX.eval_piLp i
  have hmean : ∀ i : Fin 3, (∫ ω, X ω ∂μ) i = ∫ ω, X ω i ∂μ := fun i ↦
    eval_integral_piLp (fun j ↦ (hcoord j).integrable one_le_two) i
  have hsq_coord : ∀ i : Fin 3, Integrable (fun ω ↦ (X ω i) ^ 2) μ := fun i ↦
    (hcoord i).integrable_sq
  have hvar : ∀ i : Fin 3,
      Var[fun ω ↦ X ω i; μ] = (∫ ω, (X ω i) ^ 2 ∂μ) - (∫ ω, X ω i ∂μ) ^ 2 := fun i ↦ by
    simpa [Pi.pow_apply] using variance_eq_sub (hcoord i)
  rw [traceVar_def]
  simp_rw [hvar, Finset.sum_sub_distrib, ← hmean]
  rw [← integral_finsetSum _ fun i _ ↦ hsq_coord i]
  simp_rw [← EuclideanSpace.real_norm_sq_eq]

/-- Additivity of `traceVar` for finite sums of independent square-integrable 3-dimensional random
vectors. -/
theorem traceVar_sum_of_iIndepFun {μ : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} (hX : ∀ k, MemLp (X k) 2 μ)
    (hindep : iIndepFun X μ) (n : ℕ) :
    traceVar (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) μ =
      ∑ k ∈ Finset.range n, traceVar (X k) μ := by
  have heq : ∀ i : Fin 3, (fun ω ↦ (∑ k ∈ Finset.range n, X k ω) i) =
      ∑ k ∈ Finset.range n, fun ω ↦ X k ω i := fun i ↦ by
    ext ω
    simp [Finset.sum_apply]
  rw [traceVar_def]
  simp_rw [heq]
  have hsum : ∀ i : Fin 3,
      Var[∑ k ∈ Finset.range n, fun ω ↦ X k ω i; μ] =
        ∑ k ∈ Finset.range n, Var[fun ω ↦ X k ω i; μ] := fun i ↦ by
    refine IndepFun.variance_sum (fun k _ ↦ (hX k).eval_piLp i) fun a _ b _ hab ↦ ?_
    exact (hindep.indepFun hab).comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable
  simp_rw [hsum, traceVar_def]
  exact Finset.sum_comm

end TraceVar

/-! ### Standard basis, 3D lattice, and discrete step vectors -/

/-- The `i`-th standard basis vector `e_i` of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def stdBasis3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) ℝ i

/-- Definitional unfolding of `stdBasis3`. -/
theorem stdBasis3_def (i : Fin 3) :
    stdBasis3 i = EuclideanSpace.basisFun (Fin 3) ℝ i :=
  rfl

@[simp, grind =]
theorem stdBasis3_apply (i k : Fin 3) :
    stdBasis3 i k = if k = i then 1 else 0 := by
  simp [stdBasis3_def, EuclideanSpace.basisFun_apply]

/-- Squared Euclidean norm of `stdBasis3 i` is `1`. -/
@[simp]
theorem norm_sq_stdBasis3 (i : Fin 3) : ‖stdBasis3 i‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp

/-- Positive step index in `Fin 7` corresponding to coordinate direction `i : Fin 3` (`1, 2, 3`).
-/
def posDir (i : Fin 3) : Fin 7 :=
  ⟨i.1 + 1, by omega⟩

/-- Negative step index in `Fin 7` corresponding to coordinate direction `i : Fin 3` (`4, 5, 6`).
-/
def negDir (i : Fin 3) : Fin 7 :=
  ⟨i.1 + 4, by omega⟩

@[simp]
theorem posDir_ne_zero (i : Fin 3) : posDir i ≠ 0 :=
  ne_of_apply_ne Fin.val (by simp [posDir])

@[simp]
theorem negDir_ne_zero (i : Fin 3) : negDir i ≠ 0 :=
  ne_of_apply_ne Fin.val (by simp [negDir])

@[simp]
theorem posDir_ne_negDir (i j : Fin 3) : posDir i ≠ negDir j := by
  simp [posDir, negDir, Fin.ext_iff]
  omega

/-- Injectivity of `posDir`. -/
theorem posDir_injective : Function.Injective posDir := by
  intro i j h
  exact Fin.ext (by simpa [posDir, Fin.ext_iff] using h)

/-- Injectivity of `negDir`. -/
theorem negDir_injective : Function.Injective negDir := by
  intro i j h
  exact Fin.ext (by simpa [negDir, Fin.ext_iff] using h)

/-- Splitting a sum over `Fin 7` into `0`, the three positive directions, and the three negative
directions. -/
theorem sum_fin7 {M : Type*} [AddCommMonoid M] (g : Fin 7 → M) :
    (∑ j : Fin 7, g j) = g 0 + (∑ i : Fin 3, g (posDir i)) + ∑ i : Fin 3, g (negDir i) := by
  simp only [Fin.sum_univ_seven, Fin.sum_univ_three, posDir, negDir]
  abel

/-- Signed coordinate weight of direction `j : Fin 7` along axis `k : Fin 3`: `+1` for `posDir k`,
`-1` for `negDir k`, and `0` otherwise. -/
def stepSign (j : Fin 7) (k : Fin 3) : ℤ :=
  if j = posDir k then 1 else if j = negDir k then -1 else 0

/-- Different step indices `j : Fin 7` yield distinct sign vectors `stepSign j`. -/
theorem stepSign_injective : Function.Injective stepSign := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | (exfalso
       have h0 := congrFun hab 0
       have h1 := congrFun hab 1
       have h2 := congrFun hab 2
       simp [stepSign, posDir, negDir, Fin.ext_iff] at h0 h1 h2)

/-- The three-dimensional lattice $\varepsilon \mathbb{Z}^3$ inside `EuclideanSpace ℝ (Fin 3)`. -/
def lattice (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ l : Fin 3 → ℤ, x = ∑ i : Fin 3, (ε * (l i : ℝ)) • stdBasis3 i}

/-- Definitional unfolding of `lattice`. -/
theorem lattice_def (ε : ℝ) :
    lattice ε = {x | ∃ l : Fin 3 → ℤ, x = ∑ i : Fin 3, (ε * (l i : ℝ)) • stdBasis3 i} :=
  rfl

/-- `0` belongs to `lattice ε`. -/
theorem zero_mem_lattice (ε : ℝ) : (0 : EuclideanSpace ℝ (Fin 3)) ∈ lattice ε :=
  ⟨0, by simp⟩

/-- `lattice ε` is closed under vector addition. -/
theorem add_mem_lattice {ε : ℝ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ lattice ε) (hy : y ∈ lattice ε) : x + y ∈ lattice ε := by
  obtain ⟨lx, rfl⟩ := hx
  obtain ⟨ly, rfl⟩ := hy
  refine ⟨lx + ly, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Int.cast_add, mul_add, add_smul]

/-- The seven step vectors $\mathbf{s}(0), \ldots, \mathbf{s}(6)$ at time unit $\tau$ and speed
parameter $c$ ($\varepsilon = c \tau$). -/
noncomputable def stepVec (c τ : ℝ) (j : Fin 7) : EuclideanSpace ℝ (Fin 3) :=
  (c * τ) • ∑ k : Fin 3, (stepSign j k : ℝ) • stdBasis3 k

/-- Definitional unfolding of `stepVec`. -/
theorem stepVec_def (c τ : ℝ) (j : Fin 7) :
    stepVec c τ j = (c * τ) • ∑ k : Fin 3, (stepSign j k : ℝ) • stdBasis3 k :=
  rfl

@[simp, grind =]
theorem stepVec_apply (c τ : ℝ) (j : Fin 7) (k : Fin 3) :
    stepVec c τ j k = (c * τ) * (stepSign j k : ℝ) := by
  simp [stepVec_def, PiLp.smul_apply, Finset.sum_apply, stdBasis3_apply]

@[simp]
theorem stepVec_zero (c τ : ℝ) : stepVec c τ 0 = 0 := by
  ext k
  simp [stepSign, (posDir_ne_zero k).symm, (negDir_ne_zero k).symm]

@[simp]
theorem stepVec_posDir (c τ : ℝ) (i : Fin 3) :
    stepVec c τ (posDir i) = (c * τ) • stdBasis3 i := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp [stepSign, PiLp.smul_apply]
  · have hne : posDir i ≠ posDir k := fun h ↦ hki (posDir_injective h).symm
    simp [stepSign, hne, hki, PiLp.smul_apply]

@[simp]
theorem stepVec_negDir (c τ : ℝ) (i : Fin 3) :
    stepVec c τ (negDir i) = (-(c * τ)) • stdBasis3 i := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp [stepSign, (posDir_ne_negDir k k).symm, PiLp.smul_apply]
  · have hne : negDir i ≠ negDir k := fun h ↦ hki (negDir_injective h).symm
    simp [stepSign, hne, (posDir_ne_negDir k i).symm, hki, PiLp.smul_apply]

/-- Every step vector satisfies `‖stepVec c τ j‖ ^ 2 ≤ (c * τ) ^ 2`. -/
theorem norm_sq_stepVec_le (c τ : ℝ) (j : Fin 7) :
    ‖stepVec c τ j‖ ^ 2 ≤ (c * τ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases j
  · simp [stepVec_zero, sq_nonneg]
  all_goals
    simp only [stepVec_apply, stepSign, posDir, negDir, Fin.sum_univ_three, Fin.ext_iff]
    norm_num

/-- Every step vector lies on the lattice `lattice (c * τ)`. -/
theorem stepVec_mem_lattice (c τ : ℝ) (j : Fin 7) :
    stepVec c τ j ∈ lattice (c * τ) := by
  refine ⟨stepSign j, ?_⟩
  rw [stepVec_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]

/-- When `c ≠ 0` and `τ ≠ 0`, the seven step vectors are pairwise distinct. -/
theorem stepVec_injective {c τ : ℝ} (hc : c ≠ 0) (hτ : τ ≠ 0) :
    Function.Injective (stepVec c τ) := by
  intro a b hab
  apply stepSign_injective
  ext k
  have hk := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) hab
  simp only [stepVec_apply, mul_eq_mul_left_iff, mul_eq_zero] at hk
  rcases hk with hk | (rfl | rfl)
  · exact_mod_cast hk
  · exact absurd rfl hc
  · exact absurd rfl hτ

/-! ### Variance bound for step-valued random vectors -/

/-- Any random vector `X` taking values almost surely in `{stepVec c τ j | j : Fin 7}` satisfies
`traceVar X μ ≤ (c * τ) ^ 2`. -/
theorem traceVar_le_sq_of_mem_range_stepVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c τ : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 3)}
    (hXm : AEStronglyMeasurable X μ) (hX : ∀ᵐ ω ∂μ, X ω ∈ Set.range (stepVec c τ)) :
    traceVar X μ ≤ (c * τ) ^ 2 := by
  have hsq_ae : ∀ᵐ ω ∂μ, ‖X ω‖ ^ 2 ≤ (c * τ) ^ 2 := by
    filter_upwards [hX] with ω ⟨j, hj⟩
    rw [← hj]
    exact norm_sq_stepVec_le c τ j
  have hmem : MemLp X 2 μ := by
    refine MemLp.of_bound hXm |c * τ| ?_
    filter_upwards [hsq_ae] with ω hω
    simpa [Real.sqrt_sq_eq_abs] using Real.le_sqrt_of_sq_le hω
  have hsq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hXm).1 hmem
  have hcoord : ∀ i : Fin 3, MemLp (fun ω ↦ X ω i) 2 μ := fun i ↦ hmem.eval_piLp i
  have hcoord_sq : ∀ i : Fin 3, Integrable (fun ω ↦ (X ω i) ^ 2) μ := fun i ↦
    (hcoord i).integrable_sq
  calc
    traceVar X μ
      = ∑ i : Fin 3, Var[fun ω ↦ X ω i; μ] := traceVar_def X μ
    _ ≤ ∑ i : Fin 3, ∫ ω, (X ω i) ^ 2 ∂μ :=
        Finset.sum_le_sum fun i _ ↦ variance_le_expectation_sq (hcoord i).aestronglyMeasurable
    _ = ∫ ω, ∑ i : Fin 3, (X ω i) ^ 2 ∂μ :=
        (integral_finsetSum _ fun i _ ↦ hcoord_sq i).symm
    _ = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by simp_rw [← EuclideanSpace.real_norm_sq_eq]
    _ ≤ ∫ _ω, (c * τ) ^ 2 ∂μ := integral_mono_ae hsq (integrable_const _) hsq_ae
    _ = (c * τ) ^ 2 := by simp

/-! ### Step random vectors, particle walk, velocity, and acceleration -/

/-- The `n`-th step random vector $\mathbf{S}_n(\omega) = \mathbf{s}(\omega_n)$ on `ℕ → Fin 7`.
-/
noncomputable def stepRV (c τ : ℝ) (n : ℕ) (ω : ℕ → Fin 7) : EuclideanSpace ℝ (Fin 3) :=
  stepVec c τ (ω n)

/-- Definitional unfolding of `stepRV`. -/
theorem stepRV_def (c τ : ℝ) (n : ℕ) (ω : ℕ → Fin 7) :
    stepRV c τ n ω = stepVec c τ (ω n) :=
  rfl

/-- `stepRV c τ n` is measurable. -/
@[fun_prop]
theorem measurable_stepRV (c τ : ℝ) (n : ℕ) : Measurable (stepRV c τ n) :=
  (Measurable.of_discrete (f := stepVec c τ)).comp (measurable_pi_apply n)

/-- Every value of `stepRV c τ n` lies in `Set.range (stepVec c τ)`. -/
theorem stepRV_mem_range (c τ : ℝ) (n : ℕ) (ω : ℕ → Fin 7) :
    stepRV c τ n ω ∈ Set.range (stepVec c τ) :=
  ⟨ω n, rfl⟩

/-- Every value of `stepRV c τ n` lies on `lattice (c * τ)`. -/
theorem stepRV_mem_lattice (c τ : ℝ) (n : ℕ) (ω : ℕ → Fin 7) :
    stepRV c τ n ω ∈ lattice (c * τ) :=
  stepVec_mem_lattice c τ (ω n)

/-- `stepRV c τ n` belongs to $L^2(\mu)$ for any finite measure `μ`. -/
theorem memLp_stepRV (c τ : ℝ) (n : ℕ) (μ : Measure (ℕ → Fin 7)) [IsFiniteMeasure μ] :
    MemLp (stepRV c τ n) 2 μ := by
  refine MemLp.of_bound (measurable_stepRV c τ n).aestronglyMeasurable |c * τ| ?_
  filter_upwards with ω
  rw [stepRV_def]
  simpa [Real.sqrt_sq_eq_abs] using Real.le_sqrt_of_sq_le (norm_sq_stepVec_le c τ (ω n))

/-- `stepRV c τ n` is integrable for any finite measure `μ`. -/
theorem integrable_stepRV (c τ : ℝ) (n : ℕ) (μ : Measure (ℕ → Fin 7)) [IsFiniteMeasure μ] :
    Integrable (stepRV c τ n) μ :=
  (memLp_stepRV c τ n μ).integrable one_le_two

/-- The particle walk $\mathbf{R}_n(\omega) = \sum_{k < n} \mathbf{S}_k(\omega)$ on `ℕ → Fin 7`.
-/
noncomputable def particleWalk (c τ : ℝ) (n : ℕ) (ω : ℕ → Fin 7) : EuclideanSpace ℝ (Fin 3) :=
  ∑ k ∈ Finset.range n, stepRV c τ k ω

/-- Definitional unfolding of `particleWalk`. -/
theorem particleWalk_def (c τ : ℝ) (n : ℕ) (ω : ℕ → Fin 7) :
    particleWalk c τ n ω = ∑ k ∈ Finset.range n, stepRV c τ k ω :=
  rfl

@[simp]
theorem particleWalk_zero (c τ : ℝ) (ω : ℕ → Fin 7) : particleWalk c τ 0 ω = 0 := by
  simp [particleWalk_def]

/-- Inductive step relation `particleWalk c τ (n + 1) ω = particleWalk c τ n ω + stepRV c τ n ω`.
-/
theorem particleWalk_succ (c τ : ℝ) (n : ℕ) (ω : ℕ → Fin 7) :
    particleWalk c τ (n + 1) ω = particleWalk c τ n ω + stepRV c τ n ω := by
  simp [particleWalk_def, Finset.sum_range_succ]

/-- `particleWalk c τ n` is measurable. -/
@[fun_prop]
theorem measurable_particleWalk (c τ : ℝ) (n : ℕ) : Measurable (particleWalk c τ n) := by
  change Measurable fun ω ↦ ∑ k ∈ Finset.range n, stepRV c τ k ω
  exact Finset.measurable_sum _ fun k _ ↦ measurable_stepRV c τ k

/-- Every value of `particleWalk c τ n` lies on `lattice (c * τ)`. -/
theorem particleWalk_mem_lattice (c τ : ℝ) (n : ℕ) (ω : ℕ → Fin 7) :
    particleWalk c τ n ω ∈ lattice (c * τ) := by
  induction n with
  | zero => simpa using zero_mem_lattice (c * τ)
  | succ n ih =>
    rw [particleWalk_succ]
    exact add_mem_lattice ih (stepRV_mem_lattice c τ n ω)

/-- `particleWalk c τ n` belongs to $L^2(\mu)$ for any finite measure `μ`. -/
theorem memLp_particleWalk (c τ : ℝ) (n : ℕ) (μ : Measure (ℕ → Fin 7)) [IsFiniteMeasure μ] :
    MemLp (particleWalk c τ n) 2 μ := by
  have heq : particleWalk c τ n = ∑ k ∈ Finset.range n, stepRV c τ k := by
    ext ω
    simp [particleWalk_def]
  rw [heq]
  exact memLp_finsetSum' (Finset.range n) fun k _ ↦ memLp_stepRV c τ k μ

/-- `particleWalk c τ n` is integrable for any finite measure `μ`. -/
theorem integrable_particleWalk (c τ : ℝ) (n : ℕ) (μ : Measure (ℕ → Fin 7)) [IsFiniteMeasure μ] :
    Integrable (particleWalk c τ n) μ :=
  (memLp_particleWalk c τ n μ).integrable one_le_two

/-- When `c ≠ 0` and `τ ≠ 0`, `{ω | stepRV c τ n ω = stepVec c τ j} = hyperplane n j`. -/
theorem preimage_stepRV_singleton {c τ : ℝ} (hc : c ≠ 0) (hτ : τ ≠ 0) (n : ℕ) (j : Fin 7) :
    {ω : ℕ → Fin 7 | stepRV c τ n ω = stepVec c τ j} = hyperplane n j := by
  ext ω
  simp only [Set.mem_ofPred_eq, mem_hyperplane_iff, stepRV_def]
  exact (stepVec_injective hc hτ).eq_iff

/-- Under `trajProbMeasure p`, `stepRV c τ n` takes value `stepVec c τ j` with probability
`ENNReal.ofReal (p n j)` whenever `0 < c` and `0 < τ`. -/
theorem trajProbMeasure_stepRV_eq (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (n : ℕ) (j : Fin 7) :
    trajProbMeasure p hp_nonneg hp_sum {ω | stepRV c τ n ω = stepVec c τ j} =
      ENNReal.ofReal (p n j) := by
  rw [preimage_stepRV_singleton hc.ne' hτ.ne' n j, trajProbMeasure_hyperplane]

/-- Real-valued step distribution: `P.real {ω | stepRV c τ n ω = stepVec c τ j} = p n j`
whenever `0 < c` and `0 < τ`. -/
theorem trajProbMeasure_real_stepRV_eq (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (n : ℕ) (j : Fin 7) :
    (trajProbMeasure p hp_nonneg hp_sum).real {ω | stepRV c τ n ω = stepVec c τ j} = p n j := by
  rw [preimage_stepRV_singleton hc.ne' hτ.ne' n j, trajProbMeasure_real_hyperplane]

/-- The step random vectors `stepRV c τ n` (`n : ℕ`) are mutually independent under
`trajProbMeasure p hp_nonneg hp_sum`. -/
theorem iIndepFun_stepRV (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c τ : ℝ) :
    ProbabilityTheory.iIndepFun (stepRV c τ) (trajProbMeasure p hp_nonneg hp_sum) := by
  have hcoord : ProbabilityTheory.iIndepFun (fun n (ω : ℕ → Fin 7) ↦ ω n)
      (trajProbMeasure p hp_nonneg hp_sum) := by
    rw [trajProbMeasure_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi _
  exact hcoord.comp (fun _ ↦ stepVec c τ) fun _ ↦ Measurable.of_discrete

/-- Variance bound for the `n`-step walk: `traceVar (particleWalk c τ n) P ≤ n * (c * τ)^2`. -/
theorem traceVar_particleWalk_le (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c τ : ℝ) (n : ℕ) :
    traceVar (particleWalk c τ n) (trajProbMeasure p hp_nonneg hp_sum) ≤
      (n : ℝ) * (c * τ) ^ 2 := by
  let P := trajProbMeasure p hp_nonneg hp_sum
  have hsum := traceVar_sum_of_iIndepFun (fun k ↦ memLp_stepRV c τ k P)
    (iIndepFun_stepRV p hp_nonneg hp_sum c τ) n
  have hstep : ∀ k : ℕ, traceVar (stepRV c τ k) P ≤ (c * τ) ^ 2 := fun k ↦
    traceVar_le_sq_of_mem_range_stepVec (measurable_stepRV c τ k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ stepRV_mem_range c τ k ω)
  calc
    traceVar (particleWalk c τ n) P
      = ∑ k ∈ Finset.range n, traceVar (stepRV c τ k) P := hsum
    _ ≤ ∑ _k ∈ Finset.range n, (c * τ) ^ 2 := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (n : ℝ) * (c * τ) ^ 2 := by simp [nsmul_eq_mul]

/-- Expectation of `stepRV c τ n` as a weighted sum over the seven step vectors. -/
theorem integral_stepRV (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c τ : ℝ) (n : ℕ) :
    (∫ ω, stepRV c τ n ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
      ∑ j : Fin 7, p n j • stepVec c τ j := by
  have hm : Measurable (fun ω : ℕ → Fin 7 ↦ ω n) := measurable_pi_apply n
  have hfm : AEStronglyMeasurable (stepVec c τ)
      ((trajProbMeasure p hp_nonneg hp_sum).map (fun ω : ℕ → Fin 7 ↦ ω n)) :=
    (Measurable.of_discrete (f := stepVec c τ)).aestronglyMeasurable
  change (∫ ω, stepVec c τ (ω n) ∂(trajProbMeasure p hp_nonneg hp_sum)) = _
  rw [← integral_map hm.aemeasurable hfm, trajProbMeasure_def, Measure.infinitePi_map_eval,
    PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toReal_stepPMF]

/-- Coordinate form for the expectation of `stepRV c τ n`:
`E[S_n] = (c * τ) • ∑ i : Fin 3, (p n (posDir i) - p n (negDir i)) • stdBasis3 i`. -/
theorem integral_stepRV_eq_sum (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c τ : ℝ) (n : ℕ) :
    (∫ ω, stepRV c τ n ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
      (c * τ) • ∑ i : Fin 3, (p n (posDir i) - p n (negDir i)) • stdBasis3 i := by
  rw [integral_stepRV, sum_fin7]
  simp only [stepVec_zero, smul_zero, stepVec_posDir, stepVec_negDir]
  ext k
  fin_cases k <;> simp [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply] <;> ring

/-- Linearity of expectation for the particle walk: `E[R_n] = ∑ k < n, E[S_k]`. -/
theorem integral_particleWalk_eq_sum (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c τ : ℝ) (n : ℕ) :
    (∫ ω, particleWalk c τ n ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
      ∑ k ∈ Finset.range n, ∫ ω, stepRV c τ k ω ∂(trajProbMeasure p hp_nonneg hp_sum) := by
  change (∫ ω, ∑ k ∈ Finset.range n, stepRV c τ k ω ∂(trajProbMeasure p hp_nonneg hp_sum)) = _
  exact integral_finsetSum _ fun k _ ↦
    integrable_stepRV c τ k (trajProbMeasure p hp_nonneg hp_sum)

/-- Discrete velocity of the particle at step `n` (time `n * τ`): `v(n) = (1 / τ) • E[S_n]`. -/
noncomputable def velocity (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c τ : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / τ) • ∫ ω, stepRV c τ n ω ∂(trajProbMeasure p hp_nonneg hp_sum)

/-- Definitional unfolding of `velocity`. -/
theorem velocity_def (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c τ : ℝ) (n : ℕ) :
    velocity p hp_nonneg hp_sum c τ n =
      (1 / τ) • ∫ ω, stepRV c τ n ω ∂(trajProbMeasure p hp_nonneg hp_sum) :=
  rfl

/-- Discrete acceleration of the particle at step `n` (time `n * τ`):
`a(n) = (1 / τ) • (v(n + 1) - v(n))`. -/
noncomputable def acceleration (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c τ : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / τ) • (velocity p hp_nonneg hp_sum c τ (n + 1) - velocity p hp_nonneg hp_sum c τ n)

/-- Definitional unfolding of `acceleration`. -/
theorem acceleration_def (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c τ : ℝ) (n : ℕ) :
    acceleration p hp_nonneg hp_sum c τ n =
      (1 / τ) • (velocity p hp_nonneg hp_sum c τ (n + 1) - velocity p hp_nonneg hp_sum c τ n) :=
  rfl

/-- Coordinate expansion of velocity:
`v(n) = ((c * τ) / τ) • ∑ i, (p n (posDir i) - p n (negDir i)) • e_i`. -/
theorem velocity_eq_sum (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c τ : ℝ) (n : ℕ) :
    velocity p hp_nonneg hp_sum c τ n =
      ((c * τ) / τ) • ∑ i : Fin 3, (p n (posDir i) - p n (negDir i)) • stdBasis3 i := by
  rw [velocity_def, integral_stepRV_eq_sum, smul_smul, one_div, inv_mul_eq_div]

/-- Simplified coordinate expansion of velocity when `τ ≠ 0`:
`v(n) = c • ∑ i, (p n (posDir i) - p n (negDir i)) • e_i`. -/
theorem velocity_eq_c_smul (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (n : ℕ) :
    velocity p hp_nonneg hp_sum c τ n =
      c • ∑ i : Fin 3, (p n (posDir i) - p n (negDir i)) • stdBasis3 i := by
  rw [velocity_eq_sum, mul_div_cancel_right₀ c hτ]

/-- Step expectation expressed via velocity when `τ ≠ 0`: `E[S_n] = τ • v(n)`. -/
theorem integral_stepRV_eq_tau_smul_velocity (p : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
    (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (n : ℕ) :
    (∫ ω, stepRV c τ n ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
      τ • velocity p hp_nonneg hp_sum c τ n := by
  rw [velocity_def, smul_smul, one_div, mul_inv_cancel₀ hτ, one_smul]

end Papers.arxiv_2203_01390
