module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2204_08660.BetheLattice
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ResolventCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Anderson Operators, Spectral Measure, and Integrated Density of States

Formalization of the random Anderson Hamiltonian $H^\omega = \Delta + \lambda V^\omega$ on the
Bethe lattice $\mathbb{B}$, its finite-volume restrictions
$H^\omega_L = \Delta_L + \lambda V^\omega_L$
on $\ell^2(\Lambda_L)$, Green's functions $G^\omega_L(z; n_1, n_2)$ and $G^\omega(z; n_1, n_2)$,
the spectral projection-valued measure $E_{H^\omega}$, the density of states measure $\nu$, and
the integrated density of states $\mathcal{N}(E)$ for `arXiv:2204.08660` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_08660.andersonSpace`, `Papers.arxiv_2204_08660.andersonMeasure`,
  `Papers.arxiv_2204_08660.finiteBallMeasure`: product probability spaces and finite-ball
  marginals, with almost-everywhere boundedness under compact support.
* `Papers.arxiv_2204_08660.potentialOp`, `Papers.arxiv_2204_08660.finitePotentialOp`,
  `Papers.arxiv_2204_08660.andersonOp`, `Papers.arxiv_2204_08660.finiteAndersonOp`:
  multiplication potentials and self-adjoint Anderson Hamiltonians on $\ell^2(\mathbb{B})$ and
  $\ell^2(\Lambda_L)$.
* `Papers.arxiv_2204_08660.greenOp`, `Papers.arxiv_2204_08660.finiteResolventExt`,
  `Papers.arxiv_2204_08660.finiteGreen`, `Papers.arxiv_2204_08660.greensFull`:
  operator resolvents $(A - z)^{-1}$ and Green's function matrix elements.
* `Papers.arxiv_2204_08660.dosMeasure`, `Papers.arxiv_2204_08660.ids`,
  `Papers.arxiv_2204_08660.resolventTransform_realSpectralPVM_diag`,
  `Papers.arxiv_2204_08660.resolventTransform_dosMeasure_eq`: density of states measure $\nu$,
  integrated density of states $\mathcal{N}(E)$, spectral resolvent identity via
  `ContinuousLinearMap.realSpectralPVM`, and representation of the Stieltjes transform as
  $\mathbb{E}[G^\omega(z; 0, 0)]$.

## Source correspondence

* Section 1 of `main.tex` ($\Omega$, $\mathbb{P}$, $V^\omega$,
  $H^\omega$, $H^\omega_L$, $\nu$, $\mathcal{N}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### Product Probability Space and Compact Support -/

section ProbabilitySpace

/-- Sample space $\Omega = \mathbb{R}^B$ of real-valued random potentials. -/
abbrev andersonSpace (B : Type*) : Type _ := B → ℝ

/-- Infinite-product probability measure $\mathbb{P} = \bigotimes_{n \in B} \mu$ on
`andersonSpace B`. -/
noncomputable def andersonMeasure (B : Type*) (μ : Measure ℝ) :
    Measure (andersonSpace B) :=
  Measure.infinitePi fun _ : B ↦ μ

/-- Definitional unfolding for `andersonMeasure`. -/
theorem andersonMeasure_def (B : Type*) (μ : Measure ℝ) :
    andersonMeasure B μ = Measure.infinitePi fun _ : B ↦ μ := by
  rfl

instance instIsProbabilityMeasureAndersonMeasure (B : Type*) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (andersonMeasure B μ) := by
  rw [andersonMeasure_def]
  infer_instance

/-- Finite-volume product probability measure on `s → ℝ` for a finite vertex subset `s`. -/
noncomputable def finiteBallMeasure (B : Type*) (s : Finset B) (μs : s → Measure ℝ) :
    Measure (s → ℝ) :=
  Measure.pi μs

/-- Definitional unfolding for `finiteBallMeasure`. -/
theorem finiteBallMeasure_def (B : Type*) (s : Finset B) (μs : s → Measure ℝ) :
    finiteBallMeasure B s μs = Measure.pi μs := by
  rfl

instance instIsProbabilityMeasureFiniteBallMeasure (B : Type*) (s : Finset B)
    (μs : s → Measure ℝ) [∀ i, IsProbabilityMeasure (μs i)] :
    IsProbabilityMeasure (finiteBallMeasure B s μs) := by
  rw [finiteBallMeasure_def]
  infer_instance

/-- Restricting `andersonMeasure B μ` to a finite vertex subset `s` yields `finiteBallMeasure`. -/
theorem andersonMeasure_map_restrict (B : Type*) (s : Finset B) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    (andersonMeasure B μ).map s.restrict = finiteBallMeasure B s (fun _ ↦ μ) := by
  rw [andersonMeasure_def, finiteBallMeasure_def]
  exact Measure.infinitePi_map_restrict (fun _ : B ↦ μ)

/-- Expectation of a function factoring through `s.restrict` under an infinite product measure
equals the expectation under `finiteBallMeasure`. -/
theorem integral_comp_restrict_infinitePi {B E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset B) (μs : B → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)]
    {f : (s → ℝ) → E} (hf : AEStronglyMeasurable f (finiteBallMeasure B s fun i ↦ μs i.1)) :
    ∫ ω, f (s.restrict ω) ∂(Measure.infinitePi μs) =
      ∫ x, f x ∂(finiteBallMeasure B s fun i ↦ μs i.1) := by
  have hm : AEMeasurable s.restrict (Measure.infinitePi μs) :=
    (Finset.measurable_restrict s).aemeasurable
  have hmap : (Measure.infinitePi μs).map s.restrict = finiteBallMeasure B s fun i ↦ μs i.1 := by
    rw [finiteBallMeasure_def]
    exact Measure.infinitePi_map_restrict μs
  rw [← hmap, integral_map hm (hmap ▸ hf)]

/-- Expectation of a function factoring through `s.restrict` under `andersonMeasure B μ`. -/
theorem integral_comp_restrict_andersonMeasure {B E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset B) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : (s → ℝ) → E} (hf : AEStronglyMeasurable f (finiteBallMeasure B s fun _ ↦ μ)) :
    ∫ ω, f (s.restrict ω) ∂(andersonMeasure B μ) =
      ∫ x, f x ∂(finiteBallMeasure B s fun _ ↦ μ) := by
  exact integral_comp_restrict_infinitePi s (fun _ ↦ μ) hf

/-- If `μ (Set.Icc (-R) R)ᶜ = 0`, then `|x| ≤ R` holds `μ`-almost everywhere. -/
theorem ae_abs_le_of_compl_Icc_eq_zero {μ : Measure ℝ} {R : ℝ}
    (hμ : μ (Set.Icc (-R) R)ᶜ = 0) : ∀ᵐ x ∂μ, |x| ≤ R := by
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc (-R) R := by
    rw [ae_iff]
    exact hμ
  exact hmem.mono fun x hx ↦ abs_le.mpr hx

/-- A measure with compact support is `a.e.` supported on `[-R, R]` for some `R ≥ 0`. -/
theorem exists_ae_abs_le_of_isCompact_support {μ : Measure ℝ}
    (hcomp : IsCompact (μ.support)) : ∃ R ≥ 0, ∀ᵐ x ∂μ, |x| ≤ R := by
  obtain ⟨r, hr⟩ := hcomp.isBounded.subset_ball 0
  refine ⟨max r 0, le_max_right r 0, ?_⟩
  filter_upwards [Measure.support_mem_ae] with x hx
  have hlt : |x| < r := by simpa [Real.dist_eq] using hr hx
  exact hlt.le.trans (le_max_left r 0)

/-- When `B` is countable and `|x| ≤ R` holds `μ`-a.e., every coordinate satisfies `|ω n| ≤ R`
almost surely under `andersonMeasure B μ`. -/
theorem ae_forall_abs_le_andersonMeasure {B : Type*} [Countable B] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {R : ℝ} (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) :
    ∀ᵐ ω ∂(andersonMeasure B μ), ∀ n : B, |ω n| ≤ R := by
  rw [andersonMeasure_def, ae_all_iff]
  intro n
  exact (measurePreserving_eval_infinitePi (fun _ : B ↦ μ) n).quasiMeasurePreserving.ae hsupp

/-- Under compact support of `μ` and countability of `B`, potentials are almost surely uniformly
bounded on `B`. -/
theorem ae_exists_bound_andersonMeasure {B : Type*} [Countable B] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {R : ℝ} (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) :
    ∀ᵐ ω ∂(andersonMeasure B μ), ∃ R' : ℝ, ∀ n : B, |ω n| ≤ R' :=
  (ae_forall_abs_le_andersonMeasure hsupp).mono fun _ h ↦ ⟨R, h⟩

/-- The set of globally bounded potentials on a countable vertex set `B` is measurable. -/
theorem measurableSet_boundedPotentials (B : Type*) [Countable B] :
    MeasurableSet {ω : andersonSpace B | ∃ R : ℝ, ∀ n : B, |ω n| ≤ R} := by
  have heq : {ω : andersonSpace B | ∃ R : ℝ, ∀ n : B, |ω n| ≤ R} =
      ⋃ k : ℕ, ⋂ n : B, {ω : andersonSpace B | |ω n| ≤ (k : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨R, hR⟩
      obtain ⟨k, hk⟩ := exists_nat_ge R
      exact ⟨k, fun n ↦ (hR n).trans hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, hk⟩
  rw [heq]
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun n ↦ ?_
  exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply n)) measurable_const

end ProbabilitySpace

/-! ### Multiplication Potential, Anderson Hamiltonian, and Resolvents -/

section Operators

private lemma potentialOp_sum_sq_le {α : Type*} (ω : α → ℝ) {R : ℝ}
    (hω : ∀ n : α, |ω n| ≤ R) (u : L2 α) (s : Finset α) :
    ∑ n ∈ s, ‖(ω n : ℂ) * u n‖ ^ (2 : ℝ≥0∞).toReal ≤ (R * ‖u‖) ^ (2 : ℝ≥0∞).toReal := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have hpoint : ∀ n : α, ‖(ω n : ℂ) * u n‖ ^ (2 : ℝ) ≤ R ^ 2 * ‖u n‖ ^ (2 : ℝ) := fun n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_two, Real.rpow_two, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hω n) 2) (sq_nonneg _)
  have hle := lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u s
  rw [h2] at hle
  calc ∑ n ∈ s, ‖(ω n : ℂ) * u n‖ ^ (2 : ℝ)
      ≤ ∑ n ∈ s, R ^ 2 * ‖u n‖ ^ (2 : ℝ) := Finset.sum_le_sum fun n _ ↦ hpoint n
    _ = R ^ 2 * ∑ n ∈ s, ‖u n‖ ^ (2 : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ R ^ 2 * ‖u‖ ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hle (sq_nonneg R)
    _ = (R * ‖u‖) ^ (2 : ℝ) := by rw [Real.rpow_two, Real.rpow_two, mul_pow]

/-- Multiplication operator $(V^\omega u)(n) = \omega_n u(n)$ on $\ell^2(\alpha)$ for any
bounded real-valued function $\omega : \alpha \to \mathbb{R}$. -/
noncomputable def potentialOp {α : Type*} (ω : α → ℝ)
    (hω : ∃ R : ℝ, ∀ n : α, |ω n| ≤ R) : L2 α →L[ℂ] L2 α :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun n ↦ (ω n : ℂ) * u n, by
          let R := max (Classical.choose hω) 0
          have hbound : ∀ n : α, |ω n| ≤ R := fun n ↦
            (Classical.choose_spec hω n).trans (le_max_left _ _)
          exact memℓp_gen' (potentialOp_sum_sq_le ω hbound u)⟩
      map_add' := fun u v ↦ by
        ext n
        change (ω n : ℂ) * (u n + v n) = (ω n : ℂ) * u n + (ω n : ℂ) * v n
        ring
      map_smul' := fun c u ↦ by
        ext n
        change (ω n : ℂ) * (c * u n) = c * ((ω n : ℂ) * u n)
        ring }
    (max (Classical.choose hω) 0)
    (by
      intro u
      let R := max (Classical.choose hω) 0
      have hR : 0 ≤ R := le_max_right _ _
      have hbound : ∀ n : α, |ω n| ≤ R := fun n ↦
        (Classical.choose_spec hω n).trans (le_max_left _ _)
      exact lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hR (norm_nonneg u))
        (potentialOp_sum_sq_le ω hbound u))

@[simp]
theorem potentialOp_apply {α : Type*} (ω : α → ℝ) (hω : ∃ R : ℝ, ∀ n : α, |ω n| ≤ R)
    (u : L2 α) (n : α) :
    potentialOp ω hω u n = (ω n : ℂ) * u n := by
  simp [potentialOp]

/-- `potentialOp` is independent of the boundedness witness. -/
theorem potentialOp_congr_proof {α : Type*} (ω : α → ℝ)
    (h₁ h₂ : ∃ R : ℝ, ∀ n : α, |ω n| ≤ R) :
    potentialOp ω h₁ = potentialOp ω h₂ := by
  ext u n
  simp

/-- If `|ω n| ≤ R` for all `n` and `0 ≤ R`, then `‖potentialOp ω hω‖ ≤ R`. -/
theorem norm_potentialOp_le {α : Type*} (ω : α → ℝ) (hω : ∃ R : ℝ, ∀ n : α, |ω n| ≤ R)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ n : α, |ω n| ≤ R) :
    ‖potentialOp ω hω‖ ≤ R := by
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun u ↦ ?_
  refine lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hR (norm_nonneg u)) fun s ↦ ?_
  simpa [potentialOp_apply] using potentialOp_sum_sq_le ω hbound u s

/-- The multiplication operator `potentialOp ω hω` is self-adjoint. -/
theorem isSelfAdjoint_potentialOp {α : Type*} (ω : α → ℝ)
    (hω : ∃ R : ℝ, ∀ n : α, |ω n| ≤ R) : IsSelfAdjoint (potentialOp ω hω) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun m ↦ ?_
  refine ContinuousLinearMap.ext fun c ↦ lp.ext (funext fun n ↦ ?_)
  have hs : lp.single (E := fun _ : α ↦ ℂ) 2 m c = c • delta α m := by
    ext j
    simp [lp.single_apply, delta_apply, Pi.single_apply]
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, hs, map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  have h1 : (ContinuousLinearMap.adjoint (potentialOp ω hω) (delta α m)) n =
      starRingEnd ℂ (potentialOp ω hω (delta α n) m) := by
    calc (ContinuousLinearMap.adjoint (potentialOp ω hω) (delta α m)) n
        = ⟪delta α n, ContinuousLinearMap.adjoint (potentialOp ω hω) (delta α m)⟫_ℂ :=
          (inner_delta_left α n _).symm
      _ = ⟪potentialOp ω hω (delta α n), delta α m⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = starRingEnd ℂ (potentialOp ω hω (delta α n) m) := inner_delta_right α m _
  rw [h1, potentialOp_apply, potentialOp_apply, map_mul, Complex.conj_ofReal]
  by_cases hmn : m = n
  · subst hmn; simp [delta_apply]
  · have hnm : n ≠ m := Ne.symm hmn
    simp [delta_apply, hmn, hnm]

/-- `potentialOp` commutes with the ball projection `ballProj G origin L`. -/
theorem potentialOp_ballProj {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) (ω : B → ℝ) (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) (u : L2 B) :
    potentialOp ω hω (ballProj G origin L u) = ballProj G origin L (potentialOp ω hω u) := by
  ext n
  simp only [potentialOp_apply, ballProj_apply]
  split_ifs <;> ring

private lemma tuple_bounded {ι : Type*} [Finite ι] (x : ι → ℝ) :
    ∃ R : ℝ, ∀ i : ι, |x i| ≤ R := by
  cases nonempty_fintype ι
  exact ⟨∑ k : ι, |x k|, fun i ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ i)⟩

/-- Finite-volume multiplication operator on $\ell^2(\Lambda_L)$ determined by a tuple of
site potentials `x : ballVertices G origin L → ℝ`. -/
noncomputable def finitePotentialOpOfTuple {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) (x : ↥(ballVertices G origin L) → ℝ) :
    L2Ball G origin L →L[ℂ] L2Ball G origin L :=
  potentialOp x (tuple_bounded x)

@[simp]
theorem finitePotentialOpOfTuple_apply {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) (x : ↥(ballVertices G origin L) → ℝ)
    (v : L2Ball G origin L) (n : ↥(ballVertices G origin L)) :
    finitePotentialOpOfTuple G origin L x v n = (x n : ℂ) * v n := by
  exact potentialOp_apply x (tuple_bounded x) v n

/-- Continuity of `finitePotentialOpOfTuple` in the finite tuple `x`. -/
theorem continuous_finitePotentialOpOfTuple {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) :
    Continuous (finitePotentialOpOfTuple G origin L) := by
  let f : (↥(ballVertices G origin L) → ℝ) →ₗ[ℝ]
      (L2Ball G origin L →L[ℂ] L2Ball G origin L) :=
    { toFun := finitePotentialOpOfTuple G origin L
      map_add' := fun x y ↦ by ext v n; simp [add_mul]
      map_smul' := fun c x ↦ by ext v n; simp [mul_assoc] }
  exact f.continuous_of_finiteDimensional

/-- `finitePotentialOpOfTuple` is self-adjoint for every tuple `x`. -/
theorem isSelfAdjoint_finitePotentialOpOfTuple {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) (x : ↥(ballVertices G origin L) → ℝ) :
    IsSelfAdjoint (finitePotentialOpOfTuple G origin L x) := by
  exact isSelfAdjoint_potentialOp x (tuple_bounded x)

/-- The finite-volume potential operator $V^\omega_L$ on $\ell^2(\Lambda_L)$. -/
noncomputable def finitePotentialOp {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) (ω : B → ℝ) :
    L2Ball G origin L →L[ℂ] L2Ball G origin L :=
  finitePotentialOpOfTuple G origin L ((ballVertices G origin L).restrict ω)

@[simp]
theorem finitePotentialOp_apply {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) (ω : B → ℝ) (v : L2Ball G origin L)
    (n : ↥(ballVertices G origin L)) :
    finitePotentialOp G origin L ω v n = (ω n.1 : ℂ) * v n := by
  simp [finitePotentialOp]

/-- `finitePotentialOp` is self-adjoint for every `ω : B → ℝ`. -/
theorem isSelfAdjoint_finitePotentialOp {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) (ω : B → ℝ) :
    IsSelfAdjoint (finitePotentialOp G origin L ω) := by
  exact isSelfAdjoint_finitePotentialOpOfTuple G origin L _

/-- Infinite-volume Anderson Hamiltonian $H^\omega = \Delta + \lambda V^\omega$ on
$\ell^2(B)$ for a globally bounded potential $\omega$. -/
noncomputable def andersonOp {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (ω : B → ℝ)
    (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) : L2 B →L[ℂ] L2 B :=
  graphLaplacian G hd + (lam : ℂ) • potentialOp ω hω

/-- Definitional unfolding for `andersonOp`. -/
theorem andersonOp_def {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (ω : B → ℝ)
    (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) :
    andersonOp G hd lam ω hω = graphLaplacian G hd + (lam : ℂ) • potentialOp ω hω := by
  rfl

@[simp]
theorem andersonOp_apply {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (ω : B → ℝ)
    (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) (u : L2 B) (n : B) :
    andersonOp G hd lam ω hω u n =
      (∑ k ∈ G.neighborFinset n, u k) + (lam : ℂ) * (ω n : ℂ) * u n := by
  rw [andersonOp_def, add_apply, smul_apply, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, graphLaplacian_apply,
    potentialOp_apply, mul_assoc]

/-- `andersonOp` is independent of the boundedness witness. -/
theorem andersonOp_congr_proof {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (ω : B → ℝ)
    (h₁ h₂ : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) :
    andersonOp G hd lam ω h₁ = andersonOp G hd lam ω h₂ := by
  simp [andersonOp_def, potentialOp_congr_proof ω h₁ h₂]

private lemma isSelfAdjoint_real_smul_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℝ) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint ((r : ℂ) • T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ((ContinuousLinearMap.eq_adjoint_iff ((r : ℂ) • T) ((r : ℂ) • T)).mpr fun x y ↦ ?_).symm
  rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.isSelfAdjoint_iff'.mp hT]

/-- `andersonOp` is self-adjoint. -/
theorem isSelfAdjoint_andersonOp {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (ω : B → ℝ)
    (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) : IsSelfAdjoint (andersonOp G hd lam ω hω) := by
  rw [andersonOp_def]
  exact (isSelfAdjoint_graphLaplacian G hd).add
    (isSelfAdjoint_real_smul_clm lam (isSelfAdjoint_potentialOp ω hω))

/-- Norm bound `‖andersonOp G hd lam ω hω‖ ≤ (K + 1) + |lam| * R` when `|ω n| ≤ R` everywhere. -/
theorem norm_andersonOp_le {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (ω : B → ℝ)
    (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ n : B, |ω n| ≤ R) :
    ‖andersonOp G hd lam ω hω‖ ≤ ((K : ℝ) + 1) + |lam| * R := by
  rw [andersonOp_def]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add (norm_graphLaplacian_le G hd) ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_potentialOp_le ω hω hR hbound) (abs_nonneg lam)

/-- Finite-volume Anderson Hamiltonian $H^\omega_L = \Delta_L + \lambda V^\omega_L$ determined
by a finite tuple `x : ballVertices G origin L → ℝ`. -/
noncomputable def finiteAndersonOpOfTuple {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (x : ↥(ballVertices G origin L) → ℝ) : L2Ball G origin L →L[ℂ] L2Ball G origin L :=
  finiteLaplacian G hd origin L + (lam : ℂ) • finitePotentialOpOfTuple G origin L x

/-- Definitional unfolding for `finiteAndersonOpOfTuple`. -/
theorem finiteAndersonOpOfTuple_def {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (x : ↥(ballVertices G origin L) → ℝ) :
    finiteAndersonOpOfTuple G hd origin lam L x =
      finiteLaplacian G hd origin L + (lam : ℂ) • finitePotentialOpOfTuple G origin L x := by
  rfl

/-- `finiteAndersonOpOfTuple` is self-adjoint. -/
theorem isSelfAdjoint_finiteAndersonOpOfTuple {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (x : ↥(ballVertices G origin L) → ℝ) :
    IsSelfAdjoint (finiteAndersonOpOfTuple G hd origin lam L x) := by
  rw [finiteAndersonOpOfTuple_def]
  exact (isSelfAdjoint_finiteLaplacian G hd origin L).add
    (isSelfAdjoint_real_smul_clm lam (isSelfAdjoint_finitePotentialOpOfTuple G origin L x))

/-- Continuity of `finiteAndersonOpOfTuple` in the finite tuple `x`. -/
theorem continuous_finiteAndersonOpOfTuple {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) : Continuous (finiteAndersonOpOfTuple G hd origin lam L) := by
  exact (continuous_const (y := finiteLaplacian G hd origin L)).add
    ((continuous_finitePotentialOpOfTuple G origin L).const_smul (lam : ℂ))

/-- Finite-volume Anderson Hamiltonian $H^\omega_L = \Delta_L + \lambda V^\omega_L$ on
$\ell^2(\Lambda_L)$. -/
noncomputable def finiteAndersonOp {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) : L2Ball G origin L →L[ℂ] L2Ball G origin L :=
  finiteAndersonOpOfTuple G hd origin lam L ((ballVertices G origin L).restrict ω)

/-- Definitional unfolding for `finiteAndersonOp`. -/
theorem finiteAndersonOp_def {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) :
    finiteAndersonOp G hd origin lam L ω =
      finiteLaplacian G hd origin L + (lam : ℂ) • finitePotentialOp G origin L ω := by
  rfl

/-- `finiteAndersonOp` expressed via `finiteAndersonOpOfTuple` and restriction to `ballVertices`. -/
theorem finiteAndersonOp_eq_ofTuple {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) :
    finiteAndersonOp G hd origin lam L ω =
      finiteAndersonOpOfTuple G hd origin lam L ((ballVertices G origin L).restrict ω) := by
  rfl

@[simp]
theorem finiteAndersonOp_apply {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) (v : L2Ball G origin L) (m : ↥(ballVertices G origin L)) :
    finiteAndersonOp G hd origin lam L ω v m =
      (∑ k ∈ G.neighborFinset m.1, if h : k ∈ ballVertices G origin L then v ⟨k, h⟩ else 0) +
        (lam : ℂ) * (ω m.1 : ℂ) * v m := by
  rw [finiteAndersonOp_def, add_apply, smul_apply,
    lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    finiteLaplacian_apply, finitePotentialOp_apply, mul_assoc]

/-- `finiteAndersonOp` is self-adjoint for every `ω : B → ℝ`. -/
theorem isSelfAdjoint_finiteAndersonOp {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) :
    IsSelfAdjoint (finiteAndersonOp G hd origin lam L ω) := by
  rw [finiteAndersonOp_eq_ofTuple]
  exact isSelfAdjoint_finiteAndersonOpOfTuple G hd origin lam L _

/-- Operator resolvent $(A - z)^{-1}$ with the paper's sign convention, defined as
`-resolvent A z`. -/
noncomputable def greenOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  -_root_.resolvent A z

/-- Definitional unfolding for `greenOp`. -/
theorem greenOp_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) (z : ℂ) :
    greenOp A z = -_root_.resolvent A z := by
  rfl

/-- Every non-real scalar lies in the complex resolvent set of a bounded self-adjoint operator. -/
theorem mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z.im ≠ 0) : z ∈ resolventSet ℂ A := by
  by_contra h
  exact hz (hA.im_eq_zero_of_mem_spectrum h)

private lemma ring_inverse_neg {R : Type*} [Ring R] (x : R) :
    Ring.inverse (-x) = -Ring.inverse x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [← Units.val_neg, Ring.inverse_unit, Ring.inverse_unit, inv_neg, Units.val_neg]
  · have hnx : ¬IsUnit (-x) := fun h ↦ hx (neg_neg x ▸ h.neg)
    rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hnx, neg_zero]

/-- `greenOp A z` equals `Ring.inverse (A - z • 1)`. -/
theorem greenOp_eq_ringInverse {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) (z : ℂ) :
    greenOp A z = Ring.inverse (A - z • 1) := by
  have hsub : z • (1 : H →L[ℂ] H) - A = -(A - z • 1) := by abel
  rw [greenOp_def, _root_.resolvent, Algebra.algebraMap_eq_smul_one, hsub, ring_inverse_neg,
    neg_neg]

/-- Left-multiplying `greenOp A z` by `A - z • 1` yields `1` on the resolvent set. -/
theorem sub_smul_mul_greenOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A : H →L[ℂ] H} {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    (A - z • 1) * greenOp A z = 1 := by
  have hu : IsUnit (A - z • (1 : H →L[ℂ] H)) := by
    rw [show A - z • (1 : H →L[ℂ] H) = -(algebraMap ℂ (H →L[ℂ] H) z - A) by
      rw [Algebra.algebraMap_eq_smul_one]; abel]
    exact (spectrum.mem_resolventSet_iff.mp hz).neg
  rw [greenOp_eq_ringInverse]
  exact Ring.mul_inverse_cancel _ hu

/-- Right-multiplying `greenOp A z` by `A - z • 1` yields `1` on the resolvent set. -/
theorem greenOp_mul_sub_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A : H →L[ℂ] H} {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    greenOp A z * (A - z • 1) = 1 := by
  have hu : IsUnit (A - z • (1 : H →L[ℂ] H)) := by
    rw [show A - z • (1 : H →L[ℂ] H) = -(algebraMap ℂ (H →L[ℂ] H) z - A) by
      rw [Algebra.algebraMap_eq_smul_one]; abel]
    exact (spectrum.mem_resolventSet_iff.mp hz).neg
  rw [greenOp_eq_ringInverse]
  exact Ring.inverse_mul_cancel _ hu

/-- Pointwise inverse relation `(A - z • 1) (greenOp A z u) = u`. -/
theorem sub_smul_apply_greenOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A : H →L[ℂ] H} {z : ℂ} (hz : z ∈ resolventSet ℂ A) (u : H) :
    (A - z • 1) (greenOp A z u) = u := by
  simpa [ContinuousLinearMap.mul_def] using
    DFunLike.congr_fun (sub_smul_mul_greenOp hz) u

/-- Pointwise left inverse relation `greenOp A z ((A - z • 1) u) = u`. -/
theorem greenOp_apply_sub_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A : H →L[ℂ] H} {z : ℂ} (hz : z ∈ resolventSet ℂ A) (u : H) :
    greenOp A z ((A - z • 1) u) = u := by
  simpa [ContinuousLinearMap.mul_def] using
    DFunLike.congr_fun (greenOp_mul_sub_smul hz) u

/-- Sharp resolvent norm bound `‖(A - z)^{-1}‖ ≤ |Im z|⁻¹` for bounded self-adjoint `A`. -/
theorem norm_greenOp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    ‖greenOp A z‖ ≤ |z.im|⁻¹ := by
  have hres := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero hA hz
  have him_pos : 0 < |z.im| := abs_pos.mpr hz
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr him_pos.le) fun v ↦ ?_
  let u := greenOp A z v
  rcases eq_or_ne u 0 with hu0 | hu0
  · change ‖u‖ ≤ |z.im|⁻¹ * ‖v‖
    rw [hu0, norm_zero]
    positivity
  have hA_symm : (⟪u, A u⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪u, A u⟫_ℂ = ⟪u, A u⟫_ℂ := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hA]
    exact Complex.conj_eq_iff_im.mp hconj
  have him : ⟪u, (A - z • 1) u⟫_ℂ = ⟪u, A u⟫_ℂ - z * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have him_part : (⟪u, (A - z • 1) u⟫_ℂ).im = -z.im * ‖u‖ ^ 2 := by
    rw [him, Complex.sub_im, hA_symm, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
    ring
  have huv : (A - z • 1) u = v := sub_smul_apply_greenOp hres v
  have hineq : |z.im| * ‖u‖ ^ 2 ≤ ‖u‖ * ‖v‖ := by
    calc |z.im| * ‖u‖ ^ 2 = |-z.im * ‖u‖ ^ 2| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖u‖)]
      _ = |(⟪u, v⟫_ℂ).im| := by rw [← huv, him_part]
      _ ≤ ‖⟪u, v⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hle : |z.im| * ‖u‖ ≤ ‖v‖ := by nlinarith
  change ‖u‖ ≤ |z.im|⁻¹ * ‖v‖
  rw [inv_mul_eq_div, le_div_iff₀ him_pos, mul_comm]
  exact hle

/-- Second resolvent identity `greenOp A z - greenOp B z = greenOp A z * (B - A) * greenOp B z`. -/
theorem greenOp_sub_greenOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A B : H →L[ℂ] H} {z : ℂ} (hzA : z ∈ resolventSet ℂ A)
    (hzB : z ∈ resolventSet ℂ B) :
    greenOp A z - greenOp B z = greenOp A z * (B - A) * greenOp B z := by
  calc greenOp A z - greenOp B z
      = greenOp A z * ((B - z • 1) * greenOp B z) -
          (greenOp A z * (A - z • 1)) * greenOp B z := by
        rw [sub_smul_mul_greenOp hzB, greenOp_mul_sub_smul hzA, mul_one, one_mul]
    _ = greenOp A z * ((B - z • 1) - (A - z • 1)) * greenOp B z := by
        simp only [mul_assoc, ← mul_sub, ← sub_mul]
    _ = greenOp A z * (B - A) * greenOp B z := by
        congr 2; abel

/-- Complex differentiability of `z ↦ greenOp A z` on the resolvent set. -/
theorem hasDerivAt_greenOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    HasDerivAt (greenOp A) (greenOp A z ^ 2) z := by
  have hd : HasDerivAt (fun w ↦ -_root_.resolvent A w) (-(-(_root_.resolvent A z ^ 2))) z :=
    HasDerivAt.neg (spectrum.hasDerivAt_resolvent_const_left hz)
  have hfn : (fun w ↦ -_root_.resolvent A w) = greenOp A := funext fun w ↦ (greenOp_def A w).symm
  rw [hfn] at hd
  exact hd.congr_deriv (by rw [neg_neg, greenOp_def, neg_sq])

/-- Continuity of `x ↦ greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z` for `z.im ≠ 0`. -/
theorem continuous_greenOp_finiteAndersonOpOfTuple {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B)
    (lam : ℝ) (L : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    Continuous fun x : ↥(ballVertices G origin L) → ℝ ↦
      greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcontA := (continuous_finiteAndersonOpOfTuple G hd origin lam L).continuousAt (x := x₀)
  rw [Metric.continuousAt_iff] at hcontA
  have him_pos : 0 < |z.im| := abs_pos.mpr hz
  obtain ⟨δ, hδ, hA⟩ := hcontA (ε * |z.im| ^ 2) (mul_pos hε (sq_pos_of_pos him_pos))
  refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
  have hres₀ := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
    (isSelfAdjoint_finiteAndersonOpOfTuple G hd origin lam L x₀) hz
  have hresx := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
    (isSelfAdjoint_finiteAndersonOpOfTuple G hd origin lam L x) hz
  rw [dist_eq_norm, greenOp_sub_greenOp hresx hres₀]
  have hnorm_sub : ‖finiteAndersonOpOfTuple G hd origin lam L x₀ -
      finiteAndersonOpOfTuple G hd origin lam L x‖ < ε * |z.im| ^ 2 := by
    simpa [dist_eq_norm, norm_sub_rev] using hA hx
  have hn1 := norm_greenOp_le (isSelfAdjoint_finiteAndersonOpOfTuple G hd origin lam L x) hz
  have hn2 := norm_greenOp_le (isSelfAdjoint_finiteAndersonOpOfTuple G hd origin lam L x₀) hz
  calc ‖greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z *
          (finiteAndersonOpOfTuple G hd origin lam L x₀ -
            finiteAndersonOpOfTuple G hd origin lam L x) *
          greenOp (finiteAndersonOpOfTuple G hd origin lam L x₀) z‖
      ≤ ‖greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z‖ *
          ‖finiteAndersonOpOfTuple G hd origin lam L x₀ -
            finiteAndersonOpOfTuple G hd origin lam L x‖ *
          ‖greenOp (finiteAndersonOpOfTuple G hd origin lam L x₀) z‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ |z.im|⁻¹ * ‖finiteAndersonOpOfTuple G hd origin lam L x₀ -
          finiteAndersonOpOfTuple G hd origin lam L x‖ * |z.im|⁻¹ := by
        refine mul_le_mul (mul_le_mul hn1 le_rfl (norm_nonneg _) (inv_nonneg.mpr him_pos.le))
          hn2 (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr him_pos.le) (norm_nonneg _))
    _ < |z.im|⁻¹ * (ε * |z.im| ^ 2) * |z.im|⁻¹ := by gcongr
    _ = ε := by
        have hne : |z.im| ≠ 0 := him_pos.ne'
        field_simp [hne]

/-- Finite-volume resolvent $(H^\omega_L - z)^{-1}$ extended by zero outside $\Lambda_L$ to an
operator on $\ell^2(B)$. -/
noncomputable def finiteResolventExt {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) (z : ℂ) : L2 B →L[ℂ] L2 B :=
  (ballInclusion G origin L).toContinuousLinearMap ∘L
    greenOp (finiteAndersonOp G hd origin lam L ω) z ∘L ballRestriction G origin L

/-- Definitional unfolding for `finiteResolventExt`. -/
theorem finiteResolventExt_def {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (L : ℕ)
    (ω : B → ℝ) (z : ℂ) :
    finiteResolventExt G hd origin lam L ω z =
      (ballInclusion G origin L).toContinuousLinearMap ∘L
        greenOp (finiteAndersonOp G hd origin lam L ω) z ∘L ballRestriction G origin L := by
  rfl

/-- Finite-volume Green's function $G^\omega_L(z; n_1, n_2) = \langle \delta_{n_1},
(H^\omega_L - z)^{-1} \delta_{n_2} \rangle$. -/
noncomputable def finiteGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) (z : ℂ) (n₁ n₂ : B) : ℂ :=
  ⟪delta B n₁, finiteResolventExt G hd origin lam L ω z (delta B n₂)⟫_ℂ

/-- Definitional unfolding for `finiteGreen`. -/
theorem finiteGreen_def {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (L : ℕ)
    (ω : B → ℝ) (z : ℂ) (n₁ n₂ : B) :
    finiteGreen G hd origin lam L ω z n₁ n₂ =
      ⟪delta B n₁, finiteResolventExt G hd origin lam L ω z (delta B n₂)⟫_ℂ := by
  rfl

/-- Inside the ball $\Lambda_L$, `finiteGreen` equals the inner product on $\ell^2(\Lambda_L)$. -/
theorem finiteGreen_eq_inner_ball {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) (z : ℂ) {n₁ n₂ : B}
    (h₁ : n₁ ∈ ballVertices G origin L) (h₂ : n₂ ∈ ballVertices G origin L) :
    finiteGreen G hd origin lam L ω z n₁ n₂ =
      ⟪deltaBall G origin L ⟨n₁, h₁⟩,
        greenOp (finiteAndersonOp G hd origin lam L ω) z (deltaBall G origin L ⟨n₂, h₂⟩)⟫_ℂ := by
  rw [finiteGreen_def, finiteResolventExt_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hr₂ : ballRestriction G origin L (delta B n₂) = deltaBall G origin L ⟨n₂, h₂⟩ := by
    rw [← ballInclusion_deltaBall G origin L ⟨n₂, h₂⟩, ballRestriction_ballInclusion]
  rw [hr₂, ← ballInclusion_deltaBall G origin L ⟨n₁, h₁⟩]
  exact (ballInclusion G origin L).inner_map_map _ _

/-- `finiteGreen` vanishes whenever `n₂` lies outside $\Lambda_L$. -/
theorem finiteGreen_eq_zero_of_notMem_right {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) (z : ℂ) (n₁ : B) {n₂ : B} (h₂ : n₂ ∉ ballVertices G origin L) :
    finiteGreen G hd origin lam L ω z n₁ n₂ = 0 := by
  rw [finiteGreen_def, finiteResolventExt_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hr₀ : ballRestriction G origin L (delta B n₂) = 0 := by
    ext ⟨m, hm⟩
    have hmn : m ≠ n₂ := fun h ↦ h₂ (h ▸ hm)
    simp [ballRestriction_apply, delta_apply, hmn]
  simp [hr₀]

/-- `finiteGreen` vanishes whenever `n₁` lies outside $\Lambda_L$. -/
theorem finiteGreen_eq_zero_of_notMem_left {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) (z : ℂ) {n₁ : B} (h₁ : n₁ ∉ ballVertices G origin L) (n₂ : B) :
    finiteGreen G hd origin lam L ω z n₁ n₂ = 0 := by
  rw [finiteGreen_def, finiteResolventExt_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, inner_delta_left]
  simp [ballInclusion_apply, h₁]

/-- Uniform norm bound `‖finiteGreen ...‖ ≤ |Im z|⁻¹` for `Im z ≠ 0`. -/
theorem norm_finiteGreen_le {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (L : ℕ)
    (ω : B → ℝ) {z : ℂ} (hz : z.im ≠ 0) (n₁ n₂ : B) :
    ‖finiteGreen G hd origin lam L ω z n₁ n₂‖ ≤ |z.im|⁻¹ := by
  rw [finiteGreen_def, finiteResolventExt_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_delta, one_mul, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h1 : ‖ballRestriction G origin L (delta B n₂)‖ ≤ 1 := by
    simpa [norm_delta] using norm_ballRestriction_apply_le G origin L (delta B n₂)
  calc ‖greenOp (finiteAndersonOp G hd origin lam L ω) z‖ *
        ‖ballRestriction G origin L (delta B n₂)‖
      ≤ |z.im|⁻¹ * 1 := mul_le_mul (norm_greenOp_le
        (isSelfAdjoint_finiteAndersonOp G hd origin lam L ω) hz) h1 (norm_nonneg _)
        (inv_nonneg.mpr (abs_nonneg z.im))
    _ = |z.im|⁻¹ := mul_one _

/-- For fixed `z` with `z.im ≠ 0`, `finiteGreen` depends continuously on the restricted tuple
`x : ballVertices G origin L → ℝ`. -/
theorem continuous_finiteGreen_ofTuple {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) {z : ℂ} (hz : z.im ≠ 0) (n₁ n₂ : B) :
    Continuous fun x : ↥(ballVertices G origin L) → ℝ ↦
      ⟪delta B n₁, (ballInclusion G origin L).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z
          (ballRestriction G origin L (delta B n₂)))⟫_ℂ := by
  let φ : (L2Ball G origin L →L[ℂ] L2Ball G origin L) →L[ℂ] ℂ :=
    (innerSL ℂ (delta B n₁)).comp ((ballInclusion G origin L).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℂ (L2Ball G origin L)
        (ballRestriction G origin L (delta B n₂))))
  exact φ.continuous.comp (continuous_greenOp_finiteAndersonOpOfTuple G hd origin lam L hz)

/-- `finiteGreen` depends on `ω` only through `(ballVertices G origin L).restrict ω`. -/
theorem finiteGreen_eq_ofTuple {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (L : ℕ)
    (ω : B → ℝ) (z : ℂ) (n₁ n₂ : B) :
    finiteGreen G hd origin lam L ω z n₁ n₂ =
      ⟪delta B n₁, (ballInclusion G origin L).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam L
          ((ballVertices G origin L).restrict ω)) z
          (ballRestriction G origin L (delta B n₂)))⟫_ℂ := by
  rfl

/-- For fixed `z` with `z.im ≠ 0`, `ω ↦ finiteGreen G hd origin lam L ω z n₁ n₂` is measurable on
`andersonSpace B`. -/
theorem measurable_finiteGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (L : ℕ) {z : ℂ}
    (hz : z.im ≠ 0) (n₁ n₂ : B) :
    Measurable fun ω : andersonSpace B ↦ finiteGreen G hd origin lam L ω z n₁ n₂ := by
  simpa only [finiteGreen_eq_ofTuple, Function.comp_def] using
    (continuous_finiteGreen_ofTuple G hd origin lam L hz n₁ n₂).measurable.comp
      (Finset.measurable_restrict (ballVertices G origin L))

/-- Complex differentiability of `z ↦ finiteGreen G hd origin lam L ω z n₁ n₂` off `ℝ`. -/
theorem hasDerivAt_finiteGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (L : ℕ) (ω : B → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) (n₁ n₂ : B) :
    HasDerivAt (fun w ↦ finiteGreen G hd origin lam L ω w n₁ n₂)
      ⟪delta B n₁, (ballInclusion G origin L).toContinuousLinearMap
        ((greenOp (finiteAndersonOp G hd origin lam L ω) z ^ 2)
          (ballRestriction G origin L (delta B n₂)))⟫_ℂ z := by
  let φ : (L2Ball G origin L →L[ℂ] L2Ball G origin L) →L[ℂ] ℂ :=
    (innerSL ℂ (delta B n₁)).comp ((ballInclusion G origin L).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℂ (L2Ball G origin L)
        (ballRestriction G origin L (delta B n₂))))
  have hres := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
    (isSelfAdjoint_finiteAndersonOp G hd origin lam L ω) hz
  have hderiv : HasDerivAt (φ ∘ greenOp (finiteAndersonOp G hd origin lam L ω))
      (φ (greenOp (finiteAndersonOp G hd origin lam L ω) z ^ 2)) z :=
    HasFDerivAt.comp_hasDerivAt z φ.hasFDerivAt (hasDerivAt_greenOp hres)
  have hfn : φ ∘ greenOp (finiteAndersonOp G hd origin lam L ω) =
      fun w ↦ finiteGreen G hd origin lam L ω w n₁ n₂ := by
    ext w
    simp [φ, finiteGreen_def, finiteResolventExt_def]
  rw [hfn] at hderiv
  exact hderiv.congr_deriv (by simp [φ])

/-- Infinite-volume Green's function $G^\omega(z; n_1, n_2) = \langle \delta_{n_1},
(H^\omega - z)^{-1} \delta_{n_2} \rangle$ for globally bounded potentials $\omega$ (extended by
$0$ on the null set of unbounded potentials). -/
noncomputable def greensFull {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (ω : B → ℝ) (z : ℂ) (n₁ n₂ : B) :
    ℂ :=
  let _ := Classical.propDecidable (∃ R : ℝ, ∀ n : B, |ω n| ≤ R)
  if hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R then
    ⟪delta B n₁, greenOp (andersonOp G hd lam ω hω) z (delta B n₂)⟫_ℂ
  else 0

/-- On every globally bounded potential `ω`, `greensFull` agrees with the resolvent matrix
element of `andersonOp`. -/
theorem greensFull_eq_of_bounded {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (ω : B → ℝ)
    (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) (z : ℂ) (n₁ n₂ : B) :
    greensFull G hd lam ω z n₁ n₂ =
      ⟪delta B n₁, greenOp (andersonOp G hd lam ω hω) z (delta B n₂)⟫_ℂ := by
  classical
  simp only [greensFull, hω, ↓reduceDIte]

/-- Uniform norm bound `‖greensFull ...‖ ≤ |Im z|⁻¹` for `Im z ≠ 0`. -/
theorem norm_greensFull_le {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (ω : B → ℝ) {z : ℂ}
    (hz : z.im ≠ 0) (n₁ n₂ : B) :
    ‖greensFull G hd lam ω z n₁ n₂‖ ≤ |z.im|⁻¹ := by
  classical
  by_cases hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R
  · rw [greensFull_eq_of_bounded G hd lam ω hω]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_delta, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    simpa [norm_delta] using norm_greenOp_le (isSelfAdjoint_andersonOp G hd lam ω hω) hz
  · simp only [greensFull, hω, ↓reduceDIte, norm_zero]
    exact inv_nonneg.mpr (abs_nonneg z.im)

end Operators

/-! ### Real Spectral PVM, Density of States Measure, and IDS -/

section SpectralMeasureAndDOS

/-- **Spectral resolvent identity.** The Stieltjes (resolvent) transform of the diagonal spectral
measure of `A` at `ξ` equals the resolvent matrix element `⟪ξ, (A - z)^{-1} ξ⟫`. -/
theorem resolventTransform_realSpectralPVM_diag {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (ξ : H) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform ((A.realSpectralPVM hA).diag ξ) z = ⟪ξ, greenOp A z ξ⟫_ℂ := by
  have hres : greenOp A z = Dynamics.saResolvent A z := by
    rw [greenOp_def, Dynamics.saResolvent_def]
  rw [hres, Dynamics.inner_saResolvent_eq_integral hA hz ξ, resolventTransform_apply]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp [_root_.resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]

/-- Random diagonal spectral measure $\langle \delta_0, E_{H^\omega}(\cdot) \delta_0 \rangle$
for bounded potentials $\omega$, extended by $\delta_0$ on the null set of unbounded potentials. -/
noncomputable def spectralMeasureFull {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (ω : andersonSpace B) : Measure ℝ :=
  let _ := Classical.propDecidable (∃ R : ℝ, ∀ n : B, |ω n| ≤ R)
  if hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R then
    ((andersonOp G hd lam ω hω).realSpectralPVM
      (isSelfAdjoint_andersonOp G hd lam ω hω)).diag (delta B origin)
  else Measure.dirac 0

instance instIsProbabilityMeasureSpectralMeasureFull {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B)
    (lam : ℝ) (ω : andersonSpace B) :
    IsProbabilityMeasure (spectralMeasureFull G hd origin lam ω) := by
  classical
  by_cases hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R
  · simp only [spectralMeasureFull, hω, ↓reduceDIte]
    refine ⟨?_⟩
    rw [TauCeti.ProjValMeasure.diag_univ, ← ofReal_norm, norm_delta, ENNReal.ofReal_one, one_pow]
  · simp only [spectralMeasureFull, hω, ↓reduceDIte]
    infer_instance

/-- On every globally bounded potential `ω`, `spectralMeasureFull` equals the spectral measure
of `andersonOp` at `delta B origin`. -/
theorem spectralMeasureFull_eq_of_bounded {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (ω : andersonSpace B) (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) :
    spectralMeasureFull G hd origin lam ω =
      ((andersonOp G hd lam ω hω).realSpectralPVM
        (isSelfAdjoint_andersonOp G hd lam ω hω)).diag (delta B origin) := by
  classical
  simp only [spectralMeasureFull, hω, ↓reduceDIte]

/-- On every globally bounded potential `ω`, the resolvent transform of `spectralMeasureFull`
equals `greensFull G hd lam ω z origin origin`. -/
theorem resolventTransform_spectralMeasureFull_eq_of_bounded {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B)
    (lam : ℝ) (ω : andersonSpace B) (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) {z : ℂ}
    (hz : z.im ≠ 0) :
    resolventTransform (spectralMeasureFull G hd origin lam ω) z =
      greensFull G hd lam ω z origin origin := by
  rw [spectralMeasureFull_eq_of_bounded G hd origin lam ω hω,
    resolventTransform_realSpectralPVM_diag _ _ _ hz,
    greensFull_eq_of_bounded G hd lam ω hω]

/-- Deterministic finite-to-infinite volume resolvent convergence for any globally bounded
potential `ω`, any vector `u : L2 B`, and any `z` with `z.im ≠ 0`. -/
theorem tendsto_ballInclusion_greenOp_finiteAndersonOp {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (hconn : G.Connected) (origin : B) (lam : ℝ) (ω : B → ℝ)
    (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R) {z : ℂ} (hz : z.im ≠ 0) (u : L2 B) :
    Tendsto (fun L ↦ (ballInclusion G origin L)
        (greenOp (finiteAndersonOp G hd origin lam L ω) z (ballRestriction G origin L u)))
      atTop (𝓝 (greenOp (andersonOp G hd lam ω hω) z u)) := by
  let v := greenOp (andersonOp G hd lam ω hω) z u
  have hres := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
    (isSelfAdjoint_andersonOp G hd lam ω hω) hz
  have hv_eq : (andersonOp G hd lam ω hω - z • 1) v = u := sub_smul_apply_greenOp hres u
  have hbound : ∀ L : ℕ, ‖(ballInclusion G origin L)
      (greenOp (finiteAndersonOp G hd origin lam L ω) z (ballRestriction G origin L u)) - v‖ ≤
      |z.im|⁻¹ * ‖ballRestriction G origin L (graphLaplacian G hd (v - ballProj G origin L v))‖ +
        ‖v - ballProj G origin L v‖ := by
    intro L
    let vL := greenOp (finiteAndersonOp G hd origin lam L ω) z (ballRestriction G origin L u)
    have hresL := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
      (isSelfAdjoint_finiteAndersonOp G hd origin lam L ω) hz
    have hdiff : (finiteAndersonOp G hd origin lam L ω - z • 1)
        (ballRestriction G origin L v - vL) =
        -ballRestriction G origin L (graphLaplacian G hd (v - ballProj G origin L v)) := by
      ext m
      have h1 : (finiteAndersonOp G hd origin lam L ω - z • 1) vL =
          ballRestriction G origin L u := sub_smul_apply_greenOp hresL _
      have h2 : ballRestriction G origin L u =
          ballRestriction G origin L ((andersonOp G hd lam ω hω - z • 1) v) := by
        rw [hv_eq]
      rw [map_sub, h1, h2]
      simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
        lp.coeFn_neg, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        finiteAndersonOp_apply, ballRestriction_apply, andersonOp_apply, graphLaplacian_apply,
        ballProj_apply]
      have hsum_eq : (∑ k ∈ G.neighborFinset m.1,
          if h : k ∈ ballVertices G origin L then (v : B → ℂ) k else 0) =
          ∑ k ∈ G.neighborFinset m.1, if k ∈ ballVertices G origin L then (v : B → ℂ) k else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> rfl
      rw [hsum_eq]
      have hsub_sums :
          (∑ k ∈ G.neighborFinset m.1, if k ∈ ballVertices G origin L then (v : B → ℂ) k else 0) +
              (lam : ℂ) * (ω m.1 : ℂ) * (v : B → ℂ) m.1 - z * (v : B → ℂ) m.1 -
            ((∑ k ∈ G.neighborFinset m.1, (v : B → ℂ) k) +
              (lam : ℂ) * (ω m.1 : ℂ) * (v : B → ℂ) m.1 - z * (v : B → ℂ) m.1) =
          (∑ k ∈ G.neighborFinset m.1, if k ∈ ballVertices G origin L then (v : B → ℂ) k else 0) -
            ∑ k ∈ G.neighborFinset m.1, (v : B → ℂ) k := by
        ring
      rw [hsub_sums, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hinv : ballRestriction G origin L v - vL =
        -greenOp (finiteAndersonOp G hd origin lam L ω) z
          (ballRestriction G origin L (graphLaplacian G hd (v - ballProj G origin L v))) := by
      calc ballRestriction G origin L v - vL
          = greenOp (finiteAndersonOp G hd origin lam L ω) z
              ((finiteAndersonOp G hd origin lam L ω - z • 1)
                (ballRestriction G origin L v - vL)) :=
            (greenOp_apply_sub_smul hresL _).symm
        _ = -greenOp (finiteAndersonOp G hd origin lam L ω) z
              (ballRestriction G origin L (graphLaplacian G hd (v - ballProj G origin L v))) := by
            rw [hdiff, map_neg]
    have hnorm_diff : ‖ballInclusion G origin L vL - ballProj G origin L v‖ ≤
        |z.im|⁻¹ *
          ‖ballRestriction G origin L (graphLaplacian G hd (v - ballProj G origin L v))‖ := by
      have hproj :
          ballProj G origin L v = ballInclusion G origin L (ballRestriction G origin L v) := by
        ext n
        simp only [ballProj_apply, ballInclusion_apply, ballRestriction_apply]
        split_ifs <;> rfl
      nth_rw 1 [hproj]
      rw [← map_sub, (ballInclusion G origin L).norm_map, norm_sub_rev, hinv, norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_greenOp_le
          (isSelfAdjoint_finiteAndersonOp G hd origin lam L ω) hz) (norm_nonneg _))
    calc ‖ballInclusion G origin L vL - v‖
        = ‖(ballInclusion G origin L vL - ballProj G origin L v) +
            (ballProj G origin L v - v)‖ := by congr 1; abel
      _ ≤ ‖ballInclusion G origin L vL - ballProj G origin L v‖ +
            ‖ballProj G origin L v - v‖ := norm_add_le _ _
      _ ≤ |z.im|⁻¹ * ‖ballRestriction G origin L
            (graphLaplacian G hd (v - ballProj G origin L v))‖ +
            ‖v - ballProj G origin L v‖ :=
          add_le_add hnorm_diff (by rw [norm_sub_rev])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have h1 := ((tendsto_const_nhds (x := |z.im|⁻¹)).mul
    (tendsto_ballRestriction_graphLaplacian_sub G hd hconn origin v))
  have h2 := tendsto_norm_sub_ballProj G hconn origin v
  simpa using h1.add h2

/-- Pointwise convergence `finiteGreen → greensFull` as `L → ∞` for globally bounded `ω`. -/
theorem tendsto_finiteGreen_of_bounded {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (lam : ℝ) (ω : B → ℝ) (hω : ∃ R : ℝ, ∀ n : B, |ω n| ≤ R)
    {z : ℂ} (hz : z.im ≠ 0) (n₁ n₂ : B) :
    Tendsto (fun L ↦ finiteGreen G hd origin lam L ω z n₁ n₂) atTop
      (𝓝 (greensFull G hd lam ω z n₁ n₂)) := by
  rw [greensFull_eq_of_bounded G hd lam ω hω]
  have hvec := tendsto_ballInclusion_greenOp_finiteAndersonOp G hd hconn origin lam ω hω hz
    (delta B n₂)
  simpa only [finiteGreen_def, finiteResolventExt_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, Function.comp_def, innerSL_apply_apply] using
    ((innerSL ℂ (delta B n₁)).continuous.tendsto _).comp hvec

/-- Measurability of `ω ↦ greensFull G hd lam ω z n₁ n₂` for countable `B` when `z.im ≠ 0`. -/
theorem measurable_greensFull {B : Type*} [Countable B] (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) (n₁ n₂ : B) :
    Measurable fun ω : andersonSpace B ↦ greensFull G hd lam ω z n₁ n₂ := by
  classical
  let S : Set (andersonSpace B) := {ω | ∃ R : ℝ, ∀ n : B, |ω n| ≤ R}
  have hS : MeasurableSet S := measurableSet_boundedPotentials B
  refine measurable_of_tendsto_metrizable (f := fun L ω ↦
      S.indicator (fun ω' ↦ finiteGreen G hd origin lam L ω' z n₁ n₂) ω)
    (fun L ↦ (measurable_finiteGreen G hd origin lam L hz n₁ n₂).indicator hS)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ S
  · simp only [Set.indicator_of_mem hω]
    exact tendsto_finiteGreen_of_bounded G hd hconn origin lam ω hω hz n₁ n₂
  · simp only [Set.indicator_of_notMem hω]
    have hnot : ¬∃ R : ℝ, ∀ n : B, |ω n| ≤ R := hω
    have h0 : greensFull G hd lam ω z n₁ n₂ = 0 := by simp [greensFull, hnot]
    rw [h0]
    exact tendsto_const_nhds

private noncomputable def finiteSpectralProb {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (x : ↥(ballVertices G origin L) → ℝ) : ProbabilityMeasure ℝ :=
  ⟨((finiteAndersonOpOfTuple G hd origin lam L x).realSpectralPVM
    (isSelfAdjoint_finiteAndersonOpOfTuple G hd origin lam L x)).diag
    (deltaBall G origin L ⟨origin, self_mem_ballVertices G origin L⟩), ⟨by
      have hnorm : ‖deltaBall G origin L ⟨origin, self_mem_ballVertices G origin L⟩‖ = 1 := by
        rw [← (ballInclusion G origin L).norm_map, ballInclusion_deltaBall, norm_delta]
      rw [TauCeti.ProjValMeasure.diag_univ, ← ofReal_norm, hnorm, ENNReal.ofReal_one,
        one_pow]⟩⟩

private lemma continuous_finiteSpectralProb {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) : Continuous (finiteSpectralProb G hd origin lam L) := by
  rw [continuous_iff_seqContinuous]
  intro x x₀ hx
  rw [ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform]
  intro z hz
  have hrt : ∀ y : ↥(ballVertices G origin L) → ℝ,
      resolventTransform (finiteSpectralProb G hd origin lam L y : Measure ℝ) z =
        ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
            (ballRestriction G origin L (delta B origin)))⟫_ℂ := fun y ↦ by
    dsimp [finiteSpectralProb]
    rw [resolventTransform_realSpectralPVM_diag _ _ _ hz.ne']
    have hr := ballRestriction_ballInclusion G origin L
      (deltaBall G origin L ⟨origin, self_mem_ballVertices G origin L⟩)
    rw [ballInclusion_deltaBall] at hr
    rw [hr, ← ballInclusion_deltaBall G origin L ⟨origin, self_mem_ballVertices G origin L⟩]
    exact ((ballInclusion G origin L).inner_map_map _ _).symm
  rw [hrt x₀]
  have hcont := (continuous_finiteGreen_ofTuple G hd origin lam L hz.ne' origin origin).tendsto x₀
  exact (hcont.comp hx).congr fun n ↦ (hrt (x n)).symm

/-- Measurability of the random spectral measure `ω ↦ spectralMeasureFull G hd origin lam ω`. -/
theorem measurable_spectralMeasureFull {B : Type*} [Countable B] (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (hconn : G.Connected) (origin : B) (lam : ℝ) :
    Measurable (spectralMeasureFull G hd origin lam) := by
  classical
  let S : Set (andersonSpace B) := {ω | ∃ R : ℝ, ∀ n : B, |ω n| ≤ R}
  have hS : MeasurableSet S := measurableSet_boundedPotentials B
  let diracZero : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let seqProb : ℕ → andersonSpace B → ProbabilityMeasure ℝ := fun L ω ↦
    if ω ∈ S then finiteSpectralProb G hd origin lam L ((ballVertices G origin L).restrict ω)
    else diracZero
  let limProb : andersonSpace B → ProbabilityMeasure ℝ := fun ω ↦
    ⟨spectralMeasureFull G hd origin lam ω, inferInstance⟩
  have hseq_meas : ∀ L : ℕ, Measurable (seqProb L) := fun L ↦ by
    refine Measurable.ite hS ?_ measurable_const
    exact (continuous_finiteSpectralProb G hd origin lam L).measurable_probabilityMeasure.comp
      (Finset.measurable_restrict (ballVertices G origin L))
  have hlim_meas : Measurable limProb := by
    refine measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ S
    · simp only [seqProb, hω, ↓reduceIte]
      rw [ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform]
      intro z hz
      have hLHS : ∀ L : ℕ,
          resolventTransform (finiteSpectralProb G hd origin lam L
            ((ballVertices G origin L).restrict ω) : Measure ℝ) z =
            finiteGreen G hd origin lam L ω z origin origin := fun L ↦ by
        dsimp [finiteSpectralProb]
        rw [resolventTransform_realSpectralPVM_diag _ _ _ hz.ne', ← finiteAndersonOp_eq_ofTuple,
          ← finiteGreen_eq_inner_ball G hd origin lam L ω z
            (self_mem_ballVertices G origin L) (self_mem_ballVertices G origin L)]
      have hRHS : resolventTransform (limProb ω : Measure ℝ) z =
          greensFull G hd lam ω z origin origin :=
        resolventTransform_spectralMeasureFull_eq_of_bounded G hd origin lam ω hω hz.ne'
      exact (tendsto_finiteGreen_of_bounded G hd hconn origin lam ω hω hz.ne' origin origin).congr'
        (Eventually.of_forall fun L ↦ (hLHS L).symm) |>.trans (by rw [hRHS])
    · have hnot : ¬∃ R : ℝ, ∀ n : B, |ω n| ≤ R := hω
      have hsub : limProb ω = diracZero := Subtype.ext (by
        simp [limProb, diracZero, spectralMeasureFull, hnot])
      simp only [seqProb, hω, ↓reduceIte, hsub]
      exact tendsto_const_nhds
  exact measurable_subtype_coe.comp hlim_meas

/-- Density of states measure (DOSm) $\nu(\cdot) = \mathbb{E}[\langle \delta_0, E_{H^\omega}(\cdot)
\delta_0 \rangle]$. -/
noncomputable def dosMeasure {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) : Measure ℝ :=
  (andersonMeasure B μ).bind (spectralMeasureFull G hd origin lam)

/-- Definitional unfolding for `dosMeasure`. -/
theorem dosMeasure_def {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) :
    dosMeasure G hd origin lam μ =
      (andersonMeasure B μ).bind (spectralMeasureFull G hd origin lam) := by
  rfl

/-- Evaluation of `dosMeasure` on any measurable set $S \subseteq \mathbb{R}$. -/
theorem dosMeasure_apply {B : Type*} [Countable B] (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (lam : ℝ) (μ : Measure ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    dosMeasure G hd origin lam μ S =
      ∫⁻ ω, spectralMeasureFull G hd origin lam ω S ∂(andersonMeasure B μ) := by
  rw [dosMeasure_def, Measure.bind_apply hS
    (measurable_spectralMeasureFull G hd hconn origin lam).aemeasurable]

/-- `dosMeasure` is a probability measure whenever the graph is connected. -/
theorem isProbabilityMeasure_dosMeasure {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (lam : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (dosMeasure G hd origin lam μ) := by
  have := countable_of_connected_locallyFinite G hconn
  constructor
  rw [dosMeasure_apply G hd hconn origin lam μ MeasurableSet.univ]
  simp

/-- The Stieltjes (resolvent) transform of `dosMeasure` equals the expected Green's function
$\mathbb{E}[G^\omega(z; 0, 0)]$ for compactly supported single-site distributions. -/
theorem resolventTransform_dosMeasure_eq {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (lam : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (dosMeasure G hd origin lam μ) z =
      ∫ ω, greensFull G hd lam ω z origin origin ∂(andersonMeasure B μ) := by
  have := countable_of_connected_locallyFinite G hconn
  have := isProbabilityMeasure_dosMeasure G hd hconn origin lam μ
  have hint := integrable_resolvent_of_im_ne_zero (μ := dosMeasure G hd origin lam μ) hz
  rw [dosMeasure_def] at hint
  rw [resolventTransform_apply, dosMeasure_def,
    Measure.integral_bind (measurable_spectralMeasureFull G hd hconn origin lam).aemeasurable hint]
  refine integral_congr_ae ?_
  filter_upwards [ae_exists_bound_andersonMeasure (B := B) hsupp] with ω hω
  rw [← resolventTransform_apply,
    resolventTransform_spectralMeasureFull_eq_of_bounded G hd origin lam ω hω hz]

/-- Integrated density of states (IDS) $\mathcal{N}(E) = \nu((-\infty, E])$. -/
noncomputable def ids {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) (E : ℝ) : ℝ :=
  (dosMeasure G hd origin lam μ).real (Set.Iic E)

/-- Definitional unfolding for `ids`. -/
theorem ids_def {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) (E : ℝ) :
    ids G hd origin lam μ E = (dosMeasure G hd origin lam μ).real (Set.Iic E) := by
  rfl

/-- Integral representation $\mathcal{N}(E) = \mathbb{E}[\langle \delta_0,
E_{H^\omega}(-\infty, E] \delta_0 \rangle]$. -/
theorem ids_eq_integral {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) (E : ℝ) :
    ids G hd origin lam μ E =
      ∫ ω, (spectralMeasureFull G hd origin lam ω).real (Set.Iic E) ∂(andersonMeasure B μ) := by
  have := countable_of_connected_locallyFinite G hconn
  rw [ids_def, dosMeasure_def]
  exact Measure.bind_apply_real
    (measurable_spectralMeasureFull G hd hconn origin lam).aemeasurable measurableSet_Iic
    (ae_of_all _ fun ω ↦ measure_ne_top _ _)

end SpectralMeasureAndDOS

end Papers.arxiv_2204_08660
