module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omri Dalin, Ron Ofir, Eyal Bar Shalom,
   Alexander Ovseevich, Francesco Bullo, Michael Margaliot, "Verifying $k$-Contraction without
   Computing $k$-Compounds", arXiv:2209.01046, https://arxiv.org/abs/2209.01046. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01046.AdditiveCompound
public import Papers.arxiv_2209_01046.LogNormBasics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Stable Subspaces of Uniformly Stable Linear Time-Varying Systems

This module formalizes Muldowney's characterization of stable subspaces for uniformly stable
linear time-varying (LTV) systems, its logarithmic-norm corollary for $k$-contractive LTV systems,
and the explicit $2 \times 2$ time-varying example from *Verifying $k$-Contraction without
Computing $k$-Compounds* (`arXiv:2209.01046`), all proved under standard Lean axioms.

## Main results

* `ltvTransition` and its fundamental properties (`toLpCLM_two_ltvTransition`, `ltvTransition_self`,
  `ltvTransition_mul`, `isUnit_det_ltvTransition`, `ltvTransition_inv`,
  `hasDerivAt_ltvTransition_apply`, `hasDerivAt_ltvTransition_mulVec`,
  `eq_ltvTransition_mulVec_of_hasDerivAt`, `eq_ltvTransition_of_hasDerivAt`).
* `ltvTransition_addCompound`: the transition matrix of the $k$-th additive compound system
  $\dot{y}(t) = A^{[k]}(t) y(t)$ equals the $k$-th multiplicative compound
  $(\Phi(t, t_0))^{(k)}$.
* `IsUniformlyStableLTV` and `prop_subspace`: for a uniformly stable LTV system
  $\dot{x}(t) = A(t) x(t)$ with continuous $A$ and $1 \le k \le n$, existence of an
  $(n - k + 1)$-dimensional decaying subspace at time $t_0$ is equivalent to asymptotic stability
  of $\dot{y}(t) = A^{[k]}(t) y(t)$.
* `tendsto_zero_of_inducedLogNorm_addCompound_le`, `exists_stable_subspace_of_inducedLogNorm`,
  and `exists_stable_subspace_of_scaledLpLogNorm`: uniform negativity of any induced logarithmic
  norm of $A^{[k]}(t)$ implies global decay of the $k$-th compound system and hence an
  $(n - k + 1)$-dimensional decaying subspace.
* `exampleLTVMatrix`, `exampleLTVPhi`, `ltvTransition_exampleLTVMatrix`,
  `isUniformlyStableLTV_exampleLTVMatrix`, `exampleLTVMatrix_not_contractive`,
  `addCompound_two_exampleLTVMatrix`, and `exampleLTVMatrix_stableSubspace`: verification of the
  planar LTV example that is uniformly stable and $2$-contractive, not $1$-contractive, and admits
  the explicit $1$-dimensional decaying subspace spanned by $(\sin t_0, \cos t_0)^\top$.
-/

public section

namespace Papers.arxiv_2209_01046

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### Fundamental transition matrix of an LTV system -/

section LTVTransition

variable {n : ℕ}

private lemma matrix_of_clm_eq {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} :
    Matrix.toLpCLM 2 (Matrix.of fun i j ↦ (L (PiLp.single 2 j 1)).ofLp i) = L := by
  ext x i
  have hx : x = ∑ j : Fin n, x.ofLp j • PiLp.single 2 j (1 : ℝ) := by
    ext k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.ofLp_single, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro h
      exact absurd (Finset.mem_univ k) h
  conv_rhs => rw [hx, map_sum]
  simp only [Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm]

private lemma toLpCLM_two_injective :
    Function.Injective
      (Matrix.toLpCLM 2 :
        Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  intro A B h
  ext i j
  have h1 := congrArg (fun L ↦ (L (PiLp.single 2 j 1)).ofLp i) h
  simpa [Matrix.toLpCLM_apply, Matrix.mulVec_single_one] using h1

private lemma continuous_toLpCLM_comp {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) :
    Continuous (fun s ↦ Matrix.toLpCLM 2 (A s)) :=
  (Matrix.continuous_toLpCLM 2).comp hA

private lemma aeMeas_and_int_toLpCLM {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (a b : ℝ) :
    AEStronglyMeasurable (fun s ↦ Matrix.toLpCLM 2 (A s)) (volume.restrict (Icc a b)) ∧
      IntegrableOn (fun s ↦ ‖Matrix.toLpCLM 2 (A s)‖) (Icc a b) := by
  have hc := continuous_toLpCLM_comp hA
  exact ⟨hc.aestronglyMeasurable, hc.norm.continuousOn.integrableOn_Icc⟩

/-- Fundamental transition matrix `Φ(t, t₀)` of the linear time-varying system
`ẋ(t) = A(t) x(t)`, obtained as the matrix representation of the `L¹`-Carathéodory linear
propagator on Euclidean space. -/
noncomputable def ltvTransition (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t t₀ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (ODE.l1LinearPropagator (fun s ↦ Matrix.toLpCLM 2 (A s)) t t₀ (PiLp.single 2 j 1)).ofLp i

/-- Definitional equation for `ltvTransition`. -/
theorem ltvTransition_def (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t t₀ : ℝ) :
    ltvTransition A t t₀ =
      Matrix.of fun i j ↦
        (ODE.l1LinearPropagator (fun s ↦ Matrix.toLpCLM 2 (A s)) t t₀
          (PiLp.single 2 j 1)).ofLp i := by rfl

/-- The Euclidean operator associated to `ltvTransition A t t₀` is `ODE.l1LinearPropagator`. -/
theorem toLpCLM_two_ltvTransition (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t t₀ : ℝ) :
    Matrix.toLpCLM 2 (ltvTransition A t t₀) =
      ODE.l1LinearPropagator (fun s ↦ Matrix.toLpCLM 2 (A s)) t t₀ :=
  matrix_of_clm_eq

/-- At equal times the transition matrix is the identity matrix. -/
@[simp]
theorem ltvTransition_self (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) :
    ltvTransition A t₀ t₀ = 1 := by
  apply toLpCLM_two_injective
  rw [toLpCLM_two_ltvTransition, ODE.l1LinearPropagator_self, Matrix.toLpCLM_one]

/-- Cocycle (semigroup) identity `Φ(t, s) * Φ(s, r) = Φ(t, r)` for continuous generators. -/
theorem ltvTransition_mul {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t s r : ℝ) :
    ltvTransition A t s * ltvTransition A s r = ltvTransition A t r := by
  set a := min r (min s t)
  set b := max r (max s t)
  have hab : a ≤ b := (min_le_left r (min s t)).trans (le_max_left r (max s t))
  have hr : r ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hs : s ∈ Icc a b :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
  have ht : t ∈ Icc a b :=
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨hAm, hAn⟩ := aeMeas_and_int_toLpCLM hA a b
  apply toLpCLM_two_injective
  rw [Matrix.toLpCLM_mul, toLpCLM_two_ltvTransition, toLpCLM_two_ltvTransition,
    toLpCLM_two_ltvTransition]
  exact ODE.l1LinearPropagator_comp hab hAm hAn hr hs ht

/-- Every transition matrix of a continuous LTV system is invertible. -/
theorem isUnit_det_ltvTransition {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (t t₀ : ℝ) : IsUnit (ltvTransition A t t₀).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_exists.mpr ⟨ltvTransition A t₀ t, ?_, ?_⟩
  · rw [ltvTransition_mul hA, ltvTransition_self]
  · rw [ltvTransition_mul hA, ltvTransition_self]

/-- The inverse of `Φ(t, t₀)` is the time-reversed transition matrix `Φ(t₀, t)`. -/
theorem ltvTransition_inv {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t t₀ : ℝ) :
    (ltvTransition A t t₀)⁻¹ = ltvTransition A t₀ t :=
  Matrix.inv_eq_right_inv (by rw [ltvTransition_mul hA, ltvTransition_self])

private lemma continuous_l1LinearPropagator {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (t₀ : ℝ) :
    Continuous (fun s ↦ ODE.l1LinearPropagator (fun τ ↦ Matrix.toLpCLM 2 (A τ)) s t₀) := by
  rw [continuous_iff_continuousAt]
  intro t
  set a := min t₀ (t - 1)
  set b := max t₀ (t + 1)
  have hab : a ≤ b := by
    have : t - 1 ≤ t + 1 := by linarith
    exact (min_le_right _ _).trans (this.trans (le_max_right _ _))
  have ht₀ : t₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨hAm, hAn⟩ := aeMeas_and_int_toLpCLM hA a b
  have hcont : ContinuousOn (fun s ↦ ODE.l1LinearPropagator (fun τ ↦ Matrix.toLpCLM 2 (A τ)) s t₀)
      (Icc a b) :=
    uIcc_of_le hab ▸
      (ODE.absolutelyContinuousOnInterval_l1LinearPropagator hab hAm hAn ht₀).continuousOn
  have hmem : Icc a b ∈ 𝓝 t := Icc_mem_nhds
    ((min_le_right _ _).trans_lt (by linarith))
    ((by linarith : t < t + 1).trans_le (le_max_right _ _))
  exact hcont.continuousAt hmem

private lemma hasDerivAt_l1LinearPropagator {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (t₀ t : ℝ) :
    HasDerivAt (fun s ↦ ODE.l1LinearPropagator (fun τ ↦ Matrix.toLpCLM 2 (A τ)) s t₀)
      (Matrix.toLpCLM 2 (A t) ∘L
        ODE.l1LinearPropagator (fun τ ↦ Matrix.toLpCLM 2 (A τ)) t t₀) t := by
  let L : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toLpCLM 2 (A s)
  let U : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s ↦ ODE.l1LinearPropagator L s t₀
  have hL_cont : Continuous L := continuous_toLpCLM_comp hA
  have hU_cont : Continuous U := continuous_l1LinearPropagator hA t₀
  have hLU_cont : Continuous (fun τ ↦ L τ ∘L U τ) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).isBoundedBilinearMap.continuous).comp (hL_cont.prodMk hU_cont)
  have hd_int : HasDerivAt (fun s ↦ (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) +
      ∫ τ in t₀..s, L τ ∘L U τ) (L t ∘L U t) t := by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hLU_cont.intervalIntegrable t₀ t)
      (hLU_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hLU_cont.continuousAt
    simpa using hftc.const_add (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  refine hd_int.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with s hs
  obtain ⟨hAm, hAn⟩ := aeMeas_and_int_toLpCLM hA (min t₀ s) (max t₀ s)
  exact ODE.l1LinearPropagator_eq_one_add_intervalIntegral hAm hAn s right_mem_uIcc

private lemma hasDerivAt_pi_fin {m : ℕ} {f : ℝ → Fin m → ℝ} {f' : Fin m → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi := hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt
  convert hpi using 1
  ext x
  simp

/-- Entrywise differentiability of the transition matrix `s ↦ Φ(s, t₀)` with derivative
`A(t) * Φ(t, t₀)`. -/
theorem hasDerivAt_ltvTransition_apply {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (t₀ t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s ↦ ltvTransition A s t₀ i j) ((A t * ltvTransition A t t₀) i j) t := by
  let ev1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.apply ℝ _ (PiLp.single 2 j 1)
  let ev2 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap
  have hd := (ev2.comp ev1).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_l1LinearPropagator hA t₀ t)
  refine hd.congr_deriv ?_
  have hmul : Matrix.toLpCLM 2 (A t) ∘L
      ODE.l1LinearPropagator (fun τ ↦ Matrix.toLpCLM 2 (A τ)) t t₀ =
      Matrix.toLpCLM 2 (A t * ltvTransition A t t₀) := by
    rw [Matrix.toLpCLM_mul, toLpCLM_two_ltvTransition]
  rw [ContinuousLinearMap.comp_apply, hmul]
  simp only [ev1, ev2, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.proj_apply,
    Matrix.toLpCLM_apply, PiLp.ofLp_single, Matrix.mulVec_single_one]
  rfl

/-- Every column orbit `s ↦ Φ(s, t₀) *ᵥ x₀` solves the LTV system `ẋ(t) = A(t) x(t)`. -/
theorem hasDerivAt_ltvTransition_mulVec {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (t₀ t : ℝ) (x₀ : Fin n → ℝ) :
    HasDerivAt (fun s ↦ ltvTransition A s t₀ *ᵥ x₀) (A t *ᵥ (ltvTransition A t t₀ *ᵥ x₀)) t := by
  refine hasDerivAt_pi_fin fun i ↦ ?_
  have hfun : (fun s ↦ (ltvTransition A s t₀ *ᵥ x₀) i) =
      fun s ↦ ∑ j : Fin n, ltvTransition A s t₀ i j * x₀ j := by
    funext s; simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  have hd : HasDerivAt (fun s ↦ ∑ j : Fin n, ltvTransition A s t₀ i j * x₀ j)
      (∑ j : Fin n, (A t * ltvTransition A t t₀) i j * x₀ j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_ltvTransition_apply hA t₀ t i j).mul_const (x₀ j)
  refine hd.congr_deriv ?_
  rw [Matrix.mulVec_mulVec]
  rfl

/-- Uniqueness of solutions to `ẋ(t) = A(t) x(t)`: every solution satisfies
`x(t) = Φ(t, t₀) *ᵥ x(t₀)`. -/
theorem eq_ltvTransition_mulVec_of_hasDerivAt {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {x : ℝ → Fin n → ℝ} (hx : ∀ t : ℝ, HasDerivAt x (A t *ᵥ x t) t)
    (t t₀ : ℝ) :
    x t = ltvTransition A t t₀ *ᵥ x t₀ := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ e (x s)
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (Matrix.toLpCLM 2 (A s) (z s)) s := fun s ↦ by
    have h1 := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hx s)
    exact h1.congr_deriv (by simp [e, z, Matrix.toLpCLM_apply])
  have hz_cont : Continuous z :=
    continuous_iff_continuousAt.mpr fun s ↦ (hz_deriv s).continuousAt
  have hAz_cont : Continuous (fun s ↦ Matrix.toLpCLM 2 (A s) (z s)) :=
    isBoundedBilinearMap_apply.continuous.comp ((continuous_toLpCLM_comp hA).prodMk hz_cont)
  obtain ⟨hAm, hAn⟩ := aeMeas_and_int_toLpCLM hA (min t₀ t) (max t₀ t)
  have hzeq : z t = ODE.l1LinearPropagator (fun s ↦ Matrix.toLpCLM 2 (A s)) t t₀ (z t₀) :=
    ODE.eq_l1LinearPropagator_apply hAm hAn hz_cont.continuousOn fun r _ ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hz_deriv τ) (hAz_cont.intervalIntegrable t₀ r)
      exact eq_add_of_sub_eq' hftc.symm
  rw [← toLpCLM_two_ltvTransition] at hzeq
  have := congrArg WithLp.ofLp hzeq
  simpa [z, e, Matrix.toLpCLM_apply] using this

/-- Uniqueness of the matrix transition solution to `Φ'(t) = A(t) * Φ(t)` with `Φ(t₀) = 1`. -/
theorem eq_ltvTransition_of_hasDerivAt {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ} (hΦ0 : Φ t₀ = 1)
    (hΦd : ∀ t i j, HasDerivAt (fun s ↦ Φ s i j) ((A t * Φ t) i j) t) (t : ℝ) :
    Φ t = ltvTransition A t t₀ := by
  ext i j
  let x : ℝ → Fin n → ℝ := fun s k ↦ Φ s k j
  have hx : ∀ s : ℝ, HasDerivAt x (A s *ᵥ x s) s := fun s ↦
    hasDerivAt_pi_fin fun k ↦ (hΦd s k j).congr_deriv rfl
  have heq := congrFun (eq_ltvTransition_mulVec_of_hasDerivAt hA hx t t₀) i
  have hxt0 : x t₀ = Pi.single j 1 := by
    ext k
    simp [x, hΦ0, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hxt0, Matrix.mulVec_single_one] at heq
  exact heq

end LTVTransition

/-! ### Multiplicative compound of the transition matrix -/

section CompoundTransition

variable {n : ℕ}

/-- The `k`-th additive compound map `A ↦ A^{[k]}` is continuous on real matrices. -/
theorem continuous_addCompound (k : ℕ) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ addCompound k A) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := addCompound k
      map_add' := addCompound_add k
      map_smul' := addCompound_smul k }

private lemma hasDerivAt_multCompound_leibniz {k : ℕ} {B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hB0 : B 0 = 1)
    (hB : ∀ p q, HasDerivAt (fun ε : ℝ ↦ B ε p q) (A₀ p q) 0) (i j : Fin (n.choose k)) :
    HasDerivAt (fun ε : ℝ ↦ multCompound k (B ε) i j)
      (∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ •
          ∑ s : Fin k,
            (∏ r ∈ Finset.univ.erase s,
              (1 : Matrix (Fin n) (Fin n) ℝ)
                (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r)) *
              A₀ (lexEmbEquiv k n i (σ s)) (lexEmbEquiv k n j s)) 0 := by
  have hfun : (fun ε : ℝ ↦ multCompound k (B ε) i j) =
      fun ε : ℝ ↦ ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ •
          ∏ r : Fin k, B ε (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r) := by
    funext ε
    rw [multCompound_apply, Matrix.det_apply]
    rfl
  rw [hfun]
  refine HasDerivAt.fun_sum fun σ _ ↦ ?_
  have hprod :
      HasDerivAt (fun ε : ℝ ↦ ∏ r : Fin k, B ε (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r))
        (∑ s : Fin k,
          (∏ r ∈ Finset.univ.erase s,
            (1 : Matrix (Fin n) (Fin n) ℝ)
              (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r)) *
            A₀ (lexEmbEquiv k n i (σ s)) (lexEmbEquiv k n j s)) 0 := by
    have h0 := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin k)))
      (f := fun r ε ↦ B ε (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r))
      (f' := fun r ↦ A₀ (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r))
      (x := (0 : ℝ)) (fun r _ ↦ hB _ _)
    simpa [hB0, smul_eq_mul] using h0
  simpa [Units.smul_def, zsmul_eq_mul] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)

/-- Chain-rule derivative of `ε ↦ (B(ε))^{(k)}` at `ε = 0` along any curve `B` with `B(0) = 1`
and `B'(0) = A₀`. -/
theorem hasDerivAt_multCompound_at_one (k : ℕ) {B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hB0 : B 0 = 1)
    (hB : ∀ p q, HasDerivAt (fun ε : ℝ ↦ B ε p q) (A₀ p q) 0) (i j : Fin (n.choose k)) :
    HasDerivAt (fun ε : ℝ ↦ multCompound k (B ε) i j) (addCompound k A₀ i j) 0 := by
  have hlin : ∀ p q,
      HasDerivAt (fun ε : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) + ε • A₀) p q) (A₀ p q) 0 := by
    intro p q
    have h1 : HasDerivAt (fun ε : ℝ ↦ ε * A₀ p q) (1 * A₀ p q) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (A₀ p q)
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      h1.const_add ((1 : Matrix (Fin n) (Fin n) ℝ) p q)
  have h1 := hasDerivAt_multCompound_leibniz (B := fun ε ↦ 1 + ε • A₀) (by simp) hlin i j
  have h2 := hasDerivAt_multCompound_one_add_smul (k := k) A₀ i j
  rw [h2.unique h1]
  exact hasDerivAt_multCompound_leibniz hB0 hB i j

/-- The transition matrix of the `k`-th additive compound LTV system `ẏ = A^{[k]}(t) y` equals the
`k`-th multiplicative compound `(Φ(t, t₀))^{(k)}` of the transition matrix of `ẋ = A(t) x`. -/
theorem ltvTransition_addCompound {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (k : ℕ) (t t₀ : ℝ) :
    ltvTransition (fun s ↦ addCompound k (A s)) t t₀ =
      multCompound k (ltvTransition A t t₀) := by
  symm
  refine eq_ltvTransition_of_hasDerivAt ((continuous_addCompound k).comp hA)
    (Φ := fun s ↦ multCompound k (ltvTransition A s t₀))
    (by rw [ltvTransition_self, multCompound_one]) (fun s i j ↦ ?_) t
  have hB0 : ltvTransition A (s + 0) s = 1 := by simp
  have hB : ∀ p q, HasDerivAt (fun h : ℝ ↦ ltvTransition A (s + h) s p q) (A s p q) 0 := by
    intro p q
    have hd := hasDerivAt_ltvTransition_apply hA s s p q
    rw [ltvTransition_self, Matrix.mul_one] at hd
    have hshift : HasDerivAt (fun h : ℝ ↦ s + h) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
    have hd' : HasDerivAt (fun r ↦ ltvTransition A r s p q) (A s p q) (s + 0) := by
      simpa [add_zero] using hd
    simpa [Function.comp_def, mul_one] using hd'.comp (0 : ℝ) hshift
  have hcomp0 : ∀ p, HasDerivAt (fun h : ℝ ↦ multCompound k (ltvTransition A (s + h) s) i p)
      (addCompound k (A s) i p) 0 :=
    fun p ↦ hasDerivAt_multCompound_at_one k hB0 hB i p
  have hsum0 : HasDerivAt
      (fun h : ℝ ↦ ∑ p : Fin (n.choose k),
        multCompound k (ltvTransition A (s + h) s) i p *
          multCompound k (ltvTransition A s t₀) p j)
      ((addCompound k (A s) * multCompound k (ltvTransition A s t₀)) i j) 0 := by
    simpa only [Matrix.mul_apply] using
      HasDerivAt.fun_sum fun p _ ↦
        (hcomp0 p).mul_const (multCompound k (ltvTransition A s t₀) p j)
  have hfun0 : (fun h : ℝ ↦ multCompound k (ltvTransition A (s + h) t₀) i j) =
      fun h : ℝ ↦ ∑ p : Fin (n.choose k),
        multCompound k (ltvTransition A (s + h) s) i p *
          multCompound k (ltvTransition A s t₀) p j := by
    funext h
    rw [← ltvTransition_mul hA (s + h) s t₀, multCompound_mul, Matrix.mul_apply]
  rw [← hfun0] at hsum0
  have hsum0' : HasDerivAt (fun h : ℝ ↦ multCompound k (ltvTransition A (s + h) t₀) i j)
      ((addCompound k (A s) * multCompound k (ltvTransition A s t₀)) i j) (s - s) := by
    simpa [sub_self] using hsum0
  have hfinal := hsum0'.comp_sub_const s s
  simpa [add_sub_cancel] using hfinal

end CompoundTransition

/-! ### Uniform stability and Muldowney's stable-subspace characterization -/

section SubspaceCharacterization

variable {n : ℕ}

/-- Uniform stability of the LTV system `ẋ(t) = A(t) x(t)`: the induced Euclidean operator norm of
the transition matrix `Φ(t, s)` is uniformly bounded for all `s ≤ t`. -/
def IsUniformlyStableLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s ≤ t → ‖Matrix.toLpCLM 2 (ltvTransition A t s)‖ ≤ C

/-- Definitional equation for `IsUniformlyStableLTV`. -/
theorem isUniformlyStableLTV_def (A : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsUniformlyStableLTV A =
      (∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s ≤ t → ‖Matrix.toLpCLM 2 (ltvTransition A t s)‖ ≤ C) := by
  rfl

/-- Characterization of `IsUniformlyStableLTV`. -/
theorem isUniformlyStableLTV_iff {A : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsUniformlyStableLTV A ↔
      ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s ≤ t → ‖Matrix.toLpCLM 2 (ltvTransition A t s)‖ ≤ C := by rfl

private lemma orderEmb_val_le {k : ℕ} (β : Fin k ↪o Fin n) (r : Fin k) : r.val ≤ (β r).val := by
  rcases r with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : β ⟨m, Nat.lt_of_succ_lt hm⟩ < β ⟨m + 1, hm⟩ :=
      β.strictMono (Nat.lt_succ_self m)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm)) hlt)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prop_subspace_mp {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (hstab : IsUniformlyStableLTV A)
    (t₀ : ℝ)
    (hX : ∃ X : Submodule ℝ (Fin n → ℝ),
      Module.finrank ℝ X = n - k + 1 ∧
      ∀ x₀ ∈ X,
        Tendsto (fun t : ℝ ↦ ltvTransition A t t₀ *ᵥ x₀) atTop (𝓝 0)) :
    ∀ y : ℝ → Fin (n.choose k) → ℝ,
      (∀ t : ℝ, HasDerivAt y (addCompound k (A t) *ᵥ y t) t) →
      Tendsto y atTop (𝓝 0) := by
  rcases hX with ⟨X, hdimX, hdecay⟩
  rcases hstab with ⟨C, hCpos, hCbound⟩
  obtain ⟨Y, hXY⟩ := Submodule.exists_isCompl X
  have hdimY : Module.finrank ℝ Y = k - 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hXY
    rw [Module.finrank_fin_fun] at hadd
    omega
  let bY : Module.Basis (Fin (k - 1)) ℝ Y := Module.finBasisOfFinrankEq ℝ Y hdimY
  let bX : Module.Basis (Fin (n - k + 1)) ℝ X := Module.finBasisOfFinrankEq ℝ X hdimX
  let eSum : Fin (k - 1) ⊕ Fin (n - k + 1) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : (k - 1) + (n - k + 1) = n))
  let eProd : (↥Y × ↥X) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Submodule.prodEquivOfIsCompl Y X hXY.symm
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    ((bY.prod bX).map eProd).reindex eSum
  have hb_mem_X : ∀ j : Fin n, k - 1 ≤ j.val → b j ∈ X := by
    intro j hj
    let r : Fin (n - k + 1) := ⟨j.val - (k - 1), by omega⟩
    have heq : eSum (Sum.inr r) = j := by
      ext
      simp [eSum, r]
      omega
    rw [← heq]
    have hval : b (eSum (Sum.inr r)) = (bX r : Fin n → ℝ) := by
      simp only [b, eProd, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
        Module.Basis.map_apply, Module.Basis.prod_apply]
      change ((0 : ↥Y) : Fin n → ℝ) + (bX r : Fin n → ℝ) = (bX r : Fin n → ℝ)
      exact zero_add (bX r : Fin n → ℝ)
    rw [hval]
    exact (bX r).2
  let V : Matrix (Fin n) (Fin n) ℝ := (Pi.basisFun ℝ (Fin n)).toMatrix b
  have hV_unit : IsUnit V.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    refine isUnit_iff_exists.mpr ⟨b.toMatrix (Pi.basisFun ℝ (Fin n)), ?_, ?_⟩
    · exact Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℝ (Fin n)) b
    · exact Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun ℝ (Fin n))
  have hV_col : ∀ j : Fin n, V *ᵥ Pi.single j 1 = b j := by
    intro j
    ext i
    rw [Matrix.mulVec_single_one]
    simp [V, Module.Basis.toMatrix_apply]
  have hPhiV_col : ∀ t i j, (ltvTransition A t t₀ * V) i j = (ltvTransition A t t₀ *ᵥ b j) i := by
    intro t i j
    rw [← hV_col j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, t₀ ≤ t → ∀ i j : Fin n,
      |(ltvTransition A t t₀ * V) i j| ≤ M := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ ‖WithLp.toLp 2 (b j)‖)
    refine ⟨C * B, mul_nonneg hCpos.le (le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j : Fin n ↦ ‖WithLp.toLp 2 (b j)‖) (Finset.mem_univ ⟨0, by omega⟩))),
      fun t ht i j ↦ ?_⟩
    rw [hPhiV_col]
    have h1 : |(ltvTransition A t t₀ *ᵥ b j) i| ≤
        ‖Matrix.toLpCLM 2 (ltvTransition A t t₀) (WithLp.toLp 2 (b j))‖ := by
      simpa [Matrix.toLpCLM_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (Matrix.toLpCLM 2 (ltvTransition A t t₀) (WithLp.toLp 2 (b j))) i
    have h2 : ‖Matrix.toLpCLM 2 (ltvTransition A t t₀) (WithLp.toLp 2 (b j))‖ ≤
        ‖Matrix.toLpCLM 2 (ltvTransition A t t₀)‖ * ‖WithLp.toLp 2 (b j)‖ :=
      (Matrix.toLpCLM 2 (ltvTransition A t t₀)).le_opNorm _
    have h3 : ‖WithLp.toLp 2 (b j)‖ ≤ B :=
      Finset.le_sup' (fun q : Fin n ↦ ‖WithLp.toLp 2 (b q)‖) (Finset.mem_univ j)
    exact h1.trans (h2.trans (mul_le_mul (hCbound t₀ t ht) h3 (norm_nonneg _) hCpos.le))
  rcases hM_exists with ⟨M, hMnn, hMbound⟩
  have hcompV_zero : ∀ p q : Fin (n.choose k),
      Tendsto (fun t : ℝ ↦ multCompound k (ltvTransition A t t₀ * V) p q) atTop (𝓝 0) := by
    intro p q
    let α := lexEmbEquiv k n p
    let β := lexEmbEquiv k n q
    let rLast : Fin k := ⟨k - 1, by omega⟩
    have hβ_ge : k - 1 ≤ (β rLast).val := orderEmb_val_le β rLast
    have hfun : (fun t : ℝ ↦ multCompound k (ltvTransition A t t₀ * V) p q) =
        fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ r : Fin k, (ltvTransition A t t₀ * V) (α (σ r)) (β r) := by
      funext t
      rw [multCompound_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply]
      rfl
    rw [hfun]
    refine tendsto_finset_sum_zero Finset.univ fun σ _ ↦ ?_
    have hlast : Tendsto
        (fun t : ℝ ↦ (ltvTransition A t t₀ * V) (α (σ rLast)) (β rLast)) atTop (𝓝 0) := by
      have hdec := (tendsto_pi_nhds.mp (hdecay (b (β rLast)) (hb_mem_X (β rLast) hβ_ge)))
        (α (σ rLast))
      simpa only [hPhiV_col, Pi.zero_apply] using hdec
    have hterm : Tendsto
        (fun t : ℝ ↦ ∏ r : Fin k, (ltvTransition A t t₀ * V) (α (σ r)) (β r))
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun t : ℝ ↦
          |(ltvTransition A t t₀ * V) (α (σ rLast)) (β rLast)| * M ^ (k - 1))
          atTop (𝓝 0) := by
        simpa using hlast.abs.mul_const (M ^ (k - 1))
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [Real.norm_eq_abs, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rLast),
        abs_mul, Finset.abs_prod]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hprod_le : ∏ r ∈ Finset.univ.erase rLast,
          |(ltvTransition A t t₀ * V) (α (σ r)) (β r)| ≤
          ∏ _r ∈ Finset.univ.erase rLast, M :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ hMbound t ht _ _
      simpa [Finset.card_erase_of_mem (Finset.mem_univ rLast)] using hprod_le
    simpa using hterm.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hcomp_zero : ∀ i j : Fin (n.choose k),
      Tendsto (fun t : ℝ ↦ multCompound k (ltvTransition A t t₀) i j) atTop (𝓝 0) := by
    intro i j
    have hfun : (fun t : ℝ ↦ multCompound k (ltvTransition A t t₀) i j) =
        fun t : ℝ ↦ ∑ p : Fin (n.choose k),
          multCompound k (ltvTransition A t t₀ * V) i p * multCompound k V⁻¹ p j := by
      funext t
      have hmul : ltvTransition A t t₀ = (ltvTransition A t t₀ * V) * V⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV_unit, Matrix.mul_one]
      conv_lhs => rw [hmul, multCompound_mul]
      rfl
    rw [hfun]
    refine tendsto_finset_sum_zero Finset.univ fun p _ ↦ ?_
    simpa using (hcompV_zero i p).mul_const (multCompound k V⁻¹ p j)
  intro y hy
  rw [tendsto_pi_nhds]
  intro i
  have hyeq : ∀ t : ℝ, y t i = ∑ j : Fin (n.choose k),
      multCompound k (ltvTransition A t t₀) i j * y t₀ j := fun t ↦ by
    have h1 := eq_ltvTransition_mulVec_of_hasDerivAt
      (A := fun s ↦ addCompound k (A s)) ((continuous_addCompound k).comp hA) hy t t₀
    rw [ltvTransition_addCompound hA] at h1
    simpa [Matrix.mulVec, dotProduct] using congrFun h1 i
  simp_rw [hyeq]
  refine tendsto_finset_sum_zero Finset.univ fun j _ ↦ ?_
  simpa using (hcomp_zero i j).mul_const (y t₀ j)

private lemma norm_sq_toLpCLM_two_eq_inner (P : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toLpCLM 2 P v‖ ^ 2 = ⟪v, Matrix.toLpCLM 2 (Pᵀ * P) v⟫_ℝ := by
  have htoEuc : ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)),
      Matrix.toLpCLM 2 Q w = Q.toEuclideanLin w := fun Q w ↦ by
    ext i; simp [Matrix.toLpCLM_apply]
  rw [← real_inner_self_eq_norm_sq, Matrix.toLpCLM_mul, ContinuousLinearMap.comp_apply,
    htoEuc P v, htoEuc Pᵀ (P.toEuclideanLin v), ← Matrix.conjTranspose_eq_transpose_of_trivial P,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma norm_toLpCLM_two_of_transpose_mul_self {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (w : EuclideanSpace ℝ (Fin r)) :
    ‖Matrix.toLpCLM 2 Q w‖ = ‖w‖ := by
  have hsq : ‖Matrix.toLpCLM 2 Q w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_toLpCLM_two_eq_inner, hQ, Matrix.toLpCLM_one, one_apply_eq_self,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (Matrix.toLpCLM 2 Q w), norm_nonneg w]

private lemma prop_subspace_mpr {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (hstab : IsUniformlyStableLTV A)
    (t₀ : ℝ)
    (hy_all : ∀ y : ℝ → Fin (n.choose k) → ℝ,
      (∀ t : ℝ, HasDerivAt y (addCompound k (A t) *ᵥ y t) t) →
      Tendsto y atTop (𝓝 0)) :
    ∃ X : Submodule ℝ (Fin n → ℝ),
      Module.finrank ℝ X = n - k + 1 ∧
      ∀ x₀ ∈ X,
        Tendsto (fun t : ℝ ↦ ltvTransition A t t₀ *ᵥ x₀) atTop (𝓝 0) := by
  rcases hstab with ⟨C, hCpos, hCbound⟩
  have hcomp_entry : ∀ i j : Fin (n.choose k),
      Tendsto (fun t : ℝ ↦ multCompound k (ltvTransition A t t₀) i j) atTop (𝓝 0) := by
    intro i j
    let y : ℝ → Fin (n.choose k) → ℝ :=
      fun t ↦ ltvTransition (fun s ↦ addCompound k (A s)) t t₀ *ᵥ Pi.single j 1
    have hy_sol : ∀ t : ℝ, HasDerivAt y (addCompound k (A t) *ᵥ y t) t := fun t ↦
      hasDerivAt_ltvTransition_mulVec ((continuous_addCompound k).comp hA) t₀ t (Pi.single j 1)
    have hy0 := (tendsto_pi_nhds.mp (hy_all y hy_sol)) i
    simpa [y, ltvTransition_addCompound hA, Matrix.mulVec_single_one] using hy0
  have hcomp_norm : Tendsto (fun t : ℝ ↦ ‖Matrix.toLpCLM 2 (multCompound k (ltvTransition A t t₀))‖)
      atTop (𝓝 0) := by
    have hmat : Tendsto (fun t : ℝ ↦ multCompound k (ltvTransition A t t₀)) atTop (𝓝 0) := by
      have hfun : Tendsto (fun t : ℝ ↦ fun i j : Fin (n.choose k) ↦
          multCompound k (ltvTransition A t t₀) i j) atTop
          (𝓝 (0 : Fin (n.choose k) → Fin (n.choose k) → ℝ)) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hcomp_entry i j
      have hof : Continuous (Matrix.of : (Fin (n.choose k) → Fin (n.choose k) → ℝ) →
          Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ) :=
        continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
      exact (hof.tendsto 0).comp hfun
    have hc : Continuous (fun M : Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ ↦
        ‖Matrix.toLpCLM 2 M‖) := (Matrix.continuous_toLpCLM 2).norm
    simpa [Function.comp_def] using (hc.tendsto 0).comp hmat
  let P : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m ↦ ltvTransition A (t₀ + (m : ℝ)) t₀
  let M : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m ↦ (P m)ᵀ * P m
  have hH : ∀ m : ℕ, (M m).IsHermitian := fun m ↦ by
    change ((P m)ᵀ * P m)ᴴ = (P m)ᵀ * P m
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  let π : ℕ → Equiv.Perm (Fin n) := fun m ↦ Tuple.sortDesc (hH m).eigenvalues
  let d : ℕ → Fin n → ℝ := fun m i ↦ (hH m).eigenvalues (π m i)
  let v : ℕ → Fin n → EuclideanSpace ℝ (Fin n) := fun m i ↦ (hH m).eigenvectorBasis (π m i)
  have hd_anti : ∀ m : ℕ, Antitone (d m) := fun m ↦ Tuple.antitone_sortDesc (hH m).eigenvalues
  have hv_ortho : ∀ m : ℕ, Orthonormal ℝ (v m) := fun m ↦
    (hH m).eigenvectorBasis.orthonormal.comp (π m) (π m).injective
  have hv_norm_sq : ∀ m i, ‖Matrix.toLpCLM 2 (P m) (v m i)‖ ^ 2 = d m i := fun m i ↦ by
    rw [norm_sq_toLpCLM_two_eq_inner]
    have heig : Matrix.toLpCLM 2 (M m) (v m i) = d m i • v m i := by
      ext r
      rw [Matrix.toLpCLM_apply]
      exact congrFun ((hH m).mulVec_eigenvectorBasis (π m i)) r
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, (hv_ortho m).1 i, one_pow, mul_one]
  have hd_nonneg : ∀ m i, 0 ≤ d m i := fun m i ↦ by
    rw [← hv_norm_sq m i]; exact sq_nonneg _
  have hprod_le : ∀ m : ℕ,
      ∏ r : Fin k, d m ⟨r.val, lt_of_lt_of_le r.isLt hkn⟩ ≤
        ‖Matrix.toLpCLM 2 (multCompound k (P m))‖ ^ 2 := by
    intro m
    let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ (v m b).ofLp a
    have hVtV : Vᵀ * V = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply]
      have hinner : ⟪v m a, v m b⟫_ℝ = ∑ x : Fin n, V x a * V x b := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [V, mul_comm]
      rw [← hinner]
      exact (orthonormal_iff_ite.mp (hv_ortho m)) a b
    have hdiag : Vᵀ * M m * V = Matrix.diagonal (d m) := by
      ext a b
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
      have hMV : ∀ x, (M m * V) x b = d m b * V x b := fun x ↦ by
        have hmv := congrFun ((hH m).mulVec_eigenvectorBasis (π m b)) x
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, v, d] using hmv
      have hsum : ∑ x : Fin n, Vᵀ a x * (M m * V) x b =
          d m b * ∑ x : Fin n, V x a * V x b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Matrix.transpose_apply, hMV x]
        ring
      rw [hsum]
      have hinner : ∑ x : Fin n, V x a * V x b = if a = b then 1 else 0 := by
        have h1 : Vᵀ * V = 1 := hVtV
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h1 a) b
      rw [hinner]
      split_ifs with hab
      · subst hab; ring
      · ring
    let Q : Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ :=
      multCompound k (P m) * multCompound k V
    have hQtQ : Qᵀ * Q =
        Matrix.diagonal (fun α : Fin (n.choose k) ↦ ∏ r : Fin k, d m (lexEmbEquiv k n α r)) := by
      have h1 : Qᵀ * Q = multCompound k (Vᵀ * M m * V) := by
        simp only [Q, M, Matrix.transpose_mul, multCompound_mul, multCompound_transpose,
          Matrix.mul_assoc]
      rw [h1, hdiag, multCompound_diagonal]
    have hVk_ortho : (multCompound k V)ᵀ * multCompound k V = 1 := by
      rw [← multCompound_transpose, ← multCompound_mul, hVtV, multCompound_one]
    let α₀Emb : Fin k ↪o Fin n := Fin.castLEOrderEmb hkn
    let α₀ : Fin (n.choose k) := (lexEmbEquiv k n).symm α₀Emb
    let e₀ : EuclideanSpace ℝ (Fin (n.choose k)) := PiLp.single 2 α₀ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hprod_eq : ∏ r : Fin k, d m ⟨r.val, lt_of_lt_of_le r.isLt hkn⟩ =
        ‖Matrix.toLpCLM 2 Q e₀‖ ^ 2 := by
      rw [norm_sq_toLpCLM_two_eq_inner, hQtQ]
      have hdiag_e₀ : Matrix.toLpCLM 2
          (Matrix.diagonal (fun α : Fin (n.choose k) ↦ ∏ r : Fin k, d m (lexEmbEquiv k n α r)))
          e₀ = (∏ r : Fin k, d m (lexEmbEquiv k n α₀ r)) • e₀ := by
        ext α
        simp [e₀, Matrix.toLpCLM_apply, PiLp.single_apply, mul_ite]
      rw [hdiag_e₀, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
      have hlex : lexEmbEquiv k n α₀ = α₀Emb := Equiv.apply_symm_apply _ _
      simp only [hlex, α₀Emb, Fin.castLEOrderEmb_apply]
      rfl
    rw [hprod_eq]
    have hQ_apply : Matrix.toLpCLM 2 Q e₀ =
        Matrix.toLpCLM 2 (multCompound k (P m)) (Matrix.toLpCLM 2 (multCompound k V) e₀) := by
      simp [Q, Matrix.toLpCLM_mul]
    rw [hQ_apply]
    have hle : ‖Matrix.toLpCLM 2 (multCompound k (P m))
        (Matrix.toLpCLM 2 (multCompound k V) e₀)‖ ≤
        ‖Matrix.toLpCLM 2 (multCompound k (P m))‖ := by
      calc ‖Matrix.toLpCLM 2 (multCompound k (P m))
            (Matrix.toLpCLM 2 (multCompound k V) e₀)‖
          ≤ ‖Matrix.toLpCLM 2 (multCompound k (P m))‖ *
            ‖Matrix.toLpCLM 2 (multCompound k V) e₀‖ :=
            (Matrix.toLpCLM 2 (multCompound k (P m))).le_opNorm _
        _ = ‖Matrix.toLpCLM 2 (multCompound k (P m))‖ := by
            rw [norm_toLpCLM_two_of_transpose_mul_self hVk_ortho, he₀_norm, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hdk_zero : Tendsto (fun m : ℕ ↦ d m ⟨k - 1, by omega⟩) atTop (𝓝 0) := by
    have hseq : Tendsto (fun m : ℕ ↦ ‖Matrix.toLpCLM 2 (multCompound k (P m))‖ ^ 2)
        atTop (𝓝 0) := by
      have ht : Tendsto (fun m : ℕ ↦ t₀ + (m : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop t₀ tendsto_natCast_atTop_atTop
      simpa using ((hcomp_norm.comp ht).pow 2)
    rw [Metric.tendsto_atTop] at hseq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hseq (ε ^ k) (pow_pos hε k)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hpow : (d m ⟨k - 1, by omega⟩) ^ k ≤
        ‖Matrix.toLpCLM 2 (multCompound k (P m))‖ ^ 2 := by
      calc (d m ⟨k - 1, by omega⟩) ^ k
          = ∏ _r : Fin k, d m ⟨k - 1, by omega⟩ := by simp
        _ ≤ ∏ r : Fin k, d m ⟨r.val, lt_of_lt_of_le r.isLt hkn⟩ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ hd_nonneg m _) fun r _ ↦ ?_
            exact hd_anti m (show (⟨r.val, lt_of_lt_of_le r.isLt hkn⟩ : Fin n) ≤ ⟨k - 1, by omega⟩
              by simp only [Fin.le_def]; omega)
        _ ≤ ‖Matrix.toLpCLM 2 (multCompound k (P m))‖ ^ 2 := hprod_le m
    have hlt_pow : (d m ⟨k - 1, by omega⟩) ^ k < ε ^ k := by
      have hNm := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hNm
      exact lt_of_le_of_lt hpow hNm
    have hlt : d m ⟨k - 1, by omega⟩ < ε := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (pow_le_pow_left₀ hε.le hge k) hlt_pow
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg m _)]
    exact hlt
  let idx : Fin (n - k + 1) → Fin n := fun j ↦ ⟨k - 1 + j.val, by omega⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ by
    ext
    have := congrArg Fin.val h
    dsimp [idx] at this
    omega
  have hv_tail_zero : ∀ j : Fin (n - k + 1),
      Tendsto (fun m : ℕ ↦ ‖Matrix.toLpCLM 2 (P m) (v m (idx j))‖) atTop (𝓝 0) := by
    intro j
    have hsq_zero : Tendsto (fun m : ℕ ↦ d m (idx j)) atTop (𝓝 0) := by
      refine squeeze_zero (fun m ↦ hd_nonneg m (idx j)) (fun m ↦ ?_) hdk_zero
      exact hd_anti m (show (⟨k - 1, by omega⟩ : Fin n) ≤ idx j by simp [idx, Fin.le_def])
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun m ↦ ?_
    rw [← hv_norm_sq m (idx j), Real.sqrt_sq (norm_nonneg _)]
  let u : ℕ → (Fin (n - k + 1) → EuclideanSpace ℝ (Fin n)) := fun m j ↦ v m (idx j)
  let K : Set (Fin (n - k + 1) → EuclideanSpace ℝ (Fin n)) :=
    Set.univ.pi fun _ ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1
  have hu_mem : ∀ m : ℕ, u m ∈ K := fun m j _ ↦ by
    simp [u, (hv_ortho m).1 (idx j)]
  obtain ⟨w, _, φ, hφ_mono, hw_lim⟩ := hK_compact.tendsto_subseq hu_mem
  have hw_j_lim : ∀ j : Fin (n - k + 1), Tendsto (fun r : ℕ ↦ v (φ r) (idx j)) atTop (𝓝 (w j)) :=
    fun j ↦ (tendsto_pi_nhds.mp hw_lim) j
  have hw_ortho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hlim_inner : Tendsto (fun r : ℕ ↦ ⟪v (φ r) (idx j₁), v (φ r) (idx j₂)⟫_ℝ)
        atTop (𝓝 ⟪w j₁, w j₂⟫_ℝ) := (hw_j_lim j₁).inner (hw_j_lim j₂)
    have hconst : (fun r : ℕ ↦ ⟪v (φ r) (idx j₁), v (φ r) (idx j₂)⟫_ℝ) =
        fun _ ↦ if j₁ = j₂ then (1 : ℝ) else 0 := by
      funext r
      rw [orthonormal_iff_ite.mp (hv_ortho (φ r))]
      simp [hidx_inj.eq_iff]
    rw [hconst] at hlim_inner
    exact tendsto_nhds_unique hlim_inner tendsto_const_nhds
  let wVec : Fin (n - k + 1) → (Fin n → ℝ) := fun j ↦ (w j).ofLp
  have hw_linIndep : LinearIndependent ℝ wVec := by
    have h1 : LinearIndependent ℝ w := hw_ortho.linearIndependent
    exact h1.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap (LinearEquiv.ker _)
  let X : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range wVec)
  have hX_dim : Module.finrank ℝ X = n - k + 1 := by
    rw [finrank_span_eq_card hw_linIndep, Fintype.card_fin]
  have hw_decay : ∀ j : Fin (n - k + 1),
      Tendsto (fun t : ℝ ↦ ltvTransition A t t₀ *ᵥ wVec j) atTop (𝓝 0) := by
    intro j
    have hnorm_zero : Tendsto (fun t : ℝ ↦ ‖Matrix.toLpCLM 2 (ltvTransition A t t₀) (w j)‖)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1_ev : ∀ᶠ r in atTop, ‖w j - v (φ r) (idx j)‖ < ε / (2 * C ^ 2) := by
        have hdist : Tendsto (fun r : ℕ ↦ dist (v (φ r) (idx j)) (w j)) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp (hw_j_lim j)
        have hpos : 0 < ε / (2 * C ^ 2) := by positivity
        filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hdist) _ hpos)] with r hr
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm] at hr
        exact hr
      have h2_ev : ∀ᶠ r in atTop,
          ‖Matrix.toLpCLM 2 (P (φ r)) (v (φ r) (idx j))‖ < ε / (2 * C) := by
        have hsub := (hv_tail_zero j).comp hφ_mono.tendsto_atTop
        have hpos : 0 < ε / (2 * C) := by positivity
        filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hsub) _ hpos)] with r hr
        dsimp only [Function.comp_def] at hr
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hr
        exact hr
      obtain ⟨r, hr1, hr2⟩ := (h1_ev.and h2_ev).exists
      let s : ℝ := t₀ + (φ r : ℝ)
      have ht0_le_s : t₀ ≤ s := le_add_of_nonneg_right (Nat.cast_nonneg _)
      have hs_bound : ‖Matrix.toLpCLM 2 (ltvTransition A s t₀) (w j)‖ < ε / C := by
        have hsplit : Matrix.toLpCLM 2 (ltvTransition A s t₀) (w j) =
            Matrix.toLpCLM 2 (ltvTransition A s t₀) (w j - v (φ r) (idx j)) +
              Matrix.toLpCLM 2 (P (φ r)) (v (φ r) (idx j)) := by
          rw [map_sub]
          simp [P, s]
        rw [hsplit]
        have htri := norm_add_le
          (Matrix.toLpCLM 2 (ltvTransition A s t₀) (w j - v (φ r) (idx j)))
          (Matrix.toLpCLM 2 (P (φ r)) (v (φ r) (idx j)))
        have hterm1 : ‖Matrix.toLpCLM 2 (ltvTransition A s t₀) (w j - v (φ r) (idx j))‖ <
            ε / (2 * C) := by
          calc ‖Matrix.toLpCLM 2 (ltvTransition A s t₀) (w j - v (φ r) (idx j))‖
              ≤ ‖Matrix.toLpCLM 2 (ltvTransition A s t₀)‖ * ‖w j - v (φ r) (idx j)‖ :=
                (Matrix.toLpCLM 2 (ltvTransition A s t₀)).le_opNorm _
            _ ≤ C * ‖w j - v (φ r) (idx j)‖ :=
                mul_le_mul_of_nonneg_right (hCbound t₀ s ht0_le_s) (norm_nonneg _)
            _ < C * (ε / (2 * C ^ 2)) := mul_lt_mul_of_pos_left hr1 hCpos
            _ = ε / (2 * C) := by field_simp [hCpos.ne']
        have hsum_eq : ε / (2 * C) + ε / (2 * C) = ε / C := by ring
        linarith
      refine ⟨s, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hsemi : Matrix.toLpCLM 2 (ltvTransition A t t₀) (w j) =
          Matrix.toLpCLM 2 (ltvTransition A t s)
            (Matrix.toLpCLM 2 (ltvTransition A s t₀) (w j)) := by
        rw [← ltvTransition_mul hA t s t₀, Matrix.toLpCLM_mul, ContinuousLinearMap.comp_apply]
      rw [hsemi]
      calc ‖Matrix.toLpCLM 2 (ltvTransition A t s)
            (Matrix.toLpCLM 2 (ltvTransition A s t₀) (w j))‖
          ≤ ‖Matrix.toLpCLM 2 (ltvTransition A t s)‖ *
            ‖Matrix.toLpCLM 2 (ltvTransition A s t₀) (w j)‖ :=
            (Matrix.toLpCLM 2 (ltvTransition A t s)).le_opNorm _
        _ ≤ C * ‖Matrix.toLpCLM 2 (ltvTransition A s t₀) (w j)‖ :=
            mul_le_mul_of_nonneg_right (hCbound s t ht) (norm_nonneg _)
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hs_bound hCpos
        _ = ε := mul_div_cancel₀ ε hCpos.ne'
    have hlp_zero : Tendsto (fun t : ℝ ↦ Matrix.toLpCLM 2 (ltvTransition A t t₀) (w j))
        atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
    have hcont : Continuous (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap.continuous
    simpa [Function.comp_def, wVec, Matrix.toLpCLM_apply] using (hcont.tendsto 0).comp hlp_zero
  let S : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {x₀ | Tendsto (fun t : ℝ ↦ ltvTransition A t t₀ *ᵥ x₀) atTop (𝓝 0)}
      add_mem' := fun hx hy ↦ by
        change Tendsto (fun t : ℝ ↦ ltvTransition A t t₀ *ᵥ (_ + _)) atTop (𝓝 0)
        simpa [Matrix.mulVec_add] using hx.add hy
      zero_mem' := by
        change Tendsto (fun t : ℝ ↦ ltvTransition A t t₀ *ᵥ (0 : Fin n → ℝ)) atTop (𝓝 0)
        simp
      smul_mem' := fun c _ hx ↦ by
        change Tendsto (fun t : ℝ ↦ ltvTransition A t t₀ *ᵥ (c • _)) atTop (𝓝 0)
        simpa [Matrix.mulVec_smul] using hx.const_smul c }
  have hXS : X ≤ S := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hw_decay j)
  exact ⟨X, hX_dim, fun x₀ hx₀ ↦ hXS hx₀⟩

/-- **Muldowney's stable-subspace characterization**: for a uniformly stable LTV system
`ẋ(t) = A(t) x(t)` with continuous `A` and `1 ≤ k ≤ n`, the existence of an
`(n - k + 1)`-dimensional linear subspace `X ⊆ ℝⁿ` whose trajectories from time `t₀` converge to
the origin is equivalent to global convergence to the origin of every solution of the `k`-th
additive compound system `ẏ(t) = A^{[k]}(t) y(t)`. -/
theorem prop_subspace {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (hstab : IsUniformlyStableLTV A)
    (t₀ : ℝ) :
    (∃ X : Submodule ℝ (Fin n → ℝ),
      Module.finrank ℝ X = n - k + 1 ∧
      ∀ x₀ ∈ X,
        Tendsto (fun t : ℝ ↦ ltvTransition A t t₀ *ᵥ x₀) atTop (𝓝 0)) ↔
    (∀ y : ℝ → Fin (n.choose k) → ℝ,
      (∀ t : ℝ, HasDerivAt y (addCompound k (A t) *ᵥ y t) t) →
      Tendsto y atTop (𝓝 0)) :=
  ⟨prop_subspace_mp hk1 hkn hA hstab t₀, prop_subspace_mpr hk1 hkn hA hstab t₀⟩

end SubspaceCharacterization

/-! ### Logarithmic-norm sufficient condition for stable subspaces -/

section LogNormCorollary

variable {n : ℕ}

/-- If an induced logarithmic norm of `A^{[k]}(t)` is uniformly bounded above by `-η < 0` for
`t ≥ t₀`, then every solution of `ẏ(t) = A^{[k]}(t) y(t)` converges to the origin as `t → ∞`. -/
theorem tendsto_zero_of_inducedLogNorm_addCompound_le {k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin (n.choose k) → ℝ) ≃L[ℝ] E)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {t₀ η : ℝ} (hη : 0 < η)
    (hμ : ∀ t : ℝ, t₀ ≤ t → inducedLogNorm e (addCompound k (A t)) ≤ -η) :
    ∀ y : ℝ → Fin (n.choose k) → ℝ,
      (∀ t : ℝ, HasDerivAt y (addCompound k (A t) *ᵥ y t) t) →
      Tendsto y atTop (𝓝 0) := by
  intro y hy
  have : FiniteDimensional ℝ E := e.toLinearEquiv.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let L : ℝ → E →L[ℝ] E := fun t ↦
    e.toContinuousLinearMap ∘L (addCompound k (A t)).mulVecLin.toContinuousLinearMap ∘L
      e.symm.toContinuousLinearMap
  let z : ℝ → E := fun t ↦ e (y t)
  have hL_cont : Continuous L := by
    let ΦL : Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ →ₗ[ℝ] (E →L[ℝ] E) :=
      { toFun := fun M ↦ e.toContinuousLinearMap ∘L M.mulVecLin.toContinuousLinearMap ∘L
          e.symm.toContinuousLinearMap
        map_add' := fun M₁ M₂ ↦ by
          ext x
          change e ((M₁ + M₂) *ᵥ e.symm x) = e (M₁ *ᵥ e.symm x) + e (M₂ *ᵥ e.symm x)
          rw [Matrix.add_mulVec, map_add]
        map_smul' := fun c M ↦ by
          ext x
          change e ((c • M) *ᵥ e.symm x) = c • e (M *ᵥ e.symm x)
          rw [Matrix.smul_mulVec, map_smul] }
    exact (LinearMap.continuous_of_finiteDimensional ΦL).comp ((continuous_addCompound k).comp hA)
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (L t (z t)) t := fun t ↦ by
    have hd := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hy t)
    exact hd.congr_deriv (by simp [L, z])
  have hz_cont : Continuous z :=
    continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt
  have hLz_cont : Continuous (fun s ↦ L s (z s)) :=
    isBoundedBilinearMap_apply.continuous.comp (hL_cont.prodMk hz_cont)
  have hz_bound : ∀ t : ℝ, t₀ ≤ t → ‖z t‖ ≤ ‖z t₀‖ * Real.exp (-η * (t - t₀)) := by
    intro t ht
    have hLz_int : IntegrableOn (fun s ↦ L s (z s)) (Icc t₀ t) :=
      hLz_cont.continuousOn.integrableOn_Icc
    have hz_eq_int : ∀ r ∈ Icc t₀ t, z r = z t₀ + ∫ s in t₀..r, L s (z s) := fun r _ ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hz_deriv s) (hLz_cont.intervalIntegrable t₀ r)
      exact eq_add_of_sub_eq' hftc.symm
    obtain ⟨hz_ac, hz_ae⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        ht hLz_int).mpr hz_eq_int
    have hcl := ODE.norm_le_mul_exp_integral_logNorm ht hL_cont.aestronglyMeasurable
      hL_cont.norm.continuousOn.integrableOn_Icc hz_ac hz_ae t (right_mem_Icc.mpr ht)
    have hint_le : ∫ s in t₀..t, (L s).logNorm ≤ -η * (t - t₀) := by
      have hlog_int : IntervalIntegrable (fun s ↦ (L s).logNorm) volume t₀ t :=
        (ContinuousLinearMap.continuous_logNorm.comp hL_cont).intervalIntegrable t₀ t
      have hmono := intervalIntegral.integral_mono_on ht hlog_int intervalIntegrable_const
        fun s hs ↦ by
          have : (L s).logNorm = inducedLogNorm e (addCompound k (A s)) :=
            (inducedLogNorm_def e (addCompound k (A s))).symm
          rw [this]
          exact hμ s hs.1
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
    exact hcl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (norm_nonneg _))
  have hexp_zero : Tendsto (fun t : ℝ ↦ ‖z t₀‖ * Real.exp (-η * (t - t₀))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -η * (t - t₀)) atTop atBot := by
      have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
      have hmul := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) hsub
      exact hmul
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ‖z t₀‖
  have hz_zero : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact hz_bound t ht)
        hexp_zero
  have hy_eq : y = fun t ↦ e.symm (z t) := by
    funext t; simp [z]
  rw [hy_eq]
  simpa [Function.comp_def] using (e.symm.continuous.tendsto 0).comp hz_zero

/-- If a continuous LTV system `ẋ(t) = A(t) x(t)` is uniformly stable and satisfies
`μ(A^{[k]}(t)) ≤ -η < 0` for all `t ≥ t₀` with respect to an induced logarithmic norm, then it
admits an `(n - k + 1)`-dimensional linear subspace of solutions converging to the origin. -/
theorem exists_stable_subspace_of_inducedLogNorm {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin (n.choose k) → ℝ) ≃L[ℝ] E)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (hstab : IsUniformlyStableLTV A)
    {t₀ η : ℝ} (hη : 0 < η)
    (hμ : ∀ t : ℝ, t₀ ≤ t → inducedLogNorm e (addCompound k (A t)) ≤ -η) :
    ∃ X : Submodule ℝ (Fin n → ℝ),
      Module.finrank ℝ X = n - k + 1 ∧
      ∀ x₀ ∈ X,
        Tendsto (fun t : ℝ ↦ ltvTransition A t t₀ *ᵥ x₀) atTop (𝓝 0) :=
  (prop_subspace hk1 hkn hA hstab t₀).mpr
    (tendsto_zero_of_inducedLogNorm_addCompound_le e hA hη hμ)

/-- Specialization of `exists_stable_subspace_of_inducedLogNorm` to a scaled `ℓ^p` logarithmic
norm `scaledLpLogNorm p H` with invertible scaling matrix `H`. -/
theorem exists_stable_subspace_of_scaledLpLogNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {H : Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ} (hH : IsUnit H.det)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (hstab : IsUniformlyStableLTV A)
    {t₀ η : ℝ} (hη : 0 < η)
    (hμ : ∀ t : ℝ, t₀ ≤ t → scaledLpLogNorm p H (addCompound k (A t)) ≤ -η) :
    ∃ X : Submodule ℝ (Fin n → ℝ),
      Module.finrank ℝ X = n - k + 1 ∧
      ∀ x₀ ∈ X,
        Tendsto (fun t : ℝ ↦ ltvTransition A t t₀ *ᵥ x₀) atTop (𝓝 0) := by
  let eLp : (Fin (n.choose k) → ℝ) ≃L[ℝ] WithLp p (Fin (n.choose k) → ℝ) :=
    (WithLp.linearEquiv p ℝ (Fin (n.choose k) → ℝ)).symm.toContinuousLinearEquiv
  let eH : (Fin (n.choose k) → ℝ) ≃L[ℝ] WithLp p (Fin (n.choose k) → ℝ) :=
    ((Matrix.toLin' H).equivOfDetNeZero
      (show LinearMap.det (Matrix.toLin' H) ≠ 0 by
        rw [LinearMap.det_toLin']; exact hH.ne_zero)).toContinuousLinearEquiv.trans eLp
  refine exists_stable_subspace_of_inducedLogNorm hk1 hkn eH hA hstab hη fun t ht ↦ ?_
  have heq : inducedLogNorm eH (addCompound k (A t)) =
      scaledLpLogNorm p H (addCompound k (A t)) := by
    rw [← scaledLogNorm_inducedLogNorm eLp hH (addCompound k (A t)), scaledLogNorm_def,
      inducedLogNorm_withLp p, scaledLpLogNorm_def]
  rw [heq]
  exact hμ t ht

end LogNormCorollary

/-! ### Explicit planar LTV example -/

section PlanarExample

/-- Explicit `2 × 2` continuous LTV coefficient matrix `A(t)` from the planar stable-subspace
example. -/
noncomputable def exampleLTVMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) •
    !![-3 + 3 * Real.cos t ^ 2, 2 - 3 * Real.cos t * Real.sin t;
      -2 - 3 * Real.cos t * Real.sin t, -3 + 3 * Real.sin t ^ 2]

/-- Definitional equation for `exampleLTVMatrix`. -/
theorem exampleLTVMatrix_def (t : ℝ) :
    exampleLTVMatrix t =
      (1 / 2 : ℝ) •
        !![-3 + 3 * Real.cos t ^ 2, 2 - 3 * Real.cos t * Real.sin t;
          -2 - 3 * Real.cos t * Real.sin t, -3 + 3 * Real.sin t ^ 2] := by rfl

/-- Explicit transition matrix `Φ(t, t₀)` of the planar LTV example. -/
noncomputable def exampleLTVPhi (t t₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *
    Matrix.diagonal ![1, Real.exp (-3 * (t - t₀) / 2)] *
    !![Real.cos t₀, -Real.sin t₀; Real.sin t₀, Real.cos t₀]

/-- Definitional equation for `exampleLTVPhi`. -/
theorem exampleLTVPhi_def (t t₀ : ℝ) :
    exampleLTVPhi t t₀ =
      !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *
        Matrix.diagonal ![1, Real.exp (-3 * (t - t₀) / 2)] *
        !![Real.cos t₀, -Real.sin t₀; Real.sin t₀, Real.cos t₀] := by rfl

private noncomputable def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

private lemma rotMat_transpose_mul_self (θ : ℝ) : (rotMat θ)ᵀ * rotMat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

private lemma rotMat_mul_transpose_self (θ : ℝ) : rotMat θ * (rotMat θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

private lemma exampleLTVPhi_eq_rot (t t₀ : ℝ) :
    exampleLTVPhi t t₀ =
      rotMat t * Matrix.diagonal ![1, Real.exp (-3 * (t - t₀) / 2)] * (rotMat t₀)ᵀ := by
  rw [exampleLTVPhi_def]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

/-- Continuity of `exampleLTVMatrix`. -/
theorem continuous_exampleLTVMatrix : Continuous exampleLTVMatrix := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [exampleLTVMatrix_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] <;>
    fun_prop

/-- At `t = t₀`, the explicit transition matrix `exampleLTVPhi t₀ t₀` is the identity matrix. -/
@[simp]
theorem exampleLTVPhi_self (t₀ : ℝ) : exampleLTVPhi t₀ t₀ = 1 := by
  rw [exampleLTVPhi_eq_rot]
  have hdiag :
      Matrix.diagonal ![1, Real.exp (-3 * (t₀ - t₀) / 2)] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.mul_one, rotMat_mul_transpose_self]

/-- Entrywise derivative identity for `exampleLTVPhi`:
`(d/dt) Φ(t, t₀) = exampleLTVMatrix(t) * Φ(t, t₀)`. -/
theorem hasDerivAt_exampleLTVPhi (t₀ t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s ↦ exampleLTVPhi s t₀ i j)
      ((exampleLTVMatrix t * exampleLTVPhi t t₀) i j) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-3 * (s - t₀) / 2))
      ((-3 / 2 : ℝ) * Real.exp (-3 * (t - t₀) / 2)) t := by
    have hlin : HasDerivAt (fun s ↦ -3 * (s - t₀) / 2) (-3 / 2) t := by
      have h1 : HasDerivAt (fun s ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      simpa using (h1.const_mul (-3 : ℝ)).div_const (2 : ℝ)
    simpa [mul_comm] using hlin.exp
  have hcos := Real.hasDerivAt_cos t
  have hsin := Real.hasDerivAt_sin t
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hfun : (fun s ↦ exampleLTVPhi s t₀ 0 0) =
        fun s ↦ Real.cos s * Real.cos t₀ +
          Real.sin s * Real.exp (-3 * (s - t₀) / 2) * Real.sin t₀ := by
      funext s
      simp [exampleLTVPhi_def, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
    rw [hfun]
    have hd := (hcos.mul_const (Real.cos t₀)).add
      ((hsin.mul hexp).mul_const (Real.sin t₀))
    refine hd.congr_deriv ?_
    simp only [exampleLTVMatrix_def, exampleLTVPhi_def, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, ↓reduceIte,
      Fin.zero_ne_one, h10]
    linear_combination (-3 / 2 * Real.cos t * Real.cos t₀) * htrig
  · have hfun : (fun s ↦ exampleLTVPhi s t₀ 0 1) =
        fun s ↦ Real.cos s * (-Real.sin t₀) +
          Real.sin s * Real.exp (-3 * (s - t₀) / 2) * Real.cos t₀ := by
      funext s
      simp [exampleLTVPhi_def, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
    rw [hfun]
    have hd := (hcos.mul_const (-Real.sin t₀)).add
      ((hsin.mul hexp).mul_const (Real.cos t₀))
    refine hd.congr_deriv ?_
    simp only [exampleLTVMatrix_def, exampleLTVPhi_def, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, ↓reduceIte,
      Fin.zero_ne_one, h10]
    linear_combination (3 / 2 * Real.cos t * Real.sin t₀) * htrig
  · have hfun : (fun s ↦ exampleLTVPhi s t₀ 1 0) =
        fun s ↦ -Real.sin s * Real.cos t₀ +
          Real.cos s * Real.exp (-3 * (s - t₀) / 2) * Real.sin t₀ := by
      funext s
      simp [exampleLTVPhi_def, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
    rw [hfun]
    have hd := (hsin.neg.mul_const (Real.cos t₀)).add
      ((hcos.mul hexp).mul_const (Real.sin t₀))
    refine hd.congr_deriv ?_
    simp only [exampleLTVMatrix_def, exampleLTVPhi_def, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, ↓reduceIte,
      Fin.zero_ne_one, h10]
    linear_combination (3 / 2 * Real.sin t * Real.cos t₀) * htrig
  · have hfun : (fun s ↦ exampleLTVPhi s t₀ 1 1) =
        fun s ↦ -Real.sin s * (-Real.sin t₀) +
          Real.cos s * Real.exp (-3 * (s - t₀) / 2) * Real.cos t₀ := by
      funext s
      simp [exampleLTVPhi_def, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
    rw [hfun]
    have hd := (hsin.neg.mul_const (-Real.sin t₀)).add
      ((hcos.mul hexp).mul_const (Real.cos t₀))
    refine hd.congr_deriv ?_
    simp only [exampleLTVMatrix_def, exampleLTVPhi_def, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, ↓reduceIte,
      Fin.zero_ne_one, h10]
    linear_combination (-3 / 2 * Real.sin t * Real.sin t₀) * htrig

/-- The fundamental transition matrix of `exampleLTVMatrix` coincides with `exampleLTVPhi`. -/
theorem ltvTransition_exampleLTVMatrix (t t₀ : ℝ) :
    ltvTransition exampleLTVMatrix t t₀ = exampleLTVPhi t t₀ :=
  (eq_ltvTransition_of_hasDerivAt continuous_exampleLTVMatrix
    (Φ := fun s ↦ exampleLTVPhi s t₀) (exampleLTVPhi_self t₀)
    (hasDerivAt_exampleLTVPhi t₀) t).symm

/-- The planar LTV example is uniformly stable with uniform operator-norm bound `1`. -/
theorem isUniformlyStableLTV_exampleLTVMatrix : IsUniformlyStableLTV exampleLTVMatrix := by
  refine ⟨1, zero_lt_one, fun s t hst ↦ ?_⟩
  rw [ltvTransition_exampleLTVMatrix, exampleLTVPhi_eq_rot]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, Matrix.toLpCLM_mul, Matrix.toLpCLM_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have h1 := norm_toLpCLM_two_of_transpose_mul_self (rotMat_transpose_mul_self t)
    (Matrix.toLpCLM 2 (Matrix.diagonal ![1, Real.exp (-3 * (t - s) / 2)])
      (Matrix.toLpCLM 2 (rotMat s)ᵀ x))
  have h3 := norm_toLpCLM_two_of_transpose_mul_self (Q := (rotMat s)ᵀ)
    (by rw [Matrix.transpose_transpose]; exact rotMat_mul_transpose_self s) x
  rw [h1]
  have hdiag_norm : ‖Matrix.toLpCLM 2 (Matrix.diagonal ![1, Real.exp (-3 * (t - s) / 2)])‖ ≤ 1 := by
    rw [Matrix.norm_toLpCLM_diagonal]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
  calc ‖Matrix.toLpCLM 2 (Matrix.diagonal ![1, Real.exp (-3 * (t - s) / 2)])
        (Matrix.toLpCLM 2 (rotMat s)ᵀ x)‖
      ≤ ‖Matrix.toLpCLM 2 (Matrix.diagonal ![1, Real.exp (-3 * (t - s) / 2)])‖ *
        ‖Matrix.toLpCLM 2 (rotMat s)ᵀ x‖ :=
        (Matrix.toLpCLM 2 (Matrix.diagonal ![1, Real.exp (-3 * (t - s) / 2)])).le_opNorm _
    _ ≤ 1 * ‖x‖ := by rw [h3]; exact mul_le_mul_of_nonneg_right hdiag_norm (norm_nonneg _)
    _ = ‖x‖ := one_mul _

/-- The planar LTV example is not `1`-contractive: starting from `(cos t₀, -sin t₀)ᵀ`, the
trajectory stays on the unit circle for all `t` and does not converge to the origin. -/
theorem exampleLTVMatrix_not_contractive (t₀ : ℝ) :
    ∃ x₀ : Fin 2 → ℝ,
      (∀ t : ℝ, ‖WithLp.toLp 2 (ltvTransition exampleLTVMatrix t t₀ *ᵥ x₀)‖ = 1) ∧
      ¬ Tendsto (fun t : ℝ ↦ ltvTransition exampleLTVMatrix t t₀ *ᵥ x₀) atTop (𝓝 0) := by
  let x₀ : Fin 2 → ℝ := ![Real.cos t₀, -Real.sin t₀]
  have htraj : ∀ t : ℝ, ltvTransition exampleLTVMatrix t t₀ *ᵥ x₀ = ![Real.cos t, -Real.sin t] := by
    intro t
    rw [ltvTransition_exampleLTVMatrix, exampleLTVPhi_eq_rot, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have h1 : (rotMat t₀)ᵀ *ᵥ x₀ = ![1, 0] := by
      ext i
      fin_cases i
      · simp [rotMat, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination Real.cos_sq_add_sin_sq t₀
      · simp [rotMat, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
    rw [h1]
    have h2 : Matrix.diagonal ![1, Real.exp (-3 * (t - t₀) / 2)] *ᵥ ![1, 0] = ![1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
    rw [h2]
    ext i
    fin_cases i <;> simp [rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm : ∀ t : ℝ, ‖WithLp.toLp 2 (ltvTransition exampleLTVMatrix t t₀ *ᵥ x₀)‖ = 1 := by
    intro t
    rw [htraj t, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  refine ⟨x₀, hnorm, fun hlim ↦ ?_⟩
  have hlim_norm : Tendsto
      (fun t : ℝ ↦ ‖WithLp.toLp 2 (ltvTransition exampleLTVMatrix t t₀ *ᵥ x₀)‖)
      atTop (𝓝 0) := by
    have hc : Continuous (fun v : Fin 2 → ℝ ↦ ‖WithLp.toLp 2 v‖) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.continuous.norm
    simpa [Function.comp_def] using (hc.tendsto 0).comp hlim
  simp_rw [hnorm] at hlim_norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim_norm)

/-- The second additive compound of `exampleLTVMatrix t` equals `(-3 / 2) • 1`. -/
theorem addCompound_two_exampleLTVMatrix (t : ℝ) :
    addCompound 2 (exampleLTVMatrix t) =
      (-3 / 2 : ℝ) • (1 : Matrix (Fin (Nat.choose 2 2)) (Fin (Nat.choose 2 2)) ℝ) := by
  rw [addCompound_self]
  congr 1
  simp only [exampleLTVMatrix_def, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.of_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul]
  linear_combination (3 / 2 : ℝ) * Real.cos_sq_add_sin_sq t

/-- The `1`-dimensional subspace spanned by `(sin t₀, cos t₀)ᵀ` is an explicit decaying subspace
for the planar LTV example. -/
theorem exampleLTVMatrix_stableSubspace (t₀ : ℝ) :
    let v₀ : Fin 2 → ℝ := ![Real.sin t₀, Real.cos t₀]
    Module.finrank ℝ (Submodule.span ℝ ({v₀} : Set (Fin 2 → ℝ))) = 1 ∧
      (∀ t : ℝ, ltvTransition exampleLTVMatrix t t₀ *ᵥ v₀ =
        Real.exp (-3 * (t - t₀) / 2) • ![Real.sin t, Real.cos t]) ∧
      (∀ x₀ ∈ Submodule.span ℝ ({v₀} : Set (Fin 2 → ℝ)),
        Tendsto (fun t : ℝ ↦ ltvTransition exampleLTVMatrix t t₀ *ᵥ x₀) atTop (𝓝 0)) := by
  intro v₀
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.zero_apply] at h1 h2
    have hsq := Real.sin_sq_add_cos_sq t₀
    rw [h1, h2] at hsq
    norm_num at hsq
  have hdim : Module.finrank ℝ (Submodule.span ℝ ({v₀} : Set (Fin 2 → ℝ))) = 1 :=
    finrank_span_singleton hv₀_ne
  have htraj : ∀ t : ℝ, ltvTransition exampleLTVMatrix t t₀ *ᵥ v₀ =
      Real.exp (-3 * (t - t₀) / 2) • ![Real.sin t, Real.cos t] := by
    intro t
    rw [ltvTransition_exampleLTVMatrix, exampleLTVPhi_eq_rot, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have h1 : (rotMat t₀)ᵀ *ᵥ v₀ = ![0, 1] := by
      ext i
      fin_cases i
      · simp [rotMat, v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [rotMat, v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination Real.sin_sq_add_cos_sq t₀
    rw [h1]
    have h2 : Matrix.diagonal ![1, Real.exp (-3 * (t - t₀) / 2)] *ᵥ ![0, 1] =
        ![0, Real.exp (-3 * (t - t₀) / 2)] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
    rw [h2]
    ext i
    fin_cases i <;> simp [rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hv₀_decay : Tendsto (fun t : ℝ ↦ ltvTransition exampleLTVMatrix t t₀ *ᵥ v₀)
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-3 * (t - t₀) / 2)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -3 * (t - t₀) / 2) atTop atBot := by
        have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
        have hmul := Tendsto.const_mul_atTop_of_neg (show (-3 / 2 : ℝ) < 0 by norm_num) hsub
        exact hmul.congr fun t ↦ by ring
      exact Real.tendsto_exp_atBot.comp hlin
    rw [tendsto_pi_nhds]
    intro i
    simp_rw [htraj]
    refine squeeze_zero_norm (fun t ↦ ?_) hexp
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one t)
    · simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one t)
  refine ⟨hdim, htraj, fun x₀ hx₀ ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hx₀ with ⟨c, rfl⟩
  simpa [Matrix.mulVec_smul] using hv₀_decay.const_smul c

end PlanarExample

end Papers.arxiv_2209_01046
