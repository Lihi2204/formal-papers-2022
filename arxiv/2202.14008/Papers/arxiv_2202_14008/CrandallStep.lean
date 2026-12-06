module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2202_14008.AronssonDefs
public import Papers.arxiv_2202_14008.MethodOfCharacteristics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor

/-!
# Crandall Hamilton–Jacobi Test Functions and Competitor Neighborhoods

This module proves Lemma 3.2 (`lemma_crandall`), the uniform second-order Taylor
quadratic lower bound (`exists_taylor_lower_bound_crandall`), and the properties of the
open connected competitor neighborhood `N_ε` (`competitorNbd`) with boundary matching
`Ψ_ε = u` on `∂N_ε`, corresponding to Steps 2–3 of Theorem 3.1 in Pinamonti, Verzellesi, and Wang
(`arXiv:2202.14008`).

## Main declarations

- `lemma_crandall`: horizontal Crandall Hamilton–Jacobi family `Ψ : ℝ → ℝⁿ → ℝ`
  solving `f(x, Ψ ε x, X(Ψ ε) x) = f(0, φ 0 - ε, Xφ 0)` near `0` with strict Hessian gap
  `4 * μ * ‖v‖² ≤ D²(Ψ ε - φ)(0)(v, v)` and jointly continuous spatial derivatives.
- `exists_taylor_lower_bound_crandall`: uniform quadratic Taylor lower bound
  `φ x - ε + μ * ‖x‖² < Ψ ε x` on `closedBall 0 R₃ \ {0}` for all `ε ∈ [0, ε₁]`.
- `competitorNbd` (with `_def`, `isOpen_competitorNbd`, `zero_mem_competitorNbd`,
  `isConnected_competitorNbd`, `competitorNbd_subset_ball_sqrt`,
  `closure_competitorNbd_subset_ball`, `compactlyContained_competitorNbd`,
  `psi_lt_u_on_competitorNbd`, `eqOn_psi_u_frontier_competitorNbd`): open connected neighborhood
  `N_ε := connectedComponentIn {x ∈ ball 0 R₃ | Ψ ε x < u x} 0` and its boundary identity.

## Source correspondence

- `main.tex` (arXiv:2202.14008v2), Section 3, Step 2
  (`\label{lemmacrandall}`, lines 722–765): `lemma_crandall`.
- Step 3 (`\eqref{stimataylor}`, `\eqref{contradue}`, lines 767–794):
  `exists_taylor_lower_bound_crandall`, `competitorNbd` and its API.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2202_14008

section Helpers

variable {m n : ℕ}

private lemma contDiffOn_liftedHamiltonian {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX2 : ConditionX2 X U)
    {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ} (hf1 : ConditionF1 U f) :
    let H : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun q ↦ f (q.1, q.2.1, WithLp.toLp 2 ((coeffMatrix X q.1).mulVec q.2.2.ofLp))
    ContDiffOn ℝ 2 H (U ×ˢ (Set.univ ×ˢ Set.univ)) := by
  intro H
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) :=
    U ×ˢ (Set.univ ×ˢ Set.univ)
  have hcoord : ∀ j : Fin m, ContDiffOn ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((coeffMatrix X q.1).mulVec q.2.2.ofLp) j) S := fun j ↦ by
    have hsum : ∀ s : Finset (Fin n), ContDiffOn ℝ 2
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
          ∑ i ∈ s, X j q.1 i * q.2.2 i) S := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [contDiffOn_const]
      | insert i s hi hs =>
          simp_rw [Finset.sum_insert hi]
          let projI : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
            (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).toContinuousLinearMap
          have hXi : ContDiffOn ℝ 2
              (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ X j q.1 i) S :=
            (projI.contDiff.comp_contDiffOn (hX2 j)).comp contDiff_fst.contDiffOn
              fun _ hq ↦ hq.1
          have hξi : ContDiffOn ℝ 2
              (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2.2 i) S :=
            (projI.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
          exact (hXi.mul hξi).add hs
    simpa [coeffMatrix_mulVec] using hsum Finset.univ
  have hmat : ContDiffOn ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 ((coeffMatrix X q.1).mulVec q.2.2.ofLp)) S :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr hcoord)
  exact hf1.1.comp (contDiffOn_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hmat))
    fun _ hq ↦ ⟨hq.1, mem_univ _, mem_univ _⟩

private lemma gradient_liftedHamiltonian {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiffOn ℝ 1 f (U ×ˢ (Set.univ ×ˢ Set.univ)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    let H : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun q ↦ f (q.1, q.2.1, WithLp.toLp 2 ((coeffMatrix X q.1).mulVec q.2.2.ofLp))
    gradient (fun η ↦ H (x, s, η)) ξ =
      ∑ j : Fin m,
        partialP f (x, s, WithLp.toLp 2 ((coeffMatrix X x).mulVec ξ.ofLp)) j • X j x := by
  intro H
  have hOpen :
      IsOpen (U ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  set p : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((coeffMatrix X x).mulVec ξ.ofLp)
  have hq :
      (x, s, p) ∈ U ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))) :=
    ⟨hx, mem_univ _, mem_univ _⟩
  have hfp : DifferentiableAt ℝ f (x, s, p) :=
    (hf.differentiableOn one_ne_zero _ hq).differentiableAt (hOpen.mem_nhds hq)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
      ((coeffMatrix X x).mulVecLin.toContinuousLinearMap)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
  have hL_apply : ∀ η : EuclideanSpace ℝ (Fin n),
      L η = WithLp.toLp 2 ((coeffMatrix X x).mulVec η.ofLp) := fun _ ↦ rfl
  let ι : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
      (ℝ × EuclideanSpace ℝ (Fin m))).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m)))
  have hmap_f : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin m) ↦ f (x, s, r))
      ((fderiv ℝ f (x, s, p)).comp ι) p :=
    hfp.hasFDerivAt.comp p (((hasFDerivAt_const (𝕜 := ℝ) x p).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) s p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p))).congr_fderiv
      (by ext v <;> simp [ι]))
  have hL_comp : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin n) ↦ H (x, s, η))
      (((fderiv ℝ f (x, s, p)).comp ι).comp L) ξ := by
    simpa only [H, Function.comp_def, hL_apply] using hmap_f.comp ξ L.hasFDerivAt
  rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective.eq_iff,
    toDual_gradient, hL_comp.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  have h_eq_grad : fderiv ℝ f (x, s, p) (ι (L v)) = ⟪partialP f (x, s, p), L v⟫ := by
    rw [partialP_def, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient,
      hmap_f.fderiv]
    rfl
  rw [h_eq_grad, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hL_apply, WithLp.ofLp_toLp]
  rw [coeffMatrix_mulVec, real_inner_smul_left, RCLike.inner_apply', conj_trivial,
    PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply', conj_trivial]

private lemma classicalXGrad_eq_coeffMatrix_gradient
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    classicalXGrad X ψ x = WithLp.toLp 2 ((coeffMatrix X x).mulVec (gradient ψ x).ofLp) := by
  ext j
  rw [classicalXGrad_apply, WithLp.ofLp_toLp, coeffMatrix_mulVec]
  have hgrad : fderiv ℝ ψ x (X j x) = ⟪gradient ψ x, X j x⟫ := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  rw [hgrad, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply', conj_trivial]; ring

end Helpers

/-! ### Lemma 3.2: Horizontal Crandall Hamilton–Jacobi Family -/

/-- **Lemma 3.2 (`\label{lemmacrandall}`)**: Given `U` open containing `0`, `0 < R₁` with
`closedBall 0 R₁ ⊆ U`, `C²` vector fields `X` (`ConditionX2 X U`), a `C²` nonnegative Hamiltonian
`f` (`ConditionF1 U f`), and `φ ∈ C²(U)` with strict Aronsson positivity `0 < aronssonEval X f φ 0`,
there exist `0 < R₂ < R₁`, `ε₁ > 0`, `μ > 0`, and a family `Ψ : ℝ → ℝⁿ → ℝ` jointly continuous on
`[0, ε₁] × ball 0 R₂`, spatially `C²` with jointly continuous spatial first and second derivatives,
matching `φ 0 - ε` and `Dφ 0` (`Xφ 0`) at `0`, satisfying the uniform strict Hessian gap
`4 * μ * ‖v‖² ≤ D²(Ψ ε - φ)(0)(v, v)`, and solving `f(x, Ψ ε x, X(Ψ ε) x) = f(0, φ 0 - ε, Xφ 0)`
on `ball 0 R₂`. -/
theorem lemma_crandall {m n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hBR₁ : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ ⊆ U)
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX2 : ConditionX2 X U)
    {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ} (hf1 : ConditionF1 U f)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (hA : 0 < aronssonEval X f φ 0) :
    ∃ (R₂ ε₁ μ : ℝ) (Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
      0 < R₂ ∧ R₂ < R₁ ∧ 0 < ε₁ ∧ 0 < μ ∧
      ContinuousOn (uncurry Ψ) (Icc 0 ε₁ ×ˢ ball 0 R₂) ∧
      (∀ ε ∈ Icc 0 ε₁, ContDiffOn ℝ 2 (Ψ ε) (ball 0 R₂)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (Ψ p.1) p.2)
        (Icc 0 ε₁ ×ˢ ball 0 R₂) ∧
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ fderiv ℝ (Ψ p.1) y) p.2)
        (Icc 0 ε₁ ×ˢ ball 0 R₂) ∧
      (∀ ε ∈ Icc 0 ε₁, Ψ ε 0 = φ 0 - ε) ∧
      (∀ ε ∈ Icc 0 ε₁, fderiv ℝ (Ψ ε) 0 = fderiv ℝ φ 0) ∧
      (∀ ε ∈ Icc 0 ε₁, classicalXGrad X (Ψ ε) 0 = classicalXGrad X φ 0) ∧
      (∀ ε ∈ Icc 0 ε₁, ∀ v : EuclideanSpace ℝ (Fin n),
        4 * μ * ‖v‖ ^ 2 ≤ fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x - fderiv ℝ φ x) 0 v v) ∧
      (∀ ε ∈ Icc 0 ε₁, ∀ x ∈ ball 0 R₂,
        f (x, Ψ ε x, classicalXGrad X (Ψ ε) x) = f (0, φ 0 - ε, classicalXGrad X φ 0)) := by
  let H : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q ↦ f (q.1, q.2.1, WithLp.toLp 2 ((coeffMatrix X q.1).mulVec q.2.2.ofLp))
  have hH : ContDiffOn ℝ 2 H (U ×ˢ (Set.univ ×ˢ Set.univ)) :=
    contDiffOn_liftedHamiltonian hX2 hf1
  have hH_comp : (fun x ↦ H (x, φ x, gradient φ x)) =
      fun x ↦ f (x, φ x, classicalXGrad X φ x) := by
    ext x; simp [H, classicalXGrad_eq_coeffMatrix_gradient]
  have hgradH : gradient (fun ξ ↦ H (0, φ 0, ξ)) (gradient φ 0) =
      ∑ j : Fin m, partialP f (0, φ 0, classicalXGrad X φ 0) j • X j 0 := by
    simpa [classicalXGrad_eq_coeffMatrix_gradient] using
      gradient_liftedHamiltonian hU hf1.contDiffOn_one h0 (φ 0) (gradient φ 0)
  have hA_euc : 0 < -fderiv ℝ (fun x ↦ H (x, φ x, gradient φ x)) 0
      (gradient (fun ξ ↦ H (0, φ 0, ξ)) (gradient φ 0)) := by
    rw [hH_comp, hgradH, ← classicalXGrad_inner_eq_fderiv,
      ← aronssonEval_eq_neg_inner_classicalXGrad hU (fun j ↦ (hX2 j).of_le one_le_two)
        hf1.contDiffOn_one hφ h0]
    exact hA
  obtain ⟨R₂, ε₁, μ, Ψ, hR₂, hR₂_lt, hε₁, hμ, hΨ_cont, hΨ_C2, hΨ_D1, hΨ_D2,
      hΨ_0, hΨ_D0, hΨ_H0, hΨ_pde⟩ :=
    exists_crandall_hj_family hU h0 hR₁ hBR₁ hH hφ hA_euc
  refine ⟨R₂, ε₁, μ, Ψ, hR₂, hR₂_lt, hε₁, hμ, hΨ_cont, hΨ_C2, hΨ_D1, hΨ_D2, hΨ_0, hΨ_D0,
    fun ε hε ↦ ?_, hΨ_H0, fun ε hε x hx ↦ ?_⟩
  · ext j; simp [classicalXGrad_apply, hΨ_D0 ε hε]
  · simpa [H, classicalXGrad_eq_coeffMatrix_gradient] using hΨ_pde ε hε x hx

/-! ### Step 3: Uniform Second-Order Taylor Lower Bound -/

/-- **Step 3 Taylor quadratic lower bound (`\eqref{stimataylor}`)**: Given `Ψ` from
`lemma_crandall`, there exists `0 < R₃ < R₂` (`closedBall 0 R₃ ⊆ ball 0 R₂`) such that
for all `ε ∈ [0, ε₁]` and `x ∈ closedBall 0 R₃ \ {0}`, `φ x - ε + μ * ‖x‖² < Ψ ε x`. -/
theorem exists_taylor_lower_bound_crandall {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U) {R₂ ε₁ μ : ℝ}
    (hR₂ : 0 < R₂) (hε₁ : 0 < ε₁) (hμ : 0 < μ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ_C2 : ∀ ε ∈ Icc 0 ε₁, ContDiffOn ℝ 2 (Ψ ε) (ball 0 R₂))
    (hΨ_D2 : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ fderiv ℝ (Ψ p.1) y) p.2)
      (Icc 0 ε₁ ×ˢ ball 0 R₂))
    (hΨ_0 : ∀ ε ∈ Icc 0 ε₁, Ψ ε 0 = φ 0 - ε)
    (hΨ_D0 : ∀ ε ∈ Icc 0 ε₁, fderiv ℝ (Ψ ε) 0 = fderiv ℝ φ 0)
    (hΨ_H0 : ∀ ε ∈ Icc 0 ε₁, ∀ v : EuclideanSpace ℝ (Fin n),
      4 * μ * ‖v‖ ^ 2 ≤ fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x - fderiv ℝ φ x) 0 v v) :
    ∃ R₃ : ℝ, 0 < R₃ ∧ R₃ < R₂ ∧ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃ ⊆ ball 0 R₂ ∧
      ∀ ε ∈ Icc 0 ε₁, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃, x ≠ 0 →
        φ x - ε + μ * ‖x‖ ^ 2 < Ψ ε x := by
  obtain ⟨rU, hrU, hrU_sub⟩ := Metric.isOpen_iff.mp hU 0 h0
  set R_u : ℝ := min (R₂ / 2) (rU / 2)
  have hR_u : 0 < R_u := by positivity
  have hR_u_ball : ball (0 : EuclideanSpace ℝ (Fin n)) R_u ⊆ U :=
    (ball_subset_ball ((min_le_right _ _).trans (half_lt_self hrU).le)).trans hrU_sub
  have hR_u_R2 : ball (0 : EuclideanSpace ℝ (Fin n)) R_u ⊆ ball 0 R₂ :=
    ball_subset_ball ((min_le_left _ _).trans (half_lt_self hR₂).le)
  let D2Ψ : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun p ↦ fderiv ℝ (fun y ↦ fderiv ℝ (Ψ p.1) y) p.2
  have h_tube : ∃ δ₁ > 0, δ₁ ≤ R_u ∧
      ∀ ε ∈ Icc 0 ε₁, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ₁,
        ‖D2Ψ (ε, y) - D2Ψ (ε, 0)‖ ≤ μ / 2 := by
    have hcont_at : ∀ ε ∈ Icc 0 ε₁, ∃ r > 0, r ≤ R_u ∧
        ∀ p : ℝ × EuclideanSpace ℝ (Fin n), dist p (ε, 0) < r → p.1 ∈ Icc 0 ε₁ →
          ‖D2Ψ p - D2Ψ (ε, 0)‖ < μ / 4 := fun ε hε ↦ by
      have hcw := hΨ_D2 (ε, 0) ⟨hε, mem_ball_self hR₂⟩
      obtain ⟨r, hr, hr_lt⟩ := Metric.continuousWithinAt_iff.mp hcw (μ / 4) (by positivity)
      refine ⟨min r R_u, lt_min hr hR_u, min_le_right _ _, fun p hp hpε ↦ ?_⟩
      have hp_mem : p ∈ Icc 0 ε₁ ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R₂ := by
        refine ⟨hpε, hR_u_R2 ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        have h2 : dist p.2 0 ≤ dist p (ε, 0) := le_max_right _ _
        have h3 : dist p (ε, 0) < R_u := hp.trans_le (min_le_right _ _)
        linarith [dist_zero_right p.2]
      simpa [dist_eq_norm, D2Ψ] using hr_lt hp_mem (hp.trans_le (min_le_left _ _))
    choose r hr_pos hr_le hr_bound using hcont_at
    have hcov : (Icc 0 ε₁ : Set ℝ) ⊆ ⋃ p : Icc 0 ε₁, ball p.1 (r p.1 p.2 / 2) := fun ε hε ↦
      Set.mem_iUnion.mpr ⟨⟨ε, hε⟩, Metric.mem_ball_self (half_pos (hr_pos ε hε))⟩
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
      (fun p : Icc 0 ε₁ ↦ ball p.1 (r p.1 p.2 / 2)) (fun _ ↦ isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      by_contra hte
      rw [Finset.not_nonempty_iff_eq_empty.mp hte] at ht
      simpa using ht (show (0 : ℝ) ∈ Icc 0 ε₁ from ⟨le_rfl, hε₁.le⟩)
    let δ₁ : ℝ := t.inf' ht_ne fun p ↦ r p.1 p.2 / 2
    have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ half_pos (hr_pos p.1 p.2)
    have hδ₁_le : δ₁ ≤ R_u := by
      obtain ⟨p₀, hp₀⟩ := ht_ne
      exact (Finset.inf'_le (fun p ↦ r p.1 p.2 / 2) hp₀).trans
        ((half_le_self (hr_pos p₀.1 p₀.2).le).trans (hr_le p₀.1 p₀.2))
    refine ⟨δ₁, hδ₁_pos, hδ₁_le, fun ε hε y hy ↦ ?_⟩
    obtain ⟨p, hp_mem, hεp⟩ := Set.mem_iUnion₂.mp (ht hε)
    have hε_dist : dist ε p.1 < r p.1 p.2 / 2 := by simpa [Metric.mem_ball] using hεp
    have hy_dist : dist y 0 < r p.1 p.2 / 2 :=
      (Metric.mem_ball.mp hy).trans_le (Finset.inf'_le (fun q ↦ r q.1 q.2 / 2) hp_mem)
    have hdist_ey : dist (ε, y) (p.1, (0 : EuclideanSpace ℝ (Fin n))) < r p.1 p.2 :=
      max_lt (hε_dist.trans (half_lt_self (hr_pos p.1 p.2)))
        (hy_dist.trans (half_lt_self (hr_pos p.1 p.2)))
    have hdist_e0 : dist (ε, (0 : EuclideanSpace ℝ (Fin n))) (p.1, 0) < r p.1 p.2 := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hε_dist.trans (half_lt_self (hr_pos p.1 p.2))) (hr_pos p.1 p.2)
    have h_tri : ‖D2Ψ (ε, y) - D2Ψ (ε, 0)‖ ≤
        ‖D2Ψ (ε, y) - D2Ψ (p.1, 0)‖ + ‖D2Ψ (ε, 0) - D2Ψ (p.1, 0)‖ := by
      simpa only [← dist_eq_norm] using dist_triangle_right (D2Ψ (ε, y)) (D2Ψ (ε, 0)) (D2Ψ (p.1, 0))
    have h_lt1 : ‖D2Ψ (ε, y) - D2Ψ (p.1, 0)‖ < μ / 4 := hr_bound p.1 p.2 (ε, y) hdist_ey hε
    have h_lt2 : ‖D2Ψ (ε, 0) - D2Ψ (p.1, 0)‖ < μ / 4 := hr_bound p.1 p.2 (ε, 0) hdist_e0 hε
    linarith
  obtain ⟨δ₁, hδ₁, _, hD2Ψ_bound⟩ := h_tube
  have hD2φ_cont : ContinuousAt (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z) y) 0 :=
    ((hφ.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
      (hU.mem_nhds h0)
  obtain ⟨δ₂, hδ₂, hD2φ_bound⟩ := Metric.continuousAt_iff.mp hD2φ_cont (μ / 2) (by positivity)
  set R₃ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (R_u / 2)
  have hR₃ : 0 < R₃ := by positivity
  have hR₃_le_Ru : R₃ ≤ R_u / 2 := min_le_right _ _
  have hR₃_lt_R2 : R₃ < R₂ :=
    hR₃_le_Ru.trans_lt
      ((half_lt_self hR_u).trans_le ((min_le_left _ _).trans (half_lt_self hR₂).le))
  have hR₃_sub_ball : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃ ⊆ ball 0 R₂ :=
    (closedBall_subset_ball (hR₃_le_Ru.trans_lt (half_lt_self hR_u))).trans hR_u_R2
  refine ⟨R₃, hR₃, hR₃_lt_R2, hR₃_sub_ball, fun ε hε x hx hx0 ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Ψ ε y - (φ y - ε)
  have hg_C2 : ContDiffOn ℝ 2 g (ball 0 R_u) :=
    ((hΨ_C2 ε hε).mono hR_u_R2).sub ((hφ.mono hR_u_ball).sub contDiffOn_const)
  have hg0 : g 0 = 0 := by simp [g, hΨ_0 ε hε]
  have hgD0 : fderiv ℝ g 0 = 0 := by
    have h1 : DifferentiableAt ℝ (Ψ ε) 0 :=
      ((hΨ_C2 ε hε).differentiableOn (by norm_num) 0 (mem_ball_self hR₂)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hR₂))
    have h2 : DifferentiableAt ℝ (fun y ↦ φ y - ε) 0 :=
      ((hφ.differentiableOn (by norm_num) 0 h0).differentiableAt (hU.mem_nhds h0)).sub_const ε
    have hfd : fderiv ℝ g 0 = fderiv ℝ (Ψ ε) 0 - fderiv ℝ (fun y ↦ φ y - ε) 0 :=
      (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
    rw [hfd, fderiv_sub_const, hΨ_D0 ε hε, sub_self]
  have hseg_sub :
      ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R_u := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hx_le : ‖x‖ ≤ R₃ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    calc t * ‖x‖ ≤ 1 * R₃ := mul_le_mul ht.2 hx_le (norm_nonneg x) zero_le_one
      _ = R₃ := one_mul R₃
      _ ≤ R_u / 2 := hR₃_le_Ru
      _ < R_u := half_lt_self hR_u
  have hseg_δ : ∀ t ∈ Icc (0 : ℝ) 1,
      t • x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ₁ ∧
      t • x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ₂ := fun t ht ↦ by
    have hx_le : ‖x‖ ≤ R₃ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hnorm_lt : ‖t • x‖ < min δ₁ δ₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hR₃_lt : R₃ < min δ₁ δ₂ :=
        (min_le_left _ _).trans_lt (lt_min ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
          ((min_le_right _ _).trans_lt (half_lt_self hδ₂)))
      exact (mul_le_mul ht.2 hx_le (norm_nonneg x) zero_le_one).trans_lt (by linarith)
    rw [Metric.mem_ball, dist_zero_right, Metric.mem_ball, dist_zero_right]
    exact ⟨hnorm_lt.trans_le (min_le_left _ _), hnorm_lt.trans_le (min_le_right _ _)⟩
  let I : Set ℝ := (fun t : ℝ ↦ t • x) ⁻¹' ball 0 R_u
  have hI_open : IsOpen I := isOpen_ball.preimage (continuous_id.smul continuous_const)
  have huIcc_I : uIcc (0 : ℝ) 1 ⊆ I := by
    rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ hseg_sub t ht
  let η : ℝ → ℝ := fun t ↦ g (t • x)
  have hη_C2 : ContDiffOn ℝ 2 η I :=
    hg_C2.comp (contDiff_id.smul (contDiff_const (c := x))).contDiffOn fun _ ht ↦ ht
  obtain ⟨t', ht', htaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := η)
    (x := 1) (x₀ := 0) (n := 1) zero_ne_one (hη_C2.mono huIcc_I)
  have ht'_Icc : t' ∈ Icc (0 : ℝ) 1 := by
    rw [uIoo_of_lt zero_lt_one] at ht'; exact Ioo_subset_Icc_self ht'
  have ht'_I : t' ∈ I :=
    huIcc_I (Ioo_subset_Icc_self (by simpa [uIoo_of_lt zero_lt_one] using ht'))
  have hη_deriv : ∀ t ∈ I, HasDerivAt η (fderiv ℝ g (t • x) x) t := fun t ht ↦ by
    have hg_d : DifferentiableAt ℝ g (t • x) :=
      (hg_C2.differentiableOn (by norm_num) (t • x) ht).differentiableAt (isOpen_ball.mem_nhds ht)
    have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    exact hg_d.hasFDerivAt.comp_hasDerivAt t hline
  have hη0_eval : taylorWithinEval η 1 (uIcc 0 1) 0 1 = 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have h0_val : η 0 = 0 := by simp [η, hg0]
    have hd0 : derivWithin η (uIcc 0 1) 0 = 0 := by
      have h0I : (0 : ℝ) ∈ I := huIcc_I left_mem_uIcc
      rw [(hη_deriv 0 h0I).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_uIcc zero_ne_one 0 left_mem_uIcc)]
      simp [hgD0]
    rw [uIcc_of_le zero_le_one] at hd0
    simp [iteratedDerivWithin_zero, iteratedDerivWithin_one, h0_val, hd0]
  have hη2_eval : iteratedDeriv 2 η t' = fderiv ℝ (fun y ↦ fderiv ℝ g y) (t' • x) x x := by
    have hDg_cd : ContDiffOn ℝ 1 (fderiv ℝ g) (ball 0 R_u) :=
      hg_C2.fderiv_of_isOpen isOpen_ball (by norm_num)
    have hDg_d : DifferentiableAt ℝ (fderiv ℝ g) (t' • x) :=
      (hDg_cd.differentiableOn one_ne_zero (t' • x) ht'_I).differentiableAt
        (isOpen_ball.mem_nhds ht'_I)
    have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t' := by
      simpa using (hasDerivAt_id t').smul_const x
    have h_comp_d : HasFDerivAt (fun y ↦ fderiv ℝ g y x)
        ((ContinuousLinearMap.apply ℝ ℝ x).comp (fderiv ℝ (fun y ↦ fderiv ℝ g y) (t' • x)))
        (t' • x) :=
      (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp (t' • x) hDg_d.hasFDerivAt
    have h_app : HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (s • x) x)
        (fderiv ℝ (fun y ↦ fderiv ℝ g y) (t' • x) x x) t' := by
      have h1 : HasDerivAt ((fun y ↦ fderiv ℝ g y x) ∘ fun s : ℝ ↦ s • x)
          (((ContinuousLinearMap.apply ℝ ℝ x).comp (fderiv ℝ (fun y ↦ fderiv ℝ g y) (t' • x))) x)
          t' :=
        h_comp_d.comp_hasDerivAt t' hline
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using h1
    have hev : deriv η =ᶠ[𝓝 t'] (fun s : ℝ ↦ fderiv ℝ g (s • x) x) :=
      Filter.eventually_of_mem (hI_open.mem_nhds ht'_I) fun s hs ↦ (hη_deriv s hs).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, h_app.deriv]
  have hfg_eq : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R_u,
      fderiv ℝ g z = fderiv ℝ (Ψ ε) z - fderiv ℝ φ z := fun z hz ↦ by
    have h1 : DifferentiableAt ℝ (Ψ ε) z :=
      ((hΨ_C2 ε hε).differentiableOn (by norm_num) z (hR_u_R2 hz)).differentiableAt
        (isOpen_ball.mem_nhds (hR_u_R2 hz))
    have h2 : DifferentiableAt ℝ (fun w ↦ φ w - ε) z :=
      ((hφ.differentiableOn (by norm_num) z (hR_u_ball hz)).differentiableAt
        (hU.mem_nhds (hR_u_ball hz))).sub_const ε
    have hfd : fderiv ℝ g z = fderiv ℝ (Ψ ε) z - fderiv ℝ (fun w ↦ φ w - ε) z :=
      (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
    rw [hfd, fderiv_sub_const]
  have hD2g_diff_eq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R_u,
      fderiv ℝ (fun z ↦ fderiv ℝ g z) y =
        fderiv ℝ (fun z ↦ fderiv ℝ (Ψ ε) z) y - fderiv ℝ (fun z ↦ fderiv ℝ φ z) y := by
    intro y hy
    have hev : fderiv ℝ g =ᶠ[𝓝 y] fun z ↦ fderiv ℝ (Ψ ε) z - fderiv ℝ φ z :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ hfg_eq z hz
    have hD1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (Ψ ε) z) y :=
      (((hΨ_C2 ε hε).fderiv_of_isOpen isOpen_ball (by norm_num)).differentiableOn one_ne_zero y
        (hR_u_R2 hy)).differentiableAt (isOpen_ball.mem_nhds (hR_u_R2 hy))
    have hD2 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ φ z) y :=
      ((hφ.fderiv_of_isOpen hU (by norm_num)).differentiableOn one_ne_zero y
        (hR_u_ball hy)).differentiableAt (hU.mem_nhds (hR_u_ball hy))
    rw [hev.fderiv_eq]
    exact fderiv_sub hD1 hD2
  have hD2g_0_eq : fderiv ℝ (fun z ↦ fderiv ℝ g z) 0 =
      fderiv ℝ (fun x ↦ fderiv ℝ (Ψ ε) x - fderiv ℝ φ x) 0 := by
    have hev : fderiv ℝ g =ᶠ[𝓝 0] fun z ↦ fderiv ℝ (Ψ ε) z - fderiv ℝ φ z :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR_u)) fun z hz ↦ hfg_eq z hz
    exact hev.fderiv_eq
  have hD2g_norm :
      ‖fderiv ℝ (fun z ↦ fderiv ℝ g z) (t' • x) - fderiv ℝ (fun z ↦ fderiv ℝ g z) 0‖ ≤ μ := by
    have ht'_δ := hseg_δ t' ht'_Icc
    rw [hD2g_diff_eq (t' • x) ht'_I, hD2g_diff_eq 0 (mem_ball_self hR_u)]
    have h1 : ‖D2Ψ (ε, t' • x) - D2Ψ (ε, 0)‖ ≤ μ / 2 := hD2Ψ_bound ε hε (t' • x) ht'_δ.1
    have h2 : ‖fderiv ℝ (fun z ↦ fderiv ℝ φ z) (t' • x) - fderiv ℝ (fun z ↦ fderiv ℝ φ z) 0‖ ≤
        μ / 2 := by
      have hlt := hD2φ_bound (by simpa [Metric.mem_ball] using ht'_δ.2)
      rw [dist_eq_norm] at hlt; exact hlt.le
    have hrearr :
        (fderiv ℝ (fun z ↦ fderiv ℝ (Ψ ε) z) (t' • x) - fderiv ℝ (fun z ↦ fderiv ℝ φ z) (t' • x)) -
          (fderiv ℝ (fun z ↦ fderiv ℝ (Ψ ε) z) 0 - fderiv ℝ (fun z ↦ fderiv ℝ φ z) 0) =
        (D2Ψ (ε, t' • x) - D2Ψ (ε, 0)) -
          (fderiv ℝ (fun z ↦ fderiv ℝ φ z) (t' • x) - fderiv ℝ (fun z ↦ fderiv ℝ φ z) 0) := by
      abel
    rw [hrearr]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (add_halves μ))
  have hsub_eval :
      |(fderiv ℝ (fun z ↦ fderiv ℝ g z) (t' • x) - fderiv ℝ (fun z ↦ fderiv ℝ g z) 0) x x| ≤
        μ * ‖x‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖(fderiv ℝ (fun z ↦ fderiv ℝ g z) (t' • x) - fderiv ℝ (fun z ↦ fderiv ℝ g z) 0) x x‖
        ≤ ‖(fderiv ℝ (fun z ↦ fderiv ℝ g z) (t' • x) - fderiv ℝ (fun z ↦ fderiv ℝ g z) 0) x‖ *
            ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ ≤ (‖fderiv ℝ (fun z ↦ fderiv ℝ g z) (t' • x) - fderiv ℝ (fun z ↦ fderiv ℝ g z) 0‖ *
            ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg x)
      _ ≤ (μ * ‖x‖) * ‖x‖ := by gcongr
      _ = μ * ‖x‖ ^ 2 := by ring
  have h_hess_t' : 3 * μ * ‖x‖ ^ 2 ≤ fderiv ℝ (fun z ↦ fderiv ℝ g z) (t' • x) x x := by
    have h0_lb : 4 * μ * ‖x‖ ^ 2 ≤ fderiv ℝ (fun z ↦ fderiv ℝ g z) 0 x x := by
      rw [hD2g_0_eq]; exact hΨ_H0 ε hε x
    have hle : fderiv ℝ (fun z ↦ fderiv ℝ g z) 0 x x -
        fderiv ℝ (fun z ↦ fderiv ℝ g z) (t' • x) x x ≤ μ * ‖x‖ ^ 2 := by
      have habs : (fderiv ℝ (fun z ↦ fderiv ℝ g z) 0 -
          fderiv ℝ (fun z ↦ fderiv ℝ g z) (t' • x)) x x ≤ μ * ‖x‖ ^ 2 := by
        have h1 := (abs_sub_le_iff.mp hsub_eval).2
        change (fderiv ℝ (fun z ↦ fderiv ℝ g z) 0) x x -
            (fderiv ℝ (fun z ↦ fderiv ℝ g z) (t' • x)) x x ≤ μ * ‖x‖ ^ 2 at h1
        simpa only [sub_apply] using h1
      simpa only [sub_apply] using habs
    linarith
  have hg_x : g x = fderiv ℝ (fun y ↦ fderiv ℝ g y) (t' • x) x x / 2 := by
    have h1 : η 1 = g x := by simp [η]
    rw [← h1]
    rw [hη0_eval, sub_zero, hη2_eval] at htaylor
    simpa [Nat.factorial] using htaylor
  have hpos_x : 0 < μ * ‖x‖ ^ 2 := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hx0))
  have hgt : μ * ‖x‖ ^ 2 < g x := by rw [hg_x]; linarith
  change μ * ‖x‖ ^ 2 < Ψ ε x - (φ x - ε) at hgt
  linarith

/-! ### Step 3: Competitor Neighborhood `N_ε` and Boundary Matching -/

section CompetitorNbd

/-- The open connected competitor neighborhood `N_ε` in Step 3 of Theorem 3.1:
the connected component of `{x ∈ ball 0 R₃ | Ψ ε x < u x}` containing `0`. -/
noncomputable def competitorNbd {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (R₃ ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  connectedComponentIn {x ∈ ball 0 R₃ | Ψ ε x < u x} 0

lemma competitorNbd_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (R₃ ε : ℝ) :
    competitorNbd u Ψ R₃ ε = connectedComponentIn {x ∈ ball 0 R₃ | Ψ ε x < u x} 0 := rfl

section Properties

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
  {Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {R₁ R₃ μ ε : ℝ}

/-- Membership in `N_ε` implies `Ψ ε x < u x`. -/
lemma psi_lt_u_on_competitorNbd (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ competitorNbd u Ψ R₃ ε) : Ψ ε x < u x :=
  (connectedComponentIn_subset _ 0 hx).2

/-- `N_ε ⊆ ball 0 R₃`. -/
lemma competitorNbd_subset_ball : competitorNbd u Ψ R₃ ε ⊆ ball 0 R₃ :=
  fun _ hx ↦ (connectedComponentIn_subset _ 0 hx).1

/-- `0 ∈ N_ε` whenever `0 < R₃`, `0 < ε`, and `Ψ ε 0 = φ 0 - ε` with `φ 0 = u 0`. -/
lemma zero_mem_competitorNbd (hR₃ : 0 < R₃) (hε_pos : 0 < ε) (hΨ0 : Ψ ε 0 = φ 0 - ε)
    (hφu0 : φ 0 = u 0) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ competitorNbd u Ψ R₃ ε :=
  mem_connectedComponentIn ⟨mem_ball_self hR₃, by linarith⟩

/-- `N_ε` is connected when `0 ∈ N_ε`. -/
lemma isConnected_competitorNbd
    (h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ competitorNbd u Ψ R₃ ε) :
    IsConnected (competitorNbd u Ψ R₃ ε) :=
  isConnected_connectedComponentIn_iff.mpr (connectedComponentIn_subset _ 0 h0_mem)

/-- `N_ε` is open in `ℝⁿ` when `Ψ ε` and `u` are continuous on `ball 0 R₃`. -/
lemma isOpen_competitorNbd (hΨ_cont : ContinuousOn (Ψ ε) (ball 0 R₃))
    (hu_cont : ContinuousOn u (ball 0 R₃)) :
    IsOpen (competitorNbd u Ψ R₃ ε) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ ball 0 R₃ | Ψ ε x < u x}
  have hS_open : IsOpen S := by
    have hcont : ContinuousOn (fun x ↦ Ψ ε x - u x) (ball 0 R₃) := hΨ_cont.sub hu_cont
    have h1 := hcont.isOpen_inter_preimage isOpen_ball isOpen_Iio (t := Iio (0 : ℝ))
    simpa [S, inter_def, mem_preimage, mem_Iio, sub_lt_zero] using h1
  rw [Metric.isOpen_iff]
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS_open y (connectedComponentIn_subset S 0 hy)
  refine ⟨r, hr, ?_⟩
  have hsub : ball y r ⊆ connectedComponentIn S y :=
    (convex_ball y r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hball
  rwa [← connectedComponentIn_eq hy] at hsub

/-- `\eqref{contradue}`: `N_ε ⊆ ball 0 (Real.sqrt (ε / μ))` when `u ≤ φ` on `closedBall 0 R₁`,
`closedBall 0 R₃ ⊆ closedBall 0 R₁`, and the Taylor bound holds. -/
lemma competitorNbd_subset_ball_sqrt (hR₃ : 0 < R₃)
    (hR₁_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃ ⊆ closedBall 0 R₁)
    (hε_pos : 0 < ε) (hμ : 0 < μ)
    (hΨ0 : Ψ ε 0 = φ 0 - ε) (hφu0 : φ 0 = u 0)
    (hu_le_φ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁, u x ≤ φ x)
    (htaylor : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃, x ≠ 0 →
      φ x - ε + μ * ‖x‖ ^ 2 < Ψ ε x) :
    competitorNbd u Ψ R₃ ε ⊆ ball 0 (Real.sqrt (ε / μ)) := by
  intro y hy
  rw [Metric.mem_ball, dist_zero_right]
  by_contra hge
  push Not at hge
  have h0N : (0 : EuclideanSpace ℝ (Fin n)) ∈ competitorNbd u Ψ R₃ ε :=
    zero_mem_competitorNbd hR₃ hε_pos hΨ0 hφu0
  have himg_pre :
      IsPreconnected ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) '' competitorNbd u Ψ R₃ ε) :=
    (isConnected_competitorNbd h0N).isPreconnected.image _ continuous_norm.continuousOn
  have h0_img : (0 : ℝ) ∈ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) '' competitorNbd u Ψ R₃ ε :=
    ⟨0, h0N, norm_zero⟩
  have hy_img : ‖y‖ ∈ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) '' competitorNbd u Ψ R₃ ε :=
    ⟨y, hy, rfl⟩
  have hsqrt_pos : 0 < Real.sqrt (ε / μ) := Real.sqrt_pos.mpr (div_pos hε_pos hμ)
  obtain ⟨z, hz_mem, hz_norm⟩ := himg_pre.Icc_subset h0_img hy_img ⟨hsqrt_pos.le, hge⟩
  dsimp only at hz_norm
  have hz_ball3 : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃ :=
    ball_subset_closedBall (competitorNbd_subset_ball hz_mem)
  have hz_ne : z ≠ 0 := fun hz0 ↦ by rw [hz0, norm_zero] at hz_norm; linarith
  have h1 : φ z - ε + μ * ‖z‖ ^ 2 < Ψ ε z := htaylor z hz_ball3 hz_ne
  have h2 : μ * ‖z‖ ^ 2 = ε := by
    rw [hz_norm, Real.sq_sqrt (div_pos hε_pos hμ).le, mul_div_cancel₀ _ hμ.ne']
  have h3 : u z ≤ φ z := hu_le_φ z (hR₁_sub hz_ball3)
  have h4 : Ψ ε z < u z := psi_lt_u_on_competitorNbd z hz_mem
  linarith

/-- Closure of `N_ε` stays inside `ball 0 R₃`. -/
lemma closure_competitorNbd_subset_ball (hsqrt : Real.sqrt (ε / μ) < R₃)
    (hsub : competitorNbd u Ψ R₃ ε ⊆ ball 0 (Real.sqrt (ε / μ))) :
    closure (competitorNbd u Ψ R₃ ε) ⊆ ball 0 R₃ :=
  (closure_mono hsub).trans
    (Metric.closure_ball_subset_closedBall.trans (closedBall_subset_ball hsqrt))

/-- `N_ε ⋐ U`. -/
lemma compactlyContained_competitorNbd (hΨ_cont : ContinuousOn (Ψ ε) (ball 0 R₃))
    (hu_cont : ContinuousOn u (ball 0 R₃)) (hR₃_U : ball (0 : EuclideanSpace ℝ (Fin n)) R₃ ⊆ U)
    (hcl : closure (competitorNbd u Ψ R₃ ε) ⊆ ball 0 R₃) :
    CompactlyContained (competitorNbd u Ψ R₃ ε) U :=
  ⟨isOpen_competitorNbd hΨ_cont hu_cont,
    (isCompact_closedBall 0 R₃).of_isClosed_subset isClosed_closure
      (hcl.trans ball_subset_closedBall),
    hcl.trans hR₃_U⟩

/-- On the boundary `frontier N_ε`, the Hamilton–Jacobi test function `Ψ ε` agrees with `u`. -/
lemma eqOn_psi_u_frontier_competitorNbd (hΨ_cont : ContinuousOn (Ψ ε) (ball 0 R₃))
    (hu_cont : ContinuousOn u (ball 0 R₃))
    (hcl : closure (competitorNbd u Ψ R₃ ε) ⊆ ball 0 R₃) :
    Set.EqOn (Ψ ε) u (frontier (competitorNbd u Ψ R₃ ε)) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ ball 0 R₃ | Ψ ε x < u x}
  have hN_open : IsOpen (competitorNbd u Ψ R₃ ε) := isOpen_competitorNbd hΨ_cont hu_cont
  have hS_open : IsOpen S := by
    have hcont : ContinuousOn (fun x ↦ Ψ ε x - u x) (ball 0 R₃) := hΨ_cont.sub hu_cont
    have h1 := hcont.isOpen_inter_preimage isOpen_ball isOpen_Iio (t := Iio (0 : ℝ))
    simpa [S, inter_def, mem_preimage, mem_Iio, sub_lt_zero] using h1
  intro x hx
  have hx_cl : x ∈ closure (competitorNbd u Ψ R₃ ε) := hx.1
  have hx_not : x ∉ competitorNbd u Ψ R₃ ε := by
    intro hxN
    exact hx.2 (hN_open.subset_interior_iff.mpr subset_rfl hxN)
  have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₃ := hcl hx_cl
  have hle : Ψ ε x ≤ u x := by
    have hne : (𝓝[competitorNbd u Ψ R₃ ε] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    have hΨ_at : ContinuousAt (Ψ ε) x := hΨ_cont.continuousAt (isOpen_ball.mem_nhds hx_ball)
    have hu_at : ContinuousAt u x := hu_cont.continuousAt (isOpen_ball.mem_nhds hx_ball)
    have hΨ_tend : Tendsto (Ψ ε) (𝓝[competitorNbd u Ψ R₃ ε] x) (𝓝 (Ψ ε x)) :=
      hΨ_at.mono_left nhdsWithin_le_nhds
    have hu_tend : Tendsto u (𝓝[competitorNbd u Ψ R₃ ε] x) (𝓝 (u x)) :=
      hu_at.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hΨ_tend hu_tend
      (eventually_nhdsWithin_of_forall fun y hy ↦ (psi_lt_u_on_competitorNbd y hy).le)
  have hnot_lt : ¬ (Ψ ε x < u x) := by
    intro hlt
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS_open x ⟨hx_ball, hlt⟩
    obtain ⟨y, hy_N, hy_ball⟩ := Metric.mem_closure_iff.mp hx_cl r hr
    have hsub : ball x r ⊆ connectedComponentIn S y :=
      (convex_ball x r).isPreconnected.subset_connectedComponentIn
        (by simpa [Metric.mem_ball, dist_comm] using hy_ball) hball
    have hN_eq : competitorNbd u Ψ R₃ ε = connectedComponentIn S y :=
      connectedComponentIn_eq hy_N
    exact hx_not (hN_eq ▸ hsub (mem_ball_self hr))
  exact le_antisymm hle (not_lt.mp hnot_lt)

end Properties

end CompetitorNbd

end Papers.arxiv_2202_14008
