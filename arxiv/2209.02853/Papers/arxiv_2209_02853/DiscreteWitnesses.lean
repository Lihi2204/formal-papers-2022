module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Carter, Daozhi Han, Nan Jiang, "Second
   Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics
   Equations", arXiv:2209.02853, https://arxiv.org/abs/2209.02853, DOI:
   https://doi.org/10.1007/s10915-022-02091-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02853.Witnesses

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Weak Solution and Full Discrete Trajectory Non-Vacuity Witnesses

Concrete non-degenerate witnesses on `unitBall2` for `arxiv-2209.02853` under standard Lean
axioms:

- `witness_weak_mhd_solution`: nonzero time-dependent `IsWeakMHDSolution` (`Section 2`).
- `witness_full_cn_trajectory`: infinite Crank–Nicolson GPAV trajectory (`IsAlgoCNDStep`)
  simultaneously satisfying `Theorem 5` (Sec. 3.1) and `Theorem 8` (Sec. 4.1) with nonzero
  fluctuations.
- `witness_full_bdf2_trajectory`: infinite BDF2 GPAV trajectory (`IsAlgoBDFDStep`) simultaneously
  satisfying `Theorem 6` (Sec. 3.2) and `Theorem 10` (Sec. 4.2) with nonzero fluctuations.
- `witness_primitive_step`: nontrivial regularized primitive comparison step (`IsPrimitiveStep`,
  `Section 5.3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE NumericalAnalysis
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal SobolevVec Topology

section WeakMHDWitness

private lemma exists_negSecondDerivTestFn {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : Fin d) (φ : 𝓓(Ω, ℝ)) :
    ∃ φdd : 𝓓(Ω, ℝ), ∀ x, (φdd : EuclideanSpace ℝ (Fin d) → ℝ) x =
      -fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y
        (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y e) :=
    (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ -fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y e) x e) :=
    ((h1.fderiv_right (by simp)).clm_apply contDiff_const).neg
  have hsupp1 : tsupport (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y e) ⊆
      tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    closure_minimal (fun y hy ↦ by
      by_contra hnot
      exact hy (by simp [fderiv_of_notMem_tsupport ℝ hnot])) isClosed_closure
  have hsupp2 : tsupport (fun x ↦
      -fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y e) x e) ⊆
      tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (closure_minimal (fun x hx ↦ by
      by_contra hnot
      exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot])) isClosed_closure).trans hsupp1
  have hcs2 : HasCompactSupport (fun x ↦
      -fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y e) x e) :=
    φ.hasCompactSupport.of_isClosed_subset isClosed_closure hsupp2
  exact ⟨⟨_, h2, hcs2, hsupp2.trans φ.tsupport_subset⟩, fun _ ↦ rfl⟩

private lemma exists_convectiveTestFn {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) (j : Fin d) :
    ∃ ψ : 𝓓(Ω, ℝ), ∀ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∑ i : Fin d, (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
        fderiv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) := by
  have hterm (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
        fderiv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) :=
    (φ i).contDiff.mul (((φ j).contDiff.fderiv_right (by simp)).clm_apply contDiff_const)
  have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ i : Fin d,
      (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
        fderiv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) :=
    ContDiff.sum fun i _ ↦ hterm i
  have hsupp : tsupport (fun x ↦ ∑ i : Fin d,
      (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
        fderiv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) ⊆
      tsupport (φ j : EuclideanSpace ℝ (Fin d) → ℝ) :=
    closure_minimal (fun x hx ↦ by
      by_contra hnot
      exact hx (Finset.sum_eq_zero fun i _ ↦ by
        simp [fderiv_of_notMem_tsupport ℝ hnot])) isClosed_closure
  have hcs : HasCompactSupport (fun x ↦ ∑ i : Fin d,
      (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
        fderiv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) :=
    (φ j).hasCompactSupport.of_isClosed_subset isClosed_closure hsupp
  exact ⟨⟨_, hsum_cd, hcs, hsupp.trans (φ j).tsupport_subset⟩, fun _ ↦ rfl⟩

private lemma inner_w1pPartialDerivL_ofTestFunctionₗ {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin d) (φ : 𝓓(Ω, ℝ)) (w : W1p0 volume Ω 2) :
    ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ),
        w1pPartialDerivL i (w : W1p volume Ω 2)⟫_ℝ =
      ⟪W1p.value (W1p.ofTestFunctionₗ volume Ω 2
          (Classical.choose (exists_negSecondDerivTestFn i φ))),
        W1p.value (w : W1p volume Ω 2)⟫_ℝ := by
  let φdd := Classical.choose (exists_negSecondDerivTestFn i φ)
  have hφdd := Classical.choose_spec (exists_negSecondDerivTestFn i φ)
  let L₁ : W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ))).comp
      (w1pPartialDerivL i)
  let L₂ : W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φdd))).comp W1p.valueL
  have hcl : IsClosed {u : W1p volume Ω 2 | L₁ u = L₂ u} :=
    isClosed_eq L₁.continuous L₂.continuous
  have hsub := w1p0Submodule_subset_of_isClosed hcl (fun ψ ↦ ?_)
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.2)
  · simpa only [Set.mem_ofPred_eq, L₁, L₂, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, W1p.valueL_apply] using hsub
  · let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let g₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x e
    have hg₁_cd : ContDiff ℝ (⊤ : ℕ∞) g₁ :=
      (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    have hg₁_supp : tsupport g₁ ⊆ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      closure_minimal (fun y hy ↦ by
        by_contra hnot
        exact hy (by simp [g₁, fderiv_of_notMem_tsupport ℝ hnot])) isClosed_closure
    have hg₁_cs : HasCompactSupport g₁ :=
      φ.hasCompactSupport.of_isClosed_subset isClosed_closure hg₁_supp
    have hL₁ : L₁ (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x e * g₁ x := by
      rw [show L₁ (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
          ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ),
            w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ by rfl]
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae i ψ,
        w1pPartialDerivL_ofTestFunctionₗ_ae i φ] with x hψ hφ
      rw [hψ, hφ]; rfl
    have hL₂ : L₂ (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * (φdd : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [show L₂ (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
          ⟪W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φdd),
            W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ by
        simp only [L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply]]
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φdd] with x hψ hφ
      rw [hψ, hφ]; rfl
    have hfull1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x e * g₁ x =
        ∫ x, fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x e * g₁ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset (hg₁_supp hm))),
          mul_zero]
    have hfull2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * (φdd : EuclideanSpace ℝ (Fin d) → ℝ) x =
        ∫ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * (φdd : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (ψ.tsupport_subset hm)), zero_mul]
    have hcd_dψ : Continuous (fun x ↦ fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x e) :=
      (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcd_dg₁ : Continuous (fun x ↦ fderiv ℝ g₁ x e) :=
      (hg₁_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := e) (μ := volume)
      ((hcd_dψ.mul hg₁_cd.continuous).integrable_of_hasCompactSupport hg₁_cs.mul_left)
      ((ψ.continuous.mul hcd_dg₁).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right)
      ((ψ.continuous.mul hg₁_cd.continuous).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right)
      (fun x _ ↦ ψ.contDiff.differentiable (by simp) x)
      (fun x _ ↦ hg₁_cd.differentiable (by simp) x)
    have hibp' : ∫ x, fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x e * g₁ x =
        -∫ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * fderiv ℝ g₁ x e := by
      linarith [hibp]
    rw [Set.mem_ofPred_eq, hL₁, hL₂, hfull1, hfull2, hibp', ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show (φdd : EuclideanSpace ℝ (Fin d) → ℝ) x =
      -fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y e) x e from hφdd x]
    ring

private lemma velocityGradForm_bump_repr {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) (u : SobolevH10Vec Ω)
    (hu : ∀ i : Fin d, (u.ofLp i : W1p volume Ω 2) = W1p.ofTestFunctionₗ volume Ω 2 (φ i)) :
    ∃ L : L2Vec Ω, ∀ v : SobolevH10Vec Ω,
      velocityGradForm Ω u v = ⟪L, sobolevH10VecValueL v⟫_ℝ := by
  obtain ⟨L, hL⟩ : ∃ L : L2Vec Ω, ∀ i : Fin d, L.ofLp i = ∑ j : Fin d,
      W1p.value (W1p.ofTestFunctionₗ volume Ω 2
        (Classical.choose (exists_negSecondDerivTestFn j (φ i)))) :=
    ⟨WithLp.toLp 2 _, fun _ ↦ rfl⟩
  refine ⟨L, fun v ↦ ?_⟩
  simp only [velocityGradForm_apply, PiLp.inner_apply, sobolevH10VecGradL_apply,
    sobolevH10VecValueL_apply, hL, sum_inner, hu]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact inner_w1pPartialDerivL_ofTestFunctionₗ j (φ i) (v.ofLp i)

private lemma temamTrilinearForm_solenoidal_bump_repr_comp {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (φ : Fin d → 𝓓(Ω, ℝ)) (u v : SobolevH10Vec Ω)
    (hu : ∀ i : Fin d, (u.ofLp i : W1p volume Ω 2) = W1p.ofTestFunctionₗ volume Ω 2 (φ i))
    (j : Fin d) (ψ : 𝓓(Ω, ℝ))
    (hψ : ∀ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∑ i : Fin d, (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
        fderiv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) :
    ∑ i : Fin d,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (W1p.value (u.ofLp i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) x *
          w1pPartialDerivL i (u.ofLp j : W1p volume Ω 2) x *
          W1p.value (v.ofLp j : W1p volume Ω 2) x =
      ⟪W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ),
        W1p.value (v.ofLp j : W1p volume Ω 2)⟫_ℝ := by
  rw [real_inner_comm, MeasureTheory.L2.inner_def,
    ← integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_convective_component hb hd1 hd3 u u v i j)]
  refine integral_congr_ae ?_
  have hval_all : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, W1p.value (u.ofLp i : W1p volume Ω 2) x =
        (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    ae_all_iff.mpr fun i ↦ by
      rw [hu i]; exact W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (φ i)
  have hpd_all : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, w1pPartialDerivL i (u.ofLp j : W1p volume Ω 2) x =
        fderiv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) :=
    ae_all_iff.mpr fun i ↦ by
      rw [hu j]; exact w1pPartialDerivL_ofTestFunctionₗ_ae i (φ j)
  filter_upwards [hval_all, hpd_all,
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ] with x hx_val hx_pd hx_ψ
  rw [RCLike.inner_apply, conj_trivial, hx_ψ, hψ x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx_val i, hx_pd i]

private lemma temamTrilinearForm_solenoidal_bump_repr {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (φ : Fin d → 𝓓(Ω, ℝ)) (u : SobolevH10Vec Ω)
    (hu : ∀ i : Fin d, (u.ofLp i : W1p volume Ω 2) = W1p.ofTestFunctionₗ volume Ω 2 (φ i))
    (huSol : u ∈ solenoidalH10Submodule Ω) :
    ∃ C : L2Vec Ω, ∀ v : SobolevH10Vec Ω,
      temamTrilinearForm hb hd1 hd3 u u v = ⟪C, sobolevH10VecValueL v⟫_ℝ := by
  obtain ⟨C, hC⟩ : ∃ C : L2Vec Ω, ∀ j : Fin d, C.ofLp j =
      W1p.value (W1p.ofTestFunctionₗ volume Ω 2
        (Classical.choose (exists_convectiveTestFn φ j))) :=
    ⟨WithLp.toLp 2 _, fun _ ↦ rfl⟩
  refine ⟨C, fun v ↦ ?_⟩
  simp only [temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 huSol,
    sobolevConvectiveForm_apply, PiLp.inner_apply, sobolevH10VecValueL_apply, hC]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦
    temamTrilinearForm_solenoidal_bump_repr_comp hb hd1 hd3 φ u v hu j _
      (Classical.choose_spec (exists_convectiveTestFn φ j))

private lemma w1pPartialDerivL_testFn_ne_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : Fin d) (ψ : 𝓓(Ω, ℝ)) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hψ0 : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x₀ ≠ 0) :
    w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 ψ) ≠ 0 := by
  intro h0
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x e = 0 := by
    filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae i ψ,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx2
    rw [← hx1, h0, hx2, Pi.zero_apply]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x e) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hzero_all (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x e = 0 := by
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · by_contra hne
      let U := (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
        {y | fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) y e ≠ 0}
      have hUopen : IsOpen U := Ω.isOpen.inter (isOpen_ne.preimage hcont)
      have hUpos : 0 < volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) U := by
        rw [Measure.restrict_apply hUopen.measurableSet, inter_eq_left.mpr inter_subset_left]
        exact hUopen.measure_pos volume ⟨x, hx, hne⟩
      exact hUpos.ne' (measure_mono_null (fun _ hy ↦ hy.2) hae)
    · rw [fderiv_of_notMem_tsupport ℝ (fun hmem ↦ hx (ψ.tsupport_subset hmem))]; simp
  let f : ℝ → ℝ := fun t ↦ ψ (x₀ + t • e)
  have hhasDeriv (t : ℝ) : HasDerivAt f
      (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ + t • e) e) t :=
    (ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const e).const_add x₀)
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isBounded.subset_ball x₀
  let t : ℝ := max R 0 + 1
  have hft : f t = f 0 := is_const_of_deriv_eq_zero (fun s ↦ (hhasDeriv s).differentiableAt)
    (fun s ↦ by rw [(hhasDeriv s).deriv, hzero_all]) t 0
  have hnotmem : x₀ + t • e ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) := fun hmem ↦ by
    have hlt := Metric.mem_ball.mp (hR hmem)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i, mul_one,
      Real.norm_of_nonneg (by positivity)] at hlt
    linarith [le_max_left R 0]
  exact hψ0 ((show f 0 = ψ x₀ by simp [f]).symm.trans
    (hft.symm.trans (image_eq_zero_of_notMem_tsupport
      (f := (ψ : EuclideanSpace ℝ (Fin d) → ℝ)) hnotmem)))

private lemma exists_curl2d_testFn {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (g : 𝓓(Ω, ℝ)) :
    ∃ φ : Fin 2 → 𝓓(Ω, ℝ),
      (∀ x, (φ 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        -fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 1 1)) ∧
      (∀ x, (φ 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 0 1)) := by
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hsm (v : EuclideanSpace ℝ (Fin 2)) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x v) :=
    (g.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hsupp (v : EuclideanSpace ℝ (Fin 2)) :
      tsupport (fun x ↦ fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x v) ⊆
        tsupport (g : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    closure_minimal (fun x hx ↦ by
      by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot])) isClosed_closure
  have hcs (v : EuclideanSpace ℝ (Fin 2)) :
      HasCompactSupport (fun x ↦ fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x v) :=
    g.hasCompactSupport.of_isClosed_subset isClosed_closure (hsupp v)
  have hsupp0 : tsupport (fun x ↦ -fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x e₁) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    change tsupport (-(fun x ↦ fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x e₁)) ⊆ _
    rw [tsupport_neg]
    exact (hsupp e₁).trans g.tsupport_subset
  let φ₀ : 𝓓(Ω, ℝ) := ⟨fun x ↦ -fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x e₁,
    (hsm e₁).neg, (hcs e₁).neg, hsupp0⟩
  let φ₁ : 𝓓(Ω, ℝ) := ⟨fun x ↦ fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x e₀,
    hsm e₀, hcs e₀, (hsupp e₀).trans g.tsupport_subset⟩
  refine ⟨fun i ↦ if i = 0 then φ₀ else φ₁, fun x ↦ ?_, fun x ↦ ?_⟩
  · rfl
  · simp [φ₁, e₀]

private lemma exists_sobolevH10Vec_of_testFn2 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : Fin 2 → 𝓓(Ω, ℝ)) :
    ∃ u₀ : SobolevH10Vec Ω, ∀ i : Fin 2,
      (u₀.ofLp i : W1p volume Ω 2) = W1p.ofTestFunctionₗ volume Ω 2 (φ i) :=
  ⟨WithLp.toLp 2 fun i ↦ ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ i)⟩, fun _ ↦ rfl⟩

private lemma curl2d_ne_zero_of_pos {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (g : 𝓓(Ω, ℝ)) (φ : Fin 2 → 𝓓(Ω, ℝ)) (u₀ : SobolevH10Vec Ω)
    (hφ1 : ∀ x, (φ 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 0 1))
    (hu_eq : ∀ i : Fin 2,
      (u₀.ofLp i : W1p volume Ω 2) = W1p.ofTestFunctionₗ volume Ω 2 (φ i))
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hgx₀ : (g : EuclideanSpace ℝ (Fin 2) → ℝ) x₀ ≠ 0) :
    u₀ ≠ 0 := by
  intro hu0
  have h1 : (u₀.ofLp 1 : W1p volume Ω 2) = 0 := by
    have hcomp := congrArg (fun f : SobolevH10Vec Ω ↦ f.ofLp 1) hu0
    rw [hcomp]
    simp only [PiLp.zero_apply, ZeroMemClass.coe_zero]
  rw [hu_eq 1] at h1
  have hval0 : W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (φ 1)) = 0 := by
    rw [h1, ← W1p.valueL_apply]
    exact W1p.valueL.map_zero
  have hdiv0 : w1pPartialDerivL 0 (W1p.ofTestFunctionₗ volume Ω 2 g) = 0 := by
    refine Lp.ext ?_
    filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae 0 g,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (φ 1),
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with
        x hx1 hx2 hz
    rw [hx1, hz, Pi.zero_apply, ← hφ1 x]
    exact hx2.symm.trans (by rw [hval0, hz, Pi.zero_apply])
  exact w1pPartialDerivL_testFn_ne_zero 0 g hgx₀ hdiv0

private lemma curl2d_mem_solenoidal {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (g : 𝓓(Ω, ℝ)) (φ : Fin 2 → 𝓓(Ω, ℝ)) (u₀ : SobolevH10Vec Ω)
    (hφ0 : ∀ x, (φ 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      -fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 1 1))
    (hφ1 : ∀ x, (φ 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 0 1))
    (hu_eq : ∀ i : Fin 2,
      (u₀.ofLp i : W1p volume Ω 2) = W1p.ofTestFunctionₗ volume Ω 2 (φ i)) :
    u₀ ∈ solenoidalH10Submodule Ω := by
  simp only [mem_solenoidalH10Submodule_iff, sobolevDivH10L_apply, sobolevDivL_apply,
    Fin.sum_univ_two, sobolevH10VecInclL_apply, hu_eq]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (w1pPartialDerivL 0 (W1p.ofTestFunctionₗ volume Ω 2 (φ 0)))
      (w1pPartialDerivL 1 (W1p.ofTestFunctionₗ volume Ω 2 (φ 1))),
    w1pPartialDerivL_ofTestFunctionₗ_ae 0 (φ 0), w1pPartialDerivL_ofTestFunctionₗ_ae 1 (φ 1),
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with
      x hadd h0 h1 hz
  rw [hadd, hz, Pi.zero_apply, Pi.add_apply, h0, h1]
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ)) x :=
    (g.contDiff.fderiv_right (m := (2 : ℕ∞)) (by simp)).differentiable (by simp) x
  have hf0 : fderiv ℝ (φ 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x e₀ =
      -(fderiv ℝ (fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ)) x e₀ e₁) := by
    rw [show (φ 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =
      -(fun y ↦ fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) y e₁) from funext hφ0]
    rw [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const e₁ x)).neg.fderiv]; simp
  have hf1 : fderiv ℝ (φ 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x e₁ =
      fderiv ℝ (fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ)) x e₁ e₀ := by
    rw [show (φ 1 : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun y ↦ fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℝ) y e₀ from funext hφ1]
    rw [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const e₀ x)).fderiv]; simp
  rw [hf0, hf1, (g.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)) e₀ e₁, neg_add_cancel]

private lemma exists_nonzero_testFn_unitBall2 :
    ∃ (g : 𝓓(unitBall2, ℝ)) (x₀ : EuclideanSpace ℝ (Fin 2)),
      (g : EuclideanSpace ℝ (Fin 2) → ℝ) x₀ ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := nonempty_unitBall2
  obtain ⟨gf, hgs, hgc, hg, _, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (unitBall2.isOpen.mem_nhds hx₀)
  exact ⟨⟨gf, hg, hgc, hgs⟩, x₀, by dsimp; rw [hgx₀]; exact one_ne_zero⟩

private lemma exists_solenoidalBumpPair_of_testFn (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (g : 𝓓(Ω, ℝ)) (x₀ : EuclideanSpace ℝ (Fin 2))
    (hgx₀ : (g : EuclideanSpace ℝ (Fin 2) → ℝ) x₀ ≠ 0) :
    ∃ (φ : Fin 2 → 𝓓(Ω, ℝ)) (u₀ : SobolevH10Vec Ω),
      (∀ i : Fin 2,
        (u₀.ofLp i : W1p volume Ω 2) = W1p.ofTestFunctionₗ volume Ω 2 (φ i)) ∧
      u₀ ≠ 0 ∧ u₀ ∈ solenoidalH10Submodule Ω := by
  obtain ⟨φ, hφ0, hφ1⟩ := exists_curl2d_testFn g
  obtain ⟨u₀, hu_eq⟩ := exists_sobolevH10Vec_of_testFn2 φ
  exact ⟨φ, u₀, hu_eq, curl2d_ne_zero_of_pos g φ u₀ hφ1 hu_eq hgx₀,
    curl2d_mem_solenoidal g φ u₀ hφ0 hφ1 hu_eq⟩

private lemma exists_solenoidalBumpPair_unitBall2 :
    ∃ (φ : Fin 2 → 𝓓(unitBall2, ℝ)) (u₀ : SobolevH10Vec unitBall2),
      (∀ i : Fin 2,
        (u₀.ofLp i : W1p volume unitBall2 2) = W1p.ofTestFunctionₗ volume unitBall2 2 (φ i)) ∧
      u₀ ≠ 0 ∧ u₀ ∈ solenoidalH10Submodule unitBall2 := by
  obtain ⟨g, x₀, hgx₀⟩ := exists_nonzero_testFn_unitBall2
  exact exists_solenoidalBumpPair_of_testFn unitBall2 g x₀ hgx₀

private lemma hasDerivWithinAt_add_const_smul {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] [ContinuousSMul ℝ E] (c : ℝ) (v : E) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun τ : ℝ ↦ (c + τ) • v) v s t := by
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  have hzero : (fun p : ℝ × ℝ ↦ (c + p.1) • v - (c + p.2) • v -
      (ContinuousLinearMap.toSpanSingleton ℝ v) (p.1 - p.2)) = 0 := funext fun p ↦ by
    simp only [ContinuousLinearMap.toSpanSingleton_apply, Pi.zero_apply, add_smul, sub_smul]
    abel
  rw [hzero]
  exact Asymptotics.IsLittleOTVS.zero _ _

private lemma hasDerivWithinAt_sobolevValue_affine {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c : ℝ) (u₀ : SobolevH10Vec Ω) (val₀ : L2Vec Ω)
    (hval₀ : val₀ = sobolevH10VecValueL u₀) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun τ : ℝ ↦ sobolevH10VecValueL ((c + τ) • u₀)) val₀ s t := by
  rw [show (fun τ : ℝ ↦ sobolevH10VecValueL ((c + τ) • u₀)) = fun τ ↦ (c + τ) • val₀ from
    funext fun τ ↦ by rw [map_smul, hval₀]]
  exact hasDerivWithinAt_add_const_smul c val₀ s t

private lemma temam_smul_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a b : ℝ) (u₀ v : SobolevH10Vec Ω) :
    temamTrilinearForm hb hd1 hd3 (a • u₀) (b • u₀) v =
      (a * b) * temamTrilinearForm hb hd1 hd3 u₀ u₀ v := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma velocityGradForm_smul_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (a : ℝ) (u₀ v : SobolevH10Vec Ω) :
    velocityGradForm Ω (a • u₀) v = a * velocityGradForm Ω u₀ v := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma weak_mhd_u_momentum_affine {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    (u₀ : SobolevH10Vec Ω) (val₀ L C : L2Vec Ω)
    (hgrad_repr : ∀ v : SobolevH10Vec Ω, velocityGradForm Ω u₀ v = ⟪L, sobolevH10VecValueL v⟫_ℝ)
    (htemam_repr : ∀ v : SobolevH10Vec Ω,
      temamTrilinearForm hb hd1 hd3 u₀ u₀ v = ⟪C, sobolevH10VecValueL v⟫_ℝ)
    (a b : ℝ) (v : SobolevH10Vec Ω) :
    ⟪val₀, sobolevH10VecValueL v⟫_ℝ +
        temamTrilinearForm hb hd1 hd3 (a • u₀) (a • u₀) v -
        1 * temamTrilinearForm hb hd1 hd3 (b • u₀) (b • u₀) v +
        1 * velocityGradForm Ω (a • u₀) v +
        divPressureBilin Ω v (0 : l2ZeroMeanSubmodule Ω) =
      ⟪val₀ + (a ^ 2 - b ^ 2) • C + a • L, sobolevH10VecValueL v⟫_ℝ := by
  have h_alg : ∀ (x₀ t₁ t₂ g p rhs xC xL : ℝ),
      t₁ = (a * a) * xC → t₂ = (b * b) * xC → g = a * xL → p = 0 →
      rhs = x₀ + (a ^ 2 - b ^ 2) * xC + a * xL →
      x₀ + t₁ - 1 * t₂ + 1 * g + p = rhs := by
    intro x₀ t₁ t₂ g p rhs xC xL ht₁ ht₂ hg hp hrhs
    rw [ht₁, ht₂, hg, hp, hrhs]; ring
  refine h_alg _ _ _ _ _ _ ⟪C, sobolevH10VecValueL v⟫_ℝ ⟪L, sobolevH10VecValueL v⟫_ℝ
    ((temam_smul_smul hb hd1 hd3 a a u₀ v).trans (congrArg ((a * a) * ·) (htemam_repr v)))
    ((temam_smul_smul hb hd1 hd3 b b u₀ v).trans (congrArg ((b * b) * ·) (htemam_repr v)))
    ((velocityGradForm_smul_left a u₀ v).trans (congrArg (a * ·) (hgrad_repr v))) ?_ ?_
  · rw [divPressureBilin_apply, ZeroMemClass.coe_zero, inner_zero_right, neg_zero]
  · simp only [PiLp.inner_apply, PiLp.smul_apply, inner_add_left,
      real_inner_smul_left, Finset.mul_sum]

private lemma weak_mhd_B_induction_affine {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    (u₀ : SobolevH10Vec Ω) (val₀ L C : L2Vec Ω)
    (hgrad_repr : ∀ v : SobolevH10Vec Ω, velocityGradForm Ω u₀ v = ⟪L, sobolevH10VecValueL v⟫_ℝ)
    (htemam_repr : ∀ v : SobolevH10Vec Ω,
      temamTrilinearForm hb hd1 hd3 u₀ u₀ v = ⟪C, sobolevH10VecValueL v⟫_ℝ)
    (a b : ℝ) (χ : SobolevH10Vec Ω) :
    ⟪val₀, sobolevH10VecValueL χ⟫_ℝ +
        temamTrilinearForm hb hd1 hd3 (a • u₀) (b • u₀) χ -
        temamTrilinearForm hb hd1 hd3 (b • u₀) (a • u₀) χ +
        1 * velocityGradForm Ω (b • u₀) χ +
        divPressureBilin Ω χ (0 : l2ZeroMeanSubmodule Ω) =
      ⟪val₀ + b • L, sobolevH10VecValueL χ⟫_ℝ := by
  have h_alg : ∀ (x₀ t₁ t₂ g p rhs xC xL : ℝ),
      t₁ = (a * b) * xC → t₂ = (b * a) * xC → g = b * xL → p = 0 →
      rhs = x₀ + b * xL →
      x₀ + t₁ - t₂ + 1 * g + p = rhs := by
    intro x₀ t₁ t₂ g p rhs xC xL ht₁ ht₂ hg hp hrhs
    rw [ht₁, ht₂, hg, hp, hrhs]; ring
  refine h_alg _ _ _ _ _ _ ⟪C, sobolevH10VecValueL χ⟫_ℝ ⟪L, sobolevH10VecValueL χ⟫_ℝ
    ((temam_smul_smul hb hd1 hd3 a b u₀ χ).trans (congrArg ((a * b) * ·) (htemam_repr χ)))
    ((temam_smul_smul hb hd1 hd3 b a u₀ χ).trans (congrArg ((b * a) * ·) (htemam_repr χ)))
    ((velocityGradForm_smul_left b u₀ χ).trans (congrArg (b * ·) (hgrad_repr χ))) ?_ ?_
  · rw [divPressureBilin_apply, ZeroMemClass.coe_zero, inner_zero_right, neg_zero]
  · simp only [PiLp.inner_apply, PiLp.smul_apply, inner_add_left,
      real_inner_smul_left, Finset.mul_sum]

private lemma weak_mhd_state_of_bump_affine {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (u₀ : SobolevH10Vec Ω) (val₀ L C : L2Vec Ω)
    (hu_sol : u₀ ∈ solenoidalH10Submodule Ω)
    (hgrad_repr : ∀ v : SobolevH10Vec Ω, velocityGradForm Ω u₀ v = ⟪L, sobolevH10VecValueL v⟫_ℝ)
    (htemam_repr : ∀ v : SobolevH10Vec Ω,
      temamTrilinearForm hb hd1 hd3 u₀ u₀ v = ⟪C, sobolevH10VecValueL v⟫_ℝ)
    (a b : ℝ) :
    IsWeakMHDState hb hd1 hd3 1 1 1
      (val₀ + (a ^ 2 - b ^ 2) • C + a • L) (val₀ + b • L)
      (a • u₀) val₀ (b • u₀) val₀ 0 0 := by
  rw [isWeakMHDState_iff]
  refine ⟨weak_mhd_u_momentum_affine u₀ val₀ L C hgrad_repr htemam_repr a b, fun l ↦ ?_,
    weak_mhd_B_induction_affine u₀ val₀ L C hgrad_repr htemam_repr a b, fun ψ ↦ ?_⟩
  · rw [divPressureBilin_apply, neg_eq_zero]
    exact (mem_solenoidalH10Submodule_iff_inner_l2ZeroMean hb _).mp
      ((solenoidalH10Submodule Ω).smul_mem a hu_sol) l
  · rw [divPressureBilin_apply, neg_eq_zero]
    exact (mem_solenoidalH10Submodule_iff_inner_l2ZeroMean hb _).mp
      ((solenoidalH10Submodule Ω).smul_mem b hu_sol) ψ

private lemma witness_weak_mhd_solution_of_bump {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (φ : Fin d → 𝓓(Ω, ℝ)) (u₀ : SobolevH10Vec Ω)
    (hu_eq : ∀ i : Fin d, (u₀.ofLp i : W1p volume Ω 2) = W1p.ofTestFunctionₗ volume Ω 2 (φ i))
    (hu_ne : u₀ ≠ 0) (hu_sol : u₀ ∈ solenoidalH10Submodule Ω) :
    ∃ (T s νj γj : ℝ) (f gCurl : ℝ → L2Vec Ω)
      (u : ℝ → SobolevH10Vec Ω) (uDeriv : ℝ → L2Vec Ω)
      (B : ℝ → SobolevH10Vec Ω) (BDeriv : ℝ → L2Vec Ω)
      (p lam : ℝ → l2ZeroMeanSubmodule Ω),
      0 < T ∧ 0 < s ∧ 0 < νj ∧ 0 < γj ∧
      u 1 ≠ 0 ∧ B 1 ≠ 0 ∧ u 1 ≠ B 1 ∧ uDeriv 1 ≠ 0 ∧ BDeriv 1 ≠ 0 ∧
      IsWeakMHDSolution hb hd1 hd3 T s νj γj f gCurl u uDeriv B BDeriv p lam := by
  obtain ⟨L, hgrad_repr⟩ := velocityGradForm_bump_repr φ u₀ hu_eq
  obtain ⟨C, htemam_repr⟩ := temamTrilinearForm_solenoidal_bump_repr hb hd1 hd3 φ u₀ hu_eq hu_sol
  obtain ⟨val₀, hval₀⟩ : ∃ val₀ : L2Vec Ω, val₀ = sobolevH10VecValueL u₀ :=
    ⟨sobolevH10VecValueL u₀, rfl⟩
  have hval₀_ne : val₀ ≠ 0 := fun h0 ↦ hu_ne (sobolevH10VecValueL_injective
    ((hval₀.symm.trans h0).trans (sobolevH10VecValueL.map_zero).symm))
  let u : ℝ → SobolevH10Vec Ω := fun t ↦ (1 + t) • u₀
  let B : ℝ → SobolevH10Vec Ω := fun t ↦ (2 + t) • u₀
  let uDeriv : ℝ → L2Vec Ω := fun _ ↦ val₀
  let BDeriv : ℝ → L2Vec Ω := fun _ ↦ val₀
  let f : ℝ → L2Vec Ω := fun t ↦
    val₀ + ((1 + t) ^ 2 - (2 + t) ^ 2) • C + (1 + t) • L
  let gCurl : ℝ → L2Vec Ω := fun t ↦ val₀ + (2 + t) • L
  refine ⟨1, 1, 1, 1, f, gCurl, u, uDeriv, B, BDeriv, fun _ ↦ 0, fun _ ↦ 0,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_, ?_, hval₀_ne, hval₀_ne, ?_⟩
  · intro h0
    have hu1 : u 1 = (2 : ℝ) • u₀ := by dsimp only [u]; norm_num
    rw [hu1] at h0
    exact hu_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  · intro h0
    have hB1 : B 1 = (3 : ℝ) • u₀ := by dsimp only [B]; norm_num
    rw [hB1] at h0
    exact hu_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  · intro heq
    have hsub := sub_eq_zero.mpr heq
    have hd : u 1 - B 1 = (-1 : ℝ) • u₀ := by
      dsimp only [u, B]; rw [← sub_smul]; norm_num
    rw [hd] at hsub
    exact hu_ne ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  · rw [isWeakMHDSolution_iff]
    intro t _
    exact ⟨hasDerivWithinAt_sobolevValue_affine 1 u₀ val₀ hval₀ (Set.Icc 0 1) t,
      hasDerivWithinAt_sobolevValue_affine 2 u₀ val₀ hval₀ (Set.Icc 0 1) t,
      weak_mhd_state_of_bump_affine Ω hb hd1 hd3 u₀ val₀ L C hu_sol
        hgrad_repr htemam_repr (1 + t) (2 + t)⟩

/-- Non-degenerate time-dependent `IsWeakMHDSolution` witness on `unitBall2` (`Section 2`) with
distinct nonzero `u`, `B`, `uDeriv`, `BDeriv`. -/
theorem witness_weak_mhd_solution :
    ∃ (T s νj γj : ℝ) (f gCurl : ℝ → L2Vec unitBall2)
      (u : ℝ → SobolevH10Vec unitBall2) (uDeriv : ℝ → L2Vec unitBall2)
      (B : ℝ → SobolevH10Vec unitBall2) (BDeriv : ℝ → L2Vec unitBall2)
      (p lam : ℝ → l2ZeroMeanSubmodule unitBall2),
      0 < T ∧ 0 < s ∧ 0 < νj ∧ 0 < γj ∧
      u 1 ≠ 0 ∧ B 1 ≠ 0 ∧ u 1 ≠ B 1 ∧ uDeriv 1 ≠ 0 ∧ BDeriv 1 ≠ 0 ∧
      IsWeakMHDSolution isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
        T s νj γj f gCurl u uDeriv B BDeriv p lam := by
  obtain ⟨φ, u₀, hu_eq, hu_ne, hu_sol⟩ := exists_solenoidalBumpPair_unitBall2
  exact witness_weak_mhd_solution_of_bump unitBall2 isBounded_unitBall2 (by omega) (by omega)
    φ u₀ hu_eq hu_ne hu_sol

end WeakMHDWitness

section DiscreteTrajectories

open scoped SobolevVec

private structure CNStepData {Xh Qh : Type*} where
  uPrev : Xh
  uCurr : Xh
  BPrev : Xh
  BCurr : Xh
  pCurr : Qh
  lamCurr : Qh
  rCurr : ℝ

private structure CNStepFull {Xh Qh : Type*} where
  uTilde : Xh
  BTilde : Xh
  uBarNext : Xh
  BBarNext : Xh
  pNext : Qh
  lamNext : Qh
  xi : ℝ
  next : CNStepData (Xh := Xh) (Qh := Qh)

private noncomputable def buildCNStep
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    [FiniteDimensional ℝ Xh] [FiniteDimensional ℝ Qh]
    {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β)
    (st : CNStepData (Xh := Xh) (Qh := Qh)) : CNStepFull (Xh := Xh) (Qh := Qh) :=
  have : CompleteSpace Xh := FiniteDimensional.completeSpace ℝ Xh
  have : CompleteSpace Qh := FiniteDimensional.completeSpace ℝ Qh
  let uTilde : Xh := cnExtrap st.uPrev st.uCurr
  let BTilde : Xh := cnExtrap st.BPrev st.BCurr
  let h1 := existsUnique_weakEffAlgoCNSubproblem1 isBounded_unitBall2 Xh Qh hBB
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (-1) (-1) 0 0 st.uCurr st.BCurr uTilde BTilde st.pCurr st.lamCurr
  let h2 := existsUnique_weakEffAlgoCNSubproblem2 (s := 1) isBounded_unitBall2 (by omega)
    (by omega) Xh Qh hBB (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) uTilde BTilde
  let s1 := Classical.choose h1
  let s2 := Classical.choose h2
  let uBarNext := effCNBarAvg s1.1.1 s2.1.1
  let BBarNext := effCNBarAvg s1.1.2 s2.1.2
  let xi := effCNScalarXi unitBall2 quadraticGPAVPair 1 1 (1 / 2) 1 1 0 0 0
    st.uCurr.1 uBarNext.1 st.BCurr.1 BBarNext.1 st.rCurr
  let rNext := effCNUpdateR unitBall2 quadraticGPAVPair 1 1 (1 / 2) 1 1 0 0 0
    st.uCurr.1 uBarNext.1 st.BCurr.1 BBarNext.1 st.rCurr
  ⟨uTilde, BTilde, uBarNext, BBarNext, s1.2.1 + xi • s2.2.1, s1.2.2 + xi • s2.2.2, xi,
    ⟨st.uCurr, s1.1.1 + xi • s2.1.1, st.BCurr, s1.1.2 + xi • s2.1.2,
      s1.2.1 + xi • s2.2.1, s1.2.2 + xi • s2.2.2, rNext⟩⟩

private lemma buildCNStep_isStep
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    [FiniteDimensional ℝ Xh] [FiniteDimensional ℝ Qh]
    {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β)
    (st : CNStepData (Xh := Xh) (Qh := Qh)) (hr : 0 < st.rCurr) :
    let out := buildCNStep Xh Qh hBB st
    IsAlgoCNDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
      Xh Qh quadraticGPAVPair 1 1 (1 / 2) 0 0 1 2 (-1) 2 (-1) 1 1 0 0 0
      st.uCurr out.next.uCurr st.BCurr out.next.BCurr out.uTilde out.BTilde
      out.uBarNext out.BBarNext st.pCurr out.pNext st.lamCurr out.lamNext
      st.rCurr out.next.rCurr out.xi := by
  have : CompleteSpace Xh := FiniteDimensional.completeSpace ℝ Xh
  have : CompleteSpace Qh := FiniteDimensional.completeSpace ℝ Qh
  let uTilde : Xh := cnExtrap st.uPrev st.uCurr
  let BTilde : Xh := cnExtrap st.BPrev st.BCurr
  let h1 := existsUnique_weakEffAlgoCNSubproblem1 isBounded_unitBall2 Xh Qh hBB
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (-1) (-1) 0 0 st.uCurr st.BCurr uTilde BTilde st.pCurr st.lamCurr
  let h2 := existsUnique_weakEffAlgoCNSubproblem2 (s := 1) isBounded_unitBall2 (by omega)
    (by omega) Xh Qh hBB (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) uTilde BTilde
  exact weak_effAlgCN_superposition quadraticGPAVPair 1 1 (1 / 2) 1 2 (-1) 2 (-1) 1 1 0 0 0
    st.uCurr st.BCurr uTilde BTilde _ _ _ _ st.pCurr st.lamCurr _ _ _ _ st.rCurr
    (Classical.choose_spec h1).1 (Classical.choose_spec h2).1
    (by norm_num) zero_le_one zero_lt_one zero_le_one zero_le_one hr

/-- Infinite Crank–Nicolson GPAV trajectory witness simultaneously satisfying `IsAlgoCNDStep`,
`Theorem 5` (`theorem_3_1_stability_CN_init`), and `Theorem 8` (`theorem_4_1_posInCN_init`)
with nonzero initial velocity/magnetic fields and nonzero ensemble fluctuations. -/
theorem witness_full_cn_trajectory :
    ∃ (Xh : Submodule ℝ (SobolevH10Vec unitBall2))
      (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
      (s C₀ dt h νBar νPrime γBar γPrime νj γj : ℝ)
      (u B uTilde BTilde uBar BBar : ℕ → Xh) (p lam : ℕ → Qh) (r xi : ℕ → ℝ),
      0 < s ∧ 0 < C₀ ∧ 0 < dt ∧ 0 < νBar ∧ 0 < γBar ∧ 0 < νj ∧ 0 < γj ∧
      νPrime ≠ 0 ∧ γPrime ≠ 0 ∧
      u 0 ≠ 0 ∧ B 0 ≠ 0 ∧
      (∀ n : ℕ, IsAlgoCNDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
        Xh Qh quadraticGPAVPair s C₀ dt 0 0 h νBar νPrime γBar γPrime νj γj 0 0 0
        (u n) (u (n + 1)) (B n) (B (n + 1)) (uTilde n) (BTilde n) (uBar n) (BBar n)
        (p n) (p (n + 1)) (lam n) (lam (n + 1)) (r n) (r (n + 1)) (xi n)) ∧
      (∀ n : ℕ, 0 < xi n ∧ 0 < r n ∧ 0 < r (n + 1) ∧
        0 < quadraticGPAVPair.F (r n) ∧ 0 < quadraticGPAVPair.F (r (n + 1)) ∧
        quadraticGPAVPair.F (r (n + 1)) ≤ quadraticGPAVPair.F (r n)) := by
  obtain ⟨Xh, Qh, β, hFX, hFQ, _, _, _, hBB, u₀, hu₀_ne, _⟩ := witness_exists_lbb_pair
  have : FiniteDimensional ℝ Xh := hFX
  have : FiniteDimensional ℝ Qh := hFQ
  let r₀ : ℝ := quadraticGPAVPair.G (shiftedEnergy unitBall2 1 1 u₀.1 u₀.1)
  let st₀ : CNStepData (Xh := Xh) (Qh := Qh) := ⟨u₀, u₀, u₀, u₀, 0, 0, r₀⟩
  let traj : ℕ → CNStepData (Xh := Xh) (Qh := Qh) :=
    Nat.rec st₀ (fun _ st ↦ (buildCNStep Xh Qh hBB st).next)
  let u : ℕ → Xh := fun n ↦ (traj n).uCurr
  let B : ℕ → Xh := fun n ↦ (traj n).BCurr
  let p : ℕ → Qh := fun n ↦ (traj n).pCurr
  let lam : ℕ → Qh := fun n ↦ (traj n).lamCurr
  let r : ℕ → ℝ := fun n ↦ (traj n).rCurr
  let uTilde : ℕ → Xh := fun n ↦ (buildCNStep Xh Qh hBB (traj n)).uTilde
  let BTilde : ℕ → Xh := fun n ↦ (buildCNStep Xh Qh hBB (traj n)).BTilde
  let uBar : ℕ → Xh := fun n ↦ (buildCNStep Xh Qh hBB (traj n)).uBarNext
  let BBar : ℕ → Xh := fun n ↦ (buildCNStep Xh Qh hBB (traj n)).BBarNext
  let xi : ℕ → ℝ := fun n ↦ (buildCNStep Xh Qh hBB (traj n)).xi
  have hxi_eq : ∀ n : ℕ, xi n = effCNScalarXi unitBall2 quadraticGPAVPair 1 1 (1 / 2) 1 1 0 0 0
      (u n).1 (uBar n).1 (B n).1 (BBar n).1 (r n) := fun _ ↦ rfl
  have hrStep : ∀ n : ℕ, r (n + 1) = effCNUpdateR unitBall2 quadraticGPAVPair 1 1 (1 / 2) 1 1 0 0 0
      (u n).1 (uBar n).1 (B n).1 (BBar n).1 (r n) := fun _ ↦ rfl
  have hpos := theorem_4_1_posInCN_init hxi_eq hrStep (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one
    zero_lt_one zero_le_one zero_le_one (rfl : r 0 = quadraticGPAVPair.G
      (shiftedEnergy unitBall2 1 1 (u 0).1 (B 0).1))
  have hstep : ∀ n : ℕ, IsAlgoCNDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
      Xh Qh quadraticGPAVPair 1 1 (1 / 2) 0 0 1 2 (-1) 2 (-1) 1 1 0 0 0
      (u n) (u (n + 1)) (B n) (B (n + 1)) (uTilde n) (BTilde n) (uBar n) (BBar n)
      (p n) (p (n + 1)) (lam n) (lam (n + 1)) (r n) (r (n + 1)) (xi n) := fun n ↦
    buildCNStep_isStep Xh Qh hBB (traj n) (hpos n).2.1
  have hstab := theorem_3_1_stability_CN_init hstep (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one
    zero_lt_one zero_le_one zero_le_one rfl
  refine ⟨Xh, Qh, 1, 1, 1 / 2, 1, 2, -1, 2, -1, 1, 1, u, B, uTilde, BTilde, uBar, BBar, p, lam,
    r, xi, zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one,
    zero_lt_one, by norm_num, by norm_num, hu₀_ne, hu₀_ne, hstep, fun n ↦ ?_⟩
  exact ⟨(hpos n).1, (hpos n).2.1, (hpos n).2.2.1, (hpos n).2.2.2.1, (hpos n).2.2.2.2,
    (hstab n).2.2.2.1⟩

private structure BDF2StepData {Xh : Type*} where
  uPrev : Xh
  uCurr : Xh
  BPrev : Xh
  BCurr : Xh
  rStar : ℝ
  r : ℝ

private structure BDF2StepFull {Xh Qh : Type*} where
  uTilde : Xh
  BTilde : Xh
  uBarNext : Xh
  BBarNext : Xh
  uBarHalfNext : Xh
  BBarHalfNext : Xh
  pNext : Qh
  lamNext : Qh
  xi : ℝ
  next : BDF2StepData (Xh := Xh)

private noncomputable def buildBDF2Step
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    [FiniteDimensional ℝ Xh] [FiniteDimensional ℝ Qh]
    {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β)
    (st : BDF2StepData (Xh := Xh)) : BDF2StepFull (Xh := Xh) (Qh := Qh) :=
  have : CompleteSpace Xh := FiniteDimensional.completeSpace ℝ Xh
  have : CompleteSpace Qh := FiniteDimensional.completeSpace ℝ Qh
  let uTilde : Xh := bdf2ExtrapNext st.uPrev st.uCurr
  let BTilde : Xh := bdf2ExtrapNext st.BPrev st.BCurr
  let h1 := existsUnique_weakEffAlgoBDF2Subproblem1 isBounded_unitBall2 Xh Qh hBB
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (-1) (-1) 0 0 st.uPrev st.uCurr st.BPrev st.BCurr uTilde BTilde
  let h2 := existsUnique_weakEffAlgoBDF2Subproblem2 (s := 1) isBounded_unitBall2 (by omega)
    (by omega) Xh Qh hBB (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) uTilde BTilde
  let s1 := Classical.choose h1
  let s2 := Classical.choose h2
  let uBarNext := effBDF2BarNext s1.1.1 s2.1.1
  let BBarNext := effBDF2BarNext s1.1.2 s2.1.2
  let uBarHalfNext := effBDF2BarHalfNext st.uCurr uBarNext
  let BBarHalfNext := effBDF2BarHalfNext st.BCurr BBarNext
  let xi := effBDF2ScalarXi unitBall2 quadraticGPAVPair 1 1 (1 / 2) 1 1 0 0 0
    st.uCurr.1 uBarNext.1 st.BCurr.1 BBarNext.1 st.rStar
  let rStarNext := effBDF2UpdateRStar unitBall2 quadraticGPAVPair 1 1 (1 / 2) 1 1 0 0 0
    st.uCurr.1 uBarNext.1 st.BCurr.1 BBarNext.1 st.rStar
  let rNext := effBDF2UpdateR unitBall2 quadraticGPAVPair 1 1 (1 / 2) 1 1 0 0 0
    st.uCurr.1 uBarNext.1 st.BCurr.1 BBarNext.1 st.rStar st.r
  ⟨uTilde, BTilde, uBarNext, BBarNext, uBarHalfNext, BBarHalfNext,
    s1.2.1 + xi • s2.2.1, s1.2.2 + xi • s2.2.2, xi,
    ⟨st.uCurr, s1.1.1 + xi • s2.1.1, st.BCurr, s1.1.2 + xi • s2.1.2, rStarNext, rNext⟩⟩

private lemma buildBDF2Step_isStep
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    [FiniteDimensional ℝ Xh] [FiniteDimensional ℝ Qh]
    {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β)
    (st : BDF2StepData (Xh := Xh)) (hr : 0 < st.rStar) :
    let out := buildBDF2Step Xh Qh hBB st
    IsAlgoBDFDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
      Xh Qh quadraticGPAVPair 1 1 (1 / 2) 0 0 1 2 (-1) 2 (-1) 1 1 0 0 0
      st.uPrev st.uCurr out.next.uCurr st.BPrev st.BCurr out.next.BCurr
      out.uTilde out.BTilde out.uBarNext out.BBarNext out.uBarHalfNext out.BBarHalfNext
      out.pNext out.lamNext st.rStar out.next.rStar out.xi := by
  have : CompleteSpace Xh := FiniteDimensional.completeSpace ℝ Xh
  have : CompleteSpace Qh := FiniteDimensional.completeSpace ℝ Qh
  let uTilde : Xh := bdf2ExtrapNext st.uPrev st.uCurr
  let BTilde : Xh := bdf2ExtrapNext st.BPrev st.BCurr
  let h1 := existsUnique_weakEffAlgoBDF2Subproblem1 isBounded_unitBall2 Xh Qh hBB
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (-1) (-1) 0 0 st.uPrev st.uCurr st.BPrev st.BCurr uTilde BTilde
  let h2 := existsUnique_weakEffAlgoBDF2Subproblem2 (s := 1) isBounded_unitBall2 (by omega)
    (by omega) Xh Qh hBB (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) uTilde BTilde
  exact weak_effAlgBDF2_superposition quadraticGPAVPair 1 1 (1 / 2) 1 2 (-1) 2 (-1) 1 1 0 0 0
    st.uPrev st.uCurr st.BPrev st.BCurr uTilde BTilde _ _ _ _ _ _ _ _ st.rStar
    (Classical.choose_spec h1).1 (Classical.choose_spec h2).1
    (by norm_num) zero_le_one zero_lt_one zero_le_one zero_le_one hr

/-- Infinite BDF2 GPAV trajectory witness simultaneously satisfying `IsAlgoBDFDStep`,
`Theorem 6` (`theorem_3_2_stability_BDF2`), and `Theorem 10` (`theorem_4_2_posInBDF2_init`)
with nonzero initial states and nonzero ensemble fluctuations. -/
theorem witness_full_bdf2_trajectory :
    ∃ (Xh : Submodule ℝ (SobolevH10Vec unitBall2))
      (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
      (s C₀ dt h νBar νPrime γBar γPrime νj γj : ℝ)
      (u B uTilde BTilde uBarNext BBarNext uBarHalfNext BBarHalfNext : ℕ → Xh)
      (p lam : ℕ → Qh) (rStar r xi : ℕ → ℝ),
      0 < s ∧ 0 < C₀ ∧ 0 < dt ∧ 0 < νBar ∧ 0 < γBar ∧ 0 < νj ∧ 0 < γj ∧
      νPrime ≠ 0 ∧ γPrime ≠ 0 ∧
      u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ B 0 ≠ 0 ∧ B 1 ≠ 0 ∧
      (∀ n : ℕ, IsAlgoBDFDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
        Xh Qh quadraticGPAVPair s C₀ dt 0 0 h νBar νPrime γBar γPrime νj γj 0 0 0
        (u n) (u (n + 1)) (u (n + 2)) (B n) (B (n + 1)) (B (n + 2))
        (uTilde n) (BTilde n) (uBarNext n) (BBarNext n) (uBarHalfNext n) (BBarHalfNext n)
        (p n) (lam n) (rStar n) (rStar (n + 1)) (xi n)) ∧
      (∀ n : ℕ, 0 < xi n ∧ 0 < rStar n ∧ 0 < rStar (n + 1) ∧ 0 < r n ∧ 0 < r (n + 1) ∧
        0 < quadraticGPAVPair.F (rStar n) ∧ 0 < quadraticGPAVPair.F (rStar (n + 1)) ∧
        quadraticGPAVPair.F (rStar (n + 1)) ≤ quadraticGPAVPair.F (rStar n)) := by
  obtain ⟨Xh, Qh, β, hFX, hFQ, _, _, _, hBB, u₀, hu₀_ne, _⟩ := witness_exists_lbb_pair
  have : FiniteDimensional ℝ Xh := hFX
  have : FiniteDimensional ℝ Qh := hFQ
  let r₀ : ℝ := quadraticGPAVPair.G (shiftedEnergy unitBall2 1 1 u₀.1 u₀.1)
  let st₀ : BDF2StepData (Xh := Xh) := ⟨u₀, u₀, u₀, u₀, r₀, r₀⟩
  let traj : ℕ → BDF2StepData (Xh := Xh) :=
    Nat.rec st₀ (fun _ st ↦ (buildBDF2Step Xh Qh hBB st).next)
  let u : ℕ → Xh := fun n ↦ match n with | 0 => (traj 0).uPrev | k + 1 => (traj k).uCurr
  let B : ℕ → Xh := fun n ↦ match n with | 0 => (traj 0).BPrev | k + 1 => (traj k).BCurr
  let uTilde : ℕ → Xh := fun n ↦ (buildBDF2Step Xh Qh hBB (traj n)).uTilde
  let BTilde : ℕ → Xh := fun n ↦ (buildBDF2Step Xh Qh hBB (traj n)).BTilde
  let uBarNext : ℕ → Xh := fun n ↦ (buildBDF2Step Xh Qh hBB (traj n)).uBarNext
  let BBarNext : ℕ → Xh := fun n ↦ (buildBDF2Step Xh Qh hBB (traj n)).BBarNext
  let uBarHalfNext : ℕ → Xh := fun n ↦ (buildBDF2Step Xh Qh hBB (traj n)).uBarHalfNext
  let BBarHalfNext : ℕ → Xh := fun n ↦ (buildBDF2Step Xh Qh hBB (traj n)).BBarHalfNext
  let p : ℕ → Qh := fun n ↦ (buildBDF2Step Xh Qh hBB (traj n)).pNext
  let lam : ℕ → Qh := fun n ↦ (buildBDF2Step Xh Qh hBB (traj n)).lamNext
  let rStar : ℕ → ℝ := fun n ↦ (traj n).rStar
  let r : ℕ → ℝ := fun n ↦ (traj n).r
  let xi : ℕ → ℝ := fun n ↦ (buildBDF2Step Xh Qh hBB (traj n)).xi
  have hu_prev : ∀ n : ℕ, u n = (traj n).uPrev := fun n ↦ by cases n <;> rfl
  have hB_prev : ∀ n : ℕ, B n = (traj n).BPrev := fun n ↦ by cases n <;> rfl
  have hr₀_pos : 0 < rStar 0 :=
    quadraticGPAVPair.G_pos (shiftedEnergy_pos unitBall2 zero_le_one zero_lt_one u₀.1 u₀.1)
  have hxi_eq : ∀ n : ℕ, xi n = effBDF2ScalarXi unitBall2 quadraticGPAVPair 1 1 (1 / 2) 1 1 0 0 0
      (u (n + 1)).1 (uBarNext n).1 (B (n + 1)).1 (BBarNext n).1 (rStar n) := fun _ ↦ rfl
  have hrStarStep : ∀ n : ℕ, rStar (n + 1) =
      effBDF2UpdateRStar unitBall2 quadraticGPAVPair 1 1 (1 / 2) 1 1 0 0 0
        (u (n + 1)).1 (uBarNext n).1 (B (n + 1)).1 (BBarNext n).1 (rStar n) := fun _ ↦ rfl
  have hrStep : ∀ n : ℕ, r (n + 1) =
      effBDF2UpdateR unitBall2 quadraticGPAVPair 1 1 (1 / 2) 1 1 0 0 0
        (u (n + 1)).1 (uBarNext n).1 (B (n + 1)).1 (BBarNext n).1 (rStar n) (r n) := fun _ ↦ rfl
  have hpos := theorem_4_2_posInBDF2_init hxi_eq hrStarStep hrStep (by norm_num : (0 : ℝ) ≤ 1 / 2)
    zero_le_one zero_lt_one zero_le_one zero_le_one hr₀_pos
    (rfl : r 0 = quadraticGPAVPair.G (shiftedEnergy unitBall2 1 1 (u 1).1 (B 1).1))
  have hstep : ∀ n : ℕ, IsAlgoBDFDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
      Xh Qh quadraticGPAVPair 1 1 (1 / 2) 0 0 1 2 (-1) 2 (-1) 1 1 0 0 0
      (u n) (u (n + 1)) (u (n + 2)) (B n) (B (n + 1)) (B (n + 2))
      (uTilde n) (BTilde n) (uBarNext n) (BBarNext n) (uBarHalfNext n) (BBarHalfNext n)
      (p n) (lam n) (rStar n) (rStar (n + 1)) (xi n) := fun n ↦ by
    rw [hu_prev n, hB_prev n]
    exact buildBDF2Step_isStep Xh Qh hBB (traj n) (hpos n).2.1
  have hstab := theorem_3_2_stability_BDF2 hstep (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one
    zero_lt_one zero_le_one zero_le_one hr₀_pos
  refine ⟨Xh, Qh, 1, 1, 1 / 2, 1, 2, -1, 2, -1, 1, 1, u, B, uTilde, BTilde,
    uBarNext, BBarNext, uBarHalfNext, BBarHalfNext, p, lam, rStar, r, xi,
    zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, hu₀_ne, hu₀_ne, hu₀_ne, hu₀_ne, hstep, fun n ↦ ?_⟩
  exact ⟨(hpos n).1, (hpos n).2.1, (hpos n).2.2.1, (hpos n).2.2.2.1, (hpos n).2.2.2.2.1,
    (hpos n).2.2.2.2.2.1, (hpos n).2.2.2.2.2.2, (hstab n).2.2.2.1⟩

private lemma witness_primitive_uNext_ne_zero
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    {u₀ uNext : Xh} {pNext : Qh} (hu₀_ne : u₀ ≠ 0)
    (hu₀_div : u₀ ∈ discretelyDivFreeSubmodule Xh Qh) {val₀ : L2Vec unitBall2}
    (hval₀ : val₀ = sobolevH10VecValueL u₀.1)
    (hEq : ∀ vh : Xh,
      (((1 : ℝ) • galerkinL2BilinL unitBall2 Xh + (2 : ℝ) • galerkinGradBilinL unitBall2 Xh)
          uNext) vh +
        galerkinDivPressureBilin unitBall2 Xh Qh vh ((1 : ℝ) • pNext) =
      ((innerSL ℝ val₀).comp (sobolevH10VecValueL.comp Xh.subtypeL) +
        galerkinL2BilinL unitBall2 Xh u₀ + galerkinGradBilinL unitBall2 Xh u₀) vh) :
    uNext ≠ 0 := by
  intro h0
  have htest := hEq u₀
  have ha0 : (((1 : ℝ) • galerkinL2BilinL unitBall2 Xh +
      (2 : ℝ) • galerkinGradBilinL unitBall2 Xh) uNext) u₀ = 0 := by
    rw [h0]
    simp only [add_apply, smul_apply, smul_eq_mul,
      galerkinL2BilinL_apply, galerkinGradBilinL_apply, LinearMap.map_zero,
      LinearMap.zero_apply, mul_zero, add_zero]
  have hdiv0 : galerkinDivPressureBilin unitBall2 Xh Qh u₀ ((1 : ℝ) • pNext) = 0 := by
    rw [galerkinDivPressureBilin_apply]
    exact divPressureBilin_eq_zero_of_mem_discretelyDivFree hu₀_div ((1 : ℝ) • pNext)
  have h2 : (0 : ℝ) + 0 =
      ((innerSL ℝ val₀).comp (sobolevH10VecValueL.comp Xh.subtypeL) +
        galerkinL2BilinL unitBall2 Xh u₀ + galerkinGradBilinL unitBall2 Xh u₀) u₀ := by
    linear_combination htest - ha0 - hdiv0
  have hℓu : ((innerSL ℝ val₀).comp (sobolevH10VecValueL.comp Xh.subtypeL) +
        galerkinL2BilinL unitBall2 Xh u₀ + galerkinGradBilinL unitBall2 Xh u₀) u₀ =
      ‖val₀‖ ^ 2 + ‖sobolevH10VecValueL u₀.1‖ ^ 2 +
        formNorm (velocityGradForm unitBall2) u₀.1 ^ 2 := by
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      galerkinL2BilinL_apply, galerkinGradBilinL_apply, galerkinL2Form_apply,
      galerkinGradForm_apply, velocityL2Form_apply, velocityGradForm_apply,
      hval₀, real_inner_self_eq_norm_sq, formNorm_velocityGradForm_eq]
  have hval₀_ne : val₀ ≠ 0 := fun hz ↦ hu₀_ne (Subtype.ext (sobolevH10VecValueL_injective
    ((hval₀.symm.trans hz).trans (sobolevH10VecValueL.map_zero).symm)))
  have hpos1 : 0 < ‖val₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hval₀_ne)
  have hnn2 : 0 ≤ ‖sobolevH10VecValueL u₀.1‖ ^ 2 := sq_nonneg _
  have hnn3 : 0 ≤ formNorm (velocityGradForm unitBall2) u₀.1 ^ 2 := sq_nonneg _
  rw [hℓu] at h2
  linarith only [h2, hpos1, hnn2, hnn3]

private lemma witness_primitive_eqs
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    {u₀ uNext : Xh} {pNext : Qh} (val₀ : L2Vec unitBall2)
    (hEq : ∀ vh : Xh,
      (((1 : ℝ) • galerkinL2BilinL unitBall2 Xh + (2 : ℝ) • galerkinGradBilinL unitBall2 Xh)
          uNext) vh +
        galerkinDivPressureBilin unitBall2 Xh Qh vh ((1 : ℝ) • pNext) =
      ((innerSL ℝ val₀).comp (sobolevH10VecValueL.comp Xh.subtypeL) +
        galerkinL2BilinL unitBall2 Xh u₀ + galerkinGradBilinL unitBall2 Xh u₀) vh) :
    (∀ vh : Xh,
      (1 / 1 : ℝ) * galerkinL2Form Xh uNext vh + 1 * galerkinGradForm Xh uNext vh +
          1 * 1 * galerkinGradForm Xh uNext vh +
          galerkinTemamForm isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
            Xh u₀ uNext vh -
          1 * galerkinTemamForm isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
            Xh u₀ uNext vh +
          divPressureBilin unitBall2 vh.1 pNext.1 =
        (1 / 1 : ℝ) * galerkinL2Form Xh u₀ vh + 1 * 1 * galerkinGradForm Xh u₀ vh +
          ⟪val₀, sobolevH10VecValueL vh.1⟫_ℝ) ∧
    (∀ χh : Xh,
      (1 / 1 : ℝ) * galerkinL2Form Xh uNext χh + 1 * galerkinGradForm Xh uNext χh +
          1 * 1 * galerkinGradForm Xh uNext χh +
          galerkinTemamForm isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
            Xh u₀ uNext χh -
          galerkinTemamForm isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
            Xh u₀ uNext χh +
          divPressureBilin unitBall2 χh.1 pNext.1 =
        (1 / 1 : ℝ) * galerkinL2Form Xh u₀ χh + 1 * 1 * galerkinGradForm Xh u₀ χh +
          ⟪val₀, sobolevH10VecValueL χh.1⟫_ℝ) := by
  have hprim_eq : ∀ vh : Xh,
      (1 / 1 : ℝ) * galerkinL2Form Xh uNext vh + 1 * galerkinGradForm Xh uNext vh +
          1 * 1 * galerkinGradForm Xh uNext vh +
          galerkinTemamForm isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
            Xh u₀ uNext vh -
          1 * galerkinTemamForm isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
            Xh u₀ uNext vh +
          divPressureBilin unitBall2 vh.1 pNext.1 =
        (1 / 1 : ℝ) * galerkinL2Form Xh u₀ vh + 1 * 1 * galerkinGradForm Xh u₀ vh +
          ⟪val₀, sobolevH10VecValueL vh.1⟫_ℝ := fun vh ↦ by
    have h1 := hEq vh
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, galerkinL2BilinL_apply, galerkinGradBilinL_apply,
      galerkinDivPressureBilin_apply, one_smul, smul_eq_mul] at h1
    linear_combination h1
  refine ⟨hprim_eq, fun χh ↦ ?_⟩
  have h := hprim_eq χh
  rwa [one_mul (galerkinTemamForm isBounded_unitBall2 _ _ Xh u₀ uNext χh)] at h

private lemma witness_primitive_step_core
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    [CompleteSpace Xh] [CompleteSpace Qh] {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β)
    (u₀ : Xh) (hu₀_ne : u₀ ≠ 0) (hu₀_div : u₀ ∈ discretelyDivFreeSubmodule Xh Qh) :
    ∃ (s dt α αM h ν γ : ℝ) (fNext gCurlNext : L2Vec unitBall2)
      (uCurr uNext BCurr BNext : Xh) (pNext lamNext : Qh),
      0 < s ∧ 0 < dt ∧ 0 < α ∧ 0 < αM ∧ 0 < h ∧ 0 < ν ∧ 0 < γ ∧
      uCurr ≠ 0 ∧ uNext ≠ 0 ∧ BCurr ≠ 0 ∧ BNext ≠ 0 ∧
      IsPrimitiveStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
        Xh Qh s dt α αM h ν γ fNext gCurlNext uCurr uNext BCurr BNext pNext lamNext := by
  obtain ⟨val₀, hval₀⟩ : ∃ val₀ : L2Vec unitBall2, val₀ = sobolevH10VecValueL u₀.1 :=
    ⟨sobolevH10VecValueL u₀.1, rfl⟩
  obtain ⟨up, ⟨hEq, huNextDiv⟩, _⟩ :=
    existsUnique_galerkinSaddleSingle isBounded_unitBall2 Xh Qh
      (isCoercive_galerkinL2Grad unitBall2 Xh zero_lt_one zero_lt_two) hBB one_ne_zero
      ((innerSL ℝ val₀).comp (sobolevH10VecValueL.comp Xh.subtypeL) +
        galerkinL2BilinL unitBall2 Xh u₀ + galerkinGradBilinL unitBall2 Xh u₀)
  rcases up with ⟨uNext, pNext⟩
  dsimp only at hEq huNextDiv
  have huNext_ne : uNext ≠ 0 :=
    witness_primitive_uNext_ne_zero Xh Qh hu₀_ne hu₀_div hval₀ hEq
  obtain ⟨hprim_eq, hprim_eq2⟩ := witness_primitive_eqs Xh Qh val₀ hEq
  refine ⟨1, 1, 1, 1, 1, 1, 1, val₀, val₀, u₀, uNext, u₀, uNext, pNext, pNext,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    hu₀_ne, huNext_ne, hu₀_ne, huNext_ne, ?_⟩
  rw [isPrimitiveStep_iff]
  exact ⟨hprim_eq, huNextDiv, hprim_eq2, huNextDiv⟩

/-- Non-degenerate witness for the traditional semi-implicit comparison scheme `IsPrimitiveStep`
(`Section 5.3`, `primitive`) solved via `existsUnique_galerkinSaddleSingle` with
all parameters positive and both current and next velocity/magnetic fields nonzero. -/
theorem witness_primitive_step :
    ∃ (Xh : Submodule ℝ (SobolevH10Vec unitBall2))
      (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
      (s dt α αM h ν γ : ℝ) (fNext gCurlNext : L2Vec unitBall2)
      (uCurr uNext BCurr BNext : Xh) (pNext lamNext : Qh),
      0 < s ∧ 0 < dt ∧ 0 < α ∧ 0 < αM ∧ 0 < h ∧ 0 < ν ∧ 0 < γ ∧
      uCurr ≠ 0 ∧ uNext ≠ 0 ∧ BCurr ≠ 0 ∧ BNext ≠ 0 ∧
      IsPrimitiveStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
        Xh Qh s dt α αM h ν γ fNext gCurlNext uCurr uNext BCurr BNext pNext lamNext := by
  obtain ⟨Xh, Qh, β, hFX, hFQ, _, _, _, hBB, u₀, hu₀_ne, hu₀_div⟩ := witness_exists_lbb_pair
  have : FiniteDimensional ℝ Xh := hFX
  have : FiniteDimensional ℝ Qh := hFQ
  have : CompleteSpace Xh := FiniteDimensional.completeSpace ℝ Xh
  have : CompleteSpace Qh := FiniteDimensional.completeSpace ℝ Qh
  exact ⟨Xh, Qh, witness_primitive_step_core Xh Qh hBB u₀ hu₀_ne hu₀_div⟩

end DiscreteTrajectories

end Papers.arxiv_2209_02853

end
