module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, Ignacio Muga,
   "A Deep Fourier Residual Method for solving PDEs using Neural Networks", arXiv:2210.14129v1,
   https://arxiv.org/abs/2210.14129v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14129.Defs
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Order.Northcott.Enumeration
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Laplacian Eigenbasis for the Deep Fourier Residual Method

This module formalizes Section 3.2 (`tableBases`, interval rescaling, and tensor-product bases),
Section 3.3.2 (tensor-product eigenvalues and eigenfunctions), and Appendix A (`appLaplacian`) of
Jamie M. Taylor, David Pardo, and Ignacio Muga, *A Deep Fourier Residual Method for solving PDEs
using Neural Networks* (`arXiv:2210.14129v1`). All results are proved under standard Lean axioms.

## Contents

* **Appendix A (`appLaplacian`) & Section 3.2**: Abstract Hilbert-space variational spectral
  theorem (`exists_laplacian_eigenbasis`) for `T = (1 - Δ)⁻¹`, and concrete instantiations on
  mixed-boundary Sobolev subspaces `H¹₀(Ω) ⊆ V ⊆ H¹(Ω)` over bounded Lipschitz domains
  (`exists_sobolev_laplacian_eigenbasis_mixed`) and on `H¹₀(Ω)` over bounded nonempty open
  domains (`exists_sobolev_laplacian_eigenbasis_dirichlet`).
* **Section 3.2, Table 1 (`tableBases`)**: Boundary conditions, strong ODE identity, `L²(0, π)`
  orthonormality, `H¹(0, π)` orthogonality, and refutation of the literal Table 1 `Γ_D = ∅`,
  `k = 1` formula (`table1_neumann_literal_norm_sq`, `table1_neumann_literal_not_unit_norm`).
* **Section 3.2, Interval Rescaling**: Strong ODE identity on `(a, b)`, refutation of unit `L²`
  norm for the unnormalized rescaling formula when `b - a ≠ π`, and `L²(a, b)` orthonormality
  of the normalized rescaled eigenbasis.
* **Section 3.2 & 3.3.2, Tensor-Product Basis**: Eigenvalue lower bound, `d`-dimensional strong
  PDE identity `(1 - Δ) φ_k = λ_k φ_k`, `L²((0, π)^d)`-orthonormality, and
  `H¹((0, π)^d)`-orthogonality.
-/

public section

namespace Papers.arxiv_2210_14129

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Appendix A & Section 3.2: Abstract variational Laplacian eigenbasis -/

section AbstractSpectral

private theorem innerCoercive (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsCoercive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) :=
  ⟨1, zero_lt_one, fun v => by
    change 1 * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_sq, sq]⟩

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `V`-valued Lax–Milgram solution operator `f ↦ u_f` solving
`⟪u_f, v⟫_V = ⟪f, J v⟫_H` for all `v : V` (Appendix A, eq. (27)). -/
noncomputable def laplacianInvMap (J : V →L[ℝ] H) : H →L[ℝ] V :=
  (innerCoercive V).formSolutionMap J

/-- The `H`-valued inverse shifted Laplacian `T = J ∘ laplacianInvMap J : H →L[ℝ] H`
(Appendix A, `appLaplacian`). -/
noncomputable def laplacianInvOp (J : V →L[ℝ] H) : H →L[ℝ] H :=
  (innerCoercive V).formSolutionOperator J

/-- Evaluation of `laplacianInvOp` via `J` and `laplacianInvMap`. -/
@[simp]
theorem laplacianInvOp_apply (J : V →L[ℝ] H) (f : H) :
    laplacianInvOp J f = J (laplacianInvMap J f) :=
  (innerCoercive V).formSolutionOperator_apply J f

/-- Weak-form characterization `⟪T f, v⟫_V = ⟪f, J v⟫_H` (Appendix A, eq. (27)). -/
theorem inner_laplacianInvMap_eq (J : V →L[ℝ] H) (f : H) (v : V) :
    ⟪laplacianInvMap J f, v⟫_ℝ = ⟪f, J v⟫_ℝ :=
  (innerCoercive V).apply_formSolutionMap J f v

/-- Energy identity `⟪T f₁, f₂⟫_H = ⟪u_{f₁}, u_{f₂}⟫_V` (Appendix A, eq. (28)). -/
theorem inner_laplacianInvOp_eq (J : V →L[ℝ] H) (f₁ f₂ : H) :
    ⟪laplacianInvOp J f₁, f₂⟫_ℝ = ⟪laplacianInvMap J f₁, laplacianInvMap J f₂⟫_ℝ := by
  rw [laplacianInvOp_apply, real_inner_comm, ← inner_laplacianInvMap_eq, real_inner_comm]

/-- Symmetry `⟪T f₁, f₂⟫_H = ⟪f₁, T f₂⟫_H` (Appendix A, eq. (28)). -/
theorem inner_laplacianInvOp_comm (J : V →L[ℝ] H) (f₁ f₂ : H) :
    ⟪laplacianInvOp J f₁, f₂⟫_ℝ = ⟪f₁, laplacianInvOp J f₂⟫_ℝ := by
  rw [inner_laplacianInvOp_eq, real_inner_comm, ← inner_laplacianInvOp_eq, real_inner_comm]

/-- Lax–Milgram stability bound `‖u_f‖_V ≤ ‖f‖_H` when `J` is contractive (Appendix A). -/
theorem norm_laplacianInvMap_le (J : V →L[ℝ] H) (hJle : ∀ v, ‖J v‖ ≤ ‖v‖) (f : H) :
    ‖laplacianInvMap J f‖ ≤ ‖f‖ := by
  set u := laplacianInvMap J f
  by_cases hu : u = 0
  · simp [hu]
  · have hsq : ‖u‖ * ‖u‖ ≤ ‖f‖ * ‖u‖ := calc
      ‖u‖ * ‖u‖ = ⟪u, u⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
      _ = ⟪f, J u⟫_ℝ := inner_laplacianInvMap_eq J f u
      _ ≤ ‖f‖ * ‖J u‖ := real_inner_le_norm f (J u)
      _ ≤ ‖f‖ * ‖u‖ := mul_le_mul_of_nonneg_left (hJle u) (norm_nonneg f)
    exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hu)

/-- Compactness of `laplacianInvOp J` from compactness of `J` (Appendix A). -/
theorem isCompactOperator_laplacianInvOp {J : V →L[ℝ] H} (hJ : IsCompactOperator J) :
    IsCompactOperator (laplacianInvOp J) :=
  (innerCoercive V).isCompactOperator_formSolutionOperator hJ

/-- Symmetry of `laplacianInvOp J` as a linear map on `H` (Appendix A). -/
theorem isSymmetric_laplacianInvOp (J : V →L[ℝ] H) :
    LinearMap.IsSymmetric (laplacianInvOp J : H →ₗ[ℝ] H) :=
  (innerCoercive V).isSymmetric_formSolutionOperator J fun u v => real_inner_comm v u

/-- **Abstract Laplacian eigenbasis theorem** (Section 3.2 & Appendix A): for a compact,
dense-range, contractive, injective embedding `J : V →L[ℝ] H` into an infinite-dimensional real
Hilbert space `H`, there exist eigenfunctions `φ : ℕ → V`, eigenvalues `lam : ℕ → ℝ` with
`1 ≤ lam k`, `Monotone lam`, `lam k → ∞`, and an orthonormal basis `bH` of `H` with
`bH k = J (φ k)` such that `(lam k)⁻¹ ⟪φ k, v⟫_V = ⟪J (φ k), J v⟫_H`, `(φ k)` is `V`-orthogonal
with `‖φ k‖² = lam k`, and the closed linear span of `(φ k)` is all of `V`. -/
theorem exists_laplacian_eigenbasis [CompleteSpace H] {J : V →L[ℝ] H}
    (hJ : IsCompactOperator J) (hJdense : DenseRange J)
    (hJle : ∀ v, ‖J v‖ ≤ ‖v‖) (hJinj : Function.Injective J)
    (hInf : ¬ FiniteDimensional ℝ H) :
    ∃ (φ : ℕ → V) (lam : ℕ → ℝ) (bH : HilbertBasis ℕ ℝ H),
      (∀ k, bH k = J (φ k)) ∧
      (∀ k, 1 ≤ lam k) ∧
      Monotone lam ∧
      Tendsto lam atTop atTop ∧
      (∀ k (v : V), (lam k)⁻¹ * ⟪φ k, v⟫_ℝ = ⟪J (φ k), J v⟫_ℝ) ∧
      (Pairwise fun j k => ⟪φ j, φ k⟫_ℝ = 0) ∧
      (∀ k, ‖φ k‖ ^ 2 = lam k) ∧
      (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤ := by
  obtain ⟨s, b, kappa, u, hb, hpos, hune, hJu, heq, hsum⟩ :=
    (innerCoercive V).exists_hilbertBasis_forall_apply_eq_smul_inner hJ hJdense
      (fun u v => real_inner_comm v u)
  have hS (g : s) : laplacianInvOp J (b g) = (kappa g)⁻¹ • b g := by
    classical
    refine (hsum (b g)).unique ?_
    convert hasSum_single (f := fun g' => (kappa g')⁻¹ • b.repr (b g) g' • b g') g
      (fun g' hg' => by simp [b.repr_self, hg']) using 1
    simp [b.repr_self]
  have hfin (R : ℝ) : {g : s | kappa g ≤ R}.Finite := by
    rcases le_or_gt R 0 with hR | hR
    · exact finite_empty.subset fun g hg => absurd ((hpos g).trans_le hg) hR.not_gt
    · refine (b.orthonormal.finite_setOf_le_norm_apply
        (isCompactOperator_laplacianInvOp hJ) (inv_pos.2 hR)).subset fun g (hg : kappa g ≤ R) => ?_
      rw [mem_ofPred_eq, hS, norm_smul, b.orthonormal.1 g, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (hpos g))]
      exact inv_anti₀ (hpos g) hg
  have : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hs
    have := Fintype.ofFinite s
    exact hInf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le kappa hfin
  let bH : HilbertBasis ℕ ℝ H :=
    HilbertBasis.mk (b.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, b.dense_span])
  have hbH (k : ℕ) : bH k = J (u (e k)) := by
    simp only [bH, HilbertBasis.coe_mk, Function.comp_apply, hb, hJu]
  have heq' (k : ℕ) (v : V) : ⟪u (e k), v⟫_ℝ = kappa (e k) * ⟪J (u (e k)), J v⟫_ℝ := heq (e k) v
  have hge1 (k : ℕ) : 1 ≤ kappa (e k) :=
    (innerCoercive V).le_of_forall_apply_eq_smul_inner
      (fun w => by change 1 * ‖w‖ ^ 2 ≤ ⟪w, w⟫_ℝ; rw [one_mul, real_inner_self_eq_norm_sq])
      hJle (hune (e k)) (heq (e k))
  have hinv (k : ℕ) (v : V) : (kappa (e k))⁻¹ * ⟪u (e k), v⟫_ℝ = ⟪J (u (e k)), J v⟫_ℝ := by
    rw [heq', ← mul_assoc, inv_mul_cancel₀ (hpos (e k)).ne', one_mul]
  have horth : Pairwise fun j k => ⟪u (e j), u (e k)⟫_ℝ = 0 := fun j k hjk => by
    dsimp only; rw [heq', ← hbH j, ← hbH k, bH.orthonormal.2 hjk, mul_zero]
  have hnorm (k : ℕ) : ‖u (e k)‖ ^ 2 = kappa (e k) := by
    rw [← real_inner_self_eq_norm_sq, heq', ← hbH k, real_inner_self_eq_norm_sq,
      bH.orthonormal.1 k, one_pow, mul_one]
  have hspan : (Submodule.span ℝ (Set.range (u ∘ e))).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    have hJv0 : J v = 0 := by
      apply bH.repr.map_eq_zero_iff.mp
      ext k
      rw [HilbertBasis.repr_apply_apply, hbH, ← hinv k v]
      have h0 : ⟪u (e k), v⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.subset_span ⟨k, rfl⟩)
      simp [h0]
    exact hJinj (hJv0.trans (map_zero J).symm)
  exact ⟨u ∘ e, kappa ∘ e, bH, hbH, hge1, he,
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin e.injective, hinv, horth, hnorm, hspan⟩

private theorem exists_closedSubmodule_laplacian_eigenbasis [CompleteSpace H]
    {JW : V →L[ℝ] H} (hJW : IsCompactOperator JW)
    (hJWle : ∀ w, ‖JW w‖ ≤ ‖w‖) (hJWinj : Function.Injective JW)
    (U : ClosedSubmodule ℝ V) (hUdense : Dense (JW '' (U : Set V)))
    (hInf : ¬ FiniteDimensional ℝ H) :
    ∃ (φ : ℕ → V) (lam : ℕ → ℝ) (bH : HilbertBasis ℕ ℝ H),
      (∀ k, φ k ∈ U) ∧
      (∀ k, bH k = JW (φ k)) ∧
      (∀ k, 1 ≤ lam k) ∧
      Monotone lam ∧
      Tendsto lam atTop atTop ∧
      (∀ k, ∀ v ∈ U, (lam k)⁻¹ * ⟪φ k, v⟫_ℝ = ⟪JW (φ k), JW v⟫_ℝ) ∧
      (Pairwise fun j k => ⟪φ j, φ k⟫_ℝ = 0) ∧
      (∀ k, ‖φ k‖ ^ 2 = lam k) ∧
      (Submodule.span ℝ (Set.range φ)).topologicalClosure = U.toSubmodule := by
  have : CompleteSpace U.toSubmodule := U.isClosed.completeSpace_coe
  let J : U.toSubmodule →L[ℝ] H := JW.comp U.toSubmodule.subtypeL
  have hJdense : DenseRange J := by
    have hrange : Set.range J = JW '' (U : Set V) := by
      ext y; constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    rw [DenseRange, hrange]; exact hUdense
  obtain ⟨φ₀, lam, bH, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_laplacian_eigenbasis (hJW.comp_clm U.toSubmodule.subtypeL) hJdense
      (fun u => hJWle u.1) (fun u v huv => Subtype.ext (hJWinj huv)) hInf
  refine ⟨fun k => (φ₀ k : V), lam, bH, fun k => (φ₀ k).2, h1, h2, h3, h4,
    fun k v hv => h5 k ⟨v, hv⟩, h6, h7, le_antisymm ?_ ?_⟩
  · have hle : Submodule.span ℝ (Set.range fun k => (φ₀ k : V)) ≤ U.toSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact (φ₀ k).2)
    intro x hx
    have hcl : x ∈ closure (U : Set V) := closure_mono hle hx
    rwa [U.isClosed.closure_eq] at hcl
  · intro v hv
    have hmem : (⟨v, hv⟩ : U.toSubmodule) ∈ (Submodule.span ℝ (Set.range φ₀)).topologicalClosure :=
      h8.symm ▸ Submodule.mem_top
    have hsub : Subtype.val '' (Submodule.span ℝ (Set.range φ₀) : Set U.toSubmodule) ⊆
        (Submodule.span ℝ (Set.range fun k => (φ₀ k : V)) : Set V) := by
      rintro _ ⟨x, hx, rfl⟩
      induction hx using Submodule.span_induction with
      | mem y hy => rcases hy with ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => exact Submodule.smul_mem _ c ha
    exact closure_mono hsub
      (image_closure_subset_closure_image continuous_subtype_val ⟨_, hmem, rfl⟩)

end AbstractSpectral

/-! ### Concrete Sobolev instantiations on `H¹(Ω)` and `H¹₀(Ω)` -/

section ConcreteSobolev

open TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Mixed-boundary Sobolev Laplacian eigenbasis** (Section 3.2 & Appendix A): on any bounded
nonempty Lipschitz domain `Ω` and any closed subspace `V ≤ H¹(Ω)` containing `H¹₀(Ω)`
(modeling `{u ∈ H¹(Ω) : u|_{Γ_D} = 0}`), there exists an `L²(Ω)`-orthonormal and `H¹(Ω)`-orthogonal
eigenbasis of `1 - Δ` lying in `V` with dense span in `V`, eigenvalues `1 ≤ λ₀ ≤ λ₁ ≤ ⋯ → ∞`,
and `‖φ_k‖_{H¹}² = λ_k`. -/
theorem exists_sobolev_laplacian_eigenbasis_mixed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Omega : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hne : (Omega : Set (WithLp 2 (ℝ × E))).Nonempty)
    (V : ClosedSubmodule ℝ (W1p volume Omega 2))
    (hV : w1p0Submodule volume Omega 2 ≤ V) :
    ∃ (φ : ℕ → W1p volume Omega 2) (lam : ℕ → ℝ)
      (bH : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))),
      (∀ k, φ k ∈ V) ∧
      (∀ k, bH k = W1p.value (φ k)) ∧
      (∀ k, 1 ≤ lam k) ∧
      Monotone lam ∧
      Tendsto lam atTop atTop ∧
      (∀ k, ∀ v ∈ V, (lam k)⁻¹ * ⟪φ k, v⟫_ℝ = ⟪W1p.value (φ k), W1p.value v⟫_ℝ) ∧
      (Pairwise fun j k => ⟪φ j, φ k⟫_ℝ = 0) ∧
      (∀ k, ‖φ k‖ ^ 2 = lam k) ∧
      (Submodule.span ℝ (Set.range φ)).topologicalClosure = V.toSubmodule := by
  let JW : W1p volume Omega 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    W1p.valueL (mu := volume) (Omega := Omega) (p := 2)
  have hJWapply (w : W1p volume Omega 2) : JW w = W1p.value w := W1p.valueL_apply w
  have hVdense : Dense (JW '' (V : Set (W1p volume Omega 2))) :=
    (W1p0.denseRange_valueL_two (mu := volume) (Omega := Omega)).mono <| by
      rintro _ ⟨u, rfl⟩
      exact ⟨u.1, hV u.2, by rw [hJWapply, W1p0.valueL_apply]⟩
  have hcomp : IsCompactOperator JW :=
    W1p.isCompactOperator_valueL_of_isLipschitzDomainWith hΩ hb
  have hle : ∀ w : W1p volume Omega 2, ‖JW w‖ ≤ ‖w‖ := fun w => by
    rw [hJWapply]; exact W1p.norm_value_le w
  have hinj : Function.Injective JW := fun u v huv =>
    W1p.ext_value (by simpa only [hJWapply] using huv)
  have hinf : ¬ FiniteDimensional ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (WithLp 2 (ℝ × E))))) :=
    L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume Omega.isOpen hne
  obtain ⟨φ, lam, bH, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_closedSubmodule_laplacian_eigenbasis (V := W1p volume Omega 2)
      (H := Lp ℝ 2 (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
      hcomp hle hinj V hVdense hinf
  refine ⟨φ, lam, bH, h1, fun k => by rw [h2 k, hJWapply], h3, h4, h5,
    fun k v hv => by simpa only [hJWapply] using h6 k v hv, h7, h8, h9⟩

/-- **Dirichlet Sobolev Laplacian eigenbasis** (Section 3.2 & Appendix A): on any bounded nonempty
open set `Ω` in a nontrivial finite-dimensional real inner product space `E` equipped with an
additive Haar measure `mu`, `H¹₀(Ω)` admits an `L²(Ω)`-orthonormal and `H¹(Ω)`-orthogonal
eigenbasis of `1 - Δ` with eigenvalues `1 ≤ λ₀ ≤ λ₁ ≤ ⋯ → ∞` and `‖φ_k‖_{H¹}² = λ_k`. -/
theorem exists_sobolev_laplacian_eigenbasis_dirichlet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (hb : IsBounded (Omega : Set E)) (hne : (Omega : Set E).Nonempty) :
    ∃ (φ : ℕ → W1p0 mu Omega 2) (lam : ℕ → ℝ)
      (bH : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict (Omega : Set E)))),
      (∀ k, bH k = W1p.value (φ k : W1p mu Omega 2)) ∧
      (∀ k, 1 ≤ lam k) ∧
      Monotone lam ∧
      Tendsto lam atTop atTop ∧
      (∀ k (v : W1p0 mu Omega 2),
        (lam k)⁻¹ * ⟪(φ k : W1p mu Omega 2), (v : W1p mu Omega 2)⟫_ℝ =
          ⟪W1p.value (φ k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) ∧
      (Pairwise fun j k => ⟪(φ j : W1p mu Omega 2), (φ k : W1p mu Omega 2)⟫_ℝ = 0) ∧
      (∀ k, ‖φ k‖ ^ 2 = lam k) ∧
      (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤ := by
  let J : W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict (Omega : Set E)) :=
    W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)
  have hJapply (v : W1p0 mu Omega 2) : J v = W1p.value (v : W1p mu Omega 2) :=
    W1p0.valueL_apply v
  have hcomp : IsCompactOperator J := W1p0.isCompactOperator_valueL (by norm_num) hb
  have hdense : DenseRange J := W1p0.denseRange_valueL_two (mu := mu) (Omega := Omega)
  have hle : ∀ v : W1p0 mu Omega 2, ‖J v‖ ≤ ‖v‖ := fun v => by
    rw [hJapply]; exact W1p.norm_value_le (v : W1p mu Omega 2)
  have hinj : Function.Injective J := fun u v huv =>
    Subtype.ext (W1p.ext_value (by simpa only [hJapply] using huv))
  have hinf : ¬ FiniteDimensional ℝ (Lp ℝ 2 (mu.restrict (Omega : Set E))) :=
    L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) mu Omega.isOpen hne
  obtain ⟨φ, lam, bH, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_laplacian_eigenbasis (V := W1p0 mu Omega 2)
      (H := Lp ℝ 2 (mu.restrict (Omega : Set E)))
      hcomp hdense hle hinj hinf
  refine ⟨φ, lam, bH, fun k => by rw [h1, hJapply], h2, h3, h4, ?_, ?_, h7, h8⟩
  · intro k v
    have hk := h5 k v
    rw [hJapply, hJapply] at hk
    exact hk
  · intro j k hjk
    exact h6 hjk

end ConcreteSobolev

/-! ### Section 3.2, Table 1: 1D Laplacian eigenbasis on `(0, π)` -/

section OneDimensionalBasis

private noncomputable def basis1DAmp (bc : IntervalBC) (k : ℕ) : ℝ :=
  match bc with
  | .neumannNeumann => if k = 1 then Real.pi ^ (-(1 / 2 : ℝ)) else Real.sqrt (2 / Real.pi)
  | _ => Real.sqrt (2 / Real.pi)

private noncomputable def basis1DFreq (bc : IntervalBC) (k : ℕ) : ℝ :=
  match bc with
  | .dirichletDirichlet => (k : ℝ)
  | .dirichletNeumann => (k : ℝ) - 1 / 2
  | .neumannDirichlet => (k : ℝ) - 1 / 2
  | .neumannNeumann => (k : ℝ) - 1

private def basis1DIsCos : IntervalBC → Bool
  | .dirichletDirichlet | .dirichletNeumann => false
  | .neumannDirichlet | .neumannNeumann => true

private theorem eigenvalue1D_eq_one_add_freq_sq (bc : IntervalBC) (k : ℕ) :
    eigenvalue1D bc k = 1 + basis1DFreq bc k ^ 2 := by
  cases bc <;> simp [basis1DFreq]
  ring

private theorem basis1D_eq_trig (bc : IntervalBC) (k : ℕ) :
    basis1D bc k = fun x =>
      if basis1DIsCos bc then basis1DAmp bc k * Real.cos (basis1DFreq bc k * x)
      else basis1DAmp bc k * Real.sin (basis1DFreq bc k * x) := by
  ext x
  cases bc with
  | dirichletDirichlet => simp [basis1DAmp, basis1DFreq, basis1DIsCos]
  | dirichletNeumann => simp [basis1DAmp, basis1DFreq, basis1DIsCos]
  | neumannDirichlet => simp [basis1DAmp, basis1DFreq, basis1DIsCos]
  | neumannNeumann =>
    by_cases hk : k = 1
    · subst hk; simp [basis1DAmp, basis1DFreq, basis1DIsCos]
    · simp [basis1DAmp, basis1DFreq, basis1DIsCos, hk]

/-- All Table 1 eigenvalues satisfy `1 ≤ λ_k`. -/
theorem eigenvalue1D_ge_one (bc : IntervalBC) (k : ℕ) : 1 ≤ eigenvalue1D bc k := by
  rw [eigenvalue1D_eq_one_add_freq_sq]; linarith [sq_nonneg (basis1DFreq bc k)]

private theorem hasDerivAt_const_mul_sin (c ω x : ℝ) :
    HasDerivAt (fun t => c * Real.sin (ω * t)) ((c * ω) * Real.cos (ω * x)) x := by
  have h1 : HasDerivAt (fun t => ω * t) ω x := by simpa using (hasDerivAt_id x).const_mul ω
  simpa [mul_assoc, mul_left_comm, mul_comm] using (h1.sin).const_mul c

private theorem hasDerivAt_const_mul_cos (c ω x : ℝ) :
    HasDerivAt (fun t => c * Real.cos (ω * t)) ((-(c * ω)) * Real.sin (ω * x)) x := by
  have h1 : HasDerivAt (fun t => ω * t) ω x := by simpa using (hasDerivAt_id x).const_mul ω
  simpa [mul_assoc, mul_left_comm, mul_comm] using (h1.cos).const_mul c

private theorem deriv_basis1D_eq (bc : IntervalBC) (k : ℕ) :
    deriv (basis1D bc k) = fun x =>
      if basis1DIsCos bc then
        (-(basis1DAmp bc k * basis1DFreq bc k)) * Real.sin (basis1DFreq bc k * x)
      else
        (basis1DAmp bc k * basis1DFreq bc k) * Real.cos (basis1DFreq bc k * x) := by
  rw [basis1D_eq_trig]
  cases basis1DIsCos bc with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact funext fun x => (hasDerivAt_const_mul_sin _ _ x).deriv
  | true =>
    simp only [↓reduceIte]
    exact funext fun x => (hasDerivAt_const_mul_cos _ _ x).deriv

private theorem differentiable_basis1D (bc : IntervalBC) (k : ℕ) :
    Differentiable ℝ (basis1D bc k) := by
  rw [basis1D_eq_trig]
  cases basis1DIsCos bc with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun x => (hasDerivAt_const_mul_sin _ _ x).differentiableAt
  | true =>
    simp only [↓reduceIte]
    exact fun x => (hasDerivAt_const_mul_cos _ _ x).differentiableAt

private theorem differentiable_deriv_basis1D (bc : IntervalBC) (k : ℕ) :
    Differentiable ℝ (deriv (basis1D bc k)) := by
  rw [deriv_basis1D_eq]
  cases basis1DIsCos bc with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun x => (hasDerivAt_const_mul_cos _ _ x).differentiableAt
  | true =>
    simp only [↓reduceIte]
    exact fun x => (hasDerivAt_const_mul_sin _ _ x).differentiableAt

/-- Second derivative identity `φ_k''(x) = -(λ_k - 1) φ_k(x)` for all Table 1 modes. -/
theorem deriv_deriv_basis1D (bc : IntervalBC) (k : ℕ) (x : ℝ) :
    deriv (deriv (basis1D bc k)) x = -(eigenvalue1D bc k - 1) * basis1D bc k x := by
  rw [deriv_basis1D_eq, eigenvalue1D_eq_one_add_freq_sq, basis1D_eq_trig]
  cases basis1DIsCos bc with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(hasDerivAt_const_mul_cos _ _ x).deriv]; ring
  | true =>
    simp only [↓reduceIte]
    rw [(hasDerivAt_const_mul_sin _ _ x).deriv]; ring

/-- Strong ODE eigenfunction identity `(1 - d²/dx²) φ_k = λ_k φ_k` for Table 1 (Section 3.2). -/
theorem basis1D_ode (bc : IntervalBC) (k : ℕ) (x : ℝ) :
    basis1D bc k x - deriv (deriv (basis1D bc k)) x = eigenvalue1D bc k * basis1D bc k x := by
  rw [deriv_deriv_basis1D]; ring

/-- Homogeneous Dirichlet condition at `0` for `Γ_D = {0, π}`. -/
theorem basis1D_dd_zero (k : ℕ) : basis1D .dirichletDirichlet k 0 = 0 := by simp

/-- Homogeneous Dirichlet condition at `π` for `Γ_D = {0, π}`. -/
theorem basis1D_dd_pi (k : ℕ) : basis1D .dirichletDirichlet k Real.pi = 0 := by
  simp [Real.sin_nat_mul_pi]

/-- Homogeneous Dirichlet condition at `0` for `Γ_D = {0}`. -/
theorem basis1D_dn_zero (k : ℕ) : basis1D .dirichletNeumann k 0 = 0 := by simp

private theorem cos_half_int_mul_pi (k : ℕ) : Real.cos (((k : ℝ) - 1 / 2) * Real.pi) = 0 := by
  have h : ((k : ℝ) - 1 / 2) * Real.pi = (k : ℝ) * Real.pi - Real.pi / 2 := by ring
  rw [h, Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi]

/-- Homogeneous Neumann condition at `π` for `Γ_D = {0}`. -/
theorem deriv_basis1D_dn_pi (k : ℕ) : deriv (basis1D .dirichletNeumann k) Real.pi = 0 := by
  rw [deriv_basis1D_eq]
  simp only [basis1DIsCos, Bool.false_eq_true, ↓reduceIte, basis1DFreq, cos_half_int_mul_pi,
    mul_zero]

/-- Homogeneous Neumann condition at `0` for `Γ_D = {π}`. -/
theorem deriv_basis1D_nd_zero (k : ℕ) : deriv (basis1D .neumannDirichlet k) 0 = 0 := by
  rw [deriv_basis1D_eq]; simp [basis1DIsCos]

/-- Homogeneous Dirichlet condition at `π` for `Γ_D = {π}`. -/
theorem basis1D_nd_pi (k : ℕ) : basis1D .neumannDirichlet k Real.pi = 0 := by
  rw [basis1D_nd, cos_half_int_mul_pi, mul_zero]

/-- Homogeneous Neumann condition at `0` for `Γ_D = ∅`. -/
theorem deriv_basis1D_nn_zero (k : ℕ) : deriv (basis1D .neumannNeumann k) 0 = 0 := by
  rw [deriv_basis1D_eq]; simp [basis1DIsCos]

/-- Homogeneous Neumann condition at `π` for `Γ_D = ∅`. -/
theorem deriv_basis1D_nn_pi (k : ℕ) : deriv (basis1D .neumannNeumann k) Real.pi = 0 := by
  rw [deriv_basis1D_eq]
  simp only [basis1DIsCos, ↓reduceIte, basis1DFreq]
  have hsin : Real.sin (((k : ℝ) - 1) * Real.pi) = 0 := by
    have h : ((k : ℝ) - 1) * Real.pi = (((k : ℤ) - 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [h, Real.sin_int_mul_pi]
  rw [hsin, mul_zero]

private theorem boundary_term_zero (bc : IntervalBC) (j k : ℕ) :
    deriv (basis1D bc j) Real.pi * basis1D bc k Real.pi -
      deriv (basis1D bc j) 0 * basis1D bc k 0 = 0 := by
  cases bc with
  | dirichletDirichlet => rw [basis1D_dd_pi, basis1D_dd_zero]; ring
  | dirichletNeumann => rw [deriv_basis1D_dn_pi, basis1D_dn_zero]; ring
  | neumannDirichlet => rw [basis1D_nd_pi, deriv_basis1D_nd_zero]; ring
  | neumannNeumann => rw [deriv_basis1D_nn_pi, deriv_basis1D_nn_zero]; ring

private theorem integral_cos_int_mul (m : ℤ) :
    ∫ x in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * x) = if m = 0 then Real.pi else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => Real.sin ((m : ℝ) * t)) (Real.cos ((m : ℝ) * x) * (m : ℝ)) x :=
        by simpa using ((hasDerivAt_id x).const_mul (m : ℝ)).sin
      simpa [mul_div_cancel_right₀ _ hm'] using h1.div_const (m : ℝ)
    have hcont : Continuous fun x : ℝ => Real.cos ((m : ℝ) * x) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 Real.pi)]
    simp [Real.sin_int_mul_pi]

private theorem integral_sqrt_trig_mul {a b : ℝ} {d s : ℤ} {j k : ℕ} (isCos : Bool)
    (hd : a - b = (d : ℝ)) (hs : a + b = (s : ℝ)) (hs0 : s ≠ 0) (hiff : d = 0 ↔ j = k) :
    ∫ x in (0 : ℝ)..Real.pi,
      (if isCos then (Real.sqrt (2 / Real.pi) * Real.cos (a * x)) *
          (Real.sqrt (2 / Real.pi) * Real.cos (b * x))
       else (Real.sqrt (2 / Real.pi) * Real.sin (a * x)) *
          (Real.sqrt (2 / Real.pi) * Real.sin (b * x))) =
      if j = k then 1 else 0 := by
  have hc1 : Continuous fun x : ℝ => Real.cos ((d : ℝ) * x) := by fun_prop
  have hc2 : Continuous fun x : ℝ => Real.cos ((s : ℝ) * x) := by fun_prop
  have h1 : ∀ x, Real.cos ((d : ℝ) * x) = Real.cos (a * x - b * x) := fun x => by
    rw [← hd]; ring_nf
  have h2 : ∀ x, Real.cos ((s : ℝ) * x) = Real.cos (a * x + b * x) := fun x => by
    rw [← hs]; ring_nf
  have hnorm : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) * (Real.pi / 2) = 1 := by
    rw [Real.mul_self_sqrt (by positivity)]; field_simp [Real.pi_ne_zero]
  cases isCos with
  | false =>
    have hpt : ∀ x, (Real.sqrt (2 / Real.pi) * Real.sin (a * x)) *
        (Real.sqrt (2 / Real.pi) * Real.sin (b * x)) =
        (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
          ((Real.cos ((d : ℝ) * x) - Real.cos ((s : ℝ) * x)) / 2) := fun x => by
      rw [h1 x, h2 x, Real.cos_sub, Real.cos_add]; ring
    simp only [Bool.false_eq_true, ↓reduceIte, hpt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 Real.pi)
      (hc2.intervalIntegrable 0 Real.pi),
      integral_cos_int_mul d, integral_cos_int_mul s, ite_eq_right_iff.mpr fun h => absurd h hs0]
    simp only [hiff]; split_ifs
    · simpa [sub_zero] using hnorm
    · ring
  | true =>
    have hpt : ∀ x, (Real.sqrt (2 / Real.pi) * Real.cos (a * x)) *
        (Real.sqrt (2 / Real.pi) * Real.cos (b * x)) =
        (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
          ((Real.cos ((d : ℝ) * x) + Real.cos ((s : ℝ) * x)) / 2) := fun x => by
      rw [h1 x, h2 x, Real.cos_sub, Real.cos_add]; ring
    simp only [↓reduceIte, hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 Real.pi)
      (hc2.intervalIntegrable 0 Real.pi),
      integral_cos_int_mul d, integral_cos_int_mul s, ite_eq_right_iff.mpr fun h => absurd h hs0]
    simp only [hiff]; split_ifs
    · simpa [add_zero] using hnorm
    · ring

/-- `L²(0, π)`-orthonormality of all four Table 1 eigenbases for `j, k ≥ 1` (Section 3.2). -/
theorem basis1D_L2_orthonormal (bc : IntervalBC) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..Real.pi, basis1D bc j x * basis1D bc k x = if j = k then 1 else 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  cases bc with
  | dirichletDirichlet =>
    simpa only [basis1D_dd, Bool.false_eq_true, ↓reduceIte] using
      integral_sqrt_trig_mul (a := (j : ℝ)) (b := (k : ℝ))
        (d := (j : ℤ) - k) (s := (j : ℤ) + k) (j := j) (k := k) false
        (by push_cast; ring) (by push_cast; ring) (by omega) (by omega)
  | dirichletNeumann =>
    simpa only [basis1D_dn, Bool.false_eq_true, ↓reduceIte] using
      integral_sqrt_trig_mul (a := (j : ℝ) - 1 / 2) (b := (k : ℝ) - 1 / 2)
        (d := (j : ℤ) - k) (s := (j : ℤ) + k - 1) (j := j) (k := k) false
        (by push_cast; ring) (by push_cast; ring) (by omega) (by omega)
  | neumannDirichlet =>
    simpa only [basis1D_nd, ↓reduceIte] using
      integral_sqrt_trig_mul (a := (j : ℝ) - 1 / 2) (b := (k : ℝ) - 1 / 2)
        (d := (j : ℤ) - k) (s := (j : ℤ) + k - 1) (j := j) (k := k) true
        (by push_cast; ring) (by push_cast; ring) (by omega) (by omega)
  | neumannNeumann =>
    by_cases hj1 : j = 1 <;> by_cases hk1 : k = 1
    · subst hj1; subst hk1
      simp only [basis1D_nn_one, ↓reduceIte, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [← Real.rpow_add hpi]; norm_num
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hpi.ne']
    · subst hj1
      have hmul : ∀ x, basis1D .neumannNeumann 1 x * basis1D .neumannNeumann k x =
          (Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 / Real.pi)) *
            Real.cos ((((k : ℤ) - 1 : ℤ) : ℝ) * x) := fun x => by
        rw [basis1D_nn_one, basis1D_nn_of_ne_one hk1]; push_cast; ring
      simp_rw [hmul, intervalIntegral.integral_const_mul, integral_cos_int_mul ((k : ℤ) - 1)]
      simp [Ne.symm hk1, show (k : ℤ) - 1 ≠ 0 by omega]
    · subst hk1
      have hmul : ∀ x, basis1D .neumannNeumann j x * basis1D .neumannNeumann 1 x =
          (Real.sqrt (2 / Real.pi) * Real.pi ^ (-(1 / 2 : ℝ))) *
            Real.cos ((((j : ℤ) - 1 : ℤ) : ℝ) * x) := fun x => by
        rw [basis1D_nn_of_ne_one hj1, basis1D_nn_one]; push_cast; ring
      simp_rw [hmul, intervalIntegral.integral_const_mul, integral_cos_int_mul ((j : ℤ) - 1)]
      simp [hj1, show (j : ℤ) - 1 ≠ 0 by omega]
    · simpa only [basis1D_nn_of_ne_one hj1, basis1D_nn_of_ne_one hk1, ↓reduceIte] using
        integral_sqrt_trig_mul (a := (j : ℝ) - 1) (b := (k : ℝ) - 1)
          (d := (j : ℤ) - k) (s := (j : ℤ) + k - 2) (j := j) (k := k) true
          (by push_cast; ring) (by push_cast; ring) (by omega) (by omega)

/-- Derivative `L²(0, π)` pairing identity
`∫_0^π φ_j' φ_k' = if j = k then λ_k - 1 else 0` via integration by parts. -/
theorem deriv_basis1D_L2_orthogonal (bc : IntervalBC) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..Real.pi, deriv (basis1D bc j) x * deriv (basis1D bc k) x =
      if j = k then eigenvalue1D bc k - 1 else 0 := by
  have hcont2 : Continuous (deriv (deriv (basis1D bc j))) := by
    rw [funext (deriv_deriv_basis1D bc j)]
    exact continuous_const.mul (differentiable_basis1D bc j).continuous
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := deriv (basis1D bc j)) (v := basis1D bc k)
    (u' := deriv (deriv (basis1D bc j))) (v' := deriv (basis1D bc k))
    (a := 0) (b := Real.pi)
    (fun x _ => (differentiable_deriv_basis1D bc j x).hasDerivAt)
    (fun x _ => (differentiable_basis1D bc k x).hasDerivAt)
    (hcont2.intervalIntegrable 0 Real.pi)
    ((differentiable_deriv_basis1D bc k).continuous.intervalIntegrable 0 Real.pi)
  rw [hibp, boundary_term_zero bc j k, zero_sub]
  have hpt : ∀ x, deriv (deriv (basis1D bc j)) x * basis1D bc k x =
      -(eigenvalue1D bc j - 1) * (basis1D bc j x * basis1D bc k x) := fun x => by
    rw [deriv_deriv_basis1D bc j x]; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul, basis1D_L2_orthonormal bc hj hk]
  split_ifs with hjk
  · subst hjk; ring
  · ring

/-- `H¹(0, π)`-orthogonality and norm-squared identity
`∫_0^π (φ_j' φ_k' + φ_j φ_k) = if j = k then λ_k else 0` for all Table 1 bases (Section 3.2). -/
theorem basis1D_H1_orthogonal (bc : IntervalBC) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..Real.pi,
      (deriv (basis1D bc j) x * deriv (basis1D bc k) x + basis1D bc j x * basis1D bc k x) =
      if j = k then eigenvalue1D bc k else 0 := by
  have hc1 : Continuous fun x => deriv (basis1D bc j) x * deriv (basis1D bc k) x :=
    (differentiable_deriv_basis1D bc j).continuous.mul
      (differentiable_deriv_basis1D bc k).continuous
  have hc2 : Continuous fun x => basis1D bc j x * basis1D bc k x :=
    (differentiable_basis1D bc j).continuous.mul (differentiable_basis1D bc k).continuous
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 Real.pi)
      (hc2.intervalIntegrable 0 Real.pi),
    deriv_basis1D_L2_orthogonal bc hj hk, basis1D_L2_orthonormal bc hj hk]
  split_ifs <;> ring

/-- Exact squared `L²(0, π)` norm of the literal Table 1 row-4 formula for `Γ_D = ∅`, `k = 1`:
`√(2/π) cos(0) - π^{-1/2} = (√2 - 1) π^{-1/2}` has squared `L²(0, π)` norm `(√2 - 1)²`. -/
theorem table1_neumann_literal_norm_sq :
    ∫ x in (0 : ℝ)..Real.pi, (basis1DLiteralNeumann 1 x) ^ 2 = (Real.sqrt 2 - 1) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hconst : ∀ x : ℝ,
      basis1DLiteralNeumann 1 x = (Real.sqrt 2 - 1) * Real.pi ^ (-(1 / 2 : ℝ)) := fun x => by
    rw [basis1DLiteralNeumann_def]
    simp only [Nat.cast_one, sub_self, zero_mul, Real.cos_zero, mul_one, ↓reduceIte]
    rw [Real.sqrt_div zero_le_two, Real.rpow_neg hpi.le, div_eq_mul_inv,
      Real.sqrt_eq_rpow Real.pi]
    ring
  simp_rw [hconst, mul_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpow : (Real.pi ^ (-(1 / 2 : ℝ))) ^ 2 = Real.pi⁻¹ := by
    rw [sq, ← Real.rpow_add hpi]; norm_num; exact Real.rpow_neg_one Real.pi
  rw [hpow]; field_simp [hpi.ne']

/-- The literal Table 1 row-4 formula at `k = 1` does not have unit `L²(0, π)` norm. -/
theorem table1_neumann_literal_not_unit_norm :
    ∫ x in (0 : ℝ)..Real.pi, (basis1DLiteralNeumann 1 x) ^ 2 ≠ 1 := by
  rw [table1_neumann_literal_norm_sq]
  intro h
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h1 : Real.sqrt 2 = 1 := by nlinarith
  nlinarith

end OneDimensionalBasis

/-! ### Section 3.2: Interval rescaling to `(a, b)` -/

section IntervalRescaling

private theorem hasDerivAt_smul_comp_affine {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (s c a x : ℝ) :
    HasDerivAt (fun t => s * f (c * (t - a))) ((s * c) * deriv f (c * (x - a))) x := by
  have hlin : HasDerivAt (fun t => c * (t - a)) c x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul c
  have hcomp : HasDerivAt (fun t => f (c * (t - a))) (deriv f (c * (x - a)) * c) x :=
    (hf (c * (x - a))).hasDerivAt.comp x hlin
  simpa [mul_assoc, mul_left_comm, mul_comm] using hcomp.const_mul s

private theorem deriv_deriv_smul_comp_affine {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f)) (s c a x : ℝ) :
    deriv (deriv (fun t => s * f (c * (t - a)))) x =
      s * c ^ 2 * deriv (deriv f) (c * (x - a)) := by
  have h1 : deriv (fun t => s * f (c * (t - a))) =
      fun t => (s * c) * deriv f (c * (t - a)) :=
    funext fun t => (hasDerivAt_smul_comp_affine hf s c a t).deriv
  rw [h1, (hasDerivAt_smul_comp_affine hf' (s * c) c a x).deriv]; ring

/-- Strong ODE eigenfunction identity on `(a, b)` for the unnormalized rescaled mode
`φ̃_k(x) = φ_k(π (x - a) / (b - a))` (Section 3.2, eqs. (16)–(17)). -/
theorem rescaledBasis1DLiteral_ode (bc : IntervalBC) {a b : ℝ} (k : ℕ) (x : ℝ) :
    rescaledBasis1DLiteral bc a b k x -
      deriv (deriv (rescaledBasis1DLiteral bc a b k)) x =
      rescaledEigenvalue1D bc a b k * rescaledBasis1DLiteral bc a b k x := by
  set c := Real.pi / (b - a)
  rw [show rescaledBasis1DLiteral bc a b k = fun t => 1 * basis1D bc k (c * (t - a)) from
      funext fun t => by simp only [rescaledBasis1DLiteral_apply, one_mul, c]; congr 1; ring,
    deriv_deriv_smul_comp_affine (differentiable_basis1D bc k)
      (differentiable_deriv_basis1D bc k) 1 c a x, deriv_deriv_basis1D bc k]
  simp only [rescaledEigenvalue1D_apply, c, div_pow]; ring

/-- Strong ODE eigenfunction identity on `(a, b)` for the `L²(a, b)`-orthonormal rescaled mode
`√(π / (b - a)) φ_k(π (x - a) / (b - a))`. -/
theorem rescaledBasis1D_ode (bc : IntervalBC) {a b : ℝ} (k : ℕ) (x : ℝ) :
    rescaledBasis1D bc a b k x - deriv (deriv (rescaledBasis1D bc a b k)) x =
      rescaledEigenvalue1D bc a b k * rescaledBasis1D bc a b k x := by
  set c := Real.pi / (b - a)
  set s := Real.sqrt (Real.pi / (b - a))
  rw [show rescaledBasis1D bc a b k = fun t => s * basis1D bc k (c * (t - a)) from
      funext fun t => by simp only [rescaledBasis1D_apply, c, s]; congr 2; ring,
    deriv_deriv_smul_comp_affine (differentiable_basis1D bc k)
      (differentiable_deriv_basis1D bc k) s c a x, deriv_deriv_basis1D bc k]
  simp only [rescaledEigenvalue1D_apply, c, div_pow]; ring

private theorem integral_rescaledBasis1DLiteral_mul (bc : IntervalBC) {a b : ℝ} (hab : a < b)
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ x in a..b, rescaledBasis1DLiteral bc a b j x * rescaledBasis1DLiteral bc a b k x =
      (b - a) / Real.pi * (if j = k then 1 else 0) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set c := Real.pi / (b - a)
  let g : ℝ → ℝ := fun y => basis1D bc j y * basis1D bc k y
  have hfn : ∀ x, rescaledBasis1DLiteral bc a b j x * rescaledBasis1DLiteral bc a b k x =
      g (c * x + (-c * a)) := fun x => by
    simp only [g, rescaledBasis1DLiteral_apply, c]; congr 1 <;> congr 1 <;> ring
  simp_rw [hfn]
  rw [intervalIntegral.integral_comp_mul_add g (div_ne_zero Real.pi_ne_zero hba.ne') (-c * a),
    show c * a + -c * a = 0 by ring,
    show c * b + -c * a = Real.pi by simp only [c]; field_simp [hba.ne']; ring,
    smul_eq_mul, inv_div]
  simp only [g, basis1D_L2_orthonormal bc hj hk]

/-- Exact squared `L²(a, b)` norm of the literal unnormalized rescaled basis function
`φ̃_k(x) = φ_k(π (x - a) / (b - a))` of Section 3.2, eq. (16): it equals `(b - a) / π`. -/
theorem rescaledBasis1DLiteral_L2_norm_sq (bc : IntervalBC) {a b : ℝ} (hab : a < b)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in a..b, (rescaledBasis1DLiteral bc a b k x) ^ 2 = (b - a) / Real.pi := by
  simp_rw [sq]; rw [integral_rescaledBasis1DLiteral_mul bc hab hk hk]; simp

/-- Whenever `b - a ≠ π`, the unnormalized rescaled basis function of Section 3.2, eq. (16) does
not have unit `L²(a, b)` norm. -/
theorem rescaledBasis1DLiteral_not_unit_norm (bc : IntervalBC) {a b : ℝ} (hab : a < b)
    (hne : b - a ≠ Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in a..b, (rescaledBasis1DLiteral bc a b k x) ^ 2 ≠ 1 := by
  rw [rescaledBasis1DLiteral_L2_norm_sq bc hab hk]
  exact fun h => hne ((div_eq_one_iff_eq Real.pi_ne_zero).mp h)

/-- `L²(a, b)`-orthonormality of the normalized rescaled eigenbasis `rescaledBasis1D`
(repairing the normalization factor in Section 3.2, eq. (16)). -/
theorem rescaledBasis1D_orthonormal (bc : IntervalBC) {a b : ℝ} (hab : a < b)
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ x in a..b, rescaledBasis1D bc a b j x * rescaledBasis1D bc a b k x =
      if j = k then 1 else 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsq : Real.sqrt (Real.pi / (b - a)) * Real.sqrt (Real.pi / (b - a)) =
      Real.pi / (b - a) := Real.mul_self_sqrt (by positivity)
  have hmul : ∀ x, rescaledBasis1D bc a b j x * rescaledBasis1D bc a b k x =
      (Real.pi / (b - a)) *
        (rescaledBasis1DLiteral bc a b j x * rescaledBasis1DLiteral bc a b k x) := fun x => by
    simp only [rescaledBasis1D_apply, rescaledBasis1DLiteral_apply]
    linear_combination (basis1D bc j (Real.pi * (x - a) / (b - a)) *
      basis1D bc k (Real.pi * (x - a) / (b - a))) * hsq
  simp_rw [hmul, intervalIntegral.integral_const_mul]
  rw [integral_rescaledBasis1DLiteral_mul bc hab hj hk, ← mul_assoc,
    show Real.pi / (b - a) * ((b - a) / Real.pi) = 1 by field_simp [hba.ne', Real.pi_ne_zero],
    one_mul]

end IntervalRescaling

/-! ### Section 3.2 & 3.3.2: Tensor-product basis on `(0, π)^d` -/

section TensorProductBasis

/-- Every tensor-product eigenvalue satisfies `1 ≤ λ_{k₁, ..., k_d}` (Section 3.3.2, Step 3). -/
theorem tensorEigenvalue_ge_one {d : ℕ} (bc : Fin d → IntervalBC) (k : Fin d → ℕ) :
    1 ≤ tensorEigenvalue bc k := by
  rw [tensorEigenvalue_apply]
  have hsum : (d : ℝ) ≤ ∑ i : Fin d, eigenvalue1D (bc i) (k i) := calc
    (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin d, eigenvalue1D (bc i) (k i) :=
        Finset.sum_le_sum fun i _ => eigenvalue1D_ge_one (bc i) (k i)
  linarith

private theorem tensorBasis_update_eq {d : ℕ} (bc : Fin d → IntervalBC) (k : Fin d → ℕ)
    (x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    tensorBasis bc k (Function.update x i s) =
      (∏ m ∈ Finset.univ.erase i, basis1D (bc m) (k m) (x m)) * basis1D (bc i) (k i) s := by
  rw [tensorBasis_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

private theorem deriv_tensorBasis_coord {d : ℕ} (bc : Fin d → IntervalBC) (k : Fin d → ℕ)
    (x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    deriv (fun s => tensorBasis bc k (Function.update x i s)) t =
      (∏ m ∈ Finset.univ.erase i, basis1D (bc m) (k m) (x m)) *
        deriv (basis1D (bc i) (k i)) t := by
  rw [show (fun s => tensorBasis bc k (Function.update x i s)) =
      fun s => (∏ m ∈ Finset.univ.erase i, basis1D (bc m) (k m) (x m)) *
        basis1D (bc i) (k i) s from funext (tensorBasis_update_eq bc k x i)]
  exact (((differentiable_basis1D (bc i) (k i) t).hasDerivAt).const_mul _).deriv

/-- Strong `d`-dimensional PDE eigenfunction identity `(1 - Δ) φ_k = λ_k φ_k` on `(0, π)^d`
(Section 3.2 & Section 3.3.2, Steps 2–3). -/
theorem tensorBasis_ode {d : ℕ} (bc : Fin d → IntervalBC) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    tensorBasis bc k x -
      ∑ i : Fin d, deriv (fun t => deriv (fun s =>
        tensorBasis bc k (Function.update x i s)) t) (x i) =
      tensorEigenvalue bc k * tensorBasis bc k x := by
  have hterm : ∀ i : Fin d,
      deriv (fun t => deriv (fun s => tensorBasis bc k (Function.update x i s)) t) (x i) =
        -(eigenvalue1D (bc i) (k i) - 1) * tensorBasis bc k x := fun i => by
    rw [show (fun t => deriv (fun s => tensorBasis bc k (Function.update x i s)) t) =
        fun t => (∏ m ∈ Finset.univ.erase i, basis1D (bc m) (k m) (x m)) *
          deriv (basis1D (bc i) (k i)) t from funext (deriv_tensorBasis_coord bc k x i),
      (((differentiable_deriv_basis1D (bc i) (k i) (x i)).hasDerivAt).const_mul _).deriv,
      deriv_deriv_basis1D]
    have hprod : (∏ m ∈ Finset.univ.erase i, basis1D (bc m) (k m) (x m)) *
        basis1D (bc i) (k i) (x i) = tensorBasis bc k x := by
      rw [tensorBasis_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    linarith [congrArg (-(eigenvalue1D (bc i) (k i) - 1) * ·) hprod]
  simp_rw [hterm, ← Finset.sum_mul, tensorEigenvalue_apply]
  have hsum : ∑ i : Fin d, -(eigenvalue1D (bc i) (k i) - 1) =
      (d : ℝ) - ∑ i : Fin d, eigenvalue1D (bc i) (k i) := by simp [Finset.sum_sub_distrib]
  rw [hsum]; ring

/-- Factorized `L²` orthonormality of the tensor-product basis as a product of 1D integrals. -/
theorem tensorBasis_L2_orthonormal_prod {d : ℕ} (bc : Fin d → IntervalBC)
    {j k : Fin d → ℕ} (hj : ∀ i, 1 ≤ j i) (hk : ∀ i, 1 ≤ k i) :
    ∏ i : Fin d, (∫ t in (0 : ℝ)..Real.pi, basis1D (bc i) (j i) t * basis1D (bc i) (k i) t) =
      if j = k then 1 else 0 := by
  simp_rw [fun i => basis1D_L2_orthonormal (bc i) (hj i) (hk i)]
  split_ifs with hjk
  · subst hjk; simp
  · obtain ⟨i₀, hi₀⟩ : ∃ i, j i ≠ k i := by
      by_contra hall; push Not at hall; exact hjk (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h => absurd h hi₀)

private theorem setIntegral_pi_Ioo_prod {d : ℕ} (f : Fin d → ℝ → ℝ) :
    ∫ x in Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) Real.pi),
      (∏ i : Fin d, f i (x i)) =
      ∏ i : Fin d, ∫ t in (0 : ℝ)..Real.pi, f i t := by
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_prod f]
  exact Finset.prod_congr rfl fun i _ => by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- `L²((0, π)^d)`-orthonormality of the tensor-product basis via Fubini's theorem
(Section 3.2 & Section 3.3.2). -/
theorem tensorBasis_L2_orthonormal {d : ℕ} (bc : Fin d → IntervalBC)
    {j k : Fin d → ℕ} (hj : ∀ i, 1 ≤ j i) (hk : ∀ i, 1 ≤ k i) :
    ∫ x in Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) Real.pi),
      tensorBasis bc j x * tensorBasis bc k x = if j = k then 1 else 0 := by
  simp_rw [tensorBasis_apply, ← Finset.prod_mul_distrib]
  rw [setIntegral_pi_Ioo_prod (fun i t => basis1D (bc i) (j i) t * basis1D (bc i) (k i) t),
    tensorBasis_L2_orthonormal_prod bc hj hk]

/-- Factorized `H¹` orthogonality and norm-squared identity for the tensor-product basis. -/
theorem tensorBasis_H1_orthogonal_prod {d : ℕ} (bc : Fin d → IntervalBC)
    {j k : Fin d → ℕ} (hj : ∀ i, 1 ≤ j i) (hk : ∀ i, 1 ≤ k i) :
    (∏ i : Fin d, ∫ t in (0 : ℝ)..Real.pi, basis1D (bc i) (j i) t * basis1D (bc i) (k i) t) +
      ∑ i : Fin d,
        (∫ t in (0 : ℝ)..Real.pi,
          deriv (basis1D (bc i) (j i)) t * deriv (basis1D (bc i) (k i)) t) *
        ∏ m ∈ Finset.univ.erase i,
          (∫ t in (0 : ℝ)..Real.pi, basis1D (bc m) (j m) t * basis1D (bc m) (k m) t) =
      if j = k then tensorEigenvalue bc k else 0 := by
  rw [tensorBasis_L2_orthonormal_prod bc hj hk]
  split_ifs with hjk
  · subst hjk
    have hterm : ∀ i : Fin d,
        (∫ t in (0 : ℝ)..Real.pi,
          deriv (basis1D (bc i) (j i)) t * deriv (basis1D (bc i) (j i)) t) *
        ∏ m ∈ Finset.univ.erase i,
          (∫ t in (0 : ℝ)..Real.pi, basis1D (bc m) (j m) t * basis1D (bc m) (j m) t) =
          eigenvalue1D (bc i) (j i) - 1 := fun i => by
      rw [deriv_basis1D_L2_orthogonal (bc i) (hj i) (hj i)]
      have h1 : ∏ m ∈ Finset.univ.erase i,
          (∫ t in (0 : ℝ)..Real.pi, basis1D (bc m) (j m) t * basis1D (bc m) (j m) t) = 1 :=
        Finset.prod_eq_one fun m _ => by
          rw [basis1D_L2_orthonormal (bc m) (hj m) (hj m)]; simp
      simp [h1]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, tensorEigenvalue_apply]
    ring
  · obtain ⟨i₀, hi₀⟩ : ∃ i, j i ≠ k i := by
      by_contra hall; push Not at hall; exact hjk (funext hall)
    rw [zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi; rw [deriv_basis1D_L2_orthogonal (bc i) (hj i) (hk i)]; simp [hi₀]
    · have hzero : ∏ m ∈ Finset.univ.erase i,
          (∫ t in (0 : ℝ)..Real.pi, basis1D (bc m) (j m) t * basis1D (bc m) (k m) t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₀⟩) (by
          rw [basis1D_L2_orthonormal (bc i₀) (hj i₀) (hk i₀)]; simp [hi₀])
      rw [hzero, mul_zero]

/-- `H¹((0, π)^d)`-orthogonality and norm-squared identity `‖φ_k‖_{H¹}² = λ_k` for the
tensor-product basis on `(0, π)^d` via Fubini's theorem (Section 3.2 & Section 3.3.2). -/
theorem tensorBasis_H1_orthogonal {d : ℕ} (bc : Fin d → IntervalBC)
    {j k : Fin d → ℕ} (hj : ∀ i, 1 ≤ j i) (hk : ∀ i, 1 ≤ k i) :
    ∫ x in Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) Real.pi),
      (tensorBasis bc j x * tensorBasis bc k x +
        ∑ i : Fin d,
          deriv (fun s => tensorBasis bc j (Function.update x i s)) (x i) *
            deriv (fun s => tensorBasis bc k (Function.update x i s)) (x i)) =
      if j = k then tensorEigenvalue bc k else 0 := by
  let Ω : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) Real.pi)
  have hcomp : IsCompact (closure Ω) := by
    rw [show closure Ω = Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) Real.pi) by
      rw [closure_pi_set]; congr 1; funext i; exact closure_Ioo Real.pi_pos.ne]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hint : ∀ g : (Fin d → ℝ) → ℝ, Continuous g → IntegrableOn g Ω := fun g hg =>
    (hg.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  let gFac (i m : Fin d) (t : ℝ) : ℝ :=
    if m = i then deriv (basis1D (bc m) (j m)) t * deriv (basis1D (bc m) (k m)) t
    else basis1D (bc m) (j m) t * basis1D (bc m) (k m) t
  have hgrad_pt : ∀ (i : Fin d) (x : Fin d → ℝ),
      deriv (fun s => tensorBasis bc j (Function.update x i s)) (x i) *
        deriv (fun s => tensorBasis bc k (Function.update x i s)) (x i) =
      ∏ m : Fin d, gFac i m (x m) := fun i x => by
    rw [deriv_tensorBasis_coord, deriv_tensorBasis_coord,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have herase : ∏ m ∈ Finset.univ.erase i, gFac i m (x m) =
        (∏ m ∈ Finset.univ.erase i, basis1D (bc m) (j m) (x m)) *
          (∏ m ∈ Finset.univ.erase i, basis1D (bc m) (k m) (x m)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m hm => by simp [gFac, Finset.ne_of_mem_erase hm]
    rw [herase]; simp only [gFac, ↓reduceIte]; ring
  have hcont_val : Continuous fun x : Fin d → ℝ => tensorBasis bc j x * tensorBasis bc k x := by
    simp_rw [tensorBasis_apply, ← Finset.prod_mul_distrib]
    exact continuous_finsetProd Finset.univ fun m _ =>
      ((differentiable_basis1D (bc m) (j m)).continuous.comp (continuous_apply m)).mul
        ((differentiable_basis1D (bc m) (k m)).continuous.comp (continuous_apply m))
  have hcont_grad : ∀ i : Fin d, Continuous fun x : Fin d → ℝ =>
      deriv (fun s => tensorBasis bc j (Function.update x i s)) (x i) *
        deriv (fun s => tensorBasis bc k (Function.update x i s)) (x i) := fun i => by
    simp_rw [hgrad_pt i]
    refine continuous_finsetProd Finset.univ fun m _ => ?_
    dsimp only [gFac]; split_ifs
    · exact ((differentiable_deriv_basis1D (bc m) (j m)).continuous.comp (continuous_apply m)).mul
        ((differentiable_deriv_basis1D (bc m) (k m)).continuous.comp (continuous_apply m))
    · exact ((differentiable_basis1D (bc m) (j m)).continuous.comp (continuous_apply m)).mul
        ((differentiable_basis1D (bc m) (k m)).continuous.comp (continuous_apply m))
  rw [MeasureTheory.integral_add (hint _ hcont_val)
      (MeasureTheory.integrable_finsetSum Finset.univ fun i _ => hint _ (hcont_grad i)),
    MeasureTheory.integral_finsetSum Finset.univ fun i _ => hint _ (hcont_grad i),
    tensorBasis_L2_orthonormal bc hj hk, ← tensorBasis_L2_orthonormal_prod bc hj hk]
  have hgrad_int : ∀ i : Fin d,
      ∫ x in Ω,
        deriv (fun s => tensorBasis bc j (Function.update x i s)) (x i) *
          deriv (fun s => tensorBasis bc k (Function.update x i s)) (x i) =
      (∫ t in (0 : ℝ)..Real.pi,
        deriv (basis1D (bc i) (j i)) t * deriv (basis1D (bc i) (k i)) t) *
      ∏ m ∈ Finset.univ.erase i,
        (∫ t in (0 : ℝ)..Real.pi, basis1D (bc m) (j m) t * basis1D (bc m) (k m) t) := fun i => by
    simp_rw [hgrad_pt i]
    rw [setIntegral_pi_Ioo_prod (gFac i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [gFac, ↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
  simp_rw [hgrad_int]
  exact tensorBasis_H1_orthogonal_prod bc hj hk

end TensorProductBasis

end Papers.arxiv_2210_14129
