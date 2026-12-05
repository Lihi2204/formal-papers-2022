module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Plymen, "$2$-Spinors via Linear
   Algebra", arXiv:2204.12842 (v1), https://arxiv.org/abs/2204.12842. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.VectorBundle.Equivariant
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Papers.arxiv_2204_12842.AssociatedDiracBundle
public import Papers.arxiv_2204_12842.CliffordAlgebra
public import Papers.arxiv_2204_12842.CliffordSpinors
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.DiracBundle
public import Papers.arxiv_2204_12842.MassShell
public import Papers.arxiv_2204_12842.MomentumSpace
public import Papers.arxiv_2204_12842.PrincipalSU2
public import Papers.arxiv_2204_12842.SymplecticForm
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.FiberBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.Associated.Basic

import Mathlib.Data.Fin.VecNotation

/-!
# Conjugate $2$-Spinor Fields on $X_m$ and Comparison with $(A^*)^{-1}$

Formalization of Section 3.4 (*A pair of conjugate $2$-spinor fields*, lines 984--999) and
Section 3.5 (*Comments*, lines 1001--1015) of Roger Plymen, "$2$-Spinors via Linear Algebra"
(`arXiv:2204.12842v1`), together with a joint non-vacuity check on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2204_12842.DiracMassShellSection`,
  `Papers.arxiv_2204_12842.twoSpinorFieldEquiv`,
  `Papers.arxiv_2204_12842.conjTwoSpinorFieldEquiv`,
  `Papers.arxiv_2204_12842.diracSolutionToSpinorPair`: equivalence between Dirac equation
  solutions $\phi(p)\Psi_p = m\Psi_p$ over $X_m$ and pairs of conjugate $2$-spinor fields.
- `Papers.arxiv_2204_12842.momentumCliffordMap_mem_range_lift`: survival of $\phi(p)$ in the
  Clifford algebra $\mathcal{C}\ell(\mathbb{P}^4, Q)$ (`Section 3.5`).
- `Papers.arxiv_2204_12842.invAdjointSL`,
  `Papers.arxiv_2204_12842.conjEquivSpinorOfInner`,
  `Papers.arxiv_2204_12842.exists_nonunitary_massShellBoost`: comparison of $\tau(A) = A \oplus
  \overline{A}$ with $A \mapsto A \oplus (A^*)^{-1}$ when an auxiliary inner product is introduced.

## Source correspondence

- `main.tex` lines 984--1015.
-/

public section

open scoped Manifold ContDiff Matrix MatrixGroups InnerProductSpace
open Bundle TauCeti Topology

namespace Papers.arxiv_2204_12842

open ConjugateSpace

/-! ### 1. Section 3.4: Pair of conjugate $2$-spinor fields -/

section SpinorFieldPair
/-- A solution $\Psi : X_m \to \mathfrak{S}$ of the Dirac equation $\phi(p)\Psi_p = m\Psi_p$. -/
structure DiracMassShellSection (S : Type*) [AddCommGroup S] [Module ℂ S]
    [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
    [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
    (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) where
  /-- Underlying $4$-spinor field $p \mapsto \Psi_p$ over $X_m$. -/
  toFun : MassShell S m e → DiracSpinorSpace S
  /-- Dirac equation $\phi(p)\Psi_p = m\Psi_p$ at every $p \in X_m$. -/
  solves : ∀ p : MassShell S m e,
    momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e) p.val (toFun p) =
      (m : ℂ) • toFun p

namespace DiracMassShellSection
variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
  {m : ℝ} {e : Module.Basis (Fin 2) ℂ S}

instance instFunLike :
    FunLike (DiracMassShellSection S m e) (MassShell S m e) (DiracSpinorSpace S) where
  coe := toFun; coe_injective s t h := by cases s; cases t; cases h; rfl
@[ext] theorem ext {s t : DiracMassShellSection S m e} (h : ∀ p, s p = t p) : s = t :=
  DFunLike.ext s t h
@[simp] theorem coe_mk (f : MassShell S m e → DiracSpinorSpace S)
    (hf : ∀ p, momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e) p.val (f p)
      = (m : ℂ) • f p) : ⇑(mk f hf) = f := by rfl
instance instZero : Zero (DiracMassShellSection S m e) := ⟨⟨0, fun _ ↦ by simp⟩⟩
instance instAdd : Add (DiracMassShellSection S m e) :=
  ⟨fun s t ↦ ⟨fun p ↦ s.toFun p + t.toFun p,
    fun p ↦ by rw [map_add, s.solves p, t.solves p, smul_add]⟩⟩
instance instNeg : Neg (DiracMassShellSection S m e) :=
  ⟨fun s ↦ ⟨fun p ↦ -s.toFun p, fun p ↦ by rw [map_neg, s.solves p, smul_neg]⟩⟩
instance instSub : Sub (DiracMassShellSection S m e) :=
  ⟨fun s t ↦ ⟨fun p ↦ s.toFun p - t.toFun p,
    fun p ↦ by rw [map_sub, s.solves p, t.solves p, smul_sub]⟩⟩
instance instNSMul : SMul ℕ (DiracMassShellSection S m e) :=
  ⟨fun n s ↦ ⟨fun p ↦ n • s.toFun p, fun p ↦ by rw [map_nsmul, s.solves p, smul_comm n]⟩⟩
instance instZSMul : SMul ℤ (DiracMassShellSection S m e) :=
  ⟨fun k s ↦ ⟨fun p ↦ k • s.toFun p, fun p ↦ by rw [map_zsmul, s.solves p, smul_comm k]⟩⟩
instance instSMulComplex : SMul ℂ (DiracMassShellSection S m e) :=
  ⟨fun c s ↦ ⟨fun p ↦ c • s.toFun p, fun p ↦ by rw [map_smul, s.solves p, smul_comm c]⟩⟩
instance instSMulReal : SMul ℝ (DiracMassShellSection S m e) :=
  ⟨fun r s ↦ ⟨fun p ↦ (r : ℂ) • s.toFun p,
    fun p ↦ by rw [map_smul, s.solves p, smul_comm (r : ℂ)]⟩⟩
@[simp] theorem coe_zero : ⇑(0 : DiracMassShellSection S m e) = 0 := by rfl
@[simp] theorem coe_add (s t : DiracMassShellSection S m e) : ⇑(s + t) = ⇑s + ⇑t := by rfl
@[simp] theorem coe_neg (s : DiracMassShellSection S m e) : ⇑(-s) = -⇑s := by rfl
@[simp] theorem coe_sub (s t : DiracMassShellSection S m e) : ⇑(s - t) = ⇑s - ⇑t := by rfl
@[simp] theorem coe_smul (c : ℂ) (s : DiracMassShellSection S m e) : ⇑(c • s) = c • ⇑s := by rfl
@[simp] theorem coe_real_smul (r : ℝ) (s : DiracMassShellSection S m e) : ⇑(r • s) = r • ⇑s := by
  funext p; change (r : ℂ) • s p = r • s p; rw [← algebraMap_smul ℂ r (s p), Complex.coe_algebraMap]
instance instAddCommGroup : AddCommGroup (DiracMassShellSection S m e) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleComplex : Module ℂ (DiracMassShellSection S m e) :=
  DFunLike.coe_injective.module ℂ ⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ coe_smul
instance instModuleReal : Module ℝ (DiracMassShellSection S m e) :=
  DFunLike.coe_injective.module ℝ ⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ coe_real_smul

variable (e) in
/-- $\mathbb{C}$-linear identification between solutions of $\phi(p)\Psi_p = m\Psi_p$ and
sections of the Dirac bundle $\mathfrak{B}_m \to X_m$. -/
noncomputable def toDiracBundleEquiv :
    DiracMassShellSection S m e ≃ₗ[ℂ] (∀ p, DiracBundle S m e p) where
  toFun s p := ⟨s p, (mem_diracFiber_iff e p).mpr (s.solves p)⟩
  invFun t := ⟨fun p ↦ (t p).val, fun p ↦ (mem_diracFiber_iff e p).mp (t p).mem⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := ext fun _ ↦ rfl; right_inv _ := funext fun _ ↦ DiracBundle.ext rfl
@[simp] theorem toDiracBundleEquiv_apply_val (s : DiracMassShellSection S m e)
    (p : MassShell S m e) : (toDiracBundleEquiv e s p).val = s p := by rfl
end DiracMassShellSection

section SectionEquivalences
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]

theorem continuous_toDiracBundleEquiv_iff {m : ℝ} {e : Module.Basis (Fin 2) ℂ S}
    (s : DiracMassShellSection S m e) :
    (Continuous fun p ↦
        TotalSpace.mk' (Fin 2 → ℂ) p (DiracMassShellSection.toDiracBundleEquiv e s p)) ↔
      Continuous (s : MassShell S m e → DiracSpinorSpace S) := by
  rw [DiracBundle.isEmbedding_inclusion.continuous_iff]
  have heq : DiracBundle.inclusion S m e ∘ (fun p ↦
        TotalSpace.mk' (Fin 2 → ℂ) p (DiracMassShellSection.toDiracBundleEquiv e s p)) =
      fun p ↦ TotalSpace.mk' (DiracSpinorSpace S) p (s p) :=
    funext fun p ↦ TotalSpace.ext (DiracBundle.inclusion_proj _)
      (heq_of_eq (by
        dsimp only [Function.comp_def]
        rw [DiracBundle.inclusion_snd, DiracMassShellSection.toDiracBundleEquiv_apply_val]))
  rw [heq]
  exact ⟨fun h ↦ continuous_iff_continuousAt.mpr fun _ ↦
      ((FiberBundle.continuousAt_totalSpace (DiracSpinorSpace S) _).mp h.continuousAt).2,
    fun h ↦ continuous_iff_continuousAt.mpr fun _ ↦
      (FiberBundle.continuousAt_totalSpace (DiracSpinorSpace S) _).mpr
        ⟨continuousAt_id, h.continuousAt⟩⟩

theorem isEquivariantSection_toDiracBundleEquiv_iff {m : ℝ} {e : Module.Basis (Fin 2) ℂ S}
    (s : DiracMassShellSection S m e) :
    (DiracBundle.diracBundleAction e).IsEquivariantSection
        (DiracMassShellSection.toDiracBundleEquiv e s) ↔
      ∀ (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MassShell S m e),
        sl2DiracRep e M • s p = s (M • p) := by
  simp only [EquivariantBundleAction.isEquivariantSection_iff]
  refine ⟨fun h M p ↦ ?_, fun h M p ↦ DiracBundle.val_injective ?_⟩
  · have hval := congrArg DiracBundle.val (h M p)
    simpa [DiracBundle.diracBundleAction_fiberEquiv_apply] using hval
  · rw [DiracBundle.diracBundleAction_fiberEquiv_apply,
      DiracMassShellSection.toDiracBundleEquiv_apply_val,
      DiracMassShellSection.toDiracBundleEquiv_apply_val]
    exact h M p

section SmoothSections
variable {m : ℝ} [Fact (0 < m)]

theorem contMDiff_toDiracBundleEquiv_iff {e : Module.Basis (Fin 2) ℂ S}
    (s : DiracMassShellSection S m e) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Fin 2 → ℂ)) ∞
        (fun p ↦ TotalSpace.mk' (Fin 2 → ℂ) p (DiracMassShellSection.toDiracBundleEquiv e s p)) ↔
      ContMDiff (𝓡 3) 𝓘(ℝ, DiracSpinorSpace S) ∞ s := by
  rw [DiracBundle.contMDiff_iff_comp_inclusion e]
  have heq : DiracBundle.inclusion S m e ∘ (fun p ↦
        TotalSpace.mk' (Fin 2 → ℂ) p (DiracMassShellSection.toDiracBundleEquiv e s p)) =
      fun p ↦ TotalSpace.mk' (DiracSpinorSpace S) p (s p) :=
    funext fun p ↦ TotalSpace.ext (DiracBundle.inclusion_proj _)
      (heq_of_eq (by
        dsimp only [Function.comp_def]
        rw [DiracBundle.inclusion_snd, DiracMassShellSection.toDiracBundleEquiv_apply_val]))
  rw [heq]
  exact ⟨fun h p ↦ (Bundle.contMDiffAt_section_iff
      (E := Bundle.Trivial (MassShell S m e) (DiracSpinorSpace S)) p).mp (h p),
    fun h p ↦ (Bundle.contMDiffAt_section_iff p).mpr (h p)⟩

/-- $\mathbb{C}$-linear equivalence mapping a Dirac solution to its $2$-spinor field section of
$\mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} S$. -/
noncomputable def twoSpinorFieldEquiv (e : Module.Basis (Fin 2) ℂ S) :
    DiracMassShellSection S m e ≃ₗ[ℂ] ∀ p, AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
      (SU2RepFiber (su2SpinorContRep e) (continuous_su2SpinorContRep e)) p :=
  (DiracMassShellSection.toDiracBundleEquiv e).trans
    (diracBundleEquivAssociatedSpinor e).sectionEquiv

/-- $\mathbb{C}$-linear equivalence mapping a Dirac solution to its conjugate $2$-spinor field
section of $\mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} \overline{S}$. -/
noncomputable def conjTwoSpinorFieldEquiv (e : Module.Basis (Fin 2) ℂ S) :
    DiracMassShellSection S m e ≃ₗ[ℂ] ∀ p, AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
      (SU2RepFiber (su2ConjSpinorContRep e) (continuous_su2ConjSpinorContRep e)) p :=
  (DiracMassShellSection.toDiracBundleEquiv e).trans
    (diracBundleEquivAssociatedConjSpinor e).sectionEquiv

/-- Induced $\mathbb{R}$-linear isomorphism from $C^\infty$ sections of $\mathfrak{B}_m$ to
$C^\infty$ $2$-spinor fields over $X_m$. -/
noncomputable def twoSpinorSmoothSectionEquiv (e : Module.Basis (Fin 2) ℂ S) :
    let _ := finite_spinor_db e
    Cₛ^∞⟮𝓡 3; Fin 2 → ℂ, DiracBundle S m e⟯ ≃ₗ[ℝ]
      Cₛ^∞⟮𝓡 3; SU2RepFiber (su2SpinorContRep e) (continuous_su2SpinorContRep e),
        AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
          (SU2RepFiber (su2SpinorContRep e) (continuous_su2SpinorContRep e))⟯ :=
  let _ := finite_spinor_db e
  have _ := associatedBundle_contMDiffVectorBundle (m := m) e (su2SpinorContRep e)
    (continuous_su2SpinorContRep e) (contMDiff_su2SpinorContRep e)
  have _ := associatedBundle_isScalarTower (m := m) e (su2SpinorContRep e)
    (continuous_su2SpinorContRep e)
  (diracBundleEquivAssociatedSpinor e).contMDiffSectionEquiv

/-- Induced $\mathbb{R}$-linear isomorphism from $C^\infty$ sections of $\mathfrak{B}_m$ to
$C^\infty$ conjugate $2$-spinor fields over $X_m$. -/
noncomputable def conjTwoSpinorSmoothSectionEquiv (e : Module.Basis (Fin 2) ℂ S) :
    let _ := finite_conjSpinor_db e
    Cₛ^∞⟮𝓡 3; Fin 2 → ℂ, DiracBundle S m e⟯ ≃ₗ[ℝ]
      Cₛ^∞⟮𝓡 3; SU2RepFiber (su2ConjSpinorContRep e) (continuous_su2ConjSpinorContRep e),
        AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
          (SU2RepFiber (su2ConjSpinorContRep e) (continuous_su2ConjSpinorContRep e))⟯ :=
  let _ := finite_conjSpinor_db e
  have _ := associatedBundle_contMDiffVectorBundle (m := m) e (su2ConjSpinorContRep e)
    (continuous_su2ConjSpinorContRep e) (contMDiff_su2ConjSpinorContRep e)
  have _ := associatedBundle_isScalarTower (m := m) e (su2ConjSpinorContRep e)
    (continuous_su2ConjSpinorContRep e)
  (diracBundleEquivAssociatedConjSpinor e).contMDiffSectionEquiv

/-- The pair of conjugate $2$-spinor fields determined by a Dirac solution section on $X_m$. -/
noncomputable def diracSolutionToSpinorPair (e : Module.Basis (Fin 2) ℂ S) :
    DiracMassShellSection S m e →ₗ[ℂ]
      (∀ p, AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
        (SU2RepFiber (su2SpinorContRep e) (continuous_su2SpinorContRep e)) p) ×
      (∀ p, AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
        (SU2RepFiber (su2ConjSpinorContRep e) (continuous_su2ConjSpinorContRep e)) p) :=
  (twoSpinorFieldEquiv e).toLinearMap.prod (conjTwoSpinorFieldEquiv e).toLinearMap

theorem diracSolutionToSpinorPair_injective (e : Module.Basis (Fin 2) ℂ S) :
    Function.Injective (diracSolutionToSpinorPair (m := m) e) :=
  fun _ _ h ↦ (twoSpinorFieldEquiv e).injective (congrArg Prod.fst h)
theorem continuous_twoSpinorFieldEquiv_iff (e : Module.Basis (Fin 2) ℂ S)
    (s : DiracMassShellSection S m e) :
    (Continuous fun p ↦ TotalSpace.mk' (SU2RepFiber (su2SpinorContRep e)
        (continuous_su2SpinorContRep e)) p (twoSpinorFieldEquiv e s p)) ↔
      Continuous (s : MassShell S m e → DiracSpinorSpace S) :=
  ((diracBundleEquivAssociatedSpinor e).continuous_sectionEquiv_iff _).trans
    (continuous_toDiracBundleEquiv_iff s)
theorem continuous_conjTwoSpinorFieldEquiv_iff (e : Module.Basis (Fin 2) ℂ S)
    (s : DiracMassShellSection S m e) :
    (Continuous fun p ↦ TotalSpace.mk' (SU2RepFiber (su2ConjSpinorContRep e)
        (continuous_su2ConjSpinorContRep e)) p (conjTwoSpinorFieldEquiv e s p)) ↔
      Continuous (s : MassShell S m e → DiracSpinorSpace S) :=
  ((diracBundleEquivAssociatedConjSpinor e).continuous_sectionEquiv_iff _).trans
    (continuous_toDiracBundleEquiv_iff s)
theorem isEquivariantSection_twoSpinorFieldEquiv_iff (e : Module.Basis (Fin 2) ℂ S)
    (s : DiracMassShellSection S m e) :
    (assocBundleAction e (su2SpinorContRep e)
        (continuous_su2SpinorContRep e)).IsEquivariantSection (twoSpinorFieldEquiv e s) ↔
      ∀ (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MassShell S m e),
        sl2DiracRep e M • s p = s (M • p) :=
  ((diracBundleEquivAssociatedSpinor e).isEquivariantSection_sectionEquiv_iff _).trans
    (isEquivariantSection_toDiracBundleEquiv_iff s)
theorem isEquivariantSection_conjTwoSpinorFieldEquiv_iff (e : Module.Basis (Fin 2) ℂ S)
    (s : DiracMassShellSection S m e) :
    (assocBundleAction e (su2ConjSpinorContRep e)
        (continuous_su2ConjSpinorContRep e)).IsEquivariantSection (conjTwoSpinorFieldEquiv e s) ↔
      ∀ (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MassShell S m e),
        sl2DiracRep e M • s p = s (M • p) :=
  ((diracBundleEquivAssociatedConjSpinor e).isEquivariantSection_sectionEquiv_iff _).trans
    (isEquivariantSection_toDiracBundleEquiv_iff s)
theorem contMDiff_twoSpinorFieldEquiv_iff (e : Module.Basis (Fin 2) ℂ S)
    (s : DiracMassShellSection S m e) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, SU2RepFiber (su2SpinorContRep e)
        (continuous_su2SpinorContRep e))) ∞ (fun p ↦ TotalSpace.mk' (SU2RepFiber
          (su2SpinorContRep e) (continuous_su2SpinorContRep e)) p (twoSpinorFieldEquiv e s p)) ↔
      ContMDiff (𝓡 3) 𝓘(ℝ, DiracSpinorSpace S) ∞ s := by
  have _ := finite_spinor_db e
  have _ := associatedBundle_contMDiffVectorBundle (m := m) e (su2SpinorContRep e)
    (continuous_su2SpinorContRep e) (contMDiff_su2SpinorContRep e)
  exact ((diracBundleEquivAssociatedSpinor e).contMDiff_sectionEquiv_iff _).trans
    (contMDiff_toDiracBundleEquiv_iff s)
theorem contMDiff_conjTwoSpinorFieldEquiv_iff (e : Module.Basis (Fin 2) ℂ S)
    (s : DiracMassShellSection S m e) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, SU2RepFiber (su2ConjSpinorContRep e)
        (continuous_su2ConjSpinorContRep e))) ∞ (fun p ↦ TotalSpace.mk' (SU2RepFiber
          (su2ConjSpinorContRep e) (continuous_su2ConjSpinorContRep e)) p
          (conjTwoSpinorFieldEquiv e s p)) ↔
      ContMDiff (𝓡 3) 𝓘(ℝ, DiracSpinorSpace S) ∞ s := by
  have _ := finite_conjSpinor_db e
  have _ := associatedBundle_contMDiffVectorBundle (m := m) e (su2ConjSpinorContRep e)
    (continuous_su2ConjSpinorContRep e) (contMDiff_su2ConjSpinorContRep e)
  exact ((diracBundleEquivAssociatedConjSpinor e).contMDiff_sectionEquiv_iff _).trans
    (contMDiff_toDiracBundleEquiv_iff s)

private lemma boost_section_decomp (e : Module.Basis (Fin 2) ℂ S)
    (s : DiracMassShellSection S m e) (p : MassShell S m e) :
    ∃ Φ : diracPlusSubspace e,
      Φ.1 = sl2DiracRep e (MassShell.boostSection Fact.out e p)⁻¹ • s p ∧
      DiracMassShellSection.toDiracBundleEquiv e s p =
        ⟨sl2DiracRep e (MassShellPrincipal.liftBoost Fact.out e p).val • (Φ : DiracSpinorSpace S),
          sl2DiracRep_mem_diracFiber e (MassShellPrincipal.liftBoost Fact.out e p) Φ⟩ := by
  let _ := sl2DiracDistribMulAction e
  have hmem : sl2DiracRep e (MassShell.boostSection Fact.out e p)⁻¹ • s p ∈
      diracPlusSubspace e := by
    rw [← diracFiber_basepoint_eq (Fact.out : 0 < m).ne' e, ← sl2DiracDistribMulAction_smul_def e]
    exact (diracFiber_isEquivariantFiberFamily e).inv_smul_mem_of_mem
      (MassShell.boostSection Fact.out e p) _ ((boost_smul_basepoint_eq Fact.out e p).symm ▸
        ((mem_diracFiber_iff e p).mpr (s.solves p)))
  refine ⟨⟨_, hmem⟩, rfl, DiracBundle.val_injective ?_⟩
  dsimp only
  rw [DiracMassShellSection.toDiracBundleEquiv_apply_val, MassShellPrincipal.val_liftBoost,
    ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
theorem twoSpinorFieldEquiv_boost_apply (e : Module.Basis (Fin 2) ℂ S)
    (s : DiracMassShellSection S m e) (p : MassShell S m e) :
    twoSpinorFieldEquiv e s p = AssociatedBundle.mk TauCeti.SU2
      (MassShellPrincipal.liftBoost Fact.out e p)
      ⟨(sl2DiracRep e (MassShell.boostSection Fact.out e p)⁻¹ • s p).1⟩ := by
  obtain ⟨Φ, hΦ, heq⟩ := boost_section_decomp e s p
  dsimp only [twoSpinorFieldEquiv, LinearEquiv.trans_apply]
  rw [SmoothEquivariantBundleEquiv.sectionEquiv_apply, heq,
    diracBundleEquivAssociatedSpinor_mk e _ Φ, hΦ]
theorem conjTwoSpinorFieldEquiv_boost_apply (e : Module.Basis (Fin 2) ℂ S)
    (s : DiracMassShellSection S m e) (p : MassShell S m e) :
    conjTwoSpinorFieldEquiv e s p = AssociatedBundle.mk TauCeti.SU2
      (MassShellPrincipal.liftBoost Fact.out e p)
      ⟨(sl2DiracRep e (MassShell.boostSection Fact.out e p)⁻¹ • s p).2⟩ := by
  obtain ⟨Φ, hΦ, heq⟩ := boost_section_decomp e s p
  dsimp only [conjTwoSpinorFieldEquiv, LinearEquiv.trans_apply]
  rw [SmoothEquivariantBundleEquiv.sectionEquiv_apply, heq,
    diracBundleEquivAssociatedConjSpinor_mk e _ Φ, hΦ]
end SmoothSections
end SectionEquivalences
end SpinorFieldPair

/-! ### 2. Section 3.5: Clifford algebra survival and comparison with $(A^*)^{-1}$ -/

section Comments35
theorem momentumCliffordMap_mem_range_lift {S : Type*} [AddCommGroup S] [Module ℂ S]
    [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
    [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
    (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (p : MomentumSpace S) :
    momentumCliffordMap hS φ p ∈ Set.range (momentumCliffordLift hS φ) :=
  ⟨CliffordAlgebra.ι (momentumQuadraticForm hS φ) p, momentumCliffordLift_ι hS φ p⟩

section InnerProductComparison
variable (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S]

private lemma fin_of_two (hS : Module.finrank ℂ S = 2) : FiniteDimensional ℂ S :=
  Module.finite_of_finrank_pos (by omega)
private lemma comp_of_two (hS : Module.finrank ℂ S = 2) : CompleteSpace S :=
  have _ := fin_of_two S hS; FiniteDimensional.completeSpace ℂ S

/-- Continuous $\mathbb{C}$-linear equivalence associated with $A \in \mathrm{SL}(S)$. -/
noncomputable def slToCLE (hS : Module.finrank ℂ S = 2) (A : SpecialLinearS S) : S ≃L[ℂ] S :=
  have _ := fin_of_two S hS
  (A : LinearMap.GeneralLinearGroup ℂ S).toLinearEquiv.toContinuousLinearEquiv

/-- Given an auxiliary inner product on $S$, the inverse-adjoint homomorphism
$A \mapsto (A^*)^{-1}$ on $\mathrm{SL}(S)$. -/
noncomputable def invAdjointSL (hS : Module.finrank ℂ S = 2) :
    SpecialLinearS S →* SpecialLinearS S where
  toFun A :=
    have _ := fin_of_two S hS; have _ := comp_of_two S hS
    ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (slToCLE S hS A).adjointEquiv.symm.toLinearEquiv,
      (mem_specialLinearS_iff _).mpr <| by
        have hclm : ((slToCLE S hS A).symm : S →L[ℂ] S) = (((A⁻¹ : SpecialLinearS S) :
            LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S).toContinuousLinearMap :=
          ContinuousLinearMap.ext fun _ ↦ rfl
        have hadj : ((LinearMap.GeneralLinearGroup.ofLinearEquiv
            (slToCLE S hS A).adjointEquiv.symm.toLinearEquiv : LinearMap.GeneralLinearGroup ℂ S) :
              S →ₗ[ℂ] S) = LinearMap.adjoint (((A⁻¹ : SpecialLinearS S) :
              LinearMap.GeneralLinearGroup ℂ S) : S →ₗ[ℂ] S) := LinearMap.ext fun _ ↦ by
          simp only [LinearMap.GeneralLinearGroup.coe_ofLinearEquiv,
            ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.adjointEquiv_symm_apply]
          rw [LinearMap.adjoint_eq_toCLM_adjoint, ← hclm]; rfl
        rw [hadj, LinearMap.det_adjoint, det_specialLinearS, star_one]⟩
  map_one' := Subtype.ext <| Units.ext <| LinearMap.ext fun x ↦ by
    have _ := fin_of_two S hS; have _ := comp_of_two S hS
    change (slToCLE S hS 1).adjointEquiv.symm x = x
    rw [ContinuousLinearEquiv.adjointEquiv_symm_apply]
    have hone : ((slToCLE S hS 1).symm : S →L[ℂ] S) = ContinuousLinearMap.id ℂ S :=
      ContinuousLinearMap.ext fun y ↦ show ((1 : LinearMap.GeneralLinearGroup ℂ S)⁻¹) • y = y by
        rw [inv_one, one_smul]
    rw [hone, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  map_mul' A B := Subtype.ext <| Units.ext <| LinearMap.ext fun x ↦ by
    have _ := fin_of_two S hS; have _ := comp_of_two S hS
    change (slToCLE S hS (A * B)).adjointEquiv.symm x =
      (slToCLE S hS A).adjointEquiv.symm ((slToCLE S hS B).adjointEquiv.symm x)
    rw [ContinuousLinearEquiv.adjointEquiv_symm_apply,
      ContinuousLinearEquiv.adjointEquiv_symm_apply,
      ContinuousLinearEquiv.adjointEquiv_symm_apply]
    have hcomp : ((slToCLE S hS (A * B)).symm : S →L[ℂ] S) =
        ((slToCLE S hS B).symm : S →L[ℂ] S).comp ((slToCLE S hS A).symm : S →L[ℂ] S) :=
      ContinuousLinearMap.ext fun y ↦ by
        change ((A * B)⁻¹ • y) = B⁻¹ • (A⁻¹ • y); rw [mul_inv_rev, mul_smul]
    rw [hcomp, ContinuousLinearMap.adjoint_comp]; rfl

@[simp] theorem inner_invAdjointSL_left (hS : Module.finrank ℂ S = 2) (A : SpecialLinearS S)
    (x y : S) : ⟪invAdjointSL S hS A • x, A • y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have _ := fin_of_two S hS; have _ := comp_of_two S hS
  change ⟪(slToCLE S hS A).adjointEquiv.symm x, (slToCLE S hS A) y⟫_ℂ = ⟪x, y⟫_ℂ
  rw [ContinuousLinearEquiv.adjointEquiv_symm_apply, ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, A⁻¹ • (A • y)⟫_ℂ = ⟪x, y⟫_ℂ; rw [inv_smul_smul]

/-- The literature representation $A \mapsto A \oplus (A^*)^{-1}$ on $S \times S$ induced by an
auxiliary inner product. -/
noncomputable def invAdjointDiracRep (hS : Module.finrank ℂ S = 2) :
    SpecialLinearS S →* LinearMap.GeneralLinearGroup ℂ (S × S) where
  toFun A := LinearMap.GeneralLinearGroup.ofLinearEquiv <| LinearEquiv.prodCongr
    (A : LinearMap.GeneralLinearGroup ℂ S).toLinearEquiv
    (invAdjointSL S hS A : LinearMap.GeneralLinearGroup ℂ S).toLinearEquiv
  map_one' := Units.ext <| LinearMap.ext fun ⟨_, _⟩ ↦ by simp [map_one]
  map_mul' _ _ := Units.ext <| LinearMap.ext fun ⟨_, _⟩ ↦ by simp [map_mul]

theorem adjoint_comp_self_eq_one_iff (hS : Module.finrank ℂ S = 2) (A : SpecialLinearS S) :
    (have _ : FiniteDimensional ℂ S := Module.finite_of_finrank_pos (by omega)
     have _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
     (ContinuousLinearMap.adjoint (slToCLE S hS A : S →L[ℂ] S)).comp
       (slToCLE S hS A : S →L[ℂ] S) = ContinuousLinearMap.id ℂ S) ↔
      ∀ x y : S, ⟪A • x, A • y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have _ := fin_of_two S hS; have _ := comp_of_two S hS
  constructor
  · intro h x y
    have hy := DFunLike.congr_fun h y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hy
    change ⟪(slToCLE S hS A : S →L[ℂ] S) x, (slToCLE S hS A : S →L[ℂ] S) y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right (slToCLE S hS A : S →L[ℂ] S)]
    exact congrArg (inner ℂ x) hy
  · intro h; refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    change ⟪(ContinuousLinearMap.adjoint (slToCLE S hS A : S →L[ℂ] S))
      ((slToCLE S hS A : S →L[ℂ] S) x), y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]; exact h x y

/-- Auxiliary inner product + symplectic form identify $\overline{S} \simeq_\mathbb{C} S$ and
intertwine $\overline{A}$ with $(A^*)^{-1}$. -/
noncomputable def conjEquivSpinorOfInner (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : ConjugateSpace S ≃ₗ[ℂ] S :=
  have _ := fin_of_two S hS; have _ := comp_of_two S hS
  let toDualConj : ConjugateSpace S ≃ₗ[ℂ] Module.Dual ℂ S :=
    { toFun := fun x ↦ (InnerProductSpace.toDual ℂ S x.ofConj).toLinearMap
      invFun := fun f ↦ toConj ((InnerProductSpace.toDual ℂ S).symm
        ⟨f, f.continuous_of_finiteDimensional⟩)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add]
      map_smul' := fun c x ↦ LinearMap.ext fun w ↦ by
        simp [InnerProductSpace.toDual_apply_apply, inner_smul_left]
      left_inv := fun x ↦ ConjugateSpace.ext <| by
        dsimp only; rw [ofConj_toConj]
        have hclm : (⟨(InnerProductSpace.toDual ℂ S x.ofConj).toLinearMap,
            LinearMap.continuous_of_finiteDimensional _⟩ : StrongDual ℂ S) =
            InnerProductSpace.toDual ℂ S x.ofConj := ContinuousLinearMap.ext fun _ ↦ rfl
        change (InnerProductSpace.toDual ℂ S).symm ⟨_, _⟩ = x.ofConj
        rw [hclm, (InnerProductSpace.toDual ℂ S).symm_apply_apply]
      right_inv := fun f ↦ LinearMap.ext fun y ↦ by
        dsimp only; rw [ofConj_toConj]; exact congrArg (fun φ : StrongDual ℂ S ↦ φ y)
          ((InnerProductSpace.toDual ℂ S).apply_symm_apply ⟨f, f.continuous_of_finiteDimensional⟩) }
  toDualConj.trans ((symplecticForm φ).toDual (symplecticForm_nondegenerate hS φ)).symm

@[simp] theorem symplecticForm_conjEquivSpinorOfInner (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (v w : S) :
    symplecticForm φ (conjEquivSpinorOfInner S hS φ (toConj v)) w = ⟪v, w⟫_ℂ := by
  have _ := fin_of_two S hS; have _ := comp_of_two S hS
  change symplecticForm φ (((symplecticForm φ).toDual
    (symplecticForm_nondegenerate hS φ)).symm _) w = _
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  change ((InnerProductSpace.toDual ℂ S (toConj v).ofConj).toLinearMap) w = ⟪v, w⟫_ℂ
  rw [ofConj_toConj]; rfl

theorem conjEquivSpinorOfInner_intertwines (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (A : SpecialLinearS S) (x : ConjugateSpace S) :
    conjEquivSpinorOfInner S hS φ (conjSL S A • x) =
      invAdjointSL S hS A • conjEquivSpinorOfInner S hS φ x := by
  have _ := fin_of_two S hS; have _ := comp_of_two S hS
  obtain ⟨v, rfl⟩ : ∃ v : S, toConj v = x := ⟨x.ofConj, toConj_ofConj x⟩
  refine eq_of_sub_eq_zero ((symplecticForm_nondegenerate hS φ).1 _ fun w ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, conjSL_smul_toConj,
    symplecticForm_conjEquivSpinorOfInner]
  have hinv := symplecticForm_specialLinearS_invariant hS φ (invAdjointSL S hS A)
    (conjEquivSpinorOfInner S hS φ (toConj v)) ((invAdjointSL S hS A)⁻¹ • w)
  rw [smul_inv_smul] at hinv
  have hadj : (invAdjointSL S hS A)⁻¹ • w = (slToCLE S hS A).adjointEquiv w := by
    apply (slToCLE S hS A).adjointEquiv.symm.injective; rw [ContinuousLinearEquiv.symm_apply_apply]
    change invAdjointSL S hS A • ((invAdjointSL S hS A)⁻¹ • w) = w; rw [smul_inv_smul]
  rw [hinv, hadj, symplecticForm_conjEquivSpinorOfInner, ContinuousLinearEquiv.adjointEquiv_apply,
    ContinuousLinearMap.adjoint_inner_right]; rfl

/-- Concrete non-unitary Lorentz boost witness in $\mathrm{SL}(S)$ on $\mathbb{C}^2$. -/
theorem exists_nonunitary_massShellBoost :
    let S := EuclideanSpace ℂ (Fin 2)
    ∃ (A : SpecialLinearS S) (v : S), ⟪A • v, A • v⟫_ℂ ≠ ⟪v, v⟫_ℂ := by
  let S := EuclideanSpace ℂ (Fin 2); let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let e := b.toBasis; let p : Fin 4 → ℝ := ![5 / 4, 0, 0, 3 / 4]
  have hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = (1 : ℝ) ^ 2 ∧ 0 < p 0 := by simp [p]; norm_num
  let M := massShellBoost 1 zero_lt_one p hp; let A := sl2EquivSpecialLinearS e M
  have hinner (j : Fin 2) : ⟪A • e j, A • e j⟫_ℂ = (M.1ᴴ * M.1) j j := by
    rw [sl2EquivSpecialLinearS_apply_basis, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right]
    have hortho (i k : Fin 2) : ⟪e i, e k⟫_ℂ = if i = k then 1 else 0 := by
      simpa [e] using orthonormal_iff_ite.mp b.orthonormal i k
    simp only [hortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.mul_apply, Matrix.conjTranspose_apply, starRingEnd_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have htr : (M.1ᴴ * M.1).trace = (5 / 2 : ℂ) := by
    have hct := massShellBoost_conjTranspose 1 zero_lt_one p hp
    have hsq := massShellBoost_sq_eq 1 zero_lt_one p hp
    rw [show M.1ᴴ * M.1 = M.1 * M.1ᴴ from by dsimp only [M]; rw [hct],
      show M.1 * M.1ᴴ = _ from hsq, Matrix.trace_smul, coordsToHermitian_trace, smul_eq_mul]
    simp only [div_one, p, Matrix.cons_val_zero]; push_cast
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  by_contra h
  have h0 : ⟪A • e 0, A • e 0⟫_ℂ = ⟪e 0, e 0⟫_ℂ := not_ne_iff.mp fun hne ↦ h ⟨A, e 0, hne⟩
  have h1 : ⟪A • e 1, A • e 1⟫_ℂ = ⟪e 1, e 1⟫_ℂ := not_ne_iff.mp fun hne ↦ h ⟨A, e 1, hne⟩
  have hsum := congrArg₂ (· + ·) h0 h1
  rw [hinner 0, hinner 1, ← Matrix.trace_fin_two (M.1ᴴ * M.1), htr] at hsum
  simp [e] at hsum; norm_num at hsum
end InnerProductComparison
end Comments35

/-! ### 3. Joint non-vacuity check on `EuclideanSpace ℂ (Fin 2)` -/

section NonVacuity
theorem diracBundle_joint_nonvacuous :
    let S := EuclideanSpace ℂ (Fin 2)
    let _ : TopologicalSpace (worldSubspace S) := moduleTopology ℝ _
    have _ : IsModuleTopology ℝ (worldSubspace S) := ⟨rfl⟩
    have _ : IsTopologicalAddGroup (worldSubspace S) := IsModuleTopology.isTopologicalAddGroup ℝ _
    have _ : ContinuousSMul ℝ (worldSubspace S) := IsModuleTopology.toContinuousSMul ℝ _
    have _ : T2Space (worldSubspace S) := TauCeti.t2Space_moduleTopology
    have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    let p₀ : MassShell S 1 e := ⟨massShellBasepoint 1 e, massShellBasepoint_mem_massShellSet 1 e⟩
    Module.finrank ℂ (DiracBundle S 1 e p₀) = 2 ∧ Nonempty (MassShellPrincipal S 1 e p₀) ∧
      (∃ s : DiracMassShellSection S 1 e, s ≠ 0 ∧ ContMDiff (𝓡 3) 𝓘(ℝ, DiracSpinorSpace S) ∞ s ∧
        twoSpinorFieldEquiv e s ≠ 0 ∧ conjTwoSpinorFieldEquiv e s ≠ 0) ∧
      (∃ A : SpecialLinearS S, ∃ x : ConjugateSpace S,
        conjEquivSpinorOfInner S (finrank_eq_two_of_basis e) (basisSymplecticIso e)
            (conjSL S A • x) =
          invAdjointSL S (finrank_eq_two_of_basis e) A •
            conjEquivSpinorOfInner S (finrank_eq_two_of_basis e) (basisSymplecticIso e) x ∧
        invAdjointSL S (finrank_eq_two_of_basis e) A ≠ A) := by
  let S := EuclideanSpace ℂ (Fin 2)
  let _ : TopologicalSpace (worldSubspace S) := moduleTopology ℝ _
  have _ : IsModuleTopology ℝ (worldSubspace S) := ⟨rfl⟩
  have _ : IsTopologicalAddGroup (worldSubspace S) := IsModuleTopology.isTopologicalAddGroup ℝ _
  have _ : ContinuousSMul ℝ (worldSubspace S) := IsModuleTopology.toContinuousSMul ℝ _
  have _ : T2Space (worldSubspace S) := TauCeti.t2Space_moduleTopology
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let p₀ : MassShell S 1 e := ⟨massShellBasepoint 1 e, massShellBasepoint_mem_massShellSet 1 e⟩
  let _ := finite_diracPlus_db e
  have hfin : Module.finrank ℂ (DiracBundle S 1 e p₀) = 2 := by
    rw [((diracBundleEquivAssociatedSpinor e).fiberEquiv p₀).symm.toLinearEquiv.finrank_eq.symm]
    change Module.finrank ℂ (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S 1 e)
      (SU2RepFiber (su2SpinorContRep e) (continuous_su2SpinorContRep e)) p₀) = 2
    rw [(AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
      (MassShellPrincipal.liftBoost zero_lt_one e p₀)).toLinearEquiv.finrank_eq.symm,
      (SU2RepFiber.valCLE _ _).toLinearEquiv.finrank_eq, finrank_eq_two_of_basis e]
  let s : DiracMassShellSection S 1 e :=
    ⟨fun p ↦ diracBundleFrame zero_lt_one e 0 p,
      fun p ↦ (mem_diracFiber_iff e p).mp (diracBundleFrame_mem zero_lt_one e 0 p)⟩
  have hs_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, DiracSpinorSpace S) ∞ s := fun p ↦
    (Bundle.contMDiffAt_section_iff
      (E := Bundle.Trivial (MassShell S 1 e) (DiracSpinorSpace S)) p).mp
      (contMDiff_diracBundleFrame e 0 p)
  have h2 : (sl2DiracRep e (MassShell.boostSection zero_lt_one e p₀)⁻¹ • s p₀) =
      (diracPlusBasis e 0 : DiracSpinorSpace S) := by
    have hsp₀ : s p₀ = diracBundleFrame zero_lt_one e 0 p₀ := rfl
    rw [hsp₀, diracBundleFrame_apply]
    change sl2DiracRep e (MassShell.boostSection zero_lt_one e p₀)⁻¹ •
      (sl2DiracRep e (MassShell.boostSection zero_lt_one e p₀) •
        (diracPlusBasis e 0 : DiracSpinorSpace S)) = _
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hs_ne : s ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : DiracMassShellSection S 1 e ↦ f p₀) h
    simp only [DiracMassShellSection.coe_zero, Pi.zero_apply] at h0
    have hbot : (diracPlusBasis e 0 : DiracSpinorSpace S) = 0 := by rw [← h2, h0, smul_zero]
    rw [diracPlusBasis_zero] at hbot; exact e.ne_zero 0 (congrArg Prod.fst hbot)
  have htwo_ne : twoSpinorFieldEquiv e s ≠ 0 := fun h ↦ by
    have h0 := congrFun h p₀; rw [twoSpinorFieldEquiv_boost_apply] at h0
    have h1 := congrArg (fun z ↦ ((AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
      (MassShellPrincipal.liftBoost Fact.out e p₀)).symm z).val) h0
    simp only [Pi.zero_apply, map_zero, SU2RepFiber.val_zero,
      AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk, PrincipalBundle.division_self,
      one_smul] at h1
    rw [h2, diracPlusBasis_zero] at h1; exact e.ne_zero 0 h1
  have hconj_ne : conjTwoSpinorFieldEquiv e s ≠ 0 := fun h ↦ by
    have h0 := congrFun h p₀; rw [conjTwoSpinorFieldEquiv_boost_apply] at h0
    have h1 := congrArg (fun z ↦ ((AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
      (MassShellPrincipal.liftBoost Fact.out e p₀)).symm z).val) h0
    simp only [Pi.zero_apply, map_zero, SU2RepFiber.val_zero,
      AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk, PrincipalBundle.division_self,
      one_smul] at h1
    rw [h2, diracPlusBasis_zero] at h1
    exact e.ne_zero 1 (toConj_injective ((neg_eq_zero.mp h1).trans toConj_zero.symm))
  obtain ⟨A, v, hnu⟩ := exists_nonunitary_massShellBoost
  have hA_ne : invAdjointSL S (finrank_eq_two_of_basis e) A ≠ A := fun heq ↦ hnu <| by
    have h := inner_invAdjointSL_left S (finrank_eq_two_of_basis e) A v v; rw [heq] at h; exact h
  exact ⟨hfin, inferInstance, ⟨s, hs_ne, hs_smooth, htwo_ne, hconj_ne⟩,
    ⟨A, toConj v, conjEquivSpinorOfInner_intertwines S _ _ A _, hA_ne⟩⟩
end NonVacuity

end Papers.arxiv_2204_12842
