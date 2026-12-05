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
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.DiracBundle
public import Papers.arxiv_2204_12842.MassShell
public import Papers.arxiv_2204_12842.PrincipalSU2
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Map
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.Topology.FiberBundle.Associated.Basic
public import TauCeti.Topology.FiberBundle.Associated.Map
public import TauCeti.Topology.FiberBundle.Principal.Basic
public import TauCeti.Topology.VectorBundle.Associated.Basic

import TauCeti.Geometry.Manifold.Algebra.LieGroup

/-!
# Associated $\mathrm{SU}_2$-Bundles, `Theorem \ref{SSS}`, and `Corollary \ref{dirac}`

Formalization of Section 3.2 (`Theorem \ref{SSS}`, `Corollary \ref{dirac}`, lines 867--947) of
Roger Plymen, "$2$-Spinors via Linear Algebra" (`arXiv:2204.12842v1`).

## Main declarations

- `Papers.arxiv_2204_12842.assocBundleAction`: $\mathrm{SL}_2(\mathbb{C})$-equivariant action
  on associated $\mathrm{SU}_2$-bundles over $X_m$.
- `Papers.arxiv_2204_12842.SmoothEquivariantBundleEquiv`: isomorphism of
  $\Gamma$-equivariant $C^\infty$ complex vector bundles.
- `Papers.arxiv_2204_12842.diracAssociatedEquivDiracBundle` (`Theorem \ref{SSS}`):
  $\mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} \mathfrak{S}_+ \simeq \mathfrak{B}_m$.
- `Papers.arxiv_2204_12842.diracBundleEquivAssociatedSpinor`,
  `Papers.arxiv_2204_12842.diracBundleEquivAssociatedConjSpinor` (`Corollary \ref{dirac}`):
  $\mathfrak{B}_m \simeq \mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} S$ and
  $\mathfrak{B}_m \simeq \mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} \overline{S}$.

## Source correspondence

- `main.tex` lines 867--947.
-/

public section

open scoped Manifold ContDiff Matrix MatrixGroups Quaternion
open Bundle MulOpposite TauCeti Topology

namespace Papers.arxiv_2204_12842

open ConjugateSpace

/-! ### 1. Associated $\mathrm{SL}_2(\mathbb{C})$-bundle action -/

section AssociatedAction
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
  {m : ℝ} [Fact (0 < m)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma associatedBundle_eq_mk_liftBoost_snd (e : Module.Basis (Fin 2) ℂ S)
    (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ) (p₀ : MassShell S m e)
    (x : TotalSpace (SU2RepFiber ρ hρ)
      (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ hρ))) :
    x.2 = AssociatedBundle.mk TauCeti.SU2 (MassShellPrincipal.liftBoost Fact.out e x.proj)
      (trivializationAt (SU2RepFiber ρ hρ)
        (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ hρ)) p₀ x).2 := by
  let tr := trivializationAt (SU2RepFiber ρ hρ)
    (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ hρ)) p₀
  have hbase : tr.baseSet = Set.univ := by
    rw [AssociatedBundle.baseSet_trivializationAt, MassShellPrincipal.trivializationAt_eq,
      MassShellPrincipal.globalTriv_baseSet]
  have hinj : (⟨x.proj, AssociatedBundle.mk TauCeti.SU2
      (MassShellPrincipal.liftBoost Fact.out e x.proj) (tr x).2⟩ : TotalSpace _ _) = x := by
    refine tr.injOn (by rw [tr.source_eq, hbase]; exact Set.mem_univ _)
      (by rw [tr.source_eq, hbase]; exact Set.mem_univ _) ?_
    change tr ⟨x.proj, _⟩ = tr x
    rw [AssociatedBundle.trivializationAt_mk (by
      rw [MassShellPrincipal.trivializationAt_eq, MassShellPrincipal.globalTriv_baseSet]
      exact Set.mem_univ _)]
    have h1 : (trivializationAt TauCeti.SU2 (MassShellPrincipal S m e) p₀
        ⟨x.proj, MassShellPrincipal.liftBoost Fact.out e x.proj⟩).2 = 1 := by
      change (MassShellPrincipal.globalTriv Fact.out e ⟨x.proj, _⟩).2 = 1; simp
    rw [h1, one_smul]; exact Prod.ext (tr.proj_toFun x (by rw [tr.source_eq, hbase]; simp)).symm rfl
  exact (TotalSpace.mk_inj.mp (hinj.trans (TotalSpace.eta x))).symm

private lemma contMDiff_assocTrivSnd [FiniteDimensional ℂ V] (e : Module.Basis (Fin 2) ℂ S)
    (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ)
    (hρ_diff : let _ := su2ChartedSpace
      ContMDiff (Unitary.model ℍ[ℝ]) 𝓘(ℝ, V →L[ℂ] V) ∞ (fun T : TauCeti.SU2 ↦ ρ T))
    (p₀ : MassShell S m e) : let _ := su2ChartedSpace
    let F := SU2RepFiber ρ hρ
    let E := AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) F
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      (fun x : ManifoldTotalSpace F E ↦
        (trivializationAt F E p₀ ((ManifoldTotalSpace.homeomorph F E).symm x)).2) := by
  have _ := associatedBundle_contMDiffVectorBundle (m := m) e ρ hρ hρ_diff; let _ := su2ChartedSpace
  let F := SU2RepFiber ρ hρ; let E := AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) F
  let tr := trivializationAt F E p₀
  have htr := ManifoldTotalSpace.contMDiffOn_trivialization (n := ∞) (IB := 𝓡 3) (IF := 𝓘(ℝ, F))
    (E := E) tr
  rw [show (ManifoldTotalSpace.homeomorph F E).symm ⁻¹' tr.source = Set.univ by
    rw [tr.source_eq, AssociatedBundle.baseSet_trivializationAt,
      MassShellPrincipal.trivializationAt_eq, MassShellPrincipal.globalTriv_baseSet]; rfl] at htr
  exact (contMDiff_snd (I := 𝓡 3) (J := 𝓘(ℝ, F))).comp (contMDiffOn_univ.mp htr)

/-- Fiberwise $\mathbb{C}$-linear action of $B \in \mathrm{SL}_2(\mathbb{C})$ on an associated
$\mathrm{SU}_2$-bundle over $X_m$. -/
noncomputable def assocFiberCLE (e : Module.Basis (Fin 2) ℂ S)
    (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MassShell S m e) :
    AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ hρ) p ≃L[ℂ]
      AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ hρ) (B • p) :=
  (AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
    (MassShellPrincipal.liftBoost Fact.out e p)).symm.trans
    (AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
      (MassShellPrincipal.leftMul B p (MassShellPrincipal.liftBoost Fact.out e p)))

@[simp] theorem assocFiberCLE_mk (e : Module.Basis (Fin 2) ℂ S)
    (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℂ) {p : MassShell S m e}
    (a : MassShellPrincipal S m e p) (v : SU2RepFiber ρ hρ) :
    assocFiberCLE e ρ hρ B p (AssociatedBundle.mk TauCeti.SU2 a v) =
      AssociatedBundle.mk TauCeti.SU2 (MassShellPrincipal.leftMul B p a) v := by
  dsimp only [assocFiberCLE, ContinuousLinearEquiv.trans_apply]
  rw [AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk,
    AssociatedBundle.mkContinuousLinearEquiv_apply, ← AssociatedBundle.mk_smul,
    ← MassShellPrincipal.leftMul_op_smul, PrincipalBundle.smul_division]

private lemma associatedBundle_mk_heq {e : Module.Basis (Fin 2) ℂ S}
    {p q : MassShell S m e} (hpq : p = q)
    (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ)
    (a : MassShellPrincipal S m e p) (b : MassShellPrincipal S m e q)
    (hval : a.val = b.val) (v : SU2RepFiber ρ hρ) :
    AssociatedBundle.mk TauCeti.SU2 a v ≍ AssociatedBundle.mk TauCeti.SU2 b v := by
  subst hpq
  exact heq_of_eq (congrArg (AssociatedBundle.mk TauCeti.SU2 · v)
    (MassShellPrincipal.val_injective hval))

/-- Equivariant left $\mathrm{SL}_2(\mathbb{C})$-bundle action on any associated
$\mathrm{SU}_2$-bundle over $X_m$. -/
noncomputable def assocBundleAction (e : Module.Basis (Fin 2) ℂ S)
    (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ) :
    EquivariantBundleAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ (SU2RepFiber ρ hρ)
      (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ hρ)) where
  fiberEquiv := assocFiberCLE e ρ hρ
  mk_fiberEquiv_one x w := by
    obtain ⟨a, v, rfl⟩ := AssociatedBundle.exists_mk w; rw [assocFiberCLE_mk]
    exact TotalSpace.ext (one_smul _ x)
      (associatedBundle_mk_heq (one_smul _ x) ρ hρ _ a (by simp) v)
  mk_fiberEquiv_mul B₁ B₂ x w := by
    obtain ⟨a, v, rfl⟩ := AssociatedBundle.exists_mk w
    rw [assocFiberCLE_mk, assocFiberCLE_mk, assocFiberCLE_mk]
    exact TotalSpace.ext (mul_smul B₁ B₂ x)
      (associatedBundle_mk_heq (mul_smul B₁ B₂ x) ρ hρ _ _ (by simp [mul_assoc]) v)
  continuous_totalSpace B := by
    let p₀ : MassShell S m e := ⟨massShellBasepoint m e, massShellBasepoint_mem_massShellSet m e⟩
    let tr := trivializationAt (SU2RepFiber ρ hρ)
      (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ hρ)) p₀
    have heq : (fun x : TotalSpace (SU2RepFiber ρ hρ)
          (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ hρ)) ↦
          (⟨B • x.proj, assocFiberCLE e ρ hρ B x.proj x.2⟩ : TotalSpace _ _)) =
        fun x ↦ TotalSpace.mk' (SU2RepFiber ρ hρ) (B • x.proj)
          (AssociatedBundle.mk TauCeti.SU2 (MassShellPrincipal.leftMul B x.proj
            (MassShellPrincipal.liftBoost Fact.out e x.proj)) (tr x).2) := funext fun x ↦ by
      nth_rw 1 [associatedBundle_eq_mk_liftBoost_snd e ρ hρ p₀ x, assocFiberCLE_mk]
    rw [heq]; refine Continuous.totalSpaceMk_associatedBundleMk ?_ ?_
    · exact ((MassShellPrincipal.totalSpaceHomeomorphSL2 m e).symm.continuous.comp
        ((continuous_const (y := B)).mul
          ((MassShell.contMDiff_boostSection e (n := 0)).continuous.comp
          (FiberBundle.continuous_proj _ _)))).congr fun x ↦
        MassShellPrincipal.totalVal_injective <| by
          dsimp only [Function.comp_def, Pi.mul_apply]
          rw [MassShellPrincipal.totalSpaceHomeomorphSL2_symm_apply,
            MassShellPrincipal.val_leftMul, MassShellPrincipal.val_liftBoost]
    · exact continuous_snd.comp ((continuousOn_univ.mp <| by
        simpa [show tr.source = Set.univ by
          rw [tr.source_eq, AssociatedBundle.baseSet_trivializationAt,
            MassShellPrincipal.trivializationAt_eq, MassShellPrincipal.globalTriv_baseSet]
          rfl] using tr.continuousOn))
end AssociatedAction

/-! ### 2. Smooth $\Gamma$-equivariant bundle isomorphisms -/

section BundleIsomorphisms
/-- Isomorphism of $\Gamma$-equivariant $C^\infty$ complex vector bundles over a smooth base $B$.
-/
structure SmoothEquivariantBundleEquiv (Γ : Type*) {EB : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [Group Γ] [MulAction Γ B]
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] (E₁ : B → Type*) (E₂ : B → Type*)
    [∀ p, AddCommGroup (E₁ p)] [∀ p, Module ℂ (E₁ p)] [∀ p, TopologicalSpace (E₁ p)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
    [∀ p, AddCommGroup (E₂ p)] [∀ p, Module ℂ (E₂ p)] [∀ p, TopologicalSpace (E₂ p)]
    [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
    (A₁ : EquivariantBundleAction Γ ℂ F₁ E₁) (A₂ : EquivariantBundleAction Γ ℂ F₂ E₂) where
  /-- Fiberwise continuous $\mathbb{C}$-linear equivalence $E_{1,p} \simeq_L E_{2,p}$. -/
  fiberEquiv (p : B) : E₁ p ≃L[ℂ] E₂ p
  /-- Smoothness of the induced forward map on `ManifoldTotalSpace`. -/
  contMDiff_toFun : ContMDiff (IB.prod 𝓘(ℝ, F₁)) (IB.prod 𝓘(ℝ, F₂)) ∞
    (fun x : ManifoldTotalSpace F₁ E₁ ↦ ManifoldTotalSpace.homeomorph F₂ E₂
      ⟨((ManifoldTotalSpace.homeomorph F₁ E₁).symm x).proj,
        fiberEquiv _ ((ManifoldTotalSpace.homeomorph F₁ E₁).symm x).2⟩)
  /-- Smoothness of the induced inverse map on `ManifoldTotalSpace`. -/
  contMDiff_invFun : ContMDiff (IB.prod 𝓘(ℝ, F₂)) (IB.prod 𝓘(ℝ, F₁)) ∞
    (fun x : ManifoldTotalSpace F₂ E₂ ↦ ManifoldTotalSpace.homeomorph F₁ E₁
      ⟨((ManifoldTotalSpace.homeomorph F₂ E₂).symm x).proj,
        (fiberEquiv _).symm ((ManifoldTotalSpace.homeomorph F₂ E₂).symm x).2⟩)
  /-- $\Gamma$-equivariance with respect to `A₁` and `A₂`. -/
  equivariant : ∀ (g : Γ) (p : B) (v : E₁ p),
    fiberEquiv (g • p) (A₁.fiberEquiv g p v) = A₂.fiberEquiv g p (fiberEquiv p v)

namespace SmoothEquivariantBundleEquiv
private lemma homeomorph_pair_eq {B F₁ F₂ : Type*} {E₁ : B → Type*} {E₂ : B → Type*}
    [TopologicalSpace (TotalSpace F₁ E₁)]
    (f : ∀ p, E₁ p → E₂ p) (x : TotalSpace F₁ E₁) :
    (⟨((ManifoldTotalSpace.homeomorph F₁ E₁).symm (ManifoldTotalSpace.homeomorph F₁ E₁ x)).proj,
      f _ ((ManifoldTotalSpace.homeomorph F₁ E₁).symm
        (ManifoldTotalSpace.homeomorph F₁ E₁ x)).2⟩ : TotalSpace F₂ E₂) =
      ⟨x.proj, f x.proj x.2⟩ := by
  have h := Homeomorph.symm_apply_apply (ManifoldTotalSpace.homeomorph F₁ E₁) x
  generalize (ManifoldTotalSpace.homeomorph F₁ E₁).symm (ManifoldTotalSpace.homeomorph F₁ E₁ x) = y
    at h; subst h; rfl

section Derived
variable {Γ EB HB B F₁ F₂ F₃ : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [Group Γ] [MulAction Γ B] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {E₁ : B → Type*} {E₂ : B → Type*} {E₃ : B → Type*}
  [∀ p, AddCommGroup (E₁ p)] [∀ p, Module ℂ (E₁ p)] [∀ p, TopologicalSpace (E₁ p)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [∀ p, AddCommGroup (E₂ p)] [∀ p, Module ℂ (E₂ p)] [∀ p, TopologicalSpace (E₂ p)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [∀ p, AddCommGroup (E₃ p)] [∀ p, Module ℂ (E₃ p)] [∀ p, TopologicalSpace (E₃ p)]
  [TopologicalSpace (TotalSpace F₃ E₃)] [FiberBundle F₃ E₃]
  {A₁ : EquivariantBundleAction Γ ℂ F₁ E₁} {A₂ : EquivariantBundleAction Γ ℂ F₂ E₂}
  {A₃ : EquivariantBundleAction Γ ℂ F₃ E₃}

/-- Induced $C^\infty$ diffeomorphism between `ManifoldTotalSpace F₁ E₁` and
`ManifoldTotalSpace F₂ E₂`. -/
noncomputable def totalSpaceDiffeomorph (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂) :
    ManifoldTotalSpace F₁ E₁ ≃ₘ^∞⟮IB.prod 𝓘(ℝ, F₁), IB.prod 𝓘(ℝ, F₂)⟯
      ManifoldTotalSpace F₂ E₂ where
  toFun x := ManifoldTotalSpace.homeomorph F₂ E₂
    ⟨((ManifoldTotalSpace.homeomorph F₁ E₁).symm x).proj,
      Φ.fiberEquiv _ ((ManifoldTotalSpace.homeomorph F₁ E₁).symm x).2⟩
  invFun y := ManifoldTotalSpace.homeomorph F₁ E₁
    ⟨((ManifoldTotalSpace.homeomorph F₂ E₂).symm y).proj,
      (Φ.fiberEquiv _).symm ((ManifoldTotalSpace.homeomorph F₂ E₂).symm y).2⟩
  left_inv x := by
    obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph F₁ E₁).surjective x
    refine congrArg (ManifoldTotalSpace.homeomorph F₁ E₁) ?_; dsimp only
    rw [homeomorph_pair_eq (fun p v ↦ (Φ.fiberEquiv p).symm v)]; dsimp only
    rw [homeomorph_pair_eq (fun p v ↦ (Φ.fiberEquiv p).symm (Φ.fiberEquiv p v))]
    exact TotalSpace.ext rfl (heq_of_eq ((Φ.fiberEquiv z.proj).symm_apply_apply z.2))
  right_inv y := by
    obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph F₂ E₂).surjective y
    refine congrArg (ManifoldTotalSpace.homeomorph F₂ E₂) ?_; dsimp only
    rw [homeomorph_pair_eq (fun p v ↦ Φ.fiberEquiv p v)]; dsimp only
    rw [homeomorph_pair_eq (fun p v ↦ Φ.fiberEquiv p ((Φ.fiberEquiv p).symm v))]
    exact TotalSpace.ext rfl (heq_of_eq ((Φ.fiberEquiv z.proj).apply_symm_apply z.2))
  contMDiff_toFun := Φ.contMDiff_toFun; contMDiff_invFun := Φ.contMDiff_invFun

@[simp] theorem totalSpaceDiffeomorph_apply (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    (x : ManifoldTotalSpace F₁ E₁) :
    Φ.totalSpaceDiffeomorph x = ManifoldTotalSpace.homeomorph F₂ E₂
      ⟨((ManifoldTotalSpace.homeomorph F₁ E₁).symm x).proj,
        Φ.fiberEquiv _ ((ManifoldTotalSpace.homeomorph F₁ E₁).symm x).2⟩ := by rfl

@[simp] theorem totalSpaceDiffeomorph_symm_apply (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    (y : ManifoldTotalSpace F₂ E₂) :
    Φ.totalSpaceDiffeomorph.symm y = ManifoldTotalSpace.homeomorph F₁ E₁
      ⟨((ManifoldTotalSpace.homeomorph F₂ E₂).symm y).proj,
        (Φ.fiberEquiv _).symm ((ManifoldTotalSpace.homeomorph F₂ E₂).symm y).2⟩ := by rfl

/-- Induced total-space homeomorphism `TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂`. -/
noncomputable def totalSpaceHomeomorph (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂) :
    TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂ :=
  (ManifoldTotalSpace.homeomorph F₁ E₁).trans
    (Φ.totalSpaceDiffeomorph.toHomeomorph.trans (ManifoldTotalSpace.homeomorph F₂ E₂).symm)
@[simp] theorem totalSpaceHomeomorph_apply (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    (x : TotalSpace F₁ E₁) : Φ.totalSpaceHomeomorph x = ⟨x.proj, Φ.fiberEquiv x.proj x.2⟩ := by
  change (ManifoldTotalSpace.homeomorph F₂ E₂).symm
    (Φ.totalSpaceDiffeomorph (ManifoldTotalSpace.homeomorph F₁ E₁ x)) = _
  rw [totalSpaceDiffeomorph_apply, homeomorph_pair_eq (fun p v ↦ Φ.fiberEquiv p v),
    Homeomorph.symm_apply_apply]
@[simp] theorem totalSpaceHomeomorph_symm_apply (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    (y : TotalSpace F₂ E₂) :
    Φ.totalSpaceHomeomorph.symm y = ⟨y.proj, (Φ.fiberEquiv y.proj).symm y.2⟩ := by
  change (ManifoldTotalSpace.homeomorph F₁ E₁).symm
    (Φ.totalSpaceDiffeomorph.symm (ManifoldTotalSpace.homeomorph F₂ E₂ y)) = _
  rw [totalSpaceDiffeomorph_symm_apply, homeomorph_pair_eq (fun p v ↦ (Φ.fiberEquiv p).symm v),
    Homeomorph.symm_apply_apply]
theorem totalSpaceEquivariant (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂) (g : Γ)
    (x : TotalSpace F₁ E₁) : Φ.totalSpaceHomeomorph (A₁.totalSpaceHomeomorph g x) =
      A₂.totalSpaceHomeomorph g (Φ.totalSpaceHomeomorph x) := by
  rw [Φ.totalSpaceHomeomorph_apply, EquivariantBundleAction.totalSpaceHomeomorph_apply,
    EquivariantBundleAction.totalSpaceHomeomorph_apply, Φ.totalSpaceHomeomorph_apply]
  exact TotalSpace.ext rfl (heq_of_eq (Φ.equivariant g x.proj x.2))

/-- Inverse equivariant smooth bundle isomorphism. -/
noncomputable def symm (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂) :
    SmoothEquivariantBundleEquiv Γ IB E₂ E₁ A₂ A₁ where
  fiberEquiv p := (Φ.fiberEquiv p).symm
  contMDiff_toFun := Φ.contMDiff_invFun; contMDiff_invFun := Φ.contMDiff_toFun
  equivariant g p w := (Φ.fiberEquiv (g • p)).injective <| by
    rw [ContinuousLinearEquiv.apply_symm_apply, Φ.equivariant,
      ContinuousLinearEquiv.apply_symm_apply]

/-- Composition of equivariant smooth bundle isomorphisms. -/
noncomputable def trans (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    (Ψ : SmoothEquivariantBundleEquiv Γ IB E₂ E₃ A₂ A₃) :
    SmoothEquivariantBundleEquiv Γ IB E₁ E₃ A₁ A₃ where
  fiberEquiv p := (Φ.fiberEquiv p).trans (Ψ.fiberEquiv p)
  contMDiff_toFun := (Ψ.contMDiff_toFun.comp Φ.contMDiff_toFun).congr fun x ↦ by
    obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph F₁ E₁).surjective x
    refine congrArg (ManifoldTotalSpace.homeomorph F₃ E₃) ?_; dsimp only [Function.comp_def]
    rw [homeomorph_pair_eq (fun p v ↦ Ψ.fiberEquiv p v)]; rfl
  contMDiff_invFun := (Φ.contMDiff_invFun.comp Ψ.contMDiff_invFun).congr fun z ↦ by
    obtain ⟨w, rfl⟩ := (ManifoldTotalSpace.homeomorph F₃ E₃).surjective z
    refine congrArg (ManifoldTotalSpace.homeomorph F₁ E₁) ?_; dsimp only [Function.comp_def]
    rw [homeomorph_pair_eq (fun p v ↦ (Φ.fiberEquiv p).symm v)]; rfl
  equivariant g p v := by
    simp only [ContinuousLinearEquiv.trans_apply, Φ.equivariant, Ψ.equivariant]

/-- Induced $\mathbb{C}$-linear equivalence on global sections. -/
noncomputable def sectionEquiv (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂) :
    (∀ p, E₁ p) ≃ₗ[ℂ] (∀ p, E₂ p) where
  toFun s p := Φ.fiberEquiv p (s p); invFun t p := (Φ.fiberEquiv p).symm (t p)
  map_add' s₁ s₂ := funext fun p ↦ (Φ.fiberEquiv p).map_add (s₁ p) (s₂ p)
  map_smul' c s := funext fun p ↦ (Φ.fiberEquiv p).map_smul c (s p)
  left_inv s := funext fun p ↦ (Φ.fiberEquiv p).symm_apply_apply (s p)
  right_inv t := funext fun p ↦ (Φ.fiberEquiv p).apply_symm_apply (t p)
@[simp] theorem sectionEquiv_apply (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    (s : ∀ p, E₁ p) (p : B) : Φ.sectionEquiv s p = Φ.fiberEquiv p (s p) := by rfl
theorem continuous_sectionEquiv_iff (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    (s : ∀ p, E₁ p) :
    (Continuous fun p ↦ TotalSpace.mk' F₂ p (Φ.sectionEquiv s p)) ↔
      Continuous fun p ↦ TotalSpace.mk' F₁ p (s p) :=
  ⟨fun h ↦ (Φ.totalSpaceHomeomorph.symm.continuous.comp h).congr fun p ↦ by simp,
   fun h ↦ (Φ.totalSpaceHomeomorph.continuous.comp h).congr fun p ↦ by simp⟩
theorem isEquivariantSection_sectionEquiv_iff (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    (s : ∀ p, E₁ p) : A₂.IsEquivariantSection (Φ.sectionEquiv s) ↔ A₁.IsEquivariantSection s := by
  simp only [EquivariantBundleAction.isEquivariantSection_iff, sectionEquiv_apply]
  exact ⟨fun h g p ↦ (Φ.fiberEquiv (g • p)).injective (by rw [Φ.equivariant, h g p]),
    fun h g p ↦ by rw [← Φ.equivariant, h g p]⟩
theorem contMDiff_sectionEquiv_iff (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    (s : ∀ p, E₁ p) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F₂)) ∞ (fun p ↦ TotalSpace.mk' F₂ p (Φ.sectionEquiv s p)) ↔
      ContMDiff IB (IB.prod 𝓘(ℝ, F₁)) ∞ (fun p ↦ TotalSpace.mk' F₁ p (s p)) := by
  constructor
  · intro h
    refine ((ManifoldTotalSpace.contMDiff_homeomorph_symm ∞ F₁ E₁ IB).comp
      (Φ.totalSpaceDiffeomorph.symm.contMDiff.comp
        ((ManifoldTotalSpace.contMDiff_homeomorph ∞ F₂ E₂ IB).comp h))).congr fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [totalSpaceDiffeomorph_symm_apply, homeomorph_pair_eq (fun q v ↦ (Φ.fiberEquiv q).symm v),
      Homeomorph.symm_apply_apply]
    exact TotalSpace.ext rfl (heq_of_eq ((Φ.fiberEquiv p).symm_apply_apply (s p)).symm)
  · intro h
    refine ((ManifoldTotalSpace.contMDiff_homeomorph_symm ∞ F₂ E₂ IB).comp
      (Φ.totalSpaceDiffeomorph.contMDiff.comp
        ((ManifoldTotalSpace.contMDiff_homeomorph ∞ F₁ E₁ IB).comp h))).congr fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [totalSpaceDiffeomorph_apply, homeomorph_pair_eq (fun q v ↦ Φ.fiberEquiv q v),
      Homeomorph.symm_apply_apply]; rfl

/-- Induced $\mathbb{R}$-linear equivalence on $C^\infty$ sections. -/
noncomputable def contMDiffSectionEquiv (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    [∀ p, Module ℝ (E₁ p)] [∀ p, IsScalarTower ℝ ℂ (E₁ p)] [VectorBundle ℝ F₁ E₁]
    [∀ p, Module ℝ (E₂ p)] [∀ p, IsScalarTower ℝ ℂ (E₂ p)] [VectorBundle ℝ F₂ E₂] :
    Cₛ^∞⟮IB; F₁, E₁⟯ ≃ₗ[ℝ] Cₛ^∞⟮IB; F₂, E₂⟯ where
  toFun s := ContMDiffSection.mk (Φ.sectionEquiv s)
    ((Φ.contMDiff_sectionEquiv_iff s).mpr s.contMDiff)
  invFun t := ContMDiffSection.mk (Φ.sectionEquiv.symm t)
    ((Φ.symm.contMDiff_sectionEquiv_iff t).mpr t.contMDiff)
  map_add' _ _ := ContMDiffSection.ext fun p ↦ (Φ.fiberEquiv p).map_add _ _
  map_smul' r s := ContMDiffSection.ext fun p ↦
    ((Φ.fiberEquiv p : E₁ p →L[ℂ] E₂ p).restrictScalars ℝ).map_smul r (s p)
  left_inv s := ContMDiffSection.ext fun p ↦ (Φ.fiberEquiv p).symm_apply_apply (s p)
  right_inv t := ContMDiffSection.ext fun p ↦ (Φ.fiberEquiv p).apply_symm_apply (t p)
@[simp] theorem contMDiffSectionEquiv_apply (Φ : SmoothEquivariantBundleEquiv Γ IB E₁ E₂ A₁ A₂)
    [∀ p, Module ℝ (E₁ p)] [∀ p, IsScalarTower ℝ ℂ (E₁ p)] [VectorBundle ℝ F₁ E₁]
    [∀ p, Module ℝ (E₂ p)] [∀ p, IsScalarTower ℝ ℂ (E₂ p)] [VectorBundle ℝ F₂ E₂]
    (s : Cₛ^∞⟮IB; F₁, E₁⟯) (p : B) : Φ.contMDiffSectionEquiv s p = Φ.fiberEquiv p (s p) := by
  simp [contMDiffSectionEquiv]
end Derived
end SmoothEquivariantBundleEquiv
end BundleIsomorphisms

/-! ### 3. `Theorem \ref{SSS}` and `Corollary \ref{dirac}` -/

section TheoremSSSAndDirac
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)] {m : ℝ} [Fact (0 < m)]

/-- Image of $\mathfrak{S}_+$ under $\tau(a)$ for $a \in \mathrm{MassShellPrincipal}_p$ lies in
$\mathfrak{B}_{m,p}$. -/
theorem sl2DiracRep_mem_diracFiber (e : Module.Basis (Fin 2) ℂ S)
    {p : MassShell S m e} (a : MassShellPrincipal S m e p) (Ψ : diracPlusSubspace e) :
    sl2DiracRep e a.val • (Ψ : DiracSpinorSpace S) ∈ diracFiber e p := by
  let _ := sl2DiracDistribMulAction e
  have hmem := diracFiber_isEquivariantFiberFamily e a.val _
    (by rw [diracFiber_basepoint_eq (Fact.out : 0 < m).ne' e]; exact Ψ.2)
  have hp : a.val • (⟨massShellBasepoint m e, massShellBasepoint_mem_massShellSet m e⟩ :
      MassShell S m e) = p := MassShell.ext a.smul_basepoint
  rwa [sl2DiracDistribMulAction_smul_def, hp] at hmem

private noncomputable def diracPlusToDiracFiberCLE (e : Module.Basis (Fin 2) ℂ S)
    (p : MassShell S m e) :
    SU2RepFiber (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e) ≃L[ℂ]
      DiracBundle S m e p where
  toFun Ψ := ⟨sl2DiracRep e (MassShellPrincipal.liftBoost Fact.out e p).val •
      (Ψ.val : DiracSpinorSpace S),
    sl2DiracRep_mem_diracFiber e (MassShellPrincipal.liftBoost Fact.out e p) Ψ.val⟩
  invFun Φ := ⟨⟨sl2DiracRep e (MassShell.boostSection Fact.out e p)⁻¹ • Φ.val, by
    let _ := sl2DiracDistribMulAction e
    rw [← diracFiber_basepoint_eq (Fact.out : 0 < m).ne' e, ← sl2DiracDistribMulAction_smul_def e]
    exact (diracFiber_isEquivariantFiberFamily e).inv_smul_mem_of_mem
      (MassShell.boostSection Fact.out e p) _
      ((boost_smul_basepoint_eq Fact.out e p).symm ▸ Φ.mem)⟩⟩
  map_add' _ _ := DiracBundle.val_injective (smul_add _ _ _)
  map_smul' c _ := DiracBundle.val_injective ((sl2DiracRep e _).toLinearEquiv.map_smul c _)
  left_inv _ := SU2RepFiber.val_injective <| Subtype.ext <| by simp [← mul_smul]
  right_inv _ := DiracBundle.val_injective <| by simp [← mul_smul]
  continuous_toFun := DiracBundle.isEmbedding_val.continuous_iff.mpr <|
    ((sl2DiracCLM e (MassShellPrincipal.liftBoost Fact.out e p).val).continuous.comp <|
      (diracPlusSubspace e).subtypeL.continuous.comp
        (SU2RepFiber.valCLE _ _).continuous).congr fun Ψ ↦ by
      simp [sl2DiracCLM_apply]
  continuous_invFun := continuous_induced_rng.mpr <| continuous_induced_rng.mpr <|
    ((sl2DiracCLM e (MassShell.boostSection Fact.out e p)⁻¹).continuous.comp
      DiracBundle.isEmbedding_val.continuous).congr fun Φ ↦ by
      simp [sl2DiracCLM_apply]

@[simp] private lemma diracPlusToDiracFiberCLE_apply_val (e : Module.Basis (Fin 2) ℂ S)
    (p : MassShell S m e)
    (Ψ : SU2RepFiber (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e)) :
    (diracPlusToDiracFiberCLE e p Ψ).val =
      sl2DiracRep e (MassShellPrincipal.liftBoost Fact.out e p).val •
        (Ψ.val : DiracSpinorSpace S) := rfl

@[simp] private lemma diracPlusToDiracFiberCLE_symm_apply_val (e : Module.Basis (Fin 2) ℂ S)
    (p : MassShell S m e) (Φ : DiracBundle S m e p) :
    ((diracPlusToDiracFiberCLE e p).symm Φ).val.1 =
      sl2DiracRep e (MassShell.boostSection Fact.out e p)⁻¹ • Φ.val := rfl

private lemma diracAssociated_fiber_mk (e : Module.Basis (Fin 2) ℂ S) {p : MassShell S m e}
    (a : MassShellPrincipal S m e p) (Ψ : diracPlusSubspace e) :
    let _ := finite_diracPlus_db e
    (((AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
      (MassShellPrincipal.liftBoost Fact.out e p)).symm.trans (diracPlusToDiracFiberCLE e p))
      (AssociatedBundle.mk TauCeti.SU2 a ⟨Ψ⟩)).val =
      sl2DiracRep e a.val • (Ψ : DiracSpinorSpace S) := by
  let _ := finite_diracPlus_db e
  rw [ContinuousLinearEquiv.trans_apply, AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk,
    diracPlusToDiracFiberCLE_apply_val, SU2RepFiber.val_su2_smul, su2DiracPlusContRep_apply,
    coe_su2DiracPlusRep_smul, MassShellPrincipal.division_liftBoost_eq_su2Factor,
    MassShellPrincipal.val_liftBoost, ← mul_smul, ← map_mul,
    MassShellPrincipal.boostSection_mul_toSL_su2Factor]

private lemma contMDiff_diracAssociatedToDiracBundle (e : Module.Basis (Fin 2) ℂ S) :
    let _ := finite_diracPlus_db e
    let E := AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
      (SU2RepFiber (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e))
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, SU2RepFiber (su2DiracPlusContRep e)
        (continuous_su2DiracPlusContRep e))) ((𝓡 3).prod 𝓘(ℝ, Fin 2 → ℂ)) ∞
      (fun x : ManifoldTotalSpace (SU2RepFiber (su2DiracPlusContRep e)
          (continuous_su2DiracPlusContRep e)) E ↦
        ManifoldTotalSpace.homeomorph (Fin 2 → ℂ) (DiracBundle S m e)
          ⟨((ManifoldTotalSpace.homeomorph _ E).symm x).proj,
            ((AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
              (MassShellPrincipal.liftBoost Fact.out e _)).symm.trans
              (diracPlusToDiracFiberCLE e _))
              ((ManifoldTotalSpace.homeomorph _ E).symm x).2⟩) := by
  let _ := finite_diracPlus_db e
  have _ := associatedBundle_contMDiffVectorBundle (m := m) e (su2DiracPlusContRep e)
    (continuous_su2DiracPlusContRep e) (contMDiff_su2DiracPlusContRep e)
  let _ := su2ChartedSpace
  let F := SU2RepFiber (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e)
  let E := AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) F
  let p₀ : MassShell S m e := ⟨massShellBasepoint m e, massShellBasepoint_mem_massShellSet m e⟩
  let tr := trivializationAt F E p₀
  have hval (x : ManifoldTotalSpace F E) :
      ((AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
        (MassShellPrincipal.liftBoost Fact.out e
          ((ManifoldTotalSpace.homeomorph F E).symm x).proj)).symm
        ((ManifoldTotalSpace.homeomorph F E).symm x).2) =
        (tr ((ManifoldTotalSpace.homeomorph F E).symm x)).2 := by
    nth_rw 1 [associatedBundle_eq_mk_liftBoost_snd e (su2DiracPlusContRep e)
      (continuous_su2DiracPlusContRep e) p₀ ((ManifoldTotalSpace.homeomorph F E).symm x)]
    rw [AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk, PrincipalBundle.division_self,
      one_smul]
  refine (ManifoldTotalSpace.contMDiff_homeomorph ∞ (Fin 2 → ℂ) (DiracBundle S m e) (𝓡 3)).comp
    ((DiracBundle.contMDiff_iff_comp_inclusion (m := m) e).mpr ?_)
  have heq : DiracBundle.inclusion S m e ∘ (fun x : ManifoldTotalSpace F E ↦
        (⟨((ManifoldTotalSpace.homeomorph F E).symm x).proj,
          ((AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
            (MassShellPrincipal.liftBoost Fact.out e _)).symm.trans (diracPlusToDiracFiberCLE e _))
            ((ManifoldTotalSpace.homeomorph F E).symm x).2⟩ : TotalSpace _ _)) =
      fun x ↦ TotalSpace.mk' (DiracSpinorSpace S) ((ManifoldTotalSpace.homeomorph F E).symm x).proj
        ((sl2DiracCLM e (MassShell.boostSection Fact.out e
          ((ManifoldTotalSpace.homeomorph F E).symm x).proj)).restrictScalars ℝ
          ((((diracPlusSubspace e).subtypeL.comp
            (SU2RepFiber.valCLE _ _).toContinuousLinearMap).restrictScalars ℝ)
            (tr ((ManifoldTotalSpace.homeomorph F E).symm x)).2)) := funext fun x ↦ by
    refine TotalSpace.ext (DiracBundle.inclusion_proj _) <| heq_of_eq ?_
    dsimp only [Function.comp_def, ContinuousLinearEquiv.trans_apply]
    rw [DiracBundle.inclusion_snd, diracPlusToDiracFiberCLE_apply_val, hval x]
    simp [sl2DiracCLM_apply]
  rw [heq]; refine fun _ ↦ Bundle.contMDiffAt_totalSpace_iff.mpr ⟨(ManifoldTotalSpace.contMDiff_proj
    ∞ F E (𝓡 3) 𝓘(ℝ, F)).contMDiffAt, ?_⟩
  have hproj := ManifoldTotalSpace.contMDiff_proj ∞ F E (𝓡 3) 𝓘(ℝ, F)
  have hsnd := contMDiff_assocTrivSnd e (su2DiracPlusContRep e)
    (continuous_su2DiracPlusContRep e) (contMDiff_su2DiracPlusContRep e) p₀
  have hclm := (((ContinuousLinearMap.restrictScalarsIsometry ℂ (DiracSpinorSpace S)
    (DiracSpinorSpace S) ℝ ℝ).toContinuousLinearMap.contDiff.contMDiff.comp
    (contMDiff_sl2DiracCLM e)).comp ((MassShell.contMDiff_boostSection e).comp hproj))
  exact (hclm.clm_apply ((((diracPlusSubspace e).subtypeL.comp
    (SU2RepFiber.valCLE _ _).toContinuousLinearMap).restrictScalars ℝ).contDiff.contMDiff.comp
    hsnd)).contMDiffAt

private noncomputable def diracLiftMap (e : Module.Basis (Fin 2) ℂ S) :
    (Fin 2 → ℂ) →L[ℝ] SU2RepFiber (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e) :=
  ((SU2RepFiber.valCLE _ _).symm.toContinuousLinearMap.comp
    ((diracPlusEquivSpinorCLE e).symm.toContinuousLinearMap.comp
      e.equivFun.symm.toLinearMap.toContinuousLinearMap)).restrictScalars ℝ

private lemma contMDiff_diracBundleToDiracAssociated (e : Module.Basis (Fin 2) ℂ S) :
    let _ := finite_diracPlus_db e
    let F := SU2RepFiber (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e)
    let E := AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) F
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 2 → ℂ)) ((𝓡 3).prod 𝓘(ℝ, F)) ∞
      (fun y : ManifoldTotalSpace (Fin 2 → ℂ) (DiracBundle S m e) ↦
        ManifoldTotalSpace.homeomorph F E
          ⟨((ManifoldTotalSpace.homeomorph (Fin 2 → ℂ) (DiracBundle S m e)).symm y).proj,
            (((AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
              (MassShellPrincipal.liftBoost Fact.out e _)).symm.trans
              (diracPlusToDiracFiberCLE e _)).symm
              ((ManifoldTotalSpace.homeomorph (Fin 2 → ℂ) (DiracBundle S m e)).symm y).2)⟩) := by
  dsimp only; let _ := finite_diracPlus_db e
  have _ := associatedBundle_contMDiffVectorBundle (m := m) e (su2DiracPlusContRep e)
    (continuous_su2DiracPlusContRep e) (contMDiff_su2DiracPlusContRep e)
  let _ := su2ChartedSpace; have _ := su2IsManifold; have _ := su2LieGroup
  have _ := MassShellPrincipal.contMDiffFiberBundle (S := S) (m := m) e (n := ∞)
  have _ := SU2RepFiber.contMDiffSMul_su2RepFiber_of_contMDiff (su2DiracPlusContRep e)
    (continuous_su2DiracPlusContRep e) (contMDiff_su2DiracPlusContRep e)
  let _ := sl2LieGroupReal (n := ∞)
  let F := SU2RepFiber (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e)
  let E := AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) F
  let liftMap := diracLiftMap e
  let trD := DiracBundle.globalTriv (Fact.out : 0 < m) e
  have _ : MemTrivializationAtlas trD := ⟨DiracBundle.mem_trivializationAtlas_iff.mpr rfl⟩
  have heq : (fun y : ManifoldTotalSpace (Fin 2 → ℂ) (DiracBundle S m e) ↦
        ManifoldTotalSpace.homeomorph F E
          ⟨((ManifoldTotalSpace.homeomorph (Fin 2 → ℂ) (DiracBundle S m e)).symm y).proj,
            (((AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
              (MassShellPrincipal.liftBoost Fact.out e _)).symm.trans
              (diracPlusToDiracFiberCLE e _)).symm
              ((ManifoldTotalSpace.homeomorph (Fin 2 → ℂ) (DiracBundle S m e)).symm y).2)⟩) =
      fun y ↦ ManifoldTotalSpace.homeomorph F E
        ⟨((ManifoldTotalSpace.homeomorph _ (DiracBundle S m e)).symm y).proj,
          AssociatedBundle.mk TauCeti.SU2 (MassShellPrincipal.liftBoost Fact.out e _)
            (liftMap (trD ((ManifoldTotalSpace.homeomorph _ (DiracBundle S m e)).symm y)).2)⟩ := by
    funext y
    refine congrArg (ManifoldTotalSpace.homeomorph F E) (TotalSpace.ext rfl (heq_of_eq ?_))
    dsimp only; simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
      AssociatedBundle.mkContinuousLinearEquiv_apply]
    refine congrArg (AssociatedBundle.mk TauCeti.SU2 _)
      (SU2RepFiber.val_injective ((diracPlusEquivSpinor e).injective ?_))
    dsimp only [liftMap, diracLiftMap]; rw [ContinuousLinearMap.coe_restrictScalars']
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      SU2RepFiber.valCLE_symm_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe]
    rw [diracPlusEquivSpinor_apply, SU2RepFiber.valCLE_symm_apply]; dsimp only
    rw [← diracPlusEquivSpinorCLE_apply, (diracPlusEquivSpinorCLE e).apply_symm_apply,
      DiracBundle.globalTriv_apply, e.equivFun.symm_apply_apply,
      diracPlusToDiracFiberCLE_symm_apply_val]
  have hp : ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 2 → ℂ)) ((𝓡 3).prod (Unitary.model ℍ[ℝ])) ∞
      fun y : ManifoldTotalSpace (Fin 2 → ℂ) (DiracBundle S m e) ↦
        ManifoldTotalSpace.homeomorph TauCeti.SU2 (MassShellPrincipal S m e)
          ⟨((ManifoldTotalSpace.homeomorph _ (DiracBundle S m e)).symm y).proj,
            MassShellPrincipal.liftBoost Fact.out e _⟩ :=
    ((MassShellPrincipal.manifoldTotalSpaceDiffeomorphSL2 (m := m) e).symm.contMDiff.comp
      ((MassShell.contMDiff_boostSection e).comp
        (ManifoldTotalSpace.contMDiff_proj ∞ _ (DiracBundle S m e) (𝓡 3) _))).congr fun y ↦ by
      dsimp only [Function.comp_def]
      rw [MassShellPrincipal.manifoldTotalSpaceDiffeomorphSL2_symm_apply]
      refine congrArg (ManifoldTotalSpace.homeomorph TauCeti.SU2 (MassShellPrincipal S m e))
        (MassShellPrincipal.totalVal_injective ?_)
      dsimp only
      rw [MassShellPrincipal.totalSpaceHomeomorphSL2_symm_apply]
      exact MassShellPrincipal.val_liftBoost Fact.out e _
  have htrD := ManifoldTotalSpace.contMDiffOn_trivialization (n := ∞) (IB := 𝓡 3)
    (IF := 𝓘(ℝ, Fin 2 → ℂ)) (E := DiracBundle S m e) trD
  rw [show (ManifoldTotalSpace.homeomorph _ (DiracBundle S m e)).symm ⁻¹' trD.source = Set.univ by
    rw [trD.source_eq, DiracBundle.globalTriv_baseSet]; rfl] at htrD
  have hv := (liftMap.contDiff.contMDiff.of_le le_top).comp <|
    (contMDiff_snd (I := 𝓡 3) (J := 𝓘(ℝ, Fin 2 → ℂ))).comp (contMDiffOn_univ.mp htrD)
  rw [heq]; exact hp.totalSpaceMk_associatedBundleMk hv

/-- **Theorem `\ref{SSS}`**: isomorphism of $\mathrm{SL}_2(\mathbb{C})$-equivariant smooth
complex vector bundles $\mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} \mathfrak{S}_+ \simeq
\mathfrak{B}_m$ sending $[A, \Psi] \mapsto (A p_0, \tau(A)\Psi)$. -/
noncomputable def diracAssociatedEquivDiracBundle (e : Module.Basis (Fin 2) ℂ S) :
    let _ := finite_diracPlus_db e
    SmoothEquivariantBundleEquiv (Matrix.SpecialLinearGroup (Fin 2) ℂ) (𝓡 3)
      (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
        (SU2RepFiber (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e)))
      (DiracBundle S m e)
      (assocBundleAction e (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e))
      (DiracBundle.diracBundleAction e) := by
  let _ := finite_diracPlus_db e
  refine {
    fiberEquiv := fun p ↦ (AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
      (MassShellPrincipal.liftBoost Fact.out e p)).symm.trans (diracPlusToDiracFiberCLE e p)
    contMDiff_toFun := contMDiff_diracAssociatedToDiracBundle e
    contMDiff_invFun := contMDiff_diracBundleToDiracAssociated e
    equivariant := fun B p x ↦ ?_ }
  obtain ⟨a, ⟨Ψ⟩, rfl⟩ := AssociatedBundle.exists_mk x
  dsimp only [assocBundleAction]; rw [assocFiberCLE_mk]
  exact DiracBundle.val_injective <| by
    rw [diracAssociated_fiber_mk, DiracBundle.diracBundleAction_fiberEquiv_apply,
      diracAssociated_fiber_mk]
    simp [map_mul, mul_smul]

theorem diracAssociatedEquivDiracBundle_mk (e : Module.Basis (Fin 2) ℂ S)
    {p : MassShell S m e} (a : MassShellPrincipal S m e p) (Ψ : diracPlusSubspace e) :
    ((diracAssociatedEquivDiracBundle e).fiberEquiv p
      (AssociatedBundle.mk TauCeti.SU2 a ⟨Ψ⟩)).val =
      sl2DiracRep e a.val • (Ψ : DiracSpinorSpace S) :=
  diracAssociated_fiber_mk e a Ψ

theorem diracAssociatedEquivDiracBundle_symm_mk_val (e : Module.Basis (Fin 2) ℂ S)
    {p : MassShell S m e} (a : MassShellPrincipal S m e p) (Ψ : diracPlusSubspace e) :
    (diracAssociatedEquivDiracBundle e).symm.fiberEquiv p
      ⟨sl2DiracRep e a.val • (Ψ : DiracSpinorSpace S), sl2DiracRep_mem_diracFiber e a Ψ⟩ =
      AssociatedBundle.mk TauCeti.SU2 a ⟨Ψ⟩ := by
  dsimp only [SmoothEquivariantBundleEquiv.symm]
  apply ((diracAssociatedEquivDiracBundle e).fiberEquiv p).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact DiracBundle.val_injective (diracAssociatedEquivDiracBundle_mk e a Ψ).symm

/-- Functoriality of associated $\mathrm{SU}_2$-bundles under smooth $\mathrm{SU}_2$-intertwiners.
-/
noncomputable def assocEquivOfRepEquiv (e : Module.Basis (Fin 2) ℂ S)
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    (ρ₁ : ContRepresentation ℂ TauCeti.SU2 V₁) (h₁ : Continuous ρ₁)
    (ρ₂ : ContRepresentation ℂ TauCeti.SU2 V₂) (h₂ : Continuous ρ₂) (φ : ρ₁.Equiv ρ₂) :
    SmoothEquivariantBundleEquiv (Matrix.SpecialLinearGroup (Fin 2) ℂ) (𝓡 3)
      (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ₁ h₁))
      (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ₂ h₂))
      (assocBundleAction e ρ₁ h₁) (assocBundleAction e ρ₂ h₂) :=
  let φF : SU2RepFiber ρ₁ h₁ ≃L[ℂ] SU2RepFiber ρ₂ h₂ := (SU2RepFiber.valCLE ρ₁ h₁).trans
    (φ.toContinuousLinearEquiv.trans (SU2RepFiber.valCLE ρ₂ h₂).symm)
  have hφ_eq (T : TauCeti.SU2) (v : SU2RepFiber ρ₁ h₁) : φF (T • v) = T • φF v :=
    SU2RepFiber.val_injective <| by
      simpa [φF] using DFunLike.congr_fun (φ.isIntertwining T) v.val
  let φD : SU2RepFiber ρ₁ h₁ ≃ₘ^∞⟮𝓘(ℝ, SU2RepFiber ρ₁ h₁), 𝓘(ℝ, SU2RepFiber ρ₂ h₂)⟯
      SU2RepFiber ρ₂ h₂ :=
    { toEquiv := φF.toEquiv
      contMDiff_toFun :=
        (φF.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.of_le le_top
      contMDiff_invFun :=
        (φF.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.of_le le_top }
  let d := TauCeti.AssociatedBundle.diffeomorph (IB := 𝓡 3) (P := MassShellPrincipal S m e) φD hφ_eq
  have hfib (p : MassShell S m e) (a : MassShellPrincipal S m e p) (v : SU2RepFiber ρ₁ h₁) :
      ((AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
        (MassShellPrincipal.liftBoost Fact.out e p)).symm.trans (φF.trans
          (AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
            (MassShellPrincipal.liftBoost Fact.out e p)))) (AssociatedBundle.mk TauCeti.SU2 a v) =
        AssociatedBundle.mk TauCeti.SU2 a (φF v) := by
    rw [ContinuousLinearEquiv.trans_apply, AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk,
      ContinuousLinearEquiv.trans_apply, AssociatedBundle.mkContinuousLinearEquiv_apply, hφ_eq,
      ← AssociatedBundle.mk_smul, PrincipalBundle.smul_division]
  { fiberEquiv := fun p ↦ (AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
      (MassShellPrincipal.liftBoost Fact.out e p)).symm.trans (φF.trans
        (AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
          (MassShellPrincipal.liftBoost Fact.out e p)))
    contMDiff_toFun := d.contMDiff.congr fun x ↦ by
      obtain ⟨y, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective x
      obtain ⟨a, v, hv⟩ := AssociatedBundle.exists_mk y.2
      rw [show y = ⟨y.proj, AssociatedBundle.mk TauCeti.SU2 a v⟩ from TotalSpace.ext rfl
        (heq_of_eq hv.symm), TauCeti.AssociatedBundle.diffeomorph_mk, Homeomorph.symm_apply_apply]
      exact congrArg (ManifoldTotalSpace.homeomorph _ _)
        (TotalSpace.ext rfl (heq_of_eq (hfib _ a v)))
    contMDiff_invFun := d.symm.contMDiff.congr fun y ↦ by
      obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective y
      obtain ⟨a, w, hw⟩ := AssociatedBundle.exists_mk z.2
      rw [show z = ⟨z.proj, AssociatedBundle.mk TauCeti.SU2 a w⟩ from TotalSpace.ext rfl
        (heq_of_eq hw.symm), TauCeti.AssociatedBundle.diffeomorph_symm_mk,
        Homeomorph.symm_apply_apply]
      refine congrArg (ManifoldTotalSpace.homeomorph _ _) (TotalSpace.ext rfl (heq_of_eq ?_))
      apply ((AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
        (MassShellPrincipal.liftBoost Fact.out e z.proj)).symm.trans (φF.trans
          (AssociatedBundle.mkContinuousLinearEquiv ℂ TauCeti.SU2
            (MassShellPrincipal.liftBoost Fact.out e z.proj)))).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hfib]; dsimp only; congr 1
      exact (φF.apply_symm_apply w).symm
    equivariant := fun B p x ↦ by
      obtain ⟨a, v, rfl⟩ := AssociatedBundle.exists_mk x
      dsimp only [assocBundleAction]; rw [assocFiberCLE_mk, hfib, hfib, assocFiberCLE_mk] }

theorem assocEquivOfRepEquiv_mk (e : Module.Basis (Fin 2) ℂ S)
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    (ρ₁ : ContRepresentation ℂ TauCeti.SU2 V₁) (h₁ : Continuous ρ₁)
    (ρ₂ : ContRepresentation ℂ TauCeti.SU2 V₂) (h₂ : Continuous ρ₂)
    (φ : ρ₁.Equiv ρ₂) {p : MassShell S m e} (a : MassShellPrincipal S m e p) (v : V₁) :
    (assocEquivOfRepEquiv e ρ₁ h₁ ρ₂ h₂ φ).fiberEquiv p (AssociatedBundle.mk TauCeti.SU2 a ⟨v⟩) =
      AssociatedBundle.mk TauCeti.SU2 a ⟨φ.toContinuousLinearEquiv v⟩ := by
  dsimp only [assocEquivOfRepEquiv, ContinuousLinearEquiv.trans_apply]
  rw [AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk,
    AssociatedBundle.mkContinuousLinearEquiv_apply]
  have heq : ((SU2RepFiber.valCLE ρ₁ h₁).trans (φ.toContinuousLinearEquiv.trans
      (SU2RepFiber.valCLE ρ₂ h₂).symm)) (PrincipalBundle.division TauCeti.SU2
      (MassShellPrincipal.liftBoost Fact.out e p) a • ⟨v⟩) =
      PrincipalBundle.division TauCeti.SU2 (MassShellPrincipal.liftBoost Fact.out e p) a •
        ⟨φ.toContinuousLinearEquiv v⟩ :=
    SU2RepFiber.val_injective <| by
      simpa using DFunLike.congr_fun (φ.isIntertwining _) v
  dsimp only [ContinuousLinearEquiv.trans_apply] at heq
  rw [heq, ← AssociatedBundle.mk_smul, PrincipalBundle.smul_division]

/-- **Corollary `\ref{dirac}` (part 1)**: $\mathrm{SL}_2(\mathbb{C})$-equivariant smooth
complex vector bundle isomorphism
$\mathfrak{B}_m \simeq \mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} S$. -/
noncomputable def diracBundleEquivAssociatedSpinor (e : Module.Basis (Fin 2) ℂ S) :
    let _ := finite_spinor_db e
    SmoothEquivariantBundleEquiv (Matrix.SpecialLinearGroup (Fin 2) ℂ) (𝓡 3)
      (DiracBundle S m e)
      (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
        (SU2RepFiber (su2SpinorContRep e) (continuous_su2SpinorContRep e)))
      (DiracBundle.diracBundleAction e)
      (assocBundleAction e (su2SpinorContRep e) (continuous_su2SpinorContRep e)) :=
  let _ := finite_spinor_db e; let _ := finite_diracPlus_db e
  (diracAssociatedEquivDiracBundle e).symm.trans
    (assocEquivOfRepEquiv e (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e)
      (su2SpinorContRep e) (continuous_su2SpinorContRep e) (diracPlusEquivSpinorContRep e))

/-- **Corollary `\ref{dirac}` (part 2)**: $\mathrm{SL}_2(\mathbb{C})$-equivariant smooth
complex vector bundle isomorphism
$\mathfrak{B}_m \simeq \mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} \overline{S}$. -/
noncomputable def diracBundleEquivAssociatedConjSpinor (e : Module.Basis (Fin 2) ℂ S) :
    let _ := finite_conjSpinor_db e
    SmoothEquivariantBundleEquiv (Matrix.SpecialLinearGroup (Fin 2) ℂ) (𝓡 3)
      (DiracBundle S m e)
      (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
        (SU2RepFiber (su2ConjSpinorContRep e) (continuous_su2ConjSpinorContRep e)))
      (DiracBundle.diracBundleAction e)
      (assocBundleAction e (su2ConjSpinorContRep e) (continuous_su2ConjSpinorContRep e)) :=
  let _ := finite_conjSpinor_db e; let _ := finite_diracPlus_db e
  (diracAssociatedEquivDiracBundle e).symm.trans
    (assocEquivOfRepEquiv e (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e)
      (su2ConjSpinorContRep e) (continuous_su2ConjSpinorContRep e)
      (diracPlusEquivConjSpinorContRep e))

theorem diracBundleEquivAssociatedSpinor_mk (e : Module.Basis (Fin 2) ℂ S)
    {p : MassShell S m e} (a : MassShellPrincipal S m e p) (Ψ : diracPlusSubspace e) :
    let _ := finite_spinor_db e
    (diracBundleEquivAssociatedSpinor e).fiberEquiv p
      ⟨sl2DiracRep e a.val • (Ψ : DiracSpinorSpace S), sl2DiracRep_mem_diracFiber e a Ψ⟩ =
      AssociatedBundle.mk TauCeti.SU2 a ⟨Ψ.1.1⟩ := by
  let _ := finite_spinor_db e; let _ := finite_diracPlus_db e
  dsimp only [diracBundleEquivAssociatedSpinor, SmoothEquivariantBundleEquiv.trans,
    ContinuousLinearEquiv.trans_apply]
  rw [diracAssociatedEquivDiracBundle_symm_mk_val, assocEquivOfRepEquiv_mk]
  simp [diracPlusEquivSpinorContRep_toContinuousLinearEquiv]

theorem diracBundleEquivAssociatedConjSpinor_mk (e : Module.Basis (Fin 2) ℂ S)
    {p : MassShell S m e} (a : MassShellPrincipal S m e p) (Ψ : diracPlusSubspace e) :
    let _ := finite_conjSpinor_db e
    (diracBundleEquivAssociatedConjSpinor e).fiberEquiv p
      ⟨sl2DiracRep e a.val • (Ψ : DiracSpinorSpace S), sl2DiracRep_mem_diracFiber e a Ψ⟩ =
      AssociatedBundle.mk TauCeti.SU2 a ⟨Ψ.1.2⟩ := by
  let _ := finite_conjSpinor_db e; let _ := finite_diracPlus_db e
  dsimp only [diracBundleEquivAssociatedConjSpinor, SmoothEquivariantBundleEquiv.trans,
    ContinuousLinearEquiv.trans_apply]
  rw [diracAssociatedEquivDiracBundle_symm_mk_val, assocEquivOfRepEquiv_mk]
  simp [diracPlusEquivConjSpinorContRep_toContinuousLinearEquiv]
end TheoremSSSAndDirac

end Papers.arxiv_2204_12842
