module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marián Fecko, "Galilean and Carrollian
   Hodge star operators", arXiv:2206.09788 (v1), https://arxiv.org/abs/2206.09788, DOI:
   https://doi.org/10.1016/S0034-4877(24)00007-7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09788.HodgeStars
public import PaperLib.Geometry.Manifold.GalileanPullback
public import PaperLib.Geometry.Manifold.CarrollianPullback
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed

import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Pullback Naturality of Hodge Raising, Lowering, and Galilean/Carrollian Structures

Formalization of Section 3.3 (, `\eqref{*compfree}`–`\eqref{f*ofvolforms}`) of
Fecko (2024): between-manifold diffeomorphism pullbacks, pointwise naturality of `hodgeRaiseAt` /
`hodgeLowerAt`, smooth pullback naturality (`\eqref{f^**_g}`) of `SmoothForm.hodgeRaise` /
`SmoothForm.hodgeLower`, recalled Galilean/Carrollian pullbacks, and rank-1 tensor compatibility.
-/

public section
noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology exteriorPower

namespace Papers.arxiv_2206_09788

section DiffeomorphismsAndForms

/-- Smooth diffeomorphism `M ≃ₘ^∞⟮I, I'⟯ M'` between smooth manifolds. -/
abbrev Diffeo {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] (I : ModelWithCorners ℝ E H)
    (I' : ModelWithCorners ℝ E' H') (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (M' : Type*) [TopologicalSpace M'] [ChartedSpace H' M'] := M ≃ₘ^∞⟮I, I'⟯ M'

/-- Smooth self-diffeomorphism `M ≃ₘ^∞⟮I, I⟯ M`. -/
abbrev SelfDiffeo {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  M ≃ₘ^∞⟮I, I⟯ M

variable {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Orientation-preservation predicate for `f : M ≃ₘ^∞⟮I, I'⟯ M'` relative to `o, o'`. -/
abbrev IsOrPresBetween [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {d : ℕ}
    (o : Manifold.Orientation I M (Fin d)) (o' : Manifold.Orientation I' M' (Fin d))
    (f : Diffeo I I' M M') : Prop := ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x

/-- Pointwise orientation-preservation predicate for a self-diffeomorphism `f` relative to `o`. -/
abbrev IsOrPres [FiniteDimensional ℝ E] {d : ℕ} (o : Manifold.Orientation I M (Fin d))
    (f : SelfDiffeo I M) : Prop := ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o f x

/-- Smooth pullback `f^* α` of a `p`-form along `f : M ≃ₘ^∞⟮I, I'⟯ M'`. -/
@[expose] def pullbackFormBetween (f : Diffeo I I' M M') {p : ℕ}
    (α : SmoothForm I' M' ℝ p) : SmoothForm I M ℝ p := SmoothForm.mpullback f f.contMDiff α

/-- Smooth pullback `f^* α` of a `p`-form along a smooth self-diffeomorphism `f`. -/
@[expose] def pullbackForm (f : SelfDiffeo I M) {p : ℕ} (α : SmoothForm I M ℝ p) :
    SmoothForm I M ℝ p := SmoothForm.mpullback f f.contMDiff α

theorem pullbackFormBetween_def (f : Diffeo I I' M M') {p : ℕ} (α : SmoothForm I' M' ℝ p) :
    pullbackFormBetween f α = SmoothForm.mpullback f f.contMDiff α := rfl

theorem pullbackForm_def (f : SelfDiffeo I M) {p : ℕ} (α : SmoothForm I M ℝ p) :
    pullbackForm f α = SmoothForm.mpullback f f.contMDiff α := rfl

@[simp] theorem pullbackFormBetween_apply (f : Diffeo I I' M M') {p : ℕ}
    (α : SmoothForm I' M' ℝ p) (x : M) (v : Fin p → TangentSpace I x) :
    (pullbackFormBetween f α).1 x v = α.1 (f x) (fun i ↦ mfderiv I I' f x (v i)) :=
  SmoothForm.mpullback_apply f f.contMDiff α x v

@[simp] theorem pullbackForm_apply (f : SelfDiffeo I M) {p : ℕ} (α : SmoothForm I M ℝ p)
    (x : M) (v : Fin p → TangentSpace I x) :
    (pullbackForm f α).1 x v = α.1 (f x) (fun i ↦ mfderiv I I f x (v i)) :=
  SmoothForm.mpullback_apply f f.contMDiff α x v

end DiffeomorphismsAndForms

/-! ### 1. Pointwise Naturality of Hodge Raising and Lowering Operators -/

section PointwisePullback

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
  [FiniteDimensional ℝ W]

/-- Pullback of a continuous bilinear form `B : W →L[ℝ] W →L[ℝ] ℝ` along `L : V →L[ℝ] W`. -/
@[expose] def compBil (B : W →L[ℝ] W →L[ℝ] ℝ) (L : V →L[ℝ] W) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ B (L u) (L v)
          map_add' := fun _ _ ↦ by rw [map_add, map_add]
          map_smul' := fun _ _ ↦ by rw [map_smul, map_smul, RingHom.id_apply] }
      map_add' := fun _ _ ↦ by ext; simp [map_add]
      map_smul' := fun _ _ ↦ by ext; simp [map_smul] }

omit [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W] in
@[simp] theorem compBil_apply (B : W →L[ℝ] W →L[ℝ] ℝ) (L : V →L[ℝ] W) (u v : V) :
    compBil B L u v = B (L u) (L v) := rfl

/-- Rank-one symmetric bilinear form `(u, v) ↦ lam * α u * α v` induced by `α : V →L[ℝ] ℝ`. -/
@[expose] def rankOneBil (lam : ℝ) (α : V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (lam * α u) • α
      map_add' := fun _ _ ↦ by simp [mul_add, add_smul]
      map_smul' := fun _ _ ↦ by ext v; simp [smul_eq_mul]; ring }

@[simp] theorem rankOneBil_apply (lam : ℝ) (α : V →L[ℝ] ℝ) (u v : V) :
    rankOneBil lam α u v = lam * α u * α v := rfl

/-- Dual equivalence `(V →L[ℝ] ℝ) ≃L[ℝ] (W →L[ℝ] ℝ)` induced by `D : V ≃L[ℝ] W` via `α ↦ α ∘ D⁻¹`.
-/
@[expose] def precompDualEquiv (D : V ≃L[ℝ] W) : (V →L[ℝ] ℝ) ≃L[ℝ] (W →L[ℝ] ℝ) :=
  let toLin : (V →L[ℝ] ℝ) →ₗ[ℝ] (W →L[ℝ] ℝ) :=
    { toFun := fun α ↦ α.comp (D.symm : W →L[ℝ] V)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let invLin : (W →L[ℝ] ℝ) →ₗ[ℝ] (V →L[ℝ] ℝ) :=
    { toFun := fun β ↦ β.comp (D : V →L[ℝ] W)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  { toLin with
    invFun := invLin
    left_inv := fun _ ↦ by ext; simp [toLin, invLin]
    right_inv := fun _ ↦ by ext; simp [toLin, invLin]
    continuous_toFun := toLin.continuous_of_finiteDimensional
    continuous_invFun := invLin.continuous_of_finiteDimensional }

omit [IsTopologicalAddGroup V] [T2Space V] [IsTopologicalAddGroup W] [T2Space W] in
@[simp] theorem precompDualEquiv_apply (D : V ≃L[ℝ] W) (α : V →L[ℝ] ℝ) :
    precompDualEquiv D α = α.comp (D.symm : W →L[ℝ] V) := rfl

private lemma continuousDualBasis_map {d : ℕ} (e : Basis (Fin d) ℝ V) (D : V ≃L[ℝ] W) (a : Fin d) :
    continuousDualBasis (e.map D.toLinearEquiv) a =
      (continuousDualBasis e a).comp (D.symm : W →L[ℝ] V) := by
  let e' := e.map D.toLinearEquiv
  ext w; conv_lhs => rw [← e'.sum_repr w, map_sum]
  conv_rhs => rw [← e'.sum_repr w, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; simp only [map_smul, smul_eq_mul]; congr 1
  change continuousDualBasis e' a (e' b) = continuousDualBasis e a (D.symm (D (e b)))
  rw [D.symm_apply_apply, continuousDualBasis_apply, continuousDualBasis_apply,
    Basis.repr_self, Basis.repr_self]

/-- Pointwise naturality of `hodgeRaiseAt` under a continuous linear equivalence `D : V ≃L[ℝ] W`. -/
theorem hodgeRaiseAt_compContinuousLinearEquiv {n p q : ℕ}
    (hV : finrank ℝ V = n + 1) (hW : finrank ℝ W = n + 1) (D : V ≃L[ℝ] W)
    (H_W : (W →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ) →L[ℝ] ℝ) (Ω_W : W [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α : W [⋀^Fin p]→L[ℝ] ℝ) :
    (hodgeRaiseAt hW H_W Ω_W hpq α).compContinuousLinearMap (D : V →L[ℝ] W) =
      hodgeRaiseAt hV (compBil H_W (precompDualEquiv D : (V →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ)))
        (Ω_W.compContinuousLinearMap (D : V →L[ℝ] W)) hpq
        (α.compContinuousLinearMap (D : V →L[ℝ] W)) := by
  let e := Module.finBasisOfFinrankEq ℝ V hV; let e' := e.map D.toLinearEquiv
  let H_V := compBil H_W (precompDualEquiv D : (V →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ))
  have hsharp (r : Fin (n + 1)) : (D : V →L[ℝ] W) (sharpCovector H_V (continuousDualBasis e r)) =
      sharpCovector H_W (continuousDualBasis e' r) := by
    rw [sharpCovector_eq_of_basis H_V e, sharpCovector_eq_of_basis H_W e', map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]; congr 1; dsimp only [H_V]
    rw [compBil_apply, continuousDualBasis_map e D r, continuousDualBasis_map e D i]; rfl
  ext v; rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    hodgeRaiseAt_eq_of_basis hW H_W Ω_W hpq e',
    hodgeRaiseAt_eq_of_basis hV H_V (Ω_W.compContinuousLinearMap (D : V →L[ℝ] W)) hpq e]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]; congr 1; ext idx
  obtain ⟨r | t, hs⟩ := finSumFinEquiv.surjective (finCongr hpq.symm idx)
  · simp only [Function.comp_apply, ← hs, finSumFinEquiv_apply_left, Fin.append_left]
    exact (hsharp (a r)).symm
  · simp [Fin.append, hs.symm]

/-- Pointwise naturality of `hodgeLowerAt` under a continuous linear equivalence `D : V ≃L[ℝ] W`. -/
theorem hodgeLowerAt_compContinuousLinearEquiv {n p q : ℕ}
    (hV : finrank ℝ V = n + 1) (hW : finrank ℝ W = n + 1) (D : V ≃L[ℝ] W)
    (h_W : W →L[ℝ] W →L[ℝ] ℝ) (ΩTilde_W : (W →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α : W [⋀^Fin p]→L[ℝ] ℝ) :
    (hodgeLowerAt hW h_W ΩTilde_W hpq α).compContinuousLinearMap (D : V →L[ℝ] W) =
      hodgeLowerAt hV (compBil h_W (D : V →L[ℝ] W))
        (ΩTilde_W.compContinuousLinearMap (precompDualEquiv D : (V →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ)))
        hpq (α.compContinuousLinearMap (D : V →L[ℝ] W)) := by
  let e := Module.finBasisOfFinrankEq ℝ V hV; let e' := e.map D.toLinearEquiv
  let h_V := compBil h_W (D : V →L[ℝ] W)
  ext v; rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    hodgeLowerAt_eq_of_basis hW h_W ΩTilde_W hpq e', hodgeLowerAt_eq_of_basis hV h_V _ hpq e]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]; congr 1; ext idx
  obtain ⟨r | t, hs⟩ := finSumFinEquiv.surjective (finCongr hpq.symm idx)
  · simp only [Function.comp_apply, ← hs, finSumFinEquiv_apply_left, Fin.append_left]
    exact DFunLike.congr_fun (continuousDualBasis_map e D (a r)) _
  · simp [Fin.append, hs.symm, precompDualEquiv, h_V]

end PointwisePullback

/-! ### 2. Diffeomorphism Tangent Equivalences and Pulled-Back Tensor Smoothness -/

section DiffeomorphPullbackHelpers

/-- Smoothness predicate for a type-`(2, 0)` cotensor field in local tangent trivializations. -/
abbrev IsSmoothCotensor {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] (n : ℕ)
    (Hfield : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) :
    Prop :=
  ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)), ContMDiffAt I 𝓘(ℝ, ℝ) ∞
    (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
      (Classical.propDecidable _) (fun hy ↦ Hfield y
        (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
        (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
      (fun _ ↦ 0)) x₀

/-- Smoothness predicate for a type-`(0, 2)` tensor field in local tangent trivializations. -/
abbrev IsSmoothTensor {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (n : ℕ)
    (hfield : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)), ContMDiffAt I 𝓘(ℝ, ℝ) ∞
    (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
      (Classical.propDecidable _) (fun hy ↦ hfield y
        ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
        ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j)) (fun _ ↦ 0)) x₀

/-- Smoothness predicate for a top-degree polyvector field in local tangent trivializations. -/
abbrev IsSmoothDualTopForm {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] (n : ℕ)
    (ΩTilde : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ) : Prop :=
  ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (c : Fin (n + 1) → Fin (n + 1)),
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
      (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
      (fun hy ↦ ΩTilde y
        (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) ∘ c))
      (fun _ ↦ 0)) x₀

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [FiniteDimensional ℝ E']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
/-- Chain rule identity `df⁻¹_{f x}(df_x(v)) = v` for a smooth diffeomorphism `f`. -/
theorem mfderiv_symm_comp_mfderiv_apply (f : Diffeo I I' M M') (x : M) (v : TangentSpace I x) :
    mfderiv I' I f.symm (f x) (mfderiv I I' f x v) = v :=
  f.mfderiv_symm_apply_mfderiv_apply (by simp) x v

/-- The tangent-space continuous linear equivalence `df_x : T_x M ≃L[ℝ] T_{f x} M'`. -/
@[expose] def tangentDerivEquiv (f : Diffeo I I' M M') (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I' (f x) :=
  ContinuousLinearEquiv.equivOfInverse (mfderiv I I' f x) (mfderiv I' I f.symm (f x))
    (f.mfderiv_symm_apply_mfderiv_apply (by simp) x)
    (f.mfderiv_apply_mfderiv_symm_apply (by simp) x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
@[simp] theorem coe_tangentDerivEquiv (f : Diffeo I I' M M') (x : M) :
    (tangentDerivEquiv f x : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
@[simp] theorem coe_tangentDerivEquiv_symm (f : Diffeo I I' M M') (x : M) :
    ((tangentDerivEquiv f x).symm : TangentSpace I' (f x) →L[ℝ] TangentSpace I x) =
      mfderiv I' I f.symm (f x) := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
theorem tangentDerivEquiv_trans {E'' H'' M'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace M''] [ChartedSpace H'' M''] (f₁ : Diffeo I I' M M')
    (f₂ : Diffeo I' I'' M' M'') (x : M) : tangentDerivEquiv (f₁.trans f₂) x =
      (tangentDerivEquiv f₁ x).trans (tangentDerivEquiv f₂ (f₁ x)) := by
  ext v; exact DFunLike.congr_fun (mfderiv_comp x ((f₂.contMDiff.mdifferentiable (by simp)) (f₁ x))
    ((f₁.contMDiff.mdifferentiable (by simp)) x)) v

/-- Pullback of a type-`(2, 0)` cotensor field `H'` along `f : M ≃ₘ^∞⟮I, I'⟯ M'`. -/
@[expose] def pullbackCotensor
    (H' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] ℝ)
    (f : Diffeo I I' M M') (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  compBil (H' (f x)) (precompDualEquiv (tangentDerivEquiv f x) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' (f x) →L[ℝ] ℝ))

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
@[simp] theorem pullbackCotensor_apply
    (H' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] ℝ)
    (f : Diffeo I I' M M') (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    pullbackCotensor H' f x α β =
      H' (f x) (α.comp (mfderiv I' I f.symm (f x))) (β.comp (mfderiv I' I f.symm (f x))) := rfl

/-- Pullback of a type-`(0, 2)` tensor field `h'` along `f : M ≃ₘ^∞⟮I, I'⟯ M'`. -/
@[expose] def pullbackTensor
    (h' : ∀ y : M', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ)
    (f : Diffeo I I' M M') (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  compBil (h' (f x)) (mfderiv I I' f x)

omit [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
@[simp] theorem pullbackTensor_apply
    (h' : ∀ y : M', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ)
    (f : Diffeo I I' M M') (x : M) (v w : TangentSpace I x) :
    pullbackTensor h' f x v w = h' (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) := rfl

/-- Pullback of a top-degree polyvector field `ΩTilde'` along `f : M ≃ₘ^∞⟮I, I'⟯ M'`. -/
@[expose] def pullbackDualTopForm {n : ℕ}
    (ΩTilde' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (f : Diffeo I I' M M') (x : M) : (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  (ΩTilde' (f x)).compContinuousLinearMap (precompDualEquiv (tangentDerivEquiv f x) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' (f x) →L[ℝ] ℝ))

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
@[simp] theorem pullbackDualTopForm_apply {n : ℕ}
    (ΩTilde' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (f : Diffeo I I' M M') (x : M) (α : Fin (n + 1) → (TangentSpace I x →L[ℝ] ℝ)) :
    pullbackDualTopForm ΩTilde' f x α =
      ΩTilde' (f x) (fun j ↦ (α j).comp (mfderiv I' I f.symm (f x))) := rfl

omit [FiniteDimensional ℝ E] in
private lemma basisAt_repr_eq {n : ℕ} (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (v : TangentSpace I y) (i : Fin (n + 1)) :
    ((trivializationAt E (TangentSpace I) x₀).basisAt b hy).repr v i =
      b.repr ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ y hy v) i := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  have h1 : v = ∑ k : Fin (n + 1),
      b.repr (e₀.continuousLinearEquivAt ℝ y hy v) k • e₀.basisAt b hy k := by
    conv_lhs => rw [← (e₀.continuousLinearEquivAt ℝ y hy).symm_apply_apply v,
      ← b.sum_repr (e₀.continuousLinearEquivAt ℝ y hy v), map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
  conv_lhs => rw [h1]; exact congrFun (Basis.repr_sum_self (e₀.basisAt b hy) _) i

private lemma bil_sum_sum {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    (B : U →L[ℝ] U →L[ℝ] ℝ) {d : ℕ} (c₁ c₂ : Fin d → ℝ) (u : Fin d → U) :
    B (∑ r, c₁ r • u r) (∑ s, c₂ s • u s) = ∑ r, ∑ s, c₁ r * (c₂ s * B (u r) (u s)) := by
  have hsum_apply (s : Finset (Fin d)) (f : Fin d → U →L[ℝ] ℝ) (w : U) :
      (∑ r ∈ s, f r) w = ∑ r ∈ s, f r w := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [map_sum B, hsum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, smul_eq_mul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
private lemma contMDiffAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → M → ℝ) (x₀ : M)
    (hf : ∀ i ∈ s, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f i) x₀) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∏ i ∈ s, f i y) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffAt_const
  | @insert a s ha ih =>
    have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ f a y * ∏ i ∈ s, f i y) x₀ :=
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.prod_insert ha] using h1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private lemma pullback_triv_nhds (f : Diffeo I I' M M') (x₀ : M) :
    ∀ᶠ y in 𝓝 x₀, y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet ∧
      f y ∈ (trivializationAt E' (TangentSpace I') (f x₀)).baseSet :=
  Filter.inter_mem ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀))
    (f.continuous.continuousAt.preimage_mem_nhds ((trivializationAt E' (TangentSpace I')
      (f x₀)).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (f x₀))))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private lemma contMDiffAt_pullbackBilinear {n : ℕ} {U₁ : M → Type*} {U₂ : M' → Type*}
    [∀ y, AddCommGroup (U₁ y)] [∀ y, Module ℝ (U₁ y)] [∀ y, TopologicalSpace (U₁ y)]
    [∀ y, AddCommGroup (U₂ y)] [∀ y, Module ℝ (U₂ y)] [∀ y, TopologicalSpace (U₂ y)]
    (B : ∀ y' : M', U₂ y' →L[ℝ] U₂ y' →L[ℝ] ℝ) (f : Diffeo I I' M M') (x₀ : M)
    (b₀ : ∀ {y}, y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet → Fin (n + 1) → U₁ y)
    (b₁ : ∀ {y'}, y' ∈ (trivializationAt E' (TangentSpace I') (f x₀)).baseSet → Fin (n + 1) → U₂ y')
    (Φ : ∀ y : M, U₁ y →L[ℝ] U₂ (f y)) (coeff : Fin (n + 1) → Fin (n + 1) → M → ℝ)
    (hcoeff : ∀ k r, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (coeff k r) x₀)
    (hB : ∀ r s, ContMDiffAt I' 𝓘(ℝ, ℝ) ∞ (fun y' ↦ @dite ℝ
      (y' ∈ (trivializationAt E' (TangentSpace I') (f x₀)).baseSet) (Classical.propDecidable _)
      (fun hy' ↦ B y' (b₁ hy' r) (b₁ hy' s)) (fun _ ↦ 0)) (f x₀))
    (hexpand : ∀ {y} (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
      (hfy : f y ∈ (trivializationAt E' (TangentSpace I') (f x₀)).baseSet) (k : Fin (n + 1)),
      Φ y (b₀ hy k) = ∑ r : Fin (n + 1), coeff k r y • b₁ hfy r) (i j : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
      (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (Classical.propDecidable _)
      (fun hy ↦ B (f y) (Φ y (b₀ hy i)) (Φ y (b₀ hy j))) (fun _ ↦ 0)) x₀ := by
  let e₁ := trivializationAt E' (TangentSpace I') (f x₀)
  let Bcomp (r s : Fin (n + 1)) (y : M) : ℝ := @dite ℝ (f y ∈ e₁.baseSet)
    (Classical.propDecidable _) (fun hfy ↦ B (f y) (b₁ hfy r) (b₁ hfy s)) (fun _ ↦ 0)
  have hsum : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
      coeff i r y * (coeff j s y * Bcomp r s y)) x₀ := ContMDiffAt.sum fun r _ ↦ ContMDiffAt.sum
    fun s _ ↦ (hcoeff i r).mul ((hcoeff j s).mul ((hB r s).comp x₀ f.contMDiff.contMDiffAt))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [pullback_triv_nhds f x₀] with y ⟨hy, hfy⟩
  have hfy' : f y ∈ e₁.baseSet := hfy
  rw [dite_eq_left_of_eq_true (eq_true hy), hexpand hy hfy' i, hexpand hy hfy' j, bil_sum_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    dsimp only [Bcomp]; rw [dite_eq_left_of_eq_true (eq_true hfy')]

private def pullbackDualCoeff {n : ℕ} (hE' : finrank ℝ E' = n + 1) (f : Diffeo I I' M M')
    (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (k r : Fin (n + 1)) (y : M) : ℝ :=
  b.repr (inTangentCoordinates I' I id f.symm (mfderiv I' I f.symm) (f x₀) (f y)
    (Module.finBasisOfFinrankEq ℝ E' hE' r)) k

private lemma precompDual_basis_expand {n : ℕ} (hE' : finrank ℝ E' = n + 1)
    (f : Diffeo I I' M M') (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) :
    (∀ k r, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (pullbackDualCoeff hE' f x₀ b k r) x₀) ∧
      ∀ {y} (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (hfy : f y ∈ (trivializationAt E' (TangentSpace I') (f x₀)).baseSet) (k : Fin (n + 1)),
        precompDualEquiv (tangentDerivEquiv f y)
            (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) k) =
          ∑ r : Fin (n + 1), pullbackDualCoeff hE' f x₀ b k r y •
            continuousDualBasis ((trivializationAt E' (TangentSpace I') (f x₀)).basisAt
              (Module.finBasisOfFinrankEq ℝ E' hE') hfy) r := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  let e₁ := trivializationAt E' (TangentSpace I') (f x₀); let b' :=
    Module.finBasisOfFinrankEq ℝ E' hE'
  refine ⟨fun k r ↦ ((b.coord k).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp (f x₀)
    (((f.symm.contMDiff.contMDiffAt (x := f x₀)).mfderiv_const (m := ∞) (n := ∞)
      (by simp)).clm_apply contMDiffAt_const)).comp x₀ f.contMDiff.contMDiffAt, ?_⟩
  intro y hy hfy k; let fy := e₀.basisAt b hy; let gy := e₁.basisAt b' hfy
  let D := tangentDerivEquiv f y; ext w; conv_lhs => rw [← gy.sum_repr w]
  change (continuousDualBasis fy k) (D.symm (∑ m, (gy.repr w) m • gy m)) = _
  rw [map_sum D.symm, map_sum (continuousDualBasis fy k)]
  conv_rhs => rw [← gy.sum_repr w,
    map_sum (∑ r : Fin (n + 1), pullbackDualCoeff hE' f x₀ b k r y • continuousDualBasis gy r)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul D.symm, map_smul (∑ r,
    pullbackDualCoeff hE' f x₀ b k r y • continuousDualBasis gy r),
    map_smul (continuousDualBasis fy k), smul_eq_mul, smul_eq_mul]; congr 1
  have hsum_m : (∑ r : Fin (n + 1), pullbackDualCoeff hE' f x₀ b k r y • continuousDualBasis gy r)
      (gy m) = pullbackDualCoeff hE' f x₀ b k m y := by
    rw [sum_apply, Finset.sum_eq_single m]
    · simp [Basis.repr_self]
    · intro r _ hrm; simp [Basis.repr_self, Ne.symm hrm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hsum_m, continuousDualBasis_apply, basisAt_repr_eq x₀ b hy]; dsimp only [pullbackDualCoeff,
    gy]
  congr 1; rw [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Trivialization.coe_continuousLinearEquivAt_eq, f.symm_apply_apply x₀, f.symm_apply_apply y]
  exact congrArg b.repr (congrArg (e₀.continuousLinearMapAt ℝ y)
    (congrArg (mfderiv I' I f.symm (f y))
      (TauCeti.Manifold.basisAt_apply (e := e₁) (b := b') (hx := hfy) m)))

/-- Smoothness of the pulled-back type-`(2, 0)` cotensor field `pullbackCotensor H' f`. -/
theorem contMDiffAt_pullbackCotensor {n : ℕ} (hE' : finrank ℝ E' = n + 1)
    {H' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hH' : IsSmoothCotensor n H') (f : Diffeo I I' M M') :
    IsSmoothCotensor n (pullbackCotensor H' f) := by
  intro x₀ b i j; obtain ⟨hcoeff, hexpand⟩ := precompDual_basis_expand hE' f x₀ b
  exact contMDiffAt_pullbackBilinear H' f x₀
    (fun hy k ↦ continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) k)
    (fun hy' r ↦ continuousDualBasis ((trivializationAt E' (TangentSpace I') (f x₀)).basisAt
      (Module.finBasisOfFinrankEq ℝ E' hE') hy') r)
    (fun y ↦ precompDualEquiv (tangentDerivEquiv f y)) (pullbackDualCoeff hE' f x₀ b)
    hcoeff (hH' (f x₀) _) hexpand i j

/-- Smoothness of the pulled-back type-`(0, 2)` tensor field `pullbackTensor h' f`. -/
theorem contMDiffAt_pullbackTensor {n : ℕ} (hE' : finrank ℝ E' = n + 1)
    {h' : ∀ y : M', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ}
    (hh' : IsSmoothTensor n h') (f : Diffeo I I' M M') :
    IsSmoothTensor n (pullbackTensor h' f) := by
  intro x₀ b i j; let e₀ := trivializationAt E (TangentSpace I) x₀
  let e₁ := trivializationAt E' (TangentSpace I') (f x₀); let b' :=
    Module.finBasisOfFinrankEq ℝ E' hE'
  let coeff (k r : Fin (n + 1)) (y : M) : ℝ :=
    b'.repr (inTangentCoordinates I I' id f (mfderiv I I' f) x₀ y (b k)) r
  refine contMDiffAt_pullbackBilinear h' f x₀ (fun hy k ↦ e₀.basisAt b hy k)
    (fun hfy r ↦ e₁.basisAt b' hfy r) (fun y ↦ mfderiv I I' f y) coeff
    (fun k r ↦ (b'.coord r).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x₀
      (((f.contMDiff.contMDiffAt (x := x₀)).mfderiv_const (m := ∞) (n := ∞)
        (by simp)).clm_apply contMDiffAt_const)) (hh' (f x₀) b') (@fun y hy hfy k ↦ ?_) i j
  let gy := e₁.basisAt b' hfy; rw [← gy.sum_repr (mfderiv I I' f y (e₀.basisAt b hy k))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
  rw [basisAt_repr_eq (f x₀) b' hfy]; dsimp only [coeff, e₁]
  rw [inTangentCoordinates, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.coe_continuousLinearEquivAt_eq]
  exact congrArg (fun z ↦ b'.repr (e₁.continuousLinearMapAt ℝ (f y) (mfderiv I I' f y z)) r)
    (TauCeti.Manifold.basisAt_apply (e := e₀) (b := b) (hx := hy) k)

/-- Smoothness of the pulled-back top-degree polyvector field `pullbackDualTopForm ΩTilde' f`. -/
theorem contMDiffAt_pullbackDualTopForm {n : ℕ} (hE' : finrank ℝ E' = n + 1)
    {ΩTilde' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hΩTilde' : IsSmoothDualTopForm n ΩTilde') (f : Diffeo I I' M M') :
    IsSmoothDualTopForm n (pullbackDualTopForm ΩTilde' f) := by
  intro x₀ b c; let e₀ := trivializationAt E (TangentSpace I) x₀
  let e₁ := trivializationAt E' (TangentSpace I') (f x₀); let b' :=
    Module.finBasisOfFinrankEq ℝ E' hE'
  obtain ⟨hcoeff, hexpand⟩ := precompDual_basis_expand hE' f x₀ b
  let Bcomp (d : Fin (n + 1) → Fin (n + 1)) (y : M) : ℝ := @dite ℝ (f y ∈ e₁.baseSet)
    (Classical.propDecidable _) (fun hfy ↦ ΩTilde' (f y)
      (continuousDualBasis (e₁.basisAt b' hfy) ∘ d)) (fun _ ↦ 0)
  have hsum : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∑ d : Fin (n + 1) → Fin (n + 1),
      (∏ j : Fin (n + 1), pullbackDualCoeff hE' f x₀ b (c j) (d j) y) * Bcomp d y) x₀ :=
    ContMDiffAt.sum fun d _ ↦ (contMDiffAt_finset_prod Finset.univ _ x₀ fun j _ ↦
      hcoeff (c j) (d j)).mul ((hΩTilde' (f x₀) b' d).comp x₀ f.contMDiff.contMDiffAt)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [pullback_triv_nhds f x₀] with y ⟨hy, hfy⟩
  have hfy' : f y ∈ e₁.baseSet := hfy
  rw [dite_eq_left_of_eq_true (eq_true hy), pullbackDualTopForm_apply]
  have harg : (fun j ↦ ((continuousDualBasis (e₀.basisAt b hy) ∘ c) j).comp
      (mfderiv I' I f.symm (f y))) = fun j ↦ ∑ r : Fin (n + 1),
        pullbackDualCoeff hE' f x₀ b (c j) r y • continuousDualBasis (e₁.basisAt b' hfy') r := by
    ext j; exact DFunLike.congr_fun (hexpand hy hfy' (c j)) _
  rw [harg]; change (ΩTilde' (f y)).toMultilinearMap _ = _
  rw [(ΩTilde' (f y)).toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [(ΩTilde' (f y)).toMultilinearMap.map_smul_univ, smul_eq_mul]
  dsimp only [Bcomp]; rw [dite_eq_left_of_eq_true (eq_true hfy')]; rfl

end DiffeomorphPullbackHelpers

/-! ### 3. General Smooth Pullback Naturality (`\eqref{f^**_g}`) -/

section SmoothPullbackNaturality

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [FiniteDimensional ℝ E']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Pulling back a closed form along a smooth diffeomorphism preserves closedness. -/
theorem isClosed_pullbackFormBetween (f : Diffeo I I' M M') {p : ℕ}
    {α' : SmoothForm I' M' ℝ p} (hα' : α'.IsClosed) : (pullbackFormBetween f α').IsClosed :=
  hα'.mpullback f f.contMDiff

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private lemma compCLE_tangentDerivEquiv_eq {p : ℕ} (f : Diffeo I I' M M')
    (α' : SmoothForm I' M' ℝ p) (x : M) :
    (α'.1 (f x)).compContinuousLinearMap (tangentDerivEquiv f x :
      TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = (pullbackFormBetween f α').1 x := by
  ext w; rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, pullbackFormBetween_apply]; rfl

/-- Extensionality of `SmoothForm.hodgeRaise` in its tensor, volume form, and input form. -/
theorem SmoothForm.hodgeRaise_congr {n p q : ℕ} {hE : finrank ℝ E = n + 1}
    {H₁ H₂ : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {hH₁ : IsSmoothCotensor n H₁} {hH₂ : IsSmoothCotensor n H₂}
    {Ω₁ Ω₂ : SmoothForm I M ℝ (n + 1)} {hpq : p + q = n + 1} {α₁ α₂ : SmoothForm I M ℝ p}
    (hH_eq : ∀ x, H₁ x = H₂ x) (hΩ_eq : Ω₁ = Ω₂) (hα_eq : α₁ = α₂) :
    SmoothForm.hodgeRaise hE H₁ hH₁ Ω₁ hpq α₁ = SmoothForm.hodgeRaise hE H₂ hH₂ Ω₂ hpq α₂ := by
  ext x v; simp only [SmoothForm.hodgeRaise_apply_at, hH_eq x, hΩ_eq, hα_eq]

/-- Extensionality of `SmoothForm.hodgeLower` in its tensor, top polyvector, and input form. -/
theorem SmoothForm.hodgeLower_congr {n p q : ℕ} {hE : finrank ℝ E = n + 1}
    {h₁ h₂ : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {hh₁ : IsSmoothTensor n h₁} {hh₂ : IsSmoothTensor n h₂}
    {ΩT₁ ΩT₂ : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    {hΩT₁ : IsSmoothDualTopForm n ΩT₁} {hΩT₂ : IsSmoothDualTopForm n ΩT₂}
    {hpq : p + q = n + 1} {α₁ α₂ : SmoothForm I M ℝ p}
    (hh_eq : ∀ x, h₁ x = h₂ x) (hΩT_eq : ∀ x, ΩT₁ x = ΩT₂ x) (hα_eq : α₁ = α₂) :
    SmoothForm.hodgeLower hE h₁ hh₁ ΩT₁ hΩT₁ hpq α₁ =
      SmoothForm.hodgeLower hE h₂ hh₂ ΩT₂ hΩT₂ hpq α₂ := by
  ext x v; simp only [SmoothForm.hodgeLower_apply_at, hh_eq x, hΩT_eq x, hα_eq]

/-- General smooth pullback naturality of `SmoothForm.hodgeRaise` (`\eqref{f^**_g}`):
`f^* (*_{H', Ω'} α') = *_{f^* H', f^* Ω'} (f^* α')` for `f : M ≃ₘ^∞⟮I, I'⟯ M'`. -/
theorem SmoothForm.mpullback_hodgeRaise {n p q : ℕ}
    (hE : finrank ℝ E = n + 1) (hE' : finrank ℝ E' = n + 1)
    (H' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hH' : IsSmoothCotensor n H') (Ω' : SmoothForm I' M' ℝ (n + 1)) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) (f : Diffeo I I' M M') :
    pullbackFormBetween f (SmoothForm.hodgeRaise hE' H' hH' Ω' hpq α') =
      SmoothForm.hodgeRaise hE (pullbackCotensor H' f) (contMDiffAt_pullbackCotensor hE' hH' f)
        (pullbackFormBetween f Ω') hpq (pullbackFormBetween f α') := by
  ext x v
  rw [pullbackFormBetween_apply, SmoothForm.hodgeRaise_apply_at, SmoothForm.hodgeRaise_apply_at]
  have hnat := hodgeRaiseAt_compContinuousLinearEquiv (tangentSpace_finrank_eq hE x)
    (tangentSpace_finrank_eq hE' (f x)) (tangentDerivEquiv f x) (H' (f x)) (Ω'.1 (f x))
    hpq (α'.1 (f x))
  rw [compCLE_tangentDerivEquiv_eq f Ω' x, compCLE_tangentDerivEquiv_eq f α' x] at hnat
  have h1 := DFunLike.congr_fun hnat v
  rwa [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h1

/-- General smooth pullback naturality of `SmoothForm.hodgeLower`:
`f^* (*_{h', Ω̃'} α') = *_{f^* h', f^* Ω̃'} (f^* α')` for `f : M ≃ₘ^∞⟮I, I'⟯ M'`. -/
theorem SmoothForm.mpullback_hodgeLower {n p q : ℕ}
    (hE : finrank ℝ E = n + 1) (hE' : finrank ℝ E' = n + 1)
    (h' : ∀ y : M', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ) (hh' : IsSmoothTensor n h')
    (ΩTilde' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hΩTilde' : IsSmoothDualTopForm n ΩTilde') (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) (f : Diffeo I I' M M') :
    pullbackFormBetween f (SmoothForm.hodgeLower hE' h' hh' ΩTilde' hΩTilde' hpq α') =
      SmoothForm.hodgeLower hE (pullbackTensor h' f) (contMDiffAt_pullbackTensor hE' hh' f)
        (pullbackDualTopForm ΩTilde' f) (contMDiffAt_pullbackDualTopForm hE' hΩTilde' f)
        hpq (pullbackFormBetween f α') := by
  ext x v
  rw [pullbackFormBetween_apply, SmoothForm.hodgeLower_apply_at, SmoothForm.hodgeLower_apply_at]
  have hnat := hodgeLowerAt_compContinuousLinearEquiv (tangentSpace_finrank_eq hE x)
    (tangentSpace_finrank_eq hE' (f x)) (tangentDerivEquiv f x) (h' (f x)) (ΩTilde' (f x))
    hpq (α'.1 (f x))
  rw [compCLE_tangentDerivEquiv_eq f α' x] at hnat
  have h1 := DFunLike.congr_fun hnat v
  rwa [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h1

/-- Closedness preservation under pullback for general `SmoothForm.hodgeRaise`. -/
theorem SmoothForm.isClosed_hodgeRaise_mpullback {n p q : ℕ}
    (hE : finrank ℝ E = n + 1) (hE' : finrank ℝ E' = n + 1)
    (H' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hH' : IsSmoothCotensor n H') (Ω' : SmoothForm I' M' ℝ (n + 1)) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) (f : Diffeo I I' M M')
    (hclosed : (SmoothForm.hodgeRaise hE' H' hH' Ω' hpq α').IsClosed) :
    (SmoothForm.hodgeRaise hE (pullbackCotensor H' f) (contMDiffAt_pullbackCotensor hE' hH' f)
      (pullbackFormBetween f Ω') hpq (pullbackFormBetween f α')).IsClosed := by
  rw [← SmoothForm.mpullback_hodgeRaise hE hE' H' hH' Ω' hpq α' f]
  exact hclosed.mpullback f f.contMDiff

end SmoothPullbackNaturality

/-! ### 4. Galilean and Carrollian Pullbacks and Rank-1 Tensor Compatibility -/

section StructurePullback

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [FiniteDimensional ℝ E']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n +
    1))}

namespace GalileanManifold
section
variable (G' : GalileanManifold I' M' o') (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f)
/-- Pullback of an oriented Galilean manifold, recalled from `DifferentialGeometry`. -/
public abbrev pullback : GalileanManifold I M o :=
  DifferentialGeometry.GalileanManifold.pullback G' f hf_or
theorem pullback_xi : (G'.pullback f hf_or).xi = pullbackFormBetween f G'.xi :=
  DifferentialGeometry.GalileanManifold.pullback_xi G' f hf_or
theorem pullback_h (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) : (G'.pullback f hf_or).h x α β =
    G'.h (f x) (α.comp (mfderiv I' I f.symm (f x))) (β.comp (mfderiv I' I f.symm (f x))) :=
  DifferentialGeometry.GalileanManifold.pullback_h G' f hf_or x α β
/-- Pullback compatibility of the canonical Galilean volume form (`\eqref{f*ofvolforms}`). -/
theorem mpullback_volumeForm :
    pullbackFormBetween f G'.volumeForm = (G'.pullback f hf_or).volumeForm :=
  DifferentialGeometry.GalileanManifold.mpullback_volumeForm G' f hf_or
/-- Pullback compatibility of the canonical Galilean dual top form (`\eqref{f*ofvolforms}`). -/
theorem dualTopFormAt_pullback (x : M) (α : Fin (n + 1) → (TangentSpace I x →L[ℝ] ℝ)) :
    G'.dualTopFormAt (f x) (fun j ↦ (α j).comp (mfderiv I' I f.symm (f x))) =
      (G'.pullback f hf_or).dualTopFormAt x α :=
  DifferentialGeometry.GalileanManifold.dualTopFormAt_pullback G' f hf_or x α
/-- Frame compatibility of the canonical Galilean top polyvector (`\eqref{f*ofvolforms}`). -/
theorem topPolyvectorAt_pullback_eq (x : M) {e' : Basis (Fin (n + 1)) ℝ (TangentSpace I' (f x))}
    (he' : IsGalileanAdaptedBasisAt G'.xi G'.h o' (f x) e') :
    (G'.pullback f hf_or).topPolyvectorAt x =
      frameTopPolyvector (e'.map (tangentDerivEquiv f x).symm.toLinearEquiv) :=
  DifferentialGeometry.GalileanManifold.topPolyvectorAt_pullback_eq G' f hf_or x he'
/-- Pullback compatibility of `kField lam = lam • (ξ ⊗ ξ)` (`\eqref{f*ofvolforms}`). -/
theorem kField_pullback (lam : ℝ) (x : M) (v w : TangentSpace I x) :
    G'.kField lam (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) =
      (G'.pullback f hf_or).kField lam x v w := by
  simp only [kField_apply, pullback_xi, pullbackFormBetween_apply]
  rw [show (fun i : Fin 1 ↦ mfderiv I I' f x (![v] i)) = ![mfderiv I I' f x v] by
      ext i; fin_cases i; rfl,
    show (fun i : Fin 1 ↦ mfderiv I I' f x (![w] i)) = ![mfderiv I I' f x w] by
      ext i; fin_cases i; rfl]
/-- Adapted-frame pullback compatibility of `kTensor = ξ ⊗ ξ` (`\eqref{f*ofvolforms}`). -/
theorem kTensor_pullback_adapted (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt (G'.pullback f hf_or).xi (G'.pullback f hf_or).h o x e)
    (a b : Fin (n + 1)) : G'.kTensor (f x) (mfderiv I I' f x (e a)) (mfderiv I I' f x (e b)) =
      (G'.pullback f hf_or).kTensor x (e a) (e b) := by
  let D := tangentDerivEquiv f x; let e' := e.map D.toLinearEquiv
  have he' : IsGalileanAdaptedBasisAt G'.xi G'.h o' (f x) e' := by
    have hD_or : _root_.Orientation.map (Fin (n + 1)) D.toLinearEquiv (o.orientationAt x) =
        o'.orientationAt (f x) :=
      (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o' f x D rfl).mp (hf_or x)
    refine ⟨by rw [Module.Basis.orientation_map, he.1, hD_or], fun c ↦ ?_, fun c d ↦ ?_⟩
    · have hc := he.2.1 c; rwa [pullback_xi, pullbackFormBetween_apply, show (fun i : Fin 1 ↦
        mfderiv I I' f x (![e c] i)) = ![e' c] by ext i; fin_cases i; rfl] at hc
    · rw [continuousDualBasis_map e D c, continuousDualBasis_map e D d]
      have hcd := he.2.2 c d; rw [pullback_h] at hcd; exact hcd
  change G'.kTensor (f x) (e' a) (e' b) = (G'.pullback f hf_or).kTensor x (e a) (e b)
  rw [kTensor_adapted G' he' a b, kTensor_adapted (G'.pullback f hf_or) he a b]
end
end GalileanManifold

namespace CarrollianManifold
section
variable (C' : CarrollianManifold I' M' o') (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f)
/-- Pullback of an oriented Carrollian manifold, recalled from `DifferentialGeometry`. -/
public abbrev pullback : CarrollianManifold I M o :=
  DifferentialGeometry.CarrollianManifold.pullback C' f hf_or
theorem pullback_xiTilde (x : M) :
    (C'.pullback f hf_or).xiTilde x = mfderiv I' I f.symm (f x) (C'.xiTilde (f x)) :=
  DifferentialGeometry.CarrollianManifold.pullback_xiTilde C' f hf_or x
theorem pullback_hTilde (x : M) (v w : TangentSpace I x) : (C'.pullback f hf_or).hTilde x v w =
    C'.hTilde (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) :=
  DifferentialGeometry.CarrollianManifold.pullback_hTilde C' f hf_or x v w
/-- Pullback compatibility of the canonical Carrollian volume form (`\eqref{f*ofvolforms}`). -/
theorem mpullback_volumeForm :
    pullbackFormBetween f C'.volumeForm = (C'.pullback f hf_or).volumeForm :=
  DifferentialGeometry.CarrollianManifold.mpullback_volumeForm C' f hf_or
/-- Pullback compatibility of the canonical Carrollian dual top form (`\eqref{f*ofvolforms}`). -/
theorem dualTopFormAt_pullback (x : M) (α : Fin (n + 1) → (TangentSpace I x →L[ℝ] ℝ)) :
    C'.dualTopFormAt (f x) (fun j ↦ (α j).comp (mfderiv I' I f.symm (f x))) =
      (C'.pullback f hf_or).dualTopFormAt x α :=
  DifferentialGeometry.CarrollianManifold.dualTopFormAt_pullback C' f hf_or x α
/-- Frame compatibility of the canonical Carrollian top polyvector (`\eqref{f*ofvolforms}`). -/
theorem topPolyvectorAt_pullback_eq (x : M) {e' : Basis (Fin (n + 1)) ℝ (TangentSpace I' (f x))}
    (he' : IsCarrollianAdaptedBasisAt C'.xiTilde C'.hTilde o' (f x) e') :
    (C'.pullback f hf_or).topPolyvectorAt x =
      frameTopPolyvector (e'.map (tangentDerivEquiv f x).symm.toLinearEquiv) :=
  DifferentialGeometry.CarrollianManifold.topPolyvectorAt_pullback_eq C' f hf_or x he'
/-- Pullback compatibility of `kTildeField lam = lam • (ξ̃ ⊗ ξ̃)` (`\eqref{f*ofvolforms}`). -/
theorem kTildeField_pullback (lam : ℝ) (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    C'.kTildeField lam (f x) (α.comp (mfderiv I' I f.symm (f x)))
        (β.comp (mfderiv I' I f.symm (f x))) =
      (C'.pullback f hf_or).kTildeField lam x α β := by
  simp only [kTildeField_apply, pullback_xiTilde]; rfl
/-- Adapted-frame pullback compatibility of `kTildeTensor = ξ̃ ⊗ ξ̃` (`\eqref{f*ofvolforms}`). -/
theorem kTildeTensor_pullback_adapted (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt (C'.pullback f hf_or).xiTilde
      (C'.pullback f hf_or).hTilde o x e) (a b : Fin (n + 1)) :
    C'.kTildeTensor (f x) ((continuousDualBasis e a).comp (mfderiv I' I f.symm (f x)))
        ((continuousDualBasis e b).comp (mfderiv I' I f.symm (f x))) =
      (C'.pullback f hf_or).kTildeTensor x (continuousDualBasis e a) (continuousDualBasis e b) := by
  let D := tangentDerivEquiv f x; let e' := e.map D.toLinearEquiv
  have he' : IsCarrollianAdaptedBasisAt C'.xiTilde C'.hTilde o' (f x) e' := by
    have hD_or : _root_.Orientation.map (Fin (n + 1)) D.toLinearEquiv (o.orientationAt x) =
        o'.orientationAt (f x) :=
      (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o' f x D rfl).mp (hf_or x)
    refine ⟨by rw [Module.Basis.orientation_map, he.1, hD_or], ?_, fun c d ↦ ?_⟩
    · have h0 := he.2.1; rw [pullback_xiTilde] at h0
      change D (e 0) = C'.xiTilde (f x); rw [h0]; exact D.apply_symm_apply (C'.xiTilde (f x))
    · have hcd := he.2.2 c d; rw [pullback_hTilde] at hcd; exact hcd
  have ha' : (continuousDualBasis e a).comp (mfderiv I' I f.symm (f x)) =
      continuousDualBasis e' a := (continuousDualBasis_map e D a).symm
  have hb' : (continuousDualBasis e b).comp (mfderiv I' I f.symm (f x)) =
      continuousDualBasis e' b := (continuousDualBasis_map e D b).symm
  rw [ha', hb', kTildeTensor_adapted C' he' a b, kTildeTensor_adapted (C'.pullback f hf_or) he a b]
end
end CarrollianManifold

end StructurePullback

end Papers.arxiv_2206_09788
