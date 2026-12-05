module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olgun Durmaz, Aydin Gezer, "Conjugate
   Connections and their Applications on Pure Metallic Metric Geometries", arXiv:2206.00957,
   https://arxiv.org/abs/2206.00957. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2206_00957.GeneralizedConjugate
public import Papers.arxiv_2206_00957.MetallicLike

import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Intended-Domain Non-Vacuity Witnesses and Statement-Discrepancy Counterexamples

This module constructs explicit smooth manifold witnesses on finite-dimensional Euclidean model
spaces demonstrating joint non-vacuity of the main definitions and theorems in `arXiv:2206.00957`,
together with compiling counterexamples on genuine carriers for the statement discrepancies
documented in `README.md#formalization-notes`.

## Main declarations

- `indefinitePlaneMetric`, `copperPlaneMetallic`, `statisticalPlaneConnection`, `planeOneForm`,
  `joint_nonvacuity_locallyMetallic_and_generalizedConjugate`: a `2`-dimensional indefinite
  pseudo-Riemannian manifold of signature `(1, -1)` equipped with a non-trivial, non-scalar
  metallic structure (`p = 1, q = 2`), a non-metric-compatible statistical `J`-connection, and a
  nonzero smooth `1`-form jointly inhabiting the hypotheses of Sections 1, 3, and 4.
- `counterexample_codazzi_conjugateConnection_ne`: compiling counterexample on the `2`-dimensional
  indefinite metallic manifold showing that Codazzi coupling of `(∇, J)`, `(∇*, J)`, and `(∇†, J)`
  does not imply `∇ = ∇*` or `∇ = ∇†`.
- `counterexample_lemma1_unrepaired_rhs`: compiling counterexample on `ℝ²` showing that the
  un-repaired right-hand side of Section 2, Lemma 1 (omitting `J` on `T^∇(X, J Y)`) disagrees with
  `nijenhuisTensor J`.
- `nontrivial_jConjugate_not_involutive_and_codazzi_iff`: concrete witness for non-involutivity of
  `∇^J` when `p ≠ 0` together with non-vacuous bi-directional Codazzi equivalence `(∇^J, J) ↔
  (∇, J)` for `p = 1 ≠ 0`.
- `splitSixMetric`, `quasiMetallicSixStructure`, `joint_nonvacuity_isQuasiMetallic`: a
  `6`-dimensional split-signature pseudo-Riemannian manifold with a non-integrable metallic
  structure (`p = 1, q = 2`, `N_J ≠ 0`) that satisfies `IsQuasiMetallic`.
- `euclideanThreeMetric`, `metallicLikeThreeStructure`, `metallicLikeStatConnection`,
  `joint_nonvacuity_metallicLike_tachibana`: a `3`-dimensional metallic-like statistical manifold
  with `J* ≠ J` (`¬ IsSelfAdjointEndo`), `¬ IsMetricCompatible`, and individually nonzero
  `Φ_J g` and `Φ_{J*} g` whose sum vanishes.

## Source correspondence

Supports non-vacuity verification and the formalization notes in `README.md#formalization-notes`
across Sections 1–5 of `main.tex` (`arXiv:2206.00957`).
-/

public section

open Bundle FiberBundle VectorField TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2206_00957

section ModelSpaceBuilders

private def toTan {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x := w

private def fromTan {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) : EuclideanSpace ℝ (Fin n) :=
  NormedSpace.fromTangentSpace x w

@[simp]
private lemma fromTan_toTan {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) :
    fromTan (toTan x w) = w :=
  rfl

private def constVec {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x :=
  w

private lemma mdifferentiableAt_constVec {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) :
    MDiffAt (T% (constVec w)) x :=
  (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)
    (V := constVec w) (x := x)).mpr (differentiableAt_const w)

private lemma contDiff_of_cmdiff_section {n : ℕ}
    {s : Π x : EuclideanSpace ℝ (Fin n), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x}
    (hs : CMDiff ∞ (T% s)) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ fromTan (s x)) :=
  ((contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin n))
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (n := ∞)).comp hs).contDiff

private lemma cmdiff_section_of_contDiff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
        (E := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x (toTan x (f x))) := by
  intro x
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact hf.contDiffAt.contMDiffAt

private def flatConnection (n : ℕ) :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → Type _) where
  toFun Y x := fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ fromTan (Y y)) x
  isCovariantDerivativeOnUniv := {
    add := by
      intro Y Y' x hY hY' _
      have dY : DifferentiableAt ℝ (fun y ↦ fromTan (Y y)) x :=
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)).mp hY
      have dY' : DifferentiableAt ℝ (fun y ↦ fromTan (Y' y)) x :=
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)).mp hY'
      exact fderiv_add dY dY'
    leibniz := by
      intro Y f x hY hf _
      have dY : DifferentiableAt ℝ (fun y ↦ fromTan (Y y)) x :=
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)).mp hY
      have df : DifferentiableAt ℝ f x := by
        refine differentiableWithinAt_univ.mp ?_
        simpa [extChartAt_self_eq] using
          hf.mdifferentiableWithinAt.differentiableWithinAt_comp_extChartAt_symm
      ext v
      have hsmul := congr($((fderiv_smul df dY)) (fromTan v))
      have hmv := TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) f x v
      change fderiv ℝ (fun y ↦ f y • fromTan (Y y)) x (fromTan v) =
        f x • fderiv ℝ (fun y ↦ fromTan (Y y)) x (fromTan v) + (d% f x v) • fromTan (Y x)
      rw [hmv]
      change fderiv ℝ (f • fun y ↦ fromTan (Y y)) x (fromTan v) =
        f x • fderiv ℝ (fun y ↦ fromTan (Y y)) x (fromTan v) +
          (fderiv ℝ f x (fromTan v)) • fromTan (Y x)
      rw [hsmul]
      simp [add_comm] }

private lemma flatConnection_isTorsionFree (n : ℕ) :
    (flatConnection n).IsTorsionFree := by
  rw [CovariantDerivative.isTorsionFree_iff]
  intro x X Y hX hY
  rw [mlieBracket_eq_lieBracket]
  rfl

private def liftEndo {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x :=
  L

private def liftBilinEndo {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x :=
  F

private def mkSmoothEndoSection {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ A p.1 p.2)) :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n));
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      fun x : EuclideanSpace ℝ (Fin n) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x⟯ where
  toFun x := liftEndo (A x) x
  contMDiff_toFun := by
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (F := EuclideanSpace ℝ (Fin n)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (G := EuclideanSpace ℝ (Fin n)) (W := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (fun x ↦ liftEndo (A x) x)).2 ?_
    intro s hs
    exact cmdiff_section_of_contDiff (fun x ↦ A x (fromTan (s x)))
      (hA.comp (contDiff_id.prodMk (contDiff_of_cmdiff_section hs)))

private def mkConstMetric {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnondeg : B.toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := EuclideanSpace ℝ (Fin n)) where
  toContMDiffSection := {
    toFun := fun _ ↦ B
    contMDiff_toFun := by
      let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedAddCommGroup
      let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedSpace
      refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (F := EuclideanSpace ℝ (Fin n)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (G := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (W := fun x : EuclideanSpace ℝ (Fin n) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ)
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (B : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ))).2 ?_
      intro s hs
      refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (F := EuclideanSpace ℝ (Fin n)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (G := ℝ) (W := Bundle.Trivial (EuclideanSpace ℝ (Fin n)) ℝ)
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (B (fromTan (s x)) :
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ))).2 ?_
      intro t ht
      have hpair : ContDiff ℝ ∞ (fun x ↦ B (fromTan (s x)) (fromTan (t x))) :=
        B.isBoundedBilinearMap.contDiff.comp
          ((contDiff_of_cmdiff_section hs).prodMk (contDiff_of_cmdiff_section ht))
      intro x
      rw [contMDiffAt_totalSpace_iff]
      exact ⟨contMDiffAt_id, hpair.contDiffAt.contMDiffAt⟩ }
  symm _ := hsymm
  nondegenerate _ := hnondeg

private lemma mkConstMetric_isLeviCivita_flatConnection {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnondeg : B.toBilinForm.Nondegenerate) :
    (mkConstMetric B hsymm hnondeg).IsLeviCivitaConnection (flatConnection n) where
  isMetricCompatible := by
    rw [(mkConstMetric B hsymm hnondeg).isMetricCompatible_def]
    intro x Y Z hY hZ v
    have dY : DifferentiableAt ℝ (fun y ↦ fromTan (Y y)) x :=
      (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)).mp hY
    have dZ : DifferentiableAt ℝ (fun y ↦ fromTan (Z y)) x :=
      (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)).mp hZ
    have hd := (B.isBoundedBilinearMap.hasFDerivAt (fromTan (Y x), fromTan (Z x))).comp x
      (dY.hasFDerivAt.prodMk dZ.hasFDerivAt)
    have hdf := congr($(hd.fderiv) (fromTan v))
    rw [TauCeti.mvfderiv_eq_fderiv_apply]
    change fderiv ℝ ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ B p.1 p.2) ∘
        fun y ↦ (fromTan (Y y), fromTan (Z y))) x (fromTan v) =
      B (fderiv ℝ (fun y ↦ fromTan (Y y)) x (fromTan v)) (fromTan (Z x)) +
        B (fromTan (Y x)) (fderiv ℝ (fun y ↦ fromTan (Z y)) x (fromTan v))
    rw [hdf]
    simp [IsBoundedBilinearMap.deriv, add_comm]
  torsion := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
    (flatConnection_isTorsionFree n)

private lemma extend_const_model_space {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    FiberBundle.extend (EuclideanSpace ℝ (Fin n)) u = constVec (fromTan u) := by
  ext y
  rw [TauCeti.Manifold.extend_eq_trivializationAt_symm]
  have h := congrArg Prod.snd
    ((trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x).apply_mk_symm (by simp : y ∈ _) u)
  simp only [trivializationAt_model_space_apply] at h
  exact h

private def mkConstOneForm {n : ℕ} (α : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ 1 :=
  TauCeti.SmoothForm.degreeOneEquiv.symm
    { toFun := fun _ ↦ α
      contMDiff_toFun := by
        refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (F := EuclideanSpace ℝ (Fin n)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (G := ℝ) (W := Bundle.Trivial (EuclideanSpace ℝ (Fin n)) ℝ)
          (fun x : EuclideanSpace ℝ (Fin n) ↦
            (α : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ))).2 ?_
        intro s hs
        have hcomp : ContDiff ℝ ∞ (fun x ↦ α (fromTan (s x))) :=
          α.contDiff.comp (contDiff_of_cmdiff_section hs)
        intro x
        rw [contMDiffAt_totalSpace_iff]
        exact ⟨contMDiffAt_id, hcomp.contDiffAt.contMDiffAt⟩ }

private lemma addOneForm_const_isTorsionFree {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (hsymm : ∀ u v : EuclideanSpace ℝ (Fin n), F u v = F v u) :
    ((flatConnection n).addOneForm (liftBilinEndo F)).IsTorsionFree := by
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  have hflat := (CovariantDerivative.isTorsionFree_iff (flatConnection n)).mp
    (flatConnection_isTorsionFree n) hX hY
  have heq : liftBilinEndo F x (Y x) (X x) = liftBilinEndo F x (X x) (Y x) :=
    hsymm (fromTan (Y x)) (fromTan (X x))
  simp only [CovariantDerivative.addOneForm_apply, add_apply, heq, add_sub_add_right_eq_sub]
  exact hflat

private lemma addOneForm_const_isParallel_constEndo {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcomm : ∀ w v : EuclideanSpace ℝ (Fin n), F (L w) v = L (F w v))
    (hL : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ L p.2)) :
    IsParallelEndo ((flatConnection n).addOneForm (liftBilinEndo F))
      (mkSmoothEndoSection (fun _ ↦ L) hL) := by
  rw [isParallelEndo_iff_forall]
  intro x Y hY v
  have dY : DifferentiableAt ℝ (fun y ↦ fromTan (Y y)) x :=
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)).mp hY
  have hfderiv : fderiv ℝ (fun y ↦ L (fromTan (Y y))) x (fromTan v) =
      L (fderiv ℝ (fun y ↦ fromTan (Y y)) x (fromTan v)) :=
    congr($((L.hasFDerivAt.comp x dY.hasFDerivAt).fderiv) (fromTan v))
  simp only [CovariantDerivative.addOneForm_apply, add_apply]
  change toTan x (fderiv ℝ (fun y ↦ L (fromTan (Y y))) x (fromTan v) +
      F (L (fromTan (Y x))) (fromTan v)) =
    toTan x (L (fderiv ℝ (fun y ↦ fromTan (Y y)) x (fromTan v) +
      F (fromTan (Y x)) (fromTan v)))
  rw [hfderiv, map_add, hcomm (fromTan (Y x)) (fromTan v)]

private lemma addOneForm_const_derivBilinear_constMetric {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := EuclideanSpace ℝ (Fin n)))
    (hg : ∀ (z : EuclideanSpace ℝ (Fin n))
      (a b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z),
      g z a b = B (fromTan a) (fromTan b))
    (x : EuclideanSpace ℝ (Fin n))
    (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    ((flatConnection n).addOneForm (liftBilinEndo F)).derivBilinearTensor g x u v w =
      -B (F (fromTan u) (fromTan w)) (fromTan v) -
        B (fromTan u) (F (fromTan v) (fromTan w)) := by
  let cov := (flatConnection n).addOneForm (liftBilinEndo F)
  have hb : ∀ ⦃σ ρ : Π z : EuclideanSpace ℝ (Fin n),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z⦄,
      MDiffAt (T% σ) x → MDiffAt (T% ρ) x → MDiffAt (fun z ↦ g z (σ z) (ρ z)) x :=
    fun _ _ ↦ g.mdifferentiableAt_apply
  rw [cov.derivBilinearTensor_apply_eq_extend hb u v w]
  rw [extend_const_model_space u, extend_const_model_space v]
  have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun z ↦ g z (constVec (fromTan u) z) (constVec (fromTan v) z)) x w = 0 := by
    have hfun : (fun z ↦ g z (constVec (fromTan u) z) (constVec (fromTan v) z)) =
        fun _ : EuclideanSpace ℝ (Fin n) ↦ B (fromTan u) (fromTan v) :=
      funext fun z ↦ hg z _ _
    rw [hfun, TauCeti.mvfderiv_eq_fderiv_apply]
    simp only [fderiv_const_apply]
    rfl
  have hcu : cov (constVec (fromTan u)) x w = toTan x (F (fromTan u) (fromTan w)) := by
    simp only [cov, CovariantDerivative.addOneForm_apply, add_apply]
    change toTan x (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ fromTan u) x (fromTan w) +
      F (fromTan u) (fromTan w)) = _
    simp
  have hcv : cov (constVec (fromTan v)) x w = toTan x (F (fromTan v) (fromTan w)) := by
    simp only [cov, CovariantDerivative.addOneForm_apply, add_apply]
    change toTan x (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ fromTan v) x (fromTan w) +
      F (fromTan v) (fromTan w)) = _
    simp
  rw [hmv, hcu, hcv, hg, hg]
  change (0 : ℝ) - B (F (fromTan u) (fromTan w)) (fromTan v) -
      B (fromTan u) (F (fromTan v) (fromTan w)) = _
  ring

end ModelSpaceBuilders

section PlaneWitnessesAndCounterexamples

private def e2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i 1

private def lorentzPlaneBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ u 0 * v 0 - u 1 * v 1)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

@[simp]
private lemma lorentzPlaneBilin_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    lorentzPlaneBilin u v = u 0 * v 0 - u 1 * v 1 :=
  rfl

/-- Smooth nondegenerate metric `g(u, v) = u₀ v₀ - u₁ v₁` of indefinite signature `(1, -1)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def indefinitePlaneMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) :=
  mkConstMetric lorentzPlaneBilin
    ⟨fun u v ↦ by simp; ring⟩
    ⟨fun u hu ↦ by
      ext i
      fin_cases i
      · simpa [e2] using hu (e2 0)
      · have h1 : -u.ofLp 1 = 0 := by simpa [e2] using hu (e2 1)
        exact neg_eq_zero.mp h1,
     fun v hv ↦ by
      ext i
      fin_cases i
      · simpa [e2] using hv (e2 0)
      · have h1 : -v.ofLp 1 = 0 := by simpa [e2] using hv (e2 1)
        exact neg_eq_zero.mp h1⟩

private def copperPlaneCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![2 * u 0, -u 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp; ring }

@[simp]
private lemma copperPlaneCLM_apply (u : EuclideanSpace ℝ (Fin 2)) :
    copperPlaneCLM u = WithLp.toLp 2 ![2 * u 0, -u 1] :=
  rfl

private lemma copperPlaneCLM_sq (v : EuclideanSpace ℝ (Fin 2)) :
    copperPlaneCLM (copperPlaneCLM v) = (1 : ℝ) • copperPlaneCLM v + (2 : ℝ) • v := by
  ext i
  fin_cases i <;> simp <;> ring

private lemma bijective_copperPlaneCLM : Function.Bijective copperPlaneCLM :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun v ↦ (2⁻¹ : ℝ) • (copperPlaneCLM v - v),
     fun v ↦ by
       dsimp only
       rw [copperPlaneCLM_sq v, one_smul, add_sub_cancel_left]
       module,
     fun v ↦ by
       dsimp only
       rw [map_smul, map_sub, copperPlaneCLM_sq v, one_smul, add_sub_cancel_left]
       module⟩

/-- Non-trivial, non-scalar metallic structure `J(u₀, u₁) = (2 u₀, -u₁)` with `p = 1, q = 2`
(`J² = J + 2 I`) on `EuclideanSpace ℝ (Fin 2)`. -/
def copperPlaneMetallic :
    MetallicStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toContMDiffSection := mkSmoothEndoSection (fun _ ↦ copperPlaneCLM)
    (copperPlaneCLM.contDiff.comp contDiff_snd)
  bijective _ := bijective_copperPlaneCLM
  p := 1
  q := 2
  sq_eq _ v := copperPlaneCLM_sq v

/-- `copperPlaneMetallic` is `indefinitePlaneMetric`-self-adjoint. -/
theorem isSelfAdjointEndo_copperPlaneMetallic :
    IsSelfAdjointEndo indefinitePlaneMetric copperPlaneMetallic.toContMDiffSection := by
  rw [isSelfAdjointEndo_iff]
  intro x u v
  change lorentzPlaneBilin (copperPlaneCLM (fromTan u)) (fromTan v) =
    lorentzPlaneBilin (fromTan u) (copperPlaneCLM (fromTan v))
  simp
  ring

private def statPlaneBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun w v ↦ WithLp.toLp 2 ![v 0 * w 0, v 1 * w 1])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp]
private lemma statPlaneBilin_apply (w v : EuclideanSpace ℝ (Fin 2)) :
    statPlaneBilin w v = WithLp.toLp 2 ![v 0 * w 0, v 1 * w 1] :=
  rfl

/-- Non-metric-compatible torsion-free statistical `J`-connection on `EuclideanSpace ℝ (Fin 2)`
defined by `∇_v Y = dY(v) + (v₀ Y₀, v₁ Y₁)`. -/
def statisticalPlaneConnection :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _) :=
  (flatConnection 2).addOneForm (liftBilinEndo statPlaneBilin)

/-- Nonzero smooth `1`-form `τ(v) = v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def planeOneForm :
    TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
  mkConstOneForm (EuclideanSpace.proj 0)

private lemma statisticalPlaneConnection_isTorsionFree :
    statisticalPlaneConnection.IsTorsionFree :=
  addOneForm_const_isTorsionFree statPlaneBilin fun u v ↦ by
    ext i; fin_cases i <;> simp [mul_comm]

private lemma statisticalPlaneConnection_isParallel :
    IsParallelEndo statisticalPlaneConnection copperPlaneMetallic.toContMDiffSection :=
  addOneForm_const_isParallel_constEndo statPlaneBilin copperPlaneCLM
    (fun w v ↦ by ext i; fin_cases i <;> simp; ring)
    (copperPlaneCLM.contDiff.comp contDiff_snd)

private lemma statisticalPlaneConnection_derivBilinear (x : EuclideanSpace ℝ (Fin 2))
    (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    statisticalPlaneConnection.derivBilinearTensor indefinitePlaneMetric x u v w =
      -2 * (fromTan u 0 * fromTan v 0 * fromTan w 0) +
        2 * (fromTan u 1 * fromTan v 1 * fromTan w 1) := by
  rw [statisticalPlaneConnection, addOneForm_const_derivBilinear_constMetric statPlaneBilin
    lorentzPlaneBilin indefinitePlaneMetric (fun _ _ _ ↦ rfl)]
  simp
  ring

private lemma statisticalPlaneConnection_isCodazziPair :
    indefinitePlaneMetric.IsCodazziPair statisticalPlaneConnection := by
  rw [indefinitePlaneMetric.isCodazziPair_iff]
  intro x u v w
  have h1 := statisticalPlaneConnection_derivBilinear x v w u
  have h2 := statisticalPlaneConnection_derivBilinear x u w v
  linarith

private lemma not_isTrivial_copperPlaneMetallic : ¬ copperPlaneMetallic.IsTrivial := by
  rw [MetallicStructure.isTrivial_iff]
  change (1 : ℝ) ≠ 0
  norm_num

/-- Joint non-vacuity witness on an indefinite `2`-dimensional metallic statistical manifold:
`indefinitePlaneMetric` is genuinely indefinite (`∃ u, g u u > 0` and `∃ v, g v v < 0`),
`copperPlaneMetallic` is non-trivial (`p = 1, q = 2`), `statisticalPlaneConnection` is a
torsion-free `J`-connection forming a Codazzi pair with `g` while failing metric compatibility
(`C ≠ 0`), `(M, J, g)` is locally metallic, and generalized conjugation and dual-projective
equivalence act non-trivially along `planeOneForm`. -/
theorem joint_nonvacuity_locallyMetallic_and_generalizedConjugate :
    (∃ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)),
        indefinitePlaneMetric (0 : EuclideanSpace ℝ (Fin 2)) u u > 0) ∧
      (∃ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)),
        indefinitePlaneMetric (0 : EuclideanSpace ℝ (Fin 2)) v v < 0) ∧
      ¬ copperPlaneMetallic.IsTrivial ∧
      IsSelfAdjointEndo indefinitePlaneMetric copperPlaneMetallic.toContMDiffSection ∧
      statisticalPlaneConnection.IsTorsionFree ∧
      IsParallelEndo statisticalPlaneConnection copperPlaneMetallic.toContMDiffSection ∧
      indefinitePlaneMetric.IsCodazziPair statisticalPlaneConnection ∧
      ¬ indefinitePlaneMetric.IsMetricCompatible statisticalPlaneConnection ∧
      IsLocallyMetallic indefinitePlaneMetric copperPlaneMetallic ∧
      genConjugateConnection indefinitePlaneMetric statisticalPlaneConnection planeOneForm =
        genConjugateConnection
          (twinMetric indefinitePlaneMetric copperPlaneMetallic
            isSelfAdjointEndo_copperPlaneMetallic)
          statisticalPlaneConnection planeOneForm ∧
      dualProjEquivConnection indefinitePlaneMetric statisticalPlaneConnection planeOneForm ≠
        statisticalPlaneConnection := by
  let x0 : EuclideanSpace ℝ (Fin 2) := 0
  let u0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0 := toTan x0 (e2 0)
  let u1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0 := toTan x0 (e2 1)
  refine ⟨⟨u0, ?_⟩, ⟨u1, ?_⟩, not_isTrivial_copperPlaneMetallic,
    isSelfAdjointEndo_copperPlaneMetallic, statisticalPlaneConnection_isTorsionFree,
    statisticalPlaneConnection_isParallel, statisticalPlaneConnection_isCodazziPair, ?_,
    isLocallyMetallic_of_isParallelEndo_of_isCodazziPair indefinitePlaneMetric copperPlaneMetallic
      isSelfAdjointEndo_copperPlaneMetallic statisticalPlaneConnection_isTorsionFree
      statisticalPlaneConnection_isParallel statisticalPlaneConnection_isCodazziPair,
    genConjugateConnection_twinMetric_eq_of_isParallelEndo indefinitePlaneMetric
      statisticalPlaneConnection planeOneForm isSelfAdjointEndo_copperPlaneMetallic
      statisticalPlaneConnection_isParallel, ?_⟩
  · change lorentzPlaneBilin (e2 0) (e2 0) > 0
    simp [e2]
  · change lorentzPlaneBilin (e2 1) (e2 1) < 0
    simp [e2]
  · rw [indefinitePlaneMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero]
    intro h
    have h0 : statisticalPlaneConnection.derivBilinearTensor indefinitePlaneMetric x0
        u0 u0 u0 = 0 := by
      rw [h x0]; rfl
    rw [statisticalPlaneConnection_derivBilinear] at h0
    simp [u0, e2] at h0
  · intro heq
    have h0 := congrArg
      (fun c : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ↦
        indefinitePlaneMetric x0 u0 (c (constVec (e2 0)) x0 u0)) heq
    simp only [dualProjEquivConnection_apply, map_sub, map_smul, smul_eq_mul,
      indefinitePlaneMetric.apply_apply_sharp, ContinuousLinearMap.coe_coe] at h0
    have h1 : indefinitePlaneMetric x0 u0 (constVec (e2 0) x0) *
        (TauCeti.SmoothForm.degreeOneEquiv planeOneForm x0) u0 = 0 := by linarith
    have htau : (TauCeti.SmoothForm.degreeOneEquiv planeOneForm x0) u0 = 1 := by
      rw [planeOneForm, mkConstOneForm, LinearEquiv.apply_symm_apply]
      change (EuclideanSpace.proj (0 : Fin 2)) (e2 0) = 1
      simp [e2]
    have hg0 : indefinitePlaneMetric x0 u0 (constVec (e2 0) x0) = 1 := by
      change lorentzPlaneBilin (e2 0) (e2 0) = 1
      simp [e2]
    rw [hg0, htau] at h1
    norm_num at h1

/-- Compiling counterexample showing that on the indefinite metallic pseudo-Riemannian manifold
`(ℝ², copperPlaneMetallic, indefinitePlaneMetric)`, all three pairs `(∇, J)`, `(∇*, J)`, and
`(∇†, J)` are Codazzi-coupled for `∇ = statisticalPlaneConnection`, yet neither `∇*` nor `∇†`
equals `∇` (their connection-difference tensors from `∇` are nonzero). -/
theorem counterexample_codazzi_conjugateConnection_ne :
    let g := indefinitePlaneMetric
    let J := copperPlaneMetallic
    let G := twinMetric g J isSelfAdjointEndo_copperPlaneMetallic
    let cov := statisticalPlaneConnection
    ¬ J.IsTrivial ∧
      IsCodazziEndo cov J.toContMDiffSection ∧
      IsCodazziEndo (g.conjugateConnection cov) J.toContMDiffSection ∧
      IsCodazziEndo (G.conjugateConnection cov) J.toContMDiffSection ∧
      (g.conjugateConnection cov).difference cov ≠ 0 ∧
      (G.conjugateConnection cov).difference cov ≠ 0 := by
  intro g J G cov
  let x0 : EuclideanSpace ℝ (Fin 2) := 0
  let u0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0 := toTan x0 (e2 0)
  have hpar := statisticalPlaneConnection_isParallel
  have hparStar := hpar.conjugateConnection g isSelfAdjointEndo_copperPlaneMetallic
  have hparDag := hpar.twinConjugateConnection g isSelfAdjointEndo_copperPlaneMetallic
  refine ⟨not_isTrivial_copperPlaneMetallic,
    IsCodazziEndo.of_isParallelEndo hpar,
    IsCodazziEndo.of_isParallelEndo hparStar,
    IsCodazziEndo.of_isParallelEndo hparDag, ?_, ?_⟩
  · intro hdiff
    have h0 : g x0 u0 ((g.conjugateConnection cov).difference cov x0 u0 u0) = 0 := by
      have hz : (g.conjugateConnection cov).difference cov x0 u0 u0 = 0 := by
        rw [hdiff]; rfl
      rw [hz, map_zero]
    rw [CovariantDerivative.difference_apply_eq_extend, sub_apply,
      ← derivBilinearTensor_eq_apply_conjugateConnection_sub,
      statisticalPlaneConnection_derivBilinear] at h0
    simp [u0, e2] at h0
  · intro hdiff
    have h0 : G x0 u0 ((G.conjugateConnection cov).difference cov x0 u0 u0) = 0 := by
      have hz : (G.conjugateConnection cov).difference cov x0 u0 u0 = 0 := by
        rw [hdiff]; rfl
      rw [hz, map_zero]
    rw [CovariantDerivative.difference_apply_eq_extend, sub_apply,
      ← derivBilinearTensor_eq_apply_conjugateConnection_sub,
      hpar.derivBilinearTensor_twinMetric g isSelfAdjointEndo_copperPlaneMetallic,
      statisticalPlaneConnection_derivBilinear] at h0
    have hJu0 : fromTan (J x0 u0) = copperPlaneCLM (e2 0) := rfl
    rw [hJu0] at h0
    simp [u0, e2] at h0

private def torsionCounterBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun w v ↦ WithLp.toLp 2 ![v 1 * w 0, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)

@[simp]
private lemma torsionCounterBilin_apply (w v : EuclideanSpace ℝ (Fin 2)) :
    torsionCounterBilin w v = WithLp.toLp 2 ![v 1 * w 0, 0] :=
  rfl

/-- Compiling counterexample on `ℝ²` with the non-trivial metallic structure
`J = copperPlaneMetallic`: there exist a connection `cov` and tangent vectors `u, v` at `0` such
that `(cov, J)` is Codazzi-coupled (indeed `∇ J = 0`), while the expression
`-J²(T(u, v)) + T(u, J v) + J(T(J u, v)) - T(J u, J v)` (omitting `J` on the second term) fails to
equal `nijenhuisTensor J 0 u v`. -/
theorem counterexample_lemma1_unrepaired_rhs :
    ∃ (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _))
      (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2))),
      ¬ copperPlaneMetallic.IsTrivial ∧
        IsCodazziEndo cov copperPlaneMetallic.toContMDiffSection ∧
        nijenhuisTensor copperPlaneMetallic.toContMDiffSection
            (0 : EuclideanSpace ℝ (Fin 2)) u v ≠
          -copperPlaneMetallic (0 : EuclideanSpace ℝ (Fin 2))
              (copperPlaneMetallic (0 : EuclideanSpace ℝ (Fin 2))
                (cov.torsion (0 : EuclideanSpace ℝ (Fin 2)) u v)) +
            cov.torsion (0 : EuclideanSpace ℝ (Fin 2)) u
              (copperPlaneMetallic (0 : EuclideanSpace ℝ (Fin 2)) v) +
            copperPlaneMetallic (0 : EuclideanSpace ℝ (Fin 2))
              (cov.torsion (0 : EuclideanSpace ℝ (Fin 2))
                (copperPlaneMetallic (0 : EuclideanSpace ℝ (Fin 2)) u) v) -
            cov.torsion (0 : EuclideanSpace ℝ (Fin 2))
              (copperPlaneMetallic (0 : EuclideanSpace ℝ (Fin 2)) u)
              (copperPlaneMetallic (0 : EuclideanSpace ℝ (Fin 2)) v) := by
  let x0 : EuclideanSpace ℝ (Fin 2) := 0
  let cov := (flatConnection 2).addOneForm (liftBilinEndo torsionCounterBilin)
  have hpar : IsParallelEndo cov copperPlaneMetallic.toContMDiffSection :=
    addOneForm_const_isParallel_constEndo torsionCounterBilin copperPlaneCLM
      (fun w v ↦ by ext i; fin_cases i <;> simp; ring)
      (copperPlaneCLM.contDiff.comp contDiff_snd)
  let u0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0 := toTan x0 (e2 0)
  let u1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0 := toTan x0 (e2 1)
  refine ⟨cov, u0, u1, not_isTrivial_copperPlaneMetallic,
    IsCodazziEndo.of_isParallelEndo hpar, ?_⟩
  have hN : nijenhuisTensor copperPlaneMetallic.toContMDiffSection x0 u0 u1 = 0 := by
    have hnij := nijenhuisTensor_eq_fderiv copperPlaneMetallic.toContMDiffSection
      (fun _ ↦ copperPlaneCLM) x0 (Filter.Eventually.of_forall fun _ ↦ rfl) (e2 0) (e2 1)
    simp only [fderiv_const_apply, zero_apply, sub_self, map_zero, add_zero] at hnij
    exact hnij
  have ht (a b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0) :
      fromTan (cov.torsion x0 a b) =
        torsionCounterBilin (fromTan b) (fromTan a) -
          torsionCounterBilin (fromTan a) (fromTan b) := by
    have h := cov.torsion_apply
      (mdifferentiableAt_constVec (fromTan a) x0)
      (mdifferentiableAt_constVec (fromTan b) x0)
    have hmlie : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (constVec (fromTan a)) (constVec (fromTan b)) x0 = 0 :=
      mlieBracket_const_model_space ..
    have hca : cov (constVec (fromTan a)) x0 b =
        toTan x0 (torsionCounterBilin (fromTan a) (fromTan b)) := by
      simp only [cov, CovariantDerivative.addOneForm_apply, add_apply]
      change toTan x0
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ fromTan a) x0 (fromTan b) +
          torsionCounterBilin (fromTan a) (fromTan b)) = _
      simp
    have hcb : cov (constVec (fromTan b)) x0 a =
        toTan x0 (torsionCounterBilin (fromTan b) (fromTan a)) := by
      simp only [cov, CovariantDerivative.addOneForm_apply, add_apply]
      change toTan x0
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ fromTan b) x0 (fromTan a) +
          torsionCounterBilin (fromTan b) (fromTan a)) = _
      simp
    have ha : constVec (fromTan a) x0 = a := rfl
    have hb : constVec (fromTan b) x0 = b := rfl
    rw [ha, hb] at h
    rw [h, hmlie, sub_zero, hcb, hca]
    rfl
  rw [hN]
  intro heq
  let rhs := -copperPlaneMetallic x0 (copperPlaneMetallic x0 (cov.torsion x0 u0 u1)) +
    cov.torsion x0 u0 (copperPlaneMetallic x0 u1) +
    copperPlaneMetallic x0 (cov.torsion x0 (copperPlaneMetallic x0 u0) u1) -
    cov.torsion x0 (copperPlaneMetallic x0 u0) (copperPlaneMetallic x0 u1)
  have heq' : (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0) = rhs := heq
  have hval : fromTan rhs 0 = 0 := by
    change fromTan rhs 0 = fromTan (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0) 0
    rw [← heq']
  have hrhs : fromTan rhs =
      -copperPlaneCLM (copperPlaneCLM (fromTan (cov.torsion x0 u0 u1))) +
        fromTan (cov.torsion x0 u0 (copperPlaneMetallic x0 u1)) +
        copperPlaneCLM (fromTan (cov.torsion x0 (copperPlaneMetallic x0 u0) u1)) -
        fromTan (cov.torsion x0 (copperPlaneMetallic x0 u0) (copperPlaneMetallic x0 u1)) := rfl
  rw [hrhs, ht, ht, ht, ht] at hval
  have hJu0 : fromTan (copperPlaneMetallic x0 u0) = copperPlaneCLM (e2 0) := rfl
  have hJu1 : fromTan (copperPlaneMetallic x0 u1) = copperPlaneCLM (e2 1) := rfl
  rw [hJu0, hJu1] at hval
  simp [u0, u1, e2] at hval
  norm_num at hval

private def nonCodazziBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun w v ↦ WithLp.toLp 2 ![v 0 * w 1, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)

@[simp]
private lemma nonCodazziBilin_apply (w v : EuclideanSpace ℝ (Fin 2)) :
    nonCodazziBilin w v = WithLp.toLp 2 ![v 0 * w 1, 0] :=
  rfl

/-- Concrete witness for non-involutivity of `J`-conjugation and bi-directional Codazzi equivalence
when `p ≠ 0`: for the non-trivial metallic structure `J = copperPlaneMetallic` (`p = 1 ≠ 0`),
`(∇^J, J)` is Codazzi-coupled iff `(∇, J)` is Codazzi-coupled for every connection `∇`, while there
exists a connection `cov` for which `(∇^J)^J` differs from `∇` and neither `(cov, J)` nor
`(cov^J, J)` is Codazzi-coupled. -/
theorem nontrivial_jConjugate_not_involutive_and_codazzi_iff :
    ¬ copperPlaneMetallic.IsTrivial ∧
      (∀ c : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _),
        IsCodazziEndo (jConjugateConnection c copperPlaneMetallic)
          copperPlaneMetallic.toContMDiffSection ↔
          IsCodazziEndo c copperPlaneMetallic.toContMDiffSection) ∧
      ∃ cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _),
        (jConjugateConnection (jConjugateConnection cov copperPlaneMetallic)
            copperPlaneMetallic).difference cov ≠ 0 ∧
          ¬ IsCodazziEndo cov copperPlaneMetallic.toContMDiffSection ∧
          ¬ IsCodazziEndo (jConjugateConnection cov copperPlaneMetallic)
            copperPlaneMetallic.toContMDiffSection := by
  refine ⟨not_isTrivial_copperPlaneMetallic,
    fun c ↦ isCodazziEndo_jConjugateConnection_iff c copperPlaneMetallic, ?_⟩
  let x0 : EuclideanSpace ℝ (Fin 2) := 0
  let cov := (flatConnection 2).addOneForm (liftBilinEndo nonCodazziBilin)
  let u0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0 := toTan x0 (e2 0)
  let u1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0 := toTan x0 (e2 1)
  have hhom (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x0) :
      fromTan (cov.hom cov copperPlaneMetallic.toContMDiffSection x0 u v) =
        nonCodazziBilin (copperPlaneCLM (fromTan v)) (fromTan u) -
          copperPlaneCLM (nonCodazziBilin (fromTan v) (fromTan u)) := by
    rw [cov.hom_apply_eq_extend cov (copperPlaneMetallic.mdifferentiableAt x0) u v,
      extend_const_model_space v]
    have h1 : cov (fun y ↦ copperPlaneMetallic y (constVec (fromTan v) y)) x0 u =
        toTan x0 (nonCodazziBilin (copperPlaneCLM (fromTan v)) (fromTan u)) := by
      simp only [cov, CovariantDerivative.addOneForm_apply, add_apply]
      change toTan x0
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ copperPlaneCLM (fromTan v)) x0 (fromTan u) +
          nonCodazziBilin (copperPlaneCLM (fromTan v)) (fromTan u)) = _
      simp
    have h2 : cov (constVec (fromTan v)) x0 u =
        toTan x0 (nonCodazziBilin (fromTan v) (fromTan u)) := by
      simp only [cov, CovariantDerivative.addOneForm_apply, add_apply]
      change toTan x0
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ fromTan v) x0 (fromTan u) +
          nonCodazziBilin (fromTan v) (fromTan u)) = _
      simp
    rw [h1, h2]
    rfl
  have hne0 : cov.hom cov copperPlaneMetallic.toContMDiffSection x0 u0 u1 ≠ 0 := by
    intro h
    have h0 : fromTan (cov.hom cov copperPlaneMetallic.toContMDiffSection x0 u0 u1) 0 = 0 := by
      rw [h]; rfl
    rw [hhom] at h0
    simp [u0, u1, e2] at h0
    norm_num at h0
  have hncod : ¬ IsCodazziEndo cov copperPlaneMetallic.toContMDiffSection := by
    intro hc
    have heq : fromTan (cov.hom cov copperPlaneMetallic.toContMDiffSection x0 u0 u1) 0 =
        fromTan (cov.hom cov copperPlaneMetallic.toContMDiffSection x0 u1 u0) 0 :=
      congrArg (fun z ↦ fromTan z 0) (hc.hom_comm x0 u0 u1)
    rw [hhom, hhom] at heq
    simp [u0, u1, e2] at heq
    norm_num at heq
  refine ⟨cov, ?_, hncod,
    mt (isCodazziEndo_jConjugateConnection_iff cov copperPlaneMetallic).mp hncod⟩
  intro hdiff
  have h0 : (jConjugateConnection (jConjugateConnection cov copperPlaneMetallic)
      copperPlaneMetallic).difference cov x0 u1 u0 = 0 := by
    rw [hdiff]; rfl
  have hd : MDiffAt (T% (FiberBundle.extend (EuclideanSpace ℝ (Fin 2)) u1)) x0 :=
    mdifferentiableAt_extend ..
  rw [CovariantDerivative.difference_apply_eq_extend, sub_apply,
    jConjugateConnection_jConjugateConnection_apply cov copperPlaneMetallic hd u0,
    extend_apply_self, add_sub_cancel_left] at h0
  have hp1 : copperPlaneMetallic.p = 1 := rfl
  rw [hp1, one_smul] at h0
  exact hne0 ((copperPlaneMetallic.inv.bijective x0).injective
    ((copperPlaneMetallic.inv.bijective x0).injective (by simpa using h0)))

end PlaneWitnessesAndCounterexamples

section QuasiMetallicSixWitness

private def e6 (i : Fin 6) : EuclideanSpace ℝ (Fin 6) :=
  EuclideanSpace.single i 1

private def splitSixBilin :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ u 0 * v 3 + u 3 * v 0 + u 1 * v 4 + u 4 * v 1 + u 2 * v 5 + u 5 * v 2)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

@[simp]
private lemma splitSixBilin_apply (u v : EuclideanSpace ℝ (Fin 6)) :
    splitSixBilin u v =
      u 0 * v 3 + u 3 * v 0 + u 1 * v 4 + u 4 * v 1 + u 2 * v 5 + u 5 * v 2 :=
  rfl

/-- Smooth split-signature nondegenerate metric on `EuclideanSpace ℝ (Fin 6)` pairing coordinates
`(0, 1, 2)` with `(3, 4, 5)`. -/
def splitSixMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 6))) (M := EuclideanSpace ℝ (Fin 6)) :=
  mkConstMetric splitSixBilin
    ⟨fun u v ↦ by simp; ring⟩
    ⟨fun u hu ↦ by
      ext i
      fin_cases i
      · simpa [e6] using hu (e6 3)
      · simpa [e6] using hu (e6 4)
      · simpa [e6] using hu (e6 5)
      · simpa [e6] using hu (e6 0)
      · simpa [e6] using hu (e6 1)
      · simpa [e6] using hu (e6 2),
     fun v hv ↦ by
      ext i
      fin_cases i
      · simpa [e6] using hv (e6 3)
      · simpa [e6] using hv (e6 4)
      · simpa [e6] using hv (e6 5)
      · simpa [e6] using hv (e6 0)
      · simpa [e6] using hv (e6 1)
      · simpa [e6] using hv (e6 2)⟩

private def quasiSixBase : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![2 * u 0, 2 * u 1, -u 2, 2 * u 3, 2 * u 4, -u 5]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp]
private lemma quasiSixBase_apply (u : EuclideanSpace ℝ (Fin 6)) :
    quasiSixBase u = WithLp.toLp 2 ![2 * u 0, 2 * u 1, -u 2, 2 * u 3, 2 * u 4, -u 5] :=
  rfl

private def quasiSixPerturb :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun x u ↦ WithLp.toLp 2 ![0, 0, 0,
      (3 / 2 : ℝ) * x 1 * u 2,
      -(3 / 2 : ℝ) * x 0 * u 2,
      (3 / 2 : ℝ) * (x 1 * u 0 - x 0 * u 1)])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp]
private lemma quasiSixPerturb_apply (x u : EuclideanSpace ℝ (Fin 6)) :
    quasiSixPerturb x u = WithLp.toLp 2 ![0, 0, 0,
      (3 / 2 : ℝ) * x 1 * u 2,
      -(3 / 2 : ℝ) * x 0 * u 2,
      (3 / 2 : ℝ) * (x 1 * u 0 - x 0 * u 1)] :=
  rfl

private def quasiSixCLM (x : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  quasiSixBase + quasiSixPerturb x

@[simp]
private lemma quasiSixCLM_apply (x u : EuclideanSpace ℝ (Fin 6)) :
    quasiSixCLM x u = quasiSixBase u + quasiSixPerturb x u :=
  rfl

private lemma quasiSixCLM_sq (x u : EuclideanSpace ℝ (Fin 6)) :
    quasiSixCLM x (quasiSixCLM x u) = (1 : ℝ) • quasiSixCLM x u + (2 : ℝ) • u := by
  ext i
  fin_cases i <;> simp <;> ring

private lemma bijective_quasiSixCLM (x : EuclideanSpace ℝ (Fin 6)) :
    Function.Bijective (quasiSixCLM x) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun v ↦ (2⁻¹ : ℝ) • (quasiSixCLM x v - v),
     fun v ↦ by
       dsimp only
       rw [quasiSixCLM_sq x v, one_smul, add_sub_cancel_left]
       module,
     fun v ↦ by
       dsimp only
       rw [map_smul, map_sub, quasiSixCLM_sq x v, one_smul, add_sub_cancel_left]
       module⟩

private lemma contDiff_quasiSixCLM :
    ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6) ↦ quasiSixCLM p.1 p.2) := by
  have h1 : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6) ↦ quasiSixBase p.2) :=
    quasiSixBase.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6) ↦ quasiSixPerturb p.1 p.2) :=
    quasiSixPerturb.isBoundedBilinearMap.contDiff
  exact h1.add h2

/-- Non-integrable smooth metallic structure (`p = 1, q = 2`, `J² = J + 2 I`) on
`EuclideanSpace ℝ (Fin 6)` whose Tachibana cyclic sum with respect to `splitSixMetric` vanishes
identically. -/
def quasiMetallicSixStructure :
    MetallicStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6)) where
  toContMDiffSection := mkSmoothEndoSection quasiSixCLM contDiff_quasiSixCLM
  bijective x := bijective_quasiSixCLM x
  p := 1
  q := 2
  sq_eq x v := quasiSixCLM_sq x (fromTan v)

/-- `quasiMetallicSixStructure` is self-adjoint with respect to `splitSixMetric`. -/
theorem isSelfAdjointEndo_quasiMetallicSixStructure :
    IsSelfAdjointEndo splitSixMetric quasiMetallicSixStructure.toContMDiffSection := by
  rw [isSelfAdjointEndo_iff]
  intro x u v
  change splitSixBilin (quasiSixCLM x (fromTan u)) (fromTan v) =
    splitSixBilin (fromTan u) (quasiSixCLM x (fromTan v))
  simp
  ring

private lemma fderiv_quasiSixCLM (x w u : EuclideanSpace ℝ (Fin 6)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 6) ↦ quasiSixCLM y w) x u = quasiSixPerturb u w := by
  have hd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 6) ↦ quasiSixBase w + quasiSixPerturb.flip w y)
      (0 + quasiSixPerturb.flip w) x :=
    (hasFDerivAt_const (quasiSixBase w) x).add (quasiSixPerturb.flip w).hasFDerivAt
  rw [zero_add] at hd
  exact congr($(hd.fderiv) u)

/-- Joint non-vacuity witness for `IsQuasiMetallic` and `isQuasiMetallic_iff` on
`EuclideanSpace ℝ (Fin 6)`: `(splitSixMetric, quasiMetallicSixStructure)` is a non-trivial
(`p = 1, q = 2`), `g`-self-adjoint, genuinely non-integrable metallic pseudo-Riemannian manifold
that satisfies `IsQuasiMetallic`. -/
theorem joint_nonvacuity_isQuasiMetallic :
    ¬ quasiMetallicSixStructure.IsTrivial ∧
      IsSelfAdjointEndo splitSixMetric quasiMetallicSixStructure.toContMDiffSection ∧
      ¬ IsIntegrable quasiMetallicSixStructure.toContMDiffSection ∧
      IsQuasiMetallic splitSixMetric quasiMetallicSixStructure := by
  let x0 : EuclideanSpace ℝ (Fin 6) := 0
  have hnotTriv : ¬ quasiMetallicSixStructure.IsTrivial := by
    rw [MetallicStructure.isTrivial_iff]
    change (1 : ℝ) ≠ 0
    norm_num
  have hni : ¬ IsIntegrable quasiMetallicSixStructure.toContMDiffSection := by
    rw [isIntegrable_def]
    intro hint
    have h0 : fromTan (nijenhuisTensor quasiMetallicSixStructure.toContMDiffSection x0
        (toTan x0 (e6 0)) (toTan x0 (e6 1))) 5 = 0 := by
      rw [hint x0]; rfl
    have hnij : fromTan (nijenhuisTensor quasiMetallicSixStructure.toContMDiffSection x0
        (toTan x0 (e6 0)) (toTan x0 (e6 1))) =
        fderiv ℝ (fun y ↦ quasiSixCLM y (e6 1)) x0 (quasiSixCLM x0 (e6 0)) -
          fderiv ℝ (fun y ↦ quasiSixCLM y (e6 0)) x0 (quasiSixCLM x0 (e6 1)) +
          quasiSixCLM x0 (fderiv ℝ (fun y ↦ quasiSixCLM y (e6 0)) x0 (e6 1)) -
          quasiSixCLM x0 (fderiv ℝ (fun y ↦ quasiSixCLM y (e6 1)) x0 (e6 0)) :=
      nijenhuisTensor_eq_fderiv quasiMetallicSixStructure.toContMDiffSection
        quasiSixCLM x0 (Filter.Eventually.of_forall fun _ ↦ rfl) (e6 0) (e6 1)
    rw [hnij, fderiv_quasiSixCLM, fderiv_quasiSixCLM, fderiv_quasiSixCLM,
      fderiv_quasiSixCLM] at h0
    simp [x0, e6] at h0
    norm_num at h0
  have hlc : splitSixMetric.IsLeviCivitaConnection (flatConnection 6) :=
    mkConstMetric_isLeviCivita_flatConnection ..
  have hcod : splitSixMetric.IsCodazziPair (flatConnection 6) := by
    rw [splitSixMetric.isCodazziPair_iff]
    intro x u v w
    simp [hlc.derivBilinearTensor_eq_zero x]
  refine ⟨hnotTriv, isSelfAdjointEndo_quasiMetallicSixStructure, hni, ?_⟩
  rw [isQuasiMetallic_iff splitSixMetric quasiMetallicSixStructure
    isSelfAdjointEndo_quasiMetallicSixStructure hni (flatConnection_isTorsionFree 6) hcod]
  intro x u v w
  have hhom (a b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) x) :
      fromTan ((flatConnection 6).hom (flatConnection 6)
        quasiMetallicSixStructure.toContMDiffSection x a b) =
        quasiSixPerturb (fromTan a) (fromTan b) := by
    rw [(flatConnection 6).hom_apply_eq_extend (flatConnection 6)
      (quasiMetallicSixStructure.mdifferentiableAt x) a b, extend_const_model_space b]
    have h1 : flatConnection 6
        (fun y ↦ quasiMetallicSixStructure y (constVec (fromTan b) y)) x a =
        toTan x (quasiSixPerturb (fromTan a) (fromTan b)) :=
      fderiv_quasiSixCLM x (fromTan b) (fromTan a)
    have h2 : flatConnection 6 (constVec (fromTan b)) x a = 0 := by
      change toTan x
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 6) ↦ fromTan b) x (fromTan a)) = 0
      simp only [fderiv_const_apply, zero_apply]
      rfl
    rw [h1, h2, map_zero, sub_zero]
    rfl
  change splitSixBilin
      (fromTan ((flatConnection 6).hom (flatConnection 6)
        quasiMetallicSixStructure.toContMDiffSection x u v)) (fromTan w) +
    splitSixBilin
      (fromTan ((flatConnection 6).hom (flatConnection 6)
        quasiMetallicSixStructure.toContMDiffSection x v w)) (fromTan u) +
    splitSixBilin
      (fromTan ((flatConnection 6).hom (flatConnection 6)
        quasiMetallicSixStructure.toContMDiffSection x w u)) (fromTan v) = 0
  rw [hhom u v, hhom v w, hhom w u]
  simp
  ring

end QuasiMetallicSixWitness

section MetallicLikeThreeWitness

private def e3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i 1

private def euclidThreeBilin :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ u 0 * v 0 + u 1 * v 1 + u 2 * v 2)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

@[simp]
private lemma euclidThreeBilin_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidThreeBilin u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 :=
  rfl

/-- Standard smooth Euclidean metric `g(u, v) = u₀ v₀ + u₁ v₁ + u₂ v₂` on
`EuclideanSpace ℝ (Fin 3)`. -/
def euclideanThreeMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3)) :=
  mkConstMetric euclidThreeBilin
    ⟨fun u v ↦ by simp; ring⟩
    ⟨fun u hu ↦ by
      ext i
      fin_cases i
      · simpa [e3] using hu (e3 0)
      · simpa [e3] using hu (e3 1)
      · simpa [e3] using hu (e3 2),
     fun v hv ↦ by
      ext i
      fin_cases i
      · simpa [e3] using hv (e3 0)
      · simpa [e3] using hv (e3 1)
      · simpa [e3] using hv (e3 2)⟩

private def metallicLikeThreeCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![2 * u 0 + u 1, -u 1, 2 * u 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp]
private lemma metallicLikeThreeCLM_apply (u : EuclideanSpace ℝ (Fin 3)) :
    metallicLikeThreeCLM u = WithLp.toLp 2 ![2 * u 0 + u 1, -u 1, 2 * u 2] :=
  rfl

private lemma metallicLikeThreeCLM_sq (v : EuclideanSpace ℝ (Fin 3)) :
    metallicLikeThreeCLM (metallicLikeThreeCLM v) =
      (1 : ℝ) • metallicLikeThreeCLM v + (2 : ℝ) • v := by
  ext i
  fin_cases i <;> simp <;> ring

private lemma bijective_metallicLikeThreeCLM : Function.Bijective metallicLikeThreeCLM :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun v ↦ (2⁻¹ : ℝ) • (metallicLikeThreeCLM v - v),
     fun v ↦ by
       dsimp only
       rw [metallicLikeThreeCLM_sq v, one_smul, add_sub_cancel_left]
       module,
     fun v ↦ by
       dsimp only
       rw [map_smul, map_sub, metallicLikeThreeCLM_sq v, one_smul, add_sub_cancel_left]
       module⟩

/-- Non-self-adjoint metallic structure `J(u₀, u₁, u₂) = (2 u₀ + u₁, -u₁, 2 u₂)` (`p = 1, q = 2`)
on `EuclideanSpace ℝ (Fin 3)`. -/
def metallicLikeThreeStructure :
    MetallicStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toContMDiffSection := mkSmoothEndoSection (fun _ ↦ metallicLikeThreeCLM)
    (metallicLikeThreeCLM.contDiff.comp contDiff_snd)
  bijective _ := bijective_metallicLikeThreeCLM
  p := 1
  q := 2
  sq_eq _ v := metallicLikeThreeCLM_sq (fromTan v)

private def metallicLikeStatBilin :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun w v ↦ WithLp.toLp 2 ![0, 0, v 2 * w 2])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)

@[simp]
private lemma metallicLikeStatBilin_apply (w v : EuclideanSpace ℝ (Fin 3)) :
    metallicLikeStatBilin w v = WithLp.toLp 2 ![0, 0, v 2 * w 2] :=
  rfl

private def metallicLikeAdjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![2 * u 0, u 0 - u 1, 2 * u 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp]
private lemma metallicLikeAdjCLM_apply (u : EuclideanSpace ℝ (Fin 3)) :
    metallicLikeAdjCLM u = WithLp.toLp 2 ![2 * u 0, u 0 - u 1, 2 * u 2] :=
  rfl

/-- Torsion-free non-metric-compatible statistical connection on `EuclideanSpace ℝ (Fin 3)` for
which both `metallicLikeThreeStructure` and its Euclidean metric adjoint are parallel. -/
def metallicLikeStatConnection :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _) :=
  (flatConnection 3).addOneForm (liftBilinEndo metallicLikeStatBilin)

/-- Joint non-vacuity witness on a `3`-dimensional metallic-like statistical manifold: on `ℝ³` with
`g = euclideanThreeMetric`, `J = metallicLikeThreeStructure` is non-trivial (`p = 1, q = 2`) and
genuinely non-self-adjoint (`J* ≠ J`), `cov = metallicLikeStatConnection` is torsion-free,
Codazzi-coupled with `g`, non-metric-compatible, and makes both `J` and `J*` parallel, and there
exist smooth vector fields `X, Y, Z` at `0` for which `Φ_J g` and `Φ_{J*} g` are individually
nonzero while their sum vanishes. -/
theorem joint_nonvacuity_metallicLike_tachibana :
    let g := euclideanThreeMetric
    let J := metallicLikeThreeStructure
    let JStar := (adjointMetallicStructure g J).toContMDiffSection
    let cov := metallicLikeStatConnection
    ¬ J.IsTrivial ∧
      IsAdjointEndoPair g J.toContMDiffSection JStar ∧
      ¬ IsSelfAdjointEndo g J.toContMDiffSection ∧
      cov.IsTorsionFree ∧
      IsParallelEndo cov J.toContMDiffSection ∧
      IsParallelEndo cov JStar ∧
      g.IsCodazziPair cov ∧
      ¬ g.IsMetricCompatible cov ∧
      ∃ X Y Z : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x,
        CMDiff ∞ (T% X) ∧ CMDiff ∞ (T% Y) ∧ CMDiff ∞ (T% Z) ∧
          tachibanaOp g J.toContMDiffSection X Y Z (0 : EuclideanSpace ℝ (Fin 3)) ≠ 0 ∧
          tachibanaOp g JStar X Y Z (0 : EuclideanSpace ℝ (Fin 3)) ≠ 0 ∧
          tachibanaOp g JStar X Y Z (0 : EuclideanSpace ℝ (Fin 3)) +
            tachibanaOp g J.toContMDiffSection X Y Z (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
  intro g J JStar cov
  let x0 : EuclideanSpace ℝ (Fin 3) := 0
  have hnotTriv : ¬ J.IsTrivial := by
    rw [MetallicStructure.isTrivial_iff]
    change (1 : ℝ) ≠ 0
    norm_num
  have hadj : IsAdjointEndoPair g J.toContMDiffSection JStar :=
    isAdjointEndoPair_adjointMetallicStructure g J
  have hnotSA : ¬ IsSelfAdjointEndo g J.toContMDiffSection := by
    intro hsa
    have heq : euclidThreeBilin (metallicLikeThreeCLM (e3 1)) (e3 0) =
        euclidThreeBilin (e3 1) (metallicLikeThreeCLM (e3 0)) :=
      hsa.apply_eq x0 (toTan x0 (e3 1)) (toTan x0 (e3 0))
    simp [e3] at heq
  have ht : cov.IsTorsionFree :=
    addOneForm_const_isTorsionFree metallicLikeStatBilin fun u v ↦ by
      ext i; fin_cases i <;> simp [mul_comm]
  have hparJ : IsParallelEndo cov J.toContMDiffSection :=
    addOneForm_const_isParallel_constEndo metallicLikeStatBilin metallicLikeThreeCLM
      (fun w v ↦ by ext i; fin_cases i <;> simp; ring)
      (metallicLikeThreeCLM.contDiff.comp contDiff_snd)
  have hJStar_eq : JStar = mkSmoothEndoSection (fun _ ↦ metallicLikeAdjCLM)
      (metallicLikeAdjCLM.contDiff.comp contDiff_snd) := by
    refine hadj.eq ?_
    rw [isAdjointEndoPair_iff]
    intro x u v
    change euclidThreeBilin (metallicLikeThreeCLM (fromTan u)) (fromTan v) =
      euclidThreeBilin (fromTan u) (metallicLikeAdjCLM (fromTan v))
    simp
    ring
  have hparJStar : IsParallelEndo cov JStar := by
    rw [hJStar_eq]
    exact addOneForm_const_isParallel_constEndo metallicLikeStatBilin metallicLikeAdjCLM
      (fun w v ↦ by ext i; fin_cases i <;> simp; ring)
      (metallicLikeAdjCLM.contDiff.comp contDiff_snd)
  have hderiv (x : EuclideanSpace ℝ (Fin 3))
      (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
      cov.derivBilinearTensor g x u v w =
        -2 * (fromTan u 2 * fromTan v 2 * fromTan w 2) := by
    rw [show cov = (flatConnection 3).addOneForm (liftBilinEndo metallicLikeStatBilin) from rfl,
      show g = euclideanThreeMetric from rfl,
      addOneForm_const_derivBilinear_constMetric metallicLikeStatBilin euclidThreeBilin
        euclideanThreeMetric (fun _ _ _ ↦ rfl)]
    simp
    ring
  have hcod : g.IsCodazziPair cov := by
    rw [g.isCodazziPair_iff]
    intro x u v w
    have h1 := hderiv x v w u
    have h2 := hderiv x u w v
    linarith
  have hnotMC : ¬ g.IsMetricCompatible cov := by
    rw [g.isMetricCompatible_iff_derivBilinearTensor_eq_zero]
    intro h
    have h0 : cov.derivBilinearTensor g x0
        (toTan x0 (e3 2)) (toTan x0 (e3 2)) (toTan x0 (e3 2)) = 0 := by
      rw [h x0]; rfl
    rw [hderiv] at h0
    simp [e3] at h0
  let X : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    constVec (e3 0)
  let Y : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    constVec (e3 1)
  let Z : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    fun x ↦ toTan x x
  have hXs : CMDiff ∞ (T% X) := cmdiff_section_of_contDiff (fun _ ↦ e3 0) contDiff_const
  have hYs : CMDiff ∞ (T% Y) := cmdiff_section_of_contDiff (fun _ ↦ e3 1) contDiff_const
  have hZs : CMDiff ∞ (T% Z) := cmdiff_section_of_contDiff id contDiff_id
  have hX : MDiffAt (T% X) x0 := hXs.mdifferentiableAt (by simp)
  have hY : MDiffAt (T% Y) x0 := hYs.mdifferentiableAt (by simp)
  have hZ : MDiffAt (T% Z) x0 := hZs.mdifferentiableAt (by simp)
  have hcovZ : fromTan (cov Z x0 (X x0)) = e3 0 := by
    change fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x0 (e3 0) +
      metallicLikeStatBilin x0 (e3 0) = e3 0
    simp [x0]
  have hphiJ : tachibanaOp g J.toContMDiffSection X Y Z x0 = -1 := by
    rw [tachibanaOp_eq_of_isAdjointEndoPair_of_isParallelEndo g cov J JStar hadj ht hparJ
      hparJStar hcod hX hY hZ, hJStar_eq]
    change euclidThreeBilin (e3 1)
      (metallicLikeThreeCLM (fromTan (cov Z x0 (X x0))) -
        metallicLikeAdjCLM (fromTan (cov Z x0 (X x0)))) = -1
    rw [hcovZ]
    simp [e3]
  have hphiJStar : tachibanaOp g JStar X Y Z x0 = 1 := by
    rw [tachibanaOp_adjoint_eq_of_isParallelEndo g cov J JStar hadj ht hparJ
      hparJStar hcod hX hY hZ, hJStar_eq]
    change euclidThreeBilin (e3 1)
      (metallicLikeAdjCLM (fromTan (cov Z x0 (X x0))) -
        metallicLikeThreeCLM (fromTan (cov Z x0 (X x0)))) = 1
    rw [hcovZ]
    simp [e3]
  refine ⟨hnotTriv, hadj, hnotSA, ht, hparJ, hparJStar, hcod, hnotMC, X, Y, Z, hXs, hYs, hZs,
    ?_, ?_,
    tachibanaOp_adjoint_add_tachibanaOp_eq_zero g cov J JStar hadj ht hparJ hparJStar hcod
      hX hY hZ⟩
  · rw [hphiJ]; norm_num
  · rw [hphiJStar]; norm_num

end MetallicLikeThreeWitness

end Papers.arxiv_2206_00957

end
