module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Hilbert's energy-momentum
   tensor extended", arXiv:2211.03092 (v1), https://arxiv.org/abs/2211.03092. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03092.MaxwellTensor

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Canonical Coframe Volume Element and Concrete 4D Minkowski Spacetime

This module formalizes the canonical twisted volume element of a `SmoothCoframe` and the
`4`-dimensional Minkowski setup (`main.tex` lines 665–667) of Yakov Itin,
*Hilbert's energy-momentum tensor extended* (`arXiv:2211.03092v1`):

1. **Canonical coframe volume (`SmoothCoframe.canonicalVolumeForm`)**:
   - Every `SmoothCoframe I M n` canonically determines a nowhere-vanishing twisted `0`-form
     `SmoothCoframe.orientationSign` (`±1` on the two clopen sheets of `OrientationCover I M`) and
     a nowhere-vanishing twisted volume `n`-form `SmoothCoframe.canonicalVolumeForm`
     (`isVolumeElement_canonicalVolumeForm`).
2. **Concrete Euclidean & `4`D Minkowski spacetime (`main.tex` lines 666–667)**:
   - Standard coordinate coframe `euclideanCoframe n` (`dx^α` and `∂_α`) on `Fin n → ℝ`,
     `minkowskiCoframe`, `minkowskiVolumeForm`, `minkowskiMetric = diag(+1, -1, -1, -1)`, and a
     concrete 4D Minkowski Hodge-star counterexample to unguarded Eq. (47) for `p = 0`,
     `q = 4` (`not_variation_commutes_scalar_coframe_minkowskiHodge`).

## Main declarations

- `Papers.arxiv_2211_03092.SmoothCoframe.canonicalVolumeForm`,
  `Papers.arxiv_2211_03092.SmoothCoframe.isVolumeElement_canonicalVolumeForm`
- `Papers.arxiv_2211_03092.euclideanCoframe`, `Papers.arxiv_2211_03092.minkowskiCoframe`,
  `Papers.arxiv_2211_03092.minkowskiVolumeForm`, `Papers.arxiv_2211_03092.minkowskiMetric`,
  `Papers.arxiv_2211_03092.not_variation_commutes_scalar_coframe_minkowskiHodge`
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_03092

namespace SmoothCoframe

section CanonicalVolume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- Smooth bundle orientation of `TangentSpace I` canonically induced by a smooth frame `C`. -/
def bundleOrientation (C : SmoothCoframe I M n) :
    VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin (Module.finrank ℝ E)) :=
  VectorBundleOrientation.ofContinuous
    (fun x ↦ ((C.frameBasisAt x).reindex (finCongr C.dim_eq.symm)).orientation)
    (VectorBundleOrientationCover.continuous_mk_basis_orientation continuous_id
      (fun x ↦ (C.frameBasisAt x).reindex (finCongr C.dim_eq.symm))
      (fun i ↦ by
        simpa [Module.Basis.reindex_apply, frameBasisAt_apply] using
          (C.frame (finCongr C.dim_eq i)).contMDiff.continuous))

private def orientationSignRaw (C : SmoothCoframe I M n) (p : OrientationCover I M) : ℝ :=
  @ite ℝ (p.orientation = C.bundleOrientation p.proj) (Classical.propDecidable _) 1 (-1)

private theorem isLocallyConstant_orientationSignRaw (C : SmoothCoframe I M n) :
    IsLocallyConstant C.orientationSignRaw := by
  classical
  let S : Set (OrientationCover I M) := {p | p.orientation = C.bundleOrientation p.proj}
  have hS : IsClopen S := C.bundleOrientation.isClopen_setOf_orientation_eq (Fintype.card_fin _)
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro r
  have hpre : C.orientationSignRaw ⁻¹' {r} =
      if 1 = r then (if (-1 : ℝ) = r then Set.univ else S)
      else (if (-1 : ℝ) = r then Sᶜ else ∅) := by
    ext p
    have hmem : p ∈ S ↔ p.orientation = C.bundleOrientation p.proj := Iff.rfl
    by_cases hp : p ∈ S
    · have hpo : p.orientation = C.bundleOrientation p.proj := hp
      by_cases hr1 : (1 : ℝ) = r <;> by_cases hr2 : (-1 : ℝ) = r <;>
        simp [orientationSignRaw, hp, hpo, hr1, hr2]
    · have hpo : p.orientation ≠ C.bundleOrientation p.proj := hp
      by_cases hr1 : (1 : ℝ) = r <;> by_cases hr2 : (-1 : ℝ) = r <;>
        simp [orientationSignRaw, hp, hpo, hr1, hr2]
  rw [hpre]
  split_ifs
  · exact isOpen_univ
  · exact hS.2
  · exact hS.1.isOpen_compl
  · exact isOpen_empty

private def orientationSignMap (C : SmoothCoframe I M n) :
    C^∞⟮I, OrientationCover I M; ℝ⟯ :=
  ⟨C.orientationSignRaw, C.isLocallyConstant_orientationSignRaw.contMDiff⟩

private theorem mpullback_deck_orientationSignMap (C : SmoothCoframe I M n) :
    SmoothForm.mpullback VectorBundleOrientationCover.deck OrientationCover.contMDiff_deck
      (SmoothForm.ofFunction C.orientationSignMap) =
    -SmoothForm.ofFunction C.orientationSignMap := by
  classical
  apply Subtype.ext; funext p; ext v
  simp only [SmoothForm.mpullback_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
  change C.orientationSignRaw (VectorBundleOrientationCover.deck p) = -C.orientationSignRaw p
  rcases p with ⟨x, o⟩
  rw [VectorBundleOrientationCover.deck_apply]
  by_cases hp : o = C.bundleOrientation x
  · have hnd : -C.bundleOrientation x ≠ C.bundleOrientation x :=
      fun hd ↦ Module.Ray.ne_neg_self (C.bundleOrientation x) hd.symm
    simp [orientationSignRaw, hp, hnd]
  · have hd : -o = C.bundleOrientation x := by
      rcases VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _)
          (p := ⟨x, C.bundleOrientation x⟩) (q := ⟨x, o⟩) rfl with heq | hdeck
      · exact absurd (VectorBundleOrientationCover.mk_eq_mk_iff.mp heq) hp
      · rw [VectorBundleOrientationCover.deck_apply] at hdeck
        rw [VectorBundleOrientationCover.mk_eq_mk_iff.mp hdeck, neg_neg]
    simp [orientationSignRaw, hp, hd]

/-- Canonical nowhere-vanishing pseudo-scalar (`±1`-valued twisted `0`-form) comparing the cover
point's orientation against `C.bundleOrientation`. -/
def orientationSign (C : SmoothCoframe I M n) : TwistedForm I M ℝ 0 :=
  ⟨SmoothForm.ofFunction C.orientationSignMap, C.mpullback_deck_orientationSignMap⟩

theorem orientationSign_ne_zero (C : SmoothCoframe I M n) (p : OrientationCover I M) :
    C.orientationSign.toCoverForm.1 p 0 ≠ 0 := by
  classical
  rw [show C.orientationSign.toCoverForm = SmoothForm.ofFunction C.orientationSignMap from rfl,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  change C.orientationSignRaw p ≠ 0
  unfold orientationSignRaw; split_ifs <;> norm_num

/-- **Canonical nowhere-vanishing twisted volume `n`-form `C.orientationSign ∧ (ϑ^0 ∧ ⋯ ∧ ϑ^{n-1})`
associated with any smooth coframe `C`.** -/
@[expose] def canonicalVolumeForm (C : SmoothCoframe I M n) : TwistedForm I M ℝ n :=
  TwistedForm.cast (Nat.zero_add n) (TwistedForm.wedgeRight C.orientationSign (C.basisForm id))

/-- Every smooth coframe's canonical twisted `n`-form is a genuine volume element
(`IsVolumeElement C.canonicalVolumeForm`). -/
theorem isVolumeElement_canonicalVolumeForm (C : SmoothCoframe I M n) :
    IsVolumeElement C.canonicalVolumeForm := by
  rw [isVolumeElement_iff]; intro p h0
  have heval := congrArg (fun f : TangentSpace I p [⋀^Fin n]→L[ℝ] ℝ ↦
    f (fun j ↦ TwistedForm.liftVectorField (C.frame (id j)) p)) h0
  change _ = 0 at heval
  have hcanon :
      C.canonicalVolumeForm = TwistedForm.wedgeLeft (C.basisForm id) C.orientationSign := by
    unfold canonicalVolumeForm
    rw [TwistedForm.wedgeRight_comm, zero_mul, pow_zero, one_smul, TwistedForm.cast_cast,
      TwistedForm.cast_rfl]
  have hval : C.canonicalVolumeForm.toCoverForm.1 p
        (fun j ↦ TwistedForm.liftVectorField (C.frame (id j)) p) =
      C.orientationSign.toCoverForm.1 p 0 := by
    rw [hcanon, TwistedForm.toCoverForm_wedgeLeft, SmoothForm.wedge_apply_zero_right,
      C.liftUntwisted_apply_frame (C.basisForm id) id p, C.basisForm_apply_frame,
      show (Matrix.of fun r s : Fin n ↦ if id r = id s then (1 : ℝ) else 0) = 1 by
        ext r s; simp [Matrix.one_apply], Matrix.det_one, one_mul]
  rw [hval] at heval; exact C.orientationSign_ne_zero p heval

@[simp]
theorem twistedComponent_canonicalVolumeForm_sq_eq_one (C : SmoothCoframe I M n) :
    TwistedForm.wedgeTwisted
        (C.twistedComponent C.canonicalVolumeForm id)
        (C.twistedComponent C.canonicalVolumeForm id) =
      SmoothForm.ofFunction 1 := by
  classical
  have hcanon :
      C.canonicalVolumeForm = TwistedForm.wedgeLeft (C.basisForm id) C.orientationSign := by
    unfold canonicalVolumeForm
    rw [TwistedForm.wedgeRight_comm, zero_mul, pow_zero, one_smul, TwistedForm.cast_cast,
      TwistedForm.cast_rfl]
  have hcomp : C.twistedComponent C.canonicalVolumeForm id = C.orientationSign := by
    ext1; apply Subtype.ext; funext p; ext v; rcases Subsingleton.elim v 0 with rfl
    rw [C.twistedComponent_apply, hcanon, TwistedForm.toCoverForm_wedgeLeft,
      SmoothForm.wedge_apply_zero_right, C.liftUntwisted_apply_frame (C.basisForm id) id p,
      C.basisForm_apply_frame,
      show (Matrix.of fun r s : Fin n ↦ if id r = id s then (1 : ℝ) else 0) = 1 by
        ext r s; simp [Matrix.one_apply], Matrix.det_one, one_mul]
  rw [hcomp]
  let ψ := TwistedForm.wedgeTwisted C.orientationSign C.orientationSign
  change ψ = SmoothForm.ofFunction 1; rw [← ofFunction_zeroFormEquiv ψ]; congr 1; ext x
  let p : OrientationCover I M := ⟨x, C.bundleOrientation x⟩
  have hψ : (TwistedForm.liftUntwisted ψ).1 p 0 = zeroFormEquiv ψ x := by
    conv_lhs => rw [← ofFunction_zeroFormEquiv ψ, TwistedForm.liftUntwisted_ofFunction]
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, TwistedForm.liftSmoothFun_apply]
  have hp := congrArg (fun φ : SmoothForm I (OrientationCover I M) ℝ 0 ↦ φ.1 p 0)
    (TwistedForm.liftUntwisted_wedgeTwisted C.orientationSign C.orientationSign)
  rw [hψ, SmoothForm.wedge_apply_zero_right] at hp
  rw [hp, ContMDiffMap.coe_one, Pi.one_apply,
    show C.orientationSign.toCoverForm = SmoothForm.ofFunction C.orientationSignMap from rfl,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  change C.orientationSignRaw p * C.orientationSignRaw p = 1
  unfold orientationSignRaw; split_ifs <;> norm_num

end CanonicalVolume

end SmoothCoframe

section MinkowskiWitnesses

/-- Standard `α`-th Cartesian coordinate function `x ↦ x α` on `Fin n → ℝ`. -/
def euclideanCoordFun (n : ℕ) (α : Fin n) : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯ :=
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj α
  ⟨L, L.contDiff.contMDiff⟩

@[simp]
theorem euclideanCoordFun_apply (n : ℕ) (α : Fin n) (x : Fin n → ℝ) :
    euclideanCoordFun n α x = x α :=
  Eq.refl _

/-- Standard holonomic coordinate coframe `dx^α` and frame `∂_α` on `Fin n → ℝ`. -/
def euclideanCoframe (n : ℕ) : SmoothCoframe 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) n where
  coframe α := mextDerivₗ 𝓘(ℝ, Fin n → ℝ) 0 (SmoothForm.ofFunction (euclideanCoordFun n α))
  frame α :=
    ⟨fun _ ↦ Pi.single α 1,
      contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const
        𝓘(ℝ, Fin n → ℝ) (Pi.single α 1) ∞⟩
  dim_eq := Module.finrank_fin_fun ℝ
  eval_duality α β := by
    ext x
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
      kroneckerFun_apply]
    let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj β
    have hfn : ⇑(euclideanCoordFun n β) = ⇑L := rfl
    have hd : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (euclideanCoordFun n β) x = L := by
      rw [mfderiv_eq_fderiv, hfn]; exact L.fderiv
    change (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (euclideanCoordFun n β) x)
      (Pi.single (M := fun _ : Fin n ↦ ℝ) α 1) = _
    rw [hd]; change Pi.single (M := fun _ : Fin n ↦ ℝ) α (1 : ℝ) β = _; rw [Pi.single_apply]
    by_cases hab : α = β
    · subst hab; simp
    · simp [hab, Ne.symm hab]

theorem euclideanCoframe_coframe (n : ℕ) (α : Fin n) :
    (euclideanCoframe n).coframe α =
      mextDerivₗ 𝓘(ℝ, Fin n → ℝ) 0 (SmoothForm.ofFunction (euclideanCoordFun n α)) :=
  Eq.refl _

theorem euclideanCoframe_frame (n : ℕ) (α : Fin n) (x : Fin n → ℝ) :
    (euclideanCoframe n).frame α x = Pi.single α 1 :=
  Eq.refl _

/-- Standard coordinate coframe on `4`-dimensional Minkowski spacetime `Fin 4 → ℝ`. -/
def minkowskiCoframe : SmoothCoframe 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 4 := euclideanCoframe 4

theorem minkowskiCoframe_def : minkowskiCoframe = euclideanCoframe 4 := Eq.refl _

/-- Canonical nowhere-vanishing twisted volume `4`-form on `Fin 4 → ℝ`. -/
def minkowskiVolumeForm : TwistedForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 4 :=
  minkowskiCoframe.canonicalVolumeForm

theorem minkowskiVolumeForm_def : minkowskiVolumeForm = minkowskiCoframe.canonicalVolumeForm :=
  Eq.refl _

theorem isVolumeElement_minkowskiVolumeForm : IsVolumeElement minkowskiVolumeForm :=
  minkowskiCoframe.isVolumeElement_canonicalVolumeForm

/-- Conventional Minkowski metric `η_{αβ} = diag(+1, -1, -1, -1)` (`main.tex` line 666). -/
def minkowskiMetric : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

@[simp]
theorem minkowskiMetric_apply (i j : Fin 4) :
    minkowskiMetric i j = Matrix.diagonal ![1, -1, -1, -1] i j := by rfl

theorem minkowskiMetric_isSymm : minkowskiMetric.IsSymm := by exact Matrix.isSymm_diagonal _

theorem minkowskiMetric_mul_self : minkowskiMetric * minkowskiMetric = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMetric]

/-- **Concrete 4D Minkowski Hodge-star counterexample to unguarded Eq. (47).**
Under unit scalar coframe dilation `δϑ^α = 1 • ϑ^α` on `Fin 4 → ℝ` with the `4`-dimensional
Minkowski Hodge dual `* : Ω^0(ℝ^4) → Ω^4_tw(ℝ^4)` (`p = 0 ≠ 4 = q`) and constant scalar `A = 1`,
`*(δA) = 0` whereas `δ(*A) = 4 • minkowskiVolumeForm ≠ 0`. -/
theorem not_variation_commutes_scalar_coframe_minkowskiHodge :
    ∃ (C : ℝ → SmoothCoframe 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 4)
      (D : ℝ → SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 0 →ₗ[C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯]
        TwistedForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 4)
      (A : ℝ → SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 0)
      (δA : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 0)
      (δDA : TwistedForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 4),
      C 0 = minkowskiCoframe ∧
      (∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α)
        ((1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯) • (C 0).coframe α)) ∧
      IsNonDynamicalTwistedMap C
        (fun α ↦ (1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯) • (C 0).coframe α) D ∧
      HasUntwistedVariation A δA ∧
      HasTwistedVariation (fun s ↦ D s (A s)) δDA ∧
      D 0 δA ≠ δDA := by
  let C : ℝ → SmoothCoframe 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 4 := fun s ↦
    { coframe := fun α ↦ Real.exp s • minkowskiCoframe.coframe α
      frame := fun α ↦ Real.exp (-s) • minkowskiCoframe.frame α
      dim_eq := minkowskiCoframe.dim_eq
      eval_duality := fun α β ↦ by
        ext x
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
          ContMDiffSection.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hlin :
            (minkowskiCoframe.coframe β).1 x ![Real.exp (-s) • minkowskiCoframe.frame α x] =
              Real.exp (-s) * (minkowskiCoframe.coframe β).1 x ![minkowskiCoframe.frame α x] := by
          have hd := (SmoothForm.degreeOneEquiv (minkowskiCoframe.coframe β) x).map_smul
            (Real.exp (-s)) (minkowskiCoframe.frame α x)
          simpa only [SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul] using hd
        rw [hlin, minkowskiCoframe.coframe_apply_frame, ← mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul, kroneckerFun_apply] }
  have hC0 : C 0 = minkowskiCoframe := by cases h : minkowskiCoframe; simp [C, h]
  have hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α)
      ((1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯) • (C 0).coframe α) := by
    intro α; rw [hasUntwistedVariation_iff]; intro x v; rw [hC0, one_smul]
    have hd := (Real.hasDerivAt_exp 0).mul_const ((minkowskiCoframe.coframe α).1 x v : ℝ)
    rw [Real.exp_zero, one_mul] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [C, smul_eq_mul])
  let D := fun s ↦ (C s).coframeHodgeDual minkowskiMetric
    (SmoothCoframe.coframeScaledVolume (C 0) (C s) minkowskiVolumeForm) (Nat.zero_add 4)
  have hD := SmoothCoframe.isNonDynamicalTwistedMap_coframeHodgeDual C hϑ minkowskiMetric
    minkowskiVolumeForm (Nat.zero_add 4)
  let A : ℝ → SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 0 := fun _ ↦ SmoothForm.ofFunction 1
  have hA : HasUntwistedVariation A 0 := hasUntwistedVariation_const _
  let δDA := D 0 0 -
      D 0 (∑ α : Fin 4,
        wedgeInteriorUntwisted
          ((1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯) • (C 0).coframe α)
          ((C 0).frame α) (A 0)) +
    ∑ α : Fin 4,
      wedgeInteriorTwisted
        ((1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯) • (C 0).coframe α)
        ((C 0).frame α) (D 0 (A 0))
  have hDA : HasTwistedVariation (fun s ↦ D s (A s)) δDA :=
    hasTwistedVariation_mapped hϑ hD hA
  refine ⟨C, D, A, 0, δDA, hC0, hϑ, hD, hA, hDA, ?_⟩
  intro heq
  have hcomm := variation_commutator_scalar_coframe_twisted 1 hϑ hD hA hDA
  rw [heq, sub_self, one_smul] at hcomm
  have hd0 : D 0 (A 0) = minkowskiVolumeForm := by
    simp only [D, A, hC0, SmoothCoframe.coframeScaledVolume_self]
    exact minkowskiCoframe.coframeHodgeDual_one minkowskiMetric minkowskiVolumeForm
  rw [hd0] at hcomm
  have hvol0 : minkowskiVolumeForm = 0 :=
    (smul_eq_zero.mp hcomm.symm).resolve_left (by norm_num)
  let p₀ : OrientationCover 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) :=
    ⟨0, minkowskiCoframe.bundleOrientation 0⟩
  exact (isVolumeElement_iff minkowskiVolumeForm).mp isVolumeElement_minkowskiVolumeForm p₀
    (by simp [hvol0])

end MinkowskiWitnesses

end Papers.arxiv_2211_03092
