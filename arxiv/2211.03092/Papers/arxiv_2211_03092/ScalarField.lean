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
public import TauCeti.Geometry.Manifold.DifferentialForm.Complexification
public import TauCeti.Geometry.Manifold.VectorField.Regularity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior

/-!
# Canonical Coframe Volumes, Concrete Minkowski Spacetime, and the Complex Scalar Field

This module formalizes the `4`-dimensional Minkowski setup and Section 4.1 ("Applications: Scalar
field", `main.tex` lines 665–726) of Yakov Itin, *Hilbert's energy-momentum tensor extended*
(`arXiv:2211.03092v1`):

1. **Canonical coframe volume and concrete Minkowski spacetime (`main.tex` lines 666–667)**:
   - Every `SmoothCoframe I M n` canonically determines a nowhere-vanishing twisted `0`-form
     `SmoothCoframe.orientationSign` (`±1` on the two clopen sheets of `OrientationCover I M`) and
     a nowhere-vanishing twisted volume `n`-form `SmoothCoframe.canonicalVolumeForm`
     (`isVolumeElement_canonicalVolumeForm`).
   - Standard coordinate coframe `euclideanCoframe n` (`dx^α` and `∂_α`) on `Fin n → ℝ`,
     `minkowskiCoframe`, `minkowskiVolumeForm`, `minkowskiMetric = diag(+1, -1, -1, -1)`, and a
     concrete 4D Minkowski Hodge-star counterexample to unguarded `\label{2.3--5xy}` for `p = 0`,
     `q = 4` (`not_variation_commutes_scalar_coframe_minkowskiHodge`).
2. **Section 4.1: Complex scalar field (`main.tex` lines 668–726,
   `\label{4.1}`–`\label{4.1--2x}`)**:
   - Complex-valued smooth and twisted differential forms (`complexFormConj`,
     `complexCoframeHodgeDual`, `wedgeComplexLeft`), complex scalar Lagrangian `n`-form
     `complexScalarLagrangian`, proof that its imaginary part vanishes and its real
     part equals `L • vol`, and holonomic metric identity
     `η^{μν} φ_μ \overline{φ}_ν = g^{ij} φ_{,i} \overline{φ}_{,j}`.
   - Variational Euler–Lagrange characterization of `d(*d\overline{φ}) = m^2 *\overline{φ}`.
   - Kinetic energy-momentum current `{}^{(1)}Σ_α` and its explicit
     coframe component identity `\label{4.1--2y}`, plus mass energy-momentum currents `{}^{(2)}Σ_α`
     and `4`-dimensional trace formulas (`\label{4.1--2x}`, `main.tex` line 721) for both mass-term
     sign conventions.

## Main declarations

- `Papers.arxiv_2211_03092.SmoothCoframe.canonicalVolumeForm`,
  `Papers.arxiv_2211_03092.SmoothCoframe.isVolumeElement_canonicalVolumeForm`
- `Papers.arxiv_2211_03092.euclideanCoframe`, `Papers.arxiv_2211_03092.minkowskiCoframe`,
  `Papers.arxiv_2211_03092.minkowskiVolumeForm`, `Papers.arxiv_2211_03092.minkowskiMetric`,
  `Papers.arxiv_2211_03092.not_variation_commutes_scalar_coframe_minkowskiHodge`
- `Papers.arxiv_2211_03092.complexScalarLagrangian`,
  `Papers.arxiv_2211_03092.complexScalarLagrangian_eq_scalar_vol`,
  `Papers.arxiv_2211_03092.complexScalar_fieldEquation_iff_re_im`,
  `Papers.arxiv_2211_03092.complexScalarKineticCurrent_eq_components`,
  `Papers.arxiv_2211_03092.complexScalar_trace_positiveDual`,
  `Papers.arxiv_2211_03092.complexScalar_trace_canonical`

## Source correspondence

- `main.tex` (`arXiv:2211.03092v1`):
  - Section 4 intro (lines 665–667): `minkowskiCoframe`, `minkowskiVolumeForm`, `minkowskiMetric`.
  - `\label{4.1}`,
    `\label{4.1--2x}` (lines 670–726): `complexScalarLagrangian_eq_scalar_vol`,
    `complexScalar_holonomic_kinetic_eq`, `complexScalar_fieldEquation_iff_re_im`,
    `complexScalarKineticCurrent_eq_components`, `scalarMassCurrent_canonical`,
    `scalarMassCurrent_positiveDual`, `complexScalar_trace_positiveDual`,
    `complexScalar_trace_canonical`.

## Formalization Notes

1. In Section 4.1 (`main.tex` lines 671, 709–722), `{}^{(2)}L = +(1 / 2) m^2 φ *\overline{φ}` in
   `\label{4.1}` matches canonical `-(1 / 2) F ∧ ⋄F` via `⋄φ = -m^2 *\overline{φ}`, giving
   `{}^{(2)}Σ_α = -(1 / 2) m^2 |φ|^2 (e_α ⌋ vol)` (`scalarMassCurrent_canonical`) and trace
   `(-η^{μν} φ_μ \overline{φ}_ν - 2 m^2 |φ|^2) vol` (`complexScalar_trace_canonical`); choosing
   `⋄φ = +m^2 *\overline{φ}` (`main.tex` line 709, corresponding to `-(1 / 2) m^2 φ *\overline{φ}`)
   gives `\label{4.1--2x}` (`+(1 / 2) m^2 |φ|^2 (e_α ⌋ vol)`, `scalarMassCurrent_positiveDual`) and
   trace `(-η^{μν} φ_μ \overline{φ}_ν + 2 m^2 |φ|^2) vol` (`complexScalar_trace_positiveDual`).
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ComplexConjugate ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_03092

/-! ### Part 1: Canonical Coframe Volume Element and Concrete 4D Minkowski Spacetime -/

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
def canonicalVolumeForm (C : SmoothCoframe I M n) : TwistedForm I M ℝ n :=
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

/-- Standard coordinate coframe on `4`-dimensional Minkowski spacetime `Fin 4 → ℝ`. -/
def minkowskiCoframe : SmoothCoframe 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 4 := euclideanCoframe 4

/-- Canonical nowhere-vanishing twisted volume `4`-form on `Fin 4 → ℝ`. -/
def minkowskiVolumeForm : TwistedForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 4 :=
  minkowskiCoframe.canonicalVolumeForm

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

/-- **Concrete 4D Minkowski Hodge-star counterexample to unguarded `\label{2.3--5xy}`.**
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

/-! ### Part 2: Section 4.1 — Complex Scalar Field -/

section ComplexScalarField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pointwise multiplication of smooth `ℂ`-valued maps on a real manifold is smooth. -/
theorem contMDiff_complex_mul {f g : M → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x ↦ f x * g x) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hf.prodMk_space hg)

private theorem smoothForm_sum_apply_any {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → SmoothForm I' N F k)
    (x : N) (v : Fin k → TangentSpace I' x) :
    (∑ i ∈ s, f i).1 x v = ∑ i ∈ s, (f i).1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.add_toRoughForm,
      Pi.add_apply, ContinuousAlternatingMap.add_apply, ih]

/-- Functorial coefficient pushforward `L : F₁ →L[ℝ] F₂` on twisted `k`-forms. -/
def twistedMapCoeff {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {k : ℕ} (L : F₁ →L[ℝ] F₂) :
    TwistedForm I M F₁ k →ₗ[ℝ] TwistedForm I M F₂ k where
  toFun η :=
    ⟨SmoothForm.mapCoeff L η.toCoverForm, by
      rw [SmoothForm.mpullback_mapCoeff, η.mpullback_deck, map_neg]⟩
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp

@[simp]
theorem toCoverForm_twistedMapCoeff {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {k : ℕ} (L : F₁ →L[ℝ] F₂)
    (η : TwistedForm I M F₁ k) :
    (twistedMapCoeff L η).toCoverForm = SmoothForm.mapCoeff L η.toCoverForm := by rfl

/-- Complex conjugation `w ↦ \overline{w}` on complex-valued untwisted `k`-forms. -/
def complexFormConj {k : ℕ} : SmoothForm I M ℂ k →ₗ[ℝ] SmoothForm I M ℂ k :=
  SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- Complexification `ηRe + i ηIm` of real twisted `k`-forms into `TwistedForm I M ℂ k`. -/
def complexTwistedOfReIm {k : ℕ} (ηRe ηIm : TwistedForm I M ℝ k) : TwistedForm I M ℂ k :=
  twistedMapCoeff Complex.ofRealCLM ηRe + twistedMapCoeff (Complex.I • Complex.ofRealCLM) ηIm

@[simp]
theorem twistedMapCoeff_re_complexTwistedOfReIm {k : ℕ} (ηRe ηIm : TwistedForm I M ℝ k) :
    twistedMapCoeff Complex.reCLM (complexTwistedOfReIm ηRe ηIm) = ηRe := by
  ext1; apply Subtype.ext; funext p; ext v; simp [complexTwistedOfReIm, RoughForm.mapCoeff_apply]

@[simp]
theorem twistedMapCoeff_im_complexTwistedOfReIm {k : ℕ} (ηRe ηIm : TwistedForm I M ℝ k) :
    twistedMapCoeff Complex.imCLM (complexTwistedOfReIm ηRe ηIm) = ηIm := by
  ext1; apply Subtype.ext; funext p; ext v; simp [complexTwistedOfReIm, RoughForm.mapCoeff_apply]

theorem ext_complexTwisted {k : ℕ} {η₁ η₂ : TwistedForm I M ℂ k}
    (hre : twistedMapCoeff Complex.reCLM η₁ = twistedMapCoeff Complex.reCLM η₂)
    (him : twistedMapCoeff Complex.imCLM η₁ = twistedMapCoeff Complex.imCLM η₂) :
    η₁ = η₂ := by
  ext1; apply Subtype.ext; funext p; ext v
  have h1 := congrArg (fun ξ : TwistedForm I M ℝ k ↦ ξ.toCoverForm.1 p v) hre
  have h2 := congrArg (fun ξ : TwistedForm I M ℝ k ↦ ξ.toCoverForm.1 p v) him
  simp only [toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply] at h1 h2
  exact Complex.ext h1 h2

/-- Complex-linear extension of the coframe Hodge dual `*` to complex-valued `p`-forms
(`main.tex` line 675). -/
def complexCoframeHodgeDual {n : ℕ} (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) {p q : ℕ} (hpq : p + q = n) :
    SmoothForm I M ℂ p →ₗ[ℝ] TwistedForm I M ℂ q where
  toFun w :=
    complexTwistedOfReIm
      (C.coframeHodgeDual ηInv vol hpq (SmoothForm.mapCoeff Complex.reCLM w))
      (C.coframeHodgeDual ηInv vol hpq (SmoothForm.mapCoeff Complex.imCLM w))
  map_add' w₁ w₂ := by
    simp only [complexTwistedOfReIm, map_add]
    abel
  map_smul' c w := by
    simp only [complexTwistedOfReIm, LinearMap.map_smul, RingHom.id_apply]
    have hsmul (u : SmoothForm I M ℝ p) :
        C.coframeHodgeDual ηInv vol hpq (c • u) = c • C.coframeHodgeDual ηInv vol hpq u :=
      (C.coframeHodgeDual ηInv vol hpq).restrictScalars ℝ |>.map_smul c u
    rw [hsmul, hsmul, LinearMap.map_smul, LinearMap.map_smul, smul_add]

/-- Complex multiplication wedge pairing `Ω^k(M; ℂ) × Ω^l_tw(M; ℂ) → Ω^{k + l}_tw(M; ℂ)`. -/
def wedgeComplexLeft {k l : ℕ} :
    SmoothForm I M ℂ k →ₗ[ℝ] TwistedForm I M ℂ l →ₗ[ℝ] TwistedForm I M ℂ (k + l) :=
  TwistedForm.wedgeWithLeft (ContinuousLinearMap.mul ℝ ℂ)

theorem re_im_wedgeComplexLeft {k l : ℕ} (w : SmoothForm I M ℂ k) (η : TwistedForm I M ℂ l) :
    twistedMapCoeff Complex.reCLM (wedgeComplexLeft w η) =
      TwistedForm.wedgeLeft (SmoothForm.mapCoeff Complex.reCLM w)
          (twistedMapCoeff Complex.reCLM η) -
        TwistedForm.wedgeLeft (SmoothForm.mapCoeff Complex.imCLM w)
          (twistedMapCoeff Complex.imCLM η) ∧
    twistedMapCoeff Complex.imCLM (wedgeComplexLeft w η) =
      TwistedForm.wedgeLeft (SmoothForm.mapCoeff Complex.reCLM w)
          (twistedMapCoeff Complex.imCLM η) +
        TwistedForm.wedgeLeft (SmoothForm.mapCoeff Complex.imCLM w)
          (twistedMapCoeff Complex.reCLM η) := by
  have hlift (L : ℂ →L[ℝ] ℝ) :
      SmoothForm.mapCoeff L (TwistedForm.liftUntwisted w) =
        TwistedForm.liftUntwisted (SmoothForm.mapCoeff L w) := by
    apply Subtype.ext; funext p; ext v
    simp [RoughForm.mapCoeff_apply]
  have hwedge_real (L₁ L₂ : ℂ →L[ℝ] ℝ) (p : OrientationCover I M)
      (v : Fin (k + l) → TangentSpace I p) :
      (TwistedForm.wedgeLeft (SmoothForm.mapCoeff L₁ w) (twistedMapCoeff L₂ η)).toCoverForm.1
          p v =
        (k.factorial * l.factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (k + l)), (Equiv.Perm.sign σ : ℝ) *
            ((SmoothForm.mapCoeff L₁ (TwistedForm.liftUntwisted w)).1 p
                (fun i ↦ v (σ (Fin.castAdd l i))) *
              (SmoothForm.mapCoeff L₂ η.toCoverForm).1 p (fun j ↦ v (σ (Fin.natAdd k j)))) := by
    rw [TwistedForm.toCoverForm_wedgeLeft, ← hlift L₁, toCoverForm_twistedMapCoeff,
      SmoothForm.wedge_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  have hre_ofR (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp
  have him_ofR (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by simp
  have him_int (n : ℤ) (z : ℂ) : ((n : ℂ) * z).im = (n : ℝ) * z.im := by simp
  constructor
  · ext1; apply Subtype.ext; funext p; ext v
    rw [toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      Complex.reCLM_apply, wedgeComplexLeft, TwistedForm.toCoverForm_wedgeWithLeft,
      SmoothForm.wedgeWith_apply, Complex.real_smul, hre_ofR, Complex.re_sum,
      TwistedForm.toCoverForm_sub, Submodule.coe_sub, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, hwedge_real Complex.reCLM Complex.reCLM p v,
      hwedge_real Complex.imCLM Complex.imCLM p v, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, ContinuousLinearMap.mul_apply', Units.smul_def, zsmul_eq_mul,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, mul_sub]
  · ext1; apply Subtype.ext; funext p; ext v
    rw [toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      Complex.imCLM_apply, wedgeComplexLeft, TwistedForm.toCoverForm_wedgeWithLeft,
      SmoothForm.wedgeWith_apply, Complex.real_smul, him_ofR, Complex.im_sum,
      TwistedForm.toCoverForm_add, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, hwedge_real Complex.reCLM Complex.imCLM p v,
      hwedge_real Complex.imCLM Complex.reCLM p v, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, ContinuousLinearMap.mul_apply', Units.smul_def, zsmul_eq_mul,
      him_int, Complex.mul_im, mul_add]

/-- Real part `Re φ : C^∞⟮I, M; ℝ⟯` of a smooth complex scalar field `φ`. -/
def scalarReFun (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨Complex.re ∘ φ, Complex.reCLM.contDiff.comp_contMDiff φ.contMDiff⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem scalarReFun_apply (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    scalarReFun φ x = (φ x).re := by rfl

/-- Imaginary part `Im φ : C^∞⟮I, M; ℝ⟯` of a smooth complex scalar field `φ`. -/
def scalarImFun (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨Complex.im ∘ φ, Complex.imCLM.contDiff.comp_contMDiff φ.contMDiff⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem scalarImFun_apply (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    scalarImFun φ x = (φ x).im := by rfl

/-- Directional derivative `φ_μ = e_μ(φ)` of a smooth complex scalar field along `C.frame μ`
(`main.tex` line 680). -/
def frameDerivComplex {n : ℕ} (C : SmoothCoframe I M n) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (μ : Fin n) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
  let re_μ := SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.reCLM dφ) (C.frame μ)
  let im_μ := SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.imCLM dφ) (C.frame μ)
  ⟨fun x ↦ (re_μ x : ℂ) + Complex.I * (im_μ x : ℂ),
    (Complex.ofRealCLM.contDiff.comp_contMDiff re_μ.contMDiff).add
      (contMDiff_complex_mul contMDiff_const
        (Complex.ofRealCLM.contDiff.comp_contMDiff im_μ.contMDiff))⟩

@[simp]
theorem frameDerivComplex_re {n : ℕ} (C : SmoothCoframe I M n) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (μ : Fin n) (x : M) :
    (frameDerivComplex C φ μ x).re =
      SmoothForm.evalVectorField
        (SmoothForm.mapCoeff Complex.reCLM (mextDerivₗ I 0 (SmoothForm.ofFunction φ)))
        (C.frame μ) x := by simp [frameDerivComplex]

@[simp]
theorem frameDerivComplex_im {n : ℕ} (C : SmoothCoframe I M n) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (μ : Fin n) (x : M) :
    (frameDerivComplex C φ μ x).im =
      SmoothForm.evalVectorField
        (SmoothForm.mapCoeff Complex.imCLM (mextDerivₗ I 0 (SmoothForm.ofFunction φ)))
        (C.frame μ) x := by simp [frameDerivComplex]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pointwise complex conjugation of a smooth `ℂ`-valued map on `M`. -/
def complexSmoothConj (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦ (starRingEnd ℂ) (f x), Complex.conjCLE.contDiff.comp_contMDiff f.contMDiff⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem complexSmoothConj_apply (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexSmoothConj f x = (starRingEnd ℂ) (f x) := by rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pointwise product of two smooth `ℂ`-valued maps on `M`. -/
def complexSmoothMul (f g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦ f x * g x, contMDiff_complex_mul f.contMDiff g.contMDiff⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem complexSmoothMul_apply (f g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexSmoothMul f g x = f x * g x := by rfl

/-- Smooth complex trace scalar `- ∑_{μ,ν} η^{μν} φ_μ \overline{φ}_ν + cMass |φ|^2` for a complex
scalar field (`main.tex` line 721). -/
def complexScalarTraceDensity {n : ℕ} (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (cMass : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦
    -(∑ μ : Fin n, ∑ ν : Fin n,
        (ηInv μ ν : ℂ) *
          (frameDerivComplex C φ μ x * (starRingEnd ℂ) (frameDerivComplex C φ ν x))) +
      (cMass : ℂ) * (φ x * (starRingEnd ℂ) (φ x)),
    (ContMDiff.sum fun μ _ ↦ ContMDiff.sum fun ν _ ↦
      contMDiff_complex_mul contMDiff_const
        (contMDiff_complex_mul (frameDerivComplex C φ μ).contMDiff
          (Complex.conjCLE.contDiff.comp_contMDiff
            (frameDerivComplex C φ ν).contMDiff))).neg.add
      (contMDiff_complex_mul contMDiff_const
        (contMDiff_complex_mul φ.contMDiff
          (Complex.conjCLE.contDiff.comp_contMDiff φ.contMDiff)))⟩

@[simp]
theorem complexScalarTraceDensity_apply {n : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (cMass : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexScalarTraceDensity C ηInv cMass φ x =
      -(∑ μ : Fin n, ∑ ν : Fin n,
          (ηInv μ ν : ℂ) *
            (frameDerivComplex C φ μ x * (starRingEnd ℂ) (frameDerivComplex C φ ν x))) +
        (cMass : ℂ) * (φ x * (starRingEnd ℂ) (φ x)) := by rfl

/-- **Complex scalar Lagrangian `n`-form (`main.tex` `\label{4.1}`, line 671).**
`L = (1 / 2) dφ ∧ *\overline{dφ} + (1 / 2) m^2 φ ∧ *\overline{φ}` (`1 + r = n`, in particular
`n = 4, r = 3`). -/
def complexScalarLagrangian {n r : ℕ} (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) (h1r : 1 + r = n) (m : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    TwistedForm I M ℂ n :=
  let φ0 := SmoothForm.ofFunction φ
  let dφ := mextDerivₗ I 0 φ0
  (2⁻¹ : ℝ) • TwistedForm.cast h1r
      (wedgeComplexLeft dφ (complexCoframeHodgeDual C ηInv vol h1r (complexFormConj dφ))) +
    (2⁻¹ * m ^ 2 : ℝ) • TwistedForm.cast (Nat.zero_add n)
      (wedgeComplexLeft φ0
        (complexCoframeHodgeDual C ηInv vol (Nat.zero_add n) (complexFormConj φ0)))

/-- Standard scalar Lagrangian density
`L = (1 / 2) η^{μν} Re(φ_μ \overline{φ}_ν) + (1 / 2) m^2 |φ|^2` (`main.tex` `\label{4.1x}`). -/
def complexScalarDensity {n : ℕ} (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (m : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; ℝ⟯ :=
  let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
  let re_d := fun μ ↦ SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.reCLM dφ) (C.frame μ)
  let im_d := fun μ ↦ SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.imCLM dφ) (C.frame μ)
  (2⁻¹ : ℝ) • (∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν • (re_d μ * re_d ν + im_d μ * im_d ν)) +
    (2⁻¹ * m ^ 2 : ℝ) • (scalarReFun φ * scalarReFun φ + scalarImFun φ * scalarImFun φ)

theorem complexScalarDensity_apply {n : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (m : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (x : M) :
    ⟨complexScalarDensity C ηInv m φ x, 0⟩ =
      ((2⁻¹ : ℝ) : ℂ) * (∑ μ : Fin n, ∑ ν : Fin n, (ηInv μ ν : ℂ) *
            (frameDerivComplex C φ μ x * (starRingEnd ℂ) (frameDerivComplex C φ ν x))) +
        ((2⁻¹ * m ^ 2 : ℝ) : ℂ) * (φ x * (starRingEnd ℂ) (φ x)) := by
  let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
  let a (μ : Fin n) : ℝ :=
    SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.reCLM dφ) (C.frame μ) x
  let b (μ : Fin n) : ℝ :=
    SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.imCLM dφ) (C.frame μ) x
  have him_zero : (∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν * (b μ * a ν - a μ * b ν)) = 0 := by
    have hswap : (∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν * (a μ * b ν)) =
        ∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν * (b μ * a ν) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hη.apply ν μ]; ring
    simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
  apply Complex.ext
  · simp only [complexScalarDensity, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_sum, ContMDiffMap.coe_mul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      Pi.mul_apply, smul_eq_mul, scalarReFun_apply, scalarImFun_apply, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, Complex.conj_re,
      Complex.conj_im, frameDerivComplex_re, frameDerivComplex_im, mul_neg, sub_neg_eq_add,
      zero_mul, sub_zero]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.im_sum, Complex.conj_re, Complex.conj_im, frameDerivComplex_re, frameDerivComplex_im]
    have hsum_im : (∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν * (a μ * -b ν + b μ * a ν)) = 0 := by
      convert him_zero using 2 with μ _; refine Finset.sum_congr rfl fun ν _ ↦ by ring
    simp only [zero_mul, add_zero]
    rw [show (∑ x_1 : Fin n, ∑ x_2 : Fin n, ηInv x_1 x_2 * (a x_1 * -b x_2 + b x_1 * a x_2)) =
        0 from hsum_im]
    have hφ_im : (φ x).re * -(φ x).im + (φ x).im * (φ x).re = 0 := by ring
    rw [hφ_im]; ring

private theorem oneForm_eq_sum_coframe {n : ℕ} (C : SmoothCoframe I M n)
    (w : SmoothForm I M ℝ 1) :
    w = ∑ μ : Fin n, SmoothForm.evalVectorField w (C.frame μ) • C.coframe μ := by
  refine C.ext_untwisted_of_frame fun x idx ↦ ?_
  rw [smoothForm_sum_apply, show (fun j : Fin 1 ↦ C.frame (idx j) x) = ![C.frame (idx 0) x] by
      ext i; fin_cases i; rfl, Finset.sum_eq_single (idx 0)]
  · rw [SmoothForm.smul_contMDiffMap_apply, C.coframe_apply_frame, smul_eq_mul,
      SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
    simp
  · intro α _ hne
    rw [SmoothForm.smul_contMDiffMap_apply, C.coframe_apply_frame, smul_eq_mul]
    simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem oneForm_wedge_hodgeDual_eq {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    (h1r : 1 + r = n) (u v : SmoothForm I M ℝ 1) :
    TwistedForm.cast h1r (TwistedForm.wedgeLeft u (C.coframeHodgeDual ηInv vol h1r v)) =
      (∑ μ : Fin n, ∑ ν : Fin n,
        ηInv μ ν • (SmoothForm.evalVectorField u (C.frame μ) *
          SmoothForm.evalVectorField v (C.frame ν))) • vol := by
  conv_lhs => rw [oneForm_eq_sum_coframe C u, oneForm_eq_sum_coframe C v]
  simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply,
    TwistedForm.wedgeLeft_smul_contMDiffMap_left, TwistedForm.wedgeLeft_smul_contMDiffMap_right,
    TwistedForm.cast_smul_contMDiffMap, C.coframe_wedge_coframeHodgeDual ηInv hη vol h1r,
    Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  ext1; apply Subtype.ext; funext p; ext w
  simp [TwistedForm.toCoverForm_smul_contMDiffMap, TwistedForm.liftSmoothFun_apply, smul_eq_mul,
    mul_left_comm, mul_assoc]

/-- **Equivalence between the differential-form Lagrangian `\label{4.1}` and the standard scalar
density `\label{4.1x}` (`main.tex` lines 671, 689).**
For any symmetric inverse metric `ηInv`, `complexScalarLagrangian` is purely real (`Im = 0`) and
equals `(complexScalarDensity C ηInv m φ • vol)` viewed in `TwistedForm I M ℂ n`. -/
theorem complexScalarLagrangian_eq_scalar_vol {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    (h1r : 1 + r = n) (m : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    complexScalarLagrangian C ηInv vol h1r m φ =
      twistedMapCoeff Complex.ofRealCLM (complexScalarDensity C ηInv m φ • vol) := by
  let φ0 := SmoothForm.ofFunction φ
  let dφ := mextDerivₗ I 0 φ0
  let u := SmoothForm.mapCoeff Complex.reCLM dφ
  let v := SmoothForm.mapCoeff Complex.imCLM dφ
  have hconj_re {k : ℕ} (w : SmoothForm I M ℂ k) :
      SmoothForm.mapCoeff Complex.reCLM (complexFormConj w) =
        SmoothForm.mapCoeff Complex.reCLM w := by
    apply Subtype.ext; funext x; ext vec; simp [complexFormConj, RoughForm.mapCoeff_apply]
  have hconj_im {k : ℕ} (w : SmoothForm I M ℂ k) :
      SmoothForm.mapCoeff Complex.imCLM (complexFormConj w) =
        -SmoothForm.mapCoeff Complex.imCLM w := by
    apply Subtype.ext; funext x; ext vec; simp [complexFormConj, RoughForm.mapCoeff_apply]
  have hcast_map {a b : ℕ} (hab : a = b) (L : ℂ →L[ℝ] ℝ) (ξ : TwistedForm I M ℂ a) :
      twistedMapCoeff L (TwistedForm.cast hab ξ) = TwistedForm.cast hab (twistedMapCoeff L ξ) := by
    ext1
    simp only [toCoverForm_twistedMapCoeff, TwistedForm.toCoverForm_cast, SmoothForm.mapCoeff_cast]
  have hφ_re : SmoothForm.mapCoeff Complex.reCLM φ0 = SmoothForm.ofFunction (scalarReFun φ) := by
    apply Subtype.ext; funext x; ext vec; simp [φ0, RoughForm.mapCoeff_apply]
  have hφ_im : SmoothForm.mapCoeff Complex.imCLM φ0 = SmoothForm.ofFunction (scalarImFun φ) := by
    apply Subtype.ext; funext x; ext vec; simp [φ0, RoughForm.mapCoeff_apply]
  have h0_wedge (f g : C^∞⟮I, M; ℝ⟯) :
      TwistedForm.cast (Nat.zero_add n) (TwistedForm.wedgeLeft (SmoothForm.ofFunction f)
        (C.coframeHodgeDual ηInv vol (Nat.zero_add n) (SmoothForm.ofFunction g))) =
      (f * g) • vol := by
    have hg : SmoothForm.ofFunction g = g • SmoothForm.ofFunction 1 := by
      apply Subtype.ext; funext x; ext vec
      simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    rw [hg, LinearMap.map_smul, C.coframeHodgeDual_one, wedgeLeft_ofFunction, smul_smul]
  apply ext_complexTwisted
  · simp only [complexScalarLagrangian, map_add, LinearMap.map_smul, hcast_map]
    rw [(re_im_wedgeComplexLeft dφ _).1, (re_im_wedgeComplexLeft φ0 _).1]
    simp only [complexCoframeHodgeDual, LinearMap.coe_mk, AddHom.coe_mk,
      twistedMapCoeff_re_complexTwistedOfReIm, twistedMapCoeff_im_complexTwistedOfReIm,
      hconj_re, hconj_im, map_neg, sub_neg_eq_add, map_add]
    rw [oneForm_wedge_hodgeDual_eq C ηInv hη vol h1r u u,
      oneForm_wedge_hodgeDual_eq C ηInv hη vol h1r v v, hφ_re, hφ_im,
      h0_wedge (scalarReFun φ) (scalarReFun φ), h0_wedge (scalarImFun φ) (scalarImFun φ)]
    have hofR : twistedMapCoeff Complex.reCLM
          (twistedMapCoeff Complex.ofRealCLM (complexScalarDensity C ηInv m φ • vol)) =
        complexScalarDensity C ηInv m φ • vol := by
      ext1; apply Subtype.ext; funext p; ext vec; simp [RoughForm.mapCoeff_apply]
    rw [hofR]; simp only [complexScalarDensity, ← add_smul, ← smul_assoc]; congr 1; ext x
    simp [u, v, dφ, φ0, smul_eq_mul, Finset.sum_add_distrib]
  · simp only [complexScalarLagrangian, map_add, LinearMap.map_smul, hcast_map]
    rw [(re_im_wedgeComplexLeft dφ _).2, (re_im_wedgeComplexLeft φ0 _).2]
    simp only [complexCoframeHodgeDual, LinearMap.coe_mk, AddHom.coe_mk,
      twistedMapCoeff_re_complexTwistedOfReIm, twistedMapCoeff_im_complexTwistedOfReIm,
      hconj_re, hconj_im, map_neg, map_add]
    rw [oneForm_wedge_hodgeDual_eq C ηInv hη vol h1r u v,
      oneForm_wedge_hodgeDual_eq C ηInv hη vol h1r v u, hφ_re, hφ_im,
      h0_wedge (scalarReFun φ) (scalarImFun φ), h0_wedge (scalarImFun φ) (scalarReFun φ)]
    have hsym1 :
        (∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν • (SmoothForm.evalVectorField u (C.frame μ) *
            SmoothForm.evalVectorField v (C.frame ν))) =
        ∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν • (SmoothForm.evalVectorField v (C.frame μ) *
            SmoothForm.evalVectorField u (C.frame ν)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hη.apply ν μ, mul_comm]
    rw [hsym1, neg_add_cancel, mul_comm (scalarImFun φ) (scalarReFun φ), neg_add_cancel,
      smul_zero, smul_zero, add_zero]
    ext1; apply Subtype.ext; funext p; ext vec; simp [RoughForm.mapCoeff_apply]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- **Holonomic coordinate metric identity (`main.tex` `\label{4.1x}`, second equality).**
Whenever `φ_{,i} = ∑_μ φ_μ ϑ^μ_i`, `∑_i e_μ^i ϑ^ν_i = δ_μ^ν`, and `g^{ij} = ∑_{μ,ν} η^{μν} e_μ^i
e_ν^j`, `∑_{μ,ν} η^{μν} φ_μ \overline{φ}_ν = ∑_{i,j} g^{ij} φ_{,i} \overline{φ}_{,j}`. -/
theorem complexScalar_holonomic_kinetic_eq {n : ℕ} (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (ϑMat eMat : Fin n → Fin n → ℝ)
    (hdual : ∀ μ ρ : Fin n, (∑ i : Fin n, eMat μ i * ϑMat ρ i) = if μ = ρ then 1 else 0)
    (φFrame : Fin n → ℂ) :
    let φCoord : Fin n → ℂ := fun i ↦ ∑ ρ : Fin n, φFrame ρ * (ϑMat ρ i : ℂ)
    let gInv : Fin n → Fin n → ℝ := fun i j ↦
      ∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν * eMat μ i * eMat ν j
    (∑ μ : Fin n, ∑ ν : Fin n, (ηInv μ ν : ℂ) * (φFrame μ * (starRingEnd ℂ) (φFrame ν))) =
      ∑ i : Fin n, ∑ j : Fin n, (gInv i j : ℂ) * (φCoord i * (starRingEnd ℂ) (φCoord j)) := by
  intro φCoord gInv
  have hrec (μ : Fin n) : (∑ i : Fin n, (eMat μ i : ℂ) * φCoord i) = φFrame μ := by
    simp only [φCoord, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (ρ : Fin n) :
        (∑ i : Fin n, (eMat μ i : ℂ) * (φFrame ρ * (ϑMat ρ i : ℂ))) =
          φFrame ρ * ((∑ i : Fin n, eMat μ i * ϑMat ρ i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    simp_rw [hterm, hdual]
    rw [Finset.sum_eq_single μ]
    · simp
    · intro ρ _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  symm
  calc
    (∑ i : Fin n, ∑ j : Fin n, (gInv i j : ℂ) * (φCoord i * (starRingEnd ℂ) (φCoord j))) =
        ∑ μ : Fin n, ∑ ν : Fin n,
          (ηInv μ ν : ℂ) *
            ((∑ i : Fin n, (eMat μ i : ℂ) * φCoord i) *
              (starRingEnd ℂ) (∑ j : Fin n, (eMat ν j : ℂ) * φCoord j)) := by
      simp only [gInv, Complex.ofReal_sum, Complex.ofReal_mul, map_sum, map_mul,
        Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      trans (∑ i : Fin n, ∑ μ : Fin n, ∑ j : Fin n, ∑ ν : Fin n,
        (ηInv μ ν : ℂ) * (eMat μ i : ℂ) * (eMat ν j : ℂ) *
          (φCoord i * (starRingEnd ℂ) (φCoord j)))
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      trans (∑ μ : Fin n, ∑ i : Fin n, ∑ ν : Fin n, ∑ j : Fin n,
        (ηInv μ ν : ℂ) * (eMat μ i : ℂ) * (eMat ν j : ℂ) *
          (φCoord i * (starRingEnd ℂ) (φCoord j)))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ μ : Fin n, ∑ ν : Fin n, (ηInv μ ν : ℂ) * (φFrame μ * (starRingEnd ℂ) (φFrame ν)) := by
      simp_rw [hrec]

/-- **Complex scalar field equation (`main.tex` `\label{4.1--1}`, line 695).**
`d(*d\overline{φ}) = m^2 *\overline{φ}` holds on `TwistedForm I M ℂ n` (`1 + r = n`) **if and only
if** both the real and imaginary components `u = Re φ`, `v = Im φ` satisfy the real scalar wave
equation `d(*du) = m^2 *u` (characterized variationally by `euler_lagrange_sourced_iff`). -/
theorem complexScalar_fieldEquation_iff_re_im {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (h1r : 1 + r = n) (m : ℝ)
    (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    TwistedForm.cast (show r + 1 = n by omega)
        (TwistedForm.extDeriv r
          (complexCoframeHodgeDual C ηInv vol h1r
            (complexFormConj (mextDerivₗ I 0 (SmoothForm.ofFunction φ))))) =
      (m ^ 2 : ℝ) •
        complexCoframeHodgeDual C ηInv vol (Nat.zero_add n)
          (complexFormConj (SmoothForm.ofFunction φ)) ↔
      (TwistedForm.cast (show r + 1 = n by omega)
          (TwistedForm.extDeriv r
            (C.coframeHodgeDual ηInv vol h1r
              (mextDerivₗ I 0 (SmoothForm.ofFunction (scalarReFun φ))))) =
        (m ^ 2 : ℝ) •
          C.coframeHodgeDual ηInv vol (Nat.zero_add n)
            (SmoothForm.ofFunction (scalarReFun φ)) ∧
        TwistedForm.cast (show r + 1 = n by omega)
          (TwistedForm.extDeriv r
            (C.coframeHodgeDual ηInv vol h1r
              (mextDerivₗ I 0 (SmoothForm.ofFunction (scalarImFun φ))))) =
        (m ^ 2 : ℝ) •
          C.coframeHodgeDual ηInv vol (Nat.zero_add n)
            (SmoothForm.ofFunction (scalarImFun φ))) := by
  have hcast_map (L : ℂ →L[ℝ] ℝ) (ξ : TwistedForm I M ℂ (r + 1)) :
      twistedMapCoeff L (TwistedForm.cast (show r + 1 = n by omega) ξ) =
        TwistedForm.cast (show r + 1 = n by omega) (twistedMapCoeff L ξ) := by
    ext1
    simp only [toCoverForm_twistedMapCoeff, TwistedForm.toCoverForm_cast, SmoothForm.mapCoeff_cast]
  have hext_map (L : ℂ →L[ℝ] ℝ) (ξ : TwistedForm I M ℂ r) :
      twistedMapCoeff L (TwistedForm.extDeriv r ξ) =
        TwistedForm.extDeriv r (twistedMapCoeff L ξ) := by
    ext1; simp only [toCoverForm_twistedMapCoeff, TwistedForm.toCoverForm_extDeriv,
      SmoothForm.mextDerivₗ_mapCoeff]
  have h0_re : SmoothForm.mapCoeff Complex.reCLM (complexFormConj (SmoothForm.ofFunction φ)) =
      SmoothForm.ofFunction (scalarReFun φ) := by
    apply Subtype.ext; funext x; ext vec; simp [complexFormConj, RoughForm.mapCoeff_apply]
  have h0_im : SmoothForm.mapCoeff Complex.imCLM (complexFormConj (SmoothForm.ofFunction φ)) =
      -SmoothForm.ofFunction (scalarImFun φ) := by
    apply Subtype.ext; funext x; ext vec; simp [complexFormConj, RoughForm.mapCoeff_apply]
  have hd_re : SmoothForm.mapCoeff Complex.reCLM
        (complexFormConj (mextDerivₗ I 0 (SmoothForm.ofFunction φ))) =
      mextDerivₗ I 0 (SmoothForm.ofFunction (scalarReFun φ)) := by
    rw [← h0_re]; simp only [complexFormConj, SmoothForm.mextDerivₗ_mapCoeff]
  have hd_im : SmoothForm.mapCoeff Complex.imCLM
        (complexFormConj (mextDerivₗ I 0 (SmoothForm.ofFunction φ))) =
      -mextDerivₗ I 0 (SmoothForm.ofFunction (scalarImFun φ)) := by
    rw [← LinearMap.map_neg, ← h0_im]; simp only [complexFormConj, SmoothForm.mextDerivₗ_mapCoeff]
  constructor
  · intro heq
    have hre := congrArg (twistedMapCoeff Complex.reCLM) heq
    have him := congrArg (twistedMapCoeff Complex.imCLM) heq
    simp only [hcast_map, hext_map, LinearMap.map_smul, complexCoframeHodgeDual, LinearMap.coe_mk,
      AddHom.coe_mk, twistedMapCoeff_re_complexTwistedOfReIm,
      twistedMapCoeff_im_complexTwistedOfReIm, hd_re, hd_im, h0_re, h0_im, map_neg,
      smul_neg] at hre him
    exact ⟨hre, neg_inj.mp him⟩
  · rintro ⟨hre, him⟩
    apply ext_complexTwisted
    · simp only [hcast_map, hext_map, LinearMap.map_smul, complexCoframeHodgeDual,
        LinearMap.coe_mk, AddHom.coe_mk, twistedMapCoeff_re_complexTwistedOfReIm, hd_re, h0_re,
        hre]
    · simp only [hcast_map, hext_map, LinearMap.map_smul, complexCoframeHodgeDual,
        LinearMap.coe_mk, AddHom.coe_mk, twistedMapCoeff_im_complexTwistedOfReIm, hd_im, h0_im,
        map_neg, smul_neg, him]

/-- **Kinetic energy-momentum current `{}^{(1)}Σ_α` of a complex scalar field
(`main.tex` `\label{3.1--9scalar}`, line 701).**
`{}^{(1)}Σ_α = (1 / 2) (dφ ∧ (e_α ⌋ *d\overline{φ}) + (e_α ⌋ dφ) ∧ *d\overline{φ})`. -/
def complexScalarKineticCurrent {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (h1r : 1 + (r + 1) = n)
    (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (α : Fin n) : TwistedForm I M ℂ (r + 1) :=
  let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
  let hd_bar := complexCoframeHodgeDual C ηInv vol h1r (complexFormConj dφ)
  (2⁻¹ : ℝ) •
    (TwistedForm.cast (Nat.add_comm 1 r)
        (wedgeComplexLeft dφ (hd_bar.interior (C.frame α))) +
      TwistedForm.cast (Nat.zero_add (r + 1))
        (wedgeComplexLeft (dφ.interior (C.frame α)) hd_bar))

/-- Complex scalar multiplication `f • η` on `TwistedForm I M ℂ k` for smooth `f : M → ℂ`. -/
def smulComplexFunTwisted {k : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (η : TwistedForm I M ℂ k) :
    TwistedForm I M ℂ k :=
  TwistedForm.cast (Nat.zero_add k) (wedgeComplexLeft (SmoothForm.ofFunction f) η)

@[simp]
theorem toCoverForm_smulComplexFunTwisted_apply {k : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (η : TwistedForm I M ℂ k) (p : OrientationCover I M) (v : Fin k → TangentSpace I p) :
    (smulComplexFunTwisted f η).toCoverForm.1 p v = f p.proj * η.toCoverForm.1 p v := by
  let f0 := SmoothForm.ofFunction f
  have hcast_map (L : ℂ →L[ℝ] ℝ) (ξ : TwistedForm I M ℂ (0 + k)) :
      twistedMapCoeff L (TwistedForm.cast (Nat.zero_add k) ξ) =
        TwistedForm.cast (Nat.zero_add k) (twistedMapCoeff L ξ) := by
    ext1
    simp only [toCoverForm_twistedMapCoeff, TwistedForm.toCoverForm_cast, SmoothForm.mapCoeff_cast]
  have hf_re : SmoothForm.mapCoeff Complex.reCLM f0 = SmoothForm.ofFunction (scalarReFun f) := by
    apply Subtype.ext; funext x; ext u; simp [f0, RoughForm.mapCoeff_apply]
  have hf_im : SmoothForm.mapCoeff Complex.imCLM f0 = SmoothForm.ofFunction (scalarImFun f) := by
    apply Subtype.ext; funext x; ext u; simp [f0, RoughForm.mapCoeff_apply]
  have heq_re : twistedMapCoeff Complex.reCLM (smulComplexFunTwisted f η) =
      scalarReFun f • twistedMapCoeff Complex.reCLM η -
        scalarImFun f • twistedMapCoeff Complex.imCLM η := by
    unfold smulComplexFunTwisted
    rw [hcast_map Complex.reCLM (wedgeComplexLeft f0 η), (re_im_wedgeComplexLeft f0 η).1,
      map_sub, hf_re, hf_im, wedgeLeft_ofFunction, wedgeLeft_ofFunction]
  have heq_im : twistedMapCoeff Complex.imCLM (smulComplexFunTwisted f η) =
      scalarReFun f • twistedMapCoeff Complex.imCLM η +
        scalarImFun f • twistedMapCoeff Complex.reCLM η := by
    unfold smulComplexFunTwisted
    rw [hcast_map Complex.imCLM (wedgeComplexLeft f0 η), (re_im_wedgeComplexLeft f0 η).2,
      map_add, hf_re, hf_im, wedgeLeft_ofFunction, wedgeLeft_ofFunction]
  apply Complex.ext
  · have h1 := congrArg (fun ξ : TwistedForm I M ℝ k ↦ ξ.toCoverForm.1 p v) heq_re
    simp only [toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, TwistedForm.toCoverForm_sub,
      TwistedForm.toCoverForm_smul_contMDiffMap, Submodule.coe_sub,
      SmoothForm.smul_contMDiffMap_apply, TwistedForm.liftSmoothFun_apply, scalarReFun_apply,
      scalarImFun_apply, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul] at h1
    rw [h1, Complex.mul_re]
  · have h2 := congrArg (fun ξ : TwistedForm I M ℝ k ↦ ξ.toCoverForm.1 p v) heq_im
    simp only [toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, TwistedForm.toCoverForm_add,
      TwistedForm.toCoverForm_smul_contMDiffMap, SmoothForm.add_toRoughForm,
      SmoothForm.smul_contMDiffMap_apply, TwistedForm.liftSmoothFun_apply, scalarReFun_apply,
      scalarImFun_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul] at h2
    rw [h2, Complex.mul_im]

private theorem interior_cast_wedgeComplexLeft_one {n r : ℕ} (C : SmoothCoframe I M n)
    (dφ : SmoothForm I M ℂ (0 + 1)) (hd_bar : TwistedForm I M ℂ (r + 1)) (α : Fin n) :
    (TwistedForm.cast (Nat.add_comm 1 (r + 1)) (wedgeComplexLeft dφ hd_bar)).interior
        (C.frame α) =
      TwistedForm.cast (Nat.zero_add (r + 1))
          (wedgeComplexLeft (dφ.interior (C.frame α)) hd_bar) -
        TwistedForm.cast (Nat.add_comm 1 r)
          (wedgeComplexLeft dφ (hd_bar.interior (C.frame α))) := by
  have hantideriv_raw :
      (wedgeComplexLeft dφ hd_bar).interior (C.frame α) =
        TwistedForm.cast (show 0 + (r + 1) = 0 + 1 + r by omega)
            (wedgeComplexLeft (dφ.interior (C.frame α)) hd_bar) -
          wedgeComplexLeft dφ (hd_bar.interior (C.frame α)) := by
    ext1; apply Subtype.ext; funext p; ext v
    rw [TwistedForm.toCoverForm_interior, wedgeComplexLeft, TwistedForm.toCoverForm_wedgeWithLeft,
      SmoothForm.coe_interior, SmoothForm.coe_wedgeWith, RoughForm.interior_wedgeWith_apply,
      pow_one, neg_one_smul, ← sub_eq_add_neg, TwistedForm.toCoverForm_sub,
      TwistedForm.toCoverForm_cast, Submodule.coe_sub, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, SmoothForm.cast_apply, wedgeComplexLeft,
      wedgeComplexLeft, TwistedForm.toCoverForm_wedgeWithLeft,
      TwistedForm.toCoverForm_wedgeWithLeft, SmoothForm.coe_wedgeWith, SmoothForm.coe_wedgeWith,
      ← SmoothForm.coe_interior (TwistedForm.liftUntwisted dφ)
        (TwistedForm.liftVectorField (C.frame α)),
      TwistedForm.interior_liftUntwisted,
      ← SmoothForm.coe_interior hd_bar.toCoverForm (TwistedForm.liftVectorField (C.frame α)),
      ← TwistedForm.toCoverForm_interior]
  have hcast_int :
      (TwistedForm.cast (Nat.add_comm 1 (r + 1)) (wedgeComplexLeft dφ hd_bar)).interior
          (C.frame α) =
        TwistedForm.cast (Nat.add_comm 1 r)
          ((wedgeComplexLeft dφ hd_bar).interior (C.frame α)) := by
    ext1; apply Subtype.ext; funext p; ext vec
    simp only [TwistedForm.toCoverForm_interior, TwistedForm.toCoverForm_cast,
      SmoothForm.interior_apply, SmoothForm.cast_apply]
    congr 1; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [hcast_int, hantideriv_raw, map_sub, TwistedForm.cast_cast]

private theorem kinetic_wedge_eq_sum {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    (h1r : 1 + (r + 1) = n) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
    TwistedForm.cast h1r
        (wedgeComplexLeft dφ (complexCoframeHodgeDual C ηInv vol h1r (complexFormConj dφ))) =
      ∑ μ : Fin n, ∑ ν : Fin n,
        ηInv μ ν • smulComplexFunTwisted
          (complexSmoothMul (frameDerivComplex C φ μ)
            (complexSmoothConj (frameDerivComplex C φ ν)))
          (twistedMapCoeff Complex.ofRealCLM vol) := by
  intro dφ
  have hk0 := complexScalarLagrangian_eq_scalar_vol C ηInv hη vol h1r 0 φ
  simp only [complexScalarLagrangian, zero_pow two_ne_zero, mul_zero, zero_smul, add_zero] at hk0
  have hmul2 := congrArg ((2 : ℝ) • ·) hk0
  rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at hmul2
  change TwistedForm.cast h1r (wedgeComplexLeft dφ _) = _ at hmul2
  rw [hmul2]; ext1; apply Subtype.ext; funext p; ext vec
  have hx := complexScalarDensity_apply C ηInv hη 0 φ p.proj
  simp only [zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at hx
  have hx2 : (⟨2 * complexScalarDensity C ηInv 0 φ p.proj, 0⟩ : ℂ) =
      ∑ μ : Fin n, ∑ ν : Fin n, (ηInv μ ν : ℂ) *
        (complexSmoothMul (frameDerivComplex C φ μ)
          (complexSmoothConj (frameDerivComplex C φ ν))) p.proj := by
    simpa [Complex.ext_iff, mul_assoc] using congrArg ((2 : ℂ) * ·) hx
  simp only [← LinearMap.map_smul, toCoverForm_twistedMapCoeff,
    TwistedForm.toCoverForm_smul_real, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    TwistedForm.toCoverForm_smul_contMDiffMap, SmoothForm.smul_contMDiffMap_apply,
    TwistedForm.liftSmoothFun_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.ofRealCLM_apply,
    Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc]
  have hlhs_val :
      (2 : ℂ) * (complexScalarDensity C ηInv 0 φ p.proj : ℂ) * (vol.toCoverForm.1 p vec : ℂ) =
        (⟨2 * complexScalarDensity C ηInv 0 φ p.proj, 0⟩ : ℂ) *
          (vol.toCoverForm.1 p vec : ℂ) := by congr 1; apply Complex.ext <;> simp
  rw [hlhs_val, hx2, Finset.sum_mul, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_mul, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, Complex.real_smul,
    toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
  ring

/-- **Component formula for `{}^{(1)}Σ_α` (`main.tex` `\label{4.1--2y}`, line 705).**
When `ηInv` is symmetric (`1 + (r + 1) = n`, in particular `n = 4, r = 2`),
`{}^{(1)}Σ_α = (1 / 2) ∑_{μ,ν,β} (φ_μ \overline{φ}_ν) (2 δ^μ_α η^{βν} - δ^β_α η^{μν})`
`• (e_β ⌋ vol)`. -/
theorem complexScalarKineticCurrent_eq_components {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    (h1r : 1 + (r + 1) = n) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (α : Fin n) :
    complexScalarKineticCurrent C ηInv vol h1r φ α =
      (2⁻¹ : ℝ) •
        ∑ μ : Fin n, ∑ ν : Fin n, ∑ β : Fin n,
          ((2 * (if μ = α then (1 : ℝ) else 0) * ηInv β ν -
              (if β = α then 1 else 0) * ηInv μ ν) : ℝ) •
            smulComplexFunTwisted
              (complexSmoothMul (frameDerivComplex C φ μ)
                (complexSmoothConj (frameDerivComplex C φ ν)))
              (twistedMapCoeff Complex.ofRealCLM
                ((TwistedForm.cast (show n = (r + 1) + 1 by omega) vol).interior
                  (C.frame β))) := by
  let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
  let hd_bar := complexCoframeHodgeDual C ηInv vol h1r (complexFormConj dφ)
  let fKin (μ ν : Fin n) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    complexSmoothMul (frameDerivComplex C φ μ) (complexSmoothConj (frameDerivComplex C φ ν))
  let volInt (β : Fin n) :=
    (TwistedForm.cast (show n = (r + 1) + 1 by omega) vol).interior (C.frame β)
  have hrewrite_cur :
      complexScalarKineticCurrent C ηInv vol h1r φ α =
        (2⁻¹ : ℝ) • ((2 : ℝ) • TwistedForm.cast (Nat.zero_add (r + 1))
              (wedgeComplexLeft (dφ.interior (C.frame α)) hd_bar) -
            (TwistedForm.cast (Nat.add_comm 1 (r + 1))
              (wedgeComplexLeft dφ hd_bar)).interior (C.frame α)) := by
    unfold complexScalarKineticCurrent
    change (2⁻¹ : ℝ) • (TwistedForm.cast (Nat.add_comm 1 r)
          (wedgeComplexLeft dφ (hd_bar.interior (C.frame α))) +
        TwistedForm.cast (Nat.zero_add (r + 1))
          (wedgeComplexLeft (dφ.interior (C.frame α)) hd_bar)) = _
    congr 1; rw [interior_cast_wedgeComplexLeft_one C dφ hd_bar α, two_smul]; abel
  rw [hrewrite_cur]; congr 1
  have hterm_wedge :
      TwistedForm.cast h1r (wedgeComplexLeft dφ hd_bar) =
        ∑ μ : Fin n, ∑ ν : Fin n,
          ηInv μ ν • smulComplexFunTwisted (fKin μ ν)
            (twistedMapCoeff Complex.ofRealCLM vol) :=
    kinetic_wedge_eq_sum C ηInv hη vol h1r φ
  have hhd_bar : hd_bar =
      ∑ ν : Fin n, ∑ β : Fin n, ηInv ν β • smulComplexFunTwisted
        (complexSmoothConj (frameDerivComplex C φ ν))
        (twistedMapCoeff Complex.ofRealCLM (volInt β)) := by
    have hexp_1 (w : SmoothForm I M ℝ 1) :
        C.coframeHodgeDual ηInv vol h1r w =
          ∑ ν : Fin n, ∑ β : Fin n, ηInv ν β •
            (SmoothForm.evalVectorField w (C.frame ν) • volInt β) := by
      conv_lhs => rw [oneForm_eq_sum_coframe C w]
      rw [map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [LinearMap.map_smul, C.coframeHodgeDual_coframe ηInv vol h1r ν, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by rw [smul_comm]
    have hcre : SmoothForm.mapCoeff Complex.reCLM (complexFormConj dφ) =
        SmoothForm.mapCoeff Complex.reCLM dφ := by
      apply Subtype.ext; funext x; ext vec; simp [complexFormConj, RoughForm.mapCoeff_apply]
    have hcim : SmoothForm.mapCoeff Complex.imCLM (complexFormConj dφ) =
        -SmoothForm.mapCoeff Complex.imCLM dφ := by
      apply Subtype.ext; funext x; ext vec; simp [complexFormConj, RoughForm.mapCoeff_apply]
    have hI_ap (z : ℝ) : (Complex.I • Complex.ofRealCLM) z = Complex.I * (z : ℂ) := rfl
    ext1; apply Subtype.ext; funext p; ext vec
    change (complexTwistedOfReIm
        (C.coframeHodgeDual ηInv vol h1r (SmoothForm.mapCoeff Complex.reCLM (complexFormConj dφ)))
        (C.coframeHodgeDual ηInv vol h1r
          (SmoothForm.mapCoeff Complex.imCLM (complexFormConj dφ)))).toCoverForm.1 p vec = _
    rw [hcre, hcim, map_neg, hexp_1, hexp_1, complexTwistedOfReIm, map_neg]
    simp only [map_sum, LinearMap.map_smul, TwistedForm.toCoverForm_add,
      TwistedForm.toCoverForm_neg, TwistedForm.toCoverForm_sum, TwistedForm.toCoverForm_smul_real,
      toCoverForm_twistedMapCoeff, TwistedForm.toCoverForm_smul_contMDiffMap,
      SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm, smoothForm_sum_apply_any,
      SmoothForm.smul_toRoughForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      SmoothForm.smul_contMDiffMap_apply, TwistedForm.liftSmoothFun_apply, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, hI_ap,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      complexSmoothConj_apply]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.add_im,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, frameDerivComplex_re,
        frameDerivComplex_im] <;> ring
  have hdφ_int : dφ.interior (C.frame α) = SmoothForm.ofFunction (frameDerivComplex C φ α) := by
    apply Subtype.ext; funext x; ext vec
    rcases Subsingleton.elim vec 0 with rfl
    rw [SmoothForm.interior_apply, show Matrix.vecCons (C.frame α x)
        (0 : Fin 0 → TangentSpace I x) = ![C.frame α x] by ext i; fin_cases i; rfl,
      SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    apply Complex.ext <;>
      simp only [frameDerivComplex_re, frameDerivComplex_im, SmoothForm.evalVectorField_apply,
        SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.coe_mapCoeff,
        RoughForm.mapCoeff_apply, Complex.reCLM_apply, Complex.imCLM_apply] <;> rfl
  ext1; apply Subtype.ext; funext p; ext vec; rw [hdφ_int]
  conv_lhs => rw [TwistedForm.toCoverForm_sub, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply]
  have hαα : (if α = α then (1 : ℝ) else 0) = 1 := by simp
  have hp1 :
      ((2 : ℝ) • TwistedForm.cast (Nat.zero_add (r + 1))
          (wedgeComplexLeft (SmoothForm.ofFunction (frameDerivComplex C φ α))
            hd_bar)).toCoverForm.1 p vec =
      ∑ μ : Fin n, ∑ ν : Fin n, ∑ β : Fin n,
        (2 * (if μ = α then (1 : ℝ) else 0) * ηInv β ν : ℂ) *
          (fKin μ ν p.proj * ((volInt β).toCoverForm.1 p vec : ℂ)) := by
    change ((2 : ℝ) • smulComplexFunTwisted (frameDerivComplex C φ α) hd_bar).toCoverForm.1
        p vec = _
    rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, toCoverForm_smulComplexFunTwisted_apply, hhd_bar,
      TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any, Complex.real_smul,
      Finset.mul_sum, Finset.mul_sum]
    symm; rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, Complex.real_smul,
        toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
        SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply, hη.apply β ν,
        hαα, complexSmoothConj_apply]
      dsimp only [fKin]; rw [complexSmoothMul_apply, complexSmoothConj_apply]; push_cast; ring
    · intro μ _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hp2 :
      ((TwistedForm.cast (Nat.add_comm 1 (r + 1))
          (wedgeComplexLeft dφ hd_bar)).interior (C.frame α)).toCoverForm.1 p vec =
      ∑ μ : Fin n, ∑ ν : Fin n, ∑ β : Fin n,
        ((if β = α then (1 : ℝ) else 0) * ηInv μ ν : ℂ) *
          (fKin μ ν p.proj * ((volInt β).toCoverForm.1 p vec : ℂ)) := by
    have hsplit_cast :
        TwistedForm.cast (Nat.add_comm 1 (r + 1)) (wedgeComplexLeft dφ hd_bar) =
          TwistedForm.cast (show n = (r + 1) + 1 by omega)
            (TwistedForm.cast h1r (wedgeComplexLeft dφ hd_bar)) := by rw [TwistedForm.cast_cast]
    rw [hsplit_cast, hterm_wedge, TwistedForm.toCoverForm_interior, SmoothForm.interior_apply,
      TwistedForm.toCoverForm_cast, SmoothForm.cast_apply, TwistedForm.toCoverForm_sum,
      smoothForm_sum_apply_any]
    symm; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · dsimp only [volInt]
      rw [hαα, TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm,
        Pi.smul_apply, ContinuousAlternatingMap.smul_apply, Complex.real_smul,
        toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
        SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
        TwistedForm.toCoverForm_interior, SmoothForm.interior_apply, TwistedForm.toCoverForm_cast,
        SmoothForm.cast_apply]
      push_cast; ring
    · intro β _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hp1, hp2, ← Finset.sum_sub_distrib, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_sub_distrib, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Finset.sum_sub_distrib, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, Complex.real_smul,
    toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
  dsimp only [fKin, volInt]; push_cast; ring

/-- **Mass energy-momentum current under `⋄φ = -m^2 *\overline{φ}` (matching `{}^{(2)}L = +(1 / 2)
m^2 φ *\overline{φ}` in `\label{4.1}`).**
Gives `{}^{(2)}Σ_α = -(1 / 2) m^2 |φ|^2 (e_α ⌋ vol)`. -/
theorem scalarMassCurrent_canonical {r : ℕ} (C : SmoothCoframe I M (r + 1))
    (ηInv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (vol : TwistedForm I M ℝ (r + 1)) (m : ℝ)
    (u : C^∞⟮I, M; ℝ⟯) (α : Fin (r + 1)) :
    hilbertCurrent C (Nat.zero_add (r + 1)) (SmoothForm.ofFunction u)
        (-(m ^ 2 : ℝ) • C.coframeHodgeDual ηInv vol (Nat.zero_add (r + 1))
          (SmoothForm.ofFunction u)) α =
      (-(2⁻¹ * m ^ 2 : ℝ)) • ((u * u) • vol.interior (C.frame α)) := by
  have hdual :
      C.coframeHodgeDual ηInv vol (Nat.zero_add (r + 1)) (SmoothForm.ofFunction u) = u • vol := by
    have hu : SmoothForm.ofFunction u = u • SmoothForm.ofFunction 1 := by
      apply Subtype.ext; funext x; ext vec
      simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    rw [hu, LinearMap.map_smul, C.coframeHodgeDual_one]
  rw [hilbertCurrent_zero_source, maxwellLagrangianForm_def, hdual, LinearMap.map_smul,
    LinearEquiv.map_smul, wedgeLeft_ofFunction, smul_smul, smul_smul, TwistedForm.interior_smul,
    TwistedForm.interior_smul_contMDiffMap, ← neg_smul]
  congr 1; ring

/-- **Mass energy-momentum current under `⋄φ = +m^2 *\overline{φ}` (`main.tex` line 709).**
Gives `{}^{(2)}Σ_α = +(1 / 2) m^2 |φ|^2 (e_α ⌋ vol)`. -/
theorem scalarMassCurrent_positiveDual {r : ℕ} (C : SmoothCoframe I M (r + 1))
    (ηInv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (vol : TwistedForm I M ℝ (r + 1)) (m : ℝ)
    (u : C^∞⟮I, M; ℝ⟯) (α : Fin (r + 1)) :
    hilbertCurrent C (Nat.zero_add (r + 1)) (SmoothForm.ofFunction u)
        ((m ^ 2 : ℝ) • C.coframeHodgeDual ηInv vol (Nat.zero_add (r + 1))
          (SmoothForm.ofFunction u)) α =
      (2⁻¹ * m ^ 2 : ℝ) • ((u * u) • vol.interior (C.frame α)) := by
  have hdual :
      C.coframeHodgeDual ηInv vol (Nat.zero_add (r + 1)) (SmoothForm.ofFunction u) = u • vol := by
    have hu : SmoothForm.ofFunction u = u • SmoothForm.ofFunction 1 := by
      apply Subtype.ext; funext x; ext vec
      simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    rw [hu, LinearMap.map_smul, C.coframeHodgeDual_one]
  rw [hilbertCurrent_zero_source, maxwellLagrangianForm_def, hdual, LinearMap.map_smul,
    LinearEquiv.map_smul, wedgeLeft_ofFunction, smul_smul, smul_smul, TwistedForm.interior_smul,
    TwistedForm.interior_smul_contMDiffMap, ← neg_smul]
  congr 1; ring

/-- **`4`-dimensional trace identity for the complex scalar field with `\label{4.1--2x}` mass
current (`main.tex` line 721):
`∑_α ϑ^α ∧ ({}^{(1)}Σ_α + {}^{(2)}Σ_α) = (-η^{μν} φ_μ \overline{φ}_ν + 2 m^2 |φ|^2) vol`.** -/
theorem complexScalar_trace_positiveDual (C : SmoothCoframe I M 4)
    (ηInv : Matrix (Fin 4) (Fin 4) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ 4) (m : ℝ)
    (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    let cur₂ : Fin 4 → TwistedForm I M ℂ 3 := fun α ↦
      (2⁻¹ * m ^ 2 : ℝ) •
        smulComplexFunTwisted (complexSmoothMul φ (complexSmoothConj φ))
          (twistedMapCoeff Complex.ofRealCLM (vol.interior (C.frame α)))
    (∑ α : Fin 4,
      TwistedForm.cast (show 1 + 3 = 4 by rfl)
        (wedgeComplexLeft
          (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α))
          (complexScalarKineticCurrent C ηInv vol rfl φ α + cur₂ α))) =
      smulComplexFunTwisted (complexScalarTraceDensity C ηInv (2 * m ^ 2) φ)
        (twistedMapCoeff Complex.ofRealCLM vol) := by
  intro cur₂
  have hwedge_int (α β : Fin 4) (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
      wedgeComplexLeft (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α))
          (smulComplexFunTwisted f
            (twistedMapCoeff Complex.ofRealCLM (vol.interior (C.frame β)))) =
      (if α = β then (1 : ℝ) else 0) •
        smulComplexFunTwisted f (twistedMapCoeff Complex.ofRealCLM vol) := by
    have hreal :
        TwistedForm.cast (show 1 + 3 = 4 by rfl)
          (TwistedForm.wedgeLeft (C.coframe α) (vol.interior (C.frame β))) =
        (kroneckerFun (I := I) (M := M) α β) • vol := by
      have htop := C.coframe_wedge_interior_top_twisted β α vol
      rw [kroneckerFun_comm] at htop
      simpa [wedgeInteriorTwisted_succ] using htop
    ext1; apply Subtype.ext; funext p; ext vec
    have hr_p := congrArg (fun ξ : TwistedForm I M ℝ 4 ↦ ξ.toCoverForm.1 p vec) hreal
    simp only [TwistedForm.toCoverForm_cast, TwistedForm.toCoverForm_wedgeLeft,
      TwistedForm.toCoverForm_smul_contMDiffMap, SmoothForm.cast_apply, Fin.cast_refl,
      Function.comp_id, SmoothForm.smul_contMDiffMap_apply, TwistedForm.liftSmoothFun_apply,
      kroneckerFun_apply, smul_eq_mul] at hr_p
    have hlift_re :
        TwistedForm.liftUntwisted (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α)) =
          SmoothForm.mapCoeff Complex.ofRealCLM (TwistedForm.liftUntwisted (C.coframe α)) := by
      apply Subtype.ext; funext q; ext u; simp [RoughForm.mapCoeff_apply]
    have hpull_f :
        (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (SmoothForm.mapCoeff Complex.ofRealCLM (TwistedForm.liftUntwisted (C.coframe α)))
          (smulComplexFunTwisted f
            (twistedMapCoeff Complex.ofRealCLM (vol.interior (C.frame β)))).toCoverForm).1 p vec =
        f p.proj *
          (((SmoothForm.wedge (TwistedForm.liftUntwisted (C.coframe α))
            (vol.interior (C.frame β)).toCoverForm).1 p vec : ℝ) : ℂ) := by
      rw [SmoothForm.wedgeWith_apply, SmoothForm.wedge_apply, Complex.real_smul]
      simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
        ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply, Units.smul_def, zsmul_eq_mul,
        smul_eq_mul, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum,
        Complex.ofReal_intCast]
      refine Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [wedgeComplexLeft, TwistedForm.toCoverForm_wedgeWithLeft, hlift_re, hpull_f,
      congrArg (fun x : ℝ ↦ (x : ℂ)) hr_p, TwistedForm.toCoverForm_smul_real,
      SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      Complex.real_smul, toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_mul]
    ring
  let fKin (μ ν : Fin 4) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    complexSmoothMul (frameDerivComplex C φ μ) (complexSmoothConj (frameDerivComplex C φ ν))
  let fSq : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ := complexSmoothMul φ (complexSmoothConj φ)
  let volC := twistedMapCoeff Complex.ofRealCLM vol
  have hexp_α (α : Fin 4) :
      TwistedForm.cast (show 1 + 3 = 4 by rfl)
        (wedgeComplexLeft (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α))
          (complexScalarKineticCurrent C ηInv vol rfl φ α + cur₂ α)) =
      (2⁻¹ : ℝ) • (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
          (((2 * (if μ = α then (1 : ℝ) else 0) * ηInv β ν -
              (if β = α then 1 else 0) * ηInv μ ν) *
            (if α = β then 1 else 0)) : ℝ) • smulComplexFunTwisted (fKin μ ν) volC) +
      (((2⁻¹ * m ^ 2) * (if α = α then (1 : ℝ) else 0)) : ℝ) • smulComplexFunTwisted fSq volC := by
    dsimp only [cur₂, fKin, fSq, volC]
    rw [TwistedForm.cast_rfl,
      complexScalarKineticCurrent_eq_components (r := 2) C ηInv hη vol rfl φ α,
      TwistedForm.cast_rfl, map_add, LinearMap.map_smul, LinearMap.map_smul, hwedge_int, smul_smul]
    congr 2
    rw [map_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [LinearMap.map_smul, hwedge_int, smul_smul]
  rw [Finset.sum_congr rfl fun α _ ↦ hexp_α α, Finset.sum_add_distrib, ← Finset.smul_sum]
  ext1; apply Subtype.ext; funext p; ext vec
  rw [TwistedForm.toCoverForm_add, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, TwistedForm.toCoverForm_smul_real,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    Complex.real_smul, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any,
    TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any, toCoverForm_smulComplexFunTwisted_apply,
    toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    Complex.ofRealCLM_apply, complexScalarTraceDensity_apply]
  have hkin_eval (α : Fin 4) :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
        (((2 * (if μ = α then (1 : ℝ) else 0) * ηInv β ν -
            (if β = α then 1 else 0) * ηInv μ ν) * (if α = β then 1 else 0)) : ℝ) •
          smulComplexFunTwisted (fKin μ ν) volC).toCoverForm.1 p vec =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
        (((2 * (if μ = α then (1 : ℝ) else 0) * ηInv β ν -
            (if β = α then 1 else 0) * ηInv μ ν) * (if α = β then 1 else 0) : ℝ) : ℂ) *
          (fKin μ ν p.proj * (vol.toCoverForm.1 p vec : ℂ)) := by
    rw [TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, Complex.real_smul,
      toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
  have hmass_eval (α : Fin 4) :
      ((((2⁻¹ * m ^ 2) * (if α = α then (1 : ℝ) else 0)) : ℝ) •
        smulComplexFunTwisted fSq volC).toCoverForm.1 p vec =
      (((2⁻¹ * m ^ 2) * (if α = α then (1 : ℝ) else 0) : ℝ) : ℂ) *
        (fSq p.proj * (vol.toCoverForm.1 p vec : ℂ)) := by
    rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, Complex.real_smul,
      toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
  rw [Finset.sum_congr rfl fun α _ ↦ hkin_eval α, Finset.sum_congr rfl fun α _ ↦ hmass_eval α]
  have hpart1 :
      ((2⁻¹ : ℝ) : ℂ) * (∑ α : Fin 4, ∑ x : Fin 4, ∑ x_1 : Fin 4, ∑ x_2 : Fin 4,
            (((2 * (if x = α then (1 : ℝ) else 0) * ηInv x_2 x_1 -
                (if x_2 = α then 1 else 0) * ηInv x x_1) *
              (if α = x_2 then 1 else 0) : ℝ) : ℂ) *
              (fKin x x_1 p.proj * (vol.toCoverForm.1 p vec : ℂ))) =
        -(∑ μ : Fin 4, ∑ ν : Fin 4, (ηInv μ ν : ℂ) * fKin μ ν p.proj) *
          (vol.toCoverForm.1 p vec : ℂ) := by
    trans (((2⁻¹ : ℝ) : ℂ) * ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (((2 * (if μ = α then (1 : ℝ) else 0) * ηInv α ν - ηInv μ ν) : ℝ) : ℂ) *
        (fKin μ ν p.proj * (vol.toCoverForm.1 p vec : ℂ)))
    · congr 1
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    trans (((2⁻¹ : ℝ) : ℂ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
      (-(2 : ℂ) * (ηInv μ ν : ℂ)) * (fKin μ ν p.proj * (vol.toCoverForm.1 p vec : ℂ)))
    · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← Finset.sum_mul]; congr 1
      have hsum_α :
          (∑ α : Fin 4, (2 * (if μ = α then (1 : ℝ) else 0) * ηInv α ν - ηInv μ ν)) =
            -2 * ηInv μ ν := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_eq_single μ]
        · simp only [↓reduceIte]; ring
        · intro α _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      exact_mod_cast hsum_α
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ ↦ by push_cast; ring
  have hpart2 :
      (∑ α : Fin 4, (((2⁻¹ * m ^ 2) * (if α = α then (1 : ℝ) else 0) : ℝ) : ℂ) *
          (fSq p.proj * (vol.toCoverForm.1 p vec : ℂ))) =
      (2 * m ^ 2 : ℂ) * fSq p.proj * (vol.toCoverForm.1 p vec : ℂ) := by
    simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  rw [hpart1, hpart2]
  dsimp only [fKin, fSq]
  simp only [complexSmoothMul_apply, complexSmoothConj_apply]
  push_cast; ring

/-- **`4`-dimensional trace identity for the complex scalar field with canonical mass current
`⋄φ = -m^2 *\overline{φ}` (matching `{}^{(2)}L = +(1 / 2) m^2 φ *\overline{φ}` in `\label{4.1}`):
`∑_α ϑ^α ∧ ({}^{(1)}Σ_α + {}^{(2)}Σ_α) = (-η^{μν} φ_μ \overline{φ}_ν - 2 m^2 |φ|^2) vol`.** -/
theorem complexScalar_trace_canonical (C : SmoothCoframe I M 4)
    (ηInv : Matrix (Fin 4) (Fin 4) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ 4) (m : ℝ)
    (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    let cur₂ : Fin 4 → TwistedForm I M ℂ 3 := fun α ↦
      (-(2⁻¹ * m ^ 2 : ℝ)) •
        smulComplexFunTwisted (complexSmoothMul φ (complexSmoothConj φ))
          (twistedMapCoeff Complex.ofRealCLM (vol.interior (C.frame α)))
    (∑ α : Fin 4,
      TwistedForm.cast (show 1 + 3 = 4 by rfl)
        (wedgeComplexLeft
          (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α))
          (complexScalarKineticCurrent C ηInv vol rfl φ α + cur₂ α))) =
      smulComplexFunTwisted (complexScalarTraceDensity C ηInv (-(2 * m ^ 2)) φ)
        (twistedMapCoeff Complex.ofRealCLM vol) := by
  intro cur₂
  have hpos := complexScalar_trace_positiveDual C ηInv hη vol m φ
  have hzero := complexScalar_trace_positiveDual C ηInv hη vol 0 φ
  dsimp only at hpos hzero
  let fSq : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ := complexSmoothMul φ (complexSmoothConj φ)
  let S (c : ℝ) : TwistedForm I M ℂ 4 :=
    ∑ α : Fin 4,
      TwistedForm.cast (show 1 + 3 = 4 by rfl)
        (wedgeComplexLeft (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α))
          (complexScalarKineticCurrent C ηInv vol rfl φ α +
            c • smulComplexFunTwisted fSq (twistedMapCoeff Complex.ofRealCLM
              (vol.interior (C.frame α)))))
  have hlhs : S (-(2⁻¹ * m ^ 2 : ℝ)) = (2 : ℝ) • S (2⁻¹ * (0 : ℝ) ^ 2) - S (2⁻¹ * m ^ 2) := by
    dsimp only [S]; rw [two_smul]
    simp only [zero_pow two_ne_zero, mul_zero, zero_smul, add_zero, neg_smul,
      map_add, map_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel
  change S (-(2⁻¹ * m ^ 2 : ℝ)) = _
  ext1; apply Subtype.ext; funext p; ext vec
  have hlhs_p := congrArg (fun ξ : TwistedForm I M ℂ 4 ↦ ξ.toCoverForm.1 p vec) hlhs
  have hp := congrArg (fun ξ : TwistedForm I M ℂ 4 ↦ ξ.toCoverForm.1 p vec) hpos
  have hz := congrArg (fun ξ : TwistedForm I M ℂ 4 ↦ ξ.toCoverForm.1 p vec) hzero
  change (S (2⁻¹ * m ^ 2)).toCoverForm.1 p vec = _ at hp
  change (S (2⁻¹ * (0 : ℝ) ^ 2)).toCoverForm.1 p vec = _ at hz
  rw [hlhs_p, TwistedForm.toCoverForm_sub, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply, TwistedForm.toCoverForm_smul_real,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    Complex.real_smul, hz, hp, toCoverForm_smulComplexFunTwisted_apply,
    toCoverForm_smulComplexFunTwisted_apply, toCoverForm_smulComplexFunTwisted_apply,
    toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    Complex.ofRealCLM_apply, complexScalarTraceDensity_apply, complexScalarTraceDensity_apply,
    complexScalarTraceDensity_apply]
  push_cast; ring

end ComplexScalarField

end Papers.arxiv_2211_03092
