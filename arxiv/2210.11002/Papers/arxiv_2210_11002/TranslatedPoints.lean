module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Cant, "Contactomorphisms of the
   sphere without translated points", arXiv:2210.11002, https://arxiv.org/abs/2210.11002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Flow
public import TauCeti.Geometry.Contact.Hamiltonian
public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Contact.Volume
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Manifold.Instances.Sphere

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Scaling factors and translated points of contactomorphisms

This module formalizes the foundational definitions and general results on contactomorphisms,
scaling factors, and translated points from Section 1 and Section 3 of Dylan Cant's
*Contactomorphisms of the sphere without translated points* (`arXiv:2210.11002`).

## Main declarations

* `Papers.arxiv_2210_11002.scalingFactor`: the logarithmic scaling factor `g : M → ℝ` of a
  coorientation-preserving contactomorphism `φ` with `φ^* α = e^g α`, together with uniqueness,
  smoothness (`contMDiff_scalingFactor`), cocycle identities under identity, composition,
  inversion, iteration, and conjugation.
* `Papers.arxiv_2210_11002.mpullback_contactVolumeForm_eq_exp_smul`: the volume rescaling law
  `φ^* (α ∧ (dα)^k) = e^{(k + 1) g} (α ∧ (dα)^k)`.
* `Papers.arxiv_2210_11002.zeroScalingSet`: the zero-scaling locus `Σ_φ = {x | g x = 0}`.
* `Papers.arxiv_2210_11002.OnSameReebOrbit`: the equivalence relation of lying on a common Reeb
  flow line.
* `Papers.arxiv_2210_11002.IsTranslatedPoint`: a point `p` with `g(p) = 0` such that `φ(p)` lies
  on the Reeb orbit through `p`, with the separation criterion
  `no_isTranslatedPoint_of_disjoint_reebOrbit`.
* `Papers.arxiv_2210_11002.SandonConjecture`: Sandon's conjecture that every contactomorphism
  smoothly isotopic to the identity on a compact contact manifold admits a translated point.
* `Papers.arxiv_2210_11002.exists_isTranslatedPoint_circle`: every coorientation-preserving
  contactomorphism of the circle `S¹` admits at least two zeros of its scaling factor and at
  least one translated point.
* `Papers.arxiv_2210_11002.isTranslatedPoint_of_isCriticalPoint_reebInvariant`: every critical
  point of a Reeb-invariant autonomous contact Hamiltonian is a translated point of the time-`t`
  contact Hamiltonian flow for every `t : ℝ`.

## Source correspondence

* Section 1, equation `(1)` (`\eqref{eq:volume}`): `mpullback_contactVolumeForm_eq_exp_smul`.
* Section 1, Remark 1 (circle case): `exists_two_zeros_scalingFactor_circle`,
  `onSameReebOrbit_circle`, and `exists_isTranslatedPoint_circle`.
* Section 1, Remark 4:
  `isTranslatedPoint_of_isCriticalPoint_reebInvariant`.
* Section 3, equation `(2)` (`\eqref{eq:scaling_iterate}`): `scalingFactor_iterate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2210_11002

section ScalingFactor

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : TauCeti.SmoothForm I M ℝ 1} {φ ψ σ : M ≃ₘ⟮I, I⟯ M}

private def scalingMultiplier (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α) :
    M → ℝ :=
  Classical.choose
    ((Diffeomorph.preservesCoorientation_iff_exists_fun_smul hα.apply_ne_zero).mp hφ)

private theorem contMDiff_scalingMultiplier (hα : α.IsContactForm)
    (hφ : φ.PreservesCoorientation α α) : ContMDiff I 𝓘(ℝ) ∞ (scalingMultiplier hα hφ) :=
  (Classical.choose_spec
    ((Diffeomorph.preservesCoorientation_iff_exists_fun_smul hα.apply_ne_zero).mp hφ)).1

private theorem scalingMultiplier_pos (hα : α.IsContactForm)
    (hφ : φ.PreservesCoorientation α α) (x : M) : 0 < scalingMultiplier hα hφ x :=
  (Classical.choose_spec
    ((Diffeomorph.preservesCoorientation_iff_exists_fun_smul hα.apply_ne_zero).mp hφ)).2.1 x

private theorem scalingMultiplier_spec (hα : α.IsContactForm)
    (hφ : φ.PreservesCoorientation α α) (x : M) :
    (TauCeti.SmoothForm.mpullback φ φ.contMDiff α).1 x = scalingMultiplier hα hφ x • α.1 x :=
  (Classical.choose_spec
    ((Diffeomorph.preservesCoorientation_iff_exists_fun_smul hα.apply_ne_zero).mp hφ)).2.2 x

/-- The logarithmic **scaling factor** `g : M → ℝ` of a coorientation-preserving contactomorphism
`φ`, characterized by `(φ^* α)_x = exp (g x) • α_x`. -/
def scalingFactor (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α) (x : M) : ℝ :=
  Real.log (scalingMultiplier hα hφ x)

/-- Defining equation of the scaling factor: `φ^* α = exp g • α` at every point. -/
theorem scalingFactor_spec (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α) (x : M) :
    (TauCeti.SmoothForm.mpullback φ φ.contMDiff α).1 x =
      Real.exp (scalingFactor hα hφ x) • α.1 x := by
  rw [scalingFactor, Real.exp_log (scalingMultiplier_pos hα hφ x), scalingMultiplier_spec]

/-- Pointwise uniqueness of the scaling factor: if `(φ^* α)_x = exp c • α_x`, then `c` equals the
scaling factor at `x`. -/
theorem scalingFactor_eq_of_mpullback_eq (hα : α.IsContactForm)
    (hφ : φ.PreservesCoorientation α α) {x : M} {c : ℝ}
    (hc : (TauCeti.SmoothForm.mpullback φ φ.contMDiff α).1 x = Real.exp c • α.1 x) :
    c = scalingFactor hα hφ x := by
  rw [scalingFactor_spec hα hφ x] at hc
  exact Real.exp_injective (smul_left_injective ℝ (hα.apply_ne_zero x) hc.symm)

/-- Global uniqueness of the scaling factor among real-valued functions `g` satisfying
`φ^* α = exp g • α`. -/
theorem scalingFactor_unique (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α)
    {g : M → ℝ}
    (hg : ∀ x, (TauCeti.SmoothForm.mpullback φ φ.contMDiff α).1 x = Real.exp (g x) • α.1 x) :
    g = scalingFactor hα hφ :=
  funext fun x ↦ scalingFactor_eq_of_mpullback_eq hα hφ (hg x)

/-- The scaling factor of a smooth coorientation-preserving contactomorphism is smooth. -/
theorem contMDiff_scalingFactor (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α) :
    ContMDiff I 𝓘(ℝ) ∞ (scalingFactor hα hφ) := by
  intro x
  exact ((Real.contDiffAt_log.2 (scalingMultiplier_pos hα hφ x).ne').contMDiffAt).comp x
    (contMDiff_scalingMultiplier hα hφ x)

/-- The scaling factor of the identity contactomorphism vanishes identically. -/
@[simp]
theorem scalingFactor_refl (hα : α.IsContactForm) (x : M) :
    scalingFactor hα (Diffeomorph.preservesCoorientation_refl α) x = 0 := by
  refine (scalingFactor_eq_of_mpullback_eq hα (Diffeomorph.preservesCoorientation_refl α) ?_).symm
  simp

/-- The scaling factor obeys the additive cocycle law under composition of contactomorphisms. -/
theorem scalingFactor_trans (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α)
    (hψ : ψ.PreservesCoorientation α α) (x : M) :
    scalingFactor hα (hφ.trans hψ) x = scalingFactor hα hφ x + scalingFactor hα hψ (φ x) := by
  symm
  refine scalingFactor_eq_of_mpullback_eq hα (hφ.trans hψ) ?_
  rw [TauCeti.SmoothForm.mpullback_trans,
    (TauCeti.SmoothForm.mpullback_apply_eq_smul_iff φ _ _ _ x).mpr (scalingFactor_spec hα hψ (φ x)),
    scalingFactor_spec hα hφ x, smul_smul, ← Real.exp_add, add_comm]

/-- The scaling factor of the inverse contactomorphism is `-g ∘ φ⁻¹`. -/
theorem scalingFactor_symm (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α) (y : M) :
    scalingFactor hα hφ.symm y = -scalingFactor hα hφ (φ.symm y) := by
  have hid : φ.symm.trans φ = Diffeomorph.refl I M ∞ :=
    Diffeomorph.ext fun z ↦ φ.apply_symm_apply z
  have h0 : scalingFactor hα (hφ.symm.trans hφ) y = 0 := by
    have h1 := congrArg (fun e : M ≃ₘ⟮I, I⟯ M ↦
      (TauCeti.SmoothForm.mpullback e e.contMDiff α).1 y) hid
    simp only [TauCeti.SmoothForm.coe_mpullback, Diffeomorph.coe_refl, TauCeti.mpullback_id] at h1
    refine (scalingFactor_eq_of_mpullback_eq hα (hφ.symm.trans hφ) ?_).symm
    rw [TauCeti.SmoothForm.coe_mpullback, h1, Real.exp_zero, one_smul]
  rw [scalingFactor_trans hα hφ.symm hφ] at h0
  linarith

/-- Any natural power `φ ^ n` of a coorientation-preserving contactomorphism preserves the
coorientation. -/
theorem preservesCoorientation_pow (hφ : φ.PreservesCoorientation α α) :
    ∀ n : ℕ, (φ ^ n).PreservesCoorientation α α
  | 0 => by
      simpa only [pow_zero, Diffeomorph.one_def] using Diffeomorph.preservesCoorientation_refl α
  | n + 1 => by
      rw [pow_succ', Diffeomorph.mul_def]
      exact (preservesCoorientation_pow hφ n).trans hφ

/-- The scaling factor of the `n`-th iterate `φ ^ n` is the ergodic Birkhoff sum
`∑ k ∈ Finset.range n, g (φ^[k] x)`. -/
theorem scalingFactor_iterate (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α)
    (n : ℕ) (x : M) :
    scalingFactor hα (preservesCoorientation_pow hφ n) x =
      ∑ k ∈ Finset.range n, scalingFactor hα hφ (φ^[k] x) := by
  induction n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      refine (scalingFactor_eq_of_mpullback_eq hα (preservesCoorientation_pow hφ 0) ?_).symm
      simp [Diffeomorph.coe_one]
  | succ n ih =>
      have hpow : φ ^ (n + 1) = (φ ^ n).trans φ := by rw [pow_succ', Diffeomorph.mul_def]
      have h1 := congrArg (fun e : M ≃ₘ⟮I, I⟯ M ↦
        (TauCeti.SmoothForm.mpullback e e.contMDiff α).1 x) hpow
      have heq : scalingFactor hα (preservesCoorientation_pow hφ (n + 1)) x =
          scalingFactor hα ((preservesCoorientation_pow hφ n).trans hφ) x := by
        refine (scalingFactor_eq_of_mpullback_eq hα (preservesCoorientation_pow hφ (n + 1)) ?_).symm
        rw [h1, scalingFactor_spec]
      rw [heq, scalingFactor_trans hα (preservesCoorientation_pow hφ n) hφ, ih,
        Diffeomorph.coe_pow, Finset.sum_range_succ]

/-- The scaling factor of a conjugate `σ ∘ φ ∘ σ⁻¹` at `y` is
`h(φ(σ⁻¹ y)) + g(σ⁻¹ y) - h(σ⁻¹ y)`, where `h` is the scaling factor of `σ`. -/
theorem scalingFactor_conj (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α)
    (hσ : σ.PreservesCoorientation α α) (y : M) :
    scalingFactor hα ((hσ.symm.trans hφ).trans hσ) y =
      scalingFactor hα hσ (φ (σ.symm y)) + scalingFactor hα hφ (σ.symm y) -
        scalingFactor hα hσ (σ.symm y) := by
  rw [scalingFactor_trans hα (hσ.symm.trans hφ) hσ, scalingFactor_trans hα hσ.symm hφ,
    scalingFactor_symm hα hσ]
  simp only [Diffeomorph.coe_trans, Function.comp_apply]
  ring

end ScalingFactor

section VolumeRescaling

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : TauCeti.SmoothForm I M ℝ 1} {φ : M ≃ₘ⟮I, I⟯ M}

private theorem pairedWedge_self_one_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (a : V [⋀^Fin 1]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a a = 0 := by
  ext v
  obtain ⟨v₀, v₁, rfl⟩ : ∃ v₀ v₁, v = ![v₀, v₁] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  rw [ContinuousAlternatingMap.pairedWedge_apply_one_one, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply, ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', mul_comm,
    sub_self]

private theorem pairedWedge_covector_wedgePow_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (a β : V [⋀^Fin 1]→L[ℝ] ℝ) (B : V [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) :
    ∀ k : ℕ,
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
        ((ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β a + c • B).wedgePow k) =
      (c ^ k) • ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a (B.wedgePow k)
  | 0 => by
      ext v
      simp [ContinuousAlternatingMap.pairedWedge_apply_zero_right]
  | k + 1 => by
      ext v
      set μ := ContinuousLinearMap.mul ℝ ℝ
      have hμ := μ.continuous₂
      set W := ContinuousAlternatingMap.pairedWedge μ hμ β a + c • B
      have hdeg1 : 1 + 2 * (k + 1) = 1 + 2 * k + 2 := by omega
      have hassoc1 : ContinuousAlternatingMap.pairedWedge μ hμ a (W.wedgePow (k + 1)) v =
          ContinuousAlternatingMap.pairedWedge μ hμ
            (ContinuousAlternatingMap.pairedWedge μ hμ a (W.wedgePow k)) W
            (v ∘ Fin.cast hdeg1) := by
        rw [ContinuousAlternatingMap.wedgePow_succ,
          ContinuousAlternatingMap.pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ
            (fun x y z ↦ mul_assoc x y z)]
        congr 1
      have hih := pairedWedge_covector_wedgePow_add_smul a β B c k
      rw [hassoc1,
        ContinuousAlternatingMap.pairedWedge_apply_of_left_eq_smul_cast μ hμ rfl (c ^ k)
          (fun w ↦ by rw [hih]; rfl)
          W (v ∘ Fin.cast hdeg1),
        ContinuousAlternatingMap.pairedWedge_add_right,
        ContinuousAlternatingMap.pairedWedge_smul_right,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have haa : ContinuousAlternatingMap.pairedWedge μ hμ a
          (ContinuousAlternatingMap.pairedWedge μ hμ a (B.wedgePow k)) = 0 := by
        ext u
        have hdeg : 1 + 1 + 2 * k = 1 + (1 + 2 * k) := by omega
        have h := (ContinuousAlternatingMap.pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ
          (fun x y z ↦ mul_assoc x y z) a a (B.wedgePow k) (u ∘ Fin.cast hdeg)).symm
        have hcast : (u ∘ Fin.cast hdeg) ∘ Fin.cast (by omega) = u := by ext i; rfl
        rw [hcast, pairedWedge_self_one_eq_zero a,
          ContinuousAlternatingMap.pairedWedge_zero_left] at h
        exact h
      have hvanish : ContinuousAlternatingMap.pairedWedge μ hμ
          (ContinuousAlternatingMap.pairedWedge μ hμ a (B.wedgePow k))
          (ContinuousAlternatingMap.pairedWedge μ hμ β a) = 0 := by
        ext w
        rw [ContinuousAlternatingMap.pairedWedge_comm hμ (fun x y ↦ mul_comm x y)
              (ContinuousAlternatingMap.pairedWedge μ hμ a (B.wedgePow k))
              (ContinuousAlternatingMap.pairedWedge μ hμ β a) w,
            ContinuousAlternatingMap.pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ
              (fun x y z ↦ mul_assoc x y z),
            haa, ContinuousAlternatingMap.pairedWedge_zero_right,
            ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero]
        rfl
      rw [hvanish, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_add]
      have hassoc2 : ContinuousAlternatingMap.pairedWedge μ hμ
          (ContinuousAlternatingMap.pairedWedge μ hμ a (B.wedgePow k)) B
          ((v ∘ Fin.cast hdeg1) ∘ Fin.cast (by omega)) =
          ContinuousAlternatingMap.pairedWedge μ hμ a (B.wedgePow (k + 1)) v := by
        rw [ContinuousAlternatingMap.wedgePow_succ,
          ContinuousAlternatingMap.pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ
            (fun x y z ↦ mul_assoc x y z)]
        congr 1
      rw [hassoc2, ContinuousAlternatingMap.smul_apply, smul_eq_mul, pow_succ]
      ring

/-- **Volume rescaling under a contactomorphism**: if `φ^* α = e^g α`, then for every `k : ℕ`,
`φ^* (α ∧ (dα)^k) = e^{(k + 1) g} (α ∧ (dα)^k)`. -/
theorem mpullback_contactVolumeForm_eq_exp_smul (hα : α.IsContactForm)
    (hφ : φ.PreservesCoorientation α α) (k : ℕ) (x : M) :
    (TauCeti.SmoothForm.mpullback φ φ.contMDiff
        (TauCeti.SmoothForm.wedge α ((TauCeti.mextDerivₗ I 1 α).wedgePow k))).1 x =
      Real.exp ((k + 1 : ℝ) * scalingFactor hα hφ x) •
        (TauCeti.SmoothForm.wedge α ((TauCeti.mextDerivₗ I 1 α).wedgePow k)).1 x := by
  let f : M → ℝ := fun y ↦ Real.exp (scalingFactor hα hφ y)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := Real.contDiff_exp.contMDiff.comp (contMDiff_scalingFactor hα hφ)
  let df : TauCeti.SmoothForm I M ℝ 1 :=
    TauCeti.mextDerivₗ I 0 ⟨TauCeti.RoughForm.ofFunction I f,
      (TauCeti.isSmoothForm_ofFunction_iff.mpr hf).mem_smoothBundleForms⟩
  have hd_pull :
      (TauCeti.SmoothForm.mpullback φ φ.contMDiff (TauCeti.mextDerivₗ I 1 α)).1 x =
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (df.1 x) (α.1 x) +
        f x • (TauCeti.mextDerivₗ I 1 α).1 x := by
    rw [← TauCeti.SmoothForm.mextDerivₗ_mpullback]
    ext v
    obtain ⟨v₀, v₁, rfl⟩ : ∃ v₀ v₁, v = ![v₀, v₁] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
    have hα_pull : (TauCeti.SmoothForm.mpullback φ φ.contMDiff α).1 = fun y ↦ f y • α.1 y :=
      funext (scalingFactor_spec hα hφ)
    rw [TauCeti.mextDerivₗ_apply, hα_pull,
      TauCeti.mextDeriv_fun_smul_apply (hf.mdifferentiable (by simp) x) (α.mdifferentiableAt x)]
    simp only [df, TauCeti.mextDerivₗ_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.pairedWedge_apply_one_one, TauCeti.mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul, Matrix.cons_val_zero]
  have hpow : (TauCeti.SmoothForm.mpullback φ φ.contMDiff
      ((TauCeti.mextDerivₗ I 1 α).wedgePow k)).1 x =
      ((TauCeti.SmoothForm.mpullback φ φ.contMDiff (TauCeti.mextDerivₗ I 1 α)).1 x).wedgePow k := by
    have h1 : (TauCeti.SmoothForm.mpullback φ φ.contMDiff
        ((TauCeti.mextDerivₗ I 1 α).wedgePow k)).1 x =
        (((TauCeti.mextDerivₗ I 1 α).1 (φ x)).wedgePow k).compContinuousLinearMap
          (mfderiv I I φ x) := by
      ext v
      rw [TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.wedgePow_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rfl
    rw [h1, ContinuousAlternatingMap.wedgePow_compContinuousLinearMap]
    congr 1
    ext v
    exact (TauCeti.SmoothForm.mpullback_apply φ φ.contMDiff (TauCeti.mextDerivₗ I 1 α) x v).symm
  rw [TauCeti.SmoothForm.mpullback_wedge, TauCeti.SmoothForm.coe_wedge,
    TauCeti.RoughForm.wedge_def, TauCeti.RoughForm.wedgeWith_apply',
    TauCeti.SmoothForm.coe_wedge, TauCeti.RoughForm.wedge_def,
    TauCeti.RoughForm.wedgeWith_apply',
    TauCeti.SmoothForm.wedgePow_apply (TauCeti.mextDerivₗ I 1 α) k,
    hpow, hd_pull, scalingFactor_spec hα hφ x,
    ContinuousAlternatingMap.pairedWedge_smul_left,
    pairedWedge_covector_wedgePow_add_smul (α.1 x) (df.1 x) ((TauCeti.mextDerivₗ I 1 α).1 x)
      (f x) k,
    smul_smul, ← pow_succ', ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end VolumeRescaling

section TranslatedPoints

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : TauCeti.SmoothForm I M ℝ 1} {φ : M ≃ₘ⟮I, I⟯ M}

/-- The **zero-scaling locus** `Σ_φ = {x ∈ M | g(x) = 0}` where `φ` preserves `α` pointwise. -/
def zeroScalingSet (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α) : Set M :=
  {x | scalingFactor hα hφ x = 0}

/-- Membership in the zero-scaling locus is vanishing of the scaling factor. -/
@[simp]
theorem mem_zeroScalingSet_iff (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α)
    {x : M} : x ∈ zeroScalingSet hα hφ ↔ scalingFactor hα hφ x = 0 :=
  Iff.rfl

/-- A point lies in the zero-scaling locus if and only if `(φ^* α)_x = α_x`. -/
theorem mem_zeroScalingSet_iff_mpullback_eq (hα : α.IsContactForm)
    (hφ : φ.PreservesCoorientation α α) {x : M} :
    x ∈ zeroScalingSet hα hφ ↔ (TauCeti.SmoothForm.mpullback φ φ.contMDiff α).1 x = α.1 x := by
  rw [mem_zeroScalingSet_iff, scalingFactor_spec hα hφ x]
  refine ⟨fun h ↦ by rw [h, Real.exp_zero, one_smul], fun h ↦ ?_⟩
  have h1 : Real.exp (scalingFactor hα hφ x) • α.1 x = (1 : ℝ) • α.1 x := by rwa [one_smul]
  have hexp : Real.exp (scalingFactor hα hφ x) = 1 :=
    smul_left_injective ℝ (hα.apply_ne_zero x) h1
  simpa using congrArg Real.log hexp

/-- The zero-scaling locus is closed in `M`. -/
theorem isClosed_zeroScalingSet (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α) :
    IsClosed (zeroScalingSet hα hφ) :=
  isClosed_eq (contMDiff_scalingFactor hα hφ).continuous continuous_const

/-- Two points `p, q : M` lie on the **same Reeb orbit** of `α` when `q` is reached from `p` by
the maximal flow of the Reeb vector field `α.reebVectorField` at some real time `t`. -/
def OnSameReebOrbit (α : TauCeti.SmoothForm I M ℝ 1) (p q : M) : Prop :=
  ∃ t : ℝ, (t, p) ∈ TauCeti.flowDomain α.reebVectorField ∧
    TauCeti.flowOf α.reebVectorField t p = q

/-- Unfolding lemma for `OnSameReebOrbit`. -/
theorem onSameReebOrbit_def (α : TauCeti.SmoothForm I M ℝ 1) (p q : M) :
    OnSameReebOrbit α p q ↔
      ∃ t : ℝ, (t, p) ∈ TauCeti.flowDomain α.reebVectorField ∧
        TauCeti.flowOf α.reebVectorField t p = q :=
  Iff.rfl

/-- Every point lies on its own Reeb orbit. -/
theorem OnSameReebOrbit.refl [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hα : α.IsContactForm) (p : M) : OnSameReebOrbit α p p :=
  ⟨0, TauCeti.mem_flowDomain_zero (hα.contMDiff_reebVectorField.of_le (m := 1) (by simp)) p,
    TauCeti.flowOf_zero _ p⟩

/-- Lying on the same Reeb orbit is symmetric. -/
theorem OnSameReebOrbit.symm [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    (hα : α.IsContactForm) {p q : M} (h : OnSameReebOrbit α p q) : OnSameReebOrbit α q p := by
  obtain ⟨t, ht, rfl⟩ := h
  have hv := hα.contMDiff_reebVectorField.of_le (m := 1) (by simp)
  exact ⟨-t, TauCeti.neg_mem_flowDomain_flowOf hv ht, TauCeti.flowOf_neg_flowOf hv ht⟩

/-- Lying on the same Reeb orbit is transitive. -/
theorem OnSameReebOrbit.trans [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    (hα : α.IsContactForm) {p q r : M} (hpq : OnSameReebOrbit α p q)
    (hqr : OnSameReebOrbit α q r) : OnSameReebOrbit α p r := by
  obtain ⟨t₁, ht₁, rfl⟩ := hpq
  obtain ⟨t₂, ht₂, rfl⟩ := hqr
  have hv := hα.contMDiff_reebVectorField.of_le (m := 1) (by simp)
  obtain ⟨hdom, heq⟩ := TauCeti.flowOf_add hv ht₁ ht₂
  exact ⟨t₁ + t₂, hdom, heq.symm⟩

/-- When the Reeb vector field is complete, `OnSameReebOrbit α p q` is equivalent to `q` lying on
the global Reeb flow orbit of `p`. -/
theorem onSameReebOrbit_iff_globalFlow [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] (hα : α.IsContactForm)
    (hc : TauCeti.IsCompleteVectorField α.reebVectorField) (p q : M) :
    OnSameReebOrbit α p q ↔
      ∃ t : ℝ,
        TauCeti.globalFlow α.reebVectorField
          (hα.contMDiff_reebVectorField.of_le (m := 1) (by simp)) hc t p = q := by
  simp only [OnSameReebOrbit, hc.mem_flowDomain, true_and]
  exact exists_congr fun t ↦ by rw [TauCeti.flowOf_eq_globalFlow]

/-- A point `p : M` is a **translated point** of a coorientation-preserving contactomorphism `φ`
when `g(p) = 0` and `φ(p)` lies on the Reeb orbit passing through `p`. -/
def IsTranslatedPoint (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α) (p : M) : Prop :=
  scalingFactor hα hφ p = 0 ∧ OnSameReebOrbit α p (φ p)

/-- Characterization of translated points in terms of the scaling factor and Reeb orbit. -/
theorem isTranslatedPoint_iff (hα : α.IsContactForm) (hφ : φ.PreservesCoorientation α α) (p : M) :
    IsTranslatedPoint hα hφ p ↔ scalingFactor hα hφ p = 0 ∧ OnSameReebOrbit α p (φ p) :=
  Iff.rfl

/-- A point `p` is a translated point of `φ` if and only if `(φ^* α)_p = α_p` and `φ(p)` lies on
the Reeb orbit through `p`. -/
theorem isTranslatedPoint_iff_mpullback_eq (hα : α.IsContactForm)
    (hφ : φ.PreservesCoorientation α α) (p : M) :
    IsTranslatedPoint hα hφ p ↔
      (TauCeti.SmoothForm.mpullback φ φ.contMDiff α).1 p = α.1 p ∧ OnSameReebOrbit α p (φ p) := by
  rw [isTranslatedPoint_iff, ← mem_zeroScalingSet_iff, mem_zeroScalingSet_iff_mpullback_eq]

/-- **Orbit separation criterion**: if `Σ_φ ⊆ U` and `φ(Σ_φ) ⊆ V` for sets `U, V` joined by no
Reeb flow line, then `φ` has no translated points. -/
theorem no_isTranslatedPoint_of_disjoint_reebOrbit (hα : α.IsContactForm)
    (hφ : φ.PreservesCoorientation α α) {U V : Set M}
    (hU : zeroScalingSet hα hφ ⊆ U) (hV : φ '' zeroScalingSet hα hφ ⊆ V)
    (hUV : ∀ x ∈ U, ∀ y ∈ V, ¬ OnSameReebOrbit α x y) (p : M) :
    ¬ IsTranslatedPoint hα hφ p := by
  rintro ⟨hp0, hporb⟩
  exact hUV p (hU hp0) (φ p) (hV ⟨p, hp0, rfl⟩) hporb

/-- **Sandon's conjecture**: every coorientation-preserving contactomorphism smoothly isotopic to
the identity on a nonempty compact contact manifold admits at least one translated point. -/
def SandonConjecture : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) M]
    [IsManifold (𝓡 (2 * n + 1)) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
    (α : TauCeti.SmoothForm (𝓡 (2 * n + 1)) M ℝ 1) (hα : α.IsContactForm)
    (φ : M ≃ₘ⟮𝓡 (2 * n + 1), 𝓡 (2 * n + 1)⟯ M) (hφ : φ.PreservesCoorientation α α),
    (∃ Φ : TauCeti.Diffeotopy (𝓡 (2 * n + 1)) ∞ M,
      Φ.final = φ ∧ ∀ t : unitInterval, (Φ.timeSlice t).PreservesCoorientation α α) →
    ∃ p : M, IsTranslatedPoint hα hφ p

/-- Unfolding lemma for `SandonConjecture`. -/
theorem sandonConjecture_def :
    SandonConjecture ↔
      ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) M]
        [IsManifold (𝓡 (2 * n + 1)) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
        (α : TauCeti.SmoothForm (𝓡 (2 * n + 1)) M ℝ 1) (hα : α.IsContactForm)
        (φ : M ≃ₘ⟮𝓡 (2 * n + 1), 𝓡 (2 * n + 1)⟯ M) (hφ : φ.PreservesCoorientation α α),
        (∃ Φ : TauCeti.Diffeotopy (𝓡 (2 * n + 1)) ∞ M,
          Φ.final = φ ∧ ∀ t : unitInterval, (Φ.timeSlice t).PreservesCoorientation α α) →
        ∃ p : M, IsTranslatedPoint hα hφ p :=
  Iff.rfl

end TranslatedPoints

section CircleCase

private theorem finrank_real_complex_fact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

attribute [local instance] finrank_real_complex_fact

private theorem exists_zero_of_mul_nonpos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : f a * f b ≤ 0) : ∃ s ∈ uIcc a b, f s = 0 := by
  rcases mul_nonpos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_uIcc hf.continuousOn (by rw [uIcc_of_ge (hb.trans ha)]; exact ⟨hb, ha⟩)
  · exact intermediate_value_uIcc hf.continuousOn (by rw [uIcc_of_le (ha.trans hb)]; exact ⟨ha, hb⟩)

private def circleAngleVel (γ : ℝ → Circle) (t : ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ Complex.arg (((γ t)⁻¹ * γ (t + s) : Circle) : ℂ)) 0

private theorem contMDiff_circleShift {γ : ℝ → Circle}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ (fun p : ℝ × ℝ ↦ (γ p.1)⁻¹ * γ (p.1 + p.2)) := by
  refine ContMDiff.codRestrict_sphere (f := fun p : ℝ × ℝ ↦
    ((γ p.1)⁻¹ * γ (p.1 + p.2) : Circle).val) ?_ _
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × ℝ ↦ ((γ p.1 : Circle) : ℂ)) :=
    (contMDiff_coe_sphere (n := 1)).comp (hγ.comp contDiff_fst.contMDiff)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × ℝ ↦ ((γ (p.1 + p.2) : Circle) : ℂ)) :=
    (contMDiff_coe_sphere (n := 1)).comp (hγ.comp (contDiff_fst.add contDiff_snd).contMDiff)
  have hconj : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × ℝ ↦ star ((γ p.1 : Circle) : ℂ)) :=
    Complex.conjCLE.contDiff.contMDiff.comp h1
  have hmul : ContDiff ℝ ∞ (fun q : ℂ × ℂ ↦ q.1 * q.2) :=
    (ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff
  have hprod := hmul.contMDiff.comp (hconj.prodMk_space h2)
  refine hprod.congr fun p ↦ ?_
  simp only [Function.comp_apply, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]

private theorem contDiff_circleAngleVel {γ : ℝ → Circle}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ) : ContDiff ℝ ∞ (circleAngleVel γ) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  let G : ℝ × ℝ → Circle := fun p ↦ (γ p.1)⁻¹ * γ (p.1 + p.2)
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ G := contMDiff_circleShift hγ
  have hG0 : G (t₀, 0) = 1 := by simp [G]
  have harg0 : |Complex.arg ((G (t₀, 0) : Circle) : ℂ)| < Real.pi := by
    rw [hG0, Circle.coe_one, Complex.arg_one, abs_zero]
    exact Real.pi_pos
  have harg : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.arg ((G p : Circle) : ℂ)) (t₀, 0) :=
    contMDiffAt_iff_contDiffAt.mp
      ((TauCeti.contMDiffAt_circle_arg (n := ∞) harg0).comp (t₀, 0) (hG (t₀, 0)))
  have hder : ContDiffAt ℝ ∞
      (fun t : ℝ ↦
        fderiv ℝ (fun p : ℝ × ℝ ↦ Complex.arg ((G p : Circle) : ℂ)) (t, 0) (0, 1)) t₀ :=
    ((harg.fderiv_right (by simp)).comp t₀ (contDiffAt_id.prodMk contDiffAt_const)).clm_apply
      contDiffAt_const
  refine hder.congr_of_eventuallyEq ?_
  have hopen : {p : ℝ × ℝ | |Complex.arg ((G p : Circle) : ℂ)| < Real.pi} ∈ 𝓝 (t₀, (0 : ℝ)) :=
    (continuous_abs.continuousAt.comp harg.continuousAt).preimage_mem_nhds
      (isOpen_Iio.mem_nhds harg0)
  have hopen_t : {t : ℝ | |Complex.arg ((G (t, 0) : Circle) : ℂ)| < Real.pi} ∈ 𝓝 t₀ :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hopen
  filter_upwards [hopen_t] with t ht
  have hGt : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.arg ((G p : Circle) : ℂ)) (t, 0) :=
    contMDiffAt_iff_contDiffAt.mp
      ((TauCeti.contMDiffAt_circle_arg (n := ∞) ht).comp (t, 0) (hG (t, 0)))
  have h1 := ((hGt.differentiableAt (by simp)).hasFDerivAt.comp (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))).hasDerivAt
  simpa [Function.comp_def, circleAngleVel, G] using h1.deriv

private theorem exists_circle_lift {γ : ℝ → Circle}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ t : ℝ, Circle.exp (θ t) = γ t := by
  let angVel := circleAngleVel γ
  have hangVel : ContDiff ℝ ∞ angVel := contDiff_circleAngleVel hγ
  let θ : ℝ → ℝ := fun t ↦ Complex.arg ((γ 0 : Circle) : ℂ) + ∫ s in (0 : ℝ)..t, angVel s
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θ (angVel t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hangVel.continuous.intervalIntegrable 0 t)
      (hangVel.continuous.stronglyMeasurableAtFilter _ _)
      hangVel.continuous.continuousAt).const_add _
  have hθ_smooth : ContDiff ℝ ∞ θ := by
    rw [contDiff_infty]
    intro n
    cases n with
    | zero =>
        exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s ↦ (hθ_deriv s).continuousAt)
    | succ n =>
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨fun s ↦ (hθ_deriv s).differentiableAt, fun h ↦ by simp at h, ?_⟩
        have hderiv_eq : deriv θ = angVel := funext fun s ↦ (hθ_deriv s).deriv
        rw [hderiv_eq]
        exact hangVel.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨θ, hθ_smooth, fun t ↦ ?_⟩
  let q : ℝ → ℂ := fun s ↦ ((Circle.exp (θ s) : Circle) : ℂ) * star ((γ s : Circle) : ℂ)
  have hq_deriv : ∀ s : ℝ, HasDerivAt q 0 s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ ↦ ((Circle.exp (θ r) : Circle) : ℂ))
        (Complex.exp ((θ s : ℂ) * Complex.I) * (Complex.I * (angVel s : ℂ))) s := by
      simp only [Circle.coe_exp]
      have harg : HasDerivAt (fun r : ℝ ↦ (θ r : ℂ) * Complex.I)
          ((angVel s : ℂ) * Complex.I) s :=
        (hθ_deriv s).ofReal_comp.mul_const Complex.I
      simpa [mul_comm Complex.I] using harg.cexp
    let G : ℝ × ℝ → Circle := fun p ↦ (γ p.1)⁻¹ * γ (p.1 + p.2)
    have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ G := contMDiff_circleShift hγ
    have harg0 : |Complex.arg ((G (s, 0) : Circle) : ℂ)| < Real.pi := by
      simp [G, Real.pi_pos]
    have hslice_diff : DifferentiableAt ℝ
        (fun r : ℝ ↦ Complex.arg ((G (s, r) : Circle) : ℂ)) 0 :=
      (mdifferentiableAt_iff_differentiableAt.mp
        (((TauCeti.contMDiffAt_circle_arg (n := ∞) harg0).comp (s, 0)
          (hG (s, 0))).mdifferentiableAt (by simp))).comp (0 : ℝ)
        ((differentiableAt_const s).prodMk differentiableAt_id)
    have hslice_hd : HasDerivAt (fun r : ℝ ↦ Complex.arg ((G (s, r) : Circle) : ℂ))
        (angVel s) 0 := hslice_diff.hasDerivAt
    have hcoe_exp : HasDerivAt (fun r : ℝ ↦ ((Circle.exp (Complex.arg ((G (s, r) : Circle) : ℂ)) :
        Circle) : ℂ)) (Complex.I * (angVel s : ℂ)) 0 := by
      simp only [Circle.coe_exp]
      have ha0 : Complex.arg ((G (s, 0) : Circle) : ℂ) = 0 := by simp [G]
      have hd := (hslice_hd.ofReal_comp.mul_const Complex.I).cexp
      simpa [ha0, mul_comm Complex.I] using hd
    have hG_hd : HasDerivAt (fun r : ℝ ↦ ((G (s, r) : Circle) : ℂ))
        (Complex.I * (angVel s : ℂ)) 0 := by
      refine hcoe_exp.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
      exact (congrArg Subtype.val (Circle.exp_arg (G (s, r)))).symm
    have hγ_shift : (fun r : ℝ ↦ ((γ (s + r) : Circle) : ℂ)) =
        fun r : ℝ ↦ ((γ s : Circle) : ℂ) * ((G (s, r) : Circle) : ℂ) := by
      funext r
      simp [G]
    have hγ_hd0 : HasDerivAt (fun r : ℝ ↦ ((γ (s + r) : Circle) : ℂ))
        (((γ s : Circle) : ℂ) * (Complex.I * (angVel s : ℂ))) 0 := by
      rw [hγ_shift]
      simpa using hG_hd.const_mul ((γ s : Circle) : ℂ)
    have hγ_hd : HasDerivAt (fun r : ℝ ↦ ((γ r : Circle) : ℂ))
        (((γ s : Circle) : ℂ) * (Complex.I * (angVel s : ℂ))) s := by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := (hasDerivAt_id s).sub_const s
      have h0 : HasDerivAt (fun r : ℝ ↦ ((γ (s + r) : Circle) : ℂ))
          (((γ s : Circle) : ℂ) * (Complex.I * (angVel s : ℂ))) ((fun r : ℝ ↦ r - s) s) := by
        simpa [sub_self] using hγ_hd0
      have hc := HasDerivAt.scomp (h := fun r : ℝ ↦ r - s) s h0 hsub
      simpa [Function.comp_def, add_sub_cancel] using hc
    have h2 : HasDerivAt (fun r : ℝ ↦ star ((γ r : Circle) : ℂ))
        (star (((γ s : Circle) : ℂ) * (Complex.I * (angVel s : ℂ)))) s :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hγ_hd
    have hprod := h1.mul h2
    convert hprod using 1
    simp only [Circle.coe_exp, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hq_const : q t = q 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hq_deriv s).differentiableAt)
      (fun s ↦ (hq_deriv s).deriv) t 0
  have hq0 : q 0 = 1 := by
    have hθ0 : θ 0 = Complex.arg ((γ 0 : Circle) : ℂ) := by simp [θ]
    simp only [q, hθ0, Circle.exp_arg, Complex.star_def]
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self]
    simp [Complex.normSq_eq_norm_sq]
  rw [hq0] at hq_const
  apply Subtype.ext
  have hmul := congrArg (· * ((γ t : Circle) : ℂ)) hq_const
  simp only [q, one_mul, mul_assoc, Complex.star_def] at hmul
  have hnorm : (starRingEnd ℂ) ((γ t : Circle) : ℂ) * ((γ t : Circle) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    simp [Complex.normSq_eq_norm_sq]
  rw [hnorm, mul_one] at hmul
  exact hmul

/-- **Circle case (existence of two zero-scaling points)**: any coorientation-preserving
contactomorphism of `S¹` has at least two distinct points where its scaling factor vanishes. -/
theorem exists_two_zeros_scalingFactor_circle
    (α : TauCeti.SmoothForm (𝓡 1) Circle ℝ 1) (hα : α.IsContactForm)
    (φ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (hφ : φ.PreservesCoorientation α α) :
    ∃ p q : Circle, p ≠ q ∧ p ∈ zeroScalingSet hα hφ ∧ q ∈ zeroScalingSet hα hφ := by
  let g := scalingFactor hα hφ
  obtain ⟨θ, hθ_smooth, hθ_lift⟩ :=
    exists_circle_lift (φ.contMDiff.comp (contMDiff_circleExp (m := ∞)))
  dsimp only [Function.comp_apply] at hθ_lift
  let e1 (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t := (NormedSpace.fromTangentSpace t).symm 1
  let u : ℝ → ℝ := fun t ↦ α.1 (Circle.exp t) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (e1 t)]
  have hu_cont : Continuous u := by
    have hp := (α.isSmoothForm.of_le bot_le).continuous_mpullback_apply
      (contMDiff_circleExp (m := 1)) ![1]
    refine hp.congr fun t ↦ ?_
    change (TauCeti.mpullback 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp α.1 t) ![e1 t] = u t
    rw [TauCeti.mpullback_apply]
    congr 1
    ext i; fin_cases i; rfl
  have hu_ne : ∀ t : ℝ, u t ≠ 0 := by
    intro t ht
    apply hα.apply_ne_zero (Circle.exp t)
    ext v
    obtain ⟨s, hs⟩ := TauCeti.surjective_mfderiv_circleExp t (v 0)
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, ← hs, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    let r : ℝ := NormedSpace.fromTangentSpace t s
    have hs_eq : s = r • e1 t := by
      apply (NormedSpace.fromTangentSpace t).injective
      simp [r, e1]
    rw [hs_eq, map_smul]
    have hlin : (α.1 (Circle.exp t))
        ![r • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (e1 t)] = r * u t := by
      rw [← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul,
        TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul]
    rw [hlin, ht, mul_zero]
  have hu_per : ∀ t : ℝ, u (t + 2 * Real.pi) = u t := by
    intro t
    have hper : Circle.exp ∘ (fun s : ℝ ↦ s + 2 * Real.pi) = Circle.exp :=
      funext Circle.exp_add_two_pi
    have hmd_shift : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s + 2 * Real.pi) t :=
      (((contDiff_id.add contDiff_const).contMDiff (n := ∞)).mdifferentiableAt (by simp) (x := t))
    have hder : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (t + 2 * Real.pi) (e1 (t + 2 * Real.pi)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (e1 t) := by
      have hc := mfderiv_comp t
        ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero (x := t + 2 * Real.pi))
        hmd_shift
      rw [hper] at hc
      have hshift : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s + 2 * Real.pi) t (e1 t) =
          e1 (t + 2 * Real.pi) := by
        rw [mfderiv_eq_fderiv]
        have hf : fderiv ℝ (fun s : ℝ ↦ s + 2 * Real.pi) t = ContinuousLinearMap.id ℝ ℝ :=
          ((hasFDerivAt_id t).add_const (2 * Real.pi)).fderiv
        rw [hf]
        rfl
      have hval := DFunLike.congr_fun hc (e1 t)
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (e1 t) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (t + 2 * Real.pi)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s + 2 * Real.pi) t (e1 t)) at hval
      rw [hshift] at hval
      exact hval.symm
    have hexp_per : Circle.exp (t + 2 * Real.pi) = Circle.exp t := Circle.exp_add_two_pi t
    dsimp [u]
    rw [hder, hexp_per]
  have hchain : ∀ t : ℝ, Real.exp (g (Circle.exp t)) * u t = deriv θ t * u (θ t) := by
    intro t
    have hcomp : Circle.exp ∘ θ = φ ∘ Circle.exp := funext hθ_lift
    have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (θ t) :=
      (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
    have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t :=
      hθ_smooth.contMDiff.mdifferentiableAt (by simp)
    have hmdφ : MDifferentiableAt (𝓡 1) (𝓡 1) φ (Circle.exp t) :=
      φ.contMDiff.mdifferentiableAt (by simp)
    have hmde : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
      (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
    have hmf := congrArg (fun f : ℝ → Circle ↦ mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f t (e1 t)) hcomp
    rw [mfderiv_comp t hmd1 hmd2, mfderiv_comp t hmdφ hmde,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hmf
    have hθ1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t (e1 t) = deriv θ t • e1 (θ t) := by
      rw [mfderiv_eq_fderiv, (hθ_smooth.differentiable (by simp) t).hasDerivAt.hasFDerivAt.fderiv]
      apply (NormedSpace.fromTangentSpace (θ t)).injective
      simp [e1]
    rw [hθ1, map_smul] at hmf
    have hscale := congrArg (fun A : TangentSpace (𝓡 1) (Circle.exp t) [⋀^Fin 1]→L[ℝ] ℝ ↦
      A ![mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (e1 t)]) (scalingFactor_spec hα hφ (Circle.exp t))
    rw [TauCeti.SmoothForm.mpullback_apply] at hscale
    have hv1 : (fun i : Fin 1 ↦ mfderiv (𝓡 1) (𝓡 1) φ (Circle.exp t)
        ((![mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (e1 t)]) i)) =
        ![mfderiv (𝓡 1) (𝓡 1) φ (Circle.exp t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (e1 t))] := by
      ext i; fin_cases i; rfl
    rw [hv1, ← hmf, ← hθ_lift t] at hscale
    have hlin : (α.1 (Circle.exp (θ t)))
        ![deriv θ t • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (θ t) (e1 (θ t))] =
        deriv θ t * u (θ t) := by
      rw [← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul,
        TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul]
    rw [hlin, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hscale
    exact hscale.symm
  have hθ_pos : ∀ t : ℝ, 0 < deriv θ t := by
    intro t
    have hsame : 0 < u t * u (θ t) := by
      by_contra hle
      push Not at hle
      obtain ⟨s, -, hs⟩ := exists_zero_of_mul_nonpos hu_cont hle
      exact hu_ne s hs
    have hpos : 0 < deriv θ t * (u t * u (θ t)) := by
      calc 0 < Real.exp (g (Circle.exp t)) * (u t * u t) :=
            mul_pos (Real.exp_pos _) (mul_self_pos.mpr (hu_ne t))
        _ = (Real.exp (g (Circle.exp t)) * u t) * u t := by ring
        _ = (deriv θ t * u (θ t)) * u t := by rw [hchain t]
        _ = deriv θ t * (u t * u (θ t)) := by ring
    exact pos_of_mul_pos_left hpos hsame.le
  have hθ_mono : StrictMono θ :=
    strictMono_of_deriv_pos hθ_pos
  have h2pi_eq : Circle.exp (θ (2 * Real.pi) - θ 0) = 1 := by
    rw [Circle.exp_sub, hθ_lift, hθ_lift, Circle.exp_two_pi, Circle.exp_zero, div_self']
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp h2pi_eq
  have hk_pos : 0 < k := by
    have hlt : θ 0 < θ (2 * Real.pi) := hθ_mono Real.two_pi_pos
    have hmul_pos : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := by linarith
    exact Int.cast_pos.mp (pos_of_mul_pos_left hmul_pos Real.two_pi_pos.le)
  have hk_le : k ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hgt
    have hge : θ 0 + 2 * Real.pi < θ (2 * Real.pi) := by nlinarith [Real.two_pi_pos]
    have hlt0 : θ 0 < θ 0 + 2 * Real.pi := by linarith [Real.two_pi_pos]
    obtain ⟨t₁, ht₁, hθt₁⟩ := intermediate_value_Ioo Real.two_pi_pos.le
      hθ_smooth.continuous.continuousOn ⟨hlt0, hge⟩
    have hφ_eq : φ (Circle.exp t₁) = φ (Circle.exp 0) := by
      rw [← hθ_lift, ← hθ_lift, hθt₁, Circle.exp_add_two_pi]
    have hexp_eq : Circle.exp t₁ = Circle.exp 0 := φ.injective hφ_eq
    have hexp_one : Circle.exp t₁ = 1 := by rwa [Circle.exp_zero] at hexp_eq
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexp_one
    rcases le_or_gt m 0 with hm0 | hm1
    · have : (m : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0)
        Real.two_pi_pos.le
      linarith [ht₁.1]
    · have : 2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) := by
        nlinarith [(show (1 : ℝ) ≤ m by exact_mod_cast hm1), Real.two_pi_pos]
      linarith [ht₁.2]
  have hk1 : k = 1 := by omega
  have hθ_period : θ (2 * Real.pi) = θ 0 + 2 * Real.pi := by
    rw [hk1, Int.cast_one, one_mul] at hk
    linarith
  let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, u r
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (u s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 s)
      (hu_cont.stronglyMeasurableAtFilter _ _) hu_cont.continuousAt
  have hF_period : ∀ s : ℝ, F (s + 2 * Real.pi) - F s = ∫ r in (0 : ℝ)..(2 * Real.pi), u r := by
    let G : ℝ → ℝ := fun r ↦ F (r + 2 * Real.pi) - F r
    have hG_deriv : ∀ r : ℝ, HasDerivAt G 0 r := by
      intro r
      have h1 : HasDerivAt (fun x : ℝ ↦ F (x + 2 * Real.pi)) (u (r + 2 * Real.pi)) r := by
        simpa [Function.comp_def] using
          (hF_deriv (r + 2 * Real.pi)).comp r ((hasDerivAt_id r).add_const (2 * Real.pi))
      have h2 := h1.sub (hF_deriv r)
      rwa [hu_per r, sub_self] at h2
    intro s
    have hconst : G s = G 0 :=
      is_const_of_deriv_eq_zero (fun r ↦ (hG_deriv r).differentiableAt)
        (fun r ↦ (hG_deriv r).deriv) s 0
    simpa [G, F] using hconst
  have hgu_cont : Continuous fun t : ℝ ↦ Real.exp (g (Circle.exp t)) * u t :=
    (Real.continuous_exp.comp ((contMDiff_scalingFactor hα hφ).continuous.comp
      (contMDiff_circleExp (m := 1)).continuous)).mul hu_cont
  have hint_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (g (Circle.exp t)) * u t =
      ∫ t in (0 : ℝ)..(2 * Real.pi), u t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := F ∘ θ) (f' := fun t ↦ Real.exp (g (Circle.exp t)) * u t)
      (fun t _ ↦ by
        have hd := (hF_deriv (θ t)).comp t (hθ_smooth.differentiable (by simp) t).hasDerivAt
        simpa [Function.comp_apply, hchain t, mul_comm] using hd)
      (hgu_cont.intervalIntegrable 0 (2 * Real.pi))
    rw [hftc, Function.comp_apply, Function.comp_apply, hθ_period, hF_period]
  let h : ℝ → ℝ := fun t ↦ (Real.exp (g (Circle.exp t)) - 1) * u t
  have hh_cont : Continuous h :=
    ((Real.continuous_exp.comp ((contMDiff_scalingFactor hα hφ).continuous.comp
      (contMDiff_circleExp (m := 1)).continuous)).sub continuous_const).mul hu_cont
  have hh_per : ∀ t : ℝ, h (t + 2 * Real.pi) = h t := fun t ↦ by
    simp [h, hu_per]
  have hh_int : ∫ t in (0 : ℝ)..(2 * Real.pi), h t = 0 := by
    have hsub : ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.exp (g (Circle.exp t)) * u t - u t) = 0 := by
      rw [intervalIntegral.integral_sub (hgu_cont.intervalIntegrable _ _)
        (hu_cont.intervalIntegrable _ _), hint_eq, sub_self]
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hsub
    dsimp [h]
    ring
  have hzero_of_h : ∀ t : ℝ, h t = 0 → Circle.exp t ∈ zeroScalingSet hα hφ := by
    intro t ht
    rw [mem_zeroScalingSet_iff]
    rcases mul_eq_zero.mp ht with h1 | h2
    · simpa using congrArg Real.log (sub_eq_zero.mp h1)
    · exact absurd h2 (hu_ne t)
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), h t = 0
  · refine ⟨Circle.exp 0, Circle.exp Real.pi, ?_,
      hzero_of_h 0 (hall 0 ⟨le_rfl, Real.two_pi_pos.le⟩),
      hzero_of_h Real.pi (hall Real.pi ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)⟩
    intro heq
    have hval := congrArg Subtype.val heq
    simp only [Circle.coe_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Complex.exp_pi_mul_I] at hval
    norm_num at hval
  · push Not at hall
    obtain ⟨t₀, ht₀, hne₀⟩ := hall
    have hex_pos : ∃ a ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < h a := by
      by_contra hno
      push Not at hno
      have hint_neg : ∫ t in (0 : ℝ)..(2 * Real.pi), -h t = 0 := by
        rw [intervalIntegral.integral_neg, hh_int, neg_zero]
      have hpos : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), -h t :=
        intervalIntegral.integral_pos Real.two_pi_pos hh_cont.neg.continuousOn
          (fun t ht ↦ neg_nonneg.mpr (hno t ⟨ht.1.le, ht.2⟩))
          ⟨t₀, ht₀, neg_pos.mpr (lt_of_le_of_ne (hno t₀ ht₀) hne₀)⟩
      linarith
    have hex_neg : ∃ b ∈ Icc (0 : ℝ) (2 * Real.pi), h b < 0 := by
      by_contra hno
      push Not at hno
      have hpos : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), h t :=
        intervalIntegral.integral_pos Real.two_pi_pos hh_cont.continuousOn
          (fun t ht ↦ hno t ⟨ht.1.le, ht.2⟩)
          ⟨t₀, ht₀, lt_of_le_of_ne (hno t₀ ht₀) hne₀.symm⟩
      linarith
    obtain ⟨a, ha, hha⟩ := hex_pos
    obtain ⟨b, hb, hhb⟩ := hex_neg
    let a' := if a = 2 * Real.pi then 0 else a
    let b' := if b = 2 * Real.pi then 0 else b
    have ha'_mem : a' ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      dsimp [a']
      split_ifs with h2
      · exact ⟨le_rfl, Real.two_pi_pos⟩
      · exact ⟨ha.1, lt_of_le_of_ne ha.2 h2⟩
    have hb'_mem : b' ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      dsimp [b']
      split_ifs with h2
      · exact ⟨le_rfl, Real.two_pi_pos⟩
      · exact ⟨hb.1, lt_of_le_of_ne hb.2 h2⟩
    have hha' : 0 < h a' := by
      dsimp [a']
      split_ifs with h2
      · subst h2; have := hh_per 0; rw [zero_add] at this; rwa [← this]
      · exact hha
    have hhb' : h b' < 0 := by
      dsimp [b']
      split_ifs with h2
      · subst h2; have := hh_per 0; rw [zero_add] at this; rwa [← this]
      · exact hhb
    have hab_ne : a' ≠ b' := fun h ↦ by rw [h] at hha'; linarith
    have hexp_ne_of_diff : ∀ s₁ s₂ : ℝ, 0 < s₂ - s₁ → s₂ - s₁ < 2 * Real.pi →
        Circle.exp s₁ ≠ Circle.exp s₂ := by
      intro s₁ s₂ hpos hlt heq
      have h1 : Circle.exp (s₂ - s₁) = 1 := by
        rw [Circle.exp_sub, heq, div_self']
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp h1
      rcases le_or_gt m 0 with hm0 | hm1
      · have : (m : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0)
          Real.two_pi_pos.le
        linarith
      · have : 2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) := by
          nlinarith [(show (1 : ℝ) ≤ m by exact_mod_cast hm1), Real.two_pi_pos]
        linarith
    rcases lt_or_gt_of_ne hab_ne with hab | hba
    · obtain ⟨t₁, ht₁, hht₁⟩ := intermediate_value_Ioo' hab.le hh_cont.continuousOn ⟨hhb', hha'⟩
      have hha'_per : 0 < h (a' + 2 * Real.pi) := by rwa [hh_per]
      obtain ⟨t₂, ht₂, hht₂⟩ := intermediate_value_Ioo (by linarith [hb'_mem.2, ha'_mem.1])
        hh_cont.continuousOn ⟨hhb', hha'_per⟩
      refine ⟨Circle.exp t₁, Circle.exp t₂,
        hexp_ne_of_diff t₁ t₂ (by linarith [ht₁.2, ht₂.1]) (by linarith [ht₁.1, ht₂.2]),
        hzero_of_h t₁ hht₁, hzero_of_h t₂ hht₂⟩
    · obtain ⟨t₁, ht₁, hht₁⟩ := intermediate_value_Ioo hba.le hh_cont.continuousOn ⟨hhb', hha'⟩
      have hhb'_per : h (b' + 2 * Real.pi) < 0 := by rwa [hh_per]
      obtain ⟨t₂, ht₂, hht₂⟩ := intermediate_value_Ioo' (by linarith [ha'_mem.2, hb'_mem.1])
        hh_cont.continuousOn ⟨hhb'_per, hha'⟩
      refine ⟨Circle.exp t₁, Circle.exp t₂,
        hexp_ne_of_diff t₁ t₂ (by linarith [ht₁.2, ht₂.1]) (by linarith [ht₁.1, ht₂.2]),
        hzero_of_h t₁ hht₁, hzero_of_h t₂ hht₂⟩

/-- **Circle case (transitivity of the Reeb flow)**: for any contact form on `S¹`, every two
points lie on the same Reeb orbit. -/
theorem onSameReebOrbit_circle (α : TauCeti.SmoothForm (𝓡 1) Circle ℝ 1) (hα : α.IsContactForm)
    (p q : Circle) : OnSameReebOrbit α p q := by
  have hR1 := hα.contMDiff_reebVectorField.of_le (m := 1) (by simp)
  have hc : TauCeti.IsCompleteVectorField α.reebVectorField :=
    TauCeti.isCompleteVectorField_of_compactSpace hR1
  let ψ := TauCeti.globalFlow α.reebVectorField hR1 hc
  have horb_open : ∀ z : Circle, IsOpen {w : Circle | OnSameReebOrbit α z w} := by
    intro z
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨t₀, _, rfl⟩ := hw
    let e := extChartAt (𝓡 1) (ψ t₀ z)
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ e (ψ (t₀ + s) z)
    have hf_smooth : ContDiffAt ℝ 1 f 0 := by
      have hψ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 (fun s : ℝ ↦ ψ (t₀ + s) z) :=
        (TauCeti.contMDiff_globalFlow_uncurry hc (n := 1) le_rfl hR1).comp
          ((contDiff_const.add contDiff_id).contMDiff.prodMk contMDiff_const)
      have he_at : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 1 e (ψ (t₀ + 0) z) := by
        rw [add_zero]
        exact contMDiffAt_extChartAt
      exact (he_at.comp 0 hψ_smooth.contMDiffAt).contDiffAt
    have hf_deriv_ne : fderiv ℝ f 0 ≠ 0 := by
      intro h0
      have hψ_curve : IsMIntegralCurve (fun s : ℝ ↦ ψ (t₀ + s) z) α.reebVectorField := by
        have heq : (fun r : ℝ ↦ ψ (t₀ + r) z) = (fun t ↦ ψ t z) ∘ (fun x ↦ x + t₀) :=
          funext fun r ↦ by simp [add_comm]
        rw [heq]
        exact (TauCeti.isMIntegralCurve_globalFlow hR1 hc z).comp_add t₀
      have he_at : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 1 e (ψ (t₀ + 0) z) := by
        rw [add_zero]
        exact contMDiffAt_extChartAt
      have hd_chart : HasDerivAt f
          (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) e (ψ (t₀ + 0) z)
            (α.reebVectorField (ψ (t₀ + 0) z))) 0 :=
        TauCeti.Manifold.hasDerivAt_comp_curve (he_at.mdifferentiableAt one_ne_zero) (hψ_curve 0)
      have hf_zero : HasDerivAt f 0 0 := by
        simpa [h0] using (hf_smooth.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt
      have hcomp_eval : (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) e (ψ t₀ z))
          (α.reebVectorField (ψ t₀ z)) = 0 := by
        have hu := hd_chart.unique hf_zero
        rwa [add_zero] at hu
      have hinj : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) e (ψ t₀ z)) :=
        ((chartAt (EuclideanSpace ℝ (Fin 1)) (ψ t₀ z)).isLocalDiffeomorphAt_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))
          (mem_chart_source _ _)).isDiffImmersionAt one_ne_zero |>.mfderiv_injective
      exact hα.reebVectorField_ne_zero (ψ t₀ z) (hinj (hcomp_eval.trans (map_zero _).symm))
    let equiv1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    let g1 : ℝ → ℝ := equiv1 ∘ f
    let c : ℝ := equiv1 (fderiv ℝ f 0 1)
    have hg1_deriv : HasDerivAt g1 c 0 := by
      have hf_hd : HasFDerivAt f (fderiv ℝ f 0) 0 :=
        (hf_smooth.differentiableAt one_ne_zero).hasFDerivAt
      exact (equiv1.toContinuousLinearMap.hasFDerivAt.comp 0 hf_hd).hasDerivAt
    have hc_ne : c ≠ 0 := by
      intro h0
      apply hf_deriv_ne
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have h1 : fderiv ℝ f 0 1 = 0 := equiv1.injective (h0.trans (map_zero _).symm)
      rw [show fderiv ℝ f 0 x = fderiv ℝ f 0 (x • (1 : ℝ)) by simp, map_smul, h1, smul_zero]
      rfl
    have hψ_cont : Continuous (fun s : ℝ ↦ ψ (t₀ + s) z) :=
      (TauCeti.contMDiff_globalFlow_uncurry hc (n := 1) le_rfl hR1).continuous.comp
        ((continuous_const.add continuous_id).prodMk continuous_const)
    have hpre_src : (fun s : ℝ ↦ ψ (t₀ + s) z) ⁻¹' e.source ∈ 𝓝 (0 : ℝ) :=
      (hψ_cont.continuousAt (x := 0)).preimage_mem_nhds
        (by rw [add_zero]; exact extChartAt_source_mem_nhds (I := 𝓡 1) (ψ t₀ z))
    have hcont_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt g1 s := by
      obtain ⟨U_e, hU_sub, hU_open, h0_U⟩ := _root_.mem_nhds_iff.mp hpre_src
      filter_upwards [hU_open.mem_nhds h0_U] with s hs
      have hf_at : ContinuousAt f s :=
        ContinuousAt.comp (g := e) (f := fun r : ℝ ↦ ψ (t₀ + r) z)
          ((continuousOn_extChartAt (I := 𝓡 1) (ψ t₀ z)).continuousAt
            ((isOpen_extChartAt_source (I := 𝓡 1) (ψ t₀ z)).mem_nhds (hU_sub hs)))
          (hψ_cont.continuousAt (x := s))
      exact equiv1.continuous.continuousAt.comp hf_at
    have hlim : Tendsto (fun s : ℝ ↦ (g1 s - g1 0) / s) (𝓝[≠] 0) (𝓝 c) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hg1_deriv).congr fun s ↦ by
        simp [div_eq_inv_mul]
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre_src hcont_ev)
    have hsign_ev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < c * ((g1 s - g1 0) / s) := by
      have hprod := hlim.const_mul c
      exact hprod.eventually (isOpen_Ioi.mem_nhds (mul_self_pos.mpr hc_ne))
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhdsWithin_iff.mp hsign_ev
    let r : ℝ := min (δ / 2) (ε / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hε_pos)
    have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hr_lt_ε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε_pos)
    have hIcc_sub : Icc (-r) r ⊆ {s | ψ (t₀ + s) z ∈ e.source} := fun s hs ↦
      (hδ_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)).1
    have hg1_contOn : ContinuousOn g1 (Icc (-r) r) := fun s hs ↦
      (hδ_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)).2.continuousWithinAt
    have hpos_r : 0 < c * ((g1 r - g1 0) / r) :=
      hε_ball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt_ε,
        hr_pos.ne'⟩
    have hpos_neg_r : 0 < c * ((g1 (-r) - g1 0) / (-r)) :=
      hε_ball
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr_pos]; exact hr_lt_ε,
          neg_ne_zero.mpr hr_pos.ne'⟩
    have hopen_img : ∃ a b : ℝ, g1 0 ∈ Ioo a b ∧ Ioo a b ⊆ g1 '' Icc (-r) r := by
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · have hlt1 : g1 r < g1 0 := by
          have : (g1 r - g1 0) / r < 0 := neg_of_mul_pos_right hpos_r hc_neg.le
          have : g1 r - g1 0 < 0 :=
            (div_neg_iff.mp this).resolve_left (fun h ↦ by linarith) |>.1
          linarith
        have hlt2 : g1 0 < g1 (-r) := by
          have : (g1 (-r) - g1 0) / (-r) < 0 := neg_of_mul_pos_right hpos_neg_r hc_neg.le
          have : 0 < g1 (-r) - g1 0 :=
            (div_neg_iff.mp this).resolve_right (fun h ↦ by linarith) |>.1
          linarith
        exact ⟨g1 r, g1 (-r), ⟨hlt1, hlt2⟩,
          fun y hy ↦ intermediate_value_Icc' (by linarith) hg1_contOn ⟨hy.1.le, hy.2.le⟩⟩
      · have hlt1 : g1 0 < g1 r := by
          have : 0 < (g1 r - g1 0) / r := pos_of_mul_pos_right hpos_r hc_pos.le
          have : 0 < g1 r - g1 0 := (div_pos_iff.mp this).resolve_right (fun h ↦ by linarith) |>.1
          linarith
        have hlt2 : g1 (-r) < g1 0 := by
          have : 0 < (g1 (-r) - g1 0) / (-r) := pos_of_mul_pos_right hpos_neg_r hc_pos.le
          have : g1 (-r) - g1 0 < 0 := (div_pos_iff.mp this).resolve_left (fun h ↦ by linarith) |>.1
          linarith
        exact ⟨g1 (-r), g1 r, ⟨hlt2, hlt1⟩,
          fun y hy ↦ intermediate_value_Icc (by linarith) hg1_contOn ⟨hy.1.le, hy.2.le⟩⟩
    obtain ⟨a, b, h0_ab, hab_sub⟩ := hopen_img
    let W := e.source ∩ e ⁻¹' (equiv1 ⁻¹' Ioo a b)
    have hW_open : IsOpen W :=
      (continuousOn_extChartAt (I := 𝓡 1) (ψ t₀ z)).isOpen_inter_preimage
        (isOpen_extChartAt_source (I := 𝓡 1) (ψ t₀ z)) (isOpen_Ioo.preimage equiv1.continuous)
    have hψ_in_W : TauCeti.flowOf α.reebVectorField t₀ z ∈ W := by
      have heq : TauCeti.flowOf α.reebVectorField t₀ z = ψ t₀ z := by
        rw [TauCeti.flowOf_eq_globalFlow hR1 hc]
      rw [heq]
      refine ⟨mem_extChartAt_source _, ?_⟩
      simpa [g1, f] using h0_ab
    refine Filter.mem_of_superset (hW_open.mem_nhds hψ_in_W) ?_
    rintro w ⟨hw_src, hw_ab⟩
    obtain ⟨s, hs_Icc, hs_eq⟩ := hab_sub hw_ab
    have he_eq : e (ψ (t₀ + s) z) = e w := equiv1.injective hs_eq
    have hw_eq : ψ (t₀ + s) z = w := e.injOn (hIcc_sub hs_Icc) hw_src he_eq
    exact ⟨t₀ + s, hc.mem_flowDomain _ _,
      by rw [TauCeti.flowOf_eq_globalFlow hR1 hc]; exact hw_eq⟩
  have horb_closed : IsClosed {w : Circle | OnSameReebOrbit α p w} := by
    rw [← isOpen_compl_iff]
    have hcompl : {w : Circle | OnSameReebOrbit α p w}ᶜ =
        ⋃ (z : Circle) (_ : ¬ OnSameReebOrbit α p z), {w : Circle | OnSameReebOrbit α z w} := by
      ext w
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
      exact ⟨fun hnw ↦ ⟨w, hnw, OnSameReebOrbit.refl hα w⟩,
        fun ⟨z, hnz, hzw⟩ hpw ↦ hnz (hpw.trans hα (hzw.symm hα))⟩
    rw [hcompl]
    exact isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ horb_open z
  have hpreconn : PreconnectedSpace Circle := by
    have hrange : IsConnected (Set.range Circle.exp) :=
      isConnected_range (contMDiff_circleExp (m := 1)).continuous
    rw [Circle.exp_surjective.range_eq] at hrange
    exact ⟨hrange.isPreconnected⟩
  have huniv : {w : Circle | OnSameReebOrbit α p w} = univ :=
    IsClopen.eq_univ ⟨horb_closed, horb_open p⟩ ⟨p, OnSameReebOrbit.refl hα p⟩
  have hq_mem : q ∈ {w : Circle | OnSameReebOrbit α p w} := huniv ▸ mem_univ q
  exact hq_mem

/-- **Circle case (existence of translated points)**: every coorientation-preserving
contactomorphism of `S¹` has at least one translated point (for any contact form). -/
theorem exists_isTranslatedPoint_circle
    (α : TauCeti.SmoothForm (𝓡 1) Circle ℝ 1) (hα : α.IsContactForm)
    (φ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (hφ : φ.PreservesCoorientation α α) :
    ∃ p : Circle, IsTranslatedPoint hα hφ p := by
  obtain ⟨p, -, -, hp0, -⟩ := exists_two_zeros_scalingFactor_circle α hα φ hφ
  exact ⟨p, hp0, onSameReebOrbit_circle α hα p (φ p)⟩

end CircleCase

section AutonomousHamiltonian

/-- **Critical points of Reeb-invariant autonomous contact Hamiltonians**: if `H : M → ℝ` is a
smooth function invariant under the Reeb vector field (`R_α H = 0`) whose contact Hamiltonian
vector field `X_H` is complete, then every critical point `p` of `H` is a translated point of the
time-`t` contact Hamiltonian flow for every `t : ℝ`. -/
theorem isTranslatedPoint_of_isCriticalPoint_reebInvariant
    {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
    {α : TauCeti.SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {H : M → ℝ} (hH : ContMDiff I 𝓘(ℝ) ∞ H)
    (hc : TauCeti.IsCompleteVectorField (α.contactHamiltonianVectorField H))
    (hR : ∀ x, mvfderiv I H x (α.reebVectorField x) = 0)
    {p : M} (hp : mvfderiv I H p = 0) (t : ℝ) :
    IsTranslatedPoint hα
      ((hα.isContactHamiltonianVectorField_contactHamiltonianVectorField
        H).preservesCoorientation_globalFlowDiffeomorph hα hH hc t) p := by
  let X := α.contactHamiltonianVectorField H
  have hX := hα.isContactHamiltonianVectorField_contactHamiltonianVectorField H
  have hX_smooth := hα.contMDiff_contactHamiltonianVectorField (n := ∞) le_rfl (by simpa using hH)
  have hX1 := hX_smooth.of_le (m := 1) (by simp)
  let φ := TauCeti.globalFlowDiffeomorph hc le_top hX_smooth t
  have hφ := hX.preservesCoorientation_globalFlowDiffeomorph hα hH hc t
  have hstrict : φ.IsStrictContactomorphism α α :=
    (hX.isStrictContactomorphism_globalFlowDiffeomorph_iff hα hH hc).mpr hR t
  have hscale0 : scalingFactor hα hφ p = 0 := by
    refine (scalingFactor_eq_of_mpullback_eq hα hφ ?_).symm
    rw [Diffeomorph.isStrictContactomorphism_def.mp hstrict, Real.exp_zero, one_smul]
  refine ⟨hscale0, ?_⟩
  let R := α.reebVectorField
  have hR1 := hα.contMDiff_reebVectorField.of_le (m := 1) (by simp)
  have hH_const_reeb : ∀ (y : M) (s : ℝ), (s, y) ∈ TauCeti.flowDomain R →
      H (TauCeti.flowOf R s y) = H y := by
    intro y s hs
    let Jy := {r : ℝ | (r, y) ∈ TauCeti.flowDomain R}
    have hJy_open : IsOpen Jy := by
      simpa [Jy, TauCeti.mem_flowDomain] using isOpen_maximalIntegralCurveInterval
    have hJy_conn : IsPreconnected Jy := by
      have hord : Jy.OrdConnected := by
        simpa [Jy, TauCeti.mem_flowDomain] using ordConnected_maximalIntegralCurveInterval
      exact hord.isPreconnected
    have hderiv : ∀ r ∈ Jy, HasDerivAt (fun u ↦ H (TauCeti.flowOf R u y)) 0 r := by
      intro r hr
      have hd := TauCeti.hasDerivAt_comp_flowOf hR1 hr
        ((hH.mdifferentiable (by simp)).mdifferentiableAt)
      rwa [hR] at hd
    have h0 : (0 : ℝ) ∈ Jy := TauCeti.mem_flowDomain_zero hR1 y
    have hconst := hJy_open.is_const_of_deriv_eq_zero hJy_conn
      (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hderiv r hr).deriv) hs h0
    rwa [TauCeti.flowOf_zero] at hconst
  have hdH_zero_reeb : ∀ s : ℝ, (s, p) ∈ TauCeti.flowDomain R →
      mvfderiv I H (TauCeti.flowOf R s p) = 0 := by
    intro s hs
    let q := TauCeti.flowOf R s p
    have hneg_dom : (-s, q) ∈ TauCeti.flowDomain R := TauCeti.neg_mem_flowDomain_flowOf hR1 hs
    have hopen_q : {y : M | (-s, y) ∈ TauCeti.flowDomain R} ∈ 𝓝 q :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        ((TauCeti.isOpen_flowDomain hR1).mem_nhds hneg_dom)
    have hev_H : (H ∘ TauCeti.flowOf R (-s)) =ᶠ[𝓝 q] H := by
      filter_upwards [hopen_q] with y hy
      exact hH_const_reeb y (-s) hy
    have hflow_md : MDifferentiableAt I I (TauCeti.flowOf R (-s)) q :=
      (TauCeti.contMDiffAt_flowOf_comp le_rfl hR1 contMDiffAt_const contMDiffAt_id
        hneg_dom).mdifferentiableAt one_ne_zero
    have hcomp : mvfderiv I (H ∘ TauCeti.flowOf R (-s)) q =
        (mvfderiv I H (TauCeti.flowOf R (-s) q)).comp (mfderiv I I (TauCeti.flowOf R (-s)) q) :=
      mvfderiv_comp q ((hH.mdifferentiable (by simp)).mdifferentiableAt) hflow_md
    have hret : TauCeti.flowOf R (-s) q = p := TauCeti.flowOf_neg_flowOf hR1 hs
    have hzero : ∀ (r : M) (hr : r = p) (w : TangentSpace I r), mvfderiv I H r w = 0 := by
      rintro _ rfl w; rw [hp]; rfl
    ext v
    have hv := DFunLike.congr_fun hcomp v
    rw [hev_H.mvfderiv_eq, ContinuousLinearMap.comp_apply, hzero _ hret] at hv
    exact hv
  have hX_eq_smul_R : ∀ s : ℝ, (s, p) ∈ TauCeti.flowDomain R →
      X (TauCeti.flowOf R s p) = H p • R (TauCeti.flowOf R s p) := by
    intro s hs
    let q := TauCeti.flowOf R s p
    refine (hα.isInvertible_contactFlat q).injective ?_
    rw [hα.contactFlat_contactHamiltonianVectorField, hH_const_reeb p s hs,
      hR q, hdH_zero_reeb s hs, map_smul,
      hα.contactFlat_apply_eq_iff.2 ⟨hα.apply_reebVectorField q,
        hα.mextDeriv_reebVectorField_left q⟩]
    simp
  by_cases hHp : H p = 0
  · have hXp0 : X p = 0 := by
      have h0 := hX_eq_smul_R 0 (TauCeti.mem_flowDomain_zero hR1 p)
      rw [TauCeti.flowOf_zero, hHp, zero_smul] at h0
      exact h0
    have hfix : φ p = p := by
      simpa [φ, TauCeti.globalFlowDiffeomorph_apply] using
        (TauCeti.forall_globalFlow_eq_self_iff hX1 hc p).mpr hXp0 t
    rw [hfix]
    exact OnSameReebOrbit.refl hα p
  · let c := H p
    have hc_ne : c ≠ 0 := hHp
    let J := maximalIntegralCurveInterval R p
    let η : ℝ → M := fun u ↦ TauCeti.flowOf R (u * c) p
    let I_X : Set ℝ := (fun u : ℝ ↦ u * c) ⁻¹' J
    have hIX_open : IsOpen I_X :=
      isOpen_maximalIntegralCurveInterval.preimage (continuous_id.mul continuous_const)
    have h0_IX : (0 : ℝ) ∈ I_X := by
      simpa [I_X, J, TauCeti.mem_flowDomain] using TauCeti.mem_flowDomain_zero hR1 p
    have hη_curve : IsMIntegralCurveOn η X I_X := by
      have hmul := (TauCeti.isMIntegralCurveOn_flowOf hR1 p).comp_mul c
      intro u hu
      have hu_dom : (u * c, p) ∈ TauCeti.flowDomain R := TauCeti.mem_flowDomain.mpr hu
      have h1 := hmul u hu_dom
      have hset : {t : ℝ | t * c ∈ {t : ℝ | (t, p) ∈ TauCeti.flowDomain α.reebVectorField}} =
          I_X := by
        ext r
        exact TauCeti.mem_flowDomain
      rw [hset] at h1
      change HasMFDerivWithinAt 𝓘(ℝ, ℝ) I η I_X u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (TauCeti.flowOf R (u * c) p)))
      rw [hX_eq_smul_R (u * c) hu_dom]
      exact h1
    have hη_eq : ∀ u ∈ I_X, η u = TauCeti.globalFlow X hX1 hc u p := by
      intro u hu
      have hIX_ord : I_X.OrdConnected := by
        refine ⟨fun u₁ hu₁ u₂ hu₂ w hw ↦ ?_⟩
        rcases le_or_gt 0 c with hc0 | hc0
        · exact ordConnected_maximalIntegralCurveInterval.out hu₁ hu₂
            ⟨mul_le_mul_of_nonneg_right hw.1 hc0, mul_le_mul_of_nonneg_right hw.2 hc0⟩
        · exact ordConnected_maximalIntegralCurveInterval.out hu₂ hu₁
            ⟨mul_le_mul_of_nonpos_right hw.2 hc0.le, mul_le_mul_of_nonpos_right hw.1 hc0.le⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIX_open 0 h0_IX
      obtain ⟨δ, hδ, hball_u⟩ := Metric.isOpen_iff.mp hIX_open u hu
      let a := min (-ε / 2) (u - δ / 2)
      let b := max (ε / 2) (u + δ / 2)
      have ha_mem : a ∈ I_X := by
        dsimp only [a]
        rcases min_cases (-ε / 2) (u - δ / 2) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; exact hball (by simp [Metric.mem_ball, abs_of_pos hε]; linarith)
        · rw [heq]; exact hball_u (by simp [Metric.mem_ball, abs_of_pos hδ]; linarith)
      have hb_mem : b ∈ I_X := by
        dsimp only [b]
        rcases max_cases (ε / 2) (u + δ / 2) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; exact hball (by simp [Metric.mem_ball, abs_of_pos hε]; linarith)
        · rw [heq]; exact hball_u (by simp [Metric.mem_ball, abs_of_pos hδ]; linarith)
      have hsub_ab : Ioo a b ⊆ I_X := fun w hw ↦ hIX_ord.out ha_mem hb_mem ⟨hw.1.le, hw.2.le⟩
      have h0_ab : (0 : ℝ) ∈ Ioo a b :=
        ⟨(min_le_left _ _).trans_lt (by linarith), (by linarith : (0 : ℝ) < ε / 2).trans_le
          (le_max_left _ _)⟩
      have hu_ab : u ∈ Ioo a b :=
        ⟨(min_le_right _ _).trans_lt (by linarith), (by linarith : u < u + δ / 2).trans_le
          (le_max_right _ _)⟩
      rw [← TauCeti.flowOf_eq_globalFlow hX1 hc, TauCeti.flowOf_apply]
      exact ((hη_curve.mono hsub_ab).eqOn_maximalIntegralCurve (x := p) hX1 h0_ab
        (by simp [η]) hu_ab).symm
    have hJ_univ : J = univ := by
      refine maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow ?_ ?_
      · intro hbdd
        let b := sSup J
        have h0J : (0 : ℝ) ∈ J := TauCeti.mem_flowDomain.mp (TauCeti.mem_flowDomain_zero hR1 p)
        have hJ_ne : J.Nonempty := ⟨0, h0J⟩
        have hLUB : IsLUB J b := isLUB_csSup hJ_ne hbdd
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
          isOpen_maximalIntegralCurveInterval 0 h0J
        have hb_pos : 0 < b := lt_of_lt_of_le (by linarith : (0 : ℝ) < ε / 2)
          (hLUB.1 (hball (by simp [Metric.mem_ball, abs_of_pos hε]; linarith)))
        have hIoo_sub : Ioo 0 b ⊆ J := fun s hs ↦ by
          obtain ⟨r, hrJ, hsr⟩ := hLUB.exists_between hs.2
          exact ordConnected_maximalIntegralCurveInterval.out h0J hrJ ⟨hs.1.le, hsr.1.le⟩
        have hlim : Tendsto (maximalIntegralCurve R p) (𝓝[<] b)
            (𝓝 (TauCeti.globalFlow X hX1 hc (b / c) p)) := by
          have hev : ∀ᶠ s in 𝓝[<] b,
              maximalIntegralCurve R p s = TauCeti.globalFlow X hX1 hc (s / c) p := by
            filter_upwards [Ioo_mem_nhdsLT hb_pos] with s hs
            have hsJ : s ∈ J := hIoo_sub hs
            have hsc_IX : s / c ∈ I_X := by
              change s / c * c ∈ J
              rwa [div_mul_cancel₀ s hc_ne]
            have hη := hη_eq (s / c) hsc_IX
            simpa [η, TauCeti.flowOf_apply, div_mul_cancel₀ s hc_ne] using hη
          have hcont_g : ContinuousAt (fun s : ℝ ↦ TauCeti.globalFlow X hX1 hc (s / c) p) b :=
            ((TauCeti.globalFlow X hX1 hc).continuous
              (continuous_id.div_const c) continuous_const).continuousAt
          exact (hcont_g.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
        exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hR1 hLUB _ hlim.mapClusterPt
      · intro hbdd
        let a := sInf J
        have h0J : (0 : ℝ) ∈ J := TauCeti.mem_flowDomain.mp (TauCeti.mem_flowDomain_zero hR1 p)
        have hJ_ne : J.Nonempty := ⟨0, h0J⟩
        have hGLB : IsGLB J a := isGLB_csInf hJ_ne hbdd
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
          isOpen_maximalIntegralCurveInterval 0 h0J
        have ha_neg : a < 0 := lt_of_le_of_lt
          (hGLB.1 (hball (by simp [Metric.mem_ball, abs_of_pos hε]; linarith)))
          (by linarith : -ε / 2 < 0)
        have hIoo_sub : Ioo a 0 ⊆ J := fun s hs ↦ by
          obtain ⟨r, hrJ, hrs⟩ := hGLB.exists_between hs.1
          exact ordConnected_maximalIntegralCurveInterval.out hrJ h0J ⟨hrs.2.le, hs.2.le⟩
        have hlim : Tendsto (maximalIntegralCurve R p) (𝓝[>] a)
            (𝓝 (TauCeti.globalFlow X hX1 hc (a / c) p)) := by
          have hev : ∀ᶠ s in 𝓝[>] a,
              maximalIntegralCurve R p s = TauCeti.globalFlow X hX1 hc (s / c) p := by
            filter_upwards [Ioo_mem_nhdsGT ha_neg] with s hs
            have hsJ : s ∈ J := hIoo_sub hs
            have hsc_IX : s / c ∈ I_X := by
              change s / c * c ∈ J
              rwa [div_mul_cancel₀ s hc_ne]
            have hη := hη_eq (s / c) hsc_IX
            simpa [η, TauCeti.flowOf_apply, div_mul_cancel₀ s hc_ne] using hη
          have hcont_g : ContinuousAt (fun s : ℝ ↦ TauCeti.globalFlow X hX1 hc (s / c) p) a :=
            ((TauCeti.globalFlow X hX1 hc).continuous
              (continuous_id.div_const c) continuous_const).continuousAt
          exact (hcont_g.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
        exact not_mapClusterPt_nhdsGT_maximalIntegralCurve hR1 hGLB _ hlim.mapClusterPt
    have ht_IX : t ∈ I_X := by simp [I_X, hJ_univ]
    have hct : t * c ∈ maximalIntegralCurveInterval R p := by
      change t * c ∈ J
      rw [hJ_univ]
      trivial
    refine ⟨t * c, TauCeti.mem_flowDomain.mpr hct, ?_⟩
    simpa [φ, TauCeti.globalFlowDiffeomorph_apply, η] using hη_eq t ht_IX

end AutonomousHamiltonian

end Papers.arxiv_2210_11002
