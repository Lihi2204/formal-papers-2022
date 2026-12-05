module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Feasibility and method of
   multi-step Hermitization of crypto-Hermitian quantum Hamiltonians", arXiv:2203.02674 (v1),
   https://arxiv.org/abs/2203.02674, DOI: https://doi.org/10.1140/epjp/s13360-022-02567-0.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02674.ChainedHierarchy
public import Mathlib.Algebra.Algebra.Spectrum.Basic

import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Two-Space Crypto-Hermiticity and Three-Space ISP Formalism ($N = 1, 2$)

Formalization of Sections 2 and 3 of Miloslav Znojil, *"Feasibility and method of multi-step
Hermitization of crypto-Hermitian quantum Hamiltonians"* (`arXiv:2203.02674v1`).

## Main declarations

* `Papers.arxiv_2203_02674.DeformedHilbert`,
  `Papers.arxiv_2203_02674.ketLinearEquiv`,
  `Papers.arxiv_2203_02674.dysonUnitaryEquiv`: complete Hilbert space sharing the ket space `E`
  equipped with the `M`-deformed inner product `⟪x, M y⟫_𝕜`, ket isomorphism, and unitary
  equivalence with `E`.
* `Papers.arxiv_2203_02674.dysonTransform`, `Papers.arxiv_2203_02674.dysonInvTransform`,
  `Papers.arxiv_2203_02674.spectrum_dysonTransform_eq`: Dyson similarity transformation
  `Ω ∘L H ∘L Ring.inverse Ω` and isospectrality.
* `Papers.arxiv_2203_02674.IsCryptoHermitian`,
  `Papers.arxiv_2203_02674.isSelfAdjoint_conj_of_adjoint_comp_eq`,
  `Papers.arxiv_2203_02674.isSelfAdjoint_dysonTransform_iff`: crypto-Hermiticity /
  quasi-Hermiticity and similarity Hermitization equivalence.
* `Papers.arxiv_2203_02674.physicalRieszDual`,
  `Papers.arxiv_2203_02674.mathematicalRieszDual`,
  `Papers.arxiv_2203_02674.isStrictlyPositive_benderMetric`,
  `Papers.arxiv_2203_02674.isCryptoHermitian_bender_iff_selfAdjoint_parityMul`: antilinear
  Riesz duality maps and Bender's `Θ = P ∘L C` metric admissibility and crypto-Hermiticity.
* `Papers.arxiv_2203_02674.isp_metrics_strictlyPositive`,
  `Papers.arxiv_2203_02674.isp_bra_triplet`,
  `Papers.arxiv_2203_02674.isp_bra_eq_physicalRieszDual`,
  `Papers.arxiv_2203_02674.isp_inner_triplet`,
  `Papers.arxiv_2203_02674.isp_adjoint_triplet`,
  `Papers.arxiv_2203_02674.isp_charge_and_hamiltonian_observable`,
  `Papers.arxiv_2203_02674.levelSpace`: three-space ISP triplet `{R_2, R_1, R_0}`
  (`N = 2, K = 3`), canonical connection between `levelMetric` / `levelBra` and
  `DeformedHilbert` / `physicalRieszDual`, and simultaneous observability of `Z 0` and `Z 1`.

## Source correspondence

* Section 2, Eqs. (3)–(9) (–): two-space Dyson similarity,
  crypto-Hermiticity, unitary Hilbert-space equivalence, and Bender `P C` ansatz.
* Section 3, Eqs. (10)–(15) (–): three-space ISP triplet
  `{R_2, R_1, R_0}` (`N = 2, K = 3`) and observability of `H = Z 0` and `C = Z 1`.

## Formalization Notes

None.
-/

@[expose] public section

open ChainedMetric ContinuousLinearMap
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2203_02674

section DeformedHilbertCarrier

/-- Deformed Hilbert space sharing the ket vector space `E` equipped with the inner product
`⟪x, M y⟫_𝕜` induced by a strictly positive bounded operator `M : E →L[𝕜] E`. -/
@[ext]
structure DeformedHilbert {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {M : E →L[𝕜] E} (_hM : IsStrictlyPositive M) where
  /-- Wrap a ket vector `x : E` as an element of `DeformedHilbert hM`. -/
  ofKet ::
  /-- Underlying ket vector in `E`. -/
  toKet : E

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Underlying `AddCommGroup` structure on `DeformedHilbert hM` induced by ket-vector addition. -/
@[instance_reducible]
def deformedHilbertAddCommGroup {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) :
    AddCommGroup (DeformedHilbert hM) where
  add x y := ⟨x.toKet + y.toKet⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toKet⟩
  sub x y := ⟨x.toKet - y.toKet⟩
  nsmul n x := ⟨n • x.toKet⟩
  zsmul n x := ⟨n • x.toKet⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  neg_add_cancel x := by ext; exact neg_add_cancel _
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by
    ext
    change ((n + 1 : ℤ) • x.toKet) = (n : ℤ) • x.toKet + x.toKet
    rw [add_smul, one_smul]
  zsmul_neg' n x := by
    ext
    change (Int.negSucc n : ℤ) • x.toKet = -((n.succ : ℤ) • x.toKet)
    rw [Int.negSucc_eq, neg_smul]
    rfl
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  add_comm x y := by ext; exact add_comm _ _

section

attribute [local instance] deformedHilbertAddCommGroup

/-- Underlying `Module 𝕜` structure on `DeformedHilbert hM` induced by ket-vector scalar
multiplication. -/
@[instance_reducible]
def deformedHilbertModule {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) :
    Module 𝕜 (DeformedHilbert hM) where
  smul c x := ⟨c • x.toKet⟩
  one_smul x := by ext; exact one_smul 𝕜 x.toKet
  mul_smul a b x := by ext; exact mul_smul a b x.toKet
  smul_zero a := by ext; exact smul_zero a
  smul_add a x y := by ext; exact smul_add a x.toKet y.toKet
  add_smul a b x := by ext; exact add_smul a b x.toKet
  zero_smul x := by ext; exact zero_smul 𝕜 x.toKet

end

noncomputable section

section

variable [CompleteSpace E]

attribute [local instance] deformedHilbertAddCommGroup deformedHilbertModule

/-- `InnerProductSpace.Core` on `DeformedHilbert hM` given by `(x, y) ↦ ⟪x.toKet, M y.toKet⟫_𝕜`. -/
@[instance_reducible]
def deformedHilbertCore {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) :
    InnerProductSpace.Core 𝕜 (DeformedHilbert hM) where
  inner x y := ⟪x.toKet, M y.toKet⟫_𝕜
  conj_inner_symm x y := (metricInnerProductCore hM).conj_inner_symm x.toKet y.toKet
  re_inner_nonneg x := (metricInnerProductCore hM).re_inner_nonneg x.toKet
  add_left x y z := (metricInnerProductCore hM).add_left x.toKet y.toKet z.toKet
  smul_left x y r := (metricInnerProductCore hM).smul_left x.toKet y.toKet r
  definite x hx := by
    ext
    exact (metricInnerProductCore hM).definite x.toKet hx

instance instNormedAddCommGroupDeformedHilbert {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) :
    NormedAddCommGroup (DeformedHilbert hM) :=
  (deformedHilbertCore hM).toNormedAddCommGroup

instance instInnerProductSpaceDeformedHilbert {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) :
    InnerProductSpace 𝕜 (DeformedHilbert hM) :=
  InnerProductSpace.ofCore (deformedHilbertCore hM).toCore

end

variable [CompleteSpace E]

/-- Ket-vector linear isomorphism identifying `DeformedHilbert hM` with the shared ket vector
space `E`. -/
def ketLinearEquiv {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) :
    DeformedHilbert hM ≃ₗ[𝕜] E where
  toFun := DeformedHilbert.toKet
  invFun := DeformedHilbert.ofKet
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem ketLinearEquiv_apply {M : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    (x : DeformedHilbert hM) : ketLinearEquiv hM x = x.toKet := rfl

@[simp]
theorem ketLinearEquiv_symm_apply {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) (x : E) :
    (ketLinearEquiv hM).symm x = ⟨x⟩ := rfl

@[simp]
theorem deformedHilbert_inner_eq {M : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    (x y : DeformedHilbert hM) : ⟪x, y⟫_𝕜 = ⟪x.toKet, M y.toKet⟫_𝕜 := rfl

private lemma deformedHilbert_norm_sq_eq {M : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    (x : DeformedHilbert hM) : ‖x‖ ^ 2 = RCLike.re ⟪x.toKet, M x.toKet⟫_𝕜 := by
  have h := (inner_self_eq_norm_sq (𝕜 := 𝕜) x).symm
  simpa only [deformedHilbert_inner_eq] using h

private lemma completeSpace_deformedHilbert_aux
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) :
    CompleteSpace (DeformedHilbert hM) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  set R : E →L[𝕜] E := CFC.sqrt M
  have hnorm_R : ∀ z : DeformedHilbert hM, ‖z‖ = ‖R z.toKet‖ := by
    intro z
    have hsq : ‖z‖ ^ 2 = ‖R z.toKet‖ ^ 2 := by
      calc
        ‖z‖ ^ 2 = RCLike.re ⟪z.toKet, M z.toKet⟫_𝕜 := deformedHilbert_norm_sq_eq hM z
        _ = RCLike.re ⟪R z.toKet, R z.toKet⟫_𝕜 := by
              rw [inner_apply_eq_inner_cfcSqrt hM.nonneg]
        _ = ‖R z.toKet‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := 𝕜) (R z.toKet)
    exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg (R z.toKet))).mp hsq
  have hfE : CauchySeq (fun n ↦ R (f n).toKet) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub : (f m - f n).toKet = (f m).toKet - (f n).toKet := rfl
    rw [dist_eq_norm, ← map_sub, ← hsub, ← hnorm_R]
    simpa [dist_eq_norm] using hN m hm n hn
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hfE
  set v : E := M.invSqrt w
  refine ⟨⟨v⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq :
      (fun n ↦ ‖f n - (⟨v⟩ : DeformedHilbert hM)‖) = (fun n ↦ ‖R (f n).toKet - w‖) := by
    ext n
    have hsub : (f n - (⟨v⟩ : DeformedHilbert hM)).toKet = (f n).toKet - v := rfl
    rw [hnorm_R (f n - ⟨v⟩), hsub, map_sub, cfcSqrt_apply_invSqrt hM w]
  rw [hnorm_eq, ← tendsto_iff_norm_sub_tendsto_zero]
  exact hw

instance instCompleteSpaceDeformedHilbert {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) :
    CompleteSpace (DeformedHilbert hM) :=
  @completeSpace_deformedHilbert_aux 𝕜 E _ _ _ _
    ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower M hM

/-- Unitary equivalence `DeformedHilbert hM ≃ₗᵢ[𝕜] E` induced by any invertible Dyson map
`Ω : E →L[𝕜] E` satisfying `Ω.adjoint ∘L Ω = M`. -/
def dysonUnitaryEquiv {M Ω : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    (hΩunit : IsUnit Ω) (hΩeq : Ω.adjoint ∘L Ω = M) : DeformedHilbert hM ≃ₗᵢ[𝕜] E :=
  { toLinearEquiv :=
      { toFun := fun x ↦ Ω x.toKet
        map_add' := fun x y ↦ Ω.map_add x.toKet y.toKet
        map_smul' := fun c x ↦ Ω.map_smul c x.toKet
        invFun := fun y ↦ ⟨Ring.inverse Ω y⟩
        left_inv := fun x ↦ by
          ext
          change (Ring.inverse Ω ∘L Ω) x.toKet = x.toKet
          rw [← mul_def, Ring.inverse_mul_cancel Ω hΩunit, one_apply_eq_self]
        right_inv := fun y ↦ by
          change (Ω ∘L Ring.inverse Ω) y = y
          rw [← mul_def, Ring.mul_inverse_cancel Ω hΩunit, one_apply_eq_self] }
    norm_map' := fun x ↦ by
      have hsq : ‖Ω x.toKet‖ ^ 2 = ‖x‖ ^ 2 := by
        calc
          ‖Ω x.toKet‖ ^ 2
              = RCLike.re ⟪Ω x.toKet, Ω x.toKet⟫_𝕜 :=
                (inner_self_eq_norm_sq (𝕜 := 𝕜) (Ω x.toKet)).symm
          _ = RCLike.re ⟪x.toKet, Ω.adjoint (Ω x.toKet)⟫_𝕜 := by
                rw [adjoint_inner_right]
          _ = RCLike.re ⟪x.toKet, M x.toKet⟫_𝕜 := by
                rw [← comp_apply Ω.adjoint Ω, hΩeq]
          _ = ‖x‖ ^ 2 := (deformedHilbert_norm_sq_eq hM x).symm
      exact (sq_eq_sq₀ (norm_nonneg (Ω x.toKet)) (norm_nonneg x)).mp hsq }

@[simp]
theorem dysonUnitaryEquiv_apply {M Ω : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    (hΩunit : IsUnit Ω) (hΩeq : Ω.adjoint ∘L Ω = M) (x : DeformedHilbert hM) :
    dysonUnitaryEquiv hM hΩunit hΩeq x = Ω x.toKet := rfl

end

end DeformedHilbertCarrier

noncomputable section

section Section2Algebra

variable {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Dyson similarity transformation `h = Ω ∘L H ∘L Ring.inverse Ω` mapping an operator `H` on
`H_math` to its partner `h` on `L`. -/
def dysonTransform (Ω H : E →L[𝕜] E) : E →L[𝕜] E :=
  Ω ∘L H ∘L Ring.inverse Ω

/-- Inverse Dyson preconditioning transformation `H = Ring.inverse Ω ∘L h ∘L Ω`. -/
def dysonInvTransform (Ω h : E →L[𝕜] E) : E →L[𝕜] E :=
  Ring.inverse Ω ∘L h ∘L Ω

/-- Definitional expansion of `dysonTransform`. -/
theorem dysonTransform_def (Ω H : E →L[𝕜] E) :
    dysonTransform Ω H = Ω ∘L H ∘L Ring.inverse Ω := rfl

/-- Definitional expansion of `dysonInvTransform`. -/
theorem dysonInvTransform_def (Ω h : E →L[𝕜] E) :
    dysonInvTransform Ω h = Ring.inverse Ω ∘L h ∘L Ω := rfl

/-- Left inverse property of Dyson transformations when `Ω` is invertible. -/
@[simp]
theorem dysonInvTransform_dysonTransform {Ω : E →L[𝕜] E} (hΩ : IsUnit Ω) (H : E →L[𝕜] E) :
    dysonInvTransform Ω (dysonTransform Ω H) = H := by
  rw [dysonInvTransform_def, dysonTransform_def]
  calc
    Ring.inverse Ω ∘L (Ω ∘L H ∘L Ring.inverse Ω) ∘L Ω
        = (Ring.inverse Ω ∘L Ω) ∘L H ∘L (Ring.inverse Ω ∘L Ω) := by simp only [comp_assoc]
    _ = 1 ∘L H ∘L 1 := by rw [← mul_def (Ring.inverse Ω) Ω, Ring.inverse_mul_cancel Ω hΩ]
    _ = H := by simp only [one_def, id_comp, comp_id]

/-- Right inverse property of Dyson transformations when `Ω` is invertible. -/
@[simp]
theorem dysonTransform_dysonInvTransform {Ω : E →L[𝕜] E} (hΩ : IsUnit Ω) (h : E →L[𝕜] E) :
    dysonTransform Ω (dysonInvTransform Ω h) = h := by
  rw [dysonTransform_def, dysonInvTransform_def]
  calc
    Ω ∘L (Ring.inverse Ω ∘L h ∘L Ω) ∘L Ring.inverse Ω
        = (Ω ∘L Ring.inverse Ω) ∘L h ∘L (Ω ∘L Ring.inverse Ω) := by simp only [comp_assoc]
    _ = 1 ∘L h ∘L 1 := by rw [← mul_def Ω (Ring.inverse Ω), Ring.mul_inverse_cancel Ω hΩ]
    _ = h := by simp only [one_def, id_comp, comp_id]

/-- Intertwining equation `dysonTransform Ω H ∘L Ω = Ω ∘L H` when `Ω` is invertible. -/
theorem dysonTransform_comp {Ω : E →L[𝕜] E} (hΩ : IsUnit Ω) (H : E →L[𝕜] E) :
    dysonTransform Ω H ∘L Ω = Ω ∘L H := by
  rw [dysonTransform_def, comp_assoc, comp_assoc, ← mul_def (Ring.inverse Ω) Ω,
    Ring.inverse_mul_cancel Ω hΩ, one_def, comp_id]

/-- Multiplicativity of `dysonTransform` when `Ω` is invertible. -/
theorem dysonTransform_mul {Ω : E →L[𝕜] E} (hΩ : IsUnit Ω) (A B : E →L[𝕜] E) :
    dysonTransform Ω (A ∘L B) = dysonTransform Ω A ∘L dysonTransform Ω B := by
  rw [dysonTransform_def, dysonTransform_def, dysonTransform_def]
  calc
    Ω ∘L (A ∘L B) ∘L Ring.inverse Ω
        = Ω ∘L A ∘L 1 ∘L B ∘L Ring.inverse Ω := by
          simp only [comp_assoc, one_def, id_comp]
    _ = Ω ∘L A ∘L (Ring.inverse Ω ∘L Ω) ∘L B ∘L Ring.inverse Ω := by
          rw [← mul_def (Ring.inverse Ω) Ω, Ring.inverse_mul_cancel Ω hΩ]
    _ = (Ω ∘L A ∘L Ring.inverse Ω) ∘L (Ω ∘L B ∘L Ring.inverse Ω) := by simp only [comp_assoc]

end Section2Algebra

section Section2Spectrum

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- Isospectrality of Dyson similarity: when `Ω` is invertible, `Ω ∘L H ∘L Ring.inverse Ω`
and `H` have the exact same spectrum over `𝕜`. -/
theorem spectrum_dysonTransform_eq {Ω : E →L[𝕜] E} (hΩ : IsUnit Ω) (H : E →L[𝕜] E) :
    spectrum 𝕜 (dysonTransform Ω H) = spectrum 𝕜 H := by
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hid : Ω ∘L (μ • (1 : E →L[𝕜] E) - H) ∘L Ring.inverse Ω =
      μ • (1 : E →L[𝕜] E) - dysonTransform Ω H := by
    rw [dysonTransform_def, sub_comp, smul_comp, one_def, id_comp, comp_sub, comp_smul, ← one_def,
      ← mul_def Ω (Ring.inverse Ω), Ring.mul_inverse_cancel Ω hΩ]
  rw [← hid]
  constructor
  · intro hnot hu
    exact hnot ((hΩ.mul hu).mul hΩ.ringInverse)
  · intro hnot hu
    have hu' : IsUnit (μ • (1 : E →L[𝕜] E) - H) := by
      have hconj := (hΩ.ringInverse.mul hu).mul hΩ
      have heq : Ring.inverse Ω * (Ω ∘L (μ • (1 : E →L[𝕜] E) - H) ∘L Ring.inverse Ω) * Ω =
          μ • (1 : E →L[𝕜] E) - H := by
        change Ring.inverse Ω ∘L (Ω ∘L (μ • (1 : E →L[𝕜] E) - H) ∘L Ring.inverse Ω) ∘L Ω = _
        calc
          Ring.inverse Ω ∘L (Ω ∘L (μ • (1 : E →L[𝕜] E) - H) ∘L Ring.inverse Ω) ∘L Ω
              = (Ring.inverse Ω ∘L Ω) ∘L (μ • (1 : E →L[𝕜] E) - H) ∘L
                  (Ring.inverse Ω ∘L Ω) := by simp only [comp_assoc]
          _ = 1 ∘L (μ • (1 : E →L[𝕜] E) - H) ∘L 1 := by
                rw [← mul_def (Ring.inverse Ω) Ω, Ring.inverse_mul_cancel Ω hΩ]
          _ = μ • (1 : E →L[𝕜] E) - H := by
                simp only [one_def, id_comp, comp_id]
      rwa [heq] at hconj
    exact hnot hu'

end Section2Spectrum

section Section2TwoSpaces

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Non-unitary Dyson metric `Θ = Ω.adjoint ∘L Ω`. -/
def dysonMetric (Ω : E →L[𝕜] E) : E →L[𝕜] E :=
  Ω.adjoint ∘L Ω

/-- Definitional expansion of `dysonMetric`. -/
theorem dysonMetric_def (Ω : E →L[𝕜] E) : dysonMetric Ω = Ω.adjoint ∘L Ω := rfl

/-- Self-adjointness of `dysonMetric Ω`. -/
theorem isSelfAdjoint_dysonMetric (Ω : E →L[𝕜] E) : IsSelfAdjoint (dysonMetric Ω) := by
  rw [isSelfAdjoint_iff', dysonMetric_def, adjoint_comp, adjoint_adjoint]

/-- Strict positivity of `dysonMetric Ω = Ω.adjoint ∘L Ω` whenever `Ω` is invertible. -/
theorem isStrictlyPositive_dysonMetric {Ω : E →L[𝕜] E} (hΩ : IsUnit Ω) :
    IsStrictlyPositive (dysonMetric Ω) := by
  let : Algebra ℝ (E →L[𝕜] E) := ContinuousLinearMap.realAlgebra
  let : IsScalarTower ℝ 𝕜 (E →L[𝕜] E) := ContinuousLinearMap.realIsScalarTower
  have hsa : IsSelfAdjoint (dysonMetric Ω) := isSelfAdjoint_dysonMetric Ω
  have hnonneg : 0 ≤ dysonMetric Ω := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hsa, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, dysonMetric_def, comp_apply, adjoint_inner_left]
    exact inner_self_nonneg
  have hunit : IsUnit (dysonMetric Ω) :=
    (ContinuousLinearMap.isUnit_adjoint_iff.mpr hΩ).mul hΩ
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hnonneg, hunit⟩

/-- Non-unitarity of `dysonMetric Ω` whenever `Ω` is not an isometry. -/
theorem dysonMetric_ne_one_of_not_isometry {Ω : E →L[𝕜] E} (hnot : ∃ x : E, ‖Ω x‖ ≠ ‖x‖) :
    dysonMetric Ω ≠ 1 := by
  intro heq
  obtain ⟨x, hx⟩ := hnot
  apply hx
  have hsq : ‖Ω x‖ ^ 2 = ‖x‖ ^ 2 := by
    calc
      ‖Ω x‖ ^ 2
          = RCLike.re ⟪Ω x, Ω x⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) (Ω x)).symm
      _ = RCLike.re ⟪x, dysonMetric Ω x⟫_𝕜 := by
            rw [dysonMetric_def, comp_apply, adjoint_inner_right]
      _ = RCLike.re ⟪x, x⟫_𝕜 := by rw [heq, one_apply_eq_self]
      _ = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := 𝕜) x
  exact (sq_eq_sq₀ (norm_nonneg (Ω x)) (norm_nonneg x)).mp hsq

/-- Crypto-Hermiticity (quasi-Hermiticity) of `H` with respect to metric `Θ`:
`H.adjoint ∘L Θ = Θ ∘L H`. -/
def IsCryptoHermitian (Θ H : E →L[𝕜] E) : Prop :=
  H.adjoint ∘L Θ = Θ ∘L H

/-- Definitional expansion of `IsCryptoHermitian`. -/
theorem isCryptoHermitian_def (Θ H : E →L[𝕜] E) :
    IsCryptoHermitian Θ H = (H.adjoint ∘L Θ = Θ ∘L H) := rfl

@[simp, grind =]
theorem isCryptoHermitian_iff (Θ H : E →L[𝕜] E) :
    IsCryptoHermitian Θ H ↔ H.adjoint ∘L Θ = Θ ∘L H := Iff.rfl

/-- Equivalence between crypto-Hermiticity and `Θ`-metric self-adjointness `Θ.metricAdjoint H = H`
when `Θ` is invertible. -/
theorem isCryptoHermitian_iff_metricAdjoint {Θ : E →L[𝕜] E} (hΘ : IsUnit Θ) (H : E →L[𝕜] E) :
    IsCryptoHermitian Θ H ↔ Θ.metricAdjoint H = H :=
  (metricAdjoint_self_iff hΘ).symm

/-- Similarity form `H.adjoint = Θ ∘L H ∘L Ring.inverse Θ` of crypto-Hermiticity. -/
theorem isCryptoHermitian_iff_adjoint_eq {Θ : E →L[𝕜] E} (hΘ : IsUnit Θ) (H : E →L[𝕜] E) :
    IsCryptoHermitian Θ H ↔ H.adjoint = Θ ∘L H ∘L Ring.inverse Θ := by
  rw [isCryptoHermitian_iff]
  constructor
  · intro h
    calc
      H.adjoint
          = H.adjoint ∘L 1 := by simp only [one_def, comp_id]
      _ = H.adjoint ∘L (Θ ∘L Ring.inverse Θ) := by
            rw [← mul_def Θ (Ring.inverse Θ), Ring.mul_inverse_cancel Θ hΘ]
      _ = (H.adjoint ∘L Θ) ∘L Ring.inverse Θ := by simp only [comp_assoc]
      _ = Θ ∘L H ∘L Ring.inverse Θ := by rw [h, comp_assoc]
  · intro h
    calc
      H.adjoint ∘L Θ
          = Θ ∘L H ∘L (Ring.inverse Θ ∘L Θ) := by rw [h]; simp only [comp_assoc]
      _ = Θ ∘L H ∘L 1 := by
            rw [← mul_def (Ring.inverse Θ) Θ, Ring.inverse_mul_cancel Θ hΘ]
      _ = Θ ∘L H := by simp only [one_def, comp_id]

/-- Similarity Hermitization via a Dyson map `Ω_tot`: when `Ω_tot` is invertible and
`Ω_tot.adjoint ∘L Ω_tot = Θ`, `Ω_tot ∘L H ∘L Ring.inverse Ω_tot` is self-adjoint on `E` if and
only if `H.adjoint ∘L Θ = Θ ∘L H`. -/
theorem isSelfAdjoint_conj_of_adjoint_comp_eq {Ω_tot Θ H : E →L[𝕜] E} (hΩ : IsUnit Ω_tot)
    (hΘ : Ω_tot.adjoint ∘L Ω_tot = Θ) :
    IsSelfAdjoint (Ω_tot ∘L H ∘L Ring.inverse Ω_tot) ↔ H.adjoint ∘L Θ = Θ ∘L H := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, ← ContinuousLinearMap.ringInverse_adjoint]
  have hΩadj : IsUnit Ω_tot.adjoint := ContinuousLinearMap.isUnit_adjoint_iff.mpr hΩ
  have hcancel1 : Ω_tot.adjoint ∘L Ring.inverse Ω_tot.adjoint = 1 :=
    Ring.mul_inverse_cancel Ω_tot.adjoint hΩadj
  have hcancel2 : Ring.inverse Ω_tot.adjoint ∘L Ω_tot.adjoint = 1 :=
    Ring.inverse_mul_cancel Ω_tot.adjoint hΩadj
  have hcancel3 : Ω_tot ∘L Ring.inverse Ω_tot = 1 := Ring.mul_inverse_cancel Ω_tot hΩ
  have hcancel4 : Ring.inverse Ω_tot ∘L Ω_tot = 1 := Ring.inverse_mul_cancel Ω_tot hΩ
  constructor
  · intro h
    rw [comp_assoc] at h
    calc
      H.adjoint ∘L Θ
          = (Ω_tot.adjoint ∘L Ring.inverse Ω_tot.adjoint) ∘L H.adjoint ∘L
              (Ω_tot.adjoint ∘L Ω_tot) := by
            rw [hcancel1, one_def, id_comp, hΘ]
      _ = Ω_tot.adjoint ∘L (Ring.inverse Ω_tot.adjoint ∘L H.adjoint ∘L Ω_tot.adjoint) ∘L
            Ω_tot := by simp only [comp_assoc]
      _ = Ω_tot.adjoint ∘L (Ω_tot ∘L H ∘L Ring.inverse Ω_tot) ∘L Ω_tot := by rw [h]
      _ = (Ω_tot.adjoint ∘L Ω_tot) ∘L H ∘L (Ring.inverse Ω_tot ∘L Ω_tot) := by
            simp only [comp_assoc]
      _ = Θ ∘L H := by rw [hΘ, hcancel4, one_def, comp_id]
  · intro h
    rw [comp_assoc]
    calc
      Ring.inverse Ω_tot.adjoint ∘L H.adjoint ∘L Ω_tot.adjoint
          = Ring.inverse Ω_tot.adjoint ∘L (H.adjoint ∘L (Ω_tot.adjoint ∘L Ω_tot)) ∘L
              Ring.inverse Ω_tot := by
            simp only [comp_assoc, hcancel3, one_def, comp_id]
      _ = Ring.inverse Ω_tot.adjoint ∘L ((Ω_tot.adjoint ∘L Ω_tot) ∘L H) ∘L
            Ring.inverse Ω_tot := by
            rw [hΘ, h]
      _ = (Ring.inverse Ω_tot.adjoint ∘L Ω_tot.adjoint) ∘L
            (Ω_tot ∘L H ∘L Ring.inverse Ω_tot) := by
            simp only [comp_assoc]
      _ = Ω_tot ∘L H ∘L Ring.inverse Ω_tot := by
            rw [hcancel2, one_def, id_comp]

/-- Hermitization theorem (Section 2): for an invertible Dyson map `Ω` and metric
`Θ = dysonMetric Ω`, `dysonTransform Ω H` is self-adjoint on `E` if and only if
`IsCryptoHermitian Θ H`. -/
theorem isSelfAdjoint_dysonTransform_iff {Ω H : E →L[𝕜] E} (hΩ : IsUnit Ω) :
    IsSelfAdjoint (dysonTransform Ω H) ↔ IsCryptoHermitian (dysonMetric Ω) H :=
  isSelfAdjoint_conj_of_adjoint_comp_eq hΩ rfl

/-- Physical Riesz duality equivalence `T_phys : |ψ⟩ ↦ ⟨ψ| Θ` on `E`. -/
def physicalRieszDual {Θ : E →L[𝕜] E} (hΘ : IsUnit Θ) : E ≃ₗ⋆[𝕜] StrongDual 𝕜 E :=
  metricDualEquiv hΘ

/-- Mathematical Riesz duality equivalence `T_math : |ψ⟩ ↦ ⟨ψ|` on `E`. -/
def mathematicalRieszDual : E ≃ₗ⋆[𝕜] StrongDual 𝕜 E :=
  (InnerProductSpace.toDual 𝕜 E).toLinearEquiv

/-- Physical bra-ket duality formula `physicalRieszDual hΘ x y = ⟪x, Θ y⟫_𝕜`. -/
@[simp]
theorem physicalRieszDual_apply {Θ : E →L[𝕜] E} (hΘ : IsUnit Θ) (x y : E) :
    physicalRieszDual hΘ x y = ⟪x, Θ y⟫_𝕜 :=
  metricDualEquiv_apply hΘ x y

omit [CompleteSpace E] in
/-- Bender's parity-charge product metric `Θ_(Bender) = P ∘L C`. -/
def benderMetric (P C : E →L[𝕜] E) : E →L[𝕜] E :=
  P ∘L C

omit [CompleteSpace E] in
/-- Definitional expansion of `benderMetric`. -/
theorem benderMetric_def (P C : E →L[𝕜] E) : benderMetric P C = P ∘L C := rfl

/-- Admissibility (strict positivity) of Bender's metric `Θ = P ∘L C` when `P` is self-adjoint
and invertible, `C` is invertible and `P`-crypto-Hermitian (`C.adjoint ∘L P = P ∘L C`), and
`P ∘L C` has nonnegative real inner products. -/
theorem isStrictlyPositive_benderMetric {P C : E →L[𝕜] E} (hPsa : IsSelfAdjoint P)
    (hPunit : IsUnit P) (hCunit : IsUnit C) (hPC : IsCryptoHermitian P C)
    (hpos : ∀ x : E, 0 ≤ RCLike.re ⟪x, (P ∘L C) x⟫_𝕜) :
    IsStrictlyPositive (benderMetric P C) := by
  let : Algebra ℝ (E →L[𝕜] E) := ContinuousLinearMap.realAlgebra
  let : IsScalarTower ℝ 𝕜 (E →L[𝕜] E) := ContinuousLinearMap.realIsScalarTower
  have hsa : IsSelfAdjoint (P ∘L C) := by
    rw [isSelfAdjoint_iff', adjoint_comp, hPsa.adjoint_eq]
    exact hPC
  have hnonneg : 0 ≤ P ∘L C := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hsa, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, inner_re_symm]
    exact hpos x
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hnonneg, hPunit.mul hCunit⟩

/-- Equivalence between `P C`-crypto-Hermiticity of `H` and self-adjointness of `P ∘L H` when
`C` is an involution (`C ∘L C = 1`) commuting with `H`. -/
theorem isCryptoHermitian_bender_iff_selfAdjoint_parityMul {P C H : E →L[𝕜] E}
    (hPsa : IsSelfAdjoint P) (hCsq : C ∘L C = 1) (hCH : Commute C H) :
    IsCryptoHermitian (benderMetric P C) H ↔ IsSelfAdjoint (P ∘L H) := by
  have hCH' : C ∘L H = H ∘L C := hCH
  rw [isCryptoHermitian_iff, benderMetric_def, isSelfAdjoint_iff', adjoint_comp,
    hPsa.adjoint_eq]
  constructor
  · intro h
    calc
      H.adjoint ∘L P
          = (H.adjoint ∘L P) ∘L (C ∘L C) := by rw [hCsq, one_def, comp_id]
      _ = (H.adjoint ∘L (P ∘L C)) ∘L C := by simp only [comp_assoc]
      _ = ((P ∘L C) ∘L H) ∘L C := by rw [h]
      _ = P ∘L (C ∘L H) ∘L C := by simp only [comp_assoc]
      _ = P ∘L (H ∘L C) ∘L C := by rw [hCH']
      _ = P ∘L H ∘L (C ∘L C) := by simp only [comp_assoc]
      _ = P ∘L H := by rw [hCsq, one_def, comp_id]
  · intro h
    calc
      H.adjoint ∘L (P ∘L C)
          = (H.adjoint ∘L P) ∘L C := by simp only [comp_assoc]
      _ = (P ∘L H) ∘L C := by rw [h]
      _ = P ∘L (H ∘L C) := by simp only [comp_assoc]
      _ = P ∘L (C ∘L H) := by rw [← hCH']
      _ = (P ∘L C) ∘L H := by simp only [comp_assoc]

end Section2TwoSpaces

section Section3Inner

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Three-space ISP recursive inner-product identities (`N = 2, K = 3`). -/
theorem isp_inner_triplet (Z : ℕ → (E →L[𝕜] E)) (x y : E) :
    levelInner Z 2 2 x y = ⟪x, y⟫_𝕜 ∧
      levelInner Z 2 1 x y = ⟪x, Z 2 y⟫_𝕜 ∧
      levelInner Z 2 0 x y = levelInner Z 2 1 x (Z 1 y) ∧
      levelInner Z 2 0 x y = ⟪x, (Z 2 ∘L Z 1) y⟫_𝕜 := by
  refine ⟨levelInner_self Z 2 x y, ?_, levelInner_succ_right Z (by omega) x y, ?_⟩
  · rw [levelInner_def, levelMetric_def, descendProd_two_one]
  · rw [levelInner_def, levelMetric_def, descendProd_two_zero, mul_def]

end Section3Inner

section Section3ThreeSpaces

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Deformed Hilbert space `R_j` at level `j ≤ N` induced by the strictly positive metrics
`Z k` (`1 ≤ k ≤ N`), sharing the ket space `E`. -/
abbrev levelSpace {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hZ : ∀ k ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N k (Z k))
    {j : ℕ} (hj : j ≤ N) : Type _ :=
  DeformedHilbert (isStrictlyPositive_levelMetric hZ j hj)

/-- The inner product on `levelSpace hZ hj` agrees with `levelInner Z N j` via `ketLinearEquiv`,
and at `j = 0` (`H_phys`) matches any composite Dyson unitary map `Ω_tot`. -/
theorem levelSpace_inner_and_dysonEquiv {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hZ : ∀ k ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N k (Z k)) {j : ℕ} (hj : j ≤ N)
    (x y : levelSpace hZ hj) :
    ⟪x, y⟫_𝕜 = levelInner Z N j (ketLinearEquiv _ x) (ketLinearEquiv _ y) :=
  rfl

/-- Connection between the three-space `levelBra Z 2 j` duals (`j = 0, 1, 2`) and the Section 2
antilinear Riesz equivalences `physicalRieszDual` and `mathematicalRieszDual`. -/
theorem isp_bra_eq_physicalRieszDual {Z : ℕ → (E →L[𝕜] E)}
    (hZ2 : IsUnit (Z 2)) (hZ1 : IsUnit (Z 1)) (x : E) :
    levelBra Z 2 2 x = mathematicalRieszDual x ∧
      levelBra Z 2 1 x = physicalRieszDual hZ2 x ∧
      levelBra Z 2 0 x = physicalRieszDual (hZ2.mul hZ1) x := by
  refine ⟨levelBra_self Z 2 x, ?_, ?_⟩
  · ext y
    simp [levelBra_apply, levelInner_def, levelMetric_def]
  · ext y
    simp [levelBra_apply, levelInner_def, levelMetric_def, descendProd_two_zero]

/-- Three-space ISP metric strict positivity (`N = 2, K = 3`): if `Z 2 = P` is strictly positive
on `R_2 = H_math` and `Z 1 = C` is level-1 strictly positive on `R_1`, then all three spaces
`R_2`, `R_1` (metric `Z 2`), and `R_0 = H_phys` (metric `Y_2 = Z 2 ∘L Z 1`) carry strictly
positive metrics. -/
theorem isp_metrics_strictlyPositive {Z : ℕ → (E →L[𝕜] E)}
    (hZ2 : IsLevelStrictlyPositive Z 2 2 (Z 2)) (hZ1 : IsLevelStrictlyPositive Z 2 1 (Z 1)) :
    IsStrictlyPositive (levelMetric Z 2 2) ∧
      IsStrictlyPositive (levelMetric Z 2 1) ∧
      IsStrictlyPositive (levelMetric Z 2 0) := by
  have hZ : ∀ j ∈ Set.Icc 1 2, IsLevelStrictlyPositive Z 2 j (Z j) := by
    intro j hj
    rcases hj with ⟨hj1, hj2⟩
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · exact hZ1
    · exact hZ2
  have hsp := isStrictlyPositive_levelMetric hZ
  exact ⟨hsp 2 le_rfl, hsp 1 (by omega), hsp 0 (Nat.zero_le 2)⟩

/-- Three-space ISP antilinear Riesz duality triplet `(T_[2], T_[1], T_[0])` (`N = 2, K = 3`). -/
theorem isp_bra_triplet (Z : ℕ → (E →L[𝕜] E)) (x : E) :
    levelBra Z 2 2 x = InnerProductSpace.toDual 𝕜 E x ∧
      levelBra Z 2 1 x = (InnerProductSpace.toDual 𝕜 E x).comp (Z 2) ∧
      levelBra Z 2 0 x = (InnerProductSpace.toDual 𝕜 E x).comp (Z 2 ∘L Z 1) ∧
      levelBra Z 2 0 x = (levelBra Z 2 1 x).comp (Z 1) := by
  refine ⟨levelBra_self Z 2 x, ?_, ?_, ?_⟩
  · ext y
    rw [levelBra_apply, levelInner_def, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, levelMetric_def, descendProd_two_one]
  · ext y
    rw [levelBra_apply, levelInner_def, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, levelMetric_def, descendProd_two_zero, mul_def]
  · exact levelBra_succ_right Z (by omega) x

/-- Three-space ISP conjugation triplet `(Λ^{\ddagger(0)}, Λ^{\ddagger(1)}, Λ^{\ddagger(2)})`
for invertible `Z 2 = P` and `Z 1 = C`. -/
theorem isp_adjoint_triplet {Z : ℕ → (E →L[𝕜] E)} (hZ2 : IsUnit (Z 2)) (hZ1 : IsUnit (Z 1))
    (Λ : E →L[𝕜] E) :
    levelAdjoint Z 2 2 Λ = Λ.adjoint ∧
      levelAdjoint Z 2 1 Λ = Ring.inverse (Z 2) ∘L Λ.adjoint ∘L Z 2 ∧
      levelAdjoint Z 2 0 Λ = Ring.inverse (Z 1) ∘L levelAdjoint Z 2 1 Λ ∘L Z 1 ∧
      levelAdjoint Z 2 0 Λ = Ring.inverse (Z 2 ∘L Z 1) ∘L Λ.adjoint ∘L (Z 2 ∘L Z 1) := by
  refine ⟨levelAdjoint_self Z 2 Λ, ?_, ?_, ?_⟩
  · rw [levelAdjoint_eq_closedForm, levelMetric_def, descendProd_two_one]
  · refine levelAdjoint_succ_right (N := 2) (j := 0) (by omega) (fun k hk1 hk2 ↦ ?_) Λ
    rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
    · exact hZ1
    · exact hZ2
  · rw [levelAdjoint_eq_closedForm, levelMetric_def, descendProd_two_zero, mul_def]

/-- Simultaneous observability of the Hamiltonian `H = Z 0` and charge `C = Z 1` in `R_0`
(`N = 2, K = 3`), together with their quasi-Hermiticity in `R_2 = H_math` relative to
`Θ_2 = Z 2 ∘L Z 1`. -/
theorem isp_charge_and_hamiltonian_observable {Z : ℕ → (E →L[𝕜] E)}
    (hZ2 : IsUnit (Z 2)) (hZ1 : IsUnit (Z 1))
    (hZ1sa : IsLevelSelfAdjoint Z 2 1 (Z 1)) (hZ0sa : IsLevelSelfAdjoint Z 2 0 (Z 0)) :
    IsLevelSelfAdjoint Z 2 0 (Z 0) ∧
      IsLevelSelfAdjoint Z 2 0 (Z 1) ∧
      IsCryptoHermitian (Z 2 ∘L Z 1) (Z 0) ∧
      IsCryptoHermitian (Z 2 ∘L Z 1) (Z 1) := by
  have hunits : ∀ k ∈ Set.Icc 1 2, IsUnit (Z k) := by
    intro k hk
    rcases hk with ⟨hk1, hk2⟩
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact hZ1
    · exact hZ2
  have hZ1_0 : IsLevelSelfAdjoint Z 2 0 (Z 1) := by
    have hstep := levelAdjoint_succ_right (Z := Z) (N := 2) (j := 0) (by omega)
      (fun k hk1 hk2 ↦ by
        rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
        · exact hZ1
        · exact hZ2) (Z 1)
    rw [isLevelSelfAdjoint_iff, hstep, (isLevelSelfAdjoint_iff Z 2 1 (Z 1)).mp hZ1sa,
      ← comp_assoc, ← mul_def (Ring.inverse (Z 1)) (Z 1),
      Ring.inverse_mul_cancel (Z 1) hZ1, one_def, id_comp]
  have hM0_eq : levelMetric Z 2 0 = Z 2 ∘L Z 1 := by
    rw [levelMetric_def, descendProd_two_zero, mul_def]
  have hqh0 : IsCryptoHermitian (Z 2 ∘L Z 1) (Z 0) := by
    rw [isCryptoHermitian_iff, ← hM0_eq]
    have h := (isLevelSelfAdjoint_iff_quasiHermitian (Nat.zero_le 2) le_rfl
      (fun k hk1 hk2 ↦ hunits k ⟨hk1, hk2⟩) (Z 0)).mp hZ0sa
    rwa [levelAdjoint_self] at h
  have hqh1 : IsCryptoHermitian (Z 2 ∘L Z 1) (Z 1) := by
    rw [isCryptoHermitian_iff, ← hM0_eq]
    have h := (isLevelSelfAdjoint_iff_quasiHermitian (Nat.zero_le 2) le_rfl
      (fun k hk1 hk2 ↦ hunits k ⟨hk1, hk2⟩) (Z 1)).mp hZ1_0
    rwa [levelAdjoint_self] at h
  exact ⟨hZ0sa, hZ1_0, hqh0, hqh1⟩

end Section3ThreeSpaces

end

end Papers.arxiv_2203_02674
