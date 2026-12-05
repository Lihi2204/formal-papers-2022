module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingwei Meng, Zhen Zhang, Jérôme Darbon,
   George Em Karniadakis, "SympOCnet: Solving Optimal Control Problems with Applications to
   High-Dimensional Multiagent Path Planning Problems", arXiv:2201.05475,
   https://arxiv.org/abs/2201.05475, DOI: https://doi.org/10.1137/22m1472206. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.CanonicalTransform
public import PaperLib.NumericalAnalysis.NeuralNetwork.SymplecticNetwork

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Symplectic Maps, Coordinate Hamiltonian ODEs, and ReLU G-SympNets

This module formalizes Section 2 (`background.tex`) and the ReLU G-SympNet architecture used in
Section 5 (`numerical_simpler.tex:47`) of Meng, Zhang, Darbon, and Karniadakis, *SympOCnet:
Solving Optimal Control Problems with Applications to High-Dimensional Multiagent Path Planning
Problems* (`arXiv:2201.05475`), under standard Lean axioms.

## Main results

- **Coordinate Hamiltonian ODEs and Theorem 2.2 (`background.tex:6-38`)**:
  `coordHamiltonianRHS`, `IsCoordHamiltonianODECurveOn`,
  `phaseSpaceEquiv_symm_hamiltonianVectorField_eq_coordHamiltonianRHS`,
  `isHamiltonianODECurveOn_iff_isCoordHamiltonianODECurveOn`,
  `isCanonicalMapOn_iff_preserves_hamiltonianODE_euclid`, and
  `isCanonicalMapOn_iff_preserves_coordHamiltonianODE`.
- **ReLU G-SympNet homeomorphisms and open non-kink symplecticity (`background.tex:39-57`,
  `numerical_simpler.tex:47`)**:
  `relu`, `not_differentiableAt_relu_zero`, `gSympNetReluHomeomorph`,
  `gSympLayerNonKinkSet`, `gSympNetNonKinkSet`, `gSympNetInvNonKinkSet`,
  `isCanonicalMapOn_gSympNet_eval_relu`, `isCanonicalMapOn_gSympNet_evalInv_relu`,
  `isHamiltonianODECurveOn_gSympNet_relu_comp_iff`,
  `isCoordHamiltonianODECurveOn_gSympNet_relu_comp_iff`, and
  `exists_nontrivial_relu_gSympNet_nonKink`.
-/

public section

namespace Papers.arxiv_2201_05475

open Dynamics Metaplectic NeuralNetwork Set
open scoped ContDiff InnerProductSpace Matrix Topology

/-! ### Section 2.1: Coordinate Hamiltonian ODEs and Symplectic Coordinate Changes -/

/-- Coordinate Hamiltonian right-hand side $J \nabla H(z)$ in `EuclideanSpace ℝ (Fin n ⊕ Fin n)`
associated to `H` at `z`, formed by concatenating $(\nabla_x H(z), \nabla_p H(z))$ via
`Metaplectic.phaseSpaceMk` and multiplying by `Metaplectic.stdSymplecticMatrix (Fin n)`. -/
noncomputable def coordHamiltonianRHS (n : ℕ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (stdSymplecticMatrix (Fin n))
    (phaseSpaceMk (gradient (fun q ↦ H (q, z.2)) z.1) (gradient (fun p ↦ H (z.1, p)) z.2))

theorem coordHamiltonianRHS_def (n : ℕ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    coordHamiltonianRHS n H = fun z ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (stdSymplecticMatrix (Fin n))
        (phaseSpaceMk (gradient (fun q ↦ H (q, z.2)) z.1)
          (gradient (fun p ↦ H (z.1, p)) z.2)) := Eq.refl _

@[simp, grind =]
theorem coordHamiltonianRHS_apply (n : ℕ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    coordHamiltonianRHS n H z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (stdSymplecticMatrix (Fin n))
        (phaseSpaceMk (gradient (fun q ↦ H (q, z.2)) z.1)
          (gradient (fun p ↦ H (z.1, p)) z.2)) := Eq.refl _

/-- Where `H` is differentiable at `z`, `(Metaplectic.phaseSpaceEquiv (Fin n)).symm` maps the
intrinsic standard Hamiltonian vector field of `H` to `coordHamiltonianRHS n H z`. -/
theorem phaseSpaceEquiv_symm_hamiltonianVectorField_eq_coordHamiltonianRHS {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hH : DifferentiableAt ℝ H z) :
    (phaseSpaceEquiv (Fin n)).symm
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField H z) =
      coordHamiltonianRHS n H z := by
  rw [coordHamiltonianRHS_apply, phaseSpaceEquiv_symm_hamiltonianVectorField hH]

/-- Coordinate Hamiltonian ODE predicate asserting that
`t ↦ (Metaplectic.phaseSpaceEquiv (Fin n)).symm (z t)` has derivative
`coordHamiltonianRHS n H (z s)` at every `s ∈ I`. -/
def IsCoordHamiltonianODECurveOn (n : ℕ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, HasDerivAt (fun t ↦ (phaseSpaceEquiv (Fin n)).symm (z t))
    (coordHamiltonianRHS n H (z s)) s

theorem isCoordHamiltonianODECurveOn_def (n : ℕ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsCoordHamiltonianODECurveOn n H z I =
      (∀ s ∈ I, HasDerivAt (fun t ↦ (phaseSpaceEquiv (Fin n)).symm (z t))
        (coordHamiltonianRHS n H (z s)) s) := Eq.refl _

@[simp, grind =]
theorem isCoordHamiltonianODECurveOn_iff {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {I : Set ℝ} :
    IsCoordHamiltonianODECurveOn n H z I ↔
      ∀ s ∈ I, HasDerivAt (fun t ↦ (phaseSpaceEquiv (Fin n)).symm (z t))
        (coordHamiltonianRHS n H (z s)) s :=
  Iff.rfl

/-- Along any curve `z` where `H` is differentiable at `z s` for every `s ∈ I`, the intrinsic
Hamiltonian ODE `Dynamics.IsHamiltonianODECurveOn H z I` is equivalent to the coordinate matrix
system `IsCoordHamiltonianODECurveOn n H z I`. -/
theorem isHamiltonianODECurveOn_iff_isCoordHamiltonianODECurveOn {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hH : ∀ s ∈ I, DifferentiableAt ℝ H (z s)) :
    IsHamiltonianODECurveOn H z I ↔ IsCoordHamiltonianODECurveOn n H z I := by
  rw [isHamiltonianODECurveOn_iff, isCoordHamiltonianODECurveOn_iff]
  refine forall₂_congr fun s hs ↦ ?_
  rw [← phaseSpaceEquiv_symm_hamiltonianVectorField_eq_coordHamiltonianRHS (hH s hs)]
  refine ⟨fun hz ↦ (phaseSpaceEquiv (Fin n)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    s hz, fun hz ↦ ?_⟩
  have hback :
      HasDerivAt (⇑(phaseSpaceEquiv (Fin n)) ∘ fun t ↦ (phaseSpaceEquiv (Fin n)).symm (z t))
        ((phaseSpaceEquiv (Fin n)) ((phaseSpaceEquiv (Fin n)).symm
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
            H (z s)))) s :=
    (phaseSpaceEquiv (Fin n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hz
  have hfun : (⇑(phaseSpaceEquiv (Fin n)) ∘ fun t ↦ (phaseSpaceEquiv (Fin n)).symm (z t)) = z :=
    funext fun t ↦ (phaseSpaceEquiv (Fin n)).apply_symm_apply (z t)
  rw [hfun, ContinuousLinearEquiv.apply_symm_apply] at hback
  exact hback

/-- Mutually inverse $C^1$ coordinate transformations `φ : U → V` and `ψ : V → U` between open
subsets of `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` satisfy
`(phaseJacobian φ z)ᵀ * stdSymplecticMatrix (Fin n) * phaseJacobian φ z =
stdSymplecticMatrix (Fin n)` on `U` iff for every Hamiltonian `H` differentiable on `U`, every
open `I ⊆ ℝ`, and every curve `z` mapping `I` into `U`,
`IsHamiltonianODECurveOn H z I ↔ IsHamiltonianODECurveOn (H ∘ ψ) (φ ∘ z) I`. -/
theorem isCanonicalMapOn_iff_preserves_hamiltonianODE_euclid {n : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {U V : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hφψ : MapsTo φ U V) (hψφ : MapsTo ψ V U)
    (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφ1 : ContDiffOn ℝ 1 φ U) (hψ1 : ContDiffOn ℝ 1 ψ V) :
    (∀ z ∈ U,
        (phaseJacobian φ z)ᵀ * stdSymplecticMatrix (Fin n) * phaseJacobian φ z =
          stdSymplecticMatrix (Fin n)) ↔
      ∀ (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ),
        DifferentiableOn ℝ H U → ∀ (I : Set ℝ), IsOpen I →
        ∀ (z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)), MapsTo z I U →
          (IsHamiltonianODECurveOn H z I ↔ IsHamiltonianODECurveOn (H ∘ ψ) (φ ∘ z) I) := by
  have hφd : ∀ z ∈ U, DifferentiableAt ℝ φ z :=
    fun _ hz ↦ (hφ1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w :=
    fun _ hw ↦ (hψ1.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hw)
  have hsymp_iff : (∀ z ∈ U,
      (phaseJacobian φ z)ᵀ * stdSymplecticMatrix (Fin n) * phaseJacobian φ z =
        stdSymplecticMatrix (Fin n)) ↔ IsCanonicalMapOn φ U := by
    rw [isCanonicalMapOn_iff_jacobian_transpose_mul_J_mul]
    exact ⟨fun h ↦ ⟨hφd, h⟩, fun h ↦ h.2⟩
  rw [hsymp_iff]
  refine ⟨fun hφ _ _ _ hI _ hz ↦
    isHamiltonianODECurveOn_comp_iff_of_isOpen hU hV hφψ hψφ hl hr hφ hψd hI hz, fun hpres ↦ ?_⟩
  refine isCanonicalMapOn_of_preserves_hamiltonianODECurveOn hU hφψ hl hφd hψd ?_
  intro H hH r _ z hz hode
  exact (hpres H (hH.differentiable (by simp)).differentiableOn
    (Metric.ball 0 r) Metric.isOpen_ball z hz).mp hode

/-- Coordinate $J \nabla H$ characterization of symplectic $C^1$ coordinate transformations:
mutually inverse $C^1$ maps `φ : U → V` and `ψ : V → U` between open sets `U, V` satisfy
`(phaseJacobian φ z)ᵀ * stdSymplecticMatrix (Fin n) * phaseJacobian φ z =
stdSymplecticMatrix (Fin n)` on `U` iff they preserve all coordinate Hamiltonian ODE systems
$\dot{z}(s) = J \nabla H(z(s))$ via $\tilde{H} = H \circ \psi$ and $w = \phi \circ z$. -/
theorem isCanonicalMapOn_iff_preserves_coordHamiltonianODE {n : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {U V : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hφψ : MapsTo φ U V) (hψφ : MapsTo ψ V U)
    (hl : LeftInvOn ψ φ U) (hr : RightInvOn ψ φ V)
    (hφ1 : ContDiffOn ℝ 1 φ U) (hψ1 : ContDiffOn ℝ 1 ψ V) :
    (∀ z ∈ U,
        (phaseJacobian φ z)ᵀ * stdSymplecticMatrix (Fin n) * phaseJacobian φ z =
          stdSymplecticMatrix (Fin n)) ↔
      ∀ (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ),
        DifferentiableOn ℝ H U → ∀ (I : Set ℝ), IsOpen I →
        ∀ (z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)), MapsTo z I U →
          (IsCoordHamiltonianODECurveOn n H z I ↔
            IsCoordHamiltonianODECurveOn n (H ∘ ψ) (φ ∘ z) I) := by
  rw [isCanonicalMapOn_iff_preserves_hamiltonianODE_euclid hU hV hφψ hψφ hl hr hφ1 hψ1]
  have hψd : ∀ w ∈ V, DifferentiableAt ℝ ψ w :=
    fun _ hw ↦ (hψ1.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hw)
  refine forall_congr' fun H ↦ imp_congr_right fun hH ↦
    forall_congr' fun I ↦ imp_congr_right fun _ ↦
      forall_congr' fun z ↦ imp_congr_right fun hz ↦ ?_
  have hHz : ∀ s ∈ I, DifferentiableAt ℝ H (z s) :=
    fun s hs ↦ hH.differentiableAt (hU.mem_nhds (hz hs))
  have hHψ : ∀ s ∈ I, DifferentiableAt ℝ (H ∘ ψ) ((φ ∘ z) s) := fun s hs ↦
    (hH.differentiableAt (hU.mem_nhds (hψφ (hφψ (hz hs))))).comp (φ (z s))
      (hψd (φ (z s)) (hφψ (hz hs)))
  rw [isHamiltonianODECurveOn_iff_isCoordHamiltonianODECurveOn hHz,
    isHamiltonianODECurveOn_iff_isCoordHamiltonianODECurveOn hHψ]

/-! ### Section 2.2: Scalar ReLU Activation and Calculus -/

/-- Scalar rectified linear unit (ReLU) activation $\sigma(x) = \max(x, 0)$. -/
def relu (x : ℝ) : ℝ := max x 0

theorem relu_def : relu = fun x : ℝ ↦ max x 0 := Eq.refl _
@[simp, grind =] theorem relu_apply (x : ℝ) : relu x = max x 0 := Eq.refl _
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0

/-- Global continuity of `relu` on `ℝ`. -/
theorem continuous_relu : Continuous relu := continuous_id.max continuous_const

/-- For `x > 0`, `relu` has derivative `1` at `x`. -/
theorem hasDerivAt_relu_of_pos {x : ℝ} (hx : 0 < x) : HasDerivAt relu 1 x :=
  (hasDerivAt_id x).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds hx) fun _ ht ↦ relu_of_nonneg ht.le)

/-- For `x < 0`, `relu` has derivative `0` at `x`. -/
theorem hasDerivAt_relu_of_neg {x : ℝ} (hx : x < 0) : HasDerivAt relu 0 x :=
  (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.mono (Iio_mem_nhds hx) fun _ ht ↦ relu_of_nonpos ht.le)

/-- At every nonzero point `x ≠ 0`, `relu` is differentiable. -/
theorem differentiableAt_relu_of_ne_zero {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ relu x :=
  (lt_or_gt_of_ne hx).elim (fun h ↦ (hasDerivAt_relu_of_neg h).differentiableAt)
    (fun h ↦ (hasDerivAt_relu_of_pos h).differentiableAt)

/-- Sharpness at the kink: `relu` is not differentiable at `0`. -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ relu 0 := by
  intro hd
  have hLeft : HasDerivWithinAt relu 0 (Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ ht ↦ relu_of_nonpos ht) (relu_of_nonpos le_rfl)
  have hRight : HasDerivWithinAt relu 1 (Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ ht ↦ relu_of_nonneg ht) (relu_of_nonneg le_rfl)
  have hd0 : deriv relu 0 = 0 :=
    ((hd.hasDerivAt.hasDerivWithinAt (s := Iic 0)).derivWithin
      (uniqueDiffWithinAt_Iic 0)).symm.trans (hLeft.derivWithin (uniqueDiffWithinAt_Iic 0))
  have hd1 : deriv relu 0 = 1 :=
    ((hd.hasDerivAt.hasDerivWithinAt (s := Ici 0)).derivWithin
      (uniqueDiffWithinAt_Ici 0)).symm.trans (hRight.derivWithin (uniqueDiffWithinAt_Ici 0))
  linarith

/-- Exact differentiability locus of `relu`: `DifferentiableAt ℝ relu x ↔ x ≠ 0`. -/
@[simp, grind =]
theorem differentiableAt_relu_iff {x : ℝ} : DifferentiableAt ℝ relu x ↔ x ≠ 0 :=
  ⟨fun hd h0 ↦ not_differentiableAt_relu_zero (h0 ▸ hd), differentiableAt_relu_of_ne_zero⟩

/-! ### Global Homeomorphism and Non-Kink Symplecticity of ReLU G-SympNets -/

/-- Forward evaluation of any ReLU-activated G-SympNet is globally continuous on phase space. -/
theorem continuous_gSympNet_eval_relu {n : ℕ} (net : GSympNet n) :
    Continuous (GSympNet.eval net relu) :=
  GSympNet.continuous_eval net continuous_relu

/-- Inverse evaluation of any ReLU-activated G-SympNet is globally continuous on phase space. -/
theorem continuous_gSympNet_evalInv_relu {n : ℕ} (net : GSympNet n) :
    Continuous (GSympNet.evalInv net relu) :=
  GSympNet.continuous_evalInv net continuous_relu

/-- Global phase-space homeomorphism realized by a ReLU-activated G-SympNet `net`, with exact
closed-form inverse `GSympNet.evalInv net relu`. -/
def gSympNetReluHomeomorph {n : ℕ} (net : GSympNet n) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  GSympNet.homeomorph net continuous_relu

theorem gSympNetReluHomeomorph_def {n : ℕ} (net : GSympNet n) :
    gSympNetReluHomeomorph net = GSympNet.homeomorph net continuous_relu := Eq.refl _

@[simp, grind =]
theorem gSympNetReluHomeomorph_apply {n : ℕ} (net : GSympNet n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    gSympNetReluHomeomorph net z = GSympNet.eval net relu z := by simp [gSympNetReluHomeomorph_def]

@[simp, grind =]
theorem gSympNetReluHomeomorph_symm_apply {n : ℕ} (net : GSympNet n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (gSympNetReluHomeomorph net).symm z = GSympNet.evalInv net relu z := by
  simp [gSympNetReluHomeomorph_def]

/-- Non-kink phase-space set of a single G-SympNet shear layer `L`, consisting of all points
`z = (x, p)` whose active affine pre-activations `(K x)_i + b_i` (`up`) or `(K p)_i + b_i` (`low`)
are all nonzero. -/
def gSympLayerNonKinkSet {n : ℕ} (L : GSympLayer n) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  match L.kind with
  | .up => {z | ∀ i : Fin L.width, (L.K.mulVec z.1.ofLp) i + L.b i ≠ 0}
  | .low => {z | ∀ i : Fin L.width, (L.K.mulVec z.2.ofLp) i + L.b i ≠ 0}

theorem gSympLayerNonKinkSet_def {n : ℕ} (L : GSympLayer n) :
    gSympLayerNonKinkSet L = match L.kind with
      | .up => {z | ∀ i : Fin L.width, (L.K.mulVec z.1.ofLp) i + L.b i ≠ 0}
      | .low => {z | ∀ i : Fin L.width, (L.K.mulVec z.2.ofLp) i + L.b i ≠ 0} := Eq.refl _

@[simp, grind =]
theorem mem_gSympLayerNonKinkSet_up {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    z ∈ gSympLayerNonKinkSet (GSympLayer.up K a b) ↔
      ∀ i : Fin l, (K.mulVec z.1.ofLp) i + b i ≠ 0 := Iff.rfl

@[simp, grind =]
theorem mem_gSympLayerNonKinkSet_low {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    z ∈ gSympLayerNonKinkSet (GSympLayer.low K a b) ↔
      ∀ i : Fin l, (K.mulVec z.2.ofLp) i + b i ≠ 0 := Iff.rfl

/-- Because a shear layer leaves its active coordinate invariant, `L.eval σ z` belongs to
`gSympLayerNonKinkSet L` iff `z` does. -/
@[simp, grind =]
theorem eval_mem_gSympLayerNonKinkSet_iff {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    L.eval σ z ∈ gSympLayerNonKinkSet L ↔ z ∈ gSympLayerNonKinkSet L := by
  cases h : L.kind <;> simp [gSympLayerNonKinkSet_def, GSympLayer.eval_def, h]

/-- Because an inverse shear layer leaves its active coordinate invariant, `L.evalInv σ z` belongs
to `gSympLayerNonKinkSet L` iff `z` does. -/
@[simp, grind =]
theorem evalInv_mem_gSympLayerNonKinkSet_iff {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    L.evalInv σ z ∈ gSympLayerNonKinkSet L ↔ z ∈ gSympLayerNonKinkSet L := by
  cases h : L.kind <;> simp [gSympLayerNonKinkSet_def, GSympLayer.evalInv_def, h]

private lemma continuous_mulVec_coord {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ)
    (b : Fin l → ℝ) (i : Fin l) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (K.mulVec x.ofLp) i + b i) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (K.mulVec x.ofLp) i + b i) =
      fun x ↦ ((Matrix.toEuclideanLin K).toContinuousLinearMap x) i + b i := rfl
  rw [heq]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin l ↦ ℝ) i).comp
    (Matrix.toEuclideanLin K).toContinuousLinearMap.continuous).add continuous_const

/-- The non-kink phase-space region `gSympLayerNonKinkSet L` of any G-SympNet layer is open. -/
theorem isOpen_gSympLayerNonKinkSet {n : ℕ} (L : GSympLayer n) :
    IsOpen (gSympLayerNonKinkSet L) := by
  cases h : L.kind with
  | up =>
    have heq : gSympLayerNonKinkSet L =
        ⋂ i : Fin L.width, (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (L.K.mulVec z.1.ofLp) i + L.b i) ⁻¹' {(0 : ℝ)}ᶜ := by
      ext z; simp [gSympLayerNonKinkSet_def, h]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_compl_singleton.preimage
      ((continuous_mulVec_coord L.K L.b i).comp continuous_fst)
  | low =>
    have heq : gSympLayerNonKinkSet L =
        ⋂ i : Fin L.width, (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (L.K.mulVec z.2.ofLp) i + L.b i) ⁻¹' {(0 : ℝ)}ᶜ := by
      ext z; simp [gSympLayerNonKinkSet_def, h]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_compl_singleton.preimage
      ((continuous_mulVec_coord L.K L.b i).comp continuous_snd)

private lemma isCanonicalMapOn_sympUp_of_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → E} {U : Set (E × E)}
    (hgd : ∀ z ∈ U, DifferentiableAt ℝ g z.1)
    (hsymm : ∀ z ∈ U, ∀ u v : E, ⟪fderiv ℝ g z.1 u, v⟫_ℝ = ⟪u, fderiv ℝ g z.1 v⟫_ℝ) :
    IsCanonicalMapOn (sympUp g) U := by
  rw [isCanonicalMapOn_iff]
  refine ⟨fun z hz ↦ (hasFDerivAt_sympUp (hgd z hz).hasFDerivAt).differentiableAt,
    fun z hz u v ↦ ?_⟩
  rw [(hasFDerivAt_sympUp (hgd z hz).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', TauCeti.stdSymplecticForm_apply,
    inner_add_right, inner_add_left]
  rw [hsymm z hz u.1 v.1]; ring

private lemma isCanonicalMapOn_sympLow_of_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → E} {U : Set (E × E)}
    (hgd : ∀ z ∈ U, DifferentiableAt ℝ g z.2)
    (hsymm : ∀ z ∈ U, ∀ u v : E, ⟪fderiv ℝ g z.2 u, v⟫_ℝ = ⟪u, fderiv ℝ g z.2 v⟫_ℝ) :
    IsCanonicalMapOn (sympLow g) U := by
  rw [isCanonicalMapOn_iff]
  refine ⟨fun z hz ↦ (hasFDerivAt_sympLow (hgd z hz).hasFDerivAt).differentiableAt,
    fun z hz u v ↦ ?_⟩
  rw [(hasFDerivAt_sympLow (hgd z hz).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', TauCeti.stdSymplecticForm_apply,
    inner_add_right, inner_add_left]
  rw [hsymm z hz u.2 v.2]; ring

/-- A single ReLU G-SympNet layer `L.eval relu` is symplectic on `gSympLayerNonKinkSet L`. -/
theorem isCanonicalMapOn_gSympLayer_eval_relu {n : ℕ} (L : GSympLayer n) :
    IsCanonicalMapOn (L.eval relu) (gSympLayerNonKinkSet L) := by
  cases h : L.kind with
  | up =>
    rw [GSympLayer.eval_def, gSympLayerNonKinkSet_def, h]
    exact isCanonicalMapOn_sympUp_of_symm
      (fun _ hz ↦ differentiableAt_gradModule L.K L.a L.b fun i ↦
        differentiableAt_relu_of_ne_zero (hz i))
      (fun _ hz u v ↦ inner_fderiv_gradModule_symm L.K L.a L.b
        (fun i ↦ differentiableAt_relu_of_ne_zero (hz i)) u v)
  | low =>
    rw [GSympLayer.eval_def, gSympLayerNonKinkSet_def, h]
    exact isCanonicalMapOn_sympLow_of_symm
      (fun _ hz ↦ differentiableAt_gradModule L.K L.a L.b fun i ↦
        differentiableAt_relu_of_ne_zero (hz i))
      (fun _ hz u v ↦ inner_fderiv_gradModule_symm L.K L.a L.b
        (fun i ↦ differentiableAt_relu_of_ne_zero (hz i)) u v)

/-- The exact inverse `L.evalInv relu` of a ReLU G-SympNet layer is symplectic on
`gSympLayerNonKinkSet L`. -/
theorem isCanonicalMapOn_gSympLayer_evalInv_relu {n : ℕ} (L : GSympLayer n) :
    IsCanonicalMapOn (L.evalInv relu) (gSympLayerNonKinkSet L) := by
  refine (isCanonicalMapOn_gSympLayer_eval_relu L).symm (isOpen_gSympLayerNonKinkSet L)
    (fun _ hz ↦ (evalInv_mem_gSympLayerNonKinkSet_iff L relu _).mpr hz)
    (fun w _ ↦ GSympLayer.eval_evalInv L relu w) fun w hw ↦ ?_
  cases h : L.kind with
  | up =>
    rw [GSympLayer.evalInv_def, h, sympUpInv_eq_sympUp_neg]
    rw [gSympLayerNonKinkSet_def, h] at hw
    exact (hasFDerivAt_sympUp (differentiableAt_gradModule L.K L.a L.b
      (fun i ↦ differentiableAt_relu_of_ne_zero (hw i))).neg.hasFDerivAt).differentiableAt
  | low =>
    rw [GSympLayer.evalInv_def, h, sympLowInv_eq_sympLow_neg]
    rw [gSympLayerNonKinkSet_def, h] at hw
    exact (hasFDerivAt_sympLow (differentiableAt_gradModule L.K L.a L.b
      (fun i ↦ differentiableAt_relu_of_ne_zero (hw i))).neg.hasFDerivAt).differentiableAt

/-- Forward non-kink phase-space region of a multi-layer ReLU G-SympNet `net`, consisting of all
initial phase states whose forward pass avoids every pre-activation kink. -/
def gSympNetNonKinkSet {n : ℕ} :
    GSympNet n → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  | [] => Set.univ
  | L :: rest => gSympLayerNonKinkSet L ∩ (L.eval relu) ⁻¹' gSympNetNonKinkSet rest

@[simp, grind =]
theorem gSympNetNonKinkSet_nil {n : ℕ} :
    gSympNetNonKinkSet ([] : GSympNet n) = Set.univ := Eq.refl _

theorem gSympNetNonKinkSet_cons {n : ℕ} (L : GSympLayer n) (rest : GSympNet n) :
    gSympNetNonKinkSet (L :: rest) =
      gSympLayerNonKinkSet L ∩ (L.eval relu) ⁻¹' gSympNetNonKinkSet rest := Eq.refl _

@[simp, grind =]
theorem mem_gSympNetNonKinkSet_cons {n : ℕ} (L : GSympLayer n) (rest : GSympNet n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    z ∈ gSympNetNonKinkSet (L :: rest) ↔
      z ∈ gSympLayerNonKinkSet L ∧ L.eval relu z ∈ gSympNetNonKinkSet rest := Iff.rfl

/-- Inverse non-kink phase-space region of a multi-layer ReLU G-SympNet `net`, consisting of all
target phase states whose backward pass through `GSympNet.evalInv net relu` avoids every kink. -/
def gSympNetInvNonKinkSet {n : ℕ} :
    GSympNet n → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  | [] => Set.univ
  | L :: rest =>
      gSympNetInvNonKinkSet rest ∩ (GSympNet.evalInv rest relu) ⁻¹' gSympLayerNonKinkSet L

@[simp, grind =]
theorem gSympNetInvNonKinkSet_nil {n : ℕ} :
    gSympNetInvNonKinkSet ([] : GSympNet n) = Set.univ := Eq.refl _

theorem gSympNetInvNonKinkSet_cons {n : ℕ} (L : GSympLayer n) (rest : GSympNet n) :
    gSympNetInvNonKinkSet (L :: rest) =
      gSympNetInvNonKinkSet rest ∩ (GSympNet.evalInv rest relu) ⁻¹' gSympLayerNonKinkSet L :=
  Eq.refl _

@[simp, grind =]
theorem mem_gSympNetInvNonKinkSet_cons {n : ℕ} (L : GSympLayer n) (rest : GSympNet n)
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    w ∈ gSympNetInvNonKinkSet (L :: rest) ↔
      w ∈ gSympNetInvNonKinkSet rest ∧
        GSympNet.evalInv rest relu w ∈ gSympLayerNonKinkSet L := Iff.rfl

/-- Openness of the forward non-kink region `gSympNetNonKinkSet net`. -/
theorem isOpen_gSympNetNonKinkSet {n : ℕ} (net : GSympNet n) :
    IsOpen (gSympNetNonKinkSet net) := by
  induction net with
  | nil => exact isOpen_univ
  | cons L rest ih =>
    exact (isOpen_gSympLayerNonKinkSet L).inter (ih.preimage (L.continuous_eval continuous_relu))

/-- Openness of the inverse non-kink region `gSympNetInvNonKinkSet net`. -/
theorem isOpen_gSympNetInvNonKinkSet {n : ℕ} (net : GSympNet n) :
    IsOpen (gSympNetInvNonKinkSet net) := by
  induction net with
  | nil => exact isOpen_univ
  | cons L rest ih =>
    exact ih.inter
      ((isOpen_gSympLayerNonKinkSet L).preimage (continuous_gSympNet_evalInv_relu rest))

/-- Forward evaluation `GSympNet.eval net relu` maps `gSympNetNonKinkSet net` into
`gSympNetInvNonKinkSet net`. -/
theorem mapsTo_gSympNet_eval_relu_nonKink {n : ℕ} (net : GSympNet n) :
    MapsTo (GSympNet.eval net relu) (gSympNetNonKinkSet net) (gSympNetInvNonKinkSet net) := by
  induction net with
  | nil => exact mapsTo_id _
  | cons L rest ih =>
    intro z hz
    rw [GSympNet.eval_cons_apply, mem_gSympNetInvNonKinkSet_cons]
    refine ⟨ih hz.2, ?_⟩
    rw [GSympNet.evalInv_eval, eval_mem_gSympLayerNonKinkSet_iff]
    exact hz.1

/-- Inverse evaluation `GSympNet.evalInv net relu` maps `gSympNetInvNonKinkSet net` back into
`gSympNetNonKinkSet net`. -/
theorem mapsTo_gSympNet_evalInv_relu_nonKink {n : ℕ} (net : GSympNet n) :
    MapsTo (GSympNet.evalInv net relu) (gSympNetInvNonKinkSet net) (gSympNetNonKinkSet net) := by
  induction net with
  | nil => exact mapsTo_id _
  | cons L rest ih =>
    intro w hw
    rw [GSympNet.evalInv_cons_apply, mem_gSympNetNonKinkSet_cons]
    refine ⟨(evalInv_mem_gSympLayerNonKinkSet_iff L relu _).mpr hw.2, ?_⟩
    rw [GSympLayer.eval_evalInv]
    exact ih hw.1

@[simp]
theorem gSympNetNonKinkSet_inter_preimage_eq {n : ℕ} (net : GSympNet n) :
    gSympNetNonKinkSet net ∩ (GSympNet.eval net relu) ⁻¹' gSympNetInvNonKinkSet net =
      gSympNetNonKinkSet net :=
  inter_eq_left.mpr (mapsTo_gSympNet_eval_relu_nonKink net)

/-- Every ReLU G-SympNet `GSympNet.eval net relu` is symplectic on `gSympNetNonKinkSet net`. -/
theorem isCanonicalMapOn_gSympNet_eval_relu {n : ℕ} (net : GSympNet n) :
    IsCanonicalMapOn (GSympNet.eval net relu) (gSympNetNonKinkSet net) := by
  induction net with
  | nil => simp only [GSympNet.eval_nil]; exact isCanonicalMapOn_id Set.univ
  | cons L rest ih =>
    rw [GSympNet.eval_cons]
    exact ih.comp ((isCanonicalMapOn_gSympLayer_eval_relu L).mono inter_subset_left)
      fun _ hz ↦ hz.2

/-- Every inverse ReLU G-SympNet `GSympNet.evalInv net relu` is symplectic on
`gSympNetInvNonKinkSet net`. -/
theorem isCanonicalMapOn_gSympNet_evalInv_relu {n : ℕ} (net : GSympNet n) :
    IsCanonicalMapOn (GSympNet.evalInv net relu) (gSympNetInvNonKinkSet net) := by
  induction net with
  | nil => simp only [GSympNet.evalInv_nil]; exact isCanonicalMapOn_id Set.univ
  | cons L rest ih =>
    rw [GSympNet.evalInv_cons]
    exact (isCanonicalMapOn_gSympLayer_evalInv_relu L).comp (ih.mono inter_subset_left)
      fun _ hw ↦ hw.2

/-- Local Hamiltonian ODE coordinate invariance under a ReLU G-SympNet on the joint non-kink
domain `gSympNetNonKinkSet net ∩ (GSympNet.eval net relu) ⁻¹' gSympNetInvNonKinkSet net`. -/
theorem isHamiltonianODECurveOn_gSympNet_relu_comp_iff {n : ℕ} (net : GSympNet n)
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hzu : ∀ s ∈ I, ∀ᶠ t in 𝓝 s,
      z t ∈ gSympNetNonKinkSet net ∩ (GSympNet.eval net relu) ⁻¹' gSympNetInvNonKinkSet net) :
    IsHamiltonianODECurveOn H z I ↔
      IsHamiltonianODECurveOn (H ∘ GSympNet.evalInv net relu)
        (GSympNet.eval net relu ∘ z) I := by
  simp only [gSympNetNonKinkSet_inter_preimage_eq] at hzu
  exact isHamiltonianODECurveOn_comp_iff_of_isCanonicalMapOn
    (isOpen_gSympNetNonKinkSet net) (isOpen_gSympNetInvNonKinkSet net)
    (mapsTo_gSympNet_eval_relu_nonKink net) (mapsTo_gSympNet_evalInv_relu_nonKink net)
    (fun x _ ↦ GSympNet.evalInv_eval net relu x) (fun y _ ↦ GSympNet.eval_evalInv net relu y)
    (isCanonicalMapOn_gSympNet_eval_relu net)
    (fun _ hw ↦ (isCanonicalMapOn_gSympNet_evalInv_relu net).differentiableAt hw) hzu

/-- Coordinate $J \nabla H$ Hamiltonian ODE invariance under a ReLU G-SympNet on an open time set
`I` for any curve `z` mapping `I` into `gSympNetNonKinkSet net` and any Hamiltonian `H`
differentiable on `gSympNetNonKinkSet net`. -/
theorem isCoordHamiltonianODECurveOn_gSympNet_relu_comp_iff {n : ℕ} (net : GSympNet n)
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : DifferentiableOn ℝ H (gSympNetNonKinkSet net))
    {z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hI : IsOpen I) (hz : MapsTo z I (gSympNetNonKinkSet net)) :
    IsCoordHamiltonianODECurveOn n H z I ↔
      IsCoordHamiltonianODECurveOn n (H ∘ GSympNet.evalInv net relu)
        (GSympNet.eval net relu ∘ z) I := by
  have hU := isOpen_gSympNetNonKinkSet net
  have hHz : ∀ s ∈ I, DifferentiableAt ℝ H (z s) :=
    fun s hs ↦ hH.differentiableAt (hU.mem_nhds (hz hs))
  have hHψ : ∀ s ∈ I,
      DifferentiableAt ℝ (H ∘ GSympNet.evalInv net relu) ((GSympNet.eval net relu ∘ z) s) :=
    fun s hs ↦ by
      have hw := mapsTo_gSympNet_eval_relu_nonKink net (hz hs)
      exact (hH.differentiableAt (hU.mem_nhds (mapsTo_gSympNet_evalInv_relu_nonKink net hw))).comp
        _ ((isCanonicalMapOn_gSympNet_evalInv_relu net).differentiableAt hw)
  rw [← isHamiltonianODECurveOn_iff_isCoordHamiltonianODECurveOn hHz,
    ← isHamiltonianODECurveOn_iff_isCoordHamiltonianODECurveOn hHψ]
  refine isHamiltonianODECurveOn_gSympNet_relu_comp_iff net fun s hs ↦ ?_
  rw [gSympNetNonKinkSet_inter_preimage_eq]
  exact Filter.Eventually.mono (hI.mem_nhds hs) fun _ ht ↦ hz ht

/-! ### Non-Vacuity Witness for ReLU G-SympNets -/

/-- Non-vacuity witness: there exists a 2-layer alternating ReLU `GSympNet 1` and a phase point
`z₀` inside its open non-kink region `gSympNetNonKinkSet net` on which `GSympNet.eval net relu` is
locally symplectic and moves `z₀` nontrivially (`GSympNet.eval net relu z₀ ≠ z₀`). -/
theorem exists_nontrivial_relu_gSympNet_nonKink :
    ∃ (net : GSympNet 1) (z₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      net.length = 2 ∧
      GSympNet.IsAlternating net ∧
      z₀ ∈ gSympNetNonKinkSet net ∧
      IsCanonicalMapOn (GSympNet.eval net relu) (gSympNetNonKinkSet net) ∧
      GSympNet.eval net relu z₀ ≠ z₀ := by
  let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let L₁ : GSympLayer 1 := GSympLayer.up K (fun _ ↦ 1) (fun _ ↦ 1)
  let L₂ : GSympLayer 1 := GSympLayer.low K (fun _ ↦ 1) (fun _ ↦ 1)
  let net : GSympNet 1 := [L₁, L₂]
  refine ⟨net, (0, 0), rfl, by simp [net, L₁, L₂], ?_,
    isCanonicalMapOn_gSympNet_eval_relu net, ?_⟩
  · simp only [net, L₁, L₂, K, mem_gSympNetNonKinkSet_cons, gSympNetNonKinkSet_nil, mem_univ,
      and_true, mem_gSympLayerNonKinkSet_up, mem_gSympLayerNonKinkSet_low,
      GSympLayer.eval_up, sympUp_snd, gradModule_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, WithLp.ofLp_zero, WithLp.ofLp_add, Pi.add_apply, Pi.zero_apply,
      relu_apply]
    constructor <;> intro _ <;> norm_num
  · intro heq
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      z.2 (0 : Fin 1)) heq
    simp only [net, L₁, L₂, K, GSympNet.eval_cons_apply, GSympNet.eval_nil, id_eq,
      GSympLayer.eval_up, GSympLayer.eval_low, sympLow_snd, sympUp_snd, zero_add,
      gradModule_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_zero,
      Pi.zero_apply, relu_apply] at hcoord
    norm_num at hcoord

end Papers.arxiv_2201_05475
