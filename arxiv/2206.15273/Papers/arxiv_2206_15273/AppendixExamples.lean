module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse van Oostrum, Johannes Müller, Nihat
   Ay, "Invariance Properties of the Natural Gradient in Overparametrised Systems",
   arXiv:2206.15273 (v1), https://arxiv.org/abs/2206.15273, DOI:
   https://doi.org/10.1007/s41884-022-00067-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Papers.arxiv_2206_15273.Invariance

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Appendix Worked Calculations and Remarks

This module formalizes the worked examples and remarks from Section 3.1 (Example 2) and
Appendices A.1–A.3 of van Oostrum, Müller, and Ay (`arXiv:2206.15273v1`), *Invariance Properties
of the Natural Gradient in Overparametrised Systems*, proved under standard Lean axioms:

1. **Appendix A.1 Remark (lines 696–698)**:
   `cubicShiftHomeomorph` (`θ ↦ (θ_i³ + ξ*_i)_i`) via `Real.signedCbrt`,
   `not_differentiableAt_cubicShiftHomeomorph_symm` (`0 < d`),
   `not_isSmoothDiffeomorphismOn_cubicShiftHomeomorph` (`0 < d`), and the `d = 0` sharpness
   counterparts `differentiableAt_cubicShiftHomeomorph_symm_zero` and
   `isSmoothDiffeomorphismOn_cubicShiftHomeomorph_zero`.
2. **Section 3.1, Example 2 & Appendix A.2 (lines 469–515 & 701–726)**:
   Literal evaluation at `ξ₂ = π/2` (`appendixA2_literal_eval`), singular self-intersection at
   `(0, 0)` on `(-π/8, 9π/8)` (`zero_mem_isSingularPoint_ex2`), Eqs. (52) and (56) for any
   differentiable objective `L` at `0` (`appendixA2_general_objective`), the explicit
   model-gradient inequality `(4/5, 2/5) ≠ (4/5, -2/5)` for `L(x, y) = x`
   (`appendixA2_corrected_model_dependence`), and failure of parametrisation independence on the
   Lissajous model (`appendixA2_not_isParametrisationIndependent`).
3. **Appendix A.3 (lines 729–770)**:
   Jacobian, Gram matrices, `Matrix.pinv` Moore–Penrose pseudoinverses, and parameter-space
   directions `y_Ξ = (3, 3) ≠ (24/5, 6/5) = y_Θ` (`appendixA3_parameter_space_example`), plus
   failure of parameter-space reparametrisation invariance
   (`appendixA3_not_isReparametrisationInvariantOnParamSpace`).

## Main declarations

- `cubicShiftHomeomorph`, `not_differentiableAt_cubicShiftHomeomorph_symm`,
  `not_isSmoothDiffeomorphismOn_cubicShiftHomeomorph`,
  `differentiableAt_cubicShiftHomeomorph_symm_zero`,
  `isSmoothDiffeomorphismOn_cubicShiftHomeomorph_zero`
- `appendixA2_literal_eval`, `zero_mem_isSingularPoint_ex2`, `appendixA2_general_objective`,
  `appendixA2_corrected_model_dependence`, `appendixA2_not_isParametrisationIndependent`
- `appendixA3_parameter_space_example`, `appendixA3_not_isReparametrisationInvariantOnParamSpace`

## Source correspondence

- `parametrisation_invariance.tex` (`arXiv:2206.15273v1`):
  - Appendix A.1 Remark (lines 696–698): `cubicShiftHomeomorph`,
    `not_differentiableAt_cubicShiftHomeomorph_symm`,
    `not_isSmoothDiffeomorphismOn_cubicShiftHomeomorph`,
    `differentiableAt_cubicShiftHomeomorph_symm_zero`,
    `isSmoothDiffeomorphismOn_cubicShiftHomeomorph_zero`.
  - Section 3.1, Example 2 & Appendix A.2 (lines 469–515, 701–726):
    `appendixA2_literal_eval`, `zero_mem_isSingularPoint_ex2`, `appendixA2_general_objective`,
    `appendixA2_corrected_model_dependence`, `appendixA2_not_isParametrisationIndependent`.
  - Appendix A.3 (lines 729–770):
    `appendixA3_parameter_space_example`, `appendixA3_not_isReparametrisationInvariantOnParamSpace`.

## Formalization notes

- Appendix A.1 Remark (lines 696–698): `not_differentiableAt_cubicShiftHomeomorph_symm` and
  `not_isSmoothDiffeomorphismOn_cubicShiftHomeomorph` make explicit the tacit standing condition
  `0 < d`, since every map on `ℝ⁰` (`Fin 0 → ℝ`) is constant and hence a smooth diffeomorphism
  (`differentiableAt_cubicShiftHomeomorph_symm_zero`,
  `isSmoothDiffeomorphismOn_cubicShiftHomeomorph_zero`).
- Appendix A.2 (lines 704–720) writes domain `(-π/8, 5π/8)` with `ξ₂ = π/2` and
  `f(θ) = -(θ - π/4)`, for which `φ(π/2) = (0, 1) ≠ (0, 0)` and
  `(φ ∘ f)(0) = (1, sin(π/4)) ≠ (0, 0)` (`appendixA2_literal_eval`). Replacing `π/2` with `π` on
  `(-π/8, 9π/8)` and `f(θ) = π - θ` restores `φ(0) = φ(π) = (0, 0)` and yields Eqs. (50)–(52)
  and (55)–(56) (`appendixA2_general_objective`, `appendixA2_corrected_model_dependence`,
  `appendixA2_not_isParametrisationIndependent`).
-/

public section

open Bundle Function Manifold Matrix Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2206_15273

/-! ### Private algebraic and differential calculus helpers -/

private noncomputable def toEuclideanCLE (n : ℕ) :
    (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv

private theorem hasFDerivAt_toLp {d n : ℕ} {g : (Fin d → ℝ) → (Fin n → ℝ)}
    {g' : (Fin d → ℝ) →L[ℝ] (Fin n → ℝ)} {ξ : Fin d → ℝ} (hg : HasFDerivAt g g' ξ) :
    HasFDerivAt (fun x ↦ WithLp.toLp 2 (g x))
      ((toEuclideanCLE n).toContinuousLinearMap.comp g') ξ :=
  (toEuclideanCLE n).toContinuousLinearMap.hasFDerivAt.comp ξ hg

private theorem pushforwardCoordVec_of_hasFDerivAt {d n : ℕ}
    {φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)}
    {f' : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ξ : Fin d → ℝ}
    (hφ : HasFDerivAt φ f' ξ) (i : Fin d) :
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ ξ i = f' (Pi.single i 1) := by
  rw [pushforwardCoordVec_def, mfderiv_eq_fderiv, hφ.fderiv]
  rfl

private theorem coordGrad_eq_of_eq {d n : ℕ}
    {φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin d → ℝ) → ℝ} {g' : (Fin d → ℝ) →L[ℝ] ℝ} {ξ : Fin d → ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ ξ)
    (hL : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) L (φ ξ))
    (heq : L ∘ φ = g) (hg : HasFDerivAt g g' ξ) (i : Fin d) :
    coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ L ξ i = g' (Pi.single i 1) := by
  rw [coordGrad_eq_fderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hφ hL i, heq, hg.fderiv]

private theorem toLp_eq_of_coord {n : ℕ} {u v : Fin n → ℝ} (h : ∀ i, u i = v i) :
    (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 v :=
  congr_arg (WithLp.toLp 2) (funext h)

private theorem inner_tangentSpace_toLp {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (u v : Fin n → ℝ) :
    @inner ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) _
      (WithLp.toLp 2 u) (WithLp.toLp 2 v) = ∑ i : Fin n, u i * v i := by
  change ⟪WithLp.toLp (p := 2) u, WithLp.toLp (p := 2) v⟫_ℝ = ∑ i : Fin n, u i * v i
  simp [PiLp.inner_apply, mul_comm]

/-! ### Appendix A.1 Remark: Non-diffeomorphic cubic homeomorphism -/

section AppendixA1Remark

/-- **Appendix A.1 Remark (lines 696–698)**: The cubic coordinate shift
`f(θ)_i = (θ_i)^3 + ξ*_i` used in the proof of Proposition 2 is a global homeomorphism of `ℝ^d`
with inverse `f⁻¹(ξ)_i = Real.signedCbrt (ξ_i - ξ*_i)`. -/
noncomputable def cubicShiftHomeomorph (d : ℕ) (ξ_star : Fin d → ℝ) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun θ i := (θ i) ^ 3 + ξ_star i
  invFun ξ i := Real.signedCbrt (ξ i - ξ_star i)
  left_inv θ := by ext i; simp
  right_inv ξ := by ext i; simp
  continuous_toFun := continuous_pi fun i ↦ ((continuous_apply i).pow 3).add continuous_const
  continuous_invFun := continuous_pi fun i ↦
    Real.continuous_signedCbrt.comp ((continuous_apply i).sub continuous_const)

/-- **Appendix A.1 Remark (lines 696–698)**: When `0 < d`, the inverse of
`cubicShiftHomeomorph d ξ_star` is not differentiable at `ξ_star`, so `f` is a homeomorphism
without being a diffeomorphism. -/
theorem not_differentiableAt_cubicShiftHomeomorph_symm {d : ℕ} (hd : 0 < d)
    (ξ_star : Fin d → ℝ) :
    ¬ DifferentiableAt ℝ (cubicShiftHomeomorph d ξ_star).symm ξ_star := by
  intro hdiff
  let i₀ : Fin d := ⟨0, hd⟩
  let ι : ℝ → (Fin d → ℝ) := fun t ↦ ξ_star + Pi.single i₀ t
  have hι : DifferentiableAt ℝ ι 0 :=
    (differentiableAt_const ξ_star).add
      (differentiableAt_pi.mpr fun j ↦ by
        simp only [Pi.single_apply]
        split_ifs <;> fun_prop)
  have hι0 : ι 0 = ξ_star := by ext j; simp [ι]
  have hdiff' : DifferentiableAt ℝ (cubicShiftHomeomorph d ξ_star).symm (ι 0) := by
    rw [hι0]; exact hdiff
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (cubicShiftHomeomorph d ξ_star).symm (ι t) i₀) 0 :=
    (differentiableAt_pi.mp (hdiff'.comp 0 hι)) i₀
  have heq : (fun t : ℝ ↦ (cubicShiftHomeomorph d ξ_star).symm (ι t) i₀) = Real.signedCbrt := by
    ext t; simp [cubicShiftHomeomorph, ι]
  rw [heq] at hcomp
  exact Real.not_differentiableAt_signedCbrt_zero hcomp

/-- **Appendix A.1 Remark (`d = 0` sharpness)**: In dimension `d = 0`, `Fin 0 → ℝ` is a
`Subsingleton`, so `(cubicShiftHomeomorph 0 ξ_star).symm` is constant and trivially differentiable
at `ξ_star`, showing that `0 < d` in `not_differentiableAt_cubicShiftHomeomorph_symm` is sharp. -/
theorem differentiableAt_cubicShiftHomeomorph_symm_zero (ξ_star : Fin 0 → ℝ) :
    DifferentiableAt ℝ (cubicShiftHomeomorph 0 ξ_star).symm ξ_star := by
  have hconst : ⇑(cubicShiftHomeomorph 0 ξ_star).symm = fun _ ↦ 0 := by
    ext ξ i; exact Fin.elim0 i
  rw [hconst]
  exact differentiableAt_const (0 : Fin 0 → ℝ)

/-- **Appendix A.1 Remark (lines 696–698)**: When `0 < d`, `cubicShiftHomeomorph d ξ_star` is not
a smooth diffeomorphism from `f ⁻¹' Ξ` onto any open neighborhood `Ξ` of `ξ_star`, matching the
remark that `f` fails the diffeomorphism requirement of Definition 5. -/
theorem not_isSmoothDiffeomorphismOn_cubicShiftHomeomorph {d : ℕ} (hd : 0 < d)
    (ξ_star : Fin d → ℝ) {Ξ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) (hξ : ξ_star ∈ Ξ) :
    ¬ IsSmoothDiffeomorphismOn (cubicShiftHomeomorph d ξ_star)
        ((cubicShiftHomeomorph d ξ_star) ⁻¹' Ξ) Ξ := by
  rintro ⟨finv, _, _, _, hright, _, hfinv_cd⟩
  have hEq : Set.EqOn finv (cubicShiftHomeomorph d ξ_star).symm Ξ := fun y hy ↦ by
    apply (cubicShiftHomeomorph d ξ_star).injective
    rw [hright hy, Homeomorph.apply_symm_apply]
  have hdiff_finv : DifferentiableAt ℝ finv ξ_star :=
    (hfinv_cd.contDiffAt (hΞ.mem_nhds hξ)).differentiableAt (by simp)
  have hdiff_symm : DifferentiableAt ℝ (cubicShiftHomeomorph d ξ_star).symm ξ_star :=
    hdiff_finv.congr_of_eventuallyEq
      ((Filter.eventuallyEq_of_mem (hΞ.mem_nhds hξ) hEq).symm)
  exact not_differentiableAt_cubicShiftHomeomorph_symm hd ξ_star hdiff_symm

/-- **Appendix A.1 Remark (`d = 0` sharpness for diffeomorphism)**: In dimension `d = 0`,
`cubicShiftHomeomorph 0 ξ_star` is a smooth diffeomorphism on `(f ⁻¹' Ξ) → Ξ`, showing that
`0 < d` is also sharp for `not_isSmoothDiffeomorphismOn_cubicShiftHomeomorph`. -/
theorem isSmoothDiffeomorphismOn_cubicShiftHomeomorph_zero (ξ_star : Fin 0 → ℝ)
    (Ξ : Set (Fin 0 → ℝ)) :
    IsSmoothDiffeomorphismOn (cubicShiftHomeomorph 0 ξ_star)
      ((cubicShiftHomeomorph 0 ξ_star) ⁻¹' Ξ) Ξ := by
  refine ⟨(cubicShiftHomeomorph 0 ξ_star).symm, fun _ h ↦ h, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    change (cubicShiftHomeomorph 0 ξ_star) ((cubicShiftHomeomorph 0 ξ_star).symm ξ) ∈ Ξ
    rwa [Homeomorph.apply_symm_apply]
  · intro θ _
    exact (cubicShiftHomeomorph 0 ξ_star).left_inv θ
  · intro ξ _
    exact (cubicShiftHomeomorph 0 ξ_star).right_inv ξ
  · have hconst : ⇑(cubicShiftHomeomorph 0 ξ_star) = fun _ ↦ (0 : Fin 0 → ℝ) := by
      ext θ i; exact Fin.elim0 i
    rw [hconst]
    exact contDiff_const.contDiffOn
  · have hconst : ⇑(cubicShiftHomeomorph 0 ξ_star).symm = fun _ ↦ (0 : Fin 0 → ℝ) := by
      ext ξ i; exact Fin.elim0 i
    rw [hconst]
    exact contDiff_const.contDiffOn

end AppendixA1Remark

/-! ### Section 3.1, Example 2 & Appendix A.2: Singular self-intersection on a Lissajous curve -/

section Example2AndAppendixA2

/-- Curve `φ(ξ) = (sin(2ξ), sin(ξ)) ∈ ℝ²` of Example 2 / Appendix A.2. -/
noncomputable def ex2Curve (ξ : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (2 * ξ 0), Real.sin (ξ 0)]

/-- Open parameter interval `(-π/8, 9π/8)` containing both `ξ₁ = 0` and `ξ₂ = π`. -/
def ex2Domain : Set (Fin 1 → ℝ) :=
  {ξ | -Real.pi / 8 < ξ 0 ∧ ξ 0 < 9 * Real.pi / 8}

/-- Orientation-reversing diffeomorphism `f(θ) = π - θ` mapping `ex2Domain` onto itself and
sending `0` to `ξ₂ = π`. -/
noncomputable def ex2Reparam (θ : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ Real.pi - θ 0

/-- First coordinate objective `L(x, y) = x` on `ℝ²`. -/
def ex2Objective (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p.ofLp 0

/-- **Appendix A.2 literal evaluation (lines 707–720)**: For `ξ₂ = π/2` and `f(θ) = -(θ - π/4)`,
`φ(π/2) = (0, 1) ≠ (0, 0)` and `(φ ∘ f)(0) = (1, sin(π/4)) ≠ (0, 0)`. -/
theorem appendixA2_literal_eval :
    ex2Curve (fun _ ↦ Real.pi / 2) = WithLp.toLp 2 ![0, 1] ∧
    ex2Curve (fun _ ↦ Real.pi / 2) ≠ 0 ∧
    let f_lit : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun θ _ ↦ -(θ 0 - Real.pi / 4)
    f_lit 0 = (fun _ ↦ Real.pi / 4) ∧
    (ex2Curve ∘ f_lit) 0 = WithLp.toLp 2 ![1, Real.sin (Real.pi / 4)] ∧
    (ex2Curve ∘ f_lit) 0 ≠ 0 := by
  have h1 : ex2Curve (fun _ ↦ Real.pi / 2) = WithLp.toLp 2 ![0, 1] := by
    refine toLp_eq_of_coord fun i ↦ ?_
    fin_cases i
    · simp [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
    · simp
  have h1_ne : ex2Curve (fun _ ↦ Real.pi / 2) ≠ 0 := by
    intro h
    have hy := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
    rw [h1] at hy
    norm_num at hy
  dsimp only
  have hf0 : (fun θ : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ -(θ 0 - Real.pi / 4)) 0 =
      fun _ ↦ Real.pi / 4 := by ext i; simp
  have h2 : (ex2Curve ∘ (fun θ : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ -(θ 0 - Real.pi / 4))) 0 =
      WithLp.toLp 2 ![1, Real.sin (Real.pi / 4)] := by
    refine toLp_eq_of_coord fun i ↦ ?_
    fin_cases i
    · have hpi : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
      simp [hpi]
    · simp
  have h2_ne : (ex2Curve ∘ (fun θ : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ -(θ 0 - Real.pi / 4))) 0 ≠ 0 := by
    intro h
    have hx := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    rw [h2] at hx
    norm_num at hx
  exact ⟨h1, h1_ne, hf0, h2, h2_ne⟩

private theorem ex2Curve_hasFDerivAt (t : ℝ) :
    HasFDerivAt ex2Curve
      ((toEuclideanCLE 2).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          match i with
          | 0 => (2 * Real.cos (2 * t)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
          | 1 => (Real.cos t) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) (fun _ ↦ t) := by
  refine hasFDerivAt_toLp (hasFDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · dsimp only
    have hmul : HasFDerivAt (fun ξ : Fin 1 → ℝ ↦ 2 * ξ 0)
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) (fun _ ↦ t) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt).const_mul 2
    convert (Real.hasDerivAt_sin (2 * t)).comp_hasFDerivAt (fun _ : Fin 1 ↦ t) hmul using 1
    · rfl
    · ext v; simp; ring
  · dsimp only
    have hproj : HasFDerivAt (fun ξ : Fin 1 → ℝ ↦ ξ 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) (fun _ ↦ t) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    convert (Real.hasDerivAt_sin t).comp_hasFDerivAt (fun _ : Fin 1 ↦ t) hproj using 1
    ext v; simp

private theorem ex2Reparam_hasFDerivAt (θ : Fin 1 → ℝ) :
    HasFDerivAt ex2Reparam
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) θ := by
  refine hasFDerivAt_pi.mpr fun _ ↦ ?_
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt (x := θ)
  convert hproj.neg.const_add Real.pi using 1
  ext v; simp [ex2Reparam]; ring

private theorem ex2Curve_comp_reparam_hasFDerivAt_zero :
    HasFDerivAt (ex2Curve ∘ ex2Reparam)
      ((toEuclideanCLE 2).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          match i with
          | 0 => (-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
          | 1 => (1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) 0 := by
  have hf0 : ex2Reparam 0 = fun _ : Fin 1 ↦ Real.pi := by ext _; simp [ex2Reparam]
  have h1 := ex2Curve_hasFDerivAt Real.pi
  rw [← hf0] at h1
  convert h1.comp (0 : Fin 1 → ℝ) (ex2Reparam_hasFDerivAt 0) using 1
  ext v i; fin_cases i <;> simp [toEuclideanCLE]

private theorem ex2Curve_pushforwardCoordVec_zero :
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve 0 0 =
      WithLp.toLp 2 ![2, 1] := by
  have hfd : HasFDerivAt ex2Curve _ (0 : Fin 1 → ℝ) := ex2Curve_hasFDerivAt 0
  rw [pushforwardCoordVec_of_hasFDerivAt hfd 0]
  exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp

private theorem ex2Curve_comp_pushforwardCoordVec_zero :
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) 0 0 =
      WithLp.toLp 2 ![-2, 1] := by
  rw [pushforwardCoordVec_of_hasFDerivAt ex2Curve_comp_reparam_hasFDerivAt_zero 0]
  exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp

/-- **Example 2 (Figure 5, line 499)**: `(0, 0)` is a singular self-intersection point
of `ex2Curve '' ex2Domain` because the two branches through `0` yield linearly independent
tangent vectors `(2, 1)` and `(-2, 1)`, whereas the 1-dimensional smooth image has empty
interior by Sard's theorem (`MDifferentiable.isNullSet_range_of_finrank_lt_finrank`). -/
theorem zero_mem_isSingularPoint_ex2 :
    IsSingularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve '' ex2Domain) 0 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ex2Curve '' ex2Domain :=
    ⟨(0 : Fin 1 → ℝ), ⟨by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩,
      toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp⟩
  refine ⟨h0_mem, fun hns ↦ ?_⟩
  obtain ⟨U, k, hU, h0U, hsub, htan_eq⟩ :=
    submanifoldTangentSubspace_eq_of_mem_nonSingularPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) hns
  have hv1 : WithLp.toLp 2 (![2, 1] : Fin 2 → ℝ) ∈
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ex2Curve '' ex2Domain) 0 := by
    rw [Manifold.submanifoldTangentSubspace_eq_span_mtangentConeAt,
      TauCeti.mtangentConeAt_eq_tangentConeAt]
    apply Submodule.subset_span (R := ℝ) (M := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0)
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ex2Curve (fun _ ↦ t)
    have hγ₁0 : γ₁ 0 = 0 := toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp
    have hγ₁_deriv : HasDerivAt γ₁ (WithLp.toLp 2 ![2, 1]) 0 := by
      have harg : HasDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (fun _ : Fin 1 ↦ (1 : ℝ)) 0 := by
        convert (hasFDerivAt_pi.mpr fun _ ↦ (hasDerivAt_id (0 : ℝ)).hasFDerivAt).hasDerivAt using 1
        · rfl
        · ext i; change (1 : ℝ) = (1 : ℝ) * 1; ring
      have hcomp := (ex2Curve_hasFDerivAt 0).comp_hasDerivAt 0 harg
      convert hcomp using 1
      · rfl
      · exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> (dsimp only; simp)
    have hγ₁_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ₁ t ∈ ex2Curve '' ex2Domain := by
      have hopen : IsOpen {t : ℝ | -Real.pi / 8 < t ∧ t < 9 * Real.pi / 8} :=
        (isOpen_lt continuous_const continuous_id).inter
          (isOpen_lt continuous_id continuous_const)
      refine Filter.eventually_of_mem
        (hopen.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) fun t ht ↦
        ⟨fun _ ↦ t, ht, rfl⟩
    exact show WithLp.toLp 2 (![2, 1] : Fin 2 → ℝ) ∈
        tangentConeAt ℝ (ex2Curve '' ex2Domain) 0 by
      simpa [hγ₁0] using hγ₁_deriv.mem_tangentConeAt hγ₁_mem
  have hv2 : WithLp.toLp 2 (![-2, 1] : Fin 2 → ℝ) ∈
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ex2Curve '' ex2Domain) 0 := by
    rw [Manifold.submanifoldTangentSubspace_eq_span_mtangentConeAt,
      TauCeti.mtangentConeAt_eq_tangentConeAt]
    apply Submodule.subset_span (R := ℝ) (M := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0)
    let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ex2Curve (fun _ ↦ Real.pi - t)
    have hγ₂0 : γ₂ 0 = 0 := toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp
    have hγ₂_deriv : HasDerivAt γ₂ (WithLp.toLp 2 ![-2, 1]) 0 := by
      have harg : HasDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ Real.pi - t))
          (fun _ : Fin 1 ↦ (-1 : ℝ)) 0 := by
        convert (hasFDerivAt_pi.mpr fun _ ↦
          ((hasDerivAt_id (0 : ℝ)).const_sub Real.pi).hasFDerivAt).hasDerivAt using 1
        · rfl
        · ext i; change (-1 : ℝ) = (1 : ℝ) * (-1); ring
      have hpi0 : (fun _ : Fin 1 ↦ Real.pi - (0 : ℝ)) = fun _ ↦ Real.pi := by ext _; simp
      have hcurve_pi := ex2Curve_hasFDerivAt Real.pi
      rw [← hpi0] at hcurve_pi
      have hcomp := hcurve_pi.comp_hasDerivAt 0 harg
      convert hcomp using 1
      · rfl
      · exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> (dsimp only; simp)
    have hγ₂_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ₂ t ∈ ex2Curve '' ex2Domain := by
      have hopen : IsOpen {t : ℝ | -Real.pi / 8 < Real.pi - t ∧ Real.pi - t < 9 * Real.pi / 8} :=
        (isOpen_lt continuous_const (continuous_const.sub continuous_id)).inter
          (isOpen_lt (continuous_const.sub continuous_id) continuous_const)
      refine Filter.eventually_of_mem
        (hopen.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) fun t ht ↦
        ⟨fun _ ↦ Real.pi - t, ht, rfl⟩
    exact show WithLp.toLp 2 (![-2, 1] : Fin 2 → ℝ) ∈
        tangentConeAt ℝ (ex2Curve '' ex2Domain) 0 by
      simpa [hγ₂0] using hγ₂_deriv.mem_tangentConeAt hγ₂_mem
  have hli : LinearIndependent ℝ
      (![WithLp.toLp 2 (![2, 1] : Fin 2 → ℝ), WithLp.toLp 2 (![-2, 1] : Fin 2 → ℝ)]) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hc
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hc
    simp at h0 h1
    intro i; fin_cases i <;> simp <;> linarith
  have hk_ge : 2 ≤ k := by
    have hfin := hsub.finrank_submanifoldTangentSubspace (r := ∞) (by simp) ⟨h0U, h0_mem⟩
    rw [← htan_eq] at hfin
    let vecs : Fin 2 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
      ![WithLp.toLp 2 (![2, 1] : Fin 2 → ℝ), WithLp.toLp 2 (![-2, 1] : Fin 2 → ℝ)]
    have hsub_le : Submodule.span ℝ (Set.range vecs) ≤
        Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (ex2Curve '' ex2Domain) 0 := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hv1
      · exact hv2
    have hle := Submodule.finrank_mono hsub_le
    let hli' : LinearIndependent ℝ vecs := hli
    rw [finrank_span_eq_card hli', Fintype.card_fin, hfin] at hle
    exact hle
  have hk_eq : k = 2 := by
    have hk_le := (Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ k
      (U ∩ (ex2Curve '' ex2Domain))).mp hsub |>.1
    rw [finrank_euclideanSpace_fin] at hk_le
    omega
  subst hk_eq
  obtain ⟨_, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 2
    (U ∩ (ex2Curve '' ex2Domain))).mp hsub
  obtain ⟨e, h0e, hcoord, _, _⟩ := hcharts 0 ⟨h0U, h0_mem⟩
  have he_sub : e.source ⊆ Set.range ex2Curve := by
    have hsub0 : Subsingleton (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 2) → ℝ) := by
      rw [finrank_euclideanSpace_fin]; simp only [tsub_self]; infer_instance
    intro z hz
    have hz2 : (e z).2 = 0 := Subsingleton.elim _ _
    have hz_in : z ∈ U ∩ (ex2Curve '' ex2Domain) := (hcoord z hz).2 hz2
    exact Set.image_subset_range _ _ hz_in.2
  have hφ_cd : ContDiff ℝ ∞ ex2Curve := by
    refine (toEuclideanCLE 2).contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_pi.mp contDiff_id 0))
    · exact Real.contDiff_sin.comp (contDiff_pi.mp contDiff_id 0)
  let instMeas : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel _
  have instBorel : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
  have hnull : TauCeti.IsNullSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Set.range ex2Curve) :=
    (hφ_cd.contMDiff.mdifferentiable (by simp)).isNullSet_range_of_finrank_lt_finrank (by simp)
  have hint_empty := hnull.interior_eq_empty
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (Set.range ex2Curve) :=
    mem_interior.mpr ⟨e.source, he_sub, e.open_source, h0e⟩
  rw [hint_empty] at h0_int
  exact h0_int

/-- **Appendix A.2 (lines 701–726, Eqs. (50)–(52) and Eqs. (55)–(56))**: For any objective
`L : ℝ² → ℝ` differentiable at `(0, 0)`,
the model natural parameter gradients under `ex2Curve` and `ex2Curve ∘ ex2Reparam` at `0` equal
`(dL_φ / 5) • (2, 1)` and `(dL_ψ / 5) • (-2, 1)`, respectively, which differ whenever
`dL_φ ≠ 0`. -/
theorem appendixA2_general_objective (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hL : DifferentiableAt ℝ L 0) :
    let dL_φ : ℝ := deriv (fun ξ : ℝ ↦ L (WithLp.toLp 2 ![Real.sin (2 * ξ), Real.sin ξ])) 0
    let dL_ψ : ℝ := deriv (fun θ : ℝ ↦ L (WithLp.toLp 2 ![-Real.sin (2 * θ), Real.sin θ])) 0
    naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve L
        !![(1 : ℝ) / 5] 0 =
      (dL_φ / 5) • (WithLp.toLp 2 ![2, 1] :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve 0)) ∧
    naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) L
        !![(1 : ℝ) / 5] 0 =
      (dL_ψ / 5) • (WithLp.toLp 2 ![-2, 1] :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((ex2Curve ∘ ex2Reparam) 0)) ∧
    (dL_φ ≠ 0 →
      naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve L !![(1 : ℝ) / 5] 0 ≠
        naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) L
          !![(1 : ℝ) / 5] 0) := by
  intro dL_φ dL_ψ
  have h0_eq : ex2Curve 0 = 0 := toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp
  have hf0_eq : (ex2Curve ∘ ex2Reparam) 0 = 0 :=
    toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp [ex2Reparam]
  have hL_φ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) L (ex2Curve 0) := by
    rw [h0_eq]; exact hL.mdifferentiableAt
  have hL_ψ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) L
      ((ex2Curve ∘ ex2Reparam) 0) := by
    rw [hf0_eq]; exact hL.mdifferentiableAt
  have hγ : HasDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (Pi.single (0 : Fin 1) (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (fun _ : Fin 1 ↦ (1 : ℝ)) 0 := by
      convert (hasFDerivAt_pi.mpr fun _ ↦ (hasDerivAt_id (0 : ℝ)).hasFDerivAt).hasDerivAt using 1
      · rfl
      · ext i; change (1 : ℝ) = (1 : ℝ) * 1; ring
    convert h1 using 1
    ext i; fin_cases i; simp
  have hφ_diff : DifferentiableAt ℝ ex2Curve 0 := (ex2Curve_hasFDerivAt 0).differentiableAt
  have hψ_diff : DifferentiableAt ℝ (ex2Curve ∘ ex2Reparam) 0 :=
    ex2Curve_comp_reparam_hasFDerivAt_zero.differentiableAt
  have hd_φ : HasDerivAt (fun ξ : ℝ ↦ L (WithLp.toLp 2 ![Real.sin (2 * ξ), Real.sin ξ]))
      (coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve L 0 0) 0 := by
    rw [coordGrad_eq_fderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) hφ_diff.mdifferentiableAt hL_φ 0]
    have hL0 : DifferentiableAt ℝ L (ex2Curve 0) := by rw [h0_eq]; exact hL
    exact (hL0.comp 0 hφ_diff).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hd_ψ : HasDerivAt (fun θ : ℝ ↦ L (WithLp.toLp 2 ![-Real.sin (2 * θ), Real.sin θ]))
      (coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) L 0 0) 0 := by
    rw [coordGrad_eq_fderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) hψ_diff.mdifferentiableAt hL_ψ 0]
    have hL0 : DifferentiableAt ℝ L ((ex2Curve ∘ ex2Reparam) 0) := by rw [hf0_eq]; exact hL
    have hcomp := (hL0.comp 0 hψ_diff).hasFDerivAt.comp_hasDerivAt 0 hγ
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [Function.comp_apply]
    congr 1
    refine toLp_eq_of_coord fun i ↦ ?_
    fin_cases i
    · have h2 : 2 * (Real.pi - θ) = 2 * Real.pi - 2 * θ := by ring
      simp [ex2Reparam, h2]
    · simp [ex2Reparam]
  have hcg_φ : coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve L 0 = ![dL_φ] := by
    ext i; fin_cases i; exact hd_φ.deriv.symm
  have hcg_ψ :
      coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) L 0 = ![dL_ψ] := by
    ext i; fin_cases i; exact hd_ψ.deriv.symm
  have hng1 : naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve L
      !![(1 : ℝ) / 5] 0 =
      (dL_φ / 5) • (WithLp.toLp 2 ![2, 1] :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve 0)) := by
    rw [naturalParamGradOnModel_def, Fin.sum_univ_one, hcg_φ, ex2Curve_pushforwardCoordVec_zero]
    congr 1
    simp [Matrix.mulVec, dotProduct, div_eq_inv_mul]
  have hng2 : naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) L
      !![(1 : ℝ) / 5] 0 =
      (dL_ψ / 5) • (WithLp.toLp 2 ![-2, 1] :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((ex2Curve ∘ ex2Reparam) 0)) := by
    rw [naturalParamGradOnModel_def, Fin.sum_univ_one, hcg_ψ,
      ex2Curve_comp_pushforwardCoordVec_zero]
    congr 1
    simp [Matrix.mulVec, dotProduct, div_eq_inv_mul]
  refine ⟨hng1, hng2, fun hdL heq ↦ ?_⟩
  rw [hng1, hng2] at heq
  have hx := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) heq
  have hy := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) heq
  change ((dL_φ / 5) • WithLp.toLp 2 (![2, 1] : Fin 2 → ℝ)).ofLp 0 =
    ((dL_ψ / 5) • WithLp.toLp 2 (![-2, 1] : Fin 2 → ℝ)).ofLp 0 at hx
  change ((dL_φ / 5) • WithLp.toLp 2 (![2, 1] : Fin 2 → ℝ)).ofLp 1 =
    ((dL_ψ / 5) • WithLp.toLp 2 (![-2, 1] : Fin 2 → ℝ)).ofLp 1 at hy
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hx hy
  exact hdL (by linarith)

/-- **Example 2 & Appendix A.2 (lines 469–515 & 701–726, Eqs. (50)–(52) and (55)–(56))**:
On `ex2Domain = (-π/8, 9π/8)` with `ex2Reparam(θ) = π - θ` sending `0` to `ξ₂ = π`, both
parametrisations map `0` to `(0, 0)`, have Gram matrix `!![5]` with inverse `!![1/5]`, and push
forward `∂/∂ξ` and `∂/∂θ` to `(2, 1)` and `(-2, 1)`, yielding unequal model natural parameter
gradients `(4/5, 2/5) ≠ (4/5, -2/5)` for `L(x, y) = x`. -/
theorem appendixA2_corrected_model_dependence :
    IsSmoothDiffeomorphismOn ex2Reparam ex2Domain ex2Domain ∧
    ex2Curve 0 = 0 ∧
    ex2Curve (ex2Reparam 0) = 0 ∧
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve 0 0 =
      WithLp.toLp 2 ![2, 1] ∧
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) 0 0 =
      WithLp.toLp 2 ![-2, 1] ∧
    gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve 0 = !![5] ∧
    gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) 0 = !![5] ∧
    naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve ex2Objective
        !![(1 : ℝ) / 5] 0 = WithLp.toLp 2 ![4 / 5, 2 / 5] ∧
    naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) ex2Objective
        !![(1 : ℝ) / 5] 0 = WithLp.toLp 2 ![4 / 5, -(2 / 5)] ∧
    naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve ex2Objective
        !![(1 : ℝ) / 5] 0 ≠
      naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) ex2Objective
        !![(1 : ℝ) / 5] 0 := by
  have hdiffeo : IsSmoothDiffeomorphismOn ex2Reparam ex2Domain ex2Domain := by
    have hmaps : MapsTo ex2Reparam ex2Domain ex2Domain := fun θ ⟨hlo, hhi⟩ ↦
      ⟨by dsimp [ex2Reparam]; linarith, by dsimp [ex2Reparam]; linarith⟩
    have hinv : LeftInvOn ex2Reparam ex2Reparam ex2Domain := fun θ _ ↦ by
      ext i; fin_cases i; simp [ex2Reparam]
    have hcd : ContDiffOn ℝ ∞ ex2Reparam ex2Domain :=
      (contDiff_pi.mpr fun _ ↦ contDiff_const.sub (contDiff_pi.mp contDiff_id 0)).contDiffOn
    exact ⟨ex2Reparam, hmaps, hmaps, hinv, hinv, hcd, hcd⟩
  have h0_eq : ex2Curve 0 = 0 := toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp
  have hf0_eq : ex2Curve (ex2Reparam 0) = 0 :=
    toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp [ex2Reparam]
  have hv1 := ex2Curve_pushforwardCoordVec_zero
  have hv2 := ex2Curve_comp_pushforwardCoordVec_zero
  have hG1 : gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve 0 = !![5] := by
    ext i j; fin_cases i; fin_cases j
    simp [gramMatrix_apply, hv1, inner_tangentSpace_toLp]; norm_num
  have hG2 : gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) 0 = !![5] := by
    ext i j; fin_cases i; fin_cases j
    simp [gramMatrix_apply, hv2, inner_tangentSpace_toLp]; norm_num
  have hL_diff : DifferentiableAt ℝ ex2Objective 0 :=
    (contDiff_pi.mp ((toEuclideanCLE 2).symm.contDiff (n := ∞)) 0).differentiable (by simp) 0
  obtain ⟨hgen1, hgen2, hgen_ne⟩ := appendixA2_general_objective ex2Objective hL_diff
  dsimp only at hgen1 hgen2 hgen_ne
  have hd1 : deriv (fun ξ : ℝ ↦ ex2Objective (WithLp.toLp 2 ![Real.sin (2 * ξ), Real.sin ξ])) 0 =
      2 := by
    have h2 : HasDerivAt (fun ξ : ℝ ↦ Real.sin (2 * ξ)) (Real.cos (2 * 0) * (2 * 1)) 0 :=
      (Real.hasDerivAt_sin (2 * (0 : ℝ))).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    simpa [ex2Objective] using h2.deriv
  have hd2 :
      deriv (fun θ : ℝ ↦ ex2Objective (WithLp.toLp 2 ![-Real.sin (2 * θ), Real.sin θ])) 0 =
      -2 := by
    have h2 : HasDerivAt (fun θ : ℝ ↦ -Real.sin (2 * θ)) (-(Real.cos (2 * 0) * (2 * 1))) 0 :=
      ((Real.hasDerivAt_sin (2 * (0 : ℝ))).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul 2)).neg
    simpa [ex2Objective] using h2.deriv
  have hng1 : naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve ex2Objective
      !![(1 : ℝ) / 5] 0 = WithLp.toLp 2 ![4 / 5, 2 / 5] := by
    rw [hgen1, hd1]
    refine toLp_eq_of_coord fun i ↦ ?_
    fin_cases i
    · simp; norm_num
    · simp
  have hng2 : naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam)
      ex2Objective !![(1 : ℝ) / 5] 0 = WithLp.toLp 2 ![4 / 5, -(2 / 5)] := by
    rw [hgen2, hd2]
    refine toLp_eq_of_coord fun i ↦ ?_
    fin_cases i
    · simp; norm_num
    · simp; norm_num
  exact ⟨hdiffeo, h0_eq, hf0_eq, hv1, hv2, hG1, hG2, hng1, hng2,
    hgen_ne (by rw [hd1]; norm_num)⟩

/-- **Appendix A.2 consequence (line 725)**: On the Lissajous model `ex2Curve '' ex2Domain` with
objective `ex2Objective`, the canonical Moore–Penrose natural parameter gradient representation
`naturalParamGradRep` is not parametrisation independent. -/
theorem appendixA2_not_isParametrisationIndependent :
    ¬ IsParametrisationIndependent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (ex2Curve '' ex2Domain) ex2Objective 1) := by
  intro hind
  have hex2Domain_open : IsOpen ex2Domain :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  have hex2Curve_cd : ContDiff ℝ ∞ ex2Curve := by
    refine (toEuclideanCLE 2).contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_pi.mp contDiff_id 0))
    · exact Real.contDiff_sin.comp (contDiff_pi.mp contDiff_id 0)
  have hex2Reparam_cd : ContDiff ℝ ∞ ex2Reparam :=
    contDiff_pi.mpr fun _ ↦ contDiff_const.sub (contDiff_pi.mp contDiff_id 0)
  obtain ⟨hdiffeo, h0_eq, hf0_eq, _, _, hG1, hG2, _, _, hne⟩ :=
    appendixA2_corrected_model_dependence
  have hreparam_img : ex2Reparam '' ex2Domain = ex2Domain := by
    obtain ⟨finv, hmaps, hmaps_inv, _, hright, _, _⟩ := hdiffeo
    ext ξ
    refine ⟨?_, fun hξ ↦ ⟨finv ξ, hmaps_inv hξ, hright hξ⟩⟩
    rintro ⟨θ, hθ, rfl⟩
    exact hmaps hθ
  let P : Parametrisation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve '' ex2Domain) 1 :=
    { domain := ex2Domain
      map := ex2Curve
      isOpen_domain := hex2Domain_open
      contMDiffOn_map := hex2Curve_cd.contMDiff.contMDiffOn
      image_eq := rfl }
  let Q : Parametrisation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve '' ex2Domain) 1 :=
    { domain := ex2Domain
      map := ex2Curve ∘ ex2Reparam
      isOpen_domain := hex2Domain_open
      contMDiffOn_map := (hex2Curve_cd.comp hex2Reparam_cd).contMDiff.contMDiffOn
      image_eq := by rw [Set.image_comp, hreparam_img] }
  have h0_mem : (0 : Fin 1 → ℝ) ∈ ex2Domain :=
    ⟨by simp only [Pi.zero_apply]; linarith [Real.pi_pos],
     by simp only [Pi.zero_apply]; linarith [Real.pi_pos]⟩
  have hpinv5 : (!![(5 : ℝ)]).pinv = !![(1 : ℝ) / 5] := by
    refine (pinv_eq_of_penrose ?_ ?_ ?_ ?_).symm <;>
      (ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have heq := hind P Q 0 h0_mem 0 h0_mem (by
    change (ex2Curve ∘ ex2Reparam) 0 = ex2Curve 0
    rw [Function.comp_apply, hf0_eq, h0_eq])
  rw [naturalParamGradRep_apply, naturalParamGradRep_apply,
    mfderiv_naturalParamGrad_eq_naturalParamGradOnModel,
    mfderiv_naturalParamGrad_eq_naturalParamGradOnModel] at heq
  change naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam)
      ex2Objective
      (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex2Curve ∘ ex2Reparam) 0).pinv 0 =
    naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve ex2Objective
      (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex2Curve 0).pinv 0 at heq
  rw [hG1, hG2, hpinv5] at heq
  exact hne heq.symm

end Example2AndAppendixA2

/-! ### Appendix A.3: Reparametrisation variance on the parameter space -/

section AppendixA3

private noncomputable def ex5Map (ξ : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ξ 0 + ξ 1, 0]

private def ex5Reparam (θ : Fin 2 → ℝ) : Fin 2 → ℝ := ![2 * θ 0, θ 1]

private def ex5Objective (p : EuclideanSpace ℝ (Fin 2)) : ℝ := (p.ofLp 0) ^ 2

/-- **Appendix A.3 (lines 729–770)**:
For `φ(ξ₁, ξ₂) = (ξ₁ + ξ₂, 0)`, `f(θ₁, θ₂) = (2θ₁, θ₂)`, and `L(x, y) = x²` at `θ₀ = (1, 1)` and
`ξ₀ = f(θ₀) = (2, 1)`, we verify:
- `F(θ₀) = diag(2, 1)`, `G_φ(ξ₀) = !![1, 1; 1, 1]`, `G_ψ(θ₀) = !![4, 2; 2, 1]`,
- `G_φ(ξ₀)⁺ = !![1/4, 1/4; 1/4, 1/4]`, `G_ψ(θ₀)⁺ = !![4/25, 2/25; 2/25, 1/25]`,
- `y_Ξ = (3, 3)` and `y_Θ = (24/5, 6/5)` with `y_Ξ ≠ y_Θ`,
- `∑ i, (y_Θ i - y_Ξ i) • ∂_i^φ(ξ₀) = 0`. -/
theorem appendixA3_parameter_space_example :
    let φ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun ξ ↦ WithLp.toLp 2 ![ξ 0 + ξ 1, 0]
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ ↦ ![2 * θ 0, θ 1]
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p.ofLp 0) ^ 2
    let θ₀ : Fin 2 → ℝ := ![1, 1]
    let ξ₀ : Fin 2 → ℝ := ![2, 1]
    let F := jacobianMatrix f θ₀
    let y_Ξ := (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ ξ₀).pinv *ᵥ
      coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ L ξ₀
    let y_Θ := Fᵀ *ᵥ ((gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ ∘ f) θ₀).pinv *ᵥ
      coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ ∘ f) L θ₀)
    f θ₀ = ξ₀ ∧
    F = !![2, 0; 0, 1] ∧
    gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ ξ₀ = !![1, 1; 1, 1] ∧
    gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ ∘ f) θ₀ = !![4, 2; 2, 1] ∧
    (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ ξ₀).pinv =
      !![(1 : ℝ) / 4, 1 / 4; 1 / 4, 1 / 4] ∧
    (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ ∘ f) θ₀).pinv =
      !![(4 : ℝ) / 25, 2 / 25; 2 / 25, 1 / 25] ∧
    y_Ξ = ![3, 3] ∧
    y_Θ = ![24 / 5, 6 / 5] ∧
    y_Ξ ≠ y_Θ ∧
    ∑ i : Fin 2, (y_Θ i - y_Ξ i) •
      pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ ξ₀ i = 0 := by
  intro φ f L θ₀ ξ₀ F y_Ξ y_Θ
  dsimp only [F, y_Ξ, y_Θ]
  change ex5Reparam θ₀ = ξ₀ ∧ _
  have hfθ₀ : ex5Reparam θ₀ = ξ₀ := by
    ext i; fin_cases i <;> simp [ex5Reparam, θ₀, ξ₀]
  have hf_fd : HasFDerivAt ex5Reparam
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | 0 => (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
        | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) θ₀ := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).const_mul 2
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hF : jacobianMatrix ex5Reparam θ₀ = !![2, 0; 0, 1] := by
    ext i j; simp only [jacobianMatrix_apply, hf_fd.fderiv]; fin_cases i <;> fin_cases j <;> simp
  have hφ_fd : HasFDerivAt ex5Map
      ((toEuclideanCLE 2).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          match i with
          | 0 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
          | 1 => 0)) ξ₀ := by
    refine hasFDerivAt_toLp (hasFDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.add
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    · exact hasFDerivAt_const (0 : ℝ) ξ₀
  have hψ_fd : HasFDerivAt (ex5Map ∘ ex5Reparam)
      ((toEuclideanCLE 2).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          match i with
          | 0 => ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
          | 1 => 0)) θ₀ := by
    have hφ_fd' := hφ_fd
    rw [← hfθ₀] at hφ_fd'
    have hcomp := hφ_fd'.comp θ₀ hf_fd
    convert hcomp using 1
    ext v i; fin_cases i <;> simp [toEuclideanCLE]
  have hvφ0 : pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ξ₀ 0 =
      WithLp.toLp 2 ![1, 0] := by
    rw [pushforwardCoordVec_of_hasFDerivAt hφ_fd 0]
    exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp
  have hvφ1 : pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ξ₀ 1 =
      WithLp.toLp 2 ![1, 0] := by
    rw [pushforwardCoordVec_of_hasFDerivAt hφ_fd 1]
    exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp
  have hvψ0 : pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) θ₀ 0 =
      WithLp.toLp 2 ![2, 0] := by
    rw [pushforwardCoordVec_of_hasFDerivAt hψ_fd 0]
    exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp
  have hvψ1 : pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) θ₀ 1 =
      WithLp.toLp 2 ![1, 0] := by
    rw [pushforwardCoordVec_of_hasFDerivAt hψ_fd 1]
    exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp
  have hGφ : gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ξ₀ = !![1, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gramMatrix_apply, hvφ0, hvφ1, inner_tangentSpace_toLp]
  have hGψ : gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) θ₀ =
      !![4, 2; 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gramMatrix_apply, hvψ0, hvψ1, inner_tangentSpace_toLp]; norm_num
  have hmpφ : (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ξ₀).pinv =
      !![(1 : ℝ) / 4, 1 / 4; 1 / 4, 1 / 4] := by
    rw [hGφ]
    refine (pinv_eq_of_penrose ?_ ?_ ?_ ?_).symm <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hmpψ :
      (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) θ₀).pinv =
      !![(4 : ℝ) / 25, 2 / 25; 2 / 25, 1 / 25] := by
    rw [hGψ]
    refine (pinv_eq_of_penrose ?_ ?_ ?_ ?_).symm <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hL_cd : ContDiff ℝ ∞ ex5Objective :=
    (contDiff_pi.mp ((toEuclideanCLE 2).symm.contDiff) 0).pow 2
  have hgφ : coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ex5Objective ξ₀ = ![6, 6] := by
    have hs := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.add
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).pow 2 (x := ξ₀)
    ext i
    rw [coordGrad_eq_of_eq hφ_fd.differentiableAt.mdifferentiableAt
      (hL_cd.contMDiff.mdifferentiableAt (by simp))
      (funext fun ξ ↦ by simp [ex5Objective, ex5Map]) hs i]
    fin_cases i <;> simp [ξ₀] <;> norm_num
  have hgψ : coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) ex5Objective θ₀ =
      ![12, 6] := by
    have hs :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.const_mul
        2).add (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).pow 2
        (x := θ₀)
    ext i
    rw [coordGrad_eq_of_eq hψ_fd.differentiableAt.mdifferentiableAt
      (hL_cd.contMDiff.mdifferentiableAt (by simp))
      (funext fun θ ↦ by simp [ex5Objective, ex5Map, ex5Reparam]) hs i]
    fin_cases i <;> simp [θ₀] <;> norm_num
  have hyΞ : (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ξ₀).pinv *ᵥ
      coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ex5Objective ξ₀ = ![3, 3] := by
    ext i; rw [hmpφ, hgφ]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hyΘ : (jacobianMatrix ex5Reparam θ₀)ᵀ *ᵥ
      ((gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) θ₀).pinv *ᵥ
        coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) ex5Objective θ₀) =
      ![24 / 5, 6 / 5] := by
    ext i; rw [hF, hmpψ, hgψ]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hy_neq : (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ξ₀).pinv *ᵥ
      coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ex5Objective ξ₀ ≠
      (jacobianMatrix ex5Reparam θ₀)ᵀ *ᵥ
        ((gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) θ₀).pinv *ᵥ
          coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) ex5Objective θ₀) := by
    rw [hyΞ, hyΘ]; intro h; have h0 := congr_fun h 0; norm_num at h0
  have hpush_zero : ∑ i : Fin 2,
      (((jacobianMatrix ex5Reparam θ₀)ᵀ *ᵥ
        ((gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) θ₀).pinv *ᵥ
          coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) ex5Objective θ₀)) i -
        ((gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ξ₀).pinv *ᵥ
          coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ex5Objective ξ₀) i) •
      pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ξ₀ i = 0 := by
    rw [Fin.sum_univ_two, hvφ0, hvφ1, hyΘ, hyΞ]
    erw [← add_smul]
    have hc : (![(24 : ℝ) / 5, 6 / 5] 0 - ![3, 3] 0) +
        (![(24 : ℝ) / 5, 6 / 5] 1 - ![3, 3] 1) = 0 := by norm_num
    erw [hc, zero_smul]
  exact ⟨hfθ₀, hF, hGφ, hGψ, hmpφ, hmpψ, hyΞ, hyΘ, hy_neq, hpush_zero⟩

/-- **Appendix A.3 consequence**: The natural parameter gradient representation is not
reparametrisation invariant on the parameter space. -/
theorem appendixA3_not_isReparametrisationInvariantOnParamSpace :
    let φ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun ξ ↦ WithLp.toLp 2 ![ξ 0 + ξ 1, 0]
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p.ofLp 0) ^ 2
    ¬ IsReparametrisationInvariantOnParamSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Set.range φ) L 2) := by
  intro φ L hparam
  have hφ_def : φ = ex5Map := rfl
  have hL_def : L = ex5Objective := rfl
  rw [hφ_def, hL_def] at hparam
  let finv : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ![ξ 0 / 2, ξ 1]
  let θ₀ : Fin 2 → ℝ := ![1, 1]
  let ξ₀ : Fin 2 → ℝ := ![2, 1]
  have hf_cd : ContDiff ℝ ∞ ex5Reparam := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const.mul (contDiff_pi.mp contDiff_id 0)
    · exact contDiff_pi.mp contDiff_id 1
  have hfinv_cd : ContDiff ℝ ∞ finv := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (contDiff_pi.mp contDiff_id 0).div_const 2
    · exact contDiff_pi.mp contDiff_id 1
  have hφ_cd : ContDiff ℝ ∞ ex5Map := by
    refine (toEuclideanCLE 2).contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (contDiff_pi.mp contDiff_id 0).add (contDiff_pi.mp contDiff_id 1)
    · exact contDiff_const
  have hsurj : Surjective ex5Reparam := fun y ↦ ⟨finv y, by
    ext i; fin_cases i
    · simp [ex5Reparam, finv]; ring
    · simp [ex5Reparam, finv]⟩
  let P : Parametrisation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Set.range ex5Map) 2 :=
    { domain := Set.univ
      map := ex5Map
      isOpen_domain := isOpen_univ
      contMDiffOn_map := hφ_cd.contMDiff.contMDiffOn
      image_eq := Set.image_univ }
  let Q : Parametrisation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Set.range ex5Map) 2 :=
    { domain := Set.univ
      map := ex5Map ∘ ex5Reparam
      isOpen_domain := isOpen_univ
      contMDiffOn_map := (hφ_cd.comp hf_cd).contMDiff.contMDiffOn
      image_eq := by rw [Set.image_univ, Set.range_comp, hsurj.range_eq, Set.image_univ] }
  have hdiffeo : IsSmoothDiffeomorphismOn ex5Reparam Set.univ Set.univ :=
    ⟨finv, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
      fun x _ ↦ by ext i; fin_cases i <;> simp [ex5Reparam, finv],
      fun y _ ↦ by
        ext i; fin_cases i
        · simp [ex5Reparam, finv]; ring
        · simp [ex5Reparam, finv],
      hf_cd.contDiffOn, hfinv_cd.contDiffOn⟩
  have heq_param := hparam P Q ex5Reparam hdiffeo (fun _ _ ↦ rfl) θ₀ trivial trivial
  obtain ⟨hfθ₀, _, _, _, _, _, hyΞ, hyΘ, hy_neq, _⟩ := appendixA3_parameter_space_example
  have hfθ₀' : ex5Reparam θ₀ = ξ₀ := hfθ₀
  have hcoord := congr_arg
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ex5Reparam θ₀)) heq_param
  have hLHS : NormedSpace.fromTangentSpace (𝕜 := ℝ) (ex5Reparam θ₀)
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ex5Reparam θ₀
        (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Set.range ex5Map)
          ex5Objective 2 Q θ₀ trivial)) =
      (jacobianMatrix ex5Reparam θ₀)ᵀ *ᵥ
        ((gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) θ₀).pinv *ᵥ
          coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) ex5Objective θ₀) := by
    have hpf := paramSpacePushforward_formula 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Objective
      (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) θ₀).pinv
      (hφ_cd.contMDiff.mdifferentiableAt (by simp)) (hf_cd.differentiable (by simp) θ₀)
    have hcg := coordGrad_comp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Objective
      (hφ_cd.contMDiff.mdifferentiableAt (by simp)) (hf_cd.differentiable (by simp) θ₀)
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (ex5Reparam θ₀)
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ex5Reparam θ₀
        (naturalParamGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) ex5Objective
          (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex5Map ∘ ex5Reparam) θ₀).pinv θ₀)) = _
    rw [hpf, hcg]
  have hRHS : NormedSpace.fromTangentSpace (𝕜 := ℝ) (ex5Reparam θ₀)
      (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Set.range ex5Map)
        ex5Objective 2 P (ex5Reparam θ₀) trivial) =
      (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ξ₀).pinv *ᵥ
        coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ex5Objective ξ₀ := by
    have hsub : NormedSpace.fromTangentSpace (𝕜 := ℝ) (ex5Reparam θ₀)
        (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Set.range ex5Map)
          ex5Objective 2 P (ex5Reparam θ₀) trivial) =
        (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map (ex5Reparam θ₀)).pinv *ᵥ
          coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex5Map ex5Objective (ex5Reparam θ₀) := by
      rw [naturalParamGradRep_apply 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Set.range ex5Map)
          ex5Objective 2 P (ex5Reparam θ₀) trivial,
        naturalParamGrad_def, ContinuousLinearEquiv.apply_symm_apply]
    rw [hsub, hfθ₀']
  exact hy_neq ((hLHS.symm.trans hcoord).trans hRHS).symm

end AppendixA3

end Papers.arxiv_2206_15273
