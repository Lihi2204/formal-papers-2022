module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sema Kazan, Cumali Yıldırım, "Screen Almost
   Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds", arXiv:2210.04509,
   https://arxiv.org/abs/2210.04509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04509.Example
public import Papers.arxiv_2210_04509.MetricAndIntegrability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Differential Verification of Example 1, Operator Domain Notes, and Non-Vacuity Witnesses

This module provides:
1. Explicit computation of the differential `mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Map α β) y` of the
   nonlinear immersion `F(u, v, t, m, n, l, w)` (`main.tex:499-504`), verifying that its partial
   derivatives along `(u, v, t, m, n, l, w)` reproduce `{F₁, F₂, F₃, F₄, F₅, F₇, F₆}`
   (`main.tex:507-520`) and specialize at `(0, 0, π/2, 0, 0, 0, 0)` (`α = β = 0`) to
   `ex1LinearMap` up to the `(l, w)` coordinate order.
2. Concrete operator-domain witness `erratum_theoremFG_domain` on `ex1SASI` (`Example 1`) for
   Theorems `\label{F}` and `\label{G}`.
3. Joint smooth-extension non-vacuity witness `ex1_joint_hypotheses` on `ex1SASI`.
4. Explicit 2-dimensional totally lightlike SASI-lightlike submanifold `exTLSASI` of `ℝ⁴₂` and
   joint non-vacuity witness `exTotallyLightlike_joint_witness` for Theorem 1(i)–(ii).

## Main declarations

- `Papers.arxiv_2210_04509.example1FDeriv`, `example1FDeriv_apply`: tangent linear map of
  `example1Map α β`.
- `Papers.arxiv_2210_04509.mfderiv_example1Map_apply`: explicit formula for the differential of
  `example1Map α β` at every point `y : V7`.
- `Papers.arxiv_2210_04509.mfderiv_example1Map_basepoint`: evaluation at `(0, 0, π/2, 0, 0, 0, 0)`
  for `α = β = 0`.
- `Papers.arxiv_2210_04509.erratum_theoremFG_domain`: witness to the transversal operator
  domain/metric notation in Theorems `\label{F}` and `\label{G}` (`main.tex:982-1039`).
- `Papers.arxiv_2210_04509.ex1_joint_hypotheses`: simultaneous satisfaction of smooth-extension
  and tangential `J`-differentiability hypotheses on `ex1SASI`.
- `Papers.arxiv_2210_04509.exTLMap`, `exTLMetric`, `exTLCov`, `exTLIsKaehler`, `exTLLightlike`,
  `exTLSASI`, `exTotallyLightlike_joint_witness`: 2-dimensional nonempty totally lightlike
  `SASISubmanifold` of `(ℝ⁴₂, stdIndefiniteBilin, stdIndefiniteJ)` witnessing Theorem 1(i)–(ii).

## Source correspondence

From `main.tex` (`arXiv:2210.04509v1`):
- Example 1 Jacobian frame (`main.tex:499-520`): `mfderiv_example1Map_apply`,
  `mfderiv_example1Map_basepoint`
- Theorem 1(i)–(ii) (`main.tex:620-652`): `exTotallyLightlike_joint_witness`
- Theorems `\label{F}` and `\label{G}` (`main.tex:982-1039`): `erratum_theoremFG_domain`

## Formalization Notes

See `Papers/arxiv_2210_04509/README.md` (`## Formalization Notes`):
- Note 2 (Theorem 1(ii) screen-trivial formulation vs. strict `IsIsotropic`) is witnessed by
  `exTotallyLightlike_joint_witness`.
- Note 6 (operator domains in Theorems `\label{F}` and `\label{G}`) is witnessed on `ex1SASI` by
  `erratum_theoremFG_domain`.
- The curved SASI counterexamples for Notes 3–6 (Theorem 5(i), Theorems `\label{C}`, and
  `\label{G}`) live in `Papers/arxiv_2210_04509/CurvedCounterexamples.lean`.
-/

public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

/-! ### 1. Differential of the Nonlinear Example 1 Immersion (`main.tex:499-520`) -/

/-- Tangent linear map `y' ↦ ∑ ∂_i F(y) y'_i` of `example1Map α β` at `y : V7`. -/
@[expose] def example1FDeriv (α β : ℝ) (y : V7) : V7 →L[ℝ] V12 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦
        h 0 • ex1F1 α + h 1 • ex1F2 α + h 2 • ex1F3 (y 2) (y 3) +
          h 3 • ex1F4 (y 2) (y 3) + h 4 • ex1F5 β + h 6 • ex1F6 β + h 5 • ex1F7 (y 5)
      map_add' := fun _ _ ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul]
        module
      map_smul' := fun _ _ ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
          RingHom.id_apply] }

theorem example1FDeriv_apply (α β : ℝ) (y h : V7) :
    example1FDeriv α β y h =
      h 0 • ex1F1 α + h 1 • ex1F2 α + h 2 • ex1F3 (y 2) (y 3) +
        h 3 • ex1F4 (y 2) (y 3) + h 4 • ex1F5 β + h 6 • ex1F6 β + h 5 • ex1F7 (y 5) := rfl

private theorem hasFDerivAt_coord (i : Fin 7) (y : V7) :
    HasFDerivAt (fun z : V7 ↦ z i) (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 7 ↦ ℝ) i) y :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 7 ↦ ℝ) i).hasFDerivAt

private theorem hasFDerivAt_example1Map_pi (α β : ℝ) (y : V7) :
    HasFDerivAt (fun z : V7 ↦ fun i : Fin 12 ↦ example1Map α β z i)
      (ContinuousLinearMap.pi fun i : Fin 12 ↦
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 12 ↦ ℝ) i).comp (example1FDeriv α β y)) y := by
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · exact (hasFDerivAt_coord 0 y).congr_fderiv (by
      ext h; simp [example1FDeriv_apply])
  · exact (hasFDerivAt_coord 1 y).congr_fderiv (by
      ext h; simp [example1FDeriv_apply])
  · exact (HasFDerivAt.cos (hasFDerivAt_coord 2 y)).neg.congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (HasFDerivAt.sin (hasFDerivAt_coord 2 y)).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact ((HasFDerivAt.neg (hasFDerivAt_coord 2 y)).mul
        (HasFDerivAt.cos (hasFDerivAt_coord 3 y))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact ((HasFDerivAt.neg (hasFDerivAt_coord 2 y)).mul
        (HasFDerivAt.sin (hasFDerivAt_coord 3 y))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (((hasFDerivAt_coord 4 y).mul_const (Real.cos β)).sub
        ((hasFDerivAt_coord 6 y).mul_const (Real.sin β))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (((hasFDerivAt_coord 4 y).mul_const (Real.sin β)).add
        ((hasFDerivAt_coord 6 y).mul_const (Real.cos β))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (HasFDerivAt.cos (hasFDerivAt_coord 5 y)).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (HasFDerivAt.sin (hasFDerivAt_coord 5 y)).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (((hasFDerivAt_coord 0 y).mul_const (Real.cos α)).sub
        ((hasFDerivAt_coord 1 y).mul_const (Real.sin α))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (((hasFDerivAt_coord 0 y).mul_const (Real.sin α)).add
        ((hasFDerivAt_coord 1 y).mul_const (Real.cos α))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)

/-- **Differential of `example1Map α β` (`main.tex:499-520`)**: at every `y : V7`, the manifold
differential of `example1Map α β` equals `example1FDeriv α β y`, whose coordinate partials along
`(u, v, t, m, n, l, w)` are `F₁, F₂, F₃, F₄, F₅, F₇, F₆`. -/
theorem mfderiv_example1Map_apply (α β : ℝ) (y h : V7) :
    mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Map α β) y h =
      h 0 • ex1F1 α + h 1 • ex1F2 α + h 2 • ex1F3 (y 2) (y 3) +
        h 3 • ex1F4 (y 2) (y 3) + h 4 • ex1F5 β + h 6 • ex1F6 β + h 5 • ex1F7 (y 5) := by
  have hcomp : HasFDerivAt (example1Map α β) (example1FDeriv α β y) y := by
    have h1 := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 ↦ ℝ)).symm.hasFDerivAt).comp y
      (hasFDerivAt_example1Map_pi α β y)
    have hfun : ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 ↦ ℝ)).symm ∘
        fun z : V7 ↦ fun i : Fin 12 ↦ example1Map α β z i) = example1Map α β := rfl
    have hder :
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 ↦ ℝ)).symm :
            (Fin 12 → ℝ) →L[ℝ] V12).comp
          (ContinuousLinearMap.pi fun i : Fin 12 ↦
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 12 ↦ ℝ) i).comp (example1FDeriv α β y)) =
          example1FDeriv α β y := by
      ext v j
      rfl
    rw [hfun, hder] at h1
    exact h1
  rw [hcomp.hasMFDerivAt.mfderiv]
  rfl

/-- At `y₀ = (0, 0, π/2, 0, 0, 0, 0)` with `α = β = 0`, the differential of `example1Map`
evaluated on `(y₀, y₁, y₂, y₃, y₄, y₆, y₅)` agrees identically with `ex1LinearMap` on
`(y₀, y₁, y₂, y₃, y₄, y₅, y₆)`. -/
theorem mfderiv_example1Map_basepoint (h : V7) :
    let y₀ : V7 := (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![0, 0, Real.pi / 2, 0, 0, 0, 0]
    let h_swap : V7 := (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![h 0, h 1, h 2, h 3, h 4, h 6, h 5]
    mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Map 0 0) y₀ h = ex1LinearMap h_swap := by
  intro y₀ h_swap
  have h1 := mfderiv_example1Map_apply 0 0 y₀ h
  change mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Map 0 0) y₀ h = ex1LinearMap h_swap
  rw [h1, ex1LinearMap_apply]
  have hy2 : y₀ 2 = Real.pi / 2 := rfl
  have hy3 : y₀ 3 = 0 := rfl
  have hy5 : y₀ 5 = 0 := rfl
  have hs0 : h_swap 0 = h 0 := rfl
  have hs1 : h_swap 1 = h 1 := rfl
  have hs2 : h_swap 2 = h 2 := rfl
  have hs3 : h_swap 3 = h 3 := rfl
  have hs4 : h_swap 4 = h 4 := rfl
  have hs5 : h_swap 5 = h 6 := rfl
  have hs6 : h_swap 6 = h 5 := rfl
  rw [hy2, hy3, hy5, hs0, hs1, hs2, hs3, hs4, hs5, hs6]

/-! ### 2. Operator Domain Witness for Theorems `\label{F}` and `\label{G}` -/

/-- **Formalization Note 6 (`main.tex:982-1039`, Theorems `\label{F}` and `\label{G}` domains)**:
On `ex1SASI`, `E = W₁(π/2) ∈ μ 0` lies in the transversal bundle `S(T_0 N^⊥)` and is not in the
range of `dι_0 : T_0 N → T_{ι(0)} M`; the operators `B` (`tanTransvJ`) and `C_s` acting on
`S(T_0 N^⊥)` send `E` to `B E = -(1/2) e₇ 2 ≠ 0` and `C_s E = -(1/2) W₃(π/2, 0) ≠ 0`. -/
theorem erratum_theoremFG_domain :
    v12ToTangentV12 (ex1LinearMap (0 : V7)) (ex1W1 (Real.pi / 2)) ∈ ex1SASI.mu (0 : V7) ∧
      v12ToTangentV12 (ex1LinearMap (0 : V7)) (ex1W1 (Real.pi / 2)) ∉
        LinearMap.range (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap (0 : V7)).toLinearMap ∧
      ex1SASI.tanTransvJ (0 : V7)
        (v12ToTangentV12 (ex1LinearMap (0 : V7)) (ex1W1 (Real.pi / 2))) ≠ 0 ∧
      tangentV12ToV12 ((ex1Lightlike.screenTransvProj (0 : V7)
        (indefR12J (ex1LinearMap (0 : V7))
          (v12ToTangentV12 (ex1LinearMap (0 : V7)) (ex1W1 (Real.pi / 2)))) :
        TangentSpace 𝓘(ℝ, V12) (ex1LinearMap (0 : V7)))) ≠ (0 : V12) := by
  have hE_mu : (ex1W1 (Real.pi / 2) : V12) ∈ ex1D2Sub ⊔ ex1D3Sub :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
  have hE_scr : (ex1W1 (Real.pi / 2) : V12) ∈ ex1ScreenTransvSub :=
    Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
  have hJE : indefR12J (ex1LinearMap (0 : V7))
        (v12ToTangentV12 (ex1LinearMap (0 : V7)) (ex1W1 (Real.pi / 2))) =
      v12ToTangentV12 (ex1LinearMap (0 : V7))
        (ex1LinearMap (-(1 / 2 : ℝ) • e7 2) + (-(1 / 2 : ℝ) • ex1W3 (Real.pi / 2) 0)) := by
    simp only [indefR12J_toEndomorphism]
    have h1 := (ex1_J_relations 0 0 (Real.pi / 2) 0 0 (by positivity)).2.2.2.2.2.2.1
    change indefR12J₀ (ex1W1 (Real.pi / 2)) =
      ex1LinearMap (-(1 / 2 : ℝ) • e7 2) + (-(1 / 2 : ℝ) • ex1W3 (Real.pi / 2) 0)
    rw [h1, map_smul, ex1LinearMap_e7_2, sub_eq_add_neg]
    congr 1
    exact (neg_smul (1 / 2 : ℝ) _).symm
  have hmem : (-(1 / 2 : ℝ) • ex1W3 (Real.pi / 2) 0 : V12) ∈ ex1ScreenTransvSub :=
    Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_singleton _))))
  refine ⟨hE_mu, ?_, ?_, ?_⟩
  · intro hran
    have hmem_inf : v12ToTangentV12 (ex1LinearMap (0 : V7)) (ex1W1 (Real.pi / 2)) ∈
        LinearMap.range (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap (0 : V7)).toLinearMap ⊓
          (ex1Lightlike.lightlikeTransversal (0 : V7) ⊔
            ex1Lightlike.screenTransversal (0 : V7)) :=
      ⟨hran, Submodule.mem_sup_right hE_scr⟩
    rw [(ex1Lightlike.isCompl_tangent_transversal (0 : V7)).inf_eq_bot,
      Submodule.mem_bot] at hmem_inf
    have h0' : ex1W1 (Real.pi / 2) = 0 := congrArg tangentV12ToV12 hmem_inf
    have h3 := congrFun (congrArg WithLp.ofLp h0') 3
    simp at h3
  · intro hB0
    have hp := ex1_tanProj_apply (0 : V7) (-(1 / 2 : ℝ) • e7 2)
      (-(1 / 2 : ℝ) • ex1W3 (Real.pi / 2) 0) hmem
    have hB_eq : tangentV7ToV7 (ex1SASI.tanTransvJ (0 : V7)
        (v12ToTangentV12 (ex1LinearMap (0 : V7)) (ex1W1 (Real.pi / 2)))) =
        -(1 / 2 : ℝ) • e7 2 := by
      rw [SASISubmanifold.tanTransvJ_apply, hJE]
      exact hp
    rw [hB0] at hB_eq
    have hB_eq' : (0 : V7) = -(1 / 2 : ℝ) • e7 2 := hB_eq
    have h2 := congrFun (congrArg WithLp.ofLp hB_eq') 2
    simp at h2
  · intro hC0
    have hp := ex1_screenTransvProj_apply (0 : V7) (-(1 / 2 : ℝ) • e7 2)
      (-(1 / 2 : ℝ) • ex1W3 (Real.pi / 2) 0) hmem
    have hC_eq : tangentV12ToV12 ((ex1Lightlike.screenTransvProj (0 : V7)
        (indefR12J (ex1LinearMap (0 : V7))
          (v12ToTangentV12 (ex1LinearMap (0 : V7)) (ex1W1 (Real.pi / 2)))) :
        TangentSpace 𝓘(ℝ, V12) (ex1LinearMap (0 : V7)))) =
        -(1 / 2 : ℝ) • ex1W3 (Real.pi / 2) 0 := by
      rw [hJE]
      exact hp
    rw [hC0] at hC_eq
    have h2 := congrFun (congrArg WithLp.ofLp hC_eq) 2
    simp at h2

/-! ### 3. Joint Non-Vacuity Witness for Smooth Extendability Hypotheses -/

private theorem ex1_tanProj_const (y : V7) (z : V12) :
    tangentV7ToV7 (ex1Lightlike.tanProj y (v12ToTangentV12 (ex1LinearMap y) z)) =
      tangentV7ToV7 (ex1Lightlike.tanProj (0 : V7) (v12ToTangentV12 (ex1LinearMap 0) z)) := by
  let z₀ : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0) := v12ToTangentV12 (ex1LinearMap 0) z
  have hd := ex1Lightlike.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj 0 z₀
  rw [mfderiv_ex1LinearMap] at hd
  have hL : v12ToTangentV12 (ex1LinearMap y)
      (tangentV12ToV12 (ex1Lightlike.ltrProj 0 z₀ : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0))) ∈
      ex1Lightlike.lightlikeTransversal y := (ex1Lightlike.ltrProj 0 z₀).2
  have hS : v12ToTangentV12 (ex1LinearMap y)
      (tangentV12ToV12
        (ex1Lightlike.screenTransvProj 0 z₀ : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0))) ∈
      ex1Lightlike.screenTransversal y := (ex1Lightlike.screenTransvProj 0 z₀).2
  have hzy : v12ToTangentV12 (ex1LinearMap y) z =
      mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap y
        (v7ToTangentV7 y (tangentV7ToV7 (ex1Lightlike.tanProj 0 z₀))) +
      v12ToTangentV12 (ex1LinearMap y)
        (tangentV12ToV12 (ex1Lightlike.ltrProj 0 z₀ : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0))) +
      v12ToTangentV12 (ex1LinearMap y)
        (tangentV12ToV12
          (ex1Lightlike.screenTransvProj 0 z₀ : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0))) := by
    rw [mfderiv_ex1LinearMap]
    exact hd
  rw [hzy, map_add, map_add, ex1Lightlike.tanProj_mfderiv,
    ex1Lightlike.tanProj_of_mem_ltr y hL,
    ex1Lightlike.tanProj_of_mem_screenTransversal y hS, add_zero, add_zero]
  rfl

/-- **Joint hypothesis satisfiability on Example 1 (`ex1SASI`)**: all local smooth-extension and
tangential `J`-differentiability hypotheses (`DiffSectionExtendable`, `SubbundleSmoothExt` for
`Rad`, `D`, `D^*`, and `D''`, `hrad_J_ext`, and `hT_mdiff`) hold simultaneously on the proper
SASI-lightlike submanifold `ex1SASI` of `ℝ¹²₂`. -/
theorem ex1_joint_hypotheses :
    ex1SASI.DiffSectionExtendable ∧
      ex1SASI.SubbundleSmoothExt
        (PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap) ∧
      ex1SASI.SubbundleSmoothExt ex1SASI.D ∧
      ex1SASI.SubbundleSmoothExt ex1SASI.Dstar ∧
      ex1SASI.SubbundleSmoothExt ex1SASI.Dplus ∧
      (∀ (x : V7) (Y : Π y : V7, TangentSpace 𝓘(ℝ, V7) y),
        DifferentiableAt ℝ (fun y : V7 ↦ tangentV7ToV7 (Y y)) x →
        (∀ y, Y y ∈
          PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap y) →
        ∃ JY_tan : Π y : V7, TangentSpace 𝓘(ℝ, V7) y,
          DifferentiableAt ℝ (fun y : V7 ↦ tangentV7ToV7 (JY_tan y)) x ∧
            ∀ y, mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap y (JY_tan y) =
              indefR12J (ex1LinearMap y)
                (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap y (Y y))) ∧
      (∀ (x : V7) (Y : Π y : V7, TangentSpace 𝓘(ℝ, V7) y),
        DifferentiableAt ℝ (fun y : V7 ↦ tangentV7ToV7 (Y y)) x →
        DifferentiableAt ℝ (fun y : V7 ↦ tangentV7ToV7 (ex1SASI.tanJ y (Y y))) x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x Y hY
    simp only [mdifferentiableAt_section, trivializationAt_model_space_apply] at hY
    have hY' : DifferentiableAt ℝ (fun y : V7 ↦ tangentV7ToV7 (Y y)) x := hY.differentiableAt
    refine ⟨fun z : V12 ↦
        v12ToTangentV12 z (ex1LinearMap (tangentV7ToV7 (Y (ex1LinearLeftInv z)))), ?_, ?_⟩
    · simp only [mdifferentiableAt_section, trivializationAt_model_space_apply]
      have hleft : ex1LinearLeftInv (ex1LinearMap x) = x := ex1LinearMap_leftInverse x
      have hcomp : DifferentiableAt ℝ
          (fun z : V12 ↦ ex1LinearMap (tangentV7ToV7 (Y (ex1LinearLeftInv z))))
          (ex1LinearMap x) :=
        ex1LinearMap.differentiableAt.comp (ex1LinearMap x)
          ((hleft ▸ hY').comp (ex1LinearMap x) ex1LinearLeftInv.differentiableAt)
      exact hcomp.mdifferentiableAt
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      simp only [mfderiv_ex1LinearMap]
      rw [ex1LinearMap_leftInverse y]
      rfl
  · intro x v hv
    refine ⟨fun y ↦ v7ToTangentV7 y (tangentV7ToV7 v), ?_, fun y ↦ ?_, rfl⟩
    · simp only [mdifferentiableAt_section, trivializationAt_model_space_apply]
      exact mdifferentiableAt_const
    · rw [ex1_rad_eq] at hv ⊢
      exact hv
  · intro x v hv
    refine ⟨fun y ↦ v7ToTangentV7 y (tangentV7ToV7 v), ?_, fun _ ↦ hv, rfl⟩
    simp only [mdifferentiableAt_section, trivializationAt_model_space_apply]
    exact mdifferentiableAt_const
  · intro x v hv
    refine ⟨fun y ↦ v7ToTangentV7 y (tangentV7ToV7 v), ?_, fun _ ↦ hv, rfl⟩
    simp only [mdifferentiableAt_section, trivializationAt_model_space_apply]
    exact mdifferentiableAt_const
  · intro x v hv
    refine ⟨fun y ↦ v7ToTangentV7 y (tangentV7ToV7 v), ?_, fun _ ↦ hv, rfl⟩
    simp only [mdifferentiableAt_section, trivializationAt_model_space_apply]
    exact mdifferentiableAt_const
  · intro x Y hY' hYrad
    let p0 : V7 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 7 ↦ ℝ) 0
    let p1 : V7 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 7 ↦ ℝ) 1
    refine ⟨fun y ↦ v7ToTangentV7 y
        (-(p1 (tangentV7ToV7 (Y y))) • e7 0 + (p0 (tangentV7ToV7 (Y y))) • e7 1), ?_, fun y ↦ ?_⟩
    · have hd0 : DifferentiableAt ℝ (fun y : V7 ↦ p0 (tangentV7ToV7 (Y y))) x :=
        p0.differentiableAt.comp x hY'
      have hd1 : DifferentiableAt ℝ (fun y : V7 ↦ p1 (tangentV7ToV7 (Y y))) x :=
        p1.differentiableAt.comp x hY'
      exact (hd1.neg.smul_const (e7 0)).add (hd0.smul_const (e7 1))
    · have hy_rad : tangentV7ToV7 (Y y) ∈ ex1RadSub :=
        (ex1_rad_eq_aux y (tangentV7ToV7 (Y y))).mp (hYrad y)
      rw [Submodule.mem_span_pair] at hy_rad
      rcases hy_rad with ⟨a, b, hab⟩
      have ha : p0 (tangentV7ToV7 (Y y)) = a := by
        have h0 := congrFun (congrArg WithLp.ofLp hab.symm) 0
        simpa [p0] using h0
      have hb : p1 (tangentV7ToV7 (Y y)) = b := by
        have h1 := congrFun (congrArg WithLp.ofLp hab.symm) 1
        simpa [p1] using h1
      have hJ0 : indefR12J₀ (ex1F1 0) = ex1F2 0 :=
        (ex1_J_relations 0 0 1 0 0 one_ne_zero).1
      have hJ1 : indefR12J₀ (ex1F2 0) = -ex1F1 0 := by
        rw [← hJ0, indefR12J₀_sq]
      simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
      change ex1LinearMap (-(p1 (tangentV7ToV7 (Y y))) • e7 0 +
          (p0 (tangentV7ToV7 (Y y))) • e7 1) =
        indefR12J₀ (ex1LinearMap (tangentV7ToV7 (Y y)))
      rw [ha, hb, ← hab, map_add ex1LinearMap, map_smul ex1LinearMap, map_smul ex1LinearMap,
        ex1LinearMap_e7_0, ex1LinearMap_e7_1, map_add ex1LinearMap, map_smul ex1LinearMap,
        map_smul ex1LinearMap, ex1LinearMap_e7_0, ex1LinearMap_e7_1, map_add indefR12J₀,
        map_smul indefR12J₀, map_smul indefR12J₀, hJ0, hJ1, smul_neg, neg_smul, add_comm]
  · intro x Y hY'
    let proj0 : V12 →L[ℝ] V7 := LinearMap.toContinuousLinearMap (ex1Lightlike.tanProj (0 : V7))
    have hfun : (fun y : V7 ↦ tangentV7ToV7 (ex1SASI.tanJ y (Y y))) =
        fun y : V7 ↦ proj0 (indefR12J₀ (ex1LinearMap (tangentV7ToV7 (Y y)))) := by
      ext y i
      have hp := ex1_tanProj_const y (indefR12J₀ (ex1LinearMap (tangentV7ToV7 (Y y))))
      have htan : tangentV7ToV7 (ex1SASI.tanJ y (Y y)) =
          tangentV7ToV7 (ex1Lightlike.tanProj y (v12ToTangentV12 (ex1LinearMap y)
            (indefR12J₀ (ex1LinearMap (tangentV7ToV7 (Y y)))))) := by
        rw [SASISubmanifold.tanJ_apply]
        simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
        rfl
      rw [htan, hp]
      rfl
    rw [hfun]
    exact proj0.differentiableAt.comp x
      (indefR12J₀.differentiableAt.comp x
        (ex1LinearMap.differentiableAt.comp x hY'))

/-! ### 4. Totally Lightlike SASI-Lightlike Submanifold Witness in `ℝ⁴₂` (`Theorem 1`) -/

private def tangentV4ToV4 {x : EuclideanSpace ℝ (Fin 4)}
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) : EuclideanSpace ℝ (Fin 4) := u

private def v4ToTangentV4 (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 4)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := u

private def tangentV2ToV2 {x : EuclideanSpace ℝ (Fin 2)}
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) : EuclideanSpace ℝ (Fin 2) := u

private def v2ToTangentV2 (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := u

private def e4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single i 1
private def e2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1

private theorem e4_apply (i j : Fin 4) : e4 i j = if i = j then 1 else 0 := by
  simp [e4, eq_comm]

private theorem e2_apply (i j : Fin 2) : e2 i j = if i = j then 1 else 0 := by
  simp [e2, eq_comm]

private theorem stdIndefiniteBilin_symm (p q : EuclideanSpace ℝ (Fin 4)) :
    PseudoRiemannian.stdIndefiniteBilin p q = PseudoRiemannian.stdIndefiniteBilin q p := by
  simp only [PseudoRiemannian.stdIndefiniteBilin_apply]
  ring

private theorem stdIndefiniteBilin_nondegenerate :
    PseudoRiemannian.stdIndefiniteBilin.toBilinForm.Nondegenerate := by
  have hleft : PseudoRiemannian.stdIndefiniteBilin.toBilinForm.SeparatingLeft := by
    intro p hp
    ext i
    fin_cases i
    · exact neg_eq_zero.mp (by
        simpa [PseudoRiemannian.stdIndefiniteBilin_apply] using
          hp (EuclideanSpace.single 0 1))
    · exact neg_eq_zero.mp (by
        simpa [PseudoRiemannian.stdIndefiniteBilin_apply] using
          hp (EuclideanSpace.single 1 1))
    · simpa [PseudoRiemannian.stdIndefiniteBilin_apply] using hp (EuclideanSpace.single 2 1)
    · simpa [PseudoRiemannian.stdIndefiniteBilin_apply] using hp (EuclideanSpace.single 3 1)
  exact ⟨hleft, fun p hp ↦ hleft p fun q ↦ by
    have h := hp q
    change PseudoRiemannian.stdIndefiniteBilin q p = 0 at h
    rwa [stdIndefiniteBilin_symm] at h⟩

/-- Smooth constant nondegenerate metric `PseudoRiemannian.stdIndefiniteBilin` on
`EuclideanSpace ℝ (Fin 4)`. -/
def exTLMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) where
  toContMDiffSection :=
    ⟨fun _ ↦ PseudoRiemannian.stdIndefiniteBilin, by
      intro x
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id,
        (contMDiffAt_const (x := x)
          (c := PseudoRiemannian.stdIndefiniteBilin)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x₁ ↦ ?_)⟩
      ext u v
      rw [inCoordinates_apply_eq₂
        (F₁ := EuclideanSpace ℝ (Fin 4)) (F₂ := EuclideanSpace ℝ (Fin 4)) (F₃ := ℝ)
        (E₁ := fun y : EuclideanSpace ℝ (Fin 4) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y)
        (E₂ := fun y : EuclideanSpace ℝ (Fin 4) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y)
        (E₃ := Bundle.Trivial (EuclideanSpace ℝ (Fin 4)) ℝ) (x₀ := x) (x := x₁)
        (ϕ := PseudoRiemannian.stdIndefiniteBilin) (by simp) (by simp) (by simp)]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_coe, id_eq]
      have hsymm : ∀ w : EuclideanSpace ℝ (Fin 4),
          (trivializationAt (EuclideanSpace ℝ (Fin 4))
            (fun y : EuclideanSpace ℝ (Fin 4) ↦
              TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) x).symm x₁ w = w := by
        intro w
        have h1 := (trivializationAt (EuclideanSpace ℝ (Fin 4))
          (fun y : EuclideanSpace ℝ (Fin 4) ↦
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) x).apply_mk_symm
          (by simp : x₁ ∈ (trivializationAt (EuclideanSpace ℝ (Fin 4))
            (fun y : EuclideanSpace ℝ (Fin 4) ↦
              TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) x).baseSet) w
        rw [trivializationAt_model_space_apply] at h1
        exact (Prod.mk.inj h1).2
      rw [hsymm u, hsymm v]
      rfl⟩
  symm _ := ⟨stdIndefiniteBilin_symm⟩
  nondegenerate _ := stdIndefiniteBilin_nondegenerate

theorem exTLMetric_apply (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    exTLMetric x u v = PseudoRiemannian.stdIndefiniteBilin u v := by rfl

private theorem exTL_ambientMetric_eq (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    exTLMetric x u v = PseudoRiemannian.stdIndefiniteBilin (tangentV4ToV4 u) (tangentV4ToV4 v) :=
  rfl

/-- Flat Euclidean covariant derivative on `EuclideanSpace ℝ (Fin 4)`. -/
def exTLCov :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
      (fun x : EuclideanSpace ℝ (Fin 4) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) where
  toFun σ x :=
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ tangentV4ToV4 (σ y)) x
  isCovariantDerivativeOnUniv := {
    add := fun hσ hτ _ ↦ by
      simp only [mdifferentiableAt_section, trivializationAt_model_space_apply] at hσ hτ
      exact mvfderiv_add hσ hτ
    leibniz := fun hσ hg _ ↦ by
      simp only [mdifferentiableAt_section, trivializationAt_model_space_apply] at hσ
      exact mvfderiv_smul hg hσ }

/-- `(ℝ⁴₂, stdIndefiniteBilin, stdIndefiniteJ)` with the flat trivial connection is an
indefinite Kaehler manifold. -/
theorem exTLIsKaehler :
    PseudoRiemannian.IsIndefiniteKaehler exTLMetric exTLCov PseudoRiemannian.stdIndefiniteJ :=
  ⟨fun x u v ↦ by
    rw [exTL_ambientMetric_eq]
    have hJ : PseudoRiemannian.stdIndefiniteJ.toEndomorphism x =
        PseudoRiemannian.stdIndefiniteJ₀ :=
      TauCeti.SmoothAlmostComplexStructure.const_toEndomorphism_apply _ _ x
    change PseudoRiemannian.stdIndefiniteBilin
        (tangentV4ToV4 (PseudoRiemannian.stdIndefiniteJ.toEndomorphism x u))
        (tangentV4ToV4 (PseudoRiemannian.stdIndefiniteJ.toEndomorphism x v)) =
      PseudoRiemannian.stdIndefiniteBilin (tangentV4ToV4 u) (tangentV4ToV4 v)
    simp only [hJ]
    exact PseudoRiemannian.stdIndefiniteBilin_hermitian_stdIndefiniteJ₀
      (tangentV4ToV4 u) (tangentV4ToV4 v),
   fun x X Y _ hY ↦ by
     simp only [mdifferentiableAt_section, trivializationAt_model_space_apply] at hY
     have hJ : ∀ y, PseudoRiemannian.stdIndefiniteJ.toEndomorphism y =
         PseudoRiemannian.stdIndefiniteJ₀ :=
       fun y ↦ TauCeti.SmoothAlmostComplexStructure.const_toEndomorphism_apply _ _ y
     have hY' : DifferentiableAt ℝ
         (fun y : EuclideanSpace ℝ (Fin 4) ↦ tangentV4ToV4 (Y y)) x := hY.differentiableAt
     have hcomp : HasFDerivAt
         (fun y : EuclideanSpace ℝ (Fin 4) ↦
           PseudoRiemannian.stdIndefiniteJ₀ (tangentV4ToV4 (Y y)))
         (PseudoRiemannian.stdIndefiniteJ₀.comp
           (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ tangentV4ToV4 (Y y)) x)) x :=
       PseudoRiemannian.stdIndefiniteJ₀.hasFDerivAt.comp x hY'.hasFDerivAt
     have hm1 := hcomp.hasMFDerivAt.mfderiv
     have hm2 := hY'.hasFDerivAt.hasMFDerivAt.mfderiv
     dsimp only [exTLCov]
     simp only [hJ]
     change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
         (fun y ↦ PseudoRiemannian.stdIndefiniteJ₀ (tangentV4ToV4 (Y y))) x) (X x) =
       PseudoRiemannian.stdIndefiniteJ₀
         ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
           (fun y ↦ tangentV4ToV4 (Y y)) x) (X x))
     rw [hm1, hm2]
     rfl⟩

/-- Linear totally lightlike immersion `u ↦ (u 0, u 1, u 0, u 1)` from `ℝ²` into `ℝ⁴₂`. -/
@[expose] def exTLMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u 0, u 1, u 0, u 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

theorem exTLMap_apply (u : EuclideanSpace ℝ (Fin 2)) :
    exTLMap u = (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u 0, u 1, u 0, u 1] := rfl

private theorem exTLMap_0 (u : EuclideanSpace ℝ (Fin 2)) : exTLMap u 0 = u 0 := rfl
private theorem exTLMap_1 (u : EuclideanSpace ℝ (Fin 2)) : exTLMap u 1 = u 1 := rfl
private theorem exTLMap_2 (u : EuclideanSpace ℝ (Fin 2)) : exTLMap u 2 = u 0 := rfl
private theorem exTLMap_3 (u : EuclideanSpace ℝ (Fin 2)) : exTLMap u 3 = u 1 := rfl

private theorem mfderiv_exTLMap (x : EuclideanSpace ℝ (Fin 2)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) exTLMap x = exTLMap :=
  exTLMap.hasMFDerivAt.mfderiv

private def exTLLeftInv : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z 0, z 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private theorem exTLMap_isImmersion :
    Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ∞ exTLMap :=
  ContinuousLinearMap.HasLeftInverse.isImmersion
    ⟨exTLLeftInv, fun u ↦ by ext i; fin_cases i <;> simp [exTLLeftInv, exTLMap_apply]⟩

private def exTLN0 : EuclideanSpace ℝ (Fin 4) := (1 / 2 : ℝ) • (-e4 0 + e4 2)
private def exTLN1 : EuclideanSpace ℝ (Fin 4) := (1 / 2 : ℝ) • (-e4 1 + e4 3)

private theorem exTLN0_coords :
    exTLN0 0 = -(1 / 2 : ℝ) ∧ exTLN0 1 = 0 ∧ exTLN0 2 = 1 / 2 ∧ exTLN0 3 = 0 := by
  simp [exTLN0, e4_apply]

private theorem exTLN1_coords :
    exTLN1 0 = 0 ∧ exTLN1 1 = -(1 / 2 : ℝ) ∧ exTLN1 2 = 0 ∧ exTLN1 3 = 1 / 2 := by
  simp [exTLN1, e4_apply]

private abbrev exTLLtrSub : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  Submodule.span ℝ {exTLN0, exTLN1}

private theorem exTLMap_bilin_eq_zero (u v : EuclideanSpace ℝ (Fin 2)) :
    PseudoRiemannian.stdIndefiniteBilin (exTLMap u) (exTLMap v) = 0 := by
  simp only [PseudoRiemannian.stdIndefiniteBilin_apply, exTLMap_0, exTLMap_1, exTLMap_2, exTLMap_3]
  ring

private theorem exTL_rad_eq_aux (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    v2ToTangentV2 x u ∈ PseudoRiemannian.radicalDistribution
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exTLMetric exTLMap x := by
  rw [PseudoRiemannian.mem_radicalDistribution_iff]
  intro v
  rw [PseudoRiemannian.inducedMetric_apply, exTL_ambientMetric_eq, mfderiv_exTLMap]
  exact exTLMap_bilin_eq_zero u (tangentV2ToV2 v)

private theorem exTL_rad_eq (x : EuclideanSpace ℝ (Fin 2)) :
    PseudoRiemannian.radicalDistribution
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exTLMetric exTLMap x = ⊤ := by
  rw [eq_top_iff]
  intro u _
  exact exTL_rad_eq_aux x (tangentV2ToV2 u)

private theorem exTL_normal_eq_aux (z : EuclideanSpace ℝ (Fin 4)) :
    (∀ v : EuclideanSpace ℝ (Fin 2),
      PseudoRiemannian.stdIndefiniteBilin z (exTLMap v) = 0) ↔
      z ∈ LinearMap.range exTLMap.toLinearMap := by
  constructor
  · intro hz
    have h0 := hz (e2 0)
    have h1 := hz (e2 1)
    simp only [PseudoRiemannian.stdIndefiniteBilin_apply, exTLMap_0, exTLMap_1, exTLMap_2,
      exTLMap_3, e2_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_ne_one, mul_one, mul_zero,
      sub_zero, add_zero] at h0 h1
    refine ⟨z 0 • e2 0 + z 1 • e2 1, ?_⟩
    ext i
    fin_cases i
    · simp [exTLMap_0, e2_apply]
    · simp [exTLMap_1, e2_apply]
    · change (exTLMap (z 0 • e2 0 + z 1 • e2 1)) 2 = z 2
      rw [exTLMap_2]
      simp [e2_apply]
      linarith
    · change (exTLMap (z 0 • e2 0 + z 1 • e2 1)) 3 = z 3
      rw [exTLMap_3]
      simp [e2_apply]
      linarith
  · rintro ⟨u, rfl⟩ v
    exact exTLMap_bilin_eq_zero u v

private theorem exTL_isCompl_tan_ltr :
    IsCompl (LinearMap.range exTLMap.toLinearMap) exTLLtrSub := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro z hz
    rcases Submodule.mem_inf.mp hz with ⟨⟨u, rfl⟩, hltr⟩
    change (exTLMap u : EuclideanSpace ℝ (Fin 4)) ∈
      Submodule.span ℝ {exTLN0, exTLN1} at hltr
    rw [Submodule.mem_span_pair] at hltr
    rcases hltr with ⟨a, b, hab⟩
    have h0 := congrFun (congrArg WithLp.ofLp hab) 0
    have h1 := congrFun (congrArg WithLp.ofLp hab) 1
    have h2 := congrFun (congrArg WithLp.ofLp hab) 2
    have h3 := congrFun (congrArg WithLp.ofLp hab) 3
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      exTLN0_coords.1, exTLN0_coords.2.1, exTLN0_coords.2.2.1, exTLN0_coords.2.2.2,
      exTLN1_coords.1, exTLN1_coords.2.1, exTLN1_coords.2.2.1, exTLN1_coords.2.2.2] at h0 h1 h2 h3
    change a * -(1 / 2) + b * 0 = exTLMap u 0 at h0
    change a * 0 + b * -(1 / 2) = exTLMap u 1 at h1
    change a * (1 / 2) + b * 0 = exTLMap u 2 at h2
    change a * 0 + b * (1 / 2) = exTLMap u 3 at h3
    rw [exTLMap_0] at h0
    rw [exTLMap_1] at h1
    rw [exTLMap_2] at h2
    rw [exTLMap_3] at h3
    have hu0 : u 0 = 0 := by linarith
    have hu1 : u 1 = 0 := by linarith
    have hu : u = 0 := by ext i; fin_cases i <;> simp [hu0, hu1]
    rw [hu, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    let u₀ : EuclideanSpace ℝ (Fin 2) :=
      ((z 0 + z 2) / 2) • e2 0 + ((z 1 + z 3) / 2) • e2 1
    let n₀ : EuclideanSpace ℝ (Fin 4) := (-z 0 + z 2) • exTLN0 + (-z 1 + z 3) • exTLN1
    have hzeq : z = exTLMap u₀ + n₀ := by
      ext i
      fin_cases i
      · change z 0 = (exTLMap u₀ + n₀) 0
        simp [exTLMap_0, u₀, n₀, e2_apply, exTLN0_coords.1, exTLN1_coords.1]
        ring
      · change z 1 = (exTLMap u₀ + n₀) 1
        simp [exTLMap_1, u₀, n₀, e2_apply, exTLN0_coords.2.1, exTLN1_coords.2.1]
        ring
      · change z 2 = (exTLMap u₀ + n₀) 2
        simp [exTLMap_2, u₀, n₀, e2_apply, exTLN0_coords.2.2.1, exTLN1_coords.2.2.1]
        ring
      · change z 3 = (exTLMap u₀ + n₀) 3
        simp [exTLMap_3, u₀, n₀, e2_apply, exTLN0_coords.2.2.2, exTLN1_coords.2.2.2]
        ring
    rw [hzeq]
    exact Submodule.add_mem_sup ⟨u₀, rfl⟩
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

/-- 2-dimensional totally lightlike `LightlikeSubmanifold` structure on `exTLMap` in `ℝ⁴₂`. -/
def exTLLightlike :
    PseudoRiemannian.LightlikeSubmanifold
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exTLMetric exTLMap where
  isImmersion := exTLMap_isImmersion
  screen _ := ⊥
  screenTransversal _ := ⊥
  lightlikeTransversal _ := exTLLtrSub
  nontrivial_rad x := by
    refine ⟨⟨⟨v2ToTangentV2 x (e2 0), exTL_rad_eq_aux x (e2 0)⟩, 0, fun h ↦ ?_⟩⟩
    have hval : e2 0 = (0 : EuclideanSpace ℝ (Fin 2)) :=
      congrArg (fun w : PseudoRiemannian.radicalDistribution
          (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exTLMetric exTLMap x ↦
        tangentV2ToV2 w.1) h
    have h0 := congrFun (congrArg WithLp.ofLp hval) 0
    simp [e2_apply] at h0
  isCompl_rad_screen x := by
    rw [exTL_rad_eq x]
    exact isCompl_top_bot
  nondegenerate_screen _ :=
    ⟨fun u _ ↦ Subtype.ext ((Submodule.mem_bot ℝ).mp u.2),
      fun u _ ↦ Subtype.ext ((Submodule.mem_bot ℝ).mp u.2)⟩
  screenTransversal_le_normal _ := bot_le
  disjoint_rad_screenTransversal _ := disjoint_bot_right
  sup_rad_screenTransversal_eq_normal x := by
    rw [exTL_rad_eq x, sup_bot_eq]
    ext z
    rw [PseudoRiemannian.mem_normalSubspace_iff]
    constructor
    · rintro ⟨u, _, rfl⟩ v
      rw [exTL_ambientMetric_eq, mfderiv_exTLMap]
      exact exTLMap_bilin_eq_zero (tangentV2ToV2 u) (tangentV2ToV2 v)
    · intro hz
      have hz' : tangentV4ToV4 z ∈ LinearMap.range exTLMap.toLinearMap :=
        (exTL_normal_eq_aux (tangentV4ToV4 z)).mp fun v ↦ by
          have h := hz (v2ToTangentV2 x v)
          rw [exTL_ambientMetric_eq, mfderiv_exTLMap] at h
          exact h
      rcases hz' with ⟨u, hu⟩
      exact ⟨v2ToTangentV2 x u, trivial, by
        rw [mfderiv_exTLMap]
        exact hu⟩
  nondegenerate_screenTransversal _ :=
    ⟨fun u _ ↦ Subtype.ext ((Submodule.mem_bot ℝ).mp u.2),
      fun u _ ↦ Subtype.ext ((Submodule.mem_bot ℝ).mp u.2)⟩
  isotropic_ltr x {N₁ N₂} h1 h2 := by
    rw [exTL_ambientMetric_eq]
    have h1' : tangentV4ToV4 N₁ ∈ exTLLtrSub := h1
    have h2' : tangentV4ToV4 N₂ ∈ exTLLtrSub := h2
    rw [Submodule.mem_span_pair] at h1' h2'
    rcases h1' with ⟨a, b, hab⟩
    rcases h2' with ⟨c, d, hcd⟩
    rw [← hab, ← hcd]
    simp [PseudoRiemannian.stdIndefiniteBilin_apply, exTLN0_coords.1, exTLN0_coords.2.1,
      exTLN0_coords.2.2.1, exTLN0_coords.2.2.2, exTLN1_coords.1, exTLN1_coords.2.1,
      exTLN1_coords.2.2.1, exTLN1_coords.2.2.2]
  ortho_ltr_screen _ {N₁} _ {v} hv := by
    rw [(Submodule.mem_bot ℝ).mp hv, map_zero, map_zero]
  ortho_ltr_screenTransversal _ {N₁ Z} _ hZ := by
    rw [(Submodule.mem_bot ℝ).mp hZ, map_zero]
  nondegenerate_rad_ltr_left x {ξ} _ hortho := by
    have h0' : exTLN0 ∈ exTLLtrSub := Submodule.subset_span (by simp)
    have h1' : exTLN1 ∈ exTLLtrSub := Submodule.subset_span (by simp)
    have h0 := hortho (v4ToTangentV4 (exTLMap x) exTLN0) h0'
    have h1 := hortho (v4ToTangentV4 (exTLMap x) exTLN1) h1'
    rw [exTL_ambientMetric_eq, mfderiv_exTLMap] at h0 h1
    change PseudoRiemannian.stdIndefiniteBilin (exTLMap (tangentV2ToV2 ξ)) exTLN0 = 0 at h0
    change PseudoRiemannian.stdIndefiniteBilin (exTLMap (tangentV2ToV2 ξ)) exTLN1 = 0 at h1
    simp only [PseudoRiemannian.stdIndefiniteBilin_apply, exTLMap_0, exTLMap_1, exTLMap_2,
      exTLMap_3, exTLN0_coords.1, exTLN0_coords.2.1, exTLN0_coords.2.2.1, exTLN0_coords.2.2.2,
      exTLN1_coords.1, exTLN1_coords.2.1, exTLN1_coords.2.2.1, exTLN1_coords.2.2.2] at h0 h1
    have hξ0 : tangentV2ToV2 ξ 0 = 0 := by linarith
    have hξ1 : tangentV2ToV2 ξ 1 = 0 := by linarith
    change tangentV2ToV2 ξ = 0
    ext i
    fin_cases i <;> simp [hξ0, hξ1]
  nondegenerate_rad_ltr_right x {N₁} hN hortho := by
    have hN' : tangentV4ToV4 N₁ ∈ exTLLtrSub := hN
    rw [Submodule.mem_span_pair] at hN'
    rcases hN' with ⟨a, b, hab⟩
    have h0 := hortho (v2ToTangentV2 x (e2 0)) (exTL_rad_eq_aux x (e2 0))
    have h1 := hortho (v2ToTangentV2 x (e2 1)) (exTL_rad_eq_aux x (e2 1))
    rw [exTL_ambientMetric_eq, mfderiv_exTLMap] at h0 h1
    change PseudoRiemannian.stdIndefiniteBilin (exTLMap (e2 0)) (tangentV4ToV4 N₁) = 0 at h0
    change PseudoRiemannian.stdIndefiniteBilin (exTLMap (e2 1)) (tangentV4ToV4 N₁) = 0 at h1
    rw [← hab] at h0 h1
    have ha : a = 0 := by
      simpa [PseudoRiemannian.stdIndefiniteBilin_apply, exTLMap_0, exTLMap_1, exTLMap_2,
        exTLMap_3, e2_apply, exTLN0_coords.1, exTLN0_coords.2.1, exTLN0_coords.2.2.1,
        exTLN0_coords.2.2.2, exTLN1_coords.1, exTLN1_coords.2.1, exTLN1_coords.2.2.1,
        exTLN1_coords.2.2.2] using h0
    have hb : b = 0 := by
      simpa [PseudoRiemannian.stdIndefiniteBilin_apply, exTLMap_0, exTLMap_1, exTLMap_2,
        exTLMap_3, e2_apply, exTLN0_coords.1, exTLN0_coords.2.1, exTLN0_coords.2.2.1,
        exTLN0_coords.2.2.2, exTLN1_coords.1, exTLN1_coords.2.1, exTLN1_coords.2.2.1,
        exTLN1_coords.2.2.2] using h1
    change tangentV4ToV4 N₁ = 0
    rw [← hab, ha, hb, zero_smul, zero_smul, add_zero]
  disjoint_ltr_screenTransversal _ := disjoint_bot_right
  isCompl_tangent_transversal _ := by
    simp only [mfderiv_exTLMap]
    change IsCompl (LinearMap.range exTLMap.toLinearMap) (exTLLtrSub ⊔ ⊥)
    rw [sup_bot_eq]
    exact exTL_isCompl_tan_ltr

/-- 2-dimensional totally lightlike `SASISubmanifold` inside `(ℝ⁴₂, stdIndefiniteBilin,
stdIndefiniteJ)`. -/
def exTLSASI : SASISubmanifold exTLLightlike exTLIsKaehler where
  D _ := ⊥
  Dstar _ := ⊥
  D0 _ := ⊥
  D1 _ := ⊥
  D2 _ := ⊥
  D3 _ := ⊥
  D_le_screen _ := bot_le
  Dstar_le_screen _ := bot_le
  D0_le_screen _ := bot_le
  D1_le_screen _ := bot_le
  D2_le_screenTransversal _ := bot_le
  D3_le_screenTransversal _ := bot_le
  sup_screen_eq _ := by simp [exTLLightlike]
  ortho_D_Dstar _ {u _} hu _ := by
    rw [(Submodule.mem_bot ℝ).mp hu, map_zero, LinearMap.zero_apply]
  ortho_D_D0 _ {u _} hu _ := by
    rw [(Submodule.mem_bot ℝ).mp hu, map_zero, LinearMap.zero_apply]
  ortho_D_D1 _ {u _} hu _ := by
    rw [(Submodule.mem_bot ℝ).mp hu, map_zero, LinearMap.zero_apply]
  ortho_Dstar_D0 _ {u _} hu _ := by
    rw [(Submodule.mem_bot ℝ).mp hu, map_zero, LinearMap.zero_apply]
  ortho_Dstar_D1 _ {u _} hu _ := by
    rw [(Submodule.mem_bot ℝ).mp hu, map_zero, LinearMap.zero_apply]
  ortho_D0_D1 _ {u _} hu _ := by
    rw [(Submodule.mem_bot ℝ).mp hu, map_zero, LinearMap.zero_apply]
  sup_screenTransversal_eq _ := by simp [exTLLightlike]
  ortho_D2_D3 _ {u _} hu _ := by
    rw [(Submodule.mem_bot ℝ).mp hu, map_zero, zero_apply]
  D_invariant _ {v} hv := by
    rw [(Submodule.mem_bot ℝ).mp hv]
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  Dstar_antiInvariant _ {v} hv := by
    rw [(Submodule.mem_bot ℝ).mp hv]
    simp
  rad_invariant x {ξ} _ := by
    let η : EuclideanSpace ℝ (Fin 2) := -(tangentV2ToV2 ξ 1) • e2 0 + tangentV2ToV2 ξ 0 • e2 1
    refine ⟨v2ToTangentV2 x η, exTL_rad_eq_aux x η, ?_⟩
    have hJ : PseudoRiemannian.stdIndefiniteJ.toEndomorphism (exTLMap x) =
        PseudoRiemannian.stdIndefiniteJ₀ :=
      TauCeti.SmoothAlmostComplexStructure.const_toEndomorphism_apply _ _ (exTLMap x)
    change PseudoRiemannian.stdIndefiniteJ.toEndomorphism (exTLMap x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) exTLMap x ξ) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) exTLMap x
        (v2ToTangentV2 x η)
    rw [mfderiv_exTLMap, hJ]
    change PseudoRiemannian.stdIndefiniteJ₀ (exTLMap (tangentV2ToV2 ξ)) = exTLMap η
    ext i
    fin_cases i <;>
      simp [η, PseudoRiemannian.stdIndefiniteJ₀_apply, exTLMap_0, exTLMap_1, exTLMap_2,
        exTLMap_3, e2_apply]
  ltr_invariant x {N₁} hN := by
    have hN' : tangentV4ToV4 N₁ ∈ exTLLtrSub := hN
    rw [Submodule.mem_span_pair] at hN'
    rcases hN' with ⟨a, b, hab⟩
    have h0 : PseudoRiemannian.stdIndefiniteJ₀ exTLN0 = exTLN1 := by
      ext i
      fin_cases i <;> simp [PseudoRiemannian.stdIndefiniteJ₀_apply, exTLN0_coords.1,
        exTLN0_coords.2.1, exTLN0_coords.2.2.1, exTLN0_coords.2.2.2,
        exTLN1_coords.1, exTLN1_coords.2.1, exTLN1_coords.2.2.1, exTLN1_coords.2.2.2]
    have h1 : PseudoRiemannian.stdIndefiniteJ₀ exTLN1 = -exTLN0 := by
      ext i
      fin_cases i <;> simp [PseudoRiemannian.stdIndefiniteJ₀_apply, exTLN0_coords.1,
        exTLN0_coords.2.1, exTLN0_coords.2.2.1, exTLN0_coords.2.2.2,
        exTLN1_coords.1, exTLN1_coords.2.1, exTLN1_coords.2.2.1, exTLN1_coords.2.2.2]
    have hJ : PseudoRiemannian.stdIndefiniteJ.toEndomorphism (exTLMap x) =
        PseudoRiemannian.stdIndefiniteJ₀ :=
      TauCeti.SmoothAlmostComplexStructure.const_toEndomorphism_apply _ _ (exTLMap x)
    change tangentV4ToV4 (PseudoRiemannian.stdIndefiniteJ.toEndomorphism (exTLMap x) N₁) ∈
      exTLLtrSub
    rw [hJ]
    change PseudoRiemannian.stdIndefiniteJ₀ (tangentV4ToV4 N₁) ∈ exTLLtrSub
    rw [← hab, map_add, map_smul, map_smul, h0, h1, smul_neg, ← neg_smul, add_comm]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  J_D0_subset _ {v} hv := by rw [(Submodule.mem_bot ℝ).mp hv]; simp
  J_D1_subset _ {v} hv := by rw [(Submodule.mem_bot ℝ).mp hv]; simp
  J_D2_subset _ {Z} hZ := by rw [(Submodule.mem_bot ℝ).mp hZ]; simp
  J_D3_subset _ {Z} hZ := by rw [(Submodule.mem_bot ℝ).mp hZ]; simp
  mu_subset_transvJ_Dplus _ {Z} hZ := by
    simp only [sup_idem, Submodule.mem_bot] at hZ
    exact ⟨0, Submodule.zero_mem _, by simp [hZ]⟩
  tanJ_ne_zero_of_mem_Dplus _ {v} hv hne := by
    simp only [sup_idem, Submodule.mem_bot] at hv
    exact (hne hv).elim
  transvJ_ne_zero_of_mem_Dplus _ {v} hv hne := by
    simp only [sup_idem, Submodule.mem_bot] at hv
    exact (hne hv).elim

/-- **Non-vacuity witness for Theorem 1(i)–(ii) (`main.tex:620-652`)**:
The 2-dimensional immersion `u ↦ (u 0, u 1, u 0, u 1)` into `(ℝ⁴₂, stdIndefiniteBilin,
stdIndefiniteJ)` defines a nonempty totally lightlike `SASISubmanifold` (`Rad = ⊤`,
`S(TN) = ⊥`, `S(TN^⊥) = ⊥`, `D = D^* = D_0 = D_1 = D_2 = D_3 = ⊥`) that is totally lightlike,
`J`-invariant, and not strictly isotropic. -/
theorem exTotallyLightlike_joint_witness :
    Nonempty (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 4))
          (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
        exTLMetric x u v = PseudoRiemannian.stdIndefiniteBilin u v) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2),
        exTLMap u = (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u 0, u 1, u 0, u 1]) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        PseudoRiemannian.radicalDistribution
          (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exTLMetric exTLMap x = ⊤) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), exTLLightlike.screen x = ⊥) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), exTLLightlike.screenTransversal x = ⊥) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        exTLSASI.D x = ⊥ ∧ exTLSASI.Dstar x = ⊥ ∧
          exTLSASI.D0 x = ⊥ ∧ exTLSASI.D1 x = ⊥ ∧
          exTLSASI.D2 x = ⊥ ∧ exTLSASI.D3 x = ⊥) ∧
      PseudoRiemannian.IsTotallyLightlike exTLLightlike ∧
      exTLSASI.IsInvariant ∧
      ¬ PseudoRiemannian.IsIsotropic exTLLightlike := by
  have hscr : ∀ x : EuclideanSpace ℝ (Fin 2), exTLLightlike.screen x = ⊥ := fun _ ↦ rfl
  have htot : PseudoRiemannian.IsTotallyLightlike exTLLightlike :=
    exTLSASI.isTotallyLightlike_of_screen_eq_bot hscr
  exact ⟨⟨0⟩, fun _ _ _ ↦ rfl, exTLMap_apply, exTL_rad_eq, hscr, fun _ ↦ rfl,
    fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, htot,
    exTLSASI.isInvariant_of_nonproper_class (Or.inr (Or.inr htot)),
    exTLSASI.not_isIsotropic⟩

end Papers.arxiv_2210_04509
