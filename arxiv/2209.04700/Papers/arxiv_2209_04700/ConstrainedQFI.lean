module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.ConformalKillingTensor
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2209_04700.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Direct-Method Contractions, Integrability, Theorem 1 Sufficiency, and Autonomous QFIs

Formalizes Sections 1, 2, and 2.1 of Mitsopoulos and Tsamparlis (2022), `arXiv:2209.04700v1`
(`Symmetry` 14(9), 1870):
- Trajectory collineation identity (`eq.2.2`) and natural trajectory collineation selection rule
  (`eq.2.3`) connecting conformal Killing vectors to autonomous linear first integrals (`J_2`).
- Contractions (`eq.cons6.1`, `eq.cons6.2`) and integrability conditions (`eq.cons7.1` repaired,
  `eq.cons7.2`), together with a concrete counterexample on `E^2 \ {0}` refuting the printed
  `eq.cons7.1` (`main.tex:207`).
- Sufficiency of the three QFI families of Theorem 1 (`theorem.energy.constrained.systems`:
  `eq.cons19.1`–`eq.cons21.2`) and their arbitrary-energy Killing-tensor specialization.
- Autonomous LFIs and QFIs (`sec.autonomous.FIs`: `J_1`, `J_2`, `eq.cons22.1`–`eq.cons22.2`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TauCeti.Manifold
  TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

section Helpers

section ManifoldHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem mvfderiv_fun_add_apply (f₁ f₂ : M → ℝ) {x : M}
    (hf₁ : MDiffAt f₁ x) (hf₂ : MDiffAt f₂ x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ f₁ y + f₂ y) x u = mvfderiv I f₁ x u + mvfderiv I f₂ x u :=
  congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) (mvfderiv_add hf₁ hf₂)

private theorem mvfderiv_fun_mul_apply (f₁ f₂ : M → ℝ) {x : M}
    (hf₁ : MDiffAt f₁ x) (hf₂ : MDiffAt f₂ x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ f₁ y * f₂ y) x u =
      f₁ x * mvfderiv I f₂ x u + f₂ x * mvfderiv I f₁ x u := by
  have hm : (fun y ↦ f₁ y * f₂ y) = f₁ * f₂ := rfl
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) (mvfderiv_mul hf₁ hf₂)
  rw [← hm] at h
  simpa only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] using h

private theorem mvfderiv_fun_const_mul_apply (c : ℝ) {f : M → ℝ} {x : M}
    (hf : MDiffAt f x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ c * f y) x u = c * mvfderiv I f x u := by
  have h := mvfderiv_fun_mul_apply (fun _ : M ↦ c) f (mdifferentiableAt_const (c := c)) hf u
  rw [mvfderiv_const, _root_.zero_apply, mul_zero, add_zero] at h
  exact h

private theorem mvfderiv_fun_sub_const_apply {f : M → ℝ} (c : ℝ) {x : M}
    (hf : MDiffAt f x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ f y - c) x u = mvfderiv I f x u := by
  have hs : (fun y ↦ f y - c) = f - fun _ ↦ c := rfl
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u)
    (mvfderiv_sub hf (mdifferentiableAt_const (c := c)))
  rw [← hs, mvfderiv_const, sub_zero] at h
  exact h

private theorem mvfderiv_fun_const_sub_apply (c : ℝ) (f : M → ℝ) {x : M}
    (hf : MDiffAt f x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ c - f y) x u = -mvfderiv I f x u := by
  have hs : (fun y ↦ c - f y) = (fun _ ↦ c) - f := rfl
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u)
    (mvfderiv_sub (mdifferentiableAt_const (c := c)) hf)
  rw [← hs, mvfderiv_const, zero_sub] at h
  exact h

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

private theorem hasDerivAt_oneForm_apply {K : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hK : IsSmoothTimeDepOneForm (I := I) K) (t : ℝ) (x : M) (u : TangentSpace I x) :
    HasDerivAt (fun τ ↦ K τ x u) (timeDerivOneForm (I := I) K t x u) t := by
  let e := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
  have hx := mem_baseSet_trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
  let Φ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ e.symmL ℝ x L u, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
  rw [hK.timeDeriv_apply t x u]
  exact ((Φ.differentiableAt.comp t (hK.differentiableAt x t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by
      change K τ x u = e.symmL ℝ x (e ⟨x, K τ x⟩).2 u
      rw [e.symmL_apply hx, e.symm_apply_apply_mk hx])).hasDerivAt

private theorem hasDerivAt_bilin_apply
    {K : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hK : IsSmoothTimeDepBilin (I := I) K) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun τ ↦ K τ x u v) (timeDerivBilin (I := I) K t x u v) t := by
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
  have hx := mem_baseSet_trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
  let Φ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ e.symmL ℝ x L u v, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
  rw [hK.timeDeriv_apply t x u v]
  exact ((Φ.differentiableAt.comp t (hK.differentiableAt x t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by
      change K τ x u v = e.symmL ℝ x (e ⟨x, K τ x⟩).2 u v
      rw [e.symmL_apply hx, e.symm_apply_apply_mk hx])).hasDerivAt

end ManifoldHelpers

private theorem hasDerivAt_pow_div_two_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ τ ^ (2 * (k + 1)) / (2 * (k + 1 : ℝ))) (t ^ (2 * k + 1)) t := by
  refine ((hasDerivAt_pow (2 * (k + 1)) t).div_const _).congr_deriv ?_
  have hn0 : (2 * (k + 1 : ℝ)) ≠ 0 := by positivity
  have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  push_cast; rw [hexp]; field_simp

private theorem hasDerivAt_pow_div_odd (k : ℕ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ τ ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (t ^ (2 * k)) t := by
  refine ((hasDerivAt_pow (2 * k + 1) t).div_const _).congr_deriv ?_
  have hn0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]; push_cast; field_simp

end Helpers

/-! ### 1. Introduction Collineations (`eq.2.2`, `eq.2.3`) -/

section Collineations

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Torsion-free identity `[η, ∇_g V]_x = ∇_{η_x}(∇_g V) - ∇_{(∇_g V)_x} η`. -/
theorem mlieBracket_lorentzGrad_eq (V : M → ℝ) (hV : ContMDiff I 𝓘(ℝ) ∞ V)
    (η : Π x : M, TangentSpace I x) {x : M} (hη : MDiffAt (T% η) x) :
    mlieBracket I η (lorentzGrad g V) x =
      g.leviCivitaConnection (lorentzGrad g V) x (η x) -
        g.leviCivitaConnection η x (lorentzGrad g V x) :=
  ((torsion_eq_zero_iff g.leviCivitaConnection).1
    g.isLeviCivitaConnection_leviCivitaConnection.torsion hη
    ((contMDiff_lorentzGrad g hV).mdifferentiableAt (by simp))).symm

/-- Pairing identity underlying the trajectory collineation condition (`eq.2.2`). -/
theorem apply_mlieBracket_lorentzGrad_add (V φ : M → ℝ) (hV : ContMDiff I 𝓘(ℝ) ∞ V)
    (η : Π x : M, TangentSpace I x) {x : M} (hη : MDiffAt (T% η) x) (u : TangentSpace I x) :
    g x (mlieBracket I η (lorentzGrad g V) x) u + 4 * φ x * g x (lorentzGrad g V x) u =
      4 * φ x * g x u (lorentzGrad g V x) + g.hessian V x (η x) u -
        g x (g.leviCivitaConnection η x (lorentzGrad g V x)) u := by
  rw [mlieBracket_lorentzGrad_eq g V hV η hη, map_sub, sub_apply, g.hessian_apply,
    g.apply_comm x u (lorentzGrad g V x)]
  ring

/-- **Trajectory collineation identity (`eq.2.2`, covector form)**: equivalence between
`4 φ V^{,a} + V_{;bc} η^c - V^{,c} η^a{}_{;c} = 0` and `ℒ_η V^{,a} + 4 φ V^{,a} = 0`. -/
theorem trajectoryCollineation_iff (V φ : M → ℝ) (hV : ContMDiff I 𝓘(ℝ) ∞ V)
    (η : Π x : M, TangentSpace I x) {x : M} (hη : MDiffAt (T% η) x) (u : TangentSpace I x) :
    4 * φ x * g x u (lorentzGrad g V x) + g.hessian V x (η x) u -
        g x (g.leviCivitaConnection η x (lorentzGrad g V x)) u = 0 ↔
      g x (mlieBracket I η (lorentzGrad g V) x) u +
        4 * φ x * g x (lorentzGrad g V x) u = 0 := by
  rw [apply_mlieBracket_lorentzGrad_add g V φ hV η hη u]

/-- **Trajectory collineation identity (`eq.2.2`, vector form)**: equivalence between
`4 φ ∇_g V + ∇_η(∇_g V) - ∇_{∇_g V} η = 0` and `[η, ∇_g V] + 4 φ ∇_g V = 0`. -/
theorem trajectoryCollineation_vec_iff (V φ : M → ℝ) (hV : ContMDiff I 𝓘(ℝ) ∞ V)
    (η : Π x : M, TangentSpace I x) {x : M} (hη : MDiffAt (T% η) x) :
    (4 * φ x) • lorentzGrad g V x + g.leviCivitaConnection (lorentzGrad g V) x (η x) -
        g.leviCivitaConnection η x (lorentzGrad g V x) = 0 ↔
      mlieBracket I η (lorentzGrad g V) x + (4 * φ x) • lorentzGrad g V x = 0 := by
  rw [mlieBracket_lorentzGrad_eq g V hV η hη]
  constructor <;> intro h <;> exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm,
    add_left_comm, add_assoc] using h)

/-- Differentiating the natural trajectory collineation selection rule (`eq.2.3`)
`V_{,a} η^a + 2(φ - c)(V - E₀) = 0` for a CKV `η` with conformal factor `φ + c` produces
`ℒ_η V^{,a} + 4 φ V^{,a} + 2(V - E₀) φ^{,a} = 0`. -/
theorem naturalTrajectoryCollineation_mvfderiv_eq {V φ : M → ℝ} {c E₀ : ℝ}
    {η : Π x : M, TangentSpace I x}
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hckv : g.IsConformalKillingFieldWith (fun x ↦ φ x + c) η)
    (hsel : ∀ y : M, mvfderiv I V y (η y) + 2 * (φ y - c) * (V y - E₀) = 0)
    (x : M) (u : TangentSpace I x) :
    g x (mlieBracket I η (lorentzGrad g V) x) u + 4 * φ x * g x (lorentzGrad g V x) u +
      2 * (V x - E₀) * mvfderiv I φ x u = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hηx : MDiffAt (T% η) x := (hckv.contMDiff x).mdifferentiableAt (by simp)
  have hfun : (fun y : M ↦ mvfderiv I V y (η y) + 2 * (φ y - c) * (V y - E₀)) = fun _ ↦ 0 :=
    funext hsel
  have hmd1 : MDiffAt (fun y : M ↦ mvfderiv I V y (η y)) x :=
    TauCeti.mdifferentiableAt_mvfderiv_apply (hV x) (by simp) hηx
  have hφsub : MDiffAt (fun y ↦ φ y - c) x :=
    ((hφ x).mdifferentiableAt (by simp)).sub (mdifferentiableAt_const (c := c))
  have hφ' : MDiffAt (fun y ↦ 2 * (φ y - c)) x := (mdifferentiableAt_const (c := (2 : ℝ))).mul hφsub
  have hV' : MDiffAt (fun y ↦ V y - E₀) x :=
    ((hV x).mdifferentiableAt (by simp)).sub (mdifferentiableAt_const (c := E₀))
  have hd0 : mvfderiv I (fun y ↦ mvfderiv I V y (η y) + 2 * (φ y - c) * (V y - E₀)) x u = 0 := by
    rw [hfun, mvfderiv_const, _root_.zero_apply]
  rw [mvfderiv_fun_add_apply (fun y ↦ mvfderiv I V y (η y))
      (fun y ↦ 2 * (φ y - c) * (V y - E₀)) hmd1 (hφ'.mul hV') u,
    mvfderiv_fun_mul_apply (fun y ↦ 2 * (φ y - c)) (fun y ↦ V y - E₀) hφ' hV' u,
    mvfderiv_fun_const_mul_apply 2 hφsub u,
    mvfderiv_fun_sub_const_apply c ((hφ x).mdifferentiableAt (by simp)) u,
    mvfderiv_fun_sub_const_apply E₀ ((hV x).mdifferentiableAt (by simp)) u] at hd0
  have hhess := g.hessian_apply_eq_mvfderiv_sub hV (fun _ ↦ u) hηx
  have hmv1 : mvfderiv I (fun y ↦ mvfderiv I V y (η y)) x u =
      g.hessian V x (η x) u + mvfderiv I V x (g.leviCivitaConnection η x u) := by
    rw [g.hessian_comm hV x (η x) u]; linarith
  have hlie := hckv.lieDeriv_eq x (lorentzGrad g V x) u
  rw [g.lieDerivMetric_apply, apply_lorentzGrad_apply, apply_lorentzGrad_apply] at hlie
  rw [hmv1] at hd0
  rw [apply_mlieBracket_lorentzGrad_add g V φ hV η hηx u,
    g.apply_comm x u (lorentzGrad g V x), apply_lorentzGrad_apply]
  linarith

/-- Along any constrained trajectory `γ` on `s`, a CKV `η` with conformal factor `φ + c`
satisfying the selection rule (`eq.2.3`) satisfies `(g(η, γ'))' = -4 c (V - E₀)`. -/
theorem naturalTrajectoryCollineation_hasDerivWithinAt {V φ : M → ℝ} {c E₀ : ℝ}
    {η : Π x : M, TangentSpace I x} {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hγ : IsConstrainedTrajectoryOn g V E₀ γ s) (ht : t ∈ s)
    (hckv : g.IsConformalKillingFieldWith (fun x ↦ φ x + c) η)
    (hsel : ∀ y : M, mvfderiv I V y (η y) + 2 * (φ y - c) * (V y - E₀) = 0) :
    HasDerivWithinAt (fun r ↦ g (γ r) (η (γ r)) (curveVelocityWithin I γ s r))
      (-4 * c * (V (γ t) - E₀)) s t := by
  have hc := hγ.isConservativeTrajectoryOn
  have hγt : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t := hc.mdifferentiableOn t ht
  have hη_coord := differentiableWithinAt_sectionCoord γ (fun r ↦ η (γ r))
    (((hckv.contMDiff (γ t)).mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt t hγt)
    (mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hv_coord := differentiableWithinAt_sectionCoord_curveVelocityWithin γ hc.uniqueDiffOn
    hc.contMDiffOn ht (mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hm := (g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.hasDerivWithinAt_apply_alongCurveWithin hγt hη_coord hv_coord)
  rw [alongCurveWithin_pullback_curveVelocityWithin g.leviCivitaConnection γ η
      (hc.uniqueDiffOn t ht) hγt ((hckv.contMDiff (γ t)).mdifferentiableAt (by simp)),
    ← accelerationWithin_def, hc.accel_eq t ht, map_neg,
    g.apply_comm (γ t) (η (γ t)) (lorentzGrad g V (γ t)), apply_lorentzGrad_apply,
    hckv.apply_leviCivitaConnection_self] at hm
  have hcon : g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) =
      -2 * (V (γ t) - E₀) := by
    have h0 := hγ.energyConstraintResidual_eq_zero ht
    rw [energyConstraintResidual_apply] at h0; linarith
  refine hm.congr_deriv ?_; have hs0 := hsel (γ t); rw [hcon]; linarith

/-- When `c = 0`, a natural trajectory collineation (`eq.2.3`) yields the autonomous linear
first integral `J_2 = g(η, v)` (`eq.cons22.2`). -/
theorem naturalTrajectoryCollineation_isConstrainedQFI_of_zero {V φ : M → ℝ} {E₀ : ℝ}
    {η : Π x : M, TangentSpace I x}
    (hckv : g.IsConformalKillingFieldWith φ η)
    (hsel : ∀ y : M, mvfderiv I V y (η y) + 2 * φ y * (V y - E₀) = 0) :
    IsConstrainedQFI g V E₀ (fun _ x v ↦ g x (η x) v) := by
  rw [isConstrainedQFI_iff]
  intro γ s hconn hγ t₁ t₂ ht₁ ht₂
  refine IsPreconnected.eq_of_hasDerivWithinAt_zero
    (f := fun r ↦ g (γ r) (η (γ r)) (curveVelocityWithin I γ s r)) hconn (fun t ht ↦ ?_) ht₁ ht₂
  simpa using naturalTrajectoryCollineation_hasDerivWithinAt (g := g) (c := 0) hγ ht
    (hckv.congr fun x ↦ by ring) (fun y ↦ by simpa using hsel y)

end Collineations

/-! ### 2. Contractions, Integrability Conditions, and Disproved Identity Counterexample -/

section ContractionsAndIntegrability

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- Metric trace of the symmetrized covariant derivative `L_{(a;b)}` equals the divergence
`div_g(L^♯) = L^a{}_{;a}`. -/
theorem traceBilin_symmCovDerivOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hL : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L y)) x) :
    g.traceBilin (g.symmCovDerivOneForm L) x =
      divVec g.leviCivitaConnection (fun y ↦ g.sharp y (L y)) x := by
  have hbilin : (g.symmCovDerivOneForm L x).toBilinForm =
      (1 / 2 : ℝ) • g.lieDerivMetric g.leviCivitaConnection (fun y ↦ g.sharp y (L y)) x := by
    ext u v; exact g.symmCovDerivOneForm_eq_half_lieDerivMetric hL u v
  rw [g.traceBilin_apply, hbilin, LinearMap.BilinForm.metricTrace_smul,
    g.metricTrace_lieDerivMetric]
  ring

/-- Metric trace commutes with time differentiation: `tr_g(K_{ab,t}) = ∂_t (tr_g K_2)`. -/
theorem traceBilin_timeDerivBilin (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hK₂ : IsSmoothTimeDepBilin (I := I) K₂) (t : ℝ) (x : M) :
    g.traceBilin (timeDerivBilin (I := I) K₂ t) x =
      deriv (fun τ ↦ g.traceBilin (K₂ τ) x) t := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have htr (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
      (g x).toBilinForm.metricTrace (g.nondegenerate x) B.toBilinForm = ∑ i, B (d i) (b i) :=
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) B.toBilinForm b
  have hsum_eq : (fun τ ↦ g.traceBilin (K₂ τ) x) = fun τ ↦ ∑ i, K₂ τ x (d i) (b i) :=
    funext fun τ ↦ by rw [g.traceBilin_apply, htr (K₂ τ x)]
  rw [g.traceBilin_apply, htr, hsum_eq,
    (HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_bilin_apply hK₂ t x (d i) (b i)).deriv]

/-- Antisymmetrized covariant derivative `L_{[a;b]} = (1 / 2) (L_{a;b} - L_{b;a})` of a 1-form,
where `L_{a;b} = (∇_b L)_a`. -/
def antisymmCovDerivOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x v u -
    g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x u v)

theorem antisymmCovDerivOneForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (u v : TangentSpace I x) :
    antisymmCovDerivOneForm g L x u v = (1 / 2 : ℝ) *
      (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x v u -
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x u v) := (rfl)

@[simp, grind =] theorem antisymmCovDerivOneForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (u v : TangentSpace I x) :
    antisymmCovDerivOneForm g L x u v = (1 / 2 : ℝ) *
      (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x v u -
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x u v) := (rfl)

/-- The antisymmetrized covariant derivative of an exact 1-form `df` vanishes. -/
theorem antisymmCovDerivOneForm_mvfderiv (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (u v : TangentSpace I x) :
    antisymmCovDerivOneForm g (fun y ↦ mvfderiv I f y) x u v = 0 := by
  have hdf := ContMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞) (by simpa using hf)
  have h1 (a b : TangentSpace I x) :
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
        (fun y ↦ mvfderiv I f y) x a b = g.hessian f x a b := by
    rw [g.hom_trivial_eq_apply_leviCivitaConnection_sharp ((hdf x).mdifferentiableAt (by simp)),
      g.hessian_apply]; rfl
  rw [antisymmCovDerivOneForm_apply, h1 v u, h1 u v, g.hessian_comm hf x v u, sub_self, mul_zero]

private theorem antisymmCovDerivOneForm_eq_extend
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hL : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L y)) x) (u v : TangentSpace I x) :
    antisymmCovDerivOneForm g L x u v = (1 / 2 : ℝ) *
      (mvfderiv I (fun y ↦ L y (extend E u y)) x v -
        mvfderiv I (fun y ↦ L y (extend E v y)) x u +
        L x (mlieBracket I (extend E u) (extend E v) x)) := by
  have hU := mdifferentiableAt_extend I E u
  have hV := mdifferentiableAt_extend I E v
  have h1 := g.leviCivitaConnection.hom_apply (CovariantDerivative.trivial ℝ) hL hU v
  have h2 := g.leviCivitaConnection.hom_apply (CovariantDerivative.trivial ℝ) hL hV u
  have ht := (torsion_eq_zero_iff g.leviCivitaConnection).1
    g.isLeviCivitaConnection_leviCivitaConnection.torsion hU hV
  simp only [extend_apply_self, CovariantDerivative.trivial_apply] at h1 h2 ht
  rw [antisymmCovDerivOneForm_apply, h1, h2, ← ht, map_sub]; ring

private theorem antisymmCovDerivOneForm_add
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {L₁ L₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (h₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L₁ y)) x)
    (h₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L₂ y)) x) (u v : TangentSpace I x) :
    antisymmCovDerivOneForm g (L₁ + L₂) x u v =
      antisymmCovDerivOneForm g L₁ x u v + antisymmCovDerivOneForm g L₂ x u v := by
  have hadd := (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ))
    |>.isCovariantDerivativeOnUniv.add h₁ h₂ (Set.mem_univ x)
  simp only [antisymmCovDerivOneForm_apply, hadd, _root_.add_apply]; ring

private theorem antisymmCovDerivOneForm_const_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ)
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hL : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L y)) x) (u v : TangentSpace I x) :
    antisymmCovDerivOneForm g (c • L) x u v = c * antisymmCovDerivOneForm g L x u v := by
  have hleib := (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ))
    |>.isCovariantDerivativeOnUniv.leibniz (g := fun _ : M ↦ c) hL mdifferentiableAt_const
      (Set.mem_univ x)
  have hf : (fun _ : M ↦ c) • L = c • L := rfl
  rw [hf, mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at hleib
  simp only [antisymmCovDerivOneForm_apply, hleib, _root_.smul_apply, smul_eq_mul]; ring

/-- Time differentiation commutes with the antisymmetrized covariant derivative:
`(K_{1,t})_{[a;b]} = ∂_t (K_{1 [a;b]})`. -/
theorem antisymmCovDerivOneForm_timeDeriv_eq_deriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hK₁ : IsSmoothTimeDepOneForm (I := I) K₁) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    antisymmCovDerivOneForm g (timeDerivOneForm (I := I) K₁ t) x u v =
      deriv (fun τ ↦ antisymmCovDerivOneForm g (K₁ τ) x u v) t := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hK_eval (w : TangentSpace I x) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M ↦ K₁ p.1 p.2 (extend E w p.2)) (t, x) := by
    have hcomp := ContMDiffAt.clm_bundle_apply (F₁ := E) (E₁ := TangentSpace I)
      (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (b := Prod.snd) (ϕ := fun p : ℝ × M ↦ K₁ p.1 p.2)
      (((isSmoothTimeDepOneForm_iff_contMDiff K₁).1 hK₁) (t, x))
      ((contMDiffAt_extend (k := ∞) I E w).comp (t, x) contMDiffAt_snd)
    simpa [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using
      (contMDiffAt_totalSpace_iff.mp hcomp).2
  have hK_eq (w : TangentSpace I x) (y : M) : timeDerivOneForm (I := I) K₁ t y (extend E w y) =
      deriv (fun τ ↦ K₁ τ y (extend E w y)) t := hK₁.timeDeriv_apply t y _
  have hdW := hasDerivAt_oneForm_apply hK₁ t x (mlieBracket I (extend E u) (extend E v) x)
  have hdU : HasDerivAt (fun τ ↦ mvfderiv I (fun y ↦ K₁ τ y (extend E u y)) x v)
      (mvfderiv I (fun y ↦ timeDerivOneForm (I := I) K₁ t y (extend E u y)) x v) t := by
    simpa only [funext (hK_eq u)] using hasDerivAt_mvfderiv_apply ((hK_eval u).of_le (by simp)) v
  have hdV : HasDerivAt (fun τ ↦ mvfderiv I (fun y ↦ K₁ τ y (extend E v y)) x u)
      (mvfderiv I (fun y ↦ timeDerivOneForm (I := I) K₁ t y (extend E v y)) x u) t := by
    simpa only [funext (hK_eq v)] using hasDerivAt_mvfderiv_apply ((hK_eval v).of_le (by simp)) u
  have htot : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) *
      (mvfderiv I (fun y ↦ K₁ τ y (extend E u y)) x v -
        mvfderiv I (fun y ↦ K₁ τ y (extend E v y)) x u +
        K₁ τ x (mlieBracket I (extend E u) (extend E v) x)))
      ((1 / 2 : ℝ) * (mvfderiv I (fun y ↦ timeDerivOneForm (I := I) K₁ t y (extend E u y)) x v -
        mvfderiv I (fun y ↦ timeDerivOneForm (I := I) K₁ t y (extend E v y)) x u +
        timeDerivOneForm (I := I) K₁ t x (mlieBracket I (extend E u) (extend E v) x))) t :=
    ((hdU.fun_sub hdV).fun_add hdW).const_mul (1 / 2 : ℝ)
  have hfun : (fun τ ↦ antisymmCovDerivOneForm g (K₁ τ) x u v) = fun τ ↦
      (1 / 2 : ℝ) * (mvfderiv I (fun y ↦ K₁ τ y (extend E u y)) x v -
        mvfderiv I (fun y ↦ K₁ τ y (extend E v y)) x u +
        K₁ τ x (mlieBracket I (extend E u) (extend E v) x)) :=
    funext fun τ ↦ antisymmCovDerivOneForm_eq_extend g
      ((hK₁.contMDiff_at τ x).mdifferentiableAt (by simp)) u v
  rw [hfun, htot.deriv, antisymmCovDerivOneForm_eq_extend g
    ((hK₁.timeDeriv.contMDiff_at t x).mdifferentiableAt (by simp)) u v]

section DirectSol
variable {V : M → ℝ} {E₀ : ℝ}
  {K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {K₀ ψ : ℝ → M → ℝ}
  {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}

/-- Contraction `eq.cons6.1`: for any direct-method QFI solution, `X_a` equals the canonical CKT
associated 1-form `cktAssociatedOneForm (K₂ t)`. -/
theorem IsDirectQFISolution.eq_cktAssociatedOneForm
    (h : IsDirectQFISolution g V E₀ K₂ K₁ K₀ ψ X) (t : ℝ) (x : M) :
    X t x = g.cktAssociatedOneForm (K₂ t) x :=
  congrFun (h.eq_ckt t).eq_cktAssociatedOneForm x

/-- Pointwise evaluation of `eq.cons6.1`:
`X_a = (n + 2)⁻¹ (K^b{}_{b;a} + 2 K^b{}_{a;b})`. -/
theorem IsDirectQFISolution.cktAssociated_apply
    (h : IsDirectQFISolution g V E₀ K₂ K₁ K₀ ψ X) (t : ℝ) (x : M) (u : TangentSpace I x) :
    X t x u = (1 / ((Module.finrank ℝ E : ℝ) + 2)) *
      (mvfderiv I (g.traceBilin (K₂ t)) x u +
        2 * g.divBilin g.leviCivitaConnection (K₂ t) x u) :=
  (h.eq_ckt t).associated_apply x u

/-- Trace contraction identity for `eq.cons5.2` without division by dimension:
`n * ψ = tr_g(K_{(a;b)}) + tr_g(K_{ab,t})`. -/
theorem IsDirectQFISolution.finrank_mul_psi_eq
    (h : IsDirectQFISolution g V E₀ K₂ K₁ K₀ ψ X) (t : ℝ) (x : M) :
    (Module.finrank ℝ E : ℝ) * ψ t x =
      g.traceBilin (g.symmCovDerivOneForm (K₁ t)) x +
        g.traceBilin (timeDerivBilin (I := I) K₂ t) x := by
  have hbilin : (g.symmCovDerivOneForm (K₁ t) x).toBilinForm +
      (timeDerivBilin (I := I) K₂ t x).toBilinForm = ψ t x • (g x).toBilinForm := by
    ext u v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      smul_eq_mul]
    linarith [h.eq_symm_deriv t x u v]
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbilin
  rw [LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace, mul_comm] at htr
  simpa only [g.traceBilin_apply] using htr.symm

/-- Contraction `eq.cons6.2`: for `0 < Module.finrank ℝ E`,
`ψ = (1 / n) * (tr_g(K_{(a;b)}) + tr_g(K_{ab,t}))`. -/
theorem IsDirectQFISolution.psi_eq
    (h : IsDirectQFISolution g V E₀ K₂ K₁ K₀ ψ X) (hn : 0 < Module.finrank ℝ E)
    (t : ℝ) (x : M) :
    ψ t x = (1 / (Module.finrank ℝ E : ℝ)) *
      (g.traceBilin (g.symmCovDerivOneForm (K₁ t)) x +
        g.traceBilin (timeDerivBilin (I := I) K₂ t) x) := by
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← h.finrank_mul_psi_eq t x, one_div, inv_mul_cancel_left₀ hn0]

/-- Divergence and time-derivative form of contraction `eq.cons6.2`:
`ψ = (1 / n) * (K^a{}_{;a} + ∂_t K^a{}_a)`. -/
theorem IsDirectQFISolution.psi_eq_divVec_add_deriv_traceBilin
    (h : IsDirectQFISolution g V E₀ K₂ K₁ K₀ ψ X) (hn : 0 < Module.finrank ℝ E)
    (t : ℝ) (x : M) :
    ψ t x = (1 / (Module.finrank ℝ E : ℝ)) *
      (divVec g.leviCivitaConnection (fun y ↦ g.sharp y (K₁ t y)) x +
        deriv (fun τ ↦ g.traceBilin (K₂ τ) x) t) := by
  rw [h.psi_eq hn t x,
    traceBilin_symmCovDerivOneForm g ((h.smooth₁.contMDiff_at t x).mdifferentiableAt (by simp)),
    traceBilin_timeDerivBilin g h.smooth₂ t x]

/-- **Repaired mixed space-time integrability condition
(`eq.cons7.1`, repaired product-rule form)** from `K_{,[at]} = 0`: includes the product-rule
term `+ 2 * ψ t x * mvfderiv I V x u` omitted in the printed equation (`main.tex:207`). -/
theorem IsDirectQFISolution.integrability_time_space
    (h : IsDirectQFISolution g V E₀ K₂ K₁ K₀ ψ X) (hV : ContMDiff I 𝓘(ℝ) ∞ V)
    (t : ℝ) (x : M) (u : TangentSpace I x) :
    timeDerivOneForm (I := I) (timeDerivOneForm (I := I) K₁) t x u -
      2 * timeDerivBilin (I := I) K₂ t x u (lorentzGrad g V x) +
      mvfderiv I (fun y ↦ K₁ t y (lorentzGrad g V y)) x u +
      2 * ψ t x * mvfderiv I V x u +
      2 * (V x - E₀) * (mvfderiv I (ψ t) x u - timeDerivOneForm (I := I) X t x u) = 0 := by
  have hcomm := h.smooth₀.deriv_mvfderiv_comm t x u
  have hlhs_eq : (fun τ ↦ mvfderiv I (K₀ τ) x u) = fun τ ↦
      2 * K₂ τ x u (lorentzGrad g V x) + 2 * (V x - E₀) * X τ x u -
        timeDerivOneForm (I := I) K₁ τ x u := funext fun τ ↦ h.eq_grad_scalar τ x u
  have hlhs_deriv : deriv (fun τ ↦ mvfderiv I (K₀ τ) x u) t =
      2 * timeDerivBilin (I := I) K₂ t x u (lorentzGrad g V x) +
        2 * (V x - E₀) * timeDerivOneForm (I := I) X t x u -
        timeDerivOneForm (I := I) (timeDerivOneForm (I := I) K₁) t x u := by
    rw [hlhs_eq]
    exact (((hasDerivAt_bilin_apply h.smooth₂ t x u (lorentzGrad g V x)).const_mul 2).add
      ((hasDerivAt_oneForm_apply h.smoothX t x u).const_mul (2 * (V x - E₀))) |>.sub
        (hasDerivAt_oneForm_apply h.smooth₁.timeDeriv t x u)).deriv
  have hrhs_eq : (fun y ↦ deriv (fun τ ↦ K₀ τ y) t) =
      fun y ↦ K₁ t y (lorentzGrad g V y) + 2 * (V y - E₀) * ψ t y :=
    funext fun y ↦ h.eq_time_scalar t y
  have hK₁V_diff : MDiffAt (fun y ↦ K₁ t y (lorentzGrad g V y)) x := by
    have hcomp := (h.smooth₁.contMDiff_at t x).clm_bundle_apply (contMDiff_lorentzGrad g hV x)
    simpa [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using
      (contMDiffAt_totalSpace_iff.mp hcomp).2.mdifferentiableAt (by simp)
  have hVsub : MDiffAt (fun y ↦ V y - E₀) x :=
    ((hV x).mdifferentiableAt (by simp)).sub (mdifferentiableAt_const (c := E₀))
  have hV' : MDiffAt (fun y ↦ 2 * (V y - E₀)) x :=
    (mdifferentiableAt_const (c := (2 : ℝ))).mul hVsub
  have hψ' := (h.smoothψ.contMDiff_at t x).mdifferentiableAt (by simp)
  have hrhs_deriv : mvfderiv I (fun y ↦ deriv (fun τ ↦ K₀ τ y) t) x u =
      mvfderiv I (fun y ↦ K₁ t y (lorentzGrad g V y)) x u + 2 * ψ t x * mvfderiv I V x u +
        2 * (V x - E₀) * mvfderiv I (ψ t) x u := by
    rw [hrhs_eq, mvfderiv_fun_add_apply (fun y ↦ K₁ t y (lorentzGrad g V y))
        (fun y ↦ 2 * (V y - E₀) * ψ t y) hK₁V_diff (hV'.mul hψ') u,
      mvfderiv_fun_mul_apply (fun y ↦ 2 * (V y - E₀)) (ψ t) hV' hψ' u,
      mvfderiv_fun_const_mul_apply 2 hVsub u,
      mvfderiv_fun_sub_const_apply E₀ ((hV x).mdifferentiableAt (by simp)) u]; ring
  rw [hlhs_deriv, hrhs_deriv] at hcomm; linarith

/-- **Spatial integrability condition (`eq.cons7.2`)** from `K_{;[ab]} = 0`:
`2 (K_{c[a} V^{,c})_{;b]} - K_{[a;b],t} + 2 [(V - E₀) X_{[a}]_{;b]} = 0`. -/
theorem IsDirectQFISolution.integrability_space_space
    (h : IsDirectQFISolution g V E₀ K₂ K₁ K₀ ψ X) (hV : ContMDiff I 𝓘(ℝ) ∞ V)
    (t : ℝ) (x : M) (u v : TangentSpace I x) :
    2 * antisymmCovDerivOneForm g (fun y ↦ K₂ t y (lorentzGrad g V y)) x u v -
      deriv (fun τ ↦ antisymmCovDerivOneForm g (K₁ τ) x u v) t +
      2 * antisymmCovDerivOneForm g (fun y ↦ (V y - E₀) • X t y) x u v = 0 := by
  let α : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦ K₂ t y (lorentzGrad g V y)
  let β : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦ (V y - E₀) • X t y
  let γ : (y : M) → TangentSpace I y →L[ℝ] ℝ := timeDerivOneForm (I := I) K₁ t
  have hα : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) x :=
    ((h.smooth₂.contMDiff_at t x).clm_bundle_apply (contMDiff_lorentzGrad g hV x)).mdifferentiableAt
      (by simp)
  have hβ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (β y)) x :=
    (((hV x).sub (contMDiffAt_const (c := E₀))).smul_section
      (h.smoothX.contMDiff_at t x)).mdifferentiableAt (by simp)
  have hγ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (γ y)) x :=
    (h.smooth₁.timeDeriv.contMDiff_at t x).mdifferentiableAt (by simp)
  have h_eq : (fun y ↦ mvfderiv I (K₀ t) y) = ((2 : ℝ) • α + (2 : ℝ) • β) + (-1 : ℝ) • γ := by
    funext y; ext w
    simp only [Pi.add_apply, Pi.smul_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      α, β, γ, h.symm₂ t y (lorentzGrad g V y) w]
    rw [h.eq_grad_scalar t y w]; ring
  have h0 := antisymmCovDerivOneForm_mvfderiv g (h.smooth₀.contMDiff_at t) x u v
  have h2α : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (((2 : ℝ) • α) y)) x :=
    (mdifferentiableAt_const (c := (2 : ℝ))).smul_section hα
  have h2β : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (((2 : ℝ) • β) y)) x :=
    (mdifferentiableAt_const (c := (2 : ℝ))).smul_section hβ
  have hnegγ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (((-1 : ℝ) • γ) y)) x :=
    (mdifferentiableAt_const (c := (-1 : ℝ))).smul_section hγ
  rw [h_eq, antisymmCovDerivOneForm_add g (mdifferentiableAt_add_section h2α h2β) hnegγ u v,
    antisymmCovDerivOneForm_add g h2α h2β u v, antisymmCovDerivOneForm_const_smul g 2 hα u v,
    antisymmCovDerivOneForm_const_smul g 2 hβ u v,
    antisymmCovDerivOneForm_const_smul g (-1) hγ u v] at h0
  rw [← antisymmCovDerivOneForm_timeDeriv_eq_deriv g h.smooth₁ t x u v]; change _ = (0 : ℝ)
  linarith

end DirectSol

section DisprovedIdentityCounterexample

/-- The punctured Euclidean plane `E² \ {0}`. -/
def puncturedPlane : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p : EuclideanSpace ℝ (Fin 2) | p ≠ 0}, isOpen_ne⟩

/-- Coordinate equivalence between `T_p(E² \ {0})` and `E²`. -/
def pCoord (p : puncturedPlane) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : EuclideanSpace ℝ (Fin 2)))

private def innerE2CLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ innerSL ℝ u
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

private theorem innerE2CLM_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    innerE2CLM u v = inner ℝ u v := (rfl)

private theorem flatE2Metric_symm : innerE2CLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, innerE2CLM_apply, real_inner_comm]⟩

private theorem flatE2Metric_nondegenerate : innerE2CLM.toBilinForm.Nondegenerate := by
  have hsep : innerE2CLM.toBilinForm.SeparatingLeft := fun u hu ↦ by
    by_contra hne; have h := hu u
    simp only [ContinuousLinearMap.toBilinForm_apply, innerE2CLM_apply,
      real_inner_self_eq_norm_sq] at h
    exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  exact (LinearMap.IsRefl.nondegenerate_iff_separatingLeft flatE2Metric_symm.isRefl).2 hsep

private def flatE2Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (M := EuclideanSpace ℝ (Fin 2)) :=
  constNondegenerateMetric innerE2CLM flatE2Metric_symm flatE2Metric_nondegenerate

private theorem flatE2Metric_apply (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    flatE2Metric x u v =
      inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) :=
  (constNondegenerateMetric_apply innerE2CLM flatE2Metric_symm flatE2Metric_nondegenerate
    x u v).trans rfl

/-- Standard Euclidean metric restricted to `puncturedPlane = E² \ {0}`. -/
def puncturedPlaneMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := puncturedPlane) :=
  flatE2Metric.restrictOpenTangentSpace puncturedPlane

theorem puncturedPlaneMetric_apply (p : puncturedPlane)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    puncturedPlaneMetric p u v = inner ℝ (pCoord p u) (pCoord p v) := by
  rw [puncturedPlaneMetric, flatE2Metric.restrictOpenTangentSpace_apply, flatE2Metric_apply]; rfl

/-- Inverse-square potential `V(p) = (‖p‖^2)⁻¹` on `E² \ {0}`. -/
def invSqPotential (p : puncturedPlane) : ℝ := (‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2)⁻¹

theorem invSqPotential_def (p : puncturedPlane) :
    invSqPotential p = (‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2)⁻¹ := (rfl)

/-- Radial 1-form `K₁(t, p)(u) = ⟪p, u⟫` on `E² \ {0}`. -/
def radialOneForm (_ : ℝ) (p : puncturedPlane) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p →L[ℝ] ℝ :=
  (innerSL ℝ (p : EuclideanSpace ℝ (Fin 2))).comp (pCoord p).toContinuousLinearMap

theorem radialOneForm_apply (t : ℝ) (p : puncturedPlane)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    radialOneForm t p u = inner ℝ (p : EuclideanSpace ℝ (Fin 2)) (pCoord p u) := (rfl)

theorem contMDiff_invSqPotential :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ invSqPotential := fun p ↦ by
  have hp0 : ‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr p.2)
  exact ((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 2))).contDiffAt.inv
    hp0).contMDiffAt.comp p (contMDiff_subtype_val p)

theorem mvfderiv_invSqPotential (p : puncturedPlane)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) invSqPotential p u =
      (-2 / (‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ^ 2) *
        inner ℝ (p : EuclideanSpace ℝ (Fin 2)) (pCoord p u) := by
  have hp0 : ‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr p.2)
  have hns := hasStrictFDerivAt_norm_sq (p : EuclideanSpace ℝ (Fin 2))
  have hsub : MDiffAt (Subtype.val : puncturedPlane → EuclideanSpace ℝ (Fin 2)) p :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞)
      (U := puncturedPlane) p).mdifferentiableAt (by simp)
  have hsub_mv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : puncturedPlane → EuclideanSpace ℝ (Fin 2)) p u = pCoord p u := by
    rw [mvfderiv, mfderiv_subtype_val]; rfl
  let g₁ : puncturedPlane → ℝ := fun q ↦ ‖(q : EuclideanSpace ℝ (Fin 2))‖ ^ 2
  have hg₁ : MDiffAt g₁ p := hns.differentiableAt.mdifferentiableAt.comp p hsub
  rw [show invSqPotential = (fun r : ℝ ↦ r⁻¹) ∘ g₁ from rfl,
    TauCeti.mvfderiv_scalar_comp hg₁ (differentiableAt_inv hp0), _root_.smul_apply, smul_eq_mul,
    deriv_inv, show g₁ = (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ∘ Subtype.val from rfl,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hns.differentiableAt hsub u,
    hns.hasFDerivAt.fderiv, hsub_mv, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    show (innerSL ℝ (p : EuclideanSpace ℝ (Fin 2))) (pCoord p u) =
      inner ℝ (p : EuclideanSpace ℝ (Fin 2)) (pCoord p u) from rfl]
  dsimp only [Function.comp_apply]; ring

theorem lorentzGrad_invSqPotential (p : puncturedPlane) :
    pCoord p (lorentzGrad puncturedPlaneMetric invSqPotential p) =
      (-2 / (‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ^ 2) • (p : EuclideanSpace ℝ (Fin 2)) := by
  have heq : lorentzGrad puncturedPlaneMetric invSqPotential p =
      (pCoord p).symm ((-2 / (‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ^ 2) •
        (p : EuclideanSpace ℝ (Fin 2))) := by
    rw [lorentzGrad_def]; symm; rw [puncturedPlaneMetric.eq_sharp_iff]
    intro w; rw [puncturedPlaneMetric_apply, (pCoord p).apply_symm_apply, inner_smul_left]
    simp only [ContinuousLinearMap.coe_coe, mvfderiv_invSqPotential p w,
      starRingEnd_apply, star_trivial]
  exact (congrArg (pCoord p) heq).trans ((pCoord p).apply_symm_apply _)

private noncomputable def radialAmbientV (y : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm y

theorem contMDiff_radialOneForm_spatial :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
      (fun p : puncturedPlane ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p (radialOneForm 0 p)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun p ↦ radialOneForm 0 p)).2 fun Y hY ↦ ?_
  have hV_comp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (fun p : puncturedPlane ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2))
        (p : EuclideanSpace ℝ (Fin 2)) (radialAmbientV (p : EuclideanSpace ℝ (Fin 2)))) :=
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_id).comp contMDiff_subtype_val
  have hY_comp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (fun p : puncturedPlane ↦ (⟨(p : EuclideanSpace ℝ (Fin 2)),
        tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p (Y p)⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) :=
    ((contMDiff_subtype_val (n := ∞)).contMDiff_tangentMap le_rfl |>.comp hY).congr fun p ↦
      (TauCeti.Manifold.tangentMap_subtype_val ⟨p, Y p⟩).symm
  have hcomp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞
      (fun p : puncturedPlane ↦ inner ℝ (p : EuclideanSpace ℝ (Fin 2)) (pCoord p (Y p))) :=
    fun p ↦ by
      have hflat_sub := (flatE2Metric.contMDiff (p : EuclideanSpace ℝ (Fin 2))).comp p
        (contMDiff_subtype_val p)
      have hpair := ContMDiffAt.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin 2))
        (E₁ := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (F₂ := EuclideanSpace ℝ (Fin 2)) (E₂ := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (F₃ := ℝ) (E₃ := Bundle.Trivial (EuclideanSpace ℝ (Fin 2)) ℝ)
        (b := (Subtype.val : puncturedPlane → EuclideanSpace ℝ (Fin 2)))
        (ψ := fun q : puncturedPlane ↦ flatE2Metric (q : EuclideanSpace ℝ (Fin 2)))
        hflat_sub (hV_comp p) (hY_comp p)
      have hsnd := (contMDiffAt_totalSpace_iff.mp hpair).2
      simp only [Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] at hsnd
      exact hsnd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
        change flatE2Metric (q : EuclideanSpace ℝ (Fin 2))
          (radialAmbientV (q : EuclideanSpace ℝ (Fin 2)))
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q (Y q)) = _
        rw [flatE2Metric_apply]; rfl)
  intro p; rw [contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
  simpa [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply,
    radialOneForm_apply] using hcomp p

private theorem symmCovDerivOneForm_radialOneForm (t : ℝ) (p : puncturedPlane)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    puncturedPlaneMetric.symmCovDerivOneForm (radialOneForm t) p u v =
      puncturedPlaneMetric p u v := by
  have hr : radialOneForm t = radialOneForm 0 := rfl
  rw [hr, puncturedPlaneMetric.symmCovDerivOneForm_eq_half_lieDerivMetric
    ((contMDiff_radialOneForm_spatial p).mdifferentiableAt (by simp)) u v,
    puncturedPlaneMetric.lieDerivMetric_apply]
  have hsharp : (fun q : puncturedPlane ↦ puncturedPlaneMetric.sharp q (radialOneForm 0 q)) =
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        Subtype.val radialAmbientV := by
    funext q; symm; rw [puncturedPlaneMetric.eq_sharp_iff]; intro w
    have hiso := flatE2Metric.isLocalIsometry_subtype_val puncturedPlane
    rw [puncturedPlaneMetric, ← hiso.apply_mfderiv q,
      hiso.mfderiv_apply_mpullback radialAmbientV q, flatE2Metric_apply, mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe]
    rfl
  have hcov (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
      puncturedPlaneMetric.leviCivitaConnection
        (fun q : puncturedPlane ↦ puncturedPlaneMetric.sharp q (radialOneForm 0 q)) p w = w := by
    apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p).injective
    rw [hsharp]
    have hV : MDiffAt (T% radialAmbientV) (p : EuclideanSpace ℝ (Fin 2)) :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 differentiableAt_id
    have hloc :=
      ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
        flatE2Metric puncturedPlaneMetric.isLeviCivitaConnection_leviCivitaConnection
        flatE2Metric.isLeviCivitaConnection_leviCivitaConnection hV w
    have hf : flatE2Metric.leviCivitaConnection radialAmbientV (p : EuclideanSpace ℝ (Fin 2))
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p w) =
        tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p w := by
      rw [flatE2Metric, leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hV]
      apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (p : EuclideanSpace ℝ (Fin 2))).injective
      have h_eq : tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p w =
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (p : EuclideanSpace ℝ (Fin 2))).symm
            (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (p : EuclideanSpace ℝ (Fin 2))
              (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p w)) :=
        (ContinuousLinearEquiv.symm_apply_apply _ _).symm
      conv_lhs => rw [h_eq]
      rw [leviCivitaConnection_eq_fderiv_model_space (x := (p : EuclideanSpace ℝ (Fin 2)))
        (V := radialAmbientV) differentiableAt_id]
      change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) (p : EuclideanSpace ℝ (Fin 2)) _ = _
      rw [fderiv_fun_id, ContinuousLinearMap.id_apply]
    exact hloc.trans hf
  rw [hcov u, hcov v]; ring

private theorem radialOneForm_lorentzGrad (t : ℝ) (p : puncturedPlane) :
    radialOneForm t p (lorentzGrad puncturedPlaneMetric invSqPotential p) =
      -2 * invSqPotential p := by
  rw [radialOneForm_apply, lorentzGrad_invSqPotential, inner_smul_right,
    real_inner_self_eq_norm_sq, invSqPotential_def]
  have hn : ‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr p.2)
  field_simp

/-- All PDEs (`IsDirectQFISolution`, `eq.cons6.1`, `eq.cons6.2`, `eq.cons7.2`) hold on `E² \ {0}`
for `V(p) = ‖p‖⁻²`, `E₀ = 0`, `K₂ = 0`, `K₁ = radialOneForm`, `K₀ = 0`, `ψ = 1`, `X = 0`, while the
**printed** `eq.cons7.1` (`main.tex:207`, omitting `+ 2 ψ V_{,a}`) fails strictly. -/
theorem isDirectQFISolution_puncturedPlane :
    IsDirectQFISolution puncturedPlaneMetric invSqPotential 0 0 radialOneForm 0
      (fun _ _ ↦ 1) 0 where
  smooth₂ := IsSmoothTimeDepBilin.zero
  smooth₁ := IsSmoothTimeDepOneForm.const contMDiff_radialOneForm_spatial
  smooth₀ := IsSmoothTimeDepScalar.zero
  smoothψ := IsSmoothTimeDepScalar.const contMDiff_const
  smoothX := IsSmoothTimeDepOneForm.zero
  symm₂ _ _ _ _ := rfl
  eq_ckt _ := puncturedPlaneMetric.isConformalKillingTensor2With_zero
  eq_symm_deriv t p u v := by
    have hz : (0 : ℝ → (x : puncturedPlane) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ) = fun _ _ ↦ 0 := rfl
    have htd : timeDerivBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 0 t p u v = 0 := by
      rw [hz, IsSmoothTimeDepBilin.zero.timeDeriv_apply]; simp
    rw [symmCovDerivOneForm_radialOneForm, htd]; ring
  eq_grad_scalar t p u := by
    have hr : radialOneForm = fun _ ↦ radialOneForm 0 := rfl
    have htd : timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) radialOneForm t p u = 0 := by
      rw [hr, (IsSmoothTimeDepOneForm.const contMDiff_radialOneForm_spatial).timeDeriv_apply]
      simp [radialOneForm_apply]
    simp [htd]
  eq_time_scalar t p := by simp [radialOneForm_lorentzGrad]

/-- **Disproof of printed `eq.cons7.1` (`main.tex:207`)**: under all hypotheses of
`IsDirectQFISolution` (and contractions `eq.cons6.1`, `eq.cons6.2`, `eq.cons7.2`), the printed
`eq.cons7.1` without `+ 2 ψ V_{,a}` is false on `E² \ {0}`. -/
theorem printed_eq_cons7_1_false :
    ∃ (p : puncturedPlane) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) (t : ℝ),
      let K₂ : ℝ → (x : puncturedPlane) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ := 0
      let K₁ := radialOneForm
      let K₀ : ℝ → puncturedPlane → ℝ := 0
      let ψ : ℝ → puncturedPlane → ℝ := fun _ _ ↦ 1
      let X : ℝ → (x : puncturedPlane) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ := 0
      IsDirectQFISolution puncturedPlaneMetric invSqPotential 0 K₂ K₁ K₀ ψ X ∧
        timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
            (timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) K₁) t p u -
          2 * timeDerivBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) K₂ t p u
            (lorentzGrad puncturedPlaneMetric invSqPotential p) +
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (fun y ↦ K₁ t y (lorentzGrad puncturedPlaneMetric invSqPotential y)) p u +
          2 * (invSqPotential p - 0) *
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ψ t) p u -
              timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) X t p u) ≠ 0 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he0_ne : e0 ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z : Fin 2 → ℝ)) h) 0
    simp [e0] at h0
  let p0 : puncturedPlane := ⟨e0, he0_ne⟩
  let u0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p0 := (pCoord p0).symm e0
  refine ⟨p0, u0, 0, isDirectQFISolution_puncturedPlane, ?_⟩
  have hsol := isDirectQFISolution_puncturedPlane
  have ht0 (τ : ℝ) : timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      radialOneForm τ p0 u0 = 0 := by
    rw [hsol.smooth₁.timeDeriv_apply]; simp [radialOneForm_apply]
  have ht1 : timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) radialOneForm) 0 p0 u0 = 0 := by
    rw [hsol.smooth₁.timeDeriv.timeDeriv_apply, funext ht0]; simp
  have ht2 : timeDerivBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      0 0 p0 u0 (lorentzGrad puncturedPlaneMetric invSqPotential p0) = 0 := by
    rw [hsol.smooth₂.timeDeriv_apply]; simp
  have htX : timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 0 0 p0 u0 = 0 := by
    rw [hsol.smoothX.timeDeriv_apply]; simp
  have hmvK : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ radialOneForm 0 y
      (lorentzGrad puncturedPlaneMetric invSqPotential y)) p0 u0 =
      -2 * mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) invSqPotential p0 u0 := by
    rw [show (fun y : puncturedPlane ↦ radialOneForm 0 y
        (lorentzGrad puncturedPlaneMetric invSqPotential y)) = fun y ↦ (-2 : ℝ) * invSqPotential y
        from funext fun y ↦ radialOneForm_lorentzGrad 0 y]
    exact mvfderiv_fun_const_mul_apply (-2)
      ((contMDiff_invSqPotential p0).mdifferentiableAt (by simp)) u0
  rw [ht1, ht2, htX, hmvK, mvfderiv_const, _root_.zero_apply]
  simp only [sub_zero, mul_zero, add_zero, mvfderiv_invSqPotential]
  have hnorm : ‖(p0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by change ‖e0‖ = 1; simp [e0]
  have hinn : inner ℝ (p0 : EuclideanSpace ℝ (Fin 2)) (pCoord p0 u0) = 1 := by
    dsimp only [u0]; rw [(pCoord p0).apply_symm_apply]; simp [p0, e0]
  rw [hnorm, hinn]; norm_num

end DisprovedIdentityCounterexample

end ContractionsAndIntegrability

/-! ### 3. Theorem 1 (`theorem.energy.constrained.systems`) — Sufficiency -/

section TheoremOneSufficiency

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

private theorem symmCovDerivOneForm_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {L : ι → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ∀ i ∈ s, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L i x))) (x : M) :
    g.symmCovDerivOneForm (fun y ↦ ∑ i ∈ s, c i • L i y) x =
      ∑ i ∈ s, c i • g.symmCovDerivOneForm (L i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact g.symmCovDerivOneForm_zero x
  | @insert a s ha ih =>
    have haL := (contMDiff_const (c := c a)).smul_section (hL a (Finset.mem_insert_self a s))
    have hsL := ContMDiff.sum_section fun i hi ↦
      (contMDiff_const (c := c i)).smul_section (hL i (Finset.mem_insert_of_mem hi))
    have hfun : (fun y ↦ ∑ i ∈ insert a s, c i • L i y) =
        ((fun _ : M ↦ c a) • L a) + fun y ↦ ∑ i ∈ s, ((fun _ : M ↦ c i) • L i) y :=
      funext fun y ↦ by simpa using Finset.sum_insert ha
    rw [hfun, g.symmCovDerivOneForm_add ((haL x).mdifferentiableAt (by simp))
        ((hsL x).mdifferentiableAt (by simp)),
      show (fun _ : M ↦ c a) • L a = c a • L a from rfl, g.symmCovDerivOneForm_const_smul,
      show (fun y ↦ ∑ i ∈ s, ((fun _ : M ↦ c i) • L i) y) = fun y ↦ ∑ i ∈ s, c i • L i y from rfl,
      ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem contMDiff_evalLorentzGrad {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) ∞ V)
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ L x (lorentzGrad g V x)) := fun x ↦ by
  have hcomp := (hL x).clm_bundle_apply (contMDiff_lorentzGrad g hV x)
  simpa [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using
    (contMDiffAt_totalSpace_iff.mp hcomp).2

/-- **Theorem 1, Integral 1 (`eq.cons19.1`–`eq.cons19.4`)**: every family satisfying
`IsTypeOneQFICondition` yields a direct-method PDE solution `IsDirectQFISolution`. -/
theorem IsTypeOneQFICondition.toIsDirectQFISolution {V : M → ℝ} {E₀ : ℝ} {ℓ : ℕ}
    {C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {Y : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ}
    (h : IsTypeOneQFICondition g V E₀ ℓ C₀ X₀ L Y G) :
    IsDirectQFISolution g V E₀
      (fun t x ↦ C₀ x - ∑ k : Fin ℓ,
        (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) • g.symmCovDerivOneForm (L k) x)
      (fun t x ↦ ∑ k : Fin ℓ, t ^ (2 * k.1 + 1) • L k x)
      (fun t x ↦ (∑ k : Fin ℓ,
        (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) * L k x (lorentzGrad g V x)) + G x)
      0
      (fun t x ↦ X₀ x - ∑ k : Fin ℓ,
        (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) • Y k x) := by
  have hs₂ : IsSmoothTimeDepBilin (I := I) (fun t x ↦ C₀ x - ∑ k : Fin ℓ,
      (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) • g.symmCovDerivOneForm (L k) x) :=
    (IsSmoothTimeDepBilin.const h.ckt₀.contMDiff).sub
      (IsSmoothTimeDepBilin.finset_sum Finset.univ fun k _ ↦
        IsSmoothTimeDepBilin.smul_time ((contDiff_id.pow _).div_const _)
          (g.contMDiff_symmCovDerivOneForm (h.smoothL k)))
  have hs₁ : IsSmoothTimeDepOneForm (I := I) (fun t x ↦ ∑ k : Fin ℓ, t ^ (2 * k.1 + 1) • L k x) :=
    IsSmoothTimeDepOneForm.finset_sum Finset.univ fun k _ ↦
      IsSmoothTimeDepOneForm.smul_time (contDiff_id.pow _) (h.smoothL k)
  refine {
    smooth₂ := hs₂, smooth₁ := hs₁
    smooth₀ := (IsSmoothTimeDepScalar.finset_sum Finset.univ fun k _ ↦
      IsSmoothTimeDepScalar.smul_time ((contDiff_id.pow _).div_const _)
        (contMDiff_evalLorentzGrad h.smoothV (h.smoothL k))).add
      (IsSmoothTimeDepScalar.const h.smoothG)
    smoothψ := IsSmoothTimeDepScalar.zero
    smoothX := (IsSmoothTimeDepOneForm.const h.ckt₀.contMDiff_associated).sub
      (IsSmoothTimeDepOneForm.finset_sum Finset.univ fun k _ ↦
        IsSmoothTimeDepOneForm.smul_time ((contDiff_id.pow _).div_const _)
          (h.ckt_L k).contMDiff_associated)
    symm₂ := fun t x u v ↦ by
      simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
        h.ckt₀.isSymm x u v]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [g.symmCovDerivOneForm_comm]
    eq_ckt := fun t ↦ h.ckt₀.sub (g.isConformalKillingTensor2With_finset_sum Finset.univ fun k _ ↦
      (h.ckt_L k).const_smul (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)))
    eq_symm_deriv := fun t x u v ↦ ?_
    eq_grad_scalar := fun t x u ↦ ?_
    eq_time_scalar := fun t x ↦ ?_ }
  · have hsum_d : HasDerivAt (fun τ : ℝ ↦ C₀ x u v - ∑ k : Fin ℓ,
        (τ ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) * g.symmCovDerivOneForm (L k) x u v)
        (-∑ k : Fin ℓ, t ^ (2 * k.1 + 1) * g.symmCovDerivOneForm (L k) x u v) t := by
      simpa using (hasDerivAt_const t (C₀ x u v)).fun_sub (HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_pow_div_two_succ k.1 t).mul_const (g.symmCovDerivOneForm (L k) x u v))
    have heq_f : (fun τ ↦ (C₀ x - ∑ k : Fin ℓ,
        (τ ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) • g.symmCovDerivOneForm (L k) x) u v) =
        fun τ ↦ C₀ x u v - ∑ k : Fin ℓ,
          (τ ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) * g.symmCovDerivOneForm (L k) x u v :=
      funext fun τ ↦ by simp
    rw [hs₂.timeDeriv_apply t x u v, heq_f, hsum_d.deriv, symmCovDerivOneForm_finset_sum (g := g)
      Finset.univ (fun k ↦ t ^ (2 * k.1 + 1)) (fun k _ ↦ h.smoothL k) x]; simp
  · have htd : deriv (fun τ ↦ (∑ k : Fin ℓ, τ ^ (2 * k.1 + 1) • L k x) u) t =
        ∑ k : Fin ℓ, (2 * (k.1 : ℝ) + 1) * t ^ (2 * k.1) * L k x u := by
      have heq : (fun τ : ℝ ↦ (∑ k : Fin ℓ, τ ^ (2 * k.1 + 1) • L k x) u) =
          fun τ ↦ ∑ k : Fin ℓ, τ ^ (2 * k.1 + 1) * L k x u := funext fun τ ↦ by simp
      rw [heq]; refine (HasDerivAt.fun_sum fun k _ ↦ ?_).deriv
      simpa [Nat.cast_add, Nat.cast_mul] using (hasDerivAt_pow (2 * k.1 + 1) t).mul_const (L k x u)
    have hLV_diff (k : Fin ℓ) : MDiffAt (fun y ↦ L k y (lorentzGrad g V y)) x :=
      (contMDiff_evalLorentzGrad h.smoothV (h.smoothL k) x).mdifferentiableAt (by simp)
    have hterm_diff (k : Fin ℓ) := (mdifferentiableAt_const (c :=
      t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ))).mul (hLV_diff k)
    have hsum_diff : MDiffAt (fun y ↦ ∑ k : Fin ℓ,
        (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) * L k y (lorentzGrad g V y)) x := by
      rw [show (fun y ↦ ∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          L k y (lorentzGrad g V y)) = ∑ k : Fin ℓ, fun y ↦
          (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) * L k y (lorentzGrad g V y) by
        funext y; simp]
      exact MDifferentiableAt.sum fun k _ ↦ hterm_diff k
    have hm_sum : mvfderiv I (fun y ↦ ∑ k : Fin ℓ,
        (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) * L k y (lorentzGrad g V y)) x u =
        ∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          mvfderiv I (fun y ↦ L k y (lorentzGrad g V y)) x u := by
      rw [TauCeti.mvfderiv_fun_sum
          (f := fun k y ↦ (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
            L k y (lorentzGrad g V y)) (fun k _ ↦ hterm_diff k), _root_.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mvfderiv_fun_const_mul_apply _ (hLV_diff k) u
    rw [hs₁.timeDeriv_apply t x u, mvfderiv_fun_add_apply _ G hsum_diff
      ((h.smoothG x).mdifferentiableAt (by simp)) u, hm_sum, h.cond_G x u, htd]
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · have hterm (k : Fin ℓ) : (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          mvfderiv I (fun y ↦ L k y (lorentzGrad g V y)) x u =
          (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
            (-2 * g.symmCovDerivOneForm (L k) x u (lorentzGrad g V x) - 2 * (V x - E₀) * Y k x u) -
          (if hk : k.1 + 1 < ℓ then
            (2 * ((k.1 : ℝ) + 1) + 1) * t ^ (2 * (k.1 + 1)) * L ⟨k.1 + 1, hk⟩ x u else 0) := by
        by_cases hk : k.1 + 1 < ℓ
        · rw [h.cond_rec k hk x u]; simp only [hk, ↓reduceDIte]
          have hpos : (2 * (k.1 + 1) : ℝ) ≠ 0 := by positivity
          field_simp; ring
        · have hkl : k = ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
          simp only [hk, ↓reduceDIte, sub_zero]; rw [hkl, h.cond_top hℓ x u]
      have hsplit : ∑ k : Fin ℓ, (if hk : k.1 + 1 < ℓ then (2 * ((k.1 : ℝ) + 1) + 1) *
            t ^ (2 * (k.1 + 1)) * L ⟨k.1 + 1, hk⟩ x u else 0) + L ⟨0, hℓ⟩ x u =
          ∑ k : Fin ℓ, (2 * (k.1 : ℝ) + 1) * t ^ (2 * k.1) * L k x u := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
        let f : ℕ → ℝ := fun n ↦ if hn : n < ℓ then
          (2 * (n : ℝ) + 1) * t ^ (2 * n) * L ⟨n, hn⟩ x u else 0
        have hl : ∑ k : Fin ℓ, (if hk : k.1 + 1 < ℓ then (2 * ((k.1 : ℝ) + 1) + 1) *
            t ^ (2 * (k.1 + 1)) * L ⟨k.1 + 1, hk⟩ x u else 0) =
            ∑ i ∈ Finset.range ℓ, f (i + 1) := by
          rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k.1 + 1 < ℓ <;> simp [f, hk, Nat.cast_add, mul_add]
        have hr : ∑ k : Fin ℓ, (2 * (k.1 : ℝ) + 1) * t ^ (2 * k.1) * L k x u =
            ∑ i ∈ Finset.range ℓ, f i := by
          rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by simp [f, k.2]
        have hshift : ∑ i ∈ Finset.range ℓ, f (i + 1) + f 0 = ∑ i ∈ Finset.range ℓ, f i + f ℓ := by
          rw [hm, Finset.sum_range_succ, Finset.sum_range_succ']; ring
        have hfl : f ℓ = 0 := by simp [f]
        have hf0 : f 0 = L ⟨0, hℓ⟩ x u := by simp [f, hℓ]
        rw [hl, hr]; linarith
      simp_rw [hterm, Finset.sum_sub_distrib]; simp only [hℓ, ↓reduceDIte]
      have hlhs_lin : (∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          (-2 * g.symmCovDerivOneForm (L k) x u (lorentzGrad g V x) - 2 * (V x - E₀) * Y k x u)) =
          -2 * (∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
            g.symmCovDerivOneForm (L k) x u (lorentzGrad g V x)) - 2 * (V x - E₀) *
            (∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) * Y k x u) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      rw [hlhs_lin]; linarith
  · rw [((HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow_div_two_succ k.1 t).mul_const _).fun_add
      (hasDerivAt_const t (G x))).deriv]; simp

/-- **Theorem 1, Integral 1 conservation (`eq.cons19.1`)**: `qfiTypeOne` is a QFI of `(g, V, E₀)`.
-/
theorem IsTypeOneQFICondition.isConstrainedQFI {V : M → ℝ} {E₀ : ℝ} {ℓ : ℕ}
    {C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {Y : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ}
    (h : IsTypeOneQFICondition g V E₀ ℓ C₀ X₀ L Y G) :
    IsConstrainedQFI g V E₀ (qfiTypeOne g V ℓ C₀ L G) := by
  have heq : qfiTypeOne g V ℓ C₀ L G = evalQuadraticForm (I := I)
      (fun t x ↦ C₀ x - ∑ k : Fin ℓ,
        (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) • g.symmCovDerivOneForm (L k) x)
      (fun t x ↦ ∑ k : Fin ℓ, t ^ (2 * k.1 + 1) • L k x)
      (fun t x ↦ (∑ k : Fin ℓ,
        (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) * L k x (lorentzGrad g V x)) + G x) := by
    funext t x v; simp only [qfiTypeOne_apply, evalQuadraticForm_apply, _root_.sub_apply,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul]; ring
  rw [heq]; exact h.toIsDirectQFISolution.isConstrainedQFI

/-- **Theorem 1, Integral 2 (`eq.cons20.1`–`eq.cons20.3`)**: every family satisfying
`IsTypeTwoQFICondition` yields a direct-method PDE solution `IsDirectQFISolution`. -/
theorem IsTypeTwoQFICondition.toIsDirectQFISolution {V : M → ℝ} {E₀ : ℝ} {ℓ : ℕ}
    {L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsTypeTwoQFICondition g V E₀ ℓ L Y) :
    IsDirectQFISolution g V E₀
      (fun t x ↦ -∑ k : Fin (ℓ + 1),
        (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) • g.symmCovDerivOneForm (L k) x)
      (fun t x ↦ ∑ k : Fin (ℓ + 1), t ^ (2 * k.1) • L k x)
      (fun t x ↦ ∑ k : Fin (ℓ + 1),
        (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * L k x (lorentzGrad g V x))
      0
      (fun t x ↦ -∑ k : Fin (ℓ + 1), (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) • Y k x) := by
  have hs₂ : IsSmoothTimeDepBilin (I := I) (fun t x ↦ -∑ k : Fin (ℓ + 1),
      (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) • g.symmCovDerivOneForm (L k) x) :=
    (IsSmoothTimeDepBilin.finset_sum Finset.univ fun k _ ↦ IsSmoothTimeDepBilin.smul_time
      ((contDiff_id.pow _).div_const _) (g.contMDiff_symmCovDerivOneForm (h.smoothL k))).neg
  have hs₁ : IsSmoothTimeDepOneForm (I := I) (fun t x ↦ ∑ k : Fin (ℓ + 1), t ^ (2 * k.1) • L k x) :=
    IsSmoothTimeDepOneForm.finset_sum Finset.univ fun k _ ↦
      IsSmoothTimeDepOneForm.smul_time (contDiff_id.pow _) (h.smoothL k)
  refine {
    smooth₂ := hs₂, smooth₁ := hs₁
    smooth₀ := IsSmoothTimeDepScalar.finset_sum Finset.univ fun k _ ↦
      IsSmoothTimeDepScalar.smul_time ((contDiff_id.pow _).div_const _)
        (contMDiff_evalLorentzGrad h.smoothV (h.smoothL k))
    smoothψ := IsSmoothTimeDepScalar.zero
    smoothX := (IsSmoothTimeDepOneForm.finset_sum Finset.univ fun k _ ↦
      IsSmoothTimeDepOneForm.smul_time ((contDiff_id.pow _).div_const _)
        (h.ckt_L k).contMDiff_associated).neg
    symm₂ := fun t x u v ↦ by
      simp only [_root_.neg_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [g.symmCovDerivOneForm_comm]
    eq_ckt := fun t ↦ (g.isConformalKillingTensor2With_finset_sum Finset.univ fun k _ ↦
      (h.ckt_L k).const_smul (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ))).neg
    eq_symm_deriv := fun t x u v ↦ ?_, eq_grad_scalar := fun t x u ↦ ?_,
    eq_time_scalar := fun t x ↦ ?_ }
  · have hsum_d : HasDerivAt (fun τ : ℝ ↦ -∑ k : Fin (ℓ + 1),
        (τ ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * g.symmCovDerivOneForm (L k) x u v)
        (-∑ k : Fin (ℓ + 1), t ^ (2 * k.1) * g.symmCovDerivOneForm (L k) x u v) t :=
      (HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_pow_div_odd k.1 t).mul_const (g.symmCovDerivOneForm (L k) x u v)).fun_neg
    have heq_f : (fun τ ↦ (-∑ k : Fin (ℓ + 1),
        (τ ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) • g.symmCovDerivOneForm (L k) x) u v) =
        fun τ ↦ -∑ k : Fin (ℓ + 1),
          (τ ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * g.symmCovDerivOneForm (L k) x u v :=
      funext fun τ ↦ by simp
    rw [hs₂.timeDeriv_apply t x u v, heq_f, hsum_d.deriv, symmCovDerivOneForm_finset_sum (g := g)
      Finset.univ (fun k ↦ t ^ (2 * k.1)) (fun k _ ↦ h.smoothL k) x]; simp
  · let dterm : Fin (ℓ + 1) → ℝ := fun k ↦
      if hk : 0 < k.1 then (2 * (k.1 : ℝ)) * t ^ (2 * k.1 - 1) * L k x u else 0
    have htd : deriv (fun τ ↦ (∑ k : Fin (ℓ + 1), τ ^ (2 * k.1) • L k x) u) t =
        ∑ k : Fin (ℓ + 1), dterm k := by
      rw [show (fun τ : ℝ ↦ (∑ k : Fin (ℓ + 1), τ ^ (2 * k.1) • L k x) u) =
        fun τ ↦ ∑ k : Fin (ℓ + 1), τ ^ (2 * k.1) * L k x u from funext fun τ ↦ by simp]
      refine (HasDerivAt.fun_sum fun k _ ↦ ?_).deriv
      by_cases hk : 0 < k.1
      · simp only [dterm, hk, ↓reduceDIte]
        simpa [Nat.cast_mul] using (hasDerivAt_pow (2 * k.1) t).mul_const (L k x u)
      · have hk0 : k.1 = 0 := Nat.eq_zero_of_not_pos hk
        simp only [dterm, hk0, lt_self_iff_false, ↓reduceDIte, mul_zero, pow_zero, one_mul]
        exact hasDerivAt_const t (L k x u)
    have hLV_diff (k : Fin (ℓ + 1)) : MDiffAt (fun y ↦ L k y (lorentzGrad g V y)) x :=
      (contMDiff_evalLorentzGrad h.smoothV (h.smoothL k) x).mdifferentiableAt (by simp)
    have hterm_diff (k : Fin (ℓ + 1)) := (mdifferentiableAt_const (c :=
      t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ))).mul (hLV_diff k)
    have hm_sum : mvfderiv I (fun y ↦ ∑ k : Fin (ℓ + 1),
        (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * L k y (lorentzGrad g V y)) x u =
        ∑ k : Fin (ℓ + 1), (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) *
          mvfderiv I (fun y ↦ L k y (lorentzGrad g V y)) x u := by
      rw [TauCeti.mvfderiv_fun_sum
          (f := fun k y ↦ (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) *
            L k y (lorentzGrad g V y)) (fun k _ ↦ hterm_diff k), _root_.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mvfderiv_fun_const_mul_apply _ (hLV_diff k) u
    have hterm (k : Fin (ℓ + 1)) : (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) *
        mvfderiv I (fun y ↦ L k y (lorentzGrad g V y)) x u =
        (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) *
          (-2 * g.symmCovDerivOneForm (L k) x u (lorentzGrad g V x) - 2 * (V x - E₀) * Y k x u) -
        (if hk : k.1 < ℓ then 2 * ((k.1 : ℝ) + 1) * t ^ (2 * k.1 + 1) *
          L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ x u else 0) := by
      by_cases hk : k.1 < ℓ
      · rw [h.cond_rec k hk x u]; simp only [hk, ↓reduceDIte]
        have hpos : (2 * (k.1 : ℝ) + 1) ≠ 0 := by positivity
        field_simp; ring
      · have hkl : k = Fin.last ℓ := Fin.ext (by simp [Fin.last]; omega)
        simp only [hk, ↓reduceDIte, sub_zero]; rw [hkl, h.cond_top x u]
    have hsplit : ∑ k : Fin (ℓ + 1), (if hk : k.1 < ℓ then 2 * ((k.1 : ℝ) + 1) *
        t ^ (2 * k.1 + 1) * L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ x u else 0) =
        ∑ k : Fin (ℓ + 1), dterm k := by
      let f : ℕ → ℝ := fun n ↦ if hn : 0 < n ∧ n < ℓ + 1 then
        (2 * (n : ℝ)) * t ^ (2 * n - 1) * L ⟨n, hn.2⟩ x u else 0
      have hl : ∑ k : Fin (ℓ + 1), (if hk : k.1 < ℓ then 2 * ((k.1 : ℝ) + 1) *
          t ^ (2 * k.1 + 1) * L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ x u else 0) =
          ∑ i ∈ Finset.range (ℓ + 1), f (i + 1) := by
        rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k.1 < ℓ
        · have hk' : 0 < k.1 + 1 ∧ k.1 + 1 < ℓ + 1 := ⟨Nat.succ_pos _, Nat.succ_lt_succ hk⟩
          have hexp : 2 * (k.1 + 1) - 1 = 2 * k.1 + 1 := by omega
          simp [f, hk, hk', hexp, Nat.cast_add]
        · simp [f, hk]
      have hr : ∑ k : Fin (ℓ + 1), dterm k = ∑ i ∈ Finset.range (ℓ + 1), f i := by
        rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : 0 < k.1
        · simp only [dterm, f, hk, k.2, and_self, ↓reduceDIte, Fin.eta]
        · have hk0 : k.1 = 0 := Nat.eq_zero_of_not_pos hk
          simp [dterm, f, hk0]
      rw [hl, hr, Finset.sum_range_succ, Finset.sum_range_succ']; simp [f]
    rw [hs₁.timeDeriv_apply t x u, hm_sum, htd]; simp_rw [hterm, Finset.sum_sub_distrib, hsplit]
    have hlhs_lin : (∑ k : Fin (ℓ + 1), (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) *
        (-2 * g.symmCovDerivOneForm (L k) x u (lorentzGrad g V x) - 2 * (V x - E₀) * Y k x u)) =
        2 * (-∑ k : Fin (ℓ + 1), (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) *
          g.symmCovDerivOneForm (L k) x u (lorentzGrad g V x)) + 2 * (V x - E₀) *
          (-∑ k : Fin (ℓ + 1), (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * Y k x u) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_add_neg, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [_root_.neg_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]; rw [hlhs_lin]
  · have hd : HasDerivAt (fun τ ↦ ∑ k : Fin (ℓ + 1),
        (τ ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * L k x (lorentzGrad g V x))
        (∑ k : Fin (ℓ + 1), t ^ (2 * k.1) * L k x (lorentzGrad g V x)) t :=
      HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow_div_odd k.1 t).mul_const _
    rw [hd.deriv]; simp

/-- **Theorem 1, Integral 2 conservation (`eq.cons20.1`)**: `qfiTypeTwo` is a QFI of `(g, V, E₀)`.
-/
theorem IsTypeTwoQFICondition.isConstrainedQFI {V : M → ℝ} {E₀ : ℝ} {ℓ : ℕ}
    {L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsTypeTwoQFICondition g V E₀ ℓ L Y) :
    IsConstrainedQFI g V E₀ (qfiTypeTwo g V ℓ L) := by
  have heq : qfiTypeTwo g V ℓ L = evalQuadraticForm (I := I)
      (fun t x ↦ -∑ k : Fin (ℓ + 1),
        (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) • g.symmCovDerivOneForm (L k) x)
      (fun t x ↦ ∑ k : Fin (ℓ + 1), t ^ (2 * k.1) • L k x)
      (fun t x ↦ ∑ k : Fin (ℓ + 1),
        (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * L k x (lorentzGrad g V x)) := by
    funext t x v
    simp only [qfiTypeTwo_apply, evalQuadraticForm_apply, _root_.neg_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]; exact h.toIsDirectQFISolution.isConstrainedQFI

/-- **Theorem 1, Integral 3 (`eq.cons21.1`–`eq.cons21.2`)**: every family satisfying
`IsExponentialQFICondition` yields a direct-method PDE solution `IsDirectQFISolution`. -/
theorem IsExponentialQFICondition.toIsDirectQFISolution {V : M → ℝ} {E₀ lam : ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ} {Y : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsExponentialQFICondition g V E₀ lam L Y) :
    IsDirectQFISolution g V E₀
      (fun t x ↦ (-Real.exp (lam * t)) • g.symmCovDerivOneForm L x)
      (fun t x ↦ (lam * Real.exp (lam * t)) • L x)
      (fun t x ↦ Real.exp (lam * t) * L x (lorentzGrad g V x))
      0
      (fun t x ↦ (-Real.exp (lam * t)) • Y x) := by
  have hs₂ : IsSmoothTimeDepBilin (I := I)
      (fun t x ↦ (-Real.exp (lam * t)) • g.symmCovDerivOneForm L x) :=
    IsSmoothTimeDepBilin.smul_time ((contDiff_const.mul contDiff_id).exp.neg)
      (g.contMDiff_symmCovDerivOneForm h.smoothL)
  have hs₁ : IsSmoothTimeDepOneForm (I := I) (fun t x ↦ (lam * Real.exp (lam * t)) • L x) :=
    IsSmoothTimeDepOneForm.smul_time (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)
      h.smoothL
  refine {
    smooth₂ := hs₂, smooth₁ := hs₁, smoothψ := IsSmoothTimeDepScalar.zero,
    smooth₀ := IsSmoothTimeDepScalar.smul_time (contDiff_const.mul contDiff_id).exp
      (contMDiff_evalLorentzGrad h.smoothV h.smoothL),
    smoothX := IsSmoothTimeDepOneForm.smul_time ((contDiff_const.mul contDiff_id).exp.neg)
      h.ckt_L.contMDiff_associated,
    symm₂ := fun _ _ _ _ ↦ by simp [g.symmCovDerivOneForm_comm],
    eq_ckt := fun t ↦ h.ckt_L.const_smul (-Real.exp (lam * t)),
    eq_symm_deriv := fun t x u v ↦ ?_, eq_grad_scalar := fun t x u ↦ ?_,
    eq_time_scalar := fun t x ↦ ?_ }
  · have hd : HasDerivAt (fun τ ↦ -Real.exp (lam * τ) * g.symmCovDerivOneForm L x u v)
        (-(Real.exp (lam * t) * (lam * 1)) * g.symmCovDerivOneForm L x u v) t := by
      simpa using (((hasDerivAt_id' t).const_mul lam).exp.neg).mul_const
        (g.symmCovDerivOneForm L x u v)
    have heq : (fun τ ↦ ((-Real.exp (lam * τ)) • g.symmCovDerivOneForm L x) u v) =
        fun τ ↦ -Real.exp (lam * τ) * g.symmCovDerivOneForm L x u v := funext fun τ ↦ by simp
    rw [hs₂.timeDeriv_apply t x u v, heq, hd.deriv,
      show (fun y ↦ (lam * Real.exp (lam * t)) • L y) = (lam * Real.exp (lam * t)) • L from rfl,
      g.symmCovDerivOneForm_const_smul]
    simp only [Pi.zero_apply, _root_.smul_apply, smul_eq_mul, zero_mul, zero_sub]; ring
  · have hd := (((hasDerivAt_id' t).const_mul lam).exp.const_mul lam).mul_const (L x u)
    have heq : (fun τ ↦ ((lam * Real.exp (lam * τ)) • L x) u) =
        fun τ ↦ (lam * Real.exp (lam * τ)) * L x u := funext fun τ ↦ by simp
    have hLV :=
      (contMDiff_evalLorentzGrad (g := g) h.smoothV h.smoothL x).mdifferentiableAt (by simp)
    rw [hs₁.timeDeriv_apply t x u, heq, hd.deriv,
      mvfderiv_fun_const_mul_apply (Real.exp (lam * t)) hLV u, h.cond_exp x u]
    simp only [_root_.smul_apply, smul_eq_mul]; ring
  · have hd := ((hasDerivAt_id' t).const_mul lam).exp.mul_const (L x (lorentzGrad g V x))
    rw [hd.deriv]; simp only [_root_.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      add_zero, mul_one]; ring

/-- **Theorem 1, Integral 3 conservation (`eq.cons21.1`)**: `qfiExponential` is a QFI of
`(g, V, E₀)`. -/
theorem IsExponentialQFICondition.isConstrainedQFI {V : M → ℝ} {E₀ lam : ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ} {Y : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsExponentialQFICondition g V E₀ lam L Y) :
    IsConstrainedQFI g V E₀ (qfiExponential g V lam L) := by
  have heq : qfiExponential g V lam L = evalQuadraticForm (I := I)
      (fun t x ↦ (-Real.exp (lam * t)) • g.symmCovDerivOneForm L x)
      (fun t x ↦ (lam * Real.exp (lam * t)) • L x)
      (fun t x ↦ Real.exp (lam * t) * L x (lorentzGrad g V x)) := by
    funext t x v; simp [evalQuadraticForm_apply]; ring
  rw [heq]; exact h.toIsDirectQFISolution.isConstrainedQFI

/-- **Arbitrary-energy Killing-tensor specialization (`main.tex:254`)** for Integral 1: when
`X₀ = 0` and all `Y_k = 0`, `IsTypeOneQFICondition` holds for every energy `E₀' : ℝ`. -/
theorem IsTypeOneQFICondition.forall_energy {V : M → ℝ} {E₀ : ℝ} {ℓ : ℕ}
    {C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ}
    (h : IsTypeOneQFICondition g V E₀ ℓ C₀ 0 L 0 G) (E₀' : ℝ) :
    IsTypeOneQFICondition g V E₀' ℓ C₀ 0 L 0 G :=
  ⟨h.smoothV, h.smoothL, h.smoothG, h.ckt₀, h.ckt_L,
    fun hℓ x u ↦ by simpa using h.cond_top hℓ x u,
    fun k hk x u ↦ by simpa using h.cond_rec k hk x u, fun x u ↦ by simpa using h.cond_G x u⟩

theorem IsTypeOneQFICondition.isConstrainedQFI_forall_of_kt {V : M → ℝ} {E₀ : ℝ} {ℓ : ℕ}
    {C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ}
    (h : IsTypeOneQFICondition g V E₀ ℓ C₀ 0 L 0 G) (E₀' : ℝ) :
    IsConstrainedQFI g V E₀' (qfiTypeOne g V ℓ C₀ L G) :=
  (h.forall_energy E₀').isConstrainedQFI

/-- **Arbitrary-energy Killing-tensor specialization (`main.tex:254`)** for Integral 2: when
`Y = 0`, `IsTypeTwoQFICondition` holds for every energy `E₀' : ℝ`. -/
theorem IsTypeTwoQFICondition.forall_energy {V : M → ℝ} {E₀ : ℝ} {ℓ : ℕ}
    {L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsTypeTwoQFICondition g V E₀ ℓ L 0) (E₀' : ℝ) :
    IsTypeTwoQFICondition g V E₀' ℓ L 0 :=
  ⟨h.smoothV, h.smoothL, h.ckt_L, fun x u ↦ by simpa using h.cond_top x u,
    fun k hk x u ↦ by simpa using h.cond_rec k hk x u⟩

theorem IsTypeTwoQFICondition.isConstrainedQFI_forall_of_kt {V : M → ℝ} {E₀ : ℝ} {ℓ : ℕ}
    {L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsTypeTwoQFICondition g V E₀ ℓ L 0) (E₀' : ℝ) :
    IsConstrainedQFI g V E₀' (qfiTypeTwo g V ℓ L) :=
  (h.forall_energy E₀').isConstrainedQFI

/-- **Arbitrary-energy Killing-tensor specialization (`main.tex:254`)** for Integral 3: when
`Y = 0`, `IsExponentialQFICondition` holds for every energy `E₀' : ℝ`. -/
theorem IsExponentialQFICondition.forall_energy {V : M → ℝ} {E₀ lam : ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsExponentialQFICondition g V E₀ lam L 0) (E₀' : ℝ) :
    IsExponentialQFICondition g V E₀' lam L 0 :=
  ⟨h.lam_ne, h.smoothV, h.smoothL, h.ckt_L, fun x u ↦ by simpa using h.cond_exp x u⟩

theorem IsExponentialQFICondition.isConstrainedQFI_forall_of_kt {V : M → ℝ} {E₀ lam : ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsExponentialQFICondition g V E₀ lam L 0) (E₀' : ℝ) :
    IsConstrainedQFI g V E₀' (qfiExponential g V lam L) :=
  (h.forall_energy E₀').isConstrainedQFI

end TheoremOneSufficiency

/-! ### 4. Subsection 2.1 (`sec.autonomous.FIs`) — Autonomous LFIs / QFIs (`eq.cons22.1`–`22.2`) -/

section AutonomousFIs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- At `ℓ = 0`, `qfiTypeOne` reduces to the autonomous QFI `J₁ = C_{ab} v^a v^b + G(q)`. -/
@[grind =] theorem qfiTypeOne_zero (V : M → ℝ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin 0 → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    qfiTypeOne g V 0 C₀ L G t x v = C₀ x v v + G x := by simp [qfiTypeOne_apply]

/-- **Autonomous QFI `J₁` (`eq.cons22.1`)**: `C_{ab} v^a v^b + G(q)` is a constrained QFI whenever
`C` is a CKT with associated 1-form `X` and `G_{,a} = 2 C_{ab} V^{,b} + 2(V - E₀) X_a`. -/
theorem isConstrainedQFI_autonomous_quad {V : M → ℝ} {E₀ : ℝ}
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X : (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ}
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hG : ContMDiff I 𝓘(ℝ) ∞ G)
    (hckt : g.IsConformalKillingTensor2With X C)
    (hcond : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I G x u = 2 * C x u (lorentzGrad g V x) + 2 * (V x - E₀) * X x u) :
    IsConstrainedQFI g V E₀ (fun _ x v ↦ C x v v + G x) := by
  have hcond₁ : IsTypeOneQFICondition g V E₀ 0 C X Fin.elim0 Fin.elim0 G :=
    { smoothV := hV, smoothL := fun k ↦ k.elim0, smoothG := hG, ckt₀ := hckt,
      ckt_L := fun k ↦ k.elim0, cond_top := fun hℓ ↦ absurd hℓ (Nat.not_lt_zero 0),
      cond_rec := fun k ↦ k.elim0, cond_G := fun x u ↦ by simpa using hcond x u }
  have heq : (fun _ : ℝ ↦ fun x v ↦ C x v v + G x) = qfiTypeOne g V 0 C Fin.elim0 G := by
    funext t x v; simp
  rw [heq]; exact hcond₁.isConstrainedQFI

/-- Specialization `G = 0, E₀ = 0` of `J₁` (Terzis et al. 2016, eq. (4.7); `main.tex:287`). -/
theorem isConstrainedQFI_autonomous_quad_zero {V : M → ℝ}
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hckt : g.IsConformalKillingTensor2With X C)
    (hcond : ∀ (x : M) (u : TangentSpace I x), C x u (lorentzGrad g V x) + V x * X x u = 0) :
    IsConstrainedQFI g V 0 (fun _ x v ↦ C x v v) := by
  have hJ := isConstrainedQFI_autonomous_quad g (E₀ := 0) hV (contMDiff_const (c := (0 : ℝ))) hckt
    fun x u ↦ by rw [mvfderiv_const, _root_.zero_apply]; linarith [hcond x u]
  simpa using hJ

section LinearAutonomous
variable {V ψ : M → ℝ} {E₀ : ℝ} {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}

/-- **Linear integral `L_a v^a + c t`** derived from `qfiTypeTwo` at `ℓ = 0` (`main.tex:273-285`):
if `L` is a CKV 1-form with conformal factor `ψ` satisfying `L_a V^{,a} + 2(V - E₀) ψ = c`, then
`IsTypeTwoQFICondition` holds at `ℓ = 0` and `L_a v^a + c t` is a constrained QFI. -/
theorem isTypeTwoQFICondition_zero_of_ckv {c : ℝ}
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x)))
    (hckv : ∀ x : M, g.symmCovDerivOneForm L x = ψ x • g x)
    (hconst : ∀ x : M, L x (lorentzGrad g V x) + 2 * (V x - E₀) * ψ x = c) :
    IsTypeTwoQFICondition g V E₀ 0 (fun _ ↦ L) (fun _ x ↦ mvfderiv I ψ x) where
  smoothV := hV; smoothL _ := hL
  ckt_L _ := by
    have hsm := g.isConformalKillingTensor2With_smul_metric hψ
    have heq : (fun x ↦ ψ x • g x) = g.symmCovDerivOneForm L := funext fun x ↦ (hckv x).symm
    rw [heq] at hsm; exact hsm.congr fun _ ↦ rfl
  cond_top x u := by
    have hfun : (fun y : M ↦ L y (lorentzGrad g V y)) = fun y ↦ c - 2 * (V y - E₀) * ψ y :=
      funext fun y ↦ by linarith [hconst y]
    have hVsub : MDiffAt (fun y ↦ V y - E₀) x :=
      ((hV x).mdifferentiableAt (by simp)).sub (mdifferentiableAt_const (c := E₀))
    have hV' : MDiffAt (fun y ↦ 2 * (V y - E₀)) x :=
      (mdifferentiableAt_const (c := (2 : ℝ))).mul hVsub
    have hψ' : MDiffAt ψ x := (hψ x).mdifferentiableAt (by simp)
    have hsy : g.symmCovDerivOneForm L x u (lorentzGrad g V x) = ψ x * mvfderiv I V x u := by
      simp only [hckv x, _root_.smul_apply, smul_eq_mul, g.apply_comm x u, apply_lorentzGrad_apply]
    rw [hfun, mvfderiv_fun_const_sub_apply c (fun y ↦ 2 * (V y - E₀) * ψ y) (hV'.mul hψ') u,
      mvfderiv_fun_mul_apply (fun y ↦ 2 * (V y - E₀)) ψ hV' hψ' u,
      mvfderiv_fun_const_mul_apply 2 hVsub u,
      mvfderiv_fun_sub_const_apply E₀ ((hV x).mdifferentiableAt (by simp)) u, hsy]
    ring
  cond_rec k hk := absurd hk (Nat.not_lt_zero k.1)

/-- On any constrained trajectory, `qfiTypeTwo` at `ℓ = 0` for a CKV `L` satisfying
`L_a V^{,a} + 2(V - E₀) ψ = c` equals `L_a v^a + c t` (`main.tex:283`). -/
theorem qfiTypeTwo_zero_eq_linear_add_mul_t {c : ℝ}
    (hckv : ∀ x : M, g.symmCovDerivOneForm L x = ψ x • g x)
    (hconst : ∀ x : M, L x (lorentzGrad g V x) + 2 * (V x - E₀) * ψ x = c)
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsConstrainedTrajectoryOn g V E₀ γ s) {t : ℝ} (ht : t ∈ s) :
    qfiTypeTwo g V 0 (fun _ ↦ L) t (γ t) (curveVelocityWithin I γ s t) =
      L (γ t) (curveVelocityWithin I γ s t) + c * t := by
  have hcon : g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) =
      -2 * (V (γ t) - E₀) := by
    have h0 := hγ.energyConstraintResidual_eq_zero ht
    rw [energyConstraintResidual_apply] at h0; linarith
  rw [qfiTypeTwo_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, mul_zero, zero_add, pow_zero, pow_one, Nat.cast_zero, div_one, one_mul,
    hckv (γ t), _root_.smul_apply, smul_eq_mul, hcon]
  linear_combination t * hconst (γ t)

/-- **Linear integral `I_{(0)2} = L_a v^a + c t`** (`main.tex:283`): if `L` is a CKV 1-form with
conformal factor `ψ` and `L_a V^{,a} + 2(V - E₀) ψ = c`, then `L_a v^a + c t` is a constrained
QFI of `(g, V, E₀)`. -/
theorem isConstrainedQFI_linear_plus_const_mul_t {c : ℝ}
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x)))
    (hckv : ∀ x : M, g.symmCovDerivOneForm L x = ψ x • g x)
    (hconst : ∀ x : M, L x (lorentzGrad g V x) + 2 * (V x - E₀) * ψ x = c) :
    IsConstrainedQFI g V E₀ (fun t x v ↦ L x v + c * t) := by
  have hqfi := (isTypeTwoQFICondition_zero_of_ckv g hV hψ hL hckv hconst).isConstrainedQFI
  rw [isConstrainedQFI_iff] at hqfi ⊢
  intro γ s hconn hγ t₁ t₂ ht₁ ht₂
  rw [← qfiTypeTwo_zero_eq_linear_add_mul_t g hckv hconst hγ ht₁,
    ← qfiTypeTwo_zero_eq_linear_add_mul_t g hckv hconst hγ ht₂]
  exact hqfi hconn hγ ht₁ ht₂

/-- **Autonomous LFI `J₂` (`eq.cons22.2`)**: when `L` is a CKV 1-form with conformal factor `ψ`
and `L_a V^{,a} = -2(V - E₀) ψ`, `J₂ = L_a v^a` is a constrained QFI of `(g, V, E₀)`. -/
theorem isConstrainedQFI_autonomous_linear
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x)))
    (hckv : ∀ x : M, g.symmCovDerivOneForm L x = ψ x • g x)
    (hconst : ∀ x : M, L x (lorentzGrad g V x) = -2 * (V x - E₀) * ψ x) :
    IsConstrainedQFI g V E₀ (fun _ x v ↦ L x v) := by
  have h := isConstrainedQFI_linear_plus_const_mul_t (c := 0) g hV hψ hL hckv
    (fun x ↦ by linarith [hconst x])
  simpa using h

end LinearAutonomous

end AutonomousFIs

end Papers.arxiv_2209_04700
