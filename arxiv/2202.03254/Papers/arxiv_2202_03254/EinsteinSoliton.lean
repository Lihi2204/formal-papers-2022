module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishnendu De, Young Jin Suh, and Uday Chand De,
"Characterizations of Perfect fluid spacetimes obeying $f(\mathcal{R})$-gravity equipped with
different gradient solitons", arXiv:2202.03254 (v1), https://arxiv.org/abs/2202.03254 (DOI:
10.1142/S0219887823501748). Original paper copyright (c) 2022 the author(s), licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Papers.arxiv_2202_03254.GradientSolitons

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Gradient Einstein Solitons in $f(\mathcal{R})$-Gravity (Section 6 & Remark 5.1)

Formalization of Section 6 and Remark 5.1 of Krishnendu De, Young Jin Suh, and Uday Chand De,
*Characterizations of Perfect fluid spacetimes obeying $f(\mathcal{R})$-gravity equipped with
different gradient solitons* (`arXiv:2202.03254v1`), covering:

1. **Section 6 (Gradient Einstein solitons)**: operator and curvature equations, contracted
   identity, once-contracted second Bianchi + Raychaudhuri vorticity rigidity, and the full proof
   of **Theorem 6.1** (`gradientEinsteinSoliton_darkMatter_or_hasVanishingVorticity`) establishing
   `IsDarkMatterEra p σ ∨ HasVanishingVorticity g ρ` on any constant-scalar-curvature
   four-dimensional perfect fluid spacetime in $f(\mathcal{R})$-gravity ($f'(R_0) \neq 0$) with
   $d\alpha_2(\rho) = 0$ and $d\psi(\rho) = 0$.
2. **Remark 5.1 (`β₁ = 0` specialization)**:
   `gradientEtaRicciSoliton_darkMatter_or_hasVanishingVorticity_of_beta1_eq_zero`.
3. **Standalone kinematic remark on `HasVanishingVorticity`**: `minkowskiRotatingVelocity` on
   four-dimensional Minkowski space satisfies $\mathrm{div}_\nabla(\rho_{\mathrm{rot}}) = 0$ yet
   `¬ HasVanishingVorticity minkowskiMetric4 minkowskiRotatingVelocity` (illustrating why the proof
   of Theorem 6.1 uses the full once-contracted second Bianchi identity and Raychaudhuri equation
   rather than $\mathrm{div}\,\rho = 0$ alone; on Minkowski space $p + \sigma = 0$ holds instead).

## Main declarations

- `Papers.arxiv_2202_03254.leviCivitaConnection_lorentzGrad_perfectFluid_einstein`,
  `Papers.arxiv_2202_03254.curvatureTensor_lorentzGrad_perfectFluid_einstein`,
  `Papers.arxiv_2202_03254.ricciTensor_lorentzGrad_of_perfectFluid_isGradientEinsteinSoliton`,
  `Papers.arxiv_2202_03254.gradientEinsteinSoliton_contracted_eq`,
  `Papers.arxiv_2202_03254.gradientEinsteinSoliton_darkMatter_or_hasVanishingVorticity`,
  `gradientEtaRicciSoliton_darkMatter_or_hasVanishingVorticity_of_beta1_eq_zero`.
- `Papers.arxiv_2202_03254.minkowskiRotatingVelocity`,
  `Papers.arxiv_2202_03254.divVec_minkowskiRotatingVelocity_eq_zero`,
  `Papers.arxiv_2202_03254.not_hasVanishingVorticity_minkowskiRotatingVelocity`.

## Source correspondence

- `arXiv:2202.03254v1` (`gradient_soliton_in_F_R_-gravity.tex`):
  - Section 6, Eqs. (6.1), (6.3), (6.8), and
    Theorem 6.1 (, lines 486–489):
    `leviCivitaConnection_lorentzGrad_perfectFluid_einstein`,
    `curvatureTensor_lorentzGrad_perfectFluid_einstein`,
    `gradientEinsteinSoliton_contracted_eq`,
    `gradientEinsteinSoliton_darkMatter_or_hasVanishingVorticity`.
  - Section 5, Remark 5.1 (lines 416–418):
    `gradientEtaRicciSoliton_darkMatter_or_hasVanishingVorticity_of_beta1_eq_zero`.

## Formalization notes

- **Theorem 6.1 and Case II vorticity rigidity**: While vanishing velocity divergence
  $\mathrm{div}\,\rho = 0$ alone does not force vanishing vorticity on a general Lorentzian manifold
  (`not_hasVanishingVorticity_minkowskiRotatingVelocity`), when $p + \sigma$ is not identically zero
  the gradient Einstein soliton equations, spatial contracted Bianchi identity, once-contracted
  second Bianchi identity along $\mathrm{grad}_g \psi$, and Raychaudhuri identity force
  $\nabla_\rho \rho = 0$, $\mathrm{div}\,\rho = 0$, and $\mathrm{tr}(A^\top A) = \mathrm{tr}(A^2)$
  for $A = \nabla \rho$, so positive-definiteness of $g|_{\rho^\perp}$ yields
  `HasVanishingVorticity g ρ`, proving Theorem 6.1 as stated.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2202_03254

/-! ### 1. Section 6: Gradient Einstein Solitons and Proof of Theorem 6.1 -/

section GradientEinsteinSection6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ρ : Π x : M, TangentSpace I x} {p σ ψ : M → ℝ}
  {f : ℝ → ℝ} {κ R₀ β₂ : ℝ}

/-- **Operator form of the gradient Einstein soliton equation (Eq. (6.1))**:
`∇_u(grad_g ψ)(x) = -Q_x(u) - (β₂ - R(x) / 2) • u`. -/
theorem leviCivitaConnection_lorentzGrad_perfectFluid_einstein
    (hsol : g.IsGradientEinsteinSoliton ψ β₂) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (lorentzGrad g ψ) x u =
      -g.ricciOpCLM x u - (β₂ - g.scalarCurvature g.leviCivitaConnection x / 2) • u :=
  g.leviCivitaConnection_lorentzGrad_of_isGradientEinsteinSoliton hsol x u

/-- **Curvature tensor identity for gradient Einstein solitons with constant scalar curvature
(Eq. (6.3))**: `R(u, v)(grad_g ψ) = -((∇_u Q)(v) - (∇_v Q)(u))`. -/
theorem curvatureTensor_lorentzGrad_perfectFluid_einstein
    (hsol : g.IsGradientEinsteinSoliton ψ β₂)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (lorentzGrad g ψ x) =
      -(g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x u v -
          g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v u) :=
  g.curvatureTensor_lorentzGrad_of_isGradientEinsteinSoliton hsol hR x u v

/-- **Direct contracted gradient Einstein soliton identity along `ρ`**: on a
constant-scalar-curvature perfect fluid spacetime in `f(R)`-gravity admitting a gradient Einstein
soliton, `(α₂(x) - α₁(x)) dψ_x(ρ_x) = 0`. -/
theorem ricciTensor_lorentzGrad_of_perfectFluid_isGradientEinsteinSoliton
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEinsteinSoliton ψ β₂) (x : M) :
    (frAlpha2 f κ R₀ p x - frAlpha1 f κ R₀ p σ x) * mvfderiv I ψ x (ρ x) = 0 := by
  have h1 := ricciTensor_velocity_lorentzGrad_perfectFluid hfR hR hf' hpf.unit_timelike ψ x
  have h2 := g.ricciTensor_lorentzGrad_eq_zero_of_isGradientEinsteinSoliton hsol hR x (ρ x)
  linarith

/-- **Contracted gradient Einstein soliton identity (Eq. (6.8))**:
`(α₂(x) - α₁(x)) dψ_x(ρ_x) = 3 dα₂_x(ρ_x) + α₁(x) div_∇(ρ)(x)`. -/
theorem gradientEinsteinSoliton_contracted_eq
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEinsteinSoliton ψ β₂) (x : M) :
    (frAlpha2 f κ R₀ p x - frAlpha1 f κ R₀ p σ x) * mvfderiv I ψ x (ρ x) =
      3 * mvfderiv I (frAlpha2 f κ R₀ p) x (ρ x) +
        frAlpha1 f κ R₀ p σ x * divVec g.leviCivitaConnection ρ x := by
  have h1 := ricciTensor_lorentzGrad_of_perfectFluid_isGradientEinsteinSoliton
    hpf hfR hR hf' hsol x
  have hb := three_mul_mvfderiv_frAlpha2_add_frAlpha1_mul_divVec_eq_zero hpf hfR hR hf' x
  linarith

private lemma isGradientEtaRicciSoliton_zero_of_isGradientEinsteinSoliton
    (ρ : Π x : M, TangentSpace I x)
    (hsol : g.IsGradientEinsteinSoliton ψ β₂)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀) :
    g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) 0 (β₂ - R₀ / 2) := by
  rw [g.isGradientEtaRicciSoliton_iff]
  refine ⟨hsol.contMDiff, fun x u v ↦ ?_⟩
  have hs := hsol.soliton_eq x u v
  rw [hR x] at hs
  linarith

private lemma frAlpha2_eq_neg_beta2_and_frAlpha1_eq_zero_of_frAlpha2_ne_zero
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEinsteinSoliton ψ β₂)
    (hψ : ∀ y : M, mvfderiv I ψ y (ρ y) = 0)
    {x : M} (hα₂_ne : frAlpha2 f κ R₀ p x ≠ 0) :
    frAlpha2 f κ R₀ p x = -(β₂ - R₀ / 2) ∧ frAlpha1 f κ R₀ p σ x = 0 := by
  let U : Set M := {z : M | frAlpha2 f κ R₀ p z ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (hpf.contMDiff_frAlpha2 f κ R₀).continuous continuous_const
  have hW0 : ∀ z ∈ U, lorentzGrad g ψ z = 0 := fun z hz ↦ by
    refine (g.nondegenerate z).1 _ fun v ↦ ?_
    change g z (lorentzGrad g ψ z) v = 0
    rw [apply_lorentzGrad_apply]
    have hric1 := ricciTensor_perfectFluid_frGravity hfR hR hf' z v (lorentzGrad g ψ z)
    rw [perfectFluidForm_apply g ρ z (lorentzGrad g ψ z), apply_lorentzGrad_apply, hψ z,
      mul_zero, zero_add, g.apply_comm z v (lorentzGrad g ψ z), apply_lorentzGrad_apply] at hric1
    have hric2 := g.ricciTensor_lorentzGrad_eq_zero_of_isGradientEinsteinSoliton hsol hR z v
    have hprod : frAlpha2 f κ R₀ p z * mvfderiv I ψ z v = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left hz
  have hhess0 := hessian_eq_zero_of_lorentzGrad_eq_zero_on_open hsol.contMDiff hU hW0 hα₂_ne
  have hlin : ∀ u v : TangentSpace I x,
      (frAlpha2 f κ R₀ p x + (β₂ - R₀ / 2)) * g x u v +
        frAlpha1 f κ R₀ p σ x * perfectFluidForm g ρ x u * perfectFluidForm g ρ x v = 0 :=
    fun u v ↦ by
      have hs := hsol.soliton_eq x u v
      rw [hR x] at hs
      have hr := ricciTensor_perfectFluid_frGravity hfR hR hf' x u v
      have hh : g.hessian ψ x u v = 0 := by
        rw [hhess0, LinearMap.zero_apply, LinearMap.zero_apply]
      linarith
  obtain ⟨ha, hb⟩ := hpf.eq_zero_of_metric_add_form_eq_zero hlin
  exact ⟨by linarith, hb⟩

omit [T2Space M] in
private lemma symmetric_on_spatial_of_sum_sq_eq_trace_sq
    (hpf : IsPerfectFluidSpacetime g ρ p σ) (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA_ρ : A (ρ x) = 0)
    (hA_ortho : ∀ w : TangentSpace I x, g x (ρ x) (A w) = 0)
    (hsum_eq : ∃ (ι : Type*) (_ : Fintype ι) (_ : DecidableEq ι)
      (b : Module.Basis ι ℝ (TangentSpace I x)),
      ∑ i, g x (A (b i)) (A ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)) =
        LinearMap.trace ℝ (TangentSpace I x) (A ^ 2))
    {u v : TangentSpace I x} (hu : g x u (ρ x) = 0) (hv : g x v (ρ x) = 0) :
    g x (A u) v = g x (A v) u := by
  have : Nonempty M := ⟨x⟩
  let K : Submodule ℝ (TangentSpace I x) :=
    { carrier := {w | g x (ρ x) w = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change g x (ρ x) (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero _
      smul_mem' := fun r {a} ha ↦ by
        change g x (ρ x) (r • a) = 0
        rw [map_smul, smul_eq_mul, ha, mul_zero] }
  have hρ_neg : g x (ρ x) (ρ x) < 0 := by
    rw [hpf.unit_timelike x]
    norm_num
  let instCore : InnerProductSpace.Core ℝ K :=
    { inner := fun a b ↦ g x a.1 b.1
      conj_inner_symm := fun a b ↦ by
        simp only [RCLike.conj_to_real]
        exact g.apply_comm x b.1 a.1
      re_inner_nonneg := fun a ↦
        hpf.isLorentzianMetric.nonneg_of_ortho_timelike hρ_neg a.2
      definite := fun a ha ↦ Subtype.ext (by
        by_contra hne
        exact (hpf.isLorentzianMetric.pos_of_ortho_timelike hρ_neg a.2 hne).ne' ha)
      add_left := fun a b c ↦ by simp only [Submodule.coe_add, map_add, add_apply]
      smul_left := fun r a b ↦ by
        simp only [Submodule.coe_smul_of_tower, map_smul, smul_apply, smul_eq_mul,
          RCLike.conj_to_real] }
  let _ : NormedAddCommGroup K := instCore.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ K := InnerProductSpace.ofCore instCore.toCore
  have hdimK : Module.finrank ℝ K = 3 := by
    let φ : TangentSpace I x →ₗ[ℝ] ℝ := (g x (ρ x)).toLinearMap
    have hker : φ.ker = K := rfl
    have hsurj : Function.Surjective φ := fun r ↦
      ⟨(-r) • ρ x, by simp [φ, hpf.unit_timelike x]⟩
    have hrt := LinearMap.finrank_range_add_finrank_ker φ
    have htop : Module.finrank ℝ (TangentSpace I x) = 4 :=
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans hpf.finrank_eq_four
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hker, htop] at hrt
    omega
  let ek : OrthonormalBasis (Fin 3) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hdimK)
  have hek_ortho : ∀ i j : Fin 3, g x (ek i).1 (ek j).1 = if i = j then 1 else 0 := fun i j ↦
    orthonormal_iff_ite.1 ek.orthonormal i j
  let vec : Option (Fin 3) → TangentSpace I x := fun α ↦ Option.elim α (ρ x) (fun i ↦ (ek i).1)
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc α
    have hpair : ∀ β : Option (Fin 3), g x (vec β) (∑ γ, c γ • vec γ) = 0 := fun β ↦ by
      rw [hc, map_zero]
    cases α with
    | none =>
      have h0 := hpair none
      rw [map_sum, Fintype.sum_option] at h0
      have hperp : ∀ j : Fin 3, g x (ρ x) (ek j).1 = 0 := fun j ↦ (ek j).2
      simp only [vec, Option.elim_none, Option.elim_some, map_smul, smul_eq_mul,
        hpf.unit_timelike x, hperp, mul_zero, Finset.sum_const_zero, add_zero] at h0
      linarith
    | some i =>
      have hi := hpair (some i)
      rw [map_sum, Fintype.sum_option] at hi
      have hperp0 : g x (ek i).1 (ρ x) = 0 := (g.apply_comm x (ek i).1 (ρ x)).trans (ek i).2
      simp only [vec, Option.elim_none, Option.elim_some, map_smul, smul_eq_mul,
        hperp0, mul_zero, zero_add, hek_ortho, mul_ite, mul_one, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hi
      exact hi
  let bK : Module.Basis (Option (Fin 3)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by
      rw [Fintype.card_option, Fintype.card_fin,
        (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hpf.finrank_eq_four])
  have hbK_apply : ∀ α : Option (Fin 3), bK α = vec α := fun α ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) α
  let dK := (g x).toBilinForm.dualBasis (g.nondegenerate x) bK
  have hdK_apply : ∀ α : Option (Fin 3),
      dK α = Option.elim α (-ρ x) (fun i ↦ (ek i).1) := fun α ↦ by
    refine sub_eq_zero.mp ((g.nondegenerate x).1 (dK α - Option.elim α (-ρ x) (fun i ↦ (ek i).1))
      fun w ↦ ?_)
    change g x (dK α - Option.elim α (-ρ x) (fun i ↦ (ek i).1)) w = 0
    rw [← bK.sum_repr w, map_sum]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_eq_zero]
    right
    rw [map_sub, sub_apply, g.apply_comm x (dK α) (bK β)]
    have hdual : g x (bK β) (dK α) = if β = α then 1 else 0 := by
      simpa using (g x).toBilinForm.apply_dualBasis_right (g.nondegenerate x) (g.symm x) bK β α
    rw [hdual, hbK_apply]
    cases α with
    | none =>
      cases β with
      | none =>
        simp [vec, hpf.unit_timelike x]
      | some j =>
        have hperp : g x (ρ x) (ek j).1 = 0 := (ek j).2
        simp [vec, hperp]
    | some i =>
      cases β with
      | none =>
        have hperp : g x (ek i).1 (ρ x) = 0 := (g.apply_comm x (ek i).1 (ρ x)).trans (ek i).2
        simp [vec, hperp]
      | some j =>
        dsimp only [vec, Option.elim_some]
        rw [g.apply_comm x (ek i).1 (ek j).1, hek_ortho j i]
        simp
  -- Notice `∑ i, g x (A (b i)) (A (d i))` is independent of the basis `b` (equals `tr(Aᵀ A)`)!
  let B_adj : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun w₁ w₂ ↦ g x (A w₁) (A w₂))
      (fun w₁ w₂ w₃ ↦ by simp only [map_add, add_apply])
      (fun c w₁ w₂ ↦ by simp only [map_smul, smul_apply, smul_eq_mul])
      (fun w₁ w₂ w₃ ↦ by simp only [map_add])
      (fun c w₁ w₂ ↦ by simp only [map_smul, smul_eq_mul])
  obtain ⟨ι₀, _, _, b₀, hsum₀⟩ := hsum_eq
  have hmt_b₀ : (g x).toBilinForm.metricTrace (g.nondegenerate x) B_adj =
      ∑ i, g x (A (b₀ i)) (A ((g x).toBilinForm.dualBasis (g.nondegenerate x) b₀ i)) := by
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x)
      B_adj b₀]
    rfl
  have hmt_bK : (g x).toBilinForm.metricTrace (g.nondegenerate x) B_adj =
      ∑ α, g x (A (bK α)) (A (dK α)) := by
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x)
      B_adj bK]
    rfl
  have hsum_bK : ∑ α, g x (A (bK α)) (A (dK α)) =
      LinearMap.trace ℝ (TangentSpace I x) (A ^ 2) :=
    hmt_bK.symm.trans (hmt_b₀.trans hsum₀)
  have htr_bK : LinearMap.trace ℝ (TangentSpace I x) (A ^ 2) =
      ∑ α, g x ((A ^ 2) (bK α)) (dK α) := by
    rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x) (A ^ 2),
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ bK]
    rfl
  -- Expand both sums on `ek`!
  let AK : Fin 3 → K := fun j ↦ ⟨A (ek j).1, hA_ortho (ek j).1⟩
  have hparseval : ∀ j : Fin 3,
      g x (A (ek j).1) (A (ek j).1) = ∑ k : Fin 3, (g x (A (ek j).1) (ek k).1) ^ 2 := fun j ↦ by
    have hnorm := ek.sum_sq_inner_right (AK j)
    have hin : ∀ k : Fin 3, @inner ℝ K _ (ek k) (AK j) = g x (A (ek j).1) (ek k).1 := fun k ↦
      g.apply_comm x (ek k).1 (A (ek j).1)
    have hself : ‖AK j‖ ^ 2 = g x (A (ek j).1) (A (ek j).1) :=
      @ norm_sq_eq_re_inner ℝ K _ _ _ (AK j)
    simpa only [hin, hself] using hnorm.symm
  have hA2_app : ∀ w : TangentSpace I x, (A ^ 2) w = A (A w) := fun _ ↦ rfl
  have hA2_entry : ∀ j : Fin 3,
      g x (A (A (ek j).1)) (ek j).1 =
        ∑ k : Fin 3, g x (A (ek j).1) (ek k).1 * g x (A (ek k).1) (ek j).1 := fun j ↦ by
    have hexp : AK j = ∑ k : Fin 3, @inner ℝ K _ (ek k) (AK j) • ek k :=
      (ek.sum_repr' (AK j)).symm
    have hexp_val : A (ek j).1 = ∑ k : Fin 3, g x (A (ek j).1) (ek k).1 • (ek k).1 := by
      have hcoe := congrArg Subtype.val hexp
      rw [Submodule.coe_sum] at hcoe
      refine hcoe.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [Submodule.coe_smul_of_tower]
      exact congrArg (· • (ek k).1) (g.apply_comm x (ek k).1 (A (ek j).1))
    have hinner : A (A (ek j).1) = ∑ k : Fin 3, g x (A (ek j).1) (ek k).1 • A (ek k).1 := by
      simpa only [map_sum, map_smul] using congrArg A hexp_val
    rw [hinner]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [htr_bK, Fintype.sum_option, Fintype.sum_option] at hsum_bK
  simp_rw [hA2_app] at hsum_bK
  simp only [hbK_apply, hdK_apply, vec, Option.elim_none, Option.elim_some,
    hA_ρ, map_neg, map_zero, zero_apply, neg_zero, zero_add] at hsum_bK
  have hsum1 : ∑ j : Fin 3, g x (A (ek j).1) (A (ek j).1) =
      ∑ j : Fin 3, ∑ k : Fin 3, g x (A (ek j).1) (ek k).1 * g x (A (ek j).1) (ek k).1 :=
    Finset.sum_congr rfl fun j _ ↦ by simpa only [sq] using hparseval j
  have hsum2 : ∑ j : Fin 3, g x (A (A (ek j).1)) (ek j).1 =
      ∑ j : Fin 3, ∑ k : Fin 3, g x (A (ek j).1) (ek k).1 * g x (A (ek k).1) (ek j).1 :=
    Finset.sum_congr rfl fun j _ ↦ hA2_entry j
  rw [hsum1, hsum2] at hsum_bK
  have hskew_sq : ∑ j : Fin 3, ∑ k : Fin 3,
      (g x (A (ek j).1) (ek k).1 - g x (A (ek k).1) (ek j).1) ^ 2 = 0 := by
    have hswap : ∑ j : Fin 3, ∑ k : Fin 3,
        g x (A (ek k).1) (ek j).1 * g x (A (ek k).1) (ek j).1 =
        ∑ j : Fin 3, ∑ k : Fin 3,
          g x (A (ek j).1) (ek k).1 * g x (A (ek j).1) (ek k).1 := Finset.sum_comm
    have hexpand : ∑ j : Fin 3, ∑ k : Fin 3,
        (g x (A (ek j).1) (ek k).1 - g x (A (ek k).1) (ek j).1) ^ 2 =
        (∑ j : Fin 3, ∑ k : Fin 3, g x (A (ek j).1) (ek k).1 * g x (A (ek j).1) (ek k).1) +
          (∑ j : Fin 3, ∑ k : Fin 3, g x (A (ek k).1) (ek j).1 * g x (A (ek k).1) (ek j).1) -
          2 * (∑ j : Fin 3, ∑ k : Fin 3,
            g x (A (ek j).1) (ek k).1 * g x (A (ek k).1) (ek j).1) := by
      have hterm : ∀ j k : Fin 3,
          (g x (A (ek j).1) (ek k).1 - g x (A (ek k).1) (ek j).1) ^ 2 =
            g x (A (ek j).1) (ek k).1 * g x (A (ek j).1) (ek k).1 +
              g x (A (ek k).1) (ek j).1 * g x (A (ek k).1) (ek j).1 -
              2 * (g x (A (ek j).1) (ek k).1 * g x (A (ek k).1) (ek j).1) :=
        fun j k ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexpand, hswap]
    linarith
  have hentry_symm : ∀ j k : Fin 3,
      g x (A (ek j).1) (ek k).1 = g x (A (ek k).1) (ek j).1 := fun j k ↦ by
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun l _ ↦ sq_nonneg _).mp hskew_sq j (Finset.mem_univ j)
    have hjk0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hj0 k
      (Finset.mem_univ k)
    linarith [sq_eq_zero_iff.mp hjk0]
  let uK : K := ⟨u, (g.apply_comm x (ρ x) u).trans hu⟩
  let vK : K := ⟨v, (g.apply_comm x (ρ x) v).trans hv⟩
  have hu_exp : u = ∑ j : Fin 3, @inner ℝ K _ (ek j) uK • (ek j).1 := by
    have hcoe := congrArg Subtype.val (ek.sum_repr' uK).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hcoe
  have hv_exp : v = ∑ k : Fin 3, @inner ℝ K _ (ek k) vK • (ek k).1 := by
    have hcoe := congrArg Subtype.val (ek.sum_repr' vK).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hcoe
  rw [hu_exp, hv_exp]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hentry_symm j k]
  ring

/-- **Theorem 6.1 (`arXiv:2202.03254v1`, , lines 486–489)**: on any
four-dimensional perfect fluid spacetime with constant scalar curvature `R₀` obeying `f(R)`-gravity
(`f'(R₀) ≠ 0`) that admits a gradient Einstein soliton `(ψ, β₂)` such that `α₂` and `ψ` are
invariant under `ρ` (`dα₂(ρ) = 0` and `dψ(ρ) = 0`), either the spacetime represents the dark matter
era (`IsDarkMatterEra p σ`) or the perfect fluid has vanishing vorticity
(`HasVanishingVorticity g ρ`). -/
theorem gradientEinsteinSoliton_darkMatter_or_hasVanishingVorticity
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEinsteinSoliton ψ β₂)
    (hα₂ : ∀ y : M, mvfderiv I (frAlpha2 f κ R₀ p) y (ρ y) = 0)
    (hψ : ∀ y : M, mvfderiv I ψ y (ρ y) = 0) :
    IsDarkMatterEra p σ ∨ HasVanishingVorticity g ρ := by
  by_cases hdm : IsDarkMatterEra p σ
  · exact Or.inl hdm
  · right
    rw [isDarkMatterEra_iff] at hdm
    push Not at hdm
    obtain ⟨x₀, hx₀⟩ := hdm
    have hα₁_x₀ : frAlpha1 f κ R₀ p σ x₀ ≠ 0 :=
      (frAlpha1_eq_zero_iff_p_add_sigma_eq_zero hfR.kappa_ne_zero hf' p σ x₀).not.mpr hx₀
    have hα₂_x₀ : frAlpha2 f κ R₀ p x₀ = 0 := by
      by_contra hne
      exact hα₁_x₀ (frAlpha2_eq_neg_beta2_and_frAlpha1_eq_zero_of_frAlpha2_ne_zero
        hpf hfR hR hf' hsol hψ hne).2
    have hR₀_eq : R₀ = -frAlpha1 f κ R₀ p σ x₀ := by
      have h := neg_frAlpha1_add_four_mul_frAlpha2 hpf hfR hR hf' x₀
      linarith
    have hR₀_ne : R₀ ≠ 0 := by
      rw [hR₀_eq]
      exact neg_ne_zero.mpr hα₁_x₀
    -- Obtain `dα₂ = 0` everywhere from Section 5 at `β₁ = 0`!
    have hsol_eta := isGradientEtaRicciSoliton_zero_of_isGradientEinsteinSoliton ρ hsol hR
    have hdα₂_zero : ∀ y : M, mvfderiv I (frAlpha2 f κ R₀ p) y = 0 :=
      (mvfderiv_frAlpha2_eq_zero_of_isGradientEtaRicciSoliton
        hpf hfR hR hf' hsol_eta hα₂ hψ).2
    -- Compute `β₂ - R₀ / 2 = -R₀` at `x₀`, then deduce `α₂ = 0` and `α₁ = -R₀` on all of `M`!
    have hacc_x₀ : g.leviCivitaConnection ρ x₀ (ρ x₀) = 0 := by
      refine (g.nondegenerate x₀).1 _ fun v ↦ ?_
      change g x₀ (g.leviCivitaConnection ρ x₀ (ρ x₀)) v = 0
      rw [g.apply_comm]
      have hb := mvfderiv_frAlpha2_add_frAlpha1_mul_acceleration_eq_zero
        hpf hfR hR hf' (hα₂ x₀) v
      rw [hdα₂_zero x₀, zero_apply, zero_add] at hb
      exact (mul_eq_zero.mp hb).resolve_left hα₁_x₀
    have hμ_eq : β₂ - R₀ / 2 = -R₀ := by
      have hhess := hessian_velocity_eq_neg_apply_acceleration (g := g)
        hsol.contMDiff hpf.contMDiff_velocity hψ x₀
      rw [hacc_x₀, map_zero, neg_zero] at hhess
      have hs := hsol.soliton_eq x₀ (ρ x₀) (ρ x₀)
      have hr := ricciTensor_perfectFluid_frGravity hfR hR hf' x₀ (ρ x₀) (ρ x₀)
      rw [hR x₀, hhess, hpf.unit_timelike x₀] at hs
      rw [hpf.perfectFluidForm_self x₀, hpf.unit_timelike x₀, hα₂_x₀] at hr
      linarith
    have hα₂_all : ∀ y : M, frAlpha2 f κ R₀ p y = 0 := fun y ↦ by
      by_contra hne
      obtain ⟨h1, h2⟩ := frAlpha2_eq_neg_beta2_and_frAlpha1_eq_zero_of_frAlpha2_ne_zero
        hpf hfR hR hf' hsol hψ hne
      have hRy := neg_frAlpha1_add_four_mul_frAlpha2 hpf hfR hR hf' y
      exact hR₀_ne (by linarith)
    have hα₁_all : ∀ y : M, frAlpha1 f κ R₀ p σ y = -R₀ := fun y ↦ by
      have hRy := neg_frAlpha1_add_four_mul_frAlpha2 hpf hfR hR hf' y
      rw [hα₂_all y] at hRy
      linarith
    have hdα₁_zero : ∀ (y : M) (v : TangentSpace I y),
        mvfderiv I (frAlpha1 f κ R₀ p σ) y v = 0 := fun y v ↦ by
      rw [mvfderiv_frAlpha1_eq_four_mul_mvfderiv_frAlpha2 hpf hfR hR hf' y v,
        hdα₂_zero y, zero_apply, mul_zero]
    have hdiv_all : ∀ y : M, divVec g.leviCivitaConnection ρ y = 0 := fun y ↦ by
      have hb := three_mul_mvfderiv_frAlpha2_add_frAlpha1_mul_divVec_eq_zero hpf hfR hR hf' y
      rw [hα₂ y, mul_zero, zero_add, hα₁_all y] at hb
      exact (mul_eq_zero.mp hb).resolve_left (neg_ne_zero.mpr hR₀_ne)
    have hacc_all : ∀ y : M, g.leviCivitaConnection ρ y (ρ y) = 0 := fun y ↦ by
      refine (g.nondegenerate y).1 _ fun v ↦ ?_
      change g y (g.leviCivitaConnection ρ y (ρ y)) v = 0
      rw [g.apply_comm]
      have hb := mvfderiv_frAlpha2_add_frAlpha1_mul_acceleration_eq_zero
        hpf hfR hR hf' (hα₂ y) v
      rw [hdα₂_zero y, zero_apply, zero_add, hα₁_all y] at hb
      exact (mul_eq_zero.mp hb).resolve_left (neg_ne_zero.mpr hR₀_ne)
    let cov := g.leviCivitaConnection
    let W := lorentzGrad g ψ
    have hW_smooth : CMDiff ∞ (T% W) := contMDiff_lorentzGrad g hsol.contMDiff
    have hlc := g.isLeviCivitaConnection_leviCivitaConnection
    -- Covariant derivative of `W`: `∇_u W = R₀ • (u + g(u, ρ) • ρ)`
    have hcovW : ∀ (y : M) (u : TangentSpace I y),
        cov W y u = R₀ • (u + g y u (ρ y) • ρ y) := fun y u ↦ by
      have hop := leviCivitaConnection_lorentzGrad_perfectFluid_einstein hsol y u
      have hQ := ricciOpCLM_perfectFluid_frGravity hfR hR hf' y u
      rw [hR y, hμ_eq, hQ, perfectFluidForm_apply, hα₁_all y, hα₂_all y,
        zero_smul, add_zero] at hop
      dsimp only [cov, W]
      rw [hop]
      module
    -- Curvature formula for `R(u, v) W` when `α₂ = 0` and `α₁ = -R₀`
    have hRW : ∀ (y : M) (u v : TangentSpace I y),
        cov.curvatureTensor y u v (W y) =
          R₀ • ((g y v (cov ρ y u) - g y u (cov ρ y v)) • ρ y +
            g y v (ρ y) • cov ρ y u - g y u (ρ y) • cov ρ y v) := fun y u v ↦ by
      dsimp only [cov, W]
      rw [curvatureTensor_lorentzGrad_perfectFluid_einstein hsol hR y u v,
        hom_ricciOpCLM_perfectFluid_frGravity hpf hfR hR hf' y u v,
        hom_ricciOpCLM_perfectFluid_frGravity hpf hfR hR hf' y v u,
        hdα₂_zero y, zero_apply, hdα₁_zero y u, hdα₁_zero y v,
        hα₁_all y, perfectFluidForm_apply, perfectFluidForm_apply]
      simp only [zero_apply, zero_smul, zero_mul, zero_add]
      module
    have hRW_ρ_inner : ∀ (y : M) (u : TangentSpace I y),
        g y (cov.curvatureTensor y u (ρ y) (W y)) (ρ y) = 0 := fun y u ↦ by
      rw [hRW y u (ρ y)]
      dsimp only [cov]
      rw [hacc_all y, hpf.unit_timelike y, hpf.apply_velocity_leviCivitaConnection y u]
      simp only [map_zero, zero_apply, sub_zero, zero_smul, zero_add, neg_one_smul,
        map_smul, map_neg, map_sub, smul_apply, neg_apply, sub_apply, smul_eq_mul,
        hpf.apply_leviCivitaConnection_velocity_self y u, neg_zero]
      ring
    -- Apply once-contracted Bianchi + Raychaudhuri at each `x : M`!
    rw [hasVanishingVorticity_iff_ortho hpf.unit_timelike]
    intro x u v hu hv
    refine symmetric_on_spatial_of_sum_sq_eq_trace_sq hpf x (cov ρ x).toLinearMap
      (hacc_all x) (hpf.apply_velocity_leviCivitaConnection x) ?_ hu hv
    -- Raychaudhuri identity: `tr((∇ ρ)_x²) = R₀`
    have hray := divVec_covariantDerivative_self_sub_mvfderiv_divVec
      cov hlc.torsion hpf.contMDiff_velocity x
    have hacc_fn : (fun y : M ↦ cov ρ y (ρ y)) = 0 := funext hacc_all
    have hdiv_fn : divVec cov ρ = fun _ : M ↦ (0 : ℝ) := funext hdiv_all
    have hric_ρρ : cov.ricciTensor x (ρ x) (ρ x) = -R₀ := by
      rw [ricciTensor_perfectFluid_frGravity hfR hR hf' x (ρ x) (ρ x),
        hpf.perfectFluidForm_self x, hpf.unit_timelike x, hα₁_all x, hα₂_all x]
      ring
    rw [hacc_fn, divVec_zero, hdiv_fn, mvfderiv_const, zero_apply, sub_zero, hric_ρρ] at hray
    have htr_sq : LinearMap.trace ℝ (TangentSpace I x) ((cov ρ x).toLinearMap ^ 2) = R₀ := by
      linarith
    -- Once-contracted second Bianchi identity on `b := finBasis` at `(ρ_x, W_x, ρ_x)`
    let b := Module.finBasis ℝ (TangentSpace I x)
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    refine ⟨Fin (Module.finrank ℝ (TangentSpace I x)), inferInstance, inferInstance, b, ?_⟩
    have hbianchi := hlc.isMetricCompatible.sum_apply_derivCurvatureTensor_dualBasis_eq_sub
      hlc.torsion x b (ρ x) (W x) (ρ x)
    -- Show RHS of `hbianchi` vanishes
    have hQd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (g.ricciOpCLM y)) x :=
      (g.contMDiff_ricciOpCLM x).mdifferentiableAt (by simp)
    have hBQ : ∀ y w₁ w₂,
        (cov.ricciTensor y).toContinuousBilinearMap w₁ w₂ = g y (g.ricciOpCLM y w₁) w₂ :=
      fun y w₁ w₂ ↦ by rw [LinearMap.toContinuousBilinearMap_apply, g.apply_ricciOpCLM_apply]
    have hdric1 : cov.derivRicciTensor x (ρ x) (W x) (ρ x) = 0 := by
      rw [cov.derivRicciTensor_def,
        hlc.isMetricCompatible.derivBilinearTensor_eq_apply_hom hQd hBQ,
        hom_ricciOpCLM_perfectFluid_frGravity hpf hfR hR hf' x (ρ x) (ρ x),
        hdα₂_zero x, zero_apply, hdα₁_zero x (ρ x), hacc_all x]
      simp only [zero_smul, zero_mul, add_zero, map_zero, smul_zero, zero_apply]
    have hdric2 : cov.derivRicciTensor x (ρ x) (ρ x) (W x) = 0 := by
      rw [cov.derivRicciTensor_def,
        hlc.isMetricCompatible.derivBilinearTensor_eq_apply_hom hQd hBQ,
        hom_ricciOpCLM_perfectFluid_frGravity hpf hfR hR hf' x (W x) (ρ x),
        hdα₂_zero x, zero_apply, hdα₁_zero x (W x),
        hpf.apply_velocity_leviCivitaConnection x (W x), hpf.perfectFluidForm_self x]
      simp only [zero_smul, zero_mul, zero_add, neg_one_smul, smul_neg, map_smul, map_neg,
        smul_apply, neg_apply, smul_eq_mul,
        hpf.apply_leviCivitaConnection_velocity_self x (W x), neg_zero, mul_zero]
    rw [hdric1, hdric2, sub_self] at hbianchi
    -- Evaluate each summand on the LHS of `hbianchi`
    have hterm : ∀ i,
        g x (cov.derivCurvatureTensor cov x (d i) (b i) (ρ x) (W x)) (ρ x) =
          R₀ * (2 * g x (cov ρ x (b i)) (cov ρ x (d i)) -
            g x ((cov ρ x).toLinearMap ((cov ρ x).toLinearMap (d i))) (b i) +
            g x (cov.curvatureTensor x (b i) (ρ x) (ρ x)) (d i)) := fun i ↦ by
      obtain ⟨Bi, hBi, hBi_x⟩ := exists_contMDiff_section_eq I E ∞ (b i)
      rw [← hBi_x,
        hlc.isMetricCompatible.apply_derivCurvatureTensor cov x (d i)
          hBi hpf.contMDiff_velocity hW_smooth hpf.contMDiff_velocity]
      have hfun0 : (fun y ↦ g y (cov.curvatureTensor y (Bi y) (ρ y) (W y)) (ρ y)) =
          fun _ : M ↦ (0 : ℝ) := funext fun y ↦ hRW_ρ_inner y (Bi y)
      rw [hfun0, mvfderiv_const, zero_apply, hRW_ρ_inner x (cov Bi x (d i)), hBi_x]
      have ht1 : g x (cov.curvatureTensor x (b i) (cov ρ x (d i)) (W x)) (ρ x) =
          -R₀ * (g x (cov ρ x (d i)) (cov ρ x (b i)) -
            g x (b i) (cov ρ x (cov ρ x (d i)))) := by
        rw [hRW x (b i) (cov ρ x (d i))]
        dsimp only [cov]
        rw [hpf.apply_leviCivitaConnection_velocity_self x (d i)]
        simp only [zero_smul, add_zero, map_smul, map_sub, smul_apply, sub_apply,
          smul_eq_mul, hpf.unit_timelike x,
          hpf.apply_leviCivitaConnection_velocity_self x (g.leviCivitaConnection ρ x (d i))]
        ring
      have ht2 : g x (cov.curvatureTensor x (b i) (ρ x) (cov W x (d i))) (ρ x) =
          -R₀ * g x (cov.curvatureTensor x (b i) (ρ x) (ρ x)) (d i) := by
        have hskew_ρ : g x (cov.curvatureTensor x (b i) (ρ x) (ρ x)) (ρ x) = 0 := by
          have hs := hlc.isMetricCompatible.apply_curvatureTensor_eq_neg x (b i) (ρ x) (ρ x) (ρ x)
          rw [g.apply_comm x (ρ x)] at hs
          linarith
        have hskew_d : g x (cov.curvatureTensor x (b i) (ρ x) (d i)) (ρ x) =
            -g x (cov.curvatureTensor x (b i) (ρ x) (ρ x)) (d i) := by
          have hs := hlc.isMetricCompatible.apply_curvatureTensor_eq_neg x (b i) (ρ x) (d i) (ρ x)
          rw [g.apply_comm x (d i)] at hs
          exact hs
        rw [hcovW x (d i)]
        simp only [map_smul, map_add, smul_add, add_apply, smul_apply, smul_eq_mul,
          hskew_ρ, hskew_d]
        ring
      have ht3 : g x (cov.curvatureTensor x (b i) (ρ x) (W x)) (cov ρ x (d i)) =
          -R₀ * g x (cov ρ x (b i)) (cov ρ x (d i)) := by
        rw [hRW x (b i) (ρ x)]
        dsimp only [cov]
        rw [hacc_all x, hpf.unit_timelike x, hpf.apply_velocity_leviCivitaConnection x (b i)]
        simp only [map_zero, zero_apply, mul_zero, sub_zero, zero_smul, zero_add, neg_one_smul,
          map_smul, map_neg, map_sub, neg_apply, smul_apply, sub_apply, smul_eq_mul]
        ring
      rw [ht1, ht2, ht3, g.apply_comm x (cov ρ x (d i)) (cov ρ x (b i)),
        g.apply_comm x (b i) (cov ρ x (cov ρ x (d i)))]
      change 0 - 0 -
          (-R₀ * (g x (cov ρ x (b i)) (cov ρ x (d i)) -
            g x ((cov ρ x).toLinearMap ((cov ρ x).toLinearMap (d i))) (b i))) -
          (-R₀ * g x (cov.curvatureTensor x (b i) (ρ x) (ρ x)) (d i)) -
          (-R₀ * g x (cov ρ x (b i)) (cov ρ x (d i))) = _
      ring
    change ∑ i, g x (cov.derivCurvatureTensor cov x (d i) (b i) (ρ x) (W x)) (ρ x) = 0 at hbianchi
    simp_rw [hterm, ← Finset.mul_sum] at hbianchi
    have hsum_zero := (mul_eq_zero.mp hbianchi).resolve_left hR₀_ne
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_zero
    -- Evaluate the second and third sums in `hsum_zero`
    have hsum_A2 : ∑ i, g x ((cov ρ x).toLinearMap ((cov ρ x).toLinearMap (d i))) (b i) =
        LinearMap.trace ℝ (TangentSpace I x) ((cov ρ x).toLinearMap ^ 2) := by
      rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x)
          ((cov ρ x).toLinearMap ^ 2),
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
      rfl
    have hsum_ric : ∑ i, g x (cov.curvatureTensor x (b i) (ρ x) (ρ x)) (d i) =
        cov.ricciTensor x (ρ x) (ρ x) := by
      rw [cov.ricciTensor_apply,
        ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x) _,
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
      rfl
    rw [hsum_A2, hsum_ric, htr_sq, hric_ρρ] at hsum_zero
    dsimp only [d, ContinuousLinearMap.coe_coe] at hsum_zero ⊢
    linarith [htr_sq, hsum_zero]

/-- **Dark matter era or vanishing vorticity at `β₁ = 0` (Remark 5.1)**: when `β₁ = 0` (ordinary
gradient Ricci soliton) on a constant-scalar-curvature four-dimensional perfect fluid spacetime in
`f(R)`-gravity with `dα₂(ρ) = 0` and `dψ(ρ) = 0`, either the spacetime represents the dark matter
era (`IsDarkMatterEra p σ`) or the perfect fluid has vanishing vorticity. -/
theorem gradientEtaRicciSoliton_darkMatter_or_hasVanishingVorticity_of_beta1_eq_zero
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) 0 β₂)
    (hα₂ : ∀ y : M, mvfderiv I (frAlpha2 f κ R₀ p) y (ρ y) = 0)
    (hψ : ∀ y : M, mvfderiv I ψ y (ρ y) = 0) :
    IsDarkMatterEra p σ ∨ HasVanishingVorticity g ρ := by
  have hsol_ein : g.IsGradientEinsteinSoliton ψ (β₂ + R₀ / 2) := by
    rw [g.isGradientEinsteinSoliton_iff]
    refine ⟨hsol.contMDiff, fun x u v ↦ ?_⟩
    have hs := hsol.soliton_eq x u v
    rw [hR x]
    linarith
  exact gradientEinsteinSoliton_darkMatter_or_hasVanishingVorticity
    hpf hfR hR hf' hsol_ein hα₂ hψ

end GradientEinsteinSection6

/-! ### 2. Kinematic Divergence-Free Rotating Velocity Remark on Minkowski Space -/

section KinematicRotatingVelocity

/-- Globally smooth unit timelike **rotating velocity vector field**
`ρ_rot(x) = √(1 + x₁² + x₂²) e₀ + x₂ e₁ - x₁ e₂` on four-dimensional Minkowski space. -/
def minkowskiRotatingVelocity (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2) • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
    x 2 • EuclideanSpace.basisFun (Fin 4) ℝ 1 - x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 2

theorem minkowskiRotatingVelocity_def (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiRotatingVelocity x =
      Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2) • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
        x 2 • EuclideanSpace.basisFun (Fin 4) ℝ 1 -
        x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 2 := rfl

/-- `minkowskiRotatingVelocity` is globally `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contMDiff_minkowskiRotatingVelocity : CMDiff ∞ (T% minkowskiRotatingVelocity) := by
  rw [contMDiff_vectorSpace_iff_contDiff (n := ∞)]
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  have hrad : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 + x 1 ^ 2 + x 2 ^ 2) :=
    (contDiff_const.add (p1.contDiff.pow 2)).add (p2.contDiff.pow 2)
  have hsqrt : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2)) :=
    hrad.sqrt fun x ↦ (by positivity : (0 : ℝ) < 1 + x 1 ^ 2 + x 2 ^ 2).ne'
  exact ((hsqrt.smul contDiff_const).add (p2.contDiff.smul contDiff_const)).sub
    (p1.contDiff.smul contDiff_const)

/-- `minkowskiRotatingVelocity` is everywhere unit timelike (`g_M(ρ_rot, ρ_rot) = -1`). -/
theorem minkowskiMetric4_minkowskiRotatingVelocity_self (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiMetric4 x (minkowskiRotatingVelocity x) (minkowskiRotatingVelocity x) = -1 := by
  let w : EuclideanSpace ℝ (Fin 4) :=
    NormedSpace.fromTangentSpace x (minkowskiRotatingVelocity x)
  have hw : w = Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2) • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
      x 2 • EuclideanSpace.basisFun (Fin 4) ℝ 1 -
      x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 2 := rfl
  have hnonneg : (0 : ℝ) ≤ 1 + x 1 ^ 2 + x 2 ^ 2 := by positivity
  rw [minkowskiMetric4_apply]
  change minkowskiBilin4CLM w w = -1
  rw [minkowskiBilin4CLM_apply]
  have hw0 : w 0 = Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2) := by simp [hw]
  have hw1 : w 1 = x 2 := by simp [hw]
  have hw2 : w 2 = -x 1 := by simp [hw]
  have hw3 : w 3 = 0 := by simp [hw]
  rw [hw0, hw1, hw2, hw3, Real.mul_self_sqrt hnonneg]
  ring

/-- Four-dimensional Minkowski space equipped with `minkowskiRotatingVelocity`, `p = -1`, and
`σ = 1` is a smooth perfect fluid spacetime. -/
theorem isPerfectFluidSpacetime_minkowskiMetric4_rotating :
    IsPerfectFluidSpacetime minkowskiMetric4 minkowskiRotatingVelocity (fun _ ↦ -1) (fun _ ↦ 1) :=
  ⟨isLorentzianMetric_minkowskiMetric4, contMDiff_minkowskiRotatingVelocity,
    minkowskiMetric4_minkowskiRotatingVelocity_self, contMDiff_const, contMDiff_const⟩

private def minkowskiRotatingVec (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2) • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
    x 2 • EuclideanSpace.basisFun (Fin 4) ℝ 1 - x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 2

private def minkowskiRotatingDerivCLM (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  ((1 / (2 * Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2))) •
      ((0 + (2 • p1 x ^ (2 - 1)) • p1) + (2 • p2 x ^ (2 - 1)) • p2)).smulRight (b 0) +
    p2.smulRight (b 1) - p1.smulRight (b 2)

private lemma hasFDerivAt_minkowskiRotatingVec (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt minkowskiRotatingVec (minkowskiRotatingDerivCLM x) x := by
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hrad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ 1 + y 1 ^ 2 + y 2 ^ 2)
      ((0 + (2 • p1 x ^ (2 - 1)) • p1) + (2 • p2 x ^ (2 - 1)) • p2) x :=
    ((hasFDerivAt_const (1 : ℝ) x).add (p1.hasFDerivAt.pow 2)).add (p2.hasFDerivAt.pow 2)
  have hsqrt := hrad.sqrt (by positivity : (0 : ℝ) < 1 + x 1 ^ 2 + x 2 ^ 2).ne'
  exact ((hsqrt.smul_const (b 0)).add (p2.hasFDerivAt.smul_const (b 1))).sub
    (p1.hasFDerivAt.smul_const (b 2))

private lemma leviCivitaConnection_minkowskiRotatingVelocity_apply
    (x : EuclideanSpace ℝ (Fin 4)) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    NormedSpace.fromTangentSpace x
        (minkowskiMetric4.leviCivitaConnection minkowskiRotatingVelocity x u) =
      minkowskiRotatingDerivCLM x (NormedSpace.fromTangentSpace x u) := by
  have hdiff : DifferentiableAt ℝ minkowskiRotatingVec x :=
    (hasFDerivAt_minkowskiRotatingVec x).differentiableAt
  have hmdiff : MDiffAt (T% minkowskiRotatingVelocity) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hdiff
  rw [minkowskiMetric4_def, leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hmdiff u]
  have hf := leviCivitaConnection_eq_fderiv_model_space (x := x) hdiff
    (NormedSpace.fromTangentSpace x u)
  change NormedSpace.fromTangentSpace x
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) minkowskiRotatingVelocity x u) = _
  rw [(hasFDerivAt_minkowskiRotatingVec x).fderiv] at hf
  exact hf

/-- Despite rotating spatially, `minkowskiRotatingVelocity` is everywhere divergence-free on
four-dimensional Minkowski space (`div_∇(ρ_rot) = 0`). -/
@[simp, grind =]
theorem divVec_minkowskiRotatingVelocity_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    divVec minkowskiMetric4.leviCivitaConnection minkowskiRotatingVelocity x = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let bt : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
    b.map (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
  rw [divVec_def, LinearMap.trace_eq_matrix_trace ℝ bt]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hbt_i : NormedSpace.fromTangentSpace x (bt i) = b i := by simp [bt]
  have hrepr : (bt.repr
      (minkowskiMetric4.leviCivitaConnection minkowskiRotatingVelocity x (bt i))) i =
      (b.repr (NormedSpace.fromTangentSpace x
        (minkowskiMetric4.leviCivitaConnection minkowskiRotatingVelocity x (bt i)))) i := rfl
  rw [hrepr, leviCivitaConnection_minkowskiRotatingVelocity_apply, hbt_i]
  fin_cases i
  · simp [minkowskiRotatingDerivCLM, b, EuclideanSpace.proj, PiLp.proj_apply]
  · simp [minkowskiRotatingDerivCLM, b, EuclideanSpace.proj, PiLp.proj_apply]
  · simp [minkowskiRotatingDerivCLM, b, EuclideanSpace.proj, PiLp.proj_apply]
  · simp [minkowskiRotatingDerivCLM, b, EuclideanSpace.proj, PiLp.proj_apply]

/-- At the origin `0`, the vorticity 2-form of `minkowskiRotatingVelocity` evaluates on `(e₁, e₂)`
to `-1`. -/
theorem vorticityForm_minkowskiRotatingVelocity_zero_e1_e2 :
    let x0 : EuclideanSpace ℝ (Fin 4) := 0
    let e1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x0 := EuclideanSpace.basisFun (Fin 4) ℝ 1
    let e2 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x0 := EuclideanSpace.basisFun (Fin 4) ℝ 2
    vorticityForm minkowskiMetric4 minkowskiRotatingVelocity x0 e1 e2 = -1 := by
  intro x0 e1 e2
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hρ0 : NormedSpace.fromTangentSpace x0 (minkowskiRotatingVelocity x0) = b 0 := by
    change minkowskiRotatingVec 0 = b 0
    simp [minkowskiRotatingVec, b]
  have he1 : NormedSpace.fromTangentSpace x0 e1 = b 1 := rfl
  have he2 : NormedSpace.fromTangentSpace x0 e2 = b 2 := rfl
  have hortho1 : minkowskiMetric4 x0 e1 (minkowskiRotatingVelocity x0) = 0 := by
    rw [minkowskiMetric4_apply, he1, hρ0, minkowskiBilin4CLM_apply]
    simp [b]
  have hortho2 : minkowskiMetric4 x0 e2 (minkowskiRotatingVelocity x0) = 0 := by
    rw [minkowskiMetric4_apply, he2, hρ0, minkowskiBilin4CLM_apply]
    simp [b]
  have hcov1 : NormedSpace.fromTangentSpace x0
      (minkowskiMetric4.leviCivitaConnection minkowskiRotatingVelocity x0 e1) = -b 2 := by
    rw [leviCivitaConnection_minkowskiRotatingVelocity_apply, he1]
    ext i
    fin_cases i
    · simp [minkowskiRotatingDerivCLM, x0, b, EuclideanSpace.proj, PiLp.proj_apply]
    · simp [minkowskiRotatingDerivCLM, x0, b, EuclideanSpace.proj, PiLp.proj_apply]
    · simp [minkowskiRotatingDerivCLM, x0, b, EuclideanSpace.proj, PiLp.proj_apply]
    · simp [minkowskiRotatingDerivCLM, x0, b, EuclideanSpace.proj, PiLp.proj_apply]
  have hcov2 : NormedSpace.fromTangentSpace x0
      (minkowskiMetric4.leviCivitaConnection minkowskiRotatingVelocity x0 e2) = b 1 := by
    rw [leviCivitaConnection_minkowskiRotatingVelocity_apply, he2]
    ext i
    fin_cases i
    · simp [minkowskiRotatingDerivCLM, x0, b, EuclideanSpace.proj, PiLp.proj_apply]
    · simp [minkowskiRotatingDerivCLM, x0, b, EuclideanSpace.proj, PiLp.proj_apply]
    · simp [minkowskiRotatingDerivCLM, x0, b, EuclideanSpace.proj, PiLp.proj_apply]
    · simp [minkowskiRotatingDerivCLM, x0, b, EuclideanSpace.proj, PiLp.proj_apply]
  rw [vorticityForm_apply_of_ortho hortho1 hortho2, minkowskiMetric4_apply, minkowskiMetric4_apply,
    hcov1, hcov2, he1, he2, minkowskiBilin4CLM_apply, minkowskiBilin4CLM_apply]
  simp [b]
  norm_num

/-- **Kinematic standalone remark (`div_∇ ρ = 0` does not alone imply vanishing vorticity)**:
`minkowskiRotatingVelocity` is divergence-free everywhere yet does not have vanishing vorticity on
four-dimensional Minkowski space (where `p + σ = 0`, so the first disjunct of Theorems 5.1 and 6.1
holds instead). -/
theorem not_hasVanishingVorticity_minkowskiRotatingVelocity :
    ¬ HasVanishingVorticity minkowskiMetric4 minkowskiRotatingVelocity := by
  intro hvan
  let x0 : EuclideanSpace ℝ (Fin 4) := 0
  let e1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x0 := EuclideanSpace.basisFun (Fin 4) ℝ 1
  let e2 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x0 := EuclideanSpace.basisFun (Fin 4) ℝ 2
  have h0 : vorticityForm minkowskiMetric4 minkowskiRotatingVelocity x0 e1 e2 = 0 :=
    DFunLike.congr_fun (DFunLike.congr_fun (hvan x0) e1) e2
  rw [vorticityForm_minkowskiRotatingVelocity_zero_e1_e2] at h0
  norm_num at h0


end KinematicRotatingVelocity

end Papers.arxiv_2202_03254
