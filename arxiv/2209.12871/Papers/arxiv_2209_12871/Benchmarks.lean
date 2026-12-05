module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Patel, Deep Ray, Michael R. A.
   Abdelmalik, Thomas J. R. Hughes, Assad A. Oberai, "Variationally Mimetic Operator Networks",
   arXiv:2209.12871, https://arxiv.org/abs/2209.12871. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12871.GeneralizationAndStructure
public import Papers.arxiv_2209_12871.NonlinearAndComparison
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Intended-Domain Elliptic BVP Benchmark and Counterexamples

Concrete 1D elliptic Neumann boundary value problem `- (θ u')' + u = f` on `(0, 1) ⊂ ℝ¹` with
`θ(0) u'(0) = 0` and `θ(1) u'(1) = η(1)`, verifying that the hypotheses of `IsWeakEllipticSolution`,
`IsInvertibleStiffness`, `varmion_generalization_error`, `varmion_num_net_generalization_error`, and
`stiffnessInv_approx_bound` are jointly inhabited on a non-degenerate PDE with uncountable data
spaces and strictly positive discretization error, together with compiling counterexamples for the
two discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

* `benchDomain1D`, `benchDirichletSet1D`, `benchNeumannSet1D`, `benchNeumannMeasure1D`,
  `benchBasis1D`, `benchBilinearForm1D`, `benchExactSol1D`, `benchVarMiON1D`.
* `bench1D_isWeakEllipticSolution`: exact weak elliptic solution verification on `(0, 1)` for
  all `(f, θ, η) ∈ benchForcingSet1D × benchConductivitySet1D × benchFluxSet1D`.
* `bench1D_discretization_error_pos`: strict positivity `0 < numApproxError` for nonzero flux,
  showing the exact and discrete solution operators differ.
* `bench1D_joint_varmion_hypotheses`: simultaneous satisfaction of all hypotheses of
  `varmion_generalization_error`, `varmion_num_net_generalization_error`, and
  `stiffnessInv_approx_bound`.
* `erratum_branchD_quadratic_bound_false` and `erratum_stiffnessInv_exact_residual_false`:
  compiling counterexamples on genuine carriers for Eq. (4.18) (in the proof of Theorem 4.1) and
  Theorem 4.3, item 4.

## Source correspondence

* Sections 2, 2.1, 4.4, 4.6, 4.7 (Eq. (2.2), Assumption 2.1, Theorem 4.1, Theorem 4.2,
  Corollary 4.1, Theorem 4.3): `bench1D_isWeakEllipticSolution`, `bench1D_joint_varmion_hypotheses`.
* `README.md#formalization-notes`: `erratum_branchD_quadratic_bound_false`,
  `erratum_stiffnessInv_exact_residual_false`.

## Formalization notes

* Eq. (4.18) in the proof of Theorem 4.1 writes `2 L_D √k C_𝒯²` instead of `2 L_D √k C_𝒯`;
  `erratum_branchD_quadratic_bound_false` demonstrates this discrepancy on a 1D VarMiON.
* Theorem 4.3, item 4 defines `C_{Q,h}` over `u^h - u` (and writes `u^h = S ∘ P`) instead of the
  discrete-to-network residual `(S^h ∘ P - Ŝ ∘ P̂)(f, θ, η)`;
  `erratum_stiffnessInv_exact_residual_false`
  demonstrates this discrepancy on a 1D VarMiON. See `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_12871

open MeasureTheory TopologicalSpace Matrix Set
open scoped BigOperators ENNReal Topology Interval

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### 1D elliptic Neumann BVP setup on `(0, 1)` -/

/-- Unit basis point `e₁ = (1) ∈ ℝ¹`. -/
def benchUnitPoint1D : Euc 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Scalar embedding `t ↦ (t) ∈ ℝ¹`. -/
def benchEmbed1D (t : ℝ) : Euc 1 := WithLp.toLp 2 (fun _ ↦ t)

/-- Open unit interval `Ω = (0, 1) ⊂ ℝ¹`. -/
def benchDomain1D : Opens (Euc 1) where
  carrier := {x : Euc 1 | 0 < x 0 ∧ x 0 < 1}
  is_open' := (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)

/-- Pure-Neumann Dirichlet boundary `Γ_g = ∅ ⊂ ℝ¹`. -/
def benchDirichletSet1D : Set (Euc 1) := ∅

/-- Natural Neumann boundary `Γ_η = {e₁} ⊂ ℝ¹`. -/
def benchNeumannSet1D : Set (Euc 1) := {benchUnitPoint1D}

/-- Boundary measure `μ_η = δ_{e₁}` on `Γ_η`. -/
def benchNeumannMeasure1D : Measure (Euc 1) := Measure.dirac benchUnitPoint1D

/-- Constant Galerkin basis `Φ_0(x) = 1` on `ℝ¹`. -/
def benchBasis1D : Fin 1 → Euc 1 → ℝ := fun _ _ ↦ 1

/-- Active boundary index embedding `R = id : Fin 1 ↪ Fin 1`. -/
def benchActiveEmbed1D : Fin 1 ↪ Fin 1 := Function.Embedding.refl (Fin 1)

/-- Sensor node `x̂_0 = (1/2) ∈ (0, 1)`. -/
def benchSensorNode1D : Fin 1 → Euc 1 := fun _ ↦ benchEmbed1D (1 / 2)

/-- Boundary sensor node `x̂^b_0 = (1) ∈ Γ_η`. -/
def benchBdrySensorNode1D : Fin 1 → Euc 1 := fun _ ↦ benchUnitPoint1D

/-- Output quadrature node `x_0 = (1/2) ∈ (0, 1)`. -/
def benchOutNode1D : Fin 1 → Euc 1 := fun _ ↦ benchEmbed1D (1 / 2)

/-- Weak derivative along `e₁` extracted from a `TauCeti.W1p` representative on `benchDomain1D`. -/
def benchWeakDeriv1D (w : Euc 1 → ℝ) (x : Euc 1) : ℝ := by
  classical
  exact if h : ∃ U : TauCeti.W1p (mu := volume) benchDomain1D 2,
      ∀ᵐ y ∂volume.restrict (benchDomain1D : Set (Euc 1)), TauCeti.W1p.valueL U y = w y then
    (TauCeti.W1p.gradient (Classical.choose h) x) 0
  else 0

/-- Coercive elliptic bilinear form `a(θ, w, u) = ∫_{(0,1)} θ(x) (w'(x) u'(x) + w(x) u(x)) dx`. -/
def benchBilinearForm1D (θ w u : Euc 1 → ℝ) : ℝ :=
  ∫ x in (benchDomain1D : Set (Euc 1)),
    θ x * (benchWeakDeriv1D w x * benchWeakDeriv1D u x + w x * u x)

/-- Continuum forcing set `ℱ = {x ↦ c | c ∈ [-1, 1]}`. -/
def benchForcingSet1D : Set (Euc 1 → ℝ) :=
  {f | ∃ c ∈ Icc (-1 : ℝ) 1, f = fun _ ↦ c}

/-- Conductivity singleton `𝒯 = {x ↦ 1}`. -/
def benchConductivitySet1D : Set (Euc 1 → ℝ) := {fun _ ↦ (1 : ℝ)}

/-- Continuum Neumann flux set `𝒩 = {x ↦ c | c ∈ [-1, 1]}`. -/
def benchFluxSet1D : Set (Euc 1 → ℝ) :=
  {η | ∃ c ∈ Icc (-1 : ℝ) 1, η = fun _ ↦ c}

/-- Exact weak solution operator `𝒮(f, θ, η)(x) = f(e₁) + (η(e₁) / sinh 1) cosh(x_0)` for
`-u'' + u = f(e₁)` on `(0, 1)` with `u'(0) = 0` and `u'(1) = η(e₁)`. -/
def benchExactSol1D (f _θ η : Euc 1 → ℝ) (x : Euc 1) : ℝ :=
  f benchUnitPoint1D + (η benchUnitPoint1D / Real.sinh 1) * Real.cosh (x 0)

/-- Concrete trained `VarMiON 1 1 1 1` matching the Galerkin operator on `(0, 1)`. -/
def benchVarMiON1D : VarMiON 1 1 1 1 where
  branchD := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  branchA := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  branchAtilde := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  trunk := fun _ _ ↦ 1

/-! ### Measure-preserving 1D coordinate bridge and weak-solution proof -/

private def benchCLE1D : ℝ ≃L[ℝ] Euc 1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm

private def benchCoord1D : Euc 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private def benchMeasEquiv1D : Euc 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma benchCLE1D_apply (t : ℝ) : benchCLE1D t = benchEmbed1D t := by
  ext i; fin_cases i; rfl

private lemma benchCoord1D_apply (x : Euc 1) : benchCoord1D x = x 0 := rfl

private lemma benchMeasEquiv1D_apply (x : Euc 1) : benchMeasEquiv1D x = x 0 := rfl

private lemma benchMeasEquiv1D_symm_apply (t : ℝ) : benchMeasEquiv1D.symm t = benchEmbed1D t := by
  ext i; fin_cases i; rfl

private lemma benchMeasEquiv1D_mp : MeasurePreserving benchMeasEquiv1D volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma benchDomain1D_preimage :
    benchMeasEquiv1D.symm ⁻¹' (benchDomain1D : Set (Euc 1)) = Ioo (0 : ℝ) 1 := by
  ext t; constructor
  · intro ht
    change 0 < (benchMeasEquiv1D.symm t) 0 ∧ (benchMeasEquiv1D.symm t) 0 < 1 at ht
    rwa [benchMeasEquiv1D_symm_apply] at ht
  · intro ht
    change 0 < (benchMeasEquiv1D.symm t) 0 ∧ (benchMeasEquiv1D.symm t) 0 < 1
    rw [benchMeasEquiv1D_symm_apply]; exact ht

private lemma closure_benchDomain1D :
    closure (benchDomain1D : Set (Euc 1)) = {x : Euc 1 | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
  have himg : (benchDomain1D : Set (Euc 1)) = benchCLE1D '' Ioo (0 : ℝ) 1 := by
    ext x; constructor
    · intro hx; exact ⟨x 0, hx, by ext i; fin_cases i; rfl⟩
    · rintro ⟨t, ht, rfl⟩
      change 0 < (benchCLE1D t) 0 ∧ (benchCLE1D t) 0 < 1
      rw [benchCLE1D_apply]; exact ht
  have hcl : closure (benchCLE1D '' Ioo (0 : ℝ) 1) = benchCLE1D '' closure (Ioo (0 : ℝ) 1) :=
    (benchCLE1D.toHomeomorph.image_closure (Ioo (0 : ℝ) 1)).symm
  rw [himg, hcl, closure_Ioo zero_ne_one]
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    change 0 ≤ (benchCLE1D t) 0 ∧ (benchCLE1D t) 0 ≤ 1
    rw [benchCLE1D_apply]; exact ht
  · rintro ⟨hx0, hx1⟩; exact ⟨x 0, ⟨hx0, hx1⟩, by ext i; fin_cases i; rfl⟩

private lemma isBounded_benchDomain1D : Bornology.IsBounded (benchDomain1D : Set (Euc 1)) := by
  have himg : (benchDomain1D : Set (Euc 1)) = benchCLE1D '' Ioo (0 : ℝ) 1 := by
    ext x; constructor
    · intro hx; exact ⟨x 0, hx, by ext i; fin_cases i; rfl⟩
    · rintro ⟨t, ht, rfl⟩
      change 0 < (benchCLE1D t) 0 ∧ (benchCLE1D t) 0 < 1
      rw [benchCLE1D_apply]; exact ht
  rw [himg]
  exact benchCLE1D.toContinuousLinearMap.lipschitzWith.isBounded_image
    (Metric.isBounded_Ioo (0 : ℝ) 1)

private lemma setIntegral_benchDomain1D (g : Euc 1 → ℝ) :
    ∫ x in (benchDomain1D : Set (Euc 1)), g x = ∫ t in (0 : ℝ)..1, g (benchEmbed1D t) := by
  have h1 : ∫ t in Ioo (0 : ℝ) 1, g (benchMeasEquiv1D.symm t) =
      ∫ x in (benchDomain1D : Set (Euc 1)), g x := by
    rw [← benchDomain1D_preimage]
    exact benchMeasEquiv1D_mp.symm.setIntegral_preimage_emb
      benchMeasEquiv1D.symm.measurableEmbedding g _
  rw [← h1, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [benchMeasEquiv1D_symm_apply]

private lemma bdryInner_benchNeumann (v w : Euc 1 → ℝ) :
    bdryInner benchNeumannSet1D benchNeumannMeasure1D v w =
      v benchUnitPoint1D * w benchUnitPoint1D := by
  rw [bdryInner_def, benchNeumannSet1D, benchNeumannMeasure1D, Measure.restrict_singleton,
    Measure.dirac_apply_of_mem (mem_singleton _), one_smul, integral_dirac]

private lemma ae_Ioo_of_ae_benchDomain1D {P : Euc 1 → Prop}
    (hP : ∀ᵐ x ∂volume.restrict (benchDomain1D : Set (Euc 1)), P x) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), P (benchEmbed1D t) := by
  rw [ae_restrict_iff' benchDomain1D.isOpen.measurableSet] at hP
  rw [ae_restrict_iff' measurableSet_Ioo]
  have hnull :
      volume (benchMeasEquiv1D.symm ⁻¹' {x | x ∈ (benchDomain1D : Set (Euc 1)) ∧ ¬ P x}) = 0 := by
    have hcompl : {x : Euc 1 | x ∈ (benchDomain1D : Set (Euc 1)) ∧ ¬ P x} =
        {x : Euc 1 | x ∈ (benchDomain1D : Set (Euc 1)) → P x}ᶜ := by
      ext x; simp [not_imp]
    rw [hcompl, benchMeasEquiv1D_mp.symm.measure_preimage_emb
      benchMeasEquiv1D.symm.measurableEmbedding]; exact hP
  refine measure_mono_null (fun t ht ↦ ?_) hnull
  simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_imp] at ht ⊢
  refine ⟨?_, by simpa [benchMeasEquiv1D_symm_apply] using ht.2⟩
  rw [← mem_preimage, benchDomain1D_preimage]; exact ht.1

private lemma benchWeakDeriv1D_of_contDiff {u u' : Euc 1 → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hgrad : ∀ x : Euc 1, gradient u x = WithLp.toLp 2 (fun _ ↦ u' x)) :
    ∀ᵐ x ∂volume.restrict (benchDomain1D : Set (Euc 1)), benchWeakDeriv1D u x = u' x := by
  classical
  obtain ⟨U₀, hval₀, hgrad₀⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := benchDomain1D) (p := 2) isOpen_univ hu.contDiffOn
    isBounded_benchDomain1D.isCompact_closure subset_closure (Set.subset_univ _)
  have hex : ∃ U : TauCeti.W1p (mu := volume) benchDomain1D 2,
      ∀ᵐ y ∂volume.restrict (benchDomain1D : Set (Euc 1)), TauCeti.W1p.valueL U y = u y :=
    ⟨U₀, by filter_upwards [hval₀] with y hy; rwa [TauCeti.W1p.valueL_apply]⟩
  have hval_choose : (TauCeti.W1p.value (Classical.choose hex) : Euc 1 → ℝ) =ᵐ[volume.restrict
      (benchDomain1D : Set (Euc 1))] TauCeti.W1p.value U₀ := by
    filter_upwards [Classical.choose_spec hex, hval₀] with y hy1 hy2
    rw [← TauCeti.W1p.valueL_apply, hy1, hy2]
  have heq : Classical.choose hex = U₀ := TauCeti.W1p.ext_value (Lp.ext hval_choose)
  filter_upwards [hgrad₀] with x hx
  have h1 : benchWeakDeriv1D u x = (TauCeti.W1p.gradient (Classical.choose hex) x) 0 := by
    simp only [benchWeakDeriv1D, hex, ↓reduceDIte]
  rw [h1, heq, hx, hgrad, WithLp.ofLp_toLp]

private lemma benchWeakDeriv1D_basis :
    ∀ᵐ x ∂volume.restrict (benchDomain1D : Set (Euc 1)),
      benchWeakDeriv1D (benchBasis1D 0) x = 0 := by
  refine benchWeakDeriv1D_of_contDiff contDiff_const fun x ↦ ?_
  ext i; fin_cases i
  change ((InnerProductSpace.toDual ℝ (Euc 1)).symm (fderiv ℝ (fun _ : Euc 1 ↦ (1 : ℝ)) x)) 0 = 0
  simp

private lemma bench_memH1_of_contDiff {u : Euc 1 → ℝ} (hu : ContDiff ℝ 1 u) :
    MemH1ZeroDirichlet benchDomain1D benchDirichletSet1D u := by
  obtain ⟨U₀, hval₀, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := benchDomain1D) (p := 2) isOpen_univ hu.contDiffOn
    isBounded_benchDomain1D.isCompact_closure subset_closure (Set.subset_univ _)
  rw [memH1ZeroDirichlet_iff]
  refine ⟨⟨U₀, by filter_upwards [hval₀] with y hy; rwa [TauCeti.W1p.valueL_apply]⟩,
    hu.continuous.continuousOn, fun _ hx ↦ by simp [benchDirichletSet1D] at hx⟩

private lemma bench_pullback_w1p {w : Euc 1 → ℝ}
    (hw : MemH1ZeroDirichlet benchDomain1D benchDirichletSet1D w) :
    ∃ W₁ : TauCeti.W1p (mu := volume) ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), TauCeti.W1p.value W₁ t = w (benchEmbed1D t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        TauCeti.W1p.gradient W₁ t = benchWeakDeriv1D w (benchEmbed1D t)) := by
  classical
  obtain ⟨⟨U, hU⟩, _, _⟩ := (memH1ZeroDirichlet_iff ..).mp hw
  have hex : ∃ U' : TauCeti.W1p (mu := volume) benchDomain1D 2,
      ∀ᵐ y ∂volume.restrict (benchDomain1D : Set (Euc 1)), TauCeti.W1p.valueL U' y = w y := ⟨U, hU⟩
  set U₀ := Classical.choose hex
  have hU₀_val : ∀ᵐ y ∂volume.restrict (benchDomain1D : Set (Euc 1)),
      TauCeti.W1p.value U₀ y = w y := by
    filter_upwards [Classical.choose_spec hex] with y hy; rwa [TauCeti.W1p.valueL_apply] at hy
  have hval_lp : MemLp (fun t ↦ TauCeti.W1p.value U₀ (benchEmbed1D t)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h1 := (Lp.memLp (TauCeti.W1p.value U₀)).comp_measurePreserving
      (benchMeasEquiv1D_mp.symm.restrict_preimage benchDomain1D.isOpen.measurableSet)
    rw [benchDomain1D_preimage] at h1
    simpa [Function.comp_def, benchMeasEquiv1D_symm_apply] using h1
  have hgrad_lp : MemLp (fun t ↦ (TauCeti.W1p.gradient U₀ (benchEmbed1D t)) 0) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h1 := (Lp.memLp (TauCeti.W1p.gradient U₀)).comp_measurePreserving
      (benchMeasEquiv1D_mp.symm.restrict_preimage benchDomain1D.isOpen.measurableSet)
    rw [benchDomain1D_preimage] at h1
    exact benchCoord1D.comp_memLp' h1
  have hwfd₁ : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun t ↦ TauCeti.W1p.value U₀ (benchEmbed1D t))
      (fun t ↦ innerSL ℝ ((TauCeti.W1p.gradient U₀ (benchEmbed1D t)) 0)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hval_int : IntegrableOn (fun t ↦ TauCeti.W1p.value U₀ (benchEmbed1D t))
        (Ioo (0 : ℝ) 1) volume := hval_lp.integrable (by norm_num)
    have hgrad_int : IntegrableOn
        (fun t ↦ (innerSL ℝ ((TauCeti.W1p.gradient U₀ (benchEmbed1D t)) 0)) v)
        (Ioo (0 : ℝ) 1) volume :=
      (((ContinuousLinearMap.apply ℝ ℝ v).comp (innerSL ℝ)).comp_memLp' hgrad_lp).integrable
        (by norm_num)
    rw [TauCeti.hasWeakLineDerivOn_iff hval_int.locallyIntegrableOn hgrad_int.locallyIntegrableOn]
    intro φ hφ hφc hφs
    let ψ : Euc 1 → ℝ := fun x ↦ φ (benchCoord1D x)
    have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := hφ.comp benchCoord1D.contDiff
    have hψ_supp_sub : tsupport ψ ⊆ benchCLE1D '' tsupport φ := by
      intro x hx
      refine ⟨x 0, ?_, by ext i; fin_cases i; rfl⟩
      by_contra hnot
      rw [notMem_tsupport_iff_eventuallyEq] at hnot
      obtain ⟨U_nhd, hU_mem, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp hnot
      have hψ_ev : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [benchCoord1D.continuous.continuousAt.preimage_mem_nhds hU_mem] with y hy
        exact hU_eq (benchCoord1D y) hy
      exact (notMem_tsupport_iff_eventuallyEq.mpr hψ_ev) hx
    have hψc : HasCompactSupport ψ :=
      IsCompact.of_isClosed_subset (hφc.isCompact.image benchCLE1D.continuous)
        (isClosed_tsupport ψ) hψ_supp_sub
    have hψs : tsupport ψ ⊆ (benchDomain1D : Set (Euc 1)) := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := hψ_supp_sub hx
      change 0 < (benchCLE1D t) 0 ∧ (benchCLE1D t) 0 < 1
      rw [benchCLE1D_apply]; exact hφs ht
    have hibp := ((TauCeti.W1p.hasWeakFDerivOn U₀).hasWeakLineDerivOn
      (v • benchUnitPoint1D)).integral_lineDeriv_smul_eq_neg_integral_smul ⟨ψ, hψ, hψc, hψs⟩
    change ∫ x : Euc 1, lineDeriv ℝ ψ x (v • benchUnitPoint1D) • TauCeti.W1p.value U₀ x =
      -∫ x : Euc 1, ψ x • (innerSL ℝ (TauCeti.W1p.gradient U₀ x)) (v • benchUnitPoint1D) at hibp
    have hld : ∀ x : Euc 1, lineDeriv ℝ ψ x (v • benchUnitPoint1D) = lineDeriv ℝ φ (x 0) v := by
      intro x
      rw [((hψ.of_le (by simp)).differentiable one_ne_zero _).lineDeriv_eq_fderiv,
        ((hφ.of_le (by simp)).differentiable one_ne_zero _).lineDeriv_eq_fderiv]
      change fderiv ℝ (φ ∘ benchCoord1D) x (v • benchUnitPoint1D) = fderiv ℝ φ (x 0) v
      rw [fderiv_comp x ((hφ.of_le (by simp)).differentiable one_ne_zero _)
        benchCoord1D.differentiableAt, benchCoord1D.fderiv]
      simp [benchCoord1D_apply, benchUnitPoint1D]
    have h1 : ∫ x : Euc 1, lineDeriv ℝ ψ x (v • benchUnitPoint1D) • TauCeti.W1p.value U₀ x =
        ∫ t : ℝ, lineDeriv ℝ φ t v • TauCeti.W1p.value U₀ (benchEmbed1D t) := by
      have hsupp1 : ∀ x ∉ (benchDomain1D : Set (Euc 1)),
          lineDeriv ℝ ψ x (v • benchUnitPoint1D) • TauCeti.W1p.value U₀ x = 0 := by
        intro x hx
        have hnot : x ∉ tsupport ψ := fun hmem ↦ hx (hψs hmem)
        have hzero : lineDeriv ℝ ψ x (v • benchUnitPoint1D) = 0 := by
          rw [((hψ.of_le (by simp)).differentiable one_ne_zero _).lineDeriv_eq_fderiv]
          have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          rw [hev.fderiv_eq]; simp
        simp [hzero]
      have hsupp2 : ∀ t ∉ Ioo (0 : ℝ) 1,
          lineDeriv ℝ φ t v • TauCeti.W1p.value U₀ (benchEmbed1D t) = 0 := by
        intro t ht
        have hnot : t ∉ tsupport φ := fun hmem ↦ ht (hφs hmem)
        have hzero : lineDeriv ℝ φ t v = 0 := by
          rw [((hφ.of_le (by simp)).differentiable one_ne_zero _).lineDeriv_eq_fderiv]
          have hev : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          rw [hev.fderiv_eq]; simp
        simp [hzero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp1,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp2, ← benchDomain1D_preimage,
        ← benchMeasEquiv1D_mp.symm.setIntegral_preimage_emb
          benchMeasEquiv1D.symm.measurableEmbedding]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [benchMeasEquiv1D_symm_apply, hld]; rfl
    have h2 : ∫ x : Euc 1,
          ψ x • (innerSL ℝ (TauCeti.W1p.gradient U₀ x)) (v • benchUnitPoint1D) =
        ∫ t : ℝ, φ t • (innerSL ℝ ((TauCeti.W1p.gradient U₀ (benchEmbed1D t)) 0)) v := by
      have hsupp1 : ∀ x ∉ (benchDomain1D : Set (Euc 1)),
          ψ x • (innerSL ℝ (TauCeti.W1p.gradient U₀ x)) (v • benchUnitPoint1D) = 0 := by
        intro x hx
        have hnot : x ∉ tsupport ψ := fun hmem ↦ hx (hψs hmem)
        simp [image_eq_zero_of_notMem_tsupport hnot]
      have hsupp2 : ∀ t ∉ Ioo (0 : ℝ) 1,
          φ t • (innerSL ℝ ((TauCeti.W1p.gradient U₀ (benchEmbed1D t)) 0)) v = 0 := by
        intro t ht
        have hnot : t ∉ tsupport φ := fun hmem ↦ ht (hφs hmem)
        simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp1,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp2, ← benchDomain1D_preimage,
        ← benchMeasEquiv1D_mp.symm.setIntegral_preimage_emb
          benchMeasEquiv1D.symm.measurableEmbedding]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [benchMeasEquiv1D_symm_apply]
      simp [ψ, benchCoord1D_apply, benchEmbed1D, benchUnitPoint1D, smul_eq_mul, PiLp.inner_apply]
    rw [← h1, hibp, h2]
  obtain ⟨W₁, hW₁_val, hW₁_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hval_lp
      ((innerSL ℝ).comp_memLp' hgrad_lp) hwfd₁
  have hval_ae := ae_Ioo_of_ae_benchDomain1D hU₀_val
  refine ⟨W₁, ?_, ?_⟩
  · filter_upwards [hW₁_val, hval_ae] with t ht1 ht2
    rw [ht1, ht2]
  · filter_upwards [hW₁_grad] with t ht
    have hwd : benchWeakDeriv1D w (benchEmbed1D t) =
        (TauCeti.W1p.gradient U₀ (benchEmbed1D t)) 0 := by
      simp only [benchWeakDeriv1D, hex, ↓reduceDIte, U₀]
    rw [ht, hwd]
    apply (InnerProductSpace.toDual ℝ ℝ).injective
    ext; simp

private lemma benchExactSol1D_contDiff (cf cη : ℝ) :
    ContDiff ℝ 1 (fun x : Euc 1 ↦ cf + (cη / Real.sinh 1) * Real.cosh (x 0)) :=
  contDiff_const.add (contDiff_const.mul ((Real.contDiff_cosh (n := 1)).comp benchCoord1D.contDiff))

private lemma benchExactSol1D_weakDeriv (cf cη : ℝ) :
    ∀ᵐ x ∂volume.restrict (benchDomain1D : Set (Euc 1)),
      benchWeakDeriv1D (fun y : Euc 1 ↦ cf + (cη / Real.sinh 1) * Real.cosh (y 0)) x =
        (cη / Real.sinh 1) * Real.sinh (x 0) := by
  refine benchWeakDeriv1D_of_contDiff (benchExactSol1D_contDiff cf cη) fun x ↦ ?_
  ext i; fin_cases i
  have h1 := (Real.hasDerivAt_cosh (benchCoord1D x)).hasFDerivAt.comp x benchCoord1D.hasFDerivAt
  have h2 := h1.const_mul (cη / Real.sinh 1)
  have htot := (hasFDerivAt_const (𝕜 := ℝ) (x := x) cf).add h2
  have hfun : (fun y : Euc 1 ↦ cf + (cη / Real.sinh 1) * Real.cosh (y 0)) =
      (fun _ ↦ cf) + (fun y ↦ (cη / Real.sinh 1) * (Real.cosh ∘ benchCoord1D) y) := rfl
  have hdual : (InnerProductSpace.toDual ℝ (Euc 1)).symm
      (0 + (cη / Real.sinh 1) •
        (ContinuousLinearMap.toSpanSingleton ℝ (Real.sinh (benchCoord1D x))).comp benchCoord1D) =
      WithLp.toLp 2 (fun _ ↦ (cη / Real.sinh 1) * Real.sinh (x 0)) := by
    apply (InnerProductSpace.toDual ℝ (Euc 1)).injective
    ext v; simp [benchCoord1D_apply, PiLp.inner_apply]; ring
  rw [gradient, hfun, htot.fderiv, hdual, WithLp.ofLp_toLp]

/-- For every `(f, θ, η) ∈ benchForcingSet1D × benchConductivitySet1D × benchFluxSet1D`,
`benchExactSol1D f θ η` is a weak elliptic solution on `benchDomain1D = (0, 1)`. -/
theorem bench1D_isWeakEllipticSolution {f θ η : Euc 1 → ℝ}
    (hf : f ∈ benchForcingSet1D) (hθ : θ ∈ benchConductivitySet1D) (hη : η ∈ benchFluxSet1D) :
    IsWeakEllipticSolution benchDomain1D benchDirichletSet1D benchNeumannSet1D
      benchNeumannMeasure1D benchBilinearForm1D f θ η (benchExactSol1D f θ η) := by
  obtain ⟨cf, _, rfl⟩ := hf
  rw [benchConductivitySet1D, mem_singleton_iff] at hθ; subst hθ
  obtain ⟨cη, _, rfl⟩ := hη
  have hsol_eq : benchExactSol1D (fun _ ↦ cf) (fun _ ↦ 1) (fun _ ↦ cη) =
      fun x ↦ cf + (cη / Real.sinh 1) * Real.cosh (x 0) := by
    ext x; simp [benchExactSol1D]
  rw [isWeakEllipticSolution_iff, hsol_eq]
  refine ⟨bench_memH1_of_contDiff (benchExactSol1D_contDiff cf cη), fun w hw ↦ ?_⟩
  obtain ⟨W₁, hW₁_val, hW₁_grad⟩ := bench_pullback_w1p hw
  have hw_cont : ContinuousOn (fun t ↦ w (benchEmbed1D t)) (Icc (0 : ℝ) 1) := by
    have heq : (fun t ↦ w (benchEmbed1D t)) = fun t ↦ w (benchCLE1D t) :=
      funext fun t ↦ by rw [benchCLE1D_apply]
    rw [heq]
    refine ((memH1ZeroDirichlet_iff ..).mp hw).2.1.comp
      benchCLE1D.continuous.continuousOn fun t ht ↦ ?_
    rw [closure_benchDomain1D]
    change 0 ≤ (benchCLE1D t) 0 ∧ (benchCLE1D t) 0 ≤ 1
    rw [benchCLE1D_apply]; exact ht
  have hw_rep : ∀ t : Icc (0 : ℝ) 1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁ t = w (benchEmbed1D t.val) := by
    let wMap : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ w (benchEmbed1D t.val), hw_cont.domRestrict⟩
    have heq : TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁ = wMap := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one W₁ wMap).2
      filter_upwards [hW₁_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      dsimp [wMap]
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; exact ht
    intro t; exact congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) heq
  let v1D : ℝ → ℝ := fun t ↦ (cη / Real.sinh 1) * Real.sinh t
  have hv_cd : ContDiff ℝ 1 v1D := contDiff_const.mul (Real.contDiff_sinh (n := 1))
  obtain ⟨V₁, hV₁_val, hV₁_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) isOpen_univ hv_cd.contDiffOn
      isCompact_Icc Ioo_subset_Icc_self (Set.subset_univ _)
  have hv_rep : ∀ t : Icc (0 : ℝ) 1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one V₁ t = v1D t.val := by
    let vMap : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun t ↦ v1D t.val, hv_cd.continuous.continuousOn.domRestrict⟩
    have heq : TauCeti.W1p.intervalRepresentativeL zero_lt_one V₁ = vMap := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one V₁ vMap).2
      filter_upwards [hV₁_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      dsimp [vMap]
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; exact ht
    intro t; exact congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) heq
  have hv_grad_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      TauCeti.W1p.gradient V₁ t = (cη / Real.sinh 1) * Real.cosh t := by
    filter_upwards [hV₁_grad] with t ht
    rw [ht]
    have hd : HasDerivAt v1D ((cη / Real.sinh 1) * Real.cosh t) t :=
      (Real.hasDerivAt_sinh t).const_mul (cη / Real.sinh 1)
    have hdual : (InnerProductSpace.toDual ℝ ℝ).symm
        (ContinuousLinearMap.toSpanSingleton ℝ ((cη / Real.sinh 1) * Real.cosh t)) =
        (cη / Real.sinh 1) * Real.cosh t := by
      apply (InnerProductSpace.toDual ℝ ℝ).injective
      ext; simp
    rw [gradient, hd.hasFDerivAt.fderiv, hdual]
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one W₁ V₁
  have htr_v0 : (TauCeti.W1p.intervalTraceL zero_lt_one V₁).1 = 0 := by
    simp only [TauCeti.W1p.intervalTraceL_apply, hv_rep, v1D, Real.sinh_zero, mul_zero]
  have htr_v1 : (TauCeti.W1p.intervalTraceL zero_lt_one V₁).2 = cη := by
    simp only [TauCeti.W1p.intervalTraceL_apply, hv_rep, v1D]
    exact div_mul_cancel₀ cη (Real.sinh_pos_iff.2 zero_lt_one).ne'
  have htr_w1 : (TauCeti.W1p.intervalTraceL zero_lt_one W₁).2 = w benchUnitPoint1D := by
    simp only [TauCeti.W1p.intervalTraceL_apply, hw_rep]; congr 1
  have hLHS : benchBilinearForm1D (fun _ ↦ 1) w
      (fun x ↦ cf + (cη / Real.sinh 1) * Real.cosh (x 0)) =
      (∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient W₁ t *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one V₁ (projIcc 0 1 zero_le_one t)) +
      ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁
        (projIcc 0 1 zero_le_one t) *
        (cf + (cη / Real.sinh 1) * Real.cosh t) := by
    rw [benchBilinearForm1D, setIntegral_benchDomain1D, ← intervalIntegral.integral_add,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    · have hdu := ae_Ioo_of_ae_benchDomain1D (benchExactSol1D_weakDeriv cf cη)
      rw [ae_restrict_iff' measurableSet_Ioo] at hW₁_grad hdu
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hW₁_grad, hdu] with t ht1 ht2 hmem
      rw [ht1 hmem, ht2 hmem, hv_rep, hw_rep, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
      simp [benchEmbed1D, v1D]
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
        hv_cd.continuous.continuousOn
      have hv_lp : MemLp v1D 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
        MemLp.of_bound hv_cd.continuous.aestronglyMeasurable C
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hC t (Ioo_subset_Icc_self ht))
      have h1 : IntegrableOn (fun t ↦ TauCeti.W1p.gradient W₁ t * v1D t) (Ioo (0 : ℝ) 1) volume :=
        (Lp.memLp (TauCeti.W1p.gradient W₁)).integrable_mul hv_lp
      refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      rw [hv_rep, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hf_cont : ContinuousOn (fun t : ℝ ↦ cf + (cη / Real.sinh 1) * Real.cosh t)
          (Icc (0 : ℝ) 1) :=
        (continuous_const.add (continuous_const.mul Real.continuous_cosh)).continuousOn
      have hprod_cont : ContinuousOn
          (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁
            (projIcc 0 1 zero_le_one t) * (cf + (cη / Real.sinh 1) * Real.cosh t))
          (Icc (0 : ℝ) 1) :=
        ((TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁).continuous.comp
          continuous_projIcc).continuousOn.mul hf_cont
      exact hprod_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hRHS1 : ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁ (projIcc 0 1 zero_le_one t) *
        TauCeti.W1p.gradient V₁ t =
      ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁
        (projIcc 0 1 zero_le_one t) * ((cη / Real.sinh 1) * Real.cosh t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [ae_restrict_iff' measurableSet_Ioo] at hv_grad_ae
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hv_grad_ae] with t ht hmem
    rw [ht hmem]
  have hRHS2 : l2Inner (benchDomain1D : Set (Euc 1)) w (fun _ ↦ cf) =
      ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁
        (projIcc 0 1 zero_le_one t) * cf := by
    rw [l2Inner_def, setIntegral_benchDomain1D, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hw_rep, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
  have hsplit : ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁ (projIcc 0 1 zero_le_one t) *
        (cf + (cη / Real.sinh 1) * Real.cosh t) =
      (∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁
        (projIcc 0 1 zero_le_one t) * cf) +
      ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁
        (projIcc 0 1 zero_le_one t) * ((cη / Real.sinh 1) * Real.cosh t) := by
    have hw_rep_cont : Continuous
        (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁ (projIcc 0 1 zero_le_one t)) :=
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one W₁).continuous.comp continuous_projIcc
    have hv_cont : Continuous (fun t : ℝ ↦ (cη / Real.sinh 1) * Real.cosh t) :=
      continuous_const.mul Real.continuous_cosh
    rw [← intervalIntegral.integral_add]
    · congr 1; ext t; ring
    · exact (hw_rep_cont.mul continuous_const).intervalIntegrable 0 1
    · exact (hw_rep_cont.mul hv_cont).intervalIntegrable 0 1
  rw [hLHS, hRHS2, bdryInner_benchNeumann, hsplit]
  rw [htr_v0, htr_v1, htr_w1, hRHS1] at hibp
  linarith

/-! ### Explicit matrix, Galerkin, and VarMiON evaluations on the 1D benchmark -/

/-- Exact evaluation of `massMatrix benchDomain1D benchBasis1D` (`M = [1]`). -/
theorem bench1D_massMatrix_eq :
    massMatrix (benchDomain1D : Set (Euc 1)) benchBasis1D = 1 := by
  ext i j; fin_cases i; fin_cases j
  rw [massMatrix_apply, l2Inner_def, setIntegral_benchDomain1D]
  simp [benchBasis1D]

/-- Exact evaluation of `stiffnessMatrix` at `θ ≡ 1` (`K(1) = [1]`). -/
theorem bench1D_stiffnessMatrix_one :
    stiffnessMatrix benchBilinearForm1D benchBasis1D (fun _ ↦ (1 : ℝ)) = 1 := by
  ext i j; fin_cases i; fin_cases j
  rw [stiffnessMatrix_apply, benchBilinearForm1D, setIntegral_benchDomain1D,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h1 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (1 : ℝ) * (benchWeakDeriv1D (benchBasis1D 0) (benchEmbed1D t) *
        benchWeakDeriv1D (benchBasis1D 0) (benchEmbed1D t) +
        benchBasis1D 0 (benchEmbed1D t) * benchBasis1D 0 (benchEmbed1D t)) = 1 := by
    filter_upwards [ae_Ioo_of_ae_benchDomain1D benchWeakDeriv1D_basis] with t ht
    rw [ht]; simp [benchBasis1D]
  rw [ae_restrict_iff' measurableSet_Ioo] at h1
  refine (setIntegral_congr_ae measurableSet_Ioo h1).trans ?_
  simp

/-- Invertibility of `stiffnessMatrix` across `benchConductivitySet1D`. -/
theorem bench1D_isInvertibleStiffness :
    IsInvertibleStiffness benchBilinearForm1D benchBasis1D benchConductivitySet1D := by
  rw [isInvertibleStiffness_iff]
  intro θh hθ; rw [benchConductivitySet1D, mem_singleton_iff] at hθ; subst hθ
  rw [bench1D_stiffnessMatrix_one]; exact isUnit_one

/-- Exact evaluation of `bdrySubMassMatrix` (`M̊ = [1]`). -/
theorem bench1D_bdrySubMassMatrix_eq :
    bdrySubMassMatrix benchNeumannSet1D benchNeumannMeasure1D benchBasis1D benchActiveEmbed1D =
      1 := by
  ext i j; fin_cases i; fin_cases j
  rw [bdrySubMassMatrix_apply, bdryInner_benchNeumann]
  simp [benchBasis1D]

/-- Exact evaluation of `outBasisMatrix` (`V = [1]`). -/
theorem bench1D_outBasisMatrix_eq :
    outBasisMatrix benchOutNode1D benchBasis1D = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp [outBasisMatrix_apply, benchBasis1D]

/-- Exact evaluation of `galerkinDiscreteSol` on `f ≡ cf`, `θ ≡ 1`, `η ≡ cη`:
`u^h(x) = cf + cη`. -/
theorem bench1D_galerkinDiscreteSol_eq (cf cη : ℝ) (x : Euc 1) :
    galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D benchNeumannMeasure1D
      benchBilinearForm1D benchBasis1D benchActiveEmbed1D
      (fun _ ↦ cf) (fun _ ↦ (1 : ℝ)) (fun _ ↦ cη) x = cf + cη := by
  have hproj_f : ∀ g : ℝ,
      l2ProjCoeffs (benchDomain1D : Set (Euc 1)) benchBasis1D (fun _ ↦ g) = fun _ ↦ g := by
    intro g; ext i; fin_cases i
    rw [l2ProjCoeffs_def, bench1D_massMatrix_eq, inv_one, one_mulVec, l2LoadVec_apply,
      l2Inner_def, setIntegral_benchDomain1D]
    simp [benchBasis1D]
  have hproj_θ : l2ProjFun (benchDomain1D : Set (Euc 1)) benchBasis1D (fun _ : Euc 1 ↦ (1 : ℝ)) =
      fun _ ↦ 1 := by
    ext y; rw [l2ProjFun_apply, basisComb_apply, hproj_f 1]
    simp [benchBasis1D]
  have hproj_η : bdryProjCoeffs benchNeumannSet1D benchNeumannMeasure1D benchBasis1D
      benchActiveEmbed1D (fun _ ↦ cη) = fun _ ↦ cη := by
    ext i; fin_cases i
    change bdryProjCoeffs benchNeumannSet1D benchNeumannMeasure1D benchBasis1D
      benchActiveEmbed1D (fun _ ↦ cη) (benchActiveEmbed1D 0) = cη
    rw [bdryProjCoeffs_apply_active, bench1D_bdrySubMassMatrix_eq, inv_one, one_mulVec,
      bdryInner_benchNeumann]
    simp [benchBasis1D]
  have hMt : bdryMassMatrix benchNeumannSet1D benchNeumannMeasure1D benchBasis1D = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [bdryMassMatrix_apply, bdryInner_benchNeumann]
    simp [benchBasis1D]
  rw [galerkinDiscreteSol_apply, discreteSolFromCoeffs_apply, discreteSolCoeffs_def,
    discreteBulkCoeff_def, discreteBdryCoeff_def, hproj_f cf, hproj_θ, hproj_η,
    bench1D_stiffnessMatrix_one, inv_one, one_mulVec, one_mulVec, bench1D_massMatrix_eq,
    hMt, one_mulVec, one_mulVec]
  simp [basisComb_apply, benchBasis1D]

private lemma bench1D_cosh_div_sinh_bounds {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ Real.cosh t / Real.sinh 1 ∧ Real.cosh t / Real.sinh 1 ≤ 5 / 3 := by
  have hsinh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 zero_lt_one
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_n1_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
  have hexp_n1_le : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hcosh_le : Real.cosh t ≤ Real.cosh 1 :=
    Real.cosh_le_cosh.2 (by rw [abs_of_nonneg ht.1.le, abs_one]; exact ht.2.le)
  refine ⟨div_nonneg (Real.cosh_pos t).le hsinh_pos.le, ?_⟩
  rw [div_le_iff₀ hsinh_pos]
  have h1 : Real.cosh 1 ≤ (Real.exp 1 + 1 / 2) / 2 := by
    rw [Real.cosh_eq]; linarith
  have h2 : (Real.exp 1 - 1 / 2) / 2 ≤ Real.sinh 1 := by
    rw [Real.sinh_eq]; linarith
  linarith

/-- Non-degeneracy of the Galerkin discretization: for `cf = 0`, `cη = 1`, the exact PDE
solution and discrete Galerkin solution differ with `0 < numApproxError`. -/
theorem bench1D_discretization_error_pos :
    0 < numApproxError (benchDomain1D : Set (Euc 1)) benchExactSol1D
      (galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D benchNeumannMeasure1D
        benchBilinearForm1D benchBasis1D benchActiveEmbed1D)
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  have hdiff : benchExactSol1D (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) -
      galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D benchNeumannMeasure1D
        benchBilinearForm1D benchBasis1D benchActiveEmbed1D
        (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) =
      fun x ↦ Real.cosh (x 0) / Real.sinh 1 - 1 := by
    ext x; rw [Pi.sub_apply, bench1D_galerkinDiscreteSol_eq 0 1 x]
    simp [benchExactSol1D, div_eq_inv_mul]
  have hcont_diff : Continuous (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1 - 1) := by
    have h1 : (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1 - 1) =
        fun x ↦ Real.cosh (benchCoord1D x) / Real.sinh 1 - 1 := rfl
    rw [h1]
    exact ((Real.continuous_cosh.comp benchCoord1D.continuous).div_const (Real.sinh 1)).sub
      continuous_const
  have hlp := memLp_two_of_continuousOn_compact isBounded_benchDomain1D
    benchDomain1D.isOpen.measurableSet hcont_diff.continuousOn
  have hsq_pos : 0 < (numApproxError (benchDomain1D : Set (Euc 1)) benchExactSol1D
      (galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D benchNeumannMeasure1D
        benchBilinearForm1D benchBasis1D benchActiveEmbed1D)
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))) ^ 2 := by
    rw [numApproxError_def, hdiff, sq_l2DomainNorm_eq_integral hlp, setIntegral_benchDomain1D,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simp only [benchEmbed1D, WithLp.ofLp_toLp]
    let g : ℝ → ℝ := fun t ↦ (Real.cosh t / Real.sinh 1 - 1) ^ 2
    have hg_cont : Continuous g := ((Real.continuous_cosh.div_const _).sub continuous_const).pow 2
    have hg_int : Integrable g (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [integral_pos_iff_support_of_nonneg (fun t ↦ sq_nonneg _) hg_int,
      Measure.restrict_apply' measurableSet_Ioo, pos_iff_ne_zero]
    have h0_ne : Real.cosh (0 : ℝ) / Real.sinh 1 - 1 ≠ 0 := by
      have hsinh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 zero_lt_one
      have hlt : Real.cosh (0 : ℝ) < Real.sinh 1 := by
        rw [Real.cosh_zero, Real.sinh_eq]
        have hexp1_ge : (8 / 3 : ℝ) ≤ Real.exp 1 := by
          have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at hs
          linarith
        have hexp_n1_le : Real.exp (-1 : ℝ) ≤ 3 / 8 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
        linarith
      have hdiv_ne : Real.cosh (0 : ℝ) / Real.sinh 1 ≠ 1 := by
        rw [ne_eq, div_eq_one_iff_eq hsinh_pos.ne']; exact hlt.ne
      exact sub_ne_zero.mpr hdiv_ne
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (hg_cont.continuousAt (isOpen_compl_singleton.mem_nhds (pow_ne_zero 2 h0_ne)))
    have hle : volume (Ioo (0 : ℝ) (min δ 1)) ≤ volume (Function.support g ∩ Ioo (0 : ℝ) 1) := by
      refine measure_mono fun t ht ↦ ⟨?_, ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩
      refine hδ_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    have hm_pos : 0 < min δ 1 := lt_min hδ_pos zero_lt_one
    exact fun hz ↦ isOpen_Ioo.measure_ne_zero volume
      ⟨min δ 1 / 2, by constructor <;> linarith⟩ (nonpos_iff_eq_zero.mp (hle.trans_eq hz))
  nlinarith [numApproxError_nonneg (benchDomain1D : Set (Euc 1)) benchExactSol1D
    (galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D benchNeumannMeasure1D
      benchBilinearForm1D benchBasis1D benchActiveEmbed1D)
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))]

/-- Exact evaluation of `benchVarMiON1D.evalSensed` on `f ≡ cf`, `θ ≡ 1`, `η ≡ cη`:
`û(x) = cf + cη`, matching `galerkinDiscreteSol` identically on `ℱ × 𝒯 × 𝒩`. -/
theorem bench1D_varmion_evalSensed_eq (cf cη : ℝ) (x : Euc 1) :
    benchVarMiON1D.evalSensed benchSensorNode1D benchBdrySensorNode1D
      (fun _ ↦ cf) (fun _ ↦ (1 : ℝ)) (fun _ ↦ cη) x = cf + cη := by
  simp [VarMiON.evalSensed_apply, VarMiON.eval_apply, VarMiON.beta_def, VarMiON.betaTilde_def,
    benchVarMiON1D, sampleVec_apply, basisComb_apply]

/-! ### Joint intended-domain non-vacuity theorem -/

private lemma bench1D_l2DomainNorm_const (c : ℝ) :
    l2DomainNorm (benchDomain1D : Set (Euc 1)) (fun _ : Euc 1 ↦ c) = |c| := by
  have hlp : MemLp (fun _ : Euc 1 ↦ c) 2 (volume.restrict (benchDomain1D : Set (Euc 1))) :=
    memLp_two_of_continuousOn_compact isBounded_benchDomain1D benchDomain1D.isOpen.measurableSet
      continuousOn_const
  rw [l2DomainNorm_eq_sqrt_integral hlp, setIntegral_benchDomain1D,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, Real.sqrt_sq_eq_abs]

private lemma eLpNorm_top_const_le_of_abs_le {μ : Measure (Euc 1)} {c C : ℝ} (h : |c| ≤ C) :
    eLpNorm (fun _ : Euc 1 ↦ c) ⊤ μ ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top aestronglyMeasurable_const]
  exact eLpNormEssSup_le_of_ae_bound
    (Filter.Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using h)

private lemma toEuclideanLin_one_fin1 (v : Euc 1) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v := by
  ext i; fin_cases i; simp [Matrix.toEuclideanLin]

private lemma spectralNorm_one_fin1 :
    Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  apply le_antisymm
  · rw [Matrix.spectralNorm_le_iff zero_le_one]; intro v; rw [toEuclideanLin_one_fin1, one_mul]
  · have h := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ)
      benchUnitPoint1D
    have hu : ‖benchUnitPoint1D‖ = 1 := by
      have hsq : ‖benchUnitPoint1D‖ ^ 2 = 1 := by
        simp [PiLp.norm_sq_eq_of_L2, benchUnitPoint1D]
      nlinarith [norm_nonneg benchUnitPoint1D]
    rw [toEuclideanLin_one_fin1, hu, mul_one] at h
    exact h

/-- Joint intended-domain non-vacuity witness: on the 1D elliptic Neumann BVP on
`benchDomain1D = (0, 1)`, there exist explicit positive constants and a 1-element covering net
`W` such that **all** hypotheses of `varmion_generalization_error`,
`varmion_num_net_generalization_error`, and `stiffnessInv_approx_bound` hold simultaneously. -/
theorem bench1D_joint_varmion_hypotheses :
    let Ω : Set (Euc 1) := benchDomain1D
    let Γη : Set (Euc 1) := benchNeumannSet1D
    let μη : Measure (Euc 1) := benchNeumannMeasure1D
    let ℱ := benchForcingSet1D
    let 𝒯 := benchConductivitySet1D
    let 𝒩 := benchFluxSet1D
    let S := benchExactSol1D
    let ShP := galerkinDiscreteSol Ω Γη μη benchBilinearForm1D benchBasis1D benchActiveEmbed1D
    let M := benchVarMiON1D
    let W : Fin 1 → (Euc 1 → ℝ) × (Euc 1 → ℝ) × (Euc 1 → ℝ) :=
      fun _ ↦ (fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0)
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let wb : Fin 1 → ℝ := fun _ ↦ 1
    let outWeights : Fin 1 → ℝ := fun _ ↦ 1
    let Ch : (Euc 1 → ℝ) → (Euc 1 → ℝ) → (Euc 1 → ℝ) → ℝ := fun _ _ _ ↦ 2
    let CQ : (Euc 1 → ℝ) → ℝ := fun _ ↦ 0
    let CQhat : (Euc 1 → ℝ) → ℝ := fun _ ↦ 0
    let CQbhat : (Euc 1 → ℝ) → ℝ := fun _ ↦ 0
    let θ₀ : Euc 1 → ℝ := fun _ ↦ 1
    IsSolOpStable Ω Γη μη ℱ 𝒯 𝒩 S 3 ∧
    IsNumApproxBounded Ω ℱ 𝒯 𝒩 S ShP Ch 1 ∧
    IsDataNetCovered Ω Γη μη ℱ 𝒯 𝒩 W 2 ∧
    IsEpsTrained benchOutNode1D outWeights W ShP M benchSensorNode1D benchBdrySensorNode1D 1 ∧
    IsDataLinftyBounded Ω Γη μη ℱ 𝒯 𝒩 1 1 1 ∧
    IsBranchDLipschitz M (sampleVec benchSensorNode1D '' 𝒯) 0 ∧
    IsVarMiONBounded Ω M 1 1 1 ∧
    IsUnit (outBasisMatrix benchOutNode1D benchBasis1D) ∧
    IsUnit (massMatrix Ω benchBasis1D) ∧
    (∀ F : Euc 1, ‖F‖ = 1 → basisComb benchBasis1D F.ofLp ∈ ℱ) ∧
    (0 : Euc 1 → ℝ) ∈ 𝒩 ∧
    θ₀ ∈ 𝒯 ∧
    θ₀ ∈ discreteSpace benchBasis1D ∧
    (∀ f ∈ ℱ, ∀ f' ∈ ℱ, IsSqQuadApprox Ω volume benchSensorNode1D w 1 CQhat (f - f')) ∧
    (∀ θ ∈ 𝒯, ∀ θ' ∈ 𝒯, IsSqQuadApprox Ω volume benchSensorNode1D w 1 CQhat (θ - θ')) ∧
    (∀ η ∈ 𝒩, ∀ η' ∈ 𝒩, IsSqQuadApprox Γη μη benchBdrySensorNode1D wb 1 CQbhat (η - η')) ∧
    (∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, IsSqQuadApprox Ω volume benchOutNode1D outWeights 1 CQ
      (ShP f θ η - M.evalSensed benchSensorNode1D benchBdrySensorNode1D f θ η)) := by
  dsimp only
  have hres_dirac : benchNeumannMeasure1D.restrict benchNeumannSet1D = benchNeumannMeasure1D := by
    rw [benchNeumannSet1D, benchNeumannMeasure1D, Measure.restrict_singleton,
      Measure.dirac_apply_of_mem (mem_singleton _), one_smul]
  have hcosh_cont : Continuous (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1) := by
    have h1 : (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1) =
        fun x ↦ Real.cosh (benchCoord1D x) / Real.sinh 1 := rfl
    rw [h1]
    exact (Real.continuous_cosh.comp benchCoord1D.continuous).div_const (Real.sinh 1)
  have hcosh_norm : l2DomainNorm (benchDomain1D : Set (Euc 1))
      (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1) ≤ 2 := by
    have hlp := memLp_two_of_continuousOn_compact isBounded_benchDomain1D
      benchDomain1D.isOpen.measurableSet hcosh_cont.continuousOn
    have hsq : (l2DomainNorm (benchDomain1D : Set (Euc 1))
        (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1)) ^ 2 ≤ 4 := by
      rw [sq_l2DomainNorm_eq_integral hlp, setIntegral_benchDomain1D,
        intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simp only [benchEmbed1D, WithLp.ofLp_toLp]
      calc ∫ t in Ioo (0 : ℝ) 1, (Real.cosh t / Real.sinh 1) ^ 2
          ≤ ∫ _t in Ioo (0 : ℝ) 1, (3 : ℝ) := by
            refine setIntegral_mono_on
              (((Real.continuous_cosh.div_const _).pow 2).continuousOn.integrableOn_Icc.mono_set
                Ioo_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioo fun t ht ↦ ?_
            obtain ⟨hnn, hle⟩ := bench1D_cosh_div_sinh_bounds ht
            nlinarith
        _ = 3 := by simp
        _ ≤ 4 := by norm_num
    nlinarith [l2DomainNorm_nonneg (benchDomain1D : Set (Euc 1))
      (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsSolOpStable with Cstab = 3
    rw [isSolOpStable_iff]
    refine ⟨by norm_num, ?_⟩
    rintro _ ⟨cf, _, rfl⟩ _ hθ _ ⟨cη, _, rfl⟩ _ ⟨cf', _, rfl⟩ _ hθ' _ ⟨cη', _, rfl⟩
    rw [benchConductivitySet1D, mem_singleton_iff] at hθ hθ'; subst hθ; subst hθ'
    have hdiff : benchExactSol1D (fun _ ↦ cf) (fun _ ↦ 1) (fun _ ↦ cη) -
        benchExactSol1D (fun _ ↦ cf') (fun _ ↦ 1) (fun _ ↦ cη') =
        (cf - cf') • (fun _ : Euc 1 ↦ (1 : ℝ)) +
          (cη - cη') • (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1) := by
      ext x; simp [benchExactSol1D]; ring
    have hlp1 := memLp_two_of_continuousOn_compact isBounded_benchDomain1D
      benchDomain1D.isOpen.measurableSet
      (continuousOn_const : ContinuousOn (fun _ : Euc 1 ↦ (1 : ℝ)) _)
    have hlp2 := memLp_two_of_continuousOn_compact isBounded_benchDomain1D
      benchDomain1D.isOpen.measurableSet hcosh_cont.continuousOn
    rw [solOpPerturb_def, hdiff]
    have htri := l2DomainNorm_add_le (hlp1.const_smul (cf - cf')) (hlp2.const_smul (cη - cη'))
    rw [l2DomainNorm_smul, l2DomainNorm_smul, bench1D_l2DomainNorm_const 1, abs_one,
      mul_one] at htri
    have hf_eq : l2DomainNorm (benchDomain1D : Set (Euc 1))
        ((fun _ : Euc 1 ↦ cf) - fun _ ↦ cf') = |cf - cf'| := bench1D_l2DomainNorm_const (cf - cf')
    have hη_eq : l2BdryNorm benchNeumannSet1D benchNeumannMeasure1D
        ((fun _ : Euc 1 ↦ cη) - fun _ : Euc 1 ↦ cη') = |cη - cη'| := by
      rw [l2BdryNorm_def, hres_dirac, benchNeumannMeasure1D, eLpNorm_dirac _ _ (by norm_num)]
      simp [Real.norm_eq_abs]
    have := l2DomainNorm_nonneg (benchDomain1D : Set (Euc 1))
      ((fun _ : Euc 1 ↦ (1 : ℝ)) - fun _ ↦ 1)
    nlinarith [abs_nonneg (cf - cf'), abs_nonneg (cη - cη')]
  · -- IsNumApproxBounded with Ch = 2, εh = 1
    rw [isNumApproxBounded_iff]
    refine ⟨zero_lt_one, ?_⟩
    rintro _ ⟨cf, _, rfl⟩ _ hθ _ ⟨cη, hcη, rfl⟩
    rw [benchConductivitySet1D, mem_singleton_iff] at hθ; subst hθ
    rw [mul_one, numApproxError_def]
    have hdiff : benchExactSol1D (fun _ ↦ cf) (fun _ ↦ 1) (fun _ ↦ cη) -
        galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D benchNeumannMeasure1D
          benchBilinearForm1D benchBasis1D benchActiveEmbed1D
          (fun _ ↦ cf) (fun _ ↦ (1 : ℝ)) (fun _ ↦ cη) =
        cη • fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1 - 1 := by
      ext x; rw [Pi.sub_apply, bench1D_galerkinDiscreteSol_eq cf cη x]
      simp [benchExactSol1D, div_eq_inv_mul]; ring
    rw [hdiff, l2DomainNorm_smul]
    have hlp : MemLp (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1 - 1) 2
        (volume.restrict (benchDomain1D : Set (Euc 1))) :=
      memLp_two_of_continuousOn_compact isBounded_benchDomain1D
        benchDomain1D.isOpen.measurableSet
        (hcosh_cont.sub (continuous_const : Continuous (fun _ : Euc 1 ↦ (1 : ℝ)))).continuousOn
    have hsq : (l2DomainNorm (benchDomain1D : Set (Euc 1))
        (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1 - 1)) ^ 2 < 4 := by
      rw [sq_l2DomainNorm_eq_integral hlp, setIntegral_benchDomain1D,
        intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simp only [benchEmbed1D, WithLp.ofLp_toLp]
      calc ∫ t in Ioo (0 : ℝ) 1, (Real.cosh t / Real.sinh 1 - 1) ^ 2
          ≤ ∫ _t in Ioo (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on
              ((((Real.continuous_cosh.div_const _).sub continuous_const).pow
                2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioo fun t ht ↦ ?_
            obtain ⟨hnn, hle⟩ := bench1D_cosh_div_sinh_bounds ht
            nlinarith
        _ = 1 := by simp
        _ < 4 := by norm_num
    have hlt : l2DomainNorm (benchDomain1D : Set (Euc 1))
        (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1 - 1) < 2 := by
      nlinarith [l2DomainNorm_nonneg (benchDomain1D : Set (Euc 1))
        (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1 - 1)]
    have hcη_abs : |cη| ≤ 1 := abs_le.mpr ⟨hcη.1, hcη.2⟩
    nlinarith [abs_nonneg cη, l2DomainNorm_nonneg (benchDomain1D : Set (Euc 1))
      (fun x : Euc 1 ↦ Real.cosh (x 0) / Real.sinh 1 - 1)]
  · -- IsDataNetCovered with W 0 = (0, 1, 0), εs = 2
    rw [isDataNetCovered_iff]
    refine ⟨by norm_num, fun j ↦ ?_, ?_⟩
    · fin_cases j
      exact ⟨⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩, rfl, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    · rintro _ ⟨cf, hcf, rfl⟩ _ hθ _ ⟨cη, hcη, rfl⟩
      rw [benchConductivitySet1D, mem_singleton_iff] at hθ; subst hθ
      refine ⟨0, ?_, ?_, ?_⟩
      · have hsub : ((fun _ : Euc 1 ↦ cf) - fun _ ↦ (0 : ℝ)) = fun _ ↦ cf - 0 := rfl
        rw [hsub, bench1D_l2DomainNorm_const]
        have habs := abs_le.mpr ⟨hcf.1, hcf.2⟩
        simp only [sub_zero]; linarith
      · simp
      · rw [l2BdryNorm_def, hres_dirac, benchNeumannMeasure1D, eLpNorm_dirac _ _ (by norm_num)]
        simp [Real.norm_eq_abs]; have := abs_le.mpr ⟨hcη.1, hcη.2⟩; linarith
  · -- IsEpsTrained with εt = 1
    rw [isEpsTrained_iff]
    refine ⟨zero_lt_one, fun j ↦ ?_⟩
    fin_cases j
    simp only [sampleLoss_def, bench1D_galerkinDiscreteSol_eq, bench1D_varmion_evalSensed_eq]
    norm_num
  · -- IsDataLinftyBounded with CF = 1, CT = 1, CN = 1
    rw [isDataLinftyBounded_iff]
    refine ⟨zero_le_one, zero_le_one, zero_le_one, ?_, ?_, ?_⟩
    · rintro _ ⟨cf, hcf, rfl⟩; exact eLpNorm_top_const_le_of_abs_le (abs_le.mpr ⟨hcf.1, hcf.2⟩)
    · intro θ hθ; rw [benchConductivitySet1D, mem_singleton_iff] at hθ; subst hθ
      exact eLpNorm_top_const_le_of_abs_le (by norm_num)
    · rintro _ ⟨cη, hcη, rfl⟩
      rw [hres_dirac, benchNeumannMeasure1D, eLpNorm_dirac _ _ (by norm_num)]
      simp only [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨hcη.1, hcη.2⟩)
  · -- IsBranchDLipschitz with LD = 0
    rw [isBranchDLipschitz_iff]
    refine ⟨le_rfl, fun Th₁ _ Th₂ _ ↦ ?_⟩; simp [benchVarMiON1D]
  · -- IsVarMiONBounded with CA = 1, CAtilde = 1, Cτ = 1
    rw [isVarMiONBounded_iff]
    refine ⟨zero_le_one, zero_le_one, zero_le_one, ?_, ?_, ?_⟩
    · simp only [benchVarMiON1D, spectralNorm_one_fin1, le_refl]
    · simp only [benchVarMiON1D, spectralNorm_one_fin1, le_refl]
    · rw [l2VecNorm_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, benchVarMiON1D]
      have h1 : l2DomainNorm (benchDomain1D : Set (Euc 1)) (fun _ : Euc 1 ↦ (1 : ℝ)) = 1 := by
        simpa using bench1D_l2DomainNorm_const 1
      rw [h1]; norm_num
  · -- IsUnit (outBasisMatrix)
    rw [bench1D_outBasisMatrix_eq]; exact isUnit_one
  · -- IsUnit (massMatrix)
    rw [bench1D_massMatrix_eq]; exact isUnit_one
  · -- hunit
    intro F hF
    have hsq : (F 0) ^ 2 = 1 := by
      have h1 : ‖F‖ ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hF
      simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using h1
    have habs : |F 0| ≤ 1 := by nlinarith [abs_nonneg (F 0), sq_abs (F 0)]
    refine ⟨F 0, ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩, ?_⟩
    ext x; simp [basisComb_apply, benchBasis1D]
  · -- 0 ∈ 𝒩
    exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  · -- θ₀ ∈ 𝒯
    rfl
  · -- θ₀ ∈ discreteSpace benchBasis1D
    exact (mem_discreteSpace_iff_exists_basisComb benchBasis1D _).mpr
      ⟨fun _ ↦ 1, by ext x; simp [basisComb_apply, benchBasis1D]⟩
  · -- hquad_f
    rintro _ ⟨cf, _, rfl⟩ _ ⟨cf', _, rfl⟩
    rw [isSqQuadApprox_iff, setIntegral_benchDomain1D]
    simp [benchSensorNode1D]
  · -- hquad_θ
    intro θ hθ θ' hθ'; rw [benchConductivitySet1D, mem_singleton_iff] at hθ hθ'; subst hθ; subst hθ'
    rw [isSqQuadApprox_iff, setIntegral_benchDomain1D]; simp [benchSensorNode1D]
  · -- hquad_η
    rintro _ ⟨cη, _, rfl⟩ _ ⟨cη', _, rfl⟩
    rw [isSqQuadApprox_iff, benchNeumannSet1D, benchNeumannMeasure1D, Measure.restrict_singleton,
      Measure.dirac_apply_of_mem (mem_singleton _), one_smul, integral_dirac]
    simp [benchBdrySensorNode1D]
  · -- hquad_out
    rintro _ ⟨cf, _, rfl⟩ _ hθ _ ⟨cη, _, rfl⟩
    rw [benchConductivitySet1D, mem_singleton_iff] at hθ; subst hθ
    rw [isSqQuadApprox_iff, setIntegral_benchDomain1D]
    have hzero : ∀ x : Euc 1,
        (galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D
          benchNeumannMeasure1D benchBilinearForm1D benchBasis1D benchActiveEmbed1D
          (fun _ ↦ cf) (fun _ ↦ (1 : ℝ)) (fun _ ↦ cη) -
          benchVarMiON1D.evalSensed benchSensorNode1D benchBdrySensorNode1D
            (fun _ ↦ cf) (fun _ ↦ (1 : ℝ)) (fun _ ↦ cη)) x = 0 := fun x ↦ by
      rw [Pi.sub_apply, bench1D_galerkinDiscreteSol_eq cf cη x,
        bench1D_varmion_evalSensed_eq cf cη x]; ring
    simp [hzero]

/-! ### Compiling counterexamples for formalization notes -/

/-- Counterexample for Eq. (4.18) in the proof of Theorem 4.1: on `Ω = (0, 1)` with
`k = 1`, `C_𝒯 = 1/2`, `L_D = 1`, and `D(Θ̂) = [Θ̂_0 + 1/2]`, `IsDataLinftyBounded` and
`IsBranchDLipschitz` hold, yet `‖D(Θ̂)‖₂ = 1 > 1/2 = ‖D(Θ̂_0)‖₂ + 2 L_D √k C_𝒯²`, whereas the
repaired linear bound `varmionBranchDBound M Thhat₀ 1 (1/2) = 1 ≥ ‖D(Θ̂)‖₂` holds. -/
theorem erratum_branchD_quadratic_bound_false :
    ∃ (M : VarMiON 1 1 1 1) (𝒯 : Set (Euc 1 → ℝ)) (Thhat₀ Thhat : Euc 1),
      IsDataLinftyBounded (benchDomain1D : Set (Euc 1)) benchNeumannSet1D benchNeumannMeasure1D
        {0} 𝒯 {0} 0 (1 / 2) 0 ∧
      IsBranchDLipschitz M (sampleVec benchSensorNode1D '' 𝒯) 1 ∧
      Thhat₀ ∈ sampleVec benchSensorNode1D '' 𝒯 ∧
      Thhat ∈ sampleVec benchSensorNode1D '' 𝒯 ∧
      Matrix.spectralNorm (M.branchD Thhat₀) +
        2 * 1 * Real.sqrt (1 : ℝ) * ((1 / 2 : ℝ) ^ 2) <
        Matrix.spectralNorm (M.branchD Thhat) ∧
      Matrix.spectralNorm (M.branchD Thhat) ≤ varmionBranchDBound M Thhat₀ 1 (1 / 2) := by
  let M : VarMiON 1 1 1 1 :=
    { branchD := fun Th ↦ Matrix.of fun _ _ ↦ Th 0 + 1 / 2
      branchA := 0
      branchAtilde := 0
      trunk := fun _ _ ↦ 0 }
  let θ₀ : Euc 1 → ℝ := fun _ ↦ -(1 / 2 : ℝ)
  let θ₁ : Euc 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let 𝒯 : Set (Euc 1 → ℝ) := {θ₀, θ₁}
  refine ⟨M, 𝒯, sampleVec benchSensorNode1D θ₀, sampleVec benchSensorNode1D θ₁,
    ?_, ?_, ⟨θ₀, Or.inl rfl, rfl⟩, ⟨θ₁, Or.inr rfl, rfl⟩, ?_, ?_⟩
  · rw [isDataLinftyBounded_iff]
    refine ⟨le_rfl, by norm_num, le_rfl, ?_, ?_, ?_⟩
    · intro f hf; rw [mem_singleton_iff] at hf; subst hf; simp
    · intro θ hθ; rcases hθ with rfl | rfl <;> exact eLpNorm_top_const_le_of_abs_le (by norm_num)
    · intro η hη; rw [mem_singleton_iff] at hη; subst hη; simp
  · rw [isBranchDLipschitz_iff]
    refine ⟨zero_le_one, fun Th₁ _ Th₂ _ ↦ ?_⟩
    rw [Matrix.spectralNorm_le_iff (mul_nonneg zero_le_one (norm_nonneg _))]
    intro v
    have hnorm : ‖((M.branchD Th₁ - M.branchD Th₂).toEuclideanLin v)‖ ^ 2 ≤
        (1 * ‖Th₁ - Th₂‖ * ‖v‖) ^ 2 := by
      have hv0 : ((M.branchD Th₁ - M.branchD Th₂).toEuclideanLin v) 0 =
          (Th₁ 0 - Th₂ 0) * v 0 := by
        simp [Matrix.toEuclideanLin, M, mulVec, dotProduct]
      have hth : ‖Th₁ - Th₂‖ ^ 2 = (Th₁ 0 - Th₂ 0) ^ 2 := by
        simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      have hv : ‖v‖ ^ 2 = (v 0) ^ 2 := by
        simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      simp only [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hv0, Real.norm_eq_abs, sq_abs]
      rw [show (1 * ‖Th₁ - Th₂‖ * ‖v‖) ^ 2 = ‖Th₁ - Th₂‖ ^ 2 * ‖v‖ ^ 2 by ring, hth, hv]
      nlinarith [sq_nonneg ((Th₁ 0 - Th₂ 0) * v 0)]
    have h1 := norm_nonneg ((M.branchD Th₁ - M.branchD Th₂).toEuclideanLin v)
    have h2 : 0 ≤ 1 * ‖Th₁ - Th₂‖ * ‖v‖ := by positivity
    nlinarith [sq_nonneg (‖(M.branchD Th₁ - M.branchD Th₂).toEuclideanLin v‖ -
      1 * ‖Th₁ - Th₂‖ * ‖v‖)]
  · have hD0 : M.branchD (sampleVec benchSensorNode1D θ₀) = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [M, sampleVec_apply, θ₀]
    have hD1 : M.branchD (sampleVec benchSensorNode1D θ₁) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [M, sampleVec_apply, θ₁]; norm_num
    rw [hD0, hD1, Matrix.spectralNorm_zero, spectralNorm_one_fin1]
    norm_num
  · have hD0 : M.branchD (sampleVec benchSensorNode1D θ₀) = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [M, sampleVec_apply, θ₀]
    have hD1 : M.branchD (sampleVec benchSensorNode1D θ₁) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [M, sampleVec_apply, θ₁]; norm_num
    rw [varmionBranchDBound_def, hD0, hD1, Matrix.spectralNorm_zero, spectralNorm_one_fin1]
    norm_num

/-- Counterexample for Theorem 4.3, item 4:
even when the exact PDE solution equals the discrete Galerkin solution everywhere on `𝕏^h` (so
the exact-to-discrete quadrature constant `sup_{𝕏^h} C_Q(𝒮 - 𝒮^h ∘ 𝒫)` vanishes identically),
the inverse-stiffness error `‖K(θ^h)⁻¹ - Q(Θ̂)‖₂` can still be arbitrarily large when the
discrete-to-network quadrature constant `C_Q(𝒮^h ∘ 𝒫 - 𝒮̂ ∘ 𝒫̂)` is large. -/
theorem erratum_stiffnessInv_exact_residual_false :
    ∃ (M : VarMiON 1 1 1 1) (CQ : (Euc 1 → ℝ) → ℝ),
      (∀ f ∈ benchForcingSet1D, ∀ θ ∈ benchConductivitySet1D, ∀ η ∈ benchFluxSet1D,
        IsSqQuadApprox (benchDomain1D : Set (Euc 1)) volume benchOutNode1D (fun _ ↦ 1) 1 CQ
          (galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D
            benchNeumannMeasure1D benchBilinearForm1D benchBasis1D benchActiveEmbed1D f θ η -
            galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D
              benchNeumannMeasure1D benchBilinearForm1D benchBasis1D benchActiveEmbed1D
              f θ η)) ∧
      sSup {r | ∃ f ∈ benchForcingSet1D, ∃ θ ∈ benchConductivitySet1D, ∃ η ∈ benchFluxSet1D,
        CQ (galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D
              benchNeumannMeasure1D benchBilinearForm1D benchBasis1D benchActiveEmbed1D f θ η -
            galerkinDiscreteSol (benchDomain1D : Set (Euc 1)) benchNeumannSet1D
              benchNeumannMeasure1D benchBilinearForm1D benchBasis1D benchActiveEmbed1D
              f θ η) = r} = 0 ∧
      1 ≤ Matrix.spectralNorm
        ((stiffnessMatrix benchBilinearForm1D benchBasis1D (fun _ ↦ (1 : ℝ)))⁻¹ -
          coarseStiffnessInvApprox M benchSensorNode1D benchOutNode1D benchBasis1D
            (benchDomain1D : Set (Euc 1)) (sampleVec benchSensorNode1D (fun _ ↦ (1 : ℝ)))) := by
  let M : VarMiON 1 1 1 1 :=
    { branchD := fun _ ↦ 0
      branchA := 0
      branchAtilde := 0
      trunk := fun _ _ ↦ 0 }
  refine ⟨M, fun _ ↦ 0, ?_, ?_, ?_⟩
  · intro f _ θ _ η _
    rw [sub_self, isSqQuadApprox_iff, setIntegral_benchDomain1D]; simp
  · have hset : {r : ℝ | ∃ f ∈ benchForcingSet1D, ∃ θ ∈ benchConductivitySet1D,
        ∃ η ∈ benchFluxSet1D, (0 : ℝ) = r} = {0} := by
      ext r; simp only [mem_ofPred_eq, mem_singleton_iff]; constructor
      · rintro ⟨_, _, _, _, _, _, rfl⟩; rfl
      · rintro rfl
        exact ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩,
          fun _ ↦ 1, rfl, 0, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩, rfl⟩
    simp only [hset, csSup_singleton]
  · have hQ : coarseStiffnessInvApprox M benchSensorNode1D benchOutNode1D benchBasis1D
        (benchDomain1D : Set (Euc 1)) (sampleVec benchSensorNode1D (fun _ ↦ (1 : ℝ))) = 0 := by
      simp [coarseStiffnessInvApprox_def, M]
    rw [bench1D_stiffnessMatrix_one, inv_one, hQ, sub_zero, spectralNorm_one_fin1]

end Papers.arxiv_2209_12871
end
