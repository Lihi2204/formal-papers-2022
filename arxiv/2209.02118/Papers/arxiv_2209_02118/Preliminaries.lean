module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gulcin Dinc Yalcin and Refail Kasimbeyli,
   "On radially epidifferentiable functions and regularity conditions in nonconvex optimization",
   arXiv:2209.02118 (v1, 2022-09-05), https://arxiv.org/abs/2209.02118. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.VariationalAnalysis.Subderivative
public import PaperLib.Optimization.VariationalAnalysis.WeakSubdifferential
public import TauCeti.Analysis.Convex.Differentiability

import PaperLib.Optimization.Minimax.CompactDanskinSubdiff

/-!
# Preliminaries on Generalized Derivatives, Radial Cones, and Weak Subdifferentials

Formalization of Sections 1 and 2 of Gulcin Dinc Yalcin and
Refail Kasimbeyli, *On radially epidifferentiable functions and regularity conditions in nonconvex
optimization* (`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`), built directly over
`VariationalAnalysis.*` and `TauCeti.*` primitives without redefining any underlying
generalized-derivative or subdifferential operators:

- **Section 1 — Convex support, global optimality, Clarke stationarity, and regularity**:
  - `\eqref{gradineq}`: `convexOn_gradient_sub_le`, `convex_gradient_sub_le`.
  - `\eqref{dirderdefintro}`, `\eqref{rocksubdif}`, and `\eqref{episubsetaffine}`:
    `mem_subdifferential_inner_coe_iff`,
    `mem_subdifferential_inner_coe_iff_epigraph_subset_halfspace`.
  - `\eqref{optcondzerosubgrad}` and `\eqref{pshrockoptcond}`:
    `zero_mem_subdifferential_iff_isMinOn`, `zero_mem_subdifferential_euclidean_iff_isMinOn`,
    `pshenichnyi_rockafellar_opt_cond`, `pshenichnyi_rockafellar_opt_cond_finiteDimensional`.
  - `\eqref{subdifrockdirder1}` and `\eqref{subdifrockdirder2}`:
    `convexOn_hasDirDerivAt_rightDirDeriv`, `convexOn_dirDeriv_eq_rightDirDeriv`,
    `subdifferential_inner_coe_eq_dirDeriv`, `isGreatest_inner_subdifferential_eq_dirDeriv`,
    `isGreatest_inner_subdifferential_eq_dirDeriv_finiteDimensional`.
  -  (Clarke 1983, Proposition 2.3.2):
    `clarke_stationary_point_of_isLocalExtr`.
  -  and  (Clarke 1983, Definition 2.3.4 and
    Proposition 2.3.6(b)): `isClarkeRegularAt_iff_dirDeriv`,
    `clarke_regular_of_convexOn_of_isLocallyLipschitzAt`.
  - `\eqref{optcondzeroweaksubgrad}`: `zero_mem_weakSubdiff_iff_isMinOn`,
    `zero_mem_weakSubdiff_coe_iff_isMinOn`, `zero_mem_innerWeakSubdiff_iff_isMinOn`,
    `zero_mem_innerWeakSubdiff_coe_iff_isMinOn`.
  - `\eqref{optcondzeroradepider}`: `forall_nonneg_radialEpideriv_iff_isMinOn`,
    `forall_nonneg_radialEpideriv_iff_isMinOn_ereal`.
- **Section 2 — Closed radial cones, Clarke calculus, radial epiderivatives, and weak
  subdifferentiability**:
  - : `closedRadialCone_eq_seq`, `closedRadialCone_eq_closure_radialSet`,
    `radialSet_eq_sInter_cones`, `closedRadialCone_eq_closure_sInter_cones`,
    `closedRadialCone_eq_closure_convexConeHull_of_convex`.
  -  (Clarke 1983, Proposition 2.1.1; Rockafellar 1979):
    `toReal_clarkeDirDeriv_smul_of_nonneg`, `convexOn_toReal_clarkeDirDeriv`,
    `lipschitzWith_toReal_clarkeDirDeriv`, `upperSemicontinuous_toReal_clarkeDirDeriv`,
    `upperSemicontinuous_clarkeDirDeriv`, `clarkeDirDeriv_properties_of_isLocallyLipschitzWithAt`,
    `clarkeSubdiff_properties_of_isLocallyLipschitzAt`.
  -  and `\eqref{radial20}` (Kasimbeyli 2009, Theorem 3.2):
    `kasimbeyli_radialEpideriv_existence`.
  -  (Kasimbeyli–Mammadov 2009, Lemma 3.7):
    `radialEpideriv_pos_homog`, `radialEpideriv_coe_pos_homog`.
  - : `mem_innerWeakSubdiff_iff_epigraph_subset`,
    `mem_innerWeakSubdiff_coe_iff_epigraph_subset`, `continuous_innerConicSupportFun`,
    `concaveOn_innerConicSupportFun`, `hypograph_innerConicSupportFun_cone_properties`.
  -  (Kasimbeyli–Mammadov 2009, Lemma 2.7):
    `weakly_subdifferentiable_of_posHom_bddBelow`,
    `weakly_subdifferentiable_coe_of_posHom_bddBelow`,
    `weakly_subdifferentiable_on_of_posHom_bddBelow`,
    `innerWeakly_subdifferentiable_of_posHom_bddBelow`,
    `innerWeakly_subdifferentiable_on_of_posHom_bddBelow`.
  - Non-vacuity witnesses: `kasimbeyli_radialEpideriv_existence_abs_zero_witness`,
    `clarke_regular_norm_euclidean_zero_witness`,
    `convex_dirDeriv_max_subgradient_euclidean_witness`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Sections 1–2,  and , lines 183–415). The
Rockafellar subderivative, one-sided directional derivative
(`\eqref{dirderdefintro}`), radial epiderivative (, `\eqref{radepider}`), and
weak subdifferential are used directly through
`VariationalAnalysis.rockafellarSubderiv`, `VariationalAnalysis.HasDirDerivAt`,
`VariationalAnalysis.dirDeriv`, `VariationalAnalysis.radialEpideriv`,
`VariationalAnalysis.weakSubdiff`, and `VariationalAnalysis.innerWeakSubdiff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace Papers.arxiv_2209_02118

/-! ### Section 1: Convex Support, Subdifferential, Clarke Stationarity, and Global Optimality -/

section Section1

/-- Convex gradient inequality and supporting affine hyperplane epigraph inclusion for a
real-valued convex function differentiable at `x₀` on a real Hilbert space `H`. -/
theorem convexOn_gradient_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ : H}
    (hd : DifferentiableAt ℝ f x₀) :
    (∀ x : H, ⟪gradient f x₀, x - x₀⟫_ℝ ≤ f x - f x₀) ∧
      VariationalAnalysis.epigraph (fun z ↦ (f z : EReal)) ⊆
        VariationalAnalysis.epigraph
          (fun x ↦ ((f x₀ + ⟪gradient f x₀, x - x₀⟫_ℝ : ℝ) : EReal)) ∧
      f x₀ + ⟪gradient f x₀, x₀ - x₀⟫_ℝ = f x₀ := by
  have hgrad : ∀ x : H, ⟪gradient f x₀, x - x₀⟫_ℝ ≤ f x - f x₀ :=
    fun x ↦ hf.inner_gradient_sub_le hd x
  refine ⟨hgrad, fun p hp ↦ ?_, by simp⟩
  rw [VariationalAnalysis.mem_epigraph_iff, EReal.coe_le_coe_iff] at hp ⊢
  linarith [hgrad p.1]

/-- Extended-real convex gradient inequality and supporting affine hyperplane epigraph inclusion
for `f : H → EReal` with convex epigraph, avoiding `⊥`, finite at `x₀`, and whose real
representative is differentiable at `x₀`. -/
theorem convex_gradient_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal}
    (hf : Convex ℝ (VariationalAnalysis.epigraph f)) (hbot : ∀ x : H, f x ≠ ⊥)
    {x₀ : H} (hx₀ : f x₀ ≠ ⊤)
    (hd : DifferentiableAt ℝ (fun z ↦ (f z).toReal) x₀) :
    (∀ x : H, f x ≠ ⊤ →
      ⟪gradient (fun z ↦ (f z).toReal) x₀, x - x₀⟫_ℝ ≤ (f x).toReal - (f x₀).toReal) ∧
      VariationalAnalysis.epigraph f ⊆
        VariationalAnalysis.epigraph
          (fun x ↦ (((f x₀).toReal +
            ⟪gradient (fun z ↦ (f z).toReal) x₀, x - x₀⟫_ℝ : ℝ) : EReal)) ∧
      (((f x₀).toReal +
        ⟪gradient (fun z ↦ (f z).toReal) x₀, x₀ - x₀⟫_ℝ : ℝ) : EReal) = f x₀ := by
  have hmem :
      gradient (fun z ↦ (f z).toReal) x₀ ∈ TauCeti.subdifferential (innerₗ H) f x₀ :=
    TauCeti.gradient_toReal_mem_subdifferential hf hbot hx₀ hd
  have hsub : ∀ x : H, f x ≠ ⊤ →
      ⟪gradient (fun z ↦ (f z).toReal) x₀, x - x₀⟫_ℝ ≤ (f x).toReal - (f x₀).toReal := by
    intro x hx
    have hineq :=
      (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hbot hx₀).mp hmem x hx
    rw [innerₗ_apply_apply, real_inner_comm] at hineq
    linarith
  refine ⟨hsub, fun p hp ↦ ?_, ?_⟩
  · rw [VariationalAnalysis.mem_epigraph_iff] at hp ⊢
    have hp_top : f p.1 ≠ ⊤ := fun htop ↦ by
      rw [htop] at hp
      exact EReal.coe_ne_top p.2 (top_le_iff.mp hp)
    have hp_real : (f p.1).toReal ≤ p.2 := by
      have hle := EReal.toReal_le_toReal hp (hbot p.1) (EReal.coe_ne_top p.2)
      simpa only [EReal.toReal_coe] using hle
    rw [EReal.coe_le_coe_iff]
    linarith [hsub p.1 hp_top]
  · simp [EReal.coe_toReal hx₀ (hbot x₀)]

/-- Subdifferential membership characterization on a real seminormed inner product space for a
real-valued function `f : H → ℝ` coerced to `EReal`: `v ∈ ∂f(x₀)` iff `⟪v, x - x₀⟫_ℝ ≤ f x - f x₀`
for all `x : H`. -/
theorem mem_subdifferential_inner_coe_iff {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {x₀ v : H} :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₀ ↔
      ∀ x : H, ⟪v, x - x₀⟫_ℝ ≤ f x - f x₀ := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun x ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Supporting-halfspace characterization of convex subgradients: `v ∈ ∂f(x₀)` iff
`epigraph f ⊆ H⁻(v, -1)` and `(x₀, f x₀) ∈ epigraph f ∩ H(v, -1)`. -/
theorem mem_subdifferential_inner_coe_iff_epigraph_subset_halfspace {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → ℝ} {x₀ v : H} :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₀ ↔
      VariationalAnalysis.epigraph (fun z ↦ (f z : EReal)) ⊆
        {p : H × ℝ | ⟪v, p.1 - x₀⟫_ℝ - (p.2 - f x₀) ≤ 0} ∧
      (x₀, f x₀) ∈
        VariationalAnalysis.epigraph (fun z ↦ (f z : EReal)) ∩
          {p : H × ℝ | ⟪v, p.1 - x₀⟫_ℝ - (p.2 - f x₀) = 0} := by
  rw [mem_subdifferential_inner_coe_iff]
  constructor
  · intro hv
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rw [VariationalAnalysis.mem_epigraph_iff, EReal.coe_le_coe_iff] at hp
      rw [Set.mem_ofPred_eq]
      linarith [hv p.1]
    · simp [VariationalAnalysis.mem_epigraph_iff]
  · rintro ⟨hsub, -⟩ x
    have hx := hsub (show (x, f x) ∈ VariationalAnalysis.epigraph (fun z ↦ (f z : EReal)) by
      simp [VariationalAnalysis.mem_epigraph_iff])
    rw [Set.mem_ofPred_eq] at hx
    linarith

/-- Unconstrained global optimality via Rockafellar's convex subdifferential: on a real seminormed
inner product space `H`, `0` belongs to
`TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₀` if and only if `f` attains its
global minimum on `Set.univ` at `x₀`. -/
theorem zero_mem_subdifferential_iff_isMinOn {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {x₀ : H} :
    (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₀ ↔
      IsMinOn f Set.univ x₀ := by
  rw [TauCeti.mem_subdifferential_coe_iff, isMinOn_univ_iff]
  simp [innerₗ_apply_apply]

/-- Finite-dimensional Euclidean specialization of `zero_mem_subdifferential_iff_isMinOn` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem zero_mem_subdifferential_euclidean_iff_isMinOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (f z : EReal)) x₀ ↔
      IsMinOn f Set.univ x₀ :=
  zero_mem_subdifferential_iff_isMinOn

/-- Pshenichnyi–Rockafellar constrained optimality on a real Hilbert space `H`: for convex
`S : Set H`, convex `f : H → ℝ` continuous at `x₀ ∈ S`, `x₀` minimizes `f` on `S` iff there exists
`v ∈ ∂f(x₀)` satisfying `0 ≤ ⟪v, x - x₀⟫_ℝ` for all `x ∈ S`. -/
theorem pshenichnyi_rockafellar_opt_cond {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS : Convex ℝ S)
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ : H} (hx₀ : x₀ ∈ S)
    (hcont : ContinuousAt f x₀) :
    IsMinOn f S x₀ ↔
      ∃ v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₀,
        ∀ x ∈ S, 0 ≤ ⟪v, x - x₀⟫_ℝ := by
  rw [Optimization.isMinOn_iff_exists_neg_mem_normalCone hS hf hx₀ hcont]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Optimization.mem_normalCone_iff]
  simp only [hx₀, true_and, inner_neg_left, neg_nonpos]

/-- Finite-dimensional specialization of `pshenichnyi_rockafellar_opt_cond` without an explicit
continuity assumption. -/
theorem pshenichnyi_rockafellar_opt_cond_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} (hS : Convex ℝ S) {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x₀ : H} (hx₀ : x₀ ∈ S) :
    IsMinOn f S x₀ ↔
      ∃ v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₀,
        ∀ x ∈ S, 0 ≤ ⟪v, x - x₀⟫_ℝ :=
  pshenichnyi_rockafellar_opt_cond hS hf hx₀
    hf.locallyLipschitz.continuous.continuousAt

/-- Every convex function `f : E → ℝ` on a real vector space has one-sided directional derivative
`TauCeti.rightDirDeriv f x₀ h` at every `x₀` in every direction `h`. -/
theorem convexOn_hasDirDerivAt_rightDirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x₀ h : E) :
    VariationalAnalysis.HasDirDerivAt f (TauCeti.rightDirDeriv f x₀ h) x₀ h := by
  rw [VariationalAnalysis.hasDirDerivAt_iff, TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ]
  exact TauCeti.tendsto_rightDirDerivOn hf (Set.mem_univ x₀) (u := h)
    ⟨1, zero_lt_one, Set.mem_univ _, Set.mem_univ _⟩

/-- For `f : E → ℝ` convex on `Set.univ`, `VariationalAnalysis.dirDeriv f x₀ h` coincides with
`TauCeti.rightDirDeriv f x₀ h`. -/
theorem convexOn_dirDeriv_eq_rightDirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x₀ h : E) :
    VariationalAnalysis.dirDeriv f x₀ h = TauCeti.rightDirDeriv f x₀ h :=
  (convexOn_hasDirDerivAt_rightDirDeriv hf x₀ h).dirDeriv_eq

/-- Directional-derivative characterization of the convex subdifferential on a real seminormed inner
product space `H`. -/
theorem subdifferential_inner_coe_eq_dirDeriv {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) (x₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₀ =
      {v : H | ∀ h : H, ⟪v, h⟫_ℝ ≤ VariationalAnalysis.dirDeriv f x₀ h} := by
  ext v
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_ofPred_eq]
  have hdual :
      (∀ x' : H, f x₀ + (innerₗ H) (x' - x₀) v ≤ f x') ↔
        innerSL ℝ v ∈ TauCeti.subdifferential (topDualPairing ℝ H).flip
          (fun z ↦ (f z : EReal)) x₀ := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    refine forall_congr' fun x' ↦ ?_
    simp only [innerₗ_apply_apply, LinearMap.flip_apply, topDualPairing_apply,
      innerSL_apply_apply, real_inner_comm]
  rw [hdual, TauCeti.mem_subdifferential_coe_iff_forall_le_rightDirDeriv hf]
  refine forall_congr' fun h ↦ ?_
  rw [innerSL_apply_apply, convexOn_dirDeriv_eq_rightDirDeriv hf x₀ h]

/-- Moreau–Rockafellar support representation on a real Hilbert space `H`: for convex `f : H → ℝ`
continuous at `x₀`, `dirDeriv f x₀ h` is the maximum of `⟪v, h⟫_ℝ` over `v ∈ ∂f(x₀)`. -/
theorem isGreatest_inner_subdifferential_eq_dirDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x₀ : H} (hcont : ContinuousAt f x₀) (h : H) :
    IsGreatest
      ((fun v : H ↦ ⟪v, h⟫_ℝ) '' TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₀)
      (VariationalAnalysis.dirDeriv f x₀ h) := by
  rw [convexOn_dirDeriv_eq_rightDirDeriv hf x₀ h]
  have hgr := TauCeti.isGreatest_eval_subdifferential_coe hf hcont h
  have himg :
      (fun ℓ : StrongDual ℝ H ↦ ℓ h) ''
          TauCeti.subdifferential (topDualPairing ℝ H).flip (fun z ↦ (f z : EReal)) x₀ =
        (fun v : H ↦ ⟪v, h⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₀ := by
    let e := InnerProductSpace.toDual ℝ H
    ext r
    simp only [Set.mem_image, TauCeti.mem_subdifferential_coe_iff, LinearMap.flip_apply,
      topDualPairing_apply, innerₗ_apply_apply]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨e.symm ℓ, fun x' ↦ ?_, InnerProductSpace.toDual_symm_apply⟩
      have h1 := hℓ x'
      rwa [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨e v, fun x' ↦ ?_, InnerProductSpace.toDual_apply_apply⟩
      have h1 := hv x'
      rwa [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rwa [himg] at hgr

/-- Finite-dimensional specialization of `isGreatest_inner_subdifferential_eq_dirDeriv` without an
explicit continuity assumption. -/
theorem isGreatest_inner_subdifferential_eq_dirDeriv_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) (x₀ h : H) :
    IsGreatest
      ((fun v : H ↦ ⟪v, h⟫_ℝ) '' TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₀)
      (VariationalAnalysis.dirDeriv f x₀ h) :=
  isGreatest_inner_subdifferential_eq_dirDeriv hf hf.locallyLipschitz.continuous.continuousAt h

/-- Clarke stationarity at local extrema: if `f : E → ℝ` attains a local minimum or local maximum
at `x₀` in a real seminormed space `E`, then `0` belongs to the Clarke generalized gradient
`VariationalAnalysis.clarkeSubdiff f x₀`. -/
theorem clarke_stationary_point_of_isLocalExtr {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E} (hextr : IsLocalExtr f x₀) :
    (0 : StrongDual ℝ E) ∈ VariationalAnalysis.clarkeSubdiff f x₀ :=
  VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalExtr hextr

/-- Equivalent formulation of Clarke regularity at `x₀`:
`VariationalAnalysis.IsClarkeRegularAt f x₀` holds iff the one-sided directional derivative exists
as a finite real number in every direction `h : E` and coincides with
`VariationalAnalysis.clarkeDirDeriv f x₀ h`. -/
theorem isClarkeRegularAt_iff_dirDeriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E}
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt f x₀) :
    VariationalAnalysis.IsClarkeRegularAt f x₀ ↔
      (∀ h : E, ∃ d : ℝ, VariationalAnalysis.HasDirDerivAt f d x₀ h) ∧
        ∀ h : E, VariationalAnalysis.clarkeDirDeriv f x₀ h =
          (VariationalAnalysis.dirDeriv f x₀ h : EReal) := by
  rw [VariationalAnalysis.isClarkeRegularAt_iff_of_isLocallyLipschitzAt hlip]
  constructor
  · intro hf
    exact ⟨fun h ↦ ⟨(hf h).choose, (hf h).choose_spec.1⟩,
      fun h ↦ (hf h).choose_spec.2.trans (by rw [(hf h).choose_spec.1.dirDeriv_eq])⟩
  · rintro ⟨hex, heq⟩ h
    obtain ⟨d, hd⟩ := hex h
    exact ⟨d, hd, by rw [heq h, hd.dirDeriv_eq]⟩

/-- Clarke regularity of convex locally Lipschitz functions: on a real normed space `E`, if
`f : E → ℝ` is convex on `Set.univ` and locally Lipschitz at `x₀`, then `f` is Clarke regular at
`x₀`. -/
theorem clarke_regular_of_convexOn_of_isLocallyLipschitzAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E} (hf : ConvexOn ℝ Set.univ f)
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt f x₀) :
    VariationalAnalysis.IsClarkeRegularAt f x₀ :=
  VariationalAnalysis.isClarkeRegularAt_of_convexOn_of_isLocallyLipschitzAt hf hlip

/-- Unconstrained global optimality via the weak subdifferential on a real seminormed space `E`:
when `f x₀` is finite, `(0, 0) ∈ VariationalAnalysis.weakSubdiff f x₀` iff `f` attains its global
minimum on `Set.univ` at `x₀`. -/
theorem zero_mem_weakSubdiff_iff_isMinOn {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x₀ : E} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) :
    ((0 : StrongDual ℝ E), (0 : ℝ)) ∈ VariationalAnalysis.weakSubdiff f x₀ ↔
      IsMinOn f Set.univ x₀ :=
  VariationalAnalysis.zero_mem_weakSubdiff_iff_isMinOn hbot htop

/-- Real-valued unconstrained global optimality via the weak subdifferential on a real seminormed
space `E`. -/
theorem zero_mem_weakSubdiff_coe_iff_isMinOn {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E} :
    ((0 : StrongDual ℝ E), (0 : ℝ)) ∈
        VariationalAnalysis.weakSubdiff (fun z ↦ (f z : EReal)) x₀ ↔
      IsMinOn f Set.univ x₀ := by
  rw [zero_mem_weakSubdiff_iff_isMinOn (f := fun z ↦ (f z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    isMinOn_univ_iff, isMinOn_univ_iff]
  simp_rw [EReal.coe_le_coe_iff]

/-- Unconstrained global optimality via the inner-product weak subdifferential on a real normed
inner product space `H`: when `f x₀` is finite, `(0, 0) ∈ VariationalAnalysis.innerWeakSubdiff f x₀`
iff `f` attains its global minimum on `Set.univ` at `x₀`. -/
theorem zero_mem_innerWeakSubdiff_iff_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x₀ : H} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) :
    ((0 : H), (0 : ℝ)) ∈ VariationalAnalysis.innerWeakSubdiff f x₀ ↔
      IsMinOn f Set.univ x₀ :=
  VariationalAnalysis.zero_mem_innerWeakSubdiff_iff_isMinOn hbot htop

/-- Real-valued unconstrained global optimality via the inner-product weak subdifferential on a real
normed inner product space `H`. -/
theorem zero_mem_innerWeakSubdiff_coe_iff_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {x₀ : H} :
    ((0 : H), (0 : ℝ)) ∈ VariationalAnalysis.innerWeakSubdiff (fun z ↦ (f z : EReal)) x₀ ↔
      IsMinOn f Set.univ x₀ := by
  rw [zero_mem_innerWeakSubdiff_iff_isMinOn (f := fun z ↦ (f z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    isMinOn_univ_iff, isMinOn_univ_iff]
  simp_rw [EReal.coe_le_coe_iff]

/-- Global optimality characterization via the radial epiderivative for a real-valued function
`f : E → ℝ`: `f` attains its global minimum on `Set.univ` at `x₀` iff
`0 ≤ radialEpideriv (fun z ↦ (f z : EReal)) x₀ h` for all `h` and
`radialEpideriv (fun z ↦ (f z : EReal)) x₀ 0 = 0`. -/
theorem forall_nonneg_radialEpideriv_iff_isMinOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → ℝ} {x₀ : E} :
    ((∀ h : E, (0 : EReal) ≤ VariationalAnalysis.radialEpideriv (fun z ↦ (f z : EReal)) x₀ h) ∧
        VariationalAnalysis.radialEpideriv (fun z ↦ (f z : EReal)) x₀ 0 = 0) ↔
      IsMinOn f Set.univ x₀ := by
  have hmin : IsMinOn (fun z ↦ (f z : EReal)) Set.univ x₀ ↔ IsMinOn f Set.univ x₀ := by
    simp_rw [isMinOn_univ_iff, EReal.coe_le_coe_iff]
  rw [← hmin, VariationalAnalysis.isMinOn_univ_iff_forall_nonneg_radialEpideriv
    (f := fun z ↦ (f z : EReal)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_antisymm ?_ (h 0)⟩⟩
  exact VariationalAnalysis.radialEpideriv_zero_right_le
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

/-- Extended-real global optimality characterization via the radial epiderivative for
`f : E → EReal` finite at `x₀`. -/
theorem forall_nonneg_radialEpideriv_iff_isMinOn_ereal {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → EReal} {x₀ : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) :
    ((∀ h : E, (0 : EReal) ≤ VariationalAnalysis.radialEpideriv f x₀ h) ∧
        VariationalAnalysis.radialEpideriv f x₀ 0 = 0) ↔
      IsMinOn f Set.univ x₀ := by
  rw [VariationalAnalysis.isMinOn_univ_iff_forall_nonneg_radialEpideriv hbot htop]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_antisymm ?_ (h 0)⟩⟩
  exact VariationalAnalysis.radialEpideriv_zero_right_le hbot htop

end Section1

/-! ### Section 2: Closed Radial Cones, Clarke Calculus, and Weak Subgradients -/

section Section2

section ClosedRadialCone

/-- Sequential characterization of `VariationalAnalysis.closedRadialCone S x₀` in a real
seminormed space `E`: `w ∈ closedRadialCone S x₀` iff there exist sequences `l n > 0` and
`y n ∈ S` with `l n • (y n - x₀) → w`. -/
theorem closedRadialCone_eq_seq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (x₀ : E) :
    VariationalAnalysis.closedRadialCone S x₀ =
      {w : E | ∃ (l : ℕ → ℝ) (y : ℕ → E),
        (∀ n, 0 < l n) ∧ (∀ n, y n ∈ S) ∧
          Tendsto (fun n ↦ l n • (y n - x₀)) atTop (𝓝 w)} := by
  ext w
  exact VariationalAnalysis.mem_closedRadialCone_iff_exists_seq

/-- Expression of the closed radial cone as the closure of the conic set generated by `S - {x₀}`
under nonnegative scaling. -/
theorem closedRadialCone_eq_closure_radialSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (S : Set E) (x₀ : E) :
    VariationalAnalysis.closedRadialCone S x₀ =
      closure {w : E | ∃ (c : ℝ) (y : E), 0 ≤ c ∧ y ∈ S ∧ w = c • (y - x₀)} :=
  VariationalAnalysis.closedRadialCone_def S x₀

/-- The radial set `{c • (y - x₀) | 0 ≤ c, y ∈ S}` is the smallest positively homogeneous cone
containing `{y - x₀ | y ∈ S}`. -/
theorem radialSet_eq_sInter_cones {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (x₀ : E) :
    {w : E | ∃ (c : ℝ) (y : E), 0 ≤ c ∧ y ∈ S ∧ w = c • (y - x₀)} =
      ⋂₀ {K : Set E |
        (∀ y ∈ S, y - x₀ ∈ K) ∧ ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃v : E⦄, v ∈ K → c • v ∈ K} := by
  ext w
  constructor
  · rintro ⟨c, y, hc, hy, rfl⟩ K ⟨hsub, hcone⟩
    exact hcone hc (hsub y hy)
  · intro hw
    refine hw {w : E | ∃ (c : ℝ) (y : E), 0 ≤ c ∧ y ∈ S ∧ w = c • (y - x₀)} ⟨?_, ?_⟩
    · intro y hy
      exact ⟨1, y, zero_le_one, hy, (one_smul ℝ (y - x₀)).symm⟩
    · rintro a ha _ ⟨c, y, hc, hy, rfl⟩
      exact ⟨a * c, y, mul_nonneg ha hc, hy, (mul_smul a c (y - x₀)).symm⟩

/-- The closed radial cone `VariationalAnalysis.closedRadialCone S x₀` equals the closure of the
smallest positively homogeneous cone containing `{y - x₀ | y ∈ S}`. -/
theorem closedRadialCone_eq_closure_sInter_cones {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (S : Set E) (x₀ : E) :
    VariationalAnalysis.closedRadialCone S x₀ =
      closure (⋂₀ {K : Set E |
        (∀ y ∈ S, y - x₀ ∈ K) ∧ ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃v : E⦄, v ∈ K → c • v ∈ K}) := by
  rw [closedRadialCone_eq_closure_radialSet, radialSet_eq_sInter_cones]

/-- For a convex set `S` with `x₀ ∈ S`, `VariationalAnalysis.closedRadialCone S x₀` coincides with
the closure of Mathlib's convex conic hull `ConvexCone.hull ℝ ((fun y ↦ y - x₀) '' S)`. -/
theorem closedRadialCone_eq_closure_convexConeHull_of_convex {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {S : Set E} (hS : Convex ℝ S) {x₀ : E} (hx₀ : x₀ ∈ S) :
    VariationalAnalysis.closedRadialCone S x₀ =
      closure (ConvexCone.hull ℝ ((fun y ↦ y - x₀) '' S) : Set E) := by
  have hconv : Convex ℝ ((fun y ↦ y - x₀) '' S) := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hS hy₁ hy₂ ha hb hab, ?_⟩
    calc
      a • y₁ + b • y₂ - x₀ = (a • y₁ + b • y₂) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (y₁ - x₀) + b • (y₂ - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [closedRadialCone_eq_closure_radialSet]
  congr 1
  ext w
  rw [SetLike.mem_coe, ConvexCone.mem_hull_of_convex hconv]
  constructor
  · rintro ⟨c, y, hc, hy, rfl⟩
    rcases hc.eq_or_lt with rfl | hc_pos
    · refine ⟨1, zero_lt_one, x₀ - x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
      simp
    · exact ⟨c, hc_pos, y - x₀, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, y, hr.le, hy, rfl⟩

end ClosedRadialCone

section ClarkeProperties

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive homogeneity for `c ≥ 0` of the real-valued Clarke directional derivative
`h ↦ (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal` under local Lipschitz continuity at
`x₀`. -/
theorem toReal_clarkeDirDeriv_smul_of_nonneg {f : E → ℝ} {x₀ : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x₀) {c : ℝ} (hc : 0 ≤ c) (h : E) :
    (VariationalAnalysis.clarkeDirDeriv f x₀ (c • h)).toReal =
      c * (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rcases hf with ⟨K, hK⟩
    conv_lhs =>
      rw [VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos f x₀ h hc_pos,
        ← hK.coe_toReal_clarkeDirDeriv h, ← EReal.coe_mul, EReal.toReal_coe]

/-- Convexity of the directional function `h ↦ (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal`
when `f : E → ℝ` is locally Lipschitz at `x₀`. -/
theorem convexOn_toReal_clarkeDirDeriv {f : E → ℝ} {x₀ : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x₀) :
    ConvexOn ℝ Set.univ (fun h ↦ (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal) := by
  rcases hf with ⟨K, hK⟩
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    (VariationalAnalysis.clarkeDirDeriv f x₀ (a • u + b • v)).toReal
        ≤ (VariationalAnalysis.clarkeDirDeriv f x₀ (a • u)).toReal +
          (VariationalAnalysis.clarkeDirDeriv f x₀ (b • v)).toReal :=
        hK.toReal_clarkeDirDeriv_add_le (a • u) (b • v)
    _ = a * (VariationalAnalysis.clarkeDirDeriv f x₀ u).toReal +
          b * (VariationalAnalysis.clarkeDirDeriv f x₀ v).toReal := by
        rw [toReal_clarkeDirDeriv_smul_of_nonneg ⟨K, hK⟩ ha u,
          toReal_clarkeDirDeriv_smul_of_nonneg ⟨K, hK⟩ hb v]

/-- Global `K`-Lipschitz continuity of `h ↦ (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal`
under `VariationalAnalysis.IsLocallyLipschitzWithAt K f x₀`. -/
theorem lipschitzWith_toReal_clarkeDirDeriv {K : ℝ} {f : E → ℝ} {x₀ : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzWithAt K f x₀) :
    LipschitzWith K.toNNReal (fun h ↦ (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v w
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hf.nonneg]
  exact hf.abs_toReal_clarkeDirDeriv_sub_le v w

/-- Upper semicontinuity of `h ↦ (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal` when
`f : E → ℝ` is locally Lipschitz at `x₀`. -/
theorem upperSemicontinuous_toReal_clarkeDirDeriv {f : E → ℝ} {x₀ : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x₀) :
    UpperSemicontinuous (fun h ↦ (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal) := by
  rcases hf with ⟨_, hK⟩
  exact (lipschitzWith_toReal_clarkeDirDeriv hK).continuous.upperSemicontinuous

/-- Upper semicontinuity of `h ↦ VariationalAnalysis.clarkeDirDeriv f x₀ h` in `EReal` when
`f : E → ℝ` is locally Lipschitz at `x₀`. -/
theorem upperSemicontinuous_clarkeDirDeriv {f : E → ℝ} {x₀ : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x₀) :
    UpperSemicontinuous (VariationalAnalysis.clarkeDirDeriv f x₀) := by
  rcases hf with ⟨K, hK⟩
  have hcont : Continuous (VariationalAnalysis.clarkeDirDeriv f x₀) := by
    have heq : VariationalAnalysis.clarkeDirDeriv f x₀ =
        fun h ↦ ((VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal : EReal) := by
      ext h
      exact (hK.coe_toReal_clarkeDirDeriv h).symm
    rw [heq]
    exact continuous_coe_real_ereal.comp (lipschitzWith_toReal_clarkeDirDeriv hK).continuous
  exact hcont.upperSemicontinuous

/-- Bundled analytical properties of `VariationalAnalysis.clarkeDirDeriv f x₀` under
`VariationalAnalysis.IsLocallyLipschitzWithAt K f x₀` on a real seminormed (in particular Banach)
space `E`: finiteness, positive homogeneity, subadditivity, convexity, `K`-Lipschitz continuity,
and upper semicontinuity. -/
theorem clarkeDirDeriv_properties_of_isLocallyLipschitzWithAt {K : ℝ} {f : E → ℝ} {x₀ : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzWithAt K f x₀) :
    (∀ h : E, VariationalAnalysis.clarkeDirDeriv f x₀ h ≠ ⊥ ∧
        VariationalAnalysis.clarkeDirDeriv f x₀ h ≠ ⊤) ∧
      (∀ (c : ℝ) (h : E), 0 ≤ c →
        (VariationalAnalysis.clarkeDirDeriv f x₀ (c • h)).toReal =
          c * (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal) ∧
      (∀ v w : E, (VariationalAnalysis.clarkeDirDeriv f x₀ (v + w)).toReal ≤
        (VariationalAnalysis.clarkeDirDeriv f x₀ v).toReal +
          (VariationalAnalysis.clarkeDirDeriv f x₀ w).toReal) ∧
      ConvexOn ℝ Set.univ (fun h ↦ (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal) ∧
      LipschitzWith K.toNNReal (fun h ↦ (VariationalAnalysis.clarkeDirDeriv f x₀ h).toReal) ∧
      UpperSemicontinuous (VariationalAnalysis.clarkeDirDeriv f x₀) :=
  ⟨fun h ↦ ⟨hf.clarkeDirDeriv_ne_bot h, hf.clarkeDirDeriv_ne_top h⟩,
    fun _ h hc ↦ toReal_clarkeDirDeriv_smul_of_nonneg hf.isLocallyLipschitzAt hc h,
    fun v w ↦ hf.toReal_clarkeDirDeriv_add_le v w,
    convexOn_toReal_clarkeDirDeriv hf.isLocallyLipschitzAt,
    lipschitzWith_toReal_clarkeDirDeriv hf,
    upperSemicontinuous_clarkeDirDeriv hf.isLocallyLipschitzAt⟩

/-- Bundled structural properties of `VariationalAnalysis.clarkeSubdiff f x₀` for a locally
Lipschitz function `f : E → ℝ` on a real seminormed (in particular Banach) space `E`:
norm-closedness, convexity, nonemptiness, and Hahn–Banach directional support representation. -/
theorem clarkeSubdiff_properties_of_isLocallyLipschitzAt {f : E → ℝ} {x₀ : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x₀) :
    IsClosed (VariationalAnalysis.clarkeSubdiff f x₀) ∧
      Convex ℝ (VariationalAnalysis.clarkeSubdiff f x₀) ∧
      (VariationalAnalysis.clarkeSubdiff f x₀).Nonempty ∧
      ∀ v : E, VariationalAnalysis.clarkeDirDeriv f x₀ v =
        ⨆ ξ ∈ VariationalAnalysis.clarkeSubdiff f x₀, (ξ v : EReal) := by
  rcases hf with ⟨K, hK⟩
  exact ⟨VariationalAnalysis.isClosed_clarkeSubdiff f x₀,
    VariationalAnalysis.convex_clarkeSubdiff f x₀,
    hK.nonempty_clarkeSubdiff,
    fun v ↦ hK.clarkeDirDeriv_eq_iSup v⟩

end ClarkeProperties

section RadialEpiderivExistenceAndHomogeneity

/-- Kasimbeyli's existence criterion for the radial epiderivative on a subset `S : Set E`: if
`x₀ ∈ S`, `f` is never `⊥` on `S`, `f x₀ ≠ ⊤`, and the closed radial cone to the epigraph of the
`⊤`-extension `fS := fun x ↦ if x ∈ S then f x else ⊤` at `(x₀, (f x₀).toReal)` is sandwiched
between the epigraphs of two real-valued functions `g₁, g₂ : E → ℝ`, then `fS` is radially
epidifferentiable at `x₀` and `radialEpideriv fS x₀ h` is given by the real infimum over heights
`y : ℝ` with `(h, y)` in that closed radial cone. -/
theorem kasimbeyli_radialEpideriv_existence {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set E} [DecidablePred (· ∈ S)] {f : E → EReal} {x₀ : E}
    (hx₀ : x₀ ∈ S) (h_ne_bot : ∀ x ∈ S, f x ≠ ⊥) (hf₀_top : f x₀ ≠ ⊤)
    {g₁ g₂ : E → ℝ}
    (h₁ : VariationalAnalysis.epigraph (fun x ↦ (g₁ x : EReal)) ⊆
      VariationalAnalysis.closedRadialCone
        (VariationalAnalysis.epigraph (fun x ↦ if x ∈ S then f x else ⊤))
        (x₀, (f x₀).toReal))
    (h₂ : VariationalAnalysis.closedRadialCone
        (VariationalAnalysis.epigraph (fun x ↦ if x ∈ S then f x else ⊤))
        (x₀, (f x₀).toReal) ⊆
      VariationalAnalysis.epigraph (fun x ↦ (g₂ x : EReal))) :
    VariationalAnalysis.IsRadiallyEpidifferentiableAt
        (fun x ↦ if x ∈ S then f x else ⊤) x₀ ∧
      ∀ h : E,
        VariationalAnalysis.radialEpideriv (fun x ↦ if x ∈ S then f x else ⊤) x₀ h =
          ((sInf {y : ℝ | (h, y) ∈ VariationalAnalysis.closedRadialCone
            (VariationalAnalysis.epigraph (fun x ↦ if x ∈ S then f x else ⊤))
            (x₀, (f x₀).toReal)} : ℝ) : EReal) := by
  let fS : E → EReal := fun x ↦ if x ∈ S then f x else ⊤
  have hfS_x₀ : fS x₀ = f x₀ := ite_eq_left hx₀
  have hbot : fS x₀ ≠ ⊥ := hfS_x₀ ▸ h_ne_bot x₀ hx₀
  have htop : fS x₀ ≠ ⊤ := hfS_x₀ ▸ hf₀_top
  have h₁' : VariationalAnalysis.epigraph (fun x ↦ (g₁ x : EReal)) ⊆
      VariationalAnalysis.closedRadialCone
        (VariationalAnalysis.epigraph fS) (x₀, (fS x₀).toReal) := by
    simpa only [fS, hfS_x₀] using h₁
  have h₂' : VariationalAnalysis.closedRadialCone
      (VariationalAnalysis.epigraph fS) (x₀, (fS x₀).toReal) ⊆
      VariationalAnalysis.epigraph (fun x ↦ (g₂ x : EReal)) := by
    simpa only [fS, hfS_x₀] using h₂
  refine ⟨VariationalAnalysis.isRadiallyEpidifferentiableAt_of_epigraph_sandwich hbot htop h₁' h₂',
    fun h ↦ ?_⟩
  simpa only [fS, hfS_x₀] using
    VariationalAnalysis.radialEpideriv_eq_sInf_of_epigraph_sandwich hbot htop h₁' h₂' h

/-- Positive homogeneity of the radial epiderivative in the direction variable: for `0 < c`,
`radialEpideriv f x₀ (c • h) = (c : EReal) * radialEpideriv f x₀ h`. -/
theorem radialEpideriv_pos_homog {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousConstSMul ℝ E] (f : E → EReal) (x₀ h : E)
    {c : ℝ} (hc : 0 < c) :
    VariationalAnalysis.radialEpideriv f x₀ (c • h) =
      (c : EReal) * VariationalAnalysis.radialEpideriv f x₀ h :=
  VariationalAnalysis.radialEpideriv_smul_of_pos f x₀ h hc

/-- Real-valued specialization of positive homogeneity of `VariationalAnalysis.radialEpideriv`. -/
theorem radialEpideriv_coe_pos_homog {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousConstSMul ℝ E] (f : E → ℝ) (x₀ h : E)
    {c : ℝ} (hc : 0 < c) :
    VariationalAnalysis.radialEpideriv (fun z ↦ (f z : EReal)) x₀ (c • h) =
      (c : EReal) * VariationalAnalysis.radialEpideriv (fun z ↦ (f z : EReal)) x₀ h :=
  radialEpideriv_pos_homog (fun z ↦ (f z : EReal)) x₀ h hc

end RadialEpiderivExistenceAndHomogeneity

section ConicSupport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Conic support characterization of the inner-product weak subdifferential: at a finite point
`f x₀`, `(v, c) ∈ VariationalAnalysis.innerWeakSubdiff f x₀` iff `0 ≤ c`, `epigraph f ⊆ epigraph g`,
and `(x₀, (f x₀).toReal) ∈ closure (epigraph f) ∩ {(x, y) | g x = y}`, where
`g := VariationalAnalysis.innerConicSupportFun x₀ (f x₀).toReal v c`. -/
theorem mem_innerWeakSubdiff_iff_epigraph_subset {f : H → EReal} {x₀ : H}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) {v : H} {c : ℝ} :
    (v, c) ∈ VariationalAnalysis.innerWeakSubdiff f x₀ ↔
      0 ≤ c ∧
        VariationalAnalysis.epigraph f ⊆
          VariationalAnalysis.epigraph
            (fun x ↦ (VariationalAnalysis.innerConicSupportFun x₀ (f x₀).toReal v c x : EReal)) ∧
        (x₀, (f x₀).toReal) ∈
          closure (VariationalAnalysis.epigraph f) ∩
            {p : H × ℝ |
              VariationalAnalysis.innerConicSupportFun x₀ (f x₀).toReal v c p.1 = p.2} := by
  rw [VariationalAnalysis.mem_innerWeakSubdiff_iff_toDual,
    VariationalAnalysis.mem_weakSubdiff_iff_epigraph_subset hbot htop]
  simp only [VariationalAnalysis.innerConicSupportFun_eq_conicSupportFun]
  have hgraph :
      Set.graphOn
          (VariationalAnalysis.conicSupportFun x₀ (f x₀).toReal (innerSL ℝ v) c) Set.univ =
        {p : H × ℝ |
          VariationalAnalysis.conicSupportFun x₀ (f x₀).toReal (innerSL ℝ v) c p.1 = p.2} := by
    ext ⟨x, y⟩
    simp [Set.graphOn]
  rw [hgraph]

/-- Real-valued conic support characterization of `VariationalAnalysis.innerWeakSubdiff`. -/
theorem mem_innerWeakSubdiff_coe_iff_epigraph_subset {f : H → ℝ} {x₀ : H} {v : H} {c : ℝ} :
    (v, c) ∈ VariationalAnalysis.innerWeakSubdiff (fun z ↦ (f z : EReal)) x₀ ↔
      0 ≤ c ∧
        VariationalAnalysis.epigraph (fun z ↦ (f z : EReal)) ⊆
          VariationalAnalysis.epigraph
            (fun x ↦ (VariationalAnalysis.innerConicSupportFun x₀ (f x₀) v c x : EReal)) ∧
        (x₀, f x₀) ∈
          closure (VariationalAnalysis.epigraph (fun z ↦ (f z : EReal))) ∩
            {p : H × ℝ | VariationalAnalysis.innerConicSupportFun x₀ (f x₀) v c p.1 = p.2} := by
  simpa only [EReal.toReal_coe] using
    mem_innerWeakSubdiff_iff_epigraph_subset (f := fun z ↦ (f z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

/-- Continuity of the inner-product conic support function
`VariationalAnalysis.innerConicSupportFun`. -/
theorem continuous_innerConicSupportFun (x₀ : H) (y₀ : ℝ) (v : H) (c : ℝ) :
    Continuous (VariationalAnalysis.innerConicSupportFun x₀ y₀ v c) :=
  VariationalAnalysis.continuous_conicSupportFun x₀ y₀ (innerSL ℝ v) c

/-- When `0 ≤ c`, `VariationalAnalysis.innerConicSupportFun x₀ y₀ v c` is concave on `H`. -/
theorem concaveOn_innerConicSupportFun (x₀ : H) (y₀ : ℝ) (v : H) {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ Set.univ (VariationalAnalysis.innerConicSupportFun x₀ y₀ v c) :=
  VariationalAnalysis.concaveOn_conicSupportFun x₀ y₀ (innerSL ℝ v) hc

/-- For `0 ≤ c`, the translated hypograph
`{p : H × ℝ | p.2 + y₀ ≤ VariationalAnalysis.innerConicSupportFun x₀ y₀ v c (p.1 + x₀)}` of the
conic support function is a closed convex cone in `H × ℝ` (equivalently, the hypograph of
`innerConicSupportFun x₀ y₀ v c` is a closed convex cone with vertex at `(x₀, y₀)`). -/
theorem hypograph_innerConicSupportFun_cone_properties (x₀ : H) (y₀ : ℝ) (v : H) {c : ℝ}
    (hc : 0 ≤ c) :
    let K : Set (H × ℝ) :=
      {p : H × ℝ | p.2 + y₀ ≤ VariationalAnalysis.innerConicSupportFun x₀ y₀ v c (p.1 + x₀)}
    IsClosed K ∧ Convex ℝ K ∧ (∀ p ∈ K, ∀ t : ℝ, 0 ≤ t → t • p ∈ K) := by
  intro K
  have hmem_iff : ∀ p : H × ℝ, p ∈ K ↔ p.2 ≤ ⟪v, p.1⟫_ℝ - c * ‖p.1‖ := fun p ↦ by
    simp only [K, mem_ofPred_eq, VariationalAnalysis.innerConicSupportFun_apply,
      add_sub_cancel_right]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · have hK_eq : K = {p : H × ℝ | p.2 ≤ ⟪v, p.1⟫_ℝ - c * ‖p.1‖} := by
      ext p; exact hmem_iff p
    rw [hK_eq]
    exact isClosed_le continuous_snd
      (((innerSL ℝ v).continuous.comp continuous_fst).sub
        (continuous_const.mul continuous_fst.norm))
  · rintro ⟨x₁, α₁⟩ h₁ ⟨x₂, α₂⟩ h₂ a b ha hb hab
    rw [hmem_iff] at h₁ h₂ ⊢
    change a * α₁ + b * α₂ ≤ ⟪v, a • x₁ + b • x₂⟫_ℝ - c * ‖a • x₁ + b • x₂‖
    have hnorm : ‖a • x₁ + b • x₂‖ ≤ a * ‖x₁‖ + b * ‖x₂‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hnorm hc]
  · rintro ⟨x, α⟩ hx t ht
    rw [hmem_iff] at hx ⊢
    change t * α ≤ ⟪v, t • x⟫_ℝ - c * ‖t • x‖
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht]
    nlinarith

end ConicSupport

section WeakSubdiffExistence

/-- Existence of a weak subgradient at `0` for positively homogeneous functionals bounded below on a
neighborhood of `0` in a real seminormed space `E`. -/
theorem weakly_subdifferentiable_of_posHom_bddBelow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} (hf0 : f 0 = 0)
    (hhom : ∀ (x : E) {t : ℝ}, 0 < t → f (t • x) = (t : EReal) * f x)
    (hbdd : ∃ U ∈ 𝓝 (0 : E), ∃ M : ℝ, ∀ u ∈ U, (M : EReal) ≤ f u) :
    (VariationalAnalysis.weakSubdiff f 0).Nonempty :=
  VariationalAnalysis.nonempty_weakSubdiff_zero_of_posHom_bddBelow hf0 hhom hbdd

/-- Real-valued specialization of `weakly_subdifferentiable_of_posHom_bddBelow` where `f 0 = 0`
follows automatically from positive homogeneity. -/
theorem weakly_subdifferentiable_coe_of_posHom_bddBelow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ}
    (hhom : ∀ (x : E) {t : ℝ}, 0 < t → f (t • x) = t * f x)
    (hbdd : ∃ U ∈ 𝓝 (0 : E), ∃ M : ℝ, ∀ u ∈ U, M ≤ f u) :
    (VariationalAnalysis.weakSubdiff (fun z ↦ (f z : EReal)) 0).Nonempty := by
  have hf0 : f 0 = 0 := by
    have h2 := hhom 0 zero_lt_two
    rw [smul_zero] at h2
    linarith
  refine weakly_subdifferentiable_of_posHom_bddBelow (by simp [hf0])
    (fun x t ht ↦ by rw [hhom x ht, EReal.coe_mul]) ?_
  rcases hbdd with ⟨U, hU, M, hM⟩
  exact ⟨U, hU, M, fun u hu ↦ EReal.coe_le_coe_iff.mpr (hM u hu)⟩

/-- Cone-restricted existence of a weak subgradient at `0`: on a cone `S` (`0 ∈ S` and
`t • x ∈ S` for `x ∈ S`, `t > 0`), if `f 0 = 0`, `f` is positively homogeneous on `S`, and `f` is
bounded below on `S ∩ U` for some `U ∈ 𝓝 0`, then `fun x ↦ if x ∈ S then f x else ⊤` has nonempty
weak subdifferential at `0`. -/
theorem weakly_subdifferentiable_on_of_posHom_bddBelow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} [DecidablePred (· ∈ S)] {f : E → EReal}
    (h0S : (0 : E) ∈ S) (hcone : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t • x ∈ S)
    (hf0 : f 0 = 0) (hhom : ∀ x ∈ S, ∀ t : ℝ, 0 < t → f (t • x) = (t : EReal) * f x)
    (hbdd : ∃ U ∈ 𝓝 (0 : E), ∃ M : ℝ, ∀ u ∈ S ∩ U, (M : EReal) ≤ f u) :
    (VariationalAnalysis.weakSubdiff (fun x ↦ if x ∈ S then f x else ⊤) 0).Nonempty :=
  VariationalAnalysis.nonempty_weakSubdiff_zero_of_posHom_bddBelow_on h0S hcone hf0 hhom hbdd

/-- Inner-product space version of `weakly_subdifferentiable_of_posHom_bddBelow`. -/
theorem innerWeakly_subdifferentiable_of_posHom_bddBelow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hf0 : f 0 = 0)
    (hhom : ∀ (x : H) {t : ℝ}, 0 < t → f (t • x) = (t : EReal) * f x)
    (hbdd : ∃ U ∈ 𝓝 (0 : H), ∃ M : ℝ, ∀ u ∈ U, (M : EReal) ≤ f u) :
    (VariationalAnalysis.innerWeakSubdiff f 0).Nonempty :=
  VariationalAnalysis.nonempty_innerWeakSubdiff_zero_of_posHom_bddBelow hf0 hhom hbdd

/-- Cone-restricted inner-product space version of `weakly_subdifferentiable_on_of_posHom_bddBelow`.
-/
theorem innerWeakly_subdifferentiable_on_of_posHom_bddBelow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} [DecidablePred (· ∈ S)] {f : H → EReal}
    (h0S : (0 : H) ∈ S) (hcone : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t • x ∈ S)
    (hf0 : f 0 = 0) (hhom : ∀ x ∈ S, ∀ t : ℝ, 0 < t → f (t • x) = (t : EReal) * f x)
    (hbdd : ∃ U ∈ 𝓝 (0 : H), ∃ M : ℝ, ∀ u ∈ S ∩ U, (M : EReal) ≤ f u) :
    (VariationalAnalysis.innerWeakSubdiff (fun x ↦ if x ∈ S then f x else ⊤) 0).Nonempty := by
  obtain ⟨⟨ξ, c⟩, hbot, htop, hc, hle⟩ :=
    weakly_subdifferentiable_on_of_posHom_bddBelow h0S hcone hf0 hhom hbdd
  refine ⟨((0 : H), ‖ξ‖ + c), hbot, htop, add_nonneg (norm_nonneg _) hc, fun x ↦ ?_⟩
  simp only [sub_zero, inner_zero_left, add_zero]
  have hxi : -(‖ξ‖ * ‖x‖) ≤ ξ x := by linarith [(abs_le.mp (ξ.le_opNorm x)).1]
  have hsub :
      ((((if (0 : H) ∈ S then f 0 else ⊤).toReal - (‖ξ‖ + c) * ‖x‖ : ℝ) : EReal)) ≤
        ((((if (0 : H) ∈ S then f 0 else ⊤).toReal + ξ x - c * ‖x‖ : ℝ) : EReal)) :=
    EReal.coe_le_coe_iff.mpr (by nlinarith [norm_nonneg x])
  exact hsub.trans (by simpa only [sub_zero] using hle x)

end WeakSubdiffExistence

end Section2

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Intended-domain witness for `kasimbeyli_radialEpideriv_existence`: `x ↦ |x|` on `ℝ` at `0`
satisfies the epigraph-sandwich criterion with `g₁ = g₂ = abs`. -/
theorem kasimbeyli_radialEpideriv_existence_abs_zero_witness :
    VariationalAnalysis.IsRadiallyEpidifferentiableAt (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 ∧
      ∀ h : ℝ,
        VariationalAnalysis.radialEpideriv (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 h =
          ((|h| : ℝ) : EReal) := by
  have hepi_eq :
      VariationalAnalysis.epigraph (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) =
        VariationalAnalysis.closedRadialCone
          (VariationalAnalysis.epigraph (fun x : ℝ ↦ ((|x| : ℝ) : EReal))) (0, 0) := by
    have hrad : VariationalAnalysis.radialEpideriv (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 =
        fun h : ℝ ↦ ((|h| : ℝ) : EReal) :=
      funext VariationalAnalysis.radialEpideriv_abs_zero
    conv_lhs => rw [← hrad]
    simpa only [EReal.toReal_coe, abs_zero] using
      (VariationalAnalysis.epigraph_radialEpideriv_eq_closedRadialCone
        (f := fun x : ℝ ↦ ((|x| : ℝ) : EReal)) (x₀ := 0)
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _))
  have hkas := kasimbeyli_radialEpideriv_existence (S := Set.univ)
    (f := fun x : ℝ ↦ ((|x| : ℝ) : EReal)) (x₀ := 0) (Set.mem_univ 0)
    (fun _ _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) (g₁ := abs) (g₂ := abs)
    (by
      intro p hp
      simpa only [mem_univ, ↓reduceIte, EReal.toReal_coe, abs_zero] using hepi_eq ▸ hp)
    (by
      intro p hp
      simp only [mem_univ, ↓reduceIte, EReal.toReal_coe, abs_zero] at hp
      exact hepi_eq ▸ hp)
  refine ⟨by simpa using hkas.1, fun h ↦ ?_⟩
  have h2 := hkas.2 h
  simp only [mem_univ, ↓reduceIte, EReal.toReal_coe, abs_zero] at h2
  rw [h2, ← hepi_eq]
  have hset : {y : ℝ | (h, y) ∈ VariationalAnalysis.epigraph (fun x : ℝ ↦ ((|x| : ℝ) : EReal))} =
      Set.Ici |h| := by
    ext y
    simp [VariationalAnalysis.mem_epigraph_iff]
  rw [hset, csInf_Ici]

/-- Witness for `clarke_regular_of_convexOn_of_isLocallyLipschitzAt`: `x ↦ ‖x‖` on
`EuclideanSpace ℝ (Fin 2)` is convex, locally Lipschitz at `0`, and Clarke regular at `0`. -/
theorem clarke_regular_norm_euclidean_zero_witness :
    VariationalAnalysis.IsClarkeRegularAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 := by
  have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) :=
    convexOn_norm convex_univ
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 :=
    (VariationalAnalysis.isLocallyLipschitzWithAt_norm
      (0 : EuclideanSpace ℝ (Fin 2))).isLocallyLipschitzAt
  exact clarke_regular_of_convexOn_of_isLocallyLipschitzAt hconv hlip

/-- Intended-domain witness on `EuclideanSpace ℝ (Fin 2)` for convex optimality and directional
support formulas: `x ↦ ‖x‖ ^ 2` satisfies the gradient inequality at `e₀`, `0` minimizes
`x ↦ ‖x‖` on the unit ball via Pshenichnyi–Rockafellar optimality, and `dirDeriv` of
`x ↦ ‖x‖` at `0` along `e₀` is realized as the maximum over subgradients. -/
theorem convex_dirDeriv_max_subgradient_euclidean_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    (∀ x : EuclideanSpace ℝ (Fin 2), ⟪gradient g e₀, x - e₀⟫_ℝ ≤ g x - g e₀) ∧
      (∃ v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (h z : EReal)) 0,
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ ⟪v, x - 0⟫_ℝ) ∧
      IsGreatest
        ((fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, e₀⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (fun z ↦ (h z : EReal)) 0)
        (VariationalAnalysis.dirDeriv h 0 e₀) := by
  intro e₀ g h
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    have hdiff : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
    rw [norm_sub_sq_real] at hdiff
    have heq :
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
          ((a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2) =
        a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by
      calc
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
            ((a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2)
            = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 -
                ((a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2) := by
                rw [hab, mul_one, mul_one]
        _ = a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by ring
    linarith
  have hg_diff : DifferentiableAt ℝ g e₀ := by
    have hdiff : HasFDerivAt g ((2 : ℝ) • innerSL ℝ e₀) e₀ := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hsq : g (e₀ + y) - g e₀ - ((2 : ℝ) • innerSL ℝ e₀) y = ‖y‖ ^ 2 := by
        simp only [g, smul_apply, smul_eq_mul, innerSL_apply_apply]
        rw [norm_add_sq_real]
        ring
      rw [hsq, Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg y)
    exact hdiff.differentiableAt
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪gradient g e₀, x - e₀⟫_ℝ ≤ g x - g e₀ :=
    (convexOn_gradient_sub_le hg_conv hg_diff).1
  have hh_conv : ConvexOn ℝ Set.univ h := convexOn_norm convex_univ
  have hmin : IsMinOn h (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 := by
    intro x _
    simp [h]
  have h2 :=
    (pshenichnyi_rockafellar_opt_cond_finiteDimensional
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hh_conv
      (Metric.mem_closedBall_self zero_le_one)).mp hmin
  have h3 := isGreatest_inner_subdifferential_eq_dirDeriv_finiteDimensional hh_conv 0 e₀
  exact ⟨h1, h2, h3⟩

end Witnesses

end Papers.arxiv_2209_02118
