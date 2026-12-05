module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v1), https://arxiv.org/abs/2211.03627v1, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2211_03627.GeneralizedRitz

/-!
# Ultraweak Variational Formulation, Adjoint Ritz Method, and Graph-Norm Discrepancy

Formalization of Section 2.4(c) and the ultraweak case and
three-formulation consistency of Example 1 of Carlos Uriarte, David
Pardo, Ignacio Muga, and Judit Muñoz-Matute, *A Deep Double Ritz Method (D²RM) for solving Partial
Differential Equations using Neural Networks* (`arXiv:2211.03627v1`,
`main.tex`, lines 263–288):

1. **Ultraweak formulation and formal adjoint pairing**: `ultraweakBilin A' u v := ⟪u, A' v⟫_ℝ`,
   `adjointRitzFunctional A' l v := (1 / 2) * ‖A' v‖ ^ 2 - l v`, formal adjoint pairing with
   `strongBilin`, and closed-graph extension on `OperatorGraphHilbert`.
2. **Test-space graph-norm statement discrepancy**: abstract obstruction `ne_of_graph_norm_inner_eq`
   and concrete 1D Dirichlet Laplacian counterexamples on `DirichletH2` (full `H²` norm) and
   `DirichletH2OpGraph` (operator graph norm `⟪u, v⟫_{L²} + ⟪-u'', -v''⟫_{L²}`) at
   `u₀ = dirichletSineL2 0`.
3. **Repaired Adjoint Ritz theorem and 1D Poisson consistency**: under the adjoint-operator inner
   product `⟪v₁, v₂⟫ = ⟪A' v₁, A' v₂⟫` and `DenseRange A'`, `A' (T u) = u`, `T u*` uniquely
   minimizes `adjointRitzFunctional`, and post-processing `A' v* = u*` recovers `pgSolution` (with a
   counterexample showing sharpness of `DenseRange A'`), instantiated on `DirichletH2Lap` and
   establishing `L²(0, 1)` agreement of the strong, weak, and ultraweak 1D Poisson solutions.

## Main declarations

- `ultraweakBilin`, `adjointRitzFunctional`, `strongBilin_eq_ultraweakBilin_of_isFormalAdjoint`,
  `OperatorGraphHilbert.strongBilin_opL_eq_ultraweakBilin_of_isFormalAdjoint`,
  `isFormalAdjoint_negSecondDerivPMap`.
- `ne_of_graph_norm_inner_eq`, `erratum1_dirichletH2_counterexample`,
  `erratum1_dirichletH2OpGraph_counterexample`.
- `map_trialToTest_ultraweakBilin_of_inner_eq`, `isMinOn_adjointRitzFunctional_iff`,
  `existsUnique_isMinOn_adjointRitzFunctional`,
  `pgSolution_eq_map_of_isMinOn_adjointRitzFunctional`,
  `exists_isometry_not_denseRange_ultraweak_fails`.
- `ultraweakPoissonBilin`, `ultraweakPoissonForcing`, `ultraweakPoisson_adjointRitz_solution`,
  `poisson1D_strong_weak_ultraweak_agree`.

## Source correspondence

- `main.tex`, Section 2.4(c) (`\label{adjoint_minimization}`, lines
  263–269) and Example 1(3) (`\label{Poisson's Equation}`, lines 284–288).

## Formalization Notes

- Section 2.4(c) (lines 263–268) states that endowing `V := D(A')` with the graph norm yields
  `A' (T u) = u` and `T u* = arg min_{v ∈ V} F'(v)`. Both fail under the `H²` Sobolev norm
  (`erratum1_dirichletH2_counterexample`) and under the operator graph norm
  (`erratum1_dirichletH2OpGraph_counterexample`); endowing `V` with the homogeneous adjoint-operator
  inner product `⟪v₁, v₂⟫_V = ⟪A' v₁, A' v₂⟫_{L²}` (as in Example 1(3)) together with
  `DenseRange A'` restores both claims (`map_trialToTest_ultraweakBilin_of_inner_eq`,
  `isMinOn_adjointRitzFunctional_iff`).
-/

public section
noncomputable section
namespace Papers.arxiv_2211_03627

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 3. Ultraweak Formulation, Adjoint Ritz Method, and Erratum 1 (Section 2.4(c)) -/

section UltraweakAndAdjointRitz
section UltraweakDefs
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
/-- The ultraweak variational bilinear form `b(u, v) := ⟪u, A' v⟫_ℝ` for `A' : V →L[ℝ] U`. -/
def ultraweakBilin (A' : V →L[ℝ] U) : U →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).bilinearComp (ContinuousLinearMap.id ℝ U) A'
lemma ultraweakBilin_def (A' : V →L[ℝ] U) : ultraweakBilin A' =
    (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).bilinearComp (ContinuousLinearMap.id ℝ U) A' := by rfl
@[simp, grind =] lemma ultraweakBilin_apply (A' : V →L[ℝ] U) (u : U) (v : V) :
    ultraweakBilin A' u v = ⟪u, A' v⟫_ℝ := by rfl
/-- Transposing `ultraweakBilin A'` recovers `strongBilin A'`. -/
theorem ultraweakBilin_flip (A' : V →L[ℝ] U) : (ultraweakBilin A').flip = strongBilin A' := by
  ext v u; change ultraweakBilin A' u v = strongBilin A' v u
  rw [ultraweakBilin_apply, strongBilin_apply, real_inner_comm]
/-- The Adjoint Ritz quadratic functional `F'(v) := (1 / 2) * ‖A' v‖ ^ 2 - l v`. -/
def adjointRitzFunctional (A' : V →L[ℝ] U) (l : StrongDual ℝ V) (v : V) : ℝ :=
  (1 / 2 : ℝ) * ‖A' v‖ ^ 2 - l v
lemma adjointRitzFunctional_def (A' : V →L[ℝ] U) (l : StrongDual ℝ V) (v : V) :
    adjointRitzFunctional A' l v = (1 / 2 : ℝ) * ‖A' v‖ ^ 2 - l v := by rfl
/-- Connection between `adjointRitzFunctional` and `ContinuousLinearMap.dirichletEnergy`. -/
theorem adjointRitzFunctional_eq_dirichletEnergy (A' : V →L[ℝ] U) (l : StrongDual ℝ V) (v : V) :
    adjointRitzFunctional A' l v =
      ((innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).bilinearComp A' A').dirichletEnergy l v := by
  rw [adjointRitzFunctional_def, ContinuousLinearMap.dirichletEnergy_def,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
/-- Exact quadratic identity for `adjointRitzFunctional A' l` around `v_lap` solving
`∀ v, ⟪A' v_lap, A' v⟫_ℝ = l v`. -/
theorem adjointRitzFunctional_sub_eq_sq {A' : V →L[ℝ] U} {l : StrongDual ℝ V} {v_lap : V}
    (hv : ∀ v : V, ⟪A' v_lap, A' v⟫_ℝ = l v) (v : V) :
    adjointRitzFunctional A' l v - (-(1 / 2 : ℝ) * ‖A' v_lap‖ ^ 2) =
      (1 / 2 : ℝ) * ‖A' v - A' v_lap‖ ^ 2 := by
  rw [adjointRitzFunctional_def, ← hv v, real_inner_comm (A' v) (A' v_lap), norm_sub_sq_real]; ring
/-- Minimizer characterization for `adjointRitzFunctional A' l` when `A'` is injective and
`∀ v, ⟪A' v_lap, A' v⟫_ℝ = l v`. -/
theorem isMinOn_adjointRitzFunctional_of_injective {A' : V →L[ℝ] U}
    (hinj : Function.Injective A') {l : StrongDual ℝ V} {v_lap : V}
    (hv : ∀ v : V, ⟪A' v_lap, A' v⟫_ℝ = l v) (v : V) :
    IsMinOn (adjointRitzFunctional A' l) Set.univ v ↔ v = v_lap := by
  have hval : adjointRitzFunctional A' l v_lap = -(1 / 2 : ℝ) * ‖A' v_lap‖ ^ 2 := by
    have h := adjointRitzFunctional_sub_eq_sq hv v_lap
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at h; linarith
  constructor
  · intro hmin; have hsub := adjointRitzFunctional_sub_eq_sq hv v
    have hle : adjointRitzFunctional A' l v ≤ adjointRitzFunctional A' l v_lap :=
      hmin (Set.mem_univ v_lap)
    have hsq : ‖A' v - A' v_lap‖ ^ 2 ≤ 0 := by linarith
    exact hinj (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hsq (sq_nonneg _)))))
  · intro hveq w _; change adjointRitzFunctional A' l v ≤ adjointRitzFunctional A' l w
    rw [hveq, hval]; have hsub := adjointRitzFunctional_sub_eq_sq hv w
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖A' w - A' v_lap‖ ^ 2 := by positivity
    linarith
end UltraweakDefs

section FormalAdjointPairing
/-- Formal adjoint identity `(A u, v) = (u, A' v)` linking `strongBilin A` and
`ultraweakBilin A'`. -/
theorem strongBilin_eq_ultraweakBilin_of_isFormalAdjoint
    {H₁ H₂ D₁ D₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SeminormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    [SeminormedAddCommGroup D₂] [NormedSpace ℝ D₂]
    {ι₁ : D₁ →L[ℝ] H₁} {ι₂ : D₂ →L[ℝ] H₂} {A : D₁ →L[ℝ] H₂} {A' : D₂ →L[ℝ] H₁}
    (hadj : ∀ (u : D₁) (v : D₂), ⟪A u, ι₂ v⟫_ℝ = ⟪ι₁ u, A' v⟫_ℝ) (u : D₁) (v : D₂) :
    strongBilin A u (ι₂ v) = ultraweakBilin A' (ι₁ u) v := by
  rw [strongBilin_apply, ultraweakBilin_apply]; exact hadj u v
private lemma closed_graph_pair_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →ₗ.[ℝ] F)
    (φ : WithLp 2 (E × F) → ℝ) (hcont : Continuous φ)
    (hdom : ∀ u : T.domain, φ (WithLp.toLp 2 ((u : E), T u)) = 0)
    (x : OperatorGraphHilbert T) : φ x.toWithLp = 0 := by
  have hK : IsClosed {p : WithLp 2 (E × F) | φ p = 0} := isClosed_singleton.preimage hcont
  have hsub : (T.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toLinearMap :
      Set (WithLp 2 (E × F))) ⊆ {p | φ p = 0} := by
    intro p hp; rw [SetLike.mem_coe, Submodule.mem_comap] at hp
    change (WithLp.prodContinuousLinearEquiv 2 ℝ E F) p ∈ T.graph at hp
    rw [WithLp.prodContinuousLinearEquiv_apply, T.mem_graph_iff] at hp
    obtain ⟨u, hu1, hu2⟩ := hp; change φ p = 0
    rw [show p = WithLp.toLp 2 ((u : E), T u) from
      WithLp.ofLp_injective 2 (Prod.ext hu1.symm hu2.symm)]; exact hdom u
  have hxcl : x.toWithLp ∈ closure (T.graph.comap
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toLinearMap : Set (WithLp 2 (E × F))) := by
    rw [← operatorGraphSubmodule_coe T]; exact x.mem_graphClosure
  exact (hK.closure_subset_iff.mpr hsub) hxcl
/-- Extension of `T.IsFormalAdjoint S` to `OperatorGraphHilbert T` and `OperatorGraphHilbert S`. -/
theorem OperatorGraphHilbert.strongBilin_opL_eq_ultraweakBilin_of_isFormalAdjoint
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {T : H₁ →ₗ.[ℝ] H₂} {S : H₂ →ₗ.[ℝ] H₁} (hTS : T.IsFormalAdjoint S)
    (x : OperatorGraphHilbert T) (y : OperatorGraphHilbert S) :
    strongBilin (OperatorGraphHilbert.opL T) x (OperatorGraphHilbert.valL S y) =
      ultraweakBilin (OperatorGraphHilbert.opL S) (OperatorGraphHilbert.valL T x) y := by
  rw [strongBilin_apply, ultraweakBilin_apply]
  let cS := (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₁).continuous
  let cT := (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).continuous
  have hS : ∀ u : T.domain, ⟪T u, OperatorGraphHilbert.valL S y⟫_ℝ =
      ⟪(u : H₁), OperatorGraphHilbert.opL S y⟫_ℝ := fun u ↦ sub_eq_zero.mp (by
    rw [OperatorGraphHilbert.valL_apply, OperatorGraphHilbert.opL_apply]
    exact closed_graph_pair_eq_zero S (fun q ↦ ⟪T u, (WithLp.ofLp q).1⟫_ℝ -
        ⟪(u : H₁), (WithLp.ofLp q).2⟫_ℝ)
      (((innerSL ℝ (T u)).continuous.comp (continuous_fst.comp cS)).sub
        ((innerSL ℝ (u : H₁)).continuous.comp (continuous_snd.comp cS)))
      (fun v ↦ by
        change ⟪(T u : H₂), (v : H₂)⟫_ℝ - ⟪(u : H₁), (S v : H₁)⟫_ℝ = 0; rw [hTS u v, sub_self]) y)
  rw [OperatorGraphHilbert.opL_apply T x, OperatorGraphHilbert.valL_apply T x]
  exact sub_eq_zero.mp (closed_graph_pair_eq_zero T (fun p ↦
    ⟪(WithLp.ofLp p).2, OperatorGraphHilbert.valL S y⟫_ℝ -
      ⟪(WithLp.ofLp p).1, OperatorGraphHilbert.opL S y⟫_ℝ)
    ((((innerSL ℝ : H₂ →L[ℝ] H₂ →L[ℝ] ℝ).flip (OperatorGraphHilbert.valL S y)).continuous.comp
      (continuous_snd.comp cT)).sub (((innerSL ℝ : H₁ →L[ℝ] H₁ →L[ℝ] ℝ).flip
      (OperatorGraphHilbert.opL S y)).continuous.comp (continuous_fst.comp cT)))
    (fun u ↦ by
      change ⟪(T u : H₂), OperatorGraphHilbert.valL S y⟫_ℝ -
        ⟪(u : H₁), OperatorGraphHilbert.opL S y⟫_ℝ = 0; rw [hS u, sub_self]) x)
/-- Formal self-adjointness of `negSecondDerivPMap : UnitIntervalL2 →ₗ.[ℝ] UnitIntervalL2`. -/
theorem isFormalAdjoint_negSecondDerivPMap :
    negSecondDerivPMap.IsFormalAdjoint negSecondDerivPMap := by
  rintro ⟨_, hu⟩ ⟨_, hv⟩
  obtain ⟨u, rfl⟩ := mem_negSecondDerivPMap_domain_iff.mp hu
  obtain ⟨v, rfl⟩ := mem_negSecondDerivPMap_domain_iff.mp hv
  rw [negSecondDerivPMap_apply u hu, negSecondDerivPMap_apply v hv]
  exact inner_negSecondDerivL_value_comm u v
end FormalAdjointPairing

section Erratum1GraphNorm
section AbstractObstruction
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Adjoint nondegeneracy of `ultraweakBilin A'` when `A' : V →L[ℝ] U` is injective. -/
theorem isAdjointNondegenerate_ultraweakBilin_of_injective {A' : V →L[ℝ] U}
    (hinj : Function.Injective A') : (ultraweakBilin A').IsAdjointNondegenerate := by
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff]; intro v hv
  exact hinj (by rw [map_zero]; exact inner_self_eq_zero.mp (by
    simpa only [ultraweakBilin_apply] using hv (A' v)))
/-- Well-posedness of `ultraweakBilin e` whenever `e : V ≃L[ℝ] U` satisfies
`∀ u, ‖e.symm u‖ ≤ C * ‖u‖` (`0 < C`). -/
theorem satisfiesInfSupWith_ultraweakBilin_of_equiv {C : ℝ} (hC : 0 < C)
    (e : V ≃L[ℝ] U) (he : ∀ u : U, ‖e.symm u‖ ≤ C * ‖u‖) :
    (ultraweakBilin (e : V →L[ℝ] U)).SatisfiesInfSupWith C⁻¹ := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨inv_pos.mpr hC, fun u ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
  · rw [← hu0, mul_zero]; exact norm_nonneg _
  · let v := e.symm u
    have hpair : ‖u‖ ^ 2 ≤ ‖ultraweakBilin (e : V →L[ℝ] U) u‖ * (C * ‖u‖) := calc
      ‖u‖ ^ 2 = ⟪u, e v⟫_ℝ := by
            rw [ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq]
      _ ≤ ‖ultraweakBilin (e : V →L[ℝ] U) u v‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖ultraweakBilin (e : V →L[ℝ] U) u‖ * ‖v‖ := (ultraweakBilin (e : V →L[ℝ] U) u).le_opNorm v
      _ ≤ ‖ultraweakBilin (e : V →L[ℝ] U) u‖ * (C * ‖u‖) :=
          mul_le_mul_of_nonneg_left (he u) (norm_nonneg _)
    exact le_of_mul_le_mul_right (by calc C⁻¹ * ‖u‖ * (C * ‖u‖) = (C⁻¹ * C) * ‖u‖ ^ 2 := by ring
      _ = ‖u‖ ^ 2 := by rw [inv_mul_cancel₀ hC.ne', one_mul]
      _ ≤ _ := hpair) (mul_pos hC hupos)
/-- Abstract graph-norm obstruction: if `A' : V →L[ℝ] U` is injective and `A' v = u` with
`‖A' v‖ ^ 2 < ‖v‖ ^ 2`, then `A' (trialToTest (ultraweakBilin A') u) ≠ u`. -/
theorem ne_of_graph_norm_inner_eq [CompleteSpace V] {A' : V →L[ℝ] U}
    (hinj : Function.Injective A') {u : U} {v : V} (hAv : A' v = u)
    (hstrict : ‖A' v‖ ^ 2 < ‖v‖ ^ 2) : A' (trialToTest (ultraweakBilin A') u) ≠ u := by
  intro hTeq; have hTv : trialToTest (ultraweakBilin A') u = v := hinj (hTeq.trans hAv.symm)
  have hinner := trialToTest_inner (ultraweakBilin A') u v
  rw [hTv, real_inner_self_eq_norm_sq, ultraweakBilin_apply, ← hAv,
    real_inner_self_eq_norm_sq] at hinner; linarith
private lemma erratum1_consequences [CompleteSpace U] [CompleteSpace V] {A' : V →L[ℝ] U}
    (hinj : Function.Injective A') {γ : ℝ} (hγ : (ultraweakBilin A').SatisfiesInfSupWith γ)
    (hnd : (ultraweakBilin A').IsAdjointNondegenerate) {u₀ : U} {v_lap : V}
    (hAv : A' v_lap = u₀) (hstrict : ‖A' v_lap‖ ^ 2 < ‖v_lap‖ ^ 2) :
    pgSolution (ultraweakBilin A') hγ hnd (ultraweakBilin A' u₀) = u₀ ∧
      A' (trialToTest (ultraweakBilin A') u₀) ≠ u₀ ∧
      (∀ v : V, IsMinOn (adjointRitzFunctional A' (ultraweakBilin A' u₀)) Set.univ v ↔
        v = v_lap) ∧ trialToTest (ultraweakBilin A') u₀ ≠ v_lap ∧
      ¬ IsMinOn (adjointRitzFunctional A' (ultraweakBilin A' u₀)) Set.univ
        (trialToTest (ultraweakBilin A') u₀) ∧
      adjointRitzFunctional A' (ultraweakBilin A' u₀) v_lap <
        adjointRitzFunctional A' (ultraweakBilin A' u₀) (trialToTest (ultraweakBilin A') u₀) := by
  let l₀ := ultraweakBilin A' u₀; have hne_Au := ne_of_graph_norm_inner_eq hinj hAv hstrict
  have hmin_iff : ∀ v : V, IsMinOn (adjointRitzFunctional A' l₀) Set.univ v ↔ v = v_lap :=
    isMinOn_adjointRitzFunctional_of_injective hinj fun v ↦ by rw [hAv]; rfl
  have hT_ne_v : trialToTest (ultraweakBilin A') u₀ ≠ v_lap := fun heq ↦ hne_Au (by rw [heq, hAv])
  have hnot_min : ¬ IsMinOn (adjointRitzFunctional A' l₀) Set.univ
      (trialToTest (ultraweakBilin A') u₀) := by rw [hmin_iff]; exact hT_ne_v
  exact ⟨(eq_pgSolution hγ hnd rfl).symm, hne_Au, hmin_iff, hT_ne_v, hnot_min,
    lt_of_le_of_ne (((hmin_iff v_lap).mpr rfl) (Set.mem_univ _)) fun heq ↦ hnot_min fun w hw ↦ by
      rw [← heq]; exact ((hmin_iff v_lap).mpr rfl) hw⟩
end AbstractObstruction

private lemma dirichletSineL2_zero_ne_zero : (dirichletSineL2 0 : UnitIntervalL2) ≠ 0 := by
  intro h0; have hnorm := orthonormal_dirichletSineL2.norm_eq_one 0
  rw [h0, norm_zero] at hnorm; norm_num at hnorm
private lemma h2ValueL_ne_zero_of_ne_zero {v : DirichletH2} (hv : v ≠ 0) : h2ValueL v ≠ 0 :=
  fun h0 ↦ hv (h2ValueL_injective (by simpa only [map_zero] using h0))
/-- Inf–sup stability of `ultraweakBilin negSecondDerivL` on `DirichletH2`. -/
theorem satisfiesInfSupWith_ultraweak_negSecondDerivL :
    (ultraweakBilin negSecondDerivL).SatisfiesInfSupWith (Real.sqrt 17)⁻¹ := by
  rw [← (ContinuousLinearMap.ext negSecondDerivCLE_apply :
    (negSecondDerivCLE : DirichletH2 →L[ℝ] UnitIntervalL2) = negSecondDerivL)]
  exact satisfiesInfSupWith_ultraweakBilin_of_equiv (Real.sqrt_pos.mpr (by norm_num))
    negSecondDerivCLE fun u ↦ by simpa only [negSecondDerivL_negSecondDerivCLE_symm] using
      norm_le_sqrt17_mul_norm_negSecondDerivL (negSecondDerivCLE.symm u)
/-- Inf–sup stability of `ultraweakBilin negSecondDerivOpGraphL` on `DirichletH2OpGraph`. -/
theorem satisfiesInfSupWith_ultraweak_negSecondDerivOpGraphL :
    (ultraweakBilin negSecondDerivOpGraphL).SatisfiesInfSupWith (Real.sqrt 18)⁻¹ := by
  rw [← (ContinuousLinearMap.ext negSecondDerivOpGraphCLE_apply :
    (negSecondDerivOpGraphCLE : DirichletH2OpGraph →L[ℝ] UnitIntervalL2) = negSecondDerivOpGraphL)]
  exact satisfiesInfSupWith_ultraweakBilin_of_equiv (Real.sqrt_pos.mpr (by norm_num))
    negSecondDerivOpGraphCLE fun u ↦ by
      have h1 := norm_le_sqrt18_mul_norm_negSecondDerivOpGraphL (negSecondDerivOpGraphCLE.symm u)
      have heq : negSecondDerivOpGraphL (negSecondDerivOpGraphCLE.symm u) = u := by
        rw [negSecondDerivOpGraphL_apply, negSecondDerivOpGraphCLE_symm_apply,
          negSecondDerivL_negSecondDerivCLE_symm]
      rwa [heq] at h1
/-- **Full `H²` graph-norm counterexample for ultraweak Adjoint Ritz**:
On `U = UnitIntervalL2`, `V = DirichletH2`, `A' = negSecondDerivL`, `u₀ = dirichletSineL2 0`,
`l₀ = ultraweakBilin negSecondDerivL u₀`, `v_lap = negSecondDerivCLE.symm u₀`: `pgSolution = u₀`,
yet `A' (T u₀) ≠ u₀`, `v_lap` uniquely minimizes `adjointRitzFunctional`, and `T u₀ ≠ v_lap`. -/
theorem erratum1_dirichletH2_counterexample :
    let A' := negSecondDerivL; let hγ := satisfiesInfSupWith_ultraweak_negSecondDerivL
    let hinj : Function.Injective A' := fun _ _ h ↦
      negSecondDerivCLE.injective (by simpa only [negSecondDerivCLE_apply] using h)
    let hnd := isAdjointNondegenerate_ultraweakBilin_of_injective hinj
    let u₀ : UnitIntervalL2 := dirichletSineL2 0; let l₀ := ultraweakBilin A' u₀
    let v_lap := negSecondDerivCLE.symm u₀
    (ultraweakBilin A').SatisfiesInfSupWith (Real.sqrt 17)⁻¹ ∧
      (ultraweakBilin A').IsAdjointNondegenerate ∧ pgSolution (ultraweakBilin A') hγ hnd l₀ = u₀ ∧
      A' (trialToTest (ultraweakBilin A') u₀) ≠ u₀ ∧
      (∀ v : DirichletH2, IsMinOn (adjointRitzFunctional A' l₀) Set.univ v ↔ v = v_lap) ∧
      trialToTest (ultraweakBilin A') u₀ ≠ v_lap ∧
      ¬ IsMinOn (adjointRitzFunctional A' l₀) Set.univ (trialToTest (ultraweakBilin A') u₀) ∧
      adjointRitzFunctional A' l₀ v_lap <
        adjointRitzFunctional A' l₀ (trialToTest (ultraweakBilin A') u₀) := by
  intro A' hγ hinj hnd u₀ l₀ v_lap
  have hv_ne : v_lap ≠ 0 := fun h0 ↦ dirichletSineL2_zero_ne_zero (by
    have h := congrArg A' h0; rwa [map_zero, negSecondDerivL_negSecondDerivCLE_symm] at h)
  have hval_pos := sq_pos_of_pos (norm_pos_iff.mpr (h2ValueL_ne_zero_of_ne_zero hv_ne))
  have hstrict : ‖A' v_lap‖ ^ 2 < ‖v_lap‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := v_lap), DirichletH2.inner_eq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      show A' v_lap = -secondDerivL v_lap from negSecondDerivL_apply v_lap, norm_neg]
    linarith [sq_nonneg ‖firstDerivL v_lap‖]
  exact ⟨hγ, hnd, erratum1_consequences hinj hγ hnd
    (negSecondDerivL_negSecondDerivCLE_symm u₀) hstrict⟩
/-- **Operator graph-norm counterexample for ultraweak Adjoint Ritz**:
counterexample on `V = DirichletH2OpGraph` (`⟪u, v⟫_{L²} + ⟪-u'', -v''⟫_{L²}`). -/
theorem erratum1_dirichletH2OpGraph_counterexample :
    let A' := negSecondDerivOpGraphL
    let hγ := satisfiesInfSupWith_ultraweak_negSecondDerivOpGraphL
    let hinj : Function.Injective A' := fun _ _ h ↦
      negSecondDerivOpGraphCLE.injective (by simpa only [negSecondDerivOpGraphCLE_apply] using h)
    let hnd := isAdjointNondegenerate_ultraweakBilin_of_injective hinj
    let u₀ : UnitIntervalL2 := dirichletSineL2 0; let l₀ := ultraweakBilin A' u₀
    let v_lap := negSecondDerivOpGraphCLE.symm u₀
    (ultraweakBilin A').SatisfiesInfSupWith (Real.sqrt 18)⁻¹ ∧
      (ultraweakBilin A').IsAdjointNondegenerate ∧ pgSolution (ultraweakBilin A') hγ hnd l₀ = u₀ ∧
      A' (trialToTest (ultraweakBilin A') u₀) ≠ u₀ ∧
      (∀ v : DirichletH2OpGraph, IsMinOn (adjointRitzFunctional A' l₀) Set.univ v ↔ v = v_lap) ∧
      trialToTest (ultraweakBilin A') u₀ ≠ v_lap ∧
      ¬ IsMinOn (adjointRitzFunctional A' l₀) Set.univ (trialToTest (ultraweakBilin A') u₀) ∧
      adjointRitzFunctional A' l₀ v_lap <
        adjointRitzFunctional A' l₀ (trialToTest (ultraweakBilin A') u₀) := by
  intro A' hγ hinj hnd u₀ l₀ v_lap
  have hAv_eq : A' v_lap = u₀ := by
    rw [negSecondDerivOpGraphL_apply, congrArg DirichletH2OpGraph.toDirichletH2
      (negSecondDerivOpGraphCLE_symm_apply u₀), negSecondDerivL_negSecondDerivCLE_symm]
  have hv_ne : v_lap.toDirichletH2 ≠ 0 := fun h0 ↦ dirichletSineL2_zero_ne_zero (by
    have h := congrArg negSecondDerivL h0
    rwa [map_zero, ← negSecondDerivOpGraphL_apply, hAv_eq] at h)
  have hval_pos := sq_pos_of_pos (norm_pos_iff.mpr (h2ValueL_ne_zero_of_ne_zero hv_ne))
  have hstrict : ‖A' v_lap‖ ^ 2 < ‖v_lap‖ ^ 2 := by
    rw [DirichletH2OpGraph.norm_sq_eq, negSecondDerivOpGraphL_apply]; linarith
  exact ⟨hγ, hnd, erratum1_consequences hinj hγ hnd hAv_eq hstrict⟩
end Erratum1GraphNorm

section RepairedAdjointRitz
section PolarizationAndSurjectivity
variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
private lemma norm_eq_of_inner_eq_map {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) (v : V) : ‖A' v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, hinner v v]
/-- On a complete space `V`, any linear isometry `A' : V →L[ℝ] U` with dense range is surjective.
-/
theorem surjective_of_norm_map_eq_of_denseRange [CompleteSpace V] {A' : V →L[ℝ] U}
    (hnorm : ∀ v : V, ‖A' v‖ = ‖v‖) (hdense : DenseRange A') : Function.Surjective A' := by
  let L : V →ₗᵢ[ℝ] U := ⟨A'.toLinearMap, hnorm⟩
  have hclosed : IsClosed (Set.range A') :=
    L.isometry.antilipschitzWith.isClosed_range L.isometry.uniformContinuous
  have hrange : Set.range A' = Set.univ := by rw [← hclosed.closure_eq, hdense.closure_range]
  intro u; rw [← Set.mem_range, hrange]; trivial
/-- Linear isometric equivalence `V ≃ₗᵢ[ℝ] U` from `∀ v, ‖A' v‖ = ‖v‖` and `DenseRange A'`. -/
def equivOfIsometryDenseRange [CompleteSpace V] (A' : V →L[ℝ] U)
    (hnorm : ∀ v : V, ‖A' v‖ = ‖v‖) (hdense : DenseRange A') : V ≃ₗᵢ[ℝ] U :=
  let hinj : Function.Injective A' := fun v₁ v₂ h ↦ sub_eq_zero.mp (by
    rw [← norm_eq_zero, ← hnorm (v₁ - v₂), map_sub, h, sub_self, norm_zero])
  { toLinearEquiv := LinearEquiv.ofBijective A'.toLinearMap
      ⟨hinj, surjective_of_norm_map_eq_of_denseRange hnorm hdense⟩
    norm_map' := hnorm }
@[simp, grind =] theorem equivOfIsometryDenseRange_apply [CompleteSpace V] (A' : V →L[ℝ] U)
    (hnorm : ∀ v : V, ‖A' v‖ = ‖v‖) (hdense : DenseRange A') (v : V) :
    equivOfIsometryDenseRange A' hnorm hdense v = A' v := by rfl
end PolarizationAndSurjectivity

section AdjointOperatorNorm
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Under `⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ`, `ultraweakBilin A'` is adjoint-nondegenerate. -/
theorem isAdjointNondegenerate_ultraweakBilin_of_inner_eq {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) :
    (ultraweakBilin A').IsAdjointNondegenerate :=
  isAdjointNondegenerate_ultraweakBilin_of_injective fun v₁ v₂ h ↦ sub_eq_zero.mp (by
    rw [← norm_eq_zero, ← norm_eq_of_inner_eq_map hinner (v₁ - v₂), map_sub, h, sub_self,
      norm_zero])
/-- Under `⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ`, `adjointRitzFunctional A' l v = ritzFunctional l v`. -/
theorem adjointRitzFunctional_eq_ritzFunctional_of_inner_eq {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) (l : StrongDual ℝ V) (v : V) :
    adjointRitzFunctional A' l v = ritzFunctional l v := by
  rw [adjointRitzFunctional_def, ritzFunctional_def, norm_eq_of_inner_eq_map hinner v]
variable [CompleteSpace V]
/-- Under `⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ` and `DenseRange A'`, `‖ultraweakBilin A' u‖ = ‖u‖`. -/
theorem norm_ultraweakBilin_apply_of_inner_eq {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) (hdense : DenseRange A') (u : U) :
    ‖ultraweakBilin A' u‖ = ‖u‖ := by
  have hnorm : ∀ v : V, ‖A' v‖ = ‖v‖ := norm_eq_of_inner_eq_map hinner
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ by
    rw [Real.norm_eq_abs, ultraweakBilin_apply, ← hnorm v]
    exact abs_real_inner_le_norm u (A' v)) ?_
  obtain ⟨v, hv⟩ := surjective_of_norm_map_eq_of_denseRange hnorm hdense u
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
  · rw [← hu0]; exact norm_nonneg _
  · have hsq : ‖u‖ * ‖u‖ ≤ ‖ultraweakBilin A' u‖ * ‖u‖ := calc
      ‖u‖ * ‖u‖ = ⟪u, A' v⟫_ℝ := by rw [hv, real_inner_self_eq_norm_mul_norm]
      _ ≤ |ultraweakBilin A' u v| := le_abs_self _
      _ = ‖ultraweakBilin A' u v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ultraweakBilin A' u‖ * ‖v‖ := (ultraweakBilin A' u).le_opNorm v
      _ = ‖ultraweakBilin A' u‖ * ‖u‖ := by rw [← hnorm v, hv]
    exact le_of_mul_le_mul_right hsq hupos
/-- Under `⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ` and `DenseRange A'`, `ultraweakBilin A'` satisfies
`SatisfiesInfSupWith 1`. -/
theorem satisfiesInfSupWith_ultraweakBilin_of_inner_eq {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) (hdense : DenseRange A') :
    (ultraweakBilin A').SatisfiesInfSupWith 1 := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  exact ⟨zero_lt_one, fun u ↦ by
    rw [one_mul, norm_ultraweakBilin_apply_of_inner_eq hinner hdense u]⟩
/-- **Ultraweak trial-to-test right-inverse identity**: under `⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ` and
`DenseRange A'`, `A' (trialToTest (ultraweakBilin A') u) = u` for every `u : U`. -/
theorem map_trialToTest_ultraweakBilin_of_inner_eq {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) (hdense : DenseRange A') (u : U) :
    A' (trialToTest (ultraweakBilin A') u) = u := by
  have hsurj := surjective_of_norm_map_eq_of_denseRange (norm_eq_of_inner_eq_map hinner) hdense
  have horth : ∀ w : U, ⟪A' (trialToTest (ultraweakBilin A') u) - u, w⟫_ℝ = 0 := fun w ↦ by
    obtain ⟨v, rfl⟩ := hsurj w
    rw [inner_sub_left, ← hinner (trialToTest (ultraweakBilin A') u) v, trialToTest_inner,
      ultraweakBilin_apply, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth _))
/-- Left-inverse identity `trialToTest (ultraweakBilin A') (A' v) = v`. -/
theorem trialToTest_map_ultraweakBilin_of_inner_eq {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) (hdense : DenseRange A') (v : V) :
    trialToTest (ultraweakBilin A') (A' v) = v := by
  apply sub_eq_zero.mp; rw [← norm_eq_zero, ← norm_eq_of_inner_eq_map hinner, map_sub,
    map_trialToTest_ultraweakBilin_of_inner_eq hinner hdense, sub_self, norm_zero]
/-- For `e : V ≃ₗᵢ[ℝ] U`, `trialToTest (ultraweakBilin e) = e.symm.toContinuousLinearMap`. -/
theorem trialToTest_ultraweakBilin_eq_symm (e : V ≃ₗᵢ[ℝ] U) :
    trialToTest (ultraweakBilin e.toLinearIsometry.toContinuousLinearMap) =
      e.symm.toLinearIsometry.toContinuousLinearMap := by
  ext u; apply e.injective
  simpa only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.apply_symm_apply] using map_trialToTest_ultraweakBilin_of_inner_eq
    (A' := e.toLinearIsometry.toContinuousLinearMap)
    (fun v₁ v₂ ↦ (e.inner_map_map v₁ v₂).symm) e.surjective.denseRange u
/-- Normal form `trialToTestForm (ultraweakBilin A') = innerSL ℝ` under the adjoint-operator
inner product and `DenseRange A'`. -/
theorem trialToTestForm_ultraweakBilin_of_inner_eq {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) (hdense : DenseRange A') :
    trialToTestForm (ultraweakBilin A') = innerSL ℝ := by
  ext u₁ u₂; rw [trialToTestForm_apply, hinner,
    map_trialToTest_ultraweakBilin_of_inner_eq hinner hdense,
    map_trialToTest_ultraweakBilin_of_inner_eq hinner hdense, innerSL_apply_apply]
variable [CompleteSpace U]
/-- **Adjoint Ritz global minimizer characterization**: under
`⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ`, `v` minimizes `adjointRitzFunctional A' l` over `V` iff
`v = trialToTest (ultraweakBilin A') (pgSolution (ultraweakBilin A') hγ hnd l)`. -/
theorem isMinOn_adjointRitzFunctional_iff {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ)
    {γ : ℝ} (hγ : (ultraweakBilin A').SatisfiesInfSupWith γ)
    (hnd : (ultraweakBilin A').IsAdjointNondegenerate) (l : StrongDual ℝ V) (v : V) :
    IsMinOn (adjointRitzFunctional A' l) Set.univ v ↔
      v = trialToTest (ultraweakBilin A') (pgSolution (ultraweakBilin A') hγ hnd l) := by
  rw [show adjointRitzFunctional A' l = ritzFunctional l from
    funext (adjointRitzFunctional_eq_ritzFunctional_of_inner_eq hinner l),
    isMinOn_ritzFunctional_iff, trialToTest_apply, apply_pgSolution]
/-- Existence and uniqueness of the global minimizer of `adjointRitzFunctional A' l` over `V`. -/
theorem existsUnique_isMinOn_adjointRitzFunctional {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) (hdense : DenseRange A')
    (l : StrongDual ℝ V) : ∃! v : V, IsMinOn (adjointRitzFunctional A' l) Set.univ v := by
  have hγ := satisfiesInfSupWith_ultraweakBilin_of_inner_eq hinner hdense
  have hnd := isAdjointNondegenerate_ultraweakBilin_of_inner_eq hinner
  exact ⟨trialToTest (ultraweakBilin A') (pgSolution (ultraweakBilin A') hγ hnd l),
    (isMinOn_adjointRitzFunctional_iff hinner hγ hnd l _).mpr rfl,
    fun v hv ↦ (isMinOn_adjointRitzFunctional_iff hinner hγ hnd l v).mp hv⟩
/-- **Adjoint Ritz post-processing**: applying `A'` to any minimizer of
`adjointRitzFunctional A' l` recovers `pgSolution (ultraweakBilin A') hγ hnd l`. -/
theorem pgSolution_eq_map_of_isMinOn_adjointRitzFunctional {A' : V →L[ℝ] U}
    (hinner : ∀ v₁ v₂ : V, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) (hdense : DenseRange A')
    {γ : ℝ} (hγ : (ultraweakBilin A').SatisfiesInfSupWith γ)
    (hnd : (ultraweakBilin A').IsAdjointNondegenerate) {l : StrongDual ℝ V} {v : V}
    (hv : IsMinOn (adjointRitzFunctional A' l) Set.univ v) :
    A' v = pgSolution (ultraweakBilin A') hγ hnd l := by
  rw [(isMinOn_adjointRitzFunctional_iff hinner hγ hnd l v).mp hv,
    map_trialToTest_ultraweakBilin_of_inner_eq hinner hdense]
end AdjointOperatorNorm

section DenseRangeSharpness
/-- Sharpness of `DenseRange A'` for the ultraweak trial-to-test identity: even when
`⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ`, if `A'` lacks dense range then
`A' (trialToTest (ultraweakBilin A') u) = u` can fail. -/
theorem exists_isometry_not_denseRange_ultraweak_fails :
    ∃ (A' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)),
      (∀ v₁ v₂ : ℝ, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ) ∧
        ¬ DenseRange A' ∧ A' (trialToTest (ultraweakBilin A') u) ≠ u := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let A' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 : ℝ →L[ℝ] ℝ).smulRight e₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [e₀]
  have hinner : ∀ v₁ v₂ : ℝ, ⟪v₁, v₂⟫_ℝ = ⟪A' v₁, A' v₂⟫_ℝ := fun v₁ v₂ ↦ by
    rw [RCLike.inner_apply, conj_trivial]; change v₂ * v₁ = ⟪v₁ • e₀, v₂ • e₀⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀, one_pow,
      mul_one, mul_comm]
  have hTe₁ : trialToTest (ultraweakBilin A') e₁ = 0 := (eq_trialToTest_of_inner fun v ↦ by
    rw [inner_zero_left, ultraweakBilin_apply]; change 0 = ⟪e₁, v • e₀⟫_ℝ
    rw [real_inner_smul_right, show ⟪e₁, e₀⟫_ℝ = 0 by simp [e₁, e₀,
      EuclideanSpace.inner_eq_star_dotProduct], mul_zero]).symm
  have h1ne0 : e₁ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 1) h0; simp [e₁] at h1
  refine ⟨A', e₁, hinner, fun hd ↦ h1ne0 ?_, by rw [hTe₁, map_zero]; exact h1ne0.symm⟩
  have heq := map_trialToTest_ultraweakBilin_of_inner_eq hinner hd e₁
  rw [hTe₁, map_zero] at heq; exact heq.symm
end DenseRangeSharpness

section Poisson1DUltraweak
/-- The ultraweak 1D Poisson bilinear form `b(u, v) := ⟪u, -v''⟫_{L²}` on
`UnitIntervalL2 × DirichletH2Lap`. -/
def ultraweakPoissonBilin : UnitIntervalL2 →L[ℝ] DirichletH2Lap →L[ℝ] ℝ :=
  ultraweakBilin negSecondDerivLIso.toLinearIsometry.toContinuousLinearMap
@[simp, grind =] theorem ultraweakPoissonBilin_apply (u : UnitIntervalL2) (v : DirichletH2Lap) :
    ultraweakPoissonBilin u v = ⟪u, negSecondDerivL v.toDirichletH2⟫_ℝ := by
  change ultraweakBilin negSecondDerivLIso.toLinearIsometry.toContinuousLinearMap u v = _
  rw [ultraweakBilin_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, negSecondDerivLIso_apply]
/-- Right-hand side forcing `v ↦ ⟪f, v⟫_{L²}` on `DirichletH2Lap`. -/
def ultraweakPoissonForcing (f : UnitIntervalL2) : StrongDual ℝ DirichletH2Lap :=
  (innerSL ℝ f).comp (h2ValueL.comp dirichletH2EquivDirichletH2Lap.symm.toContinuousLinearMap)
@[simp, grind =] theorem ultraweakPoissonForcing_apply (f : UnitIntervalL2) (v : DirichletH2Lap) :
    ultraweakPoissonForcing f v = ⟪f, h2ValueL v.toDirichletH2⟫_ℝ := by
  change ((innerSL ℝ f).comp
    (h2ValueL.comp dirichletH2EquivDirichletH2Lap.symm.toContinuousLinearMap)) v = _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    dirichletH2EquivDirichletH2Lap_symm_apply, innerSL_apply_apply]
/-- Inner-product isometry identity on `DirichletH2Lap` via `negSecondDerivLIso`. -/
theorem dirichletH2Lap_inner_eq_map (v₁ v₂ : DirichletH2Lap) :
    ⟪v₁, v₂⟫_ℝ = ⟪negSecondDerivLIso.toLinearIsometry.toContinuousLinearMap v₁,
      negSecondDerivLIso.toLinearIsometry.toContinuousLinearMap v₂⟫_ℝ :=
  (negSecondDerivLIso.inner_map_map v₁ v₂).symm
/-- Inf–sup stability of `ultraweakPoissonBilin` with constant `1`. -/
theorem satisfiesInfSupWith_ultraweakPoissonBilin : ultraweakPoissonBilin.SatisfiesInfSupWith 1 :=
  satisfiesInfSupWith_ultraweakBilin_of_inner_eq dirichletH2Lap_inner_eq_map
    negSecondDerivLIso.surjective.denseRange
/-- Adjoint nondegeneracy of `ultraweakPoissonBilin`. -/
theorem isAdjointNondegenerate_ultraweakPoissonBilin :
    ultraweakPoissonBilin.IsAdjointNondegenerate :=
  isAdjointNondegenerate_ultraweakBilin_of_inner_eq dirichletH2Lap_inner_eq_map
/-- Adjoint Ritz instantiation on `DirichletH2Lap`. -/
theorem ultraweakPoisson_adjointRitz_solution (f : UnitIntervalL2) :
    let A' := negSecondDerivLIso.toLinearIsometry.toContinuousLinearMap
    let hγ := satisfiesInfSupWith_ultraweakPoissonBilin
    let hnd := isAdjointNondegenerate_ultraweakPoissonBilin
    let l := ultraweakPoissonForcing f; let uStar := pgSolution ultraweakPoissonBilin hγ hnd l
    let vStar := trialToTest ultraweakPoissonBilin uStar
    uStar = h2ValueL (negSecondDerivCLE.symm f) ∧ vStar = negSecondDerivLIso.symm uStar ∧
      A' vStar = uStar ∧
      (∀ v : DirichletH2Lap, IsMinOn (adjointRitzFunctional A' l) Set.univ v ↔ v = vStar) := by
  intro A' hγ hnd l uStar vStar
  exact ⟨(eq_pgSolution_of_forall hγ hnd fun v ↦ by
      rw [ultraweakPoissonBilin_apply, ultraweakPoissonForcing_apply,
        ← inner_negSecondDerivL_value_comm, negSecondDerivL_negSecondDerivCLE_symm]).symm,
    by change trialToTest (ultraweakBilin A') uStar = _
       rw [trialToTest_ultraweakBilin_eq_symm]; rfl,
    map_trialToTest_ultraweakBilin_of_inner_eq dirichletH2Lap_inner_eq_map
      negSecondDerivLIso.surjective.denseRange uStar,
    fun v ↦ isMinOn_adjointRitzFunctional_iff dirichletH2Lap_inner_eq_map hγ hnd l v⟩
/-- **Consistency of the strong, weak, and ultraweak 1D Dirichlet Poisson formulations**:
strong (`DirichletH2`), weak (`DirichletH10`), and ultraweak (`UnitIntervalL2` /
`DirichletH2Lap`) solutions agree in `L²(0, 1)`. -/
theorem poisson1D_strong_weak_ultraweak_agree (f : UnitIntervalL2) :
    let uWeak := pgSolution (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
      (satisfiesInfSupWith_innerSL DirichletH10) (isAdjointNondegenerate_innerSL DirichletH10)
      (dirichletH10Forcing f)
    let uUltra := pgSolution ultraweakPoissonBilin satisfiesInfSupWith_ultraweakPoissonBilin
      isAdjointNondegenerate_ultraweakPoissonBilin (ultraweakPoissonForcing f)
    h2ValueL (pgSolution (strongBilin negSecondDerivL)
        (satisfiesInfSupWith_strongBilin (inv_pos.mpr (Real.sqrt_pos.mpr
          (by norm_num : (0 : ℝ) < 17))) inv_sqrt17_mul_norm_le_norm_negSecondDerivL)
        (isAdjointNondegenerate_strongBilin_of_surjective surjective_negSecondDerivL)
        (innerSL ℝ f)) = dirichletH10ValueL uWeak ∧ dirichletH10ValueL uWeak = uUltra := by
  have hs := (strongPoisson_pgSolution_eq f).1
  have hw := (weakPoisson_solution_eq_dirichletH2ToH10L f).1
  have hu := (ultraweakPoisson_adjointRitz_solution f).1; dsimp only
  rw [hs, hw, hu, dirichletH10ValueL_apply, dirichletH2ToH10L_apply_toW1p0,
    TauCeti.Wkp.value_lowerOrder_one, h2ValueL_apply]; exact ⟨rfl, rfl⟩
end Poisson1DUltraweak
end RepairedAdjointRitz
end UltraweakAndAdjointRitz
end Papers.arxiv_2211_03627
end
