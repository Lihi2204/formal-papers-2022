module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojun Dong, Fengyu Le, Meng Zhang,
   Si-Jing Tao, Chao Wang, Yong-Jian Han, Guo-Ping Guo, "Generalization to the Natural Gradient
   Descent", arXiv:2210.02764, https://arxiv.org/abs/2210.02764. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02764.Theory
public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.RankDeficient
public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.Manifold
public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.Euclidean
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Generalization to the Natural Gradient Descent: Pushforward Projection, Alignment & Clarifications

Formalization of Section 2.2 (Pushforward Projection & Target-Direction Alignment Criteria),
Appendix A (, Figs. `\ref{fig:constraint_x}`, `\ref{fig:relation_dy_simp}`,
and `\ref{fig:relation_dy}`), and Compiled-Source Statement Clarifications 1 and 2 from Dong,
Le, Zhang, Tao, Wang, Han, and Guo, *Generalization to the Natural Gradient Descent*
(`arXiv:2210.02764`).

## Main declarations

* **Section 2.2 & Appendix A (Pushforward Projection & Variational Equivalence)**:
  `tangentSpaceOrthDecomp`, `pullbackNgd_pushforward_manifold`,
  `pullbackNgd_pushforward_surjective`, `pullbackNgd_pushforward_general`,
  `pullbackNgd_pushforward_coord`, `pullbackNgd_variational_equiv`,
  `pullbackNgd_pushforward_variational_optimality`, `pullbackNgd_immersion_witness`,
  `pullbackNgd_diffeo_witness`, and `generalizedNgdDirection_pushforward_proj`.
* **Section 2.2 (Rank-Deficient Pullback NGD & Target-Direction Alignment)**:
  `pullbackNgd_pushforward_rankDeficient`, `pullbackNgd_target_pythagoras`,
  `pullbackNgd_target_error_bound`, `pullbackNgd_target_exact_of_aligned`, and
  `witnessRankDeficientPullback_fin_two` (Eqs. `\ref{eqn:criterion_y}` and `\ref{eqn:criterion_y2}`
  and the three alignment conditions).
* **Compiled-Source Statement Clarifications 1 and 2**:
  `erratum_appendix_projection_transpose_counterexample`, `repaired_appendix_projection_equations`,
  `erratum_steepest_descent_nonlinear_max_counterexample`, and
  `repaired_steepest_descent_first_order`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_02764

open Bundle Filter Function Manifold Optimization.NaturalGradient Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology


/-! ### 1. Manifold and Injective-Coordinate Pushforward Projections -/

section PushforwardProjection

/-- Orthogonal direct-sum decomposition `T_y Y = im(df_x) ⊕ (im(df_x))ᗮ` with respect to the
Riemannian inner product at `f x` (`NG.tex` Appendix A, , Fig.
`\ref{fig:relation_dy}`). -/
theorem tangentSpaceOrthDecomp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
    [RiemannianBundle (fun y : Y ↦ TangentSpace J y)]
    (f : X → Y) (x : X) (w : TangentSpace J (f x)) :
    w = (tangentImageSubmodule I J f x).starProjection w +
        (tangentImageSubmodule I J f x)ᗮ.starProjection w ∧
      inner ℝ ((tangentImageSubmodule I J f x).starProjection w)
        ((tangentImageSubmodule I J f x)ᗮ.starProjection w) = 0 :=
  Optimization.NaturalGradient.tangentSpace_orth_decomp f x w

/-- Pushforward projection theorem on Riemannian manifolds (`NG.tex` Eq. `\ref{eqn:criterion_y2}`,
Fig. `\ref{fig:relation_dy_simp}`): for an immersion `f : X → Y` into `(Y, g_Y)`, the pushforward
of `-mgradient` under `f* g_Y` equals `-P_{im(df_x)}(grad_{g_Y} Lbar (f x))`, with directional
derivative equal to `-‖P_{im(df_x)}(grad_{g_Y} Lbar (f x))‖ ^ 2`. -/
theorem pullbackNgd_pushforward_manifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]
    {k : ℕ∞ω}
    (gY : ContMDiffRiemannianMetric J k F (fun y : Y ↦ TangentSpace J y))
    {f : X → Y} (hf : ContMDiff I J (k + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (Lbar : Y → ℝ) (x : WithMetric (gY.pullback f hf hinj))
    (hLbar : MDifferentiableAt J 𝓘(ℝ) Lbar (f x.ofWithMetric)) :
    let _ : RiemannianBundle (fun y : Y ↦ TangentSpace J y) := ⟨gY.toRiemannianMetric⟩
    mfderiv I J (f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) =
      -(tangentImageSubmodule I J f x.ofWithMetric).starProjection
          (mgradient J Lbar (f x.ofWithMetric)) ∧
      mvfderiv I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) =
      -‖(tangentImageSubmodule I J f x.ofWithMetric).starProjection
          (mgradient J Lbar (f x.ofWithMetric))‖ ^ 2 :=
  Optimization.NaturalGradient.mfderiv_withMetric_pullback_mgradient gY hf hinj Lbar x hLbar

/-- Surjective recovery theorem: when `mfderiv I J f x.ofWithMetric` is surjective, the pushforward
of the pullback negative Riemannian gradient recovers `-mgradient J Lbar (f x.ofWithMetric)`. -/
theorem pullbackNgd_pushforward_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]
    {k : ℕ∞ω}
    (gY : ContMDiffRiemannianMetric J k F (fun y : Y ↦ TangentSpace J y))
    {f : X → Y} (hf : ContMDiff I J (k + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (Lbar : Y → ℝ) (x : WithMetric (gY.pullback f hf hinj))
    (hLbar : MDifferentiableAt J 𝓘(ℝ) Lbar (f x.ofWithMetric))
    (hsurj : Function.Surjective (mfderiv I J f x.ofWithMetric)) :
    let _ : RiemannianBundle (fun y : Y ↦ TangentSpace J y) := ⟨gY.toRiemannianMetric⟩
    mfderiv I J (f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) =
      -mgradient J Lbar (f x.ofWithMetric) :=
  Optimization.NaturalGradient.mfderiv_withMetric_pullback_mgradient_of_surjective
    gY hf hinj Lbar x hLbar hsurj

/-- General non-injective pullback characterization: `dx : TangentSpace I x` satisfies the
pullback natural gradient inner-product equation for all `v` if and only if
`mfderiv I J f x dx = -(tangentImageSubmodule I J f x).starProjection (mgradient J Lbar (f x))`.
-/
theorem pullbackNgd_pushforward_general
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
    [RiemannianBundle (fun y : Y ↦ TangentSpace J y)] [IsManifold J 1 Y]
    {f : X → Y} {Lbar : Y → ℝ} {x : X} {dx : TangentSpace I x}
    (hf : MDifferentiableAt I J f x) (hLbar : MDifferentiableAt J 𝓘(ℝ) Lbar (f x)) :
    (∀ v : TangentSpace I x,
      inner ℝ (mfderiv I J f x dx) (mfderiv I J f x v) = -mvfderiv I (Lbar ∘ f) x v) ↔
      mfderiv I J f x dx =
        -(tangentImageSubmodule I J f x).starProjection (mgradient J Lbar (f x)) :=
  Optimization.NaturalGradient.mfderiv_pullbackNgdDir_eq_starProjection hf hLbar

/-- Coordinate matrix pushforward identity:
`J *ᵥ (-(pullbackMetric J G_Y)⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar)) =
  -metricOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)`. -/
theorem pullbackNgd_pushforward_coord {n m : ℕ} {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin)
    (g_Lbar : Fin n → ℝ) :
    J *ᵥ (-(pullbackMetric J G_Y)⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar)) =
      -metricOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) :=
  Optimization.NaturalGradient.mulVec_neg_inv_pullbackMetricMatrix hG hJ g_Lbar

/-- Variational steepest-descent optimality inside `im(df_x)` (`NG.tex` Eq. `\ref{eqn:pre_dir_y}`):
when `dy = -P_{im(df_x)}(grad Lbar (f x))` is nonzero, `(ε / ‖dy‖) • dy` minimizes
`mvfderiv J Lbar (f x) w` over all `w ∈ tangentImageSubmodule I J f x` with `‖w‖ = ε`. -/
theorem pullbackNgd_variational_equiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
    [RiemannianBundle (fun y : Y ↦ TangentSpace J y)] [IsManifold J 1 Y]
    (f : X → Y) (Lbar : Y → ℝ) (x : X)
    {dy : TangentSpace J (f x)}
    (hdy : dy = -(tangentImageSubmodule I J f x).starProjection (mgradient J Lbar (f x)))
    (hdy_ne : dy ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {w : TangentSpace J (f x)} (hw_mem : w ∈ tangentImageSubmodule I J f x)
    (hw_norm : ‖w‖ = ε) :
    mvfderiv J Lbar (f x) ((ε / ‖dy‖) • dy) ≤ mvfderiv J Lbar (f x) w :=
  Optimization.NaturalGradient.constrained_steepestDescent_in_range
    f Lbar x hdy hdy_ne hε hw_mem hw_norm

/-- Combined pushforward variational optimality: for an immersion `f : X → Y` into `(Y, g_Y)`,
when the pushforward `dy` of `-mgradient` under `f* g_Y` is nonzero, `(ε / ‖dy‖) • dy` is a
first-order constrained steepest-descent direction for `Lbar` inside `im(df_x)`. -/
theorem pullbackNgd_pushforward_variational_optimality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]
    {k : ℕ∞ω}
    (gY : ContMDiffRiemannianMetric J k F (fun y : Y ↦ TangentSpace J y))
    {f : X → Y} (hf : ContMDiff I J (k + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (Lbar : Y → ℝ) (x : WithMetric (gY.pullback f hf hinj))
    (hLbar : MDifferentiableAt J 𝓘(ℝ) Lbar (f x.ofWithMetric))
    (hdy_ne :
      mfderiv I J (f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : RiemannianBundle (fun y : Y ↦ TangentSpace J y) := ⟨gY.toRiemannianMetric⟩
    let dy := mfderiv I J (f ∘ WithMetric.ofWithMetric) x
      (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x)
    ∀ w : TangentSpace J (f x.ofWithMetric),
      w ∈ tangentImageSubmodule I J f x.ofWithMetric → ‖w‖ = ε →
      mvfderiv J Lbar (f x.ofWithMetric) ((ε / ‖dy‖) • dy) ≤
        mvfderiv J Lbar (f x.ofWithMetric) w := by
  intro _ dy w hw_mem hw_norm
  have hpush : dy = -(tangentImageSubmodule I J f x.ofWithMetric).starProjection
      (mgradient J Lbar (f x.ofWithMetric)) :=
    (pullbackNgd_pushforward_manifold gY hf hinj Lbar x hLbar).1
  exact pullbackNgd_variational_equiv f Lbar x.ofWithMetric hpush hdy_ne hε hw_mem hw_norm

/-- Non-surjective immersion witness `ℝ → ℝ²` illustrating strict orthogonal projection onto
`im(df_x)` (Fig. `\ref{fig:relation_dy_simp}`). -/
theorem pullbackNgd_immersion_witness :
    let gN := riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))
    let hf := contMDiff_parabolaImmersion
    let hinj := injective_mfderiv_parabolaImmersion
    let gM := gN.pullback parabolaImmersion hf hinj
    let Lbar : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      inner ℝ ((3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
        EuclideanSpace.single 1 (1 : ℝ)) y
    let x : WithMetric gM := WithMetric.toWithMetric gM (1 : ℝ)
    let dy : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (parabolaImmersion 1) :=
      -((2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)))
    ¬ Function.Surjective
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) parabolaImmersion 1) ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (parabolaImmersion ∘ WithMetric.ofWithMetric) x
          (-mgradient 𝓘(ℝ, ℝ)
            (Lbar ∘ parabolaImmersion ∘ WithMetric.ofWithMetric) x) = dy ∧
      dy ≠ -mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Lbar (parabolaImmersion 1) ∧
      mvfderiv 𝓘(ℝ, ℝ) (Lbar ∘ parabolaImmersion ∘ WithMetric.ofWithMetric) x
          (-mgradient 𝓘(ℝ, ℝ)
            (Lbar ∘ parabolaImmersion ∘ WithMetric.ofWithMetric) x) = -8 := by
  have hw := Optimization.NaturalGradient.parabolaImmersion_pullback_ngd_witness
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩

/-- Surjective diffeomorphism witness `ℝ² → ℝ²` illustrating full recovery of `-grad Lbar`. -/
theorem pullbackNgd_diffeo_witness (c x₀ : EuclideanSpace ℝ (Fin 2)) :
    let gN := riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))
    let hf := contMDiff_shearCLE
    let hinj := injective_mfderiv_shearCLE
    let gM := gN.pullback (shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) hf hinj
    let Lbar : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2
    let x : WithMetric gM := WithMetric.toWithMetric gM x₀
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∘
          WithMetric.ofWithMetric) x
        (-mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Lbar ∘ (shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∘
            WithMetric.ofWithMetric) x) =
      -mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Lbar (shearCLE x₀) :=
  Optimization.NaturalGradient.shearEquiv_pullback_ngd_witness c x₀

/-- Pushforward projection identity for `generalizedNgdDirection`: when `G_Y.PosDef` and
`Function.Injective J.mulVecLin`, pushing forward `-generalizedNgdDirection` under `J` equals
`-metricOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)`. -/
theorem generalizedNgdDirection_pushforward_proj {n m : ℕ}
    {J : Matrix (Fin n) (Fin m) ℝ} {G_Y : Matrix (Fin n) (Fin n) ℝ}
    (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin) (g_Lbar : Fin n → ℝ) :
    J *ᵥ (-(generalizedNgdDirection J G_Y
        ((WithLp.equiv 2 (Fin m → ℝ)).symm (Jᵀ *ᵥ g_Lbar))).ofLp) =
      -metricOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) := by
  have hvec : (generalizedNgdDirection J G_Y
      ((WithLp.equiv 2 (Fin m → ℝ)).symm (Jᵀ *ᵥ g_Lbar))).ofLp =
      (pullbackMetric J G_Y)⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar) := rfl
  rw [hvec, ← Matrix.neg_mulVec]
  exact pullbackNgd_pushforward_coord hG hJ g_Lbar

end PushforwardProjection

/-! ### 2. Rank-Deficient Pullback NGD and Target-Direction Alignment -/

section RankDeficientAndAlignment

/-- Rank-deficient pullback NGD pushforward projection: for any positive-definite ambient metric
`G_Y`, arbitrary Jacobian `J : Matrix (Fin n) (Fin m) ℝ` (without injectivity), and gradient
`g_Lbar : Fin n → ℝ`, `dx := pinvPullbackNgdDir J G_Y g_Lbar` solves
`pullbackMetric J G_Y *ᵥ dx = -(Jᵀ *ᵥ g_Lbar)` and pushes forward under `J` to
`-rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)`, and every solution `dx'` of the normal
equation has the identical pushforward. -/
theorem pullbackNgd_pushforward_rankDeficient {n m : ℕ}
    (J : Matrix (Fin n) (Fin m) ℝ) {G_Y : Matrix (Fin n) (Fin n) ℝ}
    (hG : G_Y.PosDef) (g_Lbar : Fin n → ℝ) :
    let dx := pinvPullbackNgdDir J G_Y g_Lbar
    pullbackMetric J G_Y *ᵥ dx = -(Jᵀ *ᵥ g_Lbar) ∧
      J *ᵥ dx = -rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) ∧
      ∀ dx' : Fin m → ℝ, pullbackMetric J G_Y *ᵥ dx' = -(Jᵀ *ᵥ g_Lbar) →
        J *ᵥ dx' = -rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) := by
  intro dx
  have hsol : pullbackMetric J G_Y *ᵥ dx = -(Jᵀ *ᵥ g_Lbar) :=
    Optimization.NaturalGradient.pullbackMetricMatrix_mulVec_pinvPullbackNgdDir J hG g_Lbar
  refine ⟨hsol,
    Optimization.NaturalGradient.mulVec_eq_neg_rangeOrthProjMatrix_of_pullbackMetricMatrix
      hG g_Lbar dx hsol,
    fun dx' hdx' ↦
      Optimization.NaturalGradient.mulVec_eq_neg_rangeOrthProjMatrix_of_pullbackMetricMatrix
        hG g_Lbar dx' hdx'⟩

/-- `G_Y`-Pythagorean decomposition for projected updates `dy = rangeOrthProjMatrix J G_Y *ᵥ dy_nat`
relative to an ambient target direction (`NG.tex` Eq. `\ref{eqn:criterion_y2}`). -/
theorem pullbackNgd_target_pythagoras {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (dy dy_nat target : Fin n → ℝ)
    (hdy : dy = rangeOrthProjMatrix J G_Y *ᵥ dy_nat) :
    let P := rangeOrthProjMatrix J G_Y
    metricQuadNormSq G_Y (dy - target) =
      metricQuadNormSq G_Y ((1 - P) *ᵥ target) + metricQuadNormSq G_Y (dy - P *ᵥ target) :=
  Optimization.NaturalGradient.pullbackNgd_target_pythagoras J hG dy dy_nat target hdy

/-- Three-term `G_Y`-metric target-direction alignment error bound corresponding to the three
design conditions (`NG.tex` Eqs. `\ref{eqn:criterion_y}` and `\ref{eqn:criterion_y2}`):
(1) ambient natural-gradient alignment `dy_nat - (y_min - y)`,
(2) relative surjectivity residual `(1 - rangeOrthProjMatrix J G_Y) *ᵥ dy_nat`, and
(3) minimizer closeness `y_fxmin - y_min`. -/
theorem pullbackNgd_target_error_bound {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    (dy dy_nat y y_min y_fxmin : Fin n → ℝ)
    (hdy : dy = rangeOrthProjMatrix J G_Y *ᵥ dy_nat) :
    Real.sqrt (metricQuadNormSq G_Y (dy - (y_fxmin - y))) ≤
      Real.sqrt (metricQuadNormSq G_Y (dy_nat - (y_min - y))) +
        Real.sqrt (metricQuadNormSq G_Y ((1 - rangeOrthProjMatrix J G_Y) *ᵥ dy_nat)) +
        Real.sqrt (metricQuadNormSq G_Y (y_fxmin - y_min)) :=
  Optimization.NaturalGradient.pullbackNgd_target_error_bound J hG dy dy_nat y y_min y_fxmin hdy

/-- Exact target-direction recovery when the three alignment conditions hold simultaneously:
`dy_nat = y_min - y`, `y_min - y ∈ LinearMap.range J.mulVecLin`, and `y_fxmin = y_min`. -/
theorem pullbackNgd_target_exact_of_aligned {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    (dy dy_nat y y_min y_fxmin : Fin n → ℝ)
    (hdy : dy = rangeOrthProjMatrix J G_Y *ᵥ dy_nat)
    (hnat : dy_nat = y_min - y)
    (hrange : y_min - y ∈ LinearMap.range J.mulVecLin)
    (hmin : y_fxmin = y_min) :
    dy = y_fxmin - y :=
  Optimization.NaturalGradient.pullbackNgd_target_exact_of_aligned
    J hG dy dy_nat y y_min y_fxmin hdy hnat hrange hmin

/-- Concrete two-dimensional rank-deficient pullback witness with singular pullback metric
(`det = 0`), non-trivial range projection, minimum-norm normal-equation solve, and strict
first-order descent. -/
theorem witnessRankDeficientPullback_fin_two (g_Lbar : Fin 2 → ℝ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun α _ ↦ if α = 0 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := rangeOrthProjMatrix J witnessMetric2
    let dx := pinvPullbackNgdDir J witnessMetric2 g_Lbar
    (pullbackMetricMatrix J witnessMetric2).det = 0 ∧
      ¬ (pullbackMetricMatrix J witnessMetric2).PosDef ∧
      P = Matrix.of (fun i j ↦ if i = 0 then (if j = 0 then 1 else 1 / 2) else 0) ∧
      pullbackMetricMatrix J witnessMetric2 *ᵥ dx = -(Jᵀ *ᵥ g_Lbar) ∧
      J *ᵥ dx = -P *ᵥ (witnessMetric2⁻¹ *ᵥ g_Lbar) ∧
      (Jᵀ *ᵥ (![2, 0] : Fin 2 → ℝ)) ⬝ᵥ
        pinvPullbackNgdDir J witnessMetric2 (![2, 0] : Fin 2 → ℝ) < 0 :=
  Optimization.NaturalGradient.witnessRankDeficientPullback_fin_two g_Lbar

end RankDeficientAndAlignment

/-! ### 3. Compiled-Source Statement Clarification Counterexamples and Sharp Repaired Theorems -/

section StatementClarifications

/-- **Erratum 1 Counterexample (Appendix A projection transpose omission)**:
For the positive-definite metric `G_Y = [[2, 1], [1, 2]]`, injective column Jacobian `J = [1; 0]`,
and `G_Y`-orthogonal projections `P = metricOrthProjMatrix J G_Y = [[1, 1/2], [0, 0]]` and
`Q = 1 - P`, the literal Appendix A identities `P * G_Y * Q = 0` and
`P *ᵥ (G_Y *ᵥ (-P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar))) = c • (P *ᵥ g_Lbar)` (for any nonzero proportionality
scalar `c ≠ 0`) both fail at `g_Lbar = [0, 1]`. -/
theorem erratum_appendix_projection_transpose_counterexample :
    let G_Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let J : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := metricOrthProjMatrix J G_Y
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1 - P
    let g_Lbar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    G_Y.PosDef ∧
      Function.Injective J.mulVecLin ∧
      P * G_Y * Q ≠ 0 ∧
      P *ᵥ g_Lbar ≠ 0 ∧
      ∀ c : ℝ, c ≠ 0 →
        P *ᵥ (G_Y *ᵥ (-P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar))) ≠ c • (P *ᵥ g_Lbar) := by
  intro G_Y J P Q g_Lbar
  have hG : G_Y.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [G_Y]
    · change 0 < v ⬝ᵥ (G_Y *ᵥ v)
      have hquad : v ⬝ᵥ (G_Y *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, G_Y, Matrix.of_apply, Fin.sum_univ_two]
        norm_num; ring
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra! h; exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
      rw [hquad]; rcases hne with h0 | h1 <;> positivity
  have hJ : Function.Injective J.mulVecLin := by
    refine (injective_iff_map_eq_zero J.mulVecLin).2 fun v hv ↦ ?_
    ext i; fin_cases i; simpa [J, Matrix.mulVec, dotProduct] using congrFun hv 0
  have hpull_pos : (pullbackMetric J G_Y).PosDef := pullbackMetric_posDef hG hJ
  have hinv_entry :
      (Optimization.NaturalGradient.pullbackMetricMatrix J G_Y)⁻¹ 0 0 = (2 : ℝ)⁻¹ := by
    have hmul := Matrix.mul_nonsing_inv (pullbackMetric J G_Y)
      ((Matrix.isUnit_iff_isUnit_det _).1 hpull_pos.isUnit)
    have h00 := congrFun (congrFun hmul 0) 0
    have hA00 : pullbackMetric J G_Y 0 0 = 2 := by
      simp [pullbackMetric_apply, J, G_Y, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.one_apply_eq, hA00] at h00
    change (2 : ℝ) * (Optimization.NaturalGradient.pullbackMetricMatrix J G_Y)⁻¹ 0 0 = 1 at h00
    linarith
  have hP_eq : P = Matrix.of (fun i j ↦ if i = 0 then (if j = 0 then 1 else 1 / 2) else 0) := by
    ext i j; dsimp only [P]; rw [Optimization.NaturalGradient.metricOrthProjMatrix_def]
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, Fin.sum_univ_two]
      rw [hinv_entry]; simp [J, G_Y]
  have hPGQ : P * G_Y * Q ≠ 0 := by
    intro h0; have h01 := congrFun (congrFun h0 0) 1
    simp only [Q, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, hP_eq, G_Y,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.zero_apply] at h01
    norm_num at h01
  have hPg0 : (P *ᵥ g_Lbar) 0 = 1 / 2 := by
    simp only [Matrix.mulVec, dotProduct, hP_eq, g_Lbar, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hPg_ne : P *ᵥ g_Lbar ≠ 0 := by
    intro h0; have := congrFun h0 0; rw [hPg0, Pi.zero_apply] at this; norm_num at this
  have hJt_g : Jᵀ *ᵥ g_Lbar = 0 := by
    ext i; fin_cases i; simp [J, g_Lbar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdy0 : -P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) = 0 := by
    rw [← pullbackNgd_pushforward_coord hG hJ g_Lbar, hJt_g]; simp
  refine ⟨hG, hJ, hPGQ, hPg_ne, fun c hc heq ↦ ?_⟩
  rw [hdy0, Matrix.mulVec_zero, Matrix.mulVec_zero] at heq
  have h0 := congrFun heq 0
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hPg0] at h0
  exact hc (by linarith)

/-- **Sharp Repaired Appendix A Projection Equations**:
When `G_Y` is positive definite and `J.mulVecLin` is injective, the `G_Y`-orthogonal projections
`P = metricOrthProjMatrix J G_Y` and `Q = 1 - P` satisfy the transposed orthogonality identity
`Pᵀ * G_Y * Q = 0`, the vector `dy = -P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)` solves
`Pᵀ *ᵥ (G_Y *ᵥ dy) = -(Pᵀ *ᵥ g_Lbar)`, and `dy` is the unique solution in `im P`. -/
theorem repaired_appendix_projection_equations {n m : ℕ}
    {J : Matrix (Fin n) (Fin m) ℝ} {G_Y : Matrix (Fin n) (Fin n) ℝ}
    (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin) (g_Lbar : Fin n → ℝ) :
    let P : Matrix (Fin n) (Fin n) ℝ := metricOrthProjMatrix J G_Y
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - P
    Pᵀ * G_Y * Q = 0 ∧
      Pᵀ *ᵥ (G_Y *ᵥ (-P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar))) = -(Pᵀ *ᵥ g_Lbar) ∧
      ∀ dy : Fin n → ℝ, P *ᵥ dy = dy →
        Pᵀ *ᵥ (G_Y *ᵥ dy) = -(Pᵀ *ᵥ g_Lbar) →
        dy = -P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) := by
  intro P Q
  have hG_inv : G_Y * G_Y⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G_Y ((Matrix.isUnit_iff_isUnit_det G_Y).1 hG.isUnit)
  have hSA : G_Y * P = Pᵀ * G_Y :=
    Optimization.NaturalGradient.metricOrthProjMatrix_selfAdjoint hG hJ
  have hPP : P * P = P :=
    Optimization.NaturalGradient.metricOrthProjMatrix_mul_self hG hJ
  have hPJ : P * J = J :=
    Optimization.NaturalGradient.metricOrthProjMatrix_mul_right hG hJ
  have horth : Pᵀ * G_Y * Q = 0 :=
    Optimization.NaturalGradient.metricOrthProjMatrix_orth hG hJ
  have heq : Pᵀ *ᵥ (G_Y *ᵥ (-P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar))) = -(Pᵀ *ᵥ g_Lbar) := by
    calc
      Pᵀ *ᵥ (G_Y *ᵥ (-P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)))
        = -(Pᵀ *ᵥ (G_Y *ᵥ (P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)))) := by
            rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_neg]
      _ = -((Pᵀ * G_Y * P) *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = -((G_Y * (P * P)) *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)) := by rw [← hSA, Matrix.mul_assoc]
      _ = -((Pᵀ * G_Y) *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)) := by rw [hPP, hSA]
      _ = -(Pᵀ *ᵥ ((G_Y * G_Y⁻¹) *ᵥ g_Lbar)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = -(Pᵀ *ᵥ g_Lbar) := by rw [hG_inv, Matrix.one_mulVec]
  refine ⟨horth, heq, fun dy hPdy hsol ↦ ?_⟩
  let A := pullbackMetric J G_Y
  have hA_pos : A.PosDef := pullbackMetric_posDef hG hJ
  have hA_inv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).1 hA_pos.isUnit)
  let v : Fin m → ℝ := (A⁻¹ * Jᵀ * G_Y) *ᵥ dy
  have hdy_Jv : dy = J *ᵥ v := by
    calc
      dy = P *ᵥ dy := hPdy.symm
      _ = (J * (A⁻¹ * Jᵀ * G_Y)) *ᵥ dy := by
            have hA : Optimization.NaturalGradient.pullbackMetricMatrix J G_Y = A := rfl
            dsimp only [P]
            rw [Optimization.NaturalGradient.metricOrthProjMatrix_def, hA]
            simp only [Matrix.mul_assoc]
      _ = J *ᵥ v := (Matrix.mulVec_mulVec _ _ _).symm
  have hJtPt : Jᵀ * Pᵀ = Jᵀ := by rw [← Matrix.transpose_mul, hPJ]
  have hAv : A *ᵥ v = -(Jᵀ *ᵥ g_Lbar) := by
    calc
      A *ᵥ v = (Jᵀ * G_Y * J) *ᵥ v := by dsimp only [A]; rw [pullbackMetric_def]
      _ = (Jᵀ * G_Y) *ᵥ (J *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = ((Jᵀ * Pᵀ) * G_Y) *ᵥ (J *ᵥ v) := by rw [hJtPt]
      _ = Jᵀ *ᵥ (Pᵀ *ᵥ (G_Y *ᵥ dy)) := by
            rw [← hdy_Jv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = Jᵀ *ᵥ (-(Pᵀ *ᵥ g_Lbar)) := by rw [hsol]
      _ = -((Jᵀ * Pᵀ) *ᵥ g_Lbar) := by rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      _ = -(Jᵀ *ᵥ g_Lbar) := by rw [hJtPt]
  have hv_eq : v = -(A⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar)) := by
    calc
      v = (A⁻¹ * A) *ᵥ v := by rw [hA_inv, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = A⁻¹ *ᵥ (-(Jᵀ *ᵥ g_Lbar)) := by rw [hAv]
      _ = -(A⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar)) := Matrix.mulVec_neg _ _
  rw [hdy_Jv, hv_eq, ← Matrix.neg_mulVec]
  dsimp only [A, P]
  exact pullbackNgd_pushforward_coord hG hJ g_Lbar

/-- **Erratum 2 Counterexample (Finite-radius nonlinear sphere maximizer vs. gradient)**:
For `L(x) = (1 / 2) * (x₀ ^ 2 + 10 * x₁ ^ 2)` on `EuclideanSpace ℝ (Fin 2)` at `x₀ = (1, 0)` and
step radius `ε = 1`, the exact unit-sphere maximizer of `dx ↦ L (x₀ + dx)` is
`dx_max = (1 / 9) • e₀ + (4 * √5 / 9) • e₁` (`‖dx_max‖ = 1`), whereas `gradient L x₀ = x₀ = e₀`
is orthogonal to `e₁`. Consequently `-dx_max` is not proportional to `-gradient L x₀` for any
scalar `c : ℝ`, and even the orthogonal unit vector `e₁` yields a strictly larger value
`L (x₀ + gradient L x₀) < L (x₀ + e₁)` than `gradient L x₀`. -/
theorem erratum_steepest_descent_nonlinear_max_counterexample :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 10 * x 1 ^ 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let dx_max : EuclideanSpace ℝ (Fin 2) :=
      (1 / 9 : ℝ) • x₀ + (4 * Real.sqrt 5 / 9 : ℝ) • e₁
    ‖dx_max‖ = 1 ∧
      (∀ dx : EuclideanSpace ℝ (Fin 2), ‖dx‖ = 1 → L (x₀ + dx) ≤ L (x₀ + dx_max)) ∧
      gradient L x₀ = x₀ ∧
      (∀ c : ℝ, -dx_max ≠ c • (-gradient L x₀)) ∧
      ‖e₁‖ = 1 ∧
      inner ℝ (gradient L x₀) e₁ = 0 ∧
      L (x₀ + gradient L x₀) < L (x₀ + e₁) := by
  intro L x₀ e₁ dx_max
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have hx₀0 : x₀ 0 = 1 := by simp [x₀, EuclideanSpace.single]
  have hx₀1 : x₀ 1 = 0 := by simp [x₀, EuclideanSpace.single]
  have he₁0 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.single]
  have he₁1 : e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
  have hdx0 : dx_max 0 = 1 / 9 := by simp [dx_max, hx₀0, he₁0]
  have hdx1 : dx_max 1 = 4 * Real.sqrt 5 / 9 := by simp [dx_max, hx₀1, he₁1]
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnorm_dx : ‖dx_max‖ = 1 := by
    have hsq : ‖dx_max‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hdx0, hdx1]; nlinarith [hsqrt5]
    nlinarith [norm_nonneg dx_max]
  have hL_max_val : L (x₀ + dx_max) = 50 / 9 := by
    simp only [L, PiLp.add_apply, hx₀0, hx₀1, hdx0, hdx1]; nlinarith [hsqrt5]
  have hmax : ∀ dx : EuclideanSpace ℝ (Fin 2), ‖dx‖ = 1 → L (x₀ + dx) ≤ L (x₀ + dx_max) := by
    intro dx hdx
    have hunit : dx 0 ^ 2 + dx 1 ^ 2 = 1 := by
      have hsq : ‖dx‖ ^ 2 = 1 := by rw [hdx, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    rw [hL_max_val]; simp only [L, PiLp.add_apply, hx₀0, hx₀1]; nlinarith [sq_nonneg (dx 0 - 1 / 9)]
  have hgrad : gradient L x₀ = x₀ := by
    have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x₀ :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x₀ :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hL_fderiv := ((hp0.pow 2).add ((hp1.pow 2).const_mul 10)).const_mul (1 / 2 : ℝ)
    have hdual : HasFDerivAt L
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x₀) x₀ := by
      convert hL_fderiv using 1
      ext v; simp [hx₀0, hx₀1, PiLp.inner_apply, Fin.sum_univ_two]
    rw [← hasGradientAt_iff_hasFDerivAt] at hdual
    exact hdual.gradient
  have hnot_prop : ∀ c : ℝ, -dx_max ≠ c • (-gradient L x₀) := by
    intro c heq; rw [hgrad] at heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hdx1, hx₀1] at h1
    have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hnorm_e1 : ‖e₁‖ = 1 := horth.1 1
  have hinner_orth : inner ℝ (gradient L x₀) e₁ = 0 := by rw [hgrad]; exact horth.2 (by decide)
  have hlt : L (x₀ + gradient L x₀) < L (x₀ + e₁) := by
    rw [hgrad]; simp only [L, PiLp.add_apply, hx₀0, hx₀1, he₁0, he₁1]; norm_num
  exact ⟨hnorm_dx, hmax, hgrad, hnot_prop, hnorm_e1, hinner_orth, hlt⟩

/-- **Sharp Repaired Steepest Descent Theorem** (Fig. `\ref{fig:constraint_x}`):
1. On any smooth Riemannian manifold `(X, g_X)`, for `mgradient I L x ≠ 0` and `ε > 0`, the
   normalized negative gradient `steepestDescentDir I L x ε = -(ε / ‖grad L x‖) • grad L x`
   has norm `ε` and uniquely minimizes the linearized objective `mvfderiv I L x v` over
   `{v | ‖v‖ = ε}`.
2. On a finite-dimensional real inner product space `E`, if `L : E → ℝ` is differentiable at `x`
   with nonzero gradient `g = gradient L x`, and `dx ε` achieves at least the objective value of
   `(ε / ‖g‖) • g` on the `ε`-sphere (`‖dx ε‖ = ε`), then the rescaled direction `-(1 / ε) • dx ε`
   converges to `-(1 / ‖g‖) • g` as `ε → 0⁺`. -/
theorem repaired_steepest_descent_first_order.{u, v, w, u'} :
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {X : Type w} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
      [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
      (L : X → ℝ) (x : X) (ε : ℝ),
      mgradient I L x ≠ 0 → 0 < ε →
      ‖steepestDescentDir I L x ε‖ = ε ∧
        ∀ v : TangentSpace I x, ‖v‖ = ε →
          mvfderiv I L x (steepestDescentDir I L x ε) ≤ mvfderiv I L x v ∧
            (mvfderiv I L x (steepestDescentDir I L x ε) = mvfderiv I L x v →
              v = steepestDescentDir I L x ε)) ∧
      (∀ {E : Type u'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (L : E → ℝ) (x : E),
        DifferentiableAt ℝ L x → gradient L x ≠ 0 →
        ∀ dx : ℝ → E,
          (∀ ε : ℝ, 0 < ε → ‖dx ε‖ = ε) →
          (∀ ε : ℝ, 0 < ε → L (x + (ε / ‖gradient L x‖) • gradient L x) ≤ L (x + dx ε)) →
          Filter.Tendsto (fun ε ↦ -((1 / ε) • dx ε))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (-(1 / ‖gradient L x‖) • gradient L x))) := by
  refine ⟨fun L x ε hg hε ↦ ⟨norm_steepestDescentDir hg hε.le, fun v hv ↦
    ⟨steepestDescent_firstOrder_min hg hε hv,
      (steepestDescent_firstOrder_unique hg hε hv).1⟩⟩, ?_⟩
  intro E _ _ _ L x hL hg dx hnorm hmax
  set g := gradient L x
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hfderiv : HasFDerivAt L (InnerProductSpace.toDual ℝ E g) x := by
    rw [← hasGradientAt_iff_hasFDerivAt]; exact hL.hasGradientAt
  have htend0 : Filter.Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (tendsto_id : Filter.Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  have hlo : (fun h : E ↦ L (x + h) - L x - inner ℝ g h) =o[𝓝 (0 : E)] id :=
    (hfderiv.isLittleO.comp_tendsto htend0).congr'
      (Eventually.of_forall fun h ↦ by simp [add_sub_cancel_left])
      (Eventually.of_forall fun h ↦ by simp [add_sub_cancel_left])
  let u₀ : E := (1 / ‖g‖) • g
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hg_pos),
      one_div_mul_cancel hg_pos.ne']
  have hu₀_inner : inner ℝ g u₀ = ‖g‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      one_div_mul_cancel hg_pos.ne', one_mul]
  have htend_u : Filter.Tendsto (fun ε ↦ (1 / ε) • dx ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 u₀) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    have hδ' : 0 < (δ ^ 2 / 4) * ‖g‖ / 4 := by positivity
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.1 (hlo.bound hδ')
    refine ⟨r, hr_pos, fun {ε} hε_mem hε_dist ↦ ?_⟩
    have hε : 0 < ε := hε_mem
    have hε_lt : ε < r := by simpa [Real.dist_eq, sub_zero, abs_of_pos hε] using hε_dist
    let u : E := (1 / ε) • dx ε
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hε), hnorm ε hε,
        one_div_mul_cancel hε.ne']
    have hgu : inner ℝ g (dx ε) = ε * inner ℝ g u := by
      dsimp [u]; rw [inner_smul_right]; field_simp [hε.ne']
    have hu₀_eq : (ε / ‖g‖) • g = ε • u₀ := by rw [smul_smul, mul_one_div]
    have hgeu : inner ℝ g (ε • u₀) = ε * ‖g‖ := by rw [inner_smul_right, hu₀_inner]
    have hbound : ∀ w : E, ‖w‖ = ε →
        ‖L (x + w) - L x - inner ℝ g w‖ ≤ ((δ ^ 2 / 4) * ‖g‖ / 4) * ε := fun w hw ↦ by
      have hmem : w ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, hw]; exact hε_lt
      have hb := hr hmem
      change ‖L (x + w) - L x - inner ℝ g w‖ ≤ ((δ ^ 2 / 4) * ‖g‖ / 4) * ‖w‖ at hb
      rw [hw] at hb; exact hb
    have hrem1 := hbound (dx ε) (hnorm ε hε)
    have hrem2 := hbound (ε • u₀) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, hu₀_norm, mul_one])
    have hle_L : L (x + ε • u₀) ≤ L (x + dx ε) := by rw [← hu₀_eq]; exact hmax ε hε
    have hinner_diff : ε * (‖g‖ - inner ℝ g u) ≤ ((δ ^ 2 / 4) * ‖g‖ / 2) * ε := by
      have hid : ε * (‖g‖ - inner ℝ g u) = inner ℝ g (ε • u₀) - inner ℝ g (dx ε) := by
        rw [hgeu, hgu]; ring
      have hsub : inner ℝ g (ε • u₀) - inner ℝ g (dx ε) ≤
          (L (x + dx ε) - L x - inner ℝ g (dx ε)) -
            (L (x + ε • u₀) - L x - inner ℝ g (ε • u₀)) := by linarith
      have habs : (L (x + dx ε) - L x - inner ℝ g (dx ε)) -
          (L (x + ε • u₀) - L x - inner ℝ g (ε • u₀)) ≤
          ‖L (x + dx ε) - L x - inner ℝ g (dx ε)‖ +
            ‖L (x + ε • u₀) - L x - inner ℝ g (ε • u₀)‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [le_abs_self (L (x + dx ε) - L x - inner ℝ g (dx ε)),
          neg_le_abs (L (x + ε • u₀) - L x - inner ℝ g (ε • u₀))]
      linarith
    have hgap : ‖g‖ - inner ℝ g u ≤ (δ ^ 2 / 4) * ‖g‖ / 2 := by nlinarith
    have hdist_sq : dist u u₀ ^ 2 ≤ δ ^ 2 / 4 := by
      rw [dist_eq_norm, norm_sub_sq_real, hu_norm, hu₀_norm]
      have hiu : inner ℝ u u₀ = (1 / ‖g‖) * inner ℝ g u := by
        rw [inner_smul_right, real_inner_comm]
      rw [hiu]
      have hmul : (1 : ℝ) ^ 2 - 2 * ((1 / ‖g‖) * inner ℝ g u) + (1 : ℝ) ^ 2 =
          (2 / ‖g‖) * (‖g‖ - inner ℝ g u) := by field_simp [hg_pos.ne']; ring
      rw [hmul]
      calc
        (2 / ‖g‖) * (‖g‖ - inner ℝ g u) ≤ (2 / ‖g‖) * ((δ ^ 2 / 4) * ‖g‖ / 2) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = δ ^ 2 / 4 := by field_simp [hg_pos.ne']
    have hlt_sq : dist u u₀ ^ 2 < δ ^ 2 := by nlinarith [sq_pos_of_pos hδ]
    nlinarith [dist_nonneg (x := u) (y := u₀)]
  simpa [u₀, smul_neg] using htend_u.neg

end StatementClarifications

end Papers.arxiv_2210_02764

end
