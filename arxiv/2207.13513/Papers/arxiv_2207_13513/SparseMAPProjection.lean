module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Dalle, Léo Baty, Louis Bouvier,
   Axel Parmentier, "Learning with Combinatorial Optimization Layers: a Probabilistic Approach",
   arXiv:2207.13513 (v2), https://arxiv.org/abs/2207.13513. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.FenchelYoung
public import Papers.arxiv_2207_13513.Defs
public import Papers.arxiv_2207_13513.SimplexAndRegularization

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# SparseMAP Regularization and Simplex Projected-Gradient Fixed Points

Quadratic SparseMAP regularization $\Omega(\mu) = \frac{1}{2}\lVert\mu\rVert^2$ on polytopes
$\mathrm{conv}(\mathcal{V})$ via `VariationalAnalysis.extendedIndicatorCost`, exact identification
with `Optimization.projSimplex` and semismooth active-set Jacobians on $\Delta^d$, and the
Blondel et al. (2022, App. C) simplex projected-gradient fixed-point characterization for
`arXiv:2207.13513v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_13513.halfSqNormOmega`,
  `Papers.arxiv_2207_13513.inGamma0_halfSqNormOmega`,
  `Papers.arxiv_2207_13513.isRegularizedMaximizer_halfSqNormOmega_iff`,
  `Papers.arxiv_2207_13513.existsUnique_isRegularizedMaximizer_halfSqNormOmega`: SparseMAP
  regularizer, $\Gamma_0$ regularity, Euclidean projection equivalence, and unique attainment.
- `Papers.arxiv_2207_13513.isRegularizedMaximizer_halfSqNormOmega_basisVertices_iff`,
  `Papers.arxiv_2207_13513.isUniqueRegularizedMaximizer_halfSqNormOmega_basisVertices`,
  `Papers.arxiv_2207_13513.hasFDerivWithinAt_projSimplex_on_simplexPiece`,
  `Papers.arxiv_2207_13513.isStronglySemismooth_projSimplex_sparseMAP`: $\Delta^d$ SparseMAP
  identification with `Optimization.projSimplex`, `Optimization.simplexPieceJacobian`,
  `Optimization.hsJacobianSimplex`, and strong semismoothness.
- `Papers.arxiv_2207_13513.eq_projSimplex_sub_smul_iff`,
  `Papers.arxiv_2207_13513.isMinOn_stdSimplex_iff_eq_projSimplex`,
  `Papers.arxiv_2207_13513.simplexExpectationMap`,
  `Papers.arxiv_2207_13513.simplexPullbackGrad`,
  `Papers.arxiv_2207_13513.isRegularizedMaximizer_iff_eq_projSimplex_simplexExpectationMap`,
  `Papers.arxiv_2207_13513.isRegularizedMaximizer_halfSqNormOmega_iff_eq_projSimplex`: Blondel
  et al. (2022, App. C) simplex projected-gradient fixed-point characterization.

## Source correspondence

Anchored to `inferopt_paper_v2.tex` (`arXiv:2207.13513v2`,
lines 815–828):  (Blondel App. C fixed point and SparseMAP).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2207_13513

open Set WithLp
open scoped BigOperators InnerProductSpace NNReal ENNReal Topology

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### SparseMAP quadratic regularization and `Optimization.projSimplex` bridge -/

/-- Extended-real quadratic SparseMAP regularizer $\Omega(\mu) = \frac{1}{2} \lVert \mu \rVert_2^2$
on $\mathrm{conv}(\mathcal{V})$, taking value $+\infty$ outside $\mathrm{conv}(\mathcal{V})$,
realized via `VariationalAnalysis.extendedIndicatorCost`. -/
noncomputable def halfSqNormOmega {d : ℕ} (V : Finset Euc(d)) : Euc(d) → EReal :=
  VariationalAnalysis.extendedIndicatorCost (fun μ ↦ ‖μ‖ ^ 2 / 2)
    (convexHull ℝ (V : Set Euc(d)))

/-- Definitional unfolding of `halfSqNormOmega`. -/
theorem halfSqNormOmega_def {d : ℕ} (V : Finset Euc(d)) :
    halfSqNormOmega V =
      VariationalAnalysis.extendedIndicatorCost (fun μ ↦ ‖μ‖ ^ 2 / 2)
        (convexHull ℝ (V : Set Euc(d))) := by rfl

/-- On $\mathrm{conv}(\mathcal{V})$, `halfSqNormOmega V` evaluates to
$\frac{1}{2} \lVert \mu \rVert_2^2$. -/
@[simp]
theorem halfSqNormOmega_of_mem {d : ℕ} {V : Finset Euc(d)} {μ : Euc(d)}
    (hμ : μ ∈ convexHull ℝ (V : Set Euc(d))) :
    halfSqNormOmega V μ = ((‖μ‖ ^ 2 / 2 : ℝ) : EReal) :=
  VariationalAnalysis.extendedIndicatorCost_of_mem hμ

/-- Outside $\mathrm{conv}(\mathcal{V})$, `halfSqNormOmega V` evaluates to $+\infty$. -/
@[simp]
theorem halfSqNormOmega_of_notMem {d : ℕ} {V : Finset Euc(d)} {μ : Euc(d)}
    (hμ : μ ∉ convexHull ℝ (V : Set Euc(d))) : halfSqNormOmega V μ = ⊤ :=
  VariationalAnalysis.extendedIndicatorCost_of_notMem hμ

/-- `halfSqNormOmega V` never takes the value $-\infty$. -/
@[simp]
theorem halfSqNormOmega_ne_bot {d : ℕ} (V : Finset Euc(d)) (μ : Euc(d)) :
    halfSqNormOmega V μ ≠ ⊥ :=
  VariationalAnalysis.extendedIndicatorCost_ne_bot _ _ μ

/-- Effective domain of `halfSqNormOmega V` is the polytope $\mathrm{conv}(\mathcal{V})$. -/
@[simp]
theorem effectiveDomain_halfSqNormOmega {d : ℕ} (V : Finset Euc(d)) :
    Convex.effectiveDomain (halfSqNormOmega V) = convexHull ℝ (V : Set Euc(d)) := by
  ext μ
  simp [Convex.mem_effectiveDomain_iff, halfSqNormOmega,
    VariationalAnalysis.extendedIndicatorCost_ne_top_iff]

/-- Convexity of $\mu \mapsto \frac{1}{2}\lVert \mu \rVert_2^2$ on Euclidean space. -/
theorem convexOn_half_norm_sq (d : ℕ) :
    ConvexOn ℝ Set.univ (fun μ : Euc(d) ↦ ‖μ‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have h2 : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h2
  have hid : a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2) - ‖a • x + b • y‖ ^ 2 / 2 =
      (a * b / 2) * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by
    rw [h1]
    have ha1 : a * ‖x‖ ^ 2 = a * (a + b) * ‖x‖ ^ 2 := by rw [hab, mul_one]
    have hb1 : b * ‖y‖ ^ 2 = b * (a + b) * ‖y‖ ^ 2 := by rw [hab, mul_one]
    linarith
  have hnonneg : 0 ≤ (a * b / 2) * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg ha hb) (by norm_num)) h2
  simp only [smul_eq_mul]; linarith

/-- For any nonempty finite vertex set $\mathcal{V}$, `halfSqNormOmega V` belongs to
`VariationalAnalysis.InGamma0`. -/
theorem inGamma0_halfSqNormOmega {d : ℕ} {V : Finset Euc(d)} (hV : V.Nonempty) :
    VariationalAnalysis.InGamma0 (halfSqNormOmega V) :=
  VariationalAnalysis.inGamma0_extendedIndicatorCost
    ((Finset.coe_nonempty.mpr hV).convexHull)
    ((V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
    ((convexOn_half_norm_sq d).subset (Set.subset_univ _) (convex_convexHull ℝ _))
    (((continuous_norm.pow 2).div_const 2).continuousOn)

/-- SparseMAP equivalence: maximizing $\langle \theta, \mu \rangle - \frac{1}{2}\lVert\mu\rVert^2$
over $\mathrm{conv}(\mathcal{V})$ is equivalent to minimizing the squared Euclidean distance
$\lVert \mu - \theta \rVert^2$ over $\mathrm{conv}(\mathcal{V})$. -/
theorem isRegularizedMaximizer_halfSqNormOmega_iff {d : ℕ} (V : Finset Euc(d)) (θ μ : Euc(d)) :
    IsRegularizedMaximizer (halfSqNormOmega V) θ μ ↔
      μ ∈ convexHull ℝ (V : Set Euc(d)) ∧
        ∀ ν ∈ convexHull ℝ (V : Set Euc(d)), ‖μ - θ‖ ^ 2 ≤ ‖ν - θ‖ ^ 2 := by
  rw [isRegularizedMaximizer_iff, effectiveDomain_halfSqNormOmega]
  refine and_congr_right fun hμ ↦ forall₂_congr fun ν hν ↦ ?_
  rw [regularizedObj_def, regularizedObj_def, halfSqNormOmega_of_mem hμ,
    halfSqNormOmega_of_mem hν, EReal.toReal_coe, EReal.toReal_coe]
  have hnorm_μ : ‖μ - θ‖ ^ 2 = ‖μ‖ ^ 2 - 2 * ⟪θ, μ⟫_ℝ + ‖θ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hnorm_ν : ‖ν - θ‖ ^ 2 = ‖ν‖ ^ 2 - 2 * ⟪θ, ν⟫_ℝ + ‖θ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  constructor <;> intro h <;> linarith

/-- Every nonempty finite vertex set $\mathcal{V}$ admits a unique SparseMAP regularized maximizer
(Euclidean projection of $\theta$ onto $\mathrm{conv}(\mathcal{V})$). -/
theorem existsUnique_isRegularizedMaximizer_halfSqNormOmega {d : ℕ} {V : Finset Euc(d)}
    (hV : V.Nonempty) (θ : Euc(d)) :
    ∃! μ, IsRegularizedMaximizer (halfSqNormOmega V) θ μ := by
  set K : Set Euc(d) := convexHull ℝ (V : Set Euc(d))
  have hKne : K.Nonempty := (Finset.coe_nonempty.mpr hV).convexHull
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hKcomp : IsComplete K := (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isComplete
  rcases exists_norm_eq_iInf_of_complete_convex hKne hKcomp hKconv θ with ⟨μ, hμK, hμ_iInf⟩
  have hvar : ∀ ν ∈ K, ⟪θ - μ, ν - μ⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKconv hμK).mp hμ_iInf
  have hpyth : ∀ ν ∈ K, ‖μ - θ‖ ^ 2 + ‖ν - μ‖ ^ 2 ≤ ‖ν - θ‖ ^ 2 := fun ν hν ↦ by
    have hsub : ν - θ = (ν - μ) - (θ - μ) := by abel
    have hsq : ‖ν - θ‖ ^ 2 = ‖ν - μ‖ ^ 2 - 2 * ⟪θ - μ, ν - μ⟫_ℝ + ‖μ - θ‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, real_inner_comm, norm_sub_rev θ μ]
    linarith [hvar ν hν]
  refine ⟨μ, (isRegularizedMaximizer_halfSqNormOmega_iff V θ μ).mpr
    ⟨hμK, fun ν hν ↦ by linarith [hpyth ν hν, sq_nonneg ‖ν - μ‖]⟩, fun ν hν_max ↦ ?_⟩
  rcases (isRegularizedMaximizer_halfSqNormOmega_iff V θ ν).mp hν_max with ⟨hνK, hν_le⟩
  have hsq_zero : ‖ν - μ‖ ^ 2 = 0 :=
    le_antisymm (by linarith [hpyth ν hνK, hν_le μ hμK]) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- On the standard unit simplex $\Delta^d = \mathrm{conv}(\{\mathrm{e}_1,\dots,\mathrm{e}_d\})$
($d > 0$), SparseMAP regularized maximization coincides identically with `Optimization.projSimplex`.
-/
theorem isRegularizedMaximizer_halfSqNormOmega_basisVertices_iff {d : ℕ} (hd : 0 < d)
    (θ μ : Euc(d)) :
    IsRegularizedMaximizer (halfSqNormOmega (basisVertices d)) θ μ ↔
      μ = Optimization.projSimplex θ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [isRegularizedMaximizer_halfSqNormOmega_iff, convexHull_basisVertices_eq_stdSimplex]
  constructor
  · rintro ⟨hμ, hmin⟩
    have hp := Optimization.projSimplex_mem θ
    have hvi := Optimization.inner_sub_projSimplex_nonpos θ hμ
    have hpyth : ‖Optimization.projSimplex θ - θ‖ ^ 2 + ‖μ - Optimization.projSimplex θ‖ ^ 2 ≤
        ‖μ - θ‖ ^ 2 := by
      have hsub : μ - θ = (μ - Optimization.projSimplex θ) - (θ - Optimization.projSimplex θ) := by
        abel
      have hsq : ‖μ - θ‖ ^ 2 = ‖μ - Optimization.projSimplex θ‖ ^ 2 -
          2 * ⟪θ - Optimization.projSimplex θ, μ - Optimization.projSimplex θ⟫_ℝ +
          ‖Optimization.projSimplex θ - θ‖ ^ 2 := by
        rw [hsub, norm_sub_sq_real, real_inner_comm, norm_sub_rev θ]
      linarith
    have hsq0 : ‖μ - Optimization.projSimplex θ‖ ^ 2 = 0 :=
      le_antisymm (by linarith [hmin (Optimization.projSimplex θ) hp]) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro rfl
    refine ⟨Optimization.projSimplex_mem θ, fun ν hν ↦ ?_⟩
    have hvi := Optimization.inner_sub_projSimplex_nonpos θ hν
    have hsub : ν - θ = (ν - Optimization.projSimplex θ) - (θ - Optimization.projSimplex θ) := by
      abel
    have hsq : ‖ν - θ‖ ^ 2 = ‖ν - Optimization.projSimplex θ‖ ^ 2 -
        2 * ⟪θ - Optimization.projSimplex θ, ν - Optimization.projSimplex θ⟫_ℝ +
        ‖Optimization.projSimplex θ - θ‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, real_inner_comm, norm_sub_rev θ]
    linarith [sq_nonneg ‖ν - Optimization.projSimplex θ‖]

/-- For $d > 0$, `Optimization.projSimplex θ` is the unique regularized maximizer of
`halfSqNormOmega (basisVertices d)` at $\theta$. -/
theorem isUniqueRegularizedMaximizer_halfSqNormOmega_basisVertices {d : ℕ} (hd : 0 < d)
    (θ : Euc(d)) :
    IsUniqueRegularizedMaximizer (halfSqNormOmega (basisVertices d)) θ
      (Optimization.projSimplex θ) := by
  rw [isUniqueRegularizedMaximizer_iff]
  refine ⟨(isRegularizedMaximizer_halfSqNormOmega_basisVertices_iff hd θ _).mpr rfl, ?_⟩
  intro ν hν hle
  rw [effectiveDomain_halfSqNormOmega] at hν
  have hmax : IsRegularizedMaximizer (halfSqNormOmega (basisVertices d)) θ ν := by
    rw [isRegularizedMaximizer_iff, effectiveDomain_halfSqNormOmega]
    refine ⟨hν, fun w hw ↦ ?_⟩
    have hp := ((isRegularizedMaximizer_iff _ _ _).mp
      ((isRegularizedMaximizer_halfSqNormOmega_basisVertices_iff hd θ _).mpr rfl)).2
      w (by simpa [effectiveDomain_halfSqNormOmega] using hw)
    exact hp.trans hle
  exact (isRegularizedMaximizer_halfSqNormOmega_basisVertices_iff hd θ ν).mp hmax

/-- Piecewise-smooth active-set Jacobian of SparseMAP on $\Delta^d$: on each nonempty active face
`Optimization.simplexPiece S`, `Optimization.projSimplex` has exact within-derivative
`Optimization.simplexPieceJacobian S`, which belongs to `Optimization.hsJacobianSimplex θ`. -/
theorem hasFDerivWithinAt_projSimplex_on_simplexPiece {d : ℕ} (hd : 0 < d) {S : Finset (Fin d)}
    (hS : S.Nonempty) {θ : Euc(d)} (hθ : θ ∈ Optimization.simplexPiece S) :
    HasFDerivWithinAt (Optimization.projSimplex (d := Fin d))
      (Optimization.simplexPieceJacobian S) (Optimization.simplexPiece S) θ ∧
      Optimization.simplexPieceJacobian S ∈ Optimization.hsJacobianSimplex θ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨?_, ⟨S, hS, hθ, rfl⟩⟩
  exact ((Optimization.simplexPieceJacobian S).hasFDerivWithinAt.add_const _).congr
    (fun y hy ↦ Optimization.projSimplex_eq_on_simplexPiece hS hy)
    (Optimization.projSimplex_eq_on_simplexPiece hS hθ)

/-- Active-set Jacobian specialization using `Optimization.simplexActiveMatrix` and strong
semismoothness of SparseMAP on $\Delta^d$ (wrt both `Optimization.hsJacobianSimplex` and
`VariationalAnalysis.clarkeJacobian`). -/
theorem isStronglySemismooth_projSimplex_sparseMAP {d : ℕ} (hd : 0 < d) (θ : Euc(d)) :
    Optimization.simplexActiveMatrix θ ∈ Optimization.hsJacobianSimplex θ ∧
      HasFDerivWithinAt (Optimization.projSimplex (d := Fin d))
        (Optimization.simplexActiveMatrix θ)
        (Optimization.simplexPiece (Optimization.simplexActiveSupport θ)) θ ∧
      Optimization.IsStronglySemismoothWrtAt (Optimization.projSimplex (d := Fin d))
        Optimization.hsJacobianSimplex θ ∧
      Optimization.IsStronglySemismoothWrtAt (Optimization.projSimplex (d := Fin d))
        (VariationalAnalysis.clarkeJacobian (Optimization.projSimplex (d := Fin d))) θ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfd := (hasFDerivWithinAt_projSimplex_on_simplexPiece hd
    (Optimization.simplexActiveSupport_nonempty θ)
    (Optimization.mem_simplexPiece_simplexActiveSupport θ)).1
  exact ⟨Optimization.simplexActiveMatrix_mem_hsJacobianSimplex θ, hfd,
    Optimization.isStronglySemismoothWrtAt_projSimplex θ,
    Optimization.isStronglySemismoothWrtAt_clarkeJacobian_projSimplex θ⟩

/-! ### Simplex projected-gradient fixed point (Blondel et al. 2022, App. C) -/

/-- Projected-gradient fixed-point characterization on `Optimization.stdSimplex α`:
a point $p \in \Delta^\alpha$ satisfies first-order variational optimality
$\langle d_p, q - p \rangle \ge 0$ for all $q \in \Delta^\alpha$ if and only if
$p = \mathrm{proj}_{\Delta^\alpha}(p - \eta d_p)$ for any $\eta > 0$. -/
theorem eq_projSimplex_sub_smul_iff {α : Type*} [Fintype α] [Nonempty α]
    {η : ℝ} (hη : 0 < η) (d_p p : EuclideanSpace ℝ α) :
    (p ∈ Optimization.stdSimplex α ∧
        ∀ q ∈ Optimization.stdSimplex α, 0 ≤ ⟪d_p, q - p⟫_ℝ) ↔
      p = Optimization.projSimplex (p - η • d_p) := by
  rw [Optimization.eq_projSimplex_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ ?_
  have hid : ⟪(p - η • d_p) - p, q - p⟫_ℝ = -(η * ⟪d_p, q - p⟫_ℝ) := by
    rw [sub_sub_cancel_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  rw [hid, neg_nonpos, mul_nonneg_iff_right_nonneg_of_pos hη]

/-- Minimization of a convex differentiable function $h$ over `Optimization.stdSimplex α` is
equivalent to the projected-gradient fixed-point equation
$p = \mathrm{proj}_{\Delta^\alpha}(p - \eta \nabla h(p))$ ($\eta > 0$). -/
theorem isMinOn_stdSimplex_iff_eq_projSimplex {α : Type*} [Fintype α] [Nonempty α]
    {h : EuclideanSpace ℝ α → ℝ} (hconv : ConvexOn ℝ (Optimization.stdSimplex α) h)
    {d_p p : EuclideanSpace ℝ α} (hgrad : HasGradientAt h d_p p) {η : ℝ} (hη : 0 < η)
    (hp : p ∈ Optimization.stdSimplex α) :
    IsMinOn h (Optimization.stdSimplex α) p ↔ p = Optimization.projSimplex (p - η • d_p) := by
  rw [← eq_projSimplex_sub_smul_iff hη d_p p]
  refine ⟨fun hmin ↦ ⟨hp, fun q hq ↦ ?_⟩, ?_⟩
  · have hline : HasDerivAt (fun t : ℝ ↦ h (p + t • (q - p))) ⟪d_p, q - p⟫_ℝ 0 := by
      have hφ : HasDerivAt (fun t : ℝ ↦ p + t • (q - p)) (q - p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q - p)).const_add p
      have hfd : HasFDerivAt h (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ α) d_p)
          (p + (0 : ℝ) • (q - p)) := by
        simpa only [zero_smul, add_zero] using hgrad.hasFDerivAt
      convert hfd.comp_hasDerivAt 0 hφ using 1 <;> [rfl; simp]
    have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (h (p + t • (q - p)) - h p))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ⟪d_p, q - p⟫_ℝ) := by
      simpa [smul_eq_mul, zero_smul, add_zero] using hline.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 ≤ t⁻¹ * (h (p + t • (q - p)) - h p) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds one_pos] with t ht1 ht0
      have hpt : p + t • (q - p) = (1 - t) • p + t • q := by module
      have hmem : p + t • (q - p) ∈ Optimization.stdSimplex α :=
        hpt ▸ Optimization.convex_stdSimplex hp hq (by linarith [Set.mem_Iio.mp ht1])
          (Set.mem_Ioi.mp ht0).le (by ring)
      exact mul_nonneg (inv_nonneg.mpr (Set.mem_Ioi.mp ht0).le) (sub_nonneg.mpr (hmin hmem))
    exact ge_of_tendsto hslope hev
  · rintro ⟨_, hvi⟩ q hq
    have hline : HasDerivAt (fun t : ℝ ↦ h (p + t • (q - p))) ⟪d_p, q - p⟫_ℝ 0 := by
      have hφ : HasDerivAt (fun t : ℝ ↦ p + t • (q - p)) (q - p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q - p)).const_add p
      have hfd : HasFDerivAt h (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ α) d_p)
          (p + (0 : ℝ) • (q - p)) := by
        simpa only [zero_smul, add_zero] using hgrad.hasFDerivAt
      convert hfd.comp_hasDerivAt 0 hφ using 1 <;> [rfl; simp]
    have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (h (p + t • (q - p)) - h p))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ⟪d_p, q - p⟫_ℝ) := by
      simpa [smul_eq_mul, zero_smul, add_zero] using hline.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        t⁻¹ * (h (p + t • (q - p)) - h p) ≤ h q - h p := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds one_pos] with t ht1 ht0
      have ht0' : 0 < t := Set.mem_Ioi.mp ht0
      have ht1' : t < 1 := Set.mem_Iio.mp ht1
      have hpt : p + t • (q - p) = (1 - t) • p + t • q := by module
      have hc := hconv.2 hp hq (by linarith : 0 ≤ 1 - t) ht0'.le (by ring : 1 - t + t = 1)
      rw [← hpt] at hc
      rw [inv_mul_le_iff₀ ht0']
      simp only [smul_eq_mul] at hc
      linarith
    have hle := le_of_tendsto hslope hev
    change h p ≤ h q
    linarith [hvi q hq]

/-- Canonical bounded linear expectation map $p \mapsto \sum_{v \in \mathcal{V}} p_v v$ from
weights on $\mathcal{V}$ to $\mathbb{R}^d$ (Blondel et al. 2022, App. C). -/
noncomputable def simplexExpectationMap {d : ℕ} (V : Finset Euc(d)) :
    EuclideanSpace ℝ V →L[ℝ] Euc(d) :=
  ∑ v : V, (EuclideanSpace.proj v).smulRight v.1

@[simp]
theorem simplexExpectationMap_apply {d : ℕ} (V : Finset Euc(d)) (p : EuclideanSpace ℝ V) :
    simplexExpectationMap V p = ∑ v : V, p v • v.1 := by
  simp [simplexExpectationMap]

/-- Surjective identification between `Optimization.stdSimplex V` and $\mathrm{conv}(\mathcal{V})$
under `simplexExpectationMap V`. -/
theorem mem_convexHull_iff_exists_simplexExpectationMap {d : ℕ} (V : Finset Euc(d))
    (μ : Euc(d)) :
    μ ∈ convexHull ℝ (V : Set Euc(d)) ↔
      ∃ p ∈ Optimization.stdSimplex V, simplexExpectationMap V p = μ := by
  rw [convexHull_eq_setOf_expectation]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases (Finset.isSimplexWeightOn_iff).mp hq with ⟨hq₀, hq₁⟩
    refine ⟨toLp 2 (fun v : V ↦ q v.1), ?_, ?_⟩
    · rw [Optimization.mem_stdSimplex_iff]
      refine ⟨fun v ↦ hq₀ v.1 v.2, ?_⟩
      simpa [Finset.sum_attach] using hq₁
    · simp only [simplexExpectationMap_apply]
      exact Finset.sum_coe_sort V (fun v ↦ q v • v)
  · rintro ⟨p, hp, rfl⟩
    rw [Optimization.mem_stdSimplex_iff] at hp
    refine ⟨fun v ↦ if hv : v ∈ V then p ⟨v, hv⟩ else 0, (Finset.isSimplexWeightOn_iff).mpr
      ⟨fun v hv ↦ by simp [hv, hp.1], ?_⟩, ?_⟩
    · calc ∑ v ∈ V, (if hv : v ∈ V then p ⟨v, hv⟩ else 0) = ∑ v ∈ V.attach, p v := by
            rw [← Finset.sum_attach (s := V) (f := fun v ↦ if hv : v ∈ V then p ⟨v, hv⟩ else 0)]
            exact Finset.sum_congr rfl fun v _ ↦ by simp
        _ = 1 := hp.2
    · rw [simplexExpectationMap_apply, ← Finset.sum_attach (s := V)]
      exact Finset.sum_congr rfl fun v _ ↦ by simp

/-- Adjoint pullback gradient on $\Delta^{\mathcal{V}}$:
$(\nabla_p g(p, \theta))_v = \langle \nabla\Omega_0(\mathbb{E}_p[V]) - \theta, v \rangle$. -/
noncomputable def simplexPullbackGrad {d : ℕ} (V : Finset Euc(d)) (gradOmega : Euc(d) → Euc(d))
    (θ : Euc(d)) (p : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  toLp 2 (fun v : V ↦ ⟪gradOmega (simplexExpectationMap V p) - θ, v.1⟫_ℝ)

/-- Exact gradient of the simplex pullback $g(p, \theta) = \Omega_0(\mathbb{E}_p[V]) -
\langle \theta, \mathbb{E}_p[V] \rangle$ on $\mathbb{R}^{\mathcal{V}}$. -/
theorem hasGradientAt_simplexPullback {d : ℕ} (V : Finset Euc(d)) {Ω₀ : Euc(d) → ℝ}
    {gradOmega : Euc(d) → Euc(d)} (θ : Euc(d)) (p : EuclideanSpace ℝ V)
    (hΩ : HasGradientAt Ω₀ (gradOmega (simplexExpectationMap V p)) (simplexExpectationMap V p)) :
    HasGradientAt
      (fun q : EuclideanSpace ℝ V ↦
        Ω₀ (simplexExpectationMap V q) - ⟪θ, simplexExpectationMap V q⟫_ℝ)
      (simplexPullbackGrad V gradOmega θ p) p := by
  have hφ : HasFDerivAt (fun μ : Euc(d) ↦ Ω₀ μ - ⟪θ, μ⟫_ℝ)
      (innerSL ℝ (gradOmega (simplexExpectationMap V p) - θ)) (simplexExpectationMap V p) := by
    refine ((hasGradientAt_iff_hasFDerivAt.mp hΩ).sub (innerSL ℝ θ).hasFDerivAt).congr_fderiv ?_
    ext x; simp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hφ.comp p (simplexExpectationMap V).hasFDerivAt).congr_fderiv ?_
  ext q
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, simplexExpectationMap_apply, inner_sum,
    inner_smul_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, simplexPullbackGrad]

/-- Pullback optimality characterization (Blondel et al. 2022, App. C): for convex smooth
$\Omega_0$ on $\mathrm{conv}(\mathcal{V})$, $p \in \Delta^{\mathcal{V}}$ yields a regularized
maximizer $\mu = \sum_{v \in \mathcal{V}} p_v v$ of $\langle \theta, \mu \rangle - \Omega_0(\mu)$
if and only if $p$ is a fixed point of the simplex projected-gradient operator
$p \mapsto \mathrm{proj}_{\Delta^{\mathcal{V}}}(p - \eta \nabla_p g(p, \theta))$ ($\eta > 0$). -/
theorem isRegularizedMaximizer_iff_eq_projSimplex_simplexExpectationMap {d : ℕ}
    {V : Finset Euc(d)} (hV : V.Nonempty) {Ω₀ : Euc(d) → ℝ} {gradOmega : Euc(d) → Euc(d)}
    (hconv : ConvexOn ℝ (convexHull ℝ (V : Set Euc(d))) Ω₀)
    (hgrad : ∀ μ ∈ convexHull ℝ (V : Set Euc(d)), HasGradientAt Ω₀ (gradOmega μ) μ)
    {η : ℝ} (hη : 0 < η) (θ : Euc(d)) {p : EuclideanSpace ℝ V}
    (hp : p ∈ Optimization.stdSimplex V) :
    IsRegularizedMaximizer
        (VariationalAnalysis.extendedIndicatorCost Ω₀ (convexHull ℝ (V : Set Euc(d))))
        θ (simplexExpectationMap V p) ↔
      p = Optimization.projSimplex (p - η • simplexPullbackGrad V gradOmega θ p) := by
  have : Nonempty ↥V := hV.to_subtype
  let K : Set Euc(d) := convexHull ℝ (V : Set Euc(d))
  let g : EuclideanSpace ℝ V → ℝ :=
    fun q ↦ Ω₀ (simplexExpectationMap V q) - ⟪θ, simplexExpectationMap V q⟫_ℝ
  have hmemK : ∀ q ∈ Optimization.stdSimplex V, simplexExpectationMap V q ∈ K := fun q hq ↦
    (mem_convexHull_iff_exists_simplexExpectationMap V _).mpr ⟨q, hq, rfl⟩
  have hconv_g : ConvexOn ℝ (Optimization.stdSimplex V) g := by
    refine ⟨Optimization.convex_stdSimplex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hc := hconv.2 (hmemK x hx) (hmemK y hy) ha hb hab
    simp only [g, map_add, map_smul, inner_add_right, inner_smul_right, smul_eq_mul] at hc ⊢
    linarith
  have hdom : Convex.effectiveDomain (VariationalAnalysis.extendedIndicatorCost Ω₀ K) = K := by
    ext μ
    simp [Convex.mem_effectiveDomain_iff, VariationalAnalysis.extendedIndicatorCost_ne_top_iff]
  have hmin_iff : IsRegularizedMaximizer (VariationalAnalysis.extendedIndicatorCost Ω₀ K) θ
      (simplexExpectationMap V p) ↔ IsMinOn g (Optimization.stdSimplex V) p := by
    rw [isRegularizedMaximizer_iff, hdom]
    refine ⟨fun ⟨_, hopt⟩ q hq ↦ ?_, fun hmin ↦ ⟨hmemK p hp, fun ν hν ↦ ?_⟩⟩
    · have hle := hopt (simplexExpectationMap V q) (hmemK q hq)
      simp only [regularizedObj_def, VariationalAnalysis.extendedIndicatorCost_of_mem (hmemK p hp),
        VariationalAnalysis.extendedIndicatorCost_of_mem (hmemK q hq), EReal.toReal_coe] at hle
      dsimp [g]; linarith
    · rcases (mem_convexHull_iff_exists_simplexExpectationMap V ν).mp hν with ⟨q, hq, rfl⟩
      have hle := hmin hq; dsimp [g] at hle
      simp only [regularizedObj_def, VariationalAnalysis.extendedIndicatorCost_of_mem (hmemK p hp),
        VariationalAnalysis.extendedIndicatorCost_of_mem (hmemK q hq), EReal.toReal_coe]
      linarith
  rw [hmin_iff]
  exact isMinOn_stdSimplex_iff_eq_projSimplex hconv_g
    (hasGradientAt_simplexPullback V θ p (hgrad _ (hmemK p hp))) hη hp

/-- SparseMAP specialization of the Blondel et al. (2022, App. C) projected-gradient fixed-point
characterization: $p \in \Delta^{\mathcal{V}}$ solves the SparseMAP quadratic problem iff
$p = \mathrm{proj}_{\Delta^{\mathcal{V}}}(p - \eta \nabla_p (\frac{1}{2}\lVert \mathbb{E}_p[V]
- \theta \rVert^2))$. -/
theorem isRegularizedMaximizer_halfSqNormOmega_iff_eq_projSimplex {d : ℕ}
    {V : Finset Euc(d)} (hV : V.Nonempty) {η : ℝ} (hη : 0 < η) (θ : Euc(d))
    {p : EuclideanSpace ℝ V} (hp : p ∈ Optimization.stdSimplex V) :
    IsRegularizedMaximizer (halfSqNormOmega V) θ (simplexExpectationMap V p) ↔
      p = Optimization.projSimplex (p - η • simplexPullbackGrad V id θ p) := by
  have : Nonempty ↥V := hV.to_subtype
  have hgrad : ∀ μ ∈ convexHull ℝ (V : Set Euc(d)),
      HasGradientAt (fun x : Euc(d) ↦ ‖x‖ ^ 2 / 2) (id μ) μ := fun μ _ ↦
    hasGradientAt_iff_hasFDerivAt.mpr
      ((TauCeti.HasLipschitzGrad.hasFDerivAt TauCeti.hasLipschitzGrad_half_norm_sq μ).congr_fderiv
        (by ext x; simp))
  exact isRegularizedMaximizer_iff_eq_projSimplex_simplexExpectationMap hV
    ((convexOn_half_norm_sq d).subset (Set.subset_univ _) (convex_convexHull ℝ _))
    hgrad hη θ hp

end Papers.arxiv_2207_13513
