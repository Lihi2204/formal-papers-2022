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

public import PaperLib.Analysis.AbstractConvexity.Basic
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.FirstOrder.SemismoothProjection
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Combination

/-!
# Core Definitions for Probabilistic Combinatorial Optimization Layers

Core mathematical carriers, linear and componentwise Euclidean operators, combinatorial
optimization maximization oracles, probabilistic and regularized combinatorial optimization
layers, and additive and multiplicative Gaussian perturbations for `arXiv:2207.13513v2`.

## Main declarations

- `Papers.arxiv_2207_13513.onesVec`, `Papers.arxiv_2207_13513.hadamard`,
  `Papers.arxiv_2207_13513.invScaledVec`: Euclidean vector and componentwise operators
  (paired with `Optimization.diagCLM`, `Optimization.rankOneCLM`, and `InnerProductSpace.rankOne`).
- `Papers.arxiv_2207_13513.IsMaxOracle`, `Papers.arxiv_2207_13513.linMaxObj`,
  `Papers.arxiv_2207_13513.canonicalMaxOracle`: exact linear maximization oracles on a finite
  vertex set `V` and convex-hull maximization equivalence.
- `Papers.arxiv_2207_13513.probLayerExpectation`,
  `Papers.arxiv_2207_13513.hasFDerivAt_probLayerExpectation`: probabilistic combinatorial
  optimization layers over `Finset.IsSimplexWeightOn` and their general Jacobian formula.
- `Papers.arxiv_2207_13513.regularizedObj`,
  `Papers.arxiv_2207_13513.IsRegularizedMaximizer`,
  `Papers.arxiv_2207_13513.IsUniqueRegularizedMaximizer`: convex regularization layers over
  `Convex.effectiveDomain`.
- `Papers.arxiv_2207_13513.perturbedAdditiveProb`,
  `Papers.arxiv_2207_13513.perturbedAdditiveLayer`,
  `Papers.arxiv_2207_13513.perturbedAdditiveMaxObj`,
  `Papers.arxiv_2207_13513.perturbedAdditiveOmega`: additive Gaussian perturbation layer and
  associated Fenchel conjugate regularizer.
- `Papers.arxiv_2207_13513.logNormalFactor`, `Papers.arxiv_2207_13513.multPerturb`,
  `Papers.arxiv_2207_13513.perturbedMultiplicativeProb`,
  `Papers.arxiv_2207_13513.perturbedMultiplicativeLayer`,
  `Papers.arxiv_2207_13513.perturbedMultiplicativeScaled`,
  `Papers.arxiv_2207_13513.perturbedMultiplicativeMaxObj`,
  `Papers.arxiv_2207_13513.perturbedMultiplicativeOmega`: multiplicative log-normal
  perturbation layer and associated Fenchel conjugate regularizer.

## Source correspondence

Anchored to `inferopt_paper_v2.tex` (`arXiv:2207.13513v2`):
- Equations , , ,
  , ,
  , .

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement discrepancies
addressed in downstream modules.
-/

public section

namespace Papers.arxiv_2207_13513

open MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace NNReal ENNReal

/-! ### Componentwise Euclidean operations and rank-one / diagonal operators -/

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^d$. -/
def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 (fun _ ↦ (1 : ℝ))

theorem onesVec_def (d : ℕ) : onesVec d = toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl

@[simp]
theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := by rfl

/-- Componentwise (Hadamard) product $x \odot y$ on `EuclideanSpace ℝ (Fin d)`. -/
def hadamard {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 (fun i ↦ x i * y i)

theorem hadamard_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard x y = toLp 2 (fun i ↦ x i * y i) := by rfl

@[simp]
theorem hadamard_apply {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hadamard x y i = x i * y i := by rfl

theorem hadamard_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard x y = hadamard y x := by
  ext i; simp [mul_comm]

theorem hadamard_assoc {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamard (hadamard x y) z = hadamard x (hadamard y z) := by
  ext i; simp [mul_assoc]

@[simp]
theorem hadamard_onesVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hadamard x (onesVec d) = x := by
  ext i; simp

@[simp]
theorem onesVec_hadamard {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hadamard (onesVec d) x = x := by
  ext i; simp

theorem hadamard_add {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamard x (y + z) = hadamard x y + hadamard x z := by
  ext i; simp [mul_add]

theorem add_hadamard {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamard (x + y) z = hadamard x z + hadamard y z := by
  ext i; simp [add_mul]

theorem hadamard_sub {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamard x (y - z) = hadamard x y - hadamard x z := by
  ext i; simp [mul_sub]

theorem smul_hadamard {d : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    c • hadamard x y = hadamard (c • x) y := by
  ext i; simp [mul_assoc]

theorem hadamard_smul {d : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard x (c • y) = c • hadamard x y := by
  ext i; simp [mul_left_comm]

/-- Adjointness of Hadamard multiplication with respect to the Euclidean inner product:
$\langle x \odot y, z \rangle = \langle x, y \odot z \rangle$. -/
theorem inner_hadamard_left {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    ⟪hadamard x y, z⟫_ℝ = ⟪x, hadamard y z⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamard_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Componentwise reciprocal vector $(\varepsilon \theta)^{-1}$ with $i$-th entry
$(\varepsilon \theta_i)^{-1}$. -/
noncomputable def invScaledVec {d : ℕ} (ε : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  toLp 2 (fun i ↦ (ε * θ i)⁻¹)

theorem invScaledVec_def {d : ℕ} (ε : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    invScaledVec ε θ = toLp 2 (fun i ↦ (ε * θ i)⁻¹) := by rfl

@[simp]
theorem invScaledVec_apply {d : ℕ} (ε : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    invScaledVec ε θ i = (ε * θ i)⁻¹ := by rfl

/-- On matching dimensions, `Optimization.rankOneCLM` coincides with
`InnerProductSpace.rankOne ℝ`. -/
theorem rankOneCLM_eq_rankOne {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    Optimization.rankOneCLM u v = InnerProductSpace.rankOne ℝ u v := by rfl

/-- Right composition of `InnerProductSpace.rankOne ℝ u v` with `Optimization.diagCLM w.ofLp`
scales the right factor: $(u v^\top) \mathrm{diag}(w) = u (w \odot v)^\top$. -/
theorem rankOne_comp_diagCLM {d m : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v w : EuclideanSpace ℝ (Fin d)) :
    (InnerProductSpace.rankOne ℝ u v).comp (Optimization.diagCLM w.ofLp) =
      InnerProductSpace.rankOne ℝ u (hadamard w v) := by
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin d), Optimization.diagCLM w.ofLp x = hadamard w x :=
    fun x ↦ by ext j; simp [Optimization.diagCLM_apply]
  ext x i
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, hdiag]
  rw [← inner_hadamard_left v w x, hadamard_comm v w]

/-! ### Combinatorial optimization maximization oracles and polytopes -/

/-- An exact maximization oracle $f : \mathbb{R}^d \to \mathbb{R}^d$ for a finite vertex set
$\mathcal{V} \subset \mathbb{R}^d$ returns at every $\theta \in \mathbb{R}^d$ a feasible vertex
$f(\theta) \in \mathcal{V}$ maximizing $v \mapsto \langle \theta, v \rangle$. -/
def IsMaxOracle {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ θ, f θ ∈ V ∧ ∀ v ∈ V, ⟪θ, v⟫_ℝ ≤ ⟪θ, f θ⟫_ℝ

@[simp]
theorem isMaxOracle_iff {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsMaxOracle V f ↔ ∀ θ, f θ ∈ V ∧ ∀ v ∈ V, ⟪θ, v⟫_ℝ ≤ ⟪θ, f θ⟫_ℝ := by rfl

/-- Support function $\max_{v \in \mathcal{V}} \langle \theta, v \rangle$ of a nonempty finite
vertex set $\mathcal{V} \subset \mathbb{R}^d$. -/
noncomputable def linMaxObj {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  V.sup' hV (fun v ↦ ⟪θ, v⟫_ℝ)

theorem linMaxObj_def {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty)
    (θ : EuclideanSpace ℝ (Fin d)) :
    linMaxObj V hV θ = V.sup' hV (fun v ↦ ⟪θ, v⟫_ℝ) := by rfl

theorem le_linMaxObj {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))} (hV : V.Nonempty)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ V) (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪θ, v⟫_ℝ ≤ linMaxObj V hV θ :=
  Finset.le_sup' (fun w ↦ ⟪θ, w⟫_ℝ) hv

theorem IsMaxOracle.inner_eq_linMaxObj {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : IsMaxOracle V f)
    (hV : V.Nonempty) (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪θ, f θ⟫_ℝ = linMaxObj V hV θ := by
  refine le_antisymm ?_ ?_
  · exact le_linMaxObj hV (hf θ).1 θ
  · exact Finset.sup'_le hV _ fun v hv ↦ (hf θ).2 v hv

private noncomputable def listMaxOracleAux {d : ℕ} :
    (v₀ : EuclideanSpace ℝ (Fin d)) → List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | v₀, [], _ => v₀
  | v₀, v :: vs, θ =>
    let best := listMaxOracleAux v₀ vs θ
    if ⟪θ, best⟫_ℝ < ⟪θ, v⟫_ℝ then v else best

private lemma listMaxOracleAux_spec {d : ℕ} (v₀ : EuclideanSpace ℝ (Fin d))
    (vs : List (EuclideanSpace ℝ (Fin d))) (θ : EuclideanSpace ℝ (Fin d)) :
    listMaxOracleAux v₀ vs θ ∈ v₀ :: vs ∧
      ∀ w ∈ v₀ :: vs, ⟪θ, w⟫_ℝ ≤ ⟪θ, listMaxOracleAux v₀ vs θ⟫_ℝ := by
  induction vs with
  | nil =>
    simp [listMaxOracleAux]
  | cons v vs ih =>
    simp only [listMaxOracleAux]
    split_ifs with hlt
    · refine ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with hw₀ | hw'
      · rw [hw₀]
        exact (ih.2 v₀ (List.mem_cons_self ..)).trans hlt.le
      · rcases List.mem_cons.mp hw' with hwv | hw''
        · rw [hwv]
        · exact (ih.2 w (List.mem_cons_of_mem _ hw'')).trans hlt.le
    · push Not at hlt
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp ih.1 with hbest | hmem
        · rw [hbest]
          exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
      · intro w hw
        rcases List.mem_cons.mp hw with hw₀ | hw'
        · rw [hw₀]
          exact ih.2 v₀ (List.mem_cons_self ..)
        · rcases List.mem_cons.mp hw' with hwv | hw''
          · rw [hwv]
            exact hlt
          · exact ih.2 w (List.mem_cons_of_mem _ hw'')

private lemma measurable_listMaxOracleAux {d : ℕ} (v₀ : EuclideanSpace ℝ (Fin d))
    (vs : List (EuclideanSpace ℝ (Fin d))) :
    Measurable (listMaxOracleAux v₀ vs) := by
  induction vs with
  | nil => exact measurable_const
  | cons v vs ih =>
    simp only [listMaxOracleAux]
    have h1 : Measurable fun θ : EuclideanSpace ℝ (Fin d) ↦
        ⟪θ, listMaxOracleAux v₀ vs θ⟫_ℝ :=
      continuous_inner.measurable.comp (measurable_id.prodMk ih)
    have h2 : Measurable fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, v⟫_ℝ :=
      continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)
    exact Measurable.ite (measurableSet_lt h1 h2) measurable_const ih

/-- Canonical Borel-measurable tie-breaking maximization oracle on any nonempty finite vertex set
$\mathcal{V} \subset \mathbb{R}^d$. -/
noncomputable def canonicalMaxOracle {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : V.Nonempty) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  listMaxOracleAux hV.choose V.toList

/-- `canonicalMaxOracle` is a valid exact maximization oracle on `V`. -/
theorem isMaxOracle_canonicalMaxOracle {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : V.Nonempty) : IsMaxOracle V (canonicalMaxOracle V hV) := by
  intro θ
  have hspec := listMaxOracleAux_spec hV.choose V.toList θ
  refine ⟨?_, fun v hv ↦ hspec.2 v (List.mem_cons_of_mem _ (Finset.mem_toList.mpr hv))⟩
  change listMaxOracleAux hV.choose V.toList θ ∈ V
  rcases List.mem_cons.mp hspec.1 with h | h
  · rw [h]
    exact hV.choose_spec
  · exact Finset.mem_toList.mp h

/-- `canonicalMaxOracle` is Borel measurable. -/
theorem measurable_canonicalMaxOracle {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : V.Nonempty) : Measurable (canonicalMaxOracle V hV) :=
  measurable_listMaxOracleAux hV.choose V.toList

/-- Maximizing a linear objective $\mu \mapsto \langle \theta, \mu \rangle$ over the convex hull
$\mathrm{conv}(\mathcal{V})$ yields the same optimal value as maximizing over $\mathcal{V}$. -/
theorem sSup_inner_convexHull_eq_linMaxObj {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : V.Nonempty) (θ : EuclideanSpace ℝ (Fin d)) :
    sSup ((fun μ ↦ ⟪θ, μ⟫_ℝ) '' convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) =
      linMaxObj V hV θ := by
  have hbound : ∀ μ ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))),
      ⟪θ, μ⟫_ℝ ≤ linMaxObj V hV θ := by
    intro μ hμ
    rw [Finset.convexHull_eq] at hμ
    rcases hμ with ⟨w, hw₀, hw₁, rfl⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁, inner_sum]
    calc
      ∑ v ∈ V, ⟪θ, w v • id v⟫_ℝ = ∑ v ∈ V, w v * ⟪θ, v⟫_ℝ := by
        refine Finset.sum_congr rfl fun v _ ↦ by simp [inner_smul_right]
      _ ≤ ∑ v ∈ V, w v * linMaxObj V hV θ := by
        refine Finset.sum_le_sum fun v hv ↦
          mul_le_mul_of_nonneg_left (le_linMaxObj hV hv θ) (hw₀ v hv)
      _ = linMaxObj V hV θ := by rw [← Finset.sum_mul, hw₁, one_mul]
  refine le_antisymm ?_ ?_
  · refine csSup_le (((Finset.coe_nonempty.mpr hV).convexHull).image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact hbound μ hμ
  · refine Finset.sup'_le hV _ fun v hv ↦ ?_
    refine le_csSup ⟨linMaxObj V hV θ, ?_⟩
      ⟨v, subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) (Finset.mem_coe.mpr hv), rfl⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact hbound μ hμ

/-! ### Probability distributions on `V` and probabilistic CO layers -/

/-- Expectation mapping
$\widehat{f}(\theta) = \sum_{v \in \mathcal{V}} \widehat{p}(v \mid \theta) v$
of a probabilistic combinatorial optimization layer. -/
def probLayerExpectation {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ v ∈ V, p v θ • v

theorem probLayerExpectation_def {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    probLayerExpectation V p θ = ∑ v ∈ V, p v θ • v := by rfl

@[simp]
theorem probLayerExpectation_apply {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    probLayerExpectation V p θ i = ∑ v ∈ V, p v θ * v i := by
  simp [probLayerExpectation]

/-- The convex hull $\mathrm{conv}(\mathcal{V})$ coincides with the set of expectations of
simplex weights on $\mathcal{V}$. -/
theorem convexHull_eq_setOf_expectation {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) :
    convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) =
      {μ | ∃ q, V.IsSimplexWeightOn q ∧ ∑ v ∈ V, q v • v = μ} := by
  ext μ
  rw [Finset.convexHull_eq]
  constructor
  · rintro ⟨w, hw₀, hw₁, rfl⟩
    refine ⟨w, ⟨hw₀, hw₁⟩, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁]
    rfl
  · rintro ⟨q, ⟨hq₀, hq₁⟩, rfl⟩
    refine ⟨q, hq₀, hq₁, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hq₁]
    rfl

/-- Every probabilistic CO layer output belongs to $\mathrm{conv}(\mathcal{V})$. -/
theorem probLayerExpectation_mem_convexHull {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hp : V.IsSimplexWeightOn (fun v ↦ p v θ)) :
    probLayerExpectation V p θ ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [convexHull_eq_setOf_expectation]
  exact ⟨fun v ↦ p v θ, hp, rfl⟩

/-- Jacobian of a differentiable probabilistic CO layer:
$J_\theta \widehat{f}(\theta) =
\sum_{v \in \mathcal{V}} v \nabla_\theta \widehat{p}(v \mid \theta)^\top$. -/
theorem hasFDerivAt_probLayerExpectation {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (gp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d))
    (hp : ∀ v ∈ V, HasGradientAt (p v) (gp v) θ) :
    HasFDerivAt (probLayerExpectation V p)
      (∑ v ∈ V, Optimization.rankOneCLM v (gp v)) θ := by
  unfold probLayerExpectation
  refine HasFDerivAt.fun_sum fun v hv ↦ ?_
  refine ((hasGradientAt_iff_hasFDerivAt.mp (hp v hv)).smul_const v).congr_fderiv ?_
  ext x i
  simp [Optimization.rankOneCLM_apply]

/-! ### Regularized combinatorial optimization layers -/

/-- Regularized linear objective $\langle \theta, \mu \rangle - \Omega(\mu)$ evaluated on
$\mathrm{dom}(\Omega)$. -/
noncomputable def regularizedObj {d : ℕ} (Ω : EuclideanSpace ℝ (Fin d) → EReal)
    (θ μ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪θ, μ⟫_ℝ - (Ω μ).toReal

theorem regularizedObj_def {d : ℕ} (Ω : EuclideanSpace ℝ (Fin d) → EReal)
    (θ μ : EuclideanSpace ℝ (Fin d)) :
    regularizedObj Ω θ μ = ⟪θ, μ⟫_ℝ - (Ω μ).toReal := by rfl

/-- Predicate stating that $\mu \in \mathrm{dom}(\Omega)$ maximizes the regularized objective
$\nu \mapsto \langle \theta, \nu \rangle - \Omega(\nu)$ over $\mathrm{dom}(\Omega)$. -/
def IsRegularizedMaximizer {d : ℕ} (Ω : EuclideanSpace ℝ (Fin d) → EReal)
    (θ μ : EuclideanSpace ℝ (Fin d)) : Prop :=
  μ ∈ Convex.effectiveDomain Ω ∧
    ∀ ν ∈ Convex.effectiveDomain Ω, regularizedObj Ω θ ν ≤ regularizedObj Ω θ μ

@[simp]
theorem isRegularizedMaximizer_iff {d : ℕ} (Ω : EuclideanSpace ℝ (Fin d) → EReal)
    (θ μ : EuclideanSpace ℝ (Fin d)) :
    IsRegularizedMaximizer Ω θ μ ↔
      μ ∈ Convex.effectiveDomain Ω ∧
        ∀ ν ∈ Convex.effectiveDomain Ω, regularizedObj Ω θ ν ≤ regularizedObj Ω θ μ := by rfl

/-- Predicate stating that $\mu$ is the unique maximizer of
$\nu \mapsto \langle \theta, \nu \rangle - \Omega(\nu)$ over $\mathrm{dom}(\Omega)$. -/
def IsUniqueRegularizedMaximizer {d : ℕ} (Ω : EuclideanSpace ℝ (Fin d) → EReal)
    (θ μ : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsRegularizedMaximizer Ω θ μ ∧
    ∀ ν ∈ Convex.effectiveDomain Ω, regularizedObj Ω θ μ ≤ regularizedObj Ω θ ν → ν = μ

@[simp]
theorem isUniqueRegularizedMaximizer_iff {d : ℕ} (Ω : EuclideanSpace ℝ (Fin d) → EReal)
    (θ μ : EuclideanSpace ℝ (Fin d)) :
    IsUniqueRegularizedMaximizer Ω θ μ ↔
      IsRegularizedMaximizer Ω θ μ ∧
        ∀ ν ∈ Convex.effectiveDomain Ω,
          regularizedObj Ω θ μ ≤ regularizedObj Ω θ ν → ν = μ := by rfl

/-! ### Additive Gaussian perturbation layer and conjugate regularizer -/

/-- Probability mass
$\widehat{p}_\varepsilon^+(v \mid \theta) = \mathbb{P}(f(\theta + \varepsilon Z) = v)$
under additive standard Gaussian perturbation $Z \sim \mathcal{N}(0, I_d)$. -/
noncomputable def perturbedAdditiveProb {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ({u : EuclideanSpace ℝ (Fin d) | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (θ + ε • z)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem perturbedAdditiveProb_def {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v θ : EuclideanSpace ℝ (Fin d)) :
    perturbedAdditiveProb ε f v θ =
      ∫ z, ({u : EuclideanSpace ℝ (Fin d) | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (θ + ε • z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Expectation $\widehat{f}_\varepsilon^+(\theta) = \mathbb{E}[f(\theta + \varepsilon Z)]$ of the
additively perturbed combinatorial optimization layer. -/
noncomputable def perturbedAdditiveLayer {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z, f (θ + ε • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem perturbedAdditiveLayer_def {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    perturbedAdditiveLayer ε f θ =
      ∫ z, f (θ + ε • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Expected optimal value
$F_\varepsilon^+(\theta) =
\mathbb{E}[\max_{v \in \mathcal{V}} \langle \theta + \varepsilon Z, v \rangle]$
under additive Gaussian perturbation. -/
noncomputable def perturbedAdditiveMaxObj {d : ℕ} (ε : ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, linMaxObj V hV (θ + ε • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem perturbedAdditiveMaxObj_def {d : ℕ} (ε : ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty)
    (θ : EuclideanSpace ℝ (Fin d)) :
    perturbedAdditiveMaxObj ε V hV θ =
      ∫ z, linMaxObj V hV (θ + ε • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Implicit convex regularizer $\Omega_\varepsilon^+ = (F_\varepsilon^+)^*$ associated with
additive Gaussian perturbation via Fenchel conjugation. -/
noncomputable def perturbedAdditiveOmega {d : ℕ} (ε : ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty) :
    EuclideanSpace ℝ (Fin d) → EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun θ ↦ (perturbedAdditiveMaxObj ε V hV θ : EReal))

theorem perturbedAdditiveOmega_def {d : ℕ} (ε : ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty) :
    perturbedAdditiveOmega ε V hV =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun θ ↦ (perturbedAdditiveMaxObj ε V hV θ : EReal)) := by rfl

/-! ### Multiplicative log-normal perturbation layer and conjugate regularizer -/

/-- Unbiased log-normal multiplier $e^{\varepsilon z - \varepsilon^2 \mathbf{1} / 2}$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def logNormalFactor {d : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  toLp 2 (fun i ↦ Real.exp (ε * z i - ε ^ 2 / 2))

theorem logNormalFactor_def {d : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    logNormalFactor ε z = toLp 2 (fun i ↦ Real.exp (ε * z i - ε ^ 2 / 2)) := by rfl

@[simp]
theorem logNormalFactor_apply {d : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    logNormalFactor ε z i = Real.exp (ε * z i - ε ^ 2 / 2) := by rfl

/-- Sign-preserving multiplicatively perturbed objective direction
$\theta \odot e^{\varepsilon z - \varepsilon^2 \mathbf{1} / 2}$. -/
noncomputable def multPerturb {d : ℕ} (ε : ℝ) (θ z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  hadamard θ (logNormalFactor ε z)

theorem multPerturb_def {d : ℕ} (ε : ℝ) (θ z : EuclideanSpace ℝ (Fin d)) :
    multPerturb ε θ z = hadamard θ (logNormalFactor ε z) := by rfl

@[simp]
theorem multPerturb_apply {d : ℕ} (ε : ℝ) (θ z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    multPerturb ε θ z i = θ i * Real.exp (ε * z i - ε ^ 2 / 2) := by rfl

/-- Probability mass
$\widehat{p}_\varepsilon^\odot(v \mid \theta) =
\mathbb{P}(f(\theta \odot e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2}) = v)$
under multiplicative log-normal perturbation. -/
noncomputable def perturbedMultiplicativeProb {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ({u : EuclideanSpace ℝ (Fin d) | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (multPerturb ε θ z)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem perturbedMultiplicativeProb_def {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v θ : EuclideanSpace ℝ (Fin d)) :
    perturbedMultiplicativeProb ε f v θ =
      ∫ z, ({u : EuclideanSpace ℝ (Fin d) | f u = v}).indicator (fun _ ↦ (1 : ℝ))
        (multPerturb ε θ z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Expectation
$\widehat{f}_\varepsilon^\odot(\theta) =
\mathbb{E}[f(\theta \odot e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2})]$
of the multiplicatively perturbed combinatorial optimization layer. -/
noncomputable def perturbedMultiplicativeLayer {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z, f (multPerturb ε θ z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem perturbedMultiplicativeLayer_def {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    perturbedMultiplicativeLayer ε f θ =
      ∫ z, f (multPerturb ε θ z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Scaled expectation $\widehat{f}_\varepsilon^{\odot\,\mathrm{scaled}}(\theta)$ weighting
$f(\theta \odot e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2})$ by the log-normal factor
$e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2}$. -/
noncomputable def perturbedMultiplicativeScaled {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z, hadamard (logNormalFactor ε z) (f (multPerturb ε θ z))
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem perturbedMultiplicativeScaled_def {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    perturbedMultiplicativeScaled ε f θ =
      ∫ z, hadamard (logNormalFactor ε z) (f (multPerturb ε θ z))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Expected optimal value $F_\varepsilon^\odot(\theta)$ of the linear objective over $\mathcal{V}$
under multiplicative log-normal perturbation
$\theta \odot e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2}$. -/
noncomputable def perturbedMultiplicativeMaxObj {d : ℕ} (ε : ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, linMaxObj V hV (multPerturb ε θ z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem perturbedMultiplicativeMaxObj_def {d : ℕ} (ε : ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty)
    (θ : EuclideanSpace ℝ (Fin d)) :
    perturbedMultiplicativeMaxObj ε V hV θ =
      ∫ z, linMaxObj V hV (multPerturb ε θ z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Implicit convex regularizer $\Omega_\varepsilon^\odot = (F_\varepsilon^\odot)^*$ associated with
multiplicative perturbation via Fenchel conjugation. -/
noncomputable def perturbedMultiplicativeOmega {d : ℕ} (ε : ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty) :
    EuclideanSpace ℝ (Fin d) → EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun θ ↦ (perturbedMultiplicativeMaxObj ε V hV θ : EReal))

theorem perturbedMultiplicativeOmega_def {d : ℕ} (ε : ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty) :
    perturbedMultiplicativeOmega ε V hV =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun θ ↦ (perturbedMultiplicativeMaxObj ε V hV θ : EReal)) := by rfl

end Papers.arxiv_2207_13513
