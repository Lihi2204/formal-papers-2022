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
public import PaperLib.Optimization.VariationalAnalysis.FenchelYoung
public import Papers.arxiv_2207_13513.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Unit Simplex Softmax and Negative Shannon Entropy Regularization

Analytic probabilistic combinatorial optimization layers on the unit simplex, negative Shannon
entropy regularization via `VariationalAnalysis.extendedIndicatorCost`, its log-sum-exp Fenchel
conjugate, and polytope convex-decomposition non-uniqueness for `arXiv:2207.13513v2` under
standard Lean axioms (see `Papers.arxiv_2207_13513.FrankWolfeAndSparseMAP` for §3.3.3
Frank–Wolfe sparsity, SparseMAP, and projected-gradient fixed-point characterizations).

## Main declarations

- `Papers.arxiv_2207_13513.basisVec`, `Papers.arxiv_2207_13513.basisVertices`,
  `Papers.arxiv_2207_13513.convexHull_basisVertices_eq_stdSimplex`,
  `Papers.arxiv_2207_13513.existsUnique_simplexWeight_basisVertices`,
  `Papers.arxiv_2207_13513.IsMaxOracle.exists_basisVec_eq`: standard basis vertices, convex-hull
  identification with `Optimization.stdSimplex (Fin d)`, unique convex decomposition onto basis
  vertices, and hardmax characterization.
- `Papers.arxiv_2207_13513.softmaxVec`, `Papers.arxiv_2207_13513.boltzmannProb`,
  `Papers.arxiv_2207_13513.isSimplexWeightOn_boltzmannProb`,
  `Papers.arxiv_2207_13513.probLayerExpectation_boltzmannProb`,
  `Papers.arxiv_2207_13513.contDiff_softmaxVec`: Boltzmann vertex distribution, expectation
  identity $\mathbb{E}_{\widehat{p}(\cdot \mid \theta)}[V] = \mathrm{softmax}(\theta)$, and
  smoothness of softmax.
- `Papers.arxiv_2207_13513.negShannonEntropyOmega`,
  `Papers.arxiv_2207_13513.convexOn_negShannonEntropy`,
  `Papers.arxiv_2207_13513.inGamma0_negShannonEntropyOmega`,
  `Papers.arxiv_2207_13513.isUniqueRegularizedMaximizer_negShannonEntropyOmega`,
  `Papers.arxiv_2207_13513.fenchelConjugate_negShannonEntropyOmega`: negative Shannon entropy
  penalty, $\Gamma_0$ regularity and convexity on $\Delta^d$, unique regularized maximizer
  $\mathrm{softmax}(\theta)$, and log-sum-exp Fenchel conjugate.
- `Papers.arxiv_2207_13513.non_unique_simplexWeight_square_witness`: square-polytope
  non-uniqueness witness contrasting with the unit simplex.

## Source correspondence

Anchored to `inferopt_paper_v2.tex` (`arXiv:2207.13513v2`):
- Section  (lines 599–610): standard basis vertices, unit simplex,
  hardmax oracle, Boltzmann distribution, and softmax expectation.
- Section  (lines 616–642): negative Shannon entropy regularization
  recovering softmax and uniqueness of convex decomposition on the unit simplex.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2207_13513

open Set WithLp
open scoped BigOperators InnerProductSpace NNReal ENNReal

/-! ### Standard basis vertices, hardmax, and the unit simplex -/

/-- Standard basis vector $\mathrm{e}_i \in \mathbb{R}^d$ with entry $1$ at coordinate $i$ and
$0$ elsewhere. -/
noncomputable def basisVec {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i 1

/-- Unfolding identity for `basisVec`. -/
theorem basisVec_def {d : ℕ} (i : Fin d) :
    basisVec i = EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Coordinate evaluation of the standard basis vector $\mathrm{e}_i$. -/
@[simp]
theorem basisVec_apply {d : ℕ} (i j : Fin d) :
    basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, EuclideanSpace.single]

/-- Standard basis vectors are injective in the coordinate index. -/
theorem basisVec_injective (d : ℕ) : Function.Injective (basisVec (d := d)) := by
  intro i j hij
  have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hij
  simp only [basisVec_apply, ↓reduceIte] at h
  split_ifs at h with hji
  · exact hji.symm
  · exact absurd h.symm one_ne_zero

/-- Equality of standard basis vectors reduces to index equality. -/
@[simp]
theorem basisVec_inj {d : ℕ} {i j : Fin d} : basisVec i = basisVec j ↔ i = j :=
  (basisVec_injective d).eq_iff

/-- Inner product of $\theta$ with $\mathrm{e}_i$ extracts the $i$-th coordinate $\theta_i$. -/
@[simp]
theorem inner_basisVec_right {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪θ, basisVec i⟫_ℝ = θ i := by
  simp [basisVec_def, EuclideanSpace.inner_single_right]

/-- Inner product of $\mathrm{e}_i$ with $\theta$ extracts the $i$-th coordinate $\theta_i$. -/
@[simp]
theorem inner_basisVec_left {d : ℕ} (i : Fin d) (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪basisVec i, θ⟫_ℝ = θ i := by
  rw [real_inner_comm, inner_basisVec_right]

/-- Finite vertex set $\mathcal{V} = \{\mathrm{e}_1, \dots, \mathrm{e}_d\}$ of standard basis
vectors in $\mathbb{R}^d$. -/
noncomputable def basisVertices (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.map ⟨basisVec, basisVec_injective d⟩

/-- Identification of `basisVertices d` with `Finset.univ.image basisVec`. -/
theorem basisVertices_eq_image (d : ℕ) :
    basisVertices d = by classical exact Finset.univ.image basisVec := by
  classical
  exact Finset.map_eq_image _ _

/-- Membership in `basisVertices d` holds iff the vector is a standard basis vector. -/
@[simp]
theorem mem_basisVertices_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ basisVertices d ↔ ∃ i : Fin d, basisVec i = v := by
  simp [basisVertices]

/-- Every standard basis vector belongs to `basisVertices d`. -/
theorem basisVec_mem_basisVertices {d : ℕ} (i : Fin d) : basisVec i ∈ basisVertices d :=
  mem_basisVertices_iff.mpr ⟨i, rfl⟩

/-- When $d > 0$, the vertex set `basisVertices d` is nonempty. -/
theorem basisVertices_nonempty {d : ℕ} (hd : 0 < d) : (basisVertices d).Nonempty :=
  ⟨basisVec ⟨0, hd⟩, basisVec_mem_basisVertices ⟨0, hd⟩⟩

/-- Summing over `basisVertices d` equals summing over indices $i \in \mathrm{Fin}\,d$. -/
theorem sum_basisVertices {d : ℕ} {M : Type*} [AddCommMonoid M]
    (g : EuclideanSpace ℝ (Fin d) → M) :
    ∑ v ∈ basisVertices d, g v = ∑ i : Fin d, g (basisVec i) := by
  simp [basisVertices]

private lemma sum_smul_basisVec {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, μ i • basisVec i = μ := by
  ext j; simp [basisVec_apply]

/-- Membership in `Optimization.stdSimplex (Fin d)` coincides with `μ.ofLp` arising as the weight
vector of an element of `Convexity.StdSimplex ℝ (Fin d)`. -/
theorem mem_stdSimplex_iff_exists_stdSimplex {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)} :
    μ ∈ Optimization.stdSimplex (Fin d) ↔
      ∃ t : Convexity.StdSimplex ℝ (Fin d), (t.weights : Fin d → ℝ) = μ.ofLp := by
  have hrange := Convexity.StdSimplex.range_toFun_comp_weights (R := ℝ) (X := Fin d)
  simpa [Set.mem_range, Optimization.mem_stdSimplex_iff] using
    (Set.ext_iff.mp hrange μ.ofLp).symm

/-- Bridge between `Optimization.stdSimplex (Fin d)` and `Finset.univ.IsSimplexWeightOn`. -/
theorem mem_stdSimplex_iff_isSimplexWeightOn {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)} :
    μ ∈ Optimization.stdSimplex (Fin d) ↔ Finset.univ.IsSimplexWeightOn μ.ofLp := by
  simp [Optimization.mem_stdSimplex_iff, Finset.isSimplexWeightOn_iff]

/-- Any convex combination $\sum_{v \in \mathcal{V}} q(v) v = \mu$ on standard basis vertices
determines its weights via $q(\mathrm{e}_i) = \mu_i$. -/
theorem simplexWeight_basisVertices_apply_eq {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∑ v ∈ basisVertices d, q v • v = μ) (i : Fin d) :
    q (basisVec i) = μ i := by
  simpa [sum_basisVertices, basisVec_apply] using
    congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) hsum

/-- The convex hull of the standard basis vertices coincides with the unit simplex:
$\mathrm{conv}(\{\mathrm{e}_1, \dots, \mathrm{e}_d\}) = \Delta^d$. -/
theorem convexHull_basisVertices_eq_stdSimplex (d : ℕ) :
    convexHull ℝ (basisVertices d : Set (EuclideanSpace ℝ (Fin d))) =
      Optimization.stdSimplex (Fin d) := by
  ext μ
  rw [convexHull_eq_setOf_expectation]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases (Finset.isSimplexWeightOn_iff).mp hq with ⟨hq₀, hq₁⟩
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [(simplexWeight_basisVertices_apply_eq rfl i).symm]
      exact hq₀ (basisVec i) (basisVec_mem_basisVertices i)
    · calc
        ∑ i : Fin d, (∑ v ∈ basisVertices d, q v • v) i = ∑ i : Fin d, q (basisVec i) :=
          Finset.sum_congr rfl fun i _ ↦ (simplexWeight_basisVertices_apply_eq rfl i).symm
        _ = ∑ v ∈ basisVertices d, q v := (sum_basisVertices q).symm
        _ = 1 := hq₁
  · intro hμ
    rw [Optimization.mem_stdSimplex_iff] at hμ
    refine ⟨fun v ↦ ⟪μ, v⟫_ℝ, (Finset.isSimplexWeightOn_iff).mpr ⟨?_, ?_⟩, ?_⟩
    · rintro v hv
      rcases mem_basisVertices_iff.mp hv with ⟨i, rfl⟩
      simpa using hμ.1 i
    · simp [sum_basisVertices, hμ.2]
    · simpa [sum_basisVertices] using sum_smul_basisVec μ

/-- On the unit simplex $\Delta^d$, every moment $\mu \in \Delta^d$ admits a unique simplex
weight `q` supported on `basisVertices d` whose expectation equals $\mu$. -/
theorem existsUnique_simplexWeight_basisVertices {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∈ Optimization.stdSimplex (Fin d)) :
    ∃ q, (basisVertices d).IsSimplexWeightOn q ∧ (∑ v ∈ basisVertices d, q v • v = μ) ∧
      ∀ q', (basisVertices d).IsSimplexWeightOn q' →
        (∑ v ∈ basisVertices d, q' v • v = μ) → ∀ v ∈ basisVertices d, q' v = q v := by
  rw [Optimization.mem_stdSimplex_iff] at hμ
  have hsum : ∑ v ∈ basisVertices d, ⟪μ, v⟫_ℝ • v = μ := by
    simpa [sum_basisVertices] using sum_smul_basisVec μ
  refine ⟨fun v ↦ ⟪μ, v⟫_ℝ, (Finset.isSimplexWeightOn_iff).mpr ⟨?_, ?_⟩, hsum, ?_⟩
  · intro v hv
    rcases mem_basisVertices_iff.mp hv with ⟨i, rfl⟩
    simpa using hμ.1 i
  · simp [sum_basisVertices, hμ.2]
  · intro q' _ hsum' v hv
    rcases mem_basisVertices_iff.mp hv with ⟨i, rfl⟩
    simp [simplexWeight_basisVertices_apply_eq hsum' i]

/-- Hardmax characterization on `basisVertices d`: an exact maximization oracle returns at every
$\theta$ a basis vector $\mathrm{e}_i$ where $i$ maximizes $\theta_i$. -/
theorem IsMaxOracle.exists_basisVec_eq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IsMaxOracle (basisVertices d) f) (θ : EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin d, f θ = basisVec i ∧ ∀ j : Fin d, θ j ≤ θ i := by
  have hfθ := (isMaxOracle_iff (basisVertices d) f).mp hf θ
  rcases mem_basisVertices_iff.mp hfθ.1 with ⟨i, hi⟩
  refine ⟨i, hi.symm, fun j ↦ ?_⟩
  have hj := hfθ.2 (basisVec j) (basisVec_mem_basisVertices j)
  rwa [← hi, inner_basisVec_right, inner_basisVec_right] at hj

/-- Complete characterization of maximization oracles on `basisVertices d` as coordinate-wise
hardmax selectors. -/
theorem isMaxOracle_basisVertices_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsMaxOracle (basisVertices d) f ↔
      ∀ θ, ∃ i : Fin d, f θ = basisVec i ∧ ∀ j : Fin d, θ j ≤ θ i := by
  refine ⟨fun hf θ ↦ hf.exists_basisVec_eq θ, fun h ↦ (isMaxOracle_iff _ _).mpr fun θ ↦ ?_⟩
  rcases h θ with ⟨i, hfi, hmax⟩
  rw [hfi]
  refine ⟨basisVec_mem_basisVertices i, fun v hv ↦ ?_⟩
  rcases mem_basisVertices_iff.mp hv with ⟨j, rfl⟩
  simpa using hmax j

/-! ### Boltzmann distribution and Softmax expectation -/

/-- Softmax vector $\mathrm{softmax}(\theta)_i = e^{\theta_i} / \sum_{j=1}^d e^{\theta_j}$ in
`EuclideanSpace ℝ (Fin d)`, realized via `Finset.softmax`. -/
noncomputable def softmaxVec {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  toLp 2 (Finset.univ.softmax θ.ofLp)

/-- Unfolding identity for `softmaxVec`. -/
theorem softmaxVec_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    softmaxVec θ = toLp 2 (Finset.univ.softmax θ.ofLp) := by rfl

/-- Coordinate evaluation of `softmaxVec` via `Finset.softmax`. -/
@[simp]
theorem softmaxVec_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    softmaxVec θ i = Finset.univ.softmax θ.ofLp i := by rfl

/-- Explicit exponential-ratio coordinate evaluation of `softmaxVec`. -/
theorem softmaxVec_apply_eq_div {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    softmaxVec θ i = Real.exp (θ i) / ∑ j : Fin d, Real.exp (θ j) := by
  rw [softmaxVec_apply, Finset.softmax_apply]

/-- Every coordinate of `softmaxVec θ` is strictly positive. -/
theorem softmaxVec_pos {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 < softmaxVec θ i :=
  Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ θ.ofLp i

/-- When $d > 0$, `softmaxVec θ` belongs to `Optimization.stdSimplex (Fin d)`. -/
theorem softmaxVec_mem_stdSimplex {d : ℕ} (hd : 0 < d) (θ : EuclideanSpace ℝ (Fin d)) :
    softmaxVec θ ∈ Optimization.stdSimplex (Fin d) := by
  rw [mem_stdSimplex_iff_isSimplexWeightOn]
  exact Finset.isSimplexWeightOn_softmax ⟨⟨0, hd⟩, Finset.mem_univ _⟩ θ.ofLp

/-- Boltzmann vertex probability distribution $\widehat{p}(v \mid \theta)$ on `basisVertices d`,
assigning probability $e^{\theta_i} / \sum_{j=1}^d e^{\theta_j}$ to $\mathrm{e}_i$. -/
noncomputable def boltzmannProb {d : ℕ} (v θ : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact ∑ i : Fin d, if v = basisVec i then softmaxVec θ i else 0

/-- Explicit sum representation of `boltzmannProb`. -/
theorem boltzmannProb_eq_sum_ite {d : ℕ} (v θ : EuclideanSpace ℝ (Fin d)) :
    boltzmannProb v θ =
      by classical exact ∑ i : Fin d, if v = basisVec i then softmaxVec θ i else 0 := by rfl

/-- Evaluating `boltzmannProb` at the $i$-th basis vector yields the $i$-th softmax coordinate. -/
@[simp]
theorem boltzmannProb_basisVec {d : ℕ} (i : Fin d) (θ : EuclideanSpace ℝ (Fin d)) :
    boltzmannProb (basisVec i) θ = softmaxVec θ i := by
  classical
  simp [boltzmannProb_eq_sum_ite, basisVec_inj]

/-- When $d > 0$, `boltzmannProb` defines a valid simplex weight on `basisVertices d`. -/
theorem isSimplexWeightOn_boltzmannProb {d : ℕ} (hd : 0 < d) (θ : EuclideanSpace ℝ (Fin d)) :
    (basisVertices d).IsSimplexWeightOn (fun v ↦ boltzmannProb v θ) := by
  have hmem := Optimization.mem_stdSimplex_iff.mp (softmaxVec_mem_stdSimplex hd θ)
  rw [Finset.isSimplexWeightOn_iff]
  refine ⟨fun v hv ↦ ?_, by simpa [sum_basisVertices] using hmem.2⟩
  rcases mem_basisVertices_iff.mp hv with ⟨i, rfl⟩
  simpa using hmem.1 i

/-- The expectation of the Boltzmann distribution over `basisVertices d` equals `softmaxVec θ`:
$\mathbb{E}_{\widehat{p}(\cdot \mid \theta)}[V] = \mathrm{softmax}(\theta)$. -/
theorem probLayerExpectation_boltzmannProb {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    probLayerExpectation (basisVertices d) boltzmannProb θ = softmaxVec θ := by
  ext i
  simp [probLayerExpectation_apply, sum_basisVertices, basisVec_apply]

/-- The softmax mapping $\theta \mapsto \mathrm{softmax}(\theta)$ is smooth ($C^\omega$, hence
$C^\infty$) on $\mathbb{R}^d$. -/
theorem contDiff_softmaxVec (d : ℕ) : ContDiff ℝ ⊤ (softmaxVec (d := d)) := by
  refine (contDiff_piLp 2).mpr fun i ↦ ?_
  simp only [softmaxVec_apply, Finset.softmax_apply]
  exact ContDiff.div (Real.contDiff_exp.comp (contDiff_piLp_apply 2 (i := i)))
    (ContDiff.sum fun j _ ↦ Real.contDiff_exp.comp (contDiff_piLp_apply 2 (i := j)))
    fun θ ↦ (Finset.sum_exp_pos ⟨i, Finset.mem_univ i⟩ θ.ofLp).ne'

/-- The softmax mapping is everywhere Fréchet differentiable on $\mathbb{R}^d$. -/
theorem differentiable_softmaxVec (d : ℕ) : Differentiable ℝ (softmaxVec (d := d)) :=
  (contDiff_softmaxVec d).differentiable (by decide)

/-! ### Negative Shannon entropy regularization and log-sum-exp conjugate -/

/-- Extended-real negative Shannon entropy penalty $\Omega(\mu) = \sum_{i=1}^d \mu_i \log \mu_i$
on `Optimization.stdSimplex (Fin d)` (with $0 \log 0 = 0$), taking the value $+\infty$ outside
`Optimization.stdSimplex (Fin d)`, realized via `VariationalAnalysis.extendedIndicatorCost`. -/
noncomputable def negShannonEntropyOmega (d : ℕ) : EuclideanSpace ℝ (Fin d) → EReal :=
  VariationalAnalysis.extendedIndicatorCost (fun μ ↦ ∑ i : Fin d, μ i * Real.log (μ i))
    (Optimization.stdSimplex (Fin d))

/-- Definitional unfolding of `negShannonEntropyOmega`. -/
theorem negShannonEntropyOmega_def (d : ℕ) :
    negShannonEntropyOmega d = VariationalAnalysis.extendedIndicatorCost
      (fun μ ↦ ∑ i : Fin d, μ i * Real.log (μ i)) (Optimization.stdSimplex (Fin d)) := by rfl

/-- On `Optimization.stdSimplex (Fin d)`, `negShannonEntropyOmega d` evaluates to
$\sum_{i=1}^d \mu_i \log \mu_i$. -/
@[simp]
theorem negShannonEntropyOmega_of_mem {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∈ Optimization.stdSimplex (Fin d)) :
    negShannonEntropyOmega d μ = (((∑ i : Fin d, μ i * Real.log (μ i)) : ℝ) : EReal) :=
  VariationalAnalysis.extendedIndicatorCost_of_mem hμ

/-- Outside `Optimization.stdSimplex (Fin d)`, `negShannonEntropyOmega d` evaluates to $+\infty$. -/
@[simp]
theorem negShannonEntropyOmega_of_notMem {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∉ Optimization.stdSimplex (Fin d)) : negShannonEntropyOmega d μ = ⊤ :=
  VariationalAnalysis.extendedIndicatorCost_of_notMem hμ

/-- `negShannonEntropyOmega d` never takes the value $-\infty$. -/
@[simp]
theorem negShannonEntropyOmega_ne_bot (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) :
    negShannonEntropyOmega d μ ≠ ⊥ :=
  VariationalAnalysis.extendedIndicatorCost_ne_bot _ _ μ

/-- Effective domain of `negShannonEntropyOmega d` is `Optimization.stdSimplex (Fin d)`. -/
@[simp]
theorem effectiveDomain_negShannonEntropyOmega (d : ℕ) :
    Convex.effectiveDomain (negShannonEntropyOmega d) = Optimization.stdSimplex (Fin d) := by
  ext μ
  simp [Convex.mem_effectiveDomain_iff, negShannonEntropyOmega,
    VariationalAnalysis.extendedIndicatorCost_ne_top_iff]

/-- Negative Shannon entropy $\mu \mapsto \sum_{i=1}^d \mu_i \log \mu_i$ is convex on
`Optimization.stdSimplex (Fin d)`. -/
theorem convexOn_negShannonEntropy (d : ℕ) :
    ConvexOn ℝ (Optimization.stdSimplex (Fin d))
      (fun μ ↦ ∑ i : Fin d, μ i * Real.log (μ i)) := by
  refine ⟨Optimization.convex_stdSimplex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Optimization.mem_stdSimplex_iff] at hx hy
  calc
    ∑ i : Fin d, (a • x + b • y) i * Real.log ((a • x + b • y) i)
      ≤ ∑ i : Fin d, (a * (x i * Real.log (x i)) + b * (y i * Real.log (y i))) :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
            Real.convexOn_mul_log.2 (hx.1 i) (hy.1 i) ha hb hab
    _ = a * ∑ i : Fin d, x i * Real.log (x i) + b * ∑ i : Fin d, y i * Real.log (y i) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- For $d > 0$, `negShannonEntropyOmega d` belongs to `VariationalAnalysis.InGamma0` (proper,
lower semicontinuous, and convex). -/
theorem inGamma0_negShannonEntropyOmega {d : ℕ} (hd : 0 < d) :
    VariationalAnalysis.InGamma0 (negShannonEntropyOmega d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine VariationalAnalysis.inGamma0_extendedIndicatorCost
    Optimization.stdSimplex_nonempty Optimization.isClosed_stdSimplex
    (convexOn_negShannonEntropy d) ?_
  have hc : Continuous (fun μ : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, μ i * Real.log (μ i)) := by
    have hterm : ∀ i : Fin d,
        Continuous (fun μ : EuclideanSpace ℝ (Fin d) ↦ μ i * Real.log (μ i)) :=
      fun i ↦ Real.continuous_mul_log.comp (EuclideanSpace.proj i).continuous
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
      rw [show (fun μ : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ (∅ : Finset (Fin d)),
          μ i * Real.log (μ i)) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ Finset.sum_empty]
      exact continuous_const
    | @insert a s ha ih =>
      rw [show (fun μ : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ insert a s, μ i * Real.log (μ i)) =
          (fun μ ↦ μ a * Real.log (μ a)) + (fun μ ↦ ∑ i ∈ s, μ i * Real.log (μ i)) from
        funext fun μ ↦ Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hc.continuousOn

private lemma regularizedObj_negShannonEntropyOmega_eq_gibbs {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∈ Optimization.stdSimplex (Fin d)) :
    regularizedObj (negShannonEntropyOmega d) θ μ =
      ∑ i : Fin d, μ.ofLp i * θ.ofLp i - ∑ i : Fin d, μ.ofLp i * Real.log (μ.ofLp i) := by
  rw [regularizedObj_def, negShannonEntropyOmega_of_mem hμ, EReal.toReal_coe, PiLp.inner_apply]
  rfl

/-- Evaluating the negative-Shannon-entropy regularized objective at `softmaxVec θ` yields the
log-sum-exp value $\log \sum_{i=1}^d e^{\theta_i}$. -/
theorem regularizedObj_negShannonEntropyOmega_softmaxVec {d : ℕ} (hd : 0 < d)
    (θ : EuclideanSpace ℝ (Fin d)) :
    regularizedObj (negShannonEntropyOmega d) θ (softmaxVec θ) =
      Real.log (∑ i : Fin d, Real.exp (θ i)) := by
  have hmem : softmaxVec θ ∈ Optimization.stdSimplex (Fin d) := softmaxVec_mem_stdSimplex hd θ
  have hw : (Finset.univ : Finset (Fin d)).IsSimplexWeightOn (softmaxVec θ).ofLp :=
    mem_stdSimplex_iff_isSimplexWeightOn.mp hmem
  have heq := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hw θ.ofLp).mpr fun i _ ↦ rfl
  rw [regularizedObj_negShannonEntropyOmega_eq_gibbs θ hmem, heq, Finset.logSumExp_def]

/-- For $d > 0$, `softmaxVec θ` is the unique maximizer of the negative Shannon entropy
regularized objective $\mu \mapsto \langle \theta, \mu \rangle - \sum_i \mu_i \log \mu_i$ over
`Optimization.stdSimplex (Fin d)`. -/
theorem isUniqueRegularizedMaximizer_negShannonEntropyOmega {d : ℕ} (hd : 0 < d)
    (θ : EuclideanSpace ℝ (Fin d)) :
    IsUniqueRegularizedMaximizer (negShannonEntropyOmega d) θ (softmaxVec θ) := by
  have hp_mem : softmaxVec θ ∈ Convex.effectiveDomain (negShannonEntropyOmega d) :=
    (effectiveDomain_negShannonEntropyOmega d).symm ▸ softmaxVec_mem_stdSimplex hd θ
  rw [isUniqueRegularizedMaximizer_iff, isRegularizedMaximizer_iff]
  refine ⟨⟨hp_mem, fun ν hν ↦ ?_⟩, fun ν hν hge ↦ ?_⟩
  · rw [effectiveDomain_negShannonEntropyOmega] at hν
    have hνw := mem_stdSimplex_iff_isSimplexWeightOn.mp hν
    rw [regularizedObj_negShannonEntropyOmega_eq_gibbs θ hν,
      regularizedObj_negShannonEntropyOmega_softmaxVec hd θ]
    exact (Finset.sum_mul_sub_sum_mul_log_le_logSumExp hνw θ.ofLp).trans_eq
      (Finset.logSumExp_def _ _)
  · rw [effectiveDomain_negShannonEntropyOmega] at hν
    have hνw := mem_stdSimplex_iff_isSimplexWeightOn.mp hν
    have hle := (Finset.sum_mul_sub_sum_mul_log_le_logSumExp hνw θ.ofLp).trans_eq
      (Finset.logSumExp_def _ _)
    rw [regularizedObj_negShannonEntropyOmega_softmaxVec hd θ,
      regularizedObj_negShannonEntropyOmega_eq_gibbs θ hν] at hge
    have heq : ∑ i : Fin d, ν.ofLp i * θ.ofLp i - ∑ i : Fin d, ν.ofLp i * Real.log (ν.ofLp i) =
        Finset.univ.logSumExp θ.ofLp := by
      rw [Finset.logSumExp_def]
      exact le_antisymm hle hge
    have hcoord := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hνw θ.ofLp).mp heq
    ext i
    exact hcoord i (Finset.mem_univ i)

/-- For $d > 0$, the Fenchel conjugate of negative Shannon entropy on
`Optimization.stdSimplex (Fin d)` is the log-sum-exp function
$\Omega^*(\theta) = \log \sum_{i=1}^d e^{\theta_i}$. -/
theorem fenchelConjugate_negShannonEntropyOmega {d : ℕ} (hd : 0 < d)
    (θ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (negShannonEntropyOmega d) θ =
      (Real.log (∑ i : Fin d, Real.exp (θ i)) : EReal) := by
  have hgreatest := Finset.isGreatest_sum_mul_sub_entropy
    (⟨⟨0, hd⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)).Nonempty) θ.ofLp
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin d))) fun μ ↦ ?_
    by_cases hμ : μ ∈ Optimization.stdSimplex (Fin d)
    · have hle : regularizedObj (negShannonEntropyOmega d) θ μ ≤ Finset.univ.logSumExp θ.ofLp := by
        rw [regularizedObj_negShannonEntropyOmega_eq_gibbs θ hμ]
        exact hgreatest.2 ⟨μ.ofLp, mem_stdSimplex_iff_isSimplexWeightOn.mp hμ, rfl⟩
      rw [regularizedObj_def, negShannonEntropyOmega_of_mem hμ, EReal.toReal_coe,
        Finset.logSumExp_def] at hle
      rw [innerₗ_apply_apply, real_inner_comm, negShannonEntropyOmega_of_mem hμ, ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr hle
    · rw [negShannonEntropyOmega_of_notMem hμ, EReal.sub_top]
      exact bot_le
  · have hmem := softmaxVec_mem_stdSimplex hd θ
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (negShannonEntropyOmega d) (softmaxVec θ) θ
    have heval := regularizedObj_negShannonEntropyOmega_softmaxVec hd θ
    rw [regularizedObj_def, negShannonEntropyOmega_of_mem hmem, EReal.toReal_coe] at heval
    rwa [innerₗ_apply_apply, real_inner_comm, negShannonEntropyOmega_of_mem hmem, ← EReal.coe_sub,
      heval] at hsub

/-- Non-uniqueness of convex decomposition on arbitrary polytopes: on the unit square
$\mathcal{V} = \{(0,0), (1,0), (0,1), (1,1)\} \subset \mathbb{R}^2$, the center $(1/2, 1/2)$ is
realized by two distinct simplex weights on $\mathcal{V}$. -/
theorem non_unique_simplexWeight_square_witness :
    ∃ (V : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2))
      (q₁ q₂ : EuclideanSpace ℝ (Fin 2) → ℝ),
      μ ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) ∧
      V.IsSimplexWeightOn q₁ ∧ V.IsSimplexWeightOn q₂ ∧
      (∑ v ∈ V, q₁ v • v = μ) ∧ (∑ v ∈ V, q₂ v • v = μ) ∧
      ∃ v ∈ V, q₁ v ≠ q₂ v := by
  let sqV : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]
  have hsqV : Function.Injective sqV := fun a b hab ↦ by
    have h0 : (a.1 : ℝ) = (b.1 : ℝ) := by
      simpa [sqV] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hab
    have h1 : (a.2 : ℝ) = (b.2 : ℝ) := by
      simpa [sqV] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hab
    exact Prod.ext (Fin.ext (Nat.cast_injective h0)) (Fin.ext (Nat.cast_injective h1))
  let V : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.map ⟨sqV, hsqV⟩
  let μ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1 / 2, 1 / 2]
  let q₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v ↦ if v = sqV (0, 0) ∨ v = sqV (1, 1) then 1 / 2 else 0
  let q₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v ↦ if v = sqV (1, 0) ∨ v = sqV (0, 1) then 1 / 2 else 0
  have hq₁_sum : ∑ v ∈ V, q₁ v = 1 := by
    simp [V, q₁, hsqV.eq_iff, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  have hq₂_sum : ∑ v ∈ V, q₂ v = 1 := by
    simp [V, q₂, hsqV.eq_iff, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  have hq₁_exp : ∑ v ∈ V, q₁ v • v = μ := by
    ext i; fin_cases i <;>
      simp [V, q₁, Fintype.sum_prod_type, Fin.sum_univ_two, sqV, μ]
  have hq₂_exp : ∑ v ∈ V, q₂ v • v = μ := by
    ext i; fin_cases i <;>
      simp [V, q₂, Fintype.sum_prod_type, Fin.sum_univ_two, sqV, μ]
  have hq₁ : V.IsSimplexWeightOn q₁ :=
    (Finset.isSimplexWeightOn_iff).mpr
      ⟨fun v _ ↦ by dsimp [q₁]; split_ifs <;> norm_num, hq₁_sum⟩
  have hq₂ : V.IsSimplexWeightOn q₂ :=
    (Finset.isSimplexWeightOn_iff).mpr
      ⟨fun v _ ↦ by dsimp [q₂]; split_ifs <;> norm_num, hq₂_sum⟩
  have hμ : μ ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convexHull_eq_setOf_expectation V).symm ▸ ⟨q₁, hq₁, hq₁_exp⟩
  have hv₀₀_ne : q₁ (sqV (0, 0)) ≠ q₂ (sqV (0, 0)) := by
    simp [q₁, q₂, hsqV.eq_iff]
  exact ⟨V, μ, q₁, q₂, hμ, hq₁, hq₂, hq₁_exp, hq₂_exp, sqV (0, 0),
    Finset.mem_map.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩, hv₀₀_ne⟩

end Papers.arxiv_2207_13513
