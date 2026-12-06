module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence and uniqueness of
   solutions to Bogomol'nyi-Prased-Sommerfeld equations on graphs", arXiv:2202.09546,
   https://arxiv.org/abs/2202.09546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Weighted Graph Calculus, Sobolev Spaces, and Exponential Variational Systems

This module develops the discrete analysis infrastructure on finite weighted graphs in Lean with
standard axioms for Yuanyang Hu's paper on Bogomol'nyi-Prasad-Sommerfeld (BPS) vortex systems on
connected finite graphs (`arXiv:2202.09546v2`, `BPSairxiv.tex`).

## Main declarations

* `Papers.arxiv_2202_09546.graphVolume`, `Papers.arxiv_2202_09546.graphIntegral`,
  `Papers.arxiv_2202_09546.jensen_exp_graphIntegral`: vertex measure volume $|V|$, weighted
  integral $\int_V u\,d\mu$, and discrete Jensen inequality for $\exp$.
* `Papers.arxiv_2202_09546.diracMass`, `Papers.arxiv_2202_09546.meanValue`,
  `Papers.arxiv_2202_09546.zeroMeanPart`: weighted Dirac delta $\delta_p$ and mean-zero
  decomposition $u = \bar{u} + \hat{u}$.
* `Papers.arxiv_2202_09546.graphLaplacian`, `Papers.arxiv_2202_09546.graphGradient`,
  `Papers.arxiv_2202_09546.carrDuChamp`, `Papers.arxiv_2202_09546.gradLength`: discrete
  Laplacian $\Delta u$, Euclidean gradient vector $\nabla f(x)$, carré du champ $\Gamma(u,v)$,
  gradient length $|\nabla u|$, discrete Green identities, and harmonicity on connected graphs.
* `Papers.arxiv_2202_09546.GraphSobolev`,
  `Papers.arxiv_2202_09546.sobolev_isCompact_closure_of_isBounded`,
  `Papers.arxiv_2202_09546.sobolev_exists_subseq_tendsto`,
  `Papers.arxiv_2202_09546.poincare_inequality`: weighted Sobolev Hilbert space $W^{1,2}(V)$,
  precompactness of bounded subsets, and the discrete Poincaré inequality on mean-zero functions.
* `Papers.arxiv_2202_09546.existsUnique_zeroMean_graphLaplacian_eq`,
  `Papers.arxiv_2202_09546.vortexSource`, `Papers.arxiv_2202_09546.greenBackground`: unique
  mean-zero solvability of the discrete Poisson equation and vortex Green background potential.
* `Papers.arxiv_2202_09546.choleskyExpFunctional`,
  `Papers.arxiv_2202_09546.exists_minimizer_choleskyExpFunctional`,
  `Papers.arxiv_2202_09546.graphLaplacian_eq_of_forall_le_choleskyExpFunctional`,
  `Papers.arxiv_2202_09546.eq_of_graphLaplacian_eq_choleskyExp`: coercive variational existence,
  Euler-Lagrange equations, and uniqueness for Cholesky-transformed exponential elliptic systems.

## Source correspondence

* Section 2 discrete calculus definitions (Eqs. (1)–(2), `BPSairxiv.tex:96–114`): `graphVolume`,
  `graphIntegral`, `diracMass`, `graphLaplacian`, `graphGradient`, `carrDuChamp`, `gradLength`.
* Section 2 Sobolev space and precompactness (Lemma 2.3, `BPSairxiv.tex:146–156`):
  `GraphSobolev`, `graphSobolev_norm_eq`, `sobolev_isCompact_closure_of_isBounded`,
  `sobolev_exists_subseq_tendsto`.
* Section 2 Poincaré inequality (Lemma 2.4, `BPSairxiv.tex:158–161`): `poincare_inequality`.
* Mean-zero decomposition and vortex background (Eq. (7), `BPSairxiv.tex:168–171`; Eq. (22),
  `BPSairxiv.tex:311–313`; Eq. (34), `BPSairxiv.tex:387–390`): `meanValue`, `zeroMeanPart`,
  `vortexSource`, `greenBackground`.

## Formalization Notes

* `poincare_inequality` states the standing connectedness assumption `G.Connected`
  (`BPSairxiv.tex:96`) explicitly, as the Poincaré inequality fails on disconnected graphs.
* `graphLaplacian`, `graphGradient`, and `carrDuChamp` sum only over adjacent pairs `G.Adj x y`,
  so only symmetry (`w x y = w y x`) and positivity on edges (`G.Adj x y → 0 < w x y`) are
  needed rather than `w x y = 0` on non-edges (`BPSairxiv.tex:98–99`).
-/

public section

namespace Papers.arxiv_2202_09546

open scoped Matrix

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Volume, weighted integral, Dirac mass, and mean-zero decomposition -/

/-- Weighted Dirac mass $\delta_p$ concentrated at vertex $p \in V$, normalized by $\mu(p)^{-1}$
so that $\int_V u \delta_p\,d\mu = u(p)$. -/
noncomputable def diracMass {V : Type*} (μ : V → ℝ) (p : V) (x : V) : ℝ :=
  have := Classical.decEq V; if x = p then (μ p)⁻¹ else 0

theorem diracMass_def {V : Type*} (μ : V → ℝ) (p : V) (x : V) :
    diracMass μ p x = (have := Classical.decEq V; if x = p then (μ p)⁻¹ else 0) := by rfl

@[simp, grind =]
theorem diracMass_self {V : Type*} (μ : V → ℝ) (p : V) : diracMass μ p p = (μ p)⁻¹ := by
  simp [diracMass]

theorem diracMass_of_ne {V : Type*} (μ : V → ℝ) {p x : V} (hx : x ≠ p) :
    diracMass μ p x = 0 := by simp [diracMass, hx]

section MeasureAndIntegral

variable {V : Type*} [Fintype V]

/-- Total volume $|V| = \sum_{x \in V} \mu(x)$ of a finite vertex set with weight $\mu$. -/
noncomputable def graphVolume (μ : V → ℝ) : ℝ := ∑ x : V, μ x

theorem graphVolume_def (μ : V → ℝ) : graphVolume μ = ∑ x : V, μ x := by rfl

/-- On a nonempty finite vertex set with strictly positive vertex weights, the graph volume is
strictly positive. -/
theorem graphVolume_pos [Nonempty V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) : 0 < graphVolume μ :=
  Finset.sum_pos (fun x _ ↦ hμ x) Finset.univ_nonempty

/-- On a nonempty finite vertex set with strictly positive vertex weights, the graph volume is
nonzero. -/
theorem graphVolume_ne_zero [Nonempty V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) : graphVolume μ ≠ 0 :=
  (graphVolume_pos hμ).ne'

/-- Weighted integral $\int_V u\,d\mu = \sum_{x \in V} \mu(x) u(x)$ on a finite vertex set. -/
noncomputable def graphIntegral (μ : V → ℝ) (u : V → ℝ) : ℝ := ∑ x : V, μ x * u x

theorem graphIntegral_def (μ : V → ℝ) (u : V → ℝ) :
    graphIntegral μ u = ∑ x : V, μ x * u x := by rfl

@[simp, grind =]
theorem graphIntegral_zero (μ : V → ℝ) : graphIntegral μ 0 = 0 := by simp [graphIntegral]

@[simp]
theorem graphIntegral_const (μ : V → ℝ) (c : ℝ) :
    graphIntegral μ (fun _ ↦ c) = c * graphVolume μ := by
  simp only [graphIntegral, graphVolume, mul_comm, ← Finset.mul_sum]

theorem graphIntegral_add (μ : V → ℝ) (u v : V → ℝ) :
    graphIntegral μ (fun x ↦ u x + v x) = graphIntegral μ u + graphIntegral μ v := by
  simp [graphIntegral, mul_add, Finset.sum_add_distrib]

theorem graphIntegral_sub (μ : V → ℝ) (u v : V → ℝ) :
    graphIntegral μ (fun x ↦ u x - v x) = graphIntegral μ u - graphIntegral μ v := by
  simp [graphIntegral, mul_sub, Finset.sum_sub_distrib]

theorem graphIntegral_neg (μ : V → ℝ) (u : V → ℝ) :
    graphIntegral μ (fun x ↦ -u x) = -graphIntegral μ u := by
  simp [graphIntegral, Finset.sum_neg_distrib]

theorem graphIntegral_smul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    graphIntegral μ (c • u) = c * graphIntegral μ u := by
  simp only [graphIntegral, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem graphIntegral_const_mul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    graphIntegral μ (fun x ↦ c * u x) = c * graphIntegral μ u := graphIntegral_smul μ c u

theorem graphIntegral_sum {ι : Type*} (μ : V → ℝ) (s : Finset ι) (f : ι → V → ℝ) :
    graphIntegral μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, graphIntegral μ (f i) := by
  simp only [graphIntegral, Finset.mul_sum]; exact Finset.sum_comm

/-- The weighted integral of a nonnegative function against nonnegative weights is nonnegative. -/
theorem graphIntegral_nonneg {μ u : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hu : ∀ x, 0 ≤ u x) :
    0 ≤ graphIntegral μ u := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (hu x)

/-- Monotonicity of the weighted graph integral under nonnegative vertex weights. -/
theorem graphIntegral_mono {μ u v : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (huv : ∀ x, u x ≤ v x) :
    graphIntegral μ u ≤ graphIntegral μ v :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (huv x) (hμ x)

/-- On a nonempty finite vertex set with strictly positive weights, a strictly positive function
has strictly positive weighted integral. -/
theorem graphIntegral_pos_of_pos [Nonempty V] {μ u : V → ℝ}
    (hμ : ∀ x, 0 < μ x) (hu : ∀ x, 0 < u x) : 0 < graphIntegral μ u :=
  Finset.sum_pos (fun x _ ↦ mul_pos (hμ x) (hu x)) Finset.univ_nonempty

/-- Fundamental lemma of the discrete calculus of variations: against strictly positive vertex
weights, a function vanishes everywhere if and only if its weighted pairing with every test
function vanishes. -/
theorem graphIntegral_eq_zero_iff_forall_eq_zero {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {f : V → ℝ} :
    (∀ z : V → ℝ, graphIntegral μ (fun x ↦ f x * z x) = 0) ↔ ∀ x, f x = 0 := by
  refine ⟨fun hz x ↦ ?_, fun hf _ ↦ by simp [graphIntegral, hf]⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    mul_nonneg (hμ y).le (mul_self_nonneg (f y))).mp (hz f) x (Finset.mem_univ x)
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (hμ x).ne')

/-- Discrete Jensen inequality for the exponential function with respect to a positive vertex
measure: $|V| \exp\left(\frac{1}{|V|} \int_V u\,d\mu\right) \le \int_V e^u\,d\mu$. -/
theorem jensen_exp_graphIntegral [Nonempty V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    graphVolume μ * Real.exp (graphIntegral μ u / graphVolume μ) ≤
      graphIntegral μ (fun x ↦ Real.exp (u x)) := by
  have hvol_pos : 0 < graphVolume μ := graphVolume_pos hμ
  have hw_nonneg : ∀ x ∈ (Finset.univ : Finset V), 0 ≤ μ x / graphVolume μ :=
    fun x _ ↦ div_nonneg (hμ x).le hvol_pos.le
  have hw_sum : ∑ x ∈ (Finset.univ : Finset V), μ x / graphVolume μ = 1 := by
    rw [← Finset.sum_div, ← graphVolume_def, div_self hvol_pos.ne']
  have hjensen := ConvexOn.map_sum_le convexOn_exp hw_nonneg hw_sum fun x _ ↦ Set.mem_univ (u x)
  simp only [smul_eq_mul] at hjensen
  have hlhs : (∑ x : V, μ x / graphVolume μ * u x) = graphIntegral μ u / graphVolume μ := by
    rw [graphIntegral, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (∑ x : V, μ x / graphVolume μ * Real.exp (u x)) =
      graphIntegral μ (fun x ↦ Real.exp (u x)) / graphVolume μ := by
    rw [graphIntegral, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hrhs] at hjensen
  exact (le_div_iff₀' hvol_pos).mp hjensen

/-- Pairing any function against the weighted Dirac mass at $p$ evaluates the function at $p$. -/
theorem graphIntegral_mul_diracMass {μ : V → ℝ} {p : V} (hp : 0 < μ p) (u : V → ℝ) :
    graphIntegral μ (fun x ↦ u x * diracMass μ p x) = u p := by
  classical
  simp only [graphIntegral, diracMass, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ p]; simp only [Finset.mem_univ, ↓reduceIte]
  have hp_ne : μ p ≠ 0 := hp.ne'
  field_simp [hp_ne]

@[simp, grind =]
theorem graphIntegral_diracMass {μ : V → ℝ} {p : V} (hp : 0 < μ p) :
    graphIntegral μ (diracMass μ p) = 1 := by
  simpa using graphIntegral_mul_diracMass hp (fun _ ↦ (1 : ℝ))

/-- Integrating a finite sum of $m$ weighted Dirac masses yields $m$. -/
theorem graphIntegral_sum_diracMass {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {m : ℕ} (p : Fin m → V) :
    graphIntegral μ (fun x ↦ ∑ s : Fin m, diracMass μ (p s) x) = (m : ℝ) := by
  rw [graphIntegral_sum]; simp [graphIntegral_diracMass (hμ _)]

/-- Weighted average $\bar{u} = \frac{1}{|V|} \int_V u\,d\mu$ of a function on $V$. -/
noncomputable def meanValue (μ : V → ℝ) (u : V → ℝ) : ℝ := graphIntegral μ u / graphVolume μ

theorem meanValue_def (μ : V → ℝ) (u : V → ℝ) :
    meanValue μ u = graphIntegral μ u / graphVolume μ := by rfl

/-- Mean-zero fluctuation $\hat{u}(x) = u(x) - \bar{u}$ of a function on $V$. -/
noncomputable def zeroMeanPart (μ : V → ℝ) (u : V → ℝ) (x : V) : ℝ := u x - meanValue μ u

theorem zeroMeanPart_def (μ : V → ℝ) (u : V → ℝ) (x : V) :
    zeroMeanPart μ u x = u x - meanValue μ u := by rfl

/-- Decomposition $u(x) = \bar{u} + \hat{u}(x)$ into mean value and mean-zero part. -/
theorem eq_meanValue_add_zeroMeanPart (μ : V → ℝ) (u : V → ℝ) (x : V) :
    u x = meanValue μ u + zeroMeanPart μ u x := by simp [zeroMeanPart]

/-- The mean-zero part $\hat{u}$ has vanishing weighted integral. -/
theorem graphIntegral_zeroMeanPart [Nonempty V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    graphIntegral μ (zeroMeanPart μ u) = 0 := by
  have hfn : zeroMeanPart μ u = fun x ↦ u x - meanValue μ u := rfl
  rw [hfn, graphIntegral_sub, graphIntegral_const, meanValue_def,
    div_mul_cancel₀ _ (graphVolume_ne_zero hμ), sub_self]

theorem meanValue_add (μ : V → ℝ) (u v : V → ℝ) :
    meanValue μ (fun x ↦ u x + v x) = meanValue μ u + meanValue μ v := by
  rw [meanValue_def, meanValue_def, meanValue_def, graphIntegral_add, add_div]

theorem meanValue_smul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    meanValue μ (c • u) = c * meanValue μ u := by
  rw [meanValue_def, meanValue_def, graphIntegral_smul, mul_div_assoc]

theorem meanValue_sum {ι : Type*} (μ : V → ℝ) (s : Finset ι) (f : ι → V → ℝ) :
    meanValue μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, meanValue μ (f i) := by
  simp only [meanValue_def]; rw [graphIntegral_sum, Finset.sum_div]

theorem zeroMeanPart_add (μ : V → ℝ) (u v : V → ℝ) (x : V) :
    zeroMeanPart μ (fun y ↦ u y + v y) x = zeroMeanPart μ u x + zeroMeanPart μ v x := by
  rw [zeroMeanPart_def, zeroMeanPart_def, zeroMeanPart_def, meanValue_add]; ring

theorem zeroMeanPart_smul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) (x : V) :
    zeroMeanPart μ (c • u) x = c * zeroMeanPart μ u x := by
  rw [zeroMeanPart_def, zeroMeanPart_def, Pi.smul_apply, smul_eq_mul, meanValue_smul]; ring

theorem zeroMeanPart_sum {ι : Type*} (μ : V → ℝ) (s : Finset ι) (f : ι → V → ℝ) (x : V) :
    zeroMeanPart μ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, zeroMeanPart μ (f i) x := by
  simp only [zeroMeanPart_def]; rw [meanValue_sum, ← Finset.sum_sub_distrib]

end MeasureAndIntegral

/-! ### Discrete Laplacian, gradient, carré du champ, and Green's identities -/

section GradientVector

/-- Weighted discrete gradient vector $\nabla f(x) \in \mathbb{R}^V$ equipped with the Euclidean
$\ell^2$ norm, supported on neighbors $y \sim x$ with entries
$(f(y) - f(x)) \sqrt{w_{xy} / (2 \mu(x))}$. -/
noncomputable def graphGradient {V : Type*} (G : SimpleGraph V)
    (μ : V → ℝ) (w : V → V → ℝ) (f : V → ℝ) (x : V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun y : V ↦
    have := Classical.decPred (G.Adj x)
    if G.Adj x y then (f y - f x) * Real.sqrt (w x y / (2 * μ x)) else 0)

theorem graphGradient_def {V : Type*} (G : SimpleGraph V)
    (μ : V → ℝ) (w : V → V → ℝ) (f : V → ℝ) (x : V) :
    graphGradient G μ w f x = WithLp.toLp 2 (fun y : V ↦
      have := Classical.decPred (G.Adj x)
      if G.Adj x y then (f y - f x) * Real.sqrt (w x y / (2 * μ x)) else 0) := by rfl

@[simp, grind =]
theorem graphGradient_apply {V : Type*} (G : SimpleGraph V)
    (μ : V → ℝ) (w : V → V → ℝ) (f : V → ℝ) (x y : V) :
    graphGradient G μ w f x y = (have := Classical.decPred (G.Adj x)
      if G.Adj x y then (f y - f x) * Real.sqrt (w x y / (2 * μ x)) else 0) := by rfl

end GradientVector

section DiscreteCalculus

variable {V : Type*} [Fintype V]

/-- Weighted graph Laplacian $\Delta u(x) = \frac{1}{\mu(x)} \sum_{y \sim x} w_{yx}(u(y) - u(x))$.
-/
noncomputable def graphLaplacian (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (x : V) : ℝ :=
  have := Classical.decPred (G.Adj x)
  (μ x)⁻¹ * ∑ y ∈ Finset.univ.filter (G.Adj x), w y x * (u y - u x)

theorem graphLaplacian_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (x : V) :
    graphLaplacian G μ w u x = (have := Classical.decPred (G.Adj x)
      (μ x)⁻¹ * ∑ y ∈ Finset.univ.filter (G.Adj x), w y x * (u y - u x)) := by rfl

section LaplacianAlgebra

variable (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)

@[simp, grind =]
theorem graphLaplacian_zero (x : V) : graphLaplacian G μ w 0 x = 0 := by simp [graphLaplacian]

@[simp]
theorem graphLaplacian_const (c : ℝ) (x : V) : graphLaplacian G μ w (fun _ ↦ c) x = 0 := by
  simp [graphLaplacian]

theorem graphLaplacian_add (u v : V → ℝ) (x : V) :
    graphLaplacian G μ w (fun y ↦ u y + v y) x =
      graphLaplacian G μ w u x + graphLaplacian G μ w v x := by
  classical simp only [graphLaplacian, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg ((μ x)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem graphLaplacian_sub (u v : V → ℝ) (x : V) :
    graphLaplacian G μ w (fun y ↦ u y - v y) x =
      graphLaplacian G μ w u x - graphLaplacian G μ w v x := by
  classical simp only [graphLaplacian, ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg ((μ x)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem graphLaplacian_neg (u : V → ℝ) (x : V) :
    graphLaplacian G μ w (fun y ↦ -u y) x = -graphLaplacian G μ w u x := by
  classical simp only [graphLaplacian, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg ((μ x)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem graphLaplacian_smul (c : ℝ) (u : V → ℝ) (x : V) :
    graphLaplacian G μ w (c • u) x = c * graphLaplacian G μ w u x := by
  classical simp only [graphLaplacian, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem graphLaplacian_add_const (u : V → ℝ) (c : ℝ) (x : V) :
    graphLaplacian G μ w (fun y ↦ u y + c) x = graphLaplacian G μ w u x := by
  rw [graphLaplacian_add, graphLaplacian_const, add_zero]

theorem graphLaplacian_sum {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) (x : V) :
    graphLaplacian G μ w (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, graphLaplacian G μ w (f i) x := by
  classical induction s using Finset.induction_on with
  | empty => simp [graphLaplacian]
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [graphLaplacian_add, ih]

end LaplacianAlgebra

/-- Discrete maximum principle sign property: at a global maximum $x_0$ of $u$, the weighted
Laplacian satisfies $\Delta u(x_0) \le 0$. -/
theorem graphLaplacian_le_zero_of_isMax (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ}
    {u : V → ℝ} {x₀ : V} (hμ : 0 < μ x₀) (hw : ∀ y, G.Adj x₀ y → 0 ≤ w y x₀)
    (hmax : ∀ y, u y ≤ u x₀) : graphLaplacian G μ w u x₀ ≤ 0 := by
  classical
  rw [graphLaplacian_def]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hμ.le) (Finset.sum_nonpos fun y hy ↦ ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (hw y (Finset.mem_filter.mp hy).2) (sub_nonpos.mpr (hmax y))

/-- Discrete carré du champ bilinear form
$\Gamma(u,v)(x) = \frac{1}{2\mu(x)} \sum_{y \sim x} w_{xy} (u(y) - u(x))(v(y) - v(x))$. -/
noncomputable def carrDuChamp (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v : V → ℝ) (x : V) : ℝ :=
  have := Classical.decPred (G.Adj x)
  (2 * μ x)⁻¹ * ∑ y ∈ Finset.univ.filter (G.Adj x), w x y * (u y - u x) * (v y - v x)

section CarrDuChampAlgebra

variable (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)

theorem carrDuChamp_def (u v : V → ℝ) (x : V) :
    carrDuChamp G μ w u v x = (have := Classical.decPred (G.Adj x)
      (2 * μ x)⁻¹ * ∑ y ∈ Finset.univ.filter (G.Adj x), w x y * (u y - u x) * (v y - v x)) := by rfl

theorem carrDuChamp_comm (u v : V → ℝ) (x : V) :
    carrDuChamp G μ w u v x = carrDuChamp G μ w v u x := by
  classical simp only [carrDuChamp]
  exact congrArg ((2 * μ x)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem carrDuChamp_add_left (u₁ u₂ v : V → ℝ) (x : V) :
    carrDuChamp G μ w (fun y ↦ u₁ y + u₂ y) v x =
      carrDuChamp G μ w u₁ v x + carrDuChamp G μ w u₂ v x := by
  classical simp only [carrDuChamp, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg ((2 * μ x)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem carrDuChamp_add_right (u v₁ v₂ : V → ℝ) (x : V) :
    carrDuChamp G μ w u (fun y ↦ v₁ y + v₂ y) x =
      carrDuChamp G μ w u v₁ x + carrDuChamp G μ w u v₂ x := by
  rw [carrDuChamp_comm, carrDuChamp_add_left, carrDuChamp_comm G μ w v₁, carrDuChamp_comm G μ w v₂]

theorem carrDuChamp_sub_left (u₁ u₂ v : V → ℝ) (x : V) :
    carrDuChamp G μ w (fun y ↦ u₁ y - u₂ y) v x =
      carrDuChamp G μ w u₁ v x - carrDuChamp G μ w u₂ v x := by
  classical simp only [carrDuChamp, ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg ((2 * μ x)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem carrDuChamp_sub_right (u v₁ v₂ : V → ℝ) (x : V) :
    carrDuChamp G μ w u (fun y ↦ v₁ y - v₂ y) x =
      carrDuChamp G μ w u v₁ x - carrDuChamp G μ w u v₂ x := by
  rw [carrDuChamp_comm, carrDuChamp_sub_left, carrDuChamp_comm G μ w v₁, carrDuChamp_comm G μ w v₂]

theorem carrDuChamp_smul_left (c : ℝ) (u v : V → ℝ) (x : V) :
    carrDuChamp G μ w (c • u) v x = c * carrDuChamp G μ w u v x := by
  classical simp only [carrDuChamp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem carrDuChamp_smul_right (c : ℝ) (u v : V → ℝ) (x : V) :
    carrDuChamp G μ w u (c • v) x = c * carrDuChamp G μ w u v x := by
  rw [carrDuChamp_comm, carrDuChamp_smul_left, carrDuChamp_comm]

@[simp, grind =]
theorem carrDuChamp_zero_left (v : V → ℝ) (x : V) : carrDuChamp G μ w 0 v x = 0 := by
  simp only [carrDuChamp, Pi.zero_apply, sub_self, mul_zero, zero_mul, Finset.sum_const_zero]

@[simp, grind =]
theorem carrDuChamp_zero_right (u : V → ℝ) (x : V) : carrDuChamp G μ w u 0 x = 0 := by
  simp only [carrDuChamp, Pi.zero_apply, sub_self, mul_zero, Finset.sum_const_zero]

@[simp]
theorem carrDuChamp_const_left (c : ℝ) (v : V → ℝ) (x : V) :
    carrDuChamp G μ w (fun _ ↦ c) v x = 0 := by simp [carrDuChamp]

@[simp]
theorem carrDuChamp_const_right (u : V → ℝ) (c : ℝ) (x : V) :
    carrDuChamp G μ w u (fun _ ↦ c) x = 0 := by simp [carrDuChamp]

theorem carrDuChamp_zeroMeanPart (u v : V → ℝ) (x : V) :
    carrDuChamp G μ w (zeroMeanPart μ u) (zeroMeanPart μ v) x = carrDuChamp G μ w u v x := by
  simp [carrDuChamp, zeroMeanPart, sub_sub_sub_cancel_right]

end CarrDuChampAlgebra

/-- Pointwise nonnegativity of the quadratic gradient form $\Gamma(u,u)(x) \ge 0$. -/
theorem carrDuChamp_self_nonneg (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ}
    (u : V → ℝ) {x : V} (hμ : 0 < μ x) (hw : ∀ y, G.Adj x y → 0 ≤ w x y) :
    0 ≤ carrDuChamp G μ w u u x := by
  classical
  rw [carrDuChamp_def]
  refine mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun y hy ↦ ?_)
  simpa only [mul_assoc] using
    mul_nonneg (hw y (Finset.mem_filter.mp hy).2) (mul_self_nonneg (u y - u x))

/-- Pointwise length $|\nabla u|(x) = \sqrt{\Gamma(u,u)(x)}$ of the discrete gradient. -/
noncomputable def gradLength (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (x : V) : ℝ := Real.sqrt (carrDuChamp G μ w u u x)

theorem gradLength_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (u : V → ℝ) (x : V) :
    gradLength G μ w u x = Real.sqrt (carrDuChamp G μ w u u x) := by rfl

theorem gradLength_nonneg (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (u : V → ℝ) (x : V) :
    0 ≤ gradLength G μ w u x := Real.sqrt_nonneg _

theorem sq_gradLength (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ} (u : V → ℝ) {x : V}
    (hμ : 0 < μ x) (hw : ∀ y, G.Adj x y → 0 ≤ w x y) :
    (gradLength G μ w u x) ^ 2 = carrDuChamp G μ w u u x :=
  Real.sq_sqrt (carrDuChamp_self_nonneg G u hμ hw)

/-- The Euclidean norm of the gradient vector $\nabla u(x) \in \mathbb{R}^V$ equals $|\nabla u|(x)$.
-/
theorem norm_graphGradient_eq_gradLength (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ}
    (u : V → ℝ) {x : V} (hμ : 0 < μ x) (hw : ∀ y, G.Adj x y → 0 ≤ w x y) :
    ‖graphGradient G μ w u x‖ = gradLength G μ w u x := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (gradLength_nonneg G μ w u x)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, sq_gradLength G u hμ hw, carrDuChamp_def, Finset.mul_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [graphGradient_apply, Real.norm_eq_abs, sq_abs]
  split_ifs with hadj
  · rw [mul_pow, Real.sq_sqrt (div_nonneg (hw y hadj) (by linarith))]; ring
  · simp

theorem gradLength_zeroMeanPart (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (x : V) : gradLength G μ w (zeroMeanPart μ u) x = gradLength G μ w u x := by
  rw [gradLength_def, gradLength_def, carrDuChamp_zeroMeanPart]

/-- Discrete Green identity (integration by parts) on a finite weighted graph with symmetric edge
weights: $\int_V v \Delta u\,d\mu = -\int_V \Gamma(u,v)\,d\mu$. -/
theorem graphIntegral_mul_graphLaplacian_eq_neg_carrDuChamp (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (u v : V → ℝ) :
    graphIntegral μ (fun x ↦ v x * graphLaplacian G μ w u x) =
      -graphIntegral μ (carrDuChamp G μ w u v) := by
  classical
  let term : V → V → ℝ := fun x y ↦ if G.Adj x y then w x y * (u y - u x) * v x else 0
  have hlhs : graphIntegral μ (fun x ↦ v x * graphLaplacian G μ w u x) =
      ∑ x : V, ∑ y : V, term x y := by
    rw [graphIntegral_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [graphLaplacian_def]
    have hcancel : μ x * (v x * ((μ x)⁻¹ * ∑ y ∈ Finset.univ.filter (G.Adj x),
        w y x * (u y - u x))) =
        ∑ y ∈ Finset.univ.filter (G.Adj x), w y x * (u y - u x) * v x := by
      rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc, mul_right_comm (μ x) (v x) (μ x)⁻¹,
        mul_inv_cancel₀ (hμ x).ne', one_mul, mul_comm (v x)]
    rw [hcancel, Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ ↦ by simp only [term, hw_symm x y]
  have hswap : (∑ x : V, ∑ y : V, term x y) =
      ∑ x : V, ∑ y : V, if G.Adj x y then -(w x y * (u y - u x) * v y) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [term, G.adj_comm, hw_symm y x]; split_ifs <;> ring
  have hrhs : graphIntegral μ (carrDuChamp G μ w u v) = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
      if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0 := by
    rw [graphIntegral_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [carrDuChamp_def, ← Finset.sum_filter]
    have hμx : μ x ≠ 0 := (hμ x).ne'; field_simp [hμx]
  have hcomb : (∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0) =
      -(2 * ∑ x : V, ∑ y : V, term x y) := by
    have htwo : 2 * (∑ x : V, ∑ y : V, term x y) =
        ∑ x : V, ∑ y : V, if G.Adj x y then -(w x y * (u y - u x) * (v y - v x)) else 0 := by
      calc
        2 * (∑ x : V, ∑ y : V, term x y) = (∑ x : V, ∑ y : V, term x y) +
            ∑ x : V, ∑ y : V, if G.Adj x y then -(w x y * (u y - u x) * v y) else 0 := by
          linarith [hswap]
        _ = ∑ x : V, ∑ y : V,
            if G.Adj x y then -(w x y * (u y - u x) * (v y - v x)) else 0 := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [term]; split_ifs <;> ring
    have hneg : (∑ x : V, ∑ y : V,
        if G.Adj x y then -(w x y * (u y - u x) * (v y - v x)) else 0) =
        -(∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs <;> ring
    linarith
  rw [hlhs, hrhs, hcomb]; ring

theorem graphIntegral_graphLaplacian_mul_eq_neg_carrDuChamp (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (u v : V → ℝ) :
    graphIntegral μ (fun x ↦ graphLaplacian G μ w u x * v x) =
      -graphIntegral μ (carrDuChamp G μ w u v) := by
  simpa only [mul_comm] using graphIntegral_mul_graphLaplacian_eq_neg_carrDuChamp G hμ hw_symm u v

@[simp, grind =]
theorem graphIntegral_graphLaplacian (G : SimpleGraph V) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x) (u : V → ℝ) :
    graphIntegral μ (graphLaplacian G μ w u) = 0 := by
  have hid := graphIntegral_mul_graphLaplacian_eq_neg_carrDuChamp G hμ hw_symm u (fun _ ↦ 1)
  rw [show (fun x ↦ (1 : ℝ) * graphLaplacian G μ w u x) = graphLaplacian G μ w u from
      funext fun _ ↦ one_mul _,
    show carrDuChamp G μ w u (fun _ ↦ 1) = 0 from
      funext fun x ↦ carrDuChamp_const_right G μ w u 1 x, graphIntegral_zero, neg_zero] at hid
  exact hid

/-- On a connected finite graph with positive vertex and edge weights, the Dirichlet energy
$\int_V \Gamma(u,u)\,d\mu$ vanishes if and only if $u$ is constant. -/
theorem exists_const_iff_graphIntegral_carrDuChamp_eq_zero {G : SimpleGraph V}
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {w : V → V → ℝ} (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) {u : V → ℝ} :
    graphIntegral μ (carrDuChamp G μ w u u) = 0 ↔ ∃ c : ℝ, ∀ x, u x = c := by
  classical
  refine ⟨fun hzero ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hw_nn : ∀ x y, G.Adj x y → 0 ≤ w x y := fun x y hxy ↦ (hw_pos x y hxy).le
    have hedge : ∀ {x y : V}, G.Adj x y → u x = u y := fun {x y} hxy ↦ by
      have hx_term := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg (hμ z).le (carrDuChamp_self_nonneg G u (hμ z) (hw_nn z))).mp hzero
        x (Finset.mem_univ x)
      have hx := (mul_eq_zero.mp hx_term).resolve_left (hμ x).ne'
      rw [carrDuChamp_def] at hx
      have hsum_zero := (mul_eq_zero.mp hx).resolve_left (inv_ne_zero (by linarith [hμ x]))
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦ by
        simpa only [mul_assoc] using
          mul_nonneg (hw_nn x z (Finset.mem_filter.mp hz).2) (mul_self_nonneg (u z - u x))).mp
        hsum_zero y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩)
      have hmul : w x y * ((u y - u x) * (u y - u x)) = 0 := by simpa only [mul_assoc] using hterm
      linarith [mul_self_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hw_pos x y hxy).ne')]
    obtain ⟨x₀⟩ := hG.nonempty
    refine ⟨u x₀, fun x ↦ ?_⟩
    obtain ⟨p⟩ := hG.preconnected x x₀
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hedge hadj).trans ih
  · rw [show u = fun _ ↦ c from funext hc,
      show carrDuChamp G μ w (fun _ ↦ c) (fun _ ↦ c) = 0 from
        funext fun x ↦ carrDuChamp_const_left G μ w c _ x, graphIntegral_zero]

/-- On a connected finite graph with symmetric positive edge weights and positive vertex measure,
a function is discrete-harmonic ($\Delta u = 0$) if and only if it is constant. -/
theorem exists_const_iff_graphLaplacian_eq_zero {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) {u : V → ℝ} :
    (∀ x, graphLaplacian G μ w u x = 0) ↔ ∃ c : ℝ, ∀ x, u x = c := by
  refine ⟨fun hlap ↦ ?_, fun ⟨c, hc⟩ x ↦ ?_⟩
  · have hid := graphIntegral_mul_graphLaplacian_eq_neg_carrDuChamp G hμ hw_symm u u
    simp only [hlap, mul_zero] at hid
    have h0 : (0 : ℝ) = -graphIntegral μ (carrDuChamp G μ w u u) := by
      simpa [graphIntegral] using hid
    exact (exists_const_iff_graphIntegral_carrDuChamp_eq_zero hG hμ hw_pos).mp (by linarith)
  · rw [show u = fun _ ↦ c from funext hc, graphLaplacian_const]

end DiscreteCalculus

/-! ### Weighted Sobolev Hilbert space $W^{1,2}(V)$, compactness, and Poincaré inequality -/

section SobolevSpace

/-- Weighted discrete Sobolev space $W^{1,2}(V) = H^1(V)$ on a finite graph, endowed with the
inner product $\langle u, v \rangle_{W^{1,2}} = \int_V (\Gamma(u,v) + u v)\,d\mu$ and induced
Hilbert norm $\|u\|_{W^{1,2}} = \left(\int_V (|\nabla u|^2 + u^2)\,d\mu\right)^{1/2}$. -/
structure GraphSobolev {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) where
  /-- Underlying real-valued function on the vertex set $V$. -/
  toFun : V → ℝ

section GraphSobolevAPI

variable {V : Type*} [Fintype V]

/-- Coercion from `GraphSobolev` to functions `V → ℝ`. -/
instance instFunLikeGraphSobolev (G : SimpleGraph V) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) :
    FunLike (GraphSobolev G hμ hw_symm hw_pos) V ℝ where
  coe u := u.toFun
  coe_injective u v h := by cases u; cases v; congr

section GraphSobolevPointwise

variable {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x, 0 < μ x}
  {w : V → V → ℝ} {hw_symm : ∀ x y, w x y = w y x} {hw_pos : ∀ x y, G.Adj x y → 0 < w x y}

@[ext]
theorem graphSobolev_ext {u v : GraphSobolev G hμ hw_symm hw_pos} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

@[simp, grind =]
theorem graphSobolev_mk_apply (f : V → ℝ) (x : V) :
    (GraphSobolev.mk f : GraphSobolev G hμ hw_symm hw_pos) x = f x := by rfl

end GraphSobolevPointwise

variable (G : SimpleGraph V) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
  (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)

/-- Pointwise additive group structure on `GraphSobolev`. -/
instance instAddCommGroupGraphSobolev : AddCommGroup (GraphSobolev G hμ hw_symm hw_pos) :=
  { zero := ⟨0⟩, add := fun u v ↦ ⟨u.toFun + v.toFun⟩, neg := fun u ↦ ⟨-u.toFun⟩,
    sub := fun u v ↦ ⟨u.toFun - v.toFun⟩, nsmul := fun n u ↦ ⟨n • u.toFun⟩,
    zsmul := fun n u ↦ ⟨n • u.toFun⟩,
    add_assoc := fun u v z ↦ graphSobolev_ext fun x ↦ add_assoc (u x) (v x) (z x),
    zero_add := fun u ↦ graphSobolev_ext fun x ↦ zero_add (u x),
    add_zero := fun u ↦ graphSobolev_ext fun x ↦ add_zero (u x),
    nsmul_zero := fun u ↦ graphSobolev_ext fun x ↦ zero_smul ℕ (u x),
    nsmul_succ := fun n u ↦ graphSobolev_ext fun x ↦ succ_nsmul (u x) n,
    sub_eq_add_neg := fun u v ↦ graphSobolev_ext fun x ↦ sub_eq_add_neg (u x) (v x),
    zsmul_zero' := fun u ↦ graphSobolev_ext fun x ↦ zero_smul ℤ (u x),
    zsmul_succ' := fun n u ↦ graphSobolev_ext fun x ↦ SubNegMonoid.zsmul_succ' n (u x),
    zsmul_neg' := fun n u ↦ graphSobolev_ext fun x ↦ SubNegMonoid.zsmul_neg' n (u x),
    neg_add_cancel := fun u ↦ graphSobolev_ext fun x ↦ neg_add_cancel (u x),
    add_comm := fun u v ↦ graphSobolev_ext fun x ↦ add_comm (u x) (v x) }

/-- Pointwise real vector space structure on `GraphSobolev`. -/
instance instModuleGraphSobolev : Module ℝ (GraphSobolev G hμ hw_symm hw_pos) :=
  { smul := fun r u ↦ ⟨r • u.toFun⟩,
    one_smul := fun u ↦ graphSobolev_ext fun x ↦ one_smul ℝ (u x),
    mul_smul := fun r s u ↦ graphSobolev_ext fun x ↦ mul_smul r s (u x),
    smul_zero := fun r ↦ graphSobolev_ext fun _ ↦ smul_zero r,
    smul_add := fun r u v ↦ graphSobolev_ext fun x ↦ smul_add r (u x) (v x),
    add_smul := fun r s u ↦ graphSobolev_ext fun x ↦ add_smul r s (u x),
    zero_smul := fun u ↦ graphSobolev_ext fun x ↦ zero_smul ℝ (u x) }

section GraphSobolevSimp

variable {G hμ hw_symm hw_pos}

@[simp, grind =]
theorem graphSobolev_zero_apply (x : V) : (0 : GraphSobolev G hμ hw_symm hw_pos) x = 0 := by rfl

@[simp, grind =]
theorem graphSobolev_add_apply (u v : GraphSobolev G hμ hw_symm hw_pos) (x : V) :
    (u + v) x = u x + v x := by rfl

@[simp, grind =]
theorem graphSobolev_sub_apply (u v : GraphSobolev G hμ hw_symm hw_pos) (x : V) :
    (u - v) x = u x - v x := by rfl

@[simp, grind =]
theorem graphSobolev_neg_apply (u : GraphSobolev G hμ hw_symm hw_pos) (x : V) :
    (-u) x = -u x := by rfl

@[simp, grind =]
theorem graphSobolev_smul_apply (r : ℝ) (u : GraphSobolev G hμ hw_symm hw_pos) (x : V) :
    (r • u) x = r * u x := by rfl

end GraphSobolevSimp

/-- Inner product core equipping `GraphSobolev` with $\int_V (\Gamma(u,v) + u v)\,d\mu$. -/
@[instance_reducible]
noncomputable def graphSobolevCore :
    InnerProductSpace.Core ℝ (GraphSobolev G hμ hw_symm hw_pos) where
  inner u v := graphIntegral μ (fun x ↦ carrDuChamp G μ w u v x + u x * v x)
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only; rw [carrDuChamp_comm, mul_comm (v x) (u x)]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact graphIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦ add_nonneg
      (carrDuChamp_self_nonneg G u (hμ x) fun y hy ↦ (hw_pos x y hy).le) (mul_self_nonneg (u x))
  add_left u v z := by
    rw [show (fun x ↦ carrDuChamp G μ w (⇑(u + v)) z x + (u + v) x * z x) =
      fun x ↦ (carrDuChamp G μ w u z x + u x * z x) + (carrDuChamp G μ w v z x + v x * z x) from
      funext fun x ↦ by
        have hcd := carrDuChamp_add_left G μ w u v z x
        change carrDuChamp G μ w (⇑(u + v)) z x = _ at hcd
        rw [hcd, graphSobolev_add_apply]; ring, graphIntegral_add]
  smul_left u v r := by
    simp only [RCLike.conj_to_real]
    rw [show (fun x ↦ carrDuChamp G μ w (⇑(r • u)) v x + (r • u) x * v x) =
      fun x ↦ r * (carrDuChamp G μ w u v x + u x * v x) from funext fun x ↦ by
        have hcd := carrDuChamp_smul_left G μ w r u v x
        change carrDuChamp G μ w (⇑(r • u)) v x = _ at hcd
        rw [hcd, graphSobolev_smul_apply]; ring, graphIntegral_const_mul]
  definite u hu := graphSobolev_ext fun x ↦ by
    have hnn : ∀ y : V, 0 ≤ carrDuChamp G μ w u u y + u y * u y := fun y ↦ add_nonneg
      (carrDuChamp_self_nonneg G u (hμ y) fun z hz ↦ (hw_pos y z hz).le) (mul_self_nonneg (u y))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (hμ y).le (hnn y)).mp hu x (Finset.mem_univ x)
    have hsum_zero := (mul_eq_zero.mp hterm).resolve_left (hμ x).ne'
    have hcd_nn := carrDuChamp_self_nonneg G u (hμ x) fun z hz ↦ (hw_pos x z hz).le
    exact mul_self_eq_zero.mp (by linarith [mul_self_nonneg (u x)])

/-- Normed additive commutative group structure on `GraphSobolev` induced by the $W^{1,2}(V)$
inner product. -/
noncomputable instance instNormedAddCommGroupGraphSobolev :
    NormedAddCommGroup (GraphSobolev G hμ hw_symm hw_pos) :=
  (graphSobolevCore G hμ hw_symm hw_pos).toNormedAddCommGroup

/-- Real inner product space structure on `GraphSobolev`. -/
noncomputable instance instInnerProductSpaceGraphSobolev :
    InnerProductSpace ℝ (GraphSobolev G hμ hw_symm hw_pos) :=
  InnerProductSpace.ofCore (graphSobolevCore G hμ hw_symm hw_pos).toCore

/-- Linear isomorphism between `GraphSobolev` and the underlying function space `V → ℝ`. -/
def graphSobolevLinearEquivFun : GraphSobolev G hμ hw_symm hw_pos ≃ₗ[ℝ] (V → ℝ) :=
  { toFun := fun u ↦ u.toFun, invFun := fun f ↦ ⟨f⟩, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Finite-dimensionality of `GraphSobolev` over $\mathbb{R}$ on any finite vertex set $V$. -/
instance instFiniteDimensionalGraphSobolev :
    FiniteDimensional ℝ (GraphSobolev G hμ hw_symm hw_pos) :=
  Module.Finite.equiv (graphSobolevLinearEquivFun G hμ hw_symm hw_pos).symm

/-- Continuous linear equivalence between $W^{1,2}(V)$ and $V \to \mathbb{R}$. -/
noncomputable def graphSobolevEquivFun : GraphSobolev G hμ hw_symm hw_pos ≃L[ℝ] (V → ℝ) :=
  (graphSobolevLinearEquivFun G hμ hw_symm hw_pos).toContinuousLinearEquiv

@[simp, grind =]
theorem graphSobolevEquivFun_apply (u : GraphSobolev G hμ hw_symm hw_pos) (x : V) :
    graphSobolevEquivFun G hμ hw_symm hw_pos u x = u x := by
  rw [graphSobolevEquivFun]
  exact congrFun (congrFun (LinearEquiv.coe_toContinuousLinearEquiv'
    (graphSobolevLinearEquivFun G hμ hw_symm hw_pos)) u) x

@[simp, grind =]
theorem graphSobolevEquivFun_symm_apply (f : V → ℝ) (x : V) :
    (graphSobolevEquivFun G hμ hw_symm hw_pos).symm f x = f x := by
  rw [graphSobolevEquivFun]
  exact DFunLike.congr_fun (congrFun (LinearEquiv.coe_toContinuousLinearEquiv_symm'
    (graphSobolevLinearEquivFun G hμ hw_symm hw_pos)) f) x

/-- Explicit formula for the $W^{1,2}(V)$ inner product. -/
theorem graphSobolev_inner_eq (u v : GraphSobolev G hμ hw_symm hw_pos) :
    inner ℝ u v = graphIntegral μ (fun x ↦ carrDuChamp G μ w u v x + u x * v x) := by rfl

/-- Explicit formula for the squared $W^{1,2}(V)$ norm:
$\|u\|_{W^{1,2}}^2 = \int_V (|\nabla u|^2 + u^2)\,d\mu$. -/
theorem graphSobolev_norm_sq_eq (u : GraphSobolev G hμ hw_symm hw_pos) :
    ‖u‖ ^ 2 = graphIntegral μ (fun x ↦ (gradLength G μ w u x) ^ 2 + (u x) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, graphSobolev_inner_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only; rw [sq_gradLength G u (hμ x) fun y hy ↦ (hw_pos x y hy).le, sq]

/-- Explicit formula for the $W^{1,2}(V)$ norm:
$\|u\|_{W^{1,2}} = \left(\int_V (|\nabla u|^2 + u^2)\,d\mu\right)^{1/2}$. -/
theorem graphSobolev_norm_eq (u : GraphSobolev G hμ hw_symm hw_pos) :
    ‖u‖ = Real.sqrt (graphIntegral μ (fun x ↦ (gradLength G μ w u x) ^ 2 + (u x) ^ 2)) := by
  rw [← graphSobolev_norm_sq_eq G hμ hw_symm hw_pos u, Real.sqrt_sq (norm_nonneg u)]

/-- Precompactness of bounded sets in $W^{1,2}(V)$ on a finite weighted graph: the closure of
every bounded subset is compact. -/
theorem sobolev_isCompact_closure_of_isBounded
    {s : Set (GraphSobolev G hμ hw_symm hw_pos)} (hs : Bornology.IsBounded s) :
    IsCompact (closure s) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure hs.closure

/-- Sequential precompactness of $W^{1,2}(V)$: every bounded sequence in $W^{1,2}(V)$ admits a
convergent subsequence in $W^{1,2}(V)$. -/
theorem sobolev_exists_subseq_tendsto (u : ℕ → GraphSobolev G hμ hw_symm hw_pos)
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (u_lim : GraphSobolev G hμ hw_symm hw_pos) (φ : ℕ → ℕ),
      StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds u_lim) := by
  obtain ⟨u_lim, _, φ, hφ_mono, hφ_lim⟩ :=
    (sobolev_isCompact_closure_of_isBounded G hμ hw_symm hw_pos hu).tendsto_subseq
      fun n ↦ subset_closure (Set.mem_range_self n)
  exact ⟨u_lim, φ, hφ_mono, hφ_lim⟩

/-- Convergence in $W^{1,2}(V)$ implies pointwise convergence at every vertex $x \in V$. -/
theorem sobolev_tendsto_eval {ι : Type*} {l : Filter ι}
    {u : ι → GraphSobolev G hμ hw_symm hw_pos} {u_lim : GraphSobolev G hμ hw_symm hw_pos}
    (h : Filter.Tendsto u l (nhds u_lim)) (x : V) :
    Filter.Tendsto (fun n ↦ u n x) l (nhds (u_lim x)) := by
  simpa only [Function.comp_def, graphSobolevEquivFun_apply] using
    (((continuous_apply x).comp
      (graphSobolevEquivFun G hμ hw_symm hw_pos).continuous).tendsto u_lim).comp h

end GraphSobolevAPI

/-- Discrete Poincaré inequality on a connected finite weighted graph: there exists $C > 0$
depending only on $(G, \mu, w)$ such that $\int_V u^2\,d\mu \le C \int_V |\nabla u|^2\,d\mu$ for
all functions $u : V \to \mathbb{R}$ with $\int_V u\,d\mu = 0$. -/
theorem poincare_inequality {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) :
    ∃ C > 0, ∀ u : V → ℝ, graphIntegral μ u = 0 →
      graphIntegral μ (fun x ↦ (u x) ^ 2) ≤
        C * graphIntegral μ (fun x ↦ (gradLength G μ w u x) ^ 2) := by
  classical
  have hV : Nonempty V := hG.nonempty
  by_cases hsub : Subsingleton V
  · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    obtain ⟨x₀⟩ := hV
    rw [graphIntegral_def, show (Finset.univ : Finset V) = {x₀} from
      by ext x; simp [Subsingleton.elim x x₀], Finset.sum_singleton] at hu
    have hux₀ : u x₀ = 0 := (mul_eq_zero.mp hu).resolve_left (hμ x₀).ne'
    rw [show u = 0 from funext fun x ↦ by rw [Subsingleton.elim x x₀, hux₀]; rfl]
    simpa using graphIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦ sq_nonneg (gradLength G μ w 0 x)
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨x₁, x₂, hx₁₂⟩ := exists_pair_ne V
    let E := GraphSobolev G hμ hw_symm hw_pos
    let S : Set E := {u : E | graphIntegral μ u = 0} ∩ Metric.sphere 0 1
    have hcoord : ∀ x : V, Continuous (fun u : E ↦ u x) := fun x ↦ by
      simpa only [Function.comp_def, graphSobolevEquivFun_apply] using
        (continuous_apply x).comp (graphSobolevEquivFun G hμ hw_symm hw_pos).continuous
    have hcont_int : Continuous (fun u : E ↦ graphIntegral μ u) := by
      simp only [graphIntegral_def]
      exact continuous_sum_finset _ fun x _ ↦ continuous_const.mul (hcoord x)
    have hclosed_S : IsClosed S :=
      (isClosed_eq hcont_int continuous_const).inter Metric.isClosed_sphere
    have hbdd_S : Bornology.IsBounded S := Metric.isBounded_sphere.subset Set.inter_subset_right
    have hcomp_S : IsCompact S := by
      simpa only [hclosed_S.closure_eq] using
        sobolev_isCompact_closure_of_isBounded G hμ hw_symm hw_pos hbdd_S
    let v₀_fun : V → ℝ := fun x ↦ if x = x₁ then μ x₂ else if x = x₂ then -μ x₁ else 0
    have hv₀_int : graphIntegral μ v₀_fun = 0 := by
      rw [graphIntegral_def, ← Finset.sum_subset (Finset.subset_univ ({x₁, x₂} : Finset V))]
      · rw [Finset.sum_pair hx₁₂]; simp only [v₀_fun, ↓reduceIte, hx₁₂.symm]; ring
      · intro x _ hx_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
        simp [v₀_fun, hx_not.1, hx_not.2]
    let v₀ : E := ⟨v₀_fun⟩
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      have hx₁ : v₀_fun x₁ = 0 := congrArg (fun u : E ↦ u x₁) h0
      simp only [v₀_fun, ↓reduceIte] at hx₁; exact (hμ x₂).ne' hx₁
    have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    have hw₀_mem : (‖v₀‖⁻¹ • v₀ : E) ∈ S := ⟨by
      change graphIntegral μ (‖v₀‖⁻¹ • v₀_fun) = 0; rw [graphIntegral_smul, hv₀_int, mul_zero], by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hv₀_norm_pos.ne']⟩
    let Φ : E → ℝ := fun u ↦ graphIntegral μ (carrDuChamp G μ w u u)
    have hcont_Φ : Continuous Φ := by
      simp only [Φ, graphIntegral_def, carrDuChamp_def]
      refine continuous_sum_finset _ fun x _ ↦ continuous_const.mul ?_
      refine continuous_const.mul (continuous_sum_finset _ fun y _ ↦ ?_)
      exact (continuous_const.mul ((hcoord y).sub (hcoord x))).mul ((hcoord y).sub (hcoord x))
    obtain ⟨u_min, hu_min_S, hu_min_le⟩ :=
      hcomp_S.exists_isMinOn ⟨‖v₀‖⁻¹ • v₀, hw₀_mem⟩ hcont_Φ.continuousOn
    have hu_min_pos : 0 < Φ u_min := by
      refine lt_of_le_of_ne (graphIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦
        carrDuChamp_self_nonneg G u_min (hμ x) fun y hy ↦ (hw_pos x y hy).le) fun hzero ↦ ?_
      obtain ⟨c, hc⟩ :=
        (exists_const_iff_graphIntegral_carrDuChamp_eq_zero hG hμ hw_pos).mp hzero.symm
      have hint_zero : graphIntegral μ u_min = 0 := hu_min_S.1
      rw [show (u_min : V → ℝ) = fun _ ↦ c from funext hc, graphIntegral_const] at hint_zero
      have hc0 : c = 0 := (mul_eq_zero.mp hint_zero).resolve_right (graphVolume_ne_zero hμ)
      have hu0 : u_min = 0 := graphSobolev_ext fun x ↦ by rw [hc x, hc0]; rfl
      have hnorm1 : ‖u_min‖ = 1 := mem_sphere_zero_iff_norm.mp hu_min_S.2
      simp [hu0] at hnorm1
    refine ⟨(Φ u_min)⁻¹, inv_pos.mpr hu_min_pos, fun u hu_int ↦ ?_⟩
    let u_E : E := ⟨u⟩
    by_cases hu0 : u_E = 0
    · rw [show u = 0 from funext fun x ↦ congrArg (fun v : E ↦ v x) hu0]
      simpa using mul_nonneg (inv_nonneg.mpr hu_min_pos.le)
        (graphIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦ sq_nonneg (gradLength G μ w 0 x))
    · have hnorm_pos : 0 < ‖u_E‖ := norm_pos_iff.mpr hu0
      have hw_mem : (‖u_E‖⁻¹ • u_E : E) ∈ S := ⟨by
        change graphIntegral μ (‖u_E‖⁻¹ • u) = 0; rw [graphIntegral_smul, hu_int, mul_zero], by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hnorm_pos.ne']⟩
      have hmin_w : Φ u_min ≤ Φ (‖u_E‖⁻¹ • u_E) := hu_min_le hw_mem
      have hΦ_scale : Φ (‖u_E‖⁻¹ • u_E) =
          (‖u_E‖ ^ 2)⁻¹ * graphIntegral μ (fun x ↦ (gradLength G μ w u x) ^ 2) := by
        change graphIntegral μ (fun x ↦ carrDuChamp G μ w (‖u_E‖⁻¹ • u) (‖u_E‖⁻¹ • u) x) = _
        rw [show (fun x ↦ carrDuChamp G μ w (‖u_E‖⁻¹ • u) (‖u_E‖⁻¹ • u) x) =
          fun x ↦ (‖u_E‖ ^ 2)⁻¹ * (gradLength G μ w u x) ^ 2 from funext fun x ↦ by
            rw [carrDuChamp_smul_left, carrDuChamp_smul_right,
              sq_gradLength G u (hμ x) fun y hy ↦ (hw_pos x y hy).le]; ring,
          graphIntegral_const_mul]
      have hL2_le_norm : graphIntegral μ (fun x ↦ (u x) ^ 2) ≤ ‖u_E‖ ^ 2 := by
        have hnorm_sq : ‖u_E‖ ^ 2 =
            graphIntegral μ (fun x ↦ (gradLength G μ w u x) ^ 2 + (u x) ^ 2) :=
          graphSobolev_norm_sq_eq G hμ hw_symm hw_pos u_E
        rw [hnorm_sq, graphIntegral_add]
        linarith [graphIntegral_nonneg (fun x ↦ (hμ x).le)
          fun x ↦ sq_nonneg (gradLength G μ w u x)]
      rw [hΦ_scale] at hmin_w
      have hmul := (le_inv_mul_iff₀' (sq_pos_of_pos hnorm_pos)).mp hmin_w
      exact hL2_le_norm.trans ((le_inv_mul_iff₀ hu_min_pos).mpr (by linarith))

end SobolevSpace

/-! ### Poisson / Green background solvability and Cholesky exponential variational solver -/

section ScalarCoercivity

/-- Sharp global lower bound for scalar exponential-linear coercivity terms:
$K (1 + \log(c / K)) \le c e^t - K t$ for $c > 0$, $K > 0$, and $t \in \mathbb{R}$. -/
theorem le_mul_exp_sub_mul {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (t : ℝ) :
    K * (1 + Real.log (c / K)) ≤ c * Real.exp t - K * t := by
  have hexp := Real.add_one_le_exp (t - Real.log (K / c))
  rw [Real.exp_sub, Real.exp_log (div_pos hK hc), div_div_eq_mul_div] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp hK.le
  have hrhs : K * (Real.exp t * c / K) = c * Real.exp t := by field_simp [hK.ne']
  have hKlog : K * Real.log (K / c) = -(K * Real.log (c / K)) := by
    rw [show Real.log (c / K) = -Real.log (K / c) by rw [← Real.log_inv, inv_div]]; ring
  linarith

/-- Sublevel coercivity for $t \mapsto c e^t - K t$ when $c > 0$ and $K > 0$: every sublevel set
$\{t \in \mathbb{R} \mid c e^t - K t \le M\}$ is uniformly bounded in absolute value. -/
theorem exists_abs_le_of_mul_exp_sub_mul_le {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (M : ℝ) :
    ∃ B > 0, ∀ t : ℝ, c * Real.exp t - K * t ≤ M → |t| ≤ B := by
  let B : ℝ := max 1 (max (|M| / K) (max (8 * K / c) (8 * (|M| + 1) / c)))
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨B, lt_of_lt_of_le zero_lt_one hB1, fun t ht ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · by_cases ht0 : 0 ≤ t
    · linarith
    · push Not at ht0
      have ht_div : -t < |M| / K :=
        (lt_div_iff₀ hK).mpr (by linarith [mul_pos hc (Real.exp_pos t), le_abs_self M])
      have hMK : |M| / K ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      linarith
  · by_contra hgt; push Not at hgt
    have ht_pos : 0 < t := lt_trans zero_lt_one (lt_of_le_of_lt hB1 hgt)
    have hKt_lt : 8 * K < t * c := (div_lt_iff₀ hc).mp
      (lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hgt)
    have hMt_lt : 8 * (|M| + 1) < t * c := (div_lt_iff₀ hc).mp
      (lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hgt)
    have hKt_sq : K * t < c * t ^ 2 / 8 := by nlinarith
    have hMt_sq : M < c * t ^ 2 / 8 := by nlinarith [le_abs_self M]
    have hsq := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (t / 2)) 2
    rw [sq (Real.exp _), ← Real.exp_add, add_halves] at hsq
    linarith [mul_le_mul_of_nonneg_left (show t ^ 2 / 4 ≤ Real.exp t by nlinarith) hc.le]

end ScalarCoercivity

section PoissonAndVariational

variable {V : Type*} [Fintype V]

/-- Two functions on a connected finite weighted graph with identical Laplacians differ by an
additive constant. -/
theorem exists_const_of_graphLaplacian_eq {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {u₁ u₂ : V → ℝ} (h : ∀ x, graphLaplacian G μ w u₁ x = graphLaplacian G μ w u₂ x) :
    ∃ c : ℝ, ∀ x, u₁ x - u₂ x = c :=
  (exists_const_iff_graphLaplacian_eq_zero hG hμ hw_symm hw_pos
    (u := fun x ↦ u₁ x - u₂ x)).mp fun x ↦ by rw [graphLaplacian_sub, h x, sub_self]

/-- Unique solvability of the discrete Poisson equation $\Delta u_0 = f$ in the zero-mean subspace
$\{u_0 : V \to \mathbb{R} \mid \int_V u_0\,d\mu = 0\}$ whenever $\int_V f\,d\mu = 0$. -/
theorem existsUnique_zeroMean_graphLaplacian_eq {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {f : V → ℝ} (hf : graphIntegral μ f = 0) :
    ∃! u₀ : V → ℝ, graphIntegral μ u₀ = 0 ∧ ∀ x, graphLaplacian G μ w u₀ x = f x := by
  have hV : Nonempty V := hG.nonempty
  let intLM : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := graphIntegral μ, map_add' := graphIntegral_add μ, map_smul' := graphIntegral_smul μ }
  let H : Submodule ℝ (V → ℝ) := LinearMap.ker intLM
  let lapH : H →ₗ[ℝ] H :=
    { toFun := fun u ↦ ⟨graphLaplacian G μ w u.1, graphIntegral_graphLaplacian G hμ hw_symm u.1⟩
      map_add' := fun u v ↦ Subtype.ext (funext fun x ↦ graphLaplacian_add G μ w u.1 v.1 x)
      map_smul' := fun c u ↦ Subtype.ext (funext fun x ↦ graphLaplacian_smul G μ w c u.1 x) }
  have hinj : Function.Injective lapH := fun u₁ u₂ heq ↦ by
    obtain ⟨c, hc⟩ := exists_const_of_graphLaplacian_eq hG hμ hw_symm hw_pos
      fun x ↦ congrArg (fun v : H ↦ v.1 x) heq
    have hu₁0 : graphIntegral μ u₁.1 = 0 := u₁.2
    have hu₂0 : graphIntegral μ u₂.1 = 0 := u₂.2
    have hdiff : graphIntegral μ (fun x ↦ u₁.1 x - u₂.1 x) = 0 := by
      rw [graphIntegral_sub, hu₁0, hu₂0, sub_self]
    rw [show (fun x ↦ u₁.1 x - u₂.1 x) = fun _ ↦ c from funext hc, graphIntegral_const] at hdiff
    have hc0 : c = 0 := (mul_eq_zero.mp hdiff).resolve_right (graphVolume_ne_zero hμ)
    exact Subtype.ext (funext fun x ↦ sub_eq_zero.mp ((hc x).trans hc0))
  obtain ⟨u₀, hu₀_eq⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨f, hf⟩
  refine ⟨u₀.1, ⟨u₀.2, fun x ↦ congrArg (fun v : H ↦ v.1 x) hu₀_eq⟩,
    fun u₁ ⟨hu₁_int, hu₁_lap⟩ ↦ ?_⟩
  have hsub_eq : lapH ⟨u₁, hu₁_int⟩ = lapH u₀ := by
    rw [hu₀_eq]; exact Subtype.ext (funext hu₁_lap)
  exact congrArg Subtype.val (hinj hsub_eq)

/-- Balanced discrete vortex source $4\pi \sum_{s=1}^m \delta_{p_s}(x) - \frac{4\pi m}{|V|}$. -/
noncomputable def vortexSource (μ : V → ℝ) {m : ℕ} (p : Fin m → V) (x : V) : ℝ :=
  4 * Real.pi * (∑ s : Fin m, diracMass μ (p s) x) - 4 * Real.pi * (m : ℝ) / graphVolume μ

theorem vortexSource_def (μ : V → ℝ) {m : ℕ} (p : Fin m → V) (x : V) :
    vortexSource μ p x = 4 * Real.pi * (∑ s : Fin m, diracMass μ (p s) x) -
      4 * Real.pi * (m : ℝ) / graphVolume μ := by rfl

/-- The balanced vortex source has zero weighted integral on $V$. -/
theorem graphIntegral_vortexSource [Nonempty V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {m : ℕ} (p : Fin m → V) : graphIntegral μ (vortexSource μ p) = 0 := by
  have hfn : vortexSource μ p = fun x ↦ 4 * Real.pi * (∑ s : Fin m, diracMass μ (p s) x) -
      4 * Real.pi * (m : ℝ) / graphVolume μ := rfl
  rw [hfn, graphIntegral_sub, graphIntegral_const_mul, graphIntegral_sum_diracMass hμ,
    graphIntegral_const, div_mul_cancel₀ _ (graphVolume_ne_zero hμ), sub_self]

/-- Canonical mean-zero Green background potential $u_0 : V \to \mathbb{R}$ solving
$\Delta u_0 = 4\pi \sum_{s=1}^m \delta_{p_s} - \frac{4\pi m}{|V|}$. -/
noncomputable def greenBackground (G : SimpleGraph V) (hG : G.Connected)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {m : ℕ} (p : Fin m → V) : V → ℝ :=
  (existsUnique_zeroMean_graphLaplacian_eq hG hμ hw_symm hw_pos
    (@graphIntegral_vortexSource V _ hG.nonempty μ hμ m p)).choose

@[simp, grind =]
theorem graphIntegral_greenBackground (G : SimpleGraph V) (hG : G.Connected)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {m : ℕ} (p : Fin m → V) :
    graphIntegral μ (greenBackground G hG hμ hw_symm hw_pos p) = 0 :=
  (existsUnique_zeroMean_graphLaplacian_eq hG hμ hw_symm hw_pos
    (@graphIntegral_vortexSource V _ hG.nonempty μ hμ m p)).choose_spec.1.1

@[simp, grind =]
theorem graphLaplacian_greenBackground (G : SimpleGraph V) (hG : G.Connected)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {m : ℕ} (p : Fin m → V) (x : V) :
    graphLaplacian G μ w (greenBackground G hG hμ hw_symm hw_pos p) x = vortexSource μ p x :=
  (existsUnique_zeroMean_graphLaplacian_eq hG hμ hw_symm hw_pos
    (@graphIntegral_vortexSource V _ hG.nonempty μ hμ m p)).choose_spec.1.2 x

/-- Multi-component Cholesky exponential energy functional
$$E(q) = \int_V \left(\frac{1}{2} \sum_{i=1}^m \Gamma(q_i, q_i)
  + \sum_{i=1}^m \left(e^{u_{0,i} + (M q)_i} - g_i q_i\right)\right) d\mu$$
for an invertible coupling factor $M \in \mathbb{R}^{m \times m}$, background potential $u_0$,
and linear source vector $g$. -/
noncomputable def choleskyExpFunctional (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u₀ : Fin m → V → ℝ) (g : Fin m → ℝ)
    (q : Fin m → V → ℝ) : ℝ :=
  graphIntegral μ (fun x ↦
    (1 / 2 : ℝ) * (∑ i : Fin m, carrDuChamp G μ w (q i) (q i) x) +
      ∑ i : Fin m, (Real.exp (u₀ i x + (M *ᵥ (fun k ↦ q k x)) i) - g i * q i x))

theorem choleskyExpFunctional_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u₀ : Fin m → V → ℝ) (g : Fin m → ℝ)
    (q : Fin m → V → ℝ) :
    choleskyExpFunctional G μ w M u₀ g q =
      graphIntegral μ (fun x ↦
        (1 / 2 : ℝ) * (∑ i : Fin m, carrDuChamp G μ w (q i) (q i) x) +
          ∑ i : Fin m, (Real.exp (u₀ i x + (M *ᵥ (fun k ↦ q k x)) i) - g i * q i x)) := by rfl

private lemma choleskyExpFunctional_ge [Nonempty V] (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (w : V → V → ℝ)
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : IsUnit M.det)
    (u₀ : Fin m → V → ℝ) (g : Fin m → ℝ) (q : Fin m → V → ℝ) :
    (1 / 2 : ℝ) * (∑ i : Fin m, graphIntegral μ (carrDuChamp G μ w
        (zeroMeanPart μ (q i)) (zeroMeanPart μ (q i)))) +
      (∑ i : Fin m, (graphVolume μ * Real.exp (meanValue μ (u₀ i)) *
          Real.exp ((M *ᵥ (fun k ↦ meanValue μ (q k))) i) -
        (∑ j : Fin m, graphVolume μ * ((M.transpose)⁻¹ i j * g j)) *
          (M *ᵥ (fun k ↦ meanValue μ (q k))) i)) ≤
      choleskyExpFunctional G μ w M u₀ g q := by
  let qbar : Fin m → ℝ := fun k ↦ meanValue μ (q k)
  let qhat : Fin m → V → ℝ := fun k ↦ zeroMeanPart μ (q k)
  let vbar : Fin m → ℝ := M *ᵥ qbar
  rw [choleskyExpFunctional_def, graphIntegral_add, graphIntegral_const_mul, graphIntegral_sum,
    graphIntegral_sum]
  have hdir : (∑ i : Fin m, graphIntegral μ (carrDuChamp G μ w (qhat i) (qhat i))) =
      ∑ i : Fin m, graphIntegral μ (carrDuChamp G μ w (q i) (q i)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [qhat]; rw [carrDuChamp_zeroMeanPart]
  have hlin : (∑ i : Fin m, graphIntegral μ (fun x ↦ g i * q i x)) =
      ∑ i : Fin m, (∑ j : Fin m, graphVolume μ * ((M.transpose)⁻¹ i j * g j)) * vbar i := by
    have hqbar : M⁻¹ *ᵥ vbar = qbar := by
      simp only [vbar, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
    calc
      (∑ j : Fin m, graphIntegral μ (fun x ↦ g j * q j x)) =
          ∑ j : Fin m, g j * (graphVolume μ * ∑ i : Fin m, M⁻¹ j i * vbar i) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [graphIntegral_const_mul]
          have hmv : graphIntegral μ (q j) = graphVolume μ * qbar j := by
            simp only [qbar, meanValue_def]
            exact (mul_div_cancel₀ _ (graphVolume_ne_zero hμ)).symm
          rw [hmv, ← hqbar]; rfl
      _ = ∑ j : Fin m, ∑ i : Fin m, graphVolume μ * (M⁻¹ j i * g j) * vbar i :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin m, (∑ j : Fin m, graphVolume μ * ((M.transpose)⁻¹ i j * g j)) * vbar i := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Matrix.transpose_nonsing_inv]; rfl
  have hexp_sum : (∑ i : Fin m,
        graphVolume μ * Real.exp (meanValue μ (u₀ i)) * Real.exp (vbar i)) ≤
      ∑ i : Fin m, graphIntegral μ (fun x ↦ Real.exp (u₀ i x + (M *ᵥ (fun k ↦ q k x)) i)) :=
    Finset.sum_le_sum fun i _ ↦ by
      have hj := jensen_exp_graphIntegral hμ (fun x ↦ u₀ i x + (M *ᵥ (fun k ↦ q k x)) i)
      have hdecomp : (fun x ↦ (M *ᵥ (fun k ↦ q k x)) i) =
          fun x ↦ vbar i + ∑ k : Fin m, M i k * qhat k x := funext fun x ↦ by
        simp only [vbar, qbar, qhat, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_add, ← eq_meanValue_add_zeroMeanPart]
      have hhat_zero : graphIntegral μ (fun x ↦ ∑ k : Fin m, M i k * qhat k x) = 0 := by
        rw [graphIntegral_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
          rw [graphIntegral_const_mul, graphIntegral_zeroMeanPart hμ, mul_zero]
      have hmean : graphIntegral μ (fun x ↦ u₀ i x + (M *ᵥ (fun k ↦ q k x)) i) / graphVolume μ =
          meanValue μ (u₀ i) + vbar i := by
        rw [graphIntegral_add, hdecomp, graphIntegral_add, graphIntegral_const, hhat_zero, add_zero,
          add_div, ← meanValue_def, mul_div_cancel_right₀ _ (graphVolume_ne_zero hμ)]
      rwa [hmean, Real.exp_add, ← mul_assoc] at hj
  have hsplit : (∑ i : Fin m,
      graphIntegral μ (fun x ↦ Real.exp (u₀ i x + (M *ᵥ (fun k ↦ q k x)) i) - g i * q i x)) =
      (∑ i : Fin m, graphIntegral μ (fun x ↦ Real.exp (u₀ i x + (M *ᵥ (fun k ↦ q k x)) i))) -
      (∑ i : Fin m, graphIntegral μ (fun x ↦ g i * q i x)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ graphIntegral_sub μ _ _
  rw [hsplit, ← hdir, hlin]
  change (1 / 2 : ℝ) * (∑ i : Fin m, graphIntegral μ (carrDuChamp G μ w (qhat i) (qhat i))) +
      ∑ i : Fin m, (graphVolume μ * Real.exp (meanValue μ (u₀ i)) * Real.exp (vbar i) -
        (∑ j : Fin m, graphVolume μ * ((M.transpose)⁻¹ i j * g j)) * vbar i) ≤ _
  rw [Finset.sum_sub_distrib]; linarith

private lemma continuous_choleskyExpFunctional (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u₀ : Fin m → V → ℝ) (g : Fin m → ℝ) :
    Continuous (choleskyExpFunctional G μ w M u₀ g) := by
  classical
  have hfn : choleskyExpFunctional G μ w M u₀ g = fun q ↦
      ∑ x : V, μ x * ((1 / 2 : ℝ) * (∑ i : Fin m, (2 * μ x)⁻¹ *
        ∑ y ∈ Finset.univ.filter (G.Adj x), w x y * (q i y - q i x) * (q i y - q i x)) +
        ∑ i : Fin m, (Real.exp (u₀ i x + ∑ k : Fin m, M i k * q k x) - g i * q i x)) :=
    funext fun _ ↦ by
      simp only [choleskyExpFunctional_def, graphIntegral_def, carrDuChamp_def, Matrix.mulVec,
        dotProduct]
  rw [hfn]
  have hcoord : ∀ (k : Fin m) (y : V), Continuous (fun q : Fin m → V → ℝ ↦ q k y) :=
    fun k y ↦ (continuous_apply y).comp (continuous_apply k)
  refine continuous_sum_finset _ fun x _ ↦ continuous_const.mul ?_
  refine (continuous_const.mul (continuous_sum_finset _ fun i _ ↦ ?_)).add
    (continuous_sum_finset _ fun i _ ↦ ?_)
  · refine continuous_const.mul (continuous_sum_finset _ fun y _ ↦ ?_)
    exact (continuous_const.mul ((hcoord i y).sub (hcoord i x))).mul ((hcoord i y).sub (hcoord i x))
  · exact (Real.continuous_exp.comp (continuous_const.add
      (continuous_sum_finset _ fun k _ ↦ continuous_const.mul (hcoord k x)))).sub
      (continuous_const.mul (hcoord i x))

/-- Coercive variational existence for multi-component Cholesky exponential functionals: if $M$ is
invertible and $K_i = \sum_j |V| ((M^T)^{-1})_{ij} g_j > 0$ for every component $i$, then
`choleskyExpFunctional G μ w M u₀ g` attains a global minimum on `(Fin m → V → ℝ)`. -/
theorem exists_minimizer_choleskyExpFunctional {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : IsUnit M.det)
    (u₀ : Fin m → V → ℝ) (g : Fin m → ℝ)
    (hK : ∀ i : Fin m, 0 < ∑ j : Fin m, graphVolume μ * ((M.transpose)⁻¹ i j * g j)) :
    ∃ q_min : Fin m → V → ℝ, ∀ q : Fin m → V → ℝ,
      choleskyExpFunctional G μ w M u₀ g q_min ≤ choleskyExpFunctional G μ w M u₀ g q := by
  have hV : Nonempty V := hG.nonempty
  let E := choleskyExpFunctional G μ w M u₀ g
  let K : Fin m → ℝ := fun i ↦ ∑ j : Fin m, graphVolume μ * ((M.transpose)⁻¹ i j * g j)
  let c : Fin m → ℝ := fun i ↦ graphVolume μ * Real.exp (meanValue μ (u₀ i))
  have hc : ∀ i : Fin m, 0 < c i := fun i ↦ mul_pos (graphVolume_pos hμ) (Real.exp_pos _)
  let L : Fin m → ℝ := fun i ↦ K i * (1 + Real.log (c i / K i))
  let L_tot : ℝ := ∑ i : Fin m, L i
  let M₀ : ℝ := E 0
  choose B₁ hB₁_pos hB₁_bound using fun i : Fin m ↦
    exists_abs_le_of_mul_exp_sub_mul_le (hc i) (hK i) (M₀ - L_tot + L i)
  obtain ⟨C_P, hCP_pos, hCP⟩ := poincare_inequality hG hμ hw_symm hw_pos
  let B_v : ℝ := ∑ i : Fin m, B₁ i
  let B_mean : ℝ := ∑ k : Fin m, ∑ i : Fin m, |M⁻¹ k i| * B_v
  let B_L2 : ℝ := C_P * (2 * max 0 (M₀ - L_tot))
  let B_osc : ℝ := ∑ y : V, Real.sqrt (B_L2 / μ y)
  let R : ℝ := B_mean + B_osc
  have hBv_nn : 0 ≤ B_v := Finset.sum_nonneg fun i _ ↦ (hB₁_pos i).le
  have hR_nn : 0 ≤ R := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hBv_nn)
    (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  let sublvl : Set (Fin m → V → ℝ) := {q | E q ≤ M₀}
  have hcont_E : Continuous E := continuous_choleskyExpFunctional G μ w M u₀ g
  have hsub_ball : sublvl ⊆ Metric.closedBall 0 R := fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hR_nn).mpr fun k ↦ ?_
    refine (pi_norm_le_iff_of_nonneg hR_nn).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs]
    let qbar : Fin m → ℝ := fun j ↦ meanValue μ (q j)
    let qhat : Fin m → V → ℝ := fun j ↦ zeroMeanPart μ (q j)
    let vbar : Fin m → ℝ := M *ᵥ qbar
    have hlow := choleskyExpFunctional_ge G hμ w M hM u₀ g q
    change (1 / 2 : ℝ) * (∑ i : Fin m, graphIntegral μ (carrDuChamp G μ w (qhat i) (qhat i))) +
      (∑ i : Fin m, (c i * Real.exp (vbar i) - K i * vbar i)) ≤ E q at hlow
    have hdir_nn : ∀ i : Fin m, 0 ≤ graphIntegral μ (carrDuChamp G μ w (qhat i) (qhat i)) :=
      fun i ↦ graphIntegral_nonneg (fun y ↦ (hμ y).le) fun y ↦
        carrDuChamp_self_nonneg G (qhat i) (hμ y) fun z hz ↦ (hw_pos y z hz).le
    have hdir_sum_nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hdir_nn i)
    have hterm_ge_L : ∀ i : Fin m, L i ≤ c i * Real.exp (vbar i) - K i * vbar i :=
      fun i ↦ le_mul_exp_sub_mul (hc i) (hK i) (vbar i)
    have hvbar_le : ∀ i : Fin m, |vbar i| ≤ B_v := fun i ↦ by
      have hs1 := Finset.sum_erase_add Finset.univ L (Finset.mem_univ i)
      have hs2 := Finset.sum_erase_add Finset.univ
        (fun j ↦ c j * Real.exp (vbar j) - K j * vbar j) (Finset.mem_univ i)
      have herase := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hterm_ge_L j
      have hEq_le : E q ≤ M₀ := hq
      exact (hB₁_bound i (vbar i) (by linarith)).trans
        (Finset.single_le_sum (fun j _ ↦ (hB₁_pos j).le) (Finset.mem_univ i))
    have hqbar_eq : qbar = M⁻¹ *ᵥ vbar := by
      simp only [vbar, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
    have hqbar_le : |qbar k| ≤ B_mean := by
      rw [hqbar_eq]
      calc
        |(M⁻¹ *ᵥ vbar) k| = |∑ i : Fin m, M⁻¹ k i * vbar i| := rfl
        _ ≤ ∑ i : Fin m, |M⁻¹ k i * vbar i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin m, |M⁻¹ k i| * |vbar i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ ∑ i : Fin m, |M⁻¹ k i| * B_v :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvbar_le i) (abs_nonneg _)
        _ ≤ B_mean := Finset.single_le_sum
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hBv_nn)
          (Finset.mem_univ k)
    have hdir_k_le : graphIntegral μ (fun y ↦ (gradLength G μ w (qhat k) y) ^ 2) ≤
        2 * max 0 (M₀ - L_tot) := by
      have hgrad_eq : graphIntegral μ (fun y ↦ (gradLength G μ w (qhat k) y) ^ 2) =
          graphIntegral μ (carrDuChamp G μ w (qhat k) (qhat k)) :=
        Finset.sum_congr rfl fun y _ ↦ by
          dsimp only; rw [sq_gradLength G (qhat k) (hμ y) fun z hz ↦ (hw_pos y z hz).le]
      rw [hgrad_eq]
      have hsingle := Finset.single_le_sum (fun i _ ↦ hdir_nn i) (Finset.mem_univ k)
      have hsum_ge_Ltot : L_tot ≤ ∑ i : Fin m, (c i * Real.exp (vbar i) - K i * vbar i) :=
        Finset.sum_le_sum fun i _ ↦ hterm_ge_L i
      have hEq_le : E q ≤ M₀ := hq
      linarith [le_max_right 0 (M₀ - L_tot)]
    have hL2_k : graphIntegral μ (fun y ↦ (qhat k y) ^ 2) ≤ B_L2 :=
      (hCP (qhat k) (graphIntegral_zeroMeanPart hμ (q k))).trans
        (mul_le_mul_of_nonneg_left hdir_k_le hCP_pos.le)
    have hqhat_le : |qhat k x| ≤ B_osc := by
      have hterm : μ x * (qhat k x) ^ 2 ≤ graphIntegral μ (fun y ↦ (qhat k y) ^ 2) :=
        Finset.single_le_sum (fun y _ ↦ mul_nonneg (hμ y).le (sq_nonneg _)) (Finset.mem_univ x)
      have habs : |qhat k x| ≤ Real.sqrt (B_L2 / μ x) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt ((le_div_iff₀' (hμ x)).mpr (hterm.trans hL2_k))
      exact habs.trans (Finset.single_le_sum (f := fun y ↦ Real.sqrt (B_L2 / μ y))
        (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ x))
    rw [eq_meanValue_add_zeroMeanPart μ (q k) x]
    exact (abs_add_le _ _).trans (add_le_add hqbar_le hqhat_le)
  have hcomp : IsCompact sublvl :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont_E continuous_const)
      (Metric.isBounded_closedBall.subset hsub_ball)
  obtain ⟨q_min, hq_min_mem, hq_min_le⟩ :=
    hcomp.exists_isMinOn ⟨0, show E 0 ≤ M₀ from le_rfl⟩ hcont_E.continuousOn
  refine ⟨q_min, fun q ↦ ?_⟩
  by_cases hq : E q ≤ M₀
  · exact hq_min_le hq
  · push Not at hq; have h0 : E q_min ≤ M₀ := hq_min_mem; linarith

private lemma hasDerivAt_carrDuChamp_line (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u ψ : V → ℝ) (x : V) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * carrDuChamp G μ w (fun y ↦ u y + t * ψ y)
        (fun y ↦ u y + t * ψ y) x) (carrDuChamp G μ w u ψ x) 0 := by
  have hexpand : (fun t : ℝ ↦ (1 / 2 : ℝ) * carrDuChamp G μ w (fun y ↦ u y + t * ψ y)
      (fun y ↦ u y + t * ψ y) x) = fun t : ℝ ↦ ((1 / 2 : ℝ) * carrDuChamp G μ w u u x +
        t * carrDuChamp G μ w u ψ x) + (t * t) * ((1 / 2 : ℝ) * carrDuChamp G μ w ψ ψ x) :=
    funext fun t ↦ by
      change (1 / 2 : ℝ) * carrDuChamp G μ w (fun y ↦ u y + (t • ψ) y)
        (fun y ↦ u y + (t • ψ) y) x = _
      rw [carrDuChamp_add_left, carrDuChamp_add_right, carrDuChamp_add_right,
        carrDuChamp_smul_left, carrDuChamp_smul_right, carrDuChamp_smul_left,
        carrDuChamp_smul_right, carrDuChamp_comm G μ w ψ u]; ring
  rw [hexpand]
  have hd1 := hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) * carrDuChamp G μ w u u x)
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * carrDuChamp G μ w u ψ x) (carrDuChamp G μ w u ψ x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (carrDuChamp G μ w u ψ x)
  have hd3 : HasDerivAt (fun t : ℝ ↦ (t * t) * ((1 / 2 : ℝ) * carrDuChamp G μ w ψ ψ x)) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const
      ((1 / 2 : ℝ) * carrDuChamp G μ w ψ ψ x)
  simpa using (hd1.fun_add hd2).fun_add hd3

/-- Euler-Lagrange characterization at any local minimizer of `choleskyExpFunctional`:
$\Delta q_j(x) = (M^T e^{u_0 + M q})_j(x) - g_j$ for all $j$ and $x \in V$. -/
theorem graphLaplacian_eq_of_isLocalMin_choleskyExpFunctional (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u₀ : Fin m → V → ℝ) (g : Fin m → ℝ)
    {q_min : Fin m → V → ℝ}
    (hmin : IsLocalMin (choleskyExpFunctional G μ w M u₀ g) q_min) (j : Fin m) (x : V) :
    graphLaplacian G μ w (q_min j) x =
      (M.transpose *ᵥ (fun i ↦ Real.exp (u₀ i x + (M *ᵥ (fun k ↦ q_min k x)) i))) j - g j := by
  let a : Fin m → V → ℝ := fun i y ↦ u₀ i y + (M *ᵥ (fun k ↦ q_min k y)) i
  let rhs : V → ℝ := fun y ↦ (M.transpose *ᵥ (fun i ↦ Real.exp (a i y))) j - g j
  suffices hzero : ∀ y, -graphLaplacian G μ w (q_min j) y + rhs y = 0 by linarith [hzero x]
  refine (graphIntegral_eq_zero_iff_forall_eq_zero hμ).mp fun ψ ↦ ?_
  let z : Fin m → V → ℝ := fun k y ↦ if k = j then ψ y else 0
  let γ : ℝ → Fin m → V → ℝ := fun t k y ↦ q_min k y + t * z k y
  have hγ0 : γ 0 = q_min := by ext k y; simp [γ]
  have hγ_cont : Continuous γ :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦
      continuous_const.add (continuous_id.mul continuous_const)
  have hloc : IsLocalMin (fun t : ℝ ↦ choleskyExpFunctional G μ w M u₀ g (γ t)) 0 :=
    (hγ0 ▸ hmin : IsLocalMin (choleskyExpFunctional G μ w M u₀ g) (γ 0)).comp_continuous
      hγ_cont.continuousAt
  have hderiv_pt : ∀ y : V, HasDerivAt
      (fun t : ℝ ↦ μ y * ((1 / 2 : ℝ) * (∑ i : Fin m, carrDuChamp G μ w (γ t i) (γ t i) y) +
        ∑ i : Fin m, (Real.exp (u₀ i y + (M *ᵥ (fun k ↦ γ t k y)) i) - g i * γ t i y)))
      (μ y * (carrDuChamp G μ w (q_min j) ψ y + rhs y * ψ y)) 0 := fun y ↦ by
    have hd_dir : HasDerivAt
        (fun t : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin m, carrDuChamp G μ w (γ t i) (γ t i) y)
        (carrDuChamp G μ w (q_min j) ψ y) 0 := by
      rw [show (fun t : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin m, carrDuChamp G μ w (γ t i) (γ t i) y) =
        fun t : ℝ ↦ ∑ i ∈ Finset.univ, (1 / 2 : ℝ) * carrDuChamp G μ w
          (fun y' ↦ q_min i y' + t * z i y') (fun y' ↦ q_min i y' + t * z i y') y from
        funext fun _ ↦ Finset.mul_sum _ _ _]
      have hsum := HasDerivAt.fun_sum fun (i : Fin m) (_ : i ∈ Finset.univ) ↦
        hasDerivAt_carrDuChamp_line G μ w (q_min i) (z i) y
      have hval : (∑ i : Fin m, carrDuChamp G μ w (q_min i) (z i) y) =
          carrDuChamp G μ w (q_min j) ψ y := by
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by
          rw [show z i = 0 from funext fun _ ↦ by simp [z, hij], carrDuChamp_zero_right])
          (fun hj ↦ (hj (Finset.mem_univ j)).elim), show z j = ψ from funext fun _ ↦ by simp [z]]
      rwa [hval] at hsum
    have hd_pot : HasDerivAt
        (fun t : ℝ ↦ ∑ i : Fin m,
          (Real.exp (u₀ i y + (M *ᵥ (fun k ↦ γ t k y)) i) - g i * γ t i y))
        (rhs y * ψ y) 0 := by
      have hterm : ∀ i : Fin m, HasDerivAt
          (fun t : ℝ ↦ Real.exp (u₀ i y + (M *ᵥ (fun k ↦ γ t k y)) i) - g i * γ t i y)
          (Real.exp (a i y) * (M i j * ψ y) - g i * z i y) 0 := fun i ↦ by
        have hpt_eq : ∀ t : ℝ, u₀ i y + (M *ᵥ (fun k ↦ γ t k y)) i =
            a i y + t * (M i j * ψ y) := fun t ↦ by
          dsimp only [a, γ, z, Matrix.mulVec, dotProduct]
          have hmv : (∑ k : Fin m, M i k * (q_min k y + t * if k = j then ψ y else 0)) =
              (∑ k : Fin m, M i k * q_min k y) + t * (M i j * ψ y) := by
            simp only [mul_add, Finset.sum_add_distrib]; congr 1
            rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [hkj])
              (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
            simp [mul_left_comm]
          rw [hmv, add_assoc]
        rw [show (fun t : ℝ ↦ Real.exp (u₀ i y + (M *ᵥ (fun k ↦ γ t k y)) i) - g i * γ t i y) =
          fun t : ℝ ↦ Real.exp (a i y + t * (M i j * ψ y)) -
            (g i * q_min i y + t * (g i * z i y)) from
          funext fun t ↦ by rw [hpt_eq t]; dsimp only [γ]; ring]
        have hd_in : HasDerivAt (fun t : ℝ ↦ a i y + t * (M i j * ψ y)) (M i j * ψ y) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (a i y)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (M i j * ψ y))
        have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (a i y + t * (M i j * ψ y)))
            (Real.exp (a i y) * (M i j * ψ y)) 0 := by simpa using hd_in.exp
        have hd_g : HasDerivAt (fun t : ℝ ↦ g i * q_min i y + t * (g i * z i y))
            (g i * z i y) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (g i * q_min i y)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (g i * z i y))
        exact hd_exp.fun_sub hd_g
      have hsum := HasDerivAt.fun_sum fun (i : Fin m) (_ : i ∈ Finset.univ) ↦ hterm i
      have hval : (∑ i : Fin m, (Real.exp (a i y) * (M i j * ψ y) - g i * z i y)) =
          rhs y * ψ y := by
        have hexp_sum : (∑ i : Fin m, Real.exp (a i y) * (M i j * ψ y)) =
            (M.transpose *ᵥ (fun i ↦ Real.exp (a i y))) j * ψ y := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [Finset.sum_sub_distrib, hexp_sum,
          Finset.sum_eq_single j (fun _ _ hij ↦ by simp [z, hij])
            (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
        simp [z, rhs, sub_mul]
      rwa [hval] at hsum
    exact (hd_dir.fun_add hd_pot).const_mul (μ y)
  have hderiv_total : HasDerivAt
      (fun t : ℝ ↦ choleskyExpFunctional G μ w M u₀ g (γ t))
      (graphIntegral μ (fun y ↦ carrDuChamp G μ w (q_min j) ψ y + rhs y * ψ y)) 0 := by
    simpa only [choleskyExpFunctional_def, graphIntegral_def] using
      HasDerivAt.fun_sum fun (y : V) (_ : y ∈ Finset.univ) ↦ hderiv_pt y
  have hd_zero := hderiv_total.deriv.symm.trans hloc.deriv_eq_zero
  rw [graphIntegral_add, ← neg_neg (graphIntegral μ (carrDuChamp G μ w (q_min j) ψ)),
    ← graphIntegral_graphLaplacian_mul_eq_neg_carrDuChamp G hμ hw_symm (q_min j) ψ,
    ← graphIntegral_neg, ← graphIntegral_add] at hd_zero
  have hfn_end : (fun y ↦ -(graphLaplacian G μ w (q_min j) y * ψ y) + rhs y * ψ y) =
      fun y ↦ (-graphLaplacian G μ w (q_min j) y + rhs y) * ψ y := funext fun _ ↦ by ring
  rwa [hfn_end] at hd_zero

/-- Euler-Lagrange characterization at any global minimizer of `choleskyExpFunctional`. -/
theorem graphLaplacian_eq_of_forall_le_choleskyExpFunctional (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u₀ : Fin m → V → ℝ) (g : Fin m → ℝ)
    {q_min : Fin m → V → ℝ}
    (hmin : ∀ q, choleskyExpFunctional G μ w M u₀ g q_min ≤ choleskyExpFunctional G μ w M u₀ g q)
    (j : Fin m) (x : V) :
    graphLaplacian G μ w (q_min j) x =
      (M.transpose *ᵥ (fun i ↦ Real.exp (u₀ i x + (M *ᵥ (fun k ↦ q_min k x)) i))) j - g j :=
  graphLaplacian_eq_of_isLocalMin_choleskyExpFunctional G hμ hw_symm M u₀ g
    (Filter.Eventually.of_forall hmin) j x

/-- Uniqueness of solutions to the Euler-Lagrange system of `choleskyExpFunctional` when $M$ is
invertible, proved via discrete Green integration by parts and strict monotonicity of $\exp$. -/
theorem eq_of_graphLaplacian_eq_choleskyExp (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : IsUnit M.det)
    (u₀ : Fin m → V → ℝ) (g : Fin m → ℝ) {q₁ q₂ : Fin m → V → ℝ}
    (hq₁ : ∀ j x, graphLaplacian G μ w (q₁ j) x =
      (M.transpose *ᵥ (fun i ↦ Real.exp (u₀ i x + (M *ᵥ (fun k ↦ q₁ k x)) i))) j - g j)
    (hq₂ : ∀ j x, graphLaplacian G μ w (q₂ j) x =
      (M.transpose *ᵥ (fun i ↦ Real.exp (u₀ i x + (M *ᵥ (fun k ↦ q₂ k x)) i))) j - g j) :
    q₁ = q₂ := by
  let w₁ : Fin m → V → ℝ := fun i x ↦ u₀ i x + (M *ᵥ (fun k ↦ q₁ k x)) i
  let w₂ : Fin m → V → ℝ := fun i x ↦ u₀ i x + (M *ᵥ (fun k ↦ q₂ k x)) i
  have hlhs_le : ∑ j : Fin m, graphIntegral μ (fun x ↦
      (q₁ j x - q₂ j x) * graphLaplacian G μ w (fun y ↦ q₁ j y - q₂ j y) x) ≤ 0 :=
    Finset.sum_nonpos fun _ _ ↦ by
      rw [graphIntegral_mul_graphLaplacian_eq_neg_carrDuChamp G hμ hw_symm]
      exact neg_nonpos.mpr (graphIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦
        carrDuChamp_self_nonneg G _ (hμ x) fun y hy ↦ (hw_pos x y hy).le)
  have heq_rhs : (∑ j : Fin m, graphIntegral μ (fun x ↦
      (q₁ j x - q₂ j x) * graphLaplacian G μ w (fun y ↦ q₁ j y - q₂ j y) x)) =
      ∑ x : V, μ x * ∑ i : Fin m, (w₁ i x - w₂ i x) * (Real.exp (w₁ i x) - Real.exp (w₂ i x)) := by
    simp only [graphIntegral_def]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    have hstep : (∑ j : Fin m,
        (q₁ j x - q₂ j x) * graphLaplacian G μ w (fun y ↦ q₁ j y - q₂ j y) x) =
        ∑ j : Fin m, (q₁ j x - q₂ j x) *
          ∑ i : Fin m, M i j * (Real.exp (w₁ i x) - Real.exp (w₂ i x)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [graphLaplacian_sub, hq₁ j x, hq₂ j x]; congr 1
        dsimp only [w₁, w₂, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hstep]
    let d : Fin m → ℝ := fun i ↦ Real.exp (w₁ i x) - Real.exp (w₂ i x)
    calc
      (∑ j : Fin m, (q₁ j x - q₂ j x) * ∑ i : Fin m, M i j * d i) =
          ∑ j : Fin m, ∑ i : Fin m, (M i j * (q₁ j x - q₂ j x)) * d i :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin m, (∑ j : Fin m, M i j * (q₁ j x - q₂ j x)) * d i := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin m, (w₁ i x - w₂ i x) * d i :=
        Finset.sum_congr rfl fun _ _ ↦ by
          congr 1; dsimp only [w₁, w₂, Matrix.mulVec, dotProduct]
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm_nn : ∀ (i : Fin m) (x : V),
      0 ≤ (w₁ i x - w₂ i x) * (Real.exp (w₁ i x) - Real.exp (w₂ i x)) := fun i x ↦ by
    rcases le_total (w₂ i x) (w₁ i x) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr hle))
  have hrhs_zero : (∑ x : V, μ x *
      ∑ i : Fin m, (w₁ i x - w₂ i x) * (Real.exp (w₁ i x) - Real.exp (w₂ i x))) = 0 :=
    le_antisymm (by linarith [hlhs_le, heq_rhs])
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x).le (Finset.sum_nonneg fun i _ ↦ hterm_nn i x))
  have hw_eq : ∀ (x : V) (i : Fin m), (M *ᵥ (fun k ↦ q₁ k x)) i = (M *ᵥ (fun k ↦ q₂ k x)) i :=
    fun x i ↦ by
      have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
        mul_nonneg (hμ y).le (Finset.sum_nonneg fun i' _ ↦ hterm_nn i' y)).mp
          hrhs_zero x (Finset.mem_univ x)
      have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hterm_nn i' x).mp
        ((mul_eq_zero.mp hx_zero).resolve_left (hμ x).ne') i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi_zero with hdiff | hexp_diff
      · dsimp only [w₁, w₂] at hdiff; linarith
      · have hw12 := Real.exp_injective (sub_eq_zero.mp hexp_diff)
        dsimp only [w₁, w₂] at hw12; linarith
  ext k x
  have hinv := congrArg (fun v ↦ (M⁻¹ *ᵥ v) k) (funext fun i ↦ hw_eq x i)
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec] using hinv

end PoissonAndVariational

end Papers.arxiv_2202_09546
