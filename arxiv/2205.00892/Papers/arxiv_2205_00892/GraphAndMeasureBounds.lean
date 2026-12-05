module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, Saurabh
   Verma, "Vector-valued fractal functions: Fractal dimension and Fractional calculus",
   arXiv:2205.00892, https://arxiv.org/abs/2205.00892. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00892.Setup
public import PaperLib.MeasureTheory.Geometric.GraphDimension.Basic
public import PaperLib.Dynamics.IteratedFunctionSystem.DimensionBounds.InhomogeneousUpper
public import PaperLib.Dynamics.IteratedFunctionSystem.DimensionBounds.Coincidence
public import PaperLib.Dynamics.IteratedFunctionSystem.DimensionBounds.RandomMeasures
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Component Graph Dimensions, IFS Graph Bounds, and Invariant Measure Dimensions

Formalizes the first half of Section 3 (`main.tex`, lines 286–604) of Manuj Verma, Amit
Priyadarshi, and Saurabh Verma, *"Vector-valued fractal functions: Fractal dimension and
Fractional calculus"* (`arXiv:2205.00892`):

1. **Component and coordinate-sum graph dimensions**: coordinate projection lower bounds and
   complementary-Lipschitz equalities for Hausdorff, packing, upper box-counting, and lower
   box-counting dimensions of `Set.graphOn f (Icc a b)` (`f : ℝ → EuclideanSpace ℝ (Fin M)`) and
   its coordinate sum `fun t ↦ ∑ j, f t j`.
2. **Two-sided Hausdorff dimension bounds for vector-valued FIFs**: Moran lower and upper bounds
   $r \le \dim_{\mathrm{H}}(G(h)) \le R$ via open-set separation of $O_* = (x_0, x_N) \times
   \mathbb{R}^M$ and strongly separated sub-IFSs $\{W_{u\sigma}\}_{u \in T^n}$, together with the
   sheared-metric isometric identity $\dim_{\mathrm{H}}^{(d_*)}(G(h)) = 1$.
3. **Invariant Borel probability measures on `S.shearedSpace` and $G(h)$**: existence, uniqueness,
   full concentration on $G(h)$, topological support equality $\mathrm{supp}(\mu_*) = G(h)$ when
   $p_k > 0$ for all $k$, and boundary-weight counterexample when $p_0 = 1$ ($N \ge 2$).
4. **Hausdorff dimension bounds for invariant measures**: upper bound $\overline{\dim}_{\mathrm{H}}
   (\mu_*) \le R$, counterexamples refuting the lower bound $r \le \dim_{\mathrm{H}}(\mu_*)$ (both
   for $p_0 = 1$ and for strictly positive skewed weights), and the entropy-to-Lyapunov ratio bound
   $\overline{\dim}_{\mathrm{H}}(\mu_*) \le (\sum_k p_k \log p_k) / (\sum_k p_k \log C_k)$.

## Main declarations

- `Papers.«arxiv-2205.00892».lemma_new222_part1`, `Papers.«arxiv-2205.00892».lemma_new222_part2`
- `Papers.«arxiv-2205.00892».proposition_3_2`, `Papers.«arxiv-2205.00892».proposition_3_3`,
  `Papers.«arxiv-2205.00892».lemma_3_4`
- `Papers.«arxiv-2205.00892».dimH_bounds_of_open_disjoint_bilipschitz`,
  `Papers.«arxiv-2205.00892».FIFSetup.satisfiesMetricSOSC_domainW`,
  `Papers.«arxiv-2205.00892».theorem_3_6`,
  `Papers.«arxiv-2205.00892».theorem_3_6_sheared_dimH_eq_one`
- `Papers.«arxiv-2205.00892».FIFSetup.graphInvariantMeasure`,
  `Papers.«arxiv-2205.00892».theorem_3_9_sheared`, `Papers.«arxiv-2205.00892».theorem_3_9`,
  `Papers.«arxiv-2205.00892».theorem_3_9_support_counterexample`
- `Papers.«arxiv-2205.00892».theorem_3_10`,
  `Papers.«arxiv-2205.00892».theorem_3_10_lower_counterexample`,
  `Papers.«arxiv-2205.00892».theorem_dimM_general`, `Papers.«arxiv-2205.00892».theorem_dimM`,
  `Papers.«arxiv-2205.00892».theorem_dimM_sheared`,
  `Papers.«arxiv-2205.00892».theorem_3_10_lower_counterexample_pos_weights`

## Source correspondence

- `main.tex` (`arXiv:2205.00892`):
  - Lemma `\label{new222}` (lines 288–336): `lemma_new222_part1`, `lemma_new222_part2`
  - Proposition (lines 339–345): `proposition_3_2`
  - Proposition `\label{prop3.3}` (lines 347–354): `proposition_3_3`
  - Lemma (lines 355–388): `lemma_3_4`
  - Theorem `\label{th3.6}` and Remark (lines 466–493):
    `dimH_bounds_of_open_disjoint_bilipschitz`, `FIFSetup.satisfiesMetricSOSC_domainW`,
    `theorem_3_6`, `theorem_3_6_sheared_dimH_eq_one`
  - Theorem `\label{th3.9}` (lines 500–522): `FIFSetup.graphInvariantMeasure`,
    `theorem_3_9_sheared`, `theorem_3_9`, `theorem_3_9_support_counterexample`
  - Theorem (lines 528–536): `theorem_3_10`, `theorem_3_10_lower_counterexample`,
    `theorem_3_10_lower_counterexample_pos_weights`
  - Theorem `\label{dimM}` (lines 539–604): `theorem_dimM_general`, `theorem_dimM`,
    `theorem_dimM_sheared`

## Formalization notes

1. **Sheared metric $d_*$ vs. Euclidean Hausdorff dimension (lines 434, 466–477)**: $d_*$ is
   homeomorphic (topologically equivalent) to the Euclidean metric on $J \times \mathbb{R}^M$, but
   not bi-Lipschitz equivalent when $h$ is non-Lipschitz; under $d_*$, the graph of $h$ is
   isometric to $J = [x_0, x_N]$ so $\dim_{\mathrm{H}}^{(d_*)}(G(h)) = 1$
   (`theorem_3_6_sheared_dimH_eq_one`). In any metric where $W_k$ satisfies the stated two-sided
   bi-Lipschitz contraction bounds (in particular the Euclidean/product metric on $J \times
   \mathbb{R}^M$), the proof via $O_* = (x_0, x_N) \times \mathbb{R}^M$ and sub-IFSs
   $\{W_{u\sigma}\}$ establishes $r \le \dim_{\mathrm{H}}(G(h)) \le R$ (`theorem_3_6`).
2. **Topological support in `\label{th3.9}` (lines 500–522)**: Existence, uniqueness, and full
   concentration $\mu_*(G(h)^c) = 0$ hold for every probability vector $p$ when $N \ge 2$, whereas
   $\mathrm{supp}(\mu_*) = G(h)$ requires $p_k > 0$ for all $k$ (`theorem_3_9`; refuted for
   $p_0 = 1$ in `theorem_3_9_support_counterexample`).
3. **Lower bound in Theorem at line 528**: The upper bound $\overline{\dim}_{\mathrm{H}}(\mu_*)
   \le R$ holds (`theorem_3_10`), whereas $r \le \dim_{\mathrm{H}}(\mu_*)$ fails both at boundary
   weights $p_0 = 1$ (`theorem_3_10_lower_counterexample`) and at strictly positive skewed weights
   (`theorem_3_10_lower_counterexample_pos_weights`, via `theorem_dimM`).
-/

@[expose] public section

namespace Papers.arxiv_2205_00892

open Dynamics Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Component and Coordinate-Sum Graph Dimension Identities -/

section ComponentGraphDimensions

/-- For any vector-valued map $f : \mathbb{R} \to \mathbb{R}^M$ ($M \ge 1$) and interval $[a, b]$,
the Hausdorff dimension of the graph of $f$ on $[a, b]$ is at least the maximum Hausdorff dimension
of its coordinate graphs. -/
theorem lemma_new222_part1 {M : ℕ} [NeZero M] (f : ℝ → EuclideanSpace ℝ (Fin M)) (a b : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin M ↦ dimH (Set.graphOn (fun t ↦ f t i) (Icc a b))) ≤
      dimH (Set.graphOn f (Icc a b)) :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ dimH_graphOn_coord_le f (Icc a b) i

/-- If every coordinate $f_j$ ($j \ne i$) of $f : \mathbb{R} \to \mathbb{R}^M$ is Lipschitz on
$[a, b]$, then the Hausdorff dimension of the graph of $f$ on $[a, b]$ equals that of $f_i$. -/
theorem lemma_new222_part2 {M : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin M)) (a b : ℝ) (i : Fin M)
    (hL : ∀ j : Fin M, j ≠ i → ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ f t j) (Icc a b)) :
    dimH (Set.graphOn f (Icc a b)) = dimH (Set.graphOn (fun t ↦ f t i) (Icc a b)) := by
  classical
  let L : Fin M → ℝ≥0 := fun j ↦ if hj : j ≠ i then (hL j hj).choose else 0
  refine dimH_graphOn_eq_coord (L := L) fun j hj ↦ ?_
  simpa only [L, dite_eq_left hj] using (hL j hj).choose_spec

/-- Coordinate projection lower bounds for the packing, upper box-counting, and lower box-counting
dimensions of the graph of $f : \mathbb{R} \to \mathbb{R}^M$ ($M \ge 1$) on $[a, b]$. -/
theorem proposition_3_2 {M : ℕ} [NeZero M] (f : ℝ → EuclideanSpace ℝ (Fin M)) (a b : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin M ↦ Metric.packingDim (Set.graphOn (fun t ↦ f t i) (Icc a b))) ≤
      Metric.packingDim (Set.graphOn f (Icc a b)) ∧
    Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin M ↦ Metric.upperBoxDim (Set.graphOn (fun t ↦ f t i) (Icc a b))) ≤
      Metric.upperBoxDim (Set.graphOn f (Icc a b)) ∧
    Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin M ↦ Metric.lowerBoxDim (Set.graphOn (fun t ↦ f t i) (Icc a b))) ≤
      Metric.lowerBoxDim (Set.graphOn f (Icc a b)) :=
  ⟨Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ packingDim_graphOn_coord_le f (Icc a b) i,
   Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ upperBoxDim_graphOn_coord_le f (Icc a b) i,
   Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ lowerBoxDim_graphOn_coord_le f (Icc a b) i⟩

/-- If every coordinate $f_j$ ($j \ne i$) of $f : \mathbb{R} \to \mathbb{R}^M$ is Lipschitz on
$[a, b]$, then the packing, upper box-counting, and lower box-counting dimensions of the graph of
$f$ on $[a, b]$ coincide with those of $f_i$. -/
theorem proposition_3_3 {M : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin M)) (a b : ℝ) (i : Fin M)
    (hL : ∀ j : Fin M, j ≠ i → ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ f t j) (Icc a b)) :
    Metric.packingDim (Set.graphOn f (Icc a b)) =
      Metric.packingDim (Set.graphOn (fun t ↦ f t i) (Icc a b)) ∧
    Metric.upperBoxDim (Set.graphOn f (Icc a b)) =
      Metric.upperBoxDim (Set.graphOn (fun t ↦ f t i) (Icc a b)) ∧
    Metric.lowerBoxDim (Set.graphOn f (Icc a b)) =
      Metric.lowerBoxDim (Set.graphOn (fun t ↦ f t i) (Icc a b)) := by
  classical
  let L : Fin M → ℝ≥0 := fun j ↦ if hj : j ≠ i then (hL j hj).choose else 0
  have hL' : ∀ j : Fin M, j ≠ i → LipschitzOnWith (L j) (fun t ↦ f t j) (Icc a b) := fun j hj ↦ by
    simpa only [L, dite_eq_left hj] using (hL j hj).choose_spec
  exact ⟨packingDim_graphOn_eq_coord hL', upperBoxDim_graphOn_eq_coord hL',
    lowerBoxDim_graphOn_eq_coord hL'⟩

/-- If every coordinate $f_j$ ($j \ne i$) of $f : \mathbb{R} \to \mathbb{R}^M$ is Lipschitz on
$[a, b]$, then the Hausdorff, upper box-counting, lower box-counting, and packing dimensions of the
graphs of $f$, $\sum_{j=1}^M f_j$, and $f_i$ on $[a, b]$ all coincide. -/
theorem lemma_3_4 {M : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin M)) (a b : ℝ) (i : Fin M)
    (hL : ∀ j : Fin M, j ≠ i → ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ f t j) (Icc a b)) :
    (dimH (Set.graphOn f (Icc a b)) =
        dimH (Set.graphOn (fun t ↦ ∑ j : Fin M, f t j) (Icc a b)) ∧
      dimH (Set.graphOn (fun t ↦ ∑ j : Fin M, f t j) (Icc a b)) =
        dimH (Set.graphOn (fun t ↦ f t i) (Icc a b))) ∧
    (Metric.upperBoxDim (Set.graphOn f (Icc a b)) =
        Metric.upperBoxDim (Set.graphOn (fun t ↦ ∑ j : Fin M, f t j) (Icc a b)) ∧
      Metric.upperBoxDim (Set.graphOn (fun t ↦ ∑ j : Fin M, f t j) (Icc a b)) =
        Metric.upperBoxDim (Set.graphOn (fun t ↦ f t i) (Icc a b))) ∧
    (Metric.lowerBoxDim (Set.graphOn f (Icc a b)) =
        Metric.lowerBoxDim (Set.graphOn (fun t ↦ ∑ j : Fin M, f t j) (Icc a b)) ∧
      Metric.lowerBoxDim (Set.graphOn (fun t ↦ ∑ j : Fin M, f t j) (Icc a b)) =
        Metric.lowerBoxDim (Set.graphOn (fun t ↦ f t i) (Icc a b))) ∧
    (Metric.packingDim (Set.graphOn f (Icc a b)) =
        Metric.packingDim (Set.graphOn (fun t ↦ ∑ j : Fin M, f t j) (Icc a b)) ∧
      Metric.packingDim (Set.graphOn (fun t ↦ ∑ j : Fin M, f t j) (Icc a b)) =
        Metric.packingDim (Set.graphOn (fun t ↦ f t i) (Icc a b))) := by
  classical
  let L : Fin M → ℝ≥0 := fun j ↦ if hj : j ≠ i then (hL j hj).choose else 0
  have hL' : ∀ j : Fin M, j ≠ i → LipschitzOnWith (L j) (fun t ↦ f t j) (Icc a b) := fun j hj ↦ by
    simpa only [L, dite_eq_left hj] using (hL j hj).choose_spec
  have hH_sum := dimH_graphOn_sum_eq_coord (s := Icc a b) hL'
  have hU_sum := upperBoxDim_graphOn_sum_eq_coord (s := Icc a b) hL'
  have hLo_sum := lowerBoxDim_graphOn_sum_eq_coord (s := Icc a b) hL'
  have hP_sum := packingDim_graphOn_sum_eq_coord (s := Icc a b) hL'
  exact ⟨⟨(dimH_graphOn_eq_coord hL').trans hH_sum.symm, hH_sum⟩,
    ⟨(upperBoxDim_graphOn_eq_coord hL').trans hU_sum.symm, hU_sum⟩,
    ⟨(lowerBoxDim_graphOn_eq_coord hL').trans hLo_sum.symm, hLo_sum⟩,
    ⟨(packingDim_graphOn_eq_coord hL').trans hP_sum.symm, hP_sum⟩⟩

end ComponentGraphDimensions

/-! ### Two-Sided Hausdorff Dimension Bounds via Open-Set Separation and Sub-IFSs -/

section GraphHausdorffBounds

private lemma antilipschitz_wordMap {ι X : Type*} [PseudoMetricSpace X] {c : ι → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) {w : ι → X → X}
    (hanti : ∀ i (x y : X), c i * dist x y ≤ dist (w i x) (w i y)) (v : Word ι) (x y : X) :
    wordProd c v * dist x y ≤ dist (wordMap w v x) (wordMap w v y) := by
  induction v with
  | nil => simp [wordProd_nil, wordMap_nil]
  | cons i t ih =>
    rw [wordProd_cons, wordMap_cons, Function.comp_apply, Function.comp_apply, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (hc0 i)).trans (hanti i _ _)

private lemma wordProd_pos_of_pos {ι : Type*} {c : ι → ℝ} (hc0 : ∀ i, 0 < c i) (v : Word ι) :
    0 < wordProd c v := by
  induction v with
  | nil => simp [wordProd_nil]
  | cons i t ih => rw [wordProd_cons]; exact mul_pos (hc0 i) ih

private lemma wordProd_le_one_of_le_one {ι : Type*} {c : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i ≤ 1) (v : Word ι) : wordProd c v ≤ 1 := by
  induction v with
  | nil => simp [wordProd_nil]
  | cons i t ih =>
    rw [wordProd_cons]
    exact (mul_le_mul (hc1 i) ih (wordProd_nonneg hc0 t) zero_le_one).trans_eq (one_mul 1)

private lemma wordProd_mono {ι : Type*} {c C : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hcC : ∀ i, c i ≤ C i) (v : Word ι) : wordProd c v ≤ wordProd C v := by
  have hC0 : ∀ i, 0 ≤ C i := fun i ↦ (hc0 i).trans (hcC i)
  induction v with
  | nil => simp [wordProd_nil]
  | cons i t ih =>
    rw [wordProd_cons, wordProd_cons]
    exact mul_le_mul (hcC i) ih (wordProd_nonneg hc0 t) (hC0 i)

private lemma wordMap_image_subset_of_invariant {ι X : Type*} {w : ι → X → X} {K : Set X}
    (hK_eq : (⋃ i : ι, w i '' K) = K) (v : Word ι) : wordMap w v '' K ⊆ K := by
  induction v with
  | nil => simp [wordMap_nil]
  | cons i t ih =>
    rw [wordMap_cons, image_comp]
    exact (image_mono ih).trans ((subset_iUnion (fun j ↦ w j '' K) i).trans hK_eq.subset)

private lemma sum_wordProd_ofFn_rpow {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (s : ℝ) (n : ℕ) :
    ∑ u : Fin n → ι, (wordProd c (List.ofFn u)) ^ s = (∑ i : ι, (c i) ^ s) ^ n := by
  induction n with
  | zero => simp [List.ofFn_zero, wordProd_nil]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ι)).sum_comp
      (fun u : Fin (n + 1) → ι ↦ (wordProd c (List.ofFn u)) ^ s)]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      wordProd_cons]
    have hprod : ∀ p : ι × (Fin n → ι),
        (c p.1 * wordProd c (List.ofFn p.2)) ^ s =
          (c p.1) ^ s * (wordProd c (List.ofFn p.2)) ^ s :=
      fun p ↦ Real.mul_rpow (hc0 p.1) (wordProd_nonneg hc0 _)
    simp_rw [hprod, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, ih, pow_succ']

/-- **General complete metric space bi-Lipschitz IFS dimension theorem**: on any complete Borel
metric space $X$, if $K = \bigcup_{i \in \iota} w_i(K)$ is a nonempty compact invariant set of a
finite family of maps satisfying $c_i\,\mathrm{dist}(x, y) \le \mathrm{dist}(w_i(x), w_i(y)) \le
C_i\,\mathrm{dist}(x, y)$ ($0 < c_i \le C_i < 1$) and $O \subseteq X$ is an open set (not required
to be bounded) with $O \cap K \ne \emptyset$, $w_i(O) \subseteq O$, and $w_i(O) \cap w_j(O) =
\emptyset$ for $i \ne j$, then $\mathrm{similarityDim}(c) \le \dim_{\mathrm{H}}(K) \le
\mathrm{similarityDim}(C)$. -/
theorem dimH_bounds_of_open_disjoint_bilipschitz {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {c C : ι → ℝ}
    (hc0 : ∀ i, 0 < c i) (hcC : ∀ i, c i ≤ C i) (hC1 : ∀ i, C i < 1) {w : ι → X → X}
    (hanti : ∀ i (x y : X), c i * dist x y ≤ dist (w i x) (w i y))
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (C i)) (w i))
    {K O : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_eq : (⋃ i : ι, w i '' K) = K) (hO_open : IsOpen O) (hOK : (O ∩ K).Nonempty)
    (hO_sub : ∀ i : ι, w i '' O ⊆ O)
    (hO_disj : Pairwise fun i j : ι ↦ Disjoint (w i '' O) (w j '' O)) :
    ENNReal.ofReal (similarityDim c) ≤ dimH K ∧
      dimH K ≤ ENNReal.ofReal (similarityDim C) := by
  have hC0 : ∀ i, 0 < C i := fun i ↦ (hc0 i).trans_le (hcC i)
  have hc1 : ∀ i, c i < 1 := fun i ↦ (hcC i).trans_lt (hC1 i)
  have _ : Nonempty X := hK_ne.nonempty
  have hup : dimH K ≤ ENNReal.ofReal (similarityDim C) :=
    dimH_le_similarityDim_of_subset_iUnion_image hC0 hC1 hlip hK_comp.isBounded hK_eq.symm.subset
  refine ⟨?_, hup⟩
  obtain ⟨x₀, hx₀O, hx₀K⟩ := hOK
  obtain ⟨ε, hε_pos, hball_O⟩ := Metric.isOpen_iff.mp hO_open x₀ hx₀O
  obtain ⟨π, hπ_range, _, hπ_app, _⟩ :=
    exists_compact_codingMap_of_lipschitz (fun i ↦ (hC0 i).le) hC1 hlip hK_comp hK_ne hK_eq
  obtain ⟨ω, hω⟩ := hπ_range.symm ▸ hx₀K
  let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty C
  have hCmax0 : 0 ≤ Cmax :=
    (hC0 (Classical.arbitrary ι)).le.trans (Finset.le_sup' C (Finset.mem_univ _))
  have hCmax1 : Cmax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hC1 i
  have htend_diam : Tendsto (fun m : ℕ ↦ Cmax ^ m * Metric.diam K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hCmax0 hCmax1).mul_const (Metric.diam K)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (htend_diam.eventually (gt_mem_nhds hε_pos))
  let σ : Word ι := seqRestrict ω m₀
  have hx₀_in_σ : x₀ ∈ wordMap w σ '' K := by
    have hcon := hπ_app σ (seqShift^[m₀] ω)
    rw [seqAppendWord_seqRestrict_seqShift, hω] at hcon
    exact ⟨π (seqShift^[m₀] ω), hπ_range ▸ mem_range_self _, hcon.symm⟩
  have hσ_sub_O : wordMap w σ '' K ⊆ O := by
    intro y hy
    apply hball_O
    rw [Metric.mem_ball]
    have hbd : Bornology.IsBounded (wordMap w σ '' K) :=
      (lipschitzWith_wordMap_wordProd (fun i ↦ (hC0 i).le) hlip σ).isBounded_image
        hK_comp.isBounded
    have hpow_eq : (Finset.univ.sup' Finset.univ_nonempty C) ^ σ.length = Cmax ^ m₀ := by
      simp [σ, Cmax, length_seqRestrict]
    have hdiam : Metric.diam (wordMap w σ '' K) ≤ Cmax ^ m₀ * Metric.diam K :=
      (diam_wordMap_image_le (fun i ↦ (hC0 i).le) hlip hK_comp.isBounded σ).trans
        (mul_le_mul_of_nonneg_right
          ((wordProd_le_pow_sup (fun i ↦ (hC0 i).le) σ).trans_eq hpow_eq)
          Metric.diam_nonneg)
    exact ((Metric.dist_le_diam_of_mem hbd hy hx₀_in_σ).trans hdiam).trans_lt (hm₀ m₀ le_rfl)
  have hinj : ∀ i : ι, Function.Injective (w i) := fun i a b hab ↦ by
    have h0 : c i * dist a b ≤ 0 := by simpa [hab] using hanti i a b
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right h0 (hc0 i))
  let r : ℝ := similarityDim c
  by_cases hr_zero : r ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hr_zero]; exact zero_le
  push Not at hr_zero
  by_contra! hdim_lt
  have hdim_top : dimH K ≠ ⊤ := ne_top_of_lt hdim_lt
  let d : ℝ := (dimH K).toReal
  have hd_lt_r : d < r := by
    have hlt := (ENNReal.toReal_lt_toReal hdim_top ENNReal.ofReal_ne_top).mpr hdim_lt
    rwa [ENNReal.toReal_ofReal hr_zero.le] at hlt
  let cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty c
  have hcmax_pos : 0 < cmax :=
    (hc0 (Classical.arbitrary ι)).trans_le (Finset.le_sup' c (Finset.mem_univ _))
  have hcmax_lt1 : cmax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hc1 i
  have hbase_gt1 : 1 < cmax ^ (d - r) := by
    rw [show d - r = -(r - d) by ring, Real.rpow_neg hcmax_pos.le]
    exact (one_lt_inv₀ (Real.rpow_pos_of_pos hcmax_pos _)).mpr
      (Real.rpow_lt_one hcmax_pos.le hcmax_lt1 (sub_pos.mpr hd_lt_r))
  have hbound_n : ∀ m : ℕ, (cmax ^ (d - r)) ^ (m + 1) ≤ (wordProd c σ) ^ (-r) := by
    intro m
    let W_n : (Fin (m + 1) → ι) → X → X := fun u ↦ wordMap w (List.ofFn u ++ σ)
    let c_n : (Fin (m + 1) → ι) → ℝ := fun u ↦ wordProd c (List.ofFn u ++ σ)
    let C_n : (Fin (m + 1) → ι) → ℝ := fun u ↦ wordProd C (List.ofFn u ++ σ)
    have hc_n0 : ∀ u, 0 < c_n u := fun u ↦ wordProd_pos_of_pos hc0 _
    have hcC_n : ∀ u, c_n u ≤ C_n u :=
      fun u ↦ wordProd_mono (fun i ↦ (hc0 i).le) hcC (List.ofFn u ++ σ)
    have hC_n1 : ∀ u, C_n u < 1 := fun u ↦ by
      dsimp [C_n]
      rw [List.ofFn_succ, List.cons_append, wordProd_cons]
      have hle1 : wordProd C (List.ofFn (Fin.tail u) ++ σ) ≤ 1 :=
        wordProd_le_one_of_le_one (fun i ↦ (hC0 i).le) (fun i ↦ (hC1 i).le) _
      calc C (u 0) * wordProd C (List.ofFn (Fin.tail u) ++ σ)
          ≤ C (u 0) * 1 := mul_le_mul_of_nonneg_left hle1 (hC0 (u 0)).le
        _ < 1 := by rw [mul_one]; exact hC1 (u 0)
    have hlip_n : ∀ u, LipschitzWith (Real.toNNReal (C_n u)) (W_n u) :=
      fun u ↦ lipschitzWith_wordMap_wordProd (fun i ↦ (hC0 i).le) hlip _
    have hanti_n : ∀ u (x y : X), c_n u * dist x y ≤ dist (W_n u x) (W_n u y) :=
      fun u x y ↦ antilipschitz_wordMap (fun i ↦ (hc0 i).le) hanti _ x y
    let r₀_n : ℝ≥0 := Finset.univ.sup fun u : Fin (m + 1) → ι ↦ Real.toNNReal (C_n u)
    have hw_n : IsHyperbolicIFSWith r₀_n W_n := by
      rw [isHyperbolicIFSWith_iff]
      refine ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun u _ ↦
        Real.toNNReal_lt_one.mpr (hC_n1 u), fun u ↦
        (hlip_n u).weaken (Finset.le_sup
          (f := fun v : Fin (m + 1) → ι ↦ Real.toNNReal (C_n v)) (Finset.mem_univ u))⟩
    let B_n : Set X := (hw_n.isHyperbolicIFS.attractor : Set X)
    have hB_sub_K : B_n ⊆ K :=
      attractor_subset_of_mapsTo hw_n.isHyperbolicIFS hK_comp.isClosed hK_ne fun u x hx ↦
        wordMap_image_subset_of_invariant hK_eq _ (mem_image_of_mem _ hx)
    have hssc_n : SatisfiesSSC W_n B_n := by
      rw [satisfiesSSC_iff]
      refine ⟨hw_n.isHyperbolicIFS.attractor.isCompact, hw_n.isHyperbolicIFS.attractor.nonempty,
        iUnion_image_attractor hw_n.isHyperbolicIFS, fun u₁ u₂ hne ↦ ?_⟩
      have hlist_ne : List.ofFn u₁ ≠ List.ofFn u₂ := fun h ↦ hne (List.ofFn_injective h)
      have hp12 : ¬ List.ofFn u₁ <+: List.ofFn u₂ := fun hp ↦
        hlist_ne ((List.prefix_iff_eq_take.mp hp).trans (by simp))
      have hp21 : ¬ List.ofFn u₂ <+: List.ofFn u₁ := fun hp ↦
        hlist_ne.symm ((List.prefix_iff_eq_take.mp hp).trans (by simp))
      have hdisj_O := disjoint_wordMap_image_of_prefixFree hinj hO_sub hO_disj hp12 hp21
      have hsub_u : ∀ u : Fin (m + 1) → ι, W_n u '' B_n ⊆ wordMap w (List.ofFn u) '' O :=
        fun u ↦ by
          dsimp [W_n]; rw [wordMap_append, image_comp]
          exact image_mono ((image_mono hB_sub_K).trans hσ_sub_O)
      exact hdisj_O.mono (hsub_u u₁) (hsub_u u₂)
    obtain ⟨_, hlo_n⟩ :=
      dimH_ge_of_antilipschitz_of_satisfiesSSC hc_n0 hcC_n hC_n1 hlip_n hanti_n hssc_n
    let r_n : ℝ := similarityDim c_n
    have hr_n0 : 0 ≤ r_n := similarityDim_nonneg c_n
    have hr_n_le_d : r_n ≤ d := by
      have hle : ENNReal.ofReal r_n ≤ dimH K := hlo_n.trans (dimH_mono hB_sub_K)
      simpa [ENNReal.toReal_ofReal hr_n0, d] using ENNReal.toReal_mono hdim_top hle
    have hc_n1 : ∀ u, c_n u < 1 := fun u ↦ (hcC_n u).trans_lt (hC_n1 u)
    have hsum_rn : ∑ u : Fin (m + 1) → ι, (c_n u) ^ r_n = 1 :=
      sum_rpow_similarityDim_eq_one hc_n0 hc_n1
    have hsplit :
        ∑ u : Fin (m + 1) → ι, (wordProd c (List.ofFn u)) ^ r_n * (wordProd c σ) ^ r_n = 1 := by
      rw [← hsum_rn]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [c_n]
      rw [wordProd_append,
        Real.mul_rpow (wordProd_nonneg (fun i ↦ (hc0 i).le) _)
          (wordProd_nonneg (fun i ↦ (hc0 i).le) _)]
    rw [← Finset.sum_mul, sum_wordProd_ofFn_rpow c (fun i ↦ (hc0 i).le) r_n (m + 1)] at hsplit
    have hσ_pos : 0 < wordProd c σ := wordProd_pos_of_pos hc0 σ
    have hσ_le1 : wordProd c σ ≤ 1 :=
      wordProd_le_one_of_le_one (fun i ↦ (hc0 i).le) (fun i ↦ (hc1 i).le) σ
    have hsum_eq : (∑ i : ι, (c i) ^ r_n) ^ (m + 1) = (wordProd c σ) ^ (-r_n) := by
      rw [Real.rpow_neg hσ_pos.le]
      exact eq_inv_of_mul_eq_one_left hsplit
    have hsum_r_one : ∑ i : ι, (c i) ^ r = 1 := sum_rpow_similarityDim_eq_one hc0 hc1
    have hterm_ge : ∀ i ∈ (Finset.univ : Finset ι),
        (c i) ^ r * cmax ^ (d - r) ≤ (c i) ^ r_n := fun i _ ↦ by
      have hci_le_max : c i ≤ cmax := Finset.le_sup' c (Finset.mem_univ i)
      have h1 : cmax ^ (d - r) ≤ (c i) ^ (d - r) := by
        rw [show d - r = -(r - d) by ring, Real.rpow_neg hcmax_pos.le,
          Real.rpow_neg (hc0 i).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (hc0 i) _)
          (Real.rpow_le_rpow (hc0 i).le hci_le_max (sub_pos.mpr hd_lt_r).le)
      have h2 : (c i) ^ (d - r) ≤ (c i) ^ (r_n - r) :=
        Real.rpow_le_rpow_of_exponent_ge (hc0 i) (hc1 i).le (by linarith)
      calc (c i) ^ r * cmax ^ (d - r)
          ≤ (c i) ^ r * (c i) ^ (r_n - r) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_pos_of_pos (hc0 i) r).le
        _ = (c i) ^ r_n := by rw [← Real.rpow_add (hc0 i), add_sub_cancel]
    have hsum_ge : cmax ^ (d - r) ≤ ∑ i : ι, (c i) ^ r_n := by
      calc cmax ^ (d - r) = (∑ i : ι, (c i) ^ r) * cmax ^ (d - r) := by rw [hsum_r_one, one_mul]
        _ = ∑ i : ι, (c i) ^ r * cmax ^ (d - r) := Finset.sum_mul _ _ _
        _ ≤ ∑ i : ι, (c i) ^ r_n := Finset.sum_le_sum hterm_ge
    have hpow_ge : (cmax ^ (d - r)) ^ (m + 1) ≤ (wordProd c σ) ^ (-r_n) := by
      rw [← hsum_eq]
      exact pow_le_pow_left₀ (by positivity) hsum_ge (m + 1)
    have hσ_mono : (wordProd c σ) ^ (-r_n) ≤ (wordProd c σ) ^ (-r) :=
      Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
    exact hpow_ge.trans hσ_mono
  have htend_top : Tendsto (fun m : ℕ ↦ (cmax ^ (d - r)) ^ (m + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hbase_gt1).comp (tendsto_add_atTop_nat 1)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (htend_top.eventually_gt_atTop ((wordProd c σ) ^ (-r)))
  exact (hm₁ m₁ le_rfl).not_ge (hbound_n m₁)

namespace FIFSetup

variable {N M : ℕ} [NeZero N] (S : FIFSetup N M)

/-- The $k$-th FIF branch map restricted to the invariant strip
$J \times \mathbb{R}^M = [x_0, x_N] \times \mathbb{R}^M$. -/
noncomputable def domainW (k : Fin N)
    (p : Icc (S.x 0) (S.x (Fin.last N)) × EuclideanSpace ℝ (Fin M)) :
    Icc (S.x 0) (S.x (Fin.last N)) × EuclideanSpace ℝ (Fin M) :=
  (⟨S.P k p.1.1, S.P_mem_domain k p.1.2⟩, S.F k p.1.1 p.2)

lemma domainW_def (k : Fin N) :
    S.domainW k = fun p ↦ (⟨S.P k p.1.1, S.P_mem_domain k p.1.2⟩, S.F k p.1.1 p.2) := rfl

@[simp] lemma domainW_apply (k : Fin N)
    (p : Icc (S.x 0) (S.x (Fin.last N)) × EuclideanSpace ℝ (Fin M)) :
    S.domainW k p = (⟨S.P k p.1.1, S.P_mem_domain k p.1.2⟩, S.F k p.1.1 p.2) := rfl

/-- The FIF graph viewed inside $J \times \mathbb{R}^M = [x_0, x_N] \times \mathbb{R}^M$. -/
noncomputable def domainGraph :
    Set (Icc (S.x 0) (S.x (Fin.last N)) × EuclideanSpace ℝ (Fin M)) :=
  (fun t : Icc (S.x 0) (S.x (Fin.last N)) ↦ (t, S.h t.1)) '' univ

lemma domainGraph_def :
    S.domainGraph = (fun t : Icc (S.x 0) (S.x (Fin.last N)) ↦ (t, S.h t.1)) '' univ := rfl

private lemma image_P_Ioo (k : Fin N) :
    S.P k '' Ioo (S.x 0) (S.x (Fin.last N)) ⊆ Ioo (S.x k.castSucc) (S.x k.succ) := by
  rintro _ ⟨t, ⟨ht0, htN⟩, rfl⟩
  have ha : 0 < fifScaleCoeff S.x k := S.a_pos k
  have hmono : StrictMono (S.P k) := fun u v huv ↦ by
    change fifScaleCoeff S.x k * u + fifShiftCoeff S.x k <
      fifScaleCoeff S.x k * v + fifShiftCoeff S.x k
    linarith [mul_lt_mul_of_pos_left huv ha]
  exact ⟨S.P_zero k ▸ hmono ht0, S.P_last k ▸ hmono htN⟩

private lemma disjoint_Ioo_subInterval {i j : Fin N} (hij : i ≠ j) :
    Disjoint (Ioo (S.x i.castSucc) (S.x i.succ)) (Ioo (S.x j.castSucc) (S.x j.succ)) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
  have hle : S.x i.succ ≤ S.x j.castSucc := S.hx_strict.monotone <| by
    rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hlt
  linarith [hti.2, htj.1]

/-- Open strip $O_* = (x_0, x_N) \times \mathbb{R}^M$ inside $J \times \mathbb{R}^M$ separates the
branches `S.domainW` and meets `S.domainGraph`. -/
lemma openStrip_invariance_and_disjoint :
    let O : Set (Icc (S.x 0) (S.x (Fin.last N)) × EuclideanSpace ℝ (Fin M)) :=
      (Subtype.val ⁻¹' Ioo (S.x 0) (S.x (Fin.last N))) ×ˢ univ
    IsOpen O ∧ (O ∩ S.domainGraph).Nonempty ∧ (∀ k : Fin N, S.domainW k '' O ⊆ O) ∧
      Pairwise fun i j : Fin N ↦ Disjoint (S.domainW i '' O) (S.domainW j '' O) := by
  intro O
  refine ⟨(isOpen_Ioo.preimage continuous_subtype_val).prod isOpen_univ, ?_, ?_, ?_⟩
  · let tmid : ℝ := (S.x 0 + S.x (Fin.last N)) / 2
    have htmid_oo : tmid ∈ Ioo (S.x 0) (S.x (Fin.last N)) :=
      ⟨by dsimp [tmid]; linarith [S.x_zero_lt_last], by dsimp [tmid]; linarith [S.x_zero_lt_last]⟩
    have htmid_cc : tmid ∈ S.domain := Ioo_subset_Icc_self htmid_oo
    exact ⟨(⟨tmid, htmid_cc⟩, S.h tmid), ⟨htmid_oo, trivial⟩,
      ⟨⟨tmid, htmid_cc⟩, trivial, rfl⟩⟩
  · rintro k _ ⟨p, ⟨hp1, _⟩, rfl⟩
    exact ⟨(Ioo_subset_Ioo (S.hx_strict.monotone (Fin.zero_le _))
      (S.hx_strict.monotone (Fin.le_last _))) (S.image_P_Ioo k ⟨p.1.1, hp1, rfl⟩), trivial⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun _ ⟨p₁, hp₁, heq₁⟩ ⟨p₂, hp₂, heq₂⟩ ↦ ?_
    have hfst : S.P i p₁.1.1 = S.P j p₂.1.1 := congrArg (fun r ↦ r.1.1) (heq₁.trans heq₂.symm)
    exact Set.disjoint_left.mp (S.disjoint_Ioo_subInterval hij)
      (S.image_P_Ioo i ⟨p₁.1.1, hp₁.1, rfl⟩)
      (hfst ▸ S.image_P_Ioo j ⟨p₂.1.1, hp₂.1, rfl⟩)

/-- The FIF branch maps `S.domainW` satisfy the metric Strong Open Set Condition
(`Dynamics.SatisfiesMetricSOSC`) relative to `S.domainGraph`, witnessed by a bounded vertical
truncation of the open strip $(x_0, x_N) \times \mathbb{R}^M$. -/
theorem satisfiesMetricSOSC_domainW :
    SatisfiesMetricSOSC S.domainW S.domainGraph := by
  have _ : CompactSpace (Icc (S.x 0) (S.x (Fin.last N))) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hh_bdd : Bornology.IsBounded (S.h '' S.domain) :=
    (isCompact_Icc.image_of_continuousOn S.continuousOn_h).isBounded
  obtain ⟨Bh, hBh⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin M))).mp
    hh_bdd
  have hq_bdd : ∀ k : Fin N, ∃ Bq : ℝ, ∀ t ∈ S.domain, ‖S.q k t‖ ≤ Bq := fun k ↦ by
    obtain ⟨Bq, hBq⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin M))).mp
      (isCompact_Icc.image_of_continuousOn (S.hq_cont k)).isBounded
    exact ⟨Bq, fun t ht ↦ by simpa using hBq (mem_image_of_mem _ ht)⟩
  choose Bq hBq using hq_bdd
  let αmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ |S.α k|
  have hαmax_lt1 : αmax < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ S.hα_contr.abs_lt_one k
  let Qmax : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty Bq)
  let R₀ : ℝ := max (max 1 (Bh + 1)) ((Qmax + 1) / (1 - αmax))
  let U : Set (Icc (S.x 0) (S.x (Fin.last N)) × EuclideanSpace ℝ (Fin M)) :=
    (Subtype.val ⁻¹' Ioo (S.x 0) (S.x (Fin.last N))) ×ˢ Metric.ball 0 R₀
  rw [satisfiesMetricSOSC_iff]
  refine ⟨U, (isOpen_Ioo.preimage continuous_subtype_val).prod Metric.isOpen_ball,
    (isCompact_univ.isBounded.subset (subset_univ _)).prod Metric.isBounded_ball, ?_, ?_, ?_⟩
  · let tmid : ℝ := (S.x 0 + S.x (Fin.last N)) / 2
    have htmid_oo : tmid ∈ Ioo (S.x 0) (S.x (Fin.last N)) :=
      ⟨by dsimp [tmid]; linarith [S.x_zero_lt_last], by dsimp [tmid]; linarith [S.x_zero_lt_last]⟩
    have htmid_cc : tmid ∈ S.domain := Ioo_subset_Icc_self htmid_oo
    have hh_lt : ‖S.h tmid‖ < R₀ := by
      have hle : ‖S.h tmid‖ ≤ Bh := by simpa using hBh (mem_image_of_mem S.h htmid_cc)
      have hR_ge : Bh + 1 ≤ R₀ := (le_max_right 1 (Bh + 1)).trans (le_max_left _ _)
      linarith
    exact ⟨(⟨tmid, htmid_cc⟩, S.h tmid),
      ⟨htmid_oo, by simpa [Metric.mem_ball, dist_zero_right] using hh_lt⟩,
      ⟨⟨tmid, htmid_cc⟩, trivial, rfl⟩⟩
  · rintro k _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨(Ioo_subset_Ioo (S.hx_strict.monotone (Fin.zero_le _))
      (S.hx_strict.monotone (Fin.le_last _))) (S.image_P_Ioo k ⟨p.1.1, hp1, rfl⟩), ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hp2 ⊢
    change ‖S.α k • p.2 + S.q k p.1.1‖ < R₀
    have hα_le : |S.α k| ≤ αmax := Finset.le_sup' (fun j ↦ |S.α j|) (Finset.mem_univ k)
    have hq_le : ‖S.q k p.1.1‖ ≤ Qmax :=
      (hBq k p.1.1 p.1.2).trans ((Finset.le_sup' Bq (Finset.mem_univ k)).trans (le_max_right _ _))
    have hR_ge : (Qmax + 1) / (1 - αmax) ≤ R₀ := le_max_right _ _
    have h1m_pos : 0 < 1 - αmax := sub_pos.mpr hαmax_lt1
    have hlin : αmax * R₀ + Qmax < R₀ := by
      have hmul := (div_le_iff₀ h1m_pos).mp hR_ge
      linarith
    calc ‖S.α k • p.2 + S.q k p.1.1‖
        ≤ |S.α k| * ‖p.2‖ + ‖S.q k p.1.1‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ αmax * R₀ + Qmax :=
          add_le_add (mul_le_mul hα_le hp2.le (norm_nonneg _) ((abs_nonneg _).trans hα_le)) hq_le
      _ < R₀ := hlin
  · intro i j hij
    refine Set.disjoint_left.mpr fun _ ⟨p₁, hp₁, heq₁⟩ ⟨p₂, hp₂, heq₂⟩ ↦ ?_
    have hfst : S.P i p₁.1.1 = S.P j p₂.1.1 := congrArg (fun r ↦ r.1.1) (heq₁.trans heq₂.symm)
    exact Set.disjoint_left.mp (S.disjoint_Ioo_subInterval hij)
      (S.image_P_Ioo i ⟨p₁.1.1, hp₁.1, rfl⟩)
      (hfst ▸ S.image_P_Ioo j ⟨p₂.1.1, hp₂.1, rfl⟩)

/-- The sheared FIF graph inside `S.shearedSpace`. -/
noncomputable def shearedGraph : Set S.shearedSpace :=
  (fun t : Icc (S.x 0) (S.x (Fin.last N)) ↦ ShearedGraphSpace.ofProd (t, S.h t.1)) '' univ

lemma shearedGraph_def :
    S.shearedGraph =
      (fun t : Icc (S.x 0) (S.x (Fin.last N)) ↦ ShearedGraphSpace.ofProd (t, S.h t.1)) '' univ :=
  rfl

/-- Canonical coordinate inclusion `S.shearedSpace → ℝ × EuclideanSpace ℝ (Fin M)` sending
`((t, ht), z) ↦ (t, z)`. -/
def shearedToProd (q : S.shearedSpace) : ℝ × EuclideanSpace ℝ (Fin M) :=
  (q.toProd.1.1, q.toProd.2)

lemma shearedToProd_def :
    S.shearedToProd = fun q : S.shearedSpace ↦ (q.toProd.1.1, q.toProd.2) := rfl

@[simp] lemma shearedToProd_apply (q : S.shearedSpace) :
    S.shearedToProd q = (q.toProd.1.1, q.toProd.2) := rfl

end FIFSetup

private lemma two_le_of_branch_contraction {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {C : Fin N → ℝ} (hC1 : ∀ k, C k < 1)
    (hhi : ∀ k : Fin N, ∀ p ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
      ∀ q ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
        dist (S.W k p) (S.W k q) ≤ C k * dist p q) :
    2 ≤ N := by
  by_contra! hlt
  have hN1 : N = 1 := le_antisymm (by omega) (NeZero.pos N)
  subst hN1
  let p0 : ℝ × EuclideanSpace ℝ (Fin M) := (S.x 0, S.y 0)
  let p1 : ℝ × EuclideanSpace ℝ (Fin M) := (S.x (Fin.last 1), S.y (Fin.last 1))
  have hp0_mem : p0 ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))) :=
    ⟨left_mem_Icc.mpr S.x_zero_lt_last.le, trivial⟩
  have hp1_mem : p1 ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))) :=
    ⟨right_mem_Icc.mpr S.x_zero_lt_last.le, trivial⟩
  have hW0_p0 : S.W 0 p0 = p0 := Prod.ext (S.P_zero 0) (S.hq_join.left_eq 0)
  have hW0_p1 : S.W 0 p1 = p1 := by
    have hsucc : (0 : Fin 1).succ = Fin.last 1 := rfl
    exact Prod.ext ((S.P_last 0).trans (congrArg S.x hsucc)) (S.hq_join.right_eq 0)
  have hdist_pos : 0 < dist p0 p1 :=
    lt_of_lt_of_le (dist_pos.mpr S.x_zero_lt_last.ne) (le_max_left _ _)
  have hle := hhi 0 p0 hp0_mem p1 hp1_mem
  rw [hW0_p0, hW0_p1] at hle
  linarith [mul_lt_of_lt_one_left hdist_pos (hC1 0)]

private lemma pos_of_sum_rpow_eq_one_of_two_le {N : ℕ} (hN2 : 2 ≤ N) {d : Fin N → ℝ}
    (hd0 : ∀ k, 0 < d k) (hd1 : ∀ k, d k < 1) {s : ℝ} (hsum : ∑ k : Fin N, (d k) ^ s = 1) :
    0 < s := by
  by_contra! hs_le
  have hge1 : ∀ k ∈ (Finset.univ : Finset (Fin N)), (1 : ℝ) ≤ (d k) ^ s := fun k _ ↦ by
    rw [show s = -(-s) by ring, Real.rpow_neg (hd0 k).le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos (hd0 k) _)).mpr
      (Real.rpow_le_one (hd0 k).le (hd1 k).le (neg_nonneg.mpr hs_le))
  have hcard : (N : ℝ) ≤ ∑ k : Fin N, (d k) ^ s := by
    simpa using Finset.sum_le_sum hge1
  have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  linarith

/-- If each FIF branch map $W_k$ satisfies two-sided bi-Lipschitz contraction bounds
$c_k\,\mathrm{dist}(p, q) \le \mathrm{dist}(W_k(p), W_k(q)) \le C_k\,\mathrm{dist}(p, q)$ on
$J \times \mathbb{R}^M$ with $0 < c_k \le C_k < 1$, and $r, R \in \mathbb{R}$ satisfy
$\sum_{k=0}^{N-1} c_k^r = 1$ and $\sum_{k=0}^{N-1} C_k^R = 1$, then
$r \le \dim_{\mathrm{H}}(G(h)) \le R$. -/
theorem theorem_3_6 {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {c C : Fin N → ℝ} (hc0 : ∀ k, 0 < c k) (hcC : ∀ k, c k ≤ C k) (hC1 : ∀ k, C k < 1)
    (hlo : ∀ k : Fin N, ∀ p ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
      ∀ q ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
        c k * dist p q ≤ dist (S.W k p) (S.W k q))
    (hhi : ∀ k : Fin N, ∀ p ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
      ∀ q ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
        dist (S.W k p) (S.W k q) ≤ C k * dist p q)
    {r R : ℝ} (hr : ∑ k : Fin N, (c k) ^ r = 1) (hR : ∑ k : Fin N, (C k) ^ R = 1) :
    ENNReal.ofReal r ≤ dimH S.graph ∧ dimH S.graph ≤ ENNReal.ofReal R := by
  have hN2 : 2 ≤ N := two_le_of_branch_contraction S hC1 hhi
  have hC0 : ∀ k, 0 < C k := fun k ↦ (hc0 k).trans_le (hcC k)
  have hc1 : ∀ k, c k < 1 := fun k ↦ (hcC k).trans_lt (hC1 k)
  have hr_eq : r = similarityDim c :=
    eq_similarityDim_of_sum_rpow_eq_one hc0 hc1
      (pos_of_sum_rpow_eq_one_of_two_le hN2 hc0 hc1 hr).le hr
  have hR_eq : R = similarityDim C :=
    eq_similarityDim_of_sum_rpow_eq_one hC0 hC1
      (pos_of_sum_rpow_eq_one_of_two_le hN2 hC0 hC1 hR).le hR
  have _ : CompleteSpace (Icc (S.x 0) (S.x (Fin.last N))) := isClosed_Icc.completeSpace_coe
  have _ : CompactSpace (Icc (S.x 0) (S.x (Fin.last N))) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let subEmb : Icc (S.x 0) (S.x (Fin.last N)) × EuclideanSpace ℝ (Fin M) →
      ℝ × EuclideanSpace ℝ (Fin M) := fun p ↦ (p.1.1, p.2)
  have hisom : Isometry subEmb := Isometry.of_dist_eq fun _ _ ↦ rfl
  have himg_graph : subEmb '' S.domainGraph = S.graph := by
    ext ⟨t, z⟩
    change (t, z) ∈ subEmb '' S.domainGraph ↔ (t, z) ∈ Set.graphOn S.h S.domain
    simp only [mem_image, mem_univ, true_and, FIFSetup.domainGraph_def, subEmb, Prod.mk.injEq,
      Set.mem_graphOn]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl, rfl⟩; exact ⟨s.2, rfl⟩
    · rintro ⟨ht, rfl⟩; exact ⟨(⟨t, ht⟩, S.h t), ⟨⟨t, ht⟩, rfl⟩, rfl, rfl⟩
  have hdim_eq : dimH S.graph = dimH S.domainGraph := by
    rw [← himg_graph, hisom.dimH_image]
  have hK_comp : IsCompact S.domainGraph :=
    isCompact_univ.image
      (continuous_id.prodMk (S.continuousOn_h.comp_continuous continuous_subtype_val fun t ↦ t.2))
  have hK_ne : S.domainGraph.Nonempty :=
    ⟨(⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le⟩, S.h (S.x 0)),
      ⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le⟩, trivial, rfl⟩
  have hK_eq : (⋃ k : Fin N, S.domainW k '' S.domainGraph) = S.domainGraph := by
    apply hisom.injective.image_injective
    rw [image_iUnion, himg_graph, ← S.iUnion_W_image_graph]
    refine iUnion_congr fun k ↦ ?_
    rw [← himg_graph, image_image, image_image]
    rfl
  have hanti_dom : ∀ k (p q : Icc (S.x 0) (S.x (Fin.last N)) × EuclideanSpace ℝ (Fin M)),
      c k * dist p q ≤ dist (S.domainW k p) (S.domainW k q) :=
    fun k p q ↦ hlo k (subEmb p) ⟨p.1.2, trivial⟩ (subEmb q) ⟨q.1.2, trivial⟩
  have hlip_dom : ∀ k, LipschitzWith (Real.toNNReal (C k)) (S.domainW k) := fun k ↦
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [Real.coe_toNNReal _ (hC0 k).le]
      exact hhi k (subEmb p) ⟨p.1.2, trivial⟩ (subEmb q) ⟨q.1.2, trivial⟩
  obtain ⟨hO_open, hOK, hO_sub, hO_disj⟩ := S.openStrip_invariance_and_disjoint
  rw [hr_eq, hR_eq, hdim_eq]
  exact dimH_bounds_of_open_disjoint_bilipschitz hc0 hcC hC1 hanti_dom hlip_dom hK_comp hK_ne
    hK_eq hO_open hOK hO_sub hO_disj

/-- In the sheared metric $d_*$ on `S.shearedSpace`, the sheared graph `S.shearedGraph` is
isometric to the base interval $J = [x_0, x_N]$, hence always has Hausdorff dimension $1$. -/
theorem theorem_3_6_sheared_dimH_eq_one {N M : ℕ} [NeZero N] (S : FIFSetup N M) :
    dimH S.shearedGraph = 1 := by
  let φ : Icc (S.x 0) (S.x (Fin.last N)) → S.shearedSpace :=
    fun t ↦ ShearedGraphSpace.ofProd (t, S.h t.1)
  have hφ_isom : Isometry φ := Isometry.of_dist_eq fun t₁ t₂ ↦ by
    change dist t₁ t₂ + dist (S.h t₁.1 - S.h t₁.1) (S.h t₂.1 - S.h t₂.1) = dist t₁ t₂
    simp
  rw [FIFSetup.shearedGraph_def, hφ_isom.dimH_image]
  have hval_isom : Isometry (Subtype.val : Icc (S.x 0) (S.x (Fin.last N)) → ℝ) :=
    isometry_subtype_coe
  rw [← hval_isom.dimH_image univ, Subtype.coe_image_univ, ← segment_eq_Icc S.x_zero_lt_last.le,
    Real.dimH_segment S.x_zero_lt_last.ne]

end GraphHausdorffBounds

/-! ### Invariant Borel Probability Measures on `S.shearedSpace` and $G(h)$ -/

section InvariantMeasures

private lemma mem_support_iff_ball_pos {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) (x : Y) :
    x ∈ μ.support ↔ ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball x ε) := by
  rw [Measure.mem_support_iff_forall]
  refine ⟨fun h ε hε ↦ h _ (Metric.ball_mem_nhds x hε), fun h U hU ↦ ?_⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  exact (h ε hε).trans_le (measure_mono hsub)

private lemma support_map_of_isClosedEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} (hf : Topology.IsClosedEmbedding f) (μ : Measure X) :
    (μ.map f).support = f '' μ.support := by
  have hfe : MeasurableEmbedding f := hf.measurableEmbedding
  ext y
  rw [Measure.support_eq_forall_isOpen, mem_ofPred_eq]
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    rw [hf.injective.mem_set_image, Measure.support_eq_forall_isOpen, mem_ofPred_eq]
    refine ⟨fun h u hxu hu ↦ ?_, fun h v hfxv hv ↦ ?_⟩
    · obtain ⟨v, hv, rfl⟩ := hf.isEmbedding.isOpen_iff.mp hu
      simpa only [Measure.map_apply hfe.measurable hv.measurableSet] using h v hxu hv
    · rw [Measure.map_apply hfe.measurable hv.measurableSet]
      exact h (f ⁻¹' v) hfxv (hv.preimage hf.continuous)
  · refine ⟨fun h ↦ False.elim ?_, fun ⟨x, _, hxy⟩ ↦ absurd ⟨x, hxy⟩ hy⟩
    have hopen : IsOpen (Set.range f)ᶜ := hf.isClosed_range.isOpen_compl
    have hpos := h (Set.range f)ᶜ hy hopen
    rw [Measure.map_apply hfe.measurable hopen.measurableSet,
      show f ⁻¹' (Set.range f)ᶜ = ∅ by ext z; simp, measure_empty] at hpos
    exact lt_irrefl 0 hpos

namespace FIFSetup

variable {N M : ℕ} [NeZero N] (S : FIFSetup N M)

/-- `S.shearedToProd` is a closed topological embedding into $\mathbb{R} \times \mathbb{R}^M$. -/
theorem isClosedEmbedding_shearedToProd :
    Topology.IsClosedEmbedding S.shearedToProd := by
  have _ : CompleteSpace (Icc (S.x 0) (S.x (Fin.last N))) := isClosed_Icc.completeSpace_coe
  have hh_cont : Continuous (fun t : Icc (S.x 0) (S.x (Fin.last N)) ↦ S.h t.1) :=
    S.continuousOn_h.comp_continuous continuous_subtype_val fun t ↦ t.2
  let subEmb : Icc (S.x 0) (S.x (Fin.last N)) × EuclideanSpace ℝ (Fin M) →
      ℝ × EuclideanSpace ℝ (Fin M) := fun p ↦ (p.1.1, p.2)
  have hisom : Isometry subEmb := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hcomp : S.shearedToProd = subEmb ∘ ShearedGraphSpace.toProdHomeomorph hh_cont := rfl
  rw [hcomp]
  exact hisom.isClosedEmbedding.comp (ShearedGraphSpace.toProdHomeomorph hh_cont).isClosedEmbedding

lemma image_shearedToProd_shearedGraph :
    S.shearedToProd '' S.shearedGraph = S.graph := by
  ext ⟨t, z⟩
  change (t, z) ∈ S.shearedToProd '' S.shearedGraph ↔ (t, z) ∈ Set.graphOn S.h S.domain
  simp only [mem_image, mem_univ, true_and, shearedGraph_def, shearedToProd_apply, Prod.mk.injEq,
    Set.mem_graphOn]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl, rfl⟩; exact ⟨s.2, rfl⟩
  · rintro ⟨ht, rfl⟩
    exact ⟨ShearedGraphSpace.ofProd (⟨t, ht⟩, S.h t), ⟨⟨t, ht⟩, rfl⟩, rfl, rfl⟩

lemma range_shearedToProd :
    Set.range S.shearedToProd = S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))) := by
  ext ⟨t, z⟩
  simp only [mem_range, shearedToProd_apply, Prod.mk.injEq, mem_prod, mem_univ, and_true]
  exact ⟨fun ⟨q, h1, _⟩ ↦ h1 ▸ q.toProd.1.2,
    fun ht ↦ ⟨ShearedGraphSpace.ofProd (⟨t, ht⟩, z), rfl, rfl⟩⟩

lemma aemeasurable_W_of_compl_domain_zero (k : Fin N)
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin M))}
    (hν : ν (S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))))ᶜ = 0) :
    AEMeasurable (S.W k) ν := by
  let g : ℝ × EuclideanSpace ℝ (Fin M) → ℝ × EuclideanSpace ℝ (Fin M) := fun p ↦
    (S.P k p.1, S.α k • p.2 + S.q k (min (max p.1 (S.x 0)) (S.x (Fin.last N))))
  have hclamp_mem : ∀ p : ℝ × EuclideanSpace ℝ (Fin M),
      min (max p.1 (S.x 0)) (S.x (Fin.last N)) ∈ Icc (S.x 0) (S.x (Fin.last N)) := fun p ↦
    ⟨le_min (le_max_right p.1 (S.x 0)) S.x_zero_lt_last.le, min_le_right _ _⟩
  have hclamp_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
      min (max p.1 (S.x 0)) (S.x (Fin.last N))) :=
    (continuous_fst.max continuous_const).min continuous_const
  have hq_clamp_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
      S.q k (min (max p.1 (S.x 0)) (S.x (Fin.last N)))) :=
    (S.hq_cont k).comp_continuous hclamp_cont hclamp_mem
  have hg_cont : Continuous g :=
    ((continuous_fifSubMap S.x k).comp continuous_fst).prodMk
      ((continuous_snd.const_smul (S.α k)).add hq_clamp_cont)
  refine hg_cont.measurable.aemeasurable.congr ?_
  refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hν)
  intro hp_dom
  apply hp
  have ht : min (max p.1 (S.x 0)) (S.x (Fin.last N)) = p.1 := by
    rw [max_eq_left hp_dom.1.1, min_eq_left hp_dom.1.2]
  dsimp [g]; rw [ht]; rfl

/-- When $N \ge 2$, `S.shearedW` is a hyperbolic IFS on `S.shearedSpace` with contraction factor
$\max_k \max\{a_k, |\alpha_k|\} < 1$. -/
theorem isHyperbolicIFSWith_shearedW (hN : 2 ≤ N) :
    IsHyperbolicIFSWith
      (Finset.univ.sup fun k : Fin N ↦ Real.toNNReal (max (fifScaleCoeff S.x k) |S.α k|))
      S.shearedW :=
  isHyperbolicIFSWith_shearedFIFBranch S.hx_strict
    (fun k ↦ fifScaleCoeff_lt_one_of_two_le hN S.hx_strict k) S.hα_contr
    fun k t ↦ S.h_functional k t.2

end FIFSetup

/-- **Invariant measure theorem on `S.shearedSpace`**: for $N \ge 2$ and any probability vector
$p$, there exists a unique Borel probability measure $\mu_{\mathrm{sh}}$ on `S.shearedSpace`
satisfying $\mu_{\mathrm{sh}} = \sum_{k=0}^{N-1} p_k (W_k)_* \mu_{\mathrm{sh}}$; it concentrates
full mass on `S.shearedGraph`, and when $p_k > 0$ for all $k$ its topological support equals
`S.shearedGraph`. -/
theorem theorem_3_9_sheared {N M : ℕ} [NeZero N] (S : FIFSetup N M) (hN : 2 ≤ N)
    {p : Fin N → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : Fin N, p k = 1) :
    let _ : MeasurableSpace S.shearedSpace := borel S.shearedSpace
    ∃! μ : Measure S.shearedSpace,
      IsIFSInvariantMeasure S.shearedW p μ ∧ μ S.shearedGraphᶜ = 0 ∧
        ((∀ k, 0 < p k) → μ.support = S.shearedGraph) := by
  let _ : MeasurableSpace S.shearedSpace := borel S.shearedSpace
  have _ : BorelSpace S.shearedSpace := ⟨rfl⟩
  have _ : Nonempty (Icc (S.x 0) (S.x (Fin.last N))) :=
    ⟨⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le⟩⟩
  let hw := S.isHyperbolicIFSWith_shearedW hN
  have hattr : (hw.attractor : Set S.shearedSpace) = S.shearedGraph := by
    rw [hw.attractor_eq, FIFSetup.shearedGraph_def]
    exact (shearedBanachFIFAttractor_eq S.hx_strict S.hα_contr S.hq_cont S.hq_join
      hw.isHyperbolicIFS).1
  obtain ⟨μ₀, hμ₀_inv, hμ₀_uniq⟩ := existsUnique_isIFSInvariantMeasure hw hp0 hp1
  have hcompl : ∀ {ν : Measure S.shearedSpace}, IsIFSInvariantMeasure S.shearedW p ν →
      ν S.shearedGraphᶜ = 0 := fun hν ↦ hattr ▸ measure_compl_attractor_eq_zero hw hν
  have hsupp : ∀ {ν : Measure S.shearedSpace}, IsIFSInvariantMeasure S.shearedW p ν →
      (∀ k, 0 < p k) → ν.support = S.shearedGraph := fun hν hp_pos ↦ by
    ext x
    rw [mem_support_iff_ball_pos,
      support_eq_attractor_of_isIFSInvariantMeasure hw hp_pos hν x, hattr]
  exact ⟨μ₀, ⟨hμ₀_inv, hcompl hμ₀_inv, hsupp hμ₀_inv⟩, fun ν hν ↦ hμ₀_uniq ν hν.1⟩

namespace FIFSetup

variable {N M : ℕ} [NeZero N] (S : FIFSetup N M)

/-- The canonical invariant Borel probability measure $\mu_*$ on $\mathbb{R} \times \mathbb{R}^M$
concentrated on $G(h)$ for $N \ge 2$ and probability vector $p$, defined by pushing forward the
unique invariant measure on `S.shearedSpace` along `S.shearedToProd`. -/
noncomputable def graphInvariantMeasure (hN : 2 ≤ N) {p : Fin N → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : Fin N, p k = 1) :
    Measure (ℝ × EuclideanSpace ℝ (Fin M)) :=
  let _ : MeasurableSpace S.shearedSpace := borel S.shearedSpace
  ((theorem_3_9_sheared S hN hp0 hp1).choose).map S.shearedToProd

lemma graphInvariantMeasure_def (hN : 2 ≤ N) {p : Fin N → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : Fin N, p k = 1) :
    S.graphInvariantMeasure hN hp0 hp1 =
      (let _ : MeasurableSpace S.shearedSpace := borel S.shearedSpace
       ((theorem_3_9_sheared S hN hp0 hp1).choose).map S.shearedToProd) := rfl

end FIFSetup

/-- **Existence, uniqueness, concentration, and topological support of $\mu_*$ on $G(h)$**:
for $N \ge 2$ and any probability vector $p$, there exists a unique Borel probability measure
$\mu_*$ on $\mathbb{R} \times \mathbb{R}^M$ concentrated on $G(h)$ ($\mu_*(G(h)^c) = 0$) such that
$\mu_* = \sum_{k=0}^{N-1} p_k (W_k)_* \mu_*$; moreover, when $p_k > 0$ for all $k$, the topological
support $\mathrm{supp}(\mu_*)$ equals $G(h)$. -/
theorem theorem_3_9 {N M : ℕ} [NeZero N] (S : FIFSetup N M) (hN : 2 ≤ N)
    {p : Fin N → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : Fin N, p k = 1) :
    (S.graphInvariantMeasure hN hp0 hp1) S.graphᶜ = 0 ∧
      IsIFSInvariantMeasure S.W p (S.graphInvariantMeasure hN hp0 hp1) ∧
      ((∀ k, 0 < p k) → (S.graphInvariantMeasure hN hp0 hp1).support = S.graph) ∧
      ∀ ν : Measure (ℝ × EuclideanSpace ℝ (Fin M)),
        ν S.graphᶜ = 0 → IsIFSInvariantMeasure S.W p ν →
          ν = S.graphInvariantMeasure hN hp0 hp1 := by
  let _ : MeasurableSpace S.shearedSpace := borel S.shearedSpace
  have _ : BorelSpace S.shearedSpace := ⟨rfl⟩
  have hce : Topology.IsClosedEmbedding S.shearedToProd := S.isClosedEmbedding_shearedToProd
  have hme : MeasurableEmbedding S.shearedToProd := hce.measurableEmbedding
  let μ_sh : Measure S.shearedSpace := (theorem_3_9_sheared S hN hp0 hp1).choose
  have hsh_spec :
      (IsIFSInvariantMeasure S.shearedW p μ_sh ∧ μ_sh S.shearedGraphᶜ = 0 ∧
        ((∀ k, 0 < p k) → μ_sh.support = S.shearedGraph)) ∧
      ∀ y : Measure S.shearedSpace,
        (IsIFSInvariantMeasure S.shearedW p y ∧ y S.shearedGraphᶜ = 0 ∧
          ((∀ k, 0 < p k) → y.support = S.shearedGraph)) → y = μ_sh :=
    (theorem_3_9_sheared S hN hp0 hp1).choose_spec
  obtain ⟨⟨hμ_sh_inv, hμ_sh_compl, hμ_sh_supp⟩, hμ_sh_uniq⟩ := hsh_spec
  let μStar : Measure (ℝ × EuclideanSpace ℝ (Fin M)) := S.graphInvariantMeasure hN hp0 hp1
  have hμ_eq_map : μStar = μ_sh.map S.shearedToProd := rfl
  have hgraph_meas : MeasurableSet S.graph :=
    (graphOn_Icc_compact S.continuousOn_h).isClosed.measurableSet
  have hμ_compl : μStar S.graphᶜ = 0 := by
    rw [hμ_eq_map, Measure.map_apply hme.measurable hgraph_meas.compl,
      ← S.image_shearedToProd_shearedGraph, preimage_compl, hme.injective.preimage_image]
    exact hμ_sh_compl
  have hgraph_sub_dom : S.graph ⊆ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))) :=
    fun _ hp ↦ ⟨(Set.mem_graphOn.mp hp).1, trivial⟩
  have hμ_inv : IsIFSInvariantMeasure S.W p μStar := by
    obtain ⟨hprob_sh, _, _, heq_sh⟩ := isIFSInvariantMeasure_iff.mp hμ_sh_inv
    have hprob_μ : IsProbabilityMeasure μStar := by
      rw [hμ_eq_map]
      exact (Measure.isProbabilityMeasure_map_iff hme.measurable.aemeasurable).mpr hprob_sh
    rw [isIFSInvariantMeasure_iff]
    refine ⟨hprob_μ, hp0, hp1, ?_⟩
    have hdom_compl : μStar (S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))))ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hgraph_sub_dom) hμ_compl
    have hmap_k : ∀ k : Fin N, μStar.map (S.W k) = (μ_sh.map (S.shearedW k)).map S.shearedToProd :=
      fun k ↦ by
        have hWk_aem : AEMeasurable (S.W k) (μ_sh.map S.shearedToProd) :=
          S.aemeasurable_W_of_compl_domain_zero k hdom_compl
        have hshk_meas : Measurable (S.shearedW k) :=
          ((S.isHyperbolicIFSWith_shearedW hN).lipschitzWith k).continuous.measurable
        rw [hμ_eq_map, hWk_aem.map_map_of_aemeasurable hme.measurable.aemeasurable]
        exact (Measure.map_map hme.measurable hshk_meas).symm
    ext A hA
    have hcon := congrArg (fun (m : Measure S.shearedSpace) ↦ m (S.shearedToProd ⁻¹' A)) heq_sh
    rw [finset_sum_measure_apply] at hcon
    change (μ_sh.map S.shearedToProd) A = _
    rw [Measure.map_apply hme.measurable hA, hcon, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_apply, hmap_k k, Measure.map_apply hme.measurable hA]
  have hμ_supp : (∀ k, 0 < p k) → μStar.support = S.graph := fun hp_pos ↦ by
    rw [hμ_eq_map, support_map_of_isClosedEmbedding hce, hμ_sh_supp hp_pos,
      S.image_shearedToProd_shearedGraph]
  refine ⟨hμ_compl, hμ_inv, hμ_supp, fun ν hν_compl hν_inv ↦ ?_⟩
  obtain ⟨hν_prob, _, _, hν_eq⟩ := isIFSInvariantMeasure_iff.mp hν_inv
  have hν_dom_compl : ν (Set.range S.shearedToProd)ᶜ = 0 := by
    rw [S.range_shearedToProd]
    exact measure_mono_null (compl_subset_compl.mpr hgraph_sub_dom) hν_compl
  let ν_sh : Measure S.shearedSpace := ν.comap S.shearedToProd
  have hν_sh_map : ν_sh.map S.shearedToProd = ν := by
    ext A hA
    rw [Measure.map_apply hme.measurable hA]
    change ν.comap S.shearedToProd (S.shearedToProd ⁻¹' A) = ν A
    rw [hme.comap_apply, image_preimage_eq_inter_range]
    have hadd := measure_inter_add_sdiff A hme.measurableSet_range (μ := ν)
    rw [measure_mono_null (fun x (hx : x ∈ A \ Set.range S.shearedToProd) ↦ hx.2) hν_dom_compl,
      add_zero] at hadd
    exact hadd
  have hν_sh_prob : IsProbabilityMeasure ν_sh := ⟨by
    change ν.comap S.shearedToProd univ = 1
    rw [hme.comap_apply, image_univ]
    have hadd := measure_add_measure_compl hme.measurableSet_range (μ := ν)
    rw [hν_dom_compl, add_zero, measure_univ] at hadd
    exact hadd⟩
  have hν_sh_inv : IsIFSInvariantMeasure S.shearedW p ν_sh := by
    rw [isIFSInvariantMeasure_iff]
    refine ⟨hν_sh_prob, hp0, hp1, ?_⟩
    ext B hB
    have himgB_meas : MeasurableSet (S.shearedToProd '' B) := hme.measurableSet_image.mpr hB
    have hcon := congrArg (fun (m : Measure _) ↦ m (S.shearedToProd '' B)) hν_eq
    rw [finset_sum_measure_apply] at hcon
    change ν.comap S.shearedToProd B = _
    rw [hme.comap_apply, hcon, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hshk_meas : Measurable (S.shearedW k) :=
      ((S.isHyperbolicIFSWith_shearedW hN).lipschitzWith k).continuous.measurable
    have hdom_compl_ν : ν (S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))))ᶜ = 0 := by
      rwa [← S.range_shearedToProd]
    have hWk_aem : AEMeasurable (S.W k) ν := S.aemeasurable_W_of_compl_domain_zero k hdom_compl_ν
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply_of_aemeasurable hWk_aem himgB_meas,
      Measure.map_apply hshk_meas hB]
    congr 1
    change ν (S.W k ⁻¹' (S.shearedToProd '' B)) =
      ν.comap S.shearedToProd (S.shearedW k ⁻¹' B)
    rw [hme.comap_apply]
    have himg_eq : S.shearedToProd '' (S.shearedW k ⁻¹' B) =
        S.W k ⁻¹' (S.shearedToProd '' B) ∩ Set.range S.shearedToProd := by
      ext y
      constructor
      · rintro ⟨q, hqB, rfl⟩
        exact ⟨⟨S.shearedW k q, hqB, rfl⟩, ⟨q, rfl⟩⟩
      · rintro ⟨⟨q', hq'B, hWq'⟩, ⟨q, rfl⟩⟩
        refine ⟨q, ?_, rfl⟩
        have hqq' : S.shearedW k q = q' := hme.injective hWq'.symm
        simpa [hqq'] using hq'B
    rw [himg_eq]
    have hadd := measure_inter_add_sdiff (S.W k ⁻¹' (S.shearedToProd '' B))
      hme.measurableSet_range (μ := ν)
    rw [measure_mono_null
      (fun x (hx : x ∈ S.W k ⁻¹' (S.shearedToProd '' B) \ Set.range S.shearedToProd) ↦ hx.2)
      hν_dom_compl, add_zero] at hadd
    exact hadd.symm
  have hν_sh_eq : ν_sh = μ_sh := by
    have _ : Nonempty (Icc (S.x 0) (S.x (Fin.last N))) :=
      ⟨⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le⟩⟩
    exact (existsUnique_isIFSInvariantMeasure (S.isHyperbolicIFSWith_shearedW hN) hp0 hp1).unique
      hν_sh_inv hμ_sh_inv
  rw [← hν_sh_map, hν_sh_eq, ← hμ_eq_map]

/-- **Counterexample to $\mathrm{supp}(\mu_*) = G(h)$ at boundary probability weights**:
when $N \ge 2$ and $p_0 = 1$ ($p_k = 0$ for $k \ne 0$), the unique invariant Borel probability
measure concentrated on $G(h)$ is the Dirac mass $\delta_{(x_0, \mathbf{y}_0)}$, whose topological
support $\{(x_0, \mathbf{y}_0)\}$ is strictly smaller than $G(h)$. -/
theorem theorem_3_9_support_counterexample {N M : ℕ} [NeZero N] (S : FIFSetup N M) (hN : 2 ≤ N) :
    let p : Fin N → ℝ := fun k ↦ if k = 0 then 1 else 0
    ∃ hp0 : ∀ k, 0 ≤ p k, ∃ hp1 : ∑ k : Fin N, p k = 1,
      S.graphInvariantMeasure hN hp0 hp1 = Measure.dirac (S.x 0, S.y 0) ∧
        (S.graphInvariantMeasure hN hp0 hp1).support ≠ S.graph := by
  intro p
  have hp0 : ∀ k : Fin N, 0 ≤ p k := fun k ↦ by dsimp [p]; split_ifs <;> norm_num
  have hp1 : ∑ k : Fin N, p k = 1 := by simp [p]
  let pt0 : ℝ × EuclideanSpace ℝ (Fin M) := (S.x 0, S.y 0)
  have hpt0_graph : pt0 ∈ S.graph :=
    Set.mem_graphOn.mpr ⟨left_mem_Icc.mpr S.x_zero_lt_last.le, S.h_node 0⟩
  have hgraph_meas : MeasurableSet S.graph :=
    (graphOn_Icc_compact S.continuousOn_h).isClosed.measurableSet
  have hdirac_compl : (Measure.dirac pt0) S.graphᶜ = 0 := by
    rw [Measure.dirac_apply' pt0 hgraph_meas.compl]
    simp [hpt0_graph]
  have hW0_pt0 : S.W 0 pt0 = pt0 := Prod.ext (S.P_zero 0) (S.hq_join.left_eq 0)
  have hdirac_inv : IsIFSInvariantMeasure S.W p (Measure.dirac pt0) := by
    rw [isIFSInvariantMeasure_iff]
    refine ⟨Measure.dirac.isProbabilityMeasure, hp0, hp1, ?_⟩
    ext A hA
    rw [finset_sum_measure_apply, Finset.sum_eq_single (0 : Fin N)
      (fun k _ hk0 ↦ by simp [p, hk0]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
    have hdom_compl : (Measure.dirac pt0)
        (S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))))ᶜ = 0 :=
      measure_mono_null
        (compl_subset_compl.mpr fun _ hp ↦ ⟨(Set.mem_graphOn.mp hp).1, trivial⟩) hdirac_compl
    have hW0_aem : AEMeasurable (S.W 0) (Measure.dirac pt0) :=
      S.aemeasurable_W_of_compl_domain_zero 0 hdom_compl
    simp only [p, ↓reduceIte, ENNReal.ofReal_one, one_smul,
      Measure.map_apply_of_aemeasurable hW0_aem hA]
    by_cases hmem : pt0 ∈ A
    · have h1 : (Measure.dirac pt0) A = 1 := by simp [Measure.dirac_apply' pt0 hA, hmem]
      have hsub : ({pt0} : Set _) ⊆ S.W 0 ⁻¹' A := by
        rw [singleton_subset_iff, mem_preimage, hW0_pt0]; exact hmem
      have hge1 : (1 : ℝ≥0∞) ≤ (Measure.dirac pt0) (S.W 0 ⁻¹' A) := by
        calc (1 : ℝ≥0∞) = (Measure.dirac pt0) {pt0} := by
              rw [Measure.dirac_apply' pt0 isClosed_singleton.measurableSet]; simp
          _ ≤ (Measure.dirac pt0) (S.W 0 ⁻¹' A) := measure_mono hsub
      rw [h1]
      exact le_antisymm hge1 prob_le_one
    · have h0 : (Measure.dirac pt0) A = 0 := by simp [Measure.dirac_apply' pt0 hA, hmem]
      have hsub : S.W 0 ⁻¹' A ⊆ ({pt0} : Set _)ᶜ := fun x hx hxp ↦ by
        rw [mem_singleton_iff] at hxp; subst hxp
        rw [mem_preimage, hW0_pt0] at hx; exact hmem hx
      have hcompl0 : (Measure.dirac pt0) ({pt0} : Set _)ᶜ = 0 := by
        rw [Measure.dirac_apply' pt0 isClosed_singleton.measurableSet.compl]; simp
      rw [h0, measure_mono_null hsub hcompl0]
  have hdirac_eq : S.graphInvariantMeasure hN hp0 hp1 = Measure.dirac pt0 :=
    ((theorem_3_9 S hN hp0 hp1).2.2.2 (Measure.dirac pt0) hdirac_compl hdirac_inv).symm
  refine ⟨hp0, hp1, hdirac_eq, fun hsupp_eq ↦ ?_⟩
  rw [hdirac_eq] at hsupp_eq
  have hptN_graph : (S.x (Fin.last N), S.y (Fin.last N)) ∈ S.graph :=
    Set.mem_graphOn.mpr ⟨right_mem_Icc.mpr S.x_zero_lt_last.le, S.h_node (Fin.last N)⟩
  have hptN_supp : (S.x (Fin.last N), S.y (Fin.last N)) ∈ (Measure.dirac pt0).support :=
    hsupp_eq.symm ▸ hptN_graph
  have hsub_pt0 : (Measure.dirac pt0).support ⊆ {pt0} := by
    rw [Measure.support_eq_sInter]
    exact sInter_subset_of_mem ⟨isClosed_singleton, by
      rw [Measure.dirac_apply' pt0 isClosed_singleton.measurableSet.compl]; simp⟩
  have heq_x : S.x (Fin.last N) = S.x 0 :=
    congrArg Prod.fst (mem_singleton_iff.mp (hsub_pt0 hptN_supp))
  exact S.x_zero_lt_last.ne heq_x.symm

end InvariantMeasures

/-! ### Hausdorff Dimension Upper Bounds and Lyapunov Dimension of Invariant Measures -/

section MeasureDimensionBounds

/-- **Upper Hausdorff dimension bound for $\mu_*$**: under the hypotheses of `theorem_3_6`, for any
probability vector $p$ and any Borel probability measure $\mu_*$ concentrated on $G(h)$
($\mu_*(G(h)^c) = 0$), both the lower and upper Hausdorff dimensions of $\mu_*$ are bounded above
by $R$ where $\sum_{k=0}^{N-1} C_k^R = 1$. -/
theorem theorem_3_10 {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {c C : Fin N → ℝ} (hc0 : ∀ k, 0 < c k) (hcC : ∀ k, c k ≤ C k) (hC1 : ∀ k, C k < 1)
    (hlo : ∀ k : Fin N, ∀ p ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
      ∀ q ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
        c k * dist p q ≤ dist (S.W k p) (S.W k q))
    (hhi : ∀ k : Fin N, ∀ p ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
      ∀ q ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
        dist (S.W k p) (S.W k q) ≤ C k * dist p q)
    {R : ℝ} (hR : ∑ k : Fin N, (C k) ^ R = 1)
    {p : Fin N → ℝ} {μ : Measure (ℝ × EuclideanSpace ℝ (Fin M))}
    (hμ_compl : μ S.graphᶜ = 0) (hμ_inv : IsIFSInvariantMeasure S.W p μ) :
    lowerMeasureHausdorffDim μ ≤ upperMeasureHausdorffDim μ ∧
      upperMeasureHausdorffDim μ ≤ ENNReal.ofReal R := by
  have _ : IsProbabilityMeasure μ := (isIFSInvariantMeasure_iff.mp hμ_inv).1
  have hc1 : ∀ k, c k < 1 := fun k ↦ (hcC k).trans_lt (hC1 k)
  have hr : ∑ k : Fin N, (c k) ^ similarityDim c = 1 := sum_rpow_similarityDim_eq_one hc0 hc1
  have hup_G : dimH S.graph ≤ ENNReal.ofReal R :=
    (theorem_3_6 S hc0 hcC hC1 hlo hhi hr hR).2
  exact ⟨lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim (IsProbabilityMeasure.ne_zero μ),
    (upperMeasureHausdorffDim_le_of_compl_eq_zero hμ_compl).trans hup_G⟩

/-- **Counterexample to the lower bound $r \le \dim_{\mathrm{H}}(\mu_*)$ at $p_0 = 1$**:
whenever the branch maps satisfy the contraction bounds of `theorem_3_6`, choosing $p_0 = 1$
($p_k = 0$ for $k \ne 0$) yields $0 < r$ while $\underline{\dim}_{\mathrm{H}}(\mu_*) =
\overline{\dim}_{\mathrm{H}}(\mu_*) = 0 < r$. -/
theorem theorem_3_10_lower_counterexample {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {c C : Fin N → ℝ} (hc0 : ∀ k, 0 < c k) (hcC : ∀ k, c k ≤ C k) (hC1 : ∀ k, C k < 1)
    (hhi : ∀ k : Fin N, ∀ p ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
      ∀ q ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
        dist (S.W k p) (S.W k q) ≤ C k * dist p q)
    {r : ℝ} (hr : ∑ k : Fin N, (c k) ^ r = 1) :
    let p : Fin N → ℝ := fun k ↦ if k = 0 then 1 else 0
    ∃ (hN : 2 ≤ N) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : Fin N, p k = 1),
      lowerMeasureHausdorffDim (S.graphInvariantMeasure hN hp0 hp1) = 0 ∧
        upperMeasureHausdorffDim (S.graphInvariantMeasure hN hp0 hp1) = 0 ∧
        upperMeasureHausdorffDim (S.graphInvariantMeasure hN hp0 hp1) < ENNReal.ofReal r := by
  intro p
  have hN : 2 ≤ N := two_le_of_branch_contraction S hC1 hhi
  obtain ⟨hp0, hp1, hdirac_eq, _⟩ := theorem_3_9_support_counterexample S hN
  have hc1 : ∀ k, c k < 1 := fun k ↦ (hcC k).trans_lt (hC1 k)
  have hr_pos : 0 < r := pos_of_sum_rpow_eq_one_of_two_le hN hc0 hc1 hr
  let pt0 : ℝ × EuclideanSpace ℝ (Fin M) := (S.x 0, S.y 0)
  have hcompl_pt0 : (Measure.dirac pt0) ({pt0} : Set (ℝ × EuclideanSpace ℝ (Fin M)))ᶜ = 0 := by
    rw [Measure.dirac_apply' pt0 isClosed_singleton.measurableSet.compl]; simp
  have hup0 : upperMeasureHausdorffDim (Measure.dirac pt0) = 0 :=
    le_antisymm ((upperMeasureHausdorffDim_le_of_compl_eq_zero hcompl_pt0).trans_eq
      (dimH_singleton pt0)) zero_le
  have hlo0 : lowerMeasureHausdorffDim (Measure.dirac pt0) = 0 :=
    le_antisymm ((lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim
      (IsProbabilityMeasure.ne_zero (Measure.dirac pt0))).trans_eq hup0) zero_le
  refine ⟨hN, hp0, hp1, ?_, ?_, ?_⟩
  · simpa only [hdirac_eq] using hlo0
  · simpa only [hdirac_eq] using hup0
  · rw [hdirac_eq, hup0]
    exact ENNReal.ofReal_pos.mpr hr_pos

/-- **Entropy-to-Lyapunov dimension upper bound on a general complete metric space**: for any
finite contracting IFS on a complete Borel metric space $X$ with Lipschitz ratios $C_i \in (0, 1)$,
probability weights $p$, and invariant Borel probability measure $\mu$ satisfying
`Dynamics.IsIFSInvariantMeasure w p μ`, we have
$\underline{\dim}_{\mathrm{H}}(\mu) \le \overline{\dim}_{\mathrm{H}}(\mu) \le
\mathrm{ifsLyapunovDim}(p, C) = (\sum_i p_i \log p_i) / (\sum_i p_i \log C_i)$. -/
theorem theorem_dimM_general {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {C : ι → ℝ}
    (hC0 : ∀ i, 0 < C i) (hC1 : ∀ i, C i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (C i)) (w i)) {p : ι → ℝ}
    {μ : Measure X} (hμ : IsIFSInvariantMeasure w p μ) :
    lowerMeasureHausdorffDim μ ≤ upperMeasureHausdorffDim μ ∧
      upperMeasureHausdorffDim μ ≤ ENNReal.ofReal (ifsLyapunovDim p C) ∧
      ifsLyapunovDim p C = (∑ i : ι, p i * Real.log (p i)) / (∑ i : ι, p i * Real.log (C i)) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨hμ_prob, hp0, hp1, _⟩ := isIFSInvariantMeasure_iff.mp hμ
  let r₀ : ℝ≥0 := Finset.univ.sup fun i : ι ↦ Real.toNNReal (C i)
  have hw : IsHyperbolicIFSWith r₀ w := by
    rw [isHyperbolicIFSWith_iff]
    refine ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun i _ ↦
      Real.toNNReal_lt_one.mpr (hC1 i), fun i ↦
      (hlip i).weaken (Finset.le_sup (f := fun j : ι ↦ Real.toNNReal (C j)) (Finset.mem_univ i))⟩
  let K : Set X := (hw.isHyperbolicIFS.attractor : Set X)
  have hK_comp : IsCompact K := hw.isHyperbolicIFS.attractor.isCompact
  have hK_ne : K.Nonempty := hw.isHyperbolicIFS.attractor.nonempty
  have hK_eq : (⋃ i : ι, w i '' K) = K := iUnion_image_attractor hw.isHyperbolicIFS
  obtain ⟨π, hπ_meas, _, hπ_app, hdim_map⟩ :=
    measureHausdorffDim_pushforward_bernoulli_le hC0 hC1 hlip hK_comp hK_ne hK_eq hp0 hp1
  let P : Measure (ℕ → ι) := bernoulliSymMeasure p
  have hP_prob : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (bernoulliSymMeasure p)
    rw [bernoulliSymMeasure_def]
    have : IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) := ⟨by
      rw [finset_sum_measure_apply]
      simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩
    infer_instance
  let μ₀ : Measure X := P.map π
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hπ_meas.aemeasurable).mpr hP_prob
  have hμ₀_inv : IsIFSInvariantMeasure w p μ₀ := by
    rw [isIFSInvariantMeasure_iff]
    refine ⟨hμ₀_prob, hp0, hp1, ?_⟩
    have hP_eq := bernoulliSymMeasure_eq_sum_map_seqPrepend hp0 hp1
    ext A hA
    rw [show μ₀ A = P (π ⁻¹' A) from Measure.map_apply hπ_meas hA,
      show P (π ⁻¹' A) = (∑ i : ι, ENNReal.ofReal (p i) • P.map (seqPrepend i)) (π ⁻¹' A) from
        congrArg (fun (m : Measure (ℕ → ι)) ↦ m _) hP_eq,
      finset_sum_measure_apply, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_meas : Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) :=
      measurable_pi_iff.mpr fun n ↦ by
        cases n with
        | zero => simp only [seqPrepend_zero]; exact measurable_const
        | succ k => simp only [seqPrepend_succ]; exact measurable_pi_apply k
    have hwi_meas : Measurable (w i) := (hlip i).continuous.measurable
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply hi_meas (hπ_meas hA), Measure.map_apply hwi_meas hA,
      show μ₀ (w i ⁻¹' A) = P (π ⁻¹' (w i ⁻¹' A)) from Measure.map_apply hπ_meas (hwi_meas hA)]
    congr 2; ext ω
    have hprep := hπ_app [i] ω
    rw [seqAppendWord_cons, seqAppendWord_nil, wordMap_singleton] at hprep
    simp [hprep]
  have hμ_eq : μ = μ₀ :=
    (existsUnique_isIFSInvariantMeasure hw hp0 hp1).unique hμ hμ₀_inv
  have hlyap_eq :
      ifsLyapunovDim p C = (∑ i : ι, p i * Real.log (p i)) / (∑ i : ι, p i * Real.log (C i)) := by
    rw [ifsLyapunovDim_def, ifsShannonEntropy_def, ifsLyapunovExponent_def, neg_div_neg_eq]
  refine ⟨lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim (IsProbabilityMeasure.ne_zero μ),
    ?_, hlyap_eq⟩
  rw [upperMeasureHausdorffDim_eq_measureHausdorffDim μ, hμ_eq]
  exact hdim_map

/-- **Entropy-to-Lyapunov Hausdorff dimension bound for $\mu_*$ on $G(h)$**: if each FIF branch map
$W_k$ satisfies $\mathrm{dist}(W_k(p), W_k(q)) \le C_k\,\mathrm{dist}(p, q)$ on
$J \times \mathbb{R}^M$ with $0 < C_k < 1$, then for any probability vector $p$ and the invariant
Borel probability measure $\mu_*$ concentrated on $G(h)$,
$\overline{\dim}_{\mathrm{H}}(\mu_*) \le (\sum_{k=0}^{N-1} p_k \log p_k) /
(\sum_{k=0}^{N-1} p_k \log C_k)$. -/
theorem theorem_dimM {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {C : Fin N → ℝ} (hC0 : ∀ k, 0 < C k) (hC1 : ∀ k, C k < 1)
    (hhi : ∀ k : Fin N, ∀ p ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
      ∀ q ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
        dist (S.W k p) (S.W k q) ≤ C k * dist p q)
    {p : Fin N → ℝ} {μ : Measure (ℝ × EuclideanSpace ℝ (Fin M))}
    (hμ_compl : μ S.graphᶜ = 0) (hμ_inv : IsIFSInvariantMeasure S.W p μ) :
    lowerMeasureHausdorffDim μ ≤ upperMeasureHausdorffDim μ ∧
      upperMeasureHausdorffDim μ ≤ ENNReal.ofReal (ifsLyapunovDim p C) ∧
      upperMeasureHausdorffDim μ ≤
        ENNReal.ofReal ((∑ k : Fin N, p k * Real.log (p k)) /
          (∑ k : Fin N, p k * Real.log (C k))) := by
  have _ : CompleteSpace (Icc (S.x 0) (S.x (Fin.last N))) := isClosed_Icc.completeSpace_coe
  have _ : Nonempty (Icc (S.x 0) (S.x (Fin.last N))) :=
    ⟨⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le⟩⟩
  obtain ⟨_, hp0, hp1, _⟩ := isIFSInvariantMeasure_iff.mp hμ_inv
  have hN2 : 2 ≤ N := two_le_of_branch_contraction S hC1 hhi
  let subEmb : Icc (S.x 0) (S.x (Fin.last N)) × EuclideanSpace ℝ (Fin M) →
      ℝ × EuclideanSpace ℝ (Fin M) := fun q ↦ (q.1.1, q.2)
  have hisom : Isometry subEmb := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hme_sub : MeasurableEmbedding subEmb := hisom.isClosedEmbedding.measurableEmbedding
  have hlip_dom : ∀ k : Fin N, LipschitzWith (Real.toNNReal (C k)) (S.domainW k) := fun k ↦
    LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
      rw [Real.coe_toNNReal _ (hC0 k).le]
      exact hhi k (subEmb q₁) ⟨q₁.1.2, trivial⟩ (subEmb q₂) ⟨q₂.1.2, trivial⟩
  let r₀ : ℝ≥0 := Finset.univ.sup fun k : Fin N ↦ Real.toNNReal (C k)
  have hw_dom : IsHyperbolicIFSWith r₀ S.domainW := by
    rw [isHyperbolicIFSWith_iff]
    refine ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun k _ ↦
      Real.toNNReal_lt_one.mpr (hC1 k), fun k ↦
      (hlip_dom k).weaken
        (Finset.le_sup (f := fun j : Fin N ↦ Real.toNNReal (C j)) (Finset.mem_univ k))⟩
  obtain ⟨μ_dom, hμ_dom_inv, _⟩ := existsUnique_isIFSInvariantMeasure hw_dom hp0 hp1
  have hμ_dom_compl : μ_dom (hw_dom.attractor : Set _)ᶜ = 0 :=
    measure_compl_attractor_eq_zero hw_dom hμ_dom_inv
  let μ_push : Measure (ℝ × EuclideanSpace ℝ (Fin M)) := μ_dom.map subEmb
  have himg_graph : subEmb '' S.domainGraph = S.graph := by
    ext ⟨t, z⟩
    change (t, z) ∈ subEmb '' S.domainGraph ↔ (t, z) ∈ Set.graphOn S.h S.domain
    simp only [mem_image, mem_univ, true_and, FIFSetup.domainGraph_def, subEmb, Prod.mk.injEq,
      Set.mem_graphOn]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl, rfl⟩; exact ⟨s.2, rfl⟩
    · rintro ⟨ht, rfl⟩; exact ⟨(⟨t, ht⟩, S.h t), ⟨⟨t, ht⟩, rfl⟩, rfl, rfl⟩
  have hattr_dom : (hw_dom.attractor : Set _) = S.domainGraph := by
    have _ : CompactSpace (Icc (S.x 0) (S.x (Fin.last N))) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    have hK_comp : IsCompact S.domainGraph :=
      isCompact_univ.image
        (continuous_id.prodMk (S.continuousOn_h.comp_continuous continuous_subtype_val fun t ↦ t.2))
    have hK_ne : S.domainGraph.Nonempty :=
      ⟨(⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le⟩, S.h (S.x 0)),
        ⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le⟩, trivial, rfl⟩
    let K_nc : TopologicalSpace.NonemptyCompacts _ := ⟨⟨S.domainGraph, hK_comp⟩, hK_ne⟩
    have hK_eq : (⋃ k : Fin N, S.domainW k '' (K_nc : Set _)) = (K_nc : Set _) := by
      apply hisom.injective.image_injective
      change subEmb '' (⋃ k : Fin N, S.domainW k '' S.domainGraph) = subEmb '' S.domainGraph
      rw [image_iUnion, himg_graph, ← S.iUnion_W_image_graph]
      refine iUnion_congr fun k ↦ ?_
      rw [← himg_graph, image_image, image_image]; rfl
    rw [hw_dom.attractor_eq, ← eq_attractor_of_iUnion_image_eq hw_dom.isHyperbolicIFS hK_eq]
    rfl
  have hpush_compl : μ_push S.graphᶜ = 0 := by
    have hgraph_meas : MeasurableSet S.graph :=
      (graphOn_Icc_compact S.continuousOn_h).isClosed.measurableSet
    change (μ_dom.map subEmb) S.graphᶜ = 0
    rw [Measure.map_apply hme_sub.measurable hgraph_meas.compl,
      ← himg_graph, preimage_compl, hme_sub.injective.preimage_image, ← hattr_dom]
    exact hμ_dom_compl
  have hpush_inv : IsIFSInvariantMeasure S.W p μ_push := by
    obtain ⟨hprob_d, _, _, heq_d⟩ := isIFSInvariantMeasure_iff.mp hμ_dom_inv
    have hprob_p : IsProbabilityMeasure μ_push :=
      (Measure.isProbabilityMeasure_map_iff hme_sub.measurable.aemeasurable).mpr hprob_d
    rw [isIFSInvariantMeasure_iff]
    refine ⟨hprob_p, hp0, hp1, ?_⟩
    have hdom_compl : μ_push (S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))))ᶜ = 0 :=
      measure_mono_null
        (compl_subset_compl.mpr fun _ hp ↦ ⟨(Set.mem_graphOn.mp hp).1, trivial⟩) hpush_compl
    have hmap_k : ∀ k : Fin N, μ_push.map (S.W k) = (μ_dom.map (S.domainW k)).map subEmb :=
      fun k ↦ by
        have hWk_aem : AEMeasurable (S.W k) (μ_dom.map subEmb) :=
          S.aemeasurable_W_of_compl_domain_zero k hdom_compl
        change (μ_dom.map subEmb).map (S.W k) = _
        rw [hWk_aem.map_map_of_aemeasurable hme_sub.measurable.aemeasurable]
        exact (Measure.map_map hme_sub.measurable (hlip_dom k).continuous.measurable).symm
    ext A hA
    have hcon := congrArg (fun (m : Measure _) ↦ m (subEmb ⁻¹' A)) heq_d
    rw [finset_sum_measure_apply] at hcon
    change (μ_dom.map subEmb) A = _
    rw [Measure.map_apply hme_sub.measurable hA, hcon, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_apply, hmap_k k, Measure.map_apply hme_sub.measurable hA]
  have hμ_eq_push : μ = μ_push := by
    have huniq := (theorem_3_9 S hN2 hp0 hp1).2.2.2
    exact (huniq μ hμ_compl hμ_inv).trans (huniq μ_push hpush_compl hpush_inv).symm
  obtain ⟨hlo_dom, hup_dom, hlyap_eq⟩ := theorem_dimM_general hC0 hC1 hlip_dom hμ_dom_inv
  have hup_map : upperMeasureHausdorffDim μ_push = upperMeasureHausdorffDim μ_dom :=
    upperMeasureHausdorffDim_map_of_biLipschitz
      hisom.antilipschitzWith hisom.lipschitzWith hme_sub μ_dom
  have hlo_map : lowerMeasureHausdorffDim μ_push = lowerMeasureHausdorffDim μ_dom :=
    lowerMeasureHausdorffDim_map_of_biLipschitz
      hisom.antilipschitzWith hisom.lipschitzWith hme_sub μ_dom
  rw [hμ_eq_push, hup_map, hlo_map]
  exact ⟨hlo_dom, hup_dom, hlyap_eq ▸ hup_dom⟩

/-- **Specialization of the Lyapunov dimension bound to `S.shearedSpace`**: for any vector-valued
FIF `S` with $N \ge 2$ (without any Lipschitz regularity assumption on the perturbations $q_k$) and
any probability vector $p$, the unique invariant Borel probability measure $\mu_{\mathrm{sh}}$ on
`S.shearedSpace` satisfies $\overline{\dim}_{\mathrm{H}}(\mu_{\mathrm{sh}}) \le
\mathrm{ifsLyapunovDim}(p, \max\{|a_k|, |\alpha_k|\})$. -/
theorem theorem_dimM_sheared {N M : ℕ} [NeZero N] (S : FIFSetup N M) (hN : 2 ≤ N)
    {p : Fin N → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : Fin N, p k = 1) :
    let _ : MeasurableSpace S.shearedSpace := borel S.shearedSpace
    let C : Fin N → ℝ := fun k ↦ max |S.a k| |S.α k|
    let μ_sh : Measure S.shearedSpace := (theorem_3_9_sheared S hN hp0 hp1).choose
    lowerMeasureHausdorffDim μ_sh ≤ upperMeasureHausdorffDim μ_sh ∧
      upperMeasureHausdorffDim μ_sh ≤ ENNReal.ofReal (ifsLyapunovDim p C) ∧
      ifsLyapunovDim p C = (∑ k : Fin N, p k * Real.log (p k)) /
        (∑ k : Fin N, p k * Real.log (C k)) := by
  let _ : MeasurableSpace S.shearedSpace := borel S.shearedSpace
  have _ : BorelSpace S.shearedSpace := ⟨rfl⟩
  have _ : Nonempty (Icc (S.x 0) (S.x (Fin.last N))) :=
    ⟨⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le⟩⟩
  let C : Fin N → ℝ := fun k ↦ max |S.a k| |S.α k|
  have hC0 : ∀ k : Fin N, 0 < C k := fun k ↦
    (abs_pos.mpr (S.a_pos k).ne').trans_le (le_max_left _ _)
  have hC1 : ∀ k : Fin N, C k < 1 := fun k ↦
    max_lt (by rw [abs_of_pos (S.a_pos k)]; exact S.a_lt_one hN k) (S.hα_contr.abs_lt_one k)
  have hlip : ∀ k : Fin N, LipschitzWith (Real.toNNReal (C k)) (S.shearedW k) :=
    fun k ↦ (S.theorem_W_K hN k).2
  have hμ_inv : IsIFSInvariantMeasure S.shearedW p (theorem_3_9_sheared S hN hp0 hp1).choose :=
    (theorem_3_9_sheared S hN hp0 hp1).choose_spec.1.1
  exact theorem_dimM_general hC0 hC1 hlip hμ_inv

/-- **Counterexample to $r \le \dim_{\mathrm{H}}(\mu_*)$ with strictly positive weights**:
there exists a concrete two-branch vector-valued `FIFSetup 2 2` with $c_k = C_k = 1/2$ ($r = R =
1$) and strictly positive probability vector $p = (15/16, 1/16)$ ($p_k > 0$ for all $k$, so
$\mathrm{supp}(\mu_*) = G(h)$) for which $\overline{\dim}_{\mathrm{H}}(\mu_*) < r$. -/
theorem theorem_3_10_lower_counterexample_pos_weights :
    ∃ (S : FIFSetup 2 2) (c C : Fin 2 → ℝ) (p : Fin 2 → ℝ),
      (∀ k, 0 < c k) ∧ (∀ k, c k ≤ C k) ∧ (∀ k, C k < 1) ∧
      (∀ k : Fin 2, ∀ q₁ ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ q₂ ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))),
          c k * dist q₁ q₂ ≤ dist (S.W k q₁) (S.W k q₂)) ∧
      (∀ k : Fin 2, ∀ q₁ ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ q₂ ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))),
          dist (S.W k q₁) (S.W k q₂) ≤ C k * dist q₁ q₂) ∧
      ∑ k : Fin 2, (c k) ^ (1 : ℝ) = 1 ∧
      (∀ k, 0 < p k) ∧
      ∃ hp0 : ∀ k, 0 ≤ p k, ∃ hp1 : ∑ k : Fin 2, p k = 1,
        (S.graphInvariantMeasure le_rfl hp0 hp1).support = S.graph ∧
          upperMeasureHausdorffDim (S.graphInvariantMeasure le_rfl hp0 hp1) <
            ENNReal.ofReal (1 : ℝ) := by
  let S : FIFSetup 2 2 :=
    { x := fun i ↦ (i.1 : ℝ)
      y := fun _ ↦ 0
      α := fun _ ↦ 1 / 2
      q := fun _ _ ↦ 0
      hx_strict := fun i j hij ↦ Nat.cast_lt.mpr (Fin.lt_def.mp hij)
      hα_contr := by
        rw [isRBVerticallyContractive_iff]
        intro i; norm_num
      hq_cont := fun _ ↦ continuousOn_const
      hq_join := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩ }
  let c : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let C : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let p : Fin 2 → ℝ := ![15 / 16, 1 / 16]
  have hscale_half : ∀ k : Fin 2, fifScaleCoeff S.x k = 1 / 2 := fun k ↦ by
    rw [fifScaleCoeff_apply]; fin_cases k <;> norm_num [S]
  have hdist_W : ∀ k : Fin 2, ∀ q₁ q₂ : ℝ × EuclideanSpace ℝ (Fin 2),
      dist (S.W k q₁) (S.W k q₂) = (1 / 2) * dist q₁ q₂ := fun k q₁ q₂ ↦ by
    have h1 : dist (S.P k q₁.1) (S.P k q₂.1) = (1 / 2) * dist q₁.1 q₂.1 := by
      change dist (fifSubMap S.x k q₁.1) (fifSubMap S.x k q₂.1) = (1 / 2) * dist q₁.1 q₂.1
      rw [dist_fifSubMap S.hx_strict k q₁.1 q₂.1, hscale_half k]
    have h2 : dist (S.F k q₁.1 q₁.2) (S.F k q₂.1 q₂.2) = (1 / 2) * dist q₁.2 q₂.2 := by
      change dist ((1 / 2 : ℝ) • q₁.2 + 0) ((1 / 2 : ℝ) • q₂.2 + 0) = (1 / 2) * dist q₁.2 q₂.2
      rw [add_zero, add_zero, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    change max (dist (S.P k q₁.1) (S.P k q₂.1)) (dist (S.F k q₁.1 q₁.2) (S.F k q₂.1 q₂.2)) =
      (1 / 2) * max (dist q₁.1 q₂.1) (dist q₁.2 q₂.2)
    rw [h1, h2, ← mul_max_of_nonneg _ _ (by norm_num)]
  have hc0 : ∀ k : Fin 2, 0 < c k := fun _ ↦ by norm_num [c]
  have hcC : ∀ k : Fin 2, c k ≤ C k := fun _ ↦ le_rfl
  have hC1 : ∀ k : Fin 2, C k < 1 := fun _ ↦ by norm_num [C]
  have hp_pos : ∀ k : Fin 2, 0 < p k := fun k ↦ by fin_cases k <;> norm_num [p]
  have hp0 : ∀ k : Fin 2, 0 ≤ p k := fun k ↦ (hp_pos k).le
  have hp1 : ∑ k : Fin 2, p k = 1 := by simp [Fin.sum_univ_two, p]; norm_num
  refine ⟨S, c, C, p, hc0, hcC, hC1,
    fun k q₁ _ q₂ _ ↦ (hdist_W k q₁ q₂).symm.le,
    fun k q₁ _ q₂ _ ↦ (hdist_W k q₁ q₂).le,
    by norm_num [Fin.sum_univ_two, c],
    hp_pos, hp0, hp1, (theorem_3_9 S le_rfl hp0 hp1).2.2.1 hp_pos, ?_⟩
  obtain ⟨hμ_compl, hμ_inv, _, _⟩ := theorem_3_9 S le_rfl hp0 hp1
  have hup := (theorem_dimM S hc0 hC1 (fun k q₁ _ q₂ _ ↦ (hdist_W k q₁ q₂).le) hμ_compl hμ_inv).2.1
  have hlyap_lt : ifsLyapunovDim p C < 1 := by
    have hlog2_gt : 1 / 2 < Real.log 2 := by
      have h := Real.log_lt_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      rw [one_div, Real.log_inv] at h
      linarith
    have hlog16_15 : Real.log (16 / 15 : ℝ) ≤ 1 / 15 := by
      have h := Real.log_le_sub_one_of_pos (x := (16 / 15 : ℝ)) (by norm_num)
      linarith
    have hent_le : ifsShannonEntropy p ≤ 1 / 16 + (1 / 4) * Real.log 2 := by
      rw [ifsShannonEntropy_def, Fin.sum_univ_two]
      have h0 : p 0 = 15 / 16 := rfl
      have h1 : p 1 = 1 / 16 := rfl
      rw [h0, h1]
      have hlog_a : Real.log (15 / 16 : ℝ) = -Real.log (16 / 15 : ℝ) := by
        rw [show (15 / 16 : ℝ) = (16 / 15 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hlog_b : Real.log (1 / 16 : ℝ) = -(4 * Real.log 2) := by
        rw [one_div, Real.log_inv, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      rw [hlog_a, hlog_b]
      linarith
    have hexp_eq : ifsLyapunovExponent p C = Real.log 2 := by
      rw [ifsLyapunovExponent_def, Fin.sum_univ_two]
      have h0 : p 0 = 15 / 16 := rfl
      have h1 : p 1 = 1 / 16 := rfl
      rw [h0, h1]
      dsimp [C]; rw [one_div, Real.log_inv]; ring
    rw [ifsLyapunovDim_def, hexp_eq, div_lt_one (by linarith)]
    linarith
  exact hup.trans_lt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlyap_lt)

end MeasureDimensionBounds

end Papers.arxiv_2205_00892
