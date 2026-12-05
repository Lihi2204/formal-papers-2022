module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James G Ronan, "Markov Kernels in Optimal
   Transport via Extending c-Cyclic Monotonicity", arXiv:2210.03776 (v1),
   https://arxiv.org/abs/2210.03776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2210_03776.BackgroundAndAC
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.OptimalTransport.Duality.SchachermayerTeichmann
import TauCeti.MeasureTheory.OptimalTransport.Finite.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Discrete Optimal Transport and Stochastic Matrices

This module formalizes Subsection 4.1 ("Discrete Optimal Transport and Stochastic Matrices") of
James G. Ronan, *Markov Kernels in Optimal Transport via Extending $c$-Cyclic Monotonicity*
(`arXiv:2210.03776v1`), under standard Lean axioms.

Given probability mass functions $\mu$ and $\nu$ on finite spaces and a transportation matrix
$\gamma \in \Pi(\mu, \nu)$, the marginalization equations $\mu_i = \sum_j \gamma_{i,j}$ and
$\nu_j = \sum_i \gamma_{i,j}$ express as the matrix-vector identities $\gamma \mathbf{1} = \mu$ and
$\mathbf{1}^T \gamma = \nu^T$, and any row or column corresponding to a zero marginal mass vanishes
identically. Normalizing columns by $\nu_j$ yields the column-stochastic matrix
$S_{i,j} = \gamma_{i,j} / \nu_j$ satisfying $S \nu = \mu$, while normalizing rows by $\mu_i$ yields
the row-stochastic matrix $\tilde{S}_{i,j} = \gamma_{i,j} / \mu_i$ satisfying
$\mu \tilde{S} = \nu$ unconditionally by support vanishing.

When $\eta$ is supported within the support of $\mu$ (which holds for every $\eta$ whenever $\mu$
is everywhere positive, in which case $\mathrm{d}\eta / \mathrm{d}\mu$ is bounded by the reciprocal
of the minimum entry of $\mu$), pushing $\eta$ through $\tilde{S}$ produces the target distribution
$\zeta = \eta \tilde{S}$ and the reweighted coupling $\omega_{i,j} = (\gamma_{i,j} / \mu_i) \eta_i$.
We identify the associated product measure of $\omega$ with the measure-theoretic Radon–Nikodym
reweighting `pushedCoupling` from Section 3 and deduce that $\omega$ inherits optimality from
$\gamma$.

## Main declarations

* `Papers.arxiv_2210_03776.toRealMatrix`,
  `Papers.arxiv_2210_03776.mulVec_toRealMatrix_one`, and
  `Papers.arxiv_2210_03776.vecMul_one_toRealMatrix`: real matrix representation of a finite
  transportation matrix and its marginalization identities $\gamma \mathbf{1} = \mu$ and
  $\mathbf{1}^T \gamma = \nu^T$, together with zero-row/zero-column vanishing and finite
  optimality / $c$-cyclic monotonicity equivalences.
* `Papers.arxiv_2210_03776.colStochMatrix`,
  `Papers.arxiv_2210_03776.sum_colStochMatrix_col`, and
  `Papers.arxiv_2210_03776.mulVec_colStochMatrix`: column-normalized matrix
  $S_{i,j} = \gamma_{i,j} / \nu_j$, column-stochasticity when $\nu$ has nonzero entries, and the
  unconditional identity $S \nu = \mu$.
* `Papers.arxiv_2210_03776.rowStochMatrix`,
  `Papers.arxiv_2210_03776.sum_rowStochMatrix_row`, and
  `Papers.arxiv_2210_03776.vecMul_rowStochMatrix`: row-normalized matrix
  $\tilde{S}_{i,j} = \gamma_{i,j} / \mu_i$, row-stochasticity on the support of $\mu$, and the
  unconditional row-vector pushforward identity $\mu \tilde{S} = \nu$.
* `Papers.arxiv_2210_03776.toMeasure_absolutelyContinuous_iff`,
  `Papers.arxiv_2210_03776.toReal_rnDeriv_toMeasure_apply`,
  `Papers.arxiv_2210_03776.minMass`, and
  `Papers.arxiv_2210_03776.div_toReal_le_inv_minMass`: discrete absolute continuity, explicit
  Radon–Nikodym density $f(i) = \eta_i / \mu_i$, and uniform upper bound by
  $(\min_k \mu_k)^{-1}$ when $\mu$ is strictly positive everywhere.
* `Papers.arxiv_2210_03776.discretePushedPMF`,
  `Papers.arxiv_2210_03776.discretePushedMatrix`,
  `Papers.arxiv_2210_03776.toMeasure_discretePushedMatrix_eq_pushedCoupling`, and
  `Papers.arxiv_2210_03776.isOptimalCoupling_discretePushedMatrix`: pushed target distribution
  $\zeta = \eta \tilde{S}$, discrete Radon–Nikodym coupling
  $\omega_{i,j} = (\gamma_{i,j} / \mu_i) \eta_i$, exact agreement with `pushedCoupling`, and
  inheritance of optimality.

## Source correspondence

* Subsection 4.1, lines 290–298 and Equation `(eq:marginalization)` — `toRealMatrix`,
  `sum_toRealMatrix_row`, `sum_toRealMatrix_col`, `mulVec_toRealMatrix_one`,
  `vecMul_one_toRealMatrix`, `isOptimalCoupling_toPMF_toMeasure_iff_forall_cost_le`,
  `forall_cost_le_iff_isCyclicallyMonotone_support`.
* Subsection 4.1, lines 299 and 316–318 — `transportMatrix_apply_eq_zero_of_row_eq_zero`,
  `transportMatrix_apply_eq_zero_of_col_eq_zero`, `toRealMatrix_apply_eq_zero_of_row_eq_zero`,
  `toRealMatrix_apply_eq_zero_of_col_eq_zero`.
* Subsection 4.1, lines 299–313, Equation `(eq:stochmatrix)`, and Equation
  `(eq:stochcomputation)` — `colStochMatrix`, `sum_colStochMatrix_col_of_ne_zero`,
  `sum_colStochMatrix_col`, `mulVec_colStochMatrix`.
* Subsection 4.1, lines 314–322 — `rowStochMatrix`, `sum_rowStochMatrix_row_of_ne_zero`,
  `sum_rowStochMatrix_row`, `vecMul_rowStochMatrix`, `toMeasure_absolutelyContinuous_iff`,
  `measure_absolutelyContinuous_toMeasure_of_forall_ne_zero`,
  `toMeasure_absolutelyContinuous_of_forall_ne_zero`, `rnDeriv_toMeasure_apply`, `minMass`,
  `div_toReal_le_inv_minMass`, `toReal_rnDeriv_le_inv_minMass`.
* Subsection 4.1, lines 323–330 and Equation `(eq:discreteRNcoupling)` — `discretePushedPMF`,
  `toReal_discretePushedPMF`, `discretePushedMatrix`, `toRealFun_discretePushedMatrix`,
  `toMeasure_discretePushedMatrix_eq_pushedCoupling`, `isOptimalCoupling_discretePushedMatrix`,
  `isOptimalCoupling_discretePushedMatrix_of_forall_ne_zero`,
  `forall_cost_le_discretePushedMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2210_03776

/-! ### Marginalization Identities, Support Vanishing, and Finite Optimality -/

/-- Real matrix representation `γ_{i,j}` of a finite transportation matrix
`γ : TauCeti.TransportMatrix μ ν`. -/
def toRealMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ γ.toRealFun (i, j)

/-- Characteristic formula for `toRealMatrix`. -/
theorem toRealMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) :
    toRealMatrix γ = Matrix.of fun i j ↦ γ.toRealFun (i, j) := by
  rfl

/-- Entrywise evaluation of `toRealMatrix`. -/
@[simp, grind =]
theorem toRealMatrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (i : ι) (j : κ) :
    toRealMatrix γ i j = γ.toRealFun (i, j) := by
  rfl

/-- Every entry of `toRealMatrix γ` is nonnegative. -/
theorem toRealMatrix_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (i : ι) (j : κ) :
    0 ≤ toRealMatrix γ i j :=
  γ.toRealFun_nonneg (i, j)

/-- Each row sum of `toRealMatrix γ` equals the corresponding real source mass `(μ i).toReal`. -/
theorem sum_toRealMatrix_row {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (i : ι) :
    ∑ j, toRealMatrix γ i j = (μ i).toReal :=
  γ.sum_toRealFun_row i

/-- Each column sum of `toRealMatrix γ` equals the corresponding real target mass `(ν j).toReal`. -/
theorem sum_toRealMatrix_col {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (j : κ) :
    ∑ i, toRealMatrix γ i j = (ν j).toReal :=
  γ.sum_toRealFun_col j

/-- Right matrix-vector marginalization identity `γ 𝟙 = μ` for a finite transportation matrix. -/
@[simp]
theorem mulVec_toRealMatrix_one {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) :
    Matrix.mulVec (toRealMatrix γ) 1 = fun i ↦ (μ i).toReal := by
  ext i
  simp only [Matrix.mulVec, dotProduct, toRealMatrix_apply, Pi.one_apply, mul_one,
    γ.sum_toRealFun_row]

/-- Left vector-matrix marginalization identity `𝟙ᵀ γ = νᵀ` for a finite transportation matrix. -/
@[simp]
theorem vecMul_one_toRealMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) :
    Matrix.vecMul 1 (toRealMatrix γ) = fun j ↦ (ν j).toReal := by
  ext j
  simp only [Matrix.vecMul, dotProduct, toRealMatrix_apply, Pi.one_apply, one_mul,
    γ.sum_toRealFun_col]

/-- If the source distribution assigns zero mass to `i`, then the entire `i`-th row of `γ` is
zero. -/
theorem transportMatrix_apply_eq_zero_of_row_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) {i : ι} (hμ : μ i = 0) (j : κ) :
    γ i j = 0 :=
  nonpos_iff_eq_zero.1 (hμ ▸ γ.apply_le_row i j)

/-- If the target distribution assigns zero mass to `j`, then the entire `j`-th column of `γ` is
zero. -/
theorem transportMatrix_apply_eq_zero_of_col_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) {j : κ} (hν : ν j = 0) (i : ι) :
    γ i j = 0 :=
  nonpos_iff_eq_zero.1 (hν ▸ γ.apply_le_col i j)

/-- Real entrywise vanishing of a row of `toRealMatrix γ` when `μ i = 0`. -/
theorem toRealMatrix_apply_eq_zero_of_row_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) {i : ι} (hμ : μ i = 0) (j : κ) :
    toRealMatrix γ i j = 0 := by
  simp [transportMatrix_apply_eq_zero_of_row_eq_zero γ hμ j]

/-- Real entrywise vanishing of a column of `toRealMatrix γ` when `ν j = 0`. -/
theorem toRealMatrix_apply_eq_zero_of_col_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) {j : κ} (hν : ν j = 0) (i : ι) :
    toRealMatrix γ i j = 0 := by
  simp [transportMatrix_apply_eq_zero_of_col_eq_zero γ hν i]

/-- Every probability mass function on a finite space with measurable singletons defines a measure
in `ProbWithMoment cX` for any marginal function `cX : ι → ℝ`. -/
theorem toMeasure_mem_probWithMoment {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : PMF ι) (cX : ι → ℝ) :
    μ.toMeasure ∈ ProbWithMoment cX := by
  rw [mem_probWithMoment_iff]
  exact ⟨inferInstance, Integrable.of_finite⟩

/-- For a nonnegative real cost on finite spaces with measurable singletons, `ENNReal.ofReal` of
the matrix cost `γ.cost c` equals `kantorovichFunctional c γ.toPMF.toMeasure`. -/
theorem ofReal_cost_eq_kantorovichFunctional {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν)
    {c : ι × κ → ℝ} (hc_nn : ∀ z, 0 ≤ c z) :
    ENNReal.ofReal (γ.cost c) = kantorovichFunctional c γ.toPMF.toMeasure := by
  rw [γ.cost_eq_integral c]
  exact ofReal_integral_eq_kantorovichFunctional hc_nn Integrable.of_finite

/-- Measure-level optimality of `γ.toPMF.toMeasure` for `ennrealCost c` (with `c ≥ 0`) is
equivalent to minimizing the linear-programming cost `B.cost c` over all
`B : TauCeti.TransportMatrix μ ν`. -/
theorem isOptimalCoupling_toPMF_toMeasure_iff_forall_cost_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν)
    {c : ι × κ → ℝ} (hc_nn : ∀ z, 0 ≤ c z) :
    TauCeti.IsOptimalCoupling (ennrealCost c) γ.toPMF.toMeasure μ.toMeasure ν.toMeasure ↔
      ∀ B : TauCeti.TransportMatrix μ ν, γ.cost c ≤ B.cost c := by
  rw [TauCeti.isOptimalCoupling_iff]
  refine ⟨fun ⟨_, hle⟩ B ↦ ?_, fun hmin ↦ ⟨γ.isCoupling_toPMF_toMeasure, fun π hπ ↦ ?_⟩⟩
  · have hB_nn : 0 ≤ B.cost c := by
      rw [B.cost_def]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hc_nn q) (B.toRealFun_nonneg q)
    have hcost_le : kantorovichFunctional c γ.toPMF.toMeasure ≤
        kantorovichFunctional c B.toPMF.toMeasure := by
      rw [kantorovichFunctional_def, kantorovichFunctional_def]
      exact hle B.toPMF.toMeasure B.isCoupling_toPMF_toMeasure
    rw [← ofReal_cost_eq_kantorovichFunctional γ hc_nn,
      ← ofReal_cost_eq_kantorovichFunctional B hc_nn,
      ENNReal.ofReal_le_ofReal_iff hB_nn] at hcost_le
    exact hcost_le
  · obtain ⟨B, rfl⟩ := hπ.exists_transportMatrix
    rw [← kantorovichFunctional_def, ← kantorovichFunctional_def,
      ← ofReal_cost_eq_kantorovichFunctional γ hc_nn,
      ← ofReal_cost_eq_kantorovichFunctional B hc_nn]
    exact ENNReal.ofReal_le_ofReal (hmin B)

/-- A finite transportation matrix `γ` minimizes `B.cost c` among all plans in
`TauCeti.TransportMatrix μ ν` if and only if its support `γ.toPMF.support` is `c`-cyclically
monotone. -/
theorem forall_cost_le_iff_isCyclicallyMonotone_support {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) (c : ι × κ → ℝ) :
    (∀ B : TauCeti.TransportMatrix μ ν, γ.cost c ≤ B.cost c) ↔
      TauCeti.IsCyclicallyMonotone c γ.toPMF.support := by
  let a : ℝ := ∑ q : ι × κ, |c q|
  let c' : ι × κ → ℝ := fun q ↦ c q + a
  have hc'_nn : ∀ q, 0 ≤ c' q := fun q ↦ by
    have hle : |c q| ≤ a :=
      Finset.single_le_sum (f := fun z ↦ |c z|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
    linarith [neg_abs_le (c q)]
  have hcost_iff : (∀ B : TauCeti.TransportMatrix μ ν, γ.cost c ≤ B.cost c) ↔
      (∀ B : TauCeti.TransportMatrix μ ν, γ.cost c' ≤ B.cost c') := by
    refine forall_congr' fun B ↦ ?_
    simp [c', TauCeti.TransportMatrix.cost_add_const]
  have hcm_iff : TauCeti.IsCyclicallyMonotone c γ.toPMF.support ↔
      TauCeti.IsCyclicallyMonotone c' γ.toPMF.support := by
    have hfun : c' = fun q ↦ c q + a + (0 : ℝ) := by ext q; simp [c']
    rw [hfun]
    exact (TauCeti.isCyclicallyMonotone_add_add_iff c (fun _ ↦ a) (fun _ ↦ 0)).symm
  rw [hcost_iff, hcm_iff]
  refine ⟨fun hmin ↦ (TauCeti.isCyclicallyMonotone_ofReal_iff hc'_nn).1
    (γ.isCyclicallyMonotone_toPMF_support_of_forall_cost_le c' hc'_nn hmin), fun hcm ↦ ?_⟩
  let _ : TopologicalSpace ι := ⊥
  let _ : TopologicalSpace κ := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have : DiscreteTopology κ := ⟨rfl⟩
  let _ : MeasurableSpace ι := borel ι
  let _ : MeasurableSpace κ := borel κ
  have : BorelSpace ι := ⟨rfl⟩
  have : BorelSpace κ := ⟨rfl⟩
  have hmeas : Measurable (ennrealCost c') :=
    measurable_ennrealCost continuous_of_discreteTopology.measurable
  have hcm_enn : TauCeti.IsCyclicallyMonotone (ennrealCost c') γ.toPMF.support := by
    rw [ennrealCost_def]
    exact (TauCeti.isCyclicallyMonotone_ofReal_iff hc'_nn).2 hcm
  have hae : ∀ᵐ z ∂γ.toPMF.toMeasure, z ∈ γ.toPMF.support := by
    rw [ae_iff, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply_eq_zero_iff]
    exact disjoint_compl_right
  have hopt : TauCeti.IsOptimalCoupling (ennrealCost c') γ.toPMF.toMeasure
      μ.toMeasure ν.toMeasure :=
    γ.isCoupling_toPMF_toMeasure.isOptimalCoupling_of_isCyclicallyMonotone hmeas
      (ennrealCost_ne_top c') hcm_enn hae
  exact (isOptimalCoupling_toPMF_toMeasure_iff_forall_cost_le γ hc'_nn).1 hopt

/-! ### Column-Stochastic Matrix $S_{i,j} = \gamma_{i,j} / \nu_j$ -/

/-- Column-normalized matrix `S_{i,j} = γ_{i,j} / ν_j` associated with a finite transportation
matrix `γ`. -/
def colStochMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ γ.toRealFun (i, j) / (ν j).toReal

/-- Characteristic formula for `colStochMatrix`. -/
theorem colStochMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) :
    colStochMatrix γ = Matrix.of fun i j ↦ γ.toRealFun (i, j) / (ν j).toReal := by
  rfl

/-- Entrywise evaluation of `colStochMatrix`. -/
@[simp, grind =]
theorem colStochMatrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (i : ι) (j : κ) :
    colStochMatrix γ i j = γ.toRealFun (i, j) / (ν j).toReal := by
  rfl

/-- Every entry of `colStochMatrix γ` is nonnegative. -/
theorem colStochMatrix_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (i : ι) (j : κ) :
    0 ≤ colStochMatrix γ i j :=
  div_nonneg (γ.toRealFun_nonneg (i, j)) ENNReal.toReal_nonneg

/-- Every entry of `colStochMatrix γ` is at most `1`. -/
theorem colStochMatrix_le_one {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (i : ι) (j : κ) :
    colStochMatrix γ i j ≤ 1 := by
  rw [colStochMatrix_apply]
  by_cases hν : ν j = 0
  · simp [hν]
  · have hpos : 0 < (ν j).toReal := ENNReal.toReal_pos hν (ν.apply_ne_top j)
    exact (div_le_one hpos).2
      (TauCeti.le_toReal_snd_of_mem_realPlans γ.toRealFun_mem_realPlans (i, j))

/-- Columns of `colStochMatrix γ` at zero-mass target indices vanish identically. -/
theorem colStochMatrix_apply_eq_zero_of_col_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) {j : κ} (hν : ν j = 0) (i : ι) :
    colStochMatrix γ i j = 0 := by
  simp [hν]

/-- For any target index `j` with `ν j ≠ 0`, the `j`-th column of `colStochMatrix γ` sums to `1`. -/
theorem sum_colStochMatrix_col_of_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι}
    {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) {j : κ} (hν : ν j ≠ 0) :
    ∑ i, colStochMatrix γ i j = 1 := by
  have hν_real : (ν j).toReal ≠ 0 := (ENNReal.toReal_pos hν (ν.apply_ne_top j)).ne'
  calc
    ∑ i, colStochMatrix γ i j = ∑ i, γ.toRealFun (i, j) / (ν j).toReal := rfl
    _ = (∑ i, γ.toRealFun (i, j)) / (ν j).toReal := (Finset.sum_div _ _ _).symm
    _ = (ν j).toReal / (ν j).toReal := by rw [γ.sum_toRealFun_col j]
    _ = 1 := div_self hν_real

/-- When `ν` has all nonzero entries, every column of `colStochMatrix γ` sums to `1`, so
`colStochMatrix γ` is column-stochastic. -/
theorem sum_colStochMatrix_col {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (hν : ∀ j, ν j ≠ 0) (j : κ) :
    ∑ i, colStochMatrix γ i j = 1 :=
  sum_colStochMatrix_col_of_ne_zero γ (hν j)

/-- Left multiplication of `colStochMatrix γ` by the all-ones vector equals `1` when `ν` is
everywhere nonzero. -/
theorem vecMul_one_colStochMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (hν : ∀ j, ν j ≠ 0) :
    Matrix.vecMul 1 (colStochMatrix γ) = 1 := by
  ext j
  simpa [Matrix.vecMul, dotProduct] using sum_colStochMatrix_col γ hν j

/-- Right matrix-vector identity `S ν = μ`: multiplying `colStochMatrix γ` on the right by the real
probability vector `ν` recovers `μ`, unconditionally (even if some entries of `ν` vanish, since the
corresponding columns of `γ` vanish). -/
@[simp]
theorem mulVec_colStochMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) :
    Matrix.mulVec (colStochMatrix γ) (fun j ↦ (ν j).toReal) = fun i ↦ (μ i).toReal := by
  ext i
  simp only [Matrix.mulVec, dotProduct, colStochMatrix_apply]
  have hterm : ∀ j, (γ.toRealFun (i, j) / (ν j).toReal) * (ν j).toReal = γ.toRealFun (i, j) := by
    intro j
    by_cases hν : ν j = 0
    · simp [hν, transportMatrix_apply_eq_zero_of_col_eq_zero γ hν i]
    · exact div_mul_cancel₀ _ (ENNReal.toReal_pos hν (ν.apply_ne_top j)).ne'
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, γ.sum_toRealFun_row i]

/-! ### Row-Stochastic Matrix $\tilde{S}_{i,j} = \gamma_{i,j} / \mu_i$ and RN Density Bound -/

/-- Row-normalized matrix `S̃_{i,j} = γ_{i,j} / μ_i` associated with a finite transportation
matrix `γ`. -/
def rowStochMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ γ.toRealFun (i, j) / (μ i).toReal

/-- Characteristic formula for `rowStochMatrix`. -/
theorem rowStochMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) :
    rowStochMatrix γ = Matrix.of fun i j ↦ γ.toRealFun (i, j) / (μ i).toReal := by
  rfl

/-- Entrywise evaluation of `rowStochMatrix`. -/
@[simp, grind =]
theorem rowStochMatrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (i : ι) (j : κ) :
    rowStochMatrix γ i j = γ.toRealFun (i, j) / (μ i).toReal := by
  rfl

/-- Every entry of `rowStochMatrix γ` is nonnegative. -/
theorem rowStochMatrix_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (i : ι) (j : κ) :
    0 ≤ rowStochMatrix γ i j :=
  div_nonneg (γ.toRealFun_nonneg (i, j)) ENNReal.toReal_nonneg

/-- Every entry of `rowStochMatrix γ` is at most `1`. -/
theorem rowStochMatrix_le_one {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (i : ι) (j : κ) :
    rowStochMatrix γ i j ≤ 1 := by
  rw [rowStochMatrix_apply]
  by_cases hμ : μ i = 0
  · simp [hμ]
  · have hpos : 0 < (μ i).toReal := ENNReal.toReal_pos hμ (μ.apply_ne_top i)
    exact (div_le_one hpos).2
      (TauCeti.le_toReal_fst_of_mem_realPlans γ.toRealFun_mem_realPlans (i, j))

/-- Rows of `rowStochMatrix γ` at zero-mass source indices vanish identically. -/
theorem rowStochMatrix_apply_eq_zero_of_row_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) {i : ι} (hμ : μ i = 0) (j : κ) :
    rowStochMatrix γ i j = 0 := by
  simp [hμ]

/-- For any source index `i` with `μ i ≠ 0`, the `i`-th row of `rowStochMatrix γ` sums to `1`. -/
theorem sum_rowStochMatrix_row_of_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι}
    {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) {i : ι} (hμ : μ i ≠ 0) :
    ∑ j, rowStochMatrix γ i j = 1 := by
  have hμ_real : (μ i).toReal ≠ 0 := (ENNReal.toReal_pos hμ (μ.apply_ne_top i)).ne'
  calc
    ∑ j, rowStochMatrix γ i j = ∑ j, γ.toRealFun (i, j) / (μ i).toReal := rfl
    _ = (∑ j, γ.toRealFun (i, j)) / (μ i).toReal := (Finset.sum_div _ _ _).symm
    _ = (μ i).toReal / (μ i).toReal := by rw [γ.sum_toRealFun_row i]
    _ = 1 := div_self hμ_real

/-- When `μ` has all nonzero entries, every row of `rowStochMatrix γ` sums to `1`, so
`rowStochMatrix γ` is row-stochastic. -/
theorem sum_rowStochMatrix_row {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (hμ : ∀ i, μ i ≠ 0) (i : ι) :
    ∑ j, rowStochMatrix γ i j = 1 :=
  sum_rowStochMatrix_row_of_ne_zero γ (hμ i)

/-- Right multiplication of `rowStochMatrix γ` by the all-ones vector equals `1` when `μ` is
everywhere nonzero. -/
theorem mulVec_rowStochMatrix_one {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (hμ : ∀ i, μ i ≠ 0) :
    Matrix.mulVec (rowStochMatrix γ) 1 = 1 := by
  ext i
  simpa [Matrix.mulVec, dotProduct] using sum_rowStochMatrix_row γ hμ i

/-- Left vector-matrix identity `μ S̃ = ν`: multiplying `rowStochMatrix γ` on the left by the real
row vector `μ` recovers `ν`, unconditionally (even when `μ` has zero entries, since the
corresponding rows of `γ` vanish). -/
@[simp]
theorem vecMul_rowStochMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) :
    Matrix.vecMul (fun i ↦ (μ i).toReal) (rowStochMatrix γ) = fun j ↦ (ν j).toReal := by
  ext j
  simp only [Matrix.vecMul, dotProduct, rowStochMatrix_apply]
  have hterm : ∀ i, (μ i).toReal * (γ.toRealFun (i, j) / (μ i).toReal) = γ.toRealFun (i, j) := by
    intro i
    by_cases hμ : μ i = 0
    · simp [hμ, transportMatrix_apply_eq_zero_of_row_eq_zero γ hμ j]
    · exact mul_div_cancel₀ _ (ENNReal.toReal_pos hμ (μ.apply_ne_top i)).ne'
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, γ.sum_toRealFun_col j]

/-- On a measurable space with measurable singletons, `η.toMeasure ≪ μ.toMeasure` holds if and
only if every zero-mass point of `μ` also has zero mass under `η`. -/
theorem toMeasure_absolutelyContinuous_iff {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ η : PMF ι} :
    η.toMeasure ≪ μ.toMeasure ↔ ∀ i, μ i = 0 → η i = 0 := by
  refine ⟨fun h i hμi ↦ ?_, fun hsupp s hs ↦ ?_⟩
  · rw [← η.toMeasure_apply_singleton i (measurableSet_singleton i)]
    apply h
    rw [μ.toMeasure_apply_singleton i (measurableSet_singleton i)]
    exact hμi
  · rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply_eq_zero_iff] at hs ⊢
    exact hs.mono_left fun i hi ↦ mt (hsupp i) hi

/-- If a `PMF` `μ` is strictly positive everywhere (`∀ i, μ i ≠ 0`), then every measure on the same
space is absolutely continuous with respect to `μ.toMeasure`. -/
theorem measure_absolutelyContinuous_toMeasure_of_forall_ne_zero {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : PMF ι} (hμ : ∀ i, μ i ≠ 0) (ρ : Measure ι) :
    ρ ≪ μ.toMeasure := by
  intro s hs
  rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply_eq_zero_iff] at hs
  have hempty : s = ∅ := eq_empty_iff_forall_notMem.2 fun i hi ↦ hs.le_bot ⟨hμ i, hi⟩
  simp [hempty]

/-- If `μ` has all nonzero entries, then `η.toMeasure ≪ μ.toMeasure` for every `η : PMF ι`. -/
theorem toMeasure_absolutelyContinuous_of_forall_ne_zero {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : PMF ι} (hμ : ∀ i, μ i ≠ 0) (η : PMF ι) :
    η.toMeasure ≪ μ.toMeasure :=
  measure_absolutelyContinuous_toMeasure_of_forall_ne_zero hμ η.toMeasure

private theorem lintegral_pmf_toMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : PMF α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂p.toMeasure = ∑ a, p a * f a := by
  have hp_eq : p.toMeasure = Measure.sum fun a : α ↦ p a • Measure.dirac a := by
    ext s hs
    rw [p.toMeasure_apply hs, Measure.sum_apply _ hs]
    refine tsum_congr fun a ↦ ?_
    classical
    simp [Measure.dirac_apply' a hs, Set.indicator_apply]
  rw [hp_eq, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' a hf]

private theorem withDensity_div_eq_toMeasure {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ η : PMF ι} (hsupp : ∀ i, μ i = 0 → η i = 0) :
    μ.toMeasure.withDensity (fun i ↦ η i / μ i) = η.toMeasure := by
  let _ := Fintype.ofFinite ι
  have hf_meas : Measurable (fun i ↦ η i / μ i) := Measurable.of_discrete
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_pmf_toMeasure μ (hf_meas.indicator hs), η.toMeasure_apply hs, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  classical
  by_cases his : i ∈ s
  · simp only [Set.indicator_of_mem his]
    by_cases hμi : μ i = 0
    · simp [hμi, hsupp i hμi]
    · exact ENNReal.mul_div_cancel hμi (μ.apply_ne_top i)
  · simp [Set.indicator_of_notMem his]

/-- On a finite discrete measurable space, when `η` is supported within `μ.support`, the
Radon–Nikodym derivative `η.toMeasure.rnDeriv μ.toMeasure` agrees `μ.toMeasure`-almost everywhere
with `fun i ↦ η i / μ i`. -/
theorem rnDeriv_toMeasure_ae_eq {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ η : PMF ι} (hsupp : ∀ i, μ i = 0 → η i = 0) :
    η.toMeasure.rnDeriv μ.toMeasure =ᵐ[μ.toMeasure] fun i ↦ η i / μ i := by
  have hf_meas : Measurable (fun i ↦ η i / μ i) := Measurable.of_discrete
  conv_lhs => rw [← withDensity_div_eq_toMeasure hsupp]
  exact Measure.rnDeriv_withDensity μ.toMeasure hf_meas

/-- At every point `i` where `μ i ≠ 0` (under support dominance `∀ k, μ k = 0 → η k = 0`), the
Radon–Nikodym derivative `(dη/dμ)(i)` equals `η i / μ i`. -/
theorem rnDeriv_toMeasure_apply {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ η : PMF ι} (hsupp : ∀ k, μ k = 0 → η k = 0) {i : ι}
    (hμi : μ i ≠ 0) :
    η.toMeasure.rnDeriv μ.toMeasure i = η i / μ i := by
  have hae := rnDeriv_toMeasure_ae_eq hsupp
  rw [Filter.EventuallyEq, ae_iff, PMF.toMeasure_apply_eq_toOuterMeasure,
    PMF.toOuterMeasure_apply_eq_zero_iff] at hae
  by_contra hne
  exact hae.le_bot ⟨hμi, hne⟩

/-- Real evaluation `(dη/dμ)(i) = η_i / μ_i` at every point `i` with `μ i ≠ 0` when `η` is
supported within `μ.support`. -/
theorem toReal_rnDeriv_toMeasure_apply {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ η : PMF ι} (hsupp : ∀ k, μ k = 0 → η k = 0) {i : ι}
    (hμi : μ i ≠ 0) :
    (η.toMeasure.rnDeriv μ.toMeasure i).toReal = (η i).toReal / (μ i).toReal := by
  rw [rnDeriv_toMeasure_apply hsupp hμi, ENNReal.toReal_div]

/-- Minimum real probability mass `min_k μ_k` of a probability mass function on a finite type (using
the nonemptiness of `ι` guaranteed by `μ.support_nonempty`). -/
def minMass {ι : Type*} [Fintype ι] (μ : PMF ι) : ℝ :=
  Finset.univ.inf' (@Finset.univ_nonempty ι _ μ.support_nonempty.nonempty) fun k ↦ (μ k).toReal

/-- Characteristic formula for `minMass`. -/
theorem minMass_def {ι : Type*} [Fintype ι] (μ : PMF ι) :
    minMass μ =
      Finset.univ.inf' (@Finset.univ_nonempty ι _ μ.support_nonempty.nonempty)
        fun k ↦ (μ k).toReal := by
  rfl

/-- Agreement of `minMass μ` with `Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (μ k).toReal)`. -/
@[simp, grind =]
theorem minMass_apply {ι : Type*} [Fintype ι] [Nonempty ι] (μ : PMF ι) :
    minMass μ = Finset.univ.inf' Finset.univ_nonempty fun k ↦ (μ k).toReal := by
  rfl

/-- `minMass μ` bounds every entry `(μ i).toReal` from below. -/
theorem minMass_le {ι : Type*} [Fintype ι] (μ : PMF ι) (i : ι) :
    minMass μ ≤ (μ i).toReal :=
  Finset.inf'_le (fun k ↦ (μ k).toReal) (Finset.mem_univ i)

/-- When `μ` has all nonzero entries, its minimum real entry `minMass μ` is strictly positive. -/
theorem minMass_pos {ι : Type*} [Fintype ι] {μ : PMF ι} (hμ : ∀ i, μ i ≠ 0) :
    0 < minMass μ :=
  (Finset.lt_inf'_iff _).2 fun k _ ↦ ENNReal.toReal_pos (hμ k) (μ.apply_ne_top k)

/-- Explicit `Finset.univ.inf'` positivity when `μ` has all nonzero entries. -/
theorem inf'_toReal_pos {ι : Type*} [Fintype ι] [Nonempty ι] {μ : PMF ι} (hμ : ∀ i, μ i ≠ 0) :
    0 < Finset.univ.inf' Finset.univ_nonempty fun k ↦ (μ k).toReal :=
  minMass_pos hμ

/-- When `μ` has all nonzero entries, every ratio `(η i).toReal / (μ i).toReal` is bounded above by
`(minMass μ)⁻¹`. -/
theorem div_toReal_le_inv_minMass {ι : Type*} [Fintype ι] {μ : PMF ι} (hμ : ∀ i, μ i ≠ 0)
    (η : PMF ι) (i : ι) :
    (η i).toReal / (μ i).toReal ≤ (minMass μ)⁻¹ := by
  have hmin_pos : 0 < minMass μ := minMass_pos hμ
  have hη_le : (η i).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (η.coe_le_one i)
  calc
    (η i).toReal / (μ i).toReal ≤ 1 / (μ i).toReal :=
      div_le_div_of_nonneg_right hη_le ENNReal.toReal_nonneg
    _ ≤ 1 / minMass μ := one_div_le_one_div_of_le hmin_pos (minMass_le μ i)
    _ = (minMass μ)⁻¹ := one_div (minMass μ)

/-- Explicit `Finset.univ.inf'` form of the pointwise density ratio bound when `μ` has all nonzero
entries. -/
theorem div_toReal_le_inv_inf' {ι : Type*} [Fintype ι] [Nonempty ι] {μ : PMF ι}
    (hμ : ∀ i, μ i ≠ 0) (η : PMF ι) (i : ι) :
    (η i).toReal / (μ i).toReal ≤
      (Finset.univ.inf' Finset.univ_nonempty fun k ↦ (μ k).toReal)⁻¹ :=
  div_toReal_le_inv_minMass hμ η i

/-- Measure-theoretic Radon–Nikodym bound: when `μ` has all nonzero entries,
`(η.toMeasure.rnDeriv μ.toMeasure i).toReal ≤ (minMass μ)⁻¹` at every point `i : ι`. -/
theorem toReal_rnDeriv_le_inv_minMass {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : PMF ι} (hμ : ∀ i, μ i ≠ 0) (η : PMF ι) (i : ι) :
    (η.toMeasure.rnDeriv μ.toMeasure i).toReal ≤ (minMass μ)⁻¹ := by
  rw [toReal_rnDeriv_toMeasure_apply (fun k hk ↦ absurd hk (hμ k)) (hμ i)]
  exact div_toReal_le_inv_minMass hμ η i

/-! ### Discrete Radon–Nikodym Pushed Coupling $\omega_{i,j} = (\gamma_{i,j} / \mu_i) \eta_i$ -/

private theorem sum_div_mul_row {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) (i : ι) :
    ∑ j, γ i j / μ i * η i = η i := by
  by_cases hμi : μ i = 0
  · simp [hμi, hsupp i hμi, transportMatrix_apply_eq_zero_of_row_eq_zero γ hμi]
  · simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, γ.row_sum i,
      ENNReal.mul_inv_cancel hμi (μ.apply_ne_top i), one_mul]

private theorem sum_sum_div_mul {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) :
    ∑ j, ∑ i, γ i j / μ i * η i = 1 := by
  rw [Finset.sum_comm]
  calc
    ∑ i, ∑ j, γ i j / μ i * η i = ∑ i, η i :=
      Finset.sum_congr rfl fun i _ ↦ sum_div_mul_row γ η hsupp i
    _ = 1 := by simpa only [tsum_fintype] using η.tsum_coe

private theorem div_mul_ne_top {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (i : ι) (j : κ) :
    γ i j / μ i * η i ≠ ⊤ := by
  by_cases hμi : μ i = 0
  · simp [transportMatrix_apply_eq_zero_of_row_eq_zero γ hμi j]
  · rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (γ.apply_ne_top i j) (ENNReal.inv_ne_top.2 hμi))
      (η.apply_ne_top i)

/-- Pushed target probability mass function `ζ := η S̃` obtained by sending `η` (with support
contained in `μ.support`) through a transportation matrix `γ : TauCeti.TransportMatrix μ ν`. -/
def discretePushedPMF {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) : PMF κ :=
  PMF.ofFintype (fun j ↦ ∑ i, γ i j / μ i * η i) (sum_sum_div_mul γ η hsupp)

/-- Characteristic function-level formula for `discretePushedPMF`. -/
theorem discretePushedPMF_def {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) :
    ⇑(discretePushedPMF γ η hsupp) = fun j ↦ ∑ i, γ i j / μ i * η i := by
  rfl

/-- Pointwise evaluation of `discretePushedPMF`. -/
@[simp, grind =]
theorem discretePushedPMF_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) (j : κ) :
    discretePushedPMF γ η hsupp j = ∑ i, γ i j / μ i * η i := by
  rfl

/-- Real probability weights of `discretePushedPMF γ η hsupp` equal the row-vector product
`η S̃ = Matrix.vecMul (fun i ↦ (η i).toReal) (rowStochMatrix γ)`. -/
theorem toReal_discretePushedPMF {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) :
    (fun j ↦ (discretePushedPMF γ η hsupp j).toReal) =
      Matrix.vecMul (fun i ↦ (η i).toReal) (rowStochMatrix γ) := by
  ext j
  rw [discretePushedPMF_apply, ENNReal.toReal_sum fun i _ ↦ div_mul_ne_top γ η i j]
  simp only [Matrix.vecMul, dotProduct, rowStochMatrix_apply,
    TauCeti.TransportMatrix.toRealFun_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, mul_comm]

/-- Pointwise real weight `(discretePushedPMF γ η hsupp j).toReal = (η S̃)_j`. -/
theorem toReal_discretePushedPMF_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι}
    {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0)
    (j : κ) :
    (discretePushedPMF γ η hsupp j).toReal =
      Matrix.vecMul (fun i ↦ (η i).toReal) (rowStochMatrix γ) j :=
  congrFun (toReal_discretePushedPMF γ η hsupp) j

/-- Reweighted discrete transportation matrix `ω_{i,j} = (γ_{i,j} / μ_i) η_i` coupling `η` to
`discretePushedPMF γ η hsupp`. -/
def discretePushedMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) :
    TauCeti.TransportMatrix η (discretePushedPMF γ η hsupp) where
  matrix i j := γ i j / μ i * η i
  row_sum i := sum_div_mul_row γ η hsupp i
  col_sum j := (discretePushedPMF_apply γ η hsupp j).symm

/-- Characteristic matrix formula for `discretePushedMatrix`. -/
theorem discretePushedMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) :
    (discretePushedMatrix γ η hsupp).matrix = fun i j ↦ γ i j / μ i * η i := by
  rfl

/-- Entrywise evaluation of `discretePushedMatrix`. -/
@[simp, grind =]
theorem discretePushedMatrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) (i : ι)
    (j : κ) :
    discretePushedMatrix γ η hsupp i j = γ i j / μ i * η i := by
  rfl

/-- Real entries of `discretePushedMatrix γ η hsupp` satisfy
`ω_{i,j} = S̃_{i,j} η_i = (γ_{i,j} / μ_i) η_i`. -/
theorem toRealFun_discretePushedMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι}
    {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0)
    (q : ι × κ) :
    (discretePushedMatrix γ η hsupp).toRealFun q = rowStochMatrix γ q.1 q.2 * (η q.1).toReal := by
  rw [TauCeti.TransportMatrix.toRealFun_apply, discretePushedMatrix_apply, ENNReal.toReal_mul,
    ENNReal.toReal_div, rowStochMatrix_apply, TauCeti.TransportMatrix.toRealFun_apply]

/-- Real matrix entries of `toRealMatrix (discretePushedMatrix γ η hsupp)` equal
`rowStochMatrix γ i j * (η i).toReal`. -/
theorem toRealMatrix_discretePushedMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι}
    {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0)
    (i : ι) (j : κ) :
    toRealMatrix (discretePushedMatrix γ η hsupp) i j = rowStochMatrix γ i j * (η i).toReal :=
  toRealFun_discretePushedMatrix γ η hsupp (i, j)

/-- Sanity check: pushing the original marginal `μ` through `γ` recovers `ν`. -/
@[simp]
theorem discretePushedPMF_self {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) :
    discretePushedPMF γ μ (fun _ h ↦ h) = ν := by
  ext j
  rw [discretePushedPMF_apply, ← γ.col_sum j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hμi : μ i = 0
  · simp [hμi, transportMatrix_apply_eq_zero_of_row_eq_zero γ hμi j]
  · exact ENNReal.div_mul_cancel hμi (μ.apply_ne_top i)

/-- Sanity check: entries of `discretePushedMatrix γ μ (fun _ h ↦ h)` agree with `γ`. -/
theorem discretePushedMatrix_self_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι}
    {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) (i : ι) (j : κ) :
    discretePushedMatrix γ μ (fun _ h ↦ h) i j = γ i j := by
  rw [discretePushedMatrix_apply]
  by_cases hμi : μ i = 0
  · simp [hμi, transportMatrix_apply_eq_zero_of_row_eq_zero γ hμi j]
  · exact ENNReal.div_mul_cancel hμi (μ.apply_ne_top i)

/-- Exact agreement between the measure induced by `discretePushedMatrix γ η hsupp` and the
measure-theoretic Radon–Nikodym reweighting `pushedCoupling γ.toPMF.toMeasure μ.toMeasure
η.toMeasure`. -/
theorem toMeasure_discretePushedMatrix_eq_pushedCoupling {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) :
    (discretePushedMatrix γ η hsupp).toPMF.toMeasure =
      pushedCoupling γ.toPMF.toMeasure μ.toMeasure η.toMeasure := by
  ext s hs
  have hg_meas : Measurable (fun z : ι × κ ↦ η.toMeasure.rnDeriv μ.toMeasure z.1) :=
    (η.toMeasure.measurable_rnDeriv μ.toMeasure).comp measurable_fst
  rw [pushedCoupling_apply _ _ _ hs, ← lintegral_indicator hs,
    lintegral_pmf_toMeasure γ.toPMF (hg_meas.indicator hs),
    (discretePushedMatrix γ η hsupp).toPMF.toMeasure_apply hs, tsum_fintype]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  classical
  by_cases hzs : z ∈ s
  · simp only [Set.indicator_of_mem hzs, TauCeti.TransportMatrix.toPMF_apply,
      discretePushedMatrix_apply]
    by_cases hμ : μ z.1 = 0
    · simp [transportMatrix_apply_eq_zero_of_row_eq_zero γ hμ z.2]
    · rw [rnDeriv_toMeasure_apply hsupp hμ, div_eq_mul_inv, div_eq_mul_inv, mul_comm (η z.1),
        mul_assoc]
  · simp [Set.indicator_of_notMem hzs]

/-- The measure induced by `discretePushedPMF γ η hsupp` equals the second marginal of
`pushedCoupling γ.toPMF.toMeasure μ.toMeasure η.toMeasure`. -/
theorem toMeasure_discretePushedPMF_eq_snd_pushedCoupling {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ] {μ : PMF ι} {ν : PMF κ}
    (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0) :
    (discretePushedPMF γ η hsupp).toMeasure =
      (pushedCoupling γ.toPMF.toMeasure μ.toMeasure η.toMeasure).snd := by
  rw [← (discretePushedMatrix γ η hsupp).isCoupling_toPMF_toMeasure.snd_eq,
    toMeasure_discretePushedMatrix_eq_pushedCoupling γ η hsupp]

/-- Discrete Radon–Nikodym optimality inheritance: on finite discrete Borel spaces, if `γ` induces
an optimal coupling between `μ` and `ν` for a nonnegative cost `c`, and `η` is supported within
`μ.support`, then `discretePushedMatrix γ η hsupp` induces an optimal coupling between `η` and
`discretePushedPMF γ η hsupp`. -/
theorem isOptimalCoupling_discretePushedMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
    {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι)
    (hsupp : ∀ i, μ i = 0 → η i = 0) {c : ι × κ → ℝ} (hc_nn : ∀ z, 0 ≤ c z)
    (hγ : TauCeti.IsOptimalCoupling (ennrealCost c) γ.toPMF.toMeasure μ.toMeasure ν.toMeasure) :
    TauCeti.IsOptimalCoupling (ennrealCost c)
      (discretePushedMatrix γ η hsupp).toPMF.toMeasure
      η.toMeasure (discretePushedPMF γ η hsupp).toMeasure := by
  let cX : ι → ℝ := fun _ ↦ ∑ z : ι × κ, c z
  let cY : κ → ℝ := fun _ ↦ 0
  have hc_le : ∀ x y, c (x, y) ≤ cX x + cY y := fun x y ↦ by
    dsimp [cX, cY]
    rw [add_zero]
    exact Finset.single_le_sum (fun z _ ↦ hc_nn z) (Finset.mem_univ (x, y))
  have hημ : η.toMeasure ≪ μ.toMeasure := toMeasure_absolutelyContinuous_iff.2 hsupp
  let M : ℝ := (∑ i : ι, (η.toMeasure.rnDeriv μ.toMeasure i).toReal) + 1
  have hM : ∀ᵐ x ∂μ.toMeasure, (η.toMeasure.rnDeriv μ.toMeasure x).toReal < M := by
    refine ae_of_all _ fun x ↦ ?_
    have hle : (η.toMeasure.rnDeriv μ.toMeasure x).toReal ≤
        ∑ i : ι, (η.toMeasure.rnDeriv μ.toMeasure i).toReal :=
      Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
    dsimp [M]
    linarith
  obtain ⟨_, _, hopt⟩ := isOptimalCoupling_pushedCoupling_of_rnDeriv_lt
    continuous_of_discreteTopology hc_nn hc_le
    (toMeasure_mem_probWithMoment μ cX) (toMeasure_mem_probWithMoment ν cY) hγ
    (toMeasure_mem_probWithMoment η cX) hημ hM
  rwa [← toMeasure_discretePushedMatrix_eq_pushedCoupling γ η hsupp,
    (discretePushedMatrix γ η hsupp).isCoupling_toPMF_toMeasure.snd_eq] at hopt

/-- Specialization to strictly positive `μ`: when `∀ i, μ i ≠ 0`, every `η : PMF ι` is pushed to an
optimal coupling `discretePushedMatrix γ η (fun i hi ↦ absurd hi (hμ i))` with Radon–Nikodym
derivative bounded strictly by `(minMass μ)⁻¹ + 1`. -/
theorem isOptimalCoupling_discretePushedMatrix_of_forall_ne_zero {ι κ : Type*} [Fintype ι]
    [Fintype κ] [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
    {μ : PMF ι} {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) (hμ : ∀ i, μ i ≠ 0) (η : PMF ι)
    {c : ι × κ → ℝ} (hc_nn : ∀ z, 0 ≤ c z)
    (hγ : TauCeti.IsOptimalCoupling (ennrealCost c) γ.toPMF.toMeasure μ.toMeasure ν.toMeasure) :
    TauCeti.IsOptimalCoupling (ennrealCost c)
      (discretePushedMatrix γ η (fun i hi ↦ absurd hi (hμ i))).toPMF.toMeasure
      η.toMeasure (discretePushedPMF γ η (fun i hi ↦ absurd hi (hμ i))).toMeasure :=
  isOptimalCoupling_discretePushedMatrix γ η (fun i hi ↦ absurd hi (hμ i)) hc_nn hγ

/-- Matrix linear-programming optimality inheritance: for any real cost `c : ι × κ → ℝ` (signed or
nonnegative, with no topological or measurable structure required), if `γ` minimizes `cost c` over
`TauCeti.TransportMatrix μ ν`, then `discretePushedMatrix γ η hsupp` minimizes `cost c` over
`TauCeti.TransportMatrix η (discretePushedPMF γ η hsupp)`. -/
theorem forall_cost_le_discretePushedMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : PMF ι}
    {ν : PMF κ} (γ : TauCeti.TransportMatrix μ ν) (η : PMF ι) (hsupp : ∀ i, μ i = 0 → η i = 0)
    (c : ι × κ → ℝ) (hγ : ∀ B : TauCeti.TransportMatrix μ ν, γ.cost c ≤ B.cost c) :
    ∀ B : TauCeti.TransportMatrix η (discretePushedPMF γ η hsupp),
      (discretePushedMatrix γ η hsupp).cost c ≤ B.cost c := by
  let a : ℝ := ∑ q : ι × κ, |c q|
  let c' : ι × κ → ℝ := fun q ↦ c q + a
  have hc'_nn : ∀ q, 0 ≤ c' q := fun q ↦ by
    have hle : |c q| ≤ a :=
      Finset.single_le_sum (f := fun z ↦ |c z|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
    linarith [neg_abs_le (c q)]
  have hγ' : ∀ B : TauCeti.TransportMatrix μ ν, γ.cost c' ≤ B.cost c' := fun B ↦ by
    simpa [c', TauCeti.TransportMatrix.cost_add_const] using hγ B
  let _ : TopologicalSpace ι := ⊥
  let _ : TopologicalSpace κ := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have : DiscreteTopology κ := ⟨rfl⟩
  let _ : MeasurableSpace ι := borel ι
  let _ : MeasurableSpace κ := borel κ
  have : BorelSpace ι := ⟨rfl⟩
  have : BorelSpace κ := ⟨rfl⟩
  have hγ_opt : TauCeti.IsOptimalCoupling (ennrealCost c') γ.toPMF.toMeasure
      μ.toMeasure ν.toMeasure :=
    (isOptimalCoupling_toPMF_toMeasure_iff_forall_cost_le γ hc'_nn).2 hγ'
  have hω_opt := isOptimalCoupling_discretePushedMatrix γ η hsupp hc'_nn hγ_opt
  have hω' :=
    (isOptimalCoupling_toPMF_toMeasure_iff_forall_cost_le
      (discretePushedMatrix γ η hsupp) hc'_nn).1 hω_opt
  intro B
  simpa [c', TauCeti.TransportMatrix.cost_add_const] using hω' B

end Papers.arxiv_2210_03776

end

end
