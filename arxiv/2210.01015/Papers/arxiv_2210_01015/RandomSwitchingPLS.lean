module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqian Guo, Zhitao Li, "Robust Set
   Stability of Logic Dynamical Systems with respect to Uncertain Switching", arXiv:2210.01015
   (v1), https://arxiv.org/abs/2210.01015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01015.SwitchedLDS
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.MarkovChain.Reachability

/-!
# Probabilistic Logic Systems (PLS) and Stability under Random Switching

This module formalizes Section 3.2 of Yuqian Guo and Zhitao Li, "Robust Set Stability of Logic
Dynamical Systems with respect to Uncertain Switching" (`arXiv:2210.01015v1`), bridging switched
logic dynamical systems under i.i.d. random switching to `TauCeti.Probability.markovChainLaw` and
`Matrix.rowStochastic.toKernel`:

- **Probability distribution vectors**: `PDV m` and strictly positive `PosPDV m`
  ($\boldsymbol p^\sigma \succ 0$), plus the uniform distribution `PDV.uniform m`.
- **PLS transition matrix and STP identity (Eq. 3)**: `SwitchedLDS.blockRowL`
  ($\mathbf L = [L_1, \dots, L_m]$), `SwitchedLDS.plsMatrix`
  ($\mathbf P(\boldsymbol p^\sigma) = \sum_{j=1}^m p_j L_j$),
  `SwitchedLDS.plsMatrix_eq_semiTensor` ($\mathbf P(\boldsymbol p^\sigma) = \mathbf L \ltimes
  \boldsymbol p^\sigma$), and `SwitchedLDS.plsMatrix_uniform` ($\mathbf P(\frac{1}{m}\mathbf 1_m)
  = \boldsymbol\Gamma$).
- **Markov chain path law**: row-stochastic matrix `SwitchedLDS.plsRowStochastic`, Markov kernel
  `SwitchedLDS.plsKernel` via `Matrix.rowStochastic.toKernel`, canonical trajectory measure
  `SwitchedLDS.plsChainLaw` via `TauCeti.Probability.markovChainLaw`, and marginal occupancy
  formulas `SwitchedLDS.plsChainLaw_real_singleton` and `SwitchedLDS.plsChainLaw_real_set`.
- **Stability under random switching (Definition 9)**: `PLS.IsAsymptoticallyStableInDist`,
  `PLS.IsFiniteTimeStableProbOne`, `SwitchedLDS.IsAsymptoticallyStableRandom`, and
  `SwitchedLDS.IsFiniteTimeStableRandom`.

## Source correspondence

- `ForArXiv.tex` (`arXiv:2210.01015v1`, Section 3.2):
  - Eq. (3), $\mathbf P(\boldsymbol p^\sigma) = \mathbf L \ltimes \boldsymbol p^\sigma$:
    `PDV`, `PosPDV`, `blockRowL`, `plsMatrix`, `plsMatrix_eq_semiTensor`.
  - Markov chain realization and Definition 9: `plsRowStochastic`, `plsKernel`, `plsChainLaw`,
    `PLS.IsAsymptoticallyStableInDist`, `PLS.IsFiniteTimeStableProbOne`,
    `IsAsymptoticallyStableRandom`, `IsFiniteTimeStableRandom`.

## Formalization Notes

None in Section 3.2.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal
open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2210_01015

/-! ### 1. Probability Distribution Vectors and PLS Transition Matrices -/

section PLSMatrix

/-- A probability distribution vector (PDV) `\boldsymbol p^\sigma ∈ \mathbb R^m`. -/
@[ext]
structure PDV (m : ℕ) where
  /-- Entries of the probability distribution vector. -/
  val : Fin m → ℝ
  /-- Nonnegativity of each entry. -/
  nonneg : ∀ j, 0 ≤ val j
  /-- Normalization: entries sum to `1`. -/
  sum_eq_one : ∑ j, val j = 1

/-- A strictly positive PDV `\boldsymbol p^\sigma \succ 0` (`p_j > 0` for all `j ∈ [1:m]`). -/
@[ext]
structure PosPDV (m : ℕ) extends PDV m where
  /-- Strict positivity of every entry. -/
  pos : ∀ j, 0 < val j

/-- Uniform positive PDV `\frac{1}{m} \mathbf 1_m` for `0 < m`. -/
noncomputable def PDV.uniform (m : ℕ) [NeZero m] : PosPDV m where
  val _ := 1 / (m : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    simp [hm]
  pos _ := by
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    positivity

@[simp, grind =]
theorem PDV.uniform_val (m : ℕ) [NeZero m] (j : Fin m) :
    (PDV.uniform m).val j = 1 / (m : ℝ) :=
  rfl

/-- Block row matrix `\mathbf L = [L_1, L_2, \cdots, L_m] ∈ \mathbb R^{n × mn}`. -/
noncomputable def SwitchedLDS.blockRowL {n m : ℕ} (sys : SwitchedLDS n m) :
    Matrix (Fin n) (Fin (m * n)) ℝ :=
  Matrix.of fun i c ↦
    let p := finProdFinEquiv.symm c
    (sys.L p.1).val i p.2

theorem SwitchedLDS.blockRowL_def {n m : ℕ} (sys : SwitchedLDS n m) :
    sys.blockRowL = Matrix.of fun i c ↦
      let p := finProdFinEquiv.symm c
      (sys.L p.1).val i p.2 :=
  rfl

@[simp, grind =]
theorem SwitchedLDS.blockRowL_apply {n m : ℕ} (sys : SwitchedLDS n m)
    (i : Fin n) (c : Fin (m * n)) :
    sys.blockRowL i c =
      (sys.L (finProdFinEquiv.symm c).1).val i (finProdFinEquiv.symm c).2 :=
  rfl

/-- One-step column-stochastic transition probability matrix
`\mathbf P(\boldsymbol p^\sigma) = \sum_{j=1}^m p_j L_j` of the PLS induced by `p : PDV m`. -/
noncomputable def SwitchedLDS.plsMatrix {n m : ℕ} (sys : SwitchedLDS n m) (p : PDV m) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin m, p.val j • (sys.L j).val

theorem SwitchedLDS.plsMatrix_def {n m : ℕ} (sys : SwitchedLDS n m) (p : PDV m) :
    sys.plsMatrix p = ∑ j : Fin m, p.val j • (sys.L j).val :=
  rfl

@[simp]
theorem SwitchedLDS.plsMatrix_apply {n m : ℕ} (sys : SwitchedLDS n m) (p : PDV m)
    (i r : Fin n) :
    sys.plsMatrix p i r = ∑ j : Fin m, p.val j * (sys.L j).val i r := by
  simp only [SwitchedLDS.plsMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- STP identity (Eq. 3): `\mathbf P(\boldsymbol p^\sigma) = \mathbf L \ltimes \boldsymbol p^\sigma`
up to canonical dimension reindexing when `0 < n` and `0 < m`. -/
theorem SwitchedLDS.plsMatrix_eq_semiTensor {n m : ℕ} (sys : SwitchedLDS n m)
    (hn : 0 < n) (hm : 0 < m) (p : PDV m) :
    Matrix.reindex
        (finCongr (by
          have hmn : 0 < m * n := Nat.mul_pos hm hn
          rw [Nat.lcm_eq_left (dvd_mul_right m n), Nat.div_self hmn, mul_one]))
        (finCongr (by
          rw [Nat.lcm_eq_left (dvd_mul_right m n), Nat.mul_div_cancel_left n hm, one_mul]))
        (Matrix.semiTensor sys.blockRowL (Matrix.stpColMat p.val)) =
      sys.plsMatrix p := by
  have hlcm : Nat.lcm (m * n) m = m * n := Nat.lcm_eq_left (dvd_mul_right m n)
  have hk1 : Nat.lcm (m * n) m / (m * n) = 1 := by
    rw [hlcm, Nat.div_self (Nat.mul_pos hm hn)]
  have hk2 : Nat.lcm (m * n) m / m = n := by
    rw [hlcm, Nat.mul_div_cancel_left n hm]
  ext i c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.semiTensor_def, Matrix.mul_apply]
  have h1 : m * n * (Nat.lcm (m * n) m / (m * n)) = m * n := by rw [hk1, mul_one]
  calc
    _ = ∑ q : Fin m × Fin n,
          (sys.L q.1).val i q.2 * (p.val q.1 * if q.2 = c then 1 else 0) := by
        symm
        refine Fintype.sum_equiv (M := ℝ)
          (finProdFinEquiv.trans (finCongr h1.symm)) _ _ ?_
        rintro ⟨j, r⟩
        set k₁ := Nat.lcm (m * n) m / (m * n)
        set k₂ := Nat.lcm (m * n) m / m
        have hi' : (finCongr (by rw [hk1, mul_one] : n * k₁ = n)).symm i =
            finProdFinEquiv (i, (⟨0, by omega⟩ : Fin k₁)) := by
          ext
          simp [finProdFinEquiv, hk1]
        have hu' : (finCongr h1.symm) (finProdFinEquiv (j, r)) =
            finProdFinEquiv (finProdFinEquiv (j, r), (⟨0, by omega⟩ : Fin k₁)) := by
          ext
          simp [finProdFinEquiv, hk1]
        have hw' : Fin.cast
              ((Nat.mul_div_cancel' (Nat.dvd_lcm_left (m * n) m)).trans
                (Nat.mul_div_cancel' (Nat.dvd_lcm_right (m * n) m)).symm)
              ((finCongr h1.symm) (finProdFinEquiv (j, r))) =
            finProdFinEquiv (j, (⟨r.1, by omega⟩ : Fin k₂)) := by
          ext
          simp [finProdFinEquiv, hk2]
        have hc' : (finCongr (by rw [hk2, one_mul] : 1 * k₂ = n)).symm c =
            finProdFinEquiv ((0 : Fin 1), (⟨c.1, by omega⟩ : Fin k₂)) := by
          ext
          simp [finProdFinEquiv, hk2]
        rw [Equiv.trans_apply, Matrix.submatrix_apply, id_eq, hi', hw', hc', hu']
        simp only [Matrix.kroneckerReindex_eq_submatrix_kronecker, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.one_apply]
        simp [Fin.ext_iff]
    _ = sys.plsMatrix p i c := by
        rw [Fintype.sum_prod_type]
        simp only [SwitchedLDS.plsMatrix_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single c]
        · simp [mul_comm]
        · intro r _ hr
          simp [hr]
        · intro hc
          exact False.elim (hc (Finset.mem_univ c))

/-- Under the uniform PDV `\frac{1}{m} \mathbf 1_m`, `\mathbf P(\boldsymbol p^\sigma) =
\boldsymbol\Gamma`. -/
theorem SwitchedLDS.plsMatrix_uniform {n m : ℕ} (sys : SwitchedLDS n m) [NeZero m] :
    sys.plsMatrix (PDV.uniform m).toPDV = sys.gammaMat := by
  ext i r
  simp only [SwitchedLDS.plsMatrix_apply, PDV.uniform_val, SwitchedLDS.gammaMat_apply,
    SwitchedLDS.sumMat_apply]
  rw [Finset.mul_sum]

theorem SwitchedLDS.plsMatrix_pow_nonneg {n m : ℕ} (sys : SwitchedLDS n m) (p : PDV m)
    (k : ℕ) (i r : Fin n) :
    0 ≤ (sys.plsMatrix p ^ k) i r := by
  induction k generalizing i r with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ?_ (ih s r)
      rw [SwitchedLDS.plsMatrix_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.nonneg j) (by simp; split_ifs <;> norm_num)

/-- Each column of `\mathbf P(\boldsymbol p^\sigma)` sums to `1`. -/
theorem SwitchedLDS.sum_col_plsMatrix {n m : ℕ} (sys : SwitchedLDS n m) (p : PDV m)
    (r : Fin n) :
    ∑ i : Fin n, sys.plsMatrix p i r = 1 := by
  simp_rw [SwitchedLDS.plsMatrix_apply, LogicMatrix.val_apply]
  rw [Finset.sum_comm]
  have hinner (j : Fin m) :
      ∑ i : Fin n, p.val j * (if i = (sys.L j).colIdx r then (1 : ℝ) else 0) = p.val j := by
    rw [← Finset.mul_sum]
    simp
  simp_rw [hinner]
  exact p.sum_eq_one

/-- Each column of `\mathbf P(\boldsymbol p^\sigma)^k` sums to `1` for every `k : ℕ`. -/
theorem SwitchedLDS.sum_col_plsMatrix_pow {n m : ℕ} (sys : SwitchedLDS n m) (p : PDV m)
    (k : ℕ) (r : Fin n) :
    ∑ i : Fin n, (sys.plsMatrix p ^ k) i r = 1 := by
  induction k generalizing r with
  | zero =>
      simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | succ k ih =>
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hinner (s : Fin n) :
          ∑ i : Fin n, (sys.plsMatrix p ^ k) i s * sys.plsMatrix p s r = sys.plsMatrix p s r := by
        rw [← Finset.sum_mul, ih s, one_mul]
      simp_rw [hinner]
      exact sys.sum_col_plsMatrix p r

end PLSMatrix

/-! ### 2. Markov Chain Path Law and Random-Switching Stabilities -/

section MarkovChainPLS

/-- Entrywise nonnegativity of `\mathbf P(\boldsymbol p^\sigma)`. -/
theorem SwitchedLDS.plsMatrix_nonneg {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (i r : Fin n) : 0 ≤ sys.plsMatrix p i r := by
  rw [SwitchedLDS.plsMatrix_apply]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (p.nonneg j) (by simp only [LogicMatrix.val_apply]; split_ifs <;> norm_num)

/-- Row-stochastic `ℝ≥0` transition matrix on `LogicState n` for `\mathbf P(\boldsymbol p^\sigma)`
(`M x y = [\mathbf P(\boldsymbol p^\sigma)]_{\idx(y), \idx(x)}`). -/
noncomputable def SwitchedLDS.plsRowStochastic {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) : Matrix.rowStochastic ℝ≥0 (LogicState n) where
  val := Matrix.of fun x y ↦
    NNReal.mk (sys.plsMatrix p (idx y) (idx x)) (sys.plsMatrix_nonneg p (idx y) (idx x))
  property := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun x ↦ ?_⟩
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one]
    trans (∑ i : Fin n, sys.plsMatrix p i (idx x))
    · exact Fintype.sum_equiv (M := ℝ) (idxEquiv n) _ _ (fun _ ↦ rfl)
    · exact sys.sum_col_plsMatrix p (idx x)

/-- Definitional unfolding of `(sys.plsRowStochastic p).val`. -/
theorem SwitchedLDS.plsRowStochastic_def {n m : ℕ} (sys : SwitchedLDS n m) (p : PDV m) :
    (sys.plsRowStochastic p).val = Matrix.of fun x y ↦
      NNReal.mk (sys.plsMatrix p (idx y) (idx x)) (sys.plsMatrix_nonneg p (idx y) (idx x)) :=
  rfl

@[simp]
theorem SwitchedLDS.plsRowStochastic_val_apply {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (x y : LogicState n) :
    (((sys.plsRowStochastic p).val x y : ℝ≥0) : ℝ) = sys.plsMatrix p (idx y) (idx x) :=
  rfl

/-- Matrix-power entry evaluation for `(sys.plsRowStochastic p ^ k).val`. -/
theorem SwitchedLDS.plsRowStochastic_pow_val {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (k : ℕ) (x y : LogicState n) :
    (((sys.plsRowStochastic p ^ k).val x y : ℝ≥0) : ℝ) =
      (sys.plsMatrix p ^ k) (idx y) (idx x) := by
  induction k generalizing x y with
  | zero =>
      simp only [pow_zero, Submonoid.coe_one, Matrix.one_apply, idx_inj]
      by_cases hxy : x = y <;> simp [hxy, eq_comm]
  | succ k ih =>
      rw [pow_succ', Submonoid.coe_mul, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
      simp_rw [NNReal.coe_sum, NNReal.coe_mul, ih, SwitchedLDS.plsRowStochastic_val_apply,
        mul_comm (sys.plsMatrix p _ (idx x))]
      exact Fintype.sum_equiv (idxEquiv n) _
        (fun s : Fin n ↦ (sys.plsMatrix p ^ k) (idx y) s * sys.plsMatrix p s (idx x))
        (fun _ ↦ rfl)

/-- Markov transition kernel on `LogicState n` of the PLS `\mathbf P(\boldsymbol p^\sigma)`
via `Matrix.rowStochastic.toKernel`. -/
noncomputable def SwitchedLDS.plsKernel {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) : Kernel (LogicState n) (LogicState n) :=
  Matrix.rowStochastic.toKernel (sys.plsRowStochastic p)

/-- Markov-kernel instance for `sys.plsKernel p`. -/
instance SwitchedLDS.instIsMarkovKernelPlsKernel {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) : IsMarkovKernel (sys.plsKernel p) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel (sys.plsRowStochastic p)))

/-- Canonical Markov-chain path law on `ℕ → LogicState n` started at `x₀` for PLS
`\mathbf P(\boldsymbol p^\sigma)` via `TauCeti.Probability.markovChainLaw`. -/
noncomputable def SwitchedLDS.plsChainLaw {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (x₀ : LogicState n) : Measure (ℕ → LogicState n) :=
  markovChainLaw (Measure.dirac x₀) (sys.plsKernel p)

/-- Probability-measure instance for `sys.plsChainLaw p x₀`. -/
instance SwitchedLDS.instIsProbabilityMeasurePlsChainLaw {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (x₀ : LogicState n) : IsProbabilityMeasure (sys.plsChainLaw p x₀) :=
  inferInstanceAs (IsProbabilityMeasure (markovChainLaw (Measure.dirac x₀) (sys.plsKernel p)))

/-- Time-`k` singleton occupancy probability `\mathbb P_{x_0}(X_k = y)` equals
`[\mathbf P(\boldsymbol p^\sigma)^k]_{\idx(y), \idx(x_0)}`. -/
theorem SwitchedLDS.plsChainLaw_real_singleton {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (k : ℕ) (x₀ y : LogicState n) :
    (sys.plsChainLaw p x₀).real {w | w k = y} = (sys.plsMatrix p ^ k) (idx y) (idx x₀) := by
  have hlaw : (sys.plsChainLaw p x₀) {w | w k = y} = ((sys.plsKernel p ^ k) x₀) {y} := by
    rw [SwitchedLDS.plsChainLaw, Measure.markovChainLaw_setOf_apply_eq_comp,
      Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
      lintegral_dirac]
  rw [Measure.real_def, hlaw, SwitchedLDS.plsKernel, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal]
  exact sys.plsRowStochastic_pow_val p k x₀ y

/-- Time-`k` target occupancy probability `\mathbb P_{x_0}(X_k \in \mathcal M)` equals
`\sum_{y \in \mathcal M} [\mathbf P(\boldsymbol p^\sigma)^k]_{\idx(y), \idx(x_0)}`. -/
theorem SwitchedLDS.plsChainLaw_real_set {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (k : ℕ) (x₀ : LogicState n) (M : Set (LogicState n)) :
    (sys.plsChainLaw p x₀).real {w | w k ∈ M} =
      ∑ y ∈ by classical exact Finset.univ.filter (· ∈ M),
        (sys.plsMatrix p ^ k) (idx y) (idx x₀) := by
  classical
  let S : Finset (LogicState n) := Finset.univ.filter (· ∈ M)
  have hset : {w : ℕ → LogicState n | w k ∈ M} = ⋃ y ∈ S, {w : ℕ → LogicState n | w k = y} := by
    ext w
    simp [S]
  have hmeas : ∀ y ∈ S, MeasurableSet {w : ℕ → LogicState n | w k = y} :=
    fun y _ ↦ (measurableSet_singleton y).preimage (measurable_pi_apply k)
  have hdisj : Set.PairwiseDisjoint (↑S) (fun y ↦ {w : ℕ → LogicState n | w k = y}) :=
    fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.2 fun w h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hset, measureReal_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun y _ ↦ sys.plsChainLaw_real_singleton p k x₀ y

/-- **Definition 9**: PLS `\mathbf P(\boldsymbol p^\sigma)` is asymptotically `M`-stable in
distribution if `\lim_{k → ∞} \mathbb P_{x_0}(X_k \in \mathcal M) = 1` for every `x_0 ∈ Δ_n`. -/
def PLS.IsAsymptoticallyStableInDist {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (M : Set (LogicState n)) : Prop :=
  ∀ x₀ : LogicState n,
    Filter.Tendsto (fun k : ℕ ↦ (sys.plsChainLaw p x₀).real {w | w k ∈ M})
      Filter.atTop (nhds 1)

theorem PLS.isAsymptoticallyStableInDist_iff_sum {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (M : Set (LogicState n)) :
    PLS.IsAsymptoticallyStableInDist sys p M ↔
      ∀ x₀ : LogicState n,
        Filter.Tendsto
          (fun k : ℕ ↦ ∑ y ∈ by classical exact Finset.univ.filter (· ∈ M),
            (sys.plsMatrix p ^ k) (idx y) (idx x₀))
          Filter.atTop (nhds 1) := by
  simp_rw [PLS.IsAsymptoticallyStableInDist, sys.plsChainLaw_real_set]

/-- **Definition 9**: PLS `\mathbf P(\boldsymbol p^\sigma)` is finite-time `M`-stable with
probability one if there exists `K ≥ 1` such that from every `x_0 ∈ Δ_n`, trajectories remain in
`M` for all `k ≥ K` almost surely. -/
def PLS.IsFiniteTimeStableProbOne {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (M : Set (LogicState n)) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ x₀ : LogicState n,
    ∀ᵐ w ∂(sys.plsChainLaw p x₀), ∀ k : ℕ, K ≤ k → w k ∈ M

/-- Equivalence between `PLS.IsFiniteTimeStableProbOne` and deterministic-horizon unit
occupancy probability `\mathbb P_{x_0}(X_k \in \mathcal M) = 1` for all `k ≥ K`. -/
theorem PLS.isFiniteTimeStableProbOne_iff_prob_eq_one {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (M : Set (LogicState n)) :
    PLS.IsFiniteTimeStableProbOne sys p M ↔
      ∃ K : ℕ, 0 < K ∧ ∀ (x₀ : LogicState n) (k : ℕ), K ≤ k →
        (sys.plsChainLaw p x₀).real {w | w k ∈ M} = 1 := by
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ forall_congr' fun x₀ ↦ ?_
  have hmeas (k : ℕ) : MeasurableSet {w : ℕ → LogicState n | w k ∈ M} :=
    MeasurableSet.of_discrete.preimage (measurable_pi_apply k)
  rw [ae_all_iff]
  refine forall_congr' fun k ↦ ?_
  by_cases hk : K ≤ k
  · simp only [hk, forall_true_left]
    rw [ae_iff, Measure.real_def, ENNReal.toReal_eq_one_iff]
    constructor
    · intro hzero
      have hcomp : (sys.plsChainLaw p x₀) {w : ℕ → LogicState n | w k ∉ M} = 0 := hzero
      exact (prob_compl_eq_zero_iff (μ := sys.plsChainLaw p x₀) (hmeas k)).mp hcomp
    · intro hone
      exact (prob_compl_eq_zero_iff (μ := sys.plsChainLaw p x₀) (hmeas k)).mpr hone
  · simp [hk]

theorem PLS.isFiniteTimeStableProbOne_iff_sum_eq_one {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (M : Set (LogicState n)) :
    PLS.IsFiniteTimeStableProbOne sys p M ↔
      ∃ K : ℕ, 0 < K ∧ ∀ (x₀ : LogicState n) (k : ℕ), K ≤ k →
        (∑ y ∈ by classical exact Finset.univ.filter (· ∈ M),
          (sys.plsMatrix p ^ k) (idx y) (idx x₀)) = 1 := by
  simp_rw [PLS.isFiniteTimeStableProbOne_iff_prob_eq_one, sys.plsChainLaw_real_set]

/-- **Definition 9**: `sys` is asymptotically `M`-stable under random switching if PLS
`\mathbf P(\boldsymbol p^\sigma)` is asymptotically `M`-stable in distribution for every
`\boldsymbol p^\sigma \succ 0`. -/
def SwitchedLDS.IsAsymptoticallyStableRandom {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) : Prop :=
  ∀ p : PosPDV m, PLS.IsAsymptoticallyStableInDist sys p.toPDV M

/-- **Definition 9**: `sys` is finite-time `M`-stable under random switching if PLS
`\mathbf P(\boldsymbol p^\sigma)` is finite-time `M`-stable with probability one for every
`\boldsymbol p^\sigma \succ 0`. -/
def SwitchedLDS.IsFiniteTimeStableRandom {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) : Prop :=
  ∀ p : PosPDV m, PLS.IsFiniteTimeStableProbOne sys p.toPDV M

theorem SwitchedLDS.plsKernel_def {n m : ℕ} (sys : SwitchedLDS n m) (p : PDV m) :
    sys.plsKernel p = Matrix.rowStochastic.toKernel (sys.plsRowStochastic p) :=
  rfl

theorem SwitchedLDS.plsChainLaw_def {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (x₀ : LogicState n) :
    sys.plsChainLaw p x₀ = markovChainLaw (Measure.dirac x₀) (sys.plsKernel p) :=
  rfl

theorem PLS.isAsymptoticallyStableInDist_def {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (M : Set (LogicState n)) :
    PLS.IsAsymptoticallyStableInDist sys p M ↔
      ∀ x₀ : LogicState n,
        Filter.Tendsto (fun k : ℕ ↦ (sys.plsChainLaw p x₀).real {w | w k ∈ M})
          Filter.atTop (nhds 1) :=
  Iff.rfl

theorem PLS.isFiniteTimeStableProbOne_def {n m : ℕ} (sys : SwitchedLDS n m)
    (p : PDV m) (M : Set (LogicState n)) :
    PLS.IsFiniteTimeStableProbOne sys p M ↔
      ∃ K : ℕ, 0 < K ∧ ∀ x₀ : LogicState n,
        ∀ᵐ w ∂(sys.plsChainLaw p x₀), ∀ k : ℕ, K ≤ k → w k ∈ M :=
  Iff.rfl

theorem SwitchedLDS.isAsymptoticallyStableRandom_def {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) :
    sys.IsAsymptoticallyStableRandom M ↔
      ∀ p : PosPDV m, PLS.IsAsymptoticallyStableInDist sys p.toPDV M :=
  Iff.rfl

theorem SwitchedLDS.isFiniteTimeStableRandom_def {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) :
    sys.IsFiniteTimeStableRandom M ↔
      ∀ p : PosPDV m, PLS.IsFiniteTimeStableProbOne sys p.toPDV M :=
  Iff.rfl

end MarkovChainPLS

end Papers.arxiv_2210_01015
