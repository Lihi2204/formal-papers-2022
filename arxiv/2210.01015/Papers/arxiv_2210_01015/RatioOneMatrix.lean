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

public import Papers.arxiv_2210_01015.RandomSwitchingPLS
public import TauCeti.Probability.MarkovChain.FiniteEntrance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Reachable Pattern Ratio Matrix and Markov Chain Absorption Bridge

This module formalizes Section 6.1 (`\label{SectionStabilityRatioOne}`, Reachable Pattern Ratio
Matrix) and the finite-state Markov chain support, invariance, and absorption/entrance bridge for
Sections 6.2--6.3 of Yuqian Guo and Zhitao Li, "Robust Set Stability of Logic Dynamical Systems
with respect to Uncertain Switching" (`arXiv:2210.01015v1`):

- **Reachable pattern ratio matrix (TRM)**: `SwitchedLDS.trm` ($\boldsymbol\Gamma(k)$) and
  stochasticity / power identity `SwitchedLDS.trm_nonneg`, `SwitchedLDS.trm_le_one`,
  `SwitchedLDS.sum_col_trm`, and `SwitchedLDS.trm_eq_gammaMat_pow`.
- **Target Boolean vector and matrix ratio-one criteria**: `boolVec`
  ($\boldsymbol\beta_{\mathcal M}$), `SwitchedLDS.reachableRatioSet_eq_boolVec_mul_gammaMat_pow`,
  `SwitchedLDS.isAsymptoticallyStableRatioOne_iff_boolVec_tendsto`, and
  `SwitchedLDS.isFiniteTimeStableRatioOne_iff_boolVec_eq`.
- **Support equivalence and Markov chain absorption/entrance bridge**:
  `SwitchedLDS.plsMatrix_pow_pos_iff_gammaMat_pow_pos`,
  `SwitchedLDS.plsKernel_reaches_iff_stgHasPath`,
  `SwitchedLDS.isRobustlyInvariant_iff_pls_invariant`,
  `SwitchedLDS.pls_isAsymptoticallyStableInDist_iff_forall_exists_path_lris`, and
  `SwitchedLDS.pls_isFiniteTimeStableProbOne_iff_isUniformlyRobustlyStable`.

## Source correspondence

- `ForArXiv.tex` (`arXiv:2210.01015v1`, Section 6):
  - Section 6.1, `\label{Eqn220301-2}`: `SwitchedLDS.trm`,
    `SwitchedLDS.trm_nonneg`, `SwitchedLDS.trm_le_one`, `SwitchedLDS.sum_col_trm`,
    `SwitchedLDS.trm_eq_gammaMat_pow`.
  - Section 6.1, Boolean vector proposition: `boolVec`,
    `SwitchedLDS.reachableRatioSet_eq_boolVec_mul_gammaMat_pow`,
    `SwitchedLDS.isAsymptoticallyStableRatioOne_iff_boolVec_tendsto`,
    `SwitchedLDS.isFiniteTimeStableRatioOne_iff_boolVec_eq`.
  - Section 6.2--6.3, `\label{Lemma220320-1}` & Markov bridge:
    `SwitchedLDS.plsMatrix_pow_pos_iff_gammaMat_pow_pos`,
    `SwitchedLDS.plsKernel_reaches_iff_stgHasPath`,
    `SwitchedLDS.isRobustlyInvariant_iff_pls_invariant`,
    `SwitchedLDS.pls_isAsymptoticallyStableInDist_iff_forall_exists_path_lris`,
    `SwitchedLDS.pls_isFiniteTimeStableProbOne_iff_isUniformlyRobustlyStable`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal
open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2210_01015

/-! ### 1. Reachable Pattern Ratio Matrix (TRM) -/

section TRM

/-- The `k`-step reachable pattern ratio matrix (TRM) `\boldsymbol\Gamma(k) ∈ \mathbb R^{n × n}`
with `(i, j)`-entry `\boldsymbol\gamma_k(\boldsymbol\delta_n^j, \boldsymbol\delta_n^i)`. -/
noncomputable def SwitchedLDS.trm {n m : ℕ} (sys : SwitchedLDS n m) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ sys.reachableRatio k (deltaState n j) (deltaState n i)

/-- Definitional unfolding of `SwitchedLDS.trm`. -/
theorem SwitchedLDS.trm_def {n m : ℕ} (sys : SwitchedLDS n m) (k : ℕ) :
    sys.trm k = Matrix.of fun i j ↦ sys.reachableRatio k (deltaState n j) (deltaState n i) :=
  rfl

/-- Entrywise evaluation of `SwitchedLDS.trm`. -/
@[simp, grind =]
theorem SwitchedLDS.trm_apply {n m : ℕ} (sys : SwitchedLDS n m) (k : ℕ) (i j : Fin n) :
    sys.trm k i j = sys.reachableRatio k (deltaState n j) (deltaState n i) :=
  rfl

/-- Entrywise nonnegativity of the `k`-step reachable pattern ratio matrix. -/
theorem SwitchedLDS.trm_nonneg {n m : ℕ} (sys : SwitchedLDS n m) (k : ℕ) (i j : Fin n) :
    0 ≤ sys.trm k i j := by
  rw [SwitchedLDS.trm_apply, SwitchedLDS.reachableRatio_def]
  positivity

/-- Entrywise unit upper bound of the `k`-step reachable pattern ratio matrix. -/
theorem SwitchedLDS.trm_le_one {n m : ℕ} (sys : SwitchedLDS n m) (k : ℕ) (i j : Fin n) :
    sys.trm k i j ≤ 1 := by
  rw [SwitchedLDS.trm_apply, SwitchedLDS.reachableRatio_def]
  have hcard : ((sys.reachablePatterns k (deltaState n j) (deltaState n i)).card : ℝ) ≤
      ((m ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  exact div_le_one_of_le₀ hcard (Nat.cast_nonneg _)

/-- Matrix power identity: the `k`-step reachable pattern ratio matrix equals
`\boldsymbol\Gamma^k`. -/
theorem SwitchedLDS.trm_eq_gammaMat_pow {n m : ℕ} (sys : SwitchedLDS n m) (k : ℕ) :
    sys.trm k = sys.gammaMat ^ k := by
  ext i j
  rw [SwitchedLDS.trm_apply, sys.gammaMat_pow_apply]

/-- Column-stochasticity of the `k`-step reachable pattern ratio matrix for `0 < m`: every column
sums to `1`. -/
theorem SwitchedLDS.sum_col_trm {n m : ℕ} (sys : SwitchedLDS n m) (hm : 0 < m)
    (k : ℕ) (j : Fin n) :
    ∑ i : Fin n, sys.trm k i j = 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  simp_rw [SwitchedLDS.trm_eq_gammaMat_pow, ← sys.plsMatrix_uniform]
  exact sys.sum_col_plsMatrix_pow (PDV.uniform m).toPDV k j

end TRM

/-! ### 2. Target Boolean Vector and Matrix Ratio-One Criteria -/

section BooleanVector

/-- Target Boolean column vector `\boldsymbol\beta_{\mathcal M} = \sum_{x \in \mathcal M} x` in
`\mathbb R^{n × 1}`. -/
noncomputable def boolVec (n : ℕ) (M : Set (LogicState n)) : Matrix (Fin n) (Fin 1) ℝ :=
  ∑ x ∈ (by classical exact Finset.univ.filter (· ∈ M)), LogicState.val x

/-- Definitional unfolding of `boolVec`. -/
theorem boolVec_def (n : ℕ) (M : Set (LogicState n)) :
    boolVec n M =
      ∑ x ∈ (by classical exact Finset.univ.filter (· ∈ M)), LogicState.val x :=
  rfl

/-- Entrywise evaluation of `boolVec`. -/
@[simp, grind =]
theorem boolVec_apply (n : ℕ) (M : Set (LogicState n)) (i : Fin n) (c : Fin 1) :
    boolVec n M i c = by classical exact if deltaState n i ∈ M then 1 else 0 := by
  classical
  rw [boolVec_def, Matrix.sum_apply]
  have hterm (x : LogicState n) :
      x.val i c = if x = deltaState n i then 1 else 0 := by
    rw [← deltaState_idx x, deltaState_val, deltaCol_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (congrArg (deltaState n) h1.symm))
    · exact False.elim (h1 (deltaState_injective n h2).symm)
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

private theorem SwitchedLDS.boolVec_transpose_mul_gammaMat_pow_apply {n m : ℕ}
    (sys : SwitchedLDS n m) (k : ℕ) (M : Set (LogicState n)) (j : Fin n) :
    ((boolVec n M)ᵀ * sys.gammaMat ^ k) 0 j =
      sys.reachableRatioSet k (deltaState n j) M := by
  classical
  rw [Matrix.mul_apply, sys.reachableRatioSet_eq_sum]
  have hleft :
      (∑ i : Fin n, (boolVec n M)ᵀ 0 i * (sys.gammaMat ^ k) i j) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ deltaState n i ∈ M),
          sys.reachableRatio k (deltaState n j) (deltaState n i) := by
    simp_rw [Matrix.transpose_apply, boolVec_apply, sys.gammaMat_pow_apply,
      ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  rw [hleft]
  refine Finset.sum_bij (fun i _ ↦ deltaState n i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact deltaState_injective n h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨idx y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
      deltaState_idx y⟩
  · intro i _
    rfl

/-- Matrix representation of the `k`-step reachable pattern ratio into `M`:
`\boldsymbol\gamma_k(x_0, \mathcal M) =
\boldsymbol\beta_{\mathcal M}^\top \boldsymbol\Gamma^k x_0`. -/
theorem SwitchedLDS.reachableRatioSet_eq_boolVec_mul_gammaMat_pow {n m : ℕ}
    (sys : SwitchedLDS n m) (k : ℕ) (x₀ : LogicState n) (M : Set (LogicState n)) :
    sys.reachableRatioSet k x₀ M =
      ((boolVec n M)ᵀ * sys.gammaMat ^ k * x₀.val) 0 0 := by
  rw [Matrix.mul_assoc]
  have hx₀ : x₀.val = deltaCol n (idx x₀) := by
    rw [← deltaState_val, deltaState_idx]
  rw [hx₀, mul_deltaCol_eq_colMat, Matrix.mul_apply]
  have hsum :
      (∑ i : Fin n, (boolVec n M)ᵀ 0 i * colMat (sys.gammaMat ^ k) (idx x₀) i 0) =
        ((boolVec n M)ᵀ * sys.gammaMat ^ k) 0 (idx x₀) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [colMat_apply]
  rw [hsum, sys.boolVec_transpose_mul_gammaMat_pow_apply, deltaState_idx]

/-- Matrix convergence criterion for asymptotical `M`-stability with ratio one:
`\lim_{k → ∞} \boldsymbol\beta_{\mathcal M}^\top \boldsymbol\Gamma^k = \mathbf 1_n^\top`. -/
theorem SwitchedLDS.isAsymptoticallyStableRatioOne_iff_boolVec_tendsto {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsAsymptoticallyStableRatioOne M ↔
      ∀ j : Fin n,
        Filter.Tendsto (fun k : ℕ ↦ ((boolVec n M)ᵀ * sys.gammaMat ^ (k + 1)) 0 j)
          Filter.atTop (nhds 1) := by
  rw [sys.isAsymptoticallyStableRatioOne_def]
  simp_rw [sys.boolVec_transpose_mul_gammaMat_pow_apply]
  exact (idxEquiv n).forall_congr_left

/-- Matrix stabilization criterion for finite-time `M`-stability with ratio one: there exists
`K ≥ 1` such that `\boldsymbol\beta_{\mathcal M}^\top \boldsymbol\Gamma^k = \mathbf 1_n^\top`
for all `k ≥ K`. -/
theorem SwitchedLDS.isFiniteTimeStableRatioOne_iff_boolVec_eq {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsFiniteTimeStableRatioOne M ↔
      ∃ K : ℕ, 0 < K ∧
        ∀ (k : ℕ) (j : Fin n), K ≤ k →
          ((boolVec n M)ᵀ * sys.gammaMat ^ k) 0 j = 1 := by
  rw [sys.isFiniteTimeStableRatioOne_def]
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ ?_
  simp_rw [sys.boolVec_transpose_mul_gammaMat_pow_apply]
  rw [forall_comm]
  exact forall_congr' fun k ↦ (idxEquiv n).forall_congr_left

end BooleanVector

/-! ### 3. Support Equivalence and Markov Chain Absorption Bridge -/

section MarkovBridge

private theorem mul_pos_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h ↦ ⟨lt_of_le_of_ne ha (fun h0 ↦ by simp [← h0] at h),
    lt_of_le_of_ne hb (fun h0 ↦ by simp [← h0] at h)⟩,
    fun ⟨ha', hb'⟩ ↦ mul_pos ha' hb'⟩

private theorem SwitchedLDS.plsMatrix_pos_iff_gammaMat_pos {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (p : PosPDV m) (i j : Fin n) :
    0 < sys.plsMatrix p.toPDV i j ↔ 0 < sys.gammaMat i j := by
  rw [sys.plsMatrix_apply, sys.gammaMat_apply, sys.sumMat_apply]
  have hnonneg₁ : ∀ s ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ p.val s * (sys.L s).val i j := by
    intro s _
    refine mul_nonneg (p.nonneg s) ?_
    rw [LogicMatrix.val_apply]
    split_ifs <;> norm_num
  have hnonneg₂ : ∀ s ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (sys.L s).val i j := by
    intro s _
    rw [LogicMatrix.val_apply]
    split_ifs <;> norm_num
  have hmpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  rw [Finset.sum_pos_iff_of_nonneg hnonneg₁, mul_pos_iff_of_pos_left hmpos,
    Finset.sum_pos_iff_of_nonneg hnonneg₂]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  exact mul_pos_iff_of_pos_left (p.pos s)

/-- Support equivalence between powers of the PLS transition matrix
`\mathbf P(\boldsymbol p^\sigma)` and powers of `\boldsymbol\Gamma` for any strictly positive
PDV `\boldsymbol p^\sigma \succ 0`. -/
theorem SwitchedLDS.plsMatrix_pow_pos_iff_gammaMat_pow_pos {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (p : PosPDV m) (k : ℕ) (i j : Fin n) :
    0 < (sys.plsMatrix p.toPDV ^ k) i j ↔ 0 < (sys.gammaMat ^ k) i j := by
  induction k generalizing i j with
  | zero =>
      simp only [pow_zero]
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
      have hgamma_nonneg (r : Fin n) : 0 ≤ sys.gammaMat r j := by
        simpa only [pow_one] using sys.gammaMat_pow_nonneg 1 r j
      have hnonneg₁ : ∀ r ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ (sys.plsMatrix p.toPDV ^ k) i r * sys.plsMatrix p.toPDV r j :=
        fun r _ ↦ mul_nonneg (sys.plsMatrix_pow_nonneg p.toPDV k i r)
          (sys.plsMatrix_nonneg p.toPDV r j)
      have hnonneg₂ : ∀ r ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ (sys.gammaMat ^ k) i r * sys.gammaMat r j :=
        fun r _ ↦ mul_nonneg (sys.gammaMat_pow_nonneg k i r) (hgamma_nonneg r)
      rw [Finset.sum_pos_iff_of_nonneg hnonneg₁, Finset.sum_pos_iff_of_nonneg hnonneg₂]
      refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
      rw [mul_pos_iff_of_nonneg (sys.plsMatrix_pow_nonneg p.toPDV k i r)
          (sys.plsMatrix_nonneg p.toPDV r j),
        mul_pos_iff_of_nonneg (sys.gammaMat_pow_nonneg k i r) (hgamma_nonneg r),
        ih i r, sys.plsMatrix_pos_iff_gammaMat_pos hm p r j]

/-- Reachability in the PLS Markov kernel `(sys.plsKernel p.toPDV).Reaches x y` coincides with
reflexive-transitive reachability `x = y ∨ sys.stgHasPath x y` in the state transition graph. -/
theorem SwitchedLDS.plsKernel_reaches_iff_stgHasPath {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (p : PosPDV m) (x y : LogicState n) :
    (sys.plsKernel p.toPDV).Reaches x y ↔ x = y ∨ sys.stgHasPath x y := by
  rw [Kernel.reaches_def]
  have hpow (k : ℕ) :
      0 < (sys.plsKernel p.toPDV ^ k) x {y} ↔ 0 < (sys.gammaMat ^ k) (idx y) (idx x) := by
    rw [sys.plsKernel_def, ← Matrix.rowStochastic.toKernel_pow,
      Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos, ← NNReal.coe_pos,
      sys.plsRowStochastic_pow_val, sys.plsMatrix_pow_pos_iff_gammaMat_pow_pos hm p]
  simp_rw [hpow]
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · left
      simp only [pow_zero, Matrix.one_apply] at hk
      split_ifs at hk with hyx
      · exact idx_injective n hyx.symm
      · simp at hk
    · right
      rw [sys.stgHasPath_iff_isReachable hm]
      refine ⟨k + 1, ?_⟩
      have hk' : 0 < (sys.gammaMat ^ (k + 1)) (idx (deltaState n (idx y)))
          (idx (deltaState n (idx x))) := by
        simpa only [idx_deltaState] using hk
      rw [← sys.isKStepReachable_iff_gammaMat_pow_pos hm (Nat.succ_pos k)] at hk'
      simpa only [deltaState_idx] using hk'
  · rintro (rfl | hpath)
    · refine ⟨0, ?_⟩
      simp
    · rw [sys.stgHasPath_iff_isReachable hm] at hpath
      obtain ⟨k, hk⟩ := hpath
      refine ⟨k, ?_⟩
      have hkpos : 0 < k := ((sys.isKStepReachable_def k x y).mp hk).1
      have hk' : sys.IsKStepReachable k (deltaState n (idx x)) (deltaState n (idx y)) := by
        simpa only [deltaState_idx] using hk
      have hpos := (sys.isKStepReachable_iff_gammaMat_pow_pos hm hkpos (idx y) (idx x)).mp hk'
      simpa only [idx_deltaState] using hpos

/-- A subset `C ⊆ Δ_n` is a robustly invariant subset of `sys` iff `C` is invariant under the
PLS transition matrix `\mathbf P(\boldsymbol p^\sigma)` for any strictly positive PDV
`\boldsymbol p^\sigma \succ 0`. -/
theorem SwitchedLDS.isRobustlyInvariant_iff_pls_invariant {n m : ℕ}
    (sys : SwitchedLDS n m) (p : PosPDV m) (C : Set (LogicState n)) :
    sys.IsRobustlyInvariant C ↔
      ∀ x ∈ C, ∑ y ∈ (by classical exact Finset.univ.filter (· ∈ C)),
        sys.plsMatrix p.toPDV (idx y) (idx x) = 1 := by
  classical
  rw [sys.isRobustlyInvariant_iff_forall_step C]
  refine forall₂_congr fun x _ ↦ ?_
  let S : Finset (LogicState n) := Finset.univ.filter (· ∈ C)
  have hsum :
      (∑ y ∈ S, sys.plsMatrix p.toPDV (idx y) (idx x)) =
        ∑ j : Fin m, if sys.step j x ∈ C then p.val j else 0 := by
    simp_rw [sys.plsMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    have hinner :
        (∑ y ∈ S, (sys.L j).val (idx y) (idx x)) =
          if sys.step j x ∈ C then (1 : ℝ) else 0 := by
      have hterm (y : LogicState n) :
          (sys.L j).val (idx y) (idx x) = if y = sys.step j x then 1 else 0 := by
        rw [LogicMatrix.val_apply, ← sys.idx_step j x]
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 (idx_injective n h1))
        · exact False.elim (h1 (congrArg idx h2))
        · rfl
      simp_rw [hterm]
      simp [S, Finset.sum_ite_eq']
    rw [hinner]
    split_ifs <;> simp
  rw [hsum]
  constructor
  · intro hx
    have hite :
        (∑ j : Fin m, if sys.step j x ∈ C then p.val j else 0) =
          ∑ j : Fin m, p.val j :=
      Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with h
        · rfl
        · exact False.elim (h (hx j))
    rw [hite, p.sum_eq_one]
  · intro h1 j
    by_contra hnot
    have hle : ∀ s ∈ (Finset.univ : Finset (Fin m)),
        (if sys.step s x ∈ C then p.val s else 0) ≤ p.val s := by
      intro s _
      split_ifs
      · exact le_rfl
      · exact p.nonneg s
    have hlt_j : (if sys.step j x ∈ C then p.val j else 0) < p.val j := by
      by_cases h : sys.step j x ∈ C
      · exact False.elim (hnot h)
      · simp [h, p.pos j]
    have hlt :
        (∑ s : Fin m, if sys.step s x ∈ C then p.val s else 0) <
          ∑ s : Fin m, p.val s :=
      Finset.sum_lt_sum hle ⟨j, Finset.mem_univ j, hlt_j⟩
    rw [h1, p.sum_eq_one] at hlt
    exact lt_irrefl 1 hlt

private noncomputable def posPDVMin {m : ℕ} (p : PosPDV m) (hm : 0 < m) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ p.val

private theorem posPDVMin_pos {m : ℕ} (p : PosPDV m) (hm : 0 < m) :
    0 < posPDVMin p hm := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ p.val
  rw [posPDVMin, hj]
  exact p.pos j

private theorem posPDVMin_le {m : ℕ} (p : PosPDV m) (hm : 0 < m) (j : Fin m) :
    posPDVMin p hm ≤ p.val j :=
  Finset.inf'_le p.val (Finset.mem_univ j)

private theorem posPDVMin_le_one {m : ℕ} (p : PosPDV m) (hm : 0 < m) :
    posPDVMin p hm ≤ 1 := by
  let j₀ : Fin m := ⟨0, hm⟩
  calc
    posPDVMin p hm ≤ p.val j₀ := posPDVMin_le p hm j₀
    _ ≤ ∑ j : Fin m, p.val j :=
        Finset.single_le_sum (fun j _ ↦ p.nonneg j) (Finset.mem_univ j₀)
    _ = 1 := p.sum_eq_one

private theorem SwitchedLDS.posPDVMin_le_plsMatrix_step {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (p : PosPDV m) (j : Fin m) (w : LogicState n) :
    posPDVMin p hm ≤ sys.plsMatrix p.toPDV (idx (sys.step j w)) (idx w) := by
  rw [sys.plsMatrix_apply]
  have hnonneg : ∀ s ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ p.val s * (sys.L s).val (idx (sys.step j w)) (idx w) := by
    intro s _
    refine mul_nonneg (p.nonneg s) ?_
    rw [LogicMatrix.val_apply]
    split_ifs <;> norm_num
  have hterm : p.val j * (sys.L j).val (idx (sys.step j w)) (idx w) = p.val j := by
    rw [LogicMatrix.val_apply, sys.idx_step]
    simp
  calc
    posPDVMin p hm ≤ p.val j := posPDVMin_le p hm j
    _ = p.val j * (sys.L j).val (idx (sys.step j w)) (idx w) := hterm.symm
    _ ≤ ∑ s : Fin m, p.val s * (sys.L s).val (idx (sys.step j w)) (idx w) :=
        Finset.single_le_sum hnonneg (Finset.mem_univ j)

private theorem SwitchedLDS.posPDVMin_pow_le_plsMatrix_pow_trajPrefix {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (p : PosPDV m)
    (r : ℕ) (σ : Fin r → Fin m) (y : LogicState n) :
    posPDVMin p hm ^ r ≤
      (sys.plsMatrix p.toPDV ^ r) (idx (sys.trajPrefix r σ y)) (idx y) := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      rw [trajPrefix_succ]
      conv_rhs => rw [pow_succ', Matrix.mul_apply]
      set σ' : Fin r → Fin m := fun s ↦ σ s.castSucc
      set w : LogicState n := sys.trajPrefix r σ' y
      set j : Fin m := σ (Fin.last r)
      have hnonneg : ∀ u ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ sys.plsMatrix p.toPDV (idx (sys.step j w)) u *
            (sys.plsMatrix p.toPDV ^ r) u (idx y) :=
        fun u _ ↦ mul_nonneg (sys.plsMatrix_nonneg p.toPDV _ u)
          (sys.plsMatrix_pow_nonneg p.toPDV r u (idx y))
      calc
        posPDVMin p hm ^ (r + 1)
            = posPDVMin p hm * posPDVMin p hm ^ r := pow_succ' _ r
        _ ≤ sys.plsMatrix p.toPDV (idx (sys.step j w)) (idx w) *
              (sys.plsMatrix p.toPDV ^ r) (idx w) (idx y) :=
            mul_le_mul (sys.posPDVMin_le_plsMatrix_step hm p j w) (ih σ')
              (pow_nonneg (posPDVMin_pos p hm).le r)
              (sys.plsMatrix_nonneg p.toPDV _ (idx w))
        _ ≤ ∑ u : Fin n, sys.plsMatrix p.toPDV (idx (sys.step j w)) u *
              (sys.plsMatrix p.toPDV ^ r) u (idx y) :=
            Finset.single_le_sum hnonneg (Finset.mem_univ (idx w))

private theorem SwitchedLDS.exists_le_compl_plsMatrix_pow_ge {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (p : PosPDV m)
    (M : Set (LogicState n)) {y : LogicState n} (hy : y ∉ sys.lris M) :
    ∃ r ≤ n, ∃ z ∈ Mᶜ,
      posPDVMin p hm ^ n ≤ (sys.plsMatrix p.toPDV ^ r) (idx z) (idx y) := by
  simp only [sys.mem_lris_iff hm M y, not_and_or, not_forall] at hy
  have hpmin_pos : 0 < posPDVMin p hm := posPDVMin_pos p hm
  have hpmin_le : posPDVMin p hm ≤ 1 := posPDVMin_le_one p hm
  rcases hy with hyM | ⟨z, hnot⟩
  · refine ⟨0, Nat.zero_le n, y, hyM, ?_⟩
    calc
      posPDVMin p hm ^ n ≤ 1 := pow_le_one₀ hpmin_pos.le hpmin_le
      _ = (sys.plsMatrix p.toPDV ^ 0) (idx y) (idx y) := by simp
  · obtain ⟨hreach, hzM⟩ := hnot
    rw [sys.isReachable_iff_exists_le hm] at hreach
    obtain ⟨r, _, hrn, hrk⟩ := hreach
    obtain ⟨_, σ, hσ⟩ := (sys.isKStepReachable_def r y z).mp hrk
    refine ⟨r, hrn, z, hzM, ?_⟩
    calc
      posPDVMin p hm ^ n ≤ posPDVMin p hm ^ r :=
        pow_le_pow_of_le_one hpmin_pos.le hpmin_le hrn
      _ ≤ (sys.plsMatrix p.toPDV ^ r) (idx (sys.trajPrefix r σ y)) (idx y) :=
        sys.posPDVMin_pow_le_plsMatrix_pow_trajPrefix hm p r σ y
      _ = (sys.plsMatrix p.toPDV ^ r) (idx z) (idx y) := by rw [hσ]

private theorem SwitchedLDS.plsKernel_reaches_of_plsMatrix_pow_pos {n m : ℕ}
    (sys : SwitchedLDS n m) (p : PDV m) {k : ℕ} {x y : LogicState n}
    (hk : 0 < (sys.plsMatrix p ^ k) (idx y) (idx x)) :
    (sys.plsKernel p).Reaches x y := by
  rw [Kernel.reaches_def]
  refine ⟨k, ?_⟩
  rw [sys.plsKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos, ← NNReal.coe_pos,
    sys.plsRowStochastic_pow_val]
  exact hk

private theorem tendsto_range_sum_zero {α : Type*} (f : ℕ → ℕ → α) [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (N : ℕ)
    (hf : ∀ r : ℕ, Filter.Tendsto (f r) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ ↦ ∑ r ∈ Finset.range N, f r k) Filter.atTop (nhds 0) := by
  induction N with
  | zero =>
      simp [tendsto_const_nhds]
  | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      simpa using ih.add (hf N)

/-- Entrance and absorption characterization of asymptotical `M`-stability in distribution for
strictly positive PLS `\mathbf P(\boldsymbol p^\sigma)` (`\boldsymbol p^\sigma \succ 0`):
`\lim_{k → ∞} \mathbb P_{x_0}(X_k \in \mathcal M) = 1` for all `x_0 ∈ Δ_n` iff every state in
`Δ_n` has a directed path in `sys.stg` to the largest robustly invariant subset
`I(\mathcal M)`. -/
theorem SwitchedLDS.pls_isAsymptoticallyStableInDist_iff_forall_exists_path_lris {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (p : PosPDV m) (M : Set (LogicState n)) :
    PLS.IsAsymptoticallyStableInDist sys p.toPDV M ↔
      ∀ x₀ : LogicState n, ∃ y ∈ sys.lris M, sys.stgHasPath x₀ y := by
  classical
  rw [PLS.isAsymptoticallyStableInDist_def]
  constructor
  · intro hstable x₀
    by_contra! hno
    have hnot_lris : ∀ y : LogicState n,
        (sys.plsKernel p.toPDV).Reaches x₀ y → y ∉ sys.lris M := by
      intro y hreach
      rcases (sys.plsKernel_reaches_iff_stgHasPath hm p x₀ y).mp hreach with rfl | hpath
      · intro hx₀
        let j₀ : Fin m := ⟨0, hm⟩
        let y₁ : LogicState n := sys.step j₀ x₀
        have hy₁_lris : y₁ ∈ sys.lris M :=
          (sys.isRobustlyInvariant_iff_forall_step (sys.lris M)).mp
            (sys.isRobustlyInvariant_lris M) x₀ hx₀ j₀
        have hy₁_path : sys.stgHasPath x₀ y₁ := by
          rw [sys.stgHasPath_def]
          exact Relation.TransGen.single ((sys.stg_adj_iff_exists_step hm x₀ y₁).mpr ⟨j₀, rfl⟩)
        exact hno y₁ hy₁_lris hy₁_path
      · intro hy_lris
        exact hno y hy_lris hpath
    let S_Mc : Finset (LogicState n) := Finset.univ.filter (· ∈ Mᶜ)
    have hlower (k : ℕ) :
        posPDVMin p hm ^ n ≤
          ∑ r ∈ Finset.range (n + 1),
            (sys.plsChainLaw p.toPDV x₀).real {w | w (r + k) ∈ Mᶜ} := by
      have hpoint (y : LogicState n) :
          (sys.plsMatrix p.toPDV ^ k) (idx y) (idx x₀) * posPDVMin p hm ^ n ≤
            ∑ r ∈ Finset.range (n + 1), ∑ z ∈ S_Mc,
              (sys.plsMatrix p.toPDV ^ r) (idx z) (idx y) *
                (sys.plsMatrix p.toPDV ^ k) (idx y) (idx x₀) := by
        set q : ℝ := (sys.plsMatrix p.toPDV ^ k) (idx y) (idx x₀)
        rcases eq_or_lt_of_le (sys.plsMatrix_pow_nonneg p.toPDV k (idx y) (idx x₀)) with
            hq0 | hqpos
        · have hq_eq : q = 0 := hq0.symm
          rw [hq_eq, zero_mul]
          refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun z _ ↦ ?_
          exact mul_nonneg (sys.plsMatrix_pow_nonneg p.toPDV r (idx z) (idx y)) le_rfl
        · have hreach : (sys.plsKernel p.toPDV).Reaches x₀ y :=
            sys.plsKernel_reaches_of_plsMatrix_pow_pos p.toPDV hqpos
          obtain ⟨r, hrn, z, hzMc, hbound⟩ :=
            sys.exists_le_compl_plsMatrix_pow_ge hm p M (hnot_lris y hreach)
          have hr_mem : r ∈ Finset.range (n + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le hrn)
          have hz_mem : z ∈ S_Mc :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzMc⟩
          have hnonneg_outer : ∀ r' ∈ Finset.range (n + 1),
              0 ≤ ∑ z' ∈ S_Mc, (sys.plsMatrix p.toPDV ^ r') (idx z') (idx y) * q :=
            fun r' _ ↦ Finset.sum_nonneg fun z' _ ↦
              mul_nonneg (sys.plsMatrix_pow_nonneg p.toPDV r' (idx z') (idx y)) hqpos.le
          have hnonneg_inner : ∀ z' ∈ S_Mc,
              0 ≤ (sys.plsMatrix p.toPDV ^ r) (idx z') (idx y) * q :=
            fun z' _ ↦ mul_nonneg (sys.plsMatrix_pow_nonneg p.toPDV r (idx z') (idx y)) hqpos.le
          calc
            q * posPDVMin p hm ^ n
                ≤ (sys.plsMatrix p.toPDV ^ r) (idx z) (idx y) * q := by
                  rw [mul_comm]
                  exact mul_le_mul_of_nonneg_right hbound hqpos.le
            _ ≤ ∑ z' ∈ S_Mc, (sys.plsMatrix p.toPDV ^ r) (idx z') (idx y) * q :=
                Finset.single_le_sum hnonneg_inner hz_mem
            _ ≤ ∑ r' ∈ Finset.range (n + 1), ∑ z' ∈ S_Mc,
                  (sys.plsMatrix p.toPDV ^ r') (idx z') (idx y) * q :=
                Finset.single_le_sum hnonneg_outer hr_mem
      have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (LogicState n)))
        fun y _ ↦ hpoint y
      have hlhs :
          (∑ y : LogicState n,
            (sys.plsMatrix p.toPDV ^ k) (idx y) (idx x₀) * posPDVMin p hm ^ n) =
              posPDVMin p hm ^ n := by
        rw [← Finset.sum_mul]
        have hcol : (∑ y : LogicState n, (sys.plsMatrix p.toPDV ^ k) (idx y) (idx x₀)) = 1 := by
          trans (∑ i : Fin n, (sys.plsMatrix p.toPDV ^ k) i (idx x₀))
          · exact Fintype.sum_equiv (idxEquiv n) _ _ fun _ ↦ rfl
          · exact sys.sum_col_plsMatrix_pow p.toPDV k (idx x₀)
        rw [hcol, one_mul]
      have hrhs :
          (∑ y : LogicState n, ∑ r ∈ Finset.range (n + 1), ∑ z ∈ S_Mc,
            (sys.plsMatrix p.toPDV ^ r) (idx z) (idx y) *
              (sys.plsMatrix p.toPDV ^ k) (idx y) (idx x₀)) =
            ∑ r ∈ Finset.range (n + 1),
              (sys.plsChainLaw p.toPDV x₀).real {w | w (r + k) ∈ Mᶜ} := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm, sys.plsChainLaw_real_set p.toPDV (r + k) x₀ Mᶜ]
        refine Finset.sum_congr (by ext; simp [S_Mc]) fun z _ ↦ ?_
        rw [pow_add, Matrix.mul_apply]
        exact Fintype.sum_equiv (idxEquiv n) _ _ fun _ ↦ rfl
      rw [hlhs, hrhs] at hsum_all
      exact hsum_all
    have htend_compl :
        Filter.Tendsto
          (fun t : ℕ ↦ (sys.plsChainLaw p.toPDV x₀).real {w | w t ∈ Mᶜ})
          Filter.atTop (nhds 0) := by
      have hsub : (fun t : ℕ ↦ (sys.plsChainLaw p.toPDV x₀).real {w | w t ∈ Mᶜ}) =
          fun t : ℕ ↦ 1 - (sys.plsChainLaw p.toPDV x₀).real {w | w t ∈ M} := by
        ext t
        have hmeas : MeasurableSet {w : ℕ → LogicState n | w t ∈ M} :=
          MeasurableSet.of_discrete.preimage (measurable_pi_apply t)
        have hcompl : {w : ℕ → LogicState n | w t ∈ Mᶜ} =
            ({w : ℕ → LogicState n | w t ∈ M})ᶜ := rfl
        rw [hcompl, measureReal_compl hmeas, probReal_univ]
      rw [hsub]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hstable x₀)
    have htend_sum :
        Filter.Tendsto
          (fun k : ℕ ↦ ∑ r ∈ Finset.range (n + 1),
            (sys.plsChainLaw p.toPDV x₀).real {w | w (r + k) ∈ Mᶜ})
          Filter.atTop (nhds 0) := by
      refine tendsto_range_sum_zero
        (fun r k ↦ (sys.plsChainLaw p.toPDV x₀).real {w | w (r + k) ∈ Mᶜ}) (n + 1) fun r ↦ ?_
      have hshift :
          (fun k : ℕ ↦ (sys.plsChainLaw p.toPDV x₀).real {w | w (r + k) ∈ Mᶜ}) =
            fun k : ℕ ↦ (sys.plsChainLaw p.toPDV x₀).real {w | w (k + r) ∈ Mᶜ} := by
        ext k
        rw [add_comm]
      rw [hshift]
      exact htend_compl.comp (tendsto_add_atTop_nat r)
    have hle0 : posPDVMin p hm ^ n ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend_sum (Eventually.of_forall hlower)
    exact (pow_pos (posPDVMin_pos p hm) n).not_ge hle0
  · intro hreach x₀
    let κ := sys.plsKernel p.toPDV
    let μ := sys.plsChainLaw p.toPDV x₀
    have hpos_reach : ∀ x : LogicState n, ∃ k : ℕ, 0 < (κ ^ k) x (sys.lris M) := by
      intro x
      obtain ⟨y, hy_lris, hpath⟩ := hreach x
      have hkr : κ.Reaches x y :=
        (sys.plsKernel_reaches_iff_stgHasPath hm p x y).mpr (Or.inr hpath)
      obtain ⟨k, hk⟩ := (Kernel.reaches_def x y).mp hkr
      exact ⟨k, hk.trans_le (measure_mono (Set.singleton_subset_iff.mpr hy_lris))⟩
    have hae_hit : ∀ᵐ w ∂μ,
        hittingAfter (fun k w ↦ w k) (sys.lris M) 0 w ≠ ⊤ := by
      change ∀ᵐ w ∂(sys.plsChainLaw p.toPDV x₀),
        hittingAfter (fun k w ↦ w k) (sys.lris M) 0 w ≠ ⊤
      rw [sys.plsChainLaw_def]
      exact κ.ae_hittingAfter_ne_top_of_finite MeasurableSet.of_discrete hpos_reach
        (Measure.dirac x₀)
    have hae_reach : ∀ᵐ w ∂μ, ∀ a b : ℕ, a ≤ b → κ.Reaches (w a) (w b) := by
      change ∀ᵐ w ∂(sys.plsChainLaw p.toPDV x₀), ∀ a b : ℕ, a ≤ b → κ.Reaches (w a) (w b)
      rw [sys.plsChainLaw_def]
      exact κ.ae_forall_reaches (Measure.dirac x₀)
    have hae_ev : ∀ᵐ w ∂μ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → w k ∈ M := by
      filter_upwards [hae_hit, hae_reach] with w hhit hreaches
      have hex : ∃ K : ℕ, w K ∈ sys.lris M := by
        simpa only [ne_eq, hittingAfter_eq_top_iff, zero_le, forall_const, Set.mem_ofPred_eq,
          not_forall, not_not] using hhit
      obtain ⟨K, hK⟩ := hex
      refine ⟨K, fun k hk ↦ ?_⟩
      rcases (sys.plsKernel_reaches_iff_stgHasPath hm p (w K) (w k)).mp
          (hreaches K k hk) with heq | hpath
      · rw [← heq]
        exact sys.lris_subset M hK
      · exact ((sys.mem_lris_iff hm M (w K)).mp hK).2 (w k)
          ((sys.stgHasPath_iff_isReachable hm (w K) (w k)).mp hpath)
    let f : ℕ → (ℕ → LogicState n) → ℝ := fun k w ↦
      ({w' : ℕ → LogicState n | w' k ∈ M}).indicator (fun _ ↦ (1 : ℝ)) w
    have hmeas : ∀ᶠ k in Filter.atTop, AEStronglyMeasurable (f k) μ := by
      refine Eventually.of_forall fun k ↦ ?_
      have hm_ind : Measurable (f k) :=
        measurable_one.indicator (MeasurableSet.of_discrete.preimage (measurable_pi_apply k))
      exact hm_ind.aestronglyMeasurable
    have hbound : ∀ᶠ k in Filter.atTop, ∀ᵐ w ∂μ, ‖f k w‖ ≤ (1 : ℝ) := by
      refine Eventually.of_forall fun k ↦ Eventually.of_forall fun w ↦ ?_
      simp only [f, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> norm_num
    have hae_lim : ∀ᵐ w ∂μ, Filter.Tendsto (fun k : ℕ ↦ f k w) Filter.atTop (nhds (1 : ℝ)) := by
      filter_upwards [hae_ev] with w ⟨K, hK⟩
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
      simp [f, hK k hk]
    have hint := tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℕ → LogicState n ↦ (1 : ℝ)) hmeas hbound (integrable_const (1 : ℝ)) hae_lim
    have hint_eq : (fun k : ℕ ↦ ∫ w, f k w ∂μ) =
        fun k : ℕ ↦ (sys.plsChainLaw p.toPDV x₀).real {w | w k ∈ M} := by
      ext k
      have hmeas_set : MeasurableSet {w : ℕ → LogicState n | w k ∈ M} :=
        MeasurableSet.of_discrete.preimage (measurable_pi_apply k)
      rw [integral_indicator_const _ hmeas_set, smul_eq_mul, mul_one]
    have hconst_eq : (∫ _ : ℕ → LogicState n, (1 : ℝ) ∂μ) = 1 := by
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [hint_eq, hconst_eq] at hint
    exact hint

/-- Finite-time `M`-stability with probability one of PLS `\mathbf P(\boldsymbol p^\sigma)`
(`\boldsymbol p^\sigma \succ 0`) is equivalent to uniform robust `M`-stability of `sys`. -/
theorem SwitchedLDS.pls_isFiniteTimeStableProbOne_iff_isUniformlyRobustlyStable {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (p : PosPDV m) (M : Set (LogicState n)) :
    PLS.IsFiniteTimeStableProbOne sys p.toPDV M ↔ sys.IsUniformlyRobustlyStable M := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  rw [PLS.isFiniteTimeStableProbOne_iff_sum_eq_one,
    ← sys.isFiniteTimeStableRatioOne_iff_isUniformlyRobustlyStable hm M,
    sys.isFiniteTimeStableRatioOne_def]
  let S_M : Finset (LogicState n) := Finset.univ.filter (· ∈ M)
  let S_Mc : Finset (LogicState n) := Finset.univ.filter (· ∈ Mᶜ)
  have hdisj : Disjoint S_M S_Mc :=
    Finset.disjoint_filter.2 fun y _ h1 h2 ↦ h2 h1
  have hunion : S_M ∪ S_Mc = Finset.univ := by
    ext y
    simp only [S_M, S_Mc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      Set.mem_compl_iff, true_and, iff_true]
    exact em (y ∈ M)
  have hsum_eq_iff (f : LogicState n → ℝ) (hf_nonneg : ∀ y, 0 ≤ f y)
      (hf_sum : ∑ y : LogicState n, f y = 1) :
      (∑ y ∈ S_M, f y = 1) ↔ ∀ y ∈ Mᶜ, ¬ (0 < f y) := by
    have hadd : (∑ y ∈ S_M, f y) + (∑ y ∈ S_Mc, f y) = 1 := by
      rw [← Finset.sum_union hdisj, hunion, hf_sum]
    have hcompl_zero : (∑ y ∈ S_M, f y = 1) ↔ (∑ y ∈ S_Mc, f y = 0) := by
      constructor <;> intro h <;> linarith
    rw [hcompl_zero, Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hf_nonneg y)]
    refine forall_congr' fun y ↦ ?_
    simp only [S_Mc, Finset.mem_filter, Finset.mem_univ, true_and]
    refine imp_congr_right fun _ ↦ ?_
    exact ⟨fun h0 hpos ↦ h0.not_gt hpos,
      fun hnot ↦ le_antisymm (not_lt.mp hnot) (hf_nonneg y)⟩
  have hstep_iff (k : ℕ) (x₀ : LogicState n) :
      (∑ y ∈ S_M, (sys.plsMatrix p.toPDV ^ k) (idx y) (idx x₀) = 1) ↔
        sys.reachableRatioSet k x₀ M = 1 := by
    have hp_sum : ∑ y : LogicState n, (sys.plsMatrix p.toPDV ^ k) (idx y) (idx x₀) = 1 := by
      trans (∑ i : Fin n, (sys.plsMatrix p.toPDV ^ k) i (idx x₀))
      · exact Fintype.sum_equiv (idxEquiv n) _ _ fun _ ↦ rfl
      · exact sys.sum_col_plsMatrix_pow p.toPDV k (idx x₀)
    have hg_sum : ∑ y : LogicState n, (sys.gammaMat ^ k) (idx y) (idx x₀) = 1 := by
      rw [← sys.plsMatrix_uniform]
      trans (∑ i : Fin n, (sys.plsMatrix (PDV.uniform m).toPDV ^ k) i (idx x₀))
      · exact Fintype.sum_equiv (idxEquiv n) _ _ fun _ ↦ rfl
      · exact sys.sum_col_plsMatrix_pow (PDV.uniform m).toPDV k (idx x₀)
    have h1 := hsum_eq_iff (fun y ↦ (sys.plsMatrix p.toPDV ^ k) (idx y) (idx x₀))
      (fun y ↦ sys.plsMatrix_pow_nonneg p.toPDV k (idx y) (idx x₀)) hp_sum
    have h2 := hsum_eq_iff (fun y ↦ (sys.gammaMat ^ k) (idx y) (idx x₀))
      (fun y ↦ sys.gammaMat_pow_nonneg k (idx y) (idx x₀)) hg_sum
    have hsupp :
        (∀ y ∈ Mᶜ, ¬ (0 < (sys.plsMatrix p.toPDV ^ k) (idx y) (idx x₀))) ↔
          (∀ y ∈ Mᶜ, ¬ (0 < (sys.gammaMat ^ k) (idx y) (idx x₀))) := by
      refine forall₂_congr fun y _ ↦ not_congr ?_
      exact sys.plsMatrix_pow_pos_iff_gammaMat_pow_pos hm p k (idx y) (idx x₀)
    have hratio :
        sys.reachableRatioSet k x₀ M = ∑ y ∈ S_M, (sys.gammaMat ^ k) (idx y) (idx x₀) := by
      rw [sys.reachableRatioSet_eq_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h := sys.gammaMat_pow_apply k (idx y) (idx x₀)
      simpa only [deltaState_idx] using h.symm
    rw [hratio]
    exact h1.trans (hsupp.trans h2.symm)
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun x₀ k ↦ imp_congr_right fun _ ↦ hstep_iff k x₀

end MarkovBridge

end Papers.arxiv_2210_01015
