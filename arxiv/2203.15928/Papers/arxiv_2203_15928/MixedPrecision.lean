module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v3, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15928.TreeGrafting
public import Papers.arxiv_2203_15928.TreeMartingale

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Precision Summation and Probabilistic Error Bounds for `FABsum`

Formalizes under standard Lean axioms the mixed-precision error analysis (`mixedPrec.tex`):
1. Child-error envelope `CompTree.mixedChildErrorBound` and probability bounds.
2. Ancestor-chain weights (`CompTree.ancestorChainWeightSq`, `CompTree.ancestorChainWeight`),
   Minkowski unrolling, elementary symmetric identity, and closed-form bounds.
3. Internal-only weighted height `CompTree.internalWeightedHeight` and Rademacher counterexample.
4. Two-stage `FABsum` (`fabsumComputedSum`, `fabsumForwardError`, `fabsumMaxBlockHeight`),
   `CompTree.graftUniform` reduction, bounds, and non-vacuity.

## Formalization Notes (`mixedPrec.tex`, `arXiv:2203.15928v3`)

*  (`mixedPrec.tex:52-53`) prints a stray unbound $u$, whereas line 88 derives
  $\lambda_{n,\eta}\sqrt{2\tilde{h}}\exp(\lambda_{n,\eta}^2\tilde{h})$ (`phiWeighted`).
*  (`mixedPrec.tex:50`) requires $\tilde{h}$ to maximize over all vertices
  including leaves (`CompTree.weightedHeight`); `CompTree.internalWeightedHeight` fails w.p. `1`
  (`exists_counterexample_mixPrec_internalWeightedHeight`).
-/

public section
noncomputable section
open Finset MeasureTheory
open scoped Topology ProbabilityTheory
namespace Papers.arxiv_2203_15928
private lemma sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  let A := Real.sqrt (∑ i ∈ s, a i ^ 2); let B := Real.sqrt (∑ i ∈ s, b i ^ 2)
  have hA : A ^ 2 = ∑ i ∈ s, a i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB : B ^ 2 = ∑ i ∈ s, b i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcross : ∑ i ∈ s, a i * b i ≤ A * B := (le_abs_self _).trans (le_of_sq_le_sq
    (by rw [sq_abs, mul_pow, hA, hB]; exact sum_mul_sq_le_sq_mul_sq s a b) (by positivity))
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  calc ∑ i ∈ s, (a i + b i) ^ 2
      = (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + ∑ i ∈ s, b i ^ 2 := by
        simp_rw [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
    _ ≤ (A + B) ^ 2 := by linarith [show A ^ 2 + 2 * (A * B) + B ^ 2 = (A + B) ^ 2 by ring]
private lemma prod_one_add_sub_one_eq_sum_Icc_of_card_le {α : Type*} (S : Finset α)
    {H : ℕ} (hH : S.card ≤ H) (g : α → ℝ) :
    (∏ x ∈ S, (1 + g x)) - 1 = ∑ r ∈ Icc 1 H, ∑ t ∈ S.powersetCard r, ∏ x ∈ t, g x := by
  have hpow : ∏ x ∈ S, (1 + g x) = ∑ r ∈ range (H + 1), ∑ t ∈ S.powersetCard r, ∏ x ∈ t, g x := by
    rw [prod_one_add, sum_powerset]
    refine sum_subset (range_mono (Nat.add_le_add_right hH 1)) fun r _ hr ↦ ?_
    rw [powersetCard_eq_empty.mpr (by simp only [mem_range, not_lt] at hr; omega), sum_empty]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos H)] at hpow
  change _ = _ + ∑ r ∈ Icc 1 H, _ at hpow
  rw [powersetCard_zero, sum_singleton, prod_empty] at hpow; linarith
namespace CompTree
variable {n : ℕ}
/-! ### 1. Mixed-precision child-error envelope and recurrence-based concentration -/
/-- Recursive envelope $F_{k,m,\eta}$ bounding $|f_k|$ under per-node unit roundoffs $u_j$. -/
def mixedChildErrorBound (T : CompTree n) (x : Fin n → ℝ) (m : ℕ) (u : Fin (n - 1) → ℝ)
    (η : ℝ) (k : Fin (n - 1)) : ℝ :=
  lambdaParam m η * Real.sqrt (∑ j ∈ (univ.filter (fun j ↦ T.InternalLt j k)).attach,
    (u j.1 * (|T.exactPartialSum x j.1| + T.mixedChildErrorBound x m u η j.1)) ^ 2)
termination_by k.val
decreasing_by exact (mem_filter.mp j.2).2.lt
theorem mixedChildErrorBound_eq (T : CompTree n) (x : Fin n → ℝ) (m : ℕ)
    (u : Fin (n - 1) → ℝ) (η : ℝ) (k : Fin (n - 1)) :
    T.mixedChildErrorBound x m u η k = lambdaParam m η * Real.sqrt
      (∑ j : Fin (n - 1) with T.InternalLt j k,
        (u j * (|T.exactPartialSum x j| + T.mixedChildErrorBound x m u η j)) ^ 2) := by
  rw [mixedChildErrorBound, sum_attach (univ.filter (fun j ↦ T.InternalLt j k))
    (fun j ↦ (u j * (|T.exactPartialSum x j| + T.mixedChildErrorBound x m u η j)) ^ 2)]
theorem mixedChildErrorBound_of_isLeafPairNode (T : CompTree n) (x : Fin n → ℝ) (m : ℕ)
    (u : Fin (n - 1) → ℝ) (η : ℝ) {k : Fin (n - 1)} (hk : T.IsLeafPairNode k) :
    T.mixedChildErrorBound x m u η k = 0 := by
  rw [T.mixedChildErrorBound_eq, show univ.filter (fun j ↦ T.InternalLt j k) = ∅ by
    ext j; simp [T.not_internalLt_of_isLeafPairNode hk]]; simp
theorem mixedChildErrorBound_zero_index (T : CompTree n) (hn : 2 ≤ n) (x : Fin n → ℝ) (m : ℕ)
    (u : Fin (n - 1) → ℝ) (η : ℝ) : T.mixedChildErrorBound x m u η ⟨0, by omega⟩ = 0 :=
  T.mixedChildErrorBound_of_isLeafPairNode x m u η (T.isLeafPairNode_zero hn)
@[simp, grind =] theorem mixedChildErrorBound_zero_count (T : CompTree n) (x : Fin n → ℝ)
    (u : Fin (n - 1) → ℝ) (η : ℝ) (k : Fin (n - 1)) : T.mixedChildErrorBound x 0 u η k = 0 := by
  rw [T.mixedChildErrorBound_eq, lambdaParam_zero]; simp
theorem mixedChildErrorBound_nonneg (T : CompTree n) (x : Fin n → ℝ) (m : ℕ)
    (u : Fin (n - 1) → ℝ) (η : ℝ) (k : Fin (n - 1)) : 0 ≤ T.mixedChildErrorBound x m u η k := by
  rw [T.mixedChildErrorBound_eq]; exact mul_nonneg (lambdaParam_nonneg m η) (Real.sqrt_nonneg _)
/-- In uniform precision `u ≡ u₀` (`0 ≤ u₀`), `mixedChildErrorBound` equals `childErrorBound`. -/
theorem mixedChildErrorBound_const (T : CompTree n) (x : Fin n → ℝ) (m : ℕ) {u₀ : ℝ}
    (hu₀ : 0 ≤ u₀) (η : ℝ) (k : Fin (n - 1)) :
    T.mixedChildErrorBound x m (fun _ ↦ u₀) η k = T.childErrorBound x m u₀ η k := by
  rw [T.mixedChildErrorBound_eq, T.childErrorBound_eq]
  have hsum : ∑ j with T.InternalLt j k,
        (u₀ * (|T.exactPartialSum x j| + T.mixedChildErrorBound x m (fun _ ↦ u₀) η j)) ^ 2 =
      u₀ ^ 2 * ∑ j with T.InternalLt j k,
        (|T.exactPartialSum x j| + T.childErrorBound x m u₀ η j) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
    have hlt : j.val < k.val := (mem_filter.mp hj).2.lt
    rw [T.mixedChildErrorBound_const x m hu₀ η j, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg u₀), Real.sqrt_sq hu₀]; ring
termination_by k.val
theorem mixedChildErrorBound_mono_count (T : CompTree n) (x : Fin n → ℝ) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (u : Fin (n - 1) → ℝ) {η : ℝ} (hη0 : 0 < η) (k : Fin (n - 1)) :
    T.mixedChildErrorBound x m₁ u η k ≤ T.mixedChildErrorBound x m₂ u η k := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · rw [T.mixedChildErrorBound_zero_count]; exact T.mixedChildErrorBound_nonneg x m₂ u η k
  · rw [T.mixedChildErrorBound_eq, T.mixedChildErrorBound_eq]
    refine mul_le_mul (lambdaParam_mono_left hm₁ hm hη0)
      (Real.sqrt_le_sqrt (sum_le_sum fun j hj ↦ ?_)) (Real.sqrt_nonneg _)
      (lambdaParam_nonneg m₂ η)
    have hlt : j.val < k.val := (mem_filter.mp hj).2.lt; rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg (abs_nonneg _) (T.mixedChildErrorBound_nonneg x m₁ u η j))
      (add_le_add le_rfl (T.mixedChildErrorBound_mono_count x hm u hη0 j)) 2) (sq_nonneg (u j))
termination_by k.val

section MixedProbBounds
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Simultaneous mixed-precision child-error concentration**: `|f_k| ≤ F_{k,\tilde{n},\eta}`
for all `k` w.p. `≥ 1 - η`. -/
theorem measureReal_forall_abs_childError_le_mixed (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hη0 : 0 < η) (hη1 : η < 1)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - η ≤ P.real {ω | ∀ k : Fin (n - 1), |T.childError x (fun j ↦ d j ω) k| ≤
      T.mixedChildErrorBound x T.numNonLeafParentNodes u η k} := by
  let m := T.numNonLeafParentNodes; let f k ω := T.childError x (fun j ↦ d j ω) k
  let F k := T.mixedChildErrorBound x m u η k; let G : Set Ω := {ω | ∀ k, |f k ω| ≤ F k}
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hleaf k : T.IsLeafPairNode k := by
      have hemp := card_eq_zero.mp (T.numNonLeafParentNodes_def.symm.trans hm0)
      by_contra hnk; exact notMem_empty k (hemp ▸ mem_filter.mpr ⟨mem_univ k, hnk⟩)
    change 1 - η ≤ P.real G; rw [show G = Set.univ from Set.eq_univ_of_forall fun ω k ↦ by
      simp [f, F, T.childError_of_isLeafPairNode x _ (hleaf k),
        T.mixedChildErrorBound_of_isLeafPairNode x m u η (hleaf k)], probReal_univ]; linarith
  · have hG_meas : MeasurableSet G := by
      rw [show G = ⋂ k, {ω | |f k ω| ≤ F k} by ext; simp [G]]
      exact MeasurableSet.iInter fun k ↦ measurableSet_le
        (((T.stronglyMeasurable_childError x hd.stronglyMeasurable k).mono
          ((roundoffFiltration d hd.stronglyMeasurable).le k.val)).norm.measurable)
          measurable_const
    let S_nl := univ.filter (fun k ↦ ¬ T.IsLeafPairNode k)
    let B k : Set Ω := {ω | (∀ j : Fin (n - 1), j.val < k.val → |f j ω| ≤ F j) ∧ F k < |f k ω|}
    have hGc_sub : Gᶜ ⊆ ⋃ k ∈ S_nl, B k := by
      intro ω hω; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω; push Not at hω
      let bad := univ.filter (fun k ↦ F k < |f k ω|)
      have hbad : bad.Nonempty := let ⟨k, hk⟩ := hω; ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
      let k₀ := bad.min' hbad
      refine Set.mem_biUnion (mem_filter.mpr ⟨mem_univ k₀, fun hleaf ↦ by
        have hk₀ := (mem_filter.mp (min'_mem bad hbad)).2; dsimp only [f, F] at hk₀
        rw [T.childError_of_isLeafPairNode x _ hleaf,
          T.mixedChildErrorBound_of_isLeafPairNode x m u η hleaf, abs_zero] at hk₀
        exact lt_irrefl 0 hk₀⟩) ⟨fun j hj ↦ not_lt.mp fun hlt ↦ not_le_of_gt hj
          (min'_le bad j (mem_filter.mpr ⟨mem_univ j, hlt⟩)),
          (mem_filter.mp (min'_mem bad hbad)).2⟩
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    let δ' := η / (m : ℝ); have hδ'0 : 0 < δ' := div_pos hη0 hm_r
    have hδ'1 : δ' < 1 := (div_le_self hη0.le (Nat.one_le_cast.mpr hm_pos)).trans_lt hη1
    have haz : azumaFactor δ' = lambdaParam m η := by
      rw [azumaFactor_def, lambdaParam_def]; congr 2; dsimp only [δ']; field_simp [hm_r.ne']
    have hB_le : ∀ k ∈ S_nl, P.real (B k) ≤ δ' := fun k _ ↦ by
      let A j ω := if T.InternalLt j k then T.exactPartialSum x j + f j ω else 0
      let C j := if T.InternalLt j k then |T.exactPartialSum x j| + F j else 0
      have hA j : StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable j.val] (A j) := by
        dsimp only [A, f]; split_ifs
        exacts [stronglyMeasurable_const.add
          (T.stronglyMeasurable_childError x hd.stronglyMeasurable j), stronglyMeasurable_const]
      have hC j : 0 ≤ C j := by
        dsimp only [C]; split_ifs
        exacts [add_nonneg (abs_nonneg _) (T.mixedChildErrorBound_nonneg x m u η j), le_rfl]
      refine (measureReal_mono ?_).trans
        (hd.measureReal_good_inter_abs_sum_gt_le hu hA hC hδ'0 hδ'1)
      rintro ω ⟨hprev, hgt⟩; refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp only [A, C]; split_ifs with hjk
        exacts [(abs_add_le _ _).trans (add_le_add le_rfl (hprev j hjk.lt)), by simp]
      · rw [show ∑ j, A j ω * d j ω = f k ω by
            dsimp only [A, f]; rw [T.childError_eq_sum_descendants, sum_filter]
            exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
          show Real.sqrt (∑ j, (C j * u j) ^ 2) * azumaFactor δ' = F k by
            rw [show ∑ j, (C j * u j) ^ 2 = ∑ j with T.InternalLt j k,
              (u j * (|T.exactPartialSum x j| + F j)) ^ 2 by
              rw [sum_filter]; exact sum_congr rfl fun j _ ↦ by
                dsimp only [C]; split_ifs <;> ring,
              haz]; dsimp only [F]; rw [T.mixedChildErrorBound_eq]; ring]
        exact hgt
    have hGc_le : P.real Gᶜ ≤ η := (measureReal_mono hGc_sub (measure_ne_top P _)).trans
      ((measureReal_biUnion_finset_le S_nl B).trans ((sum_le_sum hB_le).trans_eq (by
        rw [sum_const, T.numNonLeafParentNodes_def.symm, nsmul_eq_mul,
          mul_div_cancel₀ η hm_r.ne'])))
    change 1 - η ≤ P.real G; linarith [probReal_compl_eq_one_sub (μ := P) hG_meas]
/-- **Sharpened mixed-precision recurrence forward-error bound** (`T.numNonLeafParentNodes`),
holding w.p. `≥ 1 - (δ + η)`. -/
theorem measureReal_abs_forwardError_le_mixedChildErrorBound_ntilde (T : CompTree n)
    (x : Fin n → ℝ) {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      azumaFactor δ * Real.sqrt (∑ j : Fin (n - 1),
        (u j * (|T.exactPartialSum x j| +
          T.mixedChildErrorBound x T.numNonLeafParentNodes u η j)) ^ 2)} := by
  let A j ω := T.exactPartialSum x j + T.childError x (fun i ↦ d i ω) j
  let C j := |T.exactPartialSum x j| + T.mixedChildErrorBound x T.numNonLeafParentNodes u η j
  have hA j : StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable j.val] (A j) :=
    stronglyMeasurable_const.add (T.stronglyMeasurable_childError x hd.stronglyMeasurable j)
  have hC j : 0 ≤ C j := add_nonneg (abs_nonneg _) (T.mixedChildErrorBound_nonneg x _ u η j)
  refine (hd.measureReal_abs_sum_le_of_good hu hA hC hδ0 (by linarith)
    ((T.measureReal_forall_abs_childError_le_mixed x hu hη0 hη1 hd).trans
      (measureReal_mono fun ω hω j ↦ (abs_add_le _ _).trans
        (add_le_add le_rfl (hω j))))).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢; rw [T.forwardError_eq_sum_childError]
  exact hω.trans_eq (by rw [mul_comm]; congr 2; exact sum_congr rfl fun _ _ ↦ by ring)
/-- **Mixed-precision recurrence forward-error bound** (union count `n`), w.p. `≥ 1 - (δ + η)`. -/
theorem measureReal_abs_forwardError_le_mixedChildErrorBound (T : CompTree n)
    (x : Fin n → ℝ) {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      azumaFactor δ * Real.sqrt (∑ j : Fin (n - 1),
        (u j * (|T.exactPartialSum x j| + T.mixedChildErrorBound x n u η j)) ^ 2)} := by
  refine (T.measureReal_abs_forwardError_le_mixedChildErrorBound_ntilde x hu hη0 hη1 hδ0 hδ1
    hd).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_le_sum fun j _ ↦ ?_))
    (azumaFactor_nonneg δ))
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg (abs_nonneg _) (T.mixedChildErrorBound_nonneg x _ u η j))
    (add_le_add le_rfl (T.mixedChildErrorBound_mono_count x
      T.numNonLeafParentNodes_lt.le u hη0 j)) 2) (sq_nonneg (u j))

end MixedProbBounds

/-! ### 2. Ancestor-chain weights and closed-form weighted-height bounds -/

/-- Squared strict-ancestor chain weight $T_{k,r}^2$. -/
def ancestorChainWeightSq (T : CompTree n) (u : Fin (n - 1) → ℝ) (k : Fin (n - 1)) (r : ℕ) : ℝ :=
  ∑ c ∈ T.strictAncestorChains (Sum.inr k) r, ∏ i : Fin r, u (c i) ^ 2
/-- Euclidean strict-ancestor chain weight $T_{k,r} = \sqrt{T_{k,r}^2}$. -/
def ancestorChainWeight (T : CompTree n) (u : Fin (n - 1) → ℝ) (k : Fin (n - 1)) (r : ℕ) : ℝ :=
  Real.sqrt (T.ancestorChainWeightSq u k r)
theorem ancestorChainWeightSq_def (T : CompTree n) (u : Fin (n - 1) → ℝ) (k : Fin (n - 1))
    (r : ℕ) : T.ancestorChainWeightSq u k r =
      ∑ c ∈ T.strictAncestorChains (Sum.inr k) r, ∏ i : Fin r, u (c i) ^ 2 := by rfl
theorem ancestorChainWeight_def (T : CompTree n) (u : Fin (n - 1) → ℝ) (k : Fin (n - 1)) (r : ℕ) :
    T.ancestorChainWeight u k r = Real.sqrt (T.ancestorChainWeightSq u k r) := by rfl
theorem ancestorChainWeightSq_nonneg (T : CompTree n) (u : Fin (n - 1) → ℝ) (k : Fin (n - 1))
    (r : ℕ) : 0 ≤ T.ancestorChainWeightSq u k r :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ sq_nonneg _
theorem ancestorChainWeight_nonneg (T : CompTree n) (u : Fin (n - 1) → ℝ) (k : Fin (n - 1))
    (r : ℕ) : 0 ≤ T.ancestorChainWeight u k r := Real.sqrt_nonneg _
theorem ancestorChainWeight_sq (T : CompTree n) (u : Fin (n - 1) → ℝ) (k : Fin (n - 1)) (r : ℕ) :
    T.ancestorChainWeight u k r ^ 2 = T.ancestorChainWeightSq u k r :=
  Real.sq_sqrt (T.ancestorChainWeightSq_nonneg u k r)
@[simp, grind =] theorem ancestorChainWeightSq_zero (T : CompTree n) (u : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) : T.ancestorChainWeightSq u k 0 = 1 := by
  rw [T.ancestorChainWeightSq_def, T.sum_strictAncestorChains_prod (Sum.inr k) 0
    (fun m ↦ u m ^ 2), powersetCard_zero, sum_singleton, prod_empty]
@[simp, grind =] theorem ancestorChainWeight_zero (T : CompTree n) (u : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) : T.ancestorChainWeight u k 0 = 1 := by
  rw [T.ancestorChainWeight_def, T.ancestorChainWeightSq_zero, Real.sqrt_one]
theorem ancestorChainWeightSq_eq_zero_of_height_le (T : CompTree n) (u : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) {r : ℕ} (hr : T.height ≤ r) : T.ancestorChainWeightSq u k r = 0 := by
  rw [T.ancestorChainWeightSq_def,
    card_eq_zero.mp (T.card_strictAncestorChains_inr_eq_zero_of_height_le k hr), sum_empty]
theorem ancestorChainWeight_eq_zero_of_height_le (T : CompTree n) (u : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) {r : ℕ} (hr : T.height ≤ r) : T.ancestorChainWeight u k r = 0 := by
  rw [T.ancestorChainWeight_def, T.ancestorChainWeightSq_eq_zero_of_height_le u k hr,
    Real.sqrt_zero]

private lemma sum_ancestorChainWeightSq_mul_of_internalLt (T : CompTree n)
    (u : Fin (n - 1) → ℝ) (j₂ : Fin (n - 1)) (r : ℕ) :
    ∑ j₁ : Fin (n - 1) with T.InternalLt j₂ j₁, T.ancestorChainWeightSq u j₁ r * u j₁ ^ 2 =
      T.ancestorChainWeightSq u j₂ (r + 1) := by
  rw [show (∑ j₁ with T.InternalLt j₂ j₁, T.ancestorChainWeightSq u j₁ r * u j₁ ^ 2) =
      ∑ p ∈ (univ.filter (fun j₁ ↦ T.InternalLt j₂ j₁)).sigma
        (fun j₁ ↦ T.strictAncestorChains (Sum.inr j₁) r),
        u p.1 ^ 2 * ∏ i : Fin r, u (p.2 i) ^ 2 by
    rw [sum_sigma]; refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [T.ancestorChainWeightSq_def, sum_mul]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _,
    T.ancestorChainWeightSq_def]
  refine sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ (fun ⟨j₁, c₁⟩ _ ⟨j₁', c₂⟩ _ h ↦ by
    obtain rfl : j₁ = j₁' := by simpa [Fin.cons_zero] using congrFun h 0
    obtain rfl : c₁ = c₂ := by simpa [Fin.tail_cons] using congrArg Fin.tail h
    rfl) ?_ ?_
  · rintro ⟨j₁, c⟩ hp
    simp only [mem_sigma, mem_filter, mem_univ, true_and, T.mem_strictAncestorChains,
      T.isStrictAncestorChain_iff_strictMono, T.mem_strictAncestors, ← T.internalLt_def] at hp ⊢
    rcases hp with ⟨hj₂j₁, hc_mem, hc_mono⟩
    refine ⟨Fin.cases hj₂j₁ fun i ↦ hj₂j₁.trans (hc_mem i), fun a b ↦ Fin.cases ?_ (fun i ↦ ?_) a⟩
    · exact Fin.cases (fun h ↦ absurd h (lt_irrefl 0)) (fun j _ ↦ (hc_mem j).lt) b
    · exact Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _))
        (fun j h ↦ hc_mono (Fin.succ_lt_succ_iff.mp h)) b
  · intro c hc; rcases (T.isStrictAncestorChain_iff_strictMono _ _).mp
      ((T.mem_strictAncestorChains _ _).mp hc) with ⟨hc_mem, hc_mono⟩
    refine ⟨⟨c 0, Fin.tail c⟩, ?_, Fin.cons_self_tail c⟩
    simp only [mem_sigma, mem_filter, mem_univ, true_and, T.mem_strictAncestorChains,
      T.isStrictAncestorChain_iff_strictMono]
    exact ⟨by rw [T.internalLt_def, ← T.mem_strictAncestors]; exact hc_mem 0, fun i ↦ by
      rw [T.mem_strictAncestors, ← T.internalLt_def]
      exact (T.internalLt_iff_lt_of_mem_strictAncestors (hc_mem 0) (hc_mem i.succ)).mpr
        (hc_mono (Fin.succ_pos i)), fun i j h ↦ hc_mono (Fin.succ_lt_succ_iff.mpr h)⟩
  · rintro ⟨j₁, c⟩ _; rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]

/-- **Deterministic Minkowski unrolling of `CompTree.mixedChildErrorBound` along strict ancestor
chains**. -/
theorem sqrt_sum_mul_abs_add_mixedChildErrorBound_sq_le_ancestorChainSum (T : CompTree n)
    (x : Fin n → ℝ) (m : ℕ) (u : Fin (n - 1) → ℝ) (η : ℝ) :
    Real.sqrt (∑ j : Fin (n - 1),
      (u j * (|T.exactPartialSum x j| + T.mixedChildErrorBound x m u η j)) ^ 2) ≤
      ∑ r ∈ Finset.range (T.height + 1), lambdaParam m η ^ r *
        Real.sqrt (∑ k : Fin (n - 1),
          T.ancestorChainWeight u k r ^ 2 * u k ^ 2 * T.exactPartialSum x k ^ 2) := by
  let lam := lambdaParam m η; have hlam := lambdaParam_nonneg m η
  let s := T.exactPartialSum x; let F := T.mixedChildErrorBound x m u η
  let term r := Real.sqrt (∑ k, T.ancestorChainWeight u k r ^ 2 * u k ^ 2 * s k ^ 2)
  let Q r := Real.sqrt (∑ k, T.ancestorChainWeightSq u k r * u k ^ 2 * F k ^ 2)
  have hQ_step (r : ℕ) : Q r ≤ lam * term (r + 1) + lam * Q (r + 1) := by
    have hF j₁ : F j₁ ^ 2 = lam ^ 2 * ∑ j₂ with T.InternalLt j₂ j₁,
        (u j₂ * (|s j₂| + F j₂)) ^ 2 := by
      dsimp only [F, s, lam]
      rw [T.mixedChildErrorBound_eq, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsum_eq : ∑ j₁, T.ancestorChainWeightSq u j₁ r * u j₁ ^ 2 * F j₁ ^ 2 =
        lam ^ 2 * ∑ j₂, T.ancestorChainWeightSq u j₂ (r + 1) * (u j₂ * (|s j₂| + F j₂)) ^ 2 := by
      rw [show ∑ j₁, T.ancestorChainWeightSq u j₁ r * u j₁ ^ 2 * F j₁ ^ 2 = lam ^ 2 *
          ∑ j₁ : Fin (n - 1), ∑ j₂ : Fin (n - 1), (if T.InternalLt j₂ j₁ then
            (T.ancestorChainWeightSq u j₁ r * u j₁ ^ 2) * (u j₂ * (|s j₂| + F j₂)) ^ 2 else 0) by
        rw [mul_sum]; refine sum_congr rfl fun j₁ _ ↦ ?_
        rw [hF j₁, show (∑ j₂ : Fin (n - 1) with T.InternalLt j₂ j₁,
            (u j₂ * (|s j₂| + F j₂)) ^ 2) = ∑ j₂ : Fin (n - 1),
              if T.InternalLt j₂ j₁ then (u j₂ * (|s j₂| + F j₂)) ^ 2 else 0 from sum_filter _ _,
          ← mul_assoc, mul_sum (s := univ), mul_sum (s := univ)]
        exact sum_congr rfl fun j₂ _ ↦ by split_ifs <;> ring, sum_comm]
      exact congrArg (lam ^ 2 * ·) (sum_congr rfl fun j₂ _ ↦ by
        rw [← sum_filter, ← sum_mul, T.sum_ancestorChainWeightSq_mul_of_internalLt u j₂ r])
    let w j₂ := T.ancestorChainWeight u j₂ (r + 1) * |u j₂|
    have hw j₂ : w j₂ ^ 2 = T.ancestorChainWeightSq u j₂ (r + 1) * u j₂ ^ 2 := by
      dsimp only [w]; rw [mul_pow, T.ancestorChainWeight_sq, sq_abs]
    have ht1 : Real.sqrt (∑ j₂, (w j₂ * |s j₂|) ^ 2) = term (r + 1) := by
      dsimp only [term]; congr 1
      exact sum_congr rfl fun j₂ _ ↦ by rw [mul_pow, hw j₂, ← T.ancestorChainWeight_sq, sq_abs]
    have ht2 : Real.sqrt (∑ j₂, (w j₂ * F j₂) ^ 2) = Q (r + 1) := by
      dsimp only [Q]; congr 1; exact sum_congr rfl fun j₂ _ ↦ by rw [mul_pow, hw j₂]
    rw [show Q r = lam * Real.sqrt (∑ j₂, (w j₂ * |s j₂| + w j₂ * F j₂) ^ 2) by
      dsimp only [Q]; rw [hsum_eq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]; congr 2
      exact sum_congr rfl fun j₂ _ ↦ by rw [← mul_add, mul_pow, mul_pow, hw j₂]; ring]
    exact (mul_le_mul_of_nonneg_left ((sqrt_sum_add_sq_le univ (fun j ↦ w j * |s j|)
      (fun j ↦ w j * F j)).trans_eq (by rw [ht1, ht2])) hlam).trans_eq (by ring)
  have hQ_iter (d : ℕ) : Q 0 ≤ (∑ r ∈ Icc 1 d, lam ^ r * term r) + lam ^ d * Q d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_Icc_succ_top (Nat.le_add_left 1 d)]
      linarith [mul_le_mul_of_nonneg_left (hQ_step d) (pow_nonneg hlam d),
        show lam ^ d * (lam * term (d + 1) + lam * Q (d + 1)) =
          lam ^ (d + 1) * term (d + 1) + lam ^ (d + 1) * Q (d + 1) by ring]
  have hQ_top : Q T.height = 0 := by
    dsimp only [Q]; rw [sum_eq_zero fun k _ ↦ by
      rw [T.ancestorChainWeightSq_eq_zero_of_height_le u k le_rfl]; simp, Real.sqrt_zero]
  have hbase : Real.sqrt (∑ j, (u j * (|s j| + F j)) ^ 2) ≤ term 0 + Q 0 := by
    rw [show ∑ j, (u j * (|s j| + F j)) ^ 2 = ∑ j, (|u j| * |s j| + |u j| * F j) ^ 2 from
      sum_congr rfl fun j _ ↦ by rw [← mul_add, mul_pow, mul_pow, sq_abs]]
    refine (sqrt_sum_add_sq_le univ (fun j ↦ |u j| * |s j|) (fun j ↦ |u j| * F j)).trans_eq ?_
    rw [show Real.sqrt (∑ j, (|u j| * |s j|) ^ 2) = term 0 by
        dsimp only [term]; congr 1; exact sum_congr rfl fun k _ ↦ by
          rw [T.ancestorChainWeight_zero, one_pow, one_mul, mul_pow, sq_abs, sq_abs],
      show Real.sqrt (∑ j, (|u j| * F j) ^ 2) = Q 0 by
        dsimp only [Q]; congr 1; exact sum_congr rfl fun k _ ↦ by
          rw [T.ancestorChainWeightSq_zero, one_mul, mul_pow, sq_abs]]
  have htop := hQ_iter T.height; rw [hQ_top, mul_zero, add_zero] at htop
  change Real.sqrt (∑ j, (u j * (|s j| + F j)) ^ 2) ≤ ∑ r ∈ range (T.height + 1), lam ^ r * term r
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos T.height), pow_zero, one_mul]
  change _ ≤ term 0 + ∑ r ∈ Icc 1 T.height, _; linarith

/-- **Elementary symmetric product identity for strict-ancestor chain weights**. -/
theorem sum_two_pow_mul_ancestorChainWeight_sq (T : CompTree n) (u : Fin (n - 1) → ℝ)
    (lam : ℝ) (k : Fin (n - 1)) :
    ∑ r ∈ Finset.Icc 1 T.height, (2 : ℝ) ^ r * lam ^ (2 * r) * T.ancestorChainWeight u k r ^ 2 =
      (∏ l ∈ T.strictAncestors (Sum.inr k), (1 + 2 * lam ^ 2 * u l ^ 2)) - 1 := by
  rw [prod_one_add_sub_one_eq_sum_Icc_of_card_le (T.strictAncestors (Sum.inr k))
    (T.card_strictAncestors_inr_le_height k) (fun l ↦ 2 * lam ^ 2 * u l ^ 2)]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [T.ancestorChainWeight_sq, T.ancestorChainWeightSq_def,
    T.sum_strictAncestorChains_prod (Sum.inr k) r (fun l ↦ u l ^ 2), mul_sum]
  exact sum_congr rfl fun t ht ↦ by
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ht).2, mul_pow, ← pow_mul]

/-- **Closed-form deterministic bound on `CompTree.mixedChildErrorBound`**. -/
theorem sqrt_sum_mul_abs_add_mixedChildErrorBound_sq_le_phiWeighted (T : CompTree n)
    (x : Fin n → ℝ) (m : ℕ) (u : Fin (n - 1) → ℝ) (η : ℝ) :
    Real.sqrt (∑ j : Fin (n - 1),
      (u j * (|T.exactPartialSum x j| + T.mixedChildErrorBound x m u η j)) ^ 2) ≤
      (1 + phiWeighted m (T.weightedHeight u) η) *
        Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2) := by
  let lam := lambdaParam m η; let hTilde := T.weightedHeight u
  have hh_nn := T.weightedHeight_nonneg u
  let S := Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2)
  let term r :=
    Real.sqrt (∑ k, T.ancestorChainWeight u k r ^ 2 * u k ^ 2 * T.exactPartialSum x k ^ 2)
  have hIcc : ∑ r ∈ Icc 1 T.height, lam ^ r * term r ≤ phiWeighted m hTilde η * S := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (phiWeighted_nonneg m hTilde η) (Real.sqrt_nonneg _))
    have hcs : (∑ r ∈ Icc 1 T.height, lam ^ r * term r) ^ 2 ≤ ∑ k,
        (∑ r ∈ Icc 1 T.height, (2 : ℝ) ^ r * lam ^ (2 * r) * T.ancestorChainWeight u k r ^ 2) *
          (u k * T.exactPartialSum x k) ^ 2 := by
      calc (∑ r ∈ Icc 1 T.height, lam ^ r * term r) ^ 2
          ≤ ∑ r ∈ Icc 1 T.height, (2 : ℝ) ^ r * (lam ^ r * term r) ^ 2 :=
            sq_sum_Icc_le_sum_two_pow_mul_sq (fun r ↦ lam ^ r * term r) T.height
        _ = ∑ r ∈ Icc 1 T.height, ∑ k, ((2 : ℝ) ^ r * lam ^ (2 * r) *
              T.ancestorChainWeight u k r ^ 2) * (u k * T.exactPartialSum x k) ^ 2 := by
            refine sum_congr rfl fun r _ ↦ ?_; dsimp only [term]
            rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity), ← mul_assoc, mul_sum]
            exact sum_congr rfl fun _ _ ↦ by rw [← pow_mul, Nat.mul_comm r 2]; ring
        _ = _ := by rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (sum_mul _ _ _).symm
    have hinner k : ∑ r ∈ Icc 1 T.height,
        (2 : ℝ) ^ r * lam ^ (2 * r) * T.ancestorChainWeight u k r ^ 2 ≤
          2 * lam ^ 2 * hTilde * Real.exp (2 * lam ^ 2 * hTilde) := by
      let hk := T.weightedDepth u (Sum.inr k)
      have hhk : hk ≤ hTilde := T.weightedDepth_le_weightedHeight u (Sum.inr k)
      have hprod : ∏ l ∈ T.strictAncestors (Sum.inr k), (1 + 2 * lam ^ 2 * u l ^ 2) ≤
          Real.exp (2 * lam ^ 2 * hk) :=
        (Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity).trans_eq
          (by dsimp only [hk]; rw [T.weightedDepth_def, mul_sum])
      have hmono : 2 * lam ^ 2 * hk * Real.exp (2 * lam ^ 2 * hk) ≤
          2 * lam ^ 2 * hTilde * Real.exp (2 * lam ^ 2 * hTilde) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hhk (by positivity))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhk (by positivity)))
          (Real.exp_nonneg _) (by positivity)
      rw [T.sum_two_pow_mul_ancestorChainWeight_sq u lam k]
      linarith [exp_sub_one_le_mul_exp (2 * lam ^ 2 * hk)]
    rw [show (phiWeighted m hTilde η * S) ^ 2 = (2 * lam ^ 2 * hTilde *
        Real.exp (2 * lam ^ 2 * hTilde)) * ∑ k, (u k * T.exactPartialSum x k) ^ 2 by
      dsimp only [S]
      rw [phiWeighted_def, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
        mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add]
      dsimp only [lam]; ring_nf, mul_sum]
    exact hcs.trans (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hinner k) (sq_nonneg _))
  have ht0 : term 0 = S := by
    dsimp only [term, S]; congr 1
    exact sum_congr rfl fun k _ ↦ by rw [T.ancestorChainWeight_zero, one_pow, one_mul, mul_pow]
  refine (T.sqrt_sum_mul_abs_add_mixedChildErrorBound_sq_le_ancestorChainSum x m u η).trans ?_
  change ∑ r ∈ range (T.height + 1), lam ^ r * term r ≤ (1 + phiWeighted m hTilde η) * S
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos T.height), pow_zero, one_mul, ht0]
  change S + ∑ r ∈ Icc 1 T.height, lam ^ r * term r ≤ _; linarith

section MixedClosedFormProbBounds
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma measureReal_abs_forwardError_le_phiWeighted_aux (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ} (m : ℕ)
    (hbase : 1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      azumaFactor δ * Real.sqrt (∑ j : Fin (n - 1),
        (u j * (|T.exactPartialSum x j| + T.mixedChildErrorBound x m u η j)) ^ 2)}) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
        azumaFactor δ * (1 + phiWeighted m (T.weightedHeight u) η) *
          Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2) ∧
      azumaFactor δ * (1 + phiWeighted m (T.weightedHeight u) η) *
          Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2) ≤
        Real.sqrt (T.weightedHeight u) * azumaFactor δ *
          (1 + phiWeighted m (T.weightedHeight u) η) * ∑ k : Fin n, |x k|} := by
  have hfac := mul_nonneg (azumaFactor_nonneg δ)
    (add_nonneg zero_le_one (phiWeighted_nonneg m (T.weightedHeight u) η))
  refine hbase.trans (measureReal_mono fun _ hω ↦ ⟨hω.trans ((mul_le_mul_of_nonneg_left
    (T.sqrt_sum_mul_abs_add_mixedChildErrorBound_sq_le_phiWeighted x m u η)
    (azumaFactor_nonneg δ)).trans_eq (by ring)), (mul_le_mul_of_nonneg_left
      (T.sqrt_sum_sq_mul_exactPartialSum_le u x) hfac).trans_eq (by ring)⟩)

/-- **Sharpened ancestor-chain probabilistic bound** (`T.numNonLeafParentNodes`). -/
theorem measureReal_abs_forwardError_le_ancestorChainSum_ntilde (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ} (hu : ∀ j, 0 ≤ u j)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      azumaFactor δ * ∑ r ∈ Finset.range (T.height + 1),
        lambdaParam T.numNonLeafParentNodes η ^ r * Real.sqrt (∑ k : Fin (n - 1),
          T.ancestorChainWeight u k r ^ 2 * u k ^ 2 * T.exactPartialSum x k ^ 2)} :=
  (T.measureReal_abs_forwardError_le_mixedChildErrorBound_ntilde x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.trans (mul_le_mul_of_nonneg_left
      (T.sqrt_sum_mul_abs_add_mixedChildErrorBound_sq_le_ancestorChainSum x _ u η)
      (azumaFactor_nonneg δ)))
/-- **Ancestor-chain probabilistic forward-error bound** holding w.p. `≥ 1 - (δ + η)`. -/
theorem measureReal_abs_forwardError_le_ancestorChainSum (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ} (hu : ∀ j, 0 ≤ u j)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      azumaFactor δ * ∑ r ∈ Finset.range (T.height + 1), lambdaParam n η ^ r *
        Real.sqrt (∑ k : Fin (n - 1),
          T.ancestorChainWeight u k r ^ 2 * u k ^ 2 * T.exactPartialSum x k ^ 2)} :=
  (T.measureReal_abs_forwardError_le_mixedChildErrorBound x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.trans (mul_le_mul_of_nonneg_left
      (T.sqrt_sum_mul_abs_add_mixedChildErrorBound_sq_le_ancestorChainSum x n u η)
      (azumaFactor_nonneg δ)))
/-- **Sharpened closed-form mixed-precision bound** (`numNonLeafParentNodes`). -/
theorem measureReal_abs_forwardError_le_phiWeighted_ntilde_chain (T : CompTree n)
    (x : Fin n → ℝ) {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
        azumaFactor δ * (1 + phiWeighted T.numNonLeafParentNodes (T.weightedHeight u) η) *
          Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2) ∧
      azumaFactor δ * (1 + phiWeighted T.numNonLeafParentNodes (T.weightedHeight u) η) *
          Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2) ≤
        Real.sqrt (T.weightedHeight u) * azumaFactor δ *
          (1 + phiWeighted T.numNonLeafParentNodes (T.weightedHeight u) η) *
          ∑ k : Fin n, |x k|} :=
  T.measureReal_abs_forwardError_le_phiWeighted_aux x _
    (T.measureReal_abs_forwardError_le_mixedChildErrorBound_ntilde x hu hη0 hη1 hδ0 hδ1 hd)
theorem measureReal_abs_forwardError_le_phiWeighted_ntilde_partialSum (T : CompTree n)
    (x : Fin n → ℝ) {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      azumaFactor δ * (1 + phiWeighted T.numNonLeafParentNodes (T.weightedHeight u) η) *
        Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2)} :=
  (T.measureReal_abs_forwardError_le_phiWeighted_ntilde_chain x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.1)
theorem measureReal_abs_forwardError_le_phiWeighted_ntilde_inputs (T : CompTree n)
    (x : Fin n → ℝ) {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      Real.sqrt (T.weightedHeight u) * azumaFactor δ *
        (1 + phiWeighted T.numNonLeafParentNodes (T.weightedHeight u) η) * ∑ k : Fin n, |x k|} :=
  (T.measureReal_abs_forwardError_le_phiWeighted_ntilde_chain x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.1.trans hω.2)
/-- **Closed-form mixed-precision probabilistic bound (two-stage chain)** in `phiWeighted`. -/
theorem measureReal_abs_forwardError_le_phiWeighted_chain (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ} (hu : ∀ j, 0 ≤ u j)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
        azumaFactor δ * (1 + phiWeighted n (T.weightedHeight u) η) *
          Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2) ∧
      azumaFactor δ * (1 + phiWeighted n (T.weightedHeight u) η) *
          Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2) ≤
        Real.sqrt (T.weightedHeight u) * azumaFactor δ *
          (1 + phiWeighted n (T.weightedHeight u) η) * ∑ k : Fin n, |x k|} :=
  T.measureReal_abs_forwardError_le_phiWeighted_aux x n
    (T.measureReal_abs_forwardError_le_mixedChildErrorBound x hu hη0 hη1 hδ0 hδ1 hd)
theorem measureReal_abs_forwardError_le_phiWeighted_partialSum (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ} (hu : ∀ j, 0 ≤ u j)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      azumaFactor δ * (1 + phiWeighted n (T.weightedHeight u) η) *
        Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2)} :=
  (T.measureReal_abs_forwardError_le_phiWeighted_chain x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.1)
theorem measureReal_abs_forwardError_le_phiWeighted_inputs (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u : Fin (n - 1) → ℝ} {η δ : ℝ} (hu : ∀ j, 0 ≤ u j)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      Real.sqrt (T.weightedHeight u) * azumaFactor δ *
        (1 + phiWeighted n (T.weightedHeight u) η) * ∑ k : Fin n, |x k|} :=
  (T.measureReal_abs_forwardError_le_phiWeighted_chain x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.1.trans hω.2)

end MixedClosedFormProbBounds

/-! ### 3. Internal-only weighted height and counterexample -/

/-- Maximum weighted depth over internal nodes only (`0` when `n ≤ 1`). -/
def internalWeightedHeight (T : CompTree n) (u : Fin (n - 1) → ℝ) : ℝ :=
  if hn : 2 ≤ n then
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k ↦ T.weightedDepth u (Sum.inr k))
  else 0
theorem internalWeightedHeight_def (T : CompTree n) (u : Fin (n - 1) → ℝ) :
    T.internalWeightedHeight u = if hn : 2 ≤ n then Finset.univ.sup'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k ↦ T.weightedDepth u (Sum.inr k)) else 0 := by rfl
theorem internalWeightedHeight_of_two_le (T : CompTree n) (hn : 2 ≤ n) (u : Fin (n - 1) → ℝ) :
    T.internalWeightedHeight u = Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun k ↦ T.weightedDepth u (Sum.inr k)) := by
  rw [T.internalWeightedHeight_def, dite_eq_left hn]
theorem internalWeightedHeight_le_weightedHeight (T : CompTree n) (u : Fin (n - 1) → ℝ) :
    T.internalWeightedHeight u ≤ T.weightedHeight u := by
  rw [T.internalWeightedHeight_def]; split_ifs with hn
  · exact Finset.sup'_le _ _ fun k _ ↦ T.weightedDepth_le_weightedHeight u (Sum.inr k)
  · exact T.weightedHeight_nonneg u

end CompTree

private lemma rademacherMixedRoundoff {m : ℕ} (u : Fin m → ℝ) (hu : ∀ k : Fin m, 0 ≤ u k) :
    let P : Measure (Fin m → Bool) := Measure.pi fun _ ↦
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let d : Fin m → (Fin m → Bool) → ℝ := fun k ω ↦ if ω k then u k else -u k
    IsProbabilityMeasure P ∧ IsMixedPrecisionRoundoffSeq P d u := by
  intro P d; let g (k : Fin m) (b : Bool) : ℝ := if b then u k else -u k
  refine ⟨by dsimp only [P]; infer_instance, IsMixedPrecisionRoundoffSeq.of_iIndepFun
    (fun k ↦ ((measurable_of_countable (g k)).comp (measurable_pi_apply k)).stronglyMeasurable)
    (fun k ↦ Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [d]; cases ω k <;> simp [abs_of_nonneg (hu k)])
    (ProbabilityTheory.iIndepFun_pi fun k ↦ (measurable_of_countable (g k)).aemeasurable)
    fun k ↦ ?_⟩
  have heval := integral_comp_eval (μ := fun _ : Fin m ↦ ProbabilityTheory.bernoulliMeasure
    true false ⟨1 / 2, by norm_num, by norm_num⟩)
    (measurable_of_countable (g k)).stronglyMeasurable.aestronglyMeasurable (i := k)
  change ∫ ω : Fin m → Bool, g k (ω k) ∂P = 0
  rw [heval, ProbabilityTheory.integral_bernoulliMeasure]; simp [g]; ring

/-- **Counterexample to replacing `CompTree.weightedHeight` with
`CompTree.internalWeightedHeight`**: on `T = CompTree.pairwisePow2 2` (`n = 4`), `x = fun _ ↦ 1`,
`u = ![1 / 2, 1 / 100, 1 / 100]`, `η = 1 / 8`, `δ = 1 / 2` satisfy `IsMixedPrecisionRoundoffSeq`
and `T.internalWeightedHeight u = (1 / 100) ^ 2 < T.weightedHeight u`, yet the input-norm bound
fails with probability `1`. -/
theorem exists_counterexample_mixPrec_internalWeightedHeight :
    let T := CompTree.pairwisePow2 2
    ∃ (x : Fin (2 ^ 2) → ℝ) (u : Fin (2 ^ 2 - 1) → ℝ) (η δ : ℝ)
      (P : Measure (Fin (2 ^ 2 - 1) → Bool)) (_ : IsProbabilityMeasure P)
      (d : Fin (2 ^ 2 - 1) → (Fin (2 ^ 2 - 1) → Bool) → ℝ),
      (∀ i, 0 < x i) ∧ (∀ k, 0 < u k ∧ u k < 1) ∧
      0 < η ∧ η < 1 ∧ 0 < δ ∧ δ < 1 - η ∧ IsMixedPrecisionRoundoffSeq P d u ∧
      T.internalWeightedHeight u = (1 / 100 : ℝ) ^ 2 ∧
      T.internalWeightedHeight u < T.weightedHeight u ∧
      P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
        Real.sqrt (T.internalWeightedHeight u) * azumaFactor δ *
          (1 + phiWeighted (2 ^ 2) (T.internalWeightedHeight u) η) *
          ∑ k : Fin (2 ^ 2), |x k|} = 0 ∧
      P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
        Real.sqrt (T.internalWeightedHeight u) * azumaFactor δ *
          (1 + phiWeighted (2 ^ 2) (T.internalWeightedHeight u) η) *
          ∑ k : Fin (2 ^ 2), |x k|} < 1 - (δ + η) := by
  intro T; let x : Fin 4 → ℝ := fun _ ↦ 1; let u : Fin 3 → ℝ := ![1 / 2, 1 / 100, 1 / 100]
  let η : ℝ := 1 / 8; let δ : ℝ := 1 / 2
  let P : Measure (Fin 3 → Bool) := Measure.pi fun _ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let d : Fin 3 → (Fin 3 → Bool) → ℝ := fun k ω ↦ if ω k then u k else -u k
  have hu_b : ∀ k : Fin 3, 0 < u k ∧ u k < 1 := fun k ↦ by fin_cases k <;> norm_num [u]
  obtain ⟨hP, hd⟩ := rademacherMixedRoundoff u fun k ↦ (hu_b k).1.le
  have hroot : T.root = Sum.inr (2 : Fin 3) := T.root_of_two_le (by decide)
  have hanc2 : T.strictAncestors (Sum.inr (2 : Fin 3)) = ∅ := by
    rw [← hroot, T.strictAncestors_root]
  have hanc0 : T.strictAncestors (Sum.inr (0 : Fin 3)) = {(2 : Fin 3)} := by
    rw [T.strictAncestors_of_parent (by rw [T.childSlot_true]; simpa [Fin.ext_iff] using
      CompTree.pairwisePow2_leftChild_of_ge (m := 2) (2 : Fin 3) (by decide)), hanc2]; rfl
  have hanc1 : T.strictAncestors (Sum.inr (1 : Fin 3)) = {(2 : Fin 3)} := by
    rw [T.strictAncestors_of_parent (by rw [T.childSlot_false]; simpa [Fin.ext_iff] using
      CompTree.pairwisePow2_rightChild_of_ge (m := 2) (2 : Fin 3) (by decide)), hanc2]; rfl
  have hiwh : T.internalWeightedHeight u = (1 / 100 : ℝ) ^ 2 := by
    rw [T.internalWeightedHeight_of_two_le (by decide : 2 ≤ 2 ^ 2)]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by
      fin_cases k <;> simp [T.weightedDepth_def, hanc0, hanc1, hanc2, u]) (by
      simpa [T.weightedDepth_def, hanc0, u] using Finset.le_sup'
        (fun k : Fin 3 ↦ T.weightedDepth u (Sum.inr k)) (Finset.mem_univ (0 : Fin 3)))
  have hiwh_lt : T.internalWeightedHeight u < T.weightedHeight u := by
    rcases (T.isLeafPairNode_def (0 : Fin 3)).mp ((CompTree.isLeafPairNode_pairwisePow2_iff
      (m := 2) (0 : Fin 3)).mpr (by decide)) with ⟨⟨i₀, hi₀⟩, -⟩
    have hwd : T.weightedDepth u (Sum.inl i₀) = (1 / 2 : ℝ) ^ 2 + (1 / 100 : ℝ) ^ 2 := by
      rw [T.weightedDepth_def, T.strictAncestors_of_parent (by rw [T.childSlot_true, hi₀]), hanc0]
      change ∑ x ∈ insert (0 : Fin 3) {(2 : Fin 3)}, u x ^ 2 = _
      rw [sum_pair (by decide)]; norm_num [u]
    linarith [T.weightedDepth_le_weightedHeight u (Sum.inl i₀)]
  have hs01 (k : Fin 3) (hk : T.IsLeafPairNode k) : T.exactPartialSum x k = 2 := by
    rcases (T.isLeafPairNode_def k).mp hk with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
    rw [T.exactPartialSum_def, T.exactVertexSum_inr, hi₁, hi₂, T.exactVertexSum_inl,
      T.exactVertexSum_inl]; norm_num [x]
  have herr_ge : ∀ ω, (92 / 100 : ℝ) ≤ |T.forwardError x (fun j ↦ d j ω)| := fun ω ↦ by
    have hsum := Fin.sum_univ_three (fun k : Fin 3 ↦ T.exactPartialSum x k *
      d k ω * ∏ j ∈ T.strictAncestors (Sum.inr k), (1 + d j ω))
    rw [T.forwardError_eq_sum_prod x _]; change _ ≤ |∑ k : Fin 3, _|
    rw [hsum, hs01 0 ((CompTree.isLeafPairNode_pairwisePow2_iff (m := 2) (0 : Fin 3)).mpr
        (by decide)),
      hs01 1 ((CompTree.isLeafPairNode_pairwisePow2_iff (m := 2) (1 : Fin 3)).mpr (by decide)),
      show T.exactPartialSum x (2 : Fin 3) = 4 by
        rw [T.exactPartialSum_def, ← hroot, ← T.exactSum_def, T.exactSum_eq_sum]; norm_num [x],
      hanc0, hanc1, hanc2, prod_singleton, prod_empty]
    dsimp only [d, u]; cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> norm_num
  have hRHS_lt : Real.sqrt (T.internalWeightedHeight u) * azumaFactor δ *
      (1 + phiWeighted 4 (T.internalWeightedHeight u) η) * ∑ k : Fin 4, |x k| < 92 / 100 := by
    have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have haz_lt : azumaFactor δ < 2 := by
      rw [azumaFactor_def, show (2 : ℝ) / δ = (2 : ℝ) ^ 2 by norm_num [δ], Real.log_pow]
      exact (Real.sqrt_lt' two_pos).mpr (by norm_num; linarith)
    have hlam_lt : lambdaParam 4 η < 4 := by
      have hsq : lambdaParam 4 η ^ 2 < 12 := by
        rw [lambdaParam_sq (m := 4) (η := η) (by decide) (by norm_num [η]) (by norm_num [η]),
          show 2 * ((4 : ℕ) : ℝ) / η = (2 : ℝ) ^ 6 by norm_num [η], Real.log_pow]
        norm_num; linarith
      nlinarith [lambdaParam_nonneg 4 η]
    have hexp_le : Real.exp (lambdaParam 4 η ^ 2 * (1 / 100 : ℝ) ^ 2) ≤ 2 := by
      have hsq : lambdaParam 4 η ^ 2 < 16 := by nlinarith [lambdaParam_nonneg 4 η]
      have hmul := mul_le_mul_of_nonneg_right
        (show (1 / 2 : ℝ) ≤ Real.exp (-(lambdaParam 4 η ^ 2 * (1 / 100 : ℝ) ^ 2)) by
          linarith [Real.add_one_le_exp (-(lambdaParam 4 η ^ 2 * (1 / 100 : ℝ) ^ 2))])
        (Real.exp_nonneg (lambdaParam 4 η ^ 2 * (1 / 100 : ℝ) ^ 2))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
    have hphi_lt : phiWeighted 4 ((1 / 100 : ℝ) ^ 2) η < 1 := by
      rw [phiWeighted_def]
      have h1 := mul_le_mul hlam_lt.le ((Real.sqrt_lt' (by norm_num)).mpr
        (by norm_num : 2 * (1 / 100 : ℝ) ^ 2 < (1 / 50) ^ 2)).le
        (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
      linarith [mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 4 * (1 / 50))]
    rw [hiwh, Real.sqrt_sq (by norm_num), show ∑ k : Fin 4, |x k| = 4 by norm_num [x]]
    nlinarith [azumaFactor_nonneg δ, phiWeighted_nonneg 4 ((1 / 100 : ℝ) ^ 2) η]
  have hprob0 : P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      Real.sqrt (T.internalWeightedHeight u) * azumaFactor δ *
        (1 + phiWeighted (2 ^ 2) (T.internalWeightedHeight u) η) *
        ∑ k : Fin (2 ^ 2), |x k|} = 0 := by
    rw [show {ω : Fin 3 → Bool | |T.forwardError x (fun j ↦ d j ω)| ≤
        Real.sqrt (T.internalWeightedHeight u) * azumaFactor δ *
          (1 + phiWeighted (2 ^ 2) (T.internalWeightedHeight u) η) *
          ∑ k : Fin (2 ^ 2), |x k|} = ∅ from Set.eq_empty_of_forall_notMem
      fun ω hω ↦ not_le_of_gt (hRHS_lt.trans_le (herr_ge ω)) hω, measureReal_empty]
  exact ⟨x, u, η, δ, P, hP, d, fun _ ↦ by norm_num [x], hu_b, by norm_num [η], by norm_num [η],
    by norm_num [δ], by norm_num [δ, η], hd, hiwh, hiwh_lt, hprob0, hprob0.trans_lt (by norm_num)⟩
/-! ### 4. Two-stage mixed-precision `FABsum` and probabilistic error bounds -/
/-- Floating-point output of two-stage `FABsum`. -/
def fabsumComputedSum {m b : ℕ} (T_hi : CompTree m) (hb : 1 ≤ b) (T_lo : Fin m → CompTree b)
    (x : Fin (m * b) → ℝ) (δ : Fin (m * b - 1) → ℝ) : ℝ :=
  T_hi.computedSum (fun q ↦ (T_lo q).computedSum (CompTree.graftBlockInput x q)
    (CompTree.graftBlockRoundoff hb δ q)) (CompTree.graftTopRoundoff hb δ)
/-- Forward error $\widehat{s}_n - \sum_{i=0}^{mb-1} x_i$ of two-stage `FABsum`. -/
def fabsumForwardError {m b : ℕ} (T_hi : CompTree m) (hb : 1 ≤ b) (T_lo : Fin m → CompTree b)
    (x : Fin (m * b) → ℝ) (δ : Fin (m * b - 1) → ℝ) : ℝ :=
  fabsumComputedSum T_hi hb T_lo x δ - ∑ i : Fin (m * b), x i
theorem fabsumComputedSum_def {m b : ℕ} (T_hi : CompTree m) (hb : 1 ≤ b)
    (T_lo : Fin m → CompTree b) (x : Fin (m * b) → ℝ) (δ : Fin (m * b - 1) → ℝ) :
    fabsumComputedSum T_hi hb T_lo x δ =
      T_hi.computedSum (fun q ↦ (T_lo q).computedSum (CompTree.graftBlockInput x q)
        (CompTree.graftBlockRoundoff hb δ q)) (CompTree.graftTopRoundoff hb δ) := by rfl
theorem fabsumForwardError_def {m b : ℕ} (T_hi : CompTree m) (hb : 1 ≤ b)
    (T_lo : Fin m → CompTree b) (x : Fin (m * b) → ℝ) (δ : Fin (m * b - 1) → ℝ) :
    fabsumForwardError T_hi hb T_lo x δ = fabsumComputedSum T_hi hb T_lo x δ - ∑ i, x i := by rfl
theorem fabsumComputedSum_eq_graftUniform {m b : ℕ} (T_hi : CompTree m) (hb : 1 ≤ b)
    (T_lo : Fin m → CompTree b) (x : Fin (m * b) → ℝ) (δ : Fin (m * b - 1) → ℝ) :
    fabsumComputedSum T_hi hb T_lo x δ =
      (CompTree.graftUniform T_hi hb T_lo).computedSum x δ := by
  rw [fabsumComputedSum_def, CompTree.computedSum_graftUniform]
theorem fabsumForwardError_eq_graftUniform {m b : ℕ} (T_hi : CompTree m) (hb : 1 ≤ b)
    (T_lo : Fin m → CompTree b) (x : Fin (m * b) → ℝ) (δ : Fin (m * b - 1) → ℝ) :
    fabsumForwardError T_hi hb T_lo x δ =
      (CompTree.graftUniform T_hi hb T_lo).forwardError x δ := by
  rw [fabsumForwardError_def, fabsumComputedSum_eq_graftUniform, CompTree.forwardError_def,
    CompTree.exactSum_eq_sum]
/-- Maximum height across all low-precision block summation trees `T_lo`. -/
def fabsumMaxBlockHeight {m b : ℕ} (T_lo : Fin m → CompTree b) (hm : 1 ≤ m) : ℕ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun q ↦ (T_lo q).height)
theorem fabsumMaxBlockHeight_def {m b : ℕ} (T_lo : Fin m → CompTree b) (hm : 1 ≤ m) :
    fabsumMaxBlockHeight T_lo hm =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun q ↦ (T_lo q).height) := by rfl
theorem height_le_fabsumMaxBlockHeight {m b : ℕ} (T_lo : Fin m → CompTree b) (hm : 1 ≤ m)
    (q : Fin m) : (T_lo q).height ≤ fabsumMaxBlockHeight T_lo hm := by
  rw [fabsumMaxBlockHeight_def]
  exact Finset.le_sup' (fun q ↦ (T_lo q).height) (Finset.mem_univ q)
/-- **Probabilistic forward-error bound for mixed-precision `FABsum`** under block-height bound
`h_lo`, holding w.p. `≥ 1 - (δ + η)`. -/
theorem measureReal_abs_fabsumForwardError_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m b : ℕ} (T_hi : CompTree m) (hb : 1 ≤ b)
    (T_lo : Fin m → CompTree b) (x : Fin (m * b) → ℝ) {d : Fin (m * b - 1) → Ω → ℝ}
    {u_lo u_hi η δ : ℝ} {h_lo : ℕ} (hu_lo : 0 ≤ u_lo) (hu_hi : 0 ≤ u_hi) (hη0 : 0 < η)
    (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) (hbot : ∀ q : Fin m, (T_lo q).height ≤ h_lo)
    (hd : IsMixedPrecisionRoundoffSeq P d (CompTree.graftPrecision hb u_lo u_hi)) :
    let hTilde : ℝ := (h_lo : ℝ) * u_lo ^ 2 + (T_hi.height : ℝ) * u_hi ^ 2
    1 - (δ + η) ≤ P.real {ω | |fabsumForwardError T_hi hb T_lo x (fun j ↦ d j ω)| ≤
      Real.sqrt hTilde * azumaFactor δ * (1 + phiWeighted (m * b) hTilde η) *
        ∑ k : Fin (m * b), |x k|} := by
  intro hTilde; let G : CompTree (m * b) := CompTree.graftUniform T_hi hb T_lo
  have hu : ∀ idx : Fin (m * b - 1), 0 ≤ CompTree.graftPrecision hb u_lo u_hi idx := fun idx ↦ by
    rw [CompTree.graftPrecision_def]; split_ifs; exacts [hu_lo, hu_hi]
  have hwh := CompTree.weightedHeight_graftUniform_le T_hi hb T_lo u_lo u_hi hbot
  refine (G.measureReal_abs_forwardError_le_phiWeighted_inputs x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢; rw [fabsumForwardError_eq_graftUniform]
  exact hω.trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt hwh) (azumaFactor_nonneg δ))
    (add_le_add le_rfl (phiWeighted_mono_middle (m * b) hwh η))
    (add_nonneg zero_le_one (phiWeighted_nonneg _ _ _))
    (mul_nonneg (Real.sqrt_nonneg _) (azumaFactor_nonneg δ)))
    (sum_nonneg fun _ _ ↦ abs_nonneg _))
/-- **Probabilistic forward-error bound for mixed-precision `FABsum`** specialized to
`fabsumMaxBlockHeight T_lo T_hi.one_le`. -/
theorem measureReal_abs_fabsumForwardError_le_maxBlockHeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m b : ℕ} (T_hi : CompTree m) (hb : 1 ≤ b)
    (T_lo : Fin m → CompTree b) (x : Fin (m * b) → ℝ) {d : Fin (m * b - 1) → Ω → ℝ}
    {u_lo u_hi η δ : ℝ} (hu_lo : 0 ≤ u_lo) (hu_hi : 0 ≤ u_hi) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMixedPrecisionRoundoffSeq P d (CompTree.graftPrecision hb u_lo u_hi)) :
    let hTilde : ℝ :=
      (fabsumMaxBlockHeight T_lo T_hi.one_le : ℝ) * u_lo ^ 2 + (T_hi.height : ℝ) * u_hi ^ 2
    1 - (δ + η) ≤ P.real {ω | |fabsumForwardError T_hi hb T_lo x (fun j ↦ d j ω)| ≤
      Real.sqrt hTilde * azumaFactor δ * (1 + phiWeighted (m * b) hTilde η) *
        ∑ k : Fin (m * b), |x k|} :=
  measureReal_abs_fabsumForwardError_le T_hi hb T_lo x hu_lo hu_hi hη0 hη1 hδ0 hδ1
    (height_le_fabsumMaxBlockHeight T_lo T_hi.one_le) hd
/-- **Intended-domain non-vacuity check for mixed-precision `FABsum`** (`m = 2, b = 2`). -/
theorem exists_fabsum_mixedPrecision_bounds :
    let T_hi : CompTree 2 := CompTree.sequential 2 (by decide)
    let T_lo : Fin 2 → CompTree 2 := fun _ ↦ CompTree.sequential 2 (by decide)
    let x : Fin (2 * 2) → ℝ := fun i ↦ (i.val : ℝ) + 1
    let u_lo : ℝ := (2 : ℝ) ^ (-11 : ℤ); let u_hi : ℝ := (2 : ℝ) ^ (-24 : ℤ)
    let η : ℝ := 1 / 8; let δ : ℝ := 1 / 4
    let h_lo : ℕ := fabsumMaxBlockHeight T_lo T_hi.one_le
    let hTilde : ℝ := (h_lo : ℝ) * u_lo ^ 2 + (T_hi.height : ℝ) * u_hi ^ 2
    h_lo = 1 ∧ T_hi.height = 1 ∧ u_hi < u_lo ∧ 0 < ∑ k : Fin (2 * 2), |x k| ∧ 0 < 1 - (δ + η) ∧
      ∃ (P : Measure (Fin (2 * 2 - 1) → Bool)) (_ : IsProbabilityMeasure P)
        (d : Fin (2 * 2 - 1) → (Fin (2 * 2 - 1) → Bool) → ℝ),
        IsMixedPrecisionRoundoffSeq P d (CompTree.graftPrecision (by decide : 1 ≤ 2) u_lo u_hi) ∧
        d ⟨0, by decide⟩ (fun _ ↦ true) = u_lo ∧ d ⟨2, by decide⟩ (fun _ ↦ true) = u_hi ∧
        1 - (δ + η) ≤ P.real {ω | |fabsumForwardError T_hi (by decide) T_lo x (fun j ↦ d j ω)| ≤
          Real.sqrt hTilde * azumaFactor δ * (1 + phiWeighted (2 * 2) hTilde η) *
            ∑ k : Fin (2 * 2), |x k|} := by
  intro T_hi T_lo x u_lo u_hi η δ h_lo hTilde
  have hh_lo : h_lo = 1 := le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by
    dsimp only [T_lo]; rw [CompTree.height_sequential]) (by
    simpa [h_lo, fabsumMaxBlockHeight_def, T_lo, CompTree.height_sequential] using
      Finset.le_sup' (fun q : Fin 2 ↦ (T_lo q).height) (Finset.mem_univ (0 : Fin 2)))
  have hu_nn : ∀ idx : Fin (2 * 2 - 1),
      0 ≤ CompTree.graftPrecision (by decide : 1 ≤ 2) u_lo u_hi idx := fun idx ↦ by
    rw [CompTree.graftPrecision_def]; split_ifs <;> norm_num [u_lo, u_hi]
  obtain ⟨P, hP, d, hd, hvals⟩ := exists_nontrivial_mixedPrecisionRoundoffSeq hu_nn
  exact ⟨hh_lo, CompTree.height_sequential 2 (by decide), by norm_num [u_lo, u_hi],
    sum_pos (fun k _ ↦ abs_pos.mpr (by dsimp only [x]; positivity)) ⟨⟨0, by decide⟩, mem_univ _⟩,
    by norm_num [δ, η], P, hP, d, hd,
    (hvals ⟨0, by decide⟩).1.trans (CompTree.graftPrecision_of_lt _ _ _ (by decide)),
    (hvals ⟨2, by decide⟩).1.trans (CompTree.graftPrecision_of_ge _ _ _ (by decide)),
    measureReal_abs_fabsumForwardError_le_maxBlockHeight T_hi (by decide) T_lo x
      (by norm_num [u_lo]) (by norm_num [u_hi]) (by norm_num [η]) (by norm_num [η])
      (by norm_num [δ]) (by norm_num [δ, η]) hd⟩
end Papers.arxiv_2203_15928
end
