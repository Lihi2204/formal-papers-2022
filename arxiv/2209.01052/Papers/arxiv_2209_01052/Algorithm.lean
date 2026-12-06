module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Garner, Allen Holder, "Classifying
   with Uncertain Data Envelopment Analysis", arXiv:2209.01052 (v1),
   https://arxiv.org/abs/2209.01052v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2209_01052.Proximity

/-!
# First-Order Direction-Search Algorithm and Finite-Difference Analysis

This module formalizes the first-order direction-search algorithm for category proximity
$\mathcal{P}^s$, including aggregate robust efficiency $\Gamma(\sigma)$, the improving direction
subproblem, quadratic step-size bounds and discriminant dichotomy, backward vs. forward
finite-difference gradient approximations, and relaxed bisection feasibility in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2209_01052.totalRobustEfficiency`,
  `Papers.arxiv_2209_01052.totalRobustEfficiency_eq_card_iff`,
  `Papers.arxiv_2209_01052.categoryProximity_eq_sInf_totalRobustEfficiency`: aggregate robust
  efficiency $\Gamma(\sigma) = \sum_{t \in C^s} \mathcal{E}^t(\sigma)$ and proximity reformulation.
- `Papers.arxiv_2209_01052.dirSearchFeasible`, `Papers.arxiv_2209_01052.dirSearchOptVal`,
  `Papers.arxiv_2209_01052.isLeast_dirSearchOptVal`,
  `Papers.arxiv_2209_01052.norm_eq_one_of_isMin_dirSearch`,
  `Papers.arxiv_2209_01052.norm_add_smul_lt_of_inner_neg`: direction-search subproblem and norm
  decrease.
- `Papers.arxiv_2209_01052.stepDiscriminant`, `Papers.arxiv_2209_01052.alphaMax`,
  `Papers.arxiv_2209_01052.lowerBound_le_norm_add_smul_of_mem_Icc_alphaMax`,
  `Papers.arxiv_2209_01052.lowerBound_lt_norm_add_smul_of_stepDiscriminant_neg`,
  `Papers.arxiv_2209_01052.stepDiscriminant_neg_at_equal_init`,
  `Papers.arxiv_2209_01052.exists_dea_category_backwardDiff_stepDiscriminant_neg`: discriminant
  dichotomy, exact bound `alphaMax`, and negative-discriminant witnesses.
- `Papers.arxiv_2209_01052.coordUnitVec`, `Papers.arxiv_2209_01052.backwardFiniteDiff`,
  `Papers.arxiv_2209_01052.forwardFiniteDiff`,
  `Papers.arxiv_2209_01052.forwardFiniteDiff_eq_zero_of_isFeasibleForClassification`,
  `Papers.arxiv_2209_01052.unique_min_dirSearch_of_forwardFiniteDiff`,
  `Papers.arxiv_2209_01052.forwardFiniteDiff_zero_and_backwardFiniteDiff_pos_dominatedTwoObj`,
  `Papers.arxiv_2209_01052.bisectionFeasibleSteps`,
  `Papers.arxiv_2209_01052.zero_mem_bisectionFeasibleSteps`: backward vs. forward differences
  and relaxed bisection feasibility.

## Source correspondence

- Section 3, lines 637–660, 724–727 (Eq. (6)):
  `totalRobustEfficiency`, `totalRobustEfficiency_eq_card_iff`,
  `categoryProximity_eq_sInf_totalRobustEfficiency`, `dirSearchFeasible`, `dirSearchOptVal`,
  `isLeast_dirSearchOptVal`, `norm_eq_one_of_isMin_dirSearch`, `norm_add_smul_lt_of_inner_neg`.
- Section 3, lines 661–713, 728–734 (Eq. (7), Eq. (8)): `stepDiscriminant`,
  `alphaMax`, `lowerBound_le_norm_add_smul_of_mem_Icc_alphaMax`,
  `lowerBound_lt_norm_add_smul_of_stepDiscriminant_neg`, `backwardFiniteDiff`, `forwardFiniteDiff`,
  `bisectionFeasibleSteps`, `zero_mem_bisectionFeasibleSteps`.

## Formalization Notes

- In `arXiv:2209.01052v1`, Section 3, Eq. (7)
  (`Classifying_with_Uncertain_Data_Envelopment.tex:664–670`), the radicand `stepDiscriminant`
  can be strictly negative when $d^T \sigma < 0$: both at
  $\sigma = \hat{\sigma}({\bf\Sigma}) = (c, c)$ (`stepDiscriminant_neg_at_equal_init`) and with
  backward finite differences from Eq. (8) on `(negDiscThreeObjX, negDiscThreeObjY)`
  (`exists_dea_category_backwardDiff_stepDiscriminant_neg`). When `stepDiscriminant < 0`, the whole
  line $\sigma + \alpha d$ stays strictly above the lower bound
  (`lowerBound_lt_norm_add_smul_of_stepDiscriminant_neg`); when `0 ≤ stepDiscriminant`,
  `lowerBound_le_norm_add_smul_of_mem_Icc_alphaMax` proves exactness of Eq. (7).
- In `arXiv:2209.01052v1`, Section 3, Step 2 (line 730), the bisection stopping threshold is
  printed as $\Gamma(\sigma + \alpha d) \ge S - \varepsilon$, whereas $S$ is the number of
  categories and lines 674 and 705 write $|C^s| - \varepsilon$; `bisectionFeasibleSteps`
  formalizes the intended threshold $|C^s| - \varepsilon$.
-/

public section

namespace Papers.arxiv_2209_01052

open scoped Matrix

/-! ### Private Euclidean and algebraic helpers -/

private lemma fin_one_eq_zero (k : Fin 1) : k = 0 := Subsingleton.elim k 0
private lemma fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp
private lemma fin_three_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

private lemma euclidean_nonneg_of_forall {ι : Type*} {x : EuclideanSpace ℝ ι}
    (h : ∀ i, 0 ≤ x i) : 0 ≤ x := h
private lemma euclidean_le_of_forall {ι : Type*} {x y : EuclideanSpace ℝ ι}
    (h : ∀ i, x i ≤ y i) : x ≤ y := h

private lemma coord_abs_le_euclidean_norm {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (i : ι) : |x i| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (abs_nonneg (x i)), ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

private lemma norm_add_smul_sq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ d : E) (α : ℝ) : ‖σ + α • d‖ ^ 2 = ‖σ‖ ^ 2 + 2 * α * inner ℝ d σ + α ^ 2 * ‖d‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm σ d, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]; ring

private lemma eq_of_norm_le_one_of_one_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) (hinner : 1 ≤ inner ℝ u v) :
    u = v := by
  have hu_sq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hsub_sq : ‖u - v‖ ^ 2 ≤ 0 := by rw [norm_sub_sq_real, hv]; linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u - v)]))

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith
private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith
private lemma eq_of_sq_eq_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private lemma socp_three_coord_lower_bound (α β δ : ℝ) :
    α + (β - δ) / 2 ≤ (1 / Real.sqrt 2) * Real.sqrt (α ^ 2 + (δ - α - β) ^ 2 + β ^ 2) := by
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  have hid : (1 / 2) * (α ^ 2 + (δ - α - β) ^ 2 + β ^ 2) - (α + (β - δ) / 2) ^ 2 =
      (δ - β) ^ 2 / 4 + β ^ 2 / 2 := by ring
  nlinarith [sq_nonneg (δ - β), sq_nonneg β]

/-! ### Aggregate robust efficiency and proximity reformulation -/

/-- Sign symmetry of ellipsoidal row uncertainty sets under negating the scale `s`. -/
theorem rowUncertaintySet_neg {M N : ℕ} {C : Type*}
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (i : Fin M ⊕ Fin N) (s : ℝ) :
    rowUncertaintySet X Y R' t i (-s) = rowUncertaintySet X Y R' t i s := by
  have hsub : ∀ r : ℝ, rowUncertaintySet X Y R' t i (-r) ⊆ rowUncertaintySet X Y R' t i r := by
    intro r a ha; rw [mem_rowUncertaintySet_iff] at ha ⊢
    rcases ha with ⟨u, hu, rfl⟩; refine ⟨-u, by simpa using hu, ?_⟩
    congr 1; have hofLp : (-u).ofLp = -u.ofLp := rfl
    rw [hofLp, Matrix.neg_vecMul, smul_neg, neg_smul]
  exact Set.Subset.antisymm (hsub s) (by simpa using hsub (-s))

section TotalRobustEfficiency

variable {M N : ℕ} {C : Type*} [Fintype C]

/-- Aggregate robust efficiency score $\Gamma(\sigma) = \sum_{t \in C} \mathcal{E}^t(\sigma)$. -/
noncomputable def totalRobustEfficiency (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) : ℝ :=
  ∑ t : C, robustEfficiency X Y R' t σ

/-- Definitional unfolding of `totalRobustEfficiency`. -/
theorem totalRobustEfficiency_def (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    totalRobustEfficiency X Y R' σ = ∑ t : C, robustEfficiency X Y R' t σ := by rfl

/-- Aggregate robust efficiency is always nonnegative: `0 ≤ totalRobustEfficiency X Y R' σ`. -/
theorem totalRobustEfficiency_nonneg (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    0 ≤ totalRobustEfficiency X Y R' σ :=
  Finset.sum_nonneg fun t _ ↦ robustEfficiency_nonneg X Y R' t σ

/-- Aggregate robust efficiency is bounded above by the category cardinality `|C|`. -/
theorem totalRobustEfficiency_le_card (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    totalRobustEfficiency X Y R' σ ≤ (Fintype.card C : ℝ) :=
  (Finset.sum_le_sum fun t _ ↦ robustEfficiency_le_one X Y R' t σ).trans_eq (by simp)

/-- Monotonicity of `totalRobustEfficiency` on the nonnegative orthant. -/
theorem totalRobustEfficiency_mono (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    {σ' σ'' : EuclideanSpace ℝ (Fin M ⊕ Fin N)} (hσ' : 0 ≤ σ') (hle : σ' ≤ σ'') :
    totalRobustEfficiency X Y R' σ' ≤ totalRobustEfficiency X Y R' σ'' :=
  Finset.sum_le_sum fun t _ ↦ robustEfficiency_mono X Y R' t hσ' hle

/-- At zero uncertainty `σ = 0`, `totalRobustEfficiency` sums nominal DEA efficiencies. -/
@[simp, grind =] theorem totalRobustEfficiency_zero
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) :
    totalRobustEfficiency X Y R' 0 = ∑ t : C, deaEfficiency X Y t := by
  simp [totalRobustEfficiency_def]

/-- Sign invariance of `robustEfficiency` under coordinatewise equal absolute values. -/
theorem robustEfficiency_of_abs_eq (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} (habs : ∀ i, |σ₁ i| = |σ₂ i|) :
    robustEfficiency X Y R' t σ₁ = robustEfficiency X Y R' t σ₂ := by
  rw [robustEfficiency_def, robustEfficiency_def]; congr 1; funext i
  rcases abs_eq_abs.mp (habs i) with heq | hneg <;> [rw [heq]; rw [hneg, rowUncertaintySet_neg]]

/-- Sign invariance of `totalRobustEfficiency` under coordinatewise equal absolute values. -/
theorem totalRobustEfficiency_of_abs_eq (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} (habs : ∀ i, |σ₁ i| = |σ₂ i|) :
    totalRobustEfficiency X Y R' σ₁ = totalRobustEfficiency X Y R' σ₂ :=
  Finset.sum_congr rfl fun t _ ↦ robustEfficiency_of_abs_eq X Y R' t habs

/-- Every classification-feasible vector `σ` achieves aggregate robust efficiency `|C|`. -/
theorem IsFeasibleForClassification.totalRobustEfficiency_eq_card
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ : IsFeasibleForClassification X Y R' σ) :
    totalRobustEfficiency X Y R' σ = (Fintype.card C : ℝ) := by
  rw [isFeasibleForClassification_iff] at hσ; simp [totalRobustEfficiency_def, hσ.2]

/-- **Aggregate efficiency characterization of classification feasibility**: for `0 ≤ σ`,
`totalRobustEfficiency X Y R' σ = |C|` holds iff `σ` is feasible-for-classification. -/
theorem totalRobustEfficiency_eq_card_iff {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ : 0 ≤ σ) :
    totalRobustEfficiency X Y R' σ = (Fintype.card C : ℝ) ↔
      IsFeasibleForClassification X Y R' σ := by
  refine ⟨fun hsum ↦ ?_, fun hfeas ↦ hfeas.totalRobustEfficiency_eq_card⟩
  rw [isFeasibleForClassification_iff]; refine ⟨hσ, fun t ↦ ?_⟩
  have hdiff_zero : ∑ s : C, (1 - robustEfficiency X Y R' s σ) = 0 := by
    rw [Finset.sum_sub_distrib, ← totalRobustEfficiency_def, hsum]; simp
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
    sub_nonneg.mpr (robustEfficiency_le_one X Y R' s σ)).mp hdiff_zero t (Finset.mem_univ t)]

/-- **Reformulation of `categoryProximity` via `totalRobustEfficiency`**. -/
theorem categoryProximity_eq_sInf_totalRobustEfficiency
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) :
    categoryProximity X Y R' = sInf ((fun σ ↦ ‖σ‖) ''
      {σ | 0 ≤ σ ∧ totalRobustEfficiency X Y R' σ = (Fintype.card C : ℝ)}) := by
  rw [categoryProximity_def]; congr 2; ext σ; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨(isFeasibleForClassification_iff.mp h).1, h.totalRobustEfficiency_eq_card⟩,
    fun ⟨h0, hsum⟩ ↦ (totalRobustEfficiency_eq_card_iff h0).mp hsum⟩

end TotalRobustEfficiency

/-! ### Improving direction subproblem -/

section DirSearch

variable {ι : Type*} [Fintype ι]

/-- Feasible set `{ d | 0 ≤ ⟪d, g⟫ ∧ ‖d‖ ≤ 1 }` of the improving direction subproblem. -/
def dirSearchFeasible (g : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {d | 0 ≤ inner ℝ d g ∧ ‖d‖ ≤ 1}

/-- Definitional unfolding of `dirSearchFeasible`. -/
theorem dirSearchFeasible_def (g : EuclideanSpace ℝ ι) :
    dirSearchFeasible g = {d | 0 ≤ inner ℝ d g ∧ ‖d‖ ≤ 1} := by rfl

/-- Membership characterization for `dirSearchFeasible`. -/
@[simp, grind =] theorem mem_dirSearchFeasible_iff {g d : EuclideanSpace ℝ ι} :
    d ∈ dirSearchFeasible g ↔ 0 ≤ inner ℝ d g ∧ ‖d‖ ≤ 1 := by rfl

/-- The zero vector always belongs to `dirSearchFeasible g`. -/
theorem zero_mem_dirSearchFeasible (g : EuclideanSpace ℝ ι) :
    (0 : EuclideanSpace ℝ ι) ∈ dirSearchFeasible g := by simp

/-- `dirSearchFeasible g` is always nonempty. -/
theorem nonempty_dirSearchFeasible (g : EuclideanSpace ℝ ι) : (dirSearchFeasible g).Nonempty :=
  ⟨0, zero_mem_dirSearchFeasible g⟩

/-- `dirSearchFeasible g` is convex. -/
theorem convex_dirSearchFeasible (g : EuclideanSpace ℝ ι) : Convex ℝ (dirSearchFeasible g) := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab; rw [mem_dirSearchFeasible_iff] at hd₁ hd₂ ⊢; refine ⟨?_, ?_⟩
  · rw [inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
    exact add_nonneg (mul_nonneg ha hd₁.1) (mul_nonneg hb hd₂.1)
  · calc ‖a • d₁ + b • d₂‖ ≤ ‖a • d₁‖ + ‖b • d₂‖ := norm_add_le _ _
      _ = a * ‖d₁‖ + b * ‖d₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hd₁.2 ha) (mul_le_mul_of_nonneg_left hd₂.2 hb)
      _ = 1 := by linarith

/-- `dirSearchFeasible g` is compact in finite-dimensional Euclidean space. -/
theorem isCompact_dirSearchFeasible (g : EuclideanSpace ℝ ι) :
    IsCompact (dirSearchFeasible g) := by
  let box : Set (ι → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1)
  have hbox : IsCompact ((WithLp.toLp 2) '' box : Set (EuclideanSpace ℝ ι)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))
  have hclosed : IsClosed (dirSearchFeasible g) := by
    change IsClosed ({d | 0 ≤ inner ℝ d g} ∩ {d | ‖d‖ ≤ 1})
    exact (isClosed_le continuous_const
      (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)).inter
      (isClosed_le continuous_norm continuous_const)
  exact hbox.of_isClosed_subset hclosed fun d hd ↦
    ⟨d.ofLp, fun i _ ↦ abs_le.mp ((coord_abs_le_euclidean_norm d i).trans hd.2), rfl⟩

/-- Optimal objective value $\inf \{ d^T \sigma \mid d^T g \ge 0,\, \|d\|_2 \le 1 \}$. -/
noncomputable def dirSearchOptVal (σ g : EuclideanSpace ℝ ι) : ℝ :=
  sInf ((fun d ↦ inner ℝ d σ) '' dirSearchFeasible g)

/-- Definitional unfolding of `dirSearchOptVal`. -/
theorem dirSearchOptVal_def (σ g : EuclideanSpace ℝ ι) :
    dirSearchOptVal σ g = sInf ((fun d ↦ inner ℝ d σ) '' dirSearchFeasible g) := by rfl

/-- The improving direction subproblem attains its minimum `dirSearchOptVal σ g`. -/
theorem isLeast_dirSearchOptVal (σ g : EuclideanSpace ℝ ι) :
    IsLeast ((fun d ↦ inner ℝ d σ) '' dirSearchFeasible g) (dirSearchOptVal σ g) := by
  obtain ⟨dStar, hdStar, hmin⟩ := (isCompact_dirSearchFeasible g).exists_isMinOn
    (nonempty_dirSearchFeasible g)
    (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousOn
  have hLeast : IsLeast ((fun d ↦ inner ℝ d σ) '' dirSearchFeasible g) (inner ℝ dStar σ) :=
    ⟨⟨dStar, hdStar, rfl⟩, by rintro _ ⟨d, hd, rfl⟩; exact hmin hd⟩
  rwa [dirSearchOptVal_def, hLeast.csInf_eq]

/-- The optimal value `dirSearchOptVal σ g` is nonpositive since `0` is feasible. -/
theorem dirSearchOptVal_nonpos (σ g : EuclideanSpace ℝ ι) : dirSearchOptVal σ g ≤ 0 :=
  (isLeast_dirSearchOptVal σ g).2 ⟨0, zero_mem_dirSearchFeasible g, inner_zero_left σ⟩

/-- `dirSearchOptVal σ g = 0` iff `0 ≤ inner ℝ d σ` for all `d ∈ dirSearchFeasible g`. -/
theorem dirSearchOptVal_eq_zero_iff (σ g : EuclideanSpace ℝ ι) :
    dirSearchOptVal σ g = 0 ↔ ∀ d ∈ dirSearchFeasible g, 0 ≤ inner ℝ d σ := by
  have hLeast := isLeast_dirSearchOptVal σ g
  refine ⟨fun h0 d hd ↦ ?_, fun hnonneg ↦ le_antisymm (dirSearchOptVal_nonpos σ g) ?_⟩
  · have hle := hLeast.2 ⟨d, hd, rfl⟩; dsimp only at hle; linarith
  · obtain ⟨d, hd, hval⟩ := hLeast.1; dsimp only at hval; rw [← hval]; exact hnonneg d hd

/-- When `dirSearchOptVal σ g = 0`, no feasible direction decreases `‖σ‖` for `0 ≤ α`. -/
theorem norm_le_norm_add_smul_of_dirSearchOptVal_eq_zero {σ g d : EuclideanSpace ℝ ι} {α : ℝ}
    (hopt : dirSearchOptVal σ g = 0) (hd : d ∈ dirSearchFeasible g) (hα : 0 ≤ α) :
    ‖σ‖ ≤ ‖σ + α • d‖ := by
  have hinner : 0 ≤ inner ℝ d σ := (dirSearchOptVal_eq_zero_iff σ g).mp hopt d hd
  refine le_of_sq_le_sq_nonneg (norm_nonneg (σ + α • d)) ?_
  rw [norm_add_smul_sq]
  linarith [show 0 ≤ 2 * α * inner ℝ d σ by positivity, show 0 ≤ α ^ 2 * ‖d‖ ^ 2 by positivity]

/-- **Unit-length property of improving minimizers**: `inner ℝ d σ < 0` forces `‖d‖ = 1`. -/
theorem norm_eq_one_of_isMin_dirSearch {σ g d : EuclideanSpace ℝ ι} (hd : d ∈ dirSearchFeasible g)
    (hmin : ∀ d' ∈ dirSearchFeasible g, inner ℝ d σ ≤ inner ℝ d' σ) (hneg : inner ℝ d σ < 0) :
    ‖d‖ = 1 := by
  rw [mem_dirSearchFeasible_iff] at hd; refine le_antisymm hd.2 ?_
  by_contra hlt; push Not at hlt
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (by rintro rfl; simp at hneg)
  have hd'_mem : ‖d‖⁻¹ • d ∈ dirSearchFeasible g := by
    rw [mem_dirSearchFeasible_iff]; refine ⟨?_, ?_⟩
    · rw [inner_smul_left]; simp only [conj_trivial]
      exact mul_nonneg (inv_nonneg.mpr hd_pos.le) hd.1
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  have hle := hmin (‖d‖⁻¹ • d) hd'_mem
  rw [inner_smul_left] at hle; simp only [conj_trivial] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hd_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul; nlinarith

/-- **Strict Euclidean norm decrease**: `‖d‖ = 1`, `0 < α < -2 * inner ℝ d σ` gives
`‖σ + α • d‖ < ‖σ‖`. -/
theorem norm_add_smul_lt_of_inner_neg {σ d : EuclideanSpace ℝ ι} {α : ℝ}
    (hd : ‖d‖ = 1) (hα0 : 0 < α) (hα : α < -2 * inner ℝ d σ) : ‖σ + α • d‖ < ‖σ‖ := by
  refine lt_of_sq_lt_sq_nonneg (norm_nonneg σ) ?_
  rw [norm_add_smul_sq, hd, one_pow, mul_one]
  linarith [mul_neg_of_pos_of_neg hα0 (by linarith : 2 * inner ℝ d σ + α < 0)]

end DirSearch

/-! ### Step-size lower-bound preservation and discriminant dichotomy -/

/-- Discriminant $(\sigma^T d)^2 - (\|\sigma\|_2^2 - \frac{1}{M + N}\|\hat{\sigma}\|_2^2)$. -/
noncomputable def stepDiscriminant (M N : ℕ)
    (σ d σHat : EuclideanSpace ℝ (Fin M ⊕ Fin N)) : ℝ :=
  (inner ℝ σ d) ^ 2 - (‖σ‖ ^ 2 - (1 / ((M + N : ℕ) : ℝ)) * ‖σHat‖ ^ 2)

/-- Definitional unfolding of `stepDiscriminant`. -/
theorem stepDiscriminant_def (M N : ℕ) (σ d σHat : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    stepDiscriminant M N σ d σHat =
      (inner ℝ σ d) ^ 2 - (‖σ‖ ^ 2 - (1 / ((M + N : ℕ) : ℝ)) * ‖σHat‖ ^ 2) := by rfl

/-- Step-size upper bound $\bar{\alpha} = -\sigma^T d - \sqrt{\Delta}$. -/
noncomputable def alphaMax (M N : ℕ) (σ d σHat : EuclideanSpace ℝ (Fin M ⊕ Fin N)) : ℝ :=
  -inner ℝ σ d - Real.sqrt (stepDiscriminant M N σ d σHat)

/-- Definitional unfolding of `alphaMax`. -/
theorem alphaMax_def (M N : ℕ) (σ d σHat : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    alphaMax M N σ d σHat = -inner ℝ σ d - Real.sqrt (stepDiscriminant M N σ d σHat) := by rfl

private lemma norm_add_smul_sq_sub_lowerBound_sq {M N : ℕ}
    (σ d σHat : EuclideanSpace ℝ (Fin M ⊕ Fin N)) (hMN : 0 < M + N) (hd : ‖d‖ = 1) (α : ℝ) :
    ‖σ + α • d‖ ^ 2 - ((1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖σHat‖) ^ 2 =
      (α + inner ℝ σ d) ^ 2 - stepDiscriminant M N σ d σHat := by
  have hMN_pos : 0 < ((M + N : ℕ) : ℝ) := Nat.cast_pos.mpr hMN
  have hlb_sq : ((1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖σHat‖) ^ 2 =
      (1 / ((M + N : ℕ) : ℝ)) * ‖σHat‖ ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hMN_pos.le]
  rw [norm_add_smul_sq, stepDiscriminant_def, real_inner_comm d σ, hd, one_pow, mul_one, hlb_sq]
  ring

/-- Nonnegativity of `alphaMax` under the proximity lower bound, `inner ℝ σ d ≤ 0`, and
nonnegative step discriminant. -/
theorem alphaMax_nonneg {M N : ℕ} {σ d σHat : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hMN : 0 < M + N) (hinner : inner ℝ σ d ≤ 0)
    (hlb : (1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖σHat‖ ≤ ‖σ‖)
    (hdisc : 0 ≤ stepDiscriminant M N σ d σHat) :
    0 ≤ alphaMax M N σ d σHat := by
  have hMN_pos : 0 < ((M + N : ℕ) : ℝ) := Nat.cast_pos.mpr hMN
  have hlb_sq : (1 / ((M + N : ℕ) : ℝ)) * ‖σHat‖ ^ 2 ≤ ‖σ‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hlb 2
    rwa [mul_pow, div_pow, one_pow, Real.sq_sqrt hMN_pos.le] at hsq
  have hsqrt_le : Real.sqrt (stepDiscriminant M N σ d σHat) ≤ -inner ℝ σ d := by
    have hsq : (Real.sqrt (stepDiscriminant M N σ d σHat)) ^ 2 ≤ (-inner ℝ σ d) ^ 2 := by
      rw [Real.sq_sqrt hdisc, stepDiscriminant_def]; linarith
    nlinarith [Real.sqrt_nonneg (stepDiscriminant M N σ d σHat), neg_nonneg.mpr hinner]
  rw [alphaMax_def]; linarith

/-- At `α = alphaMax` with `0 ≤ stepDiscriminant` and `‖d‖ = 1`, `σ + alphaMax • d` lies on the
proximity lower-bound sphere. -/
theorem norm_add_alphaMax_smul_eq_lowerBound {M N : ℕ}
    {σ d σHat : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hMN : 0 < M + N) (hd : ‖d‖ = 1) (hdisc : 0 ≤ stepDiscriminant M N σ d σHat) :
    ‖σ + alphaMax M N σ d σHat • d‖ = (1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖σHat‖ := by
  have hdiff := norm_add_smul_sq_sub_lowerBound_sq σ d σHat hMN hd (alphaMax M N σ d σHat)
  have hsum : alphaMax M N σ d σHat + inner ℝ σ d =
      -Real.sqrt (stepDiscriminant M N σ d σHat) := by rw [alphaMax_def]; ring
  rw [hsum, neg_sq, Real.sq_sqrt hdisc, sub_self] at hdiff
  exact eq_of_sq_eq_sq_nonneg (norm_nonneg _) (by positivity) (sub_eq_zero.mp hdiff)

/-- Strictly between the two roots, `σ + α • d` strictly violates the proximity lower bound. -/
theorem norm_add_smul_lt_lowerBound_of_mem_Ioo {M N : ℕ}
    {σ d σHat : EuclideanSpace ℝ (Fin M ⊕ Fin N)} {α : ℝ}
    (hMN : 0 < M + N) (hd : ‖d‖ = 1) (hdisc : 0 ≤ stepDiscriminant M N σ d σHat)
    (hα : α ∈ Set.Ioo (alphaMax M N σ d σHat)
      (-inner ℝ σ d + Real.sqrt (stepDiscriminant M N σ d σHat))) :
    ‖σ + α • d‖ < (1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖σHat‖ := by
  rcases hα with ⟨hgt, hlt⟩; rw [alphaMax_def] at hgt
  have habs : |α + inner ℝ σ d| < Real.sqrt (stepDiscriminant M N σ d σHat) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsq_lt : (α + inner ℝ σ d) ^ 2 < stepDiscriminant M N σ d σHat := by
    calc (α + inner ℝ σ d) ^ 2 = |α + inner ℝ σ d| ^ 2 := (sq_abs _).symm
      _ < (Real.sqrt (stepDiscriminant M N σ d σHat)) ^ 2 :=
          pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
      _ = stepDiscriminant M N σ d σHat := Real.sq_sqrt hdisc
  have hdiff := norm_add_smul_sq_sub_lowerBound_sq σ d σHat hMN hd α
  exact lt_of_sq_lt_sq_nonneg (by positivity) (by linarith)

/-- **Exact step-size characterization under nonnegative discriminant**. -/
theorem lowerBound_le_norm_add_smul_of_mem_Icc_alphaMax {M N : ℕ}
    {σ d σHat : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hMN : 0 < M + N) (hd : ‖d‖ = 1) (hinner : inner ℝ σ d ≤ 0)
    (hlb : (1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖σHat‖ ≤ ‖σ‖)
    (hdisc : 0 ≤ stepDiscriminant M N σ d σHat) :
    0 ≤ alphaMax M N σ d σHat ∧
      (∀ α ∈ Set.Icc 0 (alphaMax M N σ d σHat),
        (1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖σHat‖ ≤ ‖σ + α • d‖) ∧
      ‖σ + alphaMax M N σ d σHat • d‖ = (1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖σHat‖ ∧
      (0 < stepDiscriminant M N σ d σHat →
        ∀ α ∈ Set.Ioo (alphaMax M N σ d σHat)
          (-inner ℝ σ d + Real.sqrt (stepDiscriminant M N σ d σHat)),
          ‖σ + α • d‖ < (1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖σHat‖) := by
  refine ⟨alphaMax_nonneg hMN hinner hlb hdisc, ?_,
    norm_add_alphaMax_smul_eq_lowerBound hMN hd hdisc,
    fun _ α hα ↦ norm_add_smul_lt_lowerBound_of_mem_Ioo hMN hd hdisc hα⟩
  rintro α ⟨_, hα_le⟩; rw [alphaMax_def] at hα_le
  have hsq_ge : stepDiscriminant M N σ d σHat ≤ (α + inner ℝ σ d) ^ 2 := by
    calc stepDiscriminant M N σ d σHat
        = (Real.sqrt (stepDiscriminant M N σ d σHat)) ^ 2 := (Real.sq_sqrt hdisc).symm
      _ ≤ (-(α + inner ℝ σ d)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
      _ = (α + inner ℝ σ d) ^ 2 := neg_sq _
  have hdiff := norm_add_smul_sq_sub_lowerBound_sq σ d σHat hMN hd α
  exact le_of_sq_le_sq_nonneg (norm_nonneg _) (by linarith)

/-- **Whole-line preservation under negative discriminant**: when `stepDiscriminant < 0` and
`‖d‖ = 1`, `(1 / √(M + N)) * ‖σHat‖ < ‖σ + α • d‖` holds for all `α : ℝ`. -/
theorem lowerBound_lt_norm_add_smul_of_stepDiscriminant_neg {M N : ℕ}
    {σ d σHat : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hMN : 0 < M + N) (hd : ‖d‖ = 1) (hdisc : stepDiscriminant M N σ d σHat < 0) (α : ℝ) :
    (1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖σHat‖ < ‖σ + α • d‖ := by
  have hdiff := norm_add_smul_sq_sub_lowerBound_sq σ d σHat hMN hd α
  exact lt_of_sq_lt_sq_nonneg (norm_nonneg _) (by linarith [sq_nonneg (α + inner ℝ σ d)])

private lemma kkt_unique_min_of_decomp {ι : Type*} [Fintype ι] {σ g d : EuclideanSpace ℝ ι}
    {μ ν : ℝ} (hd_norm : ‖d‖ = 1) (hμ : 0 ≤ μ) (hν : 0 < ν) (hd_inner : inner ℝ d σ = -ν)
    (hkkt : σ = μ • g - ν • d) :
    ∀ d' ∈ dirSearchFeasible g, inner ℝ d σ ≤ inner ℝ d' σ ∧
      (inner ℝ d' σ = inner ℝ d σ → d' = d) := by
  intro d' hd'; rw [mem_dirSearchFeasible_iff] at hd'
  have hexpand : inner ℝ d' σ = μ * inner ℝ d' g - ν * inner ℝ d' d := by
    rw [hkkt, inner_sub_right, inner_smul_right, inner_smul_right]
  have hcs : inner ℝ d' d ≤ 1 := (real_inner_le_norm d' d).trans
    ((mul_le_mul hd'.2 hd_norm.le (norm_nonneg d) zero_le_one).trans_eq (one_mul 1))
  have hμg : 0 ≤ μ * inner ℝ d' g := mul_nonneg hμ hd'.1
  refine ⟨by rw [hd_inner, hexpand]; nlinarith, fun heq ↦ ?_⟩
  rw [hd_inner, hexpand] at heq
  exact eq_of_norm_le_one_of_one_le_inner hd'.2 hd_norm (by nlinarith)

/-- Two-coordinate vector `(a, b)` in `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
noncomputable def twoCoordVec (a b : ℝ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b))

/-- Definitional unfolding of `twoCoordVec`. -/
theorem twoCoordVec_def (a b : ℝ) :
    twoCoordVec a b = WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) := by rfl

/-- Output coordinate `.inl m` of `twoCoordVec a b`. -/
@[simp, grind =] theorem twoCoordVec_inl (a b : ℝ) (m : Fin 1) : twoCoordVec a b (.inl m) = a :=
  by rfl

/-- Input coordinate `.inr n` of `twoCoordVec a b`. -/
@[simp, grind =] theorem twoCoordVec_inr (a b : ℝ) (n : Fin 1) : twoCoordVec a b (.inr n) = b :=
  by rfl

/-- Inner product of two `twoCoordVec` vectors. -/
@[simp, grind =] theorem inner_twoCoordVec (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (twoCoordVec a₁ b₁) (twoCoordVec a₂ b₂) = a₁ * a₂ + b₁ * b₂ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, mul_comm]

/-- Squared Euclidean norm of `twoCoordVec a b`. -/
@[simp, grind =] theorem norm_twoCoordVec_sq (a b : ℝ) : ‖twoCoordVec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
    twoCoordVec_inl, twoCoordVec_inr]

private lemma twoCoordVec_sub_smul (μ ν a₁ b₁ a₂ b₂ : ℝ) :
    μ • twoCoordVec a₁ b₁ - ν • twoCoordVec a₂ b₂ =
      twoCoordVec (μ * a₁ - ν * a₂) (μ * b₁ - ν * b₂) := by
  ext (m | n) <;> [rw [fin_one_eq_zero m]; rw [fin_one_eq_zero n]] <;> rfl

/-- Unique optimal search direction on `Fin 1 ⊕ Fin 1` for `σ = (c, c)` and `g = (g₁, g₂)`. -/
noncomputable def equalInitOptDir (g₁ g₂ : ℝ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  let r := Real.sqrt (g₁ ^ 2 + g₂ ^ 2)
  if g₂ < g₁ then twoCoordVec (g₂ / r) (-g₁ / r) else twoCoordVec (-g₂ / r) (g₁ / r)

/-- Definitional unfolding of `equalInitOptDir`. -/
theorem equalInitOptDir_def (g₁ g₂ : ℝ) : equalInitOptDir g₁ g₂ =
    let r := Real.sqrt (g₁ ^ 2 + g₂ ^ 2)
    if g₂ < g₁ then twoCoordVec (g₂ / r) (-g₁ / r) else twoCoordVec (-g₂ / r) (g₁ / r) := by rfl

/-- **Negative step discriminant at equal positive coordinates (`M = 1`, `N = 1`)**. -/
theorem stepDiscriminant_neg_at_equal_init {c g₁ g₂ : ℝ}
    (hc : 0 < c) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hne : g₁ ≠ g₂) :
    let σ := twoCoordVec c c; let g := twoCoordVec g₁ g₂; let d := equalInitOptDir g₁ g₂
    d ∈ dirSearchFeasible g ∧
      (∀ d' ∈ dirSearchFeasible g, inner ℝ d σ ≤ inner ℝ d' σ ∧
        (inner ℝ d' σ = inner ℝ d σ → d' = d)) ∧
      inner ℝ d σ < 0 ∧
      stepDiscriminant 1 1 σ d σ = -c ^ 2 * (2 * g₁ * g₂) / (g₁ ^ 2 + g₂ ^ 2) ∧
      stepDiscriminant 1 1 σ d σ < 0 := by
  let r := Real.sqrt (g₁ ^ 2 + g₂ ^ 2); let s : ℝ := if g₂ < g₁ then 1 else -1
  have hr_sq_pos : 0 < g₁ ^ 2 + g₂ ^ 2 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_sq : r ^ 2 = g₁ ^ 2 + g₂ ^ 2 := Real.sq_sqrt hr_sq_pos.le
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_diff : s * (g₁ - g₂) = |g₁ - g₂| := by
    dsimp [s]; split_ifs with hlt
    · rw [abs_of_pos (sub_pos.mpr hlt), one_mul]
    · rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hlt) hne))]; ring
  have hd_eq : equalInitOptDir g₁ g₂ = twoCoordVec (s * g₂ / r) (-s * g₁ / r) := by
    dsimp [equalInitOptDir, s, r]; split_ifs <;> ring_nf
  have hd_norm : ‖equalInitOptDir g₁ g₂‖ = 1 :=
    eq_of_sq_eq_sq_nonneg (norm_nonneg _) zero_le_one (by
      rw [hd_eq, norm_twoCoordVec_sq,
        show (s * g₂ / r) ^ 2 + (-s * g₁ / r) ^ 2 = s ^ 2 * (g₁ ^ 2 + g₂ ^ 2) / r ^ 2 by ring,
        hs_sq, one_mul, hr_sq, div_self hr_sq_pos.ne', one_pow])
  have hd_orth : inner ℝ (equalInitOptDir g₁ g₂) (twoCoordVec g₁ g₂) = 0 := by
    rw [hd_eq, inner_twoCoordVec]; ring
  have hd_feas : equalInitOptDir g₁ g₂ ∈ dirSearchFeasible (twoCoordVec g₁ g₂) := by
    rw [mem_dirSearchFeasible_iff, hd_orth, hd_norm]; exact ⟨le_rfl, le_rfl⟩
  have habs_pos : 0 < |g₁ - g₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let μ : ℝ := c * (g₁ + g₂) / (g₁ ^ 2 + g₂ ^ 2); let ν : ℝ := c * |g₁ - g₂| / r
  have hμ_pos : 0 < μ := by positivity
  have hν_pos : 0 < ν := by positivity
  have hd_inner : inner ℝ (equalInitOptDir g₁ g₂) (twoCoordVec c c) = -ν := by
    rw [hd_eq, inner_twoCoordVec]; dsimp [ν]; rw [← hs_diff]; ring
  have hσ_kkt : twoCoordVec c c = μ • twoCoordVec g₁ g₂ - ν • equalInitOptDir g₁ g₂ := by
    rw [hd_eq, twoCoordVec_sub_smul]; congr 1 <;> {
      dsimp [μ, ν]; rw [← hs_diff]
      field_simp [hr_pos.ne', hr_sq_pos.ne']; ring_nf; rw [hr_sq, hs_sq]; ring }
  have hdisc_eq : stepDiscriminant 1 1 (twoCoordVec c c) (equalInitOptDir g₁ g₂) (twoCoordVec c c) =
      -c ^ 2 * (2 * g₁ * g₂) / (g₁ ^ 2 + g₂ ^ 2) := by
    rw [stepDiscriminant_def, (real_inner_comm _ _).trans hd_inner, norm_twoCoordVec_sq,
      show (-ν) ^ 2 = c ^ 2 * (g₁ - g₂) ^ 2 / (g₁ ^ 2 + g₂ ^ 2) by
        dsimp [ν]; rw [neg_sq, div_pow, mul_pow, sq_abs, hr_sq],
      show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]
    field_simp [hr_sq_pos.ne']; ring
  exact ⟨hd_feas, kkt_unique_min_of_decomp hd_norm hμ_pos.le hν_pos hd_inner hσ_kkt,
    by linarith [hd_inner, hν_pos], hdisc_eq,
    hdisc_eq ▸ div_neg_of_neg_of_pos (by nlinarith [mul_pos hg₁ hg₂, sq_pos_of_pos hc]) hr_sq_pos⟩

/-! ### Backward and forward finite differences and relaxed bisection -/

/-- Standard coordinate unit vector $e_i \in \mathbb{R}^\iota$ (`1` at `i`, `0` elsewhere). -/
noncomputable def coordUnitVec {ι : Type*} (i : ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ by classical exact if j = i then (1 : ℝ) else 0)

/-- Definitional unfolding of `coordUnitVec`. -/
theorem coordUnitVec_def {ι : Type*} (i : ι) :
    coordUnitVec i = WithLp.toLp 2 (fun j ↦ by classical exact if j = i then (1 : ℝ) else 0) :=
  by rfl

/-- `coordUnitVec i` evaluates to `1` at coordinate `i`. -/
@[simp, grind =] theorem coordUnitVec_self {ι : Type*} (i : ι) : coordUnitVec i i = 1 := by
  classical simp [coordUnitVec]

/-- `coordUnitVec i` evaluates to `0` at any coordinate `j ≠ i`. -/
theorem coordUnitVec_of_ne {ι : Type*} {i j : ι} (h : j ≠ i) : coordUnitVec i j = 0 := by
  classical simp [coordUnitVec, h]

/-- Pointwise nonnegativity of `coordUnitVec i j`. -/
theorem coordUnitVec_apply_nonneg {ι : Type*} (i j : ι) : 0 ≤ coordUnitVec i j := by
  classical change 0 ≤ if j = i then (1 : ℝ) else 0; split_ifs <;> norm_num

/-- `coordUnitVec i` is componentwise nonnegative. -/
theorem coordUnitVec_nonneg {ι : Type*} (i : ι) : 0 ≤ coordUnitVec i := coordUnitVec_apply_nonneg i

/-- Every coordinate unit vector has Euclidean norm `1`. -/
@[simp, grind =] theorem norm_coordUnitVec {ι : Type*} [Fintype ι] (i : ι) :
    ‖coordUnitVec i‖ = 1 := by
  classical
  refine eq_of_sq_eq_sq_nonneg (norm_nonneg _) zero_le_one ?_
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [coordUnitVec_of_ne hji, zero_pow two_ne_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Inner product with `coordUnitVec i` on the left extracts coordinate `i`. -/
@[simp, grind =] theorem inner_coordUnitVec_left {ι : Type*} [Fintype ι]
    (i : ι) (x : EuclideanSpace ℝ ι) : inner ℝ (coordUnitVec i) x = x i := by
  classical rw [PiLp.inner_apply, Finset.sum_eq_single i]; · simp
  · intro j _ hji; simp [coordUnitVec_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Inner product with `coordUnitVec i` on the right extracts coordinate `i`. -/
@[simp, grind =] theorem inner_coordUnitVec_right {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (i : ι) : inner ℝ x (coordUnitVec i) = x i := by
  rw [real_inner_comm, inner_coordUnitVec_left]

section FiniteDiff

variable {M N : ℕ} {C : Type*} [Fintype C]

/-- Backward finite difference $g_i = (\Gamma(\sigma) - \Gamma(\sigma - \delta e_i)) / \delta$. -/
noncomputable def backwardFiniteDiff (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (δ : ℝ) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) : EuclideanSpace ℝ (Fin M ⊕ Fin N) :=
  WithLp.toLp 2 fun i ↦
    (totalRobustEfficiency X Y R' σ - totalRobustEfficiency X Y R' (σ - δ • coordUnitVec i)) / δ

/-- Definitional unfolding of `backwardFiniteDiff`. -/
theorem backwardFiniteDiff_def (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (δ : ℝ) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    backwardFiniteDiff X Y R' δ σ = WithLp.toLp 2 fun i ↦
      (totalRobustEfficiency X Y R' σ -
        totalRobustEfficiency X Y R' (σ - δ • coordUnitVec i)) / δ := by rfl

/-- Coordinate `i` of `backwardFiniteDiff`. -/
@[simp, grind =] theorem backwardFiniteDiff_apply (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (δ : ℝ) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) (i : Fin M ⊕ Fin N) :
    backwardFiniteDiff X Y R' δ σ i = (totalRobustEfficiency X Y R' σ -
      totalRobustEfficiency X Y R' (σ - δ • coordUnitVec i)) / δ := by rfl

/-- Forward finite difference $g^+_i = (\Gamma(\sigma + \delta e_i) - \Gamma(\sigma)) / \delta$. -/
noncomputable def forwardFiniteDiff (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (δ : ℝ) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) : EuclideanSpace ℝ (Fin M ⊕ Fin N) :=
  WithLp.toLp 2 fun i ↦
    (totalRobustEfficiency X Y R' (σ + δ • coordUnitVec i) - totalRobustEfficiency X Y R' σ) / δ

/-- Definitional unfolding of `forwardFiniteDiff`. -/
theorem forwardFiniteDiff_def (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (δ : ℝ) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    forwardFiniteDiff X Y R' δ σ = WithLp.toLp 2 fun i ↦
      (totalRobustEfficiency X Y R' (σ + δ • coordUnitVec i) -
        totalRobustEfficiency X Y R' σ) / δ := by rfl

/-- Coordinate `i` of `forwardFiniteDiff`. -/
@[simp, grind =] theorem forwardFiniteDiff_apply (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (δ : ℝ) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) (i : Fin M ⊕ Fin N) :
    forwardFiniteDiff X Y R' δ σ i = (totalRobustEfficiency X Y R' (σ + δ • coordUnitVec i) -
      totalRobustEfficiency X Y R' σ) / δ := by rfl

/-- Nonnegativity of `backwardFiniteDiff` at `i` when `0 < δ`, `0 ≤ σ`, and `δ ≤ σ i`. -/
theorem backwardFiniteDiff_apply_nonneg (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    {δ : ℝ} {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} {i : Fin M ⊕ Fin N}
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hδi : δ ≤ σ i) :
    0 ≤ backwardFiniteDiff X Y R' δ σ i := by
  classical
  have hsub_nn : 0 ≤ σ - δ • coordUnitVec i := euclidean_nonneg_of_forall fun j ↦ by
    by_cases hji : j = i
    · subst hji; change 0 ≤ σ j - δ * coordUnitVec j j; rw [coordUnitVec_self, mul_one]; linarith
    · change 0 ≤ σ j - δ * coordUnitVec i j
      rw [coordUnitVec_of_ne hji, mul_zero, sub_zero]; exact hσ j
  have hsub_le : σ - δ • coordUnitVec i ≤ σ := euclidean_le_of_forall fun j ↦ by
    change σ j - δ * coordUnitVec i j ≤ σ j
    linarith [mul_nonneg hδ.le (coordUnitVec_apply_nonneg i j)]
  exact div_nonneg (sub_nonneg.mpr (totalRobustEfficiency_mono X Y R' hsub_nn hsub_le)) hδ.le

/-- Nonnegativity of `backwardFiniteDiff` when `0 < δ` and `∀ i, δ ≤ σ i`. -/
theorem backwardFiniteDiff_nonneg (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    {δ : ℝ} {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} (hδ : 0 < δ) (hσ : ∀ i, δ ≤ σ i) :
    0 ≤ backwardFiniteDiff X Y R' δ σ :=
  euclidean_nonneg_of_forall fun i ↦ backwardFiniteDiff_apply_nonneg X Y R' hδ
    (euclidean_nonneg_of_forall fun j ↦ hδ.le.trans (hσ j)) (hσ i)

/-- Adding `δ • coordUnitVec i` (`0 ≤ δ`) preserves `IsFeasibleForClassification`. -/
theorem isFeasibleForClassification_add_smul_coordUnitVec
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ} {ρ : Fin M ⊕ Fin N → Type*}
    [∀ i, Fintype (ρ i)] {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} {δ : ℝ}
    (hσ : IsFeasibleForClassification X Y R' σ) (hδ : 0 ≤ δ) (i : Fin M ⊕ Fin N) :
    IsFeasibleForClassification X Y R' (σ + δ • coordUnitVec i) := by
  refine hσ.mono (euclidean_le_of_forall fun j ↦ ?_)
  change σ j ≤ σ j + δ * coordUnitVec i j
  linarith [mul_nonneg hδ (coordUnitVec_apply_nonneg i j)]

/-- **Degeneracy of forward finite differences**: at any classification-feasible `σ` and `0 < δ`,
`forwardFiniteDiff X Y R' δ σ = 0`. -/
theorem forwardFiniteDiff_eq_zero_of_isFeasibleForClassification
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ} {ρ : Fin M ⊕ Fin N → Type*}
    [∀ i, Fintype (ρ i)] {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} {δ : ℝ}
    (hσ : IsFeasibleForClassification X Y R' σ) (hδ : 0 < δ) :
    forwardFiniteDiff X Y R' δ σ = 0 := by
  ext i; change forwardFiniteDiff X Y R' δ σ i = 0
  rw [forwardFiniteDiff_apply,
    (isFeasibleForClassification_add_smul_coordUnitVec hσ hδ.le i).totalRobustEfficiency_eq_card,
    hσ.totalRobustEfficiency_eq_card, sub_self, zero_div]

end FiniteDiff

/-- **Unique minimizer of the direction search at zero gradient**: when `σ ≠ 0`, `-(‖σ‖⁻¹ • σ)`
uniquely minimizes `inner ℝ d σ` over `dirSearchFeasible 0` with value `-‖σ‖ < 0`. -/
theorem unique_min_dirSearch_zero {ι : Type*} [Fintype ι] {σ : EuclideanSpace ℝ ι} (hσ : σ ≠ 0) :
    -(‖σ‖⁻¹ • σ) ∈ dirSearchFeasible 0 ∧
      inner ℝ (-(‖σ‖⁻¹ • σ)) σ = -‖σ‖ ∧
      dirSearchOptVal σ 0 = -‖σ‖ ∧
      dirSearchOptVal σ 0 < 0 ∧
      (∀ d ∈ dirSearchFeasible 0, inner ℝ d σ ≤ inner ℝ (-(‖σ‖⁻¹ • σ)) σ →
        d = -(‖σ‖⁻¹ • σ)) ∧
      (∀ α : ℝ, σ + α • (-(‖σ‖⁻¹ • σ)) = (1 - α / ‖σ‖) • σ) := by
  let dStar := -(‖σ‖⁻¹ • σ)
  have hnorm_pos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
  have hdStar_norm : ‖dStar‖ = 1 := by
    dsimp [dStar]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hdStar_feas : dStar ∈ dirSearchFeasible 0 := by
    rw [mem_dirSearchFeasible_iff, inner_zero_right, hdStar_norm]; exact ⟨le_rfl, le_rfl⟩
  have hdStar_inner : inner ℝ dStar σ = -‖σ‖ := by
    dsimp [dStar]; rw [inner_neg_left, inner_smul_left]
    simp only [conj_trivial, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hnorm_pos.ne', one_mul]
  have hlb : ∀ d ∈ dirSearchFeasible 0, -‖σ‖ ≤ inner ℝ d σ := fun d hd ↦ by
    have hcs : inner ℝ (-d) σ ≤ ‖σ‖ := (real_inner_le_norm (-d) σ).trans
      (by rw [norm_neg]; exact (mul_le_mul_of_nonneg_right hd.2 hnorm_pos.le).trans_eq (one_mul _))
    rw [inner_neg_left] at hcs; linarith
  have hopt : dirSearchOptVal σ 0 = -‖σ‖ := by
    refine le_antisymm ?_ ?_
    · have hle := (isLeast_dirSearchOptVal σ 0).2 ⟨dStar, hdStar_feas, rfl⟩
      dsimp only at hle; rwa [hdStar_inner] at hle
    · obtain ⟨d, hd, hval⟩ := (isLeast_dirSearchOptVal σ 0).1
      dsimp only at hval; rw [← hval]; exact hlb d hd
  refine ⟨hdStar_feas, hdStar_inner, hopt, by linarith, fun d hd hle ↦ ?_, fun α ↦ ?_⟩
  · rw [hdStar_inner] at hle
    have hinner1 : 1 ≤ inner ℝ d dStar := by
      dsimp [dStar]; rw [inner_neg_right, inner_smul_right]
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hle) (inv_nonneg.mpr hnorm_pos.le)
      rw [neg_neg, inv_mul_cancel₀ hnorm_pos.ne'] at hmul; linarith
    exact eq_of_norm_le_one_of_one_le_inner hd.2 hdStar_norm hinner1
  · rw [sub_smul, one_smul, div_eq_mul_inv, mul_smul, smul_neg, sub_eq_add_neg]

/-- **Forward-difference search-direction collapse**: for nonzero classification-feasible `σ` and
`0 < δ`, `forwardFiniteDiff` forces the unique optimal search direction `-(‖σ‖⁻¹ • σ)`. -/
theorem unique_min_dirSearch_of_forwardFiniteDiff
    {M N : ℕ} {C : Type*} [Fintype C] {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} {δ : ℝ}
    (hσ : IsFeasibleForClassification X Y R' σ) (hσ_ne : σ ≠ 0) (hδ : 0 < δ) :
    let g := forwardFiniteDiff X Y R' δ σ; let dStar := -(‖σ‖⁻¹ • σ)
    dStar ∈ dirSearchFeasible g ∧ dirSearchOptVal σ g = -‖σ‖ ∧ dirSearchOptVal σ g < 0 ∧
      (∀ d ∈ dirSearchFeasible g, inner ℝ d σ ≤ inner ℝ dStar σ → d = dStar) ∧
      (∀ α : ℝ, σ + α • dStar = (1 - α / ‖σ‖) • σ) := by
  dsimp only
  obtain ⟨hmem, _, hopt, hneg, huniq, hray⟩ := unique_min_dirSearch_zero hσ_ne
  rw [forwardFiniteDiff_eq_zero_of_isFeasibleForClassification hσ hδ]
  exact ⟨hmem, hopt, hneg, huniq, hray⟩

/-- **Structural vanishing of output uncertainty on two-object VRS uDEA** (`C = Fin 2`, `M = N = 1`,
identity concomitant uncertainty, `0 < X 0 t`). -/
theorem inl_eq_zero_of_mem_singleObjectArgmin_fin_two
    {X : Matrix (Fin 1) (Fin 2) ℝ} {Y : Matrix (Fin 1) (Fin 2) ℝ} {t : Fin 2} (hXt : 0 < X 0 t)
    {σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hσ : σ ∈ singleObjectArgmin X Y
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) t) :
    σ (.inl 0) = 0 := by
  let R₂ : ∀ _ : Fin 1 ⊕ Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  rcases mem_singleObjectArgmin_iff.mp hσ with ⟨hfeas, hmin⟩
  rcases isSingleObjectFeasible_iff.mp hfeas with ⟨hσ0, heff⟩
  refine le_antisymm ?_ (hσ0 (.inl 0))
  by_contra hpos; push Not at hpos
  let s : Fin 2 := 1 - t
  have hst : s ≠ t := by rcases fin_two_cases t with rfl | rfl <;> decide
  have hsum_pair : ∀ f : Fin 2 → ℝ, ∑ c : Fin 2, f c = f s + f t := fun f ↦ by
    rcases fin_two_cases t with rfl | rfl
    · rw [Fin.sum_univ_two]; exact add_comm (f 0) (f 1)
    · exact Fin.sum_univ_two f
  have hout_eval : ∀ (τ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (η : Fin 2 ⊕ Fin 2 → ℝ),
      deaB (Fin 2) *ᵥ η = deaRhs → 0 ≤ η →
      deaMatrix X Y t (.inl 0) ⬝ᵥ η +
        τ (.inl 0) * ‖WithLp.toLp 2 (uncertaintyMatrix R₂ t (.inl 0) *ᵥ η)‖ =
        (-(Y 0 s - Y 0 t) + τ (.inl 0) * Real.sqrt 2) * η (.inl s) := by
    intro τ η hB hη0
    obtain ⟨hsum, hinr0⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB; rw [hsum_pair] at hsum
    have hηt : η (.inl t) = 1 - η (.inl s) := by linarith
    have hA : deaMatrix X Y t (.inl 0) ⬝ᵥ η = -(Y 0 s - Y 0 t) * η (.inl s) := by
      rw [deaMatrix_inl_dotProduct, hsum_pair, hηt, hinr0, mul_one]; ring
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (uncertaintyMatrix R₂ t (.inl 0) *ᵥ η)
    have hws : w s = η (.inl s) := by
      change (uncertaintyMatrix R₂ t (.inl 0) *ᵥ η) s = η (.inl s)
      simp [R₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.one_apply, hst]
    have hwt : w t = -η (.inl s) := by
      change (uncertaintyMatrix R₂ t (.inl 0) *ᵥ η) t = -η (.inl s)
      simp [R₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.one_apply, hinr0, hηt]; ring
    have hw_norm : ‖w‖ = Real.sqrt 2 * η (.inl s) := eq_of_sq_eq_sq_nonneg (norm_nonneg w)
      (mul_nonneg (Real.sqrt_nonneg 2) (hη0 (.inl s)))
      (by rw [EuclideanSpace.real_norm_sq_eq, hsum_pair, hws, hwt, mul_pow,
            Real.sq_sqrt (by norm_num)]; ring)
    change deaMatrix X Y t (.inl 0) ⬝ᵥ η + τ (.inl 0) * ‖w‖ = _
    rw [hA, hw_norm]; ring
  by_cases hcase : -(Y 0 s - Y 0 t) + σ (.inl 0) * Real.sqrt 2 ≤ 0
  · let τ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := twoCoordVec 0 (σ (.inr 0))
    have hτ0 : 0 ≤ τ := euclidean_nonneg_of_forall fun
      | .inl m => by rw [fin_one_eq_zero m, twoCoordVec_inl]
      | .inr n => by rw [fin_one_eq_zero n, twoCoordVec_inr]; exact hσ0 (.inr 0)
    have hτ_feas : IsSingleObjectFeasible X Y R₂ t τ := by
      rw [isSingleObjectFeasible_iff]
      refine ⟨hτ0, (robustEfficiency_eq_one_iff_socp X Y R₂ t hτ0).mpr fun η hη ↦ ?_⟩
      rcases mem_socpFeasibleSet_iff.mp hη with ⟨hsocp, hB, hη0⟩
      refine (robustEfficiency_eq_one_iff_socp X Y R₂ t hσ0).mp heff η
        (mem_socpFeasibleSet_iff.mpr ⟨?_, hB, hη0⟩)
      rintro (m | n)
      · rw [fin_one_eq_zero m, hout_eval σ η hB hη0]
        exact mul_nonpos_of_nonpos_of_nonneg hcase (hη0 (.inl s))
      · rw [fin_one_eq_zero n]; simpa [τ] using hsocp (.inr 0)
    have hle := hmin τ hτ_feas
    have hσ_sq : ‖σ‖ ^ 2 = σ (.inl 0) ^ 2 + σ (.inr 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    have hτ_sq : ‖τ‖ ^ 2 = σ (.inr 0) ^ 2 := by
      rw [norm_twoCoordVec_sq, zero_pow two_ne_zero, zero_add]
    nlinarith [pow_le_pow_left₀ (norm_nonneg σ) hle 2, sq_pos_of_pos hpos]
  · push Not at hcase
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    let a' : ℝ := max (σ (.inl 0) / 2) ((σ (.inl 0) + (Y 0 s - Y 0 t) / Real.sqrt 2) / 2)
    have ha'_pos : 0 < a' := lt_of_lt_of_le (half_pos hpos) (le_max_left _ _)
    have ha'_lt : a' < σ (.inl 0) :=
      max_lt (half_lt_self hpos) (by linarith [(div_lt_iff₀ hsqrt2_pos).mpr (by linarith :
        Y 0 s - Y 0 t < σ (.inl 0) * Real.sqrt 2)])
    have ha'_gap : 0 < -(Y 0 s - Y 0 t) + a' * Real.sqrt 2 := by
      have hge : (σ (.inl 0) + (Y 0 s - Y 0 t) / Real.sqrt 2) / 2 ≤ a' := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hge hsqrt2_pos.le
      have hcancel : (σ (.inl 0) + (Y 0 s - Y 0 t) / Real.sqrt 2) / 2 * Real.sqrt 2 =
          (σ (.inl 0) * Real.sqrt 2 + (Y 0 s - Y 0 t)) / 2 := by field_simp [hsqrt2_pos.ne']
      linarith
    let τ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := twoCoordVec a' 0
    have hτ0 : 0 ≤ τ := euclidean_nonneg_of_forall fun
      | .inl m => by rw [fin_one_eq_zero m, twoCoordVec_inl]; exact ha'_pos.le
      | .inr n => by rw [fin_one_eq_zero n, twoCoordVec_inr]
    have hτ_feas : IsSingleObjectFeasible X Y R₂ t τ := by
      rw [isSingleObjectFeasible_iff]
      refine ⟨hτ0, (robustEfficiency_eq_one_iff_socp X Y R₂ t hτ0).mpr fun η hη ↦ ?_⟩
      rcases mem_socpFeasibleSet_iff.mp hη with ⟨hsocp, hB, hη0⟩
      obtain ⟨hsum, _⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB; rw [hsum_pair] at hsum
      have hout := hsocp (.inl 0); rw [hout_eval τ η hB hη0, twoCoordVec_inl] at hout
      have hηs0 : η (.inl s) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hout ha'_gap) (hη0 (.inl s))
      have hin : deaMatrix X Y t (.inr 0) ⬝ᵥ η ≤ 0 := by simpa [τ] using hsocp (.inr 0)
      rw [deaMatrix_inr_dotProduct, hsum_pair, hηs0, show η (.inl t) = 1 by linarith,
        mul_zero, zero_add, mul_one] at hin
      linarith [nonpos_of_mul_nonpos_right (by linarith : X 0 t * (1 - η (.inr 1)) ≤ 0) hXt]
    have hle := hmin τ hτ_feas
    have hτ_norm : ‖τ‖ = a' := eq_of_sq_eq_sq_nonneg (norm_nonneg τ) ha'_pos.le
      (by rw [norm_twoCoordVec_sq, zero_pow two_ne_zero, add_zero])
    linarith [(le_abs_self _).trans (coord_abs_le_euclidean_norm σ (.inl 0))]

/-- Output coordinate `.inl m` of `dominatedTwoObjSigmaStar` equals `0`. -/
@[simp, grind =] theorem dominatedTwoObjSigmaStar_inl (m : Fin 1) :
    dominatedTwoObjSigmaStar (.inl m) = 0 := by
  rw [fin_one_eq_zero m]
  exact inl_eq_zero_of_mem_singleObjectArgmin_fin_two (dominatedTwoObj_entries_pos 1).1
    dominatedTwoObjSigmaStar_mem_singleObjectArgmin_one

/-- Input coordinate `.inr n` of `dominatedTwoObjSigmaStar` equals `1 / √2`. -/
@[simp, grind =] theorem dominatedTwoObjSigmaStar_inr (n : Fin 1) :
    dominatedTwoObjSigmaStar (.inr n) = 1 / Real.sqrt 2 := by
  rw [fin_one_eq_zero n]
  have hnorm := congrArg (fun x : ℝ ↦ x ^ 2) norm_dominatedTwoObjSigmaStar
  change ‖dominatedTwoObjSigmaStar‖ ^ 2 = (1 / Real.sqrt 2) ^ 2 at hnorm
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
    dominatedTwoObjSigmaStar_inl, zero_pow two_ne_zero, zero_add] at hnorm
  exact eq_of_sq_eq_sq_nonneg
    ((isSingleObjectFeasible_iff.mp isSingleObjectFeasible_dominatedTwoObjSigmaStar).1 (.inr 0))
    (by positivity) hnorm

/-- **Strict separation of backward and forward finite differences on `dominatedTwoObj`**. -/
theorem forwardFiniteDiff_zero_and_backwardFiniteDiff_pos_dominatedTwoObj :
    let R₂ : ∀ _ : Fin 1 ⊕ Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let δ : ℝ := 1 / (2 * Real.sqrt 2); let σ := sigmaHat dominatedTwoObjProfile
    forwardFiniteDiff dominatedTwoObjX dominatedTwoObjY R₂ δ σ = 0 ∧
      0 < backwardFiniteDiff dominatedTwoObjX dominatedTwoObjY R₂ δ σ (.inr 0) ∧
      backwardFiniteDiff dominatedTwoObjX dominatedTwoObjY R₂ δ σ ≠ 0 := by
  let R₂ : ∀ _ : Fin 1 ⊕ Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let δ : ℝ := 1 / (2 * Real.sqrt 2)
  let eIn : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := coordUnitVec (.inr 0)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hδ_pos : 0 < δ := by positivity
  have hfeas :=
    isFeasibleForClassification_sigmaHat dominatedTwoObjProfile_mem_singleObjectArgminProd
  let τ := sigmaHat dominatedTwoObjProfile - δ • eIn
  have hτ_eq : τ = twoCoordVec 0 δ := by
    ext (m | n) <;> [rw [fin_one_eq_zero m]; rw [fin_one_eq_zero n]]
    · change sigmaHat dominatedTwoObjProfile (.inl 0) - δ * eIn (.inl 0) = 0
      rw [sigmaHat_dominatedTwoObjProfile, dominatedTwoObjSigmaStar_inl,
        coordUnitVec_of_ne (by decide)]; ring
    · change sigmaHat dominatedTwoObjProfile (.inr 0) - δ * eIn (.inr 0) = δ
      rw [sigmaHat_dominatedTwoObjProfile, dominatedTwoObjSigmaStar_inr, coordUnitVec_self]
      dsimp [δ]; field_simp [hsqrt2_pos.ne']; ring
  have hτ0 : 0 ≤ τ := hτ_eq ▸ euclidean_nonneg_of_forall fun
    | .inl m => by rw [fin_one_eq_zero m, twoCoordVec_inl]
    | .inr n => by rw [fin_one_eq_zero n, twoCoordVec_inr]; exact hδ_pos.le
  have hτ_norm_lt : ‖τ‖ < ‖dominatedTwoObjSigmaStar‖ := by
    rw [norm_dominatedTwoObjSigmaStar]
    refine lt_of_sq_lt_sq_nonneg (by positivity) ?_
    rw [hτ_eq, norm_twoCoordVec_sq, zero_pow two_ne_zero, zero_add]
    dsimp [δ]; field_simp [hsqrt2_pos.ne']; norm_num
  have hlt_card : totalRobustEfficiency dominatedTwoObjX dominatedTwoObjY R₂ τ <
      (Fintype.card (Fin 2) : ℝ) := lt_of_le_of_ne (totalRobustEfficiency_le_card _ _ _ τ) fun heq ↦
      not_lt_of_ge ((mem_singleObjectArgmin_iff.mp
        dominatedTwoObjSigmaStar_mem_singleObjectArgmin_one).2 τ
        (((totalRobustEfficiency_eq_card_iff hτ0).mp heq).isSingleObjectFeasible 1)) hτ_norm_lt
  have hbwd_pos : 0 < backwardFiniteDiff dominatedTwoObjX dominatedTwoObjY R₂ δ
      (sigmaHat dominatedTwoObjProfile) (.inr 0) := by
    rw [backwardFiniteDiff_apply, hfeas.totalRobustEfficiency_eq_card]
    exact div_pos (sub_pos.mpr hlt_card) hδ_pos
  refine ⟨forwardFiniteDiff_eq_zero_of_isFeasibleForClassification hfeas hδ_pos,
    hbwd_pos, fun hzero ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (.inr 0)) hzero
  change backwardFiniteDiff dominatedTwoObjX dominatedTwoObjY R₂ δ
    (sigmaHat dominatedTwoObjProfile) (.inr 0) = 0 at h0
  linarith

section Bisection

variable {M N : ℕ} {C : Type*} [Fintype C]

/-- Relaxed bisection step-size set `{ α ∈ [0, αBar] | |C| - ε ≤ Γ(σ + α d) }`. -/
def bisectionFeasibleSteps (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (σ d : EuclideanSpace ℝ (Fin M ⊕ Fin N)) (αBar ε : ℝ) : Set ℝ :=
  {α ∈ Set.Icc 0 αBar | (Fintype.card C : ℝ) - ε ≤ totalRobustEfficiency X Y R' (σ + α • d)}

/-- Definitional unfolding of `bisectionFeasibleSteps`. -/
theorem bisectionFeasibleSteps_def (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (σ d : EuclideanSpace ℝ (Fin M ⊕ Fin N)) (αBar ε : ℝ) :
    bisectionFeasibleSteps X Y R' σ d αBar ε = {α ∈ Set.Icc 0 αBar |
      (Fintype.card C : ℝ) - ε ≤ totalRobustEfficiency X Y R' (σ + α • d)} := by rfl

/-- Membership characterization for `bisectionFeasibleSteps`. -/
@[simp, grind =] theorem mem_bisectionFeasibleSteps_iff
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ} {ρ : Fin M ⊕ Fin N → Type*}
    [∀ i, Fintype (ρ i)] {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σ d : EuclideanSpace ℝ (Fin M ⊕ Fin N)} {αBar ε α : ℝ} :
    α ∈ bisectionFeasibleSteps X Y R' σ d αBar ε ↔
      (0 ≤ α ∧ α ≤ αBar) ∧
        (Fintype.card C : ℝ) - ε ≤ totalRobustEfficiency X Y R' (σ + α • d) := by rfl

/-- **Bisection interval nonemptiness at `0`**: when `σ` is feasible-for-classification, `0 ≤ ε`,
and `0 ≤ αBar`, `0 ∈ bisectionFeasibleSteps X Y R' σ d αBar ε`. -/
theorem zero_mem_bisectionFeasibleSteps {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (d : EuclideanSpace ℝ (Fin M ⊕ Fin N)) {αBar ε : ℝ}
    (hσ : IsFeasibleForClassification X Y R' σ) (hε : 0 ≤ ε) (hαBar : 0 ≤ αBar) :
    (0 : ℝ) ∈ bisectionFeasibleSteps X Y R' σ d αBar ε := by
  rw [mem_bisectionFeasibleSteps_iff, zero_smul, add_zero, hσ.totalRobustEfficiency_eq_card]
  exact ⟨⟨le_rfl, hαBar⟩, by linarith⟩

/-- Set-comprehension form of bisection feasibility at `0`. -/
theorem zero_mem_bisectionInterval {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (d : EuclideanSpace ℝ (Fin M ⊕ Fin N)) {αBar ε : ℝ}
    (hσ : IsFeasibleForClassification X Y R' σ) (hε : 0 ≤ ε) (hαBar : 0 ≤ αBar) :
    (0 : ℝ) ∈ {α ∈ Set.Icc 0 αBar |
      (Fintype.card C : ℝ) - ε ≤ totalRobustEfficiency X Y R' (σ + α • d)} :=
  zero_mem_bisectionFeasibleSteps d hσ hε hαBar

end Bisection

/-! ### Concrete three-object DEA witness of negative step discriminant -/

private noncomputable def threeCoordVec (a b₀ b₁ : ℝ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) :=
  WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ a) ![b₀, b₁])

private lemma threeCoordVec_inl (a b₀ b₁ : ℝ) (m : Fin 1) :
    threeCoordVec a b₀ b₁ (.inl m) = a := rfl
private lemma threeCoordVec_inr_zero (a b₀ b₁ : ℝ) : threeCoordVec a b₀ b₁ (.inr 0) = b₀ := rfl
private lemma threeCoordVec_inr_one (a b₀ b₁ : ℝ) : threeCoordVec a b₀ b₁ (.inr 1) = b₁ := rfl

private lemma norm_threeCoordVec_sq (a b₀ b₁ : ℝ) :
    ‖threeCoordVec a b₀ b₁‖ ^ 2 = a ^ 2 + b₀ ^ 2 + b₁ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
    threeCoordVec_inl, threeCoordVec_inr_zero, threeCoordVec_inr_one, ← add_assoc]

private lemma inner_threeCoordVec (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    inner ℝ (threeCoordVec a₁ b₁ c₁) (threeCoordVec a₂ b₂ c₂) =
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  change a₂ * a₁ + (b₂ * b₁ + c₂ * c₁) = a₁ * a₂ + b₁ * b₂ + c₁ * c₂; ring

private lemma threeCoordVec_sub_smul (μ ν a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    μ • threeCoordVec a₁ b₁ c₁ - ν • threeCoordVec a₂ b₂ c₂ =
      threeCoordVec (μ * a₁ - ν * a₂) (μ * b₁ - ν * b₂) (μ * c₁ - ν * c₂) := by
  ext (m | n); · rw [fin_one_eq_zero m]; rfl
  · rcases fin_two_cases n with rfl | rfl <;> rfl

private lemma threeCoordVec_le {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    threeCoordVec a₁ b₁ c₁ ≤ threeCoordVec a₂ b₂ c₂ := euclidean_le_of_forall fun
    | .inl m => by rw [fin_one_eq_zero m]; exact ha
    | .inr n => by rcases fin_two_cases n with rfl | rfl <;> [exact hb; exact hc]

private lemma threeCoordVec_nonneg {a b₀ b₁ : ℝ} (ha : 0 ≤ a) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    0 ≤ threeCoordVec a b₀ b₁ := euclidean_nonneg_of_forall fun
    | .inl m => by rw [fin_one_eq_zero m]; exact ha
    | .inr n => by rcases fin_two_cases n with rfl | rfl <;> [exact hb₀; exact hb₁]

private lemma coordUnitVec_inr_eq :
    (coordUnitVec (.inr 0) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) = threeCoordVec 0 1 0 ∧
      (coordUnitVec (.inr 1) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) = threeCoordVec 0 0 1 := by
  refine ⟨?_, ?_⟩ <;> {
    ext (m | n); · rw [fin_one_eq_zero m, threeCoordVec_inl, coordUnitVec_of_ne (by decide)]
    · rcases fin_two_cases n with rfl | rfl <;>
        [rw [threeCoordVec_inr_zero]; rw [threeCoordVec_inr_one]] <;>
        first | rw [coordUnitVec_self] | rw [coordUnitVec_of_ne (by decide)] }

/-- Two-input three-object input matrix `[[1, 2, 4], [10, 40, 11]]` (`M = 1`, `N = 2`). -/
def negDiscThreeObjX : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 2, 4], ![10, 40, 11]]

/-- Single-output three-object output matrix `[[2, 1, 1]]`. -/
def negDiscThreeObjY : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![2, 1, 1]]

/-- Minimum-norm single-object capable vector $(0, 1 / \sqrt{2}, 0)$ for object `1 : Fin 3`. -/
noncomputable def negDiscThreeObjSigmaOne : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) :=
  (1 / Real.sqrt 2) • coordUnitVec (.inr 0)

/-- Minimum-norm single-object capable vector $(0, 0, 1 / \sqrt{2})$ for object `2 : Fin 3`. -/
noncomputable def negDiscThreeObjSigmaTwo : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) :=
  (1 / Real.sqrt 2) • coordUnitVec (.inr 1)

/-- Canonical single-object minimum-norm profile ${\bf\Sigma} = (0, \sigma^{1,*}, \sigma^{2,*})$. -/
noncomputable def negDiscThreeObjProfile : Fin 3 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)
  | 0 => 0 | 1 => negDiscThreeObjSigmaOne | 2 => negDiscThreeObjSigmaTwo

/-- All entries of `negDiscThreeObjX` and `negDiscThreeObjY` are strictly positive. -/
theorem negDiscThreeObj_entries_pos :
    (∀ n c, 0 < negDiscThreeObjX n c) ∧ (∀ m c, 0 < negDiscThreeObjY m c) :=
  ⟨fun n c ↦ by rcases fin_two_cases n with rfl | rfl <;>
      (rcases fin_three_cases c with rfl | rfl | rfl <;> norm_num [negDiscThreeObjX]),
   fun m c ↦ by rw [fin_one_eq_zero m]
                rcases fin_three_cases c with rfl | rfl | rfl <;> norm_num [negDiscThreeObjY]⟩

private lemma negDiscThreeObjX_vals :
    negDiscThreeObjX 0 0 = 1 ∧ negDiscThreeObjX 0 1 = 2 ∧ negDiscThreeObjX 0 2 = 4 ∧
      negDiscThreeObjX 1 0 = 10 ∧ negDiscThreeObjX 1 1 = 40 ∧ negDiscThreeObjX 1 2 = 11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Object `0` in `(negDiscThreeObjX, negDiscThreeObjY)` is nominally efficient (`E^0 = 1`). -/
theorem deaEfficiency_negDiscThreeObj_zero :
    deaEfficiency negDiscThreeObjX negDiscThreeObjY 0 = 1 := by
  obtain ⟨hx0, hx1, hx2, _, _, _⟩ := negDiscThreeObjX_vals
  rw [deaEfficiency_eq_one_iff]; intro η hη
  rcases mem_deaFeasibleSet_iff.mp hη with ⟨hA, hB, hη0⟩
  obtain ⟨hsum, _⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB; rw [Fin.sum_univ_three] at hsum
  have hin : deaMatrix negDiscThreeObjX negDiscThreeObjY 0 (.inr 0) ⬝ᵥ η ≤ 0 := hA (.inr 0)
  rw [deaMatrix_inr_dotProduct, Fin.sum_univ_three, hx0, hx1, hx2] at hin
  have h1 : 0 ≤ η (.inl 1) := hη0 (.inl 1); have h2 : 0 ≤ η (.inl 2) := hη0 (.inl 2)
  linarith

private lemma uncertaintyMatrix_id_inr_mulVec (t : Fin 3) (n : Fin 2) (η : Fin 3 ⊕ Fin 2 → ℝ)
    (c : Fin 3) :
    (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 2 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) t
      (.inr n) *ᵥ η) c = η (.inl c) - if c = t then η (.inr 1) else 0 := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
  split_ifs with hct; · subst hct; rfl
  · simp

private lemma robustEfficiency_negDiscThreeObj_le_of_pointZero
    {t : Fin 3} (ht : t = 1 ∨ t = 2)
    {σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} (hσ0 : 0 ≤ σ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hout : -1 + σ (.inl 0) * Real.sqrt 2 ≤ 0)
    (hin0 : negDiscThreeObjX 0 0 - negDiscThreeObjX 0 t * θ +
      σ (.inr 0) * Real.sqrt (1 + θ ^ 2) ≤ 0)
    (hin1 : negDiscThreeObjX 1 0 - negDiscThreeObjX 1 t * θ +
      σ (.inr 1) * Real.sqrt (1 + θ ^ 2) ≤ 0) :
    robustEfficiency negDiscThreeObjX negDiscThreeObjY
      (fun _ : Fin 1 ⊕ Fin 2 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) t σ ≤ θ := by
  let R₃ : ∀ _ : Fin 1 ⊕ Fin 2, Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let η : Fin 3 ⊕ Fin 2 → ℝ := fun
    | .inl c => if c = 0 then 1 else 0
    | .inr k => if k = 0 then 1 else θ
  have hη : η ∈ socpFeasibleSet negDiscThreeObjX negDiscThreeObjY R₃ t σ := by
    rw [mem_socpFeasibleSet_iff]; refine ⟨?_, ?_, ?_⟩
    · rintro (m | n)
      · rw [fin_one_eq_zero m]
        have hA : deaMatrix negDiscThreeObjX negDiscThreeObjY t (.inl 0) ⬝ᵥ η = -1 := by
          rcases ht with rfl | rfl <;>
            norm_num [deaMatrix_inl_dotProduct, Fin.sum_univ_three, negDiscThreeObjY, η]
        let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (uncertaintyMatrix R₃ t (.inl 0) *ᵥ η)
        have hw_sq : ‖w‖ ^ 2 = 2 := by
          rcases ht with rfl | rfl <;> {
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
            simp [w, R₃, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
              Matrix.one_apply, η]; norm_num }
        change deaMatrix negDiscThreeObjX negDiscThreeObjY t (.inl 0) ⬝ᵥ η + σ (.inl 0) * ‖w‖ ≤ 0
        rwa [hA, ← Real.sqrt_sq (norm_nonneg w), hw_sq]
      · let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (uncertaintyMatrix R₃ t (.inr n) *ᵥ η)
        have hw_sq : ‖w‖ ^ 2 = 1 + θ ^ 2 := by
          rcases ht with rfl | rfl <;> {
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
            simp [w, R₃, uncertaintyMatrix_id_inr_mulVec, η] }
        have hA : deaMatrix negDiscThreeObjX negDiscThreeObjY t (.inr n) ⬝ᵥ η =
            negDiscThreeObjX n 0 - negDiscThreeObjX n t * θ := by
          rw [deaMatrix_inr_dotProduct, Fin.sum_univ_three]; simp [η]
        change deaMatrix negDiscThreeObjX negDiscThreeObjY t (.inr n) ⬝ᵥ η + σ (.inr n) * ‖w‖ ≤ 0
        rw [hA, ← Real.sqrt_sq (norm_nonneg w), hw_sq]
        rcases fin_two_cases n with rfl | rfl <;> [exact hin0; exact hin1]
    · rw [deaB_mulVec_eq_deaRhs_iff]; exact ⟨by simp [η], rfl⟩
    · rintro (c | k)
      · rcases fin_three_cases c with rfl | rfl | rfl <;> norm_num [η]
      · rcases fin_two_cases k with rfl | rfl <;> [exact zero_le_one; exact hθ0]
  simpa [deaCost_dotProduct, η] using (isLeast_socpFeasibleSet _ _ R₃ t hσ0).2 ⟨η, hη, rfl⟩

private lemma one_div_sqrt_two_le_norm_negDiscThreeObj (t : Fin 3) (ht : t = 1 ∨ t = 2)
    {σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)}
    (hσ : IsSingleObjectFeasible negDiscThreeObjX negDiscThreeObjY
      (fun _ : Fin 1 ⊕ Fin 2 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) t σ) :
    1 / Real.sqrt 2 ≤ ‖σ‖ := by
  obtain ⟨hx00, hx01, hx02, hx10, hx11, hx12⟩ := negDiscThreeObjX_vals
  rcases isSingleObjectFeasible_iff.mp hσ with ⟨hσ0, heff⟩
  by_contra hlt; push Not at hlt
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcoord_lt : ∀ i : Fin 1 ⊕ Fin 2, σ i * Real.sqrt 2 < 1 := fun i ↦
    calc σ i * Real.sqrt 2
        ≤ ‖σ‖ * Real.sqrt 2 := mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (coord_abs_le_euclidean_norm σ i)) hsqrt2_pos.le
      _ < (1 / Real.sqrt 2) * Real.sqrt 2 := mul_lt_mul_of_pos_right hlt hsqrt2_pos
      _ = 1 := one_div_mul_cancel hsqrt2_pos.ne'
  let δ : ℝ := min (1 / 2)
    (min ((1 - σ (.inr 0) * Real.sqrt 2) / 4) ((1 - σ (.inr 1) * Real.sqrt 2) / 40))
  have hδ_pos : 0 < δ := lt_min (by norm_num)
    (lt_min (by linarith [hcoord_lt (.inr 0)]) (by linarith [hcoord_lt (.inr 1)]))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_inr0 : 4 * δ ≤ 1 - σ (.inr 0) * Real.sqrt 2 := by
    have h1 : δ ≤ (1 - σ (.inr 0) * Real.sqrt 2) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ_inr1 : 40 * δ ≤ 1 - σ (.inr 1) * Real.sqrt 2 := by
    have h1 : δ ≤ (1 - σ (.inr 1) * Real.sqrt 2) / 40 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hsqrt_le : Real.sqrt (1 + (1 - δ) ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith)
  have h0_nn : 0 ≤ σ (.inr 0) := hσ0 (.inr 0); have h1_nn : 0 ≤ σ (.inr 1) := hσ0 (.inr 1)
  have hmul0 := mul_le_mul_of_nonneg_left hsqrt_le h0_nn
  have hmul1 := mul_le_mul_of_nonneg_left hsqrt_le h1_nn
  have hub := robustEfficiency_negDiscThreeObj_le_of_pointZero ht hσ0 (θ := 1 - δ) (by linarith)
    (by linarith [hcoord_lt (.inl 0)])
    (by rcases ht with rfl | rfl <;> [rw [hx00, hx01]; rw [hx00, hx02]] <;>
        linarith [hcoord_lt (.inr 0), hmul0])
    (by rcases ht with rfl | rfl <;> [rw [hx10, hx11]; rw [hx10, hx12]] <;>
        linarith [hcoord_lt (.inr 1), hmul1])
  linarith

private lemma unit_mem_singleObjectArgmin_negDiscThreeObj (t s : Fin 3) (n : Fin 2)
    (ht : t = 1 ∧ s = 2 ∧ n = 0 ∨ t = 2 ∧ s = 1 ∧ n = 1) :
    ((1 / Real.sqrt 2) • coordUnitVec (.inr n) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) ∈
      singleObjectArgmin negDiscThreeObjX negDiscThreeObjY
        (fun _ : Fin 1 ⊕ Fin 2 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) t := by
  let R₃ : ∀ _ : Fin 1 ⊕ Fin 2, Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let e : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := coordUnitVec (.inr n)
  let u : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := (1 / Real.sqrt 2) • e
  obtain ⟨hx00, hx01, hx02, hx10, hx11, hx12⟩ := negDiscThreeObjX_vals
  have h0 : 0 ≤ u := euclidean_nonneg_of_forall fun i ↦ by
    change 0 ≤ (1 / Real.sqrt 2) * e i
    exact mul_nonneg (by positivity) (coordUnitVec_apply_nonneg (.inr n) i)
  have hnorm : ‖u‖ = 1 / Real.sqrt 2 := by
    dsimp [u, e]; rw [norm_smul, norm_coordUnitVec, mul_one, Real.norm_of_nonneg (by positivity)]
  have ht12 : t = 1 ∨ t = 2 := by rcases ht with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> simp
  rw [mem_singleObjectArgmin_iff, isSingleObjectFeasible_iff]
  refine ⟨⟨h0, (robustEfficiency_eq_one_iff_socp _ _ R₃ t h0).mpr fun η hη ↦ ?_⟩, fun σ' hσ' ↦ ?_⟩
  · rcases mem_socpFeasibleSet_iff.mp hη with ⟨hsocp, hB, hη0⟩
    obtain ⟨hsum, _⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB; rw [Fin.sum_univ_three] at hsum
    by_contra hlt; push Not at hlt
    let α := η (.inl 0); let β := η (.inl s); let δ := 1 - η (.inr 1)
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hβ0 : 0 ≤ β := hη0 (.inl s)
    have hin := hsocp (.inr n)
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (uncertaintyMatrix R₃ t (.inr n) *ᵥ η)
    have hw_norm : ‖w‖ = Real.sqrt (α ^ 2 + (δ - α - β) ^ 2 + β ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg w)]; congr 1
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (uncertaintyMatrix R₃ t (.inr n) *ᵥ η) 0 ^ 2 +
        (uncertaintyMatrix R₃ t (.inr n) *ᵥ η) 1 ^ 2 +
        (uncertaintyMatrix R₃ t (.inr n) *ᵥ η) 2 ^ 2 = _
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hη1 : η (.inl 1) = 1 - α - β := by dsimp [α, β]; linarith
        simp only [R₃, uncertaintyMatrix_id_inr_mulVec, ite_true,
          show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false, sub_zero, hη1]
        dsimp [α, β, δ]; ring
      · have hη2 : η (.inl 2) = 1 - α - β := by dsimp [α, β]; linarith
        simp only [R₃, uncertaintyMatrix_id_inr_mulVec, ite_true,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false, sub_zero, hη2]
        dsimp [α, β, δ]; ring
    have hA : 2 * δ - α + 2 * β ≤ deaMatrix negDiscThreeObjX negDiscThreeObjY t (.inr n) ⬝ᵥ η := by
      rw [deaMatrix_inr_dotProduct, Fin.sum_univ_three]
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        [rw [hx00, hx01, hx02]; rw [hx10, hx11, hx12]] <;>
        (dsimp [α, β, δ] at hβ0 hδ_pos ⊢; linarith)
    have hu_coord : u (.inr n) = 1 / Real.sqrt 2 := by
      change (1 / Real.sqrt 2) * e (.inr n) = _; dsimp [e]; rw [coordUnitVec_self, mul_one]
    change deaMatrix negDiscThreeObjX negDiscThreeObjY t (.inr n) ⬝ᵥ η + u (.inr n) * ‖w‖ ≤ 0 at hin
    rw [hu_coord, hw_norm] at hin; linarith [socp_three_coord_lower_bound α β δ]
  · rw [hnorm]; exact one_div_sqrt_two_le_norm_negDiscThreeObj t ht12 hσ'

/-- `negDiscThreeObjSigmaOne` belongs to `singleObjectArgmin` for object `1 : Fin 3`. -/
theorem negDiscThreeObjSigmaOne_mem_singleObjectArgmin :
    negDiscThreeObjSigmaOne ∈ singleObjectArgmin negDiscThreeObjX negDiscThreeObjY
      (fun _ : Fin 1 ⊕ Fin 2 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 :=
  unit_mem_singleObjectArgmin_negDiscThreeObj 1 2 0 (Or.inl ⟨rfl, rfl, rfl⟩)

/-- `negDiscThreeObjSigmaTwo` belongs to `singleObjectArgmin` for object `2 : Fin 3`. -/
theorem negDiscThreeObjSigmaTwo_mem_singleObjectArgmin :
    negDiscThreeObjSigmaTwo ∈ singleObjectArgmin negDiscThreeObjX negDiscThreeObjY
      (fun _ : Fin 1 ⊕ Fin 2 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 2 :=
  unit_mem_singleObjectArgmin_negDiscThreeObj 2 1 1 (Or.inr ⟨rfl, rfl, rfl⟩)

/-- `negDiscThreeObjProfile` belongs to `singleObjectArgminProd`. -/
theorem negDiscThreeObjProfile_mem_singleObjectArgminProd :
    negDiscThreeObjProfile ∈ singleObjectArgminProd negDiscThreeObjX negDiscThreeObjY
      (fun _ : Fin 1 ⊕ Fin 2 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [mem_singleObjectArgminProd_iff]; intro t
  rcases fin_three_cases t with rfl | rfl | rfl
  · exact zero_mem_singleObjectArgmin_of_deaEfficiency_eq_one _ deaEfficiency_negDiscThreeObj_zero
  · exact negDiscThreeObjSigmaOne_mem_singleObjectArgmin
  · exact negDiscThreeObjSigmaTwo_mem_singleObjectArgmin

private lemma sigmaHat_negDiscThreeObjProfile_eq :
    sigmaHat negDiscThreeObjProfile = threeCoordVec 0 (1 / Real.sqrt 2) (1 / Real.sqrt 2) := by
  let eIn0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := coordUnitVec (.inr 0)
  let eIn1 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := coordUnitVec (.inr 1)
  have hc0 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  ext (m | n)
  · rw [fin_one_eq_zero m, threeCoordVec_inl]
    refine le_antisymm ?_ (le_sigmaHat negDiscThreeObjProfile 0 (.inl 0))
    rw [sigmaHat_apply, Finset.sup'_le_iff]; intro t _
    rcases fin_three_cases t with rfl | rfl | rfl
    · exact le_rfl
    · change (1 / Real.sqrt 2) * eIn0 (.inl 0) ≤ 0; rw [coordUnitVec_of_ne (by decide), mul_zero]
    · change (1 / Real.sqrt 2) * eIn1 (.inl 0) ≤ 0; rw [coordUnitVec_of_ne (by decide), mul_zero]
  · rcases fin_two_cases n with rfl | rfl
    · rw [threeCoordVec_inr_zero]
      have hlb : 1 / Real.sqrt 2 ≤ sigmaHat negDiscThreeObjProfile (.inr 0) := by
        simpa [negDiscThreeObjProfile, negDiscThreeObjSigmaOne] using
          le_sigmaHat negDiscThreeObjProfile 1 (.inr 0)
      refine le_antisymm ?_ hlb; rw [sigmaHat_apply, Finset.sup'_le_iff]; intro t _
      rcases fin_three_cases t with rfl | rfl | rfl
      · exact hc0
      · change (1 / Real.sqrt 2) * eIn0 (.inr 0) ≤ _; rw [coordUnitVec_self, mul_one]
      · change (1 / Real.sqrt 2) * eIn1 (.inr 0) ≤ _
        rw [coordUnitVec_of_ne (by decide), mul_zero]; exact hc0
    · rw [threeCoordVec_inr_one]
      have hlb : 1 / Real.sqrt 2 ≤ sigmaHat negDiscThreeObjProfile (.inr 1) := by
        simpa [negDiscThreeObjProfile, negDiscThreeObjSigmaTwo] using
          le_sigmaHat negDiscThreeObjProfile 2 (.inr 1)
      refine le_antisymm ?_ hlb; rw [sigmaHat_apply, Finset.sup'_le_iff]; intro t _
      rcases fin_three_cases t with rfl | rfl | rfl
      · exact hc0
      · change (1 / Real.sqrt 2) * eIn0 (.inr 1) ≤ _
        rw [coordUnitVec_of_ne (by decide), mul_zero]; exact hc0
      · change (1 / Real.sqrt 2) * eIn1 (.inr 1) ≤ _; rw [coordUnitVec_self, mul_one]

/-- `sigmaHat negDiscThreeObjProfile` is not defined by any single object (`t : Fin 3`). -/
theorem not_mem_singleObjectArgmin_sigmaHat_negDiscThreeObjProfile (t : Fin 3) :
    sigmaHat negDiscThreeObjProfile ∉ singleObjectArgmin negDiscThreeObjX negDiscThreeObjY
      (fun _ : Fin 1 ⊕ Fin 2 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) t := by
  intro hmem
  have hnorm_sq : ‖sigmaHat negDiscThreeObjProfile‖ ^ 2 = 1 := by
    rw [sigmaHat_negDiscThreeObjProfile_eq, norm_threeCoordVec_sq, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hprof := mem_singleObjectArgminProd_iff.mp
    negDiscThreeObjProfile_mem_singleObjectArgminProd t
  have heq := (norm_eq_singleObjectProximity_of_mem_singleObjectArgmin hmem).trans
    (norm_eq_singleObjectProximity_of_mem_singleObjectArgmin hprof).symm
  have hsq_eq : ‖negDiscThreeObjProfile t‖ ^ 2 = 1 := by rw [← heq, hnorm_sq]
  rcases fin_three_cases t with rfl | rfl | rfl
  · simp [negDiscThreeObjProfile] at hsq_eq
  · dsimp [negDiscThreeObjProfile, negDiscThreeObjSigmaOne] at hsq_eq
    rw [norm_smul, norm_coordUnitVec, mul_one, Real.norm_of_nonneg (by positivity), div_pow,
      one_pow, Real.sq_sqrt (by norm_num)] at hsq_eq; norm_num at hsq_eq
  · dsimp [negDiscThreeObjProfile, negDiscThreeObjSigmaTwo] at hsq_eq
    rw [norm_smul, norm_coordUnitVec, mul_one, Real.norm_of_nonneg (by positivity), div_pow,
      one_pow, Real.sq_sqrt (by norm_num)] at hsq_eq; norm_num at hsq_eq

private lemma backwardFiniteDiff_negDiscThreeObj_bounds :
    let R₃ : ∀ _ : Fin 1 ⊕ Fin 2, Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let g := backwardFiniteDiff negDiscThreeObjX negDiscThreeObjY R₃ (1 / (2 * Real.sqrt 2))
      (sigmaHat negDiscThreeObjProfile)
    g (.inl 0) = 0 ∧ 0 < g (.inr 1) ∧ g (.inr 1) < g (.inr 0) := by
  let R₃ : ∀ _ : Fin 1 ⊕ Fin 2, Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  obtain ⟨hx00, hx01, hx02, hx10, hx11, hx12⟩ := negDiscThreeObjX_vals
  let σ := sigmaHat negDiscThreeObjProfile
  let c : ℝ := 1 / Real.sqrt 2; let δ : ℝ := 1 / (2 * Real.sqrt 2)
  let eOut : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := coordUnitVec (.inl 0)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos : 0 < c := one_div_pos.mpr hsqrt2_pos; have hδ_pos : 0 < δ := by positivity
  have hσ_eq : σ = threeCoordVec 0 c c := sigmaHat_negDiscThreeObjProfile_eq
  have hfeas :=
    isFeasibleForClassification_sigmaHat negDiscThreeObjProfile_mem_singleObjectArgminProd
  have htot_σ : totalRobustEfficiency negDiscThreeObjX negDiscThreeObjY R₃ σ = 3 := by
    simpa using hfeas.totalRobustEfficiency_eq_card
  have hg_inl : backwardFiniteDiff negDiscThreeObjX negDiscThreeObjY R₃ δ σ (.inl 0) = 0 := by
    have habs : ∀ i, |(σ - δ • eOut) i| = |(σ + δ • eOut) i| := by
      rintro (m | n)
      · rw [fin_one_eq_zero m]
        change |σ (.inl 0) - δ * eOut (.inl 0)| = |σ (.inl 0) + δ * eOut (.inl 0)|
        rw [hσ_eq, threeCoordVec_inl, coordUnitVec_self, mul_one, zero_sub, zero_add, abs_neg]
      · rcases fin_two_cases n with rfl | rfl
        · change |σ (.inr 0) - δ * eOut (.inr 0)| = |σ (.inr 0) + δ * eOut (.inr 0)|
          rw [coordUnitVec_of_ne (by decide)]; simp
        · change |σ (.inr 1) - δ * eOut (.inr 1)| = |σ (.inr 1) + δ * eOut (.inr 1)|
          rw [coordUnitVec_of_ne (by decide)]; simp
    have htot_sub :
        totalRobustEfficiency negDiscThreeObjX negDiscThreeObjY R₃ (σ - δ • eOut) = 3 := by
      rw [totalRobustEfficiency_of_abs_eq _ _ R₃ habs]
      simpa using (isFeasibleForClassification_add_smul_coordUnitVec hfeas hδ_pos.le
        (.inl 0)).totalRobustEfficiency_eq_card
    rw [backwardFiniteDiff_apply, htot_σ, htot_sub, sub_self, zero_div]
  have hc_sub : c - δ = δ := by dsimp [c, δ]; field_simp [hsqrt2_pos.ne']; ring
  let σ₀ := σ - δ • (coordUnitVec (.inr 0) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
  have hσ₀_eq : σ₀ = threeCoordVec 0 δ c := by
    dsimp [σ₀]; rw [hσ_eq, coordUnitVec_inr_eq.1, ← one_smul ℝ (threeCoordVec 0 c c),
      threeCoordVec_sub_smul]; congr 1 <;> linarith
  have hσ₀_nn : 0 ≤ σ₀ := hσ₀_eq ▸ threeCoordVec_nonneg le_rfl hδ_pos.le hc_pos.le
  have heff1_σ₀ : robustEfficiency negDiscThreeObjX negDiscThreeObjY R₃ 1 σ₀ ≤ 3 / 4 := by
    have hsqrt_eval : Real.sqrt (1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 :=
      eq_of_sq_eq_sq_nonneg (Real.sqrt_nonneg _) (by norm_num)
        (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hsqrt_gt : (5 / 4 : ℝ) < Real.sqrt 2 :=
      lt_of_sq_lt_sq_nonneg hsqrt2_pos.le (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hfrac0 : δ * (5 / 4) < 1 / 2 := by
      dsimp [δ]; rw [show (1 / (2 * Real.sqrt 2)) * (5 / 4) = (5 / 8) / Real.sqrt 2 by ring,
        div_lt_iff₀ hsqrt2_pos]; linarith
    have hfrac1 : c * (5 / 4) ≤ 5 / 4 := by
      dsimp [c]; rw [one_div_mul_eq_div, div_le_iff₀ hsqrt2_pos]; linarith
    exact robustEfficiency_negDiscThreeObj_le_of_pointZero (Or.inl rfl) hσ₀_nn (by norm_num)
      (by rw [hσ₀_eq, threeCoordVec_inl]; norm_num)
      (by rw [hσ₀_eq, threeCoordVec_inr_zero, hsqrt_eval, hx00, hx01]; linarith)
      (by rw [hσ₀_eq, threeCoordVec_inr_one, hsqrt_eval, hx10, hx11]; linarith)
  have htot_σ₀ : totalRobustEfficiency negDiscThreeObjX negDiscThreeObjY R₃ σ₀ ≤ 11 / 4 := by
    rw [totalRobustEfficiency_def, Fin.sum_univ_three]
    linarith [robustEfficiency_le_one negDiscThreeObjX negDiscThreeObjY R₃ 0 σ₀,
      robustEfficiency_le_one negDiscThreeObjX negDiscThreeObjY R₃ 2 σ₀]
  let σ₁ := σ - δ • (coordUnitVec (.inr 1) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
  have hσ₁_eq : σ₁ = threeCoordVec 0 c δ := by
    dsimp [σ₁]; rw [hσ_eq, coordUnitVec_inr_eq.2, ← one_smul ℝ (threeCoordVec 0 c c),
      threeCoordVec_sub_smul]; congr 1 <;> linarith
  have hσ₁_nn : 0 ≤ σ₁ := hσ₁_eq ▸ threeCoordVec_nonneg le_rfl hc_pos.le hδ_pos.le
  have heff0_σ₁ : robustEfficiency negDiscThreeObjX negDiscThreeObjY R₃ 0 σ₁ = 1 :=
    robustEfficiency_eq_one_of_le _ _ R₃ 0 le_rfl hσ₁_nn
      (by rw [robustEfficiency_zero, deaEfficiency_negDiscThreeObj_zero])
  have heff1_σ₁ : robustEfficiency negDiscThreeObjX negDiscThreeObjY R₃ 1 σ₁ = 1 := by
    have hle : negDiscThreeObjSigmaOne ≤ σ₁ := by
      have heq1 : negDiscThreeObjSigmaOne = threeCoordVec 0 c 0 := by
        dsimp [negDiscThreeObjSigmaOne, c]; rw [coordUnitVec_inr_eq.1]
        simpa using threeCoordVec_sub_smul (1 / Real.sqrt 2) 0 0 1 0 0 0 0
      rw [heq1, hσ₁_eq]; exact threeCoordVec_le le_rfl le_rfl hδ_pos.le
    exact (isSingleObjectFeasible_iff.mp
      ((mem_singleObjectArgmin_iff.mp negDiscThreeObjSigmaOne_mem_singleObjectArgmin).1.mono hle)).2
  have heff2_σ₁_lb : 10 / 11 ≤ robustEfficiency negDiscThreeObjX negDiscThreeObjY R₃ 2 σ₁ := by
    obtain ⟨η, hη, hval⟩ := (isLeast_socpFeasibleSet _ _ R₃ 2 hσ₁_nn).1
    dsimp only at hval; rw [← hval, deaCost_dotProduct]
    rcases mem_socpFeasibleSet_iff.mp hη with ⟨hsocp, hB, hη0⟩
    obtain ⟨hsum, _⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB; rw [Fin.sum_univ_three] at hsum
    have hnn : 0 ≤ σ₁ (.inr 1) * ‖WithLp.toLp 2 (uncertaintyMatrix R₃ 2 (.inr 1) *ᵥ η)‖ :=
      mul_nonneg (hσ₁_nn (.inr 1)) (norm_nonneg _)
    have hA_le : deaMatrix negDiscThreeObjX negDiscThreeObjY 2 (.inr 1) ⬝ᵥ η ≤ 0 := by
      linarith [hsocp (.inr 1)]
    rw [deaMatrix_inr_dotProduct, Fin.sum_univ_three, hx10, hx11, hx12] at hA_le
    have h1 : 0 ≤ η (.inl 1) := hη0 (.inl 1); have h2 : 0 ≤ η (.inl 2) := hη0 (.inl 2)
    linarith
  have heff2_σ₁_ub : robustEfficiency negDiscThreeObjX negDiscThreeObjY R₃ 2 σ₁ ≤ 39 / 40 := by
    have hsqrt_le : Real.sqrt (1 + (39 / 40 : ℝ) ^ 2) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by norm_num)
    have hm0 : c * Real.sqrt (1 + (39 / 40 : ℝ) ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hsqrt_le hc_pos.le).trans_eq (one_div_mul_cancel hsqrt2_pos.ne')
    have hm1 : δ * Real.sqrt (1 + (39 / 40 : ℝ) ^ 2) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hsqrt_le hδ_pos.le).trans_eq
        (by dsimp [δ]; field_simp [hsqrt2_pos.ne'])
    exact robustEfficiency_negDiscThreeObj_le_of_pointZero (Or.inr rfl) hσ₁_nn (by norm_num)
      (by rw [hσ₁_eq, threeCoordVec_inl]; norm_num)
      (by rw [hσ₁_eq, threeCoordVec_inr_zero, hx00, hx02]; linarith)
      (by rw [hσ₁_eq, threeCoordVec_inr_one, hx10, hx12]; linarith)
  have htot_σ₁_lb : 32 / 11 ≤ totalRobustEfficiency negDiscThreeObjX negDiscThreeObjY R₃ σ₁ := by
    rw [totalRobustEfficiency_def, Fin.sum_univ_three, heff0_σ₁, heff1_σ₁]; linarith
  have htot_σ₁_ub : totalRobustEfficiency negDiscThreeObjX negDiscThreeObjY R₃ σ₁ ≤ 119 / 40 := by
    rw [totalRobustEfficiency_def, Fin.sum_univ_three, heff0_σ₁, heff1_σ₁]; linarith
  exact ⟨hg_inl, by rw [backwardFiniteDiff_apply, htot_σ]; exact div_pos (by linarith) hδ_pos,
    by rw [backwardFiniteDiff_apply, backwardFiniteDiff_apply, htot_σ]
       exact div_lt_div_of_pos_right (by linarith) hδ_pos⟩

/-- **Concrete DEA category witness of negative step discriminant at $\hat{\sigma}({\bf\Sigma})$**:
on `(negDiscThreeObjX, negDiscThreeObjY)` with positive inputs/outputs and identity concomitant
uncertainty, `negDiscThreeObjProfile ∈ singleObjectArgminProd`, `sigmaHat` is not defined by any
single object, and the unique optimal direction `d` for `backwardFiniteDiff` achieves
`inner ℝ d (sigmaHat σs) < 0` with `stepDiscriminant 1 2 (sigmaHat σs) d (sigmaHat σs) < 0`. -/
theorem exists_dea_category_backwardDiff_stepDiscriminant_neg :
    ∃ (X : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 1) (Fin 3) ℝ)
      (σs : Fin 3 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (δ : ℝ)
      (d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)),
      let R₃ : ∀ _ : Fin 1 ⊕ Fin 2, Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
      let σ := sigmaHat σs
      let g := backwardFiniteDiff X Y R₃ δ σ
      (∀ n c, 0 < X n c) ∧ (∀ m c, 0 < Y m c) ∧
      σs ∈ singleObjectArgminProd X Y R₃ ∧ (∀ t, σ ∉ singleObjectArgmin X Y R₃ t) ∧
      0 < δ ∧ 0 < g (.inr 0) ∧ 0 < g (.inr 1) ∧ g (.inr 0) ≠ g (.inr 1) ∧
      d ∈ dirSearchFeasible g ∧
      (∀ d' ∈ dirSearchFeasible g, inner ℝ d σ ≤ inner ℝ d' σ ∧
        (inner ℝ d' σ = inner ℝ d σ → d' = d)) ∧
      inner ℝ d σ < 0 ∧ stepDiscriminant 1 2 σ d σ < 0 := by
  let R₃ : ∀ _ : Fin 1 ⊕ Fin 2, Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let σ := sigmaHat negDiscThreeObjProfile; let δ : ℝ := 1 / (2 * Real.sqrt 2)
  let g := backwardFiniteDiff negDiscThreeObjX negDiscThreeObjY R₃ δ σ
  obtain ⟨hg0, hg2_pos, hg2_lt_g1⟩ := backwardFiniteDiff_negDiscThreeObj_bounds
  let g₁ := g (.inr 0); let g₂ := g (.inr 1)
  have hg1_pos : 0 < g₁ := hg2_pos.trans hg2_lt_g1
  have hg_eq : g = threeCoordVec 0 g₁ g₂ := by
    ext (m | n)
    · rw [fin_one_eq_zero m, threeCoordVec_inl]; exact hg0
    · rcases fin_two_cases n with rfl | rfl <;>
        [rw [threeCoordVec_inr_zero]; rw [threeCoordVec_inr_one]]
  let r := Real.sqrt (g₁ ^ 2 + g₂ ^ 2)
  have hr_sq_pos : 0 < g₁ ^ 2 + g₂ ^ 2 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_sq : r ^ 2 = g₁ ^ 2 + g₂ ^ 2 := Real.sq_sqrt hr_sq_pos.le
  let d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := threeCoordVec 0 (g₂ / r) (-g₁ / r)
  have hd_norm : ‖d‖ = 1 := eq_of_sq_eq_sq_nonneg (norm_nonneg d) zero_le_one (by
    rw [norm_threeCoordVec_sq,
      show (0 : ℝ) ^ 2 + (g₂ / r) ^ 2 + (-g₁ / r) ^ 2 = (g₁ ^ 2 + g₂ ^ 2) / r ^ 2 by ring,
      hr_sq, div_self hr_sq_pos.ne', one_pow])
  have hd_orth : inner ℝ d g = 0 := by rw [hg_eq, inner_threeCoordVec]; ring
  have hd_feas : d ∈ dirSearchFeasible g := by
    rw [mem_dirSearchFeasible_iff, hd_orth, hd_norm]; exact ⟨le_rfl, le_rfl⟩
  let c : ℝ := 1 / Real.sqrt 2; have hc_pos : 0 < c := by positivity
  have hσ_eq : σ = threeCoordVec 0 c c := sigmaHat_negDiscThreeObjProfile_eq
  let μ : ℝ := c * (g₁ + g₂) / (g₁ ^ 2 + g₂ ^ 2); let ν : ℝ := c * (g₁ - g₂) / r
  have hμ_pos : 0 < μ := by positivity
  have hν_pos : 0 < ν := div_pos (mul_pos hc_pos (sub_pos.mpr hg2_lt_g1)) hr_pos
  have hd_inner : inner ℝ d σ = -ν := by rw [hσ_eq, inner_threeCoordVec]; dsimp [ν]; ring
  have hσ_kkt : σ = μ • g - ν • d := by
    dsimp [d]; rw [hσ_eq, hg_eq, threeCoordVec_sub_smul]; congr 1
    · ring
    · dsimp [μ, ν]; field_simp [hr_pos.ne', hr_sq_pos.ne']; rw [hr_sq]; ring
    · dsimp [μ, ν]; field_simp [hr_pos.ne', hr_sq_pos.ne']; rw [hr_sq]; ring
  have hdisc_neg : stepDiscriminant 1 2 σ d σ < 0 := by
    rw [stepDiscriminant_def, (real_inner_comm d σ).trans hd_inner]
    have hσ_sq : ‖σ‖ ^ 2 = 1 := by
      rw [hσ_eq, norm_threeCoordVec_sq]; dsimp [c]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hν_sq : (-ν) ^ 2 < 1 / 2 := by
      dsimp [ν, c]
      rw [neg_sq, div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), hr_sq]
      calc (1 / 2) * (g₁ - g₂) ^ 2 / (g₁ ^ 2 + g₂ ^ 2)
          < (1 / 2) * (g₁ ^ 2 + g₂ ^ 2) / (g₁ ^ 2 + g₂ ^ 2) :=
            div_lt_div_of_pos_right (by nlinarith [mul_pos hg1_pos hg2_pos]) hr_sq_pos
        _ = 1 / 2 := mul_div_cancel_right₀ (1 / 2) hr_sq_pos.ne'
    rw [hσ_sq, show ((1 + 2 : ℕ) : ℝ) = 3 by norm_num]; linarith
  exact ⟨negDiscThreeObjX, negDiscThreeObjY, negDiscThreeObjProfile, δ, d,
    negDiscThreeObj_entries_pos.1, negDiscThreeObj_entries_pos.2,
    negDiscThreeObjProfile_mem_singleObjectArgminProd,
    not_mem_singleObjectArgmin_sigmaHat_negDiscThreeObjProfile,
    by positivity, hg1_pos, hg2_pos, hg2_lt_g1.ne', hd_feas,
    kkt_unique_min_of_decomp hd_norm hμ_pos.le hν_pos hd_inner hσ_kkt,
    by linarith [hd_inner, hν_pos], hdisc_neg⟩

attribute [nolint defsWithUnderscore] totalRobustEfficiency dirSearchFeasible dirSearchOptVal
  stepDiscriminant alphaMax twoCoordVec equalInitOptDir coordUnitVec backwardFiniteDiff
  forwardFiniteDiff bisectionFeasibleSteps negDiscThreeObjX negDiscThreeObjY
  negDiscThreeObjSigmaOne negDiscThreeObjSigmaTwo negDiscThreeObjProfile

end Papers.arxiv_2209_01052
