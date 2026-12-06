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

public import Papers.arxiv_2209_01052.RobustDEA

/-!
# Category Proximity to Equitable Efficiency and Single-Object Bounds

This module formalizes classification feasibility, the category proximity to equitable efficiency
$\mathcal{P}^s$, single-object uncertain DEA proximity and minimum-norm capable profiles
${\bf\Sigma}$, the componentwise maximum construction $\hat{\sigma}({\bf\Sigma})$, the upper and
lower proximity bounds and single-object reduction, a concrete non-degenerate two-object witness
achieving exact proximity $1 / \sqrt{2}$, and non-attainment witnesses on genuine positive data
matrices under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01052.IsFeasibleForClassification`,
  `Papers.arxiv_2209_01052.IsFeasibleForClassification.mono`,
  `Papers.arxiv_2209_01052.isFeasibleForClassification_of_le`,
  `Papers.arxiv_2209_01052.exists_isFeasibleForClassification_of_rank_eq_card`,
  `Papers.arxiv_2209_01052.exists_isFeasibleForClassification_identity`: nonnegative uncertainty
  vectors achieving unit robust efficiency across an entire category, monotonicity, and existence
  under full column rank.
- `Papers.arxiv_2209_01052.categoryProximity`,
  `Papers.arxiv_2209_01052.categoryProximity_nonneg`,
  `Papers.arxiv_2209_01052.categoryProximity_le_norm`,
  `Papers.arxiv_2209_01052.le_categoryProximity_of_forall_le`,
  `Papers.arxiv_2209_01052.categoryProximity_eq_of_isLeast`,
  `Papers.arxiv_2209_01052.categoryProximity_eq_zero_of_forall_deaEfficiency_eq_one`: category
  proximity $\mathcal{P}^s$ defined as the infimum of Euclidean norms over classification-feasible
  uncertainty vectors, order bounds, attainment characterization, and vanishing on nominally
  efficient categories.
- `Papers.arxiv_2209_01052.IsSingleObjectFeasible`,
  `Papers.arxiv_2209_01052.singleObjectProximity`,
  `Papers.arxiv_2209_01052.singleObjectArgmin`,
  `Papers.arxiv_2209_01052.singleObjectArgminProd`,
  `Papers.arxiv_2209_01052.sigmaHat`,
  `Papers.arxiv_2209_01052.isFeasibleForClassification_sigmaHat`: single-object capability,
  single-object proximity and minimum-norm solution sets, product profiles ${\bf\Sigma}$, and
  classification feasibility of the componentwise maximum $\hat{\sigma}({\bf\Sigma})$.
- `Papers.arxiv_2209_01052.categoryProximity_bounds_of_mem_singleObjectArgminProd`,
  `Papers.arxiv_2209_01052.categoryProximity_bounds_single_input_output`,
  `Papers.arxiv_2209_01052.categoryProximity_sup_inf_bounds`,
  `Papers.arxiv_2209_01052.categoryProximity_eq_norm_sigmaHat`: two-sided $\sqrt{M + N}$ bounds
  relating $\mathcal{P}^s$ and $\|\hat{\sigma}({\bf\Sigma})\|_2$, single-input single-output
  $\sqrt{2}$ specialization, supremum-infimum bounds over ${\bf\Sigma}$, and exact equality when
  $\hat{\sigma}({\bf\Sigma})$ solves a single-object problem.
- `Papers.arxiv_2209_01052.dominatedTwoObjX`,
  `Papers.arxiv_2209_01052.dominatedTwoObjY`,
  `Papers.arxiv_2209_01052.dominatedTwoObjSigmaStar`,
  `Papers.arxiv_2209_01052.nonempty_singleObjectArgminProd_dominatedTwoObj`,
  `Papers.arxiv_2209_01052.categoryProximity_dominatedTwoObj`: intended-domain two-object
  witness with strictly positive inputs and outputs where `singleObjectArgminProd` is nonempty and
  $\mathcal{P}^s = 1 / \sqrt{2} > 0$.
- `Papers.arxiv_2209_01052.tiedOutputTwoObjX`,
  `Papers.arxiv_2209_01052.tiedOutputTwoObjY`,
  `Papers.arxiv_2209_01052.not_exists_min_norm_isFeasibleForClassification_tiedOutputTwoObj`,
  `Papers.arxiv_2209_01052.emptyArgminPosProxX`,
  `Papers.arxiv_2209_01052.emptyArgminPosProxY`,
  `Papers.arxiv_2209_01052.singleObjectArgminProd_emptyArgminPosProx_eq_empty`,
  `Papers.arxiv_2209_01052.categoryProximity_emptyArgminPosProx_pos`: positive-data
  counterexamples demonstrating non-attainment of minimum-norm capable uncertainty vectors and
  necessity of nonemptiness of `singleObjectArgminProd` in the supremum-infimum corollary.

## Source correspondence

- Section 2, Eq. (5) and Property 2 (`Classifying_with_Uncertain_Data_Envelopment.tex:450–498`):
  `IsFeasibleForClassification`, `IsFeasibleForClassification.mono`,
  `isFeasibleForClassification_of_le`, `exists_isFeasibleForClassification_of_rank_eq_card`,
  `exists_isFeasibleForClassification_identity`, `categoryProximity`.
- Section 2, single-object uDEA profiles and $\hat{\sigma}({\bf\Sigma})$ (lines 500–512):
  `IsSingleObjectFeasible`, `singleObjectProximity`, `singleObjectArgmin`,
  `singleObjectArgminProd`, `sigmaHat`, `isFeasibleForClassification_sigmaHat`.
- Section 2, Theorem 2 (lines 514–559) and Section 5 (lines 904–909):
  `categoryProximity_bounds_of_mem_singleObjectArgminProd`,
  `categoryProximity_bounds_single_input_output`.
- Section 2, Corollary 1 (lines 562–576):
  `bddAbove_norm_sigmaHat_image`, `bddBelow_norm_sigmaHat_image`,
  `categoryProximity_sup_inf_bounds`.
- Section 2, Corollary 2 (lines 580–601):
  `categoryProximity_eq_norm_sigmaHat`.

## Formalization Notes

- In `arXiv:2209.01052v1`, Section 2, Eq. (5) (lines 458–461), lines 502–504,
  and Corollary 1 (lines 562–576), the category and single-object
  proximities are written with $\min$ and $\arg\min$. On strictly positive VRS data with tied
  maximal outputs ($X = \begin{bmatrix} 1 & 2 \end{bmatrix}$,
  $Y = \begin{bmatrix} 1 & 1 \end{bmatrix}$, $R'_i = I$), every $(\varepsilon, 0)$ with
  $\varepsilon > 0$ is feasible-for-classification while $\sigma = 0$ gives
  $\mathcal{E}^2(0) \le 1 / 2 < 1$, so the feasible set is not closed and no minimum-norm element
  exists (`not_exists_min_norm_isFeasibleForClassification_tiedOutputTwoObj`,
  `singleObjectArgmin_tiedOutputTwoObj_one_eq_empty`). Extending to three objects
  ($X = \begin{bmatrix} 1 & 2 & 2 \end{bmatrix}$, $Y = \begin{bmatrix} 2 & 2 & 1 \end{bmatrix}$,
  $R'_i = I$) yields an empty product $\prod_{t \in C^s} \arg\min$ together with strictly positive
  category proximity $\mathcal{P}^s \ge 1 / \sqrt{2} > 0$
  (`singleObjectArgminProd_emptyArgminPosProx_eq_empty`,
  `one_div_sqrt_two_le_categoryProximity_emptyArgminPosProx`,
  `categoryProximity_emptyArgminPosProx_pos`). Formulating proximity with `sInf` and stating
  `0 < M + N` and `(singleObjectArgminProd X Y R').Nonempty` explicitly in
  `categoryProximity_sup_inf_bounds` preserves all bounds of Section 2.
- In `arXiv:2209.01052v1`, Section 4 (lines 846–848), the
  initialization discussion remarks that any set with one or two elements has a proximity value
  of zero. Under input-oriented VRS DEA, a singleton category always has nominal efficiency $1$
  and proximity $0$ (`deaEfficiency_eq_one_of_subsingleton`,
  `categoryProximity_eq_zero_of_subsingleton`), whereas on the two-element category
  $X = \begin{bmatrix} 1 & 2 \end{bmatrix}$, $Y = \begin{bmatrix} 2 & 1 \end{bmatrix}$ with
  $R'_i = I$, the second object is strictly dominated and the exact proximity is
  $\mathcal{P}^s = 1 / \sqrt{2} > 0$ (`categoryProximity_dominatedTwoObj`,
  `categoryProximity_dominatedTwoObj_pos`).
-/

public section

namespace Papers.arxiv_2209_01052

open scoped Matrix

/-! ### Private Euclidean and infimum helpers -/

private lemma bddBelow_norm_image {E : Type*} [SeminormedAddCommGroup E] (S : Set E) :
    BddBelow ((fun x ↦ ‖x‖) '' S) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x⟩

private lemma sInf_norm_image_nonneg {E : Type*} [SeminormedAddCommGroup E] (S : Set E) :
    0 ≤ sInf ((fun x ↦ ‖x‖) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact le_csInf (hne.image _) (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x)

private lemma coord_le_euclidean_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    x i ≤ ‖x‖ := by
  by_cases hxi : x i ≤ 0
  · exact hxi.trans (norm_nonneg x)
  · push Not at hxi
    rw [← Real.sqrt_sq hxi.le, ← Real.sqrt_sq (norm_nonneg x)]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

private lemma norm_toLp_sum_elim_fin_one_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) :
        EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  let v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b))
  rw [← Real.sqrt_sq (norm_nonneg v)]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  rfl

/-! ### Feasible-for-classification uncertainty vectors and category proximity -/

/-- Nonnegative uncertainty scale vector `σ` is feasible-for-classification for the category `C`
if `0 ≤ σ` and every object `t : C` achieves unit robust efficiency
`robustEfficiency X Y R' t σ = 1`. -/
@[nolint defsWithUnderscore]
def IsFeasibleForClassification {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) : Prop :=
  0 ≤ σ ∧ ∀ t : C, robustEfficiency X Y R' t σ = 1

/-- Definitional unfolding of `IsFeasibleForClassification`. -/
theorem isFeasibleForClassification_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    IsFeasibleForClassification X Y R' σ =
      (0 ≤ σ ∧ ∀ t : C, robustEfficiency X Y R' t σ = 1) := by rfl

@[simp, grind =] theorem isFeasibleForClassification_iff {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} :
    IsFeasibleForClassification X Y R' σ ↔
      0 ≤ σ ∧ ∀ t : C, robustEfficiency X Y R' t σ = 1 := by rfl

/-- Monotonicity of classification feasibility: if `σ'` is feasible-for-classification and
`σ' ≤ σ''`, then `σ''` is also feasible-for-classification. -/
theorem IsFeasibleForClassification.mono {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σ' σ'' : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ' : IsFeasibleForClassification X Y R' σ') (hle : σ' ≤ σ'') :
    IsFeasibleForClassification X Y R' σ'' := by
  rw [isFeasibleForClassification_iff] at hσ' ⊢
  exact ⟨hσ'.1.trans hle, fun t ↦ robustEfficiency_eq_one_of_le X Y R' t hσ'.1 hle (hσ'.2 t)⟩

/-- Explicit-argument form of monotonicity for `IsFeasibleForClassification`. -/
theorem isFeasibleForClassification_of_le {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    {σ' σ'' : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ' : IsFeasibleForClassification X Y R' σ') (hle : σ' ≤ σ'') :
    IsFeasibleForClassification X Y R' σ'' :=
  hσ'.mono hle

private lemma exists_isFeasibleForClassification_of_forall_exists
    {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    (hcap : ∀ t : C, ∃ σ₀ : EuclideanSpace ℝ (Fin M ⊕ Fin N), 0 ≤ σ₀ ∧
      ∀ σ : EuclideanSpace ℝ (Fin M ⊕ Fin N), σ₀ ≤ σ → robustEfficiency X Y R' t σ = 1) :
    ∃ σ : EuclideanSpace ℝ (Fin M ⊕ Fin N), IsFeasibleForClassification X Y R' σ := by
  rcases isEmpty_or_nonempty C with hEmpty | hNE
  · exact ⟨0, le_rfl, fun t ↦ hEmpty.elim t⟩
  · obtain ⟨t₀⟩ := hNE
    have : Nonempty C := ⟨t₀⟩
    choose σ₀ hσ₀_nonneg hσ₀_eff using hcap
    let σ : EuclideanSpace ℝ (Fin M ⊕ Fin N) :=
      WithLp.toLp 2 fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun t ↦ σ₀ t i)
    refine ⟨σ, fun i ↦ (hσ₀_nonneg t₀ i).trans
      (Finset.le_sup' (fun t ↦ σ₀ t i) (Finset.mem_univ t₀)), fun t ↦ ?_⟩
    exact hσ₀_eff t σ fun i ↦ Finset.le_sup' (fun s ↦ σ₀ s i) (Finset.mem_univ t)

/-- **Category capability under full column rank**: if `0 < N` and `(R' i).rank = Fintype.card C`
for every row `i : Fin M ⊕ Fin N`, then there exists an uncertainty scale vector `σ` that is
feasible-for-classification for `C`. -/
theorem exists_isFeasibleForClassification_of_rank_eq_card
    {M N : ℕ} {C : Type*} [Fintype C]
    (hN : 0 < N) (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (hrank : ∀ i, (R' i).rank = Fintype.card C) :
    ∃ σ : EuclideanSpace ℝ (Fin M ⊕ Fin N), IsFeasibleForClassification X Y R' σ :=
  exists_isFeasibleForClassification_of_forall_exists fun t ↦
    exists_forall_ge_robustEfficiency_eq_one_of_rank_eq_card hN X Y R' t hrank

/-- **Category capability for invertible square uncertainty blocks**: if `0 < N` and every
`R' i : Matrix C C ℝ` is invertible (`IsUnit (R' i)`), then a feasible-for-classification `σ`
exists. -/
theorem exists_isFeasibleForClassification_of_isUnit
    {M N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (hN : 0 < N) (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    (R' : ∀ _ : Fin M ⊕ Fin N, Matrix C C ℝ)
    (hunit : ∀ i, IsUnit (R' i)) :
    ∃ σ : EuclideanSpace ℝ (Fin M ⊕ Fin N), IsFeasibleForClassification X Y R' σ :=
  exists_isFeasibleForClassification_of_forall_exists fun t ↦
    exists_forall_ge_robustEfficiency_eq_one_of_isUnit hN X Y R' t hunit

/-- **Identity-uncertainty category capability**: when `0 < N` and `R' i = 1` on every row `i`,
there exists a feasible-for-classification uncertainty vector `σ`. -/
theorem exists_isFeasibleForClassification_identity
    {M N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (hN : 0 < N) (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) :
    ∃ σ : EuclideanSpace ℝ (Fin M ⊕ Fin N),
      IsFeasibleForClassification X Y (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C C ℝ)) σ :=
  exists_isFeasibleForClassification_of_isUnit hN X Y _ (fun _ ↦ isUnit_one)

/-- Proximity to equitable efficiency
$\mathcal{P}^s = \inf \{ \|\sigma\|_2 \mid
\text{IsFeasibleForClassification } X\; Y\; R'\; \sigma \}$
for the category `C`. -/
@[nolint defsWithUnderscore]
noncomputable def categoryProximity {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) : ℝ :=
  sInf ((fun σ ↦ ‖σ‖) '' {σ | IsFeasibleForClassification X Y R' σ})

/-- Definitional unfolding of `categoryProximity`. -/
theorem categoryProximity_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) :
    categoryProximity X Y R' =
      sInf ((fun σ ↦ ‖σ‖) '' {σ | IsFeasibleForClassification X Y R' σ}) := by rfl

/-- Category proximity is always nonnegative: `0 ≤ categoryProximity X Y R'`. -/
theorem categoryProximity_nonneg {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) :
    0 ≤ categoryProximity X Y R' :=
  sInf_norm_image_nonneg _

/-- Any classification-feasible vector `σ` upper-bounds `categoryProximity X Y R'` by `‖σ‖`. -/
theorem categoryProximity_le_norm {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ : IsFeasibleForClassification X Y R' σ) :
    categoryProximity X Y R' ≤ ‖σ‖ :=
  csInf_le (bddBelow_norm_image _) ⟨σ, hσ, rfl⟩

/-- Greatest-lower-bound property of `categoryProximity` when at least one classification-feasible
vector exists. -/
theorem le_categoryProximity_of_forall_le {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {b : ℝ}
    (hne : ∃ σ, IsFeasibleForClassification X Y R' σ)
    (hb : ∀ σ, IsFeasibleForClassification X Y R' σ → b ≤ ‖σ‖) :
    b ≤ categoryProximity X Y R' := by
  rcases hne with ⟨σ₀, hσ₀⟩
  exact le_csInf ⟨‖σ₀‖, σ₀, hσ₀, rfl⟩ (by rintro _ ⟨σ, hσ, rfl⟩; exact hb σ hσ)

/-- When a minimum-norm classification-feasible vector `σ` exists, `categoryProximity X Y R'`
equals `‖σ‖`. -/
theorem categoryProximity_eq_of_isLeast {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ : IsFeasibleForClassification X Y R' σ)
    (hmin : ∀ σ', IsFeasibleForClassification X Y R' σ' → ‖σ‖ ≤ ‖σ'‖) :
    categoryProximity X Y R' = ‖σ‖ :=
  le_antisymm (categoryProximity_le_norm hσ) (le_categoryProximity_of_forall_le ⟨σ, hσ⟩ hmin)

/-- `categoryProximity X Y R'` is attained as a least element if and only if a minimum-norm
classification-feasible vector exists. -/
theorem isLeast_categoryProximity_iff {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) :
    IsLeast ((fun σ ↦ ‖σ‖) '' {σ | IsFeasibleForClassification X Y R' σ})
        (categoryProximity X Y R') ↔
      ∃ σ, IsFeasibleForClassification X Y R' σ ∧
        ∀ σ', IsFeasibleForClassification X Y R' σ' → ‖σ‖ ≤ ‖σ'‖ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ, hmin⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ, hval⟩ := h.1
    dsimp only at hval
    refine ⟨σ, hσ, fun σ' hσ' ↦ ?_⟩
    rw [hval]
    exact h.2 ⟨σ', hσ', rfl⟩
  · have heq := categoryProximity_eq_of_isLeast hσ hmin
    refine ⟨⟨σ, hσ, heq.symm⟩, ?_⟩
    rintro _ ⟨σ', hσ', rfl⟩
    rw [heq]
    exact hmin σ' hσ'

/-- If every object `t : C` already has nominal efficiency `deaEfficiency X Y t = 1`, then `0` is
feasible-for-classification. -/
theorem isFeasibleForClassification_zero_of_forall_deaEfficiency_eq_one
    {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (h : ∀ t : C, deaEfficiency X Y t = 1) :
    IsFeasibleForClassification X Y R' 0 := by
  rw [isFeasibleForClassification_iff]
  refine ⟨le_rfl, fun t ↦ ?_⟩
  rw [robustEfficiency_zero, h t]

/-- If every object `t : C` has nominal efficiency `deaEfficiency X Y t = 1`, then
`categoryProximity X Y R' = 0`. -/
theorem categoryProximity_eq_zero_of_forall_deaEfficiency_eq_one
    {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (h : ∀ t : C, deaEfficiency X Y t = 1) :
    categoryProximity X Y R' = 0 := by
  refine le_antisymm ?_ (categoryProximity_nonneg X Y R')
  simpa using categoryProximity_le_norm
    (isFeasibleForClassification_zero_of_forall_deaEfficiency_eq_one R' h)

/-- In a singleton (or empty) category `[Subsingleton C]` with strictly positive inputs `0 < X n t`,
nominal VRS DEA efficiency equals `1`. -/
theorem deaEfficiency_eq_one_of_subsingleton {M N : ℕ} {C : Type*} [Fintype C] [Subsingleton C]
    (hN : 0 < N) {X : Matrix (Fin N) C ℝ} (Y : Matrix (Fin M) C ℝ) (t : C)
    (hX : ∀ n : Fin N, 0 < X n t) :
    deaEfficiency X Y t = 1 := by
  rw [deaEfficiency_eq_one_iff]
  intro η hη
  rw [mem_deaFeasibleSet_iff] at hη
  rcases hη with ⟨hA, hB, _⟩
  obtain ⟨hsum, _⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB
  have hsum_t : (∑ s : C, η (.inl s)) = η (.inl t) :=
    Finset.sum_eq_single t (fun s _ hst ↦ absurd (Subsingleton.elim s t) hst)
      (fun ht ↦ absurd (Finset.mem_univ t) ht)
  have hηt : η (.inl t) = 1 := hsum_t.symm.trans hsum
  let n₀ : Fin N := ⟨0, hN⟩
  have hinr : deaMatrix X Y t (.inr n₀) ⬝ᵥ η ≤ 0 := hA (.inr n₀)
  rw [deaMatrix_inr_dotProduct] at hinr
  have hXsum : (∑ s : C, X n₀ s * η (.inl s)) = X n₀ t := by
    rw [Finset.sum_eq_single t (fun s _ hst ↦ absurd (Subsingleton.elim s t) hst)
      (fun ht ↦ absurd (Finset.mem_univ t) ht), hηt, mul_one]
  rw [hXsum] at hinr
  have hprod : X n₀ t * (1 - η (.inr 1)) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right hprod (hX n₀)]

/-- Any subsingleton category with strictly positive inputs has `categoryProximity X Y R' = 0`. -/
theorem categoryProximity_eq_zero_of_subsingleton
    {M N : ℕ} {C : Type*} [Fintype C] [Subsingleton C]
    (hN : 0 < N) {X : Matrix (Fin N) C ℝ} (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ)
    (hX : ∀ t : C, ∀ n : Fin N, 0 < X n t) :
    categoryProximity X Y R' = 0 :=
  categoryProximity_eq_zero_of_forall_deaEfficiency_eq_one R' fun t ↦
    deaEfficiency_eq_one_of_subsingleton hN Y t (hX t)

/-! ### Single-object uDEA feasibility, minimum-norm profiles, and componentwise maximum -/

/-- Nonnegative uncertainty scale vector `σ` is feasible for the single-object robust efficiency
problem of `t : C` if `0 ≤ σ` and `robustEfficiency X Y R' t σ = 1`. -/
@[nolint defsWithUnderscore]
def IsSingleObjectFeasible {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) : Prop :=
  0 ≤ σ ∧ robustEfficiency X Y R' t σ = 1

/-- Definitional unfolding of `IsSingleObjectFeasible`. -/
theorem isSingleObjectFeasible_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    IsSingleObjectFeasible X Y R' t σ = (0 ≤ σ ∧ robustEfficiency X Y R' t σ = 1) := by rfl

@[simp, grind =] theorem isSingleObjectFeasible_iff {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {t : C}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} :
    IsSingleObjectFeasible X Y R' t σ ↔ 0 ≤ σ ∧ robustEfficiency X Y R' t σ = 1 := by rfl

/-- Monotonicity of single-object feasibility: if `IsSingleObjectFeasible X Y R' t σ'` and
`σ' ≤ σ''`, then `IsSingleObjectFeasible X Y R' t σ''`. -/
theorem IsSingleObjectFeasible.mono {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {t : C}
    {σ' σ'' : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ' : IsSingleObjectFeasible X Y R' t σ') (hle : σ' ≤ σ'') :
    IsSingleObjectFeasible X Y R' t σ'' :=
  ⟨hσ'.1.trans hle, robustEfficiency_eq_one_of_le X Y R' t hσ'.1 hle hσ'.2⟩

/-- Every classification-feasible vector is single-object feasible for each `t : C`. -/
theorem IsFeasibleForClassification.isSingleObjectFeasible {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ : IsFeasibleForClassification X Y R' σ) (t : C) :
    IsSingleObjectFeasible X Y R' t σ :=
  ⟨hσ.1, hσ.2 t⟩

/-- Single-object proximity
$\inf \{ \|\sigma\|_2 \mid \text{IsSingleObjectFeasible } X\; Y\; R'\; t\; \sigma \}$ measuring the
infimal Euclidean norm of uncertainty needed for object `t` to reach unit robust efficiency. -/
@[nolint defsWithUnderscore]
noncomputable def singleObjectProximity {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) : ℝ :=
  sInf ((fun σ ↦ ‖σ‖) '' {σ | IsSingleObjectFeasible X Y R' t σ})

/-- Definitional unfolding of `singleObjectProximity`. -/
theorem singleObjectProximity_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) :
    singleObjectProximity X Y R' t =
      sInf ((fun σ ↦ ‖σ‖) '' {σ | IsSingleObjectFeasible X Y R' t σ}) := by rfl

/-- Single-object proximity is nonnegative: `0 ≤ singleObjectProximity X Y R' t`. -/
theorem singleObjectProximity_nonneg {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) :
    0 ≤ singleObjectProximity X Y R' t :=
  sInf_norm_image_nonneg _

/-- Any single-object feasible vector `σ` upper-bounds `singleObjectProximity X Y R' t` by `‖σ‖`. -/
theorem singleObjectProximity_le_norm {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {t : C}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ : IsSingleObjectFeasible X Y R' t σ) :
    singleObjectProximity X Y R' t ≤ ‖σ‖ :=
  csInf_le (bddBelow_norm_image _) ⟨σ, hσ, rfl⟩

/-- Greatest-lower-bound property of `singleObjectProximity` when at least one single-object
feasible vector exists. -/
theorem le_singleObjectProximity_of_forall_le {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {t : C} {b : ℝ}
    (hne : ∃ σ, IsSingleObjectFeasible X Y R' t σ)
    (hb : ∀ σ, IsSingleObjectFeasible X Y R' t σ → b ≤ ‖σ‖) :
    b ≤ singleObjectProximity X Y R' t := by
  rcases hne with ⟨σ₀, hσ₀⟩
  exact le_csInf ⟨‖σ₀‖, σ₀, hσ₀, rfl⟩ (by rintro _ ⟨σ, hσ, rfl⟩; exact hb σ hσ)

/-- Whenever a classification-feasible vector exists, every single-object proximity is bounded
above by `categoryProximity X Y R'`. -/
theorem singleObjectProximity_le_categoryProximity {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} (t : C)
    (hne : ∃ σ, IsFeasibleForClassification X Y R' σ) :
    singleObjectProximity X Y R' t ≤ categoryProximity X Y R' :=
  le_categoryProximity_of_forall_le hne fun _ hσ ↦
    singleObjectProximity_le_norm (hσ.isSingleObjectFeasible t)

/-- Set $\arg\min \{ \|\sigma\|_2 \mid \mathcal{E}^t(\sigma) = 1,\, \sigma \ge 0 \}$ of
minimum-norm nonnegative uncertainty vectors achieving unit robust efficiency for object `t`. -/
@[nolint defsWithUnderscore]
def singleObjectArgmin {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) :
    Set (EuclideanSpace ℝ (Fin M ⊕ Fin N)) :=
  {σ | IsSingleObjectFeasible X Y R' t σ ∧
    ∀ σ', IsSingleObjectFeasible X Y R' t σ' → ‖σ‖ ≤ ‖σ'‖}

/-- Definitional unfolding of `singleObjectArgmin`. -/
theorem singleObjectArgmin_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) :
    singleObjectArgmin X Y R' t =
      {σ | IsSingleObjectFeasible X Y R' t σ ∧
        ∀ σ', IsSingleObjectFeasible X Y R' t σ' → ‖σ‖ ≤ ‖σ'‖} := by rfl

@[simp, grind =] theorem mem_singleObjectArgmin_iff {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {t : C}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} :
    σ ∈ singleObjectArgmin X Y R' t ↔
      IsSingleObjectFeasible X Y R' t σ ∧
        ∀ σ', IsSingleObjectFeasible X Y R' t σ' → ‖σ‖ ≤ ‖σ'‖ := by rfl

/-- Every minimizer `σ ∈ singleObjectArgmin X Y R' t` has norm equal to
`singleObjectProximity X Y R' t`. -/
theorem norm_eq_singleObjectProximity_of_mem_singleObjectArgmin
    {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {t : C}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ : σ ∈ singleObjectArgmin X Y R' t) :
    ‖σ‖ = singleObjectProximity X Y R' t :=
  le_antisymm (le_singleObjectProximity_of_forall_le ⟨σ, hσ.1⟩ hσ.2)
    (singleObjectProximity_le_norm hσ.1)

/-- If object `t` is nominally efficient (`deaEfficiency X Y t = 1`), then `0` is the unique
minimum-norm single-object capable vector: `singleObjectArgmin X Y R' t = {0}`. -/
theorem singleObjectArgmin_eq_singleton_zero_of_deaEfficiency_eq_one
    {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) {t : C}
    (ht : deaEfficiency X Y t = 1) :
    singleObjectArgmin X Y R' t = {0} := by
  have h0_feas : IsSingleObjectFeasible X Y R' t 0 := by
    rw [isSingleObjectFeasible_iff, robustEfficiency_zero]
    exact ⟨le_rfl, ht⟩
  ext σ
  rw [mem_singleObjectArgmin_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, ?_⟩
  · have hle : ‖σ‖ ≤ 0 := by simpa using hmin 0 h0_feas
    exact norm_le_zero_iff.mp hle
  · rintro rfl
    exact ⟨h0_feas, fun σ' _ ↦ by simp⟩

/-- If `deaEfficiency X Y t = 1`, then `0 ∈ singleObjectArgmin X Y R' t`. -/
theorem zero_mem_singleObjectArgmin_of_deaEfficiency_eq_one
    {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) {t : C}
    (ht : deaEfficiency X Y t = 1) :
    0 ∈ singleObjectArgmin X Y R' t := by
  rw [singleObjectArgmin_eq_singleton_zero_of_deaEfficiency_eq_one R' ht, Set.mem_singleton_iff]

/-- Cartesian product $\prod_{t \in C} \arg\min \{ \|\sigma\|_2 \mid \mathcal{E}^t(\sigma) = 1,\,
\sigma \ge 0 \}$ of single-object minimum-norm capable uncertainty profiles across all objects in
`C`. -/
@[nolint defsWithUnderscore]
def singleObjectArgminProd {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) :
    Set (C → EuclideanSpace ℝ (Fin M ⊕ Fin N)) :=
  {σs | ∀ t : C, σs t ∈ singleObjectArgmin X Y R' t}

/-- Definitional unfolding of `singleObjectArgminProd`. -/
theorem singleObjectArgminProd_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) :
    singleObjectArgminProd X Y R' =
      {σs | ∀ t : C, σs t ∈ singleObjectArgmin X Y R' t} := by rfl

@[simp, grind =] theorem mem_singleObjectArgminProd_iff {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σs : C → EuclideanSpace ℝ (Fin M ⊕ Fin N)} :
    σs ∈ singleObjectArgminProd X Y R' ↔ ∀ t : C, σs t ∈ singleObjectArgmin X Y R' t := by rfl

/-- Componentwise maximum $\hat{\sigma}({\bf\Sigma})$ with coordinates
$\hat{\sigma}_i({\bf\Sigma}) = \max_{t \in C} \sigma^t_i$ of a family of vectors
`σs : C → EuclideanSpace ℝ ι` over a nonempty finite index type `C`. -/
@[nolint defsWithUnderscore]
noncomputable def sigmaHat {ι C : Type*} [Fintype C] [Nonempty C]
    (σs : C → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun t ↦ σs t i)

/-- Definitional unfolding of `sigmaHat`. -/
theorem sigmaHat_def {ι C : Type*} [Fintype C] [Nonempty C]
    (σs : C → EuclideanSpace ℝ ι) :
    sigmaHat σs = WithLp.toLp 2 fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun t ↦ σs t i) :=
  by rfl

@[simp, grind =] theorem sigmaHat_apply {ι C : Type*} [Fintype C] [Nonempty C]
    (σs : C → EuclideanSpace ℝ ι) (i : ι) :
    sigmaHat σs i = Finset.univ.sup' Finset.univ_nonempty (fun t ↦ σs t i) := by rfl

/-- Every member vector `σs t` is bounded above coordinatewise by `sigmaHat σs`. -/
theorem le_sigmaHat {ι C : Type*} [Fintype C] [Nonempty C]
    (σs : C → EuclideanSpace ℝ ι) (t : C) :
    σs t ≤ sigmaHat σs := fun i ↦
  Finset.le_sup' (fun s ↦ σs s i) (Finset.mem_univ t)

/-- Coordinatewise least-upper-bound universal property of `sigmaHat`: `sigmaHat σs ≤ τ` if and
only if `σs t ≤ τ` for every `t : C`. -/
@[simp, grind =] theorem sigmaHat_le_iff {ι C : Type*} [Fintype C] [Nonempty C]
    {σs : C → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι} :
    sigmaHat σs ≤ τ ↔ ∀ t : C, σs t ≤ τ := by
  refine ⟨fun h t ↦ (le_sigmaHat σs t).trans h, fun h i ↦ ?_⟩
  change sigmaHat σs i ≤ τ i
  rw [sigmaHat_apply, Finset.sup'_le_iff]
  exact fun t _ ↦ h t i

/-- If every `σs t` is nonnegative, then `sigmaHat σs` is nonnegative. -/
theorem sigmaHat_nonneg {ι C : Type*} [Fintype C] [Nonempty C]
    {σs : C → EuclideanSpace ℝ ι} (h : ∀ t : C, 0 ≤ σs t) :
    0 ≤ sigmaHat σs := by
  obtain ⟨t₀⟩ := ‹Nonempty C›
  exact (h t₀).trans (le_sigmaHat σs t₀)

/-- For any profile `σs ∈ singleObjectArgminProd X Y R'` over a nonempty category `C`, the
componentwise maximum `sigmaHat σs` is feasible-for-classification. -/
theorem isFeasibleForClassification_sigmaHat {M N : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σs : C → EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσs : σs ∈ singleObjectArgminProd X Y R') :
    IsFeasibleForClassification X Y R' (sigmaHat σs) := by
  rw [isFeasibleForClassification_iff]
  refine ⟨sigmaHat_nonneg fun t ↦ (hσs t).1.1, fun t ↦ ?_⟩
  exact ((hσs t).1.mono (le_sigmaHat σs t)).2

/-! ### Proximity bounds and single-object reduction -/

/-- Every coordinate of `sigmaHat σs` for `σs ∈ singleObjectArgminProd X Y R'` is bounded above by
`categoryProximity X Y R'`. -/
theorem sigmaHat_apply_le_categoryProximity {M N : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σs : C → EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσs : σs ∈ singleObjectArgminProd X Y R') (i : Fin M ⊕ Fin N) :
    sigmaHat σs i ≤ categoryProximity X Y R' := by
  rw [sigmaHat_apply, Finset.sup'_le_iff]
  intro t _
  have hfeas : ∃ σ, IsFeasibleForClassification X Y R' σ :=
    ⟨sigmaHat σs, isFeasibleForClassification_sigmaHat hσs⟩
  calc σs t i ≤ ‖σs t‖ := coord_le_euclidean_norm (σs t) i
    _ = singleObjectProximity X Y R' t :=
        norm_eq_singleObjectProximity_of_mem_singleObjectArgmin (hσs t)
    _ ≤ categoryProximity X Y R' := singleObjectProximity_le_categoryProximity t hfeas

/-- Norm bound `‖sigmaHat σs‖ ≤ √(M + N) * categoryProximity X Y R'` for any
`σs ∈ singleObjectArgminProd X Y R'`. -/
theorem norm_sigmaHat_le_sqrt_mul_categoryProximity
    {M N : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σs : C → EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσs : σs ∈ singleObjectArgminProd X Y R') :
    ‖sigmaHat σs‖ ≤ Real.sqrt ((M + N : ℕ) : ℝ) * categoryProximity X Y R' := by
  have hrhs_nonneg : 0 ≤ Real.sqrt ((M + N : ℕ) : ℝ) * categoryProximity X Y R' :=
    mul_nonneg (Real.sqrt_nonneg _) (categoryProximity_nonneg X Y R')
  have hnonneg : 0 ≤ sigmaHat σs := sigmaHat_nonneg fun t ↦ (hσs t).1.1
  rw [← Real.sqrt_sq (norm_nonneg (sigmaHat σs)), ← Real.sqrt_sq hrhs_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (M + N))]
  calc ∑ i : Fin M ⊕ Fin N, (sigmaHat σs i) ^ 2
      ≤ ∑ _i : Fin M ⊕ Fin N, (categoryProximity X Y R') ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (hnonneg i) (sigmaHat_apply_le_categoryProximity hσs i) 2
    _ = (Fintype.card (Fin M ⊕ Fin N) : ℝ) * (categoryProximity X Y R') ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((M + N : ℕ) : ℝ) * (categoryProximity X Y R') ^ 2 := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- **Two-sided proximity bounds via $\hat{\sigma}({\bf\Sigma})$**: for any nonempty category `C`,
positive characteristic dimension `0 < M + N`, and profile
`σs ∈ singleObjectArgminProd X Y R'`, the category proximity satisfies
`(1 / √(M + N)) * ‖sigmaHat σs‖ ≤ categoryProximity X Y R' ≤ ‖sigmaHat σs‖`. -/
theorem categoryProximity_bounds_of_mem_singleObjectArgminProd
    {M N : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σs : C → EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hMN : 0 < M + N) (hσs : σs ∈ singleObjectArgminProd X Y R') :
    (1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖sigmaHat σs‖ ≤ categoryProximity X Y R' ∧
      categoryProximity X Y R' ≤ ‖sigmaHat σs‖ := by
  refine ⟨?_, categoryProximity_le_norm (isFeasibleForClassification_sigmaHat hσs)⟩
  have hsqrt_pos : 0 < Real.sqrt ((M + N : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hMN)
  calc (1 / Real.sqrt ((M + N : ℕ) : ℝ)) * ‖sigmaHat σs‖
      ≤ (1 / Real.sqrt ((M + N : ℕ) : ℝ)) *
          (Real.sqrt ((M + N : ℕ) : ℝ) * categoryProximity X Y R') :=
        mul_le_mul_of_nonneg_left (norm_sigmaHat_le_sqrt_mul_categoryProximity hσs)
          (div_nonneg zero_le_one hsqrt_pos.le)
    _ = categoryProximity X Y R' := by
        rw [← mul_assoc, one_div_mul_cancel hsqrt_pos.ne', one_mul]

/-- **Single-input single-output proximity bounds**: when `M = 1` and `N = 1`, for any
`σs ∈ singleObjectArgminProd X Y R'`, `categoryProximity X Y R'` lies between
`(1 / √2) * ‖sigmaHat σs‖` and `‖sigmaHat σs‖`. -/
theorem categoryProximity_bounds_single_input_output
    {C : Type*} [Fintype C] [Nonempty C]
    {X : Matrix (Fin 1) C ℝ} {Y : Matrix (Fin 1) C ℝ}
    {ρ : Fin 1 ⊕ Fin 1 → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin 1 ⊕ Fin 1, Matrix (ρ i) C ℝ}
    {σs : C → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hσs : σs ∈ singleObjectArgminProd X Y R') :
    (1 / Real.sqrt 2) * ‖sigmaHat σs‖ ≤ categoryProximity X Y R' ∧
      categoryProximity X Y R' ≤ ‖sigmaHat σs‖ := by
  have hb := categoryProximity_bounds_of_mem_singleObjectArgminProd (by omega) hσs
  have htwo : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  rwa [htwo] at hb

/-- The set of norms `{ ‖sigmaHat σs‖ | σs ∈ singleObjectArgminProd X Y R' }` is bounded above by
`√(M + N) * categoryProximity X Y R'`. -/
theorem bddAbove_norm_sigmaHat_image {M N : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) :
    BddAbove ((fun σs ↦ ‖sigmaHat σs‖) '' singleObjectArgminProd X Y R') :=
  ⟨Real.sqrt ((M + N : ℕ) : ℝ) * categoryProximity X Y R', by
    rintro _ ⟨σs, hσs, rfl⟩
    exact norm_sigmaHat_le_sqrt_mul_categoryProximity hσs⟩

/-- The set of norms `{ ‖sigmaHat σs‖ | σs ∈ singleObjectArgminProd X Y R' }` is bounded below. -/
theorem bddBelow_norm_sigmaHat_image {M N : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) :
    BddBelow ((fun σs ↦ ‖sigmaHat σs‖) '' singleObjectArgminProd X Y R') :=
  ⟨0, by rintro _ ⟨σs, _, rfl⟩; exact norm_nonneg (sigmaHat σs)⟩

/-- **Supremum-infimum proximity bounds**: when `0 < M + N` and `singleObjectArgminProd X Y R'` is
nonempty, `categoryProximity X Y R'` is sandwiched between `(1 / √(M + N)) * sSup` and `sInf` of
`‖sigmaHat σs‖` over `σs ∈ singleObjectArgminProd X Y R'`. -/
theorem categoryProximity_sup_inf_bounds {M N : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    (hMN : 0 < M + N) (hNE : (singleObjectArgminProd X Y R').Nonempty) :
    (1 / Real.sqrt ((M + N : ℕ) : ℝ)) *
        sSup ((fun σs ↦ ‖sigmaHat σs‖) '' singleObjectArgminProd X Y R') ≤
          categoryProximity X Y R' ∧
      categoryProximity X Y R' ≤
        sInf ((fun σs ↦ ‖sigmaHat σs‖) '' singleObjectArgminProd X Y R') := by
  have himg : ((fun σs ↦ ‖sigmaHat σs‖) '' singleObjectArgminProd X Y R').Nonempty :=
    hNE.image _
  refine ⟨?_, le_csInf himg ?_⟩
  · have hsqrt_pos : 0 < Real.sqrt ((M + N : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr hMN)
    have hsup_le : sSup ((fun σs ↦ ‖sigmaHat σs‖) '' singleObjectArgminProd X Y R') ≤
        Real.sqrt ((M + N : ℕ) : ℝ) * categoryProximity X Y R' := by
      refine csSup_le himg ?_
      rintro _ ⟨σs, hσs, rfl⟩
      exact norm_sigmaHat_le_sqrt_mul_categoryProximity hσs
    calc (1 / Real.sqrt ((M + N : ℕ) : ℝ)) *
          sSup ((fun σs ↦ ‖sigmaHat σs‖) '' singleObjectArgminProd X Y R')
        ≤ (1 / Real.sqrt ((M + N : ℕ) : ℝ)) *
            (Real.sqrt ((M + N : ℕ) : ℝ) * categoryProximity X Y R') :=
          mul_le_mul_of_nonneg_left hsup_le (div_nonneg zero_le_one hsqrt_pos.le)
      _ = categoryProximity X Y R' := by
          rw [← mul_assoc, one_div_mul_cancel hsqrt_pos.ne', one_mul]
  · rintro _ ⟨σs, hσs, rfl⟩
    exact categoryProximity_le_norm (isFeasibleForClassification_sigmaHat hσs)

/-- **Single-object reduction of category proximity**: if `σs ∈ singleObjectArgminProd X Y R'` and
`sigmaHat σs ∈ singleObjectArgmin X Y R' t` for some object `t : C`, then
`categoryProximity X Y R' = ‖sigmaHat σs‖`. -/
theorem categoryProximity_eq_norm_sigmaHat {M N : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ}
    {σs : C → EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσs : σs ∈ singleObjectArgminProd X Y R')
    (ht : ∃ t : C, sigmaHat σs ∈ singleObjectArgmin X Y R' t) :
    categoryProximity X Y R' = ‖sigmaHat σs‖ := by
  have hfeas : IsFeasibleForClassification X Y R' (sigmaHat σs) :=
    isFeasibleForClassification_sigmaHat hσs
  refine le_antisymm (categoryProximity_le_norm hfeas) ?_
  rcases ht with ⟨t, ht_mem⟩
  calc ‖sigmaHat σs‖ = singleObjectProximity X Y R' t :=
        norm_eq_singleObjectProximity_of_mem_singleObjectArgmin ht_mem
    _ ≤ categoryProximity X Y R' :=
        singleObjectProximity_le_categoryProximity t ⟨sigmaHat σs, hfeas⟩

/-! ### Reusable single-input single-output dominance and boundary helpers -/

/-- Under identity concomitant uncertainty on a single-input single-output category (`M = 1`,
`N = 1`), if object `s` has `(X 0 s, Y 0 s) = (1, 2)` and a distinct object `t` (`s ≠ t`) has
`(X 0 t, Y 0 t) = (2, 1)`, then every single-object feasible `σ` for `t` satisfies
`1 / √2 ≤ ‖σ‖`. -/
private lemma one_div_sqrt_two_le_norm_of_dominated_pair {C : Type*} [Fintype C] [DecidableEq C]
    {X : Matrix (Fin 1) C ℝ} {Y : Matrix (Fin 1) C ℝ} {s t : C} (hst : s ≠ t)
    (hXs : X 0 s = 1) (hXt : X 0 t = 2) (hYs : Y 0 s = 2) (hYt : Y 0 t = 1)
    {σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hσ : IsSingleObjectFeasible X Y (fun _ ↦ (1 : Matrix C C ℝ)) t σ) :
    1 / Real.sqrt 2 ≤ ‖σ‖ := by
  by_contra hlt
  push Not at hlt
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hσ_inl : σ (.inl 0) * Real.sqrt 2 < 1 := by
    calc σ (.inl 0) * Real.sqrt 2 ≤ ‖σ‖ * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right (coord_le_euclidean_norm σ (.inl 0)) hsqrt2_pos.le
      _ < (1 / Real.sqrt 2) * Real.sqrt 2 := mul_lt_mul_of_pos_right hlt hsqrt2_pos
      _ = 1 := one_div_mul_cancel hsqrt2_pos.ne'
  have hσ_inr : σ (.inr 0) * Real.sqrt 2 < 1 := by
    calc σ (.inr 0) * Real.sqrt 2 ≤ ‖σ‖ * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right (coord_le_euclidean_norm σ (.inr 0)) hsqrt2_pos.le
      _ < (1 / Real.sqrt 2) * Real.sqrt 2 := mul_lt_mul_of_pos_right hlt hsqrt2_pos
      _ = 1 := one_div_mul_cancel hsqrt2_pos.ne'
  let δ : ℝ := min (1 / 2) ((1 - σ (.inr 0) * Real.sqrt 2) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_gap : 2 * δ ≤ 1 - σ (.inr 0) * Real.sqrt 2 := by
    have hle : δ ≤ (1 - σ (.inr 0) * Real.sqrt 2) / 2 := min_le_right _ _
    linarith
  let η : C ⊕ Fin 2 → ℝ := fun
    | .inl c => if c = s then 1 else 0
    | .inr k => if k = 0 then 1 else 1 - δ
  have hsum_inl : ∀ f : C → ℝ, (∑ c : C, f c * η (.inl c)) = f s := fun f ↦ by
    simp [η]
  have hη_socp : η ∈ socpFeasibleSet X Y (fun _ ↦ (1 : Matrix C C ℝ)) t σ := by
    rw [mem_socpFeasibleSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (m | n)
      · fin_cases m
        have hA : deaMatrix X Y t (.inl 0) ⬝ᵥ η = -1 := by
          rw [deaMatrix_inl_dotProduct, hsum_inl, hYs, hYt]
          simp [η]
          norm_num
        let w : EuclideanSpace ℝ C :=
          WithLp.toLp 2 (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) t
            (.inl 0) *ᵥ η)
        have hw_coord : ∀ r : C,
            w r = (if r = s then (1 : ℝ) else 0) - (if r = t then 1 else 0) := by
          intro r
          change (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) t
            (.inl 0) *ᵥ η) r = _
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, η,
            Matrix.one_apply, sub_eq_add_neg]
        have hw_sq : ‖w‖ ^ 2 = 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have hpt : ∀ r : C, (w r) ^ 2 =
              (if r = s then (1 : ℝ) else 0) + (if r = t then 1 else 0) := by
            intro r
            rw [hw_coord r]
            by_cases hrs : r = s
            · subst hrs
              simp [hst]
            · by_cases hrt : r = t <;> simp [hrs, hrt, hst.symm]
          simp [hpt, Finset.sum_add_distrib]
          norm_num
        have hw_norm : ‖w‖ = Real.sqrt 2 := by
          rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
        change deaMatrix X Y t (.inl 0) ⬝ᵥ η + σ (.inl 0) * ‖w‖ ≤ 0
        rw [hA, hw_norm]
        linarith
      · fin_cases n
        have hA : deaMatrix X Y t (.inr 0) ⬝ᵥ η = 2 * δ - 1 := by
          rw [deaMatrix_inr_dotProduct, hsum_inl, hXs, hXt]
          have hinr1 : η (.inr 1) = 1 - δ := rfl
          rw [hinr1]
          ring
        let w : EuclideanSpace ℝ C :=
          WithLp.toLp 2 (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) t
            (.inr 0) *ᵥ η)
        have hw_coord : ∀ r : C,
            w r = (if r = s then (1 : ℝ) else 0) - (if r = t then 1 else 0) * (1 - δ) := by
          intro r
          change (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) t
            (.inr 0) *ᵥ η) r = _
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, η,
            Matrix.one_apply, sub_eq_add_neg]
        have hw_sq : ‖w‖ ^ 2 = 1 + (1 - δ) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have hpt : ∀ r : C, (w r) ^ 2 =
              (if r = s then (1 : ℝ) else 0) + (if r = t then (1 - δ) ^ 2 else 0) := by
            intro r
            rw [hw_coord r]
            split_ifs with hrs hrt
            · exact absurd (hrs.symm.trans hrt) hst
            · ring
            · ring
            · ring
          simp [hpt, Finset.sum_add_distrib]
        have hw_le : ‖w‖ ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_sq (norm_nonneg w)]
          refine Real.sqrt_le_sqrt ?_
          rw [hw_sq]
          nlinarith
        change deaMatrix X Y t (.inr 0) ⬝ᵥ η + σ (.inr 0) * ‖w‖ ≤ 0
        rw [hA]
        have hmul : σ (.inr 0) * ‖w‖ ≤ σ (.inr 0) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_left hw_le (hσ.1 (.inr 0))
        linarith
    · rw [deaB_mulVec_eq_deaRhs_iff]
      exact ⟨by simp [η], rfl⟩
    · rintro (c | k)
      · dsimp [η]; split_ifs <;> norm_num
      · fin_cases k
        · exact zero_le_one
        · change 0 ≤ 1 - δ; linarith
  have h1_le := (robustEfficiency_eq_one_iff_socp X Y _ t hσ.1).mp hσ.2 η hη_socp
  change 1 ≤ 1 - δ at h1_le
  linarith

/-- On a single-input single-output category with identity concomitant uncertainty, if `0 < X 0 t`
and object `t` achieves the maximum output (`∀ c, Y 0 c ≤ Y 0 t`), then every positive output-row
perturbation `(ε, 0)` (`0 < ε`) is single-object feasible for `t`. -/
private lemma isSingleObjectFeasible_output_eps_of_max_output {C : Type*} [Fintype C]
    [DecidableEq C] {X : Matrix (Fin 1) C ℝ} {Y : Matrix (Fin 1) C ℝ} {t : C}
    (hXt : 0 < X 0 t) (hYt : ∀ c : C, Y 0 c ≤ Y 0 t) {ε : ℝ} (hε : 0 < ε) :
    IsSingleObjectFeasible X Y (fun _ ↦ (1 : Matrix C C ℝ)) t
      (WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ ε) (fun _ : Fin 1 ↦ (0 : ℝ)))) := by
  let σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ ε) (fun _ : Fin 1 ↦ (0 : ℝ)))
  have hσ_nonneg : 0 ≤ σ := by
    rintro (m | n)
    · fin_cases m; exact hε.le
    · fin_cases n; exact le_rfl
  rw [isSingleObjectFeasible_iff]
  refine ⟨hσ_nonneg, (robustEfficiency_eq_one_iff_socp X Y _ t hσ_nonneg).mpr ?_⟩
  intro η hη
  rw [mem_socpFeasibleSet_iff] at hη
  rcases hη with ⟨hsocp, hB, hη0⟩
  obtain ⟨hsum, hinr0⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB
  have hA_out_nonneg : 0 ≤ deaMatrix X Y t (.inl 0) ⬝ᵥ η := by
    rw [deaMatrix_inl_dotProduct, hinr0, mul_one, ← mul_one (Y 0 t), ← hsum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun c _ ↦ ?_
    have hdiff : -Y 0 c * η (.inl c) + Y 0 t * η (.inl c) = (Y 0 t - Y 0 c) * η (.inl c) := by ring
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr (hYt c)) (hη0 (.inl c))
  let w : EuclideanSpace ℝ C :=
    WithLp.toLp 2 (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) t
      (.inl 0) *ᵥ η)
  have hout : deaMatrix X Y t (.inl 0) ⬝ᵥ η + ε * ‖w‖ ≤ 0 := hsocp (.inl 0)
  have hw_zero : w = 0 := by
    have hεw_nonpos : ε * ‖w‖ ≤ 0 := by linarith
    have hnorm_nonpos : ‖w‖ ≤ 0 := nonpos_of_mul_nonpos_right hεw_nonpos hε
    exact norm_le_zero_iff.mp hnorm_nonpos
  have hη_zero_of_ne : ∀ c : C, c ≠ t → η (.inl c) = 0 := by
    intro c hct
    have hwc : w c = 0 := by simp [hw_zero]
    change (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) t
      (.inl 0) *ᵥ η) c = 0 at hwc
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply,
      hct] using hwc
  have hη_t : η (.inl t) = 1 := by
    rw [← hsum]
    exact (Finset.sum_eq_single t (fun c _ hct ↦ hη_zero_of_ne c hct)
      (fun ht ↦ absurd (Finset.mem_univ t) ht)).symm
  have hin : deaMatrix X Y t (.inr 0) ⬝ᵥ η ≤ 0 := by
    have h := hsocp (.inr 0)
    simpa [σ] using h
  rw [deaMatrix_inr_dotProduct] at hin
  have hXsum : (∑ c : C, X 0 c * η (.inl c)) = X 0 t := by
    rw [Finset.sum_eq_single t (fun c _ hct ↦ by rw [hη_zero_of_ne c hct, mul_zero])
      (fun ht ↦ absurd (Finset.mem_univ t) ht), hη_t, mul_one]
  rw [hXsum] at hin
  have hprod : X 0 t * (1 - η (.inr 1)) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right hprod hXt]

/-- If object `s` uses half the input of object `t` (`X 0 s = 1`, `X 0 t = 2`) while producing at
least as much output (`Y 0 t ≤ Y 0 s`), then `deaEfficiency X Y t ≤ 1 / 2`. -/
private lemma deaEfficiency_le_half_of_input_dominated {C : Type*} [Fintype C]
    {X : Matrix (Fin 1) C ℝ} {Y : Matrix (Fin 1) C ℝ} {s t : C}
    (hXs : X 0 s = 1) (hXt : X 0 t = 2) (hY : Y 0 t ≤ Y 0 s) :
    deaEfficiency X Y t ≤ 1 / 2 := by
  classical
  let η : C ⊕ Fin 2 → ℝ := fun
    | .inl c => if c = s then 1 else 0
    | .inr k => if k = 0 then 1 else 1 / 2
  have hη : η ∈ deaFeasibleSet X Y t := by
    rw [mem_deaFeasibleSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (m | n)
      · fin_cases m
        change deaMatrix X Y t (.inl 0) ⬝ᵥ η ≤ 0
        rw [deaMatrix_inl_dotProduct]
        have hsum : (∑ c : C, -Y 0 c * η (.inl c)) = -Y 0 s := by simp [η]
        have hinr0 : η (.inr 0) = 1 := rfl
        rw [hsum, hinr0, mul_one]
        linarith
      · fin_cases n
        change deaMatrix X Y t (.inr 0) ⬝ᵥ η ≤ 0
        rw [deaMatrix_inr_dotProduct]
        have hsum : (∑ c : C, X 0 c * η (.inl c)) = X 0 s := by simp [η]
        have hinr1 : η (.inr 1) = 1 / 2 := rfl
        rw [hsum, hinr1, hXs, hXt]
        norm_num
    · rw [deaB_mulVec_eq_deaRhs_iff]
      exact ⟨by simp [η], rfl⟩
    · rintro (c | k)
      · dsimp [η]; split_ifs <;> norm_num
      · fin_cases k <;> norm_num [η]
  simpa [deaCost_dotProduct, η] using (isLeast_deaEfficiency X Y t).2 ⟨η, hη, rfl⟩

/-- Whenever `singleObjectProximity X Y R' t = 0` while `deaEfficiency X Y t < 1`, no minimum-norm
single-object capable vector exists: `singleObjectArgmin X Y R' t = ∅`. -/
theorem singleObjectArgmin_eq_empty_of_proximity_eq_zero_of_deaEfficiency_lt_one
    {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {t : C}
    (hprox : singleObjectProximity X Y R' t = 0)
    (hlt : deaEfficiency X Y t < 1) :
    singleObjectArgmin X Y R' t = ∅ := by
  ext σ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hσ
  have hnorm0 : ‖σ‖ = 0 :=
    (norm_eq_singleObjectProximity_of_mem_singleObjectArgmin hσ).trans hprox
  have hσ0 : σ = 0 := norm_eq_zero.mp hnorm0
  have heff1 : robustEfficiency X Y R' t 0 = 1 := hσ0 ▸ hσ.1.2
  rw [robustEfficiency_zero] at heff1
  linarith

/-! ### Concrete intended-domain two-object witness (`categoryProximity = 1 / √2`) -/

/-- Input matrix $X = \begin{bmatrix} 1 & 2 \end{bmatrix}$ for the strictly dominated two-object
category (`C = Fin 2`, `M = 1`, `N = 1`). -/
@[nolint defsWithUnderscore]
def dominatedTwoObjX : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]

/-- Output matrix $Y = \begin{bmatrix} 2 & 1 \end{bmatrix}$ for the strictly dominated two-object
category (`C = Fin 2`, `M = 1`, `N = 1`). -/
@[nolint defsWithUnderscore]
def dominatedTwoObjY : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 1]]

/-- Optimal uncertainty vector $\sigma^{1,*} = (0, 1 / \sqrt{2})$ achieving unit robust efficiency
with minimum Euclidean norm for the dominated object `1 : Fin 2`. -/
@[nolint defsWithUnderscore]
noncomputable def dominatedTwoObjSigmaStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ 1 / Real.sqrt 2))

/-- Canonical minimum-norm profile ${\bf\Sigma} = (0, \sigma^{1,*})$ for the dominated two-object
category. -/
@[nolint defsWithUnderscore]
noncomputable def dominatedTwoObjProfile : Fin 2 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)
  | 0 => 0
  | 1 => dominatedTwoObjSigmaStar

/-- Every entry of `dominatedTwoObjX` and `dominatedTwoObjY` is strictly positive. -/
theorem dominatedTwoObj_entries_pos (c : Fin 2) :
    0 < dominatedTwoObjX 0 c ∧ 0 < dominatedTwoObjY 0 c := by
  fin_cases c <;> norm_num [dominatedTwoObjX, dominatedTwoObjY]

/-- Object `0` in the dominated two-object category has nominal efficiency `1`. -/
theorem deaEfficiency_dominatedTwoObj_zero :
    deaEfficiency dominatedTwoObjX dominatedTwoObjY 0 = 1 := by
  rw [deaEfficiency_eq_one_iff]
  intro η hη
  rw [mem_deaFeasibleSet_iff] at hη
  rcases hη with ⟨hA, hB, hη0⟩
  obtain ⟨hsum, _⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB
  rw [Fin.sum_univ_two] at hsum
  have hin : deaMatrix dominatedTwoObjX dominatedTwoObjY 0 (.inr 0) ⬝ᵥ η ≤ 0 := hA (.inr 0)
  rw [deaMatrix_inr_dotProduct, Fin.sum_univ_two] at hin
  simp only [dominatedTwoObjX, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hin
  have h01 : 0 ≤ η (.inl 1) := hη0 (.inl 1)
  linarith

/-- For object `0` in the dominated two-object category, the single-object minimum-norm capable set
is `{0}`. -/
theorem singleObjectArgmin_dominatedTwoObj_zero :
    singleObjectArgmin dominatedTwoObjX dominatedTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 = {0} :=
  singleObjectArgmin_eq_singleton_zero_of_deaEfficiency_eq_one _ deaEfficiency_dominatedTwoObj_zero

/-- The Euclidean norm of `dominatedTwoObjSigmaStar` equals `1 / √2`. -/
@[simp, grind =] theorem norm_dominatedTwoObjSigmaStar :
    ‖dominatedTwoObjSigmaStar‖ = 1 / Real.sqrt 2 := by
  rw [dominatedTwoObjSigmaStar, norm_toLp_sum_elim_fin_one_sq, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (div_nonneg zero_le_one (Real.sqrt_nonneg 2))]

/-- `dominatedTwoObjSigmaStar` is single-object feasible for the dominated object `1 : Fin 2` under
identity concomitant uncertainty. -/
theorem isSingleObjectFeasible_dominatedTwoObjSigmaStar :
    IsSingleObjectFeasible dominatedTwoObjX dominatedTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 dominatedTwoObjSigmaStar := by
  have hnonneg : 0 ≤ dominatedTwoObjSigmaStar := by
    rintro (m | n)
    · fin_cases m; exact le_rfl
    · fin_cases n; exact div_nonneg zero_le_one (Real.sqrt_nonneg 2)
  rw [isSingleObjectFeasible_iff]
  refine ⟨hnonneg, (robustEfficiency_eq_one_iff_socp _ _ _ 1 hnonneg).mpr ?_⟩
  intro η hη
  rw [mem_socpFeasibleSet_iff] at hη
  rcases hη with ⟨hsocp, hB, hη0⟩
  obtain ⟨hsum, _⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB
  rw [Fin.sum_univ_two] at hsum
  by_contra hlt
  push Not at hlt
  let α : ℝ := η (.inl 0)
  let θ : ℝ := η (.inr 1)
  let δ : ℝ := 1 - θ
  have hδ_pos : 0 < δ := by dsimp [δ, θ]; linarith
  have hη1_eq : η (.inl 1) = 1 - α := by dsimp [α]; linarith
  have hin := hsocp (.inr 0)
  let w : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      1 (.inr 0) *ᵥ η)
  have hw0 : w 0 = α := by
    change (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      1 (.inr 0) *ᵥ η) 0 = α
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply, α]
  have hw1 : w 1 = δ - α := by
    change (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      1 (.inr 0) *ᵥ η) 1 = δ - α
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
    dsimp [δ, θ]
    linarith
  have hw_sq : ‖w‖ ^ 2 = α ^ 2 + (δ - α) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hw0, hw1]
  have hA : deaMatrix dominatedTwoObjX dominatedTwoObjY 1 (.inr 0) ⬝ᵥ η = 2 * δ - α := by
    rw [deaMatrix_inr_dotProduct, Fin.sum_univ_two]
    simp only [dominatedTwoObjX, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [δ, θ, α] at hη1_eq ⊢
    linarith
  change deaMatrix dominatedTwoObjX dominatedTwoObjY 1 (.inr 0) ⬝ᵥ η +
    dominatedTwoObjSigmaStar (.inr 0) * ‖w‖ ≤ 0 at hin
  have hσ_inr : dominatedTwoObjSigmaStar (.inr 0) = 1 / Real.sqrt 2 := rfl
  rw [hA, hσ_inr] at hin
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hw_ub : ‖w‖ ≤ Real.sqrt 2 * (α - 2 * δ) := by
    have hmul := mul_le_mul_of_nonneg_left hin hsqrt2_pos.le
    have hcancel : Real.sqrt 2 * (1 / Real.sqrt 2 * ‖w‖) = ‖w‖ := by
      rw [← mul_assoc, mul_one_div_cancel hsqrt2_pos.ne', one_mul]
    linarith
  have h2δ_le_α : 2 * δ ≤ α := by
    have h0 : 0 ≤ Real.sqrt 2 * (α - 2 * δ) := (norm_nonneg w).trans hw_ub
    linarith [nonneg_of_mul_nonneg_right h0 hsqrt2_pos]
  have hsq_ineq : ‖w‖ ^ 2 ≤ 2 * (α - 2 * δ) ^ 2 := by
    calc ‖w‖ ^ 2 ≤ (Real.sqrt 2 * (α - 2 * δ)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg w]) hw_ub
      _ = 2 * (α - 2 * δ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hw_sq] at hsq_ineq
  have hid : 2 * (α - 2 * δ) ^ 2 - (α ^ 2 + (δ - α) ^ 2) = δ * (7 * δ - 6 * α) := by ring
  have hneg : δ * (7 * δ - 6 * α) < 0 := mul_neg_of_pos_of_neg hδ_pos (by linarith)
  linarith

/-- `dominatedTwoObjSigmaStar` belongs to `singleObjectArgmin` for object `1 : Fin 2`. -/
theorem dominatedTwoObjSigmaStar_mem_singleObjectArgmin_one :
    dominatedTwoObjSigmaStar ∈ singleObjectArgmin dominatedTwoObjX dominatedTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  rw [mem_singleObjectArgmin_iff]
  refine ⟨isSingleObjectFeasible_dominatedTwoObjSigmaStar, fun σ' hσ' ↦ ?_⟩
  rw [norm_dominatedTwoObjSigmaStar]
  exact one_div_sqrt_two_le_norm_of_dominated_pair (s := 0) (t := 1) (by decide)
    rfl rfl rfl rfl hσ'

/-- `dominatedTwoObjProfile` belongs to `singleObjectArgminProd` for the dominated two-object
category. -/
theorem dominatedTwoObjProfile_mem_singleObjectArgminProd :
    dominatedTwoObjProfile ∈ singleObjectArgminProd dominatedTwoObjX dominatedTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [mem_singleObjectArgminProd_iff]
  intro t
  fin_cases t
  · exact zero_mem_singleObjectArgmin_of_deaEfficiency_eq_one _ deaEfficiency_dominatedTwoObj_zero
  · exact dominatedTwoObjSigmaStar_mem_singleObjectArgmin_one

/-- Non-vacuity witness: `singleObjectArgminProd` is nonempty on the dominated two-object
category. -/
theorem nonempty_singleObjectArgminProd_dominatedTwoObj :
    (singleObjectArgminProd dominatedTwoObjX dominatedTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))).Nonempty :=
  ⟨dominatedTwoObjProfile, dominatedTwoObjProfile_mem_singleObjectArgminProd⟩

/-- The componentwise maximum `sigmaHat dominatedTwoObjProfile` equals
`dominatedTwoObjSigmaStar`. -/
@[simp, grind =] theorem sigmaHat_dominatedTwoObjProfile :
    sigmaHat dominatedTwoObjProfile = dominatedTwoObjSigmaStar := by
  have hnonneg : 0 ≤ dominatedTwoObjSigmaStar := isSingleObjectFeasible_dominatedTwoObjSigmaStar.1
  apply le_antisymm
  · rw [sigmaHat_le_iff]
    intro t
    fin_cases t
    · exact hnonneg
    · exact le_rfl
  · exact le_sigmaHat dominatedTwoObjProfile 1

/-- Exact category proximity of the dominated two-object category:
`categoryProximity dominatedTwoObjX dominatedTwoObjY (fun _ ↦ 1) = 1 / √2`. -/
theorem categoryProximity_dominatedTwoObj :
    categoryProximity dominatedTwoObjX dominatedTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 / Real.sqrt 2 := by
  have hmem : sigmaHat dominatedTwoObjProfile ∈ singleObjectArgmin dominatedTwoObjX
      dominatedTwoObjY (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
    rw [sigmaHat_dominatedTwoObjProfile]
    exact dominatedTwoObjSigmaStar_mem_singleObjectArgmin_one
  rw [categoryProximity_eq_norm_sigmaHat dominatedTwoObjProfile_mem_singleObjectArgminProd
    ⟨1, hmem⟩, sigmaHat_dominatedTwoObjProfile, norm_dominatedTwoObjSigmaStar]

/-- On the two-object category `(dominatedTwoObjX, dominatedTwoObjY)` with strictly positive data
and identity concomitant uncertainty, `categoryProximity` is strictly positive (`> 0`). -/
theorem categoryProximity_dominatedTwoObj_pos :
    0 < categoryProximity dominatedTwoObjX dominatedTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [categoryProximity_dominatedTwoObj]
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))

/-! ### Non-attainment counterexamples on strictly positive data -/

/-- Input matrix $X = \begin{bmatrix} 1 & 2 \end{bmatrix}$ for the tied-output two-object
non-attainment witness. -/
@[nolint defsWithUnderscore]
def tiedOutputTwoObjX : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]

/-- Output matrix $Y = \begin{bmatrix} 1 & 1 \end{bmatrix}$ for the tied-output two-object
non-attainment witness. -/
@[nolint defsWithUnderscore]
def tiedOutputTwoObjY : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]

/-- Every entry of `tiedOutputTwoObjX` and `tiedOutputTwoObjY` is strictly positive. -/
theorem tiedOutputTwoObj_entries_pos (c : Fin 2) :
    0 < tiedOutputTwoObjX 0 c ∧ 0 < tiedOutputTwoObjY 0 c := by
  fin_cases c <;> norm_num [tiedOutputTwoObjX, tiedOutputTwoObjY]

/-- For every `ε > 0`, the output-only perturbation `(ε, 0)` is feasible-for-classification on
`(tiedOutputTwoObjX, tiedOutputTwoObjY)` under identity concomitant uncertainty. -/
theorem isFeasibleForClassification_tiedOutputTwoObj_eps {ε : ℝ} (hε : 0 < ε) :
    IsFeasibleForClassification tiedOutputTwoObjX tiedOutputTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ ε) (fun _ : Fin 1 ↦ (0 : ℝ)))) := by
  have h0 := isSingleObjectFeasible_output_eps_of_max_output
    (X := tiedOutputTwoObjX) (Y := tiedOutputTwoObjY) (t := 0)
    (by norm_num [tiedOutputTwoObjX])
    (fun c ↦ by fin_cases c <;> norm_num [tiedOutputTwoObjY]) hε
  have h1 := isSingleObjectFeasible_output_eps_of_max_output
    (X := tiedOutputTwoObjX) (Y := tiedOutputTwoObjY) (t := 1)
    (by norm_num [tiedOutputTwoObjX])
    (fun c ↦ by fin_cases c <;> norm_num [tiedOutputTwoObjY]) hε
  rw [isFeasibleForClassification_iff]
  refine ⟨h0.1, fun t ↦ ?_⟩
  fin_cases t
  · exact h0.2
  · exact h1.2

/-- The category proximity of `(tiedOutputTwoObjX, tiedOutputTwoObjY)` equals `0`. -/
theorem categoryProximity_tiedOutputTwoObj :
    categoryProximity tiedOutputTwoObjX tiedOutputTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  refine le_antisymm ?_ (categoryProximity_nonneg _ _ _)
  by_contra hpos
  push Not at hpos
  let ε : ℝ := categoryProximity tiedOutputTwoObjX tiedOutputTwoObjY
    (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) / 2
  have hε : 0 < ε := half_pos hpos
  let σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ ε) (fun _ : Fin 1 ↦ (0 : ℝ)))
  have hle := categoryProximity_le_norm (isFeasibleForClassification_tiedOutputTwoObj_eps hε)
  have hnorm : ‖σ‖ = ε := by
    rw [norm_toLp_sum_elim_fin_one_sq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hε.le]
  rw [hnorm] at hle
  dsimp [ε] at hle
  linarith

/-- The single-object proximity of object `1` in `(tiedOutputTwoObjX, tiedOutputTwoObjY)` equals
`0`. -/
theorem singleObjectProximity_tiedOutputTwoObj_one :
    singleObjectProximity tiedOutputTwoObjX tiedOutputTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 0 := by
  refine le_antisymm ?_ (singleObjectProximity_nonneg _ _ _ 1)
  calc singleObjectProximity tiedOutputTwoObjX tiedOutputTwoObjY
        (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
      ≤ categoryProximity tiedOutputTwoObjX tiedOutputTwoObjY
          (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
        singleObjectProximity_le_categoryProximity 1
          ⟨_, isFeasibleForClassification_tiedOutputTwoObj_eps zero_lt_one⟩
    _ = 0 := categoryProximity_tiedOutputTwoObj

/-- Nominal DEA efficiency of object `1` in `(tiedOutputTwoObjX, tiedOutputTwoObjY)` is strictly
less than `1` (at most `1 / 2`). -/
theorem deaEfficiency_tiedOutputTwoObj_one_lt_one :
    deaEfficiency tiedOutputTwoObjX tiedOutputTwoObjY 1 < 1 := by
  have hle : deaEfficiency tiedOutputTwoObjX tiedOutputTwoObjY 1 ≤ 1 / 2 :=
    deaEfficiency_le_half_of_input_dominated (s := 0) (t := 1) rfl rfl
      (by norm_num [tiedOutputTwoObjY])
  linarith

/-- In `(tiedOutputTwoObjX, tiedOutputTwoObjY)`, the single-object minimum-norm capable set for
object `1` is empty. -/
theorem singleObjectArgmin_tiedOutputTwoObj_one_eq_empty :
    singleObjectArgmin tiedOutputTwoObjX tiedOutputTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = ∅ :=
  singleObjectArgmin_eq_empty_of_proximity_eq_zero_of_deaEfficiency_lt_one
    singleObjectProximity_tiedOutputTwoObj_one deaEfficiency_tiedOutputTwoObj_one_lt_one

/-- **Non-attainment of category proximity**: on `(tiedOutputTwoObjX, tiedOutputTwoObjY)` with
identity concomitant uncertainty, `{σ | IsFeasibleForClassification ... σ}` is nonempty with
infimum norm `0`, yet possesses no minimum-norm element. -/
theorem not_exists_min_norm_isFeasibleForClassification_tiedOutputTwoObj :
    ¬ ∃ σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      IsFeasibleForClassification tiedOutputTwoObjX tiedOutputTwoObjY
        (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) σ ∧
      ∀ σ', IsFeasibleForClassification tiedOutputTwoObjX tiedOutputTwoObjY
        (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) σ' → ‖σ‖ ≤ ‖σ'‖ := by
  rintro ⟨σ, hσ, hmin⟩
  have hnorm0 : ‖σ‖ = 0 :=
    (categoryProximity_eq_of_isLeast hσ hmin).symm.trans categoryProximity_tiedOutputTwoObj
  have hσ0 : σ = 0 := norm_eq_zero.mp hnorm0
  have heff1 : robustEfficiency tiedOutputTwoObjX tiedOutputTwoObjY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = 1 :=
    hσ0 ▸ hσ.2 1
  rw [robustEfficiency_zero] at heff1
  linarith [deaEfficiency_tiedOutputTwoObj_one_lt_one]

/-- Equivalently, `categoryProximity` is not attained as a least element of
`(fun σ ↦ ‖σ‖) '' {σ | IsFeasibleForClassification ... σ}` on
`(tiedOutputTwoObjX, tiedOutputTwoObjY)`. -/
theorem not_isLeast_categoryProximity_tiedOutputTwoObj :
    ¬ IsLeast ((fun σ ↦ ‖σ‖) ''
        {σ | IsFeasibleForClassification tiedOutputTwoObjX tiedOutputTwoObjY
          (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) σ})
      (categoryProximity tiedOutputTwoObjX tiedOutputTwoObjY
        (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rw [isLeast_categoryProximity_iff]
  exact not_exists_min_norm_isFeasibleForClassification_tiedOutputTwoObj

/-- Input matrix $X = \begin{bmatrix} 1 & 2 & 2 \end{bmatrix}$ for the three-object witness with
empty `singleObjectArgminProd` and strictly positive `categoryProximity`. -/
@[nolint defsWithUnderscore]
def emptyArgminPosProxX : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 2, 2]]

/-- Output matrix $Y = \begin{bmatrix} 2 & 2 & 1 \end{bmatrix}$ for the three-object witness with
empty `singleObjectArgminProd` and strictly positive `categoryProximity`. -/
@[nolint defsWithUnderscore]
def emptyArgminPosProxY : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![2, 2, 1]]

/-- Every entry of `emptyArgminPosProxX` and `emptyArgminPosProxY` is strictly positive. -/
theorem emptyArgminPosProx_entries_pos (c : Fin 3) :
    0 < emptyArgminPosProxX 0 c ∧ 0 < emptyArgminPosProxY 0 c := by
  fin_cases c <;> norm_num [emptyArgminPosProxX, emptyArgminPosProxY]

/-- In `(emptyArgminPosProxX, emptyArgminPosProxY)`, object `1` has single-object proximity `0` and
empty `singleObjectArgmin`. -/
theorem singleObjectArgmin_emptyArgminPosProx_one_eq_empty :
    singleObjectArgmin emptyArgminPosProxX emptyArgminPosProxY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 = ∅ := by
  have hprox : singleObjectProximity emptyArgminPosProxX emptyArgminPosProxY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 = 0 := by
    refine le_antisymm ?_ (singleObjectProximity_nonneg _ _ _ 1)
    by_contra hpos
    push Not at hpos
    let ε : ℝ := singleObjectProximity emptyArgminPosProxX emptyArgminPosProxY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 / 2
    have hε : 0 < ε := half_pos hpos
    have hfeas := isSingleObjectFeasible_output_eps_of_max_output
      (X := emptyArgminPosProxX) (Y := emptyArgminPosProxY) (t := 1)
      (by norm_num [emptyArgminPosProxX])
      (fun c ↦ by fin_cases c <;> norm_num [emptyArgminPosProxY]) hε
    let σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ ε) (fun _ : Fin 1 ↦ (0 : ℝ)))
    have hle : singleObjectProximity emptyArgminPosProxX emptyArgminPosProxY
        (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 ≤ ‖σ‖ :=
      singleObjectProximity_le_norm hfeas
    have hnorm : ‖σ‖ = ε := by
      rw [norm_toLp_sum_elim_fin_one_sq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hε.le]
    rw [hnorm] at hle
    dsimp [ε] at hle
    linarith
  have hlt : deaEfficiency emptyArgminPosProxX emptyArgminPosProxY 1 < 1 := by
    have hle : deaEfficiency emptyArgminPosProxX emptyArgminPosProxY 1 ≤ 1 / 2 :=
      deaEfficiency_le_half_of_input_dominated (s := 0) (t := 1) rfl rfl
        (by norm_num [emptyArgminPosProxY])
    linarith
  exact singleObjectArgmin_eq_empty_of_proximity_eq_zero_of_deaEfficiency_lt_one hprox hlt

/-- On `(emptyArgminPosProxX, emptyArgminPosProxY)` with identity concomitant uncertainty,
`singleObjectArgminProd` is empty. -/
theorem singleObjectArgminProd_emptyArgminPosProx_eq_empty :
    singleObjectArgminProd emptyArgminPosProxX emptyArgminPosProxY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) = ∅ := by
  ext σs
  simp only [mem_singleObjectArgminProd_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have h1 := h 1
  rw [singleObjectArgmin_emptyArgminPosProx_one_eq_empty] at h1
  exact h1

/-- On `(emptyArgminPosProxX, emptyArgminPosProxY)` with identity concomitant uncertainty,
`1 / √2 ≤ categoryProximity`. -/
theorem one_div_sqrt_two_le_categoryProximity_emptyArgminPosProx :
    1 / Real.sqrt 2 ≤ categoryProximity emptyArgminPosProxX emptyArgminPosProxY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  refine le_categoryProximity_of_forall_le
    (exists_isFeasibleForClassification_identity zero_lt_one
      emptyArgminPosProxX emptyArgminPosProxY) ?_
  intro σ hσ
  exact one_div_sqrt_two_le_norm_of_dominated_pair (s := 0) (t := 2) (by decide)
    rfl rfl rfl rfl (hσ.isSingleObjectFeasible 2)

/-- Strictly positive category proximity on `(emptyArgminPosProxX, emptyArgminPosProxY)` despite
`singleObjectArgminProd = ∅`. -/
theorem categoryProximity_emptyArgminPosProx_pos :
    0 < categoryProximity emptyArgminPosProxX emptyArgminPosProxY
      (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
  lt_of_lt_of_le (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num)))
    one_div_sqrt_two_le_categoryProximity_emptyArgminPosProx

/-- Sharpness of the `Nonempty` hypothesis in `categoryProximity_sup_inf_bounds`: on
`(emptyArgminPosProxX, emptyArgminPosProxY)`, `singleObjectArgminProd` is empty so the real
`sInf` over `(fun σs ↦ ‖sigmaHat σs‖) '' singleObjectArgminProd ...` evaluates to `0`, strictly
below `categoryProximity`. -/
theorem sInf_norm_sigmaHat_lt_categoryProximity_emptyArgminPosProx :
    sInf ((fun σs ↦ ‖sigmaHat σs‖) ''
        singleObjectArgminProd emptyArgminPosProxX emptyArgminPosProxY
          (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))) <
      categoryProximity emptyArgminPosProxX emptyArgminPosProxY
        (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [singleObjectArgminProd_emptyArgminPosProx_eq_empty, Set.image_empty, Real.sInf_def,
    Set.neg_empty, Real.sSup_def]
  simp only [Set.not_nonempty_empty, false_and, ↓reduceDIte, neg_zero]
  exact categoryProximity_emptyArgminPosProx_pos

end Papers.arxiv_2209_01052
