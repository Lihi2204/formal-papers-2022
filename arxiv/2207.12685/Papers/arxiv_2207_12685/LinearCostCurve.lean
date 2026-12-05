module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bai Cui, Ahmed Zamzam, Andrey Bernstein,
   "Enabling Grid-Aware Market Participation of Aggregate Flexible Resources", arXiv:2207.12685
   (v1), https://arxiv.org/abs/2207.12685. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12685.BoxIntegral
public import Papers.arxiv_2207_12685.DistributionNetwork

/-!
# Linear Generation Cost Curve, Box Extrema, and Orthogonality Reduction

This module formalizes the first part of Section III-A ("Linear Generation Cost Curve",
lines 562–632) of Bai Cui, Ahmed Zamzam, and Andrey Bernstein, *"Enabling Grid-Aware Market
Participation of Aggregate Flexible Resources"* (`arXiv:2207.12685v1`), proved under standard Lean
axioms:

1. **Customer payment, orthogonal and polyhedral disaggregation sets, and robust feasibility**:
   all-ones vector `onesVec`, customer payment functional `customerPayment`, elementwise
   orthogonality `IsElementwiseOrthogonal` ($\mathbf{p}^g \perp \mathbf{p}^\ell$), orthogonal
   disaggregation uncertainty set `orthogDisaggSet` ($\mathcal{D}^+$), polyhedral relaxation
   `polyDisaggSet` ($\mathcal{D}$), affine cost curve `linearCostCurve`, and robust feasibility
   predicates `IsRobustLinearFeasibleOrthog` and `IsRobustLinearFeasible`.
2. **Exactness of dropping the orthogonality constraint (Proposition 1)**: overlap-cancellation
   reduction (`orthogReduceG`, `orthogReduceL`), projection equivalence between $\mathcal{D}^+$,
   $\mathcal{D}$, and the Section II feasible aggregate set $\mathcal{F}$ (`feasibleAggregateSet`),
   payment monotonicity under $c_b \le c_s$, Proposition 1
   `isRobustLinearFeasible_of_isRobustLinearFeasibleOrthog` and equivalence
   `isRobustLinearFeasibleOrthog_iff_isRobustLinearFeasible`, and sharpness
   `not_isRobustLinearFeasible_of_cs_lt_cb` when $c_s < c_b$.
3. **Coordinatewise aggregate power box bounds and iterated box-volume integral**: coordinatewise
   box bounds `aggPowerLower` ($\underline{p}^0_t = \inf_{\mathcal{D}^+} p^0_t$) and
   `aggPowerUpper` ($\bar{p}^0_t = \sup_{\mathcal{D}^+} p^0_t$), equality across $\mathcal{D}^+$,
   $\mathcal{D}$, and $\mathcal{F}$, pointwise box containment when $\{p \mid \mathbf{W}p \le
   \mathbf{u}\}$ is bounded, surrogate objective `linearObj` ($f(\mathbf{y}, z)$), and closed-form
   box-volume identities `iteratedBoxIntegral_linearCostCurve_eq_sum`,
   `iteratedBoxIntegral_linearCostCurve_eq`, and `iteratedBoxIntegral_linearCostCurve_le_iff`.

## Main declarations

- `Papers.arxiv_2207_12685.onesVec`, `Papers.arxiv_2207_12685.customerPayment`,
  `Papers.arxiv_2207_12685.IsElementwiseOrthogonal`,
  `Papers.arxiv_2207_12685.orthogDisaggSet`, `Papers.arxiv_2207_12685.polyDisaggSet`,
  `Papers.arxiv_2207_12685.linearCostCurve`,
  `Papers.arxiv_2207_12685.IsRobustLinearFeasibleOrthog`,
  `Papers.arxiv_2207_12685.IsRobustLinearFeasible`
- `Papers.arxiv_2207_12685.orthogReduceG`, `Papers.arxiv_2207_12685.orthogReduceL`,
  `Papers.arxiv_2207_12685.fst_image_orthogDisaggSet_eq_feasibleAggregateSet`,
  `Papers.arxiv_2207_12685.fst_image_polyDisaggSet_eq_feasibleAggregateSet`,
  `Papers.arxiv_2207_12685.isRobustLinearFeasible_of_isRobustLinearFeasibleOrthog`,
  `Papers.arxiv_2207_12685.isRobustLinearFeasibleOrthog_iff_isRobustLinearFeasible`,
  `Papers.arxiv_2207_12685.not_isRobustLinearFeasible_of_cs_lt_cb`
- `Papers.arxiv_2207_12685.aggPowerLower`, `Papers.arxiv_2207_12685.aggPowerUpper`,
  `Papers.arxiv_2207_12685.aggPowerLower_le_and_le_aggPowerUpper`,
  `Papers.arxiv_2207_12685.exists_mem_orthogDisaggSet_eq_aggPowerLower`,
  `Papers.arxiv_2207_12685.exists_mem_orthogDisaggSet_eq_aggPowerUpper`,
  `Papers.arxiv_2207_12685.linearObj`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_linearCostCurve_eq_sum`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_linearCostCurve_eq`,
  `Papers.arxiv_2207_12685.iteratedBoxIntegral_linearCostCurve_le_iff`

## Source correspondence

- Section III, lines 578–595, Equations (17)–(18): `onesVec`,
  `customerPayment`, `IsElementwiseOrthogonal`, `orthogDisaggSet`, `linearCostCurve`,
  `IsRobustLinearFeasibleOrthog`.
- Section III-A, lines 597–608, Equations (19)–(20): `aggPowerLower`,
  `aggPowerUpper`, `exists_mem_orthogDisaggSet_eq_aggPowerLower`,
  `exists_mem_orthogDisaggSet_eq_aggPowerUpper`, `linearObj`,
  `iteratedBoxIntegral_linearCostCurve_eq_sum`, `iteratedBoxIntegral_linearCostCurve_eq`,
  `iteratedBoxIntegral_linearCostCurve_le_iff`.
- Section III-A, lines 610–631, Equations (21)–(22) and Proposition 1:
  `polyDisaggSet`, `IsRobustLinearFeasible`, `orthogReduceG`, `orthogReduceL`,
  `isRobustLinearFeasible_of_isRobustLinearFeasibleOrthog`,
  `isRobustLinearFeasibleOrthog_iff_isRobustLinearFeasible`,
  `not_isRobustLinearFeasible_of_cs_lt_cb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12685

open Matrix BigOperators Set

/-! ### 1. Customer payment, disaggregation uncertainty sets, and linear cost curve feasibility -/

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^\iota$ with every entry equal to `1`. -/
def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

lemma onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := by rfl

@[simp, grind =]
lemma onesVec_apply {ι : Type*} (i : ι) : onesVec ι i = 1 := by rfl

/-- The dot product of `v` with `onesVec ι` equals the sum of the entries of `v`. -/
@[simp, grind =]
lemma dotProduct_onesVec {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ onesVec ι = ∑ i, v i := by simp [dotProduct, onesVec]

/-- The dot product of `onesVec ι` with `v` equals the sum of the entries of `v`. -/
@[simp, grind =]
lemma onesVec_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    onesVec ι ⬝ᵥ v = ∑ i, v i := by simp [dotProduct, onesVec]

/-- Net payment $c_b (\mathbf{p}^g)^\top \mathbf{1} - c_s (\mathbf{p}^\ell)^\top \mathbf{1}$ from
the system aggregator to customers at flat unit buying price `cb` and selling price `cs` for
generation profile `pG` and load demand profile `pL`. -/
def customerPayment {ι : Type*} [Fintype ι] (cb cs : ℝ) (pG pL : ι → ℝ) : ℝ :=
  cb * (pG ⬝ᵥ onesVec ι) - cs * (pL ⬝ᵥ onesVec ι)

lemma customerPayment_def {ι : Type*} [Fintype ι] (cb cs : ℝ) (pG pL : ι → ℝ) :
    customerPayment cb cs pG pL = cb * (pG ⬝ᵥ onesVec ι) - cs * (pL ⬝ᵥ onesVec ι) := by rfl

/-- Explicit sum representation of `customerPayment`. -/
lemma customerPayment_eq_sum {ι : Type*} [Fintype ι] (cb cs : ℝ) (pG pL : ι → ℝ) :
    customerPayment cb cs pG pL = cb * (∑ i, pG i) - cs * (∑ i, pL i) := by
  simp [customerPayment]

/-- Single-sum representation of `customerPayment`. -/
lemma customerPayment_eq_sum_sub {ι : Type*} [Fintype ι] (cb cs : ℝ) (pG pL : ι → ℝ) :
    customerPayment cb cs pG pL = ∑ i, (cb * pG i - cs * pL i) := by
  rw [customerPayment_eq_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Elementwise orthogonality $\mathbf{p}^g \perp \mathbf{p}^\ell$ of two vectors: at each index
`i`, at most one of `pG i` and `pL i` is nonzero. -/
def IsElementwiseOrthogonal {ι : Type*} (pG pL : ι → ℝ) : Prop :=
  ∀ i, pG i = 0 ∨ pL i = 0

lemma isElementwiseOrthogonal_def {ι : Type*} (pG pL : ι → ℝ) :
    IsElementwiseOrthogonal pG pL = (∀ i, pG i = 0 ∨ pL i = 0) := by rfl

@[simp, grind =]
lemma isElementwiseOrthogonal_iff {ι : Type*} {pG pL : ι → ℝ} :
    IsElementwiseOrthogonal pG pL ↔ ∀ i, pG i = 0 ∨ pL i = 0 := by rfl

/-- Elementwise orthogonality is symmetric. -/
lemma IsElementwiseOrthogonal.symm {ι : Type*} {pG pL : ι → ℝ}
    (h : IsElementwiseOrthogonal pG pL) : IsElementwiseOrthogonal pL pG := by
  exact fun i ↦ (h i).symm

/-- Elementwise orthogonality is commutative. -/
lemma isElementwiseOrthogonal_comm {ι : Type*} {pG pL : ι → ℝ} :
    IsElementwiseOrthogonal pG pL ↔ IsElementwiseOrthogonal pL pG :=
  ⟨IsElementwiseOrthogonal.symm, IsElementwiseOrthogonal.symm⟩

/-- The zero vector is elementwise orthogonal to any vector on the left. -/
lemma isElementwiseOrthogonal_zero_left {ι : Type*} (p : ι → ℝ) :
    IsElementwiseOrthogonal 0 p := by
  exact fun _ ↦ Or.inl rfl

/-- The zero vector is elementwise orthogonal to any vector on the right. -/
lemma isElementwiseOrthogonal_zero_right {ι : Type*} (p : ι → ℝ) :
    IsElementwiseOrthogonal p 0 := by
  exact fun _ ↦ Or.inr rfl

/-- Over `ℝ`, elementwise orthogonality holds if and only if every coordinate product vanishes. -/
lemma isElementwiseOrthogonal_iff_mul_eq_zero {ι : Type*} {pG pL : ι → ℝ} :
    IsElementwiseOrthogonal pG pL ↔ ∀ i, pG i * pL i = 0 := by
  simp [IsElementwiseOrthogonal, mul_eq_zero]

/-- For nonnegative vectors `0 ≤ pG` and `0 ≤ pL`, elementwise orthogonality holds if and only if
their dot product `pG ⬝ᵥ pL` vanishes. -/
theorem isElementwiseOrthogonal_iff_dotProduct_eq_zero {ι : Type*} [Fintype ι]
    {pG pL : ι → ℝ} (hpG : 0 ≤ pG) (hpL : 0 ≤ pL) :
    IsElementwiseOrthogonal pG pL ↔ pG ⬝ᵥ pL = 0 := by
  rw [isElementwiseOrthogonal_iff_mul_eq_zero, dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hpG i) (hpL i))]
  simp

/-- The orthogonal disaggregation uncertainty set $\mathcal{D}^+$ consisting of triples
$(\mathbf{p}^0, \mathbf{p}^g, \mathbf{p}^\ell)$ satisfying
$\mathbf{p}^0 = \mathbf{D}(\mathbf{p}^g - \mathbf{p}^\ell) + \mathbf{b}$,
$\mathbf{W}(\mathbf{p}^g - \mathbf{p}^\ell) \le \mathbf{u}$,
$\mathbf{p}^g, \mathbf{p}^\ell \ge \mathbf{0}$, and $\mathbf{p}^g \perp \mathbf{p}^\ell$. -/
def orthogDisaggSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    Set ((T_idx → ℝ) × (n → ℝ) × (n → ℝ)) :=
  {w | w.1 = D *ᵥ (w.2.1 - w.2.2) + b ∧ W *ᵥ (w.2.1 - w.2.2) ≤ u ∧
    0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧ IsElementwiseOrthogonal w.2.1 w.2.2}

lemma orthogDisaggSet_def {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    orthogDisaggSet D b W u =
      {w | w.1 = D *ᵥ (w.2.1 - w.2.2) + b ∧ W *ᵥ (w.2.1 - w.2.2) ≤ u ∧
        0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧ IsElementwiseOrthogonal w.2.1 w.2.2} := by rfl

@[simp, grind =]
lemma mem_orthogDisaggSet_iff {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)} :
    w ∈ orthogDisaggSet D b W u ↔
      w.1 = D *ᵥ (w.2.1 - w.2.2) + b ∧ W *ᵥ (w.2.1 - w.2.2) ≤ u ∧
        0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧ IsElementwiseOrthogonal w.2.1 w.2.2 := by rfl

/-- The polyhedral disaggregation uncertainty set $\mathcal{D}$ obtained from $\mathcal{D}^+$ by
dropping the elementwise orthogonality constraint $\mathbf{p}^g \perp \mathbf{p}^\ell$. -/
def polyDisaggSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    Set ((T_idx → ℝ) × (n → ℝ) × (n → ℝ)) :=
  {w | w.1 = D *ᵥ (w.2.1 - w.2.2) + b ∧ W *ᵥ (w.2.1 - w.2.2) ≤ u ∧
    0 ≤ w.2.1 ∧ 0 ≤ w.2.2}

lemma polyDisaggSet_def {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    polyDisaggSet D b W u =
      {w | w.1 = D *ᵥ (w.2.1 - w.2.2) + b ∧ W *ᵥ (w.2.1 - w.2.2) ≤ u ∧
        0 ≤ w.2.1 ∧ 0 ≤ w.2.2} := by rfl

@[simp, grind =]
lemma mem_polyDisaggSet_iff {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)} :
    w ∈ polyDisaggSet D b W u ↔
      w.1 = D *ᵥ (w.2.1 - w.2.2) + b ∧ W *ᵥ (w.2.1 - w.2.2) ≤ u ∧
        0 ≤ w.2.1 ∧ 0 ≤ w.2.2 := by rfl

/-- The orthogonal disaggregation set $\mathcal{D}^+$ is a subset of $\mathcal{D}$. -/
theorem orthogDisaggSet_subset_polyDisaggSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    orthogDisaggSet D b W u ⊆ polyDisaggSet D b W u := by
  exact fun _ ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩

/-- The zero-disaggregation point `(b, 0, 0)` belongs to `orthogDisaggSet D b W u` iff `0 ≤ u`. -/
lemma zero_mem_orthogDisaggSet_iff {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ} :
    (b, (0 : n → ℝ), (0 : n → ℝ)) ∈ orthogDisaggSet D b W u ↔ 0 ≤ u := by
  simp [orthogDisaggSet, IsElementwiseOrthogonal]

/-- The zero-disaggregation point `(b, 0, 0)` belongs to `polyDisaggSet D b W u` iff `0 ≤ u`. -/
lemma zero_mem_polyDisaggSet_iff {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ} :
    (b, (0 : n → ℝ), (0 : n → ℝ)) ∈ polyDisaggSet D b W u ↔ 0 ≤ u := by
  simp [polyDisaggSet]

/-- The polyhedral disaggregation set $\mathcal{D}$ is convex over `ℝ`. -/
theorem convex_polyDisaggSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    Convex ℝ (polyDisaggSet D b W u) := by
  rintro w₁ ⟨h1₁, h2₁, h3₁, h4₁⟩ w₂ ⟨h1₂, h2₂, h3₂, h4₂⟩ a c ha hc hac
  refine ⟨?_, ?_, fun j ↦ add_nonneg (mul_nonneg ha (h3₁ j)) (mul_nonneg hc (h3₂ j)),
    fun j ↦ add_nonneg (mul_nonneg ha (h4₁ j)) (mul_nonneg hc (h4₂ j))⟩
  · change a • w₁.1 + c • w₂.1 =
      D *ᵥ ((a • w₁.2.1 + c • w₂.2.1) - (a • w₁.2.2 + c • w₂.2.2)) + b
    have hsub : (a • w₁.2.1 + c • w₂.2.1) - (a • w₁.2.2 + c • w₂.2.2) =
        a • (w₁.2.1 - w₁.2.2) + c • (w₂.2.1 - w₂.2.2) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hb : a • b + c • b = b := by rw [← add_smul, hac, one_smul]
    rw [h1₁, h1₂, hsub, mulVec_add, mulVec_smul, mulVec_smul]
    ext t
    have hbt := congrFun hb t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbt ⊢
    linarith
  · intro i
    change (W *ᵥ ((a • w₁.2.1 + c • w₂.2.1) - (a • w₁.2.2 + c • w₂.2.2))) i ≤ u i
    have hsub : (a • w₁.2.1 + c • w₂.2.1) - (a • w₁.2.2 + c • w₂.2.2) =
        a • (w₁.2.1 - w₁.2.2) + c • (w₂.2.1 - w₂.2.2) := by
      ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub, mulVec_add, mulVec_smul, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * (W *ᵥ (w₁.2.1 - w₁.2.2)) i + c * (W *ᵥ (w₂.2.1 - w₂.2.2)) i
        ≤ a * u i + c * u i :=
          add_le_add (mul_le_mul_of_nonneg_left (h2₁ i) ha)
            (mul_le_mul_of_nonneg_left (h2₂ i) hc)
      _ = (a + c) * u i := by ring
      _ = u i := by rw [hac, one_mul]

/-- The affine generation cost curve $\mathbf{y}^\top \mathbf{p}^0 + z$ evaluated at aggregate
substation injection profile `p0`. -/
def linearCostCurve {T_idx : Type*} [Fintype T_idx] (y : T_idx → ℝ) (z : ℝ) (p0 : T_idx → ℝ) :
    ℝ := p0 ⬝ᵥ y + z

lemma linearCostCurve_def {T_idx : Type*} [Fintype T_idx] (y : T_idx → ℝ) (z : ℝ)
    (p0 : T_idx → ℝ) : linearCostCurve y z p0 = p0 ⬝ᵥ y + z := by rfl

@[simp, grind =]
lemma linearCostCurve_apply {T_idx : Type*} [Fintype T_idx] (y : T_idx → ℝ) (z : ℝ)
    (p0 : T_idx → ℝ) : linearCostCurve y z p0 = p0 ⬝ᵥ y + z := by rfl

/-- Robust feasibility of linear cost curve parameters `(y, z)` over $\mathcal{D}^+$:
for every $(\mathbf{p}^0, \mathbf{p}^g, \mathbf{p}^\ell) \in \mathcal{D}^+$,
$(\mathbf{p}^0)^\top \mathbf{y} + z \ge c_b (\mathbf{p}^g)^\top \mathbf{1} -
c_s (\mathbf{p}^\ell)^\top \mathbf{1}$. -/
def IsRobustLinearFeasibleOrthog {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (y : T_idx → ℝ) (z : ℝ) : Prop :=
  ∀ w ∈ orthogDisaggSet D b W u, customerPayment cb cs w.2.1 w.2.2 ≤ linearCostCurve y z w.1

lemma isRobustLinearFeasibleOrthog_def {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustLinearFeasibleOrthog D b W u cb cs y z =
      (∀ w ∈ orthogDisaggSet D b W u,
        customerPayment cb cs w.2.1 w.2.2 ≤ linearCostCurve y z w.1) := by rfl

@[simp, grind =]
lemma isRobustLinearFeasibleOrthog_iff {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ} :
    IsRobustLinearFeasibleOrthog D b W u cb cs y z ↔
      ∀ w ∈ orthogDisaggSet D b W u,
        customerPayment cb cs w.2.1 w.2.2 ≤ linearCostCurve y z w.1 := by rfl

/-- Robust feasibility of linear cost curve parameters `(y, z)` over $\mathcal{D}$. -/
def IsRobustLinearFeasible {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (y : T_idx → ℝ) (z : ℝ) : Prop :=
  ∀ w ∈ polyDisaggSet D b W u, customerPayment cb cs w.2.1 w.2.2 ≤ linearCostCurve y z w.1

lemma isRobustLinearFeasible_def {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustLinearFeasible D b W u cb cs y z =
      (∀ w ∈ polyDisaggSet D b W u,
        customerPayment cb cs w.2.1 w.2.2 ≤ linearCostCurve y z w.1) := by rfl

@[simp, grind =]
lemma isRobustLinearFeasible_iff {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ} :
    IsRobustLinearFeasible D b W u cb cs y z ↔
      ∀ w ∈ polyDisaggSet D b W u,
        customerPayment cb cs w.2.1 w.2.2 ≤ linearCostCurve y z w.1 := by rfl

/-- Because $\mathcal{D}^+ \subseteq \mathcal{D}$, feasibility over $\mathcal{D}$ implies
feasibility over $\mathcal{D}^+$. -/
theorem IsRobustLinearFeasible.to_orthog {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ}
    (h : IsRobustLinearFeasible D b W u cb cs y z) :
    IsRobustLinearFeasibleOrthog D b W u cb cs y z := by
  exact fun w hw ↦ h w (orthogDisaggSet_subset_polyDisaggSet D b W u hw)

/-! ### 2. Overlap-cancellation reduction, projection to $\mathcal{F}$, and Proposition 1 -/

/-- Overlap-cancellation reduction $\tilde{p}^g_i := p^g_i - \min(p^g_i, p^\ell_i)$ on the
generation profile `pG`. -/
def orthogReduceG {ι : Type*} (pG pL : ι → ℝ) : ι → ℝ := fun i ↦ pG i - min (pG i) (pL i)

lemma orthogReduceG_def {ι : Type*} (pG pL : ι → ℝ) :
    orthogReduceG pG pL = fun i ↦ pG i - min (pG i) (pL i) := by rfl

@[simp, grind =]
lemma orthogReduceG_apply {ι : Type*} (pG pL : ι → ℝ) (i : ι) :
    orthogReduceG pG pL i = pG i - min (pG i) (pL i) := by rfl

/-- Overlap-cancellation reduction $\tilde{p}^\ell_i := p^\ell_i - \min(p^g_i, p^\ell_i)$ on the
load demand profile `pL`. -/
def orthogReduceL {ι : Type*} (pG pL : ι → ℝ) : ι → ℝ := fun i ↦ pL i - min (pG i) (pL i)

lemma orthogReduceL_def {ι : Type*} (pG pL : ι → ℝ) :
    orthogReduceL pG pL = fun i ↦ pL i - min (pG i) (pL i) := by rfl

@[simp, grind =]
lemma orthogReduceL_apply {ι : Type*} (pG pL : ι → ℝ) (i : ι) :
    orthogReduceL pG pL i = pL i - min (pG i) (pL i) := by rfl

/-- Overlap cancellation preserves net injection
$\tilde{\mathbf{p}}^g - \tilde{\mathbf{p}}^\ell = \mathbf{p}^g - \mathbf{p}^\ell$. -/
@[simp]
theorem orthogReduce_sub_eq {ι : Type*} (pG pL : ι → ℝ) :
    orthogReduceG pG pL - orthogReduceL pG pL = pG - pL := by
  ext i; simp only [Pi.sub_apply, orthogReduceG_apply, orthogReduceL_apply]; ring

/-- The reduced generation vector `orthogReduceG pG pL` is entrywise nonnegative. -/
theorem orthogReduceG_nonneg {ι : Type*} (pG pL : ι → ℝ) :
    0 ≤ orthogReduceG pG pL := by
  exact fun i ↦ sub_nonneg.mpr (min_le_left (pG i) (pL i))

/-- The reduced load demand vector `orthogReduceL pG pL` is entrywise nonnegative. -/
theorem orthogReduceL_nonneg {ι : Type*} (pG pL : ι → ℝ) :
    0 ≤ orthogReduceL pG pL := by
  exact fun i ↦ sub_nonneg.mpr (min_le_right (pG i) (pL i))

/-- The overlap-cancelled vectors `orthogReduceG pG pL` and `orthogReduceL pG pL` are elementwise
orthogonal. -/
theorem isElementwiseOrthogonal_orthogReduce {ι : Type*} (pG pL : ι → ℝ) :
    IsElementwiseOrthogonal (orthogReduceG pG pL) (orthogReduceL pG pL) := by
  intro i
  rcases min_cases (pG i) (pL i) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · left; simp [orthogReduceG, hmin]
  · right; simp [orthogReduceL, hmin]

/-- For any `(p0, pG, pL) ∈ polyDisaggSet D b W u`, overlap cancellation yields an element of
`orthogDisaggSet D b W u` with the same substation power profile `p0`. -/
theorem mem_orthogDisaggSet_orthogReduce {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {p0 : T_idx → ℝ} {pG pL : n → ℝ}
    (hw : (p0, pG, pL) ∈ polyDisaggSet D b W u) :
    (p0, orthogReduceG pG pL, orthogReduceL pG pL) ∈ orthogDisaggSet D b W u := by
  rcases hw with ⟨h1, h2, _, _⟩
  refine ⟨by simpa [orthogReduce_sub_eq] using h1, by simpa [orthogReduce_sub_eq] using h2,
    orthogReduceG_nonneg pG pL, orthogReduceL_nonneg pG pL,
    isElementwiseOrthogonal_orthogReduce pG pL⟩

/-- Projecting `orthogDisaggSet D b W u` ($\mathcal{D}^+$) onto its aggregate substation coordinate
`w.1` yields the feasible aggregate substation power set `feasibleAggregateSet D b W u`
($\mathcal{F}$). -/
theorem fst_image_orthogDisaggSet_eq_feasibleAggregateSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    Prod.fst '' orthogDisaggSet D b W u = feasibleAggregateSet D b W u := by
  ext p0
  simp only [Set.mem_image, mem_orthogDisaggSet_iff, mem_feasibleAggregateSet_iff,
    isCompactDERFeasible_iff]
  constructor
  · rintro ⟨⟨_, pG, pL⟩, ⟨hp0, hW, _, _, _⟩, rfl⟩
    refine ⟨pG - pL, ?_, hW⟩
    ext t; simpa [aggregateSubstationPower_apply] using congrFun hp0 t
  · rintro ⟨p, hp0, hW⟩
    refine ⟨(p0, orthogReduceG p 0, orthogReduceL p 0), ⟨?_, ?_,
      orthogReduceG_nonneg p 0, orthogReduceL_nonneg p 0,
      isElementwiseOrthogonal_orthogReduce p 0⟩, rfl⟩
    · ext t
      have ht := congrFun hp0 t
      simpa [orthogReduce_sub_eq, aggregateSubstationPower_apply] using ht
    · simpa [orthogReduce_sub_eq] using hW

/-- Projecting `polyDisaggSet D b W u` ($\mathcal{D}$) onto its aggregate substation coordinate
`w.1` yields `feasibleAggregateSet D b W u` ($\mathcal{F}$). -/
theorem fst_image_polyDisaggSet_eq_feasibleAggregateSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    Prod.fst '' polyDisaggSet D b W u = feasibleAggregateSet D b W u := by
  refine Subset.antisymm ?_ ?_
  · rintro p0 ⟨w, hw, rfl⟩
    rw [← fst_image_orthogDisaggSet_eq_feasibleAggregateSet]
    exact ⟨(w.1, orthogReduceG w.2.1 w.2.2, orthogReduceL w.2.1 w.2.2),
      mem_orthogDisaggSet_orthogReduce hw, rfl⟩
  · rw [← fst_image_orthogDisaggSet_eq_feasibleAggregateSet]
    exact Set.image_mono (orthogDisaggSet_subset_polyDisaggSet D b W u)

/-- $\mathcal{D}^+$ is nonempty if and only if $\mathcal{D}$ is nonempty. -/
theorem orthogDisaggSet_nonempty_iff_polyDisaggSet_nonempty {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    (orthogDisaggSet D b W u).Nonempty ↔ (polyDisaggSet D b W u).Nonempty := by
  constructor
  · exact Set.Nonempty.mono (orthogDisaggSet_subset_polyDisaggSet D b W u)
  · rintro ⟨⟨p0, pG, pL⟩, hw⟩
    exact ⟨(p0, orthogReduceG pG pL, orthogReduceL pG pL), mem_orthogDisaggSet_orthogReduce hw⟩

/-- $\mathcal{D}$ is nonempty if and only if there exists `p` satisfying `W *ᵥ p ≤ u`. -/
theorem polyDisaggSet_nonempty_iff_exists_mulVec_le {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    (polyDisaggSet D b W u).Nonempty ↔ ∃ p : n → ℝ, W *ᵥ p ≤ u := by
  rw [← Set.image_nonempty (f := Prod.fst), fst_image_polyDisaggSet_eq_feasibleAggregateSet,
    feasibleAggregateSet_nonempty_iff]
  simp

/-- $\mathcal{D}^+$ is nonempty if and only if there exists `p` satisfying `W *ᵥ p ≤ u`. -/
theorem orthogDisaggSet_nonempty_iff_exists_mulVec_le {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    (orthogDisaggSet D b W u).Nonempty ↔ ∃ p : n → ℝ, W *ᵥ p ≤ u := by
  rw [orthogDisaggSet_nonempty_iff_polyDisaggSet_nonempty,
    polyDisaggSet_nonempty_iff_exists_mulVec_le]

/-- Exact payment difference under overlap cancellation:
$c_b (\tilde{\mathbf{p}}^g)^\top \mathbf{1} - c_s (\tilde{\mathbf{p}}^\ell)^\top \mathbf{1} =
(c_b (\mathbf{p}^g)^\top \mathbf{1} - c_s (\mathbf{p}^\ell)^\top \mathbf{1}) +
(c_s - c_b) \sum_i \min(p^g_i, p^\ell_i)$. -/
theorem customerPayment_orthogReduce_eq {ι : Type*} [Fintype ι] (cb cs : ℝ) (pG pL : ι → ℝ) :
    customerPayment cb cs (orthogReduceG pG pL) (orthogReduceL pG pL) =
      customerPayment cb cs pG pL + (cs - cb) * ∑ i, min (pG i) (pL i) := by
  rw [customerPayment_eq_sum_sub, customerPayment_eq_sum_sub, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [orthogReduceG_apply, orthogReduceL_apply]; ring

/-- When $c_b \le c_s$ and $\mathbf{p}^g, \mathbf{p}^\ell \ge \mathbf{0}$, cancelling simultaneous
generation and load overlap weakly increases customer payment. -/
theorem customerPayment_le_orthogReduce {ι : Type*} [Fintype ι]
    {cb cs : ℝ} (hcbcs : cb ≤ cs) {pG pL : ι → ℝ} (hpG : 0 ≤ pG) (hpL : 0 ≤ pL) :
    customerPayment cb cs pG pL ≤
      customerPayment cb cs (orthogReduceG pG pL) (orthogReduceL pG pL) := by
  rw [customerPayment_orthogReduce_eq]
  have hsum : 0 ≤ ∑ i, min (pG i) (pL i) := Finset.sum_nonneg fun i _ ↦ le_min (hpG i) (hpL i)
  linarith [mul_nonneg (sub_nonneg.mpr hcbcs) hsum]

/-- When $c_b \le c_s$, any linear cost curve `(y, z)` feasible over $\mathcal{D}^+$ is also
feasible over the polyhedral relaxation $\mathcal{D}$. -/
theorem isRobustLinearFeasible_of_isRobustLinearFeasibleOrthog_of_le
    {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ} (hcbcs : cb ≤ cs)
    (h : IsRobustLinearFeasibleOrthog D b W u cb cs y z) :
    IsRobustLinearFeasible D b W u cb cs y z := by
  rintro ⟨p0, pG, pL⟩ hw
  exact le_trans (customerPayment_le_orthogReduce hcbcs hw.2.2.1 hw.2.2.2)
    (h (p0, orthogReduceG pG pL, orthogReduceL pG pL) (mem_orthogDisaggSet_orthogReduce hw))

/-- **Proposition 1** (Section III-A, lines 626–631): under $c_b < c_s$, any linear cost curve
`(y, z)` feasible over $\mathcal{D}^+$ is feasible over $\mathcal{D}$. -/
theorem isRobustLinearFeasible_of_isRobustLinearFeasibleOrthog
    {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ} (hcbcs : cb < cs)
    (h : IsRobustLinearFeasibleOrthog D b W u cb cs y z) :
    IsRobustLinearFeasible D b W u cb cs y z := by
  exact isRobustLinearFeasible_of_isRobustLinearFeasibleOrthog_of_le hcbcs.le h

/-- When $c_b \le c_s$, robust linear feasibility over $\mathcal{D}^+$ is equivalent to robust
linear feasibility over $\mathcal{D}$. -/
theorem isRobustLinearFeasibleOrthog_iff_isRobustLinearFeasible_of_le
    {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ} (hcbcs : cb ≤ cs) :
    IsRobustLinearFeasibleOrthog D b W u cb cs y z ↔
      IsRobustLinearFeasible D b W u cb cs y z :=
  ⟨isRobustLinearFeasible_of_isRobustLinearFeasibleOrthog_of_le hcbcs,
    IsRobustLinearFeasible.to_orthog⟩

/-- Under $c_b < c_s$, robust linear feasibility over $\mathcal{D}^+$ is equivalent to robust
linear feasibility over $\mathcal{D}$. -/
theorem isRobustLinearFeasibleOrthog_iff_isRobustLinearFeasible
    {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ} (hcbcs : cb < cs) :
    IsRobustLinearFeasibleOrthog D b W u cb cs y z ↔
      IsRobustLinearFeasible D b W u cb cs y z := by
  exact isRobustLinearFeasibleOrthog_iff_isRobustLinearFeasible_of_le hcbcs.le

/-- Sharpness of $c_b \le c_s$: if $c_s < c_b$, `n` is nonempty, and $\mathcal{D}$ is nonempty,
then no linear cost curve `(y, z)` is robustly feasible over $\mathcal{D}$. -/
theorem not_isRobustLinearFeasible_of_cs_lt_cb
    {T_idx m n : Type*} [Fintype T_idx] [Fintype n] [Nonempty n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} (hcs_lt_cb : cs < cb) (hne : (polyDisaggSet D b W u).Nonempty)
    (y : T_idx → ℝ) (z : ℝ) :
    ¬ IsRobustLinearFeasible D b W u cb cs y z := by
  intro hfeas
  rcases hne with ⟨⟨p0, pG, pL⟩, h1, h2, h3, h4⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff_pos : 0 < (cb - cs) * (Fintype.card n : ℝ) :=
    mul_pos (sub_pos.mpr hcs_lt_cb) hcard_pos
  let t : ℝ :=
    max 0 ((linearCostCurve y z p0 - customerPayment cb cs pG pL + 1) /
      ((cb - cs) * (Fintype.card n : ℝ)))
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  have ht_ge :
      (linearCostCurve y z p0 - customerPayment cb cs pG pL + 1) /
        ((cb - cs) * (Fintype.card n : ℝ)) ≤ t := le_max_right _ _
  let pG' : n → ℝ := pG + t • onesVec n
  let pL' : n → ℝ := pL + t • onesVec n
  have hsub : pG' - pL' = pG - pL := by ext i; simp [pG', pL']
  have hmem : (p0, pG', pL') ∈ polyDisaggSet D b W u := by
    refine ⟨by simpa [hsub] using h1, by simpa [hsub] using h2,
      fun i ↦ add_nonneg (h3 i) (by simp [onesVec, ht_nonneg]),
      fun i ↦ add_nonneg (h4 i) (by simp [onesVec, ht_nonneg])⟩
  have hle := hfeas (p0, pG', pL') hmem
  have hpay :
      customerPayment cb cs pG' pL' =
        customerPayment cb cs pG pL + t * ((cb - cs) * (Fintype.card n : ℝ)) := by
    simp only [customerPayment, pG', pL', dotProduct_onesVec, Pi.add_apply, Pi.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have hmul := (div_le_iff₀ hdiff_pos).mp ht_ge
  linarith

/-! ### 3. Coordinatewise aggregate power box bounds and box-volume integral -/

/-- Coordinatewise lower box bound $\underline{p}^0_t := \inf_{(\mathbf{p}^0, \mathbf{p}^g,
\mathbf{p}^\ell) \in \mathcal{D}^+} p^0_t$ on aggregate substation power at time step `t`
(Section III-A, line 597). -/
noncomputable def aggPowerLower {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) (t : T_idx) : ℝ :=
  sInf ((fun w ↦ w.1 t) '' orthogDisaggSet D b W u)

/-- Coordinatewise upper box bound $\bar{p}^0_t := \sup_{(\mathbf{p}^0, \mathbf{p}^g,
\mathbf{p}^\ell) \in \mathcal{D}^+} p^0_t$ on aggregate substation power at time step `t`
(Section III-A, line 597). -/
noncomputable def aggPowerUpper {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) (t : T_idx) : ℝ :=
  sSup ((fun w ↦ w.1 t) '' orthogDisaggSet D b W u)

/-- The set of achievable aggregate power values `w.1 t` is identical across $\mathcal{D}^+$,
$\mathcal{D}$, and $\mathcal{F}$. -/
theorem image_eval_orthogDisaggSet_eq {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) (t : T_idx) :
    (fun w ↦ w.1 t) '' orthogDisaggSet D b W u = (fun p0 ↦ p0 t) '' feasibleAggregateSet D b W u ∧
      (fun w ↦ w.1 t) '' polyDisaggSet D b W u =
        (fun p0 ↦ p0 t) '' feasibleAggregateSet D b W u := by
  have hcomp : (fun w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ) ↦ w.1 t) = (fun p0 : T_idx → ℝ ↦ p0 t) ∘
      Prod.fst := rfl
  rw [hcomp, Set.image_comp, fst_image_orthogDisaggSet_eq_feasibleAggregateSet,
    Set.image_comp, fst_image_polyDisaggSet_eq_feasibleAggregateSet]
  exact ⟨rfl, rfl⟩

/-- `aggPowerLower` coincides with the infimum of `w.1 t` over $\mathcal{D}$ and over
$\mathcal{F}$. -/
theorem aggPowerLower_eq_sInf_polyDisaggSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) (t : T_idx) :
    aggPowerLower D b W u t = sInf ((fun w ↦ w.1 t) '' polyDisaggSet D b W u) ∧
      aggPowerLower D b W u t = sInf ((fun p0 ↦ p0 t) '' feasibleAggregateSet D b W u) := by
  obtain ⟨h1, h2⟩ := image_eval_orthogDisaggSet_eq D b W u t
  simp only [aggPowerLower, h1, h2, and_self]

/-- `aggPowerUpper` coincides with the supremum of `w.1 t` over $\mathcal{D}$ and over
$\mathcal{F}$. -/
theorem aggPowerUpper_eq_sSup_polyDisaggSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) (t : T_idx) :
    aggPowerUpper D b W u t = sSup ((fun w ↦ w.1 t) '' polyDisaggSet D b W u) ∧
      aggPowerUpper D b W u t = sSup ((fun p0 ↦ p0 t) '' feasibleAggregateSet D b W u) := by
  obtain ⟨h1, h2⟩ := image_eval_orthogDisaggSet_eq D b W u t
  simp only [aggPowerUpper, h1, h2, and_self]

private lemma bddBelow_bddAbove_eval_feasibleAggregateSet {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hbdd : Bornology.IsBounded (Matrix.matrixPolyhedron W u)) (t : T_idx) :
    BddBelow ((fun p0 ↦ p0 t) '' feasibleAggregateSet D b W u) ∧
      BddAbove ((fun p0 ↦ p0 t) '' feasibleAggregateSet D b W u) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  let M : ℝ := (∑ j : n, |D t j| * R') + |b t|
  have hbound : ∀ y ∈ (fun p0 ↦ p0 t) '' feasibleAggregateSet D b W u, |y| ≤ M := by
    rintro _ ⟨p0, hp0_mem, rfl⟩
    obtain ⟨p, rfl, hp⟩ := mem_feasibleAggregateSet_iff.mp hp0_mem
    have hp_mem : p ∈ Matrix.matrixPolyhedron W u :=
      isCompactDERFeasible_iff_mem_matrixPolyhedron.mp hp
    have hp_ball := hR hp_mem
    rw [Metric.mem_closedBall, dist_zero_right] at hp_ball
    have hp_le : ‖p‖ ≤ R' := hp_ball.trans (le_max_left R 0)
    rw [pi_norm_le_iff_of_nonneg hR'_nn] at hp_le
    calc
      |aggregateSubstationPower D b p t| = |(D *ᵥ p) t + b t| := by
        rw [aggregateSubstationPower_apply]
      _ ≤ |(D *ᵥ p) t| + |b t| := abs_add_le _ _
      _ = |∑ j : n, D t j * p j| + |b t| := by rfl
      _ ≤ (∑ j : n, |D t j * p j|) + |b t| := add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
      _ ≤ (∑ j : n, |D t j| * R') + |b t| := by
        refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hp_le j) (abs_nonneg _)
  exact ⟨⟨-M, fun y hy ↦ (abs_le.mp (hbound y hy)).1⟩,
    ⟨M, fun y hy ↦ (abs_le.mp (hbound y hy)).2⟩⟩

/-- When the net DER polyhedron `Matrix.matrixPolyhedron W u` is bounded, every disaggregation
`w ∈ polyDisaggSet D b W u` (and hence every `w ∈ orthogDisaggSet D b W u`) satisfies
`aggPowerLower D b W u t ≤ w.1 t ∧ w.1 t ≤ aggPowerUpper D b W u t`. -/
theorem aggPowerLower_le_and_le_aggPowerUpper {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hbdd : Bornology.IsBounded (Matrix.matrixPolyhedron W u))
    {w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)} (hw : w ∈ polyDisaggSet D b W u) (t : T_idx) :
    aggPowerLower D b W u t ≤ w.1 t ∧ w.1 t ≤ aggPowerUpper D b W u t := by
  obtain ⟨hbdd_low, hbdd_up⟩ := bddBelow_bddAbove_eval_feasibleAggregateSet (D := D) (b := b) hbdd t
  have hmem : w.1 t ∈ (fun p0 ↦ p0 t) '' feasibleAggregateSet D b W u := by
    rw [← (image_eval_orthogDisaggSet_eq D b W u t).2]
    exact ⟨w, hw, rfl⟩
  rw [(aggPowerLower_eq_sInf_polyDisaggSet D b W u t).2,
    (aggPowerUpper_eq_sSup_polyDisaggSet D b W u t).2]
  exact ⟨csInf_le hbdd_low hmem, le_csSup hbdd_up hmem⟩

/-- If `Matrix.matrixPolyhedron W u` is bounded and two feasible DER dispatches `p₁, p₂` realize
strictly ordered substation power `aggregateSubstationPower D b p₁ t < aggregateSubstationPower D b
p₂ t`, then the box interval at time `t` has strictly positive width
`aggPowerLower D b W u t < aggPowerUpper D b W u t`. -/
theorem aggPowerLower_lt_aggPowerUpper_of_lt {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hbdd : Bornology.IsBounded (Matrix.matrixPolyhedron W u))
    {p₁ p₂ : n → ℝ} (hp₁ : IsCompactDERFeasible W u p₁) (hp₂ : IsCompactDERFeasible W u p₂)
    {t : T_idx} (hlt : aggregateSubstationPower D b p₁ t < aggregateSubstationPower D b p₂ t) :
    aggPowerLower D b W u t < aggPowerUpper D b W u t := by
  have hw₁ : (aggregateSubstationPower D b p₁, orthogReduceG p₁ 0, orthogReduceL p₁ 0) ∈
      polyDisaggSet D b W u :=
    ⟨by simp [aggregateSubstationPower_def, orthogReduce_sub_eq],
      by simpa [orthogReduce_sub_eq] using hp₁, orthogReduceG_nonneg p₁ 0,
      orthogReduceL_nonneg p₁ 0⟩
  have hw₂ : (aggregateSubstationPower D b p₂, orthogReduceG p₂ 0, orthogReduceL p₂ 0) ∈
      polyDisaggSet D b W u :=
    ⟨by simp [aggregateSubstationPower_def, orthogReduce_sub_eq],
      by simpa [orthogReduce_sub_eq] using hp₂, orthogReduceG_nonneg p₂ 0,
      orthogReduceL_nonneg p₂ 0⟩
  exact lt_of_le_of_lt (aggPowerLower_le_and_le_aggPowerUpper hbdd hw₁ t).1
    (lt_of_lt_of_le hlt (aggPowerLower_le_and_le_aggPowerUpper hbdd hw₂ t).2)

/-- When the net DER polyhedron `Matrix.matrixPolyhedron W u` is nonempty and bounded, it is
compact, so `aggPowerLower D b W u t` is attained as a genuine minimum over $\mathcal{D}^+$
(matching $\min_{(\mathbf{p}^0, \mathbf{p}^g, \mathbf{p}^\ell) \in \mathcal{D}^+} p^0_t$ on
line 597). -/
theorem exists_mem_orthogDisaggSet_eq_aggPowerLower {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hne : (Matrix.matrixPolyhedron W u).Nonempty)
    (hbdd : Bornology.IsBounded (Matrix.matrixPolyhedron W u)) (t : T_idx) :
    ∃ w ∈ orthogDisaggSet D b W u, w.1 t = aggPowerLower D b W u t := by
  have hcomp : IsCompact (Matrix.matrixPolyhedron W u) :=
    Metric.isCompact_of_isClosed_isBounded (Matrix.isClosed_matrixPolyhedron W u) hbdd
  have hcont : Continuous fun p : n → ℝ ↦ (D *ᵥ p) t + b t := by
    change Continuous fun p : n → ℝ ↦ (∑ j : n, D t j * p j) + b t
    fun_prop
  obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hp_feas : IsCompactDERFeasible W u p :=
    isCompactDERFeasible_iff_mem_matrixPolyhedron.mpr hp_mem
  refine ⟨(aggregateSubstationPower D b p, orthogReduceG p 0, orthogReduceL p 0),
    ⟨by simp [aggregateSubstationPower_def, orthogReduce_sub_eq],
      by simpa [orthogReduce_sub_eq] using hp_feas,
      orthogReduceG_nonneg p 0, orthogReduceL_nonneg p 0,
      isElementwiseOrthogonal_orthogReduce p 0⟩, ?_⟩
  rw [(aggPowerLower_eq_sInf_polyDisaggSet D b W u t).2]
  have hp0_mem : aggregateSubstationPower D b p ∈ feasibleAggregateSet D b W u :=
    mem_feasibleAggregateSet_iff.mpr ⟨p, rfl, hp_feas⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨aggregateSubstationPower D b p t, ⟨_, hp0_mem, rfl⟩⟩ (by
      rintro _ ⟨p0, hp0, rfl⟩
      obtain ⟨q, rfl, hq⟩ := mem_feasibleAggregateSet_iff.mp hp0
      simpa [aggregateSubstationPower_apply] using
        hp_min (isCompactDERFeasible_iff_mem_matrixPolyhedron.mp hq))
  · exact csInf_le (bddBelow_bddAbove_eval_feasibleAggregateSet (D := D) (b := b) hbdd t).1
      ⟨_, hp0_mem, rfl⟩

/-- When the net DER polyhedron `Matrix.matrixPolyhedron W u` is nonempty and bounded, it is
compact, so `aggPowerUpper D b W u t` is attained as a genuine maximum over $\mathcal{D}^+$
(matching $\max_{(\mathbf{p}^0, \mathbf{p}^g, \mathbf{p}^\ell) \in \mathcal{D}^+} p^0_t$ on
line 597). -/
theorem exists_mem_orthogDisaggSet_eq_aggPowerUpper {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hne : (Matrix.matrixPolyhedron W u).Nonempty)
    (hbdd : Bornology.IsBounded (Matrix.matrixPolyhedron W u)) (t : T_idx) :
    ∃ w ∈ orthogDisaggSet D b W u, w.1 t = aggPowerUpper D b W u t := by
  have hcomp : IsCompact (Matrix.matrixPolyhedron W u) :=
    Metric.isCompact_of_isClosed_isBounded (Matrix.isClosed_matrixPolyhedron W u) hbdd
  have hcont : Continuous fun p : n → ℝ ↦ (D *ᵥ p) t + b t := by
    change Continuous fun p : n → ℝ ↦ (∑ j : n, D t j * p j) + b t
    fun_prop
  obtain ⟨p, hp_mem, hp_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hp_feas : IsCompactDERFeasible W u p :=
    isCompactDERFeasible_iff_mem_matrixPolyhedron.mpr hp_mem
  refine ⟨(aggregateSubstationPower D b p, orthogReduceG p 0, orthogReduceL p 0),
    ⟨by simp [aggregateSubstationPower_def, orthogReduce_sub_eq],
      by simpa [orthogReduce_sub_eq] using hp_feas,
      orthogReduceG_nonneg p 0, orthogReduceL_nonneg p 0,
      isElementwiseOrthogonal_orthogReduce p 0⟩, ?_⟩
  rw [(aggPowerUpper_eq_sSup_polyDisaggSet D b W u t).2]
  have hp0_mem : aggregateSubstationPower D b p ∈ feasibleAggregateSet D b W u :=
    mem_feasibleAggregateSet_iff.mpr ⟨p, rfl, hp_feas⟩
  refine le_antisymm ?_ ?_
  · exact le_csSup (bddBelow_bddAbove_eval_feasibleAggregateSet (D := D) (b := b) hbdd t).2
      ⟨_, hp0_mem, rfl⟩
  · exact csSup_le ⟨aggregateSubstationPower D b p t, ⟨_, hp0_mem, rfl⟩⟩ (by
      rintro _ ⟨p0, hp0, rfl⟩
      obtain ⟨q, rfl, hq⟩ := mem_feasibleAggregateSet_iff.mp hp0
      simpa [aggregateSubstationPower_apply] using
        hp_max (isCompactDERFeasible_iff_mem_matrixPolyhedron.mp hq))

/-- The surrogate linear cost curve objective
$f(\mathbf{y}, z) := \mathbf{y}^\top (\bar{\mathbf{p}}^0 + \underline{\mathbf{p}}^0) + 2z$
(Equation (20)). -/
def linearObj {T_idx : Type*} [Fintype T_idx] (pLow pHigh : T_idx → ℝ)
    (y : T_idx → ℝ) (z : ℝ) : ℝ := y ⬝ᵥ (pHigh + pLow) + 2 * z

lemma linearObj_def {T_idx : Type*} [Fintype T_idx] (pLow pHigh : T_idx → ℝ)
    (y : T_idx → ℝ) (z : ℝ) :
    linearObj pLow pHigh y z = y ⬝ᵥ (pHigh + pLow) + 2 * z := by rfl

@[simp, grind =]
lemma linearObj_apply {T_idx : Type*} [Fintype T_idx] (pLow pHigh : T_idx → ℝ)
    (y : T_idx → ℝ) (z : ℝ) :
    linearObj pLow pHigh y z = y ⬝ᵥ (pHigh + pLow) + 2 * z := by rfl

/-- First equality of Equation (19) for the iterated box-volume integral of `linearCostCurve`:
$$\int_{\underline{\mathbf{p}}^0}^{\bar{\mathbf{p}}^0} (\mathbf{y}^\top \mathbf{p}^0 + z)\,
  \mathrm{d}\mathbf{p}^0 =
  \frac{1}{2} \sum_{i \in \mathcal{T}} y_i ((\bar{p}^0_i)^2 - (\underline{p}^0_i)^2)
  \prod_{k \ne i} (\bar{p}^0_k - \underline{p}^0_k) +
  z \prod_{k \in \mathcal{T}} (\bar{p}^0_k - \underline{p}^0_k).$$ -/
theorem iteratedBoxIntegral_linearCostCurve_eq_sum {T : ℕ} (pLow pHigh : Fin T → ℝ)
    (y : Fin T → ℝ) (z : ℝ) :
    iteratedBoxIntegral pLow pHigh (linearCostCurve y z) =
      (1 / 2 : ℝ) *
        (∑ i : Fin T,
          y i * ((pHigh i) ^ 2 - (pLow i) ^ 2) *
            ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k)) +
        z * ∏ k : Fin T, (pHigh k - pLow k) := by
  have hlin : linearCostCurve y z = fun p : Fin T → ℝ ↦ (∑ i : Fin T, y i * p i) + z := by
    ext p; simp [linearCostCurve, dotProduct, mul_comm]
  have hcont_sum : Continuous (fun p : Fin T → ℝ ↦ ∑ i : Fin T, y i * p i) := by fun_prop
  rw [hlin, iteratedBoxIntegral_add pLow pHigh hcont_sum continuous_const,
    iteratedBoxIntegral_const,
    iteratedBoxIntegral_finset_sum pLow pHigh Finset.univ (fun i p ↦ y i * p i)
      (fun i _ ↦ continuous_const.mul (continuous_apply i))]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedBoxIntegral_const_mul, iteratedBoxIntegral_coord]; ring

/-- Second equality of Equation (19) reducing box-volume integration to `linearObj`:
$$\int_{\underline{\mathbf{p}}^0}^{\bar{\mathbf{p}}^0} (\mathbf{y}^\top \mathbf{p}^0 + z)\,
  \mathrm{d}\mathbf{p}^0 =
  \frac{1}{2} \left(\prod_{k \in \mathcal{T}} (\bar{p}^0_k - \underline{p}^0_k)\right)
  f(\mathbf{y}, z).$$ -/
theorem iteratedBoxIntegral_linearCostCurve_eq {T : ℕ} (pLow pHigh : Fin T → ℝ)
    (y : Fin T → ℝ) (z : ℝ) :
    iteratedBoxIntegral pLow pHigh (linearCostCurve y z) =
      (1 / 2 : ℝ) * boxVolume pLow pHigh * linearObj pLow pHigh y z := by
  rw [iteratedBoxIntegral_linearCostCurve_eq_sum, boxVolume_def, linearObj_def]
  have hsum :
      (∑ i : Fin T,
        y i * ((pHigh i) ^ 2 - (pLow i) ^ 2) *
          ∏ k ∈ Finset.univ.erase i, (pHigh k - pLow k)) =
      (∏ k : Fin T, (pHigh k - pLow k)) * (y ⬝ᵥ (pHigh + pLow)) := by
    simp only [dotProduct, Pi.add_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ pHigh k - pLow k) (Finset.mem_univ i)]
    ring
  rw [hsum]; ring

/-- When $\underline{p}^0_k < \bar{p}^0_k$ for all $k$, comparing the box-volume integrals of two
linear cost curves is equivalent to comparing their surrogate linear objectives `linearObj`. -/
theorem iteratedBoxIntegral_linearCostCurve_le_iff {T : ℕ} {pLow pHigh : Fin T → ℝ}
    (hbox : ∀ k, pLow k < pHigh k) (y₁ : Fin T → ℝ) (z₁ : ℝ) (y₂ : Fin T → ℝ) (z₂ : ℝ) :
    iteratedBoxIntegral pLow pHigh (linearCostCurve y₁ z₁) ≤
        iteratedBoxIntegral pLow pHigh (linearCostCurve y₂ z₂) ↔
      linearObj pLow pHigh y₁ z₁ ≤ linearObj pLow pHigh y₂ z₂ := by
  rw [iteratedBoxIntegral_linearCostCurve_eq, iteratedBoxIntegral_linearCostCurve_eq]
  exact mul_le_mul_iff_right₀ (mul_pos (by norm_num) (boxVolume_pos hbox))

end Papers.arxiv_2207_12685
