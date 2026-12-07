module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Wilming, "Correlations in typicality
   and an affirmative solution to the exact catalytic entropy conjecture", arXiv:2205.08915
   (v1), https://arxiv.org/abs/2205.08915, DOI: https://doi.org/10.22331/q-2022-11-10-858.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08915.ClassicalMajorization

/-!
# Classical Marginals, Gibbs' Inequality, and Subadditivity of Shannon and Hartley Entropies

This module formalizes bipartite and multipartite marginals, classical mutual information, Gibbs'
inequality with exact equality characterization, bipartite and multipartite subadditivity of base-2
Shannon entropy with independence equality characterization, and support-rank subadditivity from
Henrik Wilming, *"Correlations in typicality and an affirmative solution to the exact catalytic
entropy conjecture"*, `arXiv:2205.08915v2`.

## Main declarations

* `Papers.arxiv_2205_08915.tensorVec`, `Papers.arxiv_2205_08915.marginalRight`,
  `Papers.arxiv_2205_08915.marginalLeft`, `Papers.arxiv_2205_08915.classicalMutualInfo`,
  `Papers.arxiv_2205_08915.piVec`, `Papers.arxiv_2205_08915.piMarginal`
* `Papers.arxiv_2205_08915.gibbs_inequality`, `Papers.arxiv_2205_08915.gibbs_eq_iff`
* `Papers.arxiv_2205_08915.shannonEntropyBase2_tensorVec`,
  `Papers.arxiv_2205_08915.shannonEntropyBase2_piVec`,
  `Papers.arxiv_2205_08915.shannonEntropyBase2_subadditive_bipartite`,
  `Papers.arxiv_2205_08915.shannonEntropyBase2_eq_add_marginals_iff`,
  `Papers.arxiv_2205_08915.shannonEntropyBase2_subadditive_piMarginal`,
  `Papers.arxiv_2205_08915.shannonEntropyBase2_eq_sum_piMarginal_iff`
* `Papers.arxiv_2205_08915.vecRank_le_mul_marginals`,
  `Papers.arxiv_2205_08915.vecRank_le_prod_piMarginal`

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v2`):

* Lines 203–210 (`\label{thm:classical}` bipartite marginalization):
  `tensorVec`, `marginalLeft`, `marginalRight`, `piVec`, `piMarginal`.
* Line 220 (mutual information between catalyst and system): `classicalMutualInfo`.
* Lines 311–320 (`\label{eq:mutual_info}` and rank subadditivity):
  `shannonEntropyBase2_subadditive_bipartite`, `shannonEntropyBase2_eq_add_marginals_iff`,
  `shannonEntropyBase2_subadditive_piMarginal`, `shannonEntropyBase2_eq_sum_piMarginal_iff`,
  `vecRank_le_mul_marginals`, `vecRank_le_prod_piMarginal`.

## Formalization Notes

None.
-/

public section

open Finset Function InformationTheory ProbabilityTheory

namespace Papers.arxiv_2205_08915

section MarginalsAndSubadditivity

variable {α β γ : Type*}

/-- The tensor-product distribution `p ⊗ q` on `α × β`, defined by `(p ⊗ q)(a, b) = p a * q b`. -/
def tensorVec (p : α → ℝ) (q : β → ℝ) : α × β → ℝ := fun x ↦ p x.1 * q x.2

/-- Definitional expansion of `tensorVec`. -/
theorem tensorVec_def (p : α → ℝ) (q : β → ℝ) :
    tensorVec p q = fun x ↦ p x.1 * q x.2 := by rfl

/-- Evaluation of `tensorVec`. -/
@[simp]
theorem tensorVec_apply (p : α → ℝ) (q : β → ℝ) (x : α × β) :
    tensorVec p q x = p x.1 * q x.2 := by rfl

/-- The first-factor marginal `Tr₂[r]` on `α`, obtained by summing over `β`. -/
def marginalRight [Fintype β] (r : α × β → ℝ) : α → ℝ := fun a ↦ ∑ b : β, r (a, b)

/-- Definitional expansion of `marginalRight`. -/
theorem marginalRight_def [Fintype β] (r : α × β → ℝ) :
    marginalRight r = fun a ↦ ∑ b : β, r (a, b) := by rfl

/-- Evaluation of `marginalRight`. -/
@[simp]
theorem marginalRight_apply [Fintype β] (r : α × β → ℝ) (a : α) :
    marginalRight r a = ∑ b : β, r (a, b) := by rfl

/-- The second-factor marginal `Tr₁[r]` on `β`, obtained by summing over `α`. -/
def marginalLeft [Fintype α] (r : α × β → ℝ) : β → ℝ := fun b ↦ ∑ a : α, r (a, b)

/-- Definitional expansion of `marginalLeft`. -/
theorem marginalLeft_def [Fintype α] (r : α × β → ℝ) :
    marginalLeft r = fun b ↦ ∑ a : α, r (a, b) := by rfl

/-- Evaluation of `marginalLeft`. -/
@[simp]
theorem marginalLeft_apply [Fintype α] (r : α × β → ℝ) (b : β) :
    marginalLeft r b = ∑ a : α, r (a, b) := by rfl

/-- Classical bipartite mutual information in base 2:
`I(A : B)_r = H(Tr₂[r]) + H(Tr₁[r]) - H(r)`. -/
noncomputable def classicalMutualInfo [Fintype α] [Fintype β] (r : α × β → ℝ) : ℝ :=
  shannonEntropyBase2 (marginalRight r) + shannonEntropyBase2 (marginalLeft r) -
    shannonEntropyBase2 r

/-- Definitional expansion of `classicalMutualInfo`. -/
theorem classicalMutualInfo_def [Fintype α] [Fintype β] (r : α × β → ℝ) :
    classicalMutualInfo r =
      shannonEntropyBase2 (marginalRight r) + shannonEntropyBase2 (marginalLeft r) -
        shannonEntropyBase2 r := by rfl

/-- The `n`-fold tensor-power distribution `p^{⊗ n}` on `Fin n → α`. -/
def piVec {n : ℕ} (p : α → ℝ) : (Fin n → α) → ℝ := fun ω ↦ ∏ i : Fin n, p (ω i)

/-- Definitional expansion of `piVec`. -/
theorem piVec_def {n : ℕ} (p : α → ℝ) :
    piVec p = fun ω : Fin n → α ↦ ∏ i : Fin n, p (ω i) := by rfl

/-- Evaluation of `piVec`. -/
@[simp]
theorem piVec_apply {n : ℕ} (p : α → ℝ) (ω : Fin n → α) :
    piVec p ω = ∏ i : Fin n, p (ω i) := by rfl

/-- The `i`-th one-body marginal `Tr_{{1,...,n} \ i}[P]` of an `n`-partite distribution
`P : (Fin n → α) → ℝ`. -/
def piMarginal [Fintype α] [DecidableEq α] {n : ℕ} (i : Fin n) (P : (Fin n → α) → ℝ) : α → ℝ :=
  fun a ↦ ∑ ω : Fin n → α, if ω i = a then P ω else 0

/-- Definitional expansion of `piMarginal`. -/
theorem piMarginal_def [Fintype α] [DecidableEq α] {n : ℕ} (i : Fin n)
    (P : (Fin n → α) → ℝ) :
    piMarginal i P = fun a ↦ ∑ ω : Fin n → α, if ω i = a then P ω else 0 := by rfl

/-- Evaluation of `piMarginal`. -/
@[simp]
theorem piMarginal_apply [Fintype α] [DecidableEq α] {n : ℕ} (i : Fin n)
    (P : (Fin n → α) → ℝ) (a : α) :
    piMarginal i P a = ∑ ω : Fin n → α, if ω i = a then P ω else 0 := by rfl

/-- Expectation of a single-site function `g : α → ℝ` against `piMarginal i P` equals expectation
of `ω ↦ g (ω i)` against `P`. -/
theorem sum_piMarginal_mul [Fintype α] [DecidableEq α] {n : ℕ} (i : Fin n)
    (P : (Fin n → α) → ℝ) (g : α → ℝ) :
    ∑ a : α, piMarginal i P a * g a = ∑ ω : Fin n → α, P ω * g (ω i) := by
  simp only [piMarginal_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun ω _ ↦ by simp [ite_mul]

/-- The total coordinate sum of `piMarginal i P` equals that of `P`. -/
theorem sum_piMarginal [Fintype α] [DecidableEq α] {n : ℕ} (i : Fin n)
    (P : (Fin n → α) → ℝ) : ∑ a : α, piMarginal i P a = ∑ ω : Fin n → α, P ω := by
  simpa using sum_piMarginal_mul i P (fun _ ↦ 1)

/-- Product-of-sums identity on `Fin n → α`. -/
theorem sum_prod_pi [Fintype α] {n : ℕ} (q : Fin n → α → ℝ) :
    (∑ ω : Fin n → α, ∏ i : Fin n, q i (ω i)) = ∏ i : Fin n, ∑ a : α, q i a :=
  (Fintype.prod_sum q).symm

/-- The tensor product of two probability distributions is a probability distribution. -/
theorem isProbDist_tensorVec [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) : IsProbDist (tensorVec p q) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ mul_nonneg (hp.nonneg x.1) (hq.nonneg x.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [tensorVec_apply, ← mul_sum, hp.sum_eq_one, hq.sum_eq_one, mul_one]

/-- The right-marginal of a bipartite probability distribution is a probability distribution. -/
theorem isProbDist_marginalRight [Fintype α] [Fintype β] {r : α × β → ℝ} (hr : IsProbDist r) :
    IsProbDist (marginalRight r) := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun a ↦ sum_nonneg fun b _ ↦ hr.nonneg (a, b),
    by simp only [marginalRight_apply, ← Fintype.sum_prod_type, hr.sum_eq_one]⟩

/-- The left-marginal of a bipartite probability distribution is a probability distribution. -/
theorem isProbDist_marginalLeft [Fintype α] [Fintype β] {r : α × β → ℝ} (hr : IsProbDist r) :
    IsProbDist (marginalLeft r) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun b ↦ sum_nonneg fun a _ ↦ hr.nonneg (a, b), ?_⟩
  simp only [marginalLeft_apply]
  rw [sum_comm, ← Fintype.sum_prod_type]
  exact hr.sum_eq_one

/-- Any independent product of site probability distributions `q i : α → ℝ` is a probability
distribution on `Fin n → α`. -/
theorem isProbDist_prod_pi [Fintype α] {n : ℕ} {q : Fin n → α → ℝ}
    (hq : ∀ i : Fin n, IsProbDist (q i)) :
    IsProbDist (fun ω : Fin n → α ↦ ∏ i : Fin n, q i (ω i)) := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun ω ↦ prod_nonneg fun i _ ↦ (hq i).nonneg (ω i),
    by rw [sum_prod_pi]; exact prod_eq_one fun i _ ↦ (hq i).sum_eq_one⟩

/-- The `n`-fold tensor power `piVec p` of a probability distribution `p` is a probability
distribution. -/
theorem isProbDist_piVec [Fintype α] {n : ℕ} {p : α → ℝ} (hp : IsProbDist p) :
    IsProbDist (piVec (n := n) p) :=
  isProbDist_prod_pi fun _ ↦ hp

/-- Every one-body marginal `piMarginal i P` of a multipartite probability distribution `P` is a
probability distribution. -/
theorem isProbDist_piMarginal [Fintype α] [DecidableEq α] {n : ℕ} {P : (Fin n → α) → ℝ}
    (hP : IsProbDist P) (i : Fin n) : IsProbDist (piMarginal i P) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun a ↦ sum_nonneg fun ω _ ↦ ?_, (sum_piMarginal i P).trans hP.sum_eq_one⟩
  split_ifs
  · exact hP.nonneg ω
  · exact le_rfl

/-- Marginalizing the second factor of `tensorVec p q` when `IsProbDist q` recovers `p`. -/
theorem marginalRight_tensorVec [Fintype β] (p : α → ℝ) {q : β → ℝ} (hq : IsProbDist q) :
    marginalRight (tensorVec p q) = p := by
  ext a
  simp [marginalRight, tensorVec, ← mul_sum, hq.sum_eq_one]

/-- Marginalizing the first factor of `tensorVec p q` when `IsProbDist p` recovers `q`. -/
theorem marginalLeft_tensorVec [Fintype α] {p : α → ℝ} (hp : IsProbDist p) (q : β → ℝ) :
    marginalLeft (tensorVec p q) = q := by
  ext b
  simp [marginalLeft, tensorVec, ← sum_mul, hp.sum_eq_one]

/-- Each one-body marginal of an independent product `ω ↦ ∏ j, q j (ω j)` of probability
distributions recovers `q i`. -/
theorem piMarginal_prod_pi [Fintype α] [DecidableEq α] {n : ℕ} {q : Fin n → α → ℝ}
    (hq : ∀ j : Fin n, IsProbDist (q j)) (i : Fin n) :
    piMarginal i (fun ω : Fin n → α ↦ ∏ j : Fin n, q j (ω j)) = q i := by
  ext a
  simp only [piMarginal_apply]
  let f : Fin n → α → ℝ := fun j x ↦ if j = i then (if x = a then q j x else 0) else q j x
  have hprod : ∀ ω : Fin n → α,
      (if ω i = a then ∏ j : Fin n, q j (ω j) else 0) = ∏ j : Fin n, f j (ω j) := fun ω ↦ by
    by_cases h : ω i = a
    · simp only [h, ↓reduceIte]
      refine prod_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i <;> simp [f, hji, h]
    · simp only [h, ↓reduceIte]
      exact (prod_eq_zero (mem_univ i) (by simp [f, h])).symm
  simp_rw [hprod, sum_prod_pi]
  have hfactor : ∀ j : Fin n, (∑ x : α, f j x) = if j = i then q i a else 1 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [f]
    · simp [f, hji, (hq j).sum_eq_one]
  simp [hfactor]

/-- Every one-body marginal of `piVec p` for `IsProbDist p` equals `p`. -/
theorem piMarginal_piVec [Fintype α] [DecidableEq α] {n : ℕ} {p : α → ℝ}
    (hp : IsProbDist p) (i : Fin n) : piMarginal i (piVec (n := n) p) = p :=
  piMarginal_prod_pi (fun _ ↦ hp) i

/-- If a nonnegative bipartite tuple `r` has `r (a, b) ≠ 0`, then `marginalRight r a ≠ 0`. -/
theorem marginalRight_ne_zero_of_ne_zero [Fintype β] {r : α × β → ℝ}
    (hr : ∀ x, 0 ≤ r x) {a : α} {b : β} (hab : r (a, b) ≠ 0) : marginalRight r a ≠ 0 :=
  ((lt_of_le_of_ne (hr (a, b)) (Ne.symm hab)).trans_le
    (single_le_sum (fun b' _ ↦ hr (a, b')) (mem_univ b))).ne'

/-- If a nonnegative bipartite tuple `r` has `r (a, b) ≠ 0`, then `marginalLeft r b ≠ 0`. -/
theorem marginalLeft_ne_zero_of_ne_zero [Fintype α] {r : α × β → ℝ}
    (hr : ∀ x, 0 ≤ r x) {a : α} {b : β} (hab : r (a, b) ≠ 0) : marginalLeft r b ≠ 0 :=
  ((lt_of_le_of_ne (hr (a, b)) (Ne.symm hab)).trans_le
    (single_le_sum (fun a' _ ↦ hr (a', b)) (mem_univ a))).ne'

/-- If a nonnegative multipartite tuple `P` has `P ω ≠ 0`, then `piMarginal i P (ω i) ≠ 0` for
every coordinate `i : Fin n`. -/
theorem piMarginal_ne_zero_of_ne_zero [Fintype α] [DecidableEq α] {n : ℕ}
    {P : (Fin n → α) → ℝ} (hP : ∀ ω, 0 ≤ P ω) {ω : Fin n → α} (hω : P ω ≠ 0) (i : Fin n) :
    piMarginal i P (ω i) ≠ 0 := by
  have hpos : 0 < P ω := lt_of_le_of_ne (hP ω) (Ne.symm hω)
  have hle : P ω ≤ piMarginal i P (ω i) := by
    simpa using single_le_sum (f := fun ω' : Fin n → α ↦ if ω' i = ω i then P ω' else 0)
      (fun ω' _ ↦ by split_ifs <;> [exact hP ω'; exact le_rfl]) (mem_univ ω)
  exact (hpos.trans_le hle).ne'

private lemma negMulLog_add_mul_log_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u ≠ 0 → v ≠ 0) : Real.negMulLog u + u * Real.log v ≤ v - u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simpa [Real.negMulLog] using hv
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (huv hu0))
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)) hu
    have h_lhs : Real.negMulLog u + u * Real.log v = u * Real.log (v / u) := by
      rw [Real.negMulLog, Real.log_div hv_pos.ne' hu0]
      ring
    have h_rhs : u * (v / u - 1) = v - u := by
      rw [mul_sub, mul_one, mul_div_cancel₀ v hu0]
    linarith

private lemma negMulLog_add_mul_log_eq_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u ≠ 0 → v ≠ 0) : Real.negMulLog u + u * Real.log v = v - u ↔ u = v := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [Real.negMulLog, eq_comm]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (huv hu0))
    have h_lhs : Real.negMulLog u + u * Real.log v = u * Real.log (v / u) := by
      rw [Real.negMulLog, Real.log_div hv_pos.ne' hu0]
      ring
    have h_rhs : v - u = u * (v / u - 1) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ v hu0]
    have hlog_eq : Real.log (v / u) = v / u - 1 ↔ v / u = 1 :=
      ⟨fun h ↦ by_contra fun hne ↦ (Real.log_lt_sub_one_of_pos (div_pos hv_pos hu_pos) hne).ne h,
       fun h ↦ by simp [h]⟩
    rw [h_lhs, h_rhs, mul_right_inj' hu0, hlog_eq, div_eq_one_iff_eq hu0, eq_comm]

/-- Gibbs' inequality (in nats): for probability distributions `r, s : γ → ℝ` with
`∀ x, r x ≠ 0 → s x ≠ 0`, `finiteShannonEntropy r ≤ ∑ x, (- r x * Real.log (s x))`. -/
theorem gibbs_inequality [Fintype γ] {r s : γ → ℝ} (hr : IsProbDist r) (hs : IsProbDist s)
    (hsupp : ∀ x, r x ≠ 0 → s x ≠ 0) :
    finiteShannonEntropy r ≤ ∑ x : γ, (- r x * Real.log (s x)) := by
  have hsum : ∑ x : γ, (Real.negMulLog (r x) + r x * Real.log (s x)) ≤ ∑ x : γ, (s x - r x) :=
    sum_le_sum fun x _ ↦ negMulLog_add_mul_log_le (hr.nonneg x) (hs.nonneg x) (hsupp x)
  rw [sum_add_distrib, sum_sub_distrib, hs.sum_eq_one, hr.sum_eq_one, sub_self] at hsum
  have hneg : (∑ x : γ, (- r x * Real.log (s x))) = - ∑ x : γ, r x * Real.log (s x) := by
    simp [neg_mul, sum_neg_distrib]
  rw [finiteShannonEntropy_eq_sum_negMulLog]
  linarith

/-- Equality characterization in Gibbs' inequality: for probability distributions `r, s : γ → ℝ`
with `∀ x, r x ≠ 0 → s x ≠ 0`, `finiteShannonEntropy r = ∑ x, (- r x * Real.log (s x))` iff
`r = s`. -/
theorem gibbs_eq_iff [Fintype γ] {r s : γ → ℝ} (hr : IsProbDist r) (hs : IsProbDist s)
    (hsupp : ∀ x, r x ≠ 0 → s x ≠ 0) :
    finiteShannonEntropy r = ∑ x : γ, (- r x * Real.log (s x)) ↔ r = s := by
  have hneg : (∑ x : γ, (- r x * Real.log (s x))) = - ∑ x : γ, r x * Real.log (s x) := by
    simp [neg_mul, sum_neg_distrib]
  have h_sum_diff : ∑ x : γ, (s x - r x) = 0 := by
    rw [sum_sub_distrib, hs.sum_eq_one, hr.sum_eq_one, sub_self]
  have h_eq_sum : (finiteShannonEntropy r = ∑ x : γ, (- r x * Real.log (s x))) ↔
      ∑ x : γ, (Real.negMulLog (r x) + r x * Real.log (s x)) = ∑ x : γ, (s x - r x) := by
    rw [finiteShannonEntropy_eq_sum_negMulLog, hneg, sum_add_distrib, h_sum_diff]
    constructor <;> intro h <;> linarith
  rw [h_eq_sum, sum_eq_sum_iff_of_le fun x _ ↦
    negMulLog_add_mul_log_le (hr.nonneg x) (hs.nonneg x) (hsupp x)]
  simp only [mem_univ, forall_true_left,
    negMulLog_add_mul_log_eq_iff (hr.nonneg _) (hs.nonneg _) (hsupp _)]
  exact funext_iff.symm

private lemma sum_neg_mul_log_tensorVec_marginals [Fintype α] [Fintype β] {r : α × β → ℝ}
    (hr : IsProbDist r) :
    (∑ x : α × β, (- r x * Real.log (tensorVec (marginalRight r) (marginalLeft r) x))) =
      finiteShannonEntropy (marginalRight r) + finiteShannonEntropy (marginalLeft r) := by
  have hterm : ∀ x : α × β,
      - r x * Real.log (tensorVec (marginalRight r) (marginalLeft r) x) =
        (- r x * Real.log (marginalRight r x.1)) + (- r x * Real.log (marginalLeft r x.2)) := by
    rintro ⟨a, b⟩
    rcases eq_or_ne (r (a, b)) 0 with h0 | hne
    · simp [h0]
    · simp only [tensorVec_apply, Real.log_mul (marginalRight_ne_zero_of_ne_zero hr.nonneg hne)
        (marginalLeft_ne_zero_of_ne_zero hr.nonneg hne)]
      ring
  simp_rw [hterm, sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type, finiteShannonEntropy_eq_sum_negMulLog]
    simp only [Real.negMulLog, marginalRight_apply, neg_mul, sum_neg_distrib, ← sum_mul]
  · rw [Fintype.sum_prod_type_right, finiteShannonEntropy_eq_sum_negMulLog]
    simp only [Real.negMulLog, marginalLeft_apply, neg_mul, sum_neg_distrib, ← sum_mul]

/-- Bipartite subadditivity of base-2 Shannon entropy: for any bipartite probability distribution
`r : α × β → ℝ`,
`shannonEntropyBase2 r ≤ shannonEntropyBase2 (marginalRight r) +
  shannonEntropyBase2 (marginalLeft r)`. -/
theorem shannonEntropyBase2_subadditive_bipartite [Fintype α] [Fintype β] {r : α × β → ℝ}
    (hr : IsProbDist r) :
    shannonEntropyBase2 r ≤
      shannonEntropyBase2 (marginalRight r) + shannonEntropyBase2 (marginalLeft r) := by
  simp only [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_nonneg one_le_two))
  rw [← sum_neg_mul_log_tensorVec_marginals hr]
  exact gibbs_inequality hr (isProbDist_tensorVec (isProbDist_marginalRight hr)
    (isProbDist_marginalLeft hr)) fun ⟨a, b⟩ hne ↦
      mul_ne_zero (marginalRight_ne_zero_of_ne_zero hr.nonneg hne)
        (marginalLeft_ne_zero_of_ne_zero hr.nonneg hne)

/-- Classical mutual information is nonnegative on any bipartite probability distribution. -/
theorem classicalMutualInfo_nonneg [Fintype α] [Fintype β] {r : α × β → ℝ}
    (hr : IsProbDist r) : 0 ≤ classicalMutualInfo r := by
  rw [classicalMutualInfo_def]
  exact sub_nonneg.mpr (shannonEntropyBase2_subadditive_bipartite hr)

/-- Bipartite subadditivity equality characterization for base-2 Shannon entropy:
`shannonEntropyBase2 r = shannonEntropyBase2 (marginalRight r) +
  shannonEntropyBase2 (marginalLeft r)` iff `r = tensorVec (marginalRight r) (marginalLeft r)`. -/
theorem shannonEntropyBase2_eq_add_marginals_iff [Fintype α] [Fintype β] {r : α × β → ℝ}
    (hr : IsProbDist r) :
    shannonEntropyBase2 r =
      shannonEntropyBase2 (marginalRight r) + shannonEntropyBase2 (marginalLeft r) ↔
      r = tensorVec (marginalRight r) (marginalLeft r) := by
  have hlog2 : (Real.log 2)⁻¹ ≠ 0 := inv_ne_zero (Real.log_pos one_lt_two).ne'
  simp only [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy, ← mul_add,
    mul_right_inj' hlog2, ← sum_neg_mul_log_tensorVec_marginals hr]
  exact gibbs_eq_iff hr (isProbDist_tensorVec (isProbDist_marginalRight hr)
    (isProbDist_marginalLeft hr)) fun ⟨a, b⟩ hne ↦
      mul_ne_zero (marginalRight_ne_zero_of_ne_zero hr.nonneg hne)
        (marginalLeft_ne_zero_of_ne_zero hr.nonneg hne)

/-- Additivity of base-2 Shannon entropy on product distributions:
`shannonEntropyBase2 (tensorVec p q) = shannonEntropyBase2 p + shannonEntropyBase2 q`. -/
theorem shannonEntropyBase2_tensorVec [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    shannonEntropyBase2 (tensorVec p q) = shannonEntropyBase2 p + shannonEntropyBase2 q := by
  simpa [marginalRight_tensorVec p hq, marginalLeft_tensorVec hp q] using
    (shannonEntropyBase2_eq_add_marginals_iff (isProbDist_tensorVec hp hq)).mpr

private lemma sum_neg_mul_log_prod_piMarginal [Fintype α] [DecidableEq α] {n : ℕ}
    {P : (Fin n → α) → ℝ} (hP : IsProbDist P) :
    (∑ ω : Fin n → α, (- P ω * Real.log (∏ i : Fin n, piMarginal i P (ω i)))) =
      ∑ i : Fin n, finiteShannonEntropy (piMarginal i P) := by
  have hterm : ∀ ω : Fin n → α,
      - P ω * Real.log (∏ i : Fin n, piMarginal i P (ω i)) =
        ∑ i : Fin n, (- P ω * Real.log (piMarginal i P (ω i))) := fun ω ↦ by
    rcases eq_or_ne (P ω) 0 with h0 | hne
    · simp [h0]
    · rw [Real.log_prod fun i _ ↦ piMarginal_ne_zero_of_ne_zero hP.nonneg hne i, mul_sum]
  simp_rw [hterm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have hmul := sum_piMarginal_mul i P (fun a ↦ Real.log (piMarginal i P a))
  rw [finiteShannonEntropy_eq_sum_negMulLog]
  simp only [Real.negMulLog, neg_mul, sum_neg_distrib, hmul]

/-- Multipartite subadditivity of base-2 Shannon entropy: for any `n`-partite probability
distribution `P : (Fin n → α) → ℝ`,
`shannonEntropyBase2 P ≤ ∑ i : Fin n, shannonEntropyBase2 (piMarginal i P)`. -/
theorem shannonEntropyBase2_subadditive_piMarginal [Fintype α] [DecidableEq α] {n : ℕ}
    {P : (Fin n → α) → ℝ} (hP : IsProbDist P) :
    shannonEntropyBase2 P ≤ ∑ i : Fin n, shannonEntropyBase2 (piMarginal i P) := by
  simp only [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_nonneg one_le_two))
  rw [← sum_neg_mul_log_prod_piMarginal hP]
  exact gibbs_inequality hP (isProbDist_prod_pi fun i ↦ isProbDist_piMarginal hP i) fun ω hne ↦
    prod_ne_zero_iff.mpr fun i _ ↦ piMarginal_ne_zero_of_ne_zero hP.nonneg hne i

/-- Multipartite subadditivity equality characterization for base-2 Shannon entropy:
`shannonEntropyBase2 P = ∑ i : Fin n, shannonEntropyBase2 (piMarginal i P)` iff
`P = fun ω ↦ ∏ i : Fin n, piMarginal i P (ω i)`. -/
theorem shannonEntropyBase2_eq_sum_piMarginal_iff [Fintype α] [DecidableEq α] {n : ℕ}
    {P : (Fin n → α) → ℝ} (hP : IsProbDist P) :
    shannonEntropyBase2 P = ∑ i : Fin n, shannonEntropyBase2 (piMarginal i P) ↔
      P = fun ω ↦ ∏ i : Fin n, piMarginal i P (ω i) := by
  have hlog2 : (Real.log 2)⁻¹ ≠ 0 := inv_ne_zero (Real.log_pos one_lt_two).ne'
  simp only [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy, ← mul_sum,
    mul_right_inj' hlog2, ← sum_neg_mul_log_prod_piMarginal hP]
  exact gibbs_eq_iff hP (isProbDist_prod_pi fun i ↦ isProbDist_piMarginal hP i) fun ω hne ↦
    prod_ne_zero_iff.mpr fun i _ ↦ piMarginal_ne_zero_of_ne_zero hP.nonneg hne i

/-- If every one-body marginal of `P` equals `p'`, then
`shannonEntropyBase2 P ≤ n * shannonEntropyBase2 p'`. -/
theorem shannonEntropyBase2_le_mul_of_piMarginal_eq [Fintype α] [DecidableEq α] {n : ℕ}
    {P : (Fin n → α) → ℝ} {p' : α → ℝ} (hP : IsProbDist P)
    (hmarg : ∀ i : Fin n, piMarginal i P = p') :
    shannonEntropyBase2 P ≤ (n : ℝ) * shannonEntropyBase2 p' := by
  have hle := shannonEntropyBase2_subadditive_piMarginal hP
  simp only [hmarg, sum_const, card_fin, nsmul_eq_mul] at hle
  exact hle

/-- If every one-body marginal of `P` equals `p'`, then
`shannonEntropyBase2 P = n * shannonEntropyBase2 p'` iff `P = piVec p'`. -/
theorem shannonEntropyBase2_eq_mul_iff_eq_piVec_of_piMarginal_eq [Fintype α] [DecidableEq α]
    {n : ℕ} {P : (Fin n → α) → ℝ} {p' : α → ℝ} (hP : IsProbDist P)
    (hmarg : ∀ i : Fin n, piMarginal i P = p') :
    shannonEntropyBase2 P = (n : ℝ) * shannonEntropyBase2 p' ↔ P = piVec p' := by
  have hiff := shannonEntropyBase2_eq_sum_piMarginal_iff hP
  simp only [hmarg, sum_const, card_fin, nsmul_eq_mul] at hiff
  rwa [← piVec_def] at hiff

/-- Additivity of base-2 Shannon entropy on `n`-fold tensor powers:
`shannonEntropyBase2 (piVec p) = n * shannonEntropyBase2 p`. -/
theorem shannonEntropyBase2_piVec [Fintype α] {n : ℕ} {p : α → ℝ} (hp : IsProbDist p) :
    shannonEntropyBase2 (piVec (n := n) p) = (n : ℝ) * shannonEntropyBase2 p := by
  classical
  exact (shannonEntropyBase2_eq_mul_iff_eq_piVec_of_piMarginal_eq
    (isProbDist_piVec (n := n) hp) (piMarginal_piVec hp)).mpr rfl

/-- Support rank is multiplicative under `tensorVec`:
`vecRank (tensorVec p q) = vecRank p * vecRank q`. -/
@[simp]
theorem vecRank_tensorVec [Fintype α] [Fintype β] (p : α → ℝ) (q : β → ℝ) :
    vecRank (tensorVec p q) = vecRank p * vecRank q := by
  classical
  rw [vecRank_eq_card_filter, vecRank_eq_card_filter, vecRank_eq_card_filter, ← card_product]
  congr 1
  ext ⟨a, b⟩
  simp [tensorVec]

/-- Support rank on `n`-fold tensor powers satisfies `vecRank (piVec p) = (vecRank p) ^ n`. -/
@[simp]
theorem vecRank_piVec [Fintype α] {n : ℕ} (p : α → ℝ) :
    vecRank (piVec (n := n) p) = (vecRank p) ^ n := by
  classical
  rw [vecRank_eq_card_filter, vecRank_eq_card_filter]
  have hset : (univ.filter fun ω : Fin n → α ↦ piVec p ω ≠ 0) =
      Fintype.piFinset (fun _ : Fin n ↦ univ.filter fun a : α ↦ p a ≠ 0) := by
    ext ω
    simp [piVec, prod_ne_zero_iff]
  rw [hset, Fintype.card_piFinset, prod_const, card_fin]

/-- Bipartite support-rank subadditivity: for any nonnegative bipartite tuple `r : α × β → ℝ`,
`vecRank r ≤ vecRank (marginalRight r) * vecRank (marginalLeft r)`. -/
theorem vecRank_le_mul_marginals [Fintype α] [Fintype β] {r : α × β → ℝ} (hr : ∀ x, 0 ≤ r x) :
    vecRank r ≤ vecRank (marginalRight r) * vecRank (marginalLeft r) := by
  classical
  rw [vecRank_eq_card_filter, vecRank_eq_card_filter, vecRank_eq_card_filter, ← card_product]
  refine card_le_card fun ⟨a, b⟩ hab ↦ ?_
  simp only [mem_filter, mem_univ, true_and, mem_product] at hab ⊢
  exact ⟨marginalRight_ne_zero_of_ne_zero hr hab, marginalLeft_ne_zero_of_ne_zero hr hab⟩

/-- Multipartite support-rank subadditivity: for any nonnegative `n`-partite tuple
`P : (Fin n → α) → ℝ`, `vecRank P ≤ ∏ i : Fin n, vecRank (piMarginal i P)`. -/
theorem vecRank_le_prod_piMarginal [Fintype α] [DecidableEq α] {n : ℕ}
    {P : (Fin n → α) → ℝ} (hP : ∀ ω, 0 ≤ P ω) :
    vecRank P ≤ ∏ i : Fin n, vecRank (piMarginal i P) := by
  classical
  rw [vecRank_eq_card_filter]
  simp_rw [vecRank_eq_card_filter]
  rw [← Fintype.card_piFinset]
  refine card_le_card fun ω hω ↦ ?_
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset] at hω ⊢
  exact fun i ↦ piMarginal_ne_zero_of_ne_zero hP hω i

/-- If every one-body marginal of a nonnegative `n`-partite tuple `P` equals `p'`, then
`vecRank P ≤ (vecRank p') ^ n`. -/
theorem vecRank_le_pow_of_piMarginal_eq [Fintype α] [DecidableEq α] {n : ℕ}
    {P : (Fin n → α) → ℝ} {p' : α → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (hmarg : ∀ i : Fin n, piMarginal i P = p') :
    vecRank P ≤ (vecRank p') ^ n := by
  simpa [hmarg] using vecRank_le_prod_piMarginal hP

end MarginalsAndSubadditivity

end Papers.arxiv_2205_08915

end
