module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2207_14609.NetworkDefs

/-!
# Shallow ReLU Networks and Spline Transfer (Section 2)

This module formalizes Section 2 of Plonka, Riebe, and Kolomoitsev
(`arXiv:2207.14609`):

* Constructive truncated-power knot sorting and coalescing (`exists_cplSplineEval_of_finset_sum`,
  `finset_sum_relu_mem_cplSplineSpace`) and Algorithm 1 (`\label{alg1}`, `shallowTransferQ1`,
  `shallowTransferQ0`, `shallowEval_eq_star`, `shallowEval_transfer_alg1`) transferring
  $\mathcal{Y}_n$ to $\Sigma_n$.
* **Lemma 2.1**: `shallowSpace_eq_cplSplineSpace` ($\mathcal{Y}_n = \Sigma_n$)
  and exact $n$-breakpoint characterization `ncard_activeBreakpointSet_shallowEval_eq`.
* **Remark 2.2**: positive diagonal scaling invariance `shallow_pos_scaling` and
  first-layer sign normalization `shallowEval_eq_sign_firstLayer`.

## Source correspondence

* `Relu_spline.tex`, lines 236–323: Section 2, Lemma 2.1, Remark 2.2, Algorithm 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix

/-! ### Knot Sorting, Coalescing, and Algorithm 1 -/

/-- Any finite linear combination $q_1 t + q_0 + \sum_{i \in s} w_i \sigma(t - z_i)$ can be sorted
and coalesced into a canonical `cplSplineEval` with $M = |(s.\mathrm{image}\ z)| \le |s|$ strictly
ordered knots (`\label{alg1}`, Step 3). -/
theorem exists_cplSplineEval_of_finset_sum {ι : Type*} (s : Finset ι) (q₁ q₀ : ℝ)
    (z w : ι → ℝ) :
    ∃ (M : ℕ) (_ : M ≤ s.card) (x α : Fin M → ℝ),
      StrictMono x ∧ Set.range x = ↑(s.image z) ∧
      (∀ k : Fin M, α k = ∑ i ∈ s.filter (fun i ↦ z i = x k), w i) ∧
      (fun t ↦ q₁ * t + q₀ + ∑ i ∈ s, w i * relu (t - z i)) = cplSplineEval q₁ q₀ x α := by
  classical
  let img : Finset ℝ := s.image z
  let M : ℕ := img.card
  let x : Fin M → ℝ := img.orderEmbOfFin rfl
  let α : Fin M → ℝ := fun k ↦ ∑ i ∈ s.filter (fun i ↦ z i = x k), w i
  refine ⟨M, Finset.card_image_le, x, α, (img.orderEmbOfFin rfl).strictMono,
    Finset.range_orderEmbOfFin img rfl, fun _ ↦ rfl, ?_⟩
  ext t
  simp only [cplSplineEval_apply]
  congr 1
  have hbij : (∑ k : Fin M, α k * relu (t - x k)) =
      ∑ y ∈ img, (∑ i ∈ s.filter (fun i ↦ z i = y), w i) * relu (t - y) := by
    refine Finset.sum_bij (fun (k : Fin M) _ ↦ x k)
      (fun k _ ↦ Finset.orderEmbOfFin_mem img rfl k)
      (fun i _ j _ h ↦ (img.orderEmbOfFin rfl).injective h)
      (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    have hy' : y ∈ Set.range x := by rw [Finset.range_orderEmbOfFin img rfl]; exact hy
    rcases hy' with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_univ k, rfl⟩
  rw [hbij]
  symm
  calc
    (∑ y ∈ img, (∑ i ∈ s.filter (fun i ↦ z i = y), w i) * relu (t - y))
      = ∑ y ∈ img, ∑ i ∈ s.filter (fun i ↦ z i = y), w i * relu (t - z i) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i ∈ s, w i * relu (t - z i) := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, img]
          exact ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ⟨z i, ⟨i, hi, rfl⟩, hi, rfl⟩⟩
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Membership in $\Sigma_N$ for any finite truncated-power sum with at most $N$ terms. -/
theorem finset_sum_relu_mem_cplSplineSpace {ι : Type*} (s : Finset ι) {N : ℕ} (hN : s.card ≤ N)
    (q₁ q₀ : ℝ) (z w : ι → ℝ) :
    (fun t ↦ q₁ * t + q₀ + ∑ i ∈ s, w i * relu (t - z i)) ∈ cplSplineSpace N := by
  obtain ⟨M, hM, x, α, hx, _, _, heq⟩ := exists_cplSplineEval_of_finset_sum s q₁ q₀ z w
  exact cplSplineSpace_mono (le_trans hM hN) (mem_cplSplineSpace_iff.mpr ⟨q₁, q₀, x, α, hx, heq⟩)

/-- Asymptotic slope $q_1$ produced by Algorithm 1. -/
noncomputable def shallowTransferQ1 {n : ℕ} (c₂ : ℝ) (A₁ A₂ : Fin n → ℝ) : ℝ :=
  c₂ + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j < 0), A₂ j * A₁ j

theorem shallowTransferQ1_def {n : ℕ} (c₂ : ℝ) (A₁ A₂ : Fin n → ℝ) :
    shallowTransferQ1 c₂ A₁ A₂ =
      c₂ + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j < 0), A₂ j * A₁ j := by
  rfl

/-- Asymptotic intercept $q_0$ produced by Algorithm 1. -/
noncomputable def shallowTransferQ0 {n : ℕ} (b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ) : ℝ :=
  b₂ + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j < 0), A₂ j * b₁ j) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j = 0), A₂ j * relu (b₁ j)

theorem shallowTransferQ0_def {n : ℕ} (b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ) :
    shallowTransferQ0 b₂ A₁ A₂ b₁ =
      b₂ + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j < 0), A₂ j * b₁ j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j = 0), A₂ j * relu (b₁ j) := by
  rfl

/-- Equation `\label{star}` and `\label{q}` (`Relu_spline.tex`, lines 277–283): exact decomposition
of a shallow ReLU network into affine part $q_1 t + q_0$ plus normalized truncated powers over
indices with $a_j^{(1)} \neq 0$. -/
theorem shallowEval_eq_star {n : ℕ} (c₂ b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ) (t : ℝ) :
    shallowEval c₂ b₂ A₁ A₂ b₁ t =
      shallowTransferQ1 c₂ A₁ A₂ * t + shallowTransferQ0 b₂ A₁ A₂ b₁ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j ≠ 0),
          (A₂ j * |A₁ j|) * relu (t - (-b₁ j / A₁ j)) := by
  classical
  rw [shallowEval_apply, shallowTransferQ1, shallowTransferQ0]
  have hterm : ∀ j : Fin n,
      A₂ j * relu (A₁ j * t + b₁ j) =
        (if A₁ j < 0 then A₂ j * A₁ j * t + A₂ j * b₁ j
         else if A₁ j = 0 then A₂ j * relu (b₁ j) else 0) +
        (if A₁ j ≠ 0 then (A₂ j * |A₁ j|) * relu (t - (-b₁ j / A₁ j)) else 0) := by
    intro j
    rw [relu_affine_decomp (A₁ j) (b₁ j) t]
    by_cases h0 : A₁ j = 0
    · simp [h0]
    · have hsub : t + b₁ j / A₁ j = t - (-b₁ j / A₁ j) := by ring
      rw [hsub]
      by_cases hlt : A₁ j < 0
      · simp only [hlt, h0, ne_eq, not_false_eq_true, ↓reduceIte]; ring
      · simp only [hlt, h0, ne_eq, not_false_eq_true, ↓reduceIte]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin n,
      (if A₁ j < 0 then A₂ j * A₁ j * t + A₂ j * b₁ j
       else if A₁ j = 0 then A₂ j * relu (b₁ j) else 0)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j < 0), A₂ j * A₁ j) * t +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j < 0), A₂ j * b₁ j) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j = 0), A₂ j * relu (b₁ j) := by
    have hsplit : ∀ j : Fin n,
        (if A₁ j < 0 then A₂ j * A₁ j * t + A₂ j * b₁ j
         else if A₁ j = 0 then A₂ j * relu (b₁ j) else 0) =
        (if A₁ j < 0 then A₂ j * A₁ j * t else 0) +
        (if A₁ j < 0 then A₂ j * b₁ j else 0) +
        (if A₁ j = 0 then A₂ j * relu (b₁ j) else 0) := by
      intro j
      rcases lt_trichotomy (A₁ j) 0 with hlt | heq | hgt
      · simp [hlt, ne_of_lt hlt]
      · simp [heq]
      · simp [not_lt_of_gt hgt, ne_of_gt hgt]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul]
  have h2 : (∑ j : Fin n,
      if A₁ j ≠ 0 then (A₂ j * |A₁ j|) * relu (t - (-b₁ j / A₁ j)) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A₁ j ≠ 0),
        (A₂ j * |A₁ j|) * relu (t - (-b₁ j / A₁ j)) := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  ring

/-- Correctness of Algorithm 1: transfers any shallow ReLU network parameters into
$N_2 \le n$ strictly ordered knots and spline weights realizing the identical function. -/
theorem shallowEval_transfer_alg1 {n : ℕ} (c₂ b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ) :
    ∃ (N₂ : ℕ) (_ : N₂ ≤ n) (x α : Fin N₂ → ℝ),
      StrictMono x ∧
      shallowEval c₂ b₂ A₁ A₂ b₁ =
        cplSplineEval (shallowTransferQ1 c₂ A₁ A₂) (shallowTransferQ0 b₂ A₁ A₂ b₁) x α := by
  classical
  let s := Finset.univ.filter (fun j : Fin n ↦ A₁ j ≠ 0)
  obtain ⟨N₂, hN₂, x, α, hx, _, _, heq⟩ := exists_cplSplineEval_of_finset_sum s
    (shallowTransferQ1 c₂ A₁ A₂) (shallowTransferQ0 b₂ A₁ A₂ b₁)
    (fun j ↦ -b₁ j / A₁ j) (fun j ↦ A₂ j * |A₁ j|)
  refine ⟨N₂, le_trans hN₂ (le_trans (Finset.card_le_univ s) (by simp)), x, α, hx, ?_⟩
  ext t
  rw [shallowEval_eq_star, ← congrFun heq t]

/-! ### Lemma 2.1 and Remark 2.2 -/

/-- **Lemma 2.1**: The shallow ReLU function space $\mathcal{Y}_n$ and the CPL
spline space $\Sigma_n$ coincide as sets of functions $\mathbb{R} \to \mathbb{R}$. -/
theorem shallowSpace_eq_cplSplineSpace (n : ℕ) :
    shallowSpace n = cplSplineSpace n := by
  ext f
  simp only [mem_shallowSpace_iff, mem_cplSplineSpace_iff]
  constructor
  · rintro ⟨c₂, b₂, A₁, A₂, b₁, rfl⟩
    obtain ⟨N₂, hN₂, x, α, hx, heq⟩ := shallowEval_transfer_alg1 c₂ b₂ A₁ A₂ b₁
    rw [heq]
    exact mem_cplSplineSpace_iff.mp
      (cplSplineSpace_mono hN₂ (mem_cplSplineSpace_iff.mpr ⟨_, _, x, α, hx, rfl⟩))
  · rintro ⟨q₁, q₀, x, α, _, rfl⟩
    refine ⟨q₁, q₀, fun _ ↦ 1, α, fun j ↦ -x j, ?_⟩
    ext t
    simp [cplSplineEval_apply, shallowEval_apply, sub_eq_add_neg]

/-- **Lemma 2.1 (`\label{lemma1}`, active-breakpoint part)**: If $a_j^{(2)} |a_j^{(1)}| \neq 0$ for
all $j$ and $-b_j^{(1)} / a_j^{(1)}$ are pairwise distinct, then $f_2$ is a CPL spline in
$\Sigma_n$ with exactly $n$ active breakpoints. -/
theorem ncard_activeBreakpointSet_shallowEval_eq {n : ℕ} (c₂ b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ)
    (hnonvanish : ∀ j : Fin n, A₂ j * |A₁ j| ≠ 0)
    (hdistinct : Function.Injective (fun j : Fin n ↦ -b₁ j / A₁ j)) :
    shallowEval c₂ b₂ A₁ A₂ b₁ ∈ cplSplineSpace n ∧
      Set.ncard (activeBreakpointSet (shallowEval c₂ b₂ A₁ A₂ b₁)) = n := by
  classical
  have hA₁ : ∀ j : Fin n, A₁ j ≠ 0 := fun j hj ↦ hnonvanish j (by simp [hj])
  have hfun : shallowEval c₂ b₂ A₁ A₂ b₁ =
      cplSplineEval (shallowTransferQ1 c₂ A₁ A₂) (shallowTransferQ0 b₂ A₁ A₂ b₁)
        (fun j ↦ -b₁ j / A₁ j) (fun j ↦ A₂ j * |A₁ j|) := by
    ext t
    rw [shallowEval_eq_star, cplSplineEval_apply]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ A₁ j ≠ 0) = Finset.univ := by
      ext j; simp [hA₁ j]
    rw [hfilt]
  refine ⟨?_, ?_⟩
  · rw [← shallowSpace_eq_cplSplineSpace, mem_shallowSpace_iff]
    exact ⟨c₂, b₂, A₁, A₂, b₁, rfl⟩
  · rw [hfun, activeBreakpointSet_cplSplineEval _ _ hdistinct]
    have huniv : {k : Fin n | A₂ k * |A₁ k| ≠ 0} = Set.univ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hnonvanish k
    rw [huniv, Set.image_univ, Set.ncard_range_of_injective hdistinct, Nat.card_fin]

/-- **Remark 2.2**: Positive diagonal scaling invariance
$\mathbf{A}^{(2)} \mathbf{D} \sigma(t \mathbf{A}^{(1)} + \mathbf{b}^{(1)}) =
\mathbf{A}^{(2)} \sigma(t \mathbf{D} \mathbf{A}^{(1)} + \mathbf{D} \mathbf{b}^{(1)})$. -/
theorem shallow_pos_scaling {n : ℕ} (A₁ A₂ b₁ : Fin n → ℝ) {d : Fin n → ℝ} (hd : ∀ j, 0 < d j)
    (t : ℝ) :
    (A₂ ᵥ* Matrix.diagonal d) ⬝ᵥ reluVec (t • A₁ + b₁) =
      A₂ ⬝ᵥ reluVec (t • (Matrix.diagonal d *ᵥ A₁) + Matrix.diagonal d *ᵥ b₁) := by
  have hlin : t • (Matrix.diagonal d *ᵥ A₁) + Matrix.diagonal d *ᵥ b₁ =
      Matrix.diagonal d *ᵥ (t • A₁ + b₁) := by
    ext j; simp [Matrix.mulVec_diagonal]; ring
  rw [hlin, reluVec_diagonal_mulVec_of_pos hd]
  simp [dotProduct, Matrix.vecMul_diagonal, Matrix.mulVec_diagonal, mul_assoc]

theorem abs_mul_sign_self (r : ℝ) : |r| * Real.sign r = r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [abs_of_neg hr, Real.sign_of_neg hr]; ring
  · simp
  · rw [abs_of_pos hr, Real.sign_of_pos hr]; ring

/-- **Remark 2.2**: When all entries of $\mathbf{A}^{(1)}$ are nonzero, rescaling
by $d_j = |a_j^{(1)}|^{-1}$ replaces $\mathbf{A}^{(1)}$ by the sign vector
$\mathrm{sign}(\mathbf{A}^{(1)}) \in \{-1, 1\}^n$. -/
theorem shallowEval_eq_sign_firstLayer {n : ℕ} (c₂ b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ)
    (hA₁ : ∀ j : Fin n, A₁ j ≠ 0) :
    shallowEval c₂ b₂ A₁ A₂ b₁ =
      shallowEval c₂ b₂ (fun j ↦ Real.sign (A₁ j)) (fun j ↦ A₂ j * |A₁ j|)
        (fun j ↦ b₁ j / |A₁ j|) := by
  ext t
  simp only [shallowEval_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpos : 0 < |A₁ j| := abs_pos.mpr (hA₁ j)
  have hinside : |A₁ j| * (Real.sign (A₁ j) * t + b₁ j / |A₁ j|) = A₁ j * t + b₁ j := by
    calc
      |A₁ j| * (Real.sign (A₁ j) * t + b₁ j / |A₁ j|)
        = (|A₁ j| * Real.sign (A₁ j)) * t + |A₁ j| * (b₁ j / |A₁ j|) := by ring
      _ = A₁ j * t + b₁ j := by rw [abs_mul_sign_self, mul_div_cancel₀ _ (ne_of_gt hpos)]
  rw [mul_assoc, ← relu_mul_of_pos hpos, hinside]

end Papers.arxiv_2207_14609
