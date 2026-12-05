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

public import Papers.arxiv_2207_14609.ShallowAndComposition

/-!
# Two-Hidden-Layer Spline Representation and Sign-Channel Normalization

This module formalizes the two-hidden-layer spline representation and scaling results of Section 3.1
in Plonka, Riebe, and Kolomoitsev (`arXiv:2207.14609`):

* **Theorem 3.3**: explicit two-level spline decomposition
  `twoHiddenNormEval_eq_mo2` and `mem_twoHiddenSpace_exists_mo2` for $\mathcal{Y}_{n_1,n_2}$, with
  active second-level knots strictly inside `knotCell x ν`.
* **Corollary 3.4**: `twoHiddenSpace_subset_cplSplineSpace`
  ($\mathcal{Y}_{n_1,n_2} \subseteq \Sigma_{(n_1+1)(n_2+1)-1}$) and global piecewise-affine
  regularity (`isPiecewiseAffineOn_and_breakpoints_of_mem_twoHiddenSpace`).
* **Corollary 3.5**:
  `twoHiddenSpace_eq_signNormalizedSpace` reducing $\mathcal{Y}_{n_1,n_2}$ to
  $n_1 n_2 + 2 n_2 + n_1 + 2$ real parameters and one sign vector in $\{-1, 0, 1\}^{n_2}$.

## Source correspondence

* `Relu_spline.tex`, lines 439–546: Theorem 3.3, Corollary 3.4,
  Corollary 3.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix

/-- Normalized two-hidden-layer evaluation:
$f_3(t) = c^{(3)} t + b^{(3)} + \sum_{j=1}^{n_2} a_j^{(3)} \sigma\bigl(\sum_{k=1}^{n_1}
a_{j,k}^{(2)} \sigma(t - x_k) + c_j^{(2)} t + b_j^{(2)}\bigr)$. -/
noncomputable def twoHiddenNormEval {n₁ n₂ : ℕ} (c₃ b₃ : ℝ) (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (t : ℝ) : ℝ :=
  twoHiddenEval c₃ b₃ (fun _ ↦ 1) (-x) A₂ A₃ c₂ b₂ t

theorem twoHiddenNormEval_def {n₁ n₂ : ℕ} (c₃ b₃ : ℝ) (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) :
    twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂ =
      twoHiddenEval c₃ b₃ (fun _ ↦ 1) (-x) A₂ A₃ c₂ b₂ := by
  rfl

@[simp]
theorem twoHiddenNormEval_apply {n₁ n₂ : ℕ} (c₃ b₃ : ℝ) (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (t : ℝ) :
    twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂ t =
      c₃ * t + b₃ +
        ∑ j : Fin n₂, A₃ j *
          relu ((∑ k : Fin n₁, A₂ j k * relu (t - x k)) + c₂ j * t + b₂ j) := by
  simp [twoHiddenNormEval, twoHiddenEval_apply, sub_eq_add_neg]

/-- The $j$-th hidden shallow subnetwork $f_{2,j}(t)$ in `\label{f2j}` / `\label{twof2}`. -/
noncomputable def twoHiddenSubSpline {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ) (j : Fin n₂) (t : ℝ) : ℝ :=
  cplSplineEval (c₂ j) (b₂ j) x (A₂ j) t

theorem twoHiddenSubSpline_def {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ) (j : Fin n₂) :
    twoHiddenSubSpline x A₂ c₂ b₂ j = cplSplineEval (c₂ j) (b₂ j) x (A₂ j) := by
  rfl

@[simp]
theorem twoHiddenSubSpline_apply {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ) (j : Fin n₂) (t : ℝ) :
    twoHiddenSubSpline x A₂ c₂ b₂ j t =
      c₂ j * t + b₂ j + ∑ k : Fin n₁, A₂ j k * relu (t - x k) := by
  rw [twoHiddenSubSpline, cplSplineEval_apply]

/-- Equation `\label{f3mitf2}`:
$f_3(t) = c^{(3)} t + b^{(3)} + \sum_j a_j^{(3)} \sigma(f_{2,j}(t))$. -/
theorem twoHiddenNormEval_eq_sum_subSpline {n₁ n₂ : ℕ} (c₃ b₃ : ℝ) (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (t : ℝ) :
    twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂ t =
      c₃ * t + b₃ + ∑ j : Fin n₂, A₃ j * relu (twoHiddenSubSpline x A₂ c₂ b₂ j t) := by
  rw [twoHiddenNormEval_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  rw [twoHiddenSubSpline_apply]
  ring

/-- Second-level candidate knot $x_{j,\nu}$ in Theorem 3.3 (`Relu_spline.tex`, lines 495–497). -/
noncomputable def twoHiddenZeroKnot {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ) (j : Fin n₂) (ν : Fin (n₁ + 1)) : ℝ :=
  reluCompZeroKnot (c₂ j) (b₂ j) x (A₂ j) ν

theorem twoHiddenZeroKnot_def {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ) (j : Fin n₂) (ν : Fin (n₁ + 1)) :
    twoHiddenZeroKnot x A₂ c₂ b₂ j ν = reluCompZeroKnot (c₂ j) (b₂ j) x (A₂ j) ν := by
  rfl

/-- Asymptotic slope $q_1$ in `\label{q1}` of Theorem 3.3. -/
noncomputable def twoHiddenSplineQ1 {n₂ : ℕ} (c₃ : ℝ) (A₃ c₂ : Fin n₂ → ℝ) : ℝ :=
  c₃ - ∑ j : Fin n₂, A₃ j * relu (-c₂ j)

theorem twoHiddenSplineQ1_def {n₂ : ℕ} (c₃ : ℝ) (A₃ c₂ : Fin n₂ → ℝ) :
    twoHiddenSplineQ1 c₃ A₃ c₂ = c₃ - ∑ j : Fin n₂, A₃ j * relu (-c₂ j) := by
  rfl

/-- Asymptotic intercept $q_0$ in `\label{q0}` of Theorem 3.3. -/
noncomputable def twoHiddenSplineQ0 {n₂ : ℕ} (b₃ : ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) : ℝ :=
  b₃ + ∑ j : Fin n₂, A₃ j * reluCompIntercept (c₂ j) (b₂ j)

theorem twoHiddenSplineQ0_def {n₂ : ℕ} (b₃ : ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) :
    twoHiddenSplineQ0 b₃ A₃ c₂ b₂ = b₃ + ∑ j : Fin n₂, A₃ j * reluCompIntercept (c₂ j) (b₂ j) := by
  rfl

/-- First-level spline weight $\alpha_k$ in `\label{alphak}` of Theorem 3.3. -/
noncomputable def twoHiddenSplineAlpha1 {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (k : Fin n₁) : ℝ :=
  ∑ j : Fin n₂, A₃ j * reluCompOldWeight (c₂ j) (b₂ j) x (A₂ j) k

theorem twoHiddenSplineAlpha1_def {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (k : Fin n₁) :
    twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ k =
      ∑ j : Fin n₂, A₃ j * reluCompOldWeight (c₂ j) (b₂ j) x (A₂ j) k := by
  rfl

/-- Second-level spline weight $\alpha_{j,\nu}$ in `\label{alphanuk}` of Theorem 3.3. -/
noncomputable def twoHiddenSplineAlpha2 {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (j : Fin n₂)
    (ν : Fin (n₁ + 1)) : ℝ :=
  A₃ j * reluCompNewWeight (c₂ j) (b₂ j) x (A₂ j) ν

theorem twoHiddenSplineAlpha2_def {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (j : Fin n₂)
    (ν : Fin (n₁ + 1)) :
    twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν =
      A₃ j * reluCompNewWeight (c₂ j) (b₂ j) x (A₂ j) ν := by
  rfl

/-- Constructive first-layer normalization: every $f_3 \in
\mathcal{Y}_{n_1,n_2}$ can be written as `twoHiddenNormEval` with strictly ordered first-layer
knots $x_1 < \dots < x_{n_1}$. -/
theorem twoHiddenEval_exists_normEval {n₁ n₂ : ℕ} (c₃ b₃ : ℝ) (A₁ b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) :
    ∃ (x : Fin n₁ → ℝ) (A₂' : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂' b₂' : Fin n₂ → ℝ),
      StrictMono x ∧
      twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ c₂ b₂ = twoHiddenNormEval c₃ b₃ x A₂' A₃ c₂' b₂' := by
  classical
  let s := Finset.univ.filter (fun k : Fin n₁ ↦ A₁ k ≠ 0)
  let img : Finset ℝ := s.image (fun k ↦ -b₁ k / A₁ k)
  let M : ℕ := img.card
  have hM : M ≤ n₁ := le_trans Finset.card_image_le (le_trans (Finset.card_le_univ s) (by simp))
  let y : Fin M → ℝ := img.orderEmbOfFin rfl
  have hy : StrictMono y := (img.orderEmbOfFin rfl).strictMono
  let base : ℝ := if hpos : 0 < M then y ⟨M - 1, by omega⟩ else 0
  let x : Fin n₁ → ℝ := fun k ↦
    if hk : k.val < M then y ⟨k.val, hk⟩ else base + ((k.val - M + 1 : ℕ) : ℝ)
  have hx : StrictMono x := by
    intro i j hij
    change x i < x j
    by_cases hj : j.val < M
    · have hi : i.val < M := lt_trans hij hj
      simp only [x, hi, hj, ↓reduceDIte]
      exact hy hij
    · by_cases hi : i.val < M
      · simp only [x, hi, hj, ↓reduceDIte]
        have hpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hi
        have hle : y ⟨i.val, hi⟩ ≤ base := by
          simp only [base, hpos, ↓reduceDIte]
          exact hy.monotone (Fin.mk_le_mk.mpr (by omega))
        have hcast : (0 : ℝ) < ((j.val - M + 1 : ℕ) : ℝ) := by positivity
        linarith
      · simp only [x, hi, hj, ↓reduceDIte]
        have hlt : i.val - M + 1 < j.val - M + 1 := by omega
        have hcast : ((i.val - M + 1 : ℕ) : ℝ) < ((j.val - M + 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt
        linarith
  let c₂' : Fin n₂ → ℝ := fun j ↦ shallowTransferQ1 (c₂ j) A₁ (A₂ j)
  let b₂' : Fin n₂ → ℝ := fun j ↦ shallowTransferQ0 (b₂ j) A₁ (A₂ j) b₁
  let A₂' : Matrix (Fin n₂) (Fin n₁) ℝ := Matrix.of fun j k ↦
    if hk : k.val < M then
      ∑ r ∈ s.filter (fun r ↦ -b₁ r / A₁ r = y ⟨k.val, hk⟩), A₂ j r * |A₁ r|
    else 0
  refine ⟨x, A₂', c₂', b₂', hx, ?_⟩
  ext t
  rw [twoHiddenEval_apply, twoHiddenNormEval_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  have hrow : (∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) + c₂ j * t + b₂ j =
      shallowEval (c₂ j) (b₂ j) A₁ (A₂ j) b₁ t := by
    rw [shallowEval_apply]; ring
  rw [hrow, shallowEval_eq_star]
  have hpad : (∑ k : Fin n₁, A₂' j k * relu (t - x k)) =
      ∑ m : Fin M,
        (∑ r ∈ s.filter (fun r ↦ -b₁ r / A₁ r = y m), A₂ j r * |A₁ r|) * relu (t - y m) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n₁ ↦ k.val < M)]
    have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin n₁ ↦ ¬ k.val < M),
        A₂' j k * relu (t - x k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnk := (Finset.mem_filter.mp hk).2
      simp [A₂', hnk]
    rw [hz, add_zero]
    symm
    refine Finset.sum_bij (fun (m : Fin M) _ ↦ (⟨m.val, by omega⟩ : Fin n₁)) ?_ ?_ ?_ ?_
    · intro m _; simp [m.isLt]
    · intro m₁ _ m₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro k hk
      exact ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro m _
      simp [A₂', x, m.isLt]
  have hfib : (∑ m : Fin M,
      (∑ r ∈ s.filter (fun r ↦ -b₁ r / A₁ r = y m), A₂ j r * |A₁ r|) * relu (t - y m)) =
      ∑ r ∈ s, (A₂ j r * |A₁ r|) * relu (t - (-b₁ r / A₁ r)) := by
    have hmap : (∑ m : Fin M,
        (∑ r ∈ s.filter (fun r ↦ -b₁ r / A₁ r = y m), A₂ j r * |A₁ r|) * relu (t - y m)) =
        ∑ u ∈ img, (∑ r ∈ s.filter (fun r ↦ -b₁ r / A₁ r = u), A₂ j r * |A₁ r|) * relu (t - u) :=
      by
      refine Finset.sum_bij (fun (m : Fin M) _ ↦ y m)
        (fun m _ ↦ Finset.orderEmbOfFin_mem img rfl m)
        (fun m₁ _ m₂ _ h ↦ (img.orderEmbOfFin rfl).injective h)
        (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
      have hu' : u ∈ Set.range y := by rw [Finset.range_orderEmbOfFin img rfl]; exact hu
      rcases hu' with ⟨m, rfl⟩
      exact ⟨m, Finset.mem_univ m, rfl⟩
    rw [hmap]
    calc
      (∑ u ∈ img, (∑ r ∈ s.filter (fun r ↦ -b₁ r / A₁ r = u), A₂ j r * |A₁ r|) * relu (t - u))
        = ∑ u ∈ img, ∑ r ∈ s.filter (fun r ↦ -b₁ r / A₁ r = u),
            (A₂ j r * |A₁ r|) * relu (t - (-b₁ r / A₁ r)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [(Finset.mem_filter.mp hr).2]
      _ = ∑ r ∈ s, (A₂ j r * |A₁ r|) * relu (t - (-b₁ r / A₁ r)) := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext r
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, img]
            exact ⟨fun ⟨_, _, hr, _⟩ ↦ hr, fun hr ↦ ⟨-b₁ r / A₁ r, ⟨r, hr, rfl⟩, hr, rfl⟩⟩
          · intro u₁ _ u₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro r h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpad, hfib]
  dsimp only [c₂', b₂']
  ring

/-- **Theorem 3.3 (`\label{theo1}`, explicit formula on normalized networks)**:
Exact representation of `twoHiddenNormEval` in the form `\label{mo2}` with explicit coefficients
`\label{q1}`–`\label{alphanuk}` and active second-level knots strictly inside `knotCell x ν`. -/
theorem twoHiddenNormEval_eq_mo2 {n₁ n₂ : ℕ} (c₃ b₃ : ℝ) {x : Fin n₁ → ℝ} (hx : StrictMono x)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) :
    (∀ t : ℝ, twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂ t =
      twoHiddenSplineQ1 c₃ A₃ c₂ * t + twoHiddenSplineQ0 b₃ A₃ c₂ b₂ +
        (∑ k : Fin n₁, twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ k * relu (t - x k)) +
        (∑ j : Fin n₂, ∑ ν : Fin (n₁ + 1),
          twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν *
            relu (t - twoHiddenZeroKnot x A₂ c₂ b₂ j ν))) ∧
    (∀ (j : Fin n₂) (ν : Fin (n₁ + 1)),
      twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν ≠ 0 →
        twoHiddenZeroKnot x A₂ c₂ b₂ j ν ∈ knotCell x ν) := by
  classical
  refine ⟨fun t ↦ ?_, fun j ν hne ↦ ?_⟩
  · rw [twoHiddenNormEval_eq_sum_subSpline]
    have hcomp : ∀ j : Fin n₂,
        A₃ j * relu (twoHiddenSubSpline x A₂ c₂ b₂ j t) =
          -(A₃ j * relu (-c₂ j)) * t + A₃ j * reluCompIntercept (c₂ j) (b₂ j) +
            (∑ k : Fin n₁, A₃ j * reluCompOldWeight (c₂ j) (b₂ j) x (A₂ j) k * relu (t - x k)) +
            (∑ ν : Fin (n₁ + 1),
              twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν *
                relu (t - twoHiddenZeroKnot x A₂ c₂ b₂ j ν)) := by
      intro j
      rw [twoHiddenSubSpline, relu_comp_cplSplineEval (c₂ j) (b₂ j) hx (A₂ j) t, reluCompSlope_def]
      simp only [twoHiddenSplineAlpha2, twoHiddenZeroKnot]
      rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have h1 : A₃ j * (-relu (-c₂ j) * t) = -(A₃ j * relu (-c₂ j)) * t := by ring
      have h2 : (∑ k : Fin n₁,
          A₃ j * (reluCompOldWeight (c₂ j) (b₂ j) x (A₂ j) k * relu (t - x k))) =
          ∑ k : Fin n₁, A₃ j * reluCompOldWeight (c₂ j) (b₂ j) x (A₂ j) k * relu (t - x k) := by
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have h3 : (∑ ν : Fin (n₁ + 1),
          A₃ j * (reluCompNewWeight (c₂ j) (b₂ j) x (A₂ j) ν *
            relu (t - reluCompZeroKnot (c₂ j) (b₂ j) x (A₂ j) ν))) =
          ∑ ν : Fin (n₁ + 1), A₃ j * reluCompNewWeight (c₂ j) (b₂ j) x (A₂ j) ν *
            relu (t - reluCompZeroKnot (c₂ j) (b₂ j) x (A₂ j) ν) := by
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2, h3]
    simp_rw [hcomp, Finset.sum_add_distrib]
    have hq1 : c₃ * t + (∑ j : Fin n₂, -(A₃ j * relu (-c₂ j)) * t) =
        twoHiddenSplineQ1 c₃ A₃ c₂ * t := by
      simp only [twoHiddenSplineQ1, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      ring
    have halpha1 : (∑ j : Fin n₂, ∑ k : Fin n₁,
        A₃ j * reluCompOldWeight (c₂ j) (b₂ j) x (A₂ j) k * relu (t - x k)) =
        ∑ k : Fin n₁, twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ k * relu (t - x k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [twoHiddenSplineAlpha1, Finset.sum_mul]
    simp only [twoHiddenSplineQ0]
    linarith [hq1, halpha1]
  · by_contra hnot
    apply hne
    rw [twoHiddenSplineAlpha2, reluCompNewWeight_eq_zero_of_notMem _ _ _ _ hnot, mul_zero]

/-- **Theorem 3.3**: Every $f_3 \in \mathcal{Y}_{n_1,n_2}$ admits
the two-level truncated-power representation `\label{mo2}` with strictly ordered first-level knots
$x_1 < \dots < x_{n_1}$ and all active second-level knots $x_{j,\nu}$ lying strictly inside
$(x_\nu, x_{\nu+1})$. -/
theorem mem_twoHiddenSpace_exists_mo2 {n₁ n₂ : ℕ} {f₃ : ℝ → ℝ} (hf₃ : f₃ ∈ twoHiddenSpace n₁ n₂) :
    ∃ (q₁ q₀ : ℝ) (x α : Fin n₁ → ℝ) (x₂ α₂ : Fin n₂ → Fin (n₁ + 1) → ℝ),
      StrictMono x ∧
      (∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), α₂ j ν ≠ 0 → x₂ j ν ∈ knotCell x ν) ∧
      ∀ t : ℝ, f₃ t = q₁ * t + q₀ +
        (∑ k : Fin n₁, α k * relu (t - x k)) +
        (∑ j : Fin n₂, ∑ ν : Fin (n₁ + 1), α₂ j ν * relu (t - x₂ j ν)) := by
  rcases mem_twoHiddenSpace_iff.mp hf₃ with ⟨c₃, b₃, A₁, b₁, A₂, A₃, c₂, b₂, rfl⟩
  obtain ⟨x, A₂', c₂', b₂', hx, hnorm⟩ := twoHiddenEval_exists_normEval c₃ b₃ A₁ b₁ A₂ A₃ c₂ b₂
  obtain ⟨hmo2, hcell⟩ := twoHiddenNormEval_eq_mo2 c₃ b₃ hx A₂' A₃ c₂' b₂'
  refine ⟨twoHiddenSplineQ1 c₃ A₃ c₂', twoHiddenSplineQ0 b₃ A₃ c₂' b₂', x,
    twoHiddenSplineAlpha1 x A₂' A₃ c₂' b₂', twoHiddenZeroKnot x A₂' c₂' b₂',
    twoHiddenSplineAlpha2 x A₂' A₃ c₂' b₂', hx, hcell, fun t ↦ ?_⟩
  rw [hnorm, hmo2 t]

/-- **Corollary 3.4**: Every $f_3 \in \mathcal{Y}_{n_1,n_2}$ belongs to $\Sigma_N$
for $N = (n_1 + 1)(n_2 + 1) - 1 = n_1 n_2 + n_1 + n_2$ (hence is globally continuous piecewise
affine with at most $(n_1 + 1)(n_2 + 1) - 1$ active breakpoints). -/
theorem twoHiddenSpace_subset_cplSplineSpace (n₁ n₂ : ℕ) :
    twoHiddenSpace n₁ n₂ ⊆ cplSplineSpace ((n₁ + 1) * (n₂ + 1) - 1) := by
  intro f₃ hf₃
  obtain ⟨q₁, q₀, x, α, x₂, α₂, _, _, hmo2⟩ := mem_twoHiddenSpace_exists_mo2 hf₃
  let ι := Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1))
  let z : ι → ℝ := Sum.elim x fun p ↦ x₂ p.1 p.2
  let w : ι → ℝ := Sum.elim α fun p ↦ α₂ p.1 p.2
  have hfun : f₃ = fun t ↦ q₁ * t + q₀ + ∑ i ∈ (Finset.univ : Finset ι), w i * relu (t - z i) := by
    ext t
    rw [hmo2 t, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [z, w, Sum.elim_inl, Sum.elim_inr, add_assoc]
  rw [hfun]
  have hcard : (Finset.univ : Finset ι).card ≤ (n₁ + 1) * (n₂ + 1) - 1 := by
    simp only [ι, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hmul : (n₁ + 1) * (n₂ + 1) = n₁ + n₂ * (n₁ + 1) + 1 := by ring
    omega
  exact finset_sum_relu_mem_cplSplineSpace Finset.univ hcard q₁ q₀ z w

/-- Global `TauCeti.IsPiecewiseAffineOn` and breakpoint bound from Corollary 3.4.
-/
theorem isPiecewiseAffineOn_and_breakpoints_of_mem_twoHiddenSpace {n₁ n₂ : ℕ} {f₃ : ℝ → ℝ}
    (hf₃ : f₃ ∈ twoHiddenSpace n₁ n₂) :
    TauCeti.IsPiecewiseAffineOn f₃ Set.univ ∧
      Set.ncard (activeBreakpointSet f₃) ≤ n₁ * n₂ + n₁ + n₂ := by
  have hmem := twoHiddenSpace_subset_cplSplineSpace n₁ n₂ hf₃
  have hcard := (natCard_activeBreakpointSet_le_of_mem_cplSplineSpace hmem).2
  rcases mem_cplSplineSpace_iff.mp hmem with ⟨q₁, q₀, x, α, _, rfl⟩
  have hmul : (n₁ + 1) * (n₂ + 1) - 1 = n₁ * n₂ + n₁ + n₂ := by
    have : (n₁ + 1) * (n₂ + 1) = n₁ * n₂ + n₁ + n₂ + 1 := by ring
    omega
  exact ⟨isPiecewiseAffineOn_cplSplineEval q₁ q₀ x α, hmul ▸ hcard⟩

/-- **Corollary 3.5**: The two-hidden-layer ReLU model
$\mathcal{Y}_{n_1,n_2}$ coincides with the normalized model `twoHiddenNormEval` having strictly
ordered first-layer knots $x_1 < \dots < x_{n_1}$ and sign-normalized second-layer source channel
$\mathbf{c}^{(2)} = \mathrm{sign}(\mathbf{c}^{(2)}) \in \{-1, 0, 1\}^{n_2}$ (at most
$n_1 n_2 + 2 n_2 + n_1 + 2$ real parameters and one sign vector of length $n_2$). -/
theorem twoHiddenSpace_eq_signNormalizedSpace (n₁ n₂ : ℕ) :
    twoHiddenSpace n₁ n₂ =
      {f | ∃ (c₃ b₃ : ℝ) (x : Fin n₁ → ℝ) (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ)
          (A₃ c₂ b₂ : Fin n₂ → ℝ),
          StrictMono x ∧ IsSignVector c₂ ∧ f = twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂} := by
  ext f
  constructor
  · intro hf
    rcases mem_twoHiddenSpace_iff.mp hf with ⟨c₃, b₃, A₁, b₁, A₂, A₃, c₂, b₂, rfl⟩
    obtain ⟨x, A₂', c₂', b₂', hx, hnorm⟩ := twoHiddenEval_exists_normEval c₃ b₃ A₁ b₁ A₂ A₃ c₂ b₂
    let d : Fin n₂ → ℝ := fun j ↦ if c₂' j = 0 then 1 else |c₂' j|
    have hd_pos : ∀ j : Fin n₂, 0 < d j := by
      intro j
      by_cases h0 : c₂' j = 0
      · simp [d, h0]
      · simp [d, h0, abs_pos.mpr h0]
    refine ⟨c₃, b₃, x,
      Matrix.of (fun j k ↦ A₂' j k / d j),
      fun j ↦ A₃ j * d j,
      fun j ↦ Real.sign (c₂' j),
      fun j ↦ b₂' j / d j,
      hx, isSignVector_sign c₂', ?_⟩
    rw [hnorm]
    ext t
    simp only [twoHiddenNormEval_apply, Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd_ne : d j ≠ 0 := ne_of_gt (hd_pos j)
    have hdj_sign : d j * Real.sign (c₂' j) = c₂' j := by
      by_cases h0 : c₂' j = 0
      · simp [d, h0]
      · simp only [d, h0, ↓reduceIte, abs_mul_sign_self]
    have hinside : d j * ((∑ k : Fin n₁, (A₂' j k / d j) * relu (t - x k)) +
        Real.sign (c₂' j) * t + b₂' j / d j) =
        (∑ k : Fin n₁, A₂' j k * relu (t - x k)) + c₂' j * t + b₂' j := by
      rw [mul_add, mul_add, Finset.mul_sum]
      have hsum : (∑ k : Fin n₁, d j * (A₂' j k / d j * relu (t - x k))) =
          ∑ k : Fin n₁, A₂' j k * relu (t - x k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, mul_div_cancel₀ _ hd_ne]
      have hct : d j * (Real.sign (c₂' j) * t) = c₂' j * t := by
        rw [← mul_assoc, hdj_sign]
      rw [hsum, hct, mul_div_cancel₀ _ hd_ne]
    rw [mul_assoc, ← relu_mul_of_pos (hd_pos j), hinside]
  · rintro ⟨c₃, b₃, x, A₂, A₃, c₂, b₂, _, _, rfl⟩
    exact mem_twoHiddenSpace_iff.mpr ⟨c₃, b₃, fun _ ↦ 1, -x, A₂, A₃, c₂, b₂, rfl⟩

end Papers.arxiv_2207_14609
