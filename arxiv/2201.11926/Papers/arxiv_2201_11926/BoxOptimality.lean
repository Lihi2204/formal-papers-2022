module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Tarek, Yijiang Huang, "Simplifying
   deflation for non-convex optimization with applications in Bayesian inference and topology
   optimization", arXiv:2201.11926 (arXiv:2201.11926v1), https://arxiv.org/abs/2201.11926. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Box-Constrained Nonlinear Programming First-Order Optimality

Formalization of the box-constrained nonlinear program, Lagrangian, and first-order
Karush–Kuhn–Tucker optimality theory from Section 3.1 of Tarek and Huang
(`arXiv:2201.11926v1`, `arxiv_version.tex`, lines 146–180) on
`EuclideanSpace ℝ (Fin n)`:
$$
\min_{x \in \mathbb{R}^n} f(x) \quad \text{s.t.} \quad c(x) = 0, \quad l \le x \le u.
$$

We embed the problem into `Optimization.NonlinearProgram` via `boxNLP`, define the Lagrangian
`boxLagrangian` and first-order KKT system `IsBoxKKTPoint`, establish exact bridges to
`NonlinearProgram.lagrangian` and `NonlinearProgram.IsKKTPoint`, and prove first-order KKT
necessity and multiplier uniqueness under LICQ. All declarations are verified under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2201_11926.boxNLP`: `NonlinearProgram` encoding of equality and box constraints,
  with `boxNLP_def`, `boxNLP_obj`, `boxNLP_eqCon`, `boxNLP_ineqCon_inl`, `boxNLP_ineqCon_inr`,
  `isFeasible_boxNLP_iff`, `fderiv_boxNLP_ineqCon_inl`, `fderiv_boxNLP_ineqCon_inr`,
  `gradient_boxNLP_ineqCon_inl`, `gradient_boxNLP_ineqCon_inr`, `contDiffAt_boxNLP_ineqCon`.
- `Papers.arxiv_2201_11926.boxLagrangian`: box-constrained Lagrangian, with `boxLagrangian_def`,
  `boxLagrangian_apply`, `boxLagrangian_eq_lagrangian`, `hasGradientAt_boxLagrangian`,
  `gradient_boxLagrangian`.
- `Papers.arxiv_2201_11926.IsBoxKKTPoint`: first-order box-constrained KKT system, with
  `isBoxKKTPoint_def`, `isBoxKKTPoint_iff`, projection lemmas, `IsBoxKKTPoint.compl_upper`,
  `IsBoxKKTPoint.compl_lower`, `isBoxKKTPoint_iff_isKKTPoint`,
  `isBoxKKTPoint_iff_gradient_boxLagrangian`.
- `Papers.arxiv_2201_11926.exists_isBoxKKTPoint_of_isLocalMinOn_hasLICQ` and
  `Papers.arxiv_2201_11926.existsUnique_isBoxKKTPoint_of_isLocalMinOn_hasLICQ`: first-order KKT
  necessity and multiplier uniqueness under LICQ.

## Source correspondence

Anchored to `arxiv_version.tex`, Section 3.1
(, lines 146–180):

-  (lines 149–156): `boxNLP`, `isFeasible_boxNLP_iff`.
- Equations (1)–(2) (lines 160–166): `boxLagrangian`, `boxLagrangian_eq_lagrangian`,
  `hasGradientAt_boxLagrangian`, `gradient_boxLagrangian`.
-  (–,
  lines 168–180): `IsBoxKKTPoint`, `IsBoxKKTPoint.compl_upper`, `IsBoxKKTPoint.compl_lower`,
  `isBoxKKTPoint_iff_isKKTPoint`, `isBoxKKTPoint_iff_gradient_boxLagrangian`,
  `exists_isBoxKKTPoint_of_isLocalMinOn_hasLICQ`,
  `existsUnique_isBoxKKTPoint_of_isLocalMinOn_hasLICQ`.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2201_11926

/-! ### 1. Box-Constrained Nonlinear Program Encoding -/

section BoxNLP

/-- Embed an equality- and box-constrained nonlinear program
$\min \{ f(x) \mid c(x) = 0,\ l \le x \le u \}$ on `EuclideanSpace ℝ (Fin n)` into
`Optimization.NonlinearProgram`, encoding the upper bounds as `u j - x j ≥ 0` on `Sum.inl j` and
the lower bounds as `x j - l j ≥ 0` on `Sum.inr j`. -/
def boxNLP {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) (Fin n ⊕ Fin n) where
  obj := f
  eqCon i x := c x i
  ineqCon := Sum.elim (fun j x ↦ u j - x j) (fun j x ↦ x j - l j)

/-- Definitional unfolding of `boxNLP`. -/
theorem boxNLP_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) :
    boxNLP f c l u =
      { obj := f
        eqCon := fun i x ↦ c x i
        ineqCon := Sum.elim (fun j x ↦ u j - x j) (fun j x ↦ x j - l j) } := by rfl

/-- Objective projection for `boxNLP`. -/
@[simp, grind =] theorem boxNLP_obj {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) :
    (boxNLP f c l u).obj = f := by rfl

/-- Equality-constraint evaluation for `boxNLP`. -/
@[simp, grind =] theorem boxNLP_eqCon {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    (boxNLP f c l u).eqCon i x = c x i := by rfl

/-- Upper-bound inequality evaluation `u j - x j` for `boxNLP`. -/
@[simp, grind =] theorem boxNLP_ineqCon_inl {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (boxNLP f c l u).ineqCon (Sum.inl j) x = u j - x j := by rfl

/-- Lower-bound inequality evaluation `x j - l j` for `boxNLP`. -/
@[simp, grind =] theorem boxNLP_ineqCon_inr {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (boxNLP f c l u).ineqCon (Sum.inr j) x = x j - l j := by rfl

/-- Feasibility for `boxNLP f c l u` is equivalent to `c x = 0` and coordinatewise box bounds
`l j ≤ x j ≤ u j`. -/
theorem isFeasible_boxNLP_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (boxNLP f c l u).IsFeasible x ↔ (∀ i, c x i = 0) ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) := by
  rw [(boxNLP f c l u).isFeasible_iff]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h k ↦ ?_⟩
  · exact ⟨sub_nonneg.1 (h (Sum.inr j)), sub_nonneg.1 (h (Sum.inl j))⟩
  · cases k with
    | inl j => exact sub_nonneg.2 (h j).2
    | inr j => exact sub_nonneg.2 (h j).1

private lemma hasFDerivAt_coord {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

/-- Fréchet derivative of the `j`-th upper-bound constraint `y ↦ u j - y j`. -/
theorem fderiv_boxNLP_ineqCon_inl {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ ((boxNLP f c l u).ineqCon (Sum.inl j)) x =
      -(EuclideanSpace.proj (𝕜 := ℝ) j) := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ u j - y j)
      (-(EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
    simpa only [zero_sub] using (hasFDerivAt_const (u j) x).fun_sub (hasFDerivAt_coord j x)
  exact h.fderiv

/-- Fréchet derivative of the `j`-th lower-bound constraint `y ↦ y j - l j`. -/
theorem fderiv_boxNLP_ineqCon_inr {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ ((boxNLP f c l u).ineqCon (Sum.inr j)) x =
      EuclideanSpace.proj (𝕜 := ℝ) j :=
  ((hasFDerivAt_coord j x).sub_const (l j)).fderiv

/-- Gradient of the `j`-th upper-bound constraint `y ↦ u j - y j`. -/
theorem gradient_boxNLP_ineqCon_inl {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ ((boxNLP f c l u).ineqCon (Sum.inl j)) x =
      -(EuclideanSpace.single j (1 : ℝ)) := by
  have h : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ u j - y j)
      (-(EuclideanSpace.single j (1 : ℝ))) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ u j - y j)
        (-(EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
      simpa only [zero_sub] using (hasFDerivAt_const (u j) x).fun_sub (hasFDerivAt_coord j x)
    convert h1 using 1
    ext v
    simp [EuclideanSpace.inner_single_left]
  exact h.gradient

/-- Gradient of the `j`-th lower-bound constraint `y ↦ y j - l j`. -/
theorem gradient_boxNLP_ineqCon_inr {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ ((boxNLP f c l u).ineqCon (Sum.inr j)) x =
      EuclideanSpace.single j (1 : ℝ) := by
  have h : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j - l j)
      (EuclideanSpace.single j (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasFDerivAt_coord j x).sub_const (l j) using 1
    ext v
    simp [EuclideanSpace.inner_single_left]
  exact h.gradient

/-- Smoothness (`ContDiffAt`) of every affine box inequality constraint in `boxNLP`. -/
theorem contDiffAt_boxNLP_ineqCon {n m : ℕ} {k : WithTop ℕ∞}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (j : Fin n ⊕ Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ k ((boxNLP f c l u).ineqCon j) x := by
  cases j with
  | inl j => exact contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  | inr j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.sub contDiffAt_const

private lemma sum_smul_single_eq_toLp {n : ℕ} (z : Fin n → ℝ) :
    (∑ j : Fin n, z j • EuclideanSpace.single j (1 : ℝ)) = WithLp.toLp 2 z := by
  ext k
  simp [Pi.single_apply]

end BoxNLP

/-! ### 2. Box-Constrained Lagrangian -/

section BoxLagrangian

/-- Box-constrained Lagrangian on `EuclideanSpace ℝ (Fin n)`:
$\mathcal{L}(x, \lambda, z_+, z_-) = f(x) + c(x)^T \lambda + (x - u)^T z_+ - (x - l)^T z_-$. -/
def boxLagrangian {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) : ℝ :=
  f x + (∑ i, c x i * lam i) + (∑ j, (x j - u j) * zPlus j) - ∑ j, (x j - l j) * zMinus j

/-- Definitional unfolding of `boxLagrangian`. -/
theorem boxLagrangian_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ) :
    boxLagrangian f c l u = fun x lam zPlus zMinus ↦
      f x + (∑ i, c x i * lam i) + (∑ j, (x j - u j) * zPlus j) -
        ∑ j, (x j - l j) * zMinus j := by rfl

/-- Pointwise evaluation of `boxLagrangian`. -/
@[simp, grind =] theorem boxLagrangian_apply {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) :
    boxLagrangian f c l u x lam zPlus zMinus =
      f x + (∑ i, c x i * lam i) + (∑ j, (x j - u j) * zPlus j) -
        ∑ j, (x j - l j) * zMinus j := by rfl

/-- Exact bridge between `boxLagrangian` and `(boxNLP f c l u).lagrangian` with negated equality
multipliers `-lam` and concatenated bound multipliers `Sum.elim zPlus zMinus`. -/
theorem boxLagrangian_eq_lagrangian {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) :
    boxLagrangian f c l u x lam zPlus zMinus =
      (boxNLP f c l u).lagrangian x (-lam) (Sum.elim zPlus zMinus) := by
  rw [boxLagrangian_apply, (boxNLP f c l u).lagrangian_apply, boxNLP_obj, Fintype.sum_sum_type]
  have hEq : (∑ i : Fin m, (-lam) i * (boxNLP f c l u).eqCon i x) =
      -(∑ i : Fin m, c x i * lam i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.neg_apply, boxNLP_eqCon]
    ring
  have hInl : (∑ j : Fin n, Sum.elim zPlus zMinus (Sum.inl j) *
      (boxNLP f c l u).ineqCon (Sum.inl j) x) = -(∑ j : Fin n, (x j - u j) * zPlus j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Sum.elim_inl, boxNLP_ineqCon_inl]
    ring
  have hInr : (∑ j : Fin n, Sum.elim zPlus zMinus (Sum.inr j) *
      (boxNLP f c l u).ineqCon (Sum.inr j) x) = ∑ j : Fin n, (x j - l j) * zMinus j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Sum.elim_inr, boxNLP_ineqCon_inr]
    ring
  rw [hEq, hInl, hInr]
  ring

/-- `HasGradientAt` formula for `y ↦ boxLagrangian f c l u y lam zPlus zMinus`. -/
theorem hasGradientAt_boxLagrangian {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ}
    {f' : EuclideanSpace ℝ (Fin n)} {c' : Fin m → EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f f' x) (hc : ∀ i, HasGradientAt (fun y ↦ c y i) (c' i) x) :
    HasGradientAt (fun y ↦ boxLagrangian f c l u y lam zPlus zMinus)
      (f' + (∑ i, lam i • c' i) + WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus) x := by
  have hfun : (fun y ↦ boxLagrangian f c l u y lam zPlus zMinus) =
      fun y ↦ (boxNLP f c l u).lagrangian y (-lam) (Sum.elim zPlus zMinus) :=
    funext fun y ↦ boxLagrangian_eq_lagrangian f c l u y lam zPlus zMinus
  rw [hfun]
  have hIneq : ∀ j : Fin n ⊕ Fin n, HasGradientAt ((boxNLP f c l u).ineqCon j)
      (Sum.elim (fun k ↦ -(EuclideanSpace.single k (1 : ℝ)))
        (fun k ↦ EuclideanSpace.single k (1 : ℝ)) j) x := by
    rintro (k | k)
    · rw [Sum.elim_inl, ← gradient_boxNLP_ineqCon_inl f c l u k x]
      exact ((contDiffAt_boxNLP_ineqCon (k := 1) f c l u (Sum.inl k) x).differentiableAt
        one_ne_zero).hasGradientAt
    · rw [Sum.elim_inr, ← gradient_boxNLP_ineqCon_inr f c l u k x]
      exact ((contDiffAt_boxNLP_ineqCon (k := 1) f c l u (Sum.inr k) x).differentiableAt
        one_ne_zero).hasGradientAt
  have hgrad :=
    (boxNLP f c l u).hasGradientAt_lagrangian (μ := -lam) (lam := Sum.elim zPlus zMinus)
      hf hc hIneq
  convert hgrad using 1
  rw [Fintype.sum_sum_type]
  have h1 : (∑ i : Fin m, (-lam) i • c' i) = -(∑ i : Fin m, lam i • c' i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have h2 : (∑ j : Fin n, Sum.elim zPlus zMinus (Sum.inl j) •
      Sum.elim (fun k ↦ -(EuclideanSpace.single k (1 : ℝ)))
        (fun k ↦ EuclideanSpace.single k (1 : ℝ)) (Sum.inl j)) = -WithLp.toLp 2 zPlus := by
    rw [← sum_smul_single_eq_toLp zPlus, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have h3 : (∑ j : Fin n, Sum.elim zPlus zMinus (Sum.inr j) •
      Sum.elim (fun k ↦ -(EuclideanSpace.single k (1 : ℝ)))
        (fun k ↦ EuclideanSpace.single k (1 : ℝ)) (Sum.inr j)) = WithLp.toLp 2 zMinus := by
    rw [← sum_smul_single_eq_toLp zMinus]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [h1, h2, h3]
  abel

/-- Gradient formula for `y ↦ boxLagrangian f c l u y lam zPlus zMinus`. -/
theorem gradient_boxLagrangian {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (fun y ↦ c y i) x) :
    ∇ (fun y ↦ boxLagrangian f c l u y lam zPlus zMinus) x =
      ∇ f x + (∑ i, lam i • ∇ (fun y ↦ c y i) x) +
        WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus :=
  (hasGradientAt_boxLagrangian hf.hasGradientAt fun i ↦ (hc i).hasGradientAt).gradient

end BoxLagrangian

/-! ### 3. First-Order Box-Constrained KKT Conditions -/

section BoxKKT

/-- First-order Karush–Kuhn–Tucker conditions for the box-constrained nonlinear program at
`(x, lam, zPlus, zMinus)`: gradient stationarity, primal equality and box feasibility, dual
nonnegativity, and dot-product complementarity. -/
def IsBoxKKTPoint {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) : Prop :=
  (∇ f x + (∑ i, lam i • ∇ (fun y ↦ c y i) x) +
    WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus = 0) ∧
  (∀ i, c x i = 0) ∧
  (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
  (∀ j, 0 ≤ zPlus j) ∧
  (∀ j, 0 ≤ zMinus j) ∧
  (∑ j, (x j - u j) * zPlus j = 0) ∧
  (∑ j, (x j - l j) * zMinus j = 0)

/-- Definitional unfolding of `IsBoxKKTPoint`. -/
theorem isBoxKKTPoint_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) :
    IsBoxKKTPoint f c l u x lam zPlus zMinus =
      ((∇ f x + (∑ i, lam i • ∇ (fun y ↦ c y i) x) +
        WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus = 0) ∧
      (∀ i, c x i = 0) ∧
      (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ j, 0 ≤ zPlus j) ∧
      (∀ j, 0 ≤ zMinus j) ∧
      (∑ j, (x j - u j) * zPlus j = 0) ∧
      (∑ j, (x j - l j) * zMinus j = 0)) := by rfl

/-- Logical equivalence unfolding `IsBoxKKTPoint`. -/
@[simp, grind =] theorem isBoxKKTPoint_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) :
    IsBoxKKTPoint f c l u x lam zPlus zMinus ↔
      (∇ f x + (∑ i, lam i • ∇ (fun y ↦ c y i) x) +
        WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus = 0) ∧
      (∀ i, c x i = 0) ∧
      (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ j, 0 ≤ zPlus j) ∧
      (∀ j, 0 ≤ zMinus j) ∧
      (∑ j, (x j - u j) * zPlus j = 0) ∧
      (∑ j, (x j - l j) * zMinus j = 0) := Iff.rfl

/-- Gradient stationarity projection from `IsBoxKKTPoint`. -/
theorem IsBoxKKTPoint.stationarity {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ}
    (h : IsBoxKKTPoint f c l u x lam zPlus zMinus) :
    ∇ f x + (∑ i, lam i • ∇ (fun y ↦ c y i) x) +
      WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus = 0 := h.1

/-- Equality feasibility projection from `IsBoxKKTPoint`. -/
theorem IsBoxKKTPoint.eq_feasible {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ}
    (h : IsBoxKKTPoint f c l u x lam zPlus zMinus) (i : Fin m) : c x i = 0 := h.2.1 i

/-- Box-bound feasibility projection from `IsBoxKKTPoint`. -/
theorem IsBoxKKTPoint.box_feasible {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ}
    (h : IsBoxKKTPoint f c l u x lam zPlus zMinus) (j : Fin n) : l j ≤ x j ∧ x j ≤ u j :=
  h.2.2.1 j

/-- Dual feasibility `0 ≤ zPlus j` projection from `IsBoxKKTPoint`. -/
theorem IsBoxKKTPoint.zPlus_nonneg {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ}
    (h : IsBoxKKTPoint f c l u x lam zPlus zMinus) (j : Fin n) : 0 ≤ zPlus j := h.2.2.2.1 j

/-- Dual feasibility `0 ≤ zMinus j` projection from `IsBoxKKTPoint`. -/
theorem IsBoxKKTPoint.zMinus_nonneg {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ}
    (h : IsBoxKKTPoint f c l u x lam zPlus zMinus) (j : Fin n) : 0 ≤ zMinus j := h.2.2.2.2.1 j

/-- Upper-bound dot-product complementarity projection from `IsBoxKKTPoint`. -/
theorem IsBoxKKTPoint.dot_compl_upper {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ}
    (h : IsBoxKKTPoint f c l u x lam zPlus zMinus) : ∑ j, (x j - u j) * zPlus j = 0 :=
  h.2.2.2.2.2.1

/-- Lower-bound dot-product complementarity projection from `IsBoxKKTPoint`. -/
theorem IsBoxKKTPoint.dot_compl_lower {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ}
    (h : IsBoxKKTPoint f c l u x lam zPlus zMinus) : ∑ j, (x j - l j) * zMinus j = 0 :=
  h.2.2.2.2.2.2

/-- Coordinatewise upper-bound complementarity deduced from primal/dual feasibility and the
dot-product complementarity identity. -/
theorem IsBoxKKTPoint.compl_upper {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ}
    (h : IsBoxKKTPoint f c l u x lam zPlus zMinus) (j : Fin n) :
    (x j - u j) * zPlus j = 0 := by
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (u k - x k) * zPlus k := fun k _ ↦
    mul_nonneg (sub_nonneg.2 (h.box_feasible k).2) (h.zPlus_nonneg k)
  have hsum : ∑ k : Fin n, (u k - x k) * zPlus k = 0 := by
    have hneg : ∑ k : Fin n, (u k - x k) * zPlus k = -(∑ k : Fin n, (x k - u k) * zPlus k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hneg, h.dot_compl_upper, neg_zero]
  have hk := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum j (Finset.mem_univ j)
  linarith

/-- Coordinatewise lower-bound complementarity deduced from primal/dual feasibility and the
dot-product complementarity identity. -/
theorem IsBoxKKTPoint.compl_lower {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ}
    (h : IsBoxKKTPoint f c l u x lam zPlus zMinus) (j : Fin n) :
    (x j - l j) * zMinus j = 0 := by
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (x k - l k) * zMinus k := fun k _ ↦
    mul_nonneg (sub_nonneg.2 (h.box_feasible k).1) (h.zMinus_nonneg k)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h.dot_compl_lower j (Finset.mem_univ j)

private lemma boxNLP_gradient_stationarity_eq {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) :
    ∇ (boxNLP f c l u).obj x -
      (∑ i, (-lam) i • ∇ ((boxNLP f c l u).eqCon i) x) -
      (∑ j, Sum.elim zPlus zMinus j • ∇ ((boxNLP f c l u).ineqCon j) x) =
    ∇ f x + (∑ i, lam i • ∇ (fun y ↦ c y i) x) +
      WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus := by
  rw [boxNLP_obj, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin m, (-lam) i • ∇ ((boxNLP f c l u).eqCon i) x) =
      -(∑ i : Fin m, lam i • ∇ (fun y ↦ c y i) x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.neg_apply, neg_smul]
      rfl
  have h2 : (∑ j : Fin n, Sum.elim zPlus zMinus (Sum.inl j) •
      ∇ ((boxNLP f c l u).ineqCon (Sum.inl j)) x) = -WithLp.toLp 2 zPlus := by
    rw [← sum_smul_single_eq_toLp zPlus, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Sum.elim_inl, gradient_boxNLP_ineqCon_inl, smul_neg]
  have h3 : (∑ j : Fin n, Sum.elim zPlus zMinus (Sum.inr j) •
      ∇ ((boxNLP f c l u).ineqCon (Sum.inr j)) x) = WithLp.toLp 2 zMinus := by
    rw [← sum_smul_single_eq_toLp zMinus]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Sum.elim_inr, gradient_boxNLP_ineqCon_inr]
  rw [h1, h2, h3]
  abel

/-- Exact equivalence between `IsBoxKKTPoint` and `NonlinearProgram.IsKKTPoint` on
`boxNLP f c l u` with multipliers `(-lam, Sum.elim zPlus zMinus)`. -/
theorem isBoxKKTPoint_iff_isKKTPoint {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) :
    IsBoxKKTPoint f c l u x lam zPlus zMinus ↔
      (boxNLP f c l u).IsKKTPoint x (-lam) (Sum.elim zPlus zMinus) := by
  rw [(boxNLP f c l u).isKKTPoint_iff_gradient, isFeasible_boxNLP_iff,
    boxNLP_gradient_stationarity_eq]
  constructor
  · intro h
    refine ⟨⟨h.eq_feasible, h.box_feasible⟩, ?_, ?_, h.stationarity⟩
    · rintro (j | j)
      · exact h.zPlus_nonneg j
      · exact h.zMinus_nonneg j
    · rintro (j | j)
      · simp only [Sum.elim_inl, boxNLP_ineqCon_inl]
        linarith [h.compl_upper j]
      · simp only [Sum.elim_inr, boxNLP_ineqCon_inr]
        linarith [h.compl_lower j]
  · rintro ⟨⟨heq, hbox⟩, hdual, hcompl, hstat⟩
    refine ⟨hstat, heq, hbox, fun j ↦ hdual (Sum.inl j), fun j ↦ hdual (Sum.inr j), ?_, ?_⟩
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := hcompl (Sum.inl j)
      simp only [Sum.elim_inl, boxNLP_ineqCon_inl] at hj
      linarith
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := hcompl (Sum.inr j)
      simp only [Sum.elim_inr, boxNLP_ineqCon_inr] at hj
      linarith

/-- Equivalent characterization of `IsBoxKKTPoint` using `∇ (fun y ↦ boxLagrangian ...) x = 0`
when `f` and `c` are differentiable at `x`. -/
theorem isBoxKKTPoint_iff_gradient_boxLagrangian {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (fun y ↦ c y i) x) :
    IsBoxKKTPoint f c l u x lam zPlus zMinus ↔
      (∇ (fun y ↦ boxLagrangian f c l u y lam zPlus zMinus) x = 0) ∧
      (∀ i, c x i = 0) ∧
      (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ j, 0 ≤ zPlus j) ∧
      (∀ j, 0 ≤ zMinus j) ∧
      (∑ j, (x j - u j) * zPlus j = 0) ∧
      (∑ j, (x j - l j) * zMinus j = 0) := by
  rw [isBoxKKTPoint_iff, gradient_boxLagrangian f c l u lam zPlus zMinus hf hc]

/-- **First-order KKT necessity for regular local minimizers of `boxNLP`**:
if `x` is a feasible local minimizer of `f` on `(boxNLP f c l u).feasibleSet`, `f` is
differentiable at `x`, each equality constraint `y ↦ c y i` is $C^1$ at `x`, and LICQ holds at
`x`, then there exist multipliers `(lam, zPlus, zMinus)` satisfying `IsBoxKKTPoint`. -/
theorem exists_isBoxKKTPoint_of_isLocalMinOn_hasLICQ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : (boxNLP f c l u).IsFeasible x)
    (hmin : IsLocalMinOn f (boxNLP f c l u).feasibleSet x)
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, ContDiffAt ℝ 1 (fun y ↦ c y i) x)
    (hlicq : (boxNLP f c l u).HasLICQ x) :
    ∃ (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ),
      IsBoxKKTPoint f c l u x lam zPlus zMinus := by
  obtain ⟨μ, z, hkkt⟩ :=
    (boxNLP f c l u).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hx hmin hf hc
      (fun j ↦ contDiffAt_boxNLP_ineqCon f c l u j x) hlicq
  refine ⟨-μ, fun j ↦ z (Sum.inl j), fun j ↦ z (Sum.inr j), ?_⟩
  rw [isBoxKKTPoint_iff_isKKTPoint, neg_neg]
  have hz : Sum.elim (fun j ↦ z (Sum.inl j)) (fun j ↦ z (Sum.inr j)) = z := by
    funext k; cases k <;> rfl
  rwa [hz]

/-- **Unique first-order KKT multipliers under LICQ for `boxNLP`**:
under the hypotheses of `exists_isBoxKKTPoint_of_isLocalMinOn_hasLICQ`, the multiplier triple
`(lam, zPlus, zMinus)` satisfying `IsBoxKKTPoint` is unique. -/
theorem existsUnique_isBoxKKTPoint_of_isLocalMinOn_hasLICQ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : (boxNLP f c l u).IsFeasible x)
    (hmin : IsLocalMinOn f (boxNLP f c l u).feasibleSet x)
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, ContDiffAt ℝ 1 (fun y ↦ c y i) x)
    (hlicq : (boxNLP f c l u).HasLICQ x) :
    ∃! p : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      IsBoxKKTPoint f c l u x p.1 p.2.1 p.2.2 := by
  obtain ⟨lam, zPlus, zMinus, hkkt⟩ :=
    exists_isBoxKKTPoint_of_isLocalMinOn_hasLICQ f c l u hx hmin hf hc hlicq
  refine ⟨(lam, zPlus, zMinus), hkkt, fun q hq ↦ ?_⟩
  have h1 := (isBoxKKTPoint_iff_isKKTPoint f c l u x q.1 q.2.1 q.2.2).1 hq
  have h2 := (isBoxKKTPoint_iff_isKKTPoint f c l u x lam zPlus zMinus).1 hkkt
  obtain ⟨hμ, hz⟩ := h1.unique_multipliers_of_hasLICQ hlicq h2
  have hlam : q.1 = lam := neg_injective hμ
  have hzPlus : q.2.1 = zPlus := funext fun j ↦ by
    simpa using congr_fun hz (Sum.inl j)
  have hzMinus : q.2.2 = zMinus := funext fun j ↦ by
    simpa using congr_fun hz (Sum.inr j)
  exact Prod.ext hlam (Prod.ext hzPlus hzMinus)

end BoxKKT

end Papers.arxiv_2201_11926
