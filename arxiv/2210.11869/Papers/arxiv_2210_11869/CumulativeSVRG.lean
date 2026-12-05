module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Alexander Gasnikov,
   and Martin Takáč, "Effects of momentum scaling for SGD", arXiv:2210.11869 (v1),
   https://arxiv.org/abs/2210.11869. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2210_11869.OneStepDescent

/-!
# Scaled L-SVRG Estimator, Hutchinson Diagonal Bounds, and One-Step Lyapunov Descent

Formalization of the `Scaled L-SVRG` stochastic variance-reduced gradient estimator, Hutchinson
diagonal Hessian approximation and nonnegative truncation bounds, preconditioner-variation bounds,
and one-step Lyapunov decrease from Section 3 (`short_sections/cumulative.tex`) and Appendix B.6
(`short_sections/omitted_proofs.tex`, lines 78–120) of Dmitry A. Pasechnyuk, Alexander Gasnikov,
and Martin Takáč, *"Effects of momentum scaling for SGD"* (`arXiv:2210.11869v1`). Multi-step
trajectory expectations, harmonic-average convergence (`Theorem \ref{convergence}`), adaptive
momentum schedules, and counterexample/witness constructions live in `CumulativeConvergence.lean`.

## Main declarations

* `lsvrgGrad`, `mean_lsvrgGrad`,
  `mean_sq_precondDualNorm_lsvrgGrad_le`: L-SVRG variance-reduced gradient estimator,
  unbiasedness, and second-moment bound $3 \|\nabla f(x_t)\|_{P_t}^{* 2} + 6 L_t^2 \|x_t -
  y_t\|_{P_t}^2$.
* `hutchinsonDiag`, `abs_hutchinsonDiag_apply_le`,
  `abs_hutchinsonDiag_apply_le_sqrt_dim_mul`,
  `hutchinsonDiagPos`, `isDiag_hutchinsonDiagPos`,
  `posSemidef_hutchinsonDiagPos`,
  `abs_hutchinsonDiagPos_apply_le_sqrt_dim_mul`,
  `abs_momentumPrecondStep_apply_le`,
  `abs_momentumPrecondStep_sub_apply_le`,
  `precondQuad_momentumPrecondStep_sub_le`: Hutchinson diagonal Hessian approximation
  $z \circ H z$, nonnegative diagonal truncation, row-sum and $\sqrt{n} L$ bounds, invariant
  diagonal bound $\Gamma$, and preconditioner-shift quadratic bound
  $2 \Gamma (1 - \beta_{t+1}) \|v\|_2^2$.
* `scaledLsvrgLyapunov`, `lsvrg_ref_point_mean_sq_le`,
  `lsvrg_step_size_sufficient`, `scaledLsvrg_one_step_lyapunov_le`:
  Lyapunov function $V_t = f(x_t) - f(x_*) + a_t \|x_t - y_t\|_{P_t}^2$, reference-point expectation
  estimate, step-size sufficiency, and one-step Lyapunov descent inequality.

## Source correspondence

* `short_sections/cumulative.tex` (lines 1, 20–39) & `short_sections/omitted_proofs.tex`
  (lines 84–87): `lsvrgGrad`, `mean_lsvrgGrad`,
  `mean_sq_precondDualNorm_lsvrgGrad_le`.
* `short_sections/cumulative.tex` (lines 34–35) & `short_sections/omitted_proofs.tex`
  (lines 89–100): `hutchinsonDiag`, `abs_hutchinsonDiag_apply_le`,
  `abs_hutchinsonDiag_apply_le_sqrt_dim_mul`, `hutchinsonDiagPos`,
  `isDiag_hutchinsonDiagPos`, `posSemidef_hutchinsonDiagPos`,
  `abs_hutchinsonDiagPos_apply_le_sqrt_dim_mul`,
  `abs_momentumPrecondStep_apply_le`,
  `abs_momentumPrecondStep_sub_apply_le`,
  `precondQuad_momentumPrecondStep_sub_le`.
* `short_sections/cumulative.tex` (`\label{convergence}`, lines 6–14) &
  `short_sections/omitted_proofs.tex` (lines 80–120): `scaledLsvrgLyapunov`,
  `lsvrg_ref_point_mean_sq_le`, `lsvrg_step_size_sufficient`,
  `scaledLsvrg_one_step_lyapunov_le`.

## Formalization notes

None.
-/

@[expose] public section

open InnerProductSpace
open scoped Matrix

namespace Papers.arxiv_2210_11869

open Optimization

/-! ### L-SVRG Variance-Reduced Gradient Estimator -/

section LsvrgEstimator

variable {m n : ℕ}

/-- **L-SVRG variance-reduced gradient estimator**
$g_t = \nabla f_{i_t}(x_t) - \nabla f_{i_t}(y_t) + \nabla f(y_t)$
(`short_sections/cumulative.tex`, line 28). -/
noncomputable def lsvrgGrad (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  gradient (f i) x - gradient (f i) y + gradient (finiteSumObj f) y

theorem lsvrgGrad_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    lsvrgGrad f x y i = gradient (f i) x - gradient (f i) y + gradient (finiteSumObj f) y := rfl

@[simp, grind =]
theorem lsvrgGrad_self (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    lsvrgGrad f x x i = gradient (finiteSumObj f) x := by
  simp [lsvrgGrad_def]

/-- **Unbiasedness of `lsvrgGrad`** under uniform sampling of `i : Fin m` (`m ≠ 0`):
`(1 / m) • ∑ i, lsvrgGrad f x y i = gradient (finiteSumObj f) x`. -/
theorem mean_lsvrgGrad [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hfx : ∀ i, DifferentiableAt ℝ (f i) x)
    (hfy : ∀ i, DifferentiableAt ℝ (f i) y) :
    (1 / (m : ℝ)) • ∑ i : Fin m, lsvrgGrad f x y i = gradient (finiteSumObj f) x := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [lsvrgGrad_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_sub, ← gradient_finiteSumObj hfx,
    ← gradient_finiteSumObj hfy, smul_smul, one_div_mul_cancel hm_ne, one_smul, sub_add_cancel]

private lemma sq_le_three_sum_of_tri {ng n0 n1 n2 B : ℝ}
    (h0 : 0 ≤ ng) (htri : ng ≤ n0 + n1 + n2) (h1 : n1 ^ 2 ≤ B) (h2 : n2 ^ 2 ≤ B) :
    ng ^ 2 ≤ 3 * n0 ^ 2 + 6 * B := by
  have hsq1 : ng ^ 2 ≤ (n0 + n1 + n2) ^ 2 := pow_le_pow_left₀ h0 htri 2
  have hsq2 : (n0 + n1 + n2) ^ 2 ≤ 3 * (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) := by
    have hdiff : 0 ≤ (n0 - n1) ^ 2 + (n1 - n2) ^ 2 + (n2 - n0) ^ 2 := by positivity
    linarith
  linarith

/-- **Second-moment bound for `lsvrgGrad`** in `precondDualNorm P`
(`short_sections/omitted_proofs.tex`, line 86): if each component gradient is `L_t`-Lipschitz
between `x` and `y` in `P`-norm (`P.PosDef`), then
`(1 / m) * ∑ i, precondDualNorm P (lsvrgGrad f x y i) ^ 2 ≤
  3 * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 +
    6 * L_t ^ 2 * precondNorm P (x - y) ^ 2`. -/
theorem mean_sq_precondDualNorm_lsvrgGrad_le [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {x y : EuclideanSpace ℝ (Fin n)} (hfx : ∀ i, DifferentiableAt ℝ (f i) x)
    (hfy : ∀ i, DifferentiableAt ℝ (f i) y) {L_t : ℝ}
    (hlip : ∀ i, precondDualNorm P (gradient (f i) x - gradient (f i) y) ≤
      L_t * precondNorm P (x - y)) :
    (1 / (m : ℝ)) * ∑ i : Fin m, precondDualNorm P (lsvrgGrad f x y i) ^ 2 ≤
      3 * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 +
        6 * L_t ^ 2 * precondNorm P (x - y) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hgrad_diff :
      gradient (finiteSumObj f) y - gradient (finiteSumObj f) x =
        (1 / (m : ℝ)) • ∑ i : Fin m, (gradient (f i) y - gradient (f i) x) := by
    rw [gradient_finiteSumObj hfy, gradient_finiteSumObj hfx, ← smul_sub, Finset.sum_sub_distrib]
  have havg_lip :
      precondDualNorm P (gradient (finiteSumObj f) y - gradient (finiteSumObj f) x) ≤
        L_t * precondNorm P (x - y) := by
    rw [hgrad_diff, precondDualNorm_smul, abs_of_pos (one_div_pos.mpr hm_pos)]
    have hsum_tri :
        precondDualNorm P (∑ i : Fin m, (gradient (f i) y - gradient (f i) x)) ≤
          ∑ i : Fin m, precondDualNorm P (gradient (f i) y - gradient (f i) x) := by
      refine Finset.induction_on Finset.univ ?_ ?_
      · simp [precondDualNorm_zero]
      · intro a s ha ih
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have htri := precondDualNorm_add_le hP (gradient (f a) y - gradient (f a) x)
          (∑ i ∈ s, (gradient (f i) y - gradient (f i) x))
        linarith
    have hsum_le :
        ∑ i : Fin m, precondDualNorm P (gradient (f i) y - gradient (f i) x) ≤
          (m : ℝ) * (L_t * precondNorm P (x - y)) := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          precondDualNorm P (gradient (f i) y - gradient (f i) x) ≤
            L_t * precondNorm P (x - y) := fun i _ ↦ by
        rw [← neg_sub, precondDualNorm_neg]
        exact hlip i
      exact (Finset.sum_le_sum hterm).trans (by simp)
    calc (1 / (m : ℝ)) * precondDualNorm P (∑ i : Fin m, (gradient (f i) y - gradient (f i) x))
        ≤ (1 / (m : ℝ)) * ((m : ℝ) * (L_t * precondNorm P (x - y))) :=
          mul_le_mul_of_nonneg_left (hsum_tri.trans hsum_le) (by positivity)
      _ = L_t * precondNorm P (x - y) := by field_simp [hm_pos.ne']
  have havg_sq :
      precondDualNorm P (gradient (finiteSumObj f) y - gradient (finiteSumObj f) x) ^ 2 ≤
        L_t ^ 2 * precondNorm P (x - y) ^ 2 :=
    (pow_le_pow_left₀ (precondDualNorm_nonneg P _) havg_lip 2).trans_eq (mul_pow _ _ 2)
  have hterm_sq : ∀ i : Fin m,
      precondDualNorm P (lsvrgGrad f x y i) ^ 2 ≤
        3 * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 +
          6 * L_t ^ 2 * precondNorm P (x - y) ^ 2 := fun i ↦ by
    have hdecomp : lsvrgGrad f x y i =
        gradient (finiteSumObj f) x + (gradient (f i) x - gradient (f i) y) +
          (gradient (finiteSumObj f) y - gradient (finiteSumObj f) x) := by
      rw [lsvrgGrad_def]; abel
    have htri : precondDualNorm P (lsvrgGrad f x y i) ≤
        precondDualNorm P (gradient (finiteSumObj f) x) +
          precondDualNorm P (gradient (f i) x - gradient (f i) y) +
          precondDualNorm P (gradient (finiteSumObj f) y - gradient (finiteSumObj f) x) := by
      rw [hdecomp]
      have h12 := precondDualNorm_add_le hP
        (gradient (finiteSumObj f) x + (gradient (f i) x - gradient (f i) y))
        (gradient (finiteSumObj f) y - gradient (finiteSumObj f) x)
      have h1 := precondDualNorm_add_le hP
        (gradient (finiteSumObj f) x) (gradient (f i) x - gradient (f i) y)
      linarith
    have hi_sq : precondDualNorm P (gradient (f i) x - gradient (f i) y) ^ 2 ≤
        L_t ^ 2 * precondNorm P (x - y) ^ 2 :=
      (pow_le_pow_left₀ (precondDualNorm_nonneg P _) (hlip i) 2).trans_eq (mul_pow _ _ 2)
    exact (sq_le_three_sum_of_tri (precondDualNorm_nonneg P _) htri hi_sq havg_sq).trans_eq
      (by ring)
  have hsum : ∑ i : Fin m, precondDualNorm P (lsvrgGrad f x y i) ^ 2 ≤
      (m : ℝ) * (3 * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 +
        6 * L_t ^ 2 * precondNorm P (x - y) ^ 2) :=
    (Finset.sum_le_sum fun i _ ↦ hterm_sq i).trans (by simp [mul_add])
  calc (1 / (m : ℝ)) * ∑ i : Fin m, precondDualNorm P (lsvrgGrad f x y i) ^ 2
      ≤ (1 / (m : ℝ)) * ((m : ℝ) * (3 * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 +
          6 * L_t ^ 2 * precondNorm P (x - y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 3 * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 +
          6 * L_t ^ 2 * precondNorm P (x - y) ^ 2 := by field_simp [hm_pos.ne']

end LsvrgEstimator

/-! ### Hutchinson Diagonal Hessian Approximation and Preconditioner Variation -/

section HutchinsonDiagonal

variable {n : ℕ}

/-- **Hutchinson diagonal Hessian estimator** $\mathrm{diag}(z \circ H z)$ for a matrix `H` and
probe vector `z : Fin n → ℝ` (`short_sections/cumulative.tex`, line 35). -/
def hutchinsonDiag (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ z i * (H *ᵥ z) i

theorem hutchinsonDiag_def (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    hutchinsonDiag H z = Matrix.diagonal fun i ↦ z i * (H *ᵥ z) i := rfl

@[simp, grind =]
theorem hutchinsonDiag_apply_self (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) (i : Fin n) :
    hutchinsonDiag H z i i = z i * (H *ᵥ z) i := by
  simp [hutchinsonDiag_def]

theorem isDiag_hutchinsonDiag (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (hutchinsonDiag H z).IsDiag :=
  Matrix.isDiag_diagonal _

theorem isSymm_hutchinsonDiag (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (hutchinsonDiag H z).IsSymm :=
  (isDiag_hutchinsonDiag H z).isSymm

/-- **Row-sum bound for Hutchinson diagonal entries** (`short_sections/omitted_proofs.tex`,
line 92): for any probe vector `z` with `∀ i, |z i| ≤ 1` (in particular Rademacher signs
`z i ∈ {-1, 1}`), `|hutchinsonDiag H z i i| ≤ ∑ j, |H i j|`. -/
theorem abs_hutchinsonDiag_apply_le (H : Matrix (Fin n) (Fin n) ℝ) {z : Fin n → ℝ}
    (hz : ∀ i, |z i| ≤ 1) (i : Fin n) :
    |hutchinsonDiag H z i i| ≤ ∑ j : Fin n, |H i j| := by
  rw [hutchinsonDiag_apply_self, abs_mul, Matrix.mulVec, dotProduct]
  have habs_sum : |∑ j : Fin n, H i j * z j| ≤ ∑ j : Fin n, |H i j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz j)
  calc |z i| * |∑ j : Fin n, H i j * z j|
      ≤ 1 * ∑ j : Fin n, |H i j| :=
        mul_le_mul (hz i) habs_sum (abs_nonneg _) zero_le_one
    _ = ∑ j : Fin n, |H i j| := one_mul _

/-- **Dimension-scaled operator bound for Hutchinson diagonal entries** (Jahani et al. lemma,
`short_sections/omitted_proofs.tex`, line 92): if `∀ i, |z i| ≤ 1` and
`‖Matrix.toEuclideanLin H v‖ ≤ L * ‖v‖` for all `v` (`0 ≤ L`), then
`|hutchinsonDiag H z i i| ≤ √n * L`. -/
theorem abs_hutchinsonDiag_apply_le_sqrt_dim_mul (H : Matrix (Fin n) (Fin n) ℝ) {z : Fin n → ℝ}
    (hz : ∀ i, |z i| ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hH_op : ∀ v : EuclideanSpace ℝ (Fin n), ‖Matrix.toEuclideanLin H v‖ ≤ L * ‖v‖) (i : Fin n) :
    |hutchinsonDiag H z i i| ≤ √(n : ℝ) * L := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let row : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ |H i j|
  have hu_norm : ‖u‖ = √(n : ℝ) := by
    have hsq : ‖u‖ ^ 2 = (n : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [u]
    rw [← Real.sqrt_sq (norm_nonneg u), hsq]
  have hrow_norm : ‖row‖ ≤ L := by
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ H i j
    let ei : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have hw_sq : ‖w‖ ^ 2 = ∑ j : Fin n, H i j ^ 2 :=
      EuclideanSpace.real_norm_sq_eq w
    have hrow_sq : ‖row‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, hw_sq]
      exact Finset.sum_congr rfl fun j _ ↦ sq_abs (H i j)
    have hei_norm : ‖ei‖ = 1 := by
      have hsq : ‖ei‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [ei, Pi.single_apply]
      rw [← Real.sqrt_sq (norm_nonneg ei), hsq, Real.sqrt_one]
    have hinner_w : ⟪Matrix.toEuclideanLin H w, ei⟫_ℝ = ‖w‖ ^ 2 := by
      have hinner_eq : ⟪Matrix.toEuclideanLin H w, ei⟫_ℝ = (H *ᵥ w.ofLp) i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        have hsingle : ∀ j : Fin n, ei.ofLp j = if j = i then 1 else 0 := fun j ↦ by
          simp [ei, Pi.single_apply]
        simp [hsingle]
      rw [hinner_eq, hw_sq, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
    have hw_le_L : ‖w‖ ≤ L := by
      by_cases hw0 : ‖w‖ = 0
      · rw [hw0]; exact hL
      · have hcs := real_inner_le_norm (Matrix.toEuclideanLin H w) ei
        rw [hinner_w, hei_norm, mul_one] at hcs
        have hop := hcs.trans (hH_op w)
        have hsq' : ‖w‖ * ‖w‖ ≤ L * ‖w‖ := by simpa only [sq] using hop
        exact le_of_mul_le_mul_right hsq' (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0))
    have hrow_eq_w : ‖row‖ = ‖w‖ := by
      rw [← Real.sqrt_sq (norm_nonneg row), hrow_sq, Real.sqrt_sq (norm_nonneg w)]
    rwa [hrow_eq_w]
  have hsum_cs : ∑ j : Fin n, |H i j| ≤ √(n : ℝ) * L := by
    have hinner : ⟪u, row⟫_ℝ = ∑ j : Fin n, |H i j| := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_one _
    calc ∑ j : Fin n, |H i j|
        = ⟪u, row⟫_ℝ := hinner.symm
      _ ≤ ‖u‖ * ‖row‖ := real_inner_le_norm u row
      _ ≤ √(n : ℝ) * L := by
          rw [hu_norm]; exact mul_le_mul_of_nonneg_left hrow_norm (Real.sqrt_nonneg _)
  exact (abs_hutchinsonDiag_apply_le H hz i).trans hsum_cs

/-- **Nonnegative truncation of the Hutchinson diagonal estimator**
$\mathrm{diag}(\max((z \circ H z)_i, 0))$, ensuring positive semidefiniteness for momentum
preconditioner updates. -/
def hutchinsonDiagPos (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ max (hutchinsonDiag H z i i) 0

theorem hutchinsonDiagPos_def (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    hutchinsonDiagPos H z = Matrix.diagonal fun i ↦ max (hutchinsonDiag H z i i) 0 := rfl

@[simp, grind =]
theorem hutchinsonDiagPos_apply_self (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) (i : Fin n) :
    hutchinsonDiagPos H z i i = max (hutchinsonDiag H z i i) 0 := by
  simp [hutchinsonDiagPos_def]

/-- `hutchinsonDiagPos H z` is a diagonal matrix. -/
theorem isDiag_hutchinsonDiagPos (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (hutchinsonDiagPos H z).IsDiag :=
  Matrix.isDiag_diagonal _

/-- `hutchinsonDiagPos H z` is positive semidefinite. -/
theorem posSemidef_hutchinsonDiagPos (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (hutchinsonDiagPos H z).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ le_max_right _ _

/-- **Dimension-scaled operator bound for truncated Hutchinson diagonal entries**: if
`∀ i, |z i| ≤ 1`, `0 ≤ L`, and `‖Matrix.toEuclideanLin H v‖ ≤ L * ‖v‖` for all `v`, then
`|hutchinsonDiagPos H z i i| ≤ √n * L`. -/
theorem abs_hutchinsonDiagPos_apply_le_sqrt_dim_mul (H : Matrix (Fin n) (Fin n) ℝ) {z : Fin n → ℝ}
    (hz : ∀ i, |z i| ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hH_op : ∀ v : EuclideanSpace ℝ (Fin n), ‖Matrix.toEuclideanLin H v‖ ≤ L * ‖v‖) (i : Fin n) :
    |hutchinsonDiagPos H z i i| ≤ √(n : ℝ) * L := by
  rw [hutchinsonDiagPos_apply_self, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (abs_hutchinsonDiag_apply_le_sqrt_dim_mul H hz hL hH_op i))
    (by positivity)

/-- **Invariant diagonal entry bound under momentum preconditioner updates** (`0 ≤ β ≤ 1`):
if `|P i i| ≤ Γ` and `|d i i| ≤ Γ`, then `|momentumPrecondStep β P d i i| ≤ Γ`. -/
theorem abs_momentumPrecondStep_apply_le {β Γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {P d : Matrix (Fin n) (Fin n) ℝ} (hP : ∀ i, |P i i| ≤ Γ) (hd : ∀ i, |d i i| ≤ Γ) (i : Fin n) :
    |momentumPrecondStep β P d i i| ≤ Γ := by
  rw [momentumPrecondStep_apply]
  calc |β * P i i + (1 - β) * d i i|
      ≤ |β * P i i| + |(1 - β) * d i i| := abs_add_le _ _
    _ = β * |P i i| + (1 - β) * |d i i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg (sub_nonneg.mpr hβ1)]
    _ ≤ β * Γ + (1 - β) * Γ :=
        add_le_add (mul_le_mul_of_nonneg_left (hP i) hβ0)
          (mul_le_mul_of_nonneg_left (hd i) (sub_nonneg.mpr hβ1))
    _ = Γ := by ring

/-- **Stepwise diagonal variation bound** (Jahani et al. lemma Part 2,
`short_sections/omitted_proofs.tex`, line 93): if `|P i i| ≤ Γ`, `|d i i| ≤ Γ`, and `β ≤ 1`, then
`|momentumPrecondStep β P d i i - P i i| ≤ 2 * (1 - β) * Γ`. -/
theorem abs_momentumPrecondStep_sub_apply_le {β Γ : ℝ} (hβ1 : β ≤ 1)
    {P d : Matrix (Fin n) (Fin n) ℝ} (hP : ∀ i, |P i i| ≤ Γ) (hd : ∀ i, |d i i| ≤ Γ) (i : Fin n) :
    |momentumPrecondStep β P d i i - P i i| ≤ 2 * (1 - β) * Γ := by
  have hdiff : momentumPrecondStep β P d i i - P i i = (1 - β) * (d i i - P i i) := by
    rw [momentumPrecondStep_apply]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hβ1)]
  have hsub : |d i i - P i i| ≤ 2 * Γ := by
    calc |d i i - P i i| ≤ |d i i| + |P i i| := abs_sub _ _
      _ ≤ Γ + Γ := add_le_add (hd i) (hP i)
      _ = 2 * Γ := by ring
  calc (1 - β) * |d i i - P i i|
      ≤ (1 - β) * (2 * Γ) := mul_le_mul_of_nonneg_left hsub (sub_nonneg.mpr hβ1)
    _ = 2 * (1 - β) * Γ := by ring

/-- **Diagonal preconditioner-shift quadratic bound** (`short_sections/omitted_proofs.tex`,
line 99): if `P` and `d` are diagonal with `|P i i| ≤ Γ` and `|d i i| ≤ Γ`, and `β ≤ 1`, then
`precondQuad (momentumPrecondStep β P d) v - precondQuad P v ≤ 2 * Γ * (1 - β) * ‖v‖ ^ 2`. -/
theorem precondQuad_momentumPrecondStep_sub_le {β Γ : ℝ} (hβ1 : β ≤ 1)
    {P d : Matrix (Fin n) (Fin n) ℝ} (hP_diag : P.IsDiag) (hd_diag : d.IsDiag)
    (hP : ∀ i, |P i i| ≤ Γ) (hd : ∀ i, |d i i| ≤ Γ) (v : EuclideanSpace ℝ (Fin n)) :
    precondQuad (momentumPrecondStep β P d) v - precondQuad P v ≤
      2 * Γ * (1 - β) * ‖v‖ ^ 2 := by
  have hP1_diag : (momentumPrecondStep β P d).IsDiag :=
    isDiag_momentumPrecondStep β hP_diag hd_diag
  rw [precondQuad_def, precondQuad_def, EuclideanSpace.real_norm_sq_eq, dotProduct, dotProduct]
  have hmul_P1 : ∀ i : Fin n, (momentumPrecondStep β P d *ᵥ v.ofLp) i =
      momentumPrecondStep β P d i i * v.ofLp i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · intro j _ hji; rw [hP1_diag hji.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hmul_P : ∀ i : Fin n, (P *ᵥ v.ofLp) i = P i i * v.ofLp i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · intro j _ hji; rw [hP_diag hji.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hmul_P1, hmul_P]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hterm : v.ofLp i * (momentumPrecondStep β P d i i * v.ofLp i) -
      v.ofLp i * (P i i * v.ofLp i) =
      (momentumPrecondStep β P d i i - P i i) * v.ofLp i ^ 2 := by ring
  rw [hterm]
  have hcoeff : momentumPrecondStep β P d i i - P i i ≤ 2 * Γ * (1 - β) := by
    calc momentumPrecondStep β P d i i - P i i
        ≤ |momentumPrecondStep β P d i i - P i i| := le_abs_self _
      _ ≤ 2 * (1 - β) * Γ := abs_momentumPrecondStep_sub_apply_le hβ1 hP hd i
      _ = 2 * Γ * (1 - β) := by ring
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

end HutchinsonDiagonal

/-! ### Scaled L-SVRG One-Step Lyapunov Decrease -/

section ScaledLsvrgConvergence

variable {m n : ℕ}

/-- **Lyapunov function for `Scaled L-SVRG`**:
$V_t = f(x_t) - f(x_*) + a_t \|x_t - y_t\|_{P_t}^2$
(`short_sections/omitted_proofs.tex`, line 80). -/
noncomputable def scaledLsvrgLyapunov (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x x_star y : EuclideanSpace ℝ (Fin n)) (a : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  f x - f x_star + a * precondNorm P (x - y) ^ 2

theorem scaledLsvrgLyapunov_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x x_star y : EuclideanSpace ℝ (Fin n)) (a : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    scaledLsvrgLyapunov f x x_star y a P = f x - f x_star + a * precondNorm P (x - y) ^ 2 := rfl

@[simp, grind =]
theorem scaledLsvrgLyapunov_self (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x x_star : EuclideanSpace ℝ (Fin n)) (a : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    scaledLsvrgLyapunov f x x_star x a P = f x - f x_star := by
  simp [scaledLsvrgLyapunov_def, precondNorm_zero]

/-- **Expected reference-point distance bound in `P_t`-norm**
(`short_sections/omitted_proofs.tex`, lines 98–101): when $y_{t+1} = x_t$ with probability $p$
and $y_{t+1} = y_t$ with probability $1 - p$ (`0 ≤ p ≤ 1`), for any $b_t > 0$ and $\eta_t \ge 0$,
the joint expectation over uniform $i \in \mathrm{Fin}\,m$ and $y_{t+1}$ satisfies
$\mathbb{E}[\|x_{t+1} - y_{t+1}\|_{P_t}^2] \le \eta_t^2 \mathbb{E}[\|g_t(i)\|_{P_t}^{* 2}] +
  (1 - p)(1 + \eta_t b_t) \|x_t - y_t\|_{P_t}^2 + (1 - p) \frac{\eta_t}{b_t}
  \|\nabla f(x_t)\|_{P_t}^{* 2}$. -/
theorem lsvrg_ref_point_mean_sq_le [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {x y : EuclideanSpace ℝ (Fin n)} (hfx : ∀ i, DifferentiableAt ℝ (f i) x)
    (hfy : ∀ i, DifferentiableAt ℝ (f i) y)
    {p η b : ℝ} (hp1 : p ≤ 1) (hη : 0 ≤ η) (hb : 0 < b) :
    (1 / (m : ℝ)) * ∑ i : Fin m,
        (p * precondNorm P (scaledSgdStep x η P (lsvrgGrad f x y i) - x) ^ 2 +
          (1 - p) * precondNorm P (scaledSgdStep x η P (lsvrgGrad f x y i) - y) ^ 2) ≤
      η ^ 2 * ((1 / (m : ℝ)) * ∑ i : Fin m, precondDualNorm P (lsvrgGrad f x y i) ^ 2) +
        (1 - p) * (1 + η * b) * precondNorm P (x - y) ^ 2 +
        (1 - p) * (η / b) * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpoint : ∀ i : Fin m,
      p * precondNorm P (scaledSgdStep x η P (lsvrgGrad f x y i) - x) ^ 2 +
        (1 - p) * precondNorm P (scaledSgdStep x η P (lsvrgGrad f x y i) - y) ^ 2 =
      η ^ 2 * precondDualNorm P (lsvrgGrad f x y i) ^ 2 +
        (1 - p) * precondNorm P (x - y) ^ 2 -
        2 * (1 - p) * η * ⟪lsvrgGrad f x y i, x - y⟫_ℝ := fun i ↦ by
    have hstep1 : precondNorm P (scaledSgdStep x η P (lsvrgGrad f x y i) - x) ^ 2 =
        η ^ 2 * precondDualNorm P (lsvrgGrad f x y i) ^ 2 := by
      rw [sq_precondNorm_scaledSgdStep_sub hP]
    have hdiff_y : scaledSgdStep x η P (lsvrgGrad f x y i) - y =
        (x - y) - η • WithLp.toLp 2 (P⁻¹ *ᵥ (lsvrgGrad f x y i).ofLp) := by
      rw [scaledSgdStep_def]; abel
    have hstep2 : precondNorm P (scaledSgdStep x η P (lsvrgGrad f x y i) - y) ^ 2 =
        precondNorm P (x - y) ^ 2 - 2 * η * ⟪lsvrgGrad f x y i, x - y⟫_ℝ +
          η ^ 2 * precondDualNorm P (lsvrgGrad f x y i) ^ 2 := by
      rw [hdiff_y, sq_precondNorm hP.posSemidef, precondQuad_sub_eq hP.isHermitian.isSymm,
        ← sq_precondNorm hP.posSemidef, ← sq_precondNorm hP.posSemidef,
        precondNorm_smul, mul_pow, sq_abs, precondNorm_toLp_inv_mulVec hP]
      have hcross : ⟪x - y, WithLp.toLp 2 (P *ᵥ (η • WithLp.toLp 2
          (P⁻¹ *ᵥ (lsvrgGrad f x y i).ofLp)).ofLp)⟫_ℝ =
          η * ⟪lsvrgGrad f x y i, x - y⟫_ℝ := by
        have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
        rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP_det,
          Matrix.one_mulVec, WithLp.toLp_smul, WithLp.toLp_ofLp, inner_smul_right,
          real_inner_comm]
      rw [hcross]; ring
    rw [hstep1, hstep2]; ring
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hmean_inner :
      ∑ i : Fin m, ⟪lsvrgGrad f x y i, x - y⟫_ℝ =
        (m : ℝ) * ⟪gradient (finiteSumObj f) x, x - y⟫_ℝ := by
    have hsum_vec : ∑ i : Fin m, lsvrgGrad f x y i =
        (m : ℝ) • gradient (finiteSumObj f) x := by
      have hm := mean_lsvrgGrad hfx hfy
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      calc ∑ i : Fin m, lsvrgGrad f x y i
          = (m : ℝ) • ((1 / (m : ℝ)) • ∑ i : Fin m, lsvrgGrad f x y i) := by
            rw [smul_smul, mul_one_div_cancel hm_ne, one_smul]
        _ = (m : ℝ) • gradient (finiteSumObj f) x := by rw [hm]
    rw [← sum_inner, hsum_vec, inner_smul_left, starRingEnd_apply, star_trivial]
  rw [hmean_inner]
  have hfy_bound : -2 * ⟪gradient (finiteSumObj f) x, x - y⟫_ℝ ≤
      (1 / b) * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 +
        b * precondNorm P (x - y) ^ 2 := by
    have hneg : -⟪gradient (finiteSumObj f) x, x - y⟫_ℝ =
        ⟪-gradient (finiteSumObj f) x, x - y⟫_ℝ := (inner_neg_left _ _).symm
    have h := two_mul_inner_le_fenchel_young hP (-gradient (finiteSumObj f) x) (x - y) hb
    rw [precondDualNorm_neg] at h
    linarith
  have hscaled_fy :
      (1 - p) * η * (-(2 * ⟪gradient (finiteSumObj f) x, x - y⟫_ℝ)) ≤
        (1 - p) * η * ((1 / b) * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 +
          b * precondNorm P (x - y) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h1p hη)
  have halg :
      (1 / (m : ℝ)) * (η ^ 2 * ∑ i : Fin m, precondDualNorm P (lsvrgGrad f x y i) ^ 2 +
          (m : ℝ) * ((1 - p) * precondNorm P (x - y) ^ 2) -
          2 * (1 - p) * η * ((m : ℝ) * ⟪gradient (finiteSumObj f) x, x - y⟫_ℝ)) =
        η ^ 2 * ((1 / (m : ℝ)) * ∑ i : Fin m, precondDualNorm P (lsvrgGrad f x y i) ^ 2) +
          (1 - p) * precondNorm P (x - y) ^ 2 +
          (1 - p) * η * (-(2 * ⟪gradient (finiteSumObj f) x, x - y⟫_ℝ)) := by
    field_simp [hm_pos.ne']; ring
  have hrhs :
      (1 - p) * precondNorm P (x - y) ^ 2 +
        (1 - p) * η * ((1 / b) * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 +
          b * precondNorm P (x - y) ^ 2) =
      (1 - p) * (1 + η * b) * precondNorm P (x - y) ^ 2 +
        (1 - p) * (η / b) * precondDualNorm P (gradient (finiteSumObj f) x) ^ 2 := by ring
  rw [halg]
  linarith

/-- **Step-size sufficiency for `Scaled L-SVRG`** (`short_sections/omitted_proofs.tex`,
lines 112–117 & footnote 1): with $a_{t+1} = L_t$ and $b_t = p / \eta_t$, if $0 < p < 1$,
$0 < L_t$, $\alpha^2 p^2 \le p^2 - 1 + a_t / L_t$, and
$0 < \eta_t \le \min\{\frac{\alpha p}{3}, \frac{3}{4} \frac{p}{5 p + 1}\} \frac{1}{L_t}$,
then both Lyapunov coefficient inequalities hold:
1. $1 - (1 - p) \frac{a_{t+1}}{b_t} - 3 a_{t+1} \eta_t - 3 L_t \eta_t \ge \frac{1}{4}$, and
2. $(1 - p)(1 + \eta_t b_t) + 3 \eta_t^2 (\frac{L_t}{a_{t+1}} + 2) L_t^2 \le \frac{a_t}{a_{t+1}}$.
-/
theorem lsvrg_step_size_sufficient {p L_t a_t α η_t : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hL : 0 < L_t)
    (hα_ratio : α ^ 2 * p ^ 2 ≤ p ^ 2 - 1 + a_t / L_t)
    (hη_pos : 0 < η_t)
    (hη_le : η_t ≤ min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1))) * (1 / L_t)) :
    let a_next := L_t
    let b_t := p / η_t
    (1 / 4 ≤ 1 - (1 - p) * (a_next / b_t) - 3 * a_next * η_t - 3 * L_t * η_t) ∧
      ((1 - p) * (1 + η_t * b_t) + 3 * η_t ^ 2 * (L_t / a_next + 2) * L_t ^ 2 ≤ a_t / a_next) := by
  dsimp only
  have hη_le1 : η_t ≤ (α * p / 3) * (1 / L_t) :=
    hη_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hη_le2 : η_t ≤ ((3 / 4) * (p / (5 * p + 1))) * (1 / L_t) :=
    hη_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hLη1 : 3 * (L_t * η_t) ≤ α * p := by
    have hmul : L_t * η_t ≤ α * p / 3 := by
      calc L_t * η_t ≤ L_t * ((α * p / 3) * (1 / L_t)) :=
            mul_le_mul_of_nonneg_left hη_le1 hL.le
        _ = α * p / 3 := by field_simp [hL.ne']
    linarith
  have hLη2 : (5 * p + 1) * (L_t * η_t) ≤ 3 / 4 * p := by
    have hmul : L_t * η_t ≤ (3 / 4) * (p / (5 * p + 1)) := by
      calc L_t * η_t ≤ L_t * (((3 / 4) * (p / (5 * p + 1))) * (1 / L_t)) :=
            mul_le_mul_of_nonneg_left hη_le2 hL.le
        _ = (3 / 4) * (p / (5 * p + 1)) := by field_simp [hL.ne']
    have h5p : 0 < 5 * p + 1 := by linarith
    calc (5 * p + 1) * (L_t * η_t)
        ≤ (5 * p + 1) * ((3 / 4) * (p / (5 * p + 1))) :=
          mul_le_mul_of_nonneg_left hmul h5p.le
      _ = 3 / 4 * p := by field_simp [h5p.ne']
  constructor
  · have hb_div : L_t / (p / η_t) = L_t * η_t / p := by field_simp [hη_pos.ne', hp0.ne']
    rw [hb_div]
    have hmul_p : p * (1 - (1 - p) * (L_t * η_t / p) - 3 * L_t * η_t - 3 * L_t * η_t) =
        p - (5 * p + 1) * (L_t * η_t) := by field_simp [hp0.ne']; ring
    have hpos_p : p * (1 / 4 : ℝ) ≤
        p * (1 - (1 - p) * (L_t * η_t / p) - 3 * L_t * η_t - 3 * L_t * η_t) := by
      rw [hmul_p]; linarith
    exact le_of_mul_le_mul_left hpos_p hp0
  · have hb_mul : η_t * (p / η_t) = p := mul_div_cancel₀ p hη_pos.ne'
    have hL_div : L_t / L_t = 1 := div_self hL.ne'
    rw [hb_mul, hL_div]
    have hsq : (3 * (L_t * η_t)) ^ 2 ≤ (α * p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hLη1 2
    have h9 : 9 * η_t ^ 2 * L_t ^ 2 ≤ α ^ 2 * p ^ 2 := by
      have : (3 * (L_t * η_t)) ^ 2 = 9 * η_t ^ 2 * L_t ^ 2 := by ring
      have : (α * p) ^ 2 = α ^ 2 * p ^ 2 := by ring
      linarith
    linarith

/-- **One-step Lyapunov descent inequality for `Scaled L-SVRG`**
(`short_sections/omitted_proofs.tex`, lines 80–120): if $f$ is $L_t$-smooth in $P_t$-norm along
every candidate step $x_t \to x_{t+1}(i)$, each $f_i$ has $L_t$-Lipschitz gradient between $x_t$
and $y_t$ in $P_t$-norm, $P_t$ and $d_{t+1}$ are diagonal with entries bounded by $\Gamma$ (`0 ≤
\beta_{t+1} \le 1`, $d_{t+1}$ positive semidefinite), and
$\eta_t \le \min\{\frac{\alpha p}{3}, \frac{3}{4}\frac{p}{5p+1}\}\frac{1}{L_t}$ with
$\alpha^2 p^2 \le p^2 - 1 + a_t / L_t$, then with $a_{t+1} = L_t$,
$\mathbb{E}[V_{t+1}] \le V_t - \frac{\eta_t}{4} \|\nabla f(x_t)\|_{P_t}^{* 2} +
  2 L_t \Gamma (1 - \beta_{t+1}) \mathbb{E}[\|x_{t+1} - y_{t+1}\|_2^2]$. -/
theorem scaledLsvrg_one_step_lyapunov_le [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {P_t d_next : Matrix (Fin n) (Fin n) ℝ} (hPt_pd : P_t.PosDef) (hPt_diag : P_t.IsDiag)
    (hd_diag : d_next.IsDiag) (hd_psd : d_next.PosSemidef)
    {Γ β_next : ℝ} (hβ0 : 0 ≤ β_next) (hβ1 : β_next ≤ 1)
    (hPt_bound : ∀ i, |P_t i i| ≤ Γ) (hd_bound : ∀ i, |d_next i i| ≤ Γ)
    {x_t x_star y_t : EuclideanSpace ℝ (Fin n)}
    (hf_diff : ∀ i, Differentiable ℝ (f i))
    {L_t a_t p α η_t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hL : 0 < L_t)
    (hα_ratio : α ^ 2 * p ^ 2 ≤ p ^ 2 - 1 + a_t / L_t)
    (hη_pos : 0 < η_t)
    (hη_le : η_t ≤ min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1))) * (1 / L_t))
    (hseg_smooth : ∀ i : Fin m, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let x_next := scaledSgdStep x_t η_t P_t (lsvrgGrad f x_t y_t i)
      precondDualNorm P_t (gradient (finiteSumObj f) (x_t + s • (x_next - x_t)) -
        gradient (finiteSumObj f) x_t) ≤
        L_t * precondNorm P_t ((x_t + s • (x_next - x_t)) - x_t))
    (hlip_comp : ∀ i : Fin m,
      precondDualNorm P_t (gradient (f i) x_t - gradient (f i) y_t) ≤
        L_t * precondNorm P_t (x_t - y_t)) :
    let P_next := momentumPrecondStep β_next P_t d_next
    let x_next := fun i : Fin m ↦ scaledSgdStep x_t η_t P_t (lsvrgGrad f x_t y_t i)
    (1 / (m : ℝ)) * ∑ i : Fin m,
        (p * scaledLsvrgLyapunov (finiteSumObj f) (x_next i) x_star x_t L_t P_next +
          (1 - p) * scaledLsvrgLyapunov (finiteSumObj f) (x_next i) x_star y_t L_t P_next) ≤
      scaledLsvrgLyapunov (finiteSumObj f) x_t x_star y_t a_t P_t -
        (η_t / 4) * precondDualNorm P_t (gradient (finiteSumObj f) x_t) ^ 2 +
        2 * L_t * Γ * (1 - β_next) *
          ((1 / (m : ℝ)) * ∑ i : Fin m,
            (p * ‖x_next i - x_t‖ ^ 2 + (1 - p) * ‖x_next i - y_t‖ ^ 2)) := by
  dsimp only
  set P_next := momentumPrecondStep β_next P_t d_next
  set x_next : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ scaledSgdStep x_t η_t P_t (lsvrgGrad f x_t y_t i)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hPnext_psd : P_next.PosSemidef :=
    posSemidef_momentumPrecondStep hβ0 hβ1 hPt_pd.posSemidef hd_psd
  have hF_diff : Differentiable ℝ (finiteSumObj f) := by
    intro z
    have hsum : DifferentiableAt ℝ (fun w ↦ ∑ i : Fin m, f i w) z :=
      DifferentiableAt.fun_sum fun i _ ↦ hf_diff i z
    obtain ⟨f', hf'⟩ := hsum
    change DifferentiableAt ℝ (fun w ↦ (1 / (m : ℝ)) • ∑ i : Fin m, f i w) z
    exact ⟨_, hf'.const_smul (1 / (m : ℝ))⟩
  have hf_step : ∀ i : Fin m,
      finiteSumObj f (x_next i) - finiteSumObj f x_star ≤
        (finiteSumObj f x_t - finiteSumObj f x_star) -
          η_t * ⟪gradient (finiteSumObj f) x_t,
            WithLp.toLp 2 (P_t⁻¹ *ᵥ (lsvrgGrad f x_t y_t i).ofLp)⟫_ℝ +
          (L_t * η_t ^ 2 / 2) * precondDualNorm P_t (lsvrgGrad f x_t y_t i) ^ 2 := fun i ↦ by
    have h := scaledSgdStep_le_of_segment_precondSmooth hF_diff hPt_pd (hseg_smooth i)
    linarith
  have hmean_f :
      (1 / (m : ℝ)) * ∑ i : Fin m, (finiteSumObj f (x_next i) - finiteSumObj f x_star) ≤
        (finiteSumObj f x_t - finiteSumObj f x_star) -
          η_t * precondDualNorm P_t (gradient (finiteSumObj f) x_t) ^ 2 +
          (L_t * η_t ^ 2 / 2) *
            ((1 / (m : ℝ)) * ∑ i : Fin m, precondDualNorm P_t (lsvrgGrad f x_t y_t i) ^ 2) := by
    have hsum :
        ∑ i : Fin m, (finiteSumObj f (x_next i) - finiteSumObj f x_star) ≤
          (m : ℝ) * (finiteSumObj f x_t - finiteSumObj f x_star) -
            η_t * ∑ i : Fin m, ⟪gradient (finiteSumObj f) x_t,
              WithLp.toLp 2 (P_t⁻¹ *ᵥ (lsvrgGrad f x_t y_t i).ofLp)⟫_ℝ +
            (L_t * η_t ^ 2 / 2) *
              ∑ i : Fin m, precondDualNorm P_t (lsvrgGrad f x_t y_t i) ^ 2 := by
      calc ∑ i : Fin m, (finiteSumObj f (x_next i) - finiteSumObj f x_star)
          ≤ ∑ i : Fin m, ((finiteSumObj f x_t - finiteSumObj f x_star) -
              η_t * ⟪gradient (finiteSumObj f) x_t,
                WithLp.toLp 2 (P_t⁻¹ *ᵥ (lsvrgGrad f x_t y_t i).ofLp)⟫_ℝ +
              (L_t * η_t ^ 2 / 2) * precondDualNorm P_t (lsvrgGrad f x_t y_t i) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hf_step i
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, ← Finset.mul_sum]
    have hinner_sum :
        ∑ i : Fin m, ⟪gradient (finiteSumObj f) x_t,
            WithLp.toLp 2 (P_t⁻¹ *ᵥ (lsvrgGrad f x_t y_t i).ofLp)⟫_ℝ =
          (m : ℝ) * precondDualNorm P_t (gradient (finiteSumObj f) x_t) ^ 2 := by
      have hvec_sum :
          ∑ i : Fin m, (WithLp.toLp 2 (P_t⁻¹ *ᵥ (lsvrgGrad f x_t y_t i).ofLp) :
              EuclideanSpace ℝ (Fin n)) =
            (m : ℝ) • WithLp.toLp 2 (P_t⁻¹ *ᵥ (gradient (finiteSumObj f) x_t).ofLp) := by
        have hmean_g : ∑ i : Fin m, lsvrgGrad f x_t y_t i =
            (m : ℝ) • gradient (finiteSumObj f) x_t := by
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          calc ∑ i : Fin m, lsvrgGrad f x_t y_t i
              = (m : ℝ) • ((1 / (m : ℝ)) • ∑ i : Fin m, lsvrgGrad f x_t y_t i) := by
                rw [smul_smul, mul_one_div_cancel hm_ne, one_smul]
            _ = (m : ℝ) • gradient (finiteSumObj f) x_t := by
                rw [mean_lsvrgGrad (fun i ↦ hf_diff i x_t) (fun i ↦ hf_diff i y_t)]
        ext j
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcoord := congr_fun (congrArg WithLp.ofLp hmean_g) k
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hcoord
        rw [← Finset.mul_sum, hcoord]
        ring
      rw [← inner_sum, hvec_sum, inner_smul_right, sq_precondDualNorm hPt_pd,
        precondQuad_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        WithLp.ofLp_toLp, dotProduct_comm]
    rw [hinner_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    have halg : (1 / (m : ℝ)) * ((m : ℝ) * (finiteSumObj f x_t - finiteSumObj f x_star) -
        η_t * ((m : ℝ) * precondDualNorm P_t (gradient (finiteSumObj f) x_t) ^ 2) +
        (L_t * η_t ^ 2 / 2) * ∑ i : Fin m, precondDualNorm P_t (lsvrgGrad f x_t y_t i) ^ 2) =
        (finiteSumObj f x_t - finiteSumObj f x_star) -
        η_t * precondDualNorm P_t (gradient (finiteSumObj f) x_t) ^ 2 +
        (L_t * η_t ^ 2 / 2) *
          ((1 / (m : ℝ)) * ∑ i : Fin m, precondDualNorm P_t (lsvrgGrad f x_t y_t i) ^ 2) := by
      field_simp [hm_pos.ne']
    exact hmul.trans_eq halg
  have hshift : ∀ v : EuclideanSpace ℝ (Fin n),
      precondNorm P_next v ^ 2 ≤
        precondNorm P_t v ^ 2 + 2 * Γ * (1 - β_next) * ‖v‖ ^ 2 := fun v ↦ by
    rw [sq_precondNorm hPnext_psd, sq_precondNorm hPt_pd.posSemidef]
    linarith [precondQuad_momentumPrecondStep_sub_le hβ1 hPt_diag hd_diag hPt_bound hd_bound v]
  have hlyap_split :
      (1 / (m : ℝ)) * ∑ i : Fin m,
          (p * scaledLsvrgLyapunov (finiteSumObj f) (x_next i) x_star x_t L_t P_next +
            (1 - p) * scaledLsvrgLyapunov (finiteSumObj f) (x_next i) x_star y_t L_t P_next) ≤
        ((1 / (m : ℝ)) * ∑ i : Fin m, (finiteSumObj f (x_next i) - finiteSumObj f x_star)) +
          L_t * ((1 / (m : ℝ)) * ∑ i : Fin m,
            (p * precondNorm P_t (x_next i - x_t) ^ 2 +
              (1 - p) * precondNorm P_t (x_next i - y_t) ^ 2)) +
          2 * L_t * Γ * (1 - β_next) *
            ((1 / (m : ℝ)) * ∑ i : Fin m,
              (p * ‖x_next i - x_t‖ ^ 2 + (1 - p) * ‖x_next i - y_t‖ ^ 2)) := by
    have hterm : ∀ i : Fin m,
        p * scaledLsvrgLyapunov (finiteSumObj f) (x_next i) x_star x_t L_t P_next +
          (1 - p) * scaledLsvrgLyapunov (finiteSumObj f) (x_next i) x_star y_t L_t P_next ≤
        (finiteSumObj f (x_next i) - finiteSumObj f x_star) +
          L_t * (p * precondNorm P_t (x_next i - x_t) ^ 2 +
            (1 - p) * precondNorm P_t (x_next i - y_t) ^ 2) +
          2 * L_t * Γ * (1 - β_next) *
            (p * ‖x_next i - x_t‖ ^ 2 + (1 - p) * ‖x_next i - y_t‖ ^ 2) := fun i ↦ by
      rw [scaledLsvrgLyapunov_def, scaledLsvrgLyapunov_def]
      have hs1 := mul_le_mul_of_nonneg_left (hshift (x_next i - x_t)) (mul_nonneg hp0.le hL.le)
      have hs2 := mul_le_mul_of_nonneg_left (hshift (x_next i - y_t)) (mul_nonneg h1p hL.le)
      linarith
    have hsum :
        ∑ i : Fin m,
            (p * scaledLsvrgLyapunov (finiteSumObj f) (x_next i) x_star x_t L_t P_next +
              (1 - p) * scaledLsvrgLyapunov (finiteSumObj f) (x_next i) x_star y_t L_t P_next) ≤
          ∑ i : Fin m, (finiteSumObj f (x_next i) - finiteSumObj f x_star) +
            L_t * ∑ i : Fin m, (p * precondNorm P_t (x_next i - x_t) ^ 2 +
              (1 - p) * precondNorm P_t (x_next i - y_t) ^ 2) +
            2 * L_t * Γ * (1 - β_next) *
              ∑ i : Fin m, (p * ‖x_next i - x_t‖ ^ 2 + (1 - p) * ‖x_next i - y_t‖ ^ 2) := by
      calc ∑ i : Fin m,
              (p * scaledLsvrgLyapunov (finiteSumObj f) (x_next i) x_star x_t L_t P_next +
                (1 - p) * scaledLsvrgLyapunov (finiteSumObj f) (x_next i) x_star y_t L_t P_next)
          ≤ ∑ i : Fin m, ((finiteSumObj f (x_next i) - finiteSumObj f x_star) +
              L_t * (p * precondNorm P_t (x_next i - x_t) ^ 2 +
                (1 - p) * precondNorm P_t (x_next i - y_t) ^ 2) +
              2 * L_t * Γ * (1 - β_next) *
                (p * ‖x_next i - x_t‖ ^ 2 + (1 - p) * ‖x_next i - y_t‖ ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    refine hmul.trans_eq ?_
    ring
  have href := lsvrg_ref_point_mean_sq_le hPt_pd
    (fun i ↦ hf_diff i x_t) (fun i ↦ hf_diff i y_t) hp1.le hη_pos.le (div_pos hp0 hη_pos)
  have hvar := mean_sq_precondDualNorm_lsvrgGrad_le hPt_pd
    (fun i ↦ hf_diff i x_t) (fun i ↦ hf_diff i y_t) hlip_comp
  have hsuff := lsvrg_step_size_sufficient hp0 hp1 hL hα_ratio hη_pos hη_le
  set G_sq := precondDualNorm P_t (gradient (finiteSumObj f) x_t) ^ 2
  set D_sq := precondNorm P_t (x_t - y_t) ^ 2
  set M_sq := (1 / (m : ℝ)) * ∑ i : Fin m, precondDualNorm P_t (lsvrgGrad f x_t y_t i) ^ 2
  have hG_nonneg : 0 ≤ G_sq := sq_nonneg _
  have hD_nonneg : 0 ≤ D_sq := sq_nonneg _
  have hcoeff1 : 0 ≤ η_t ^ 2 * (L_t / 2 + L_t) := by positivity
  have hcomb :
      ((finiteSumObj f x_t - finiteSumObj f x_star) - η_t * G_sq + (L_t * η_t ^ 2 / 2) * M_sq) +
        L_t * (η_t ^ 2 * M_sq + (1 - p) * (1 + η_t * (p / η_t)) * D_sq +
          (1 - p) * (η_t / (p / η_t)) * G_sq) ≤
      (finiteSumObj f x_t - finiteSumObj f x_star + a_t * D_sq) - (η_t / 4) * G_sq := by
    have h1 :
        ((finiteSumObj f x_t - finiteSumObj f x_star) - η_t * G_sq + (L_t * η_t ^ 2 / 2) * M_sq) +
          L_t * (η_t ^ 2 * M_sq + (1 - p) * (1 + η_t * (p / η_t)) * D_sq +
            (1 - p) * (η_t / (p / η_t)) * G_sq) =
        (finiteSumObj f x_t - finiteSumObj f x_star) -
          η_t * (1 - (1 - p) * (L_t / (p / η_t))) * G_sq +
          η_t ^ 2 * (L_t / 2 + L_t) * M_sq +
          L_t * ((1 - p) * (1 + η_t * (p / η_t))) * D_sq := by ring
    have h2 : η_t ^ 2 * (L_t / 2 + L_t) * M_sq ≤
        η_t ^ 2 * (L_t / 2 + L_t) * (3 * G_sq + 6 * L_t ^ 2 * D_sq) :=
      mul_le_mul_of_nonneg_left hvar hcoeff1
    have h3 :
        (finiteSumObj f x_t - finiteSumObj f x_star) -
          η_t * (1 - (1 - p) * (L_t / (p / η_t))) * G_sq +
          η_t ^ 2 * (L_t / 2 + L_t) * (3 * G_sq + 6 * L_t ^ 2 * D_sq) +
          L_t * ((1 - p) * (1 + η_t * (p / η_t))) * D_sq ≤
        (finiteSumObj f x_t - finiteSumObj f x_star) -
          η_t * (1 - (1 - p) * (L_t / (p / η_t)) - 3 * L_t * η_t - 3 * L_t * η_t) * G_sq +
          L_t * ((1 - p) * (1 + η_t * (p / η_t)) +
            3 * η_t ^ 2 * (L_t / L_t + 2) * L_t ^ 2) * D_sq := by
      have hL_div : L_t / L_t = 1 := div_self hL.ne'
      rw [hL_div]
      have hrem : 0 ≤ (3 / 2 : ℝ) * η_t ^ 2 * L_t * G_sq := by positivity
      linarith
    have h4 : η_t * (1 / 4 : ℝ) * G_sq ≤
        η_t * (1 - (1 - p) * (L_t / (p / η_t)) - 3 * L_t * η_t - 3 * L_t * η_t) * G_sq :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsuff.1 hη_pos.le) hG_nonneg
    have h5 :
        L_t * ((1 - p) * (1 + η_t * (p / η_t)) + 3 * η_t ^ 2 * (L_t / L_t + 2) * L_t ^ 2) * D_sq ≤
          a_t * D_sq := by
      have hmul := mul_le_mul_of_nonneg_left hsuff.2 hL.le
      rw [mul_div_cancel₀ a_t hL.ne'] at hmul
      exact mul_le_mul_of_nonneg_right hmul hD_nonneg
    linarith
  have hLref := mul_le_mul_of_nonneg_left href hL.le
  rw [scaledLsvrgLyapunov_def]
  linarith

end ScaledLsvrgConvergence

end Papers.arxiv_2210_11869
