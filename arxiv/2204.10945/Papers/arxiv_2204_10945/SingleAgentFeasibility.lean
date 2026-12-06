module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaskaran Grover, Nishant Mohanty, Wenhao
   Luo, Changliu Liu, Katia Sycara, "Noncooperative Herding With Control Barrier Functions:
   Theory and Experiments", arXiv:2204.10945 (v1), https://arxiv.org/abs/2204.10945. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10945.HerdingCBF
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Feasibility of the Minimum-Norm Herding QP in the One-Dog, One-Sheep Case

Formalization of Theorem 1 and Assumption 2 from Section IV of Grover,
Mohanty, Luo, Liu, and Sycara, *Noncooperative Herding With Control Barrier Functions: Theory and
Experiments* (`arXiv:2204.10945v1`).

## Main declarations

* `Papers.arxiv_2204_10945.singleDogJacobian_det`: exact determinant formula
  $\det(\mathbb{J}_{11}^D) = -2k_D^2 / \|\boldsymbol{x}_S - \boldsymbol{x}_D\|^6$.
* `Papers.arxiv_2204_10945.singleHerdingLHS_ne_zero`: non-vanishing of the single-dog herding
  constraint row
  $A^H = (\boldsymbol{x}_p - \boldsymbol{x}_S)^T \mathbb{J}_{11}^D \neq \boldsymbol{0}$
  whenever $k_D \neq 0$, $\boldsymbol{x}_S \neq \boldsymbol{x}_D$, and
  $\boldsymbol{x}_S \neq \boldsymbol{x}_p$.
* `Papers.arxiv_2204_10945.singleSheepJacobian_frobenius_sq`, `singleAgentLambdaM`, and
  `opNorm_toEuclideanLin_le_frobenius`: exact Frobenius norm identity
  $\|\mathbb{J}_{11}^S\|_F^2 = 2k_G^2 + 5k_D^2/\|\boldsymbol{x}_S - \boldsymbol{x}_D\|^6 +
  2k_G k_D / \|\boldsymbol{x}_S - \boldsymbol{x}_D\|^3$, worst-case upper bound $\lambda_M$, and
  operator 2-norm bound $\sigma_{\max}(A) \le \|A\|_F$.
* `Papers.arxiv_2204_10945.singleHerdingRHS_lower_bound`: explicit finite lower bound on $b^H$
  under Assumption 2.
* `Papers.arxiv_2204_10945.theorem_singleDog_singleSheep_qp_feasible`,
  `theorem_singleDog_singleSheep_qp_existsUnique`, and
  `theorem_singleDog_singleSheep_qp_existsUnique_of_mem_compl`: Theorem 1, proving nonemptiness
  of the feasible set and existence and uniqueness
  of the minimum-norm QP solution for $n = 1$ sheep and $m = 1$ dog.
* `Papers.arxiv_2204_10945.singleAgentFeasibility_nonvacuity`: unconditional non-degenerate
  joint-hypothesis witness for Assumption 2 and Theorem 1.
* `Papers.arxiv_2204_10945.paper_theorem1_degeneracy_counterexamples`: explicit counterexamples
  showing that `herdingFeasibleSet` can be empty if any of `k_D ≠ 0`, `x_S ≠ x_D`, or
  `x_S ≠ x_p` is dropped from Theorem 1.

## Source correspondence

* `root.tex`, Theorem 1, Assumption 2,
  and Eqs. (18)–(22) (`root.tex:273-322`).

## Formalization Notes

1. In `root.tex:297`, $\det(\mathbb{J}_{11}^D)$ is printed with denominator
   $\|\boldsymbol{x}_D - \boldsymbol{x}_S\|^3$ instead of
   $\|\boldsymbol{x}_S - \boldsymbol{x}_D\|^6$.
   Both expressions are strictly nonzero whenever $k_D \neq 0$ and
   $\boldsymbol{x}_S \neq \boldsymbol{x}_D$,
   so the non-singularity conclusion holds; `singleDogJacobian_det` formalizes the exact sixth-power
   identity and `paper_eq_det_exponent_typo_counterexample` witnesses the printed exponent slip.
2. In `root.tex:316`, the worst-case Frobenius bound $\lambda_M$ is printed with cross term
   $2 k_G k_D / M_3^2$ instead of $2 |k_G| |k_D| / M_3^3$. `singleAgentLambdaM` and
   `singleSheepJacobian_frobenius_le_lambdaM` formalize the exact $M_3^3$ bound, and
   `paper_eq_lambdaM_exponent_typo_counterexample` witnesses that the $M_3^2$ formula fails for
   $M_3 < 1$.
3. Theorem 1 (`root.tex:273-276`) implicitly assumes non-degeneracy: $k_D \neq 0$,
   $\boldsymbol{x}_S \neq \boldsymbol{x}_D$, and $\boldsymbol{x}_S \neq \boldsymbol{x}_p$
   (the last is discharged automatically from $\boldsymbol{x}_S \in \mathcal{P}^c$ and
   $R_p \ge 0$ in `theorem_singleDog_singleSheep_qp_existsUnique_of_mem_compl`).
   `paper_theorem1_degeneracy_counterexamples` witnesses that omitting any one of these conditions
   renders the QP infeasible.
-/

public section

namespace Papers.arxiv_2204_10945

open scoped RealInnerProductSpace Matrix.Norms.Frobenius

private lemma vec2_norm_sq (z : Vec2) :
    z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Exact determinant of the single-dog, single-sheep Jacobian
$\mathbb{J}_{11}^D = -k_D \nabla_{\boldsymbol{x}_S} \left(
\frac{\boldsymbol{x}_S - \boldsymbol{x}_D}{\|\boldsymbol{x}_S - \boldsymbol{x}_D\|^3}\right)$:
$\det(\mathbb{J}_{11}^D) = \frac{-2k_D^2}{\|\boldsymbol{x}_S - \boldsymbol{x}_D\|^6}$. -/
theorem singleDogJacobian_det (kD : ℝ) {xS xD : Vec2} (hne : xS ≠ xD) :
    (singleJacobianDog kD xS xD).det = -2 * kD ^ 2 / ‖xS - xD‖ ^ 6 := by
  set z : Vec2 := xS - xD
  have hz_eq : xS - xD = z := rfl
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnorm_sq : z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 = ‖z‖ ^ 2 := vec2_norm_sq z
  calc
    (singleJacobianDog kD xS xD).det
      = ((-kD) * (1 / ‖z‖ ^ 3 - 3 * z.ofLp 0 ^ 2 / ‖z‖ ^ 5)) *
          ((-kD) * (1 / ‖z‖ ^ 3 - 3 * z.ofLp 1 ^ 2 / ‖z‖ ^ 5)) -
        ((-kD) * (-3 * z.ofLp 0 * z.ofLp 1 / ‖z‖ ^ 5)) *
          ((-kD) * (-3 * z.ofLp 1 * z.ofLp 0 / ‖z‖ ^ 5)) := by
        simp only [singleJacobianDog_def, jacobianDog_def, Matrix.det_fin_two,
          Matrix.smul_apply, smul_eq_mul, invCubeJacobianMatrix_apply, Fin.isValue,
          ↓reduceIte, zero_ne_one, one_ne_zero, hz_eq]
        field_simp [hzn]
        ring
    _ = kD ^ 2 * (‖z‖ ^ 2 - 3 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2)) / ‖z‖ ^ 8 := by
        field_simp [hzn]
        ring
    _ = -2 * kD ^ 2 / ‖z‖ ^ 6 := by
        rw [hnorm_sq]
        field_simp [hzn]
        ring

/-- Non-singularity of $\mathbb{J}_{11}^D$: whenever $k_D \neq 0$ and
$\boldsymbol{x}_S \neq \boldsymbol{x}_D$, $\det(\mathbb{J}_{11}^D) \neq 0$. -/
theorem singleDogJacobian_det_ne_zero {kD : ℝ} (hkD : kD ≠ 0) {xS xD : Vec2} (hne : xS ≠ xD) :
    (singleJacobianDog kD xS xD).det ≠ 0 := by
  rw [singleDogJacobian_det kD hne]
  have hzn : ‖xS - xD‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hkD)) (pow_ne_zero 6 hzn)

/-- Non-vanishing of the single-dog, single-sheep herding constraint functional $A^H$:
whenever $k_D \neq 0$, $\boldsymbol{x}_S \neq \boldsymbol{x}_D$, and
$\boldsymbol{x}_S \neq \boldsymbol{x}_p$, there exists $\boldsymbol{w} \in \mathbb{R}^2$ such that
$(\boldsymbol{x}_p - \boldsymbol{x}_S)^T \mathbb{J}_{11}^D \boldsymbol{w} \neq 0$. -/
theorem singleHerdingLHS_ne_zero {kD : ℝ} (hkD : kD ≠ 0) {xS xD xP : Vec2}
    (hSD : xS ≠ xD) (hSP : xS ≠ xP) :
    ∃ w : Vec2, ⟪xP - xS, (singleJacobianDog kD xS xD).toEuclideanLin w⟫ ≠ 0 := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := singleJacobianDog kD xS xD
  set y : Vec2 := xP - xS
  set c₀ : ℝ := y.ofLp 0 * J 0 0 + y.ofLp 1 * J 1 0
  set c₁ : ℝ := y.ofLp 0 * J 0 1 + y.ofLp 1 * J 1 1
  refine ⟨WithLp.toLp 2 ![c₀, c₁], ?_⟩
  have hinner : ⟪y, J.toEuclideanLin (WithLp.toLp 2 ![c₀, c₁])⟫ = c₀ ^ 2 + c₁ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have h0 : (J.toEuclideanLin (WithLp.toLp 2 ![c₀, c₁])).ofLp 0 = J 0 0 * c₀ + J 0 1 * c₁ := by
      change (∑ b : Fin 2, J 0 b * (WithLp.toLp 2 ![c₀, c₁]).ofLp b) = _
      simp [Fin.sum_univ_two]
    have h1 : (J.toEuclideanLin (WithLp.toLp 2 ![c₀, c₁])).ofLp 1 = J 1 0 * c₀ + J 1 1 * c₁ := by
      change (∑ b : Fin 2, J 1 b * (WithLp.toLp 2 ![c₀, c₁]).ofLp b) = _
      simp [Fin.sum_univ_two]
    simp only [Fin.isValue, star_trivial, h0, h1, c₀, c₁]
    ring
  rw [hinner]
  intro hzero
  have hc₀ : c₀ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
  have hc₁ : c₁ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
  have hdet : J.det ≠ 0 := singleDogJacobian_det_ne_zero hkD hSD
  have hdet_eq : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have hy₀ : y.ofLp 0 * J.det = 0 := by
    rw [hdet_eq]
    have hlin : c₀ * J 1 1 - c₁ * J 1 0 = y.ofLp 0 * (J 0 0 * J 1 1 - J 0 1 * J 1 0) := by
      simp only [c₀, c₁]
      ring
    rw [hc₀, hc₁] at hlin
    linarith
  have hy₁ : y.ofLp 1 * J.det = 0 := by
    rw [hdet_eq]
    have hlin : c₁ * J 0 0 - c₀ * J 0 1 = y.ofLp 1 * (J 0 0 * J 1 1 - J 0 1 * J 1 0) := by
      simp only [c₀, c₁]
      ring
    rw [hc₀, hc₁] at hlin
    linarith
  have hy₀' : y.ofLp 0 = 0 := (mul_eq_zero.mp hy₀).resolve_right hdet
  have hy₁' : y.ofLp 1 = 0 := (mul_eq_zero.mp hy₁).resolve_right hdet
  have hy_eq : y = 0 := by
    ext j
    fin_cases j
    · exact hy₀'
    · exact hy₁'
  exact hSP (sub_eq_zero.mp hy_eq).symm

/-- Exact squared Frobenius norm of the single-sheep, single-dog Jacobian $\mathbb{J}_{11}^S$:
$\|\mathbb{J}_{11}^S\|_F^2 = 2 k_G^2 + \frac{5 k_D^2}{\|\boldsymbol{x}_S - \boldsymbol{x}_D\|^6} +
\frac{2 k_G k_D}{\|\boldsymbol{x}_S - \boldsymbol{x}_D\|^3}$. -/
theorem singleSheepJacobian_frobenius_sq (kG kD : ℝ) {xS xD : Vec2} (hne : xS ≠ xD) :
    ‖singleJacobianSheep kG kD xS xD‖ ^ 2 =
      2 * kG ^ 2 + 5 * kD ^ 2 / ‖xS - xD‖ ^ 6 + 2 * kG * kD / ‖xS - xD‖ ^ 3 := by
  set z : Vec2 := xS - xD
  have hz_eq : xS - xD = z := rfl
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnorm_sq : z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 = ‖z‖ ^ 2 := vec2_norm_sq z
  set J := singleJacobianSheep kG kD xS xD
  have hsq : ‖J‖ ^ 2 = J 0 0 ^ 2 + J 0 1 ^ 2 + J 1 0 ^ 2 + J 1 1 ^ 2 := by
    have hnonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖J i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
    ring
  rw [hsq]
  have hz0 : z.ofLp 0 = xS.ofLp 0 - xD.ofLp 0 := rfl
  have hz1 : z.ofLp 1 = xS.ofLp 1 - xD.ofLp 1 := rfl
  have h00 : J 0 0 = -kG + kD * (1 / ‖z‖ ^ 3 - 3 * z.ofLp 0 ^ 2 / ‖z‖ ^ 5) := by
    simp only [J, singleJacobianSheep_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      invCubeJacobianMatrix_apply, Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, hz_eq]
    rw [hz0]
    field_simp [hzn]
  have h01 : J 0 1 = kD * (-3 * z.ofLp 0 * z.ofLp 1 / ‖z‖ ^ 5) := by
    simp only [J, singleJacobianSheep_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      invCubeJacobianMatrix_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Fin.isValue, zero_ne_one, ↓reduceIte, hz_eq]
    rw [hz0, hz1]
    field_simp [hzn]
    ring
  have h10 : J 1 0 = kD * (-3 * z.ofLp 1 * z.ofLp 0 / ‖z‖ ^ 5) := by
    simp only [J, singleJacobianSheep_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      invCubeJacobianMatrix_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Fin.isValue, one_ne_zero, ↓reduceIte, hz_eq]
    rw [hz0, hz1]
    field_simp [hzn]
    ring
  have h11 : J 1 1 = -kG + kD * (1 / ‖z‖ ^ 3 - 3 * z.ofLp 1 ^ 2 / ‖z‖ ^ 5) := by
    simp only [J, singleJacobianSheep_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      invCubeJacobianMatrix_apply, Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, hz_eq]
    rw [hz1]
    field_simp [hzn]
  rw [h00, h01, h10, h11]
  calc
    (-kG + kD * (1 / ‖z‖ ^ 3 - 3 * z.ofLp 0 ^ 2 / ‖z‖ ^ 5)) ^ 2 +
        (kD * (-3 * z.ofLp 0 * z.ofLp 1 / ‖z‖ ^ 5)) ^ 2 +
        (kD * (-3 * z.ofLp 1 * z.ofLp 0 / ‖z‖ ^ 5)) ^ 2 +
        (-kG + kD * (1 / ‖z‖ ^ 3 - 3 * z.ofLp 1 ^ 2 / ‖z‖ ^ 5)) ^ 2
      = (2 * kG ^ 2 * ‖z‖ ^ 10 -
          2 * kG * kD * ‖z‖ ^ 5 * (2 * ‖z‖ ^ 2 - 3 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2)) +
          kD ^ 2 * (2 * ‖z‖ ^ 4 - 6 * ‖z‖ ^ 2 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) +
            9 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) ^ 2)) / ‖z‖ ^ 10 := by
        field_simp [hzn]
        ring
    _ = (2 * kG ^ 2 * ‖z‖ ^ 10 + 2 * kG * kD * ‖z‖ ^ 7 + 5 * kD ^ 2 * ‖z‖ ^ 4) / ‖z‖ ^ 10 := by
        rw [hnorm_sq]
        ring
    _ = 2 * kG ^ 2 + 5 * kD ^ 2 / ‖z‖ ^ 6 + 2 * kG * kD / ‖z‖ ^ 3 := by
        field_simp [hzn]
        ring

/-- Worst-case Frobenius norm upper bound
$\lambda_M = \sqrt{2 k_G^2 + \frac{5 k_D^2}{M_3^6} + \frac{2 |k_G| |k_D|}{M_3^3}}$
on $\mathbb{J}_{11}^S$ when $\|\boldsymbol{x}_S - \boldsymbol{x}_D\| \ge M_3 > 0$. -/
noncomputable def singleAgentLambdaM (kG kD M₃ : ℝ) : ℝ :=
  Real.sqrt (2 * kG ^ 2 + 5 * kD ^ 2 / M₃ ^ 6 + 2 * |kG| * |kD| / M₃ ^ 3)

theorem singleAgentLambdaM_def (kG kD M₃ : ℝ) :
    singleAgentLambdaM kG kD M₃ =
      Real.sqrt (2 * kG ^ 2 + 5 * kD ^ 2 / M₃ ^ 6 + 2 * |kG| * |kD| / M₃ ^ 3) := by rfl

theorem singleAgentLambdaM_nonneg (kG kD M₃ : ℝ) :
    0 ≤ singleAgentLambdaM kG kD M₃ := by
  exact Real.sqrt_nonneg _

/-- Under $\|\boldsymbol{x}_S - \boldsymbol{x}_D\| \ge M_3 > 0$, the Frobenius norm of
$\mathbb{J}_{11}^S$ is bounded above by `singleAgentLambdaM kG kD M₃`. -/
theorem singleSheepJacobian_frobenius_le_lambdaM (kG kD : ℝ) {M₃ : ℝ} (hM₃ : 0 < M₃)
    {xS xD : Vec2} (hdist : M₃ ≤ ‖xS - xD‖) :
    ‖singleJacobianSheep kG kD xS xD‖ ≤ singleAgentLambdaM kG kD M₃ := by
  have hpos : 0 < ‖xS - xD‖ := lt_of_lt_of_le hM₃ hdist
  have hne : xS ≠ xD := sub_ne_zero.mp (norm_pos_iff.mp hpos)
  rw [singleAgentLambdaM_def, Real.le_sqrt (norm_nonneg _) (by positivity),
    singleSheepJacobian_frobenius_sq kG kD hne]
  have hpow6 : M₃ ^ 6 ≤ ‖xS - xD‖ ^ 6 := pow_le_pow_left₀ hM₃.le hdist 6
  have hpow3 : M₃ ^ 3 ≤ ‖xS - xD‖ ^ 3 := pow_le_pow_left₀ hM₃.le hdist 3
  have hterm1 : 5 * kD ^ 2 / ‖xS - xD‖ ^ 6 ≤ 5 * kD ^ 2 / M₃ ^ 6 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow6
  have hcross1 : 2 * kG * kD / ‖xS - xD‖ ^ 3 ≤ 2 * |kG| * |kD| / ‖xS - xD‖ ^ 3 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      2 * kG * kD ≤ |2 * kG * kD| := le_abs_self _
      _ = 2 * |kG| * |kD| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcross2 : 2 * |kG| * |kD| / ‖xS - xD‖ ^ 3 ≤ 2 * |kG| * |kD| / M₃ ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow3
  linarith

/-- Euclidean operator norm bound by the Frobenius norm on $\mathbb{R}^2$:
$\|A \boldsymbol{v}\| \le \|A\|_F \|\boldsymbol{v}\|$. -/
theorem frobenius_mulVec_norm_le (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Vec2) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg A) (norm_nonneg v))
  have hnonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def,
    ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num
  simp only [Fin.isValue]
  have hc0 : A.mulVec v.ofLp 0 = A 0 0 * v.ofLp 0 + A 0 1 * v.ofLp 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hc1 : A.mulVec v.ofLp 1 = A 1 0 * v.ofLp 0 + A 1 1 * v.ofLp 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hc0, hc1]
  nlinarith [sq_nonneg (A 0 0 * v.ofLp 1 - A 0 1 * v.ofLp 0),
    sq_nonneg (A 1 0 * v.ofLp 1 - A 1 1 * v.ofLp 0)]

/-- Operator 2-norm (largest singular value $\sigma_{\max}$) is bounded above by the Frobenius
norm on $\mathbb{R}^{2 \times 2}$ (`root.tex:313-314`). -/
theorem opNorm_toEuclideanLin_le_frobenius (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (frobenius_mulVec_norm_le A)

/-- Triangle-inequality bound on the single-sheep velocity field under Assumption 2:
$\|\boldsymbol{f}(\boldsymbol{x}_S, \boldsymbol{x}_D)\| \le |k_G| M_1 + |k_D| / M_3^2$. -/
theorem singleSheepField_norm_le (kG kD : ℝ) {M₁ M₃ : ℝ} (hM₃ : 0 < M₃)
    {xG xS xD : Vec2} (hG : ‖xS - xG‖ ≤ M₁) (hD : M₃ ≤ ‖xS - xD‖) :
    ‖singleSheepField kG kD xG xS xD‖ ≤ |kG| * M₁ + |kD| / M₃ ^ 2 := by
  rw [singleSheepField_def, repulsionForce_def]
  have hpos : 0 < ‖xS - xD‖ := lt_of_lt_of_le hM₃ hD
  have hzn : ‖xS - xD‖ ≠ 0 := ne_of_gt hpos
  have h1 : ‖kG • (xG - xS)‖ ≤ |kG| * M₁ := by
    rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hG (abs_nonneg kG)
  have h2 : ‖(kD / ‖xS - xD‖ ^ 3) • (xS - xD)‖ ≤ |kD| / M₃ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hpos]
    have heq : |kD| / ‖xS - xD‖ ^ 3 * ‖xS - xD‖ = |kD| / ‖xS - xD‖ ^ 2 := by
      field_simp [hzn]
    rw [heq]
    exact div_le_div_of_nonneg_left (abs_nonneg kD) (by positivity)
      (pow_le_pow_left₀ hM₃.le hD 2)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Worst-case finite lower bound on $b^H$ (proof of Theorem 1, Eq. (22), `root.tex:319`) under
Assumption 2 ($\|\boldsymbol{x}_S - \boldsymbol{x}_G\| \le M_1$,
$\|\boldsymbol{x}_S - \boldsymbol{x}_p\| \le M_2$,
$\|\boldsymbol{x}_S - \boldsymbol{x}_D\| \ge M_3 > 0$), $\beta \ge 0$, and
$h(\boldsymbol{x}_S) \ge 0$. -/
theorem singleHerdingRHS_lower_bound (kS kG kD rS : ℝ) {M₁ M₂ M₃ : ℝ}
    (hM₃ : 0 < M₃)
    {xG xP : Vec2} {rP α β : ℝ} (hβ : 0 ≤ β)
    (xS : Fin 1 → Vec2) (xD : Fin 1 → Vec2)
    (hG : ‖xS 0 - xG‖ ≤ M₁) (hP : ‖xS 0 - xP‖ ≤ M₂) (hD : M₃ ≤ ‖xS 0 - xD 0‖)
    (hzone : 0 ≤ zoneBarrier xP rP (xS 0)) :
    -(singleAgentLambdaM kG kD M₃ + |α|) * (|kG| * M₁ * M₂ + |kD| * M₂ / M₃ ^ 2) ≤
      herdingConstraintRHS kS kG kD rS xG xP rP α β 0 xS xD := by
  rw [herdingConstraintRHS_def, Fin.sum_univ_one, sheepField_one_one, jacobianSheep_one_one]
  set f : Vec2 := singleSheepField kG kD xG (xS 0) (xD 0)
  set J : Matrix (Fin 2) (Fin 2) ℝ := singleJacobianSheep kG kD (xS 0) (xD 0)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans hG
  have hf_le : ‖f‖ ≤ |kG| * M₁ + |kD| / M₃ ^ 2 :=
    singleSheepField_norm_le kG kD hM₃ hG hD
  have hJ_le : ‖J‖ ≤ singleAgentLambdaM kG kD M₃ :=
    singleSheepJacobian_frobenius_le_lambdaM kG kD hM₃ hD
  have hterm1 :
      -((singleAgentLambdaM kG kD M₃) * ‖f‖ * ‖xS 0 - xP‖) ≤ ⟪xS 0 - xP, J.toEuclideanLin f⟫ := by
    have hcs : |⟪xS 0 - xP, J.toEuclideanLin f⟫| ≤ ‖xS 0 - xP‖ * ‖J.toEuclideanLin f‖ :=
      abs_real_inner_le_norm _ _
    have hmul1 : ‖xS 0 - xP‖ * ‖J.toEuclideanLin f‖ ≤ ‖xS 0 - xP‖ * (‖J‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (frobenius_mulVec_norm_le J f) (norm_nonneg _)
    have hmul2 :
        ‖xS 0 - xP‖ * (‖J‖ * ‖f‖) ≤ ‖xS 0 - xP‖ * (singleAgentLambdaM kG kD M₃ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ_le (norm_nonneg _)) (norm_nonneg _)
    have habs := neg_abs_le ⟪xS 0 - xP, J.toEuclideanLin f⟫
    linarith
  have hterm2 : -(|α| * ‖f‖ * ‖xS 0 - xP‖) ≤ α * ⟪xS 0 - xP, f⟫ := by
    have hcs : |α * ⟪xS 0 - xP, f⟫| ≤ |α| * (‖xS 0 - xP‖ * ‖f‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg α)
    have habs := neg_abs_le (α * ⟪xS 0 - xP, f⟫)
    linarith
  have hprod : ‖f‖ * ‖xS 0 - xP‖ ≤ |kG| * M₁ * M₂ + |kD| * M₂ / M₃ ^ 2 := by
    have h1 : ‖f‖ * ‖xS 0 - xP‖ ≤ (|kG| * M₁ + |kD| / M₃ ^ 2) * M₂ :=
      mul_le_mul hf_le hP (norm_nonneg _) (by positivity)
    have h2 : (|kG| * M₁ + |kD| / M₃ ^ 2) * M₂ = |kG| * M₁ * M₂ + |kD| * M₂ / M₃ ^ 2 := by
      ring
    linarith
  have hsum_bd :
      -(singleAgentLambdaM kG kD M₃ + |α|) * (|kG| * M₁ * M₂ + |kD| * M₂ / M₃ ^ 2) ≤
      -((singleAgentLambdaM kG kD M₃) * ‖f‖ * ‖xS 0 - xP‖) + -(|α| * ‖f‖ * ‖xS 0 - xP‖) := by
    have hnonneg : 0 ≤ singleAgentLambdaM kG kD M₃ + |α| :=
      add_nonneg (singleAgentLambdaM_nonneg kG kD M₃) (abs_nonneg α)
    nlinarith
  have hsq_nonneg : 0 ≤ ‖f‖ ^ 2 := sq_nonneg _
  have hbeta_nonneg : 0 ≤ β * (zoneBarrier xP rP (xS 0) / 2) :=
    mul_nonneg hβ (div_nonneg hzone (by norm_num))
  linarith

/-- **Theorem 1 (`root.tex:273-276`, feasibility)**: in the one-dog, one-sheep case
($n = 1, m = 1$), whenever $k_D \neq 0$, the dog and sheep are distinct
($\boldsymbol{x}_S \neq \boldsymbol{x}_D$), and the sheep is not at the protected-zone center
($\boldsymbol{x}_S \neq \boldsymbol{x}_p$), the affine herding constraint set
`herdingFeasibleSet` is nonempty. -/
theorem theorem_singleDog_singleSheep_qp_feasible (kS kG kD rS : ℝ) (hkD : kD ≠ 0)
    (xG xP : Vec2) (rP α β : ℝ) (xS : Fin 1 → Vec2) (xD : Fin 1 → Vec2)
    (hSD : xS 0 ≠ xD 0) (hSP : xS 0 ≠ xP) :
    (herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD).Nonempty := by
  obtain ⟨w, hw⟩ := singleHerdingLHS_ne_zero hkD hSD hSP
  set bH : ℝ := herdingConstraintRHS kS kG kD rS xG xP rP α β 0 xS xD
  set aHw : ℝ := ⟪xP - xS 0, (singleJacobianDog kD (xS 0) (xD 0)).toEuclideanLin w⟫
  refine ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ (bH / aHw) • w, ?_⟩
  rw [mem_herdingFeasibleSet_iff]
  intro i
  fin_cases i
  rw [herdingConstraintLHS_def, Fin.sum_univ_one]
  change ⟪xP - xS 0, (jacobianDog kD (xS 0) (xD 0)).toEuclideanLin ((bH / aHw) • w)⟫ ≤ bH
  rw [map_smul, inner_smul_right]
  have hjac : jacobianDog kD (xS 0) (xD 0) = singleJacobianDog kD (xS 0) (xD 0) :=
    (singleJacobianDog_def kD (xS 0) (xD 0)).symm
  rw [hjac]
  have heq : (bH / aHw) * aHw = bH := div_mul_cancel₀ bH hw
  exact le_of_eq heq

/-- **Theorem 1 (`root.tex:273-276`, unique optimal controller)**: in the one-dog, one-sheep
case ($n = 1, m = 1$), whenever $k_D \neq 0$, $\boldsymbol{x}_S \neq \boldsymbol{x}_D$, and
$\boldsymbol{x}_S \neq \boldsymbol{x}_p$, the minimum-norm herding QP (Eq. (17), `root.tex:266-270`)
admits a unique optimal velocity controller $\boldsymbol{u}_D^*$. -/
theorem theorem_singleDog_singleSheep_qp_existsUnique (kS kG kD rS : ℝ) (hkD : kD ≠ 0)
    (xG xP : Vec2) (rP α β : ℝ) (xS : Fin 1 → Vec2) (xD : Fin 1 → Vec2)
    (hSD : xS 0 ≠ xD 0) (hSP : xS 0 ≠ xP) :
    ∃! uStar : DogVelSpace 1,
      uStar ∈ herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD ∧
      ∀ u ∈ herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD, ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  existsUnique_minNorm_herdingControl kS kG kD rS xG xP rP α β xS xD
    (theorem_singleDog_singleSheep_qp_feasible kS kG kD rS hkD xG xP rP α β xS xD hSD hSP)

/-- **Theorem 1 (`root.tex:273-276`, standing protected-zone exterior form)**: in the
one-dog, one-sheep case ($n = 1, m = 1$), whenever $R_p \ge 0$, $k_D \neq 0$, the sheep starts
outside the protected zone ($\boldsymbol{x}_S \in \mathcal{P}^c$), and
$\boldsymbol{x}_S \neq \boldsymbol{x}_D$, the minimum-norm herding QP (Eq. (17), `root.tex:266-270`)
admits a unique optimal velocity controller $\boldsymbol{u}_D^*$. -/
theorem theorem_singleDog_singleSheep_qp_existsUnique_of_mem_compl (kS kG kD rS : ℝ)
    (hkD : kD ≠ 0) (xG xP : Vec2) (rP α β : ℝ) (hrP : 0 ≤ rP)
    (xS : Fin 1 → Vec2) (xD : Fin 1 → Vec2)
    (hxS : xS 0 ∈ protectedZoneCompl xP rP) (hSD : xS 0 ≠ xD 0) :
    ∃! uStar : DogVelSpace 1,
      uStar ∈ herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD ∧
      ∀ u ∈ herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD, ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hSP : xS 0 ≠ xP :=
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_le_of_lt hrP (mem_protectedZoneCompl_iff.mp hxS)))
  exact theorem_singleDog_singleSheep_qp_existsUnique kS kG kD rS hkD xG xP rP α β xS xD hSD hSP

/-- Unconditional non-degenerate joint-hypothesis witness for Assumption 2 and Theorem 1:
exhibits strictly positive gains, radii, and distance bounds
$(k_S, k_G, k_D, r_S, R_p, \alpha, \beta, M_1, M_2, M_3) = (1, 1, 1, 1, 1, 2, 1, 4, 3, 2)$ and
planar positions $\boldsymbol{x}_G = \boldsymbol{x}_p = (0, 0)$, $\boldsymbol{x}_S = (3, 0)$,
$\boldsymbol{x}_D = (1, 0)$ satisfying all hypotheses of `singleHerdingRHS_lower_bound` and
`theorem_singleDog_singleSheep_qp_existsUnique_of_mem_compl`, together with both conclusions. -/
theorem singleAgentFeasibility_nonvacuity :
    let kS : ℝ := 1
    let kG : ℝ := 1
    let kD : ℝ := 1
    let rS : ℝ := 1
    let rP : ℝ := 1
    let α : ℝ := 2
    let β : ℝ := 1
    let M₁ : ℝ := 4
    let M₂ : ℝ := 3
    let M₃ : ℝ := 2
    let xG : Vec2 := 0
    let xP : Vec2 := 0
    let xS : Fin 1 → Vec2 := ![WithLp.toLp 2 ![3, 0]]
    let xD : Fin 1 → Vec2 := ![WithLp.toLp 2 ![1, 0]]
    (0 < M₃ ∧ 0 ≤ β ∧ 0 ≤ rP ∧ kD ≠ 0 ∧
      ‖xS 0 - xG‖ ≤ M₁ ∧ ‖xS 0 - xP‖ ≤ M₂ ∧ M₃ ≤ ‖xS 0 - xD 0‖ ∧
      xS 0 ∈ protectedZoneCompl xP rP ∧ 0 ≤ zoneBarrier xP rP (xS 0) ∧ xS 0 ≠ xD 0) ∧
    -(singleAgentLambdaM kG kD M₃ + |α|) * (|kG| * M₁ * M₂ + |kD| * M₂ / M₃ ^ 2) ≤
      herdingConstraintRHS kS kG kD rS xG xP rP α β 0 xS xD ∧
    (∃! uStar : DogVelSpace 1,
      uStar ∈ herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD ∧
      ∀ u ∈ herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD, ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2) := by
  intro kS kG kD rS rP α β M₁ M₂ M₃ xG xP xS xD
  have hnormG : ‖xS 0 - xG‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (xS 0 - xG).ofLp 0 = 3 := by simp [xS, xG]
    have h1 : (xS 0 - xG).ofLp 1 = 0 := by simp [xS, xG]
    rw [h0, h1]
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsqrt9]
  have hnormP : ‖xS 0 - xP‖ = 3 := hnormG
  have hnormD : ‖xS 0 - xD 0‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (xS 0 - xD 0).ofLp 0 = 2 := by
      simp [xS, xD]
      norm_num
    have h1 : (xS 0 - xD 0).ofLp 1 = 0 := by simp [xS, xD]
    rw [h0, h1]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsqrt4]
  have hM₃ : 0 < M₃ := by norm_num [M₃]
  have hβ : 0 ≤ β := by norm_num [β]
  have hrP : 0 ≤ rP := by norm_num [rP]
  have hkD : kD ≠ 0 := by norm_num [kD]
  have hG : ‖xS 0 - xG‖ ≤ M₁ := by linarith
  have hP : ‖xS 0 - xP‖ ≤ M₂ := by linarith
  have hD : M₃ ≤ ‖xS 0 - xD 0‖ := by linarith
  have hxS : xS 0 ∈ protectedZoneCompl xP rP := by
    rw [mem_protectedZoneCompl_iff]
    linarith
  have hzone : 0 ≤ zoneBarrier xP rP (xS 0) := by
    rw [zoneBarrier_def, hnormP]
    norm_num [rP]
  have hSD : xS 0 ≠ xD 0 :=
    sub_ne_zero.mp (norm_pos_iff.mp (by linarith : 0 < ‖xS 0 - xD 0‖))
  refine ⟨⟨hM₃, hβ, hrP, hkD, hG, hP, hD, hxS, hzone, hSD⟩, ?_, ?_⟩
  · exact singleHerdingRHS_lower_bound kS kG kD rS hM₃ hβ xS xD hG hP hD hzone
  · exact theorem_singleDog_singleSheep_qp_existsUnique_of_mem_compl
      kS kG kD rS hkD xG xP rP α β hrP xS xD hxS hSD

/-- Concrete counterexample documenting the typographical exponent `3` in `root.tex:297`:
at $k_D = 1$, $\boldsymbol{x}_S = (2, 0)$, $\boldsymbol{x}_D = (0, 0)$,
$\det(\mathbb{J}_{11}^D) = -1/32 \neq
-2 k_D^2 / \|\boldsymbol{x}_D - \boldsymbol{x}_S\|^3 = -1/4$. -/
theorem paper_eq_det_exponent_typo_counterexample :
    let xS : Vec2 := WithLp.toLp 2 ![2, 0]
    let xD : Vec2 := WithLp.toLp 2 ![0, 0]
    (singleJacobianDog 1 xS xD).det = -1 / 32 ∧
      (singleJacobianDog 1 xS xD).det ≠ -2 * (1 : ℝ) ^ 2 / ‖xD - xS‖ ^ 3 := by
  intro xS xD
  have hnorm : ‖xS - xD‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (xS - xD).ofLp 0 = 2 := by simp [xS, xD]
    have h1 : (xS - xD).ofLp 1 = 0 := by simp [xS, xD]
    rw [h0, h1]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsqrt4]
  have hne : xS ≠ xD := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm
    norm_num at hnorm
  have hdet := singleDogJacobian_det 1 hne
  rw [hnorm] at hdet
  have hnorm_rev : ‖xD - xS‖ = 2 := by rw [norm_sub_rev, hnorm]
  rw [hnorm_rev]
  constructor
  · linarith
  · norm_num [hdet]

/-- Concrete counterexample documenting the typographical exponent `2` in `root.tex:316`:
at $k_G = 1$, $k_D = 1$, $M_3 = 1/2$, $\boldsymbol{x}_S = (1/2, 0)$, $\boldsymbol{x}_D = (0, 0)$,
$\|\mathbb{J}_{11}^S\|_F = \sqrt{338} > \sqrt{330} =
\sqrt{2 k_G^2 + 5 k_D^2 / M_3^6 + 2 k_G k_D / M_3^2}$. -/
theorem paper_eq_lambdaM_exponent_typo_counterexample :
    let xS : Vec2 := WithLp.toLp 2 ![1 / 2, 0]
    let xD : Vec2 := WithLp.toLp 2 ![0, 0]
    Real.sqrt (2 * (1 : ℝ) ^ 2 + 5 * (1 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 6 +
        2 * (1 : ℝ) * (1 : ℝ) / (1 / 2 : ℝ) ^ 2) <
      ‖singleJacobianSheep 1 1 xS xD‖ := by
  intro xS xD
  have hnorm : ‖xS - xD‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (xS - xD).ofLp 0 = 1 / 2 := by simp [xS, xD]
    have h1 : (xS - xD).ofLp 1 = 0 := by simp [xS, xD]
    rw [h0, h1]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsqrt4]
  have hne : xS ≠ xD := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm
    norm_num at hnorm
  have hsq := singleSheepJacobian_frobenius_sq 1 1 hne
  rw [hnorm] at hsq
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Real.sq_sqrt (by positivity), hsq]
  norm_num

/-- Counterexamples demonstrating that each of the three implicit non-degeneracy hypotheses in
Theorem 1 (`root.tex:273-276`)—$k_D \neq 0$, $\boldsymbol{x}_S \neq \boldsymbol{x}_D$, and
$\boldsymbol{x}_S \neq \boldsymbol{x}_p$—is necessary: dropping any single one allows
`herdingFeasibleSet` to be empty. -/
theorem paper_theorem1_degeneracy_counterexamples :
    (let xS : Fin 1 → Vec2 := ![WithLp.toLp 2 ![2, 0]]
     let xD : Fin 1 → Vec2 := ![WithLp.toLp 2 ![1, 0]]
     xS 0 ∈ protectedZoneCompl 0 1 ∧ xS 0 ≠ xD 0 ∧
       herdingFeasibleSet 1 1 0 1 0 0 1 10 1 xS xD = ∅) ∧
    (let xS : Fin 1 → Vec2 := ![WithLp.toLp 2 ![2, 0]]
     xS 0 ∈ protectedZoneCompl 0 1 ∧
       herdingFeasibleSet 1 1 1 1 0 0 1 10 1 xS xS = ∅) ∧
    (let xS : Fin 1 → Vec2 := ![0]
     let xD : Fin 1 → Vec2 := ![WithLp.toLp 2 ![1, 0]]
     xS 0 ≠ xD 0 ∧
       herdingFeasibleSet 1 1 1 1 0 0 2 0 1 xS xD = ∅) := by
  have hnorm_two : ‖(WithLp.toLp 2 ![2, (0 : ℝ)] : Vec2)‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2_mem : WithLp.toLp 2 ![2, (0 : ℝ)] ∈ protectedZoneCompl 0 1 := by
    rw [mem_protectedZoneCompl_iff, sub_zero, hnorm_two]
    norm_num
  have h2_ne_1 : WithLp.toLp 2 ![2, (0 : ℝ)] ≠ WithLp.toLp 2 ![1, 0] := by
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    norm_num at h0
  have h0_ne_1 : (0 : Vec2) ≠ WithLp.toLp 2 ![1, 0] := by
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    norm_num at h0
  have hsf_2 : singleSheepField 1 1 0 (WithLp.toLp 2 ![2, 0]) (WithLp.toLp 2 ![2, 0]) =
      WithLp.toLp 2 ![-2, 0] := by
    simp only [singleSheepField_def, repulsionForce_self, add_zero, zero_sub, one_smul]
    ext j; fin_cases j <;> simp
  have hsf_2_k0 : sheepField 1 1 0 1 0 0 ![WithLp.toLp 2 ![2, 0]] ![WithLp.toLp 2 ![1, 0]] =
      WithLp.toLp 2 ![-2, 0] := by
    simp only [sheepField_def, Fin.sum_univ_one, Matrix.cons_val_fin_one, cohesionForce_self,
      zero_add, repulsionForce_def, zero_div, zero_smul, add_zero, zero_sub, one_smul]
    ext j; fin_cases j <;> simp
  have htoEuc_neg_one : ∀ w : Vec2,
      ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin w = -w := by
    intro w
    ext j
    change (∑ b : Fin 2, ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) j b * w.ofLp b) = -w.ofLp j
    simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    fin_cases j <;> simp
  have htoEuc_zero : ∀ w : Vec2,
      (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w = 0 := by
    intro w; simp
  have hjs_2 :
      (singleJacobianSheep 1 1 (WithLp.toLp 2 ![2, 0]) (WithLp.toLp 2 ![2, 0])).toEuclideanLin
        (WithLp.toLp 2 ![-2, 0]) = WithLp.toLp 2 ![2, 0] := by
    have hinv0 : invCubeJacobianMatrix (0 : Vec2) = 0 := by
      ext a b; simp [invCubeJacobianMatrix_apply]
    rw [singleJacobianSheep_def, sub_self, hinv0, smul_zero, add_zero, htoEuc_neg_one]
    ext j; fin_cases j <;> simp
  have hjs_2_k0 :
      (jacobianSheep 1 1 0 1 0 0 ![WithLp.toLp 2 ![2, 0]] ![WithLp.toLp 2 ![1, 0]]).toEuclideanLin
        (WithLp.toLp 2 ![-2, 0]) = WithLp.toLp 2 ![2, 0] := by
    rw [jacobianSheep_one_one, singleJacobianSheep_def, zero_smul, add_zero, htoEuc_neg_one]
    ext j; fin_cases j <;> simp
  have hinner_22 :
      ⟪WithLp.toLp 2 ![2, (0 : ℝ)], WithLp.toLp 2 ![2, 0]⟫ = 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; norm_num
  have hinner_2m2 :
      ⟪WithLp.toLp 2 ![2, (0 : ℝ)], WithLp.toLp 2 ![-2, 0]⟫ = -4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; norm_num
  have hnorm_m2 : ‖(WithLp.toLp 2 ![-2, (0 : ℝ)] : Vec2)‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [show (-2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨h2_mem, h2_ne_1, ?_⟩, ⟨h2_mem, ?_⟩, ⟨h0_ne_1, ?_⟩⟩
  · ext u
    simp only [Set.mem_empty_iff_false, iff_false, mem_herdingFeasibleSet_iff, not_forall, not_le]
    refine ⟨0, ?_⟩
    rw [herdingConstraintLHS_def, herdingConstraintRHS_def, Fin.sum_univ_one, Fin.sum_univ_one,
      jacobianDog_def, neg_zero, zero_smul, htoEuc_zero, inner_zero_right,
      Matrix.cons_val_fin_one, hsf_2_k0, hjs_2_k0, sub_zero, hnorm_m2, hinner_22, hinner_2m2,
      zoneBarrier_def, sub_zero, hnorm_two]
    norm_num
  · ext u
    simp only [Set.mem_empty_iff_false, iff_false, mem_herdingFeasibleSet_iff, not_forall, not_le]
    refine ⟨0, ?_⟩
    have hinv0 : invCubeJacobianMatrix (0 : Vec2) = 0 := by
      ext a b; simp [invCubeJacobianMatrix_apply]
    rw [herdingConstraintLHS_def, herdingConstraintRHS_def, Fin.sum_univ_one, Fin.sum_univ_one,
      jacobianDog_def, sub_self, hinv0, smul_zero, htoEuc_zero, inner_zero_right,
      sheepField_one_one, jacobianSheep_one_one]
    simp only [Matrix.cons_val_fin_one, hsf_2, hjs_2, sub_zero, hnorm_m2, hinner_22, hinner_2m2,
      zoneBarrier_def, hnorm_two]
    norm_num
  · ext u
    simp only [Set.mem_empty_iff_false, iff_false, mem_herdingFeasibleSet_iff, not_forall, not_le]
    refine ⟨0, ?_⟩
    have hsf_0 : sheepField 1 1 1 1 0 0 ![0] ![WithLp.toLp 2 ![1, 0]] =
        WithLp.toLp 2 ![-1, 0] := by
      have hnorm1 : ‖-(WithLp.toLp 2 ![1, (0 : ℝ)] : Vec2)‖ = 1 := by
        rw [norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.norm_eq_abs, sq_abs]
        norm_num
      simp only [sheepField_def, Fin.sum_univ_one, Matrix.cons_val_fin_one, cohesionForce_self,
        zero_add, repulsionForce_def, zero_sub, hnorm1, one_pow, div_one, one_smul, sub_zero]
      ext j; fin_cases j <;> simp
    have hnorm_m1 : ‖(WithLp.toLp 2 ![-1, (0 : ℝ)] : Vec2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    rw [herdingConstraintLHS_def, herdingConstraintRHS_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.cons_val_fin_one, sub_self, inner_zero_left, hsf_0, hnorm_m1, zero_mul,
      add_zero, zoneBarrier_def, norm_zero]
    norm_num

end Papers.arxiv_2204_10945
