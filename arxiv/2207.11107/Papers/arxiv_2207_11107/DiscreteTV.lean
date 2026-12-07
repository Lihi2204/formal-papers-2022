module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buris Tongnoi, "Tseng's Algorithm with
   Extrapolation from the Past Endowed with Variable Metrics and Error Terms",
   arXiv:2207.11107 (v1), https://arxiv.org/abs/2207.11107. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.VariableMetricFejer
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discrete Isotropic Total Variation, Conjugates, and Scalar-Metric Proximity Operators

Formalization of the discrete imaging model, reflexive (Neumann) finite-difference gradient and
its Chambolle divergence adjoint, isotropic total variation $\mathrm{TV}_{\mathrm{iso}}$, the
coupled $\ell_1/\ell_2$ norm $\|\cdot\|_\times$ and its dual norm $\|\cdot\|_{\times *}$, the
Fenchel–Legendre conjugates and closed-form Euclidean and variable-metric proximity operators for
the image deblurring splitting functionals, the repaired scalar-metric proximity formulas, and
concrete counterexamples to the rescaled scalar-metric display formulas in Buris Tongnoi,
*Tseng's Algorithm with Extrapolation from the Past Endowed with Variable Metrics and Error Terms*
(`arXiv:2207.11107v1`), Section 6, proved under standard Lean axioms.

## Main declarations

- Hilbert image and gradient-field spaces: `ImageSpace`, `GradFieldSpace`,
  `gradFieldSpace_inner_eq`.
- Reflexive discrete gradient, operator norm bound, and Chambolle divergence adjoint:
  `discreteGrad1`, `discreteGrad2`, `discreteGrad`, `discreteDiv`,
  `norm_discreteGrad_apply_sq_le`, `opNorm_discreteGrad_sq_le`, `opNorm_discreteGrad_le`,
  `adjoint_discreteGrad_eq_discreteDiv`.
- Isotropic total variation, coupled norm, dual norm, and Fenchel conjugate: `tvIso`,
  `coupledNorm`, `coupledDualNorm`, `coupledNorm_nonneg`, `coupledNorm_eq_zero_iff`,
  `coupledNorm_smul`, `coupledNorm_add_le`, `tvIso_eq_coupledNorm_discreteGrad`,
  `sSup_inner_eq_coupledDualNorm`, `fenchelConjugate_coupledNorm_eq_charIndicator`.
- Deblurring splitting functionals, conjugates, Euclidean and variable-metric proximity formulas:
  `unitBox`, `symmUnitBox`, `coupledDualBall`, `deblurF`, `deblurG1`, `deblurG2`, `deblurH`,
  `inGamma0_deblurF`, `inGamma0_deblurG1`, `inGamma0_deblurG2`, `convexOn_deblurH`,
  `hasGradientAt_deblurH`, `isMonotoneOperator_grad_deblurH`, `norm_grad_deblurH_sub_le`,
  `fenchelConjugate_deblurG1`, `fenchelConjugate_deblurG2`, `unitBoxProj`, `symmUnitBoxProj`,
  `coupledDualBallProj`, `proximalOp_deblurF`, `proximalOp_fenchelConjugate_deblurG1`,
  `proximalOp_fenchelConjugate_deblurG2`, `metricProx_deblurF_eq_resolvent`,
  `metricProx_fenchelConjugate_deblurG1_eq_resolvent`,
  `metricProx_fenchelConjugate_deblurG2_eq_resolvent`.
- Repaired scalar-metric proximity formulas and counterexamples to the published scalar displays:
  `metricProx_scalar_deblurF`, `metricProx_scalar_fenchelConjugate_deblurG1`,
  `metricProx_scalar_fenchelConjugate_deblurG2`, `scalar_metric_prox_display_counterexample`,
  `scalar_metric_prox_deblurG1_display_counterexample`.

## Source correspondence

Anchored to `arXiv_Upload_var_metric_Tseng.tex` (Section 6,
lines 1118–1201):
- Discrete isotropic TV and reflexive gradient (lines 1118–1142): `ImageSpace`, `GradFieldSpace`,
  `discreteGrad1`, `discreteGrad2`, `discreteGrad`, `discreteDiv`, `opNorm_discreteGrad_sq_le`,
  `adjoint_discreteGrad_eq_discreteDiv`, `tvIso`, `coupledNorm`,
  `tvIso_eq_coupledNorm_discreteGrad`.
- Dual norm and conjugate of $\|\cdot\|_\times$ (lines 1143–1153): `coupledDualNorm`,
  `sSup_inner_eq_coupledDualNorm`, `fenchelConjugate_coupledNorm_eq_charIndicator`.
- Deblurring functionals, conjugates, Euclidean and variable-metric proximity operators
  (lines 1155–1182): `deblurF`, `deblurG1`, `deblurG2`, `deblurH`, `fenchelConjugate_deblurG1`,
  `fenchelConjugate_deblurG2`, `proximalOp_deblurF`, `proximalOp_fenchelConjugate_deblurG1`,
  `proximalOp_fenchelConjugate_deblurG2`, and variable-metric resolvent identities.
- Scalar-metric proximity formulas and discrepancy counterexamples (lines 1184–1201):
  `metricProx_scalar_deblurF`, `metricProx_scalar_fenchelConjugate_deblurG1`,
  `metricProx_scalar_fenchelConjugate_deblurG2`, `scalar_metric_prox_display_counterexample`,
  `scalar_metric_prox_deblurG1_display_counterexample`.
-/

public section

namespace Papers.arxiv_2207_11107

open ContinuousLinearMap Finset MonotoneOperator Set VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### Canonical Image and Gradient-Field Hilbert Spaces -/

section SpacesAndGradient

/-- Canonical Euclidean Hilbert space $\mathbb{R}^{M \times N}$ of $M \times N$ grayscale
images. -/
abbrev ImageSpace (M N : ℕ) := EuclideanSpace ℝ (Fin M × Fin N)

/-- Canonical $L^2$-product Hilbert space $\mathcal{Y} = \mathbb{R}^{M \times N} \times
\mathbb{R}^{M \times N}$ of discrete gradient fields. -/
abbrev GradFieldSpace (M N : ℕ) := WithLp 2 (ImageSpace M N × ImageSpace M N)

/-- Coordinate sum formula for the inner product on `GradFieldSpace M N`:
$\langle (y, z), (p, q) \rangle = \sum_{i,j} (y_{i,j} p_{i,j} + z_{i,j} q_{i,j})$. -/
theorem gradFieldSpace_inner_eq {M N : ℕ} (yz pq : GradFieldSpace M N) :
    ⟪yz, pq⟫_ℝ = ∑ ij : Fin M × Fin N,
      (yz.ofLp.1 ij * pq.ofLp.1 ij + yz.ofLp.2 ij * pq.ofLp.2 ij) := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ij _ ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma imageSpace_inner_eq {M N : ℕ} (x y : ImageSpace M N) :
    ⟪x, y⟫_ℝ = ∑ ij : Fin M × Fin N, x ij * y ij := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun ij _ ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma imageSpace_norm_sq_eq {M N : ℕ} (x : ImageSpace M N) :
    ‖x‖ ^ 2 = ∑ ij : Fin M × Fin N, x ij ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, imageSpace_inner_eq]
  exact Finset.sum_congr rfl fun ij _ ↦ (sq _).symm

private lemma gradFieldSpace_norm_sq_eq {M N : ℕ} (yz : GradFieldSpace M N) :
    ‖yz‖ ^ 2 = ∑ ij : Fin M × Fin N, (yz.ofLp.1 ij ^ 2 + yz.ofLp.2 ij ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, gradFieldSpace_inner_eq]
  exact Finset.sum_congr rfl fun ij _ ↦ by ring

private lemma gradFieldSpace_ext {M N : ℕ} {yz pq : GradFieldSpace M N}
    (h1 : ∀ ij, yz.ofLp.1 ij = pq.ofLp.1 ij) (h2 : ∀ ij, yz.ofLp.2 ij = pq.ofLp.2 ij) :
    yz = pq := by
  apply (WithLp.ofLp_injective 2)
  exact Prod.ext (by ext ij; exact h1 ij) (by ext ij; exact h2 ij)

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ereal_eq_top_of_forall_coe_lt {a : EReal} (h : ∀ r : ℝ, (r : EReal) < a) :
    a = ⊤ := by
  cases a with
  | top => rfl
  | bot => exact absurd (h 0) (not_lt.mpr bot_le)
  | coe s => exact absurd (EReal.coe_lt_coe_iff.mp (h s)) (lt_irrefl s)

/-- Vertical finite-difference operator $\tilde{L}_1 : \mathbb{R}^{M \times N} \to
\mathbb{R}^{M \times N}$ with reflexive (Neumann) boundary condition at the bottom edge. -/
noncomputable def discreteGrad1 (M N : ℕ) : ImageSpace M N →L[ℝ] ImageSpace M N :=
  ({ toFun := fun x ↦ WithLp.toLp 2 fun ij : Fin M × Fin N ↦
        if h : ij.1.val + 1 < M then x (⟨ij.1.val + 1, h⟩, ij.2) - x ij else 0
     map_add' := fun x y ↦ by
       ext ij; dsimp only [PiLp.add_apply, WithLp.ofLp_toLp]; split_ifs <;> ring
     map_smul' := fun c x ↦ by
       ext ij; dsimp only [PiLp.smul_apply, WithLp.ofLp_toLp, RingHom.id_apply, smul_eq_mul]
       split_ifs <;> ring } : ImageSpace M N →ₗ[ℝ] ImageSpace M N).toContinuousLinearMap

/-- Coordinate evaluation of `discreteGrad1`. -/
@[simp, grind =] theorem discreteGrad1_apply (M N : ℕ) (x : ImageSpace M N) (ij : Fin M × Fin N) :
    discreteGrad1 M N x ij =
      if h : ij.1.val + 1 < M then x (⟨ij.1.val + 1, h⟩, ij.2) - x ij else 0 := by rfl

/-- Horizontal finite-difference operator $\tilde{L}_2 : \mathbb{R}^{M \times N} \to
\mathbb{R}^{M \times N}$ with reflexive (Neumann) boundary condition at the right edge. -/
noncomputable def discreteGrad2 (M N : ℕ) : ImageSpace M N →L[ℝ] ImageSpace M N :=
  ({ toFun := fun x ↦ WithLp.toLp 2 fun ij : Fin M × Fin N ↦
        if h : ij.2.val + 1 < N then x (ij.1, ⟨ij.2.val + 1, h⟩) - x ij else 0
     map_add' := fun x y ↦ by
       ext ij; dsimp only [PiLp.add_apply, WithLp.ofLp_toLp]; split_ifs <;> ring
     map_smul' := fun c x ↦ by
       ext ij; dsimp only [PiLp.smul_apply, WithLp.ofLp_toLp, RingHom.id_apply, smul_eq_mul]
       split_ifs <;> ring } : ImageSpace M N →ₗ[ℝ] ImageSpace M N).toContinuousLinearMap

/-- Coordinate evaluation of `discreteGrad2`. -/
@[simp, grind =] theorem discreteGrad2_apply (M N : ℕ) (x : ImageSpace M N) (ij : Fin M × Fin N) :
    discreteGrad2 M N x ij =
      if h : ij.2.val + 1 < N then x (ij.1, ⟨ij.2.val + 1, h⟩) - x ij else 0 := by rfl

/-- Reflexive (Neumann) discrete gradient operator
$\tilde{L} = (\tilde{L}_1, \tilde{L}_2) : \mathbb{R}^{M \times N} \to \mathcal{Y}$. -/
noncomputable def discreteGrad (M N : ℕ) : ImageSpace M N →L[ℝ] GradFieldSpace M N :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (ImageSpace M N) (ImageSpace M N)).symm
  e.toContinuousLinearMap.comp ((discreteGrad1 M N).prod (discreteGrad2 M N))

/-- Definitional unfolding of `discreteGrad`. -/
theorem discreteGrad_def (M N : ℕ) :
    discreteGrad M N =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (ImageSpace M N)
        (ImageSpace M N)).symm.toContinuousLinearMap.comp
        ((discreteGrad1 M N).prod (discreteGrad2 M N)) := by rfl

/-- First component of `discreteGrad M N x`. -/
@[simp, grind =] theorem discreteGrad_fst (M N : ℕ) (x : ImageSpace M N) :
    (discreteGrad M N x).fst = discreteGrad1 M N x := by rfl

/-- Second component of `discreteGrad M N x`. -/
@[simp, grind =] theorem discreteGrad_snd (M N : ℕ) (x : ImageSpace M N) :
    (discreteGrad M N x).snd = discreteGrad2 M N x := by rfl

private lemma sum_fin_shift_le {K : ℕ} (a : Fin K → ℝ) (ha : ∀ k, 0 ≤ a k) :
    (∑ k : Fin K, if h : k.val + 1 < K then a ⟨k.val + 1, h⟩ else 0) ≤ ∑ k : Fin K, a k := by
  cases K with
  | zero => simp
  | succ K' =>
    have hL : (∑ k : Fin (K' + 1), if h : k.val + 1 < K' + 1 then a ⟨k.val + 1, h⟩ else 0) =
        ∑ k : Fin K', a k.succ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.castSucc.val + 1 < K' + 1 := by simp [k.isLt]
      simp only [hk, ↓reduceDIte]; rfl
    rw [hL, Fin.sum_univ_succ]; linarith [ha 0]

private lemma norm_discreteGrad1_apply_sq_le (M N : ℕ) (x : ImageSpace M N) :
    ‖discreteGrad1 M N x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  rw [imageSpace_norm_sq_eq, imageSpace_norm_sq_eq]
  have hterm : ∀ ij : Fin M × Fin N,
      discreteGrad1 M N x ij ^ 2 ≤
        (if h : ij.1.val + 1 < M then 2 * x (⟨ij.1.val + 1, h⟩, ij.2) ^ 2 else 0) +
        2 * x ij ^ 2 := fun ij ↦ by
    rw [discreteGrad1_apply]
    split_ifs with h
    · nlinarith [sq_nonneg (x (⟨ij.1.val + 1, h⟩, ij.2) + x ij)]
    · linarith [sq_nonneg (x ij)]
  have hsum1 : (∑ ij : Fin M × Fin N,
      if h : ij.1.val + 1 < M then 2 * x (⟨ij.1.val + 1, h⟩, ij.2) ^ 2 else 0) ≤
      ∑ ij : Fin M × Fin N, 2 * x ij ^ 2 := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    exact Finset.sum_le_sum fun j _ ↦ sum_fin_shift_le (fun i ↦ 2 * x (i, j) ^ 2) fun i ↦ by
      positivity
  calc ∑ ij : Fin M × Fin N, discreteGrad1 M N x ij ^ 2
      ≤ ∑ ij : Fin M × Fin N,
          ((if h : ij.1.val + 1 < M then 2 * x (⟨ij.1.val + 1, h⟩, ij.2) ^ 2 else 0) +
            2 * x ij ^ 2) := Finset.sum_le_sum fun ij _ ↦ hterm ij
    _ = (∑ ij : Fin M × Fin N,
          if h : ij.1.val + 1 < M then 2 * x (⟨ij.1.val + 1, h⟩, ij.2) ^ 2 else 0) +
          ∑ ij : Fin M × Fin N, 2 * x ij ^ 2 := Finset.sum_add_distrib
    _ ≤ (∑ ij : Fin M × Fin N, 2 * x ij ^ 2) + ∑ ij : Fin M × Fin N, 2 * x ij ^ 2 :=
        add_le_add_left hsum1 _
    _ = 4 * ∑ ij : Fin M × Fin N, x ij ^ 2 := by rw [← Finset.mul_sum]; ring

private lemma norm_discreteGrad2_apply_sq_le (M N : ℕ) (x : ImageSpace M N) :
    ‖discreteGrad2 M N x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  rw [imageSpace_norm_sq_eq, imageSpace_norm_sq_eq]
  have hterm : ∀ ij : Fin M × Fin N,
      discreteGrad2 M N x ij ^ 2 ≤
        (if h : ij.2.val + 1 < N then 2 * x (ij.1, ⟨ij.2.val + 1, h⟩) ^ 2 else 0) +
        2 * x ij ^ 2 := fun ij ↦ by
    rw [discreteGrad2_apply]
    split_ifs with h
    · nlinarith [sq_nonneg (x (ij.1, ⟨ij.2.val + 1, h⟩) + x ij)]
    · linarith [sq_nonneg (x ij)]
  have hsum2 : (∑ ij : Fin M × Fin N,
      if h : ij.2.val + 1 < N then 2 * x (ij.1, ⟨ij.2.val + 1, h⟩) ^ 2 else 0) ≤
      ∑ ij : Fin M × Fin N, 2 * x ij ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ ↦ sum_fin_shift_le (fun j ↦ 2 * x (i, j) ^ 2) fun j ↦ by
      positivity
  calc ∑ ij : Fin M × Fin N, discreteGrad2 M N x ij ^ 2
      ≤ ∑ ij : Fin M × Fin N,
          ((if h : ij.2.val + 1 < N then 2 * x (ij.1, ⟨ij.2.val + 1, h⟩) ^ 2 else 0) +
            2 * x ij ^ 2) := Finset.sum_le_sum fun ij _ ↦ hterm ij
    _ = (∑ ij : Fin M × Fin N,
          if h : ij.2.val + 1 < N then 2 * x (ij.1, ⟨ij.2.val + 1, h⟩) ^ 2 else 0) +
          ∑ ij : Fin M × Fin N, 2 * x ij ^ 2 := Finset.sum_add_distrib
    _ ≤ (∑ ij : Fin M × Fin N, 2 * x ij ^ 2) + ∑ ij : Fin M × Fin N, 2 * x ij ^ 2 :=
        add_le_add_left hsum2 _
    _ = 4 * ∑ ij : Fin M × Fin N, x ij ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Pointwise quadratic norm bound for the Neumann discrete gradient:
$\|\tilde{L} x\|^2 \le 8 \|x\|^2$. -/
theorem norm_discreteGrad_apply_sq_le (M N : ℕ) (x : ImageSpace M N) :
    ‖discreteGrad M N x‖ ^ 2 ≤ 8 * ‖x‖ ^ 2 := by
  have hsplit : ‖discreteGrad M N x‖ ^ 2 =
      ‖discreteGrad1 M N x‖ ^ 2 + ‖discreteGrad2 M N x‖ ^ 2 := by
    rw [gradFieldSpace_norm_sq_eq, imageSpace_norm_sq_eq, imageSpace_norm_sq_eq,
      ← Finset.sum_add_distrib]
    rfl
  rw [hsplit]
  linarith [norm_discreteGrad1_apply_sq_le M N x, norm_discreteGrad2_apply_sq_le M N x]

/-- Operator-norm bound $\|\tilde{L}\| \le 2 \sqrt{2}$ for the Neumann discrete gradient. -/
theorem opNorm_discreteGrad_le (M N : ℕ) : ‖discreteGrad M N‖ ≤ 2 * Real.sqrt 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq : ‖discreteGrad M N x‖ ^ 2 ≤ (2 * Real.sqrt 2 * ‖x‖) ^ 2 := by
    calc ‖discreteGrad M N x‖ ^ 2 ≤ 8 * ‖x‖ ^ 2 := norm_discreteGrad_apply_sq_le M N x
      _ = (2 * Real.sqrt 2 * ‖x‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Squared operator-norm bound $\|\tilde{L}\|^2 \le 8$ for the Neumann discrete gradient. -/
theorem opNorm_discreteGrad_sq_le (M N : ℕ) : ‖discreteGrad M N‖ ^ 2 ≤ 8 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (opNorm_discreteGrad_le M N) 2
  calc ‖discreteGrad M N‖ ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := h
    _ = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Chambolle's negative discrete divergence operator $\tilde{L}^* : \mathcal{Y} \to
\mathbb{R}^{M \times N}$ adjoint to the Neumann discrete gradient `discreteGrad M N`. -/
noncomputable def discreteDiv (M N : ℕ) : GradFieldSpace M N →L[ℝ] ImageSpace M N :=
  ({ toFun := fun pq ↦ WithLp.toLp 2 fun ij : Fin M × Fin N ↦
       ((if h : 0 < ij.1.val then pq.ofLp.1 (⟨ij.1.val - 1, by omega⟩, ij.2) else 0) -
        (if ij.1.val + 1 < M then pq.ofLp.1 ij else 0)) +
       ((if h : 0 < ij.2.val then pq.ofLp.2 (ij.1, ⟨ij.2.val - 1, by omega⟩) else 0) -
        (if ij.2.val + 1 < N then pq.ofLp.2 ij else 0))
     map_add' := fun pq uv ↦ by
       ext ij
       dsimp only [PiLp.add_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, WithLp.ofLp_toLp]
       split_ifs <;> ring
     map_smul' := fun c pq ↦ by
       ext ij
       dsimp only [PiLp.smul_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
         WithLp.ofLp_toLp, RingHom.id_apply, smul_eq_mul]
       split_ifs <;> ring } : GradFieldSpace M N →ₗ[ℝ] ImageSpace M N).toContinuousLinearMap

/-- Coordinate formula for Chambolle's discrete divergence adjoint `discreteDiv`. -/
@[simp, grind =] theorem discreteDiv_apply (M N : ℕ) (pq : GradFieldSpace M N)
    (ij : Fin M × Fin N) :
    discreteDiv M N pq ij =
      ((if h : 0 < ij.1.val then pq.ofLp.1 (⟨ij.1.val - 1, by omega⟩, ij.2) else 0) -
       (if ij.1.val + 1 < M then pq.ofLp.1 ij else 0)) +
      ((if h : 0 < ij.2.val then pq.ofLp.2 (ij.1, ⟨ij.2.val - 1, by omega⟩) else 0) -
       (if ij.2.val + 1 < N then pq.ofLp.2 ij else 0)) := by rfl

private lemma sum_fin_shift_eq {K : ℕ} (a b : Fin K → ℝ) :
    (∑ k : Fin K, if h : k.val + 1 < K then a ⟨k.val + 1, h⟩ * b k else 0) =
      ∑ k : Fin K, if h : 0 < k.val then a k * b ⟨k.val - 1, by omega⟩ else 0 := by
  cases K with
  | zero => simp
  | succ K' =>
    have hL : (∑ k : Fin (K' + 1),
        if h : k.val + 1 < K' + 1 then a ⟨k.val + 1, h⟩ * b k else 0) =
        ∑ k : Fin K', a k.succ * b k.castSucc := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.castSucc.val + 1 < K' + 1 := by simp [k.isLt]
      simp only [hk, ↓reduceDIte]; rfl
    have hR : (∑ k : Fin (K' + 1),
        if h : 0 < k.val then a k * b ⟨k.val - 1, by omega⟩ else 0) =
        ∑ k : Fin K', a k.succ * b k.castSucc := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : 0 < k.succ.val := Nat.succ_pos _
      simp only [hk, ↓reduceDIte]; rfl
    exact hL.trans hR.symm

/-- Explicit adjoint identity: `(discreteGrad M N).adjoint = discreteDiv M N`. -/
theorem adjoint_discreteGrad_eq_discreteDiv (M N : ℕ) :
    (discreteGrad M N).adjoint = discreteDiv M N := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro pq x
  rw [imageSpace_inner_eq, gradFieldSpace_inner_eq]
  have h1 : (∑ ij : Fin M × Fin N,
      ((if h : 0 < ij.1.val then pq.ofLp.1 (⟨ij.1.val - 1, by omega⟩, ij.2) else 0) -
       (if ij.1.val + 1 < M then pq.ofLp.1 ij else 0)) * x ij) =
      ∑ ij : Fin M × Fin N, pq.ofLp.1 ij * discreteGrad1 M N x ij := by
    have hA : (∑ ij : Fin M × Fin N,
        (if h : 0 < ij.1.val then pq.ofLp.1 (⟨ij.1.val - 1, by omega⟩, ij.2) else 0) * x ij) =
        ∑ ij : Fin M × Fin N,
          if h : ij.1.val + 1 < M then x (⟨ij.1.val + 1, h⟩, ij.2) * pq.ofLp.1 ij else 0 := by
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; symm
      convert sum_fin_shift_eq (fun i : Fin M ↦ x (i, j)) (fun i : Fin M ↦ pq.ofLp.1 (i, j))
        using 1
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have hB : (∑ ij : Fin M × Fin N, pq.ofLp.1 ij * discreteGrad1 M N x ij) =
        (∑ ij : Fin M × Fin N,
          if h : ij.1.val + 1 < M then x (⟨ij.1.val + 1, h⟩, ij.2) * pq.ofLp.1 ij else 0) -
        ∑ ij : Fin M × Fin N,
          (if ij.1.val + 1 < M then pq.ofLp.1 ij else 0) * x ij := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ij _ ↦ by rw [discreteGrad1_apply]; split_ifs <;> ring
    rw [hB, ← hA, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  have h2 : (∑ ij : Fin M × Fin N,
      ((if h : 0 < ij.2.val then pq.ofLp.2 (ij.1, ⟨ij.2.val - 1, by omega⟩) else 0) -
       (if ij.2.val + 1 < N then pq.ofLp.2 ij else 0)) * x ij) =
      ∑ ij : Fin M × Fin N, pq.ofLp.2 ij * discreteGrad2 M N x ij := by
    have hA : (∑ ij : Fin M × Fin N,
        (if h : 0 < ij.2.val then pq.ofLp.2 (ij.1, ⟨ij.2.val - 1, by omega⟩) else 0) * x ij) =
        ∑ ij : Fin M × Fin N,
          if h : ij.2.val + 1 < N then x (ij.1, ⟨ij.2.val + 1, h⟩) * pq.ofLp.2 ij else 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; symm
      convert sum_fin_shift_eq (fun j : Fin N ↦ x (i, j)) (fun j : Fin N ↦ pq.ofLp.2 (i, j))
        using 1
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hB : (∑ ij : Fin M × Fin N, pq.ofLp.2 ij * discreteGrad2 M N x ij) =
        (∑ ij : Fin M × Fin N,
          if h : ij.2.val + 1 < N then x (ij.1, ⟨ij.2.val + 1, h⟩) * pq.ofLp.2 ij else 0) -
        ∑ ij : Fin M × Fin N,
          (if ij.2.val + 1 < N then pq.ofLp.2 ij else 0) * x ij := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ij _ ↦ by rw [discreteGrad2_apply]; split_ifs <;> ring
    rw [hB, ← hA, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  calc ∑ ij : Fin M × Fin N, discreteDiv M N pq ij * x ij
      = (∑ ij : Fin M × Fin N,
          ((if h : 0 < ij.1.val then pq.ofLp.1 (⟨ij.1.val - 1, by omega⟩, ij.2) else 0) -
           (if ij.1.val + 1 < M then pq.ofLp.1 ij else 0)) * x ij) +
        (∑ ij : Fin M × Fin N,
          ((if h : 0 < ij.2.val then pq.ofLp.2 (ij.1, ⟨ij.2.val - 1, by omega⟩) else 0) -
           (if ij.2.val + 1 < N then pq.ofLp.2 ij else 0)) * x ij) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ij _ ↦ by rw [discreteDiv_apply]; ring
    _ = (∑ ij : Fin M × Fin N, pq.ofLp.1 ij * discreteGrad1 M N x ij) +
        (∑ ij : Fin M × Fin N, pq.ofLp.2 ij * discreteGrad2 M N x ij) := by rw [h1, h2]
    _ = ∑ ij : Fin M × Fin N,
          (pq.ofLp.1 ij * (discreteGrad M N x).ofLp.1 ij +
            pq.ofLp.2 ij * (discreteGrad M N x).ofLp.2 ij) := by
          rw [← Finset.sum_add_distrib]; rfl

end SpacesAndGradient

/-! ### Isotropic Total Variation, Coupled Norm, Dual Norm, and Conjugate -/

section CoupledNormAndTV

/-- Discrete isotropic total variation $\mathrm{TV}_{\mathrm{iso}}(x)$ of an $M \times N$ image
with reflexive boundary terms on the bottom row and rightmost column. -/
noncomputable def tvIso (M N : ℕ) (x : ImageSpace M N) : ℝ :=
  (∑ i : Fin (M - 1), ∑ j : Fin (N - 1),
    Real.sqrt
      ((x (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩) -
          x (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)) ^ 2 +
       (x (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩) -
          x (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)) ^ 2)) +
  (if hN : 1 ≤ N then
    ∑ i : Fin (M - 1),
      |x (⟨i.val + 1, by omega⟩, ⟨N - 1, by omega⟩) - x (⟨i.val, by omega⟩, ⟨N - 1, by omega⟩)|
   else 0) +
  (if hM : 1 ≤ M then
    ∑ j : Fin (N - 1),
      |x (⟨M - 1, by omega⟩, ⟨j.val + 1, by omega⟩) - x (⟨M - 1, by omega⟩, ⟨j.val, by omega⟩)|
   else 0)

/-- The coupled $\ell_1/\ell_2$ norm $\|(y, z)\|_\times = \sum_{i,j} \sqrt{y_{i,j}^2 + z_{i,j}^2}$
on `GradFieldSpace M N`. -/
noncomputable def coupledNorm (M N : ℕ) (yz : GradFieldSpace M N) : ℝ :=
  ∑ ij : Fin M × Fin N, Real.sqrt (yz.ofLp.1 ij ^ 2 + yz.ofLp.2 ij ^ 2)

/-- Definitional unfolding of `coupledNorm`. -/
theorem coupledNorm_def (M N : ℕ) (yz : GradFieldSpace M N) :
    coupledNorm M N yz =
      ∑ ij : Fin M × Fin N, Real.sqrt (yz.ofLp.1 ij ^ 2 + yz.ofLp.2 ij ^ 2) := by rfl

/-- Nonnegativity of `coupledNorm`. -/
theorem coupledNorm_nonneg (M N : ℕ) (yz : GradFieldSpace M N) : 0 ≤ coupledNorm M N yz :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- `coupledNorm` vanishes at `0`. -/
@[simp] theorem coupledNorm_zero (M N : ℕ) : coupledNorm M N 0 = 0 := by simp [coupledNorm_def]

/-- Positive definiteness of `coupledNorm`: $\|(y, z)\|_\times = 0 \iff (y, z) = 0$. -/
@[simp] theorem coupledNorm_eq_zero_iff (M N : ℕ) (yz : GradFieldSpace M N) :
    coupledNorm M N yz = 0 ↔ yz = 0 := by
  constructor
  · intro h0
    rw [coupledNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)] at h0
    refine gradFieldSpace_ext (fun ij ↦ ?_) (fun ij ↦ ?_)
    · have hij := (Real.sqrt_eq_zero (by positivity)).mp (h0 ij (Finset.mem_univ ij))
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (yz.ofLp.2 ij)])
    · have hij := (Real.sqrt_eq_zero (by positivity)).mp (h0 ij (Finset.mem_univ ij))
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (yz.ofLp.1 ij)])
  · rintro rfl; exact coupledNorm_zero M N

/-- Positive homogeneity of `coupledNorm`: $\|c (y, z)\|_\times = |c| \|(y, z)\|_\times$. -/
@[simp] theorem coupledNorm_smul (M N : ℕ) (c : ℝ) (yz : GradFieldSpace M N) :
    coupledNorm M N (c • yz) = |c| * coupledNorm M N yz := by
  rw [coupledNorm_def, coupledNorm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have hsq : (c • yz).ofLp.1 ij ^ 2 + (c • yz).ofLp.2 ij ^ 2 =
      c ^ 2 * (yz.ofLp.1 ij ^ 2 + yz.ofLp.2 ij ^ 2) := by
    change (c * yz.ofLp.1 ij) ^ 2 + (c * yz.ofLp.2 ij) ^ 2 = _; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma sqrt_pair_add_le (a b c d : ℝ) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤
      Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have hcs : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)])
  have hsq : (Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2)) ^ 2 ≤
      (Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity),
      add_sq (Real.sqrt (a ^ 2 + b ^ 2)) (Real.sqrt (c ^ 2 + d ^ 2)),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq

/-- Triangle inequality for `coupledNorm`. -/
theorem coupledNorm_add_le (M N : ℕ) (yz pq : GradFieldSpace M N) :
    coupledNorm M N (yz + pq) ≤ coupledNorm M N yz + coupledNorm M N pq := by
  rw [coupledNorm_def, coupledNorm_def, coupledNorm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ij _ ↦
    sqrt_pair_add_le (yz.ofLp.1 ij) (yz.ofLp.2 ij) (pq.ofLp.1 ij) (pq.ofLp.2 ij)

/-- Continuity of `coupledNorm`. -/
theorem continuous_coupledNorm (M N : ℕ) : Continuous (coupledNorm M N) := by
  refine continuous_sum_finset Finset.univ _ fun ij _ ↦ Real.continuous_sqrt.comp ?_
  have h1 : Continuous (fun yz : GradFieldSpace M N ↦ yz.ofLp.1 ij) :=
    (EuclideanSpace.proj ij).continuous.comp
      (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
  have h2 : Continuous (fun yz : GradFieldSpace M N ↦ yz.ofLp.2 ij) :=
    (EuclideanSpace.proj ij).continuous.comp
      (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
  exact (h1.pow 2).add (h2.pow 2)

/-- Convexity of `coupledNorm` on `GradFieldSpace M N`. -/
theorem convexOn_coupledNorm (M N : ℕ) : ConvexOn ℝ Set.univ (coupledNorm M N) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc coupledNorm M N (a • x + b • y)
      ≤ coupledNorm M N (a • x) + coupledNorm M N (b • y) := coupledNorm_add_le M N _ _
    _ = a * coupledNorm M N x + b * coupledNorm M N y := by
        rw [coupledNorm_smul, coupledNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Exact algebraic identity $\mathrm{TV}_{\mathrm{iso}}(x) = \|\tilde{L} x\|_\times$ for all
$M \ge 1$ and $N \ge 1$. -/
theorem tvIso_eq_coupledNorm_discreteGrad {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (x : ImageSpace M N) : tvIso M N x = coupledNorm M N (discreteGrad M N x) := by
  obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [tvIso, coupledNorm_def, Fintype.sum_prod_type]
  simp only [hM, hN, ↓reduceDIte]
  rw [Fin.sum_univ_castSucc]
  have hrow : ∀ i : Fin M',
      (∑ j : Fin (N' + 1),
        Real.sqrt ((discreteGrad (M' + 1) (N' + 1) x).ofLp.1 (i.castSucc, j) ^ 2 +
          (discreteGrad (M' + 1) (N' + 1) x).ofLp.2 (i.castSucc, j) ^ 2)) =
      (∑ j : Fin N',
        Real.sqrt ((x (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩) -
            x (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)) ^ 2 +
          (x (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩) -
            x (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)) ^ 2)) +
      |x (⟨i.val + 1, by omega⟩, ⟨N', by omega⟩) - x (⟨i.val, by omega⟩, ⟨N', by omega⟩)| := by
    intro i; rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi : i.castSucc.val + 1 < M' + 1 := by simp [i.isLt]
      have hj : j.castSucc.val + 1 < N' + 1 := by simp [j.isLt]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, discreteGrad_fst, discreteGrad_snd,
        discreteGrad1_apply, discreteGrad2_apply, hi, hj, ↓reduceDIte]; rfl
    · have hi : i.castSucc.val + 1 < M' + 1 := by simp [i.isLt]
      have hj : ¬ ((Fin.last N').val + 1 < N' + 1) := by simp
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, discreteGrad_fst, discreteGrad_snd,
        discreteGrad1_apply, discreteGrad2_apply, hi, hj, ↓reduceDIte,
        zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; rfl
  have hlast : (∑ j : Fin (N' + 1),
      Real.sqrt ((discreteGrad (M' + 1) (N' + 1) x).ofLp.1 (Fin.last M', j) ^ 2 +
        (discreteGrad (M' + 1) (N' + 1) x).ofLp.2 (Fin.last M', j) ^ 2)) =
      ∑ j : Fin N',
        |x (⟨M', by omega⟩, ⟨j.val + 1, by omega⟩) - x (⟨M', by omega⟩, ⟨j.val, by omega⟩)| := by
    rw [Fin.sum_univ_castSucc]
    have hcorner :
        Real.sqrt ((discreteGrad (M' + 1) (N' + 1) x).ofLp.1 (Fin.last M', Fin.last N') ^ 2 +
          (discreteGrad (M' + 1) (N' + 1) x).ofLp.2 (Fin.last M', Fin.last N') ^ 2) = 0 := by
      have hi : ¬ ((Fin.last M').val + 1 < M' + 1) := by simp
      have hj : ¬ ((Fin.last N').val + 1 < N' + 1) := by simp
      rw [WithLp.ofLp_fst, WithLp.ofLp_snd, discreteGrad_fst, discreteGrad_snd,
        discreteGrad1_apply, discreteGrad2_apply]
      simp only [hi, hj, ↓reduceDIte, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_zero]
    rw [hcorner, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : ¬ ((Fin.last M').val + 1 < M' + 1) := by simp
    have hj : j.castSucc.val + 1 < N' + 1 := by simp [j.isLt]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, discreteGrad_fst, discreteGrad_snd,
      discreteGrad1_apply, discreteGrad2_apply, hi, hj, ↓reduceDIte,
      zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs]; rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_add_distrib, hlast]
  rfl

/-- Dual norm $\|(p, q)\|_{\times *} = \max_{i,j} \sqrt{p_{i,j}^2 + q_{i,j}^2}$ on
`GradFieldSpace M N` (taking value `0` when the grid is empty). -/
noncomputable def coupledDualNorm (M N : ℕ) (pq : GradFieldSpace M N) : ℝ :=
  if h : (Finset.univ : Finset (Fin M × Fin N)).Nonempty then
    Finset.univ.sup' h fun ij : Fin M × Fin N ↦
      Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2)
  else 0

/-- Definitional unfolding of `coupledDualNorm`. -/
theorem coupledDualNorm_def (M N : ℕ) (pq : GradFieldSpace M N) :
    coupledDualNorm M N pq =
      if h : (Finset.univ : Finset (Fin M × Fin N)).Nonempty then
        Finset.univ.sup' h fun ij : Fin M × Fin N ↦
          Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2)
      else 0 := by rfl

/-- Nonnegativity of `coupledDualNorm`. -/
theorem coupledDualNorm_nonneg (M N : ℕ) (pq : GradFieldSpace M N) :
    0 ≤ coupledDualNorm M N pq := by
  rw [coupledDualNorm_def]
  split_ifs with h
  · obtain ⟨ij, hij⟩ := h
    exact (Real.sqrt_nonneg _).trans (Finset.le_sup' (f := fun ij : Fin M × Fin N ↦
      Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2)) hij)
  · exact le_rfl

/-- Characterization of `coupledDualNorm M N pq ≤ r` for `0 ≤ r`: every pixel Euclidean pair
length is bounded by `r`. -/
theorem coupledDualNorm_le_iff {M N : ℕ} {pq : GradFieldSpace M N} {r : ℝ} (hr : 0 ≤ r) :
    coupledDualNorm M N pq ≤ r ↔
      ∀ ij : Fin M × Fin N, Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2) ≤ r := by
  rw [coupledDualNorm_def]
  split_ifs with h
  · simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  · simp only [Finset.not_nonempty_iff_eq_empty] at h
    refine ⟨fun _ ij ↦ ?_, fun _ ↦ hr⟩
    exfalso; have := Finset.mem_univ ij; rw [h] at this; exact Finset.notMem_empty _ this

/-- Pixel bound: $\sqrt{p_{i,j}^2 + q_{i,j}^2} \le \|(p, q)\|_{\times *}$ for every $(i, j)$. -/
theorem sqrt_sq_add_sq_le_coupledDualNorm {M N : ℕ} (pq : GradFieldSpace M N)
    (ij : Fin M × Fin N) :
    Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2) ≤ coupledDualNorm M N pq :=
  (coupledDualNorm_le_iff (coupledDualNorm_nonneg M N pq)).mp le_rfl ij

/-- Dual-norm attainment on a nonempty grid: there exists a pixel achieving `coupledDualNorm`. -/
theorem exists_eq_coupledDualNorm {M N : ℕ} [NeZero M] [NeZero N] (pq : GradFieldSpace M N) :
    ∃ ij : Fin M × Fin N, Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2) =
      coupledDualNorm M N pq := by
  have hne : (Finset.univ : Finset (Fin M × Fin N)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨ij, -, hij⟩ := Finset.exists_mem_eq_sup' hne
    (fun ij : Fin M × Fin N ↦ Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2))
  exact ⟨ij, by rw [coupledDualNorm_def]; simp only [hne, ↓reduceDIte]; exact hij.symm⟩

/-- Hölder inequality for the coupled norm pair:
$\langle (p, q), (y, z) \rangle \le \|(p, q)\|_{\times *} \|(y, z)\|_\times$. -/
theorem inner_le_coupledDualNorm_mul_coupledNorm {M N : ℕ} (pq yz : GradFieldSpace M N) :
    ⟪pq, yz⟫_ℝ ≤ coupledDualNorm M N pq * coupledNorm M N yz := by
  rw [gradFieldSpace_inner_eq, coupledNorm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun ij _ ↦ ?_
  have hcs : pq.ofLp.1 ij * yz.ofLp.1 ij + pq.ofLp.2 ij * yz.ofLp.2 ij ≤
      Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2) *
        Real.sqrt (yz.ofLp.1 ij ^ 2 + yz.ofLp.2 ij ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (pq.ofLp.1 ij * yz.ofLp.2 ij -
      pq.ofLp.2 ij * yz.ofLp.1 ij)])
  exact hcs.trans (mul_le_mul_of_nonneg_right (sqrt_sq_add_sq_le_coupledDualNorm pq ij)
    (Real.sqrt_nonneg _))

private lemma exists_unit_coupledNorm_inner_eq {M N : ℕ} (pq : GradFieldSpace M N)
    {ij₀ : Fin M × Fin N} (hd_pos : 0 < Real.sqrt (pq.ofLp.1 ij₀ ^ 2 + pq.ofLp.2 ij₀ ^ 2)) :
    ∃ u : GradFieldSpace M N, coupledNorm M N u = 1 ∧
      ⟪pq, u⟫_ℝ = Real.sqrt (pq.ofLp.1 ij₀ ^ 2 + pq.ofLp.2 ij₀ ^ 2) := by
  set d : ℝ := Real.sqrt (pq.ofLp.1 ij₀ ^ 2 + pq.ofLp.2 ij₀ ^ 2)
  let u : GradFieldSpace M N :=
    WithLp.toLp 2
      (WithLp.toLp 2 (fun ij ↦ if ij = ij₀ then pq.ofLp.1 ij₀ / d else 0),
       WithLp.toLp 2 (fun ij ↦ if ij = ij₀ then pq.ofLp.2 ij₀ / d else 0))
  refine ⟨u, ?_, ?_⟩
  · rw [coupledNorm_def, Finset.sum_eq_single ij₀]
    · simp only [u, ↓reduceIte]
      have hsq : (pq.ofLp.1 ij₀ / d) ^ 2 + (pq.ofLp.2 ij₀ / d) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hd_pos.ne')]
        exact (Real.sq_sqrt (by positivity)).symm
      rw [hsq, Real.sqrt_one]
    · intro ij _ hij; simp [u, hij]
    · intro h; exact absurd (Finset.mem_univ ij₀) h
  · rw [gradFieldSpace_inner_eq, Finset.sum_eq_single ij₀]
    · simp only [u, ↓reduceIte]
      have hnum : pq.ofLp.1 ij₀ * (pq.ofLp.1 ij₀ / d) +
          pq.ofLp.2 ij₀ * (pq.ofLp.2 ij₀ / d) =
          (pq.ofLp.1 ij₀ ^ 2 + pq.ofLp.2 ij₀ ^ 2) / d := by ring
      rw [hnum, ← Real.sq_sqrt (show 0 ≤ pq.ofLp.1 ij₀ ^ 2 + pq.ofLp.2 ij₀ ^ 2 by positivity),
        sq, mul_div_cancel_right₀ _ hd_pos.ne']
    · intro ij _ hij; simp [u, hij]
    · intro h; exact absurd (Finset.mem_univ ij₀) h

/-- Dual norm supremum characterization on a nonempty grid:
$\sup_{\| (y, z) \|_\times \le 1} \langle (p, q), (y, z) \rangle = \|(p, q)\|_{\times *}$. -/
theorem sSup_inner_eq_coupledDualNorm {M N : ℕ} [NeZero M] [NeZero N] (pq : GradFieldSpace M N) :
    sSup {r : ℝ | ∃ yz : GradFieldSpace M N, coupledNorm M N yz ≤ 1 ∧ r = ⟪pq, yz⟫_ℝ} =
      coupledDualNorm M N pq := by
  set S : Set ℝ := {r : ℝ | ∃ yz : GradFieldSpace M N, coupledNorm M N yz ≤ 1 ∧ r = ⟪pq, yz⟫_ℝ}
  have hne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hup : ∀ r ∈ S, r ≤ coupledDualNorm M N pq := by
    rintro r ⟨yz, hyz, rfl⟩
    calc ⟪pq, yz⟫_ℝ ≤ coupledDualNorm M N pq * coupledNorm M N yz :=
          inner_le_coupledDualNorm_mul_coupledNorm pq yz
      _ ≤ coupledDualNorm M N pq * 1 :=
          mul_le_mul_of_nonneg_left hyz (coupledDualNorm_nonneg M N pq)
      _ = coupledDualNorm M N pq := mul_one _
  have hbdd : BddAbove S := ⟨coupledDualNorm M N pq, hup⟩
  refine le_antisymm (csSup_le hne hup) ?_
  obtain ⟨ij₀, hij₀⟩ := exists_eq_coupledDualNorm pq
  by_cases hd : Real.sqrt (pq.ofLp.1 ij₀ ^ 2 + pq.ofLp.2 ij₀ ^ 2) = 0
  · rw [← hij₀, hd]; exact le_csSup hbdd ⟨0, by simp, by simp⟩
  · have hd_pos : 0 < Real.sqrt (pq.ofLp.1 ij₀ ^ 2 + pq.ofLp.2 ij₀ ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd)
    obtain ⟨u, hu_norm, hu_inner⟩ := exists_unit_coupledNorm_inner_eq pq hd_pos
    rw [← hij₀]; exact le_csSup hbdd ⟨u, hu_norm.le, hu_inner.symm⟩

/-- Fenchel–Legendre conjugate of the coupled norm:
$(\|\cdot\|_\times)^*(p, q) = \iota_{\{\|(u, v)\|_{\times *} \le 1\}}(p, q)$. -/
theorem fenchelConjugate_coupledNorm_eq_charIndicator {M N : ℕ} (pq : GradFieldSpace M N) :
    TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N))
        (fun yz ↦ (coupledNorm M N yz : EReal)) pq =
      charIndicator {uv : GradFieldSpace M N | coupledDualNorm M N uv ≤ 1} pq := by
  by_cases hle : coupledDualNorm M N pq ≤ 1
  · rw [charIndicator_of_mem hle]
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le _ fun yz ↦ ?_
      rw [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        sub_nonpos, real_inner_comm]
      calc ⟪pq, yz⟫_ℝ ≤ coupledDualNorm M N pq * coupledNorm M N yz :=
            inner_le_coupledDualNorm_mul_coupledNorm pq yz
        _ ≤ 1 * coupledNorm M N yz := mul_le_mul_of_nonneg_right hle (coupledNorm_nonneg M N yz)
        _ = coupledNorm M N yz := one_mul _
    · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ (GradFieldSpace M N))
        (fun yz ↦ (coupledNorm M N yz : EReal)) 0 pq
      simpa [innerₗ_apply_apply] using h0
  · rw [charIndicator_of_notMem hle]
    have hgt : 1 < coupledDualNorm M N pq := lt_of_not_ge hle
    have hne : (Finset.univ : Finset (Fin M × Fin N)).Nonempty := by
      by_contra hempty
      rw [coupledDualNorm_def] at hgt
      simp only [hempty, ↓reduceDIte] at hgt
      linarith
    obtain ⟨ij₀, -, hij₀⟩ := Finset.exists_mem_eq_sup' hne
      (fun ij : Fin M × Fin N ↦ Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2))
    set d : ℝ := Real.sqrt (pq.ofLp.1 ij₀ ^ 2 + pq.ofLp.2 ij₀ ^ 2)
    have hd_gt : 1 < d := by
      rw [coupledDualNorm_def] at hgt; simp only [hne, ↓reduceDIte] at hgt
      rwa [← hij₀]
    obtain ⟨u, hu_norm, hu_inner⟩ := exists_unit_coupledNorm_inner_eq pq (by linarith)
    refine ereal_eq_top_of_forall_coe_lt fun r ↦ ?_
    let t : ℝ := max 1 ((r + 1) / (d - 1))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hstep := TauCeti.sub_le_fenchelConjugate (innerₗ (GradFieldSpace M N))
      (fun yz ↦ (coupledNorm M N yz : EReal)) (t • u) pq
    rw [innerₗ_apply_apply, real_inner_smul_left, real_inner_comm pq u, hu_inner, coupledNorm_smul,
      abs_of_pos ht_pos, hu_norm, mul_one, ← EReal.coe_sub] at hstep
    have hlt : r < t * d - t := by
      have h2 : r + 1 ≤ t * (d - 1) := (div_le_iff₀ (sub_pos.mpr hd_gt)).mp (le_max_right _ _)
      linarith
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) hstep

end CoupledNormAndTV

/-! ### Deblurring Splitting Functionals, Conjugates, and Proximity Operators -/

section DeblurringFunctionalsAndProx

/-- Pixel constraint box $[0, 1]^{M \times N}$ inside `ImageSpace M N`. -/
def unitBox (M N : ℕ) : Set (ImageSpace M N) :=
  {x : ImageSpace M N | ∀ ij : Fin M × Fin N, x ij ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization of `unitBox`. -/
@[simp, grind =] theorem mem_unitBox_iff {M N : ℕ} {x : ImageSpace M N} :
    x ∈ unitBox M N ↔ ∀ ij : Fin M × Fin N, x ij ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Symmetric dual $\ell_\infty$ box $[-1, 1]^{M \times N}$ inside `ImageSpace M N`. -/
def symmUnitBox (M N : ℕ) : Set (ImageSpace M N) :=
  {p : ImageSpace M N | ∀ ij : Fin M × Fin N, p ij ∈ Set.Icc (-1 : ℝ) 1}

/-- Membership characterization of `symmUnitBox`. -/
@[simp, grind =] theorem mem_symmUnitBox_iff {M N : ℕ} {p : ImageSpace M N} :
    p ∈ symmUnitBox M N ↔ ∀ ij : Fin M × Fin N, p ij ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Dual coupled-norm ball $S = \{(p, q) \in \mathcal{Y} : \|(p, q)\|_{\times *} \le \lambda\}$. -/
def coupledDualBall (M N : ℕ) (lam : ℝ) : Set (GradFieldSpace M N) :=
  {pq : GradFieldSpace M N | coupledDualNorm M N pq ≤ lam}

/-- Membership characterization of `coupledDualBall`. -/
@[simp, grind =] theorem mem_coupledDualBall_iff {M N : ℕ} {lam : ℝ} {pq : GradFieldSpace M N} :
    pq ∈ coupledDualBall M N lam ↔ coupledDualNorm M N pq ≤ lam := by rfl

/-- Constraint indicator functional $f(x) = \iota_{[0, 1]^{M \times N}}(x)$. -/
noncomputable def deblurF (M N : ℕ) : ImageSpace M N → EReal := charIndicator (unitBox M N)

/-- Definitional unfolding of `deblurF`. -/
theorem deblurF_def (M N : ℕ) : deblurF M N = charIndicator (unitBox M N) := by rfl

/-- Pointwise evaluation of `deblurF`. -/
@[simp, grind =] theorem deblurF_apply (M N : ℕ) (x : ImageSpace M N) :
    deblurF M N x = charIndicator (unitBox M N) x := by rfl

/-- Data-fidelity functional $g_1(y) = \|y - b\|_1$ on `ImageSpace M N`. -/
noncomputable def deblurG1 (M N : ℕ) (b : ImageSpace M N) (y : ImageSpace M N) : EReal :=
  ((∑ ij : Fin M × Fin N, |y ij - b ij| : ℝ) : EReal)

/-- Pointwise evaluation of `deblurG1`. -/
@[simp, grind =] theorem deblurG1_apply (M N : ℕ) (b y : ImageSpace M N) :
    deblurG1 M N b y = ((∑ ij : Fin M × Fin N, |y ij - b ij| : ℝ) : EReal) := by rfl

/-- Scaled coupled-norm regularizer $g_2(y, z) = \lambda \|(y, z)\|_\times$. -/
noncomputable def deblurG2 (M N : ℕ) (lam : ℝ) (yz : GradFieldSpace M N) : EReal :=
  ((lam * coupledNorm M N yz : ℝ) : EReal)

/-- Pointwise evaluation of `deblurG2`. -/
@[simp, grind =] theorem deblurG2_apply (M N : ℕ) (lam : ℝ) (yz : GradFieldSpace M N) :
    deblurG2 M N lam yz = ((lam * coupledNorm M N yz : ℝ) : EReal) := by rfl

/-- Smooth quadratic Tikhonov regularizer $h(x) = \lambda \|x\|^2$. -/
noncomputable def deblurH (M N : ℕ) (lam : ℝ) (x : ImageSpace M N) : ℝ := lam * ‖x‖ ^ 2

/-- Pointwise evaluation of `deblurH`. -/
@[simp, grind =] theorem deblurH_apply (M N : ℕ) (lam : ℝ) (x : ImageSpace M N) :
    deblurH M N lam x = lam * ‖x‖ ^ 2 := by rfl

private lemma inGamma0_of_continuous_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hcont : Continuous φ) (hconv : ConvexOn ℝ Set.univ φ) :
    InGamma0 (fun x ↦ (φ x : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
  convert hconv.convex_epigraph using 1; ext ⟨x, t⟩; simp [EReal.coe_le_coe_iff]

/-- The pixel box $[0, 1]^{M \times N}$ is nonempty, closed, and convex, hence
`deblurF M N ∈ Γ₀`. -/
theorem inGamma0_deblurF (M N : ℕ) : InGamma0 (deblurF M N) := by
  rw [deblurF_def, inGamma0_charIndicator_iff]
  refine ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, ?_, ?_⟩
  · have hset : unitBox M N = ⋂ ij : Fin M × Fin N, {x : ImageSpace M N | x ij ∈ Set.Icc 0 1} := by
      ext x; simp
    rw [hset]
    exact isClosed_iInter fun ij ↦ isClosed_Icc.preimage (EuclideanSpace.proj ij).continuous
  · intro x hx y hy a b ha hb hab ij
    have hx' := hx ij; have hy' := hy ij
    change a * x ij + b * y ij ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by nlinarith [hx'.1, hy'.1], by nlinarith [hx'.2, hy'.2]⟩

/-- The $\ell_1$ data-fidelity functional `deblurG1 M N b` belongs to $\Gamma_0$. -/
theorem inGamma0_deblurG1 (M N : ℕ) (b : ImageSpace M N) : InGamma0 (deblurG1 M N b) := by
  refine inGamma0_of_continuous_convexOn ?_ ?_
  · refine continuous_sum_finset Finset.univ _ fun ij _ ↦ continuous_abs.comp ?_
    exact (EuclideanSpace.proj ij).continuous.sub continuous_const
  · refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ij _ ↦ ?_
    have hsplit : (s • x + t • y) ij - b ij = s * (x ij - b ij) + t * (y ij - b ij) := by
      change s * x ij + t * y ij - b ij = s * (x ij - b ij) + t * (y ij - b ij)
      linear_combination b ij * hst
    rw [hsplit]
    calc |s * (x ij - b ij) + t * (y ij - b ij)|
        ≤ |s * (x ij - b ij)| + |t * (y ij - b ij)| := abs_add_le _ _
      _ = s * |x ij - b ij| + t * |y ij - b ij| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]

/-- For $\lambda > 0$, `deblurG2 M N lam` belongs to $\Gamma_0$. -/
theorem inGamma0_deblurG2 (M N : ℕ) {lam : ℝ} (hlam : 0 < lam) : InGamma0 (deblurG2 M N lam) :=
  inGamma0_of_continuous_convexOn (continuous_const.mul (continuous_coupledNorm M N))
    ((convexOn_coupledNorm M N).smul hlam.le)

/-- For $\lambda > 0$, `deblurH M N lam` is convex on `ImageSpace M N`. -/
theorem convexOn_deblurH (M N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ Set.univ (deblurH M N lam) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [deblurH_apply, smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  nlinarith

/-- Gradient of `deblurH M N lam`: $\nabla (\lambda \|\cdot\|^2)(x) = (2\lambda) x$. -/
theorem hasGradientAt_deblurH (M N : ℕ) (lam : ℝ) (x : ImageSpace M N) :
    HasGradientAt (deblurH M N lam) ((2 * lam) • x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  by_cases hlam : lam = 0
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    simp only [deblurH_apply, hlam, zero_mul, sub_zero, MulZeroClass.mul_zero, zero_smul,
      inner_zero_left, norm_zero]
    positivity
  · have hpos : 0 < |lam| := abs_pos.mpr hlam
    filter_upwards [Metric.ball_mem_nhds x (div_pos hc hpos)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [deblurH_apply, deblurH_apply, real_inner_smul_left, Real.norm_eq_abs]
    have hexpand : lam * ‖y‖ ^ 2 - lam * ‖x‖ ^ 2 - 2 * lam * ⟪x, y - x⟫_ℝ =
        lam * ‖y - x‖ ^ 2 := by
      have hny : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        have : y = x + (y - x) := by abel
        conv_lhs => rw [this, norm_add_sq_real]
      rw [hny]; ring
    rw [hexpand, abs_mul, abs_of_nonneg (sq_nonneg ‖y - x‖), sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((lt_div_iff₀' hpos).mp hy).le) (norm_nonneg _)

/-- Monotonicity of the gradient $\nabla h(x) = (2\lambda) x$ for $\lambda > 0$. -/
theorem isMonotoneOperator_grad_deblurH (M N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    IsMonotoneOperator (fun x : ImageSpace M N ↦ (2 * lam) • x) := fun x y ↦ by
  rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity

/-- $(2\lambda)$-Lipschitz bound for $\nabla h(x) = (2\lambda) x$ when $\lambda > 0$. -/
theorem norm_grad_deblurH_sub_le (M N : ℕ) {lam : ℝ} (hlam : 0 < lam) (x y : ImageSpace M N) :
    ‖(2 * lam) • x - (2 * lam) • y‖ ≤ (2 * lam) * ‖x - y‖ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Conjugate of $g_1(y) = \|y - b\|_1$:
$g_1^*(p) = \iota_{[-1, 1]^{M \times N}}(p) + \langle p, b \rangle$. -/
theorem fenchelConjugate_deblurG1 (M N : ℕ) (b p : ImageSpace M N) :
    TauCeti.fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b) p =
      charIndicator (symmUnitBox M N) p + (⟪p, b⟫_ℝ : EReal) := by
  by_cases hp : p ∈ symmUnitBox M N
  · rw [charIndicator_of_mem hp, zero_add]
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le _ fun y ↦ ?_
      rw [innerₗ_apply_apply, deblurG1_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hdiff : ⟪y, p⟫_ℝ - ⟪p, b⟫_ℝ = ∑ ij : Fin M × Fin N, p ij * (y ij - b ij) := by
        rw [real_inner_comm p y, ← inner_sub_right, imageSpace_inner_eq]; rfl
      have hle : ∑ ij : Fin M × Fin N, p ij * (y ij - b ij) ≤
          ∑ ij : Fin M × Fin N, |y ij - b ij| := by
        refine Finset.sum_le_sum fun ij _ ↦ ?_
        calc p ij * (y ij - b ij) ≤ |p ij * (y ij - b ij)| := le_abs_self _
          _ = |p ij| * |y ij - b ij| := abs_mul _ _
          _ ≤ 1 * |y ij - b ij| := mul_le_mul_of_nonneg_right (abs_le.mpr (hp ij)) (abs_nonneg _)
          _ = |y ij - b ij| := one_mul _
      linarith
    · have hb := TauCeti.sub_le_fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b) b p
      simpa [innerₗ_apply_apply, deblurG1_apply, real_inner_comm] using hb
  · rw [charIndicator_of_notMem hp, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    simp only [mem_symmUnitBox_iff, Set.mem_Icc, not_forall] at hp
    obtain ⟨ij₀, hij₀⟩ := hp
    have habs_gt : 1 < |p ij₀| := by
      rcases not_and_or.mp hij₀ with hlt | hgt
      · have : p ij₀ < -1 := lt_of_not_ge hlt; rw [abs_of_neg (by linarith)]; linarith
      · have : 1 < p ij₀ := lt_of_not_ge hgt; rw [abs_of_pos (by linarith)]; linarith
    refine ereal_eq_top_of_forall_coe_lt fun r ↦ ?_
    let sgn : ℝ := if 0 ≤ p ij₀ then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_mul : p ij₀ * sgn = |p ij₀| := by
      dsimp only [sgn]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    let t : ℝ := max 1 ((r - ⟪p, b⟫_ℝ + 1) / (|p ij₀| - 1))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let y : ImageSpace M N := b + WithLp.toLp 2 (fun ij ↦ if ij = ij₀ then t * sgn else 0)
    have hstep := TauCeti.sub_le_fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b) y p
    rw [innerₗ_apply_apply, deblurG1_apply, ← EReal.coe_sub] at hstep
    have hinner : ⟪y, p⟫_ℝ = ⟪p, b⟫_ℝ + t * |p ij₀| := by
      rw [real_inner_comm p y, inner_add_right, imageSpace_inner_eq p
        (WithLp.toLp 2 fun ij ↦ if ij = ij₀ then t * sgn else 0), Finset.sum_eq_single ij₀]
      · simp only [↓reduceIte]; linear_combination t * hsgn_mul
      · intro ij _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ ij₀) h
    have hl1 : ∑ ij : Fin M × Fin N, |y ij - b ij| = t := by
      rw [Finset.sum_eq_single ij₀]
      · simp only [y, PiLp.add_apply, ↓reduceIte, add_sub_cancel_left,
          abs_mul, abs_of_pos ht_pos, hsgn_abs, mul_one]
      · intro ij _ hij; simp [y, hij]
      · intro h; exact absurd (Finset.mem_univ ij₀) h
    rw [hinner, hl1] at hstep
    have hlt : r < ⟪p, b⟫_ℝ + t * |p ij₀| - t := by
      have h2 : r - ⟪p, b⟫_ℝ + 1 ≤ t * (|p ij₀| - 1) :=
        (div_le_iff₀ (sub_pos.mpr habs_gt)).mp (le_max_right _ _)
      linarith
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) hstep

/-- Conjugate of $g_2(y, z) = \lambda \|(y, z)\|_\times$ for $\lambda > 0$:
$g_2^*(p, q) = \iota_S(p, q)$ where $S = \{\|(p, q)\|_{\times *} \le \lambda\}$. -/
theorem fenchelConjugate_deblurG2 (M N : ℕ) {lam : ℝ} (hlam : 0 < lam) (pq : GradFieldSpace M N) :
    TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam) pq =
      charIndicator (coupledDualBall M N lam) pq := by
  have hscale : TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam) pq =
      (lam : EReal) * TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N))
        (fun yz ↦ (coupledNorm M N yz : EReal)) (lam⁻¹ • pq) := by
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le _ fun yz ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left
        (TauCeti.sub_le_fenchelConjugate (innerₗ (GradFieldSpace M N))
          (fun uv ↦ (coupledNorm M N uv : EReal)) yz (lam⁻¹ • pq)) (EReal.coe_nonneg.mpr hlam.le)
      have heq : (lam : EReal) *
          (((innerₗ (GradFieldSpace M N) yz (lam⁻¹ • pq) : ℝ) : EReal) -
            (coupledNorm M N yz : EReal)) =
          ((innerₗ (GradFieldSpace M N) yz pq : ℝ) : EReal) - deblurG2 M N lam yz := by
        rw [deblurG2_apply, innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right,
          ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
        field_simp [hlam.ne']
      rwa [heq] at hmul
    · rw [TauCeti.fenchelConjugate_apply]
      have hsup : (⨆ yz : GradFieldSpace M N,
          ((innerₗ (GradFieldSpace M N) yz (lam⁻¹ • pq) : ℝ) : EReal) -
            (coupledNorm M N yz : EReal)) ≤
          ((lam⁻¹ : ℝ) : EReal) *
            TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam) pq := by
        refine iSup_le fun yz ↦ ?_
        have hmul := mul_le_mul_of_nonneg_left
          (TauCeti.sub_le_fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam) yz pq)
          (EReal.coe_nonneg.mpr (inv_nonneg.mpr hlam.le))
        have heq : ((lam⁻¹ : ℝ) : EReal) *
            (((innerₗ (GradFieldSpace M N) yz pq : ℝ) : EReal) - deblurG2 M N lam yz) =
            ((innerₗ (GradFieldSpace M N) yz (lam⁻¹ • pq) : ℝ) : EReal) -
              (coupledNorm M N yz : EReal) := by
          rw [deblurG2_apply, innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right,
            ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
          field_simp [hlam.ne']
        rwa [heq] at hmul
      have hmul := mul_le_mul_of_nonneg_left hsup (EReal.coe_nonneg.mpr hlam.le)
      rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hlam.ne', EReal.coe_one, one_mul] at hmul
  rw [hscale, fenchelConjugate_coupledNorm_eq_charIndicator]
  have hmem_iff : coupledDualNorm M N (lam⁻¹ • pq) ≤ 1 ↔ pq ∈ coupledDualBall M N lam := by
    rw [mem_coupledDualBall_iff, coupledDualNorm_le_iff zero_le_one,
      coupledDualNorm_le_iff hlam.le]
    refine forall_congr' fun ij ↦ ?_
    have hsq : (lam⁻¹ • pq).ofLp.1 ij ^ 2 + (lam⁻¹ • pq).ofLp.2 ij ^ 2 =
        (lam⁻¹) ^ 2 * (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2) := by
      change (lam⁻¹ * pq.ofLp.1 ij) ^ 2 + (lam⁻¹ * pq.ofLp.2 ij) ^ 2 = _; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hlam.le),
      inv_mul_le_iff₀ hlam, mul_one]
  by_cases hpq : pq ∈ coupledDualBall M N lam
  · rw [charIndicator_of_mem hpq, charIndicator_of_mem (hmem_iff.mpr hpq), mul_zero]
  · rw [charIndicator_of_notMem hpq, charIndicator_of_notMem (mt hmem_iff.mp hpq),
      EReal.coe_mul_top_of_pos hlam]

/-- Euclidean projection onto the pixel box $[0, 1]^{M \times N}$:
$(P_{[0,1]^{M \times N}}(x))_{i,j} = \max(0, \min(x_{i,j}, 1))$. -/
noncomputable def unitBoxProj (M N : ℕ) (x : ImageSpace M N) : ImageSpace M N :=
  WithLp.toLp 2 fun ij : Fin M × Fin N ↦ max (0 : ℝ) (min (x ij) 1)

/-- Coordinatewise evaluation of `unitBoxProj`. -/
@[simp, grind =] theorem unitBoxProj_apply (M N : ℕ) (x : ImageSpace M N) (ij : Fin M × Fin N) :
    unitBoxProj M N x ij = max (0 : ℝ) (min (x ij) 1) := by rfl

/-- Euclidean projection onto the symmetric dual box $[-1, 1]^{M \times N}$:
$(P_{[-1,1]^{M \times N}}(p))_{i,j} = \max(-1, \min(p_{i,j}, 1))$. -/
noncomputable def symmUnitBoxProj (M N : ℕ) (p : ImageSpace M N) : ImageSpace M N :=
  WithLp.toLp 2 fun ij : Fin M × Fin N ↦ max (-1 : ℝ) (min (p ij) 1)

/-- Coordinatewise evaluation of `symmUnitBoxProj`. -/
@[simp, grind =] theorem symmUnitBoxProj_apply (M N : ℕ) (p : ImageSpace M N)
    (ij : Fin M × Fin N) :
    symmUnitBoxProj M N p ij = max (-1 : ℝ) (min (p ij) 1) := by rfl

/-- Euclidean projection onto the dual coupled-norm ball $S = \{\|\cdot\|_{\times *} \le \lambda\}$:
$(p_{i,j}, q_{i,j}) \mapsto \frac{\lambda}{\max(\lambda, \sqrt{p_{i,j}^2 + q_{i,j}^2})}
(p_{i,j}, q_{i,j})$. -/
noncomputable def coupledDualBallProj (M N : ℕ) (lam : ℝ) (pq : GradFieldSpace M N) :
    GradFieldSpace M N :=
  WithLp.toLp 2
    (WithLp.toLp 2 fun ij : Fin M × Fin N ↦
      (lam / max lam (Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2))) * pq.ofLp.1 ij,
     WithLp.toLp 2 fun ij : Fin M × Fin N ↦
      (lam / max lam (Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2))) * pq.ofLp.2 ij)

/-- First component of `coupledDualBallProj`. -/
@[simp, grind =] theorem coupledDualBallProj_fst (M N : ℕ) (lam : ℝ) (pq : GradFieldSpace M N)
    (ij : Fin M × Fin N) :
    (coupledDualBallProj M N lam pq).fst ij =
      (lam / max lam (Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2))) * pq.ofLp.1 ij := by rfl

/-- Second component of `coupledDualBallProj`. -/
@[simp, grind =] theorem coupledDualBallProj_snd (M N : ℕ) (lam : ℝ) (pq : GradFieldSpace M N)
    (ij : Fin M × Fin N) :
    (coupledDualBallProj M N lam pq).snd ij =
      (lam / max lam (Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2))) * pq.ofLp.2 ij := by rfl

private lemma scalar_clamp_variational {a b t s : ℝ} (hab : a ≤ b) (hs : s ∈ Set.Icc a b) :
    (s - max a (min t b)) * (t - max a (min t b)) ≤ 0 := by
  by_cases h1 : t < a
  · rw [min_eq_left (h1.le.trans hab), max_eq_left h1.le]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.1) (sub_nonpos.mpr h1.le)
  · by_cases h2 : b < t
    · rw [min_eq_right h2.le, max_eq_right hab]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (sub_nonneg.mpr h2.le)
    · rw [min_eq_left (not_lt.mp h2), max_eq_right (not_lt.mp h1), sub_self, mul_zero]

/-- Closed-form Euclidean proximity operator of $f = \iota_{[0, 1]^{M \times N}}$:
$\mathrm{prox}_{\gamma f}(x) = P_{[0, 1]^{M \times N}}(x)$. -/
theorem proximalOp_deblurF (M N : ℕ) {γ : ℝ≥0} (hγ : 0 < γ) (x : ImageSpace M N) :
    proximalOp (deblurF M N) γ x = unitBoxProj M N x := by
  symm; have hf := inGamma0_deblurF M N
  rw [eq_proximalOp_iff_mem_subdifferential hf.isProperPotential hf.convex_epigraph
    hf.lowerSemicontinuous hγ, deblurF_def, mem_subdifferential_charIndicator_iff]
  refine ⟨fun ij ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, fun z hz ↦ ?_⟩
  rw [innerₗ_apply_apply, real_inner_smul_right, imageSpace_inner_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg γ))
    (Finset.sum_nonpos fun ij _ ↦ scalar_clamp_variational zero_le_one (hz ij))

/-- Closed-form Euclidean proximity operator of $g_1^*$:
$\mathrm{prox}_{\gamma g_1^*}(p) = P_{[-1, 1]^{M \times N}}(p - \gamma b)$. -/
theorem proximalOp_fenchelConjugate_deblurG1 (M N : ℕ) (b : ImageSpace M N) {γ : ℝ≥0}
    (hγ : 0 < γ) (p : ImageSpace M N) :
    proximalOp (TauCeti.fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b)) γ p =
      symmUnitBoxProj M N (p - (γ : ℝ) • b) := by
  symm
  have hg1star := (inGamma0_deblurG1 M N b).fenchelConjugate
  rw [eq_proximalOp_iff_mem_subdifferential hg1star.isProperPotential hg1star.convex_epigraph
    hg1star.lowerSemicontinuous hγ, TauCeti.mem_subdifferential_iff]
  set y : ImageSpace M N := symmUnitBoxProj M N (p - (γ : ℝ) • b)
  have hy_mem : y ∈ symmUnitBox M N := fun ij ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hval := fenchelConjugate_deblurG1 M N b
  rw [hval y, charIndicator_of_mem hy_mem, zero_add]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  rw [hval z]
  by_cases hz : z ∈ symmUnitBox M N
  · rw [charIndicator_of_mem hz, zero_add, innerₗ_apply_apply, real_inner_smul_right,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
    have hrew : (γ : ℝ)⁻¹ * ⟪z - y, p - y⟫_ℝ + ⟪y, b⟫_ℝ - ⟪z, b⟫_ℝ =
        (γ : ℝ)⁻¹ * ⟪z - y, (p - (γ : ℝ) • b) - y⟫_ℝ := by
      have hb : ⟪z - y, (γ : ℝ) • b⟫_ℝ = (γ : ℝ) * (⟪z, b⟫_ℝ - ⟪y, b⟫_ℝ) := by
        rw [real_inner_smul_right, inner_sub_left]
      have hsub : ⟪z - y, (p - (γ : ℝ) • b) - y⟫_ℝ =
          ⟪z - y, p - y⟫_ℝ - ⟪z - y, (γ : ℝ) • b⟫_ℝ := by
        rw [show (p - (γ : ℝ) • b) - y = (p - y) - (γ : ℝ) • b by abel, inner_sub_right]
      rw [hsub, hb]; field_simp [hγ_pos.ne']; ring
    have hnonpos : ⟪z - y, (p - (γ : ℝ) • b) - y⟫_ℝ ≤ 0 := by
      rw [imageSpace_inner_eq]
      exact Finset.sum_nonpos fun ij _ ↦ scalar_clamp_variational (by norm_num) (hz ij)
    have hprod := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hγ_pos.le) hnonpos
    linarith
  · rw [charIndicator_of_notMem hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

private lemma coupledDualBallProj_mem {M N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (pq : GradFieldSpace M N) :
    coupledDualBallProj M N lam pq ∈ coupledDualBall M N lam := by
  rw [mem_coupledDualBall_iff, coupledDualNorm_le_iff hlam.le]; intro ij
  set r : ℝ := Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2)
  set m : ℝ := max lam r
  have hm_pos : 0 < m := lt_of_lt_of_le hlam (le_max_left _ _)
  have hsq : (coupledDualBallProj M N lam pq).ofLp.1 ij ^ 2 +
      (coupledDualBallProj M N lam pq).ofLp.2 ij ^ 2 = (lam / m) ^ 2 * r ^ 2 := by
    rw [WithLp.ofLp_fst, WithLp.ofLp_snd, coupledDualBallProj_fst, coupledDualBallProj_snd,
      Real.sq_sqrt (by positivity)]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hlam.le hm_pos.le),
    Real.sqrt_sq (Real.sqrt_nonneg _)]
  calc (lam / m) * r = lam * (r / m) := by ring
    _ ≤ lam * 1 := mul_le_mul_of_nonneg_left ((div_le_one hm_pos).mpr (le_max_right _ _)) hlam.le
    _ = lam := mul_one _

/-- Closed-form Euclidean proximity operator of $g_2^*$:
$\mathrm{prox}_{\gamma g_2^*}(p, q) = P_S(p, q)$. -/
theorem proximalOp_fenchelConjugate_deblurG2 (M N : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ≥0} (hγ : 0 < γ) (pq : GradFieldSpace M N) :
    proximalOp (TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam)) γ pq =
      coupledDualBallProj M N lam pq := by
  symm
  have hg2star := (inGamma0_deblurG2 M N hlam).fenchelConjugate
  have hconj : TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam) =
      charIndicator (coupledDualBall M N lam) := funext (fenchelConjugate_deblurG2 M N hlam)
  rw [eq_proximalOp_iff_mem_subdifferential hg2star.isProperPotential hg2star.convex_epigraph
    hg2star.lowerSemicontinuous hγ, hconj, mem_subdifferential_charIndicator_iff]
  refine ⟨coupledDualBallProj_mem hlam pq, fun uv huv ↦ ?_⟩
  rw [innerₗ_apply_apply, real_inner_smul_right, gradFieldSpace_inner_eq]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg γ))
    (Finset.sum_nonpos fun ij _ ↦ ?_)
  set r : ℝ := Real.sqrt (pq.ofLp.1 ij ^ 2 + pq.ofLp.2 ij ^ 2)
  set a1 : ℝ := pq.ofLp.1 ij; set a2 : ℝ := pq.ofLp.2 ij
  set u1 : ℝ := uv.ofLp.1 ij; set u2 : ℝ := uv.ofLp.2 ij
  have huv_ij : Real.sqrt (u1 ^ 2 + u2 ^ 2) ≤ lam := (coupledDualNorm_le_iff hlam.le).mp huv ij
  by_cases hr : r ≤ lam
  · have hc : lam / max lam r = 1 := by rw [max_eq_left hr, div_self hlam.ne']
    change (u1 - (lam / max lam r) * a1) * (a1 - (lam / max lam r) * a1) +
      (u2 - (lam / max lam r) * a2) * (a2 - (lam / max lam r) * a2) ≤ 0
    rw [hc]; ring_nf; exact le_rfl
  · have hr_gt : lam < r := lt_of_not_ge hr
    have hr_pos : 0 < r := hlam.trans hr_gt
    change (u1 - (lam / max lam r) * a1) * (a1 - (lam / max lam r) * a1) +
      (u2 - (lam / max lam r) * a2) * (a2 - (lam / max lam r) * a2) ≤ 0
    rw [max_eq_right hr_gt.le]
    have hcs : u1 * a1 + u2 * a2 ≤ lam * r := by
      have h1 : u1 * a1 + u2 * a2 ≤ Real.sqrt (u1 ^ 2 + u2 ^ 2) * r := by
        rw [← Real.sqrt_mul (by positivity)]
        refine le_trans (le_abs_self _) ?_
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u1 * a2 - u2 * a1)])
      exact h1.trans (mul_le_mul_of_nonneg_right huv_ij (Real.sqrt_nonneg _))
    have hfac : 0 ≤ 1 - lam / r := sub_nonneg.mpr ((div_le_one hr_pos).mpr hr_gt.le)
    have hsq : a1 ^ 2 + a2 ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hident : (u1 - lam / r * a1) * (a1 - lam / r * a1) +
        (u2 - lam / r * a2) * (a2 - lam / r * a2) =
        (1 - lam / r) * (u1 * a1 + u2 * a2 - lam / r * (a1 ^ 2 + a2 ^ 2)) := by ring
    rw [hident, hsq, show lam / r * r ^ 2 = lam * r by field_simp [hr_pos.ne']]
    exact mul_nonpos_of_nonneg_of_nonpos hfac (sub_nonpos.mpr hcs)

/-- Variable-metric proximity resolvent identity for `deblurF`:
$\mathrm{prox}_{\gamma f}^{U^{-1}}(x) = J_{\gamma U \partial f}(x)$. -/
theorem metricProx_deblurF_eq_resolvent (M N : ℕ) (U : PosSelfAdjointOp (ImageSpace M N))
    {γ : ℝ} (hγ : 0 < γ) (x : ImageSpace M N) :
    metricProx (posConeInv U.op) (fun z ↦ (γ : EReal) * deblurF M N z) x =
      resolvent (fun z ↦ (γ • U.op) '' TauCeti.subdifferential (innerₗ (ImageSpace M N))
        (deblurF M N) z) 1 x :=
  metricProx_posConeInv_coe_mul_eq_resolvent_subdifferential U (inGamma0_deblurF M N) hγ x

/-- Variable-metric proximity resolvent identity for $g_1^*$:
$\mathrm{prox}_{\gamma g_1^*}^{U^{-1}}(p) = J_{\gamma U \partial g_1^*}(p)$. -/
theorem metricProx_fenchelConjugate_deblurG1_eq_resolvent (M N : ℕ) (b : ImageSpace M N)
    (U : PosSelfAdjointOp (ImageSpace M N)) {γ : ℝ} (hγ : 0 < γ) (p : ImageSpace M N) :
    metricProx (posConeInv U.op)
        (fun z ↦ (γ : EReal) *
          TauCeti.fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b) z) p =
      resolvent (fun z ↦ (γ • U.op) '' TauCeti.subdifferential (innerₗ (ImageSpace M N))
        (TauCeti.fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b)) z) 1 p :=
  metricProx_posConeInv_coe_mul_eq_resolvent_subdifferential U
    (inGamma0_deblurG1 M N b).fenchelConjugate hγ p

/-- Variable-metric proximity resolvent identity for $g_2^*$:
$\mathrm{prox}_{\gamma g_2^*}^{U^{-1}}(p, q) = J_{\gamma U \partial g_2^*}(p, q)$. -/
theorem metricProx_fenchelConjugate_deblurG2_eq_resolvent (M N : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (U : PosSelfAdjointOp (GradFieldSpace M N)) {γ : ℝ} (hγ : 0 < γ) (pq : GradFieldSpace M N) :
    metricProx (posConeInv U.op)
        (fun z ↦ (γ : EReal) *
          TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam) z) pq =
      resolvent (fun z ↦ (γ • U.op) '' TauCeti.subdifferential (innerₗ (GradFieldSpace M N))
        (TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam)) z) 1 pq :=
  metricProx_posConeInv_coe_mul_eq_resolvent_subdifferential U
    (inGamma0_deblurG2 M N hlam).fenchelConjugate hγ pq

end DeblurringFunctionalsAndProx

/-! ### Repaired Scalar-Metric Proximity Formulas and Discrepancy Counterexample -/

section ScalarMetricProxAndDiscrepancy

/-- Repaired scalar-metric proximity formula for $f = \iota_{[0, 1]^{M \times N}}$:
for $\tau, \gamma > 0$,
$\mathrm{prox}_{\gamma f}^{(\tau \mathrm{Id})^{-1}}(x) = \mathrm{prox}_{\tau \gamma f}(x) =
P_{[0, 1]^{M \times N}}(x)$. -/
theorem metricProx_scalar_deblurF (M N : ℕ) {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (x : ImageSpace M N) :
    metricProx (posConeInv (τ • ContinuousLinearMap.id ℝ (ImageSpace M N)))
        (fun z ↦ (γ : EReal) * deblurF M N z) x =
      proximalOp (deblurF M N) ⟨τ * γ, (mul_pos hτ hγ).le⟩ x ∧
    proximalOp (deblurF M N) ⟨τ * γ, (mul_pos hτ hγ).le⟩ x = unitBoxProj M N x :=
  ⟨metricProx_posConeInv_smul_id_eq_proximalOp (inGamma0_deblurF M N) hτ hγ x,
    proximalOp_deblurF M N (γ := ⟨τ * γ, (mul_pos hτ hγ).le⟩) (mul_pos hτ hγ) x⟩

/-- Repaired scalar-metric proximity formula for $g_1^*$: for $\sigma_1, \gamma > 0$,
$\mathrm{prox}_{\gamma g_1^*}^{(\sigma_1 \mathrm{Id})^{-1}}(p) =
\mathrm{prox}_{\sigma_1 \gamma g_1^*}(p) = P_{[-1, 1]^{M \times N}}(p - \sigma_1 \gamma b)$. -/
theorem metricProx_scalar_fenchelConjugate_deblurG1 (M N : ℕ) (b : ImageSpace M N)
    {σ₁ γ : ℝ} (hσ₁ : 0 < σ₁) (hγ : 0 < γ) (p : ImageSpace M N) :
    metricProx (posConeInv (σ₁ • ContinuousLinearMap.id ℝ (ImageSpace M N)))
        (fun z ↦ (γ : EReal) *
          TauCeti.fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b) z) p =
      proximalOp (TauCeti.fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b))
        ⟨σ₁ * γ, (mul_pos hσ₁ hγ).le⟩ p ∧
    proximalOp (TauCeti.fenchelConjugate (innerₗ (ImageSpace M N)) (deblurG1 M N b))
        ⟨σ₁ * γ, (mul_pos hσ₁ hγ).le⟩ p =
      symmUnitBoxProj M N (p - (σ₁ * γ) • b) :=
  ⟨metricProx_posConeInv_smul_id_eq_proximalOp (inGamma0_deblurG1 M N b).fenchelConjugate hσ₁ hγ p,
    proximalOp_fenchelConjugate_deblurG1 M N b (γ := ⟨σ₁ * γ, (mul_pos hσ₁ hγ).le⟩)
      (mul_pos hσ₁ hγ) p⟩

/-- Repaired scalar-metric proximity formula for $g_2^*$: for $\lambda, \sigma_2, \gamma > 0$,
$\mathrm{prox}_{\gamma g_2^*}^{(\sigma_2 \mathrm{Id})^{-1}}(p, q) =
\mathrm{prox}_{\sigma_2 \gamma g_2^*}(p, q) = P_S(p, q)$. -/
theorem metricProx_scalar_fenchelConjugate_deblurG2 (M N : ℕ) {lam σ₂ γ : ℝ}
    (hlam : 0 < lam) (hσ₂ : 0 < σ₂) (hγ : 0 < γ) (pq : GradFieldSpace M N) :
    metricProx (posConeInv (σ₂ • ContinuousLinearMap.id ℝ (GradFieldSpace M N)))
        (fun z ↦ (γ : EReal) *
          TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam) z) pq =
      proximalOp (TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam))
        ⟨σ₂ * γ, (mul_pos hσ₂ hγ).le⟩ pq ∧
    proximalOp (TauCeti.fenchelConjugate (innerₗ (GradFieldSpace M N)) (deblurG2 M N lam))
        ⟨σ₂ * γ, (mul_pos hσ₂ hγ).le⟩ pq =
      coupledDualBallProj M N lam pq :=
  ⟨metricProx_posConeInv_smul_id_eq_proximalOp (inGamma0_deblurG2 M N hlam).fenchelConjugate
      hσ₂ hγ pq,
    proximalOp_fenchelConjugate_deblurG2 M N hlam (γ := ⟨σ₂ * γ, (mul_pos hσ₂ hγ).le⟩)
      (mul_pos hσ₂ hγ) pq⟩

/-- Counterexample on $2 \times 2$ images ($\lambda = \gamma = 1$, $\tau = \sigma_2 = 2$) showing
that the rescaled display formulas $\tau \mathrm{prox}_{\tau \gamma f}(\tau^{-1} x)$ and
$\sigma_2 \mathrm{prox}_{\sigma_2 \gamma g_2^*}(\sigma_2^{-1} (p, q))$ differ from the true
variable-metric proximity operators $\mathrm{prox}_{\gamma f}^{(\tau \mathrm{Id})^{-1}}(x)$ and
$\mathrm{prox}_{\gamma g_2^*}^{(\sigma_2 \mathrm{Id})^{-1}}(p, q)$ (producing infeasible outputs
outside $[0, 1]^{2 \times 2}$ and $S$, respectively). -/
theorem scalar_metric_prox_display_counterexample :
    let τ : ℝ := 2
    let σ₂ : ℝ := 2
    let γ : ℝ := 1
    let lam : ℝ := 1
    let x : ImageSpace 2 2 := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    let pq : GradFieldSpace 2 2 :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ (2 : ℝ)), (0 : ImageSpace 2 2))
    metricProx (posConeInv (τ • ContinuousLinearMap.id ℝ (ImageSpace 2 2)))
        (fun z ↦ (γ : EReal) * deblurF 2 2 z) x ≠
      τ • proximalOp (deblurF 2 2) ⟨τ * γ, by positivity⟩ (τ⁻¹ • x) ∧
    metricProx (posConeInv (σ₂ • ContinuousLinearMap.id ℝ (GradFieldSpace 2 2)))
        (fun uv ↦ (γ : EReal) *
          TauCeti.fenchelConjugate (innerₗ (GradFieldSpace 2 2)) (deblurG2 2 2 lam) uv) pq ≠
      σ₂ • proximalOp
        (TauCeti.fenchelConjugate (innerₗ (GradFieldSpace 2 2)) (deblurG2 2 2 lam))
        ⟨σ₂ * γ, by positivity⟩ (σ₂⁻¹ • pq) := by
  intro τ σ₂ γ lam x pq
  constructor
  · have hpair := metricProx_scalar_deblurF 2 2 (by norm_num : (0 : ℝ) < τ) zero_lt_one x
    have hR := proximalOp_deblurF 2 2 (γ := ⟨τ * γ, by positivity⟩)
      (NNReal.coe_pos.mp (show (0 : ℝ) < τ * γ by norm_num [τ, γ])) (τ⁻¹ • x)
    rw [hpair.1.trans hpair.2, hR]; intro heq
    have h0 := congrArg (fun v : ImageSpace 2 2 ↦ v (0, 0)) heq
    have hvalL : unitBoxProj 2 2 x (0, 0) = 1 := by simp [unitBoxProj_apply, x]
    have hvalR : (τ • unitBoxProj 2 2 (τ⁻¹ • x)) (0, 0) = 2 := by
      change τ * max (0 : ℝ) (min (τ⁻¹ * x (0, 0)) 1) = 2; simp [τ, x]
    linarith
  · have hpair := metricProx_scalar_fenchelConjugate_deblurG2 2 2 zero_lt_one
      (by norm_num : (0 : ℝ) < σ₂) zero_lt_one pq
    have hR := proximalOp_fenchelConjugate_deblurG2 2 2 zero_lt_one
      (γ := ⟨σ₂ * γ, by positivity⟩)
      (NNReal.coe_pos.mp (show (0 : ℝ) < σ₂ * γ by norm_num [σ₂, γ])) (σ₂⁻¹ • pq)
    rw [hpair.1.trans hpair.2, hR]; intro heq
    have h0 := congrArg (fun v : GradFieldSpace 2 2 ↦ v.ofLp.1 (0, 0)) heq
    have hvalL : (coupledDualBallProj 2 2 lam pq).ofLp.1 (0, 0) = 1 := by
      rw [WithLp.ofLp_fst, coupledDualBallProj_fst]
      have hp1 : pq.ofLp.1 (0, 0) = 2 := rfl
      have hp2 : pq.ofLp.2 (0, 0) = 0 := rfl
      have hsq : Real.sqrt (2 ^ 2 + 0 ^ 2) = 2 := by
        rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq (by norm_num)]
      rw [hp1, hp2, hsq]; norm_num [lam]
    have hvalR : (σ₂ • coupledDualBallProj 2 2 lam (σ₂⁻¹ • pq)).ofLp.1 (0, 0) = 2 := by
      change σ₂ * (coupledDualBallProj 2 2 lam (σ₂⁻¹ • pq)).ofLp.1 (0, 0) = 2
      rw [WithLp.ofLp_fst, coupledDualBallProj_fst]
      have hp1 : (σ₂⁻¹ • pq).ofLp.1 (0, 0) = 1 := by
        change σ₂⁻¹ * pq.ofLp.1 (0, 0) = 1; norm_num [σ₂, pq]
      have hp2 : (σ₂⁻¹ • pq).ofLp.2 (0, 0) = 0 := by
        change σ₂⁻¹ * pq.ofLp.2 (0, 0) = 0; norm_num [σ₂, pq]
      rw [hp1, hp2]; norm_num [lam, σ₂]
    linarith

/-- Counterexample on $2 \times 2$ images ($\sigma_1 = 2$, $\gamma = 1$, $b = 0$) showing that
the rescaled display formula $\sigma_1 \mathrm{prox}_{\sigma_1 \gamma g_1^*}(\sigma_1^{-1} p)$
differs from the true variable-metric proximity operator
$\mathrm{prox}_{\gamma g_1^*}^{(\sigma_1 \mathrm{Id})^{-1}}(p)$ (producing an infeasible output
outside $[-1, 1]^{2 \times 2}$). -/
theorem scalar_metric_prox_deblurG1_display_counterexample :
    let σ₁ : ℝ := 2
    let γ : ℝ := 1
    let b : ImageSpace 2 2 := 0
    let p : ImageSpace 2 2 := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    metricProx (posConeInv (σ₁ • ContinuousLinearMap.id ℝ (ImageSpace 2 2)))
        (fun z ↦ (γ : EReal) *
          TauCeti.fenchelConjugate (innerₗ (ImageSpace 2 2)) (deblurG1 2 2 b) z) p ≠
      σ₁ • proximalOp
        (TauCeti.fenchelConjugate (innerₗ (ImageSpace 2 2)) (deblurG1 2 2 b))
        ⟨σ₁ * γ, by positivity⟩ (σ₁⁻¹ • p) := by
  intro σ₁ γ b p
  have hpair := metricProx_scalar_fenchelConjugate_deblurG1 2 2 b
    (by norm_num : (0 : ℝ) < σ₁) (by norm_num : (0 : ℝ) < γ) p
  have hR := proximalOp_fenchelConjugate_deblurG1 2 2 b (γ := ⟨σ₁ * γ, by positivity⟩)
    (NNReal.coe_pos.mp (show (0 : ℝ) < σ₁ * γ by norm_num [σ₁, γ])) (σ₁⁻¹ • p)
  rw [hpair.1.trans hpair.2, hR]; intro heq
  have h0 := congrArg (fun v : ImageSpace 2 2 ↦ v (0, 0)) heq
  simp [PiLp.smul_apply, symmUnitBoxProj_apply, σ₁, p, b] at h0

end ScalarMetricProxAndDiscrepancy

end Papers.arxiv_2207_11107
