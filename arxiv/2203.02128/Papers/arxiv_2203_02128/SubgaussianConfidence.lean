module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02128.RKHSConfidence
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import PaperLib.Probability.Martingale.Concentration

import PaperLib.Probability.Concentration.GaussianLinearForm
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Moments.Azuma

/-!
# Anytime-Valid Self-Normalized Sub-Gaussian GP-RKHS Confidence Bounds

Canonical RKHS norm equivalence and anytime-valid self-normalized GP-RKHS martingale confidence
bounds (repaired Lemma 10 of `arXiv:2203.02128v1` / Chowdhury–Gopalan 2017 Theorem 2) under
standard Lean axioms:
1. **Canonical RKHS norm bridges**: `isRKHSBounded_of_rkhs`, `rkhsNorm_le_norm_of_rkhs`,
   `rkhsNorm_eq_norm_of_rkhs` (including `hk.KolmogorovSpace`).
2. **Self-normalized GP-RKHS decomposition**: `kernelNoiseQuad`, `kernelNoiseQuad_nonneg`,
   `sq_dotProduct_gpWeight_noise_le`, `abs_gpPosteriorMean_sub_le_kernelNoiseQuad`.
3. **Schur-complement recursion**: `dotProduct_gpNoiseMatrix_inv_prefixDataset_succ`,
   `kernelNoiseQuad_succ`.
4. **1D Gaussian Fubini MGF, supermartingale, and Ville bounds**: `repairedBetaParam`,
   `integral_exp_quad_le_of_hasSubgaussianMGF`, `gpSelfNormProcess`, anytime bounds
   (`anytime_gp_confidence_bound_condSubgaussian`, `_bounded_noise`, `_gaussian`),
   `repairedBetaParam_passes_rademacher_witness`, `exists_nontrivial_anytime_gp_confidence_witness`.

## Source correspondence & errata
* `content/theory.tex:180`, `content/appendix_August.tex:156-162` (,
  compiled Lemma 10, `arXiv:2203.02128v1`): `repairedBetaParam` replaces `betaParam` at `T = 1`,
  `δ = exp (-1 / 10)`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2203_02128

/-! ### 1. Canonical RKHS Norm Bridges -/

section RKHSNormBridge

variable {Z : Type*}

private lemma inner_sum_kerFun_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] (f : H) {m : ℕ} (z : Fin m → Z) (c : Fin m → ℝ) :
    ⟪f, ∑ i : Fin m, c i • RKHS.kerFun H (z i) 1⟫_ℝ = ∑ i : Fin m, c i * f (z i) := by
  rw [inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]

private lemma norm_sq_sum_kerFun_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {k : Z → Z → ℝ}
    (hk : ∀ x y, RKHS.kernel H x y 1 = k x y) {m : ℕ} (z : Fin m → Z) (c : Fin m → ℝ) :
    ‖∑ i : Fin m, c i • RKHS.kerFun H (z i) 1‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, c i * c j * k (z i) (z j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, ← RKHS.kernel_inner,
    RCLike.inner_apply, conj_trivial, one_mul, hk]; ring

/-- Every element `f` of a complete real `[RKHS ℝ H Z ℝ]` with `RKHS.kernel H x y 1 = k x y`
satisfies `IsRKHSBounded k f ‖f‖`. -/
theorem isRKHSBounded_of_rkhs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {k : Z → Z → ℝ}
    (hk : ∀ x y, RKHS.kernel H x y 1 = k x y) (f : H) : IsRKHSBounded k f ‖f‖ := by
  rw [isRKHSBounded_iff]; refine ⟨norm_nonneg f, fun m z c ↦ ?_⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm f (∑ i : Fin m, c i • RKHS.kerFun H (z i) 1)) 2
  rwa [sq_abs, mul_pow, inner_sum_kerFun_eq f z c, norm_sq_sum_kerFun_eq hk z c] at hsq

/-- For any `f` in a complete real `[RKHS ℝ H Z ℝ]` reproducing `k`, `rkhsNorm k f ≤ ‖f‖`. -/
theorem rkhsNorm_le_norm_of_rkhs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {k : Z → Z → ℝ}
    (hk : ∀ x y, RKHS.kernel H x y 1 = k x y) (f : H) : rkhsNorm k f ≤ ‖f‖ :=
  rkhsNorm_le_of_isRKHSBounded (isRKHSBounded_of_rkhs hk f)

/-- Canonical norm equivalence: for any complete real `[RKHS ℝ H Z ℝ]` reproducing `k`, the
variational Moore–Aronszajn norm `rkhsNorm k f` coincides exactly with the Hilbert-space norm `‖f‖`.
-/
theorem rkhsNorm_eq_norm_of_rkhs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {k : Z → Z → ℝ}
    (hk : ∀ x y, RKHS.kernel H x y 1 = k x y) (f : H) : rkhsNorm k f = ‖f‖ := by
  refine le_antisymm (rkhsNorm_le_norm_of_rkhs hk f) ?_; rw [rkhsNorm_def]
  refine le_csInf ⟨‖f‖, isRKHSBounded_of_rkhs hk f⟩ fun B hB ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hB' := isRKHSBounded_iff.mp hB
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range fun x : Z ↦ RKHS.kerFun H x 1)
  have hdense : S.topologicalClosure = ⊤ := top_unique (RKHS.kerFun_dense (H := H) ▸
    Submodule.topologicalClosure_mono (Submodule.span_le.mpr fun _ ⟨x, v, hv⟩ ↦ hv ▸ by
      simpa [← map_smul] using S.smul_mem v (Submodule.subset_span ⟨x, rfl⟩)))
  obtain ⟨g, hgS, hdist⟩ := Metric.mem_closure_iff.mp
    (hdense ▸ Submodule.mem_top : f ∈ S.topologicalClosure) (ε / 2) (half_pos hε)
  obtain ⟨c0, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hgS
  let e : Fin c0.support.card ≃ c0.support := (Finset.equivFin c0.support).symm
  let z : Fin c0.support.card → Z := fun i ↦ (e i).1
  let g' : H := ∑ i, c0 (z i) • RKHS.kerFun H (z i) 1
  have hfg : ‖f - g'‖ < ε / 2 := by
    rw [dist_eq_norm] at hdist; convert hdist using 3
    rw [Finsupp.sum, ← Finset.sum_coe_sort c0.support]
    exact Equiv.sum_comp e fun x : c0.support ↦ c0 x.1 • RKHS.kerFun H x.1 1
  have hinner_bd : |⟪f, g'⟫_ℝ| ≤ B * ‖g'‖ := by
    have hsq := hB'.2 _ z (fun i ↦ c0 (z i))
    rw [← inner_sum_kerFun_eq f z _, ← norm_sq_sum_kerFun_eq hk z _] at hsq
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq hB'.1,
      ← Real.sqrt_sq (norm_nonneg g'), ← Real.sqrt_mul (sq_nonneg B)]
    exact Real.sqrt_le_sqrt hsq
  have hg'_le : ‖g'‖ ≤ B + ε / 2 := by
    rcases eq_or_lt_of_le (norm_nonneg g') with h0 | hpos
    · rw [← h0]; linarith [hB'.1]
    · exact le_of_mul_le_mul_right (by
        have h1 : ‖g'‖ * ‖g'‖ = ⟪f, g'⟫_ℝ - ⟪f - g', g'⟫_ℝ := by
          rw [← sq, ← real_inner_self_eq_norm_sq, inner_sub_left]; ring
        nlinarith [le_abs_self ⟪f, g'⟫_ℝ, neg_le_abs ⟪f - g', g'⟫_ℝ, hinner_bd, hfg,
          abs_real_inner_le_norm (f - g') g']) hpos
  linarith [show ‖f‖ ≤ ‖f - g'‖ + ‖g'‖ by simpa [sub_add_cancel] using norm_add_le (f - g') g']

/-- Every `IsCovarianceKernel` on `Z` yields a `Matrix.PosSemidef k` over `Z`. -/
theorem posSemidef_of_isCovarianceKernel {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) :
    Matrix.PosSemidef k :=
  TauCeti.posSemidef_of_support_posSemidef k
    (Matrix.IsHermitian.ext fun a b ↦ by simpa using hk.symm b a) fun x ↦ hk x.support

/-- Every `f` in the canonical Kolmogorov RKHS `hk.KolmogorovSpace` satisfies
`IsRKHSBounded k f ‖f‖`. -/
theorem isRKHSBounded_kolmogorov {k : Z → Z → ℝ} (hk : Matrix.PosSemidef k)
    (f : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace Z ℝ := hk.rkhs
    IsRKHSBounded k f ‖f‖ :=
  let : RKHS ℝ hk.KolmogorovSpace Z ℝ := hk.rkhs
  isRKHSBounded_of_rkhs (fun x y ↦ hk.rkhs_kernel_one x y) f

/-- On the canonical Kolmogorov RKHS `hk.KolmogorovSpace`, `rkhsNorm k f = ‖f‖`. -/
theorem rkhsNorm_eq_norm_kolmogorov {k : Z → Z → ℝ} (hk : Matrix.PosSemidef k)
    (f : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace Z ℝ := hk.rkhs
    rkhsNorm k f = ‖f‖ :=
  let : RKHS ℝ hk.KolmogorovSpace Z ℝ := hk.rkhs
  rkhsNorm_eq_norm_of_rkhs (fun x y ↦ hk.rkhs_kernel_one x y) f

end RKHSNormBridge

/-! ### 2. Deterministic Self-Normalized GP-RKHS Error Decomposition -/

section DeterministicSelfNormalized

variable {Z : Type*}

/-- Self-normalized kernel noise quadratic form
`ηᵀ η - σ_f² ηᵀ (K(D, D) + σ_f² I_t)⁻¹ η = ηᵀ K(D, D) (K(D, D) + σ_f² I_t)⁻¹ η`. -/
noncomputable def kernelNoiseQuad (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z)
    (η : Fin t → ℝ) : ℝ :=
  dotProduct η η - σ_f ^ 2 * dotProduct η ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ η)

theorem kernelNoiseQuad_def (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) (η : Fin t → ℝ) :
    kernelNoiseQuad k σ_f D η =
      dotProduct η η - σ_f ^ 2 * dotProduct η ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ η) := by rfl

@[simp, grind =]
theorem kernelNoiseQuad_zero (k : Z → Z → ℝ) (σ_f : ℝ) (D : Fin 0 → Z) (η : Fin 0 → ℝ) :
    kernelNoiseQuad k σ_f D η = 0 := by simp [kernelNoiseQuad_def]

private lemma snoc_kernel_quadForm_param {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {t : ℕ}
    (D : Fin t → Z) (z : Z) (p : Fin t → ℝ) (α : ℝ) :
    (∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
      Fin.snoc (α := fun _ ↦ ℝ) (-p) α i * Fin.snoc (α := fun _ ↦ ℝ) (-p) α j *
        k (Fin.snoc (α := fun _ ↦ Z) D z i) (Fin.snoc (α := fun _ ↦ Z) D z j)) =
      α ^ 2 * k z z - 2 * α * dotProduct (kernelVec k D z) p +
        dotProduct p (kernelMatrix k D *ᵥ p) := by
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply,
    Finset.sum_add_distrib, neg_mul_neg]
  simp only [dotProduct, Matrix.mulVec, kernelMatrix_apply, kernelVec_apply, Finset.mul_sum]
  simp_rw [fun a b ↦ show p a * p b * k (D a) (D b) = p a * (k (D a) (D b) * p b) by ring,
    fun i ↦ show -p i * α * k (D i) z = -(α * (k z (D i) * p i)) by rw [hk.symm (D i) z]; ring,
    fun j ↦ show α * -p j * k z (D j) = -(α * (k z (D j) * p j)) by ring, Finset.sum_neg_distrib]
  rw [show (∑ i : Fin t, 2 * α * (k z (D i) * p i)) = 2 * ∑ i : Fin t, α * (k z (D i) * p i) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma snoc_kernel_quadForm_nonneg {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {t : ℕ}
    (D : Fin t → Z) (z : Z) (c : Fin (t + 1) → ℝ) :
    0 ≤ ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
      c i * c j * k (Fin.snoc (α := fun _ ↦ Z) D z i) (Fin.snoc (α := fun _ ↦ Z) D z j) := by
  refine ((posSemidef_kernelMatrix hk (Fin.snoc D z)).dotProduct_mulVec_nonneg c).trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, kernelMatrix_apply, star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma kernelNoiseQuad_eq_sq_add_quad {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : σ_f ≠ 0) {t : ℕ} (D : Fin t → Z) (η : Fin t → ℝ) :
    let u := (gpNoiseMatrix k σ_f D)⁻¹ *ᵥ η
    kernelNoiseQuad k σ_f D η =
      dotProduct (kernelMatrix k D *ᵥ u) (kernelMatrix k D *ᵥ u) +
        σ_f ^ 2 * dotProduct u (kernelMatrix k D *ᵥ u) := by
  intro u
  have hGu : gpNoiseMatrix k σ_f D *ᵥ u = η := by
    dsimp [u]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (posDef_gpNoiseMatrix hk hσ D).det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hη : η = kernelMatrix k D *ᵥ u + σ_f ^ 2 • u := by
    rw [← hGu, gpNoiseMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [kernelNoiseQuad_def, show dotProduct η η - σ_f ^ 2 * dotProduct η u =
      dotProduct η (η - σ_f ^ 2 • u) by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul],
    show η - σ_f ^ 2 • u = kernelMatrix k D *ᵥ u by rw [hη]; abel, hη, add_dotProduct,
    smul_dotProduct, smul_eq_mul]

/-- Exact nonnegative quadratic identity linking `(gpPosteriorVar k σ_f D z) / σ_f²`, the inner
product `w ⬝ᵥ η`, and `kernelNoiseQuad k σ_f D η`. -/
theorem augQuad_kernelNoiseQuad_eq {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : σ_f ≠ 0) {t : ℕ} (D : Fin t → Z) (η : Fin t → ℝ) (z : Z) (α β : ℝ) :
    let u := (gpNoiseMatrix k σ_f D)⁻¹ *ᵥ η
    let w := (gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z
    let lam := σ_f ^ 2
    let p := α • w + (lam * β) • u
    let c' : Fin (t + 1) → ℝ := Fin.snoc (-p) α
    let z' : Fin (t + 1) → Z := Fin.snoc D z
    0 ≤ lam⁻¹ * (∑ i : Fin (t + 1), ∑ j : Fin (t + 1), c' i * c' j * k (z' i) (z' j)) +
      dotProduct (α • w - β • (kernelMatrix k D *ᵥ u)) (α • w - β • (kernelMatrix k D *ᵥ u)) ∧
    lam⁻¹ * (∑ i : Fin (t + 1), ∑ j : Fin (t + 1), c' i * c' j * k (z' i) (z' j)) +
      dotProduct (α • w - β • (kernelMatrix k D *ᵥ u)) (α • w - β • (kernelMatrix k D *ᵥ u)) =
      (gpPosteriorVar k σ_f D z / lam) * α ^ 2 - 2 * dotProduct w η * α * β +
        kernelNoiseQuad k σ_f D η * β ^ 2 := by
  intro u w lam p c' z'
  refine ⟨add_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg σ_f))
    (snoc_kernel_quadForm_nonneg hk D z c')) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _), ?_⟩
  have hvu : dotProduct (kernelVec k D z) u = dotProduct w η := by
    dsimp [w, u]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_gpNoiseMatrix hk.symm σ_f D).inv.eq]
  have hwKu : dotProduct w (kernelMatrix k D *ᵥ u) = dotProduct u (kernelMatrix k D *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_kernelMatrix hk.symm D).eq, dotProduct_comm]
  dsimp only [c', z']; rw [snoc_kernel_quadForm_param hk D z p α]
  simp only [p, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hvu, hwKu]
  rw [dotProduct_comm (kernelMatrix k D *ᵥ u) w, hwKu]
  dsimp [lam, u, w]; rw [kernelNoiseQuad_eq_sq_add_quad hk hσ D η,
    ← gpPosteriorVar_eq_augQuad_add_sigma_sq_dotProduct hk hσ D z]
  field_simp [pow_ne_zero 2 hσ]; ring

/-- Nonnegativity of `kernelNoiseQuad k σ_f D η` for any `IsCovarianceKernel k`. -/
theorem kernelNoiseQuad_nonneg {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (σ_f : ℝ)
    {t : ℕ} (D : Fin t → Z) (η : Fin t → ℝ) : 0 ≤ kernelNoiseQuad k σ_f D η := by
  by_cases hσ : σ_f = 0
  · subst hσ; rw [kernelNoiseQuad_def]; simp [dotProduct, mul_self_nonneg, Finset.sum_nonneg]
  · rw [kernelNoiseQuad_eq_sq_add_quad hk hσ D η]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (mul_nonneg (sq_nonneg σ_f) (by
      simpa only [star_trivial] using (posSemidef_kernelMatrix hk D).dotProduct_mulVec_nonneg _))

/-- Upper bound `kernelNoiseQuad k σ_f D η ≤ dotProduct η η` for `IsCovarianceKernel k`. -/
theorem kernelNoiseQuad_le_dotProduct {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (σ_f : ℝ)
    {t : ℕ} (D : Fin t → Z) (η : Fin t → ℝ) : kernelNoiseQuad k σ_f D η ≤ dotProduct η η := by
  rw [kernelNoiseQuad_def]
  by_cases hσ : σ_f = 0
  · subst hσ; simp
  · linarith [mul_nonneg (sq_nonneg σ_f) (by
      simpa only [star_trivial] using
        (posDef_gpNoiseMatrix hk hσ D).inv.posSemidef.dotProduct_mulVec_nonneg η)]

private lemma sq_le_mul_of_quad_nonneg {A B C : ℝ} (hA : 0 ≤ A)
    (hquad : ∀ α β : ℝ, 0 ≤ A * α ^ 2 - 2 * B * α * β + C * β ^ 2) : B ^ 2 ≤ A * C := by
  rcases hA.eq_or_lt with rfl | hApos
  · by_cases hB : B = 0
    · simp [hB]
    · linarith [hquad ((C + 1) / (2 * B)) 1, show 0 * ((C + 1) / (2 * B)) ^ 2 -
        2 * B * ((C + 1) / (2 * B)) * 1 + C * 1 ^ 2 = -1 by field_simp [hB]; ring]
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by
      linarith [hquad B A,
        show A * B ^ 2 - 2 * B * B * A + C * A ^ 2 = (A * C - B ^ 2) * A by ring]) hApos)

/-- **Self-normalized kernel Cauchy–Schwarz inequality**:
`(w ⬝ᵥ η)² ≤ (gpPosteriorVar k σ_f D z / σ_f²) * kernelNoiseQuad k σ_f D η`, where
`w = (gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z`. -/
theorem sq_dotProduct_gpWeight_noise_le {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : σ_f ≠ 0) {t : ℕ} (D : Fin t → Z) (η : Fin t → ℝ) (z : Z) :
    (dotProduct ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z) η) ^ 2 ≤
      (gpPosteriorVar k σ_f D z / σ_f ^ 2) * kernelNoiseQuad k σ_f D η := by
  refine sq_le_mul_of_quad_nonneg
    (div_nonneg (gpPosteriorVar_nonneg hk hσ D z) (sq_nonneg σ_f)) fun α β ↦ ?_
  obtain ⟨hnn, heq⟩ := augQuad_kernelNoiseQuad_eq hk hσ D η z α β; exact heq ▸ hnn

/-- **Sharp deterministic GP-RKHS error bound**: for `IsCovarianceKernel k`, `0 < σ_f`, and
`IsRKHSBounded k f B_f`, noisy observations `y i = f (D i) + η i` satisfy
`|gpPosteriorMean k σ_f D y z - f z| ≤ (B_f + √(σ_f⁻² kernelNoiseQuad k σ_f D η)) * σ_t(z)`. -/
theorem abs_gpPosteriorMean_sub_le_kernelNoiseQuad {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : 0 < σ_f) {t : ℕ} (D : Fin t → Z) {f : Z → ℝ} {B_f : ℝ}
    (hf : IsRKHSBounded k f B_f) (η : Fin t → ℝ) (z : Z) :
    |gpPosteriorMean k σ_f D (fun i ↦ f (D i) + η i) z - f z| ≤
      (B_f + Real.sqrt ((σ_f ^ 2)⁻¹ * kernelNoiseQuad k σ_f D η)) * gpPosteriorStd k σ_f D z := by
  have hB_nn : 0 ≤ B_f := (isRKHSBounded_iff.mp hf).1
  let w : Fin t → ℝ := (gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z
  let a₁ := dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ (f ∘ D)) - f z
  let a₂ := dotProduct w η
  have hmean_split : gpPosteriorMean k σ_f D (fun i ↦ f (D i) + η i) z - f z = a₁ + a₂ := by
    have hwη : dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ η) = a₂ := by
      dsimp [a₂, w]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (isSymm_gpNoiseMatrix hk.symm σ_f D).inv.eq]
    change gpPosteriorMean k σ_f D ((f ∘ D) + η) z - f z = _
    rw [gpPosteriorMean_add_obs, gpPosteriorMean_def, gpPosteriorMean_def, hwη]; dsimp [a₁]; ring
  have ha₁_abs : |a₁| ≤ B_f * gpPosteriorStd k σ_f D z := by
    rw [gpPosteriorStd_def, ← Real.sqrt_sq (abs_nonneg a₁), sq_abs, ← Real.sqrt_sq hB_nn,
      ← Real.sqrt_mul (sq_nonneg B_f)]
    refine Real.sqrt_le_sqrt ((show a₁ ^ 2 = (f z - dotProduct (kernelVec k D z)
        ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ (f ∘ D))) ^ 2 by dsimp [a₁]; ring) ▸
      (sq_sub_gpPosteriorMean_noisefree_le hk hσ.ne' D hf z).trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg (sq_nonneg σ_f) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)))
        (sq_nonneg B_f)))
  have ha₂_abs : |a₂| ≤
      Real.sqrt ((σ_f ^ 2)⁻¹ * kernelNoiseQuad k σ_f D η) * gpPosteriorStd k σ_f D z := by
    have hq_nn := mul_nonneg (inv_nonneg.mpr (sq_nonneg σ_f)) (kernelNoiseQuad_nonneg hk σ_f D η)
    rw [gpPosteriorStd_def, ← Real.sqrt_sq (abs_nonneg a₂), sq_abs, ← Real.sqrt_mul hq_nn]
    have hcs := sq_dotProduct_gpWeight_noise_le hk hσ.ne' D η z
    dsimp [a₂, w]; rw [div_eq_inv_mul, mul_assoc, mul_comm (σ_f ^ 2)⁻¹] at hcs
    exact Real.sqrt_le_sqrt (by linarith)
  linarith [abs_add_le a₁ a₂, show |gpPosteriorMean k σ_f D (fun i ↦ f (D i) + η i) z - f z| =
    |a₁ + a₂| by rw [hmean_split]]

end DeterministicSelfNormalized

/-! ### 3. Schur-Complement Recursion for `kernelNoiseQuad` -/

section SchurRecursion

variable {Z : Type*}

/-- **Schur-complement quadratic inverse recursion**: updating `(D_t, η_t)` with `(D t, η t)`
increases `ηᵀ (K_t + σ_f² I_t)⁻¹ η` by `(η t - m_t)² / (σ_f² + v_t)`. -/
theorem dotProduct_gpNoiseMatrix_inv_prefixDataset_succ {k : Z → Z → ℝ}
    (hk : IsCovarianceKernel k) {σ_f : ℝ} (hσ : σ_f ≠ 0) (D : ℕ → Z) (η : ℕ → ℝ) (t : ℕ) :
    let D_t := prefixDataset D t
    let η_t := prefixDataset η t
    let m_t := gpPosteriorMean k σ_f D_t η_t (D t)
    let s_t := σ_f ^ 2 + gpPosteriorVar k σ_f D_t (D t)
    dotProduct (prefixDataset η (t + 1))
        ((gpNoiseMatrix k σ_f (prefixDataset D (t + 1)))⁻¹ *ᵥ prefixDataset η (t + 1)) =
      dotProduct η_t ((gpNoiseMatrix k σ_f D_t)⁻¹ *ᵥ η_t) + (η t - m_t) ^ 2 / s_t := by
  intro D_t η_t m_t s_t
  let G_t := gpNoiseMatrix k σ_f D_t; let G₁ := gpNoiseMatrix k σ_f (prefixDataset D (t + 1))
  let v := kernelVec k D_t (D t); let u_t := G_t⁻¹ *ᵥ η_t; let w := G_t⁻¹ *ᵥ v
  let q : ℝ := (η t - m_t) / s_t; let z : Fin (t + 1) → ℝ := Fin.snoc (u_t - q • w) q
  have hGt_inv : ∀ y, G_t *ᵥ (G_t⁻¹ *ᵥ y) = y := fun y ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (posDef_gpNoiseMatrix hk hσ D_t).det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hs_ne : s_t ≠ 0 := by have := gpPosteriorVar_nonneg hk hσ D_t (D t); dsimp [s_t]; positivity
  have hs_eq : k (D t) (D t) + σ_f ^ 2 - dotProduct v w = s_t := by
    dsimp [s_t, v, w]; rw [gpPosteriorVar_def]; ring
  have hsolve : G₁ *ᵥ z = prefixDataset η (t + 1) := by
    ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp_rw [z, Fin.snoc_castSucc, Fin.snoc_last, G₁, gpNoiseMatrix_apply, prefixDataset_apply,
        Fin.val_castSucc, Fin.val_last, Matrix.one_apply_ne (Fin.castSucc_lt_last _).ne.symm,
        Matrix.one_apply_eq, mul_zero, add_zero]
      rw [show (∑ j : Fin t, k (D t) (D j.val) * (u_t - q • w) j) = dotProduct v (u_t - q • w)
            from Finset.sum_congr rfl fun j _ ↦ by simp [v, D_t, hk.symm (D t) (D j.val)],
          dotProduct_sub, dotProduct_smul, smul_eq_mul, show dotProduct v u_t = m_t by
            dsimp [m_t, v, u_t, D_t]; rw [gpPosteriorMean_def]]
      dsimp [q]; field_simp [hs_ne]; linear_combination (η t - m_t) * hs_eq
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp_rw [z, Fin.snoc_castSucc, Fin.snoc_last]
      have hll : ∀ b : Fin t, G₁ a.castSucc b.castSucc = G_t a b := fun b ↦ by
        simp [G₁, G_t, gpNoiseMatrix_apply, Matrix.one_apply, Fin.castSucc_inj, D_t]
      have hlr : G₁ a.castSucc (Fin.last t) = v a := by
        dsimp [G₁]; rw [gpNoiseMatrix_apply, Matrix.one_apply_ne (Fin.castSucc_lt_last a).ne]
        simp [v, D_t, hk.symm (D a.val) (D t)]
      rw [Finset.sum_congr rfl fun b _ ↦ by rw [hll b], hlr,
        show (∑ b : Fin t, G_t a b * (u_t - q • w) b) = (G_t *ᵥ (u_t - q • w)) a from rfl,
        Matrix.mulVec_sub, Matrix.mulVec_smul]
      dsimp [u_t, w]; rw [hGt_inv, hGt_inv]
      simp [prefixDataset_apply, Fin.val_castSucc, η_t]; ring
  rw [show G₁⁻¹ *ᵥ prefixDataset η (t + 1) = z from by
    rw [← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (posDef_gpNoiseMatrix hk hσ (prefixDataset D (t + 1))).det_pos.ne'.isUnit,
      Matrix.one_mulVec]]
  rw [dotProduct, Fin.sum_univ_castSucc]; simp_rw [z, Fin.snoc_castSucc, Fin.snoc_last]
  rw [show (∑ b : Fin t, prefixDataset η (t + 1) b.castSucc * (u_t - q • w) b) =
        dotProduct η_t (u_t - q • w) from Finset.sum_congr rfl fun b _ ↦ by simp [η_t],
      dotProduct_sub, dotProduct_smul, smul_eq_mul, show dotProduct η_t w = m_t by
        dsimp [w, m_t, v]; rw [gpPosteriorMean_def, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, (isSymm_gpNoiseMatrix hk.symm σ_f D_t).inv.eq,
          dotProduct_comm], prefixDataset_apply, Fin.val_last]
  dsimp [q, u_t, G_t]; field_simp [hs_ne]; ring

/-- **Schur-complement recursion for `kernelNoiseQuad`**: decomposing
`kernelNoiseQuad_{t+1} - kernelNoiseQuad_t` into quadratic and linear noise increments. -/
theorem kernelNoiseQuad_succ {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : σ_f ≠ 0) (D : ℕ → Z) (η : ℕ → ℝ) (t : ℕ) :
    let D_t := prefixDataset D t
    let η_t := prefixDataset η t
    let m_t := gpPosteriorMean k σ_f D_t η_t (D t)
    let v_t := gpPosteriorVar k σ_f D_t (D t)
    let s_t := σ_f ^ 2 + v_t
    kernelNoiseQuad k σ_f (prefixDataset D (t + 1)) (prefixDataset η (t + 1)) -
        kernelNoiseQuad k σ_f D_t η_t =
      (v_t / s_t) * (η t) ^ 2 + (2 * σ_f ^ 2 * m_t / s_t) * (η t) - σ_f ^ 2 * m_t ^ 2 / s_t := by
  intro D_t η_t m_t v_t s_t
  have hnorm_succ : dotProduct (prefixDataset η (t + 1)) (prefixDataset η (t + 1)) =
      dotProduct η_t η_t + (η t) ^ 2 := by
    rw [dotProduct, dotProduct, Fin.sum_univ_castSucc]; simp [η_t, prefixDataset_apply, sq]
  have hs_ne : σ_f ^ 2 + gpPosteriorVar k σ_f (prefixDataset D t) (D t) ≠ 0 := by
    have := gpPosteriorVar_nonneg hk hσ D_t (D t); positivity
  rw [kernelNoiseQuad_def, kernelNoiseQuad_def, hnorm_succ,
    dotProduct_gpNoiseMatrix_inv_prefixDataset_succ hk hσ D η t]
  dsimp [m_t, v_t, s_t, D_t, η_t]; field_simp [hs_ne]; ring

end SchurRecursion

/-! ### 4. 1D Gaussian Fubini MGF, Nonnegative Supermartingale, and Ville Bounds -/

section SubgaussianVille

/-- Repaired self-normalized GP-RKHS confidence parameter `(B_f + √(γ_t + 2 log (1 / δ)))²`. -/
noncomputable def repairedBetaParam (B_f γ_t δ : ℝ) : ℝ :=
  (B_f + Real.sqrt (γ_t + 2 * Real.log (1 / δ))) ^ 2

theorem repairedBetaParam_def (B_f γ_t δ : ℝ) :
    repairedBetaParam B_f γ_t δ = (B_f + Real.sqrt (γ_t + 2 * Real.log (1 / δ))) ^ 2 := by rfl

/-- Nonnegativity of `repairedBetaParam`. -/
theorem repairedBetaParam_nonneg (B_f γ_t δ : ℝ) : 0 ≤ repairedBetaParam B_f γ_t δ := sq_nonneg _

/-- Monotonicity of `repairedBetaParam` in `γ_t` when `0 ≤ B_f`. -/
theorem repairedBetaParam_mono {B_f γ₁ γ₂ δ : ℝ} (hB : 0 ≤ B_f) (hγ : γ₁ ≤ γ₂) :
    repairedBetaParam B_f γ₁ δ ≤ repairedBetaParam B_f γ₂ δ := by
  rw [repairedBetaParam_def, repairedBetaParam_def]
  have := add_nonneg hB (Real.sqrt_nonneg (γ₁ + 2 * Real.log (1 / δ))); gcongr

/-- Square root of `repairedBetaParam` when `0 ≤ B_f`. -/
theorem sqrt_repairedBetaParam_eq {B_f : ℝ} (hB : 0 ≤ B_f) (γ_t δ : ℝ) :
    Real.sqrt (repairedBetaParam B_f γ_t δ) = B_f + Real.sqrt (γ_t + 2 * Real.log (1 / δ)) := by
  rw [repairedBetaParam_def, Real.sqrt_sq (add_nonneg hB (Real.sqrt_nonneg _))]

private lemma gaussian_quad_pointwise_eq {c a μ₀ : ℝ} (hc : 0 < c) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (z : ℝ) :
    let s := Real.sqrt (a / c); let m' := c * s * μ₀ / (1 - a)
    let v' : ℝ≥0 := ⟨(1 - a)⁻¹, inv_nonneg.mpr (sub_pos.mpr ha1).le⟩
    Real.exp (c * (s * z + μ₀) ^ 2 / 2) * gaussianPDFReal 0 1 z =
      (1 - a)⁻¹ ^ (1 / 2 : ℝ) * Real.exp (c * μ₀ ^ 2 / (2 * (1 - a))) *
        gaussianPDFReal m' v' z := by
  intro s m' v'
  have hs2 : s ^ 2 = a / c := Real.sq_sqrt (div_nonneg ha0 hc.le)
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have hpi : 0 < 2 * Real.pi := by positivity
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hpre : (1 - a)⁻¹ ^ (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi * (1 - a)⁻¹))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hpi.le, mul_inv]
    field_simp [(Real.sqrt_pos.mpr (inv_pos.mpr h1a)).ne']
  have hexp_eq : c * (s * z + μ₀) ^ 2 / 2 + -(z ^ 2) / 2 =
      c * μ₀ ^ 2 / (2 * (1 - a)) + -(z - m') ^ 2 / (2 * (1 - a)⁻¹) := by
    have hcs2 : c * s ^ 2 = a := by rw [hs2]; field_simp [hc.ne']
    dsimp [m']; field_simp [h1a.ne']; linear_combination ((1 - a) * z ^ 2 + c * μ₀ ^ 2) * hcs2
  rw [mul_left_comm, ← Real.exp_add, hexp_eq, ← hpre, Real.exp_add,
    show (v' : ℝ) = (1 - a)⁻¹ from rfl]; ring

private lemma lintegral_exp_quad_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX_meas : AEMeasurable X μ)
    (hX : HasSubgaussianMGF X c μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (μ₀ : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * (X ω) ^ 2 / (2 * (c : ℝ)) + μ₀ * X ω)) ∂μ ≤
      ENNReal.ofReal ((1 - a)⁻¹ ^ (1 / 2 : ℝ) * Real.exp ((c : ℝ) * μ₀ ^ 2 / (2 * (1 - a)))) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  rcases eq_or_lt_of_le (NNReal.coe_nonneg c) with hc0 | hcpos
  · obtain rfl : c = 0 := NNReal.coe_eq_zero.mp hc0.symm
    rw [lintegral_congr_ae (g := fun _ ↦ (1 : ENNReal))
        (hX.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun _ h ↦ by simp [h]),
      lintegral_const, measure_univ, mul_one]
    simpa using ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow ((one_le_inv₀ h1a).mpr (by linarith)) (by norm_num))
  · set s : ℝ := Real.sqrt (a / (c : ℝ)); let ν : Measure ℝ := gaussianReal 0 1
    have hs2 : s ^ 2 = a / (c : ℝ) := Real.sq_sqrt (div_nonneg ha0 hcpos.le)
    have hinner : ∀ y : ℝ, ENNReal.ofReal (Real.exp (a * y ^ 2 / (2 * (c : ℝ)) + μ₀ * y)) =
        ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp ((s * z + μ₀) * y)) ∂ν := fun y ↦ by
      have h1 : (fun z : ℝ ↦ Real.exp ((s * z + μ₀) * y)) =
          fun z ↦ Real.exp (μ₀ * y) * Real.exp ((s * y) * z) :=
        funext fun z ↦ by rw [← Real.exp_add]; congr 1; ring
      have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (s * y)
      change ∫ z : ℝ, Real.exp ((s * y) * z) ∂ν = _ at hmgf
      simp only [zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf
      rw [← show ∫ z : ℝ, Real.exp ((s * z + μ₀) * y) ∂ν =
            Real.exp (a * y ^ 2 / (2 * (c : ℝ)) + μ₀ * y) by
          rw [h1, integral_const_mul, hmgf, ← Real.exp_add, show μ₀ * y + (s * y) ^ 2 / 2 =
            a * y ^ 2 / (2 * (c : ℝ)) + μ₀ * y by rw [mul_pow, hs2]; field_simp [hcpos.ne']; ring],
        ofReal_integral_eq_lintegral_ofReal (h1 ▸ (integrable_exp_mul_gaussianReal
          (s * y)).const_mul _) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    rw [show ∫⁻ ω, ENNReal.ofReal (Real.exp (a * (X ω) ^ 2 / (2 * (c : ℝ)) + μ₀ * X ω)) ∂μ =
        ∫⁻ z : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp ((s * z + μ₀) * X ω)) ∂μ ∂ν by
      simp_rw [hinner]
      exact lintegral_lintegral_swap (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (Real.continuous_exp.measurable.comp_aemeasurable
          ((((measurable_const.mul measurable_snd).add measurable_const).aemeasurable).mul
            hX_meas.comp_fst)))]
    refine (lintegral_mono (g := fun z ↦
        ENNReal.ofReal (Real.exp ((c : ℝ) * (s * z + μ₀) ^ 2 / 2))) fun z ↦ ?_).trans ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable_exp_mul (s * z + μ₀))
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (hX.mgf_le (s * z + μ₀))
    · rw [show ν = volume.withDensity (gaussianPDF 0 1) from
          gaussianReal_of_var_ne_zero 0 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1)
          (show Measurable fun z : ℝ ↦ ENNReal.ofReal (Real.exp ((c : ℝ) * (s * z + μ₀) ^ 2 / 2))
            from ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
              (((((measurable_id'.const_mul s).add_const μ₀).pow_const 2).const_mul
                (c : ℝ)).div_const 2)))]
      let m' : ℝ := (c : ℝ) * s * μ₀ / (1 - a); let v' : ℝ≥0 := ⟨(1 - a)⁻¹, inv_nonneg.mpr h1a.le⟩
      let C : ℝ := (1 - a)⁻¹ ^ (1 / 2 : ℝ) * Real.exp ((c : ℝ) * μ₀ ^ 2 / (2 * (1 - a)))
      have hv'_ne : v' ≠ 0 := fun h ↦ (inv_pos.mpr h1a).ne' (congrArg NNReal.toReal h)
      rw [show (fun z : ℝ ↦ (gaussianPDF 0 1 * fun z ↦
            ENNReal.ofReal (Real.exp ((c : ℝ) * (s * z + μ₀) ^ 2 / 2))) z) =
            fun z : ℝ ↦ ENNReal.ofReal C * gaussianPDF m' v' z from funext fun z ↦ by
          rw [Pi.mul_apply, gaussianPDF_def, gaussianPDF_def,
            ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z),
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ C), mul_comm (gaussianPDFReal 0 1 z)]
          exact congrArg ENNReal.ofReal (gaussian_quad_pointwise_eq hcpos ha0 ha1 z),
        lintegral_const_mul _ (measurable_gaussianPDF m' v'), gaussianPDF_def,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal m' v')
          (Eventually.of_forall (gaussianPDFReal_nonneg m' v')),
        integral_gaussianPDFReal_eq_one m' hv'_ne, ENNReal.ofReal_one, mul_one]

/-- Integrability of `exp (a X² / (2 c) + μ₀ X)` under sub-Gaussian MGF when `0 ≤ a < 1`. -/
theorem integrable_exp_quad_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX_meas : AEMeasurable X μ)
    (hX : HasSubgaussianMGF X c μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (μ₀ : ℝ) :
    Integrable (fun ω ↦ Real.exp (a * (X ω) ^ 2 / (2 * (c : ℝ)) + μ₀ * X ω)) μ :=
  ⟨(Real.continuous_exp.measurable.comp_aemeasurable (((aemeasurable_const.mul
    (hX_meas.pow_const 2)).div_const _).add (aemeasurable_const.mul hX_meas))).aestronglyMeasurable,
    by simpa only [HasFiniteIntegral, fun ω ↦ Real.eNorm_of_nonneg (Real.exp_pos _).le] using
      (lintegral_exp_quad_le_of_hasSubgaussianMGF hX_meas hX ha0 ha1 μ₀).trans_lt
        ENNReal.ofReal_lt_top⟩

/-- **1D sub-Gaussian quadratic exponential MGF bound**: for `0 ≤ a < 1` and `μ₀ : ℝ`,
`∫ exp (a X² / (2 c) + μ₀ X) dμ ≤ (1 - a)⁻¹^(1/2) * exp (c μ₀² / (2 (1 - a)))`. -/
theorem integral_exp_quad_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX_meas : AEMeasurable X μ)
    (hX : HasSubgaussianMGF X c μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (μ₀ : ℝ) :
    ∫ ω, Real.exp (a * (X ω) ^ 2 / (2 * (c : ℝ)) + μ₀ * X ω) ∂μ ≤
      (1 - a)⁻¹ ^ (1 / 2 : ℝ) * Real.exp ((c : ℝ) * μ₀ ^ 2 / (2 * (1 - a))) := by
  have hle := lintegral_exp_quad_le_of_hasSubgaussianMGF hX_meas hX ha0 ha1 μ₀
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_quad_of_hasSubgaussianMGF hX_meas hX ha0 ha1 μ₀)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- Self-normalized GP-RKHS supermartingale process
`Z_t = det(I_t + σ_f⁻² K_t)^{-1/2} * exp ((2 σ_f²)⁻¹ * kernelNoiseQuad_t)`. -/
noncomputable def gpSelfNormProcess {Z : Type*} (k : Z → Z → ℝ) (σ_f : ℝ) (D : ℕ → Z)
    (η : ℕ → ℝ) (t : ℕ) : ℝ :=
  (infoGainMatrix k σ_f (prefixDataset D t)).det ^ (-(1 / 2 : ℝ)) *
    Real.exp ((2 * σ_f ^ 2)⁻¹ * kernelNoiseQuad k σ_f (prefixDataset D t) (prefixDataset η t))

theorem gpSelfNormProcess_def {Z : Type*} (k : Z → Z → ℝ) (σ_f : ℝ) (D : ℕ → Z) (η : ℕ → ℝ)
    (t : ℕ) :
    gpSelfNormProcess k σ_f D η t =
      (infoGainMatrix k σ_f (prefixDataset D t)).det ^ (-(1 / 2 : ℝ)) *
        Real.exp ((2 * σ_f ^ 2)⁻¹ *
          kernelNoiseQuad k σ_f (prefixDataset D t) (prefixDataset η t)) := by rfl

@[simp, grind =]
theorem gpSelfNormProcess_zero {Z : Type*} (k : Z → Z → ℝ) (σ_f : ℝ) (D : ℕ → Z) (η : ℕ → ℝ) :
    gpSelfNormProcess k σ_f D η 0 = 1 := by simp [gpSelfNormProcess_def, infoGainMatrix_def]

/-- Strict positivity of `gpSelfNormProcess` whenever `IsCovarianceKernel k`. -/
theorem gpSelfNormProcess_pos {Z : Type*} {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    (σ_f : ℝ) (D : ℕ → Z) (η : ℕ → ℝ) (t : ℕ) : 0 < gpSelfNormProcess k σ_f D η t :=
  mul_pos (Real.rpow_pos_of_pos
    (lt_of_lt_of_le zero_lt_one (one_le_det_infoGainMatrix hk σ_f _)) _) (Real.exp_pos _)

/-- Nonnegativity of `gpSelfNormProcess` whenever `IsCovarianceKernel k`. -/
theorem gpSelfNormProcess_nonneg {Z : Type*} {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    (σ_f : ℝ) (D : ℕ → Z) (η : ℕ → ℝ) (t : ℕ) : 0 ≤ gpSelfNormProcess k σ_f D η t :=
  (gpSelfNormProcess_pos hk σ_f D η t).le

private lemma measurable_matrix_det {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    (M : Ω → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable[m] fun ω ↦ M ω i j) :
    Measurable[m] fun ω ↦ (M ω).det := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum _ fun σ _ ↦
    Measurable.const_mul (Finset.measurable_prod _ fun i _ ↦ hM (σ i) i) _

private lemma measurable_matrix_inv {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    (M : Ω → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable[m] fun ω ↦ M ω i j) :
    ∀ i j, Measurable[m] fun ω ↦ (M ω)⁻¹ i j := fun i j ↦ by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_apply]
  refine (measurable_matrix_det M hM).inv.mul (measurable_matrix_det _ fun r c ↦ ?_)
  by_cases hr : r = j <;> simp [hr, Matrix.updateRow_self, hM r c]

private noncomputable def gpStep (σ_f z₀ v m y : ℝ) : ℝ :=
  let s := σ_f ^ 2 + v; let a := v / s; let μ₀ := m / s
  z₀ * (1 - a) ^ (1 / 2 : ℝ) * Real.exp (-(σ_f ^ 2) * μ₀ ^ 2 / (2 * (1 - a))) *
    Real.exp (a * y ^ 2 / (2 * σ_f ^ 2) + μ₀ * y)

private lemma measurable_ofReal_gpStep (σ_f : ℝ) :
    Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (gpStep σ_f p.1.1 p.1.2.1 p.1.2.2 p.2)) :=
  let hs : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ σ_f ^ 2 + p.1.2.1) :=
    measurable_const.add measurable_fst.snd.fst
  let ha : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.1 / (σ_f ^ 2 + p.1.2.1)) :=
    measurable_fst.snd.fst.div hs
  let hμ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.2 / (σ_f ^ 2 + p.1.2.1)) :=
    measurable_fst.snd.snd.div hs
  ENNReal.continuous_ofReal.measurable.comp (((measurable_fst.fst.mul
    ((measurable_const.sub ha).pow_const _)).mul (((measurable_const.mul (hμ.pow_const 2)).div
    (measurable_const.mul (measurable_const.sub ha))).exp)).mul
    ((((ha.mul (measurable_snd.pow_const 2)).div_const _).add (hμ.mul measurable_snd)).exp))

private lemma gpSelfNormProcess_succ_eq {Z : Type*} {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : 0 < σ_f) (D : ℕ → Z) (η : ℕ → ℝ) (t : ℕ) :
    gpSelfNormProcess k σ_f D η (t + 1) =
      gpStep σ_f (gpSelfNormProcess k σ_f D η t)
        (gpPosteriorVar k σ_f (prefixDataset D t) (D t))
        (gpPosteriorMean k σ_f (prefixDataset D t) (prefixDataset η t) (D t)) (η t) := by
  let D_t := prefixDataset D t; let η_t := prefixDataset η t
  let v_t := gpPosteriorVar k σ_f D_t (D t); let m_t := gpPosteriorMean k σ_f D_t η_t (D t)
  let s_t := σ_f ^ 2 + v_t; let a_t := v_t / s_t; let μ₀ := m_t / s_t
  have hvar_nn := gpPosteriorVar_nonneg hk hσ.ne' D_t (D t)
  have hs_pos : 0 < s_t := by dsimp [s_t]; positivity
  have h1a_eq : 1 - a_t = σ_f ^ 2 / s_t := by dsimp [a_t, s_t]; rw [one_sub_div hs_pos.ne']; ring
  have h1a_pos : 0 < 1 - a_t := by rw [h1a_eq]; positivity
  have hdet_rpow : (infoGainMatrix k σ_f (prefixDataset D (t + 1))).det ^ (-(1 / 2 : ℝ)) =
      (infoGainMatrix k σ_f D_t).det ^ (-(1 / 2 : ℝ)) * (1 - a_t) ^ (1 / 2 : ℝ) := by
    have hdet_pos := lt_of_lt_of_le zero_lt_one (one_le_det_infoGainMatrix hk σ_f D_t)
    rw [det_infoGainMatrix_prefixDataset_succ hk hσ.ne' D t,
      show (infoGainMatrix k σ_f D_t).det * (1 + (σ_f ^ 2)⁻¹ * v_t) =
        (infoGainMatrix k σ_f D_t).det * (1 - a_t)⁻¹ by
        rw [h1a_eq, inv_div]; dsimp [s_t]; field_simp [hσ.ne'],
      Real.mul_rpow hdet_pos.le (by positivity), Real.rpow_neg (inv_nonneg.mpr h1a_pos.le),
      Real.inv_rpow h1a_pos.le, inv_inv]
  have hquad_eq : (2 * σ_f ^ 2)⁻¹ * kernelNoiseQuad k σ_f
        (prefixDataset D (t + 1)) (prefixDataset η (t + 1)) =
      (2 * σ_f ^ 2)⁻¹ * kernelNoiseQuad k σ_f D_t η_t + (-(σ_f ^ 2) * μ₀ ^ 2 / (2 * (1 - a_t))) +
        (a_t * (η t) ^ 2 / (2 * σ_f ^ 2) + μ₀ * η t) := by
    rw [show kernelNoiseQuad k σ_f (prefixDataset D (t + 1)) (prefixDataset η (t + 1)) =
        kernelNoiseQuad k σ_f D_t η_t + (v_t / s_t * (η t) ^ 2 +
          2 * σ_f ^ 2 * m_t / s_t * η t - σ_f ^ 2 * m_t ^ 2 / s_t) by
      linarith [kernelNoiseQuad_succ hk hσ.ne' D η t], h1a_eq]
    dsimp [a_t, μ₀]; field_simp [hσ.ne', hs_pos.ne']; ring
  rw [gpSelfNormProcess_def, gpSelfNormProcess_def, hdet_rpow, hquad_eq,
    Real.exp_add, Real.exp_add]; dsimp [gpStep]; ring

private lemma measurable_gpPrefix_aux {Ω Z : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {k : Z → Z → ℝ} (D : Ω → ℕ → Z) (η : Ω → ℕ → ℝ) (σ_f : ℝ)
    (hkD : ∀ t (i j : Fin (t + 1)), Measurable[ℱ t] fun ω ↦ k (D ω i.val) (D ω j.val))
    (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t) :
    (∀ t, Measurable[ℱ t] fun ω ↦ gpPosteriorVar k σ_f (prefixDataset (D ω) t) (D ω t)) ∧
      (∀ t, Measurable[ℱ t] fun ω ↦
        gpPosteriorMean k σ_f (prefixDataset (D ω) t) (prefixDataset (η ω) t) (D ω t)) ∧
      StronglyAdapted ℱ (fun t ω ↦ gpSelfNormProcess k σ_f (D ω) (η ω) t) := by
  have hk_prev : ∀ t (i j : Fin t), Measurable[ℱ t] fun ω ↦ k (D ω i.val) (D ω j.val)
    | 0, i, _ => Fin.elim0 i
    | s + 1, i, j => (hkD s i j).mono (ℱ.mono (Nat.le_succ s)) le_rfl
  have hGinv : ∀ t (i j : Fin t),
      Measurable[ℱ t] fun ω ↦ (gpNoiseMatrix k σ_f (prefixDataset (D ω) t))⁻¹ i j := fun t ↦
    measurable_matrix_inv _ fun i j ↦ by
      simp only [gpNoiseMatrix_apply, prefixDataset_apply]
      exact (hk_prev t i j).add measurable_const
  have hη_prev : ∀ t (i : Fin t), Measurable[ℱ t] fun ω ↦ η ω i.val :=
    fun t i ↦ (hη i.val).mono (ℱ.mono (Nat.succ_le_of_lt i.isLt)) le_rfl
  have hkvec : ∀ t (i : Fin t),
      Measurable[ℱ t] fun ω ↦ kernelVec k (prefixDataset (D ω) t) (D ω t) i := fun t i ↦ by
    simp only [kernelVec_apply, prefixDataset_apply]; exact hkD t ⟨t, Nat.lt_succ_self t⟩ i.castSucc
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ Measurable.stronglyMeasurable ?_⟩
  · simp only [gpPosteriorVar_def, dotProduct, Matrix.mulVec]
    exact (hkD t ⟨t, Nat.lt_succ_self t⟩ ⟨t, Nat.lt_succ_self t⟩).sub (Finset.measurable_sum _
      fun i _ ↦ (hkvec t i).mul (Finset.measurable_sum _ fun j _ ↦ (hGinv t i j).mul (hkvec t j)))
  · simp only [gpPosteriorMean_def, dotProduct, Matrix.mulVec, prefixDataset_apply]
    exact Finset.measurable_sum _ fun i _ ↦ (hkvec t i).mul
      (Finset.measurable_sum _ fun j _ ↦ (hGinv t i j).mul (hη_prev t j))
  · simp only [gpSelfNormProcess_def, kernelNoiseQuad_def, dotProduct, Matrix.mulVec,
      prefixDataset_apply]
    exact ((measurable_matrix_det _ fun i j ↦ by
        simp only [infoGainMatrix_apply, prefixDataset_apply]
        exact measurable_const.add (measurable_const.mul (hk_prev t i j))).pow_const _).mul
      ((measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
        (hη_prev t i).mul (hη_prev t i)).sub (measurable_const.mul (Finset.measurable_sum _
          fun i _ ↦ (hη_prev t i).mul (Finset.measurable_sum _ fun j _ ↦
            (hGinv t i j).mul (hη_prev t j)))))).exp)

private lemma hkD_of_measurable {Ω Z : Type*} [MeasurableSpace Z] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {k : Z → Z → ℝ} (hk_meas : Measurable (Function.uncurry k))
    {D : Ω → ℕ → Z} (hD : ∀ t, Measurable[ℱ t] fun ω ↦ D ω t) :
    ∀ t (i j : Fin (t + 1)), Measurable[ℱ t] fun ω ↦ k (D ω i.val) (D ω j.val) :=
  fun _ i j ↦ hk_meas.comp (((hD i.val).mono (ℱ.mono (Nat.lt_succ_iff.mp i.isLt)) le_rfl).prodMk
    ((hD j.val).mono (ℱ.mono (Nat.lt_succ_iff.mp j.isLt)) le_rfl))

/-- Strong adaptedness of `gpSelfNormProcess` for predictable query sequences `D` and adapted
observations `η`. -/
theorem stronglyAdapted_gpSelfNormProcess {Ω Z : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {k : Z → Z → ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (σ_f : ℝ) {D : Ω → ℕ → Z}
    (hD : ∀ t, Measurable[ℱ t] fun ω ↦ D ω t) {η : Ω → ℕ → ℝ}
    (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t) :
    StronglyAdapted ℱ (fun t ω ↦ gpSelfNormProcess k σ_f (D ω) (η ω) t) :=
  (measurable_gpPrefix_aux D η σ_f (hkD_of_measurable hk_meas hD) hη).2.2

private lemma supermartingale_of_setLIntegral_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hadp : StronglyAdapted ℱ Z) (hZ0 : ∀ ω, Z 0 ω = 1) (hZ_nn : ∀ t ω, 0 ≤ Z t ω)
    (hstep : ∀ t (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Z (t + 1) ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P) :
    Supermartingale Z ℱ P := by
  have hInt : ∀ t, Integrable (Z t) P ∧ ∫⁻ ω, ENNReal.ofReal (Z t ω) ∂P ≤ 1 := fun t ↦ by
    induction t with
    | zero => exact ⟨(funext hZ0 : Z 0 = _) ▸ integrable_const 1, by simp [hZ0]⟩
    | succ t ih =>
      have hlin1 : ∫⁻ ω, ENNReal.ofReal (Z (t + 1) ω) ∂P ≤ 1 :=
        (Measure.restrict_univ (μ := P) ▸ hstep t Set.univ MeasurableSet.univ).trans ih.2
      exact ⟨⟨((hadp (t + 1)).mono (ℱ.le (t + 1))).aestronglyMeasurable, by
        simpa only [HasFiniteIntegral, fun ω ↦ Real.eNorm_of_nonneg (hZ_nn (t + 1) ω)] using
          hlin1.trans_lt ENNReal.one_lt_top⟩, hlin1⟩
  refine supermartingale_nat hadp (fun t ↦ (hInt t).1) fun t ↦ ae_le_of_ae_le_trim
    (ae_le_of_forall_setIntegral_le (integrable_condExp.trim (ℱ.le t) stronglyMeasurable_condExp)
      ((hInt t).1.trim (ℱ.le t) (hadp t)) fun A hA _ ↦ ?_)
  rw [← setIntegral_trim (ℱ.le t) stronglyMeasurable_condExp hA,
    setIntegral_condExp (ℱ.le t) (hInt (t + 1)).1 hA, ← setIntegral_trim (ℱ.le t) (hadp t) hA,
    ← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (ℱ.le t A hA) fun ω _ ↦ hZ_nn t ω),
    ofReal_integral_eq_lintegral_ofReal (hInt (t + 1)).1.integrableOn (.of_forall (hZ_nn _)),
    ofReal_integral_eq_lintegral_ofReal (hInt t).1.integrableOn (.of_forall (hZ_nn t))]
  exact hstep t A hA

private lemma gpSelfNorm_fiber_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Y : Ω → ℝ} (hY_m : AEMeasurable Y ν) {σ_f : ℝ}
    (hY : HasSubgaussianMGF Y ⟨σ_f ^ 2, sq_nonneg σ_f⟩ ν) (hσ : 0 < σ_f)
    {z₀ v : ℝ} (hz₀ : 0 ≤ z₀) (hv : 0 ≤ v) (m : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (gpStep σ_f z₀ v m (Y ω)) ∂ν ≤ ENNReal.ofReal z₀ := by
  let s := σ_f ^ 2 + v; let a := v / s; let μ₀ := m / s
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have ha0 : 0 ≤ a := div_nonneg hv hs_pos.le
  have ha1 : a < 1 := by dsimp [a, s]; rw [div_lt_one hs_pos]; linarith [sq_pos_of_ne_zero hσ.ne']
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let c₀ : ℝ := z₀ * (1 - a) ^ (1 / 2 : ℝ) * Real.exp (-(σ_f ^ 2) * μ₀ ^ 2 / (2 * (1 - a)))
  have hc₀ : 0 ≤ c₀ := mul_nonneg (mul_nonneg hz₀ (Real.rpow_nonneg h1a.le _)) (Real.exp_pos _).le
  change ∫⁻ ω, ENNReal.ofReal (c₀ * Real.exp (a * (Y ω) ^ 2 / (2 * σ_f ^ 2) + μ₀ * Y ω)) ∂ν ≤ _
  simp_rw [ENNReal.ofReal_mul hc₀]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left
    (lintegral_exp_quad_le_of_hasSubgaussianMGF hY_m hY ha0 ha1 μ₀) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc₀]; congr 1
  dsimp [c₀]
  change z₀ * (1 - a) ^ (1 / 2 : ℝ) * Real.exp (-(σ_f ^ 2) * μ₀ ^ 2 / (2 * (1 - a))) *
      ((1 - a)⁻¹ ^ (1 / 2 : ℝ) * Real.exp (σ_f ^ 2 * μ₀ ^ 2 / (2 * (1 - a)))) = z₀
  rw [mul_assoc (z₀ * _), mul_left_comm (Real.exp _), ← Real.exp_add,
    show -(σ_f ^ 2) * μ₀ ^ 2 / (2 * (1 - a)) + σ_f ^ 2 * μ₀ ^ 2 / (2 * (1 - a)) = 0 by ring,
    Real.exp_zero, mul_one, mul_assoc z₀, Real.inv_rpow h1a.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos h1a _).ne', mul_one]

private lemma supermartingale_gpSelfNormProcess_of_cond_ker {Ω Z : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f : ℝ} (hσ : 0 < σ_f)
    (D : Ω → ℕ → Z) (η : Ω → ℕ → ℝ)
    (hkD : ∀ t (i j : Fin (t + 1)), Measurable[ℱ t] fun ω ↦ k (D ω i.val) (D ω j.val))
    (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t)
    (hsubG : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (fun ω ↦ η ω t)
      ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P) :
    Supermartingale (fun t ω ↦ gpSelfNormProcess k σ_f (D ω) (η ω) t) ℱ P := by
  obtain ⟨hv_m, hm_m, hadp⟩ := measurable_gpPrefix_aux D η σ_f hkD hη
  refine supermartingale_of_setLIntegral_step hadp (fun _ ↦ gpSelfNormProcess_zero _ _ _ _)
    (fun t _ ↦ gpSelfNormProcess_nonneg hk σ_f _ _ t) fun t A hA ↦ ?_
  let g : Ω → ℝ × ℝ × ℝ := fun ω ↦ (gpSelfNormProcess k σ_f (D ω) (η ω) t,
    gpPosteriorVar k σ_f (prefixDataset (D ω) t) (D ω t),
    gpPosteriorMean k σ_f (prefixDataset (D ω) t) (prefixDataset (η ω) t) (D ω t))
  have hg_m : Measurable[ℱ t] g := (hadp t).measurable.prodMk ((hv_m t).prodMk (hm_m t))
  have hη_mΩ : Measurable fun ω ↦ η ω t := (hη t).mono (ℱ.le (t + 1)) le_rfl
  let Φ : Ω → Ω → ENNReal := fun ω' ω ↦
    A.indicator (fun _ ↦ ENNReal.ofReal (gpStep σ_f (g ω').1 (g ω').2.1 (g ω').2.2 (η ω t))) ω'
  let hfst : @Measurable (Ω × Ω) Ω ((ℱ t).prod mΩ) (ℱ t) Prod.fst := measurable_fst
  let hsnd : @Measurable (Ω × Ω) Ω ((ℱ t).prod mΩ) mΩ Prod.snd := measurable_snd
  have hΦ_meas : @Measurable (Ω × Ω) ENNReal ((ℱ t).prod mΩ) inferInstance (Function.uncurry Φ) :=
    ((measurable_ofReal_gpStep σ_f).comp ((hg_m.comp hfst).prodMk (hη_mΩ.comp hsnd))).indicator
      (hfst hA)
  have hlhs : ∫⁻ p : Ω × Ω, Function.uncurry Φ p ∂((P.trim (ℱ.le t)) ⊗ₘ condExpKernel P (ℱ t)) =
      ∫⁻ ω in A, ENNReal.ofReal (gpSelfNormProcess k σ_f (D ω) (η ω) (t + 1)) ∂P := by
    have hdiag : Measurable[mΩ, (ℱ t).prod mΩ] (Function.diag : Ω → Ω × Ω) :=
      (measurable_id.mono (ℱ.le t) le_rfl).prodMk measurable_id
    rw [compProd_trim_condExpKernel (ℱ.le t), @lintegral_map _ _ _ ((ℱ t).prod mΩ) _ _ _ hΦ_meas
        hdiag, ← lintegral_indicator (ℱ.le t A hA)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · simp only [Function.uncurry_apply_pair, Function.diag_apply, Φ, Set.indicator_of_mem hω, g]
      rw [← gpSelfNormProcess_succ_eq hk hσ (D ω) (η ω) t]
    · simp [Φ, hω]
  have hrhs_ae : ∀ᵐ ω' ∂(P.trim (ℱ.le t)), ∫⁻ ω, Φ ω' ω ∂(condExpKernel P (ℱ t) ω') ≤
      A.indicator (fun ω' ↦ ENNReal.ofReal (gpSelfNormProcess k σ_f (D ω') (η ω') t)) ω' := by
    filter_upwards [(hsubG t).ae_forall_integrable_exp_mul.and (hsubG t).mgf_le] with ω' hsub_ω'
    by_cases hω' : ω' ∈ A
    · simp only [Φ, Set.indicator_of_mem hω']
      exact gpSelfNorm_fiber_bound hη_mΩ.aemeasurable ⟨hsub_ω'.1, hsub_ω'.2⟩ hσ
        (gpSelfNormProcess_nonneg hk σ_f _ _ t) (gpPosteriorVar_nonneg hk hσ.ne' _ _) (g ω').2.2
    · simp [Φ, hω']
  rw [← hlhs, @Measure.lintegral_compProd _ _ (ℱ t) mΩ _ _ _ _ _ hΦ_meas]
  refine (lintegral_mono_ae hrhs_ae).trans_eq ?_
  rw [lintegral_indicator hA]
  exact setLIntegral_trim (ℱ.le t) (ENNReal.continuous_ofReal.measurable.comp (hadp t).measurable)
    hA

/-- Supermartingale property of `gpSelfNormProcess` under conditionally `σ_f²`-sub-Gaussian noise
and predictable queries `D`. -/
theorem supermartingale_gpSelfNormProcess_of_hasCondSubgaussianMGF {Ω Z : Type*}
    [MeasurableSpace Z] [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    (hk_meas : Measurable (Function.uncurry k)) {σ_f : ℝ} (hσ : 0 < σ_f) (D : Ω → ℕ → Z)
    (hD : ∀ t, Measurable[ℱ t] fun ω ↦ D ω t) (η : Ω → ℕ → ℝ)
    (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t)
    (hsubG : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (fun ω ↦ η ω t)
      ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P) :
    Supermartingale (fun t ω ↦ gpSelfNormProcess k σ_f (D ω) (η ω) t) ℱ P :=
  supermartingale_gpSelfNormProcess_of_cond_ker hk hσ D η (hkD_of_measurable hk_meas hD) hη hsubG

private lemma supermartingale_gpSelfNormProcess_of_indep_ker {Ω Z : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {k : Z → Z → ℝ}
    (hk : IsCovarianceKernel k) {σ_f : ℝ} (hσ : 0 < σ_f) (D : Ω → ℕ → Z) (η : Ω → ℕ → ℝ)
    (hkD : ∀ t (i j : Fin (t + 1)), Measurable[ℱ t] fun ω ↦ k (D ω i.val) (D ω j.val))
    (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t)
    (hindep : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ η ω t) inferInstance) (ℱ t) P)
    (hsubG : ∀ t, HasSubgaussianMGF (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P) :
    Supermartingale (fun t ω ↦ gpSelfNormProcess k σ_f (D ω) (η ω) t) ℱ P := by
  obtain ⟨hv_m, hm_m, hadp⟩ := measurable_gpPrefix_aux D η σ_f hkD hη
  refine supermartingale_of_setLIntegral_step hadp (fun _ ↦ gpSelfNormProcess_zero _ _ _ _)
    (fun t _ ↦ gpSelfNormProcess_nonneg hk σ_f _ _ t) fun t A hA ↦ ?_
  let X : Ω → ℝ × ℝ × ℝ := fun ω ↦ (gpSelfNormProcess k σ_f (D ω) (η ω) t,
    gpPosteriorVar k σ_f (prefixDataset (D ω) t) (D ω t),
    gpPosteriorMean k σ_f (prefixDataset (D ω) t) (prefixDataset (η ω) t) (D ω t))
  have hX_meas : Measurable[ℱ t] X := (hadp t).measurable.prodMk ((hv_m t).prodMk (hm_m t))
  have hY_meas : Measurable (fun ω ↦ η ω t) := (hη t).mono (ℱ.le (t + 1)) le_rfl
  let stepFn : (ℝ × ℝ × ℝ) × ℝ → ENNReal := fun p ↦
    if 0 ≤ p.1.1 ∧ 0 ≤ p.1.2.1 then ENNReal.ofReal (gpStep σ_f p.1.1 p.1.2.1 p.1.2.2 p.2) else 0
  have hstep_meas : Measurable stepFn := Measurable.ite
    ((measurableSet_le measurable_const measurable_fst.fst).inter
      (measurableSet_le measurable_const measurable_fst.snd.fst))
    (measurable_ofReal_gpStep σ_f) measurable_const
  have hpt : (fun ω ↦ ENNReal.ofReal (gpSelfNormProcess k σ_f (D ω) (η ω) (t + 1))) =
      fun ω ↦ stepFn (X ω, η ω t) := funext fun ω ↦ by
    dsimp [stepFn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨gpSelfNormProcess_nonneg hk σ_f _ _ t,
      gpPosteriorVar_nonneg hk hσ.ne' _ _⟩ h]
    exact congrArg ENNReal.ofReal (gpSelfNormProcess_succ_eq hk hσ (D ω) (η ω) t)
  rw [hpt, ← lintegral_map hstep_meas ((hX_meas.mono (ℱ.le t) le_rfl).prodMk hY_meas),
    TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (ℱ.le t) hX_meas hY_meas
      (hindep t) hA, lintegral_prod _ hstep_meas.aemeasurable]
  refine (lintegral_mono fun x ↦ ?_).trans_eq (lintegral_map (f := fun p : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal p.1) (ENNReal.continuous_ofReal.measurable.comp measurable_fst)
    (hX_meas.mono (ℱ.le t) le_rfl))
  by_cases hx : 0 ≤ x.1 ∧ 0 ≤ x.2.1
  · simp_rw [stepFn, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    exact gpSelfNorm_fiber_bound measurable_id.aemeasurable
      ((HasSubgaussianMGF.id_map_iff hY_meas.aemeasurable).mpr (hsubG t)) hσ hx.1 hx.2 x.2.2
  · simp [stepFn, hx]

/-- Supermartingale property of `gpSelfNormProcess` under independent `σ_f²`-sub-Gaussian noise
and predictable queries `D` (without requiring `StandardBorelSpace Ω`). -/
theorem supermartingale_gpSelfNormProcess_of_indep {Ω Z : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (hk_meas : Measurable (Function.uncurry k))
    {σ_f : ℝ} (hσ : 0 < σ_f) (D : Ω → ℕ → Z) (hD : ∀ t, Measurable[ℱ t] fun ω ↦ D ω t)
    (η : Ω → ℕ → ℝ) (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t)
    (hindep : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ η ω t) inferInstance) (ℱ t) P)
    (hsubG : ∀ t, HasSubgaussianMGF (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P) :
    Supermartingale (fun t ω ↦ gpSelfNormProcess k σ_f (D ω) (η ω) t) ℱ P :=
  supermartingale_gpSelfNormProcess_of_indep_ker hk hσ D η (hkD_of_measurable hk_meas hD) hη
    hindep hsubG

private lemma anytime_bad_event_le_of_supermartingale {Ω Z : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {k : Z → Z → ℝ}
    (hk : IsCovarianceKernel k) {σ_f : ℝ} (hσ : 0 < σ_f) (D : Ω → ℕ → Z) (η : Ω → ℕ → ℝ)
    (hsm : Supermartingale (fun t ω ↦ gpSelfNormProcess k σ_f (D ω) (η ω) t) ℱ P)
    {f : Z → ℝ} {B_f : ℝ} (hf : IsRKHSBounded k f B_f) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ t : ℕ, ∃ z : Z,
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
        gpPosteriorStd k σ_f (prefixDataset (D ω) t) z <
      |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
          (fun i ↦ f (D ω i.val) + η ω i.val) z - f z|} ≤ δ ∧
    ENNReal.ofReal (1 - δ) ≤ P {ω | ∀ t : ℕ, ∀ z : Z,
      |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
          (fun i ↦ f (D ω i.val) + η ω i.val) z - f z| ≤
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
        gpPosteriorStd k σ_f (prefixDataset (D ω) t) z} := by
  have hB_nn : 0 ≤ B_f := (isRKHSBounded_iff.mp hf).1
  let bad : Set Ω := {ω | ∃ t : ℕ, ∃ z : Z,
    Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
      gpPosteriorStd k σ_f (prefixDataset (D ω) t) z <
    |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
        (fun i ↦ f (D ω i.val) + η ω i.val) z - f z|}
  have hville : P.real bad ≤ δ := (measureReal_mono (by
    rintro ω ⟨t, z, hlt⟩; refine ⟨t, ?_⟩
    let D' := prefixDataset (D ω) t; let η' := prefixDataset (η ω) t
    have hdet := abs_gpPosteriorMean_sub_le_kernelNoiseQuad hk hσ D' hf η' z
    simp only [D', η', prefixDataset_apply] at hdet
    have hq_lt : datasetInfoGain k σ_f D' + 2 * Real.log (1 / δ) <
        (σ_f ^ 2)⁻¹ * kernelNoiseQuad k σ_f D' η' := by
      by_contra hle; push Not at hle
      have hrad : B_f + Real.sqrt ((σ_f ^ 2)⁻¹ * kernelNoiseQuad k σ_f D' η') ≤
          Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f D') δ) := by
        rw [sqrt_repairedBetaParam_eq hB_nn]; linarith [Real.sqrt_le_sqrt hle]
      linarith [hdet.trans (mul_le_mul_of_nonneg_right hrad (gpPosteriorStd_nonneg k σ_f _ z))]
    rw [gpSelfNormProcess_def, Real.rpow_def_of_pos
        (lt_of_lt_of_le zero_lt_one (one_le_det_infoGainMatrix hk σ_f _)), ← datasetInfoGain_def,
      ← Real.exp_add, ← Real.exp_log (div_pos one_pos hδ), mul_inv]
    exact Real.exp_le_exp.mpr (by dsimp [D', η'] at hq_lt; linarith))).trans
    ((hsm.measureReal_exists_ge_le_inv (fun t ↦ Eventually.of_forall fun ω ↦
      gpSelfNormProcess_nonneg hk σ_f _ _ t) (by simp) (div_pos one_pos hδ)).trans_eq
      (one_div_one_div δ))
  refine ⟨hville, ?_⟩
  suffices h : ENNReal.ofReal (1 - δ) ≤ P badᶜ by convert h using 2; ext ω; simp [bad]
  have h1 : (1 : ℝ) ≤ P.real bad + (P badᶜ).toReal := by
    rw [measureReal_def, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
      (by rw [← measure_univ (μ := P), ← Set.union_compl_self bad]; exact measure_union_le _ _)
  simpa only [ENNReal.ofReal_toReal (measure_ne_top P badᶜ)] using
    ENNReal.ofReal_le_ofReal (by linarith : 1 - δ ≤ (P badᶜ).toReal)

/-- **Anytime self-normalized GP-RKHS martingale confidence bound** for
conditionally `σ_f²`-sub-Gaussian noise and adaptive predictable queries `D`. -/
theorem anytime_gp_confidence_bound_condSubgaussian {Ω Z : Type*} [MeasurableSpace Z]
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    (hk_meas : Measurable (Function.uncurry k)) {σ_f : ℝ} (hσ : 0 < σ_f) (D : Ω → ℕ → Z)
    (hD : ∀ t, Measurable[ℱ t] fun ω ↦ D ω t) (η : Ω → ℕ → ℝ)
    (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t)
    (hsubG : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (fun ω ↦ η ω t)
      ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P)
    {f : Z → ℝ} {B_f : ℝ} (hf : IsRKHSBounded k f B_f) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ t : ℕ, ∃ z : Z,
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
        gpPosteriorStd k σ_f (prefixDataset (D ω) t) z <
      |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
          (fun i ↦ f (D ω i.val) + η ω i.val) z - f z|} ≤ δ ∧
    ENNReal.ofReal (1 - δ) ≤ P {ω | ∀ t : ℕ, ∀ z : Z,
      |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
          (fun i ↦ f (D ω i.val) + η ω i.val) z - f z| ≤
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
        gpPosteriorStd k σ_f (prefixDataset (D ω) t) z} :=
  anytime_bad_event_le_of_supermartingale hk hσ D η
    (supermartingale_gpSelfNormProcess_of_hasCondSubgaussianMGF hk hk_meas hσ D hD η hη hsubG)
    hf hδ

/-- **Anytime GP-RKHS confidence bound in terms of `maxInfoGain`** when `∀ z, k z z ≤ 1`. -/
theorem anytime_gp_confidence_bound_condSubgaussian_maxInfoGain {Ω Z : Type*} [MeasurableSpace Z]
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (hdiag : ∀ z, k z z ≤ 1)
    (hk_meas : Measurable (Function.uncurry k)) {σ_f : ℝ} (hσ : 0 < σ_f) (D : Ω → ℕ → Z)
    (hD : ∀ t, Measurable[ℱ t] fun ω ↦ D ω t) (η : Ω → ℕ → ℝ)
    (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t)
    (hsubG : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (fun ω ↦ η ω t)
      ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P)
    {f : Z → ℝ} {B_f : ℝ} (hf : IsRKHSBounded k f B_f) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | ∀ t ≥ 1, ∀ z : Z,
      |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
          (fun i ↦ f (D ω i.val) + η ω i.val) z - f z| ≤
      Real.sqrt (repairedBetaParam B_f (maxInfoGain k σ_f t) δ) *
        gpPosteriorStd k σ_f (prefixDataset (D ω) t) z} :=
  (anytime_gp_confidence_bound_condSubgaussian hk hk_meas hσ D hD η hη hsubG hf hδ).2.trans
    (measure_mono fun _ hω t _ z ↦ (hω t z).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (repairedBetaParam_mono (isRKHSBounded_iff.mp hf).1
        (datasetInfoGain_le_maxInfoGain hk σ_f hdiag _))) (gpPosteriorStd_nonneg k σ_f _ z)))

/-- **Anytime GP-RKHS confidence bound for conditionally centered bounded noise**
`η ω t ∈ [-σ_f, σ_f]`. -/
theorem anytime_gp_confidence_bound_bounded_noise {Ω Z : Type*} [MeasurableSpace Z]
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    (hk_meas : Measurable (Function.uncurry k)) {σ_f : ℝ} (hσ : 0 < σ_f) (D : Ω → ℕ → Z)
    (hD : ∀ t, Measurable[ℱ t] fun ω ↦ D ω t) (η : Ω → ℕ → ℝ)
    (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t)
    (hbound : ∀ t, ∀ᵐ ω ∂P, η ω t ∈ Set.Icc (-σ_f) σ_f)
    (hmean : ∀ t, P[fun ω ↦ η ω t | ℱ t] =ᵐ[P] 0)
    {f : Z → ℝ} {B_f : ℝ} (hf : IsRKHSBounded k f B_f) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | ∀ t : ℕ, ∀ z : Z,
      |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
          (fun i ↦ f (D ω i.val) + η ω i.val) z - f z| ≤
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
        gpPosteriorStd k σ_f (prefixDataset (D ω) t) z} := by
  have hc_eq : (‖σ_f - (-σ_f)‖₊ / 2) ^ 2 = (⟨σ_f ^ 2, sq_nonneg σ_f⟩ : ℝ≥0) := Subtype.ext <| by
    change ((‖σ_f - (-σ_f)‖₊ : ℝ) / 2) ^ 2 = σ_f ^ 2
    rw [coe_nnNorm, Real.norm_of_nonneg (by linarith)]; ring
  refine (anytime_gp_confidence_bound_condSubgaussian hk hk_meas hσ D hD η hη (fun t ↦ ?_) hf hδ).2
  rw [← hc_eq]
  exact TauCeti.Probability.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero (ℱ.le t)
    ((hη t).mono (ℱ.le (t + 1)) le_rfl) (hbound t) (hmean t)

private noncomputable def predFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (η : Ω → ℕ → ℝ)
    (hη : ∀ t, StronglyMeasurable fun ω ↦ η ω t) : Filtration ℕ mΩ where
  seq | 0 => ⊥ | t + 1 => Filtration.natural (fun i ω ↦ η ω i) hη t
  mono' | 0, _, _ => bot_le
        | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
        | _ + 1, _ + 1, h => (Filtration.natural _ hη).mono (Nat.succ_le_succ_iff.mp h)
  le' | 0 => bot_le | t + 1 => (Filtration.natural _ hη).le t

/-- **Anytime GP-RKHS confidence bound for independent centered Gaussian noise**
`η_t ~ N(0, σ_f²)` along any trajectory `D : ℕ → Z`. -/
theorem anytime_gp_confidence_bound_gaussian {Ω Z : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : 0 < σ_f) (D : ℕ → Z) (η : Ω → ℕ → ℝ)
    (hη : ∀ t, Measurable fun ω ↦ η ω t) (hindep : iIndepFun (fun t ω ↦ η ω t) P)
    (hlaw : ∀ t, HasLaw (fun ω ↦ η ω t) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg σ_f⟩) P)
    {f : Z → ℝ} {B_f : ℝ} (hf : IsRKHSBounded k f B_f) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | ∀ t : ℕ, ∀ z : Z,
      |gpPosteriorMean k σ_f (prefixDataset D t) (fun i ↦ f (D i.val) + η ω i.val) z - f z| ≤
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset D t)) δ) *
        gpPosteriorStd k σ_f (prefixDataset D t) z} := by
  have hη_sm : ∀ t, StronglyMeasurable fun ω ↦ η ω t := fun t ↦ (hη t).stronglyMeasurable
  let ℱ := predFiltration η hη_sm
  exact (anytime_bad_event_le_of_supermartingale hk hσ (fun _ ↦ D) η
    (supermartingale_gpSelfNormProcess_of_indep_ker (ℱ := ℱ) hk hσ (fun _ ↦ D) η
      (fun _ _ _ ↦ measurable_const)
      (fun t ↦ (Filtration.stronglyAdapted_natural hη_sm t).measurable)
      (fun | 0 => indep_bot_right _
           | s + 1 => hindep.indep_comap_natural_of_lt hη_sm (Nat.lt_succ_self s))
      fun t ↦ (hlaw t).hasSubgaussianMGF_gaussianReal_zero) hf hδ).2

/-- **Rademacher counterexample recovery**: at `T = 1`, `δ = exp (-1 / 10)`, `B_f = 0`, `σ_f = 1`,
`k ≡ 1`, `|η₀| ≤ 1`, `repairedBetaParam` encloses the estimation error `1 / 2`. -/
theorem repairedBetaParam_passes_rademacher_witness :
    let δ : ℝ := Real.exp (-1 / 10)
    δ ∈ Set.Ioo 0 1 ∧
      1 / 2 ≤ Real.sqrt (repairedBetaParam 0 (Real.log 2) δ) * (1 / Real.sqrt 2) ∧
      ∃ (k : Unit → Unit → ℝ) (f : Unit → ℝ) (D : Fin 1 → Unit),
        IsCovarianceKernel k ∧ IsRKHSBounded k f 0 ∧
        maxInfoGain k 1 1 = Real.log 2 ∧ gpPosteriorStd k 1 D () = 1 / Real.sqrt 2 ∧
        ∀ η₀ ∈ ({-1, 1} : Set ℝ),
          |gpPosteriorMean k 1 D (fun _ ↦ η₀) () - f ()| ≤
            Real.sqrt (repairedBetaParam 0 (maxInfoGain k 1 1) δ) * gpPosteriorStd k 1 D () := by
  let δ : ℝ := Real.exp (-1 / 10)
  have hδ : δ ∈ Set.Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hbound : 1 / 2 ≤ Real.sqrt (repairedBetaParam 0 (Real.log 2) δ) * (1 / Real.sqrt 2) := by
    rw [sqrt_repairedBetaParam_eq le_rfl, zero_add]
    have hsq := Real.sqrt_le_sqrt (by
      linarith [Real.log_pos ((one_lt_div hδ.1).mpr hδ.2), (Real.lt_log_iff_exp_lt zero_lt_two).mpr
        (by rw [← inv_inv (Real.exp (1 / 2 : ℝ)), ← Real.exp_neg]
            exact inv_lt_of_inv_lt₀ (by positivity)
              (by linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]))] :
      1 / 2 ≤ Real.log 2 + 2 * Real.log (1 / δ))
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 1 / Real.sqrt 2)
    rwa [one_div_mul_one_div, ← Real.sqrt_mul zero_le_two, Real.sqrt_mul_self zero_le_two] at hmul
  obtain ⟨k, f, D, _, hk, hf, _, hmig, hstd, _, hpt⟩ := counterexample_lemma10_small_log_rademacher
  exact ⟨hδ, hbound, k, f, D, hk, hf, hmig, hstd,
    fun η₀ hη₀ ↦ by rw [(hpt η₀ hη₀).2.1, hmig, hstd]; exact hbound⟩

/-- Nontrivial joint witness on `Bool` instantiating `anytime_gp_confidence_bound_bounded_noise`
with `f ≠ 0`, nonzero bounded Rademacher noise, adaptive `D`, and `0 < ENNReal.ofReal (1 - δ)`. -/
theorem exists_nontrivial_anytime_gp_confidence_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (k : Bool → Bool → ℝ) (D : Bool → ℕ → Bool) (η : Bool → ℕ → ℝ) (f : Bool → ℝ),
      IsCovarianceKernel k ∧ IsRKHSBounded k f 1 ∧ f ≠ 0 ∧ (∃ ω, η ω 0 ≠ 0) ∧
      (∀ t, Measurable[ℱ t] fun ω ↦ D ω t) ∧ (∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t) ∧
      (∀ t, ∀ᵐ ω ∂P, η ω t ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t, P[fun ω ↦ η ω t | ℱ t] =ᵐ[P] 0) ∧
      0 < ENNReal.ofReal (1 - (1 / 2 : ℝ)) ∧
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤ P {ω | ∀ t : ℕ, ∀ z : Bool,
        |gpPosteriorMean k 1 (prefixDataset (D ω) t)
            (fun i ↦ f (D ω i.val) + η ω i.val) z - f z| ≤
        Real.sqrt (repairedBetaParam 1 (datasetInfoGain k 1 (prefixDataset (D ω) t)) (1 / 2)) *
          gpPosteriorStd k 1 (prefixDataset (D ω) t) z} := by
  let P : Measure Bool := (2⁻¹ : ENNReal) • Measure.count
  have : IsProbabilityMeasure P := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_apply_finite _ Set.finite_univ]
    simp [ENNReal.inv_mul_cancel two_ne_zero (by simp)]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun t ↦ if t = 0 then ⊥ else ⊤,
     fun s t hst ↦ by by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp_all,
     fun _ _ _ ↦ .of_discrete⟩
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let k : Bool → Bool → ℝ := fun b₁ b₂ ↦ ⟪φ b₁, φ b₂⟫_ℝ
  have hf : IsRKHSBounded k φ 1 := isRKHSBounded_iff.mpr ⟨zero_le_one, fun m z c ↦ by
    simp only [one_mul, k, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)⟩
  let D : Bool → ℕ → Bool := fun ω t ↦ if t = 0 then true else ω
  let η : Bool → ℕ → ℝ := fun ω t ↦ if t = 0 then (if ω then 1 else -1) else 0
  have hD : ∀ t, Measurable[ℱ t] fun ω ↦ D ω t
    | 0 => by simp [D]
    | s + 1 => by rw [show ℱ (s + 1) = ⊤ by simp [ℱ]]; exact fun _ _ ↦ trivial
  have hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t := fun t ↦ by
    rw [show ℱ (t + 1) = ⊤ by simp [ℱ]]; exact fun _ _ ↦ trivial
  have hbound : ∀ t, ∀ᵐ ω ∂P, η ω t ∈ Set.Icc (-1 : ℝ) 1 :=
    fun t ↦ Eventually.of_forall fun ω ↦ by cases t <;> cases ω <;> simp [η]
  have hmean : ∀ t, P[fun ω ↦ η ω t | ℱ t] =ᵐ[P] 0
    | 0 => by rw [show ℱ 0 = ⊥ by simp [ℱ], condExp_bot]; simp [P, η, integral_fintype]; rfl
    | s + 1 => by rw [show (fun ω ↦ η ω (s + 1)) = 0 by ext ω; simp [η], condExp_zero]
  exact ⟨P, inferInstance, ℱ, k, D, η, φ, isCovarianceKernel_inner φ, hf,
    fun h ↦ by simpa [φ] using congrFun h true, ⟨true, by simp [η]⟩, hD, hη, hbound, hmean,
    ENNReal.ofReal_pos.mpr (by norm_num),
    anytime_gp_confidence_bound_bounded_noise (isCovarianceKernel_inner φ)
      (measurable_of_countable _) zero_lt_one D hD η hη hbound hmean hf (by norm_num)⟩

end SubgaussianVille

end Papers.arxiv_2203_02128
