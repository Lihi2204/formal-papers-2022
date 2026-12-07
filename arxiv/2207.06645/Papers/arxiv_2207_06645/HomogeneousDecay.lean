module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam
   Swarup Mondal, "Estimates for the nonlinear viscoelastic damped wave equation on compact Lie
   groups", arXiv:2207.06645v3, https://arxiv.org/abs/2207.06645v3, DOI:
   https://doi.org/10.1017/prm.2023.38. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2207_06645.HomogeneousWave
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Decay Estimates and $L^1(G)$–$L^2(G)$ Non-Improvement for the Homogeneous Wave Equation

This module formalizes Theorem 1.1 (`\label{thm1}`, `\eqref{eq2}`–`\eqref{eq5}`), Remark 1.2,
Section 4 (`\label{sec5}`), and Remark 1.3 of `arXiv:2207.06645` for the homogeneous viscoelastic
damped wave equation on a compact Lie group $G$:

1. **Theorem 1.1 (`\label{thm1}`, `\eqref{eq2}`–`\eqref{eq5}`)**: uniform $L^2(G)$ estimates
   for $u(t)$, $(-\mathcal{L})^{1/2} u(t)$, $\partial_t u(t)$, and
   $\partial_t (-\mathcal{L})^{1/2} u(t)$ across the spectral regions
   $\mathcal{R}_1$–$\mathcal{R}_4$.
2. **Remark 1.2**: exact identity $\|\partial_t (-\mathcal{L})^{1/2} u(0)\|_{L^2(G)} =
   \|(-\mathcal{L})^{1/2} u_1\|_{L^2(G)}$, explaining why $u_1 \in H_{\mathcal{L}}^1(G)$ removes
   the $t = 0$ singularity in `\eqref{eq5}`.
3. **Section 4 (`\label{sec5}`) & Remark 1.3**: exponential decay on the orthogonal complement
   of the zero-eigenvalue subspace $\mathcal{R}_1$, $L^1(G)$–$\ell^\infty(\widehat{G})$ bound on
   $\mathcal{R}_1$, and proof that no positive $(1 + t)^{-\alpha}$ decay rate can hold in general
   even for $u_0, u_1 \in L^1(G) \cap H_{\mathcal{L}}^1(G)$.

## Main declarations

* `homogeneous_wave_L2_estimates` (**Theorem 1.1**, `\label{thm1}`, `\eqref{eq2}`–`\eqref{eq5}`).
* `norm_fractionalLaplacianSqrt_homogeneousWaveDeriv_zero` (**Remark 1.2**).
* `homogeneous_wave_L1_regionOne_bound`, `no_L1_L2_decay_improvement` (**Section 4**,
  `\label{sec5}`, **Remark 1.3**).

## Source correspondence

* Section 1.2 (`\label{thm1}`, `\eqref{eq2}`–`\eqref{eq5}`, Remarks 1.2 & 1.3).
* Section 3 (`\label{sec4}`, `\eqref{eq66}`–`\eqref{eqnewww}`).
* Section 4 (`\label{sec5}`).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2207_06645

/-! ### 3. Theorem 1.1 (`\label{thm1}`, `\eqref{eq2}`–`\eqref{eq5}`) and Remark 1.2 -/

section HomogeneousDecayTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

private lemma sq_hilbertSchmidtNorm_eq_sum_basis {d : ℕ}
    (e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    T.hilbertSchmidtNorm ^ 2 =
      ∑ j : Fin d, ∑ k : Fin d, ‖⟪e j, T (e k)⟫_ℂ‖ ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm e.toHilbertBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq e e,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_comm]
  rfl

private lemma hilbertSchmidtNorm_add_le_of_basis {d : ℕ}
    (e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (S T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    (S + T).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm + T.hilbertSchmidtNorm := by
  let u : EuclideanSpace ℂ (Fin d × Fin d) :=
    WithLp.toLp 2 fun p : Fin d × Fin d ↦ ⟪e p.1, S (e p.2)⟫_ℂ
  let v : EuclideanSpace ℂ (Fin d × Fin d) :=
    WithLp.toLp 2 fun p : Fin d × Fin d ↦ ⟪e p.1, T (e p.2)⟫_ℂ
  have hu : ‖u‖ = S.hilbertSchmidtNorm := by
    refine (sq_eq_sq₀ (norm_nonneg _) S.hilbertSchmidtNorm_nonneg).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sq_hilbertSchmidtNorm_eq_sum_basis e S]
  have hv : ‖v‖ = T.hilbertSchmidtNorm := by
    refine (sq_eq_sq₀ (norm_nonneg _) T.hilbertSchmidtNorm_nonneg).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sq_hilbertSchmidtNorm_eq_sum_basis e T]
  have huv : ‖u + v‖ = (S + T).hilbertSchmidtNorm := by
    refine (sq_eq_sq₀ (norm_nonneg _) (S + T).hilbertSchmidtNorm_nonneg).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      sq_hilbertSchmidtNorm_eq_sum_basis e (S + T)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hadd : (u + v).ofLp (j, k) = ⟪e j, (S + T) (e k)⟫_ℂ := by
      change ⟪e j, S (e k)⟫_ℂ + ⟪e j, T (e k)⟫_ℂ = ⟪e j, (S + T) (e k)⟫_ℂ
      rw [add_apply, inner_add_right]
    rw [hadd]
  rw [← hu, ← hv, ← huv]
  exact norm_add_le u v

private lemma exists_homogeneous_spectral_bounds (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) :
    ∃ K : ℝ, 0 < K ∧
      (∀ (i : ι) (t : ℝ), 0 ≤ t →
        |kernelZero t (laplaceEigenvalue (I := I) (models i))| ≤ K) ∧
      (∀ (i : ι) (t : ℝ), 0 ≤ t →
        |kernelOne t (laplaceEigenvalue (I := I) (models i))| ≤ K) ∧
      (∀ (i : ι) (t : ℝ), 0 ≤ t →
        laplaceEigenvalue (I := I) (models i) = 0 →
        |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ)) ∧
      (∀ (i : ι) (t : ℝ), 0 ≤ t →
        0 < laplaceEigenvalue (I := I) (models i) →
        laplaceEigenvalue (I := I) (models i) *
          |kernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) ∧
        laplaceEigenvalue (I := I) (models i) *
          |kernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
        |derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
        |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
        laplaceEigenvalue (I := I) (models i) *
          |derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) ∧
        laplaceEigenvalue (I := I) (models i) *
          |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i))) := by
  obtain ⟨δ₁, δ₂, hδ₁_pos, hδ₁_le_δ₂, hδ₂_lt_one, hgap₂⟩ := exists_spectralGap_regionTwo hbi h
  obtain ⟨δ₃, hδ₃_gt_one, hgap₄⟩ := exists_spectralGap_regionFour hbi h
  let δ : ℝ := min δ₁ 1
  have hδ_pos : 0 < δ := lt_min hδ₁_pos zero_lt_one
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left δ₁ 1
  have hδ_le_one : δ ≤ 1 := min_le_right δ₁ 1
  obtain ⟨M₀, hM₀_pos, hdom₀⟩ := exists_one_add_pow_mul_exp_neg_le_rpow_neg_three hδ_pos 0
  obtain ⟨M₁, hM₁_pos, hdom₁⟩ := exists_one_add_pow_mul_exp_neg_le_rpow_neg_three hδ_pos 1
  obtain ⟨M₂, hM₂_pos, hdom₂⟩ := exists_one_add_pow_mul_exp_neg_le_rpow_neg_three hδ_pos 2
  let M : ℝ := max (max M₀ M₁) M₂
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos ((le_max_left M₀ M₁).trans (le_max_left _ M₂))
  let A₂ : ℝ := 1 / (1 - δ₂)
  let A₄ : ℝ := δ₃ / (δ₃ - 1)
  have hA₂_pos : 0 < A₂ := by dsimp only [A₂]; positivity
  have hA₄_pos : 0 < A₄ := by dsimp only [A₄]; positivity
  let K : ℝ := 6 * max (max A₂ A₄) 1 * max M 1
  have hK_pos : 0 < K := by positivity
  have hK_ge_one : 1 ≤ K := by
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 6 * max (max A₂ A₄) 1 * max M 1 := by
          gcongr
          · norm_num
          · exact le_max_right _ 1
          · exact le_max_right M 1
  have hK_ge_sum : 2 * (A₂ + A₄ + 1) ≤ K := by
    have h1 : A₂ ≤ max (max A₂ A₄) 1 := (le_max_left A₂ A₄).trans (le_max_left _ 1)
    have h2 : A₄ ≤ max (max A₂ A₄) 1 := (le_max_right A₂ A₄).trans (le_max_left _ 1)
    have h3 : (1 : ℝ) ≤ max (max A₂ A₄) 1 := le_max_right _ 1
    have hM1 : 1 ≤ max M 1 := le_max_right M 1
    have hA_nonneg : 0 ≤ max (max A₂ A₄) 1 := le_trans zero_le_one h3
    calc 2 * (A₂ + A₄ + 1) ≤ 6 * max (max A₂ A₄) 1 * 1 := by linarith
      _ ≤ 6 * max (max A₂ A₄) 1 * max M 1 := by gcongr
  refine ⟨K, hK_pos, ?_, ?_, ?_, ?_⟩
  · intro i t ht
    exact (abs_kernelZero_le_one ht (laplaceEigenvalue_nonneg hbi (models i))).trans hK_ge_one
  · intro i t ht
    suffices hle : |kernelOne t (laplaceEigenvalue (I := I) (models i))| ≤ 2 * (A₂ + A₄ + 1) from
      hle.trans hK_ge_sum
    set lam := laplaceEigenvalue (I := I) (models i)
    have hlam_nn : 0 ≤ lam := laplaceEigenvalue_nonneg hbi (models i)
    rcases eq_or_lt_of_le hlam_nn with h0 | hpos
    · rw [← h0]
      exact (abs_kernelOne_zero_freq_le ht).trans (by linarith)
    · rcases lt_trichotomy lam 1 with hlt | h1 | hgt
      · obtain ⟨hd1, hd2⟩ := hgap₂ i hpos hlt
        have hb := abs_kernelOne_regionTwo_le ht hd1 hd2 hδ₂_lt_one
        have hexp : Real.exp (-δ₁ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc |kernelOne t lam| ≤ (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) := hb
          _ ≤ (2 / (1 - δ₂)) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 2 * A₂ := by dsimp only [A₂]; ring
          _ ≤ 2 * (A₂ + A₄ + 1) := by linarith
      · rw [h1]
        have h1t : (1 + t) * Real.exp (-t) ≤ 1 := by
          have h1' : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
          exact h1'
        exact (abs_kernelOne_regionThree_le ht).trans (by linarith)
      · have hd3 := hgap₄ i hgt
        have hb := abs_kernelOne_regionFour_le ht hδ₃_gt_one hd3
        have hdenom : 2 / (δ₃ - 1) ≤ 2 * A₄ := by
          dsimp only [A₄]
          have h1 : 0 < δ₃ - 1 := by linarith
          rw [show 2 * (δ₃ / (δ₃ - 1)) = (2 * δ₃) / (δ₃ - 1) by ring]
          exact div_le_div_of_nonneg_right (by linarith) h1.le
        have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc |kernelOne t lam| ≤ (2 / (δ₃ - 1)) * Real.exp (-t) := hb
          _ ≤ (2 / (δ₃ - 1)) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ ≤ 2 * A₄ := by linarith
          _ ≤ 2 * (A₂ + A₄ + 1) := by linarith
  -- Zero-frequency bound for `derivKernelOne` (`\eqref{eq4}`).
  · intro i t ht h0
    have ht1_pos : 0 < 1 + t := by linarith
    rw [h0]
    have hexp_sq : Real.exp (-t) ^ 2 ≤ Real.exp (-δ * t) := by
      rw [sq]
      exact (mul_le_of_le_one_right (Real.exp_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith))).trans
        (Real.exp_le_exp.mpr (by nlinarith))
    have hd0 := hdom₀ ht
    simp only [pow_zero, one_mul] at hd0
    calc |derivKernelOne t 0| ^ 2 ≤ Real.exp (-t) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_derivKernelOne_zero_freq_le t) 2
      _ ≤ M₀ * (1 + t) ^ (-3 : ℝ) := hexp_sq.trans hd0
      _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := by
          gcongr
          calc M₀ ≤ M := (le_max_left M₀ M₁).trans (le_max_left _ M₂)
            _ ≤ K := by
                calc M ≤ max M 1 := le_max_left _ _
                  _ = 1 * 1 * max M 1 := by ring
                  _ ≤ 6 * max (max A₂ A₄) 1 * max M 1 := by
                      gcongr
                      · norm_num
                      · exact le_max_right _ 1
            _ ≤ K ^ 2 := by nlinarith
  -- Higher-derivative bounds with `(1 + t)^(-3)` decay.
  · have h_pos_mode_bounds : ∀ (i : ι) (t : ℝ), 0 ≤ t →
        0 < laplaceEigenvalue (I := I) (models i) →
        laplaceEigenvalue (I := I) (models i) *
          |kernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) ∧
        laplaceEigenvalue (I := I) (models i) *
          |kernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
        |derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
        |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
        laplaceEigenvalue (I := I) (models i) *
          |derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) ∧
        laplaceEigenvalue (I := I) (models i) *
          |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
            K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) := by
      intro i t ht hpos
      set lam := laplaceEigenvalue (I := I) (models i)
      have ht1_pos : 0 < 1 + t := by linarith
      have ht1_ge_one : 1 ≤ 1 + t := by linarith
      have hexp_t_le : Real.exp (-t) ≤ Real.exp (-δ * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hd0_le : Real.exp (-δ * t) ≤ M * (1 + t) ^ (-3 : ℝ) := by
        have h0 := hdom₀ ht
        simp only [pow_zero, one_mul] at h0
        exact h0.trans (mul_le_mul_of_nonneg_right
          ((le_max_left M₀ M₁).trans (le_max_left _ M₂)) (Real.rpow_nonneg ht1_pos.le _))
      have hd1_le : (1 + t) * Real.exp (-δ * t) ≤ M * (1 + t) ^ (-3 : ℝ) := by
        have h1 := hdom₁ ht
        simp only [pow_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          ((le_max_right M₀ M₁).trans (le_max_left _ M₂)) (Real.rpow_nonneg ht1_pos.le _))
      have hd2_le : (1 + t) ^ 2 * Real.exp (-δ * t) ≤ M * (1 + t) ^ (-3 : ℝ) := by
        have h2 := hdom₂ ht
        exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ M₂)
          (Real.rpow_nonneg ht1_pos.le _))
      rcases lt_trichotomy lam 1 with hlt | h1 | hgt
      · -- Region R₂: 0 < lam < 1
        obtain ⟨hd1, hd2⟩ := hgap₂ i hpos hlt
        have hexp_d1 : Real.exp (-δ₁ * t) ≤ Real.exp (-δ * t) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hk0 : |kernelZero t lam| ≤ (2 * A₂) * Real.exp (-δ * t) := by
          calc |kernelZero t lam| ≤ (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) :=
                abs_kernelZero_regionTwo_le ht hδ₁_pos.le hd1 hd2 hδ₂_lt_one
            _ = (2 * A₂) * Real.exp (-δ₁ * t) := by dsimp only [A₂]; ring
            _ ≤ (2 * A₂) * Real.exp (-δ * t) :=
                mul_le_mul_of_nonneg_left hexp_d1 (by positivity)
        have hk1 : |kernelOne t lam| ≤ (2 * A₂) * Real.exp (-δ * t) := by
          calc |kernelOne t lam| ≤ (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) :=
                abs_kernelOne_regionTwo_le ht hd1 hd2 hδ₂_lt_one
            _ = (2 * A₂) * Real.exp (-δ₁ * t) := by dsimp only [A₂]; ring
            _ ≤ (2 * A₂) * Real.exp (-δ * t) :=
                mul_le_mul_of_nonneg_left hexp_d1 (by positivity)
        have hdk0 : |derivKernelZero t lam| ≤ (2 * A₂) * Real.exp (-δ * t) := by
          calc |derivKernelZero t lam| ≤ (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) :=
                abs_derivKernelZero_regionTwo_le ht hδ₁_pos.le hd1 hd2 hδ₂_lt_one
            _ = (2 * A₂) * Real.exp (-δ₁ * t) := by dsimp only [A₂]; ring
            _ ≤ (2 * A₂) * Real.exp (-δ * t) :=
                mul_le_mul_of_nonneg_left hexp_d1 (by positivity)
        have hdk1 : |derivKernelOne t lam| ≤ (2 * A₂) * Real.exp (-δ * t) := by
          calc |derivKernelOne t lam| ≤ (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) :=
                abs_derivKernelOne_regionTwo_le ht hδ₁_pos.le hd1 hd2 hδ₂_lt_one
            _ = (2 * A₂) * Real.exp (-δ₁ * t) := by dsimp only [A₂]; ring
            _ ≤ (2 * A₂) * Real.exp (-δ * t) :=
                mul_le_mul_of_nonneg_left hexp_d1 (by positivity)
        have hsq_exp : ((2 * A₂) * Real.exp (-δ * t)) ^ 2 ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := by
          have hexp_sq : Real.exp (-δ * t) ^ 2 ≤ Real.exp (-δ * t) := by
            rw [sq]
            exact mul_le_of_le_one_right (Real.exp_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith))
          have hM1 : 1 ≤ max M 1 := le_max_right M 1
          have h2A2 : 2 * A₂ ≤ 6 * max (max A₂ A₄) 1 := by
            calc 2 * A₂ ≤ 6 * A₂ := by linarith
              _ ≤ 6 * max A₂ A₄ := mul_le_mul_of_nonneg_left (le_max_left A₂ A₄) (by norm_num)
              _ ≤ 6 * max (max A₂ A₄) 1 := mul_le_mul_of_nonneg_left (le_max_left _ 1) (by norm_num)
          have hA2M : (2 * A₂) ^ 2 * M ≤ K ^ 2 := by
            calc (2 * A₂) ^ 2 * M ≤ (6 * max (max A₂ A₄) 1) ^ 2 * max M 1 :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) h2A2 2) (le_max_left M 1)
                    hM_pos.le (sq_nonneg _)
              _ ≤ (6 * max (max A₂ A₄) 1) ^ 2 * (max M 1) ^ 2 := by
                  gcongr
                  nlinarith
              _ = K ^ 2 := by dsimp only [K]; ring
          calc ((2 * A₂) * Real.exp (-δ * t)) ^ 2 = (2 * A₂) ^ 2 * Real.exp (-δ * t) ^ 2 := by ring
            _ ≤ (2 * A₂) ^ 2 * (M * (1 + t) ^ (-3 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hexp_sq.trans hd0_le) (sq_nonneg _)
            _ = ((2 * A₂) ^ 2 * M) * (1 + t) ^ (-3 : ℝ) := by ring
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) :=
                mul_le_mul_of_nonneg_right hA2M (Real.rpow_nonneg ht1_pos.le _)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · calc lam * |kernelZero t lam| ^ 2 ≤ 1 * ((2 * A₂) * Real.exp (-δ * t)) ^ 2 := by
                gcongr
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := by linarith
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + lam) :=
                le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht1_pos.le _))
                  (by linarith)
        · calc lam * |kernelOne t lam| ^ 2 ≤ 1 * ((2 * A₂) * Real.exp (-δ * t)) ^ 2 := by
                gcongr
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := by linarith
        · exact (pow_le_pow_left₀ (abs_nonneg _) hdk0 2).trans hsq_exp
        · exact (pow_le_pow_left₀ (abs_nonneg _) hdk1 2).trans hsq_exp
        · calc lam * |derivKernelZero t lam| ^ 2 ≤ 1 * ((2 * A₂) * Real.exp (-δ * t)) ^ 2 := by
                gcongr
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := by linarith
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + lam) :=
                le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht1_pos.le _))
                  (by linarith)
        · calc lam * |derivKernelOne t lam| ^ 2 ≤ 1 * ((2 * A₂) * Real.exp (-δ * t)) ^ 2 := by
                gcongr
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := by linarith
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + lam) :=
                le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht1_pos.le _))
                  (by linarith)
      · -- Region R₃: lam = 1
        rw [h1]
        have hsq_exp : ((1 + t) * Real.exp (-t)) ^ 2 ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := by
          have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          calc ((1 + t) * Real.exp (-t)) ^ 2
              = ((1 + t) ^ 2 * Real.exp (-t)) * Real.exp (-t) := by ring
            _ ≤ ((1 + t) ^ 2 * Real.exp (-δ * t)) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_t_le (sq_nonneg _)) hexp_le1
                  (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
            _ ≤ M * (1 + t) ^ (-3 : ℝ) := by linarith [hd2_le]
            _ ≤ K * (1 + t) ^ (-3 : ℝ) := by
                have hMK : max M 1 ≤ K := by
                  calc max M 1 = 1 * max M 1 := (one_mul _).symm
                    _ ≤ (6 * max (max A₂ A₄) 1) * max M 1 :=
                        mul_le_mul_of_nonneg_right (by linarith [le_max_right (max A₂ A₄) 1])
                          (by positivity)
                exact mul_le_mul_of_nonneg_right ((le_max_left M 1).trans hMK)
                  (Real.rpow_nonneg ht1_pos.le _)
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := by
                gcongr
                nlinarith
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [one_mul]
          calc |kernelZero t 1| ^ 2 ≤ ((1 + t) * Real.exp (-t)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_kernelZero_regionThree_le ht) 2
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := hsq_exp
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + 1) :=
                le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht1_pos.le _))
                  (by norm_num)
        · rw [one_mul]
          calc |kernelOne t 1| ^ 2 ≤ ((1 + t) * Real.exp (-t)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_kernelOne_regionThree_le ht) 2
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := hsq_exp
        · calc |derivKernelZero t 1| ^ 2 ≤ ((1 + t) * Real.exp (-t)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_derivKernelZero_regionThree_le ht) 2
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := hsq_exp
        · calc |derivKernelOne t 1| ^ 2 ≤ ((1 + t) * Real.exp (-t)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_derivKernelOne_regionThree_le ht) 2
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := hsq_exp
        · rw [one_mul]
          calc |derivKernelZero t 1| ^ 2 ≤ ((1 + t) * Real.exp (-t)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_derivKernelZero_regionThree_le ht) 2
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := hsq_exp
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + 1) :=
                le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht1_pos.le _))
                  (by norm_num)
        · rw [one_mul]
          calc |derivKernelOne t 1| ^ 2 ≤ ((1 + t) * Real.exp (-t)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_derivKernelOne_regionThree_le ht) 2
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := hsq_exp
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + 1) :=
                le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht1_pos.le _))
                  (by norm_num)
      · -- Region R₄: lam > 1
        have hd3 := hgap₄ i hgt
        have hratio_sum : (1 + δ₃) / (δ₃ - 1) ≤ 2 * A₄ := by
          dsimp only [A₄]
          have h1 : 0 < δ₃ - 1 := by linarith
          rw [show 2 * (δ₃ / (δ₃ - 1)) = (2 * δ₃) / (δ₃ - 1) by ring]
          exact div_le_div_of_nonneg_right (by linarith) h1.le
        have hratio_two : 2 / (δ₃ - 1) ≤ 2 * A₄ := by
          dsimp only [A₄]
          have h1 : 0 < δ₃ - 1 := by linarith
          rw [show 2 * (δ₃ / (δ₃ - 1)) = (2 * δ₃) / (δ₃ - 1) by ring]
          exact div_le_div_of_nonneg_right (by linarith) h1.le
        have hsq_exp : ((2 * A₄) * Real.exp (-t)) ^ 2 ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) := by
          have hexp_sq : Real.exp (-t) ^ 2 ≤ Real.exp (-δ * t) := by
            rw [sq]
            exact (mul_le_of_le_one_right (Real.exp_nonneg _)
              (Real.exp_le_one_iff.mpr (by linarith))).trans hexp_t_le
          have hM1 : 1 ≤ max M 1 := le_max_right M 1
          have h2A4 : 2 * A₄ ≤ 6 * max (max A₂ A₄) 1 := by
            calc 2 * A₄ ≤ 6 * A₄ := by linarith
              _ ≤ 6 * max A₂ A₄ := mul_le_mul_of_nonneg_left (le_max_right A₂ A₄) (by norm_num)
              _ ≤ 6 * max (max A₂ A₄) 1 := mul_le_mul_of_nonneg_left (le_max_left _ 1) (by norm_num)
          have hA4M : (2 * A₄) ^ 2 * M ≤ K ^ 2 := by
            calc (2 * A₄) ^ 2 * M ≤ (6 * max (max A₂ A₄) 1) ^ 2 * max M 1 :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) h2A4 2) (le_max_left M 1)
                    hM_pos.le (sq_nonneg _)
              _ ≤ (6 * max (max A₂ A₄) 1) ^ 2 * (max M 1) ^ 2 := by
                  gcongr
                  nlinarith
              _ = K ^ 2 := by dsimp only [K]; ring
          calc ((2 * A₄) * Real.exp (-t)) ^ 2 = (2 * A₄) ^ 2 * Real.exp (-t) ^ 2 := by ring
            _ ≤ (2 * A₄) ^ 2 * (M * (1 + t) ^ (-3 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hexp_sq.trans hd0_le) (sq_nonneg _)
            _ = ((2 * A₄) ^ 2 * M) * (1 + t) ^ (-3 : ℝ) := by ring
            _ ≤ K ^ 2 * (1 + t) ^ (-3 : ℝ) :=
                mul_le_mul_of_nonneg_right hA4M (Real.rpow_nonneg ht1_pos.le _)
        have hk0 : |kernelZero t lam| ≤ (2 * A₄) * Real.exp (-t) := by
          calc |kernelZero t lam| ≤ ((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t) :=
                abs_kernelZero_regionFour_le ht hδ₃_gt_one hd3
            _ ≤ (2 * A₄) * Real.exp (-t) :=
                mul_le_mul_of_nonneg_right hratio_sum (Real.exp_nonneg _)
        have hk1 : |kernelOne t lam| ≤ (2 * A₄) * Real.exp (-t) := by
          calc |kernelOne t lam| ≤ (2 / (δ₃ - 1)) * Real.exp (-t) :=
                abs_kernelOne_regionFour_le ht hδ₃_gt_one hd3
            _ ≤ (2 * A₄) * Real.exp (-t) :=
                mul_le_mul_of_nonneg_right hratio_two (Real.exp_nonneg _)
        have hdk0 : |derivKernelZero t lam| ≤ (2 * A₄) * Real.exp (-t) := by
          calc |derivKernelZero t lam| ≤ (2 * δ₃ / (δ₃ - 1)) * Real.exp (-t) :=
                abs_derivKernelZero_regionFour_le ht hδ₃_gt_one hd3
            _ = (2 * A₄) * Real.exp (-t) := by dsimp only [A₄]; ring
        have hdk1 : |derivKernelOne t lam| ≤ (2 * A₄) * Real.exp (-t) := by
          calc |derivKernelOne t lam| ≤ ((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t) :=
                abs_derivKernelOne_regionFour_le ht hδ₃_gt_one hd3
            _ ≤ (2 * A₄) * Real.exp (-t) :=
                mul_le_mul_of_nonneg_right hratio_sum (Real.exp_nonneg _)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · calc lam * |kernelZero t lam| ^ 2 ≤ lam * ((2 * A₄) * Real.exp (-t)) ^ 2 := by gcongr
            _ ≤ lam * (K ^ 2 * (1 + t) ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_left hsq_exp hpos.le
            _ ≤ (1 + lam) * (K ^ 2 * (1 + t) ^ (-3 : ℝ)) := by gcongr; linarith
            _ = K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + lam) := by ring
        · have hsqrt_k1 := sqrt_mul_abs_kernelOne_regionFour_le ht hδ₃_gt_one hd3
          have hsq_k1 : lam * |kernelOne t lam| ^ 2 ≤ ((2 * A₄) * Real.exp (-t)) ^ 2 := by
            have heq : lam * |kernelOne t lam| ^ 2 = (Real.sqrt lam * |kernelOne t lam|) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hpos.le]
            rw [heq]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            calc Real.sqrt lam * |kernelOne t lam| ≤ (δ₃ / (δ₃ - 1)) * Real.exp (-t) := hsqrt_k1
              _ = A₄ * Real.exp (-t) := rfl
              _ ≤ (2 * A₄) * Real.exp (-t) :=
                  mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
          exact hsq_k1.trans hsq_exp
        · exact (pow_le_pow_left₀ (abs_nonneg _) hdk0 2).trans hsq_exp
        · exact (pow_le_pow_left₀ (abs_nonneg _) hdk1 2).trans hsq_exp
        · calc lam * |derivKernelZero t lam| ^ 2 ≤ lam * ((2 * A₄) * Real.exp (-t)) ^ 2 := by gcongr
            _ ≤ lam * (K ^ 2 * (1 + t) ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_left hsq_exp hpos.le
            _ ≤ (1 + lam) * (K ^ 2 * (1 + t) ^ (-3 : ℝ)) := by gcongr; linarith
            _ = K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + lam) := by ring
        · calc lam * |derivKernelOne t lam| ^ 2 ≤ lam * ((2 * A₄) * Real.exp (-t)) ^ 2 := by gcongr
            _ ≤ lam * (K ^ 2 * (1 + t) ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_left hsq_exp hpos.le
            _ ≤ (1 + lam) * (K ^ 2 * (1 + t) ^ (-3 : ℝ)) := by gcongr; linarith
            _ = K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + lam) := by ring
    exact h_pos_mode_bounds

private lemma homogeneous_wave_four_u_sq (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) (i : ι) :
    ((models i).fourierOp (homogeneousWaveSol hbi h u₀ u₁ t ht).val).hilbertSchmidtNorm ^ 2 ≤
      2 * (|kernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
        |kernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
  rw [fourierOp_homogeneousWaveSol]
  have htri := hilbertSchmidtNorm_add_le_of_basis (models i).basis
    ((kernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp u₀.val)
    ((kernelOne t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp u₁.val)
  rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, ContinuousLinearMap.hilbertSchmidtNorm_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at htri
  calc (((kernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) •
          (models i).fourierOp u₀.val +
        (kernelOne t (laplaceEigenvalue (I := I) (models i)) : ℂ) •
          (models i).fourierOp u₁.val)).hilbertSchmidtNorm ^ 2
      ≤ (|kernelZero t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm +
        |kernelOne t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm) ^ 2 :=
        pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) htri 2
    _ ≤ 2 * ((|kernelZero t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm) ^ 2 +
        (|kernelOne t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm) ^ 2) := by
        nlinarith [sq_nonneg (|kernelZero t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm -
          |kernelOne t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm)]
    _ = 2 * (|kernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
        |kernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by ring

private lemma homogeneous_wave_four_ut_sq (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) (i : ι) :
    ((models i).fourierOp (homogeneousWaveDeriv hbi h u₀ u₁ t ht).val).hilbertSchmidtNorm ^ 2 ≤
      2 * (|derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
        |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
  rw [fourierOp_homogeneousWaveDeriv]
  have htri := hilbertSchmidtNorm_add_le_of_basis (models i).basis
    ((derivKernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp u₀.val)
    ((derivKernelOne t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp u₁.val)
  rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, ContinuousLinearMap.hilbertSchmidtNorm_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at htri
  calc (((derivKernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) •
          (models i).fourierOp u₀.val +
        (derivKernelOne t (laplaceEigenvalue (I := I) (models i)) : ℂ) •
          (models i).fourierOp u₁.val)).hilbertSchmidtNorm ^ 2
      ≤ (|derivKernelZero t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm +
        |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm) ^ 2 :=
        pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) htri 2
    _ ≤ 2 * ((|derivKernelZero t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm) ^ 2 +
        (|derivKernelOne t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm) ^ 2) := by
        nlinarith [sq_nonneg (|derivKernelZero t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm -
          |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm)]
    _ = 2 * (|derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
        |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by ring

end HomogeneousDecayTheorem

section SpectralWeightHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

private lemma summable_spectral_sobolev1_weight (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (w : SpectralSobolevH hbi models 1) :
    Summable fun i : ι ↦ ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
      ((models i).fourierOp w.val).hilbertSchmidtNorm ^ 2 := by
  have hsp : (fun i : ι ↦ ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
      ((models i).fourierOp w.val).hilbertSchmidtNorm ^ 2) =
      fun i : ι ↦ ((models i).dim : ℝ) * ((models i).fourierOp w.val).hilbertSchmidtNorm ^ 2 +
        ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
        ((models i).fourierOp w.val).hilbertSchmidtNorm ^ 2 := by
    ext i; rw [Real.rpow_one]; ring
  rw [hsp]
  exact (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h w.val).add w.prop

end SpectralWeightHelpers

section HomogeneousDecayTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

private lemma tsum_spectral_sobolev1_weight_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (w : SpectralSobolevH hbi models 1) :
    ∑' i : ι, ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
      ((models i).fourierOp w.val).hilbertSchmidtNorm ^ 2 ≤ ‖w‖ ^ 2 := by
  have hsp : (fun i : ι ↦ ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
      ((models i).fourierOp w.val).hilbertSchmidtNorm ^ 2) =
      fun i : ι ↦ ((models i).dim : ℝ) * ((models i).fourierOp w.val).hilbertSchmidtNorm ^ 2 +
        ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
        ((models i).fourierOp w.val).hilbertSchmidtNorm ^ 2 := by
    ext i; rw [Real.rpow_one]; ring
  rw [hsp, Summable.tsum_add (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h w.val) w.prop,
    TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h w.val,
    ← spectralHomogeneousNorm_sq hbi models 1 w.val,
    SpectralSobolevH.norm_def, spectralSobolevNorm_def]
  nlinarith [norm_nonneg w.val, spectralHomogeneousNorm_nonneg hbi models 1 w.val]

private lemma homogeneous_wave_bound_u (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {K : ℝ} (hK_pos : 0 < K)
    (h_k0_all : ∀ (i : ι) (t : ℝ), 0 ≤ t →
      |kernelZero t (laplaceEigenvalue (I := I) (models i))| ≤ K)
    (h_k1_all : ∀ (i : ι) (t : ℝ), 0 ≤ t →
      |kernelOne t (laplaceEigenvalue (I := I) (models i))| ≤ K)
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖(homogeneousWaveSol hbi h u₀ u₁ t ht).val‖ ≤
      (Real.sqrt 2 * K) * (‖u₀.val‖ + ‖u₁.val‖) := by
  set u := homogeneousWaveSol hbi h u₀ u₁ t ht
  have hsq : ‖u.val‖ ^ 2 ≤ (Real.sqrt 2 * K * (‖u₀.val‖ + ‖u₁.val‖)) ^ 2 := by
    rw [← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h u.val]
    have h_rhs_tsum : 2 * K ^ 2 * (‖u₀.val‖ ^ 2 + ‖u₁.val‖ ^ 2) =
        ∑' i : ι, 2 * K ^ 2 *
          (((models i).dim : ℝ) * ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
            ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
      rw [tsum_mul_left, Summable.tsum_add
          (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u₀.val)
          (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u₁.val),
        TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h u₀.val,
        TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h u₁.val]
    have h_term : ∀ i : ι, ((models i).dim : ℝ) *
        ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2 ≤
        2 * K ^ 2 *
          (((models i).dim : ℝ) * ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
            ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
      intro i
      have hk0_sq : |kernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (h_k0_all i t ht) 2
      have hk1_sq : |kernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (h_k1_all i t ht) 2
      calc ((models i).dim : ℝ) * ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2
          ≤ ((models i).dim : ℝ) * (2 * (|kernelZero t _| ^ 2 *
              ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
            |kernelOne t _| ^ 2 * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2)) :=
            mul_le_mul_of_nonneg_left (homogeneous_wave_four_u_sq hbi h u₀ u₁ t ht i)
              (Nat.cast_nonneg _)
        _ ≤ ((models i).dim : ℝ) * (2 * (K ^ 2 *
              ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
            K ^ 2 * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2)) := by
            gcongr
        _ = 2 * K ^ 2 * (((models i).dim : ℝ) *
              ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
            ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
            ring
    calc ∑' i : ι, ((models i).dim : ℝ) * ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2
        ≤ ∑' i : ι, 2 * K ^ 2 * (((models i).dim : ℝ) *
            ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
          ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) :=
          Summable.tsum_le_tsum h_term
            (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u.val)
            (((TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u₀.val).add
              (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u₁.val)).mul_left _)
      _ = 2 * K ^ 2 * (‖u₀.val‖ ^ 2 + ‖u₁.val‖ ^ 2) := h_rhs_tsum.symm
      _ ≤ (Real.sqrt 2 * K * (‖u₀.val‖ + ‖u₁.val‖)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [norm_nonneg u₀.val, norm_nonneg u₁.val]) (by positivity)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (by positivity))).mp hsq

private lemma homogeneous_wave_bound_grad_u (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {K : ℝ} (hK_pos : 0 < K)
    (h_pos_mode_bounds : ∀ (i : ι) (t : ℝ), 0 ≤ t →
      0 < laplaceEigenvalue (I := I) (models i) →
      laplaceEigenvalue (I := I) (models i) *
        |kernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) ∧
      laplaceEigenvalue (I := I) (models i) *
        |kernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
      |derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
      |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
      laplaceEigenvalue (I := I) (models i) *
        |derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) ∧
      laplaceEigenvalue (I := I) (models i) *
        |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)))
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖SpectralSobolevH.fractionalLaplacianSqrt h (homogeneousWaveSol hbi h u₀ u₁ t ht)‖ ≤
      (Real.sqrt 2 * K) * (1 + t) ^ (-(1 / 2 : ℝ)) * (‖u₀‖ + ‖u₁.val‖) := by
  set u := homogeneousWaveSol hbi h u₀ u₁ t ht
  have ht1_pos : 0 < 1 + t := by linarith
  have ht1_ge_one : 1 ≤ 1 + t := by linarith
  have hsq : ‖SpectralSobolevH.fractionalLaplacianSqrt h u‖ ^ 2 ≤
      (Real.sqrt 2 * K * (1 + t) ^ (-(1 / 2 : ℝ)) * (‖u₀‖ + ‖u₁.val‖)) ^ 2 := by
    rw [SpectralSobolevH.norm_fractionalLaplacianSqrt, spectralHomogeneousNorm_sq]
    have h_rhs_tsum : 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
        (∑' i : ι, ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 + ‖u₁.val‖ ^ 2) =
        ∑' i : ι, 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
          (((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
            ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
          ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
      rw [tsum_mul_left, Summable.tsum_add (summable_spectral_sobolev1_weight hbi h u₀)
          (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u₁.val),
        TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h u₁.val]
    have h_term : ∀ i : ι, ((models i).dim : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
        ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2 ≤
        2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
          (((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
            ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
          ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
      intro i
      rw [Real.rpow_one]
      rcases eq_or_lt_of_le (laplaceEigenvalue_nonneg hbi (models i)) with h0 | hpos
      · rw [← h0, mul_zero, zero_mul]
        positivity
      · obtain ⟨hb1, hb2, _, _, _, _⟩ := h_pos_mode_bounds i t ht hpos
        calc ((models i).dim : ℝ) * laplaceEigenvalue (I := I) (models i) *
              ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2
            ≤ ((models i).dim : ℝ) * laplaceEigenvalue (I := I) (models i) *
                (2 * (|kernelZero t _| ^ 2 *
                  ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                |kernelOne t _| ^ 2 * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2)) :=
              mul_le_mul_of_nonneg_left (homogeneous_wave_four_u_sq hbi h u₀ u₁ t ht i)
                (mul_nonneg (Nat.cast_nonneg _) hpos.le)
          _ = 2 * ((models i).dim : ℝ) *
                ((laplaceEigenvalue (I := I) (models i) * |kernelZero t _| ^ 2) *
                  ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                (laplaceEigenvalue (I := I) (models i) * |kernelOne t _| ^ 2) *
                  ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by ring
          _ ≤ 2 * ((models i).dim : ℝ) *
                ((K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i))) *
                  ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                (K ^ 2 * (1 + t) ^ (-3 : ℝ)) *
                  ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by gcongr
          _ = 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
                (((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
                  ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
              ring
    calc ∑' i : ι, ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
          ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2
        ≤ ∑' i : ι, 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
            (((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
              ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
            ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) :=
          Summable.tsum_le_tsum h_term u.prop
            (((summable_spectral_sobolev1_weight hbi h u₀).add
              (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u₁.val)).mul_left _)
      _ = 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
            (∑' i : ι, ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
              ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 + ‖u₁.val‖ ^ 2) :=
          h_rhs_tsum.symm
      _ ≤ 2 * K ^ 2 * (1 + t) ^ (-1 : ℝ) * (‖u₀‖ ^ 2 + ‖u₁.val‖ ^ 2) := by
          have h1 : (1 + t) ^ (-3 : ℝ) ≤ (1 + t) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht1_ge_one (by norm_num)
          have h2 := tsum_spectral_sobolev1_weight_le hbi h u₀
          have hr1 : 0 ≤ (1 + t) ^ (-1 : ℝ) := Real.rpow_nonneg ht1_pos.le _
          have hsum_nn : 0 ≤ ∑' i : ι, ((models i).dim : ℝ) *
              (1 + laplaceEigenvalue (I := I) (models i)) *
              ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 + ‖u₁.val‖ ^ 2 :=
            add_nonneg (tsum_nonneg fun i ↦ mul_nonneg
              (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one
                (laplaceEigenvalue_nonneg hbi (models i)))) (sq_nonneg _)) (sq_nonneg _)
          gcongr
      _ ≤ (Real.sqrt 2 * K * (1 + t) ^ (-(1 / 2 : ℝ)) * (‖u₀‖ + ‖u₁.val‖)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast ((1 + t) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul ht1_pos.le]
          have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
          rw [hexp]
          have hcoeff : 0 ≤ 2 * K ^ (2 : ℕ) * (1 + t) ^ (-1 : ℝ) :=
            mul_nonneg (mul_nonneg zero_le_two (sq_nonneg K)) (Real.rpow_nonneg ht1_pos.le _)
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [norm_nonneg u₀, norm_nonneg u₁.val]) hcoeff
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (by positivity))).mp hsq

private lemma homogeneous_wave_bound_ut (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {K : ℝ} (hK_pos : 0 < K)
    (h_zero_dk1 : ∀ (i : ι) (t : ℝ), 0 ≤ t →
      laplaceEigenvalue (I := I) (models i) = 0 →
      |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
        K ^ 2 * (1 + t) ^ (-3 : ℝ))
    (h_pos_mode_bounds : ∀ (i : ι) (t : ℝ), 0 ≤ t →
      0 < laplaceEigenvalue (I := I) (models i) →
      laplaceEigenvalue (I := I) (models i) *
        |kernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) ∧
      laplaceEigenvalue (I := I) (models i) *
        |kernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
      |derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
      |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
      laplaceEigenvalue (I := I) (models i) *
        |derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) ∧
      laplaceEigenvalue (I := I) (models i) *
        |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)))
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖(homogeneousWaveDeriv hbi h u₀ u₁ t ht).val‖ ≤
      (Real.sqrt 2 * K) * (1 + t) ^ (-1 : ℝ) * (‖u₀‖ + ‖u₁.val‖) := by
  set ut := homogeneousWaveDeriv hbi h u₀ u₁ t ht
  have ht1_pos : 0 < 1 + t := by linarith
  have ht1_ge_one : 1 ≤ 1 + t := by linarith
  have hsq : ‖ut.val‖ ^ 2 ≤ (Real.sqrt 2 * K * (1 + t) ^ (-1 : ℝ) * (‖u₀‖ + ‖u₁.val‖)) ^ 2 := by
    rw [← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h ut.val]
    have h_rhs_tsum : 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) * (‖u₀.val‖ ^ 2 + ‖u₁.val‖ ^ 2) =
        ∑' i : ι, 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
          (((models i).dim : ℝ) * ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
            ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
      rw [tsum_mul_left, Summable.tsum_add
          (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u₀.val)
          (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u₁.val),
        TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h u₀.val,
        TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h u₁.val]
    have h_term : ∀ i : ι, ((models i).dim : ℝ) *
        ((models i).fourierOp ut.val).hilbertSchmidtNorm ^ 2 ≤
        2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
          (((models i).dim : ℝ) * ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
            ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
      intro i
      rcases eq_or_lt_of_le (laplaceEigenvalue_nonneg hbi (models i)) with h0 | hpos
      · have hdk0 : derivKernelZero t (laplaceEigenvalue (I := I) (models i)) = 0 := by
          rw [← h0]; exact derivKernelZero_at_zero_freq t
        have hdk1_sq := h_zero_dk1 i t ht h0.symm
        calc ((models i).dim : ℝ) * ((models i).fourierOp ut.val).hilbertSchmidtNorm ^ 2
            ≤ ((models i).dim : ℝ) * (2 * (|derivKernelZero t _| ^ 2 *
                ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
              |derivKernelOne t _| ^ 2 * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2)) :=
              mul_le_mul_of_nonneg_left (homogeneous_wave_four_ut_sq hbi h u₀ u₁ t ht i)
                (Nat.cast_nonneg _)
          _ = 2 * ((models i).dim : ℝ) *
                (0 + |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 *
                  ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
              rw [hdk0]; simp; ring
          _ ≤ 2 * ((models i).dim : ℝ) *
                ((K ^ 2 * (1 + t) ^ (-3 : ℝ)) *
                  ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                (K ^ 2 * (1 + t) ^ (-3 : ℝ)) *
                  ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
              gcongr
              positivity
          _ = 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
                (((models i).dim : ℝ) * ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                  ((models i).dim : ℝ) *
                    ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
              ring
      · obtain ⟨_, _, hb3, hb4, _, _⟩ := h_pos_mode_bounds i t ht hpos
        calc ((models i).dim : ℝ) * ((models i).fourierOp ut.val).hilbertSchmidtNorm ^ 2
            ≤ ((models i).dim : ℝ) * (2 * (|derivKernelZero t _| ^ 2 *
                ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
              |derivKernelOne t _| ^ 2 * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2)) :=
              mul_le_mul_of_nonneg_left (homogeneous_wave_four_ut_sq hbi h u₀ u₁ t ht i)
                (Nat.cast_nonneg _)
          _ ≤ ((models i).dim : ℝ) * (2 * ((K ^ 2 * (1 + t) ^ (-3 : ℝ)) *
                ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
              (K ^ 2 * (1 + t) ^ (-3 : ℝ)) *
                ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2)) := by
              gcongr
          _ = 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
                (((models i).dim : ℝ) * ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                  ((models i).dim : ℝ) *
                    ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
              ring
    have hu₀_le : ‖u₀.val‖ ≤ ‖u₀‖ := by
      rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def]
      exact le_add_of_nonneg_right (spectralHomogeneousNorm_nonneg hbi models 1 _)
    calc ∑' i : ι, ((models i).dim : ℝ) * ((models i).fourierOp ut.val).hilbertSchmidtNorm ^ 2
        ≤ ∑' i : ι, 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
            (((models i).dim : ℝ) * ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
              ((models i).dim : ℝ) * ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) :=
          Summable.tsum_le_tsum h_term
            (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h ut.val)
            (((TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u₀.val).add
              (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u₁.val)).mul_left _)
      _ = 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) * (‖u₀.val‖ ^ 2 + ‖u₁.val‖ ^ 2) := h_rhs_tsum.symm
      _ ≤ 2 * K ^ 2 * (1 + t) ^ (-2 : ℝ) * (‖u₀‖ ^ 2 + ‖u₁.val‖ ^ 2) := by
          have h1 : (1 + t) ^ (-3 : ℝ) ≤ (1 + t) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht1_ge_one (by norm_num)
          have hr2 : 0 ≤ (1 + t) ^ (-2 : ℝ) := Real.rpow_nonneg ht1_pos.le _
          gcongr
      _ ≤ (Real.sqrt 2 * K * (1 + t) ^ (-1 : ℝ) * (‖u₀‖ + ‖u₁.val‖)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast ((1 + t) ^ (-1 : ℝ)), ← Real.rpow_mul ht1_pos.le]
          have hexp : (-1 : ℝ) * (2 : ℕ) = -2 := by norm_num
          rw [hexp]
          have hcoeff : 0 ≤ 2 * K ^ (2 : ℕ) * (1 + t) ^ (-2 : ℝ) := by
            have := Real.rpow_nonneg ht1_pos.le (-2 : ℝ)
            positivity
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [norm_nonneg u₀, norm_nonneg u₁.val]) hcoeff
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (by positivity))).mp hsq

private lemma homogeneous_wave_bound_grad_ut (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {K : ℝ} (hK_pos : 0 < K)
    (h_pos_mode_bounds : ∀ (i : ι) (t : ℝ), 0 ≤ t →
      0 < laplaceEigenvalue (I := I) (models i) →
      laplaceEigenvalue (I := I) (models i) *
        |kernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) ∧
      laplaceEigenvalue (I := I) (models i) *
        |kernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
      |derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
      |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) ∧
      laplaceEigenvalue (I := I) (models i) *
        |derivKernelZero t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) ∧
      laplaceEigenvalue (I := I) (models i) *
        |derivKernelOne t (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤
          K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)))
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖SpectralSobolevH.fractionalLaplacianSqrt h (homogeneousWaveDeriv hbi h u₀ u₁ t ht)‖ ≤
      (Real.sqrt 2 * K) * (1 + t) ^ (-(3 / 2 : ℝ)) * (‖u₀‖ + ‖u₁‖) := by
  set ut := homogeneousWaveDeriv hbi h u₀ u₁ t ht
  have ht1_pos : 0 < 1 + t := by linarith
  have hsq : ‖SpectralSobolevH.fractionalLaplacianSqrt h ut‖ ^ 2 ≤
      (Real.sqrt 2 * K * (1 + t) ^ (-(3 / 2 : ℝ)) * (‖u₀‖ + ‖u₁‖)) ^ 2 := by
    rw [SpectralSobolevH.norm_fractionalLaplacianSqrt, spectralHomogeneousNorm_sq]
    have h_rhs_tsum : 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
        (∑' i : ι, ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
          ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
        ∑' i : ι, ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
          ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) =
        ∑' i : ι, 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
          (((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
            ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
          ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
            ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
      rw [tsum_mul_left, Summable.tsum_add (summable_spectral_sobolev1_weight hbi h u₀)
        (summable_spectral_sobolev1_weight hbi h u₁)]
    have h_term : ∀ i : ι, ((models i).dim : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
        ((models i).fourierOp ut.val).hilbertSchmidtNorm ^ 2 ≤
        2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
          (((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
            ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
          ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
            ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by
      intro i
      rw [Real.rpow_one]
      rcases eq_or_lt_of_le (laplaceEigenvalue_nonneg hbi (models i)) with h0 | hpos
      · rw [← h0, mul_zero, zero_mul]
        positivity
      · obtain ⟨_, _, _, _, hb5, hb6⟩ := h_pos_mode_bounds i t ht hpos
        calc ((models i).dim : ℝ) * laplaceEigenvalue (I := I) (models i) *
              ((models i).fourierOp ut.val).hilbertSchmidtNorm ^ 2
            ≤ ((models i).dim : ℝ) * laplaceEigenvalue (I := I) (models i) *
                (2 * (|derivKernelZero t _| ^ 2 *
                  ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                |derivKernelOne t _| ^ 2 *
                  ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2)) :=
              mul_le_mul_of_nonneg_left (homogeneous_wave_four_ut_sq hbi h u₀ u₁ t ht i)
                (mul_nonneg (Nat.cast_nonneg _) hpos.le)
          _ = 2 * ((models i).dim : ℝ) *
                ((laplaceEigenvalue (I := I) (models i) * |derivKernelZero t _| ^ 2) *
                  ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                (laplaceEigenvalue (I := I) (models i) * |derivKernelOne t _| ^ 2) *
                  ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by ring
          _ ≤ 2 * ((models i).dim : ℝ) *
                ((K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i))) *
                  ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                (K ^ 2 * (1 + t) ^ (-3 : ℝ) * (1 + laplaceEigenvalue (I := I) (models i))) *
                  ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by gcongr
          _ = 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
                (((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
                  ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
                ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
                  ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := by ring
    calc ∑' i : ι, ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
          ((models i).fourierOp ut.val).hilbertSchmidtNorm ^ 2
        ≤ ∑' i : ι, 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
            (((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
              ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
            ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
              ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) :=
          Summable.tsum_le_tsum h_term ut.prop
            (((summable_spectral_sobolev1_weight hbi h u₀).add
              (summable_spectral_sobolev1_weight hbi h u₁)).mul_left _)
      _ = 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) *
            (∑' i : ι, ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
              ((models i).fourierOp u₀.val).hilbertSchmidtNorm ^ 2 +
            ∑' i : ι, ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
              ((models i).fourierOp u₁.val).hilbertSchmidtNorm ^ 2) := h_rhs_tsum.symm
      _ ≤ 2 * K ^ 2 * (1 + t) ^ (-3 : ℝ) * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) := by
          have h0 := tsum_spectral_sobolev1_weight_le hbi h u₀
          have h1 := tsum_spectral_sobolev1_weight_le hbi h u₁
          have hr3 : 0 ≤ (1 + t) ^ (-3 : ℝ) := Real.rpow_nonneg ht1_pos.le _
          gcongr
      _ ≤ (Real.sqrt 2 * K * (1 + t) ^ (-(3 / 2 : ℝ)) * (‖u₀‖ + ‖u₁‖)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast ((1 + t) ^ (-(3 / 2 : ℝ))), ← Real.rpow_mul ht1_pos.le]
          have hexp : -(3 / 2 : ℝ) * (2 : ℕ) = -3 := by norm_num
          rw [hexp]
          have hcoeff : 0 ≤ 2 * K ^ (2 : ℕ) * (1 + t) ^ (-3 : ℝ) := by
            have := Real.rpow_nonneg ht1_pos.le (-3 : ℝ)
            positivity
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [norm_nonneg u₀, norm_nonneg u₁]) hcoeff
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (by positivity))).mp hsq

/-- **Theorem 1.1 (`\label{thm1}`, `\eqref{eq2}`–`\eqref{eq5}`)**: let $u_0, u_1 \in
H_{\mathcal{L}}^1(G)$ and let $u(t) = E_0(t) u_0 + E_1(t) u_1 \in C^1([0, \infty),
H_{\mathcal{L}}^1(G))$ be the global solution to the homogeneous viscoelastic damped wave
equation (`\eqref{eq1}`). Then there exists a constant $C > 0$ depending only on $(G, g)$ such
that for all $t \ge 0$:
1. $\|u(t)\|_{L^2(G)} \le C (\|u_0\|_{L^2(G)} + \|u_1\|_{L^2(G)})$ (`\eqref{eq2}`),
2. $\|(-\mathcal{L})^{1/2} u(t)\|_{L^2(G)} \le C (1 + t)^{-1/2} (\|u_0\|_{H_{\mathcal{L}}^1(G)} +
   \|u_1\|_{L^2(G)})$ (`\eqref{eq3}`),
3. $\|\partial_t u(t)\|_{L^2(G)} \le C (1 + t)^{-1} (\|u_0\|_{H_{\mathcal{L}}^1(G)} +
   \|u_1\|_{L^2(G)})$ (`\eqref{eq4}`),
4. $\|\partial_t (-\mathcal{L})^{1/2} u(t)\|_{L^2(G)} \le C (1 + t)^{-3/2}
   (\|u_0\|_{H_{\mathcal{L}}^1(G)} + \|u_1\|_{H_{\mathcal{L}}^1(G)})$ (`\eqref{eq5}`). -/
theorem homogeneous_wave_L2_estimates (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t),
        let u := homogeneousWaveSol hbi h u₀ u₁ t ht
        let ut := homogeneousWaveDeriv hbi h u₀ u₁ t ht
        ‖u.val‖ ≤ C * (‖u₀.val‖ + ‖u₁.val‖) ∧
        ‖SpectralSobolevH.fractionalLaplacianSqrt h u‖ ≤
          C * (1 + t) ^ (-(1 / 2 : ℝ)) * (‖u₀‖ + ‖u₁.val‖) ∧
        ‖ut.val‖ ≤ C * (1 + t) ^ (-1 : ℝ) * (‖u₀‖ + ‖u₁.val‖) ∧
        ‖SpectralSobolevH.fractionalLaplacianSqrt h ut‖ ≤
          C * (1 + t) ^ (-(3 / 2 : ℝ)) * (‖u₀‖ + ‖u₁‖) := by
  obtain ⟨K, hK_pos, hk0, hk1, hdk1_zero, hpos⟩ := exists_homogeneous_spectral_bounds hbi h
  refine ⟨Real.sqrt 2 * K, by positivity, fun u₀ u₁ t ht ↦
    ⟨homogeneous_wave_bound_u hbi h hK_pos hk0 hk1 u₀ u₁ t ht,
     homogeneous_wave_bound_grad_u hbi h hK_pos hpos u₀ u₁ t ht,
     homogeneous_wave_bound_ut hbi h hK_pos hdk1_zero hpos u₀ u₁ t ht,
     homogeneous_wave_bound_grad_ut hbi h hK_pos hpos u₀ u₁ t ht⟩⟩

/-- **Remark 1.2**: at $t = 0$, $\partial_t (-\mathcal{L})^{1/2} u(0) = (-\mathcal{L})^{1/2} u_1$,
so $\|\partial_t (-\mathcal{L})^{1/2} u(0)\|_{L^2(G)} = \|(-\mathcal{L})^{1/2} u_1\|_{L^2(G)}$;
this shows why $u_1 \in H_{\mathcal{L}}^1(G)$ is needed to eliminate the $t = 0$ singularity. -/
theorem norm_fractionalLaplacianSqrt_homogeneousWaveDeriv_zero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) :
    ‖SpectralSobolevH.fractionalLaplacianSqrt h (homogeneousWaveDeriv hbi h u₀ u₁ 0 le_rfl)‖ =
      ‖SpectralSobolevH.fractionalLaplacianSqrt h u₁‖ := by
  rw [homogeneousWaveDeriv_zero]

end HomogeneousDecayTheorem

/-! ### 4. Section 4 (`\label{sec5}`) & Remark 1.3: $L^1(G)$–$L^2(G)$ Non-Improvement -/

section L1L2NonImprovement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

/-- **Section 4 (`\label{sec5}`) — $\mathcal{R}_1$ contribution controlled via
$\|\cdot\|_{\ell^\infty(\widehat{G})}$ (`\eqref{eql}`) and Hausdorff–Young (`\eqref{eq30}`)**:
for any mode $i_0 \in \mathcal{R}_1$ ($\lambda_{i_0}^2 = 0$),
$$d_{i_0} \|\widehat{u(t)}(i_0)\|_{\mathrm{HS}}^2 \le
2 \, d_{i_0}^2 \bigl(\|u_0\|_{L^1(G)} + \|u_1\|_{L^1(G)}\bigr)^2.$$ -/
theorem homogeneous_wave_L1_regionOne_bound (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t)
    {i₀ : ι} (hi₀ : laplaceEigenvalue (I := I) (models i₀) = 0) :
    ((models i₀).dim : ℝ) *
        ((models i₀).fourierOp (homogeneousWaveSol hbi h u₀ u₁ t ht).val).hilbertSchmidtNorm ^ 2 ≤
      2 * ((models i₀).dim : ℝ) ^ 2 *
        (∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G +
          ∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G) ^ 2 := by
  have hd_pos : (0 : ℝ) < ((models i₀).dim : ℝ) := Nat.cast_pos.mpr (models i₀).dim_pos
  have h0_int : Integrable (u₀.val : G → ℂ) (TauCeti.haarProb G) :=
    (Lp.memLp u₀.val).integrable one_le_two
  have h1_int : Integrable (u₁.val : G → ℂ) (TauCeti.haarProb G) :=
    (Lp.memLp u₁.val).integrable one_le_two
  have h_hs_u :
      ((models i₀).fourierOp (homogeneousWaveSol hbi h u₀ u₁ t ht).val).hilbertSchmidtNorm ≤
      ((models i₀).fourierOp u₀.val).hilbertSchmidtNorm +
        ((models i₀).fourierOp u₁.val).hilbertSchmidtNorm := by
    rw [fourierOp_homogeneousWaveSol, hi₀, kernelZero_at_zero_freq, kernelOne_at_zero_freq]
    simp only [Complex.ofReal_one]
    have htri := hilbertSchmidtNorm_add_le_of_basis (models i₀).basis
      ((1 : ℂ) • (models i₀).fourierOp u₀.val)
      (((1 - Real.exp (-t) : ℝ) : ℂ) • (models i₀).fourierOp u₁.val)
    rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, ContinuousLinearMap.hilbertSchmidtNorm_smul,
      norm_one, one_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    have habs1 : |1 - Real.exp (-t)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
      linarith [Real.exp_pos (-t)]
    have h_hs1_nn := ContinuousLinearMap.hilbertSchmidtNorm_nonneg ((models i₀).fourierOp u₁.val)
    calc ((1 : ℂ) • (models i₀).fourierOp u₀.val +
            ((1 - Real.exp (-t) : ℝ) : ℂ) • (models i₀).fourierOp u₁.val).hilbertSchmidtNorm
        ≤ ((models i₀).fourierOp u₀.val).hilbertSchmidtNorm +
            |1 - Real.exp (-t)| * ((models i₀).fourierOp u₁.val).hilbertSchmidtNorm := htri
      _ ≤ ((models i₀).fourierOp u₀.val).hilbertSchmidtNorm +
            1 * ((models i₀).fourierOp u₁.val).hilbertSchmidtNorm := by gcongr
      _ = ((models i₀).fourierOp u₀.val).hilbertSchmidtNorm +
            ((models i₀).fourierOp u₁.val).hilbertSchmidtNorm := by ring
  have h_hy0 : ((models i₀).fourierOp u₀.val).hilbertSchmidtNorm ≤
      Real.sqrt (models i₀).dim * ∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G := by
    have hle := le_dualLInfNorm (memDualLInf_fourierOp models h0_int) i₀
    have hpow : ((models i₀).dim : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (models i₀).dim)⁻¹ := by
      rw [Real.rpow_neg hd_pos.le, Real.sqrt_eq_rpow]
    rw [hpow] at hle
    calc ((models i₀).fourierOp u₀.val).hilbertSchmidtNorm
        = Real.sqrt (models i₀).dim *
            ((Real.sqrt (models i₀).dim)⁻¹ *
              ((models i₀).fourierOp u₀.val).hilbertSchmidtNorm) := by
          rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne', one_mul]
      _ ≤ Real.sqrt (models i₀).dim * dualLInfNorm models (fun i ↦ (models i).fourierOp u₀.val) :=
          mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (models i₀).dim * ∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G :=
          mul_le_mul_of_nonneg_left (dualLInfNorm_fourierOp_le h h0_int) (Real.sqrt_nonneg _)
  have h_hy1 : ((models i₀).fourierOp u₁.val).hilbertSchmidtNorm ≤
      Real.sqrt (models i₀).dim * ∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G := by
    have hle := le_dualLInfNorm (memDualLInf_fourierOp models h1_int) i₀
    have hpow : ((models i₀).dim : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (models i₀).dim)⁻¹ := by
      rw [Real.rpow_neg hd_pos.le, Real.sqrt_eq_rpow]
    rw [hpow] at hle
    calc ((models i₀).fourierOp u₁.val).hilbertSchmidtNorm
        = Real.sqrt (models i₀).dim *
            ((Real.sqrt (models i₀).dim)⁻¹ *
              ((models i₀).fourierOp u₁.val).hilbertSchmidtNorm) := by
          rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne', one_mul]
      _ ≤ Real.sqrt (models i₀).dim * dualLInfNorm models (fun i ↦ (models i).fourierOp u₁.val) :=
          mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (models i₀).dim * ∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G :=
          mul_le_mul_of_nonneg_left (dualLInfNorm_fourierOp_le h h1_int) (Real.sqrt_nonneg _)
  have hsum_le :
      ((models i₀).fourierOp (homogeneousWaveSol hbi h u₀ u₁ t ht).val).hilbertSchmidtNorm ≤
      Real.sqrt (models i₀).dim *
        (∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G +
          ∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G) := by
    linarith [mul_add (Real.sqrt (models i₀).dim)
      (∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G)
      (∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G)]
  calc ((models i₀).dim : ℝ) *
        ((models i₀).fourierOp (homogeneousWaveSol hbi h u₀ u₁ t ht).val).hilbertSchmidtNorm ^ 2
      ≤ ((models i₀).dim : ℝ) * (Real.sqrt (models i₀).dim *
          (∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G +
            ∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hsum_le 2) hd_pos.le
    _ = ((models i₀).dim : ℝ) ^ 2 *
          (∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G +
            ∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
    _ ≤ 2 * ((models i₀).dim : ℝ) ^ 2 *
          (∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G +
            ∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G) ^ 2 := by
        nlinarith [sq_nonneg ((models i₀).dim : ℝ),
          sq_nonneg (∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G +
            ∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G)]

/-- **Section 4 (`\label{sec5}`) & Remark 1.3 — No $L^1(G)$–$L^2(G)$ decay improvement**:
for nonzero constant initial data $u_0 \equiv 1, u_1 \equiv 0 \in L^1(G) \cap H_{\mathcal{L}}^1(G)$
on a compact connected Lie group $G$, the homogeneous solution satisfies $u(t) \equiv 1$ and
$\|u(t)\|_{L^2(G)} = 1$ for every $t \ge 0$, so no decay bound
$\|u(t)\|_{L^2(G)} \le C (1 + t)^{-\alpha} (\|u_0\|_{L^1(G)} + \|u_1\|_{L^1(G)})$ can hold for
any $\alpha > 0$. -/
theorem no_L1_L2_decay_improvement [PreconnectedSpace G] (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) :
    ∃ (u₀ u₁ : SpectralSobolevH hbi models 1),
      (∀ (t : ℝ) (ht : 0 ≤ t), ‖(homogeneousWaveSol hbi h u₀ u₁ t ht).val‖ = 1) ∧
      ∀ (C α : ℝ), 0 < α → ∃ (t : ℝ) (ht : 0 ≤ t),
        C * (1 + t) ^ (-α) *
          (∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G +
            ∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G) <
        ‖(homogeneousWaveSol hbi h u₀ u₁ t ht).val‖ := by
  let oneC : C(G, ℂ) := ContinuousMap.const G 1
  let oneLp : Lp ℂ 2 (TauCeti.haarProb G) := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ oneC
  have hone_triv : ∀ i : ι, (models i).fourierOp oneLp ≠ 0 →
      ∀ x : G, (models i).rep x = 1 := by
    intro i hne
    by_contra hntriv
    have hlam_ne : laplaceEigenvalue (I := I) (models i) ≠ 0 := fun h0 ↦
      hntriv ((laplaceEigenvalue_eq_zero_iff_trivial hbi (models i)).mp h0)
    have h_const_lap : complexLaplaceBeltrami I (fun _ : G ↦ (1 : ℂ)) = 0 := by
      ext x
      have h0 := complexLaplaceBeltrami_ofReal I (fun _ : G ↦ (1 : ℝ)) x
      have hlap1 : TauCeti.Manifold.laplaceBeltrami I (fun _ : G ↦ (1 : ℝ)) x = 0 :=
        TauCeti.Manifold.laplaceBeltrami_const (I := I) (1 : ℝ) x
      rw [hlap1] at h0
      simpa using h0
    have hfour0 : (models i).fourierOp (complexLaplaceBeltrami I (fun _ : G ↦ (1 : ℂ))) = 0 := by
      rw [h_const_lap]; exact (models i).fourierOp_zero
    rw [fourierOp_complexLaplaceBeltrami hbi (models i) contMDiff_const] at hfour0
    have h1_eq : (models i).fourierOp (fun _ : G ↦ (1 : ℂ)) = (models i).fourierOp oneLp :=
      ((models i).fourierOp_congr_ae
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) oneC)).symm
    rw [h1_eq, smul_eq_zero] at hfour0
    rcases hfour0 with hscal | hzero
    · exact hlam_ne (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hscal))
    · exact hne hzero
  have hone_mem : MemSpectralSobolev hbi models 1 oneLp := by
    refine summable_of_ne_finset_zero (s := ∅) fun i _ ↦ ?_
    by_cases hfour : (models i).fourierOp oneLp = 0
    · rw [hfour, ContinuousLinearMap.hilbertSchmidtNorm_zero]; simp
    · have hlam0 : laplaceEigenvalue (I := I) (models i) = 0 :=
        (laplaceEigenvalue_eq_zero_iff_trivial hbi (models i)).mpr (hone_triv i hfour)
      rw [hlam0, Real.zero_rpow one_ne_zero]; simp
  let u₀ : SpectralSobolevH hbi models 1 := ⟨oneLp, hone_mem⟩
  let u₁ : SpectralSobolevH hbi models 1 := 0
  have hu_const : ∀ (t : ℝ) (ht : 0 ≤ t),
      (homogeneousWaveSol hbi h u₀ u₁ t ht).val = oneLp := by
    intro t ht
    refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
    rw [fourierOp_homogeneousWaveSol]
    have hu1_val : u₁.val = 0 := rfl
    have hu1_0 : (models i).fourierOp u₁.val = 0 := by
      rw [hu1_val, (models i).fourierOp_congr_ae (Lp.coeFn_zero ℂ 2 (TauCeti.haarProb G))]
      exact (models i).fourierOp_zero
    rw [hu1_0, smul_zero, add_zero]
    by_cases hfour : (models i).fourierOp oneLp = 0
    · change (kernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) •
        (models i).fourierOp oneLp = (models i).fourierOp oneLp
      rw [hfour, smul_zero]
    · have hlam0 : laplaceEigenvalue (I := I) (models i) = 0 :=
        (laplaceEigenvalue_eq_zero_iff_trivial hbi (models i)).mpr (hone_triv i hfour)
      change (kernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) •
        (models i).fourierOp oneLp = (models i).fourierOp oneLp
      rw [hlam0, kernelZero_at_zero_freq, Complex.ofReal_one, one_smul]
  have hone_norm : ‖oneLp‖ = 1 := by
    have hsq : ‖oneLp‖ ^ 2 = 1 := by
      have hae : (oneLp : G → ℂ) =ᵐ[TauCeti.haarProb G] oneC :=
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) oneC
      have hmem2 : MemLp (oneC : G → ℂ) 2 (TauCeti.haarProb G) :=
        (Lp.memLp oneLp).ae_eq hae
      rw [Lp.norm_def, eLpNorm_congr_ae hae,
        hmem2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
        ENNReal.toReal_ofReal (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
      have hint1 : ∫ x, ‖(oneC : G → ℂ) x‖ ^ (2 : ℝ≥0∞).toReal ∂TauCeti.haarProb G = 1 := by
        simp [oneC]
      rw [hint1]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow (2 : ℕ)).symm)
  have hL1_u₀ : ∫ x, ‖(u₀.val : G → ℂ) x‖ ∂TauCeti.haarProb G = 1 := by
    have hae : (fun x ↦ ‖(u₀.val : G → ℂ) x‖) =ᵐ[TauCeti.haarProb G] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) oneC]
        with x hx
      change ‖oneLp x‖ = 1
      rw [hx]; simp [oneC]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hL1_u₁ : ∫ x, ‖(u₁.val : G → ℂ) x‖ ∂TauCeti.haarProb G = 0 := by
    have hae : (fun x ↦ ‖(u₁.val : G → ℂ) x‖) =ᵐ[TauCeti.haarProb G] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (TauCeti.haarProb G)] with x hx
      change ‖(0 : Lp ℂ 2 (TauCeti.haarProb G)) x‖ = 0
      rw [hx]; simp
    rw [integral_congr_ae hae, integral_zero]
  refine ⟨u₀, u₁, fun t ht ↦ by rw [hu_const t ht, hone_norm], fun C α hα ↦ ?_⟩
  rcases le_or_gt C 0 with hC0 | hC_pos
  · refine ⟨0, le_rfl, ?_⟩
    rw [hu_const 0 le_rfl, hone_norm, hL1_u₀, hL1_u₁]
    simp only [add_zero, Real.one_rpow, mul_one]
    linarith
  · have htend : Tendsto (fun t : ℝ ↦ C * (1 + t) ^ (-α) * (1 + 0)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
        Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
      have h2 : Tendsto (fun t : ℝ ↦ (1 + t) ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hα).comp h1
      simpa using (tendsto_const_nhds (x := C)).mul h2
    have hev : ∀ᶠ t : ℝ in atTop, C * (1 + t) ^ (-α) * (1 + 0) < 1 :=
      (tendsto_order.mp htend).2 1 zero_lt_one
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    refine ⟨max T 0, le_max_right T 0, ?_⟩
    rw [hu_const (max T 0) (le_max_right T 0), hone_norm, hL1_u₀, hL1_u₁]
    exact hT (max T 0) (le_max_left T 0)

end L1L2NonImprovement

end Papers.arxiv_2207_06645
