module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, "Bases equivalent to the
   unit vector basis of $c_0$ or $\ell_p$", arXiv:2202.07057v1, https://arxiv.org/abs/2202.07057.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07057.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Quantitative Equivalence from Uniform Finite Block Equivalence

This module formalizes the implication `(2) ==> (1)` of Theorem 2.3 in P. G. Casazza,
*Bases equivalent to the unit vector basis of $c_0$ or $\ell_p$* (`arXiv:2202.07057v1`,
`main.tex:232-277`), proved under standard Lean axioms:
1. **Step 1 (`main.tex:232-250`)**: `lambdaSeq`, `muSeq`, quasi-multiplicativity
   `step1_quasiMultiplicative`, and the growth dichotomy `step1_lambda_dichotomy` into
   equivalence to `C₀(ℕ, 𝕜)` or power-law growth `(1 / C) * n ^ (1 / p) ≤ λ(n) ≤ C * n ^ (1 / p)`
   for some `1 ≤ p < ∞` (with `p = 1` yielding equivalence to `ℓ^1(ℕ, 𝕜)`).
2. **Step 2 (`main.tex:252-260`, Lindenstrauss–Tzafriri Proposition 3.a.6)**:
   `lt_prop_3_a_6_subsymmetric` establishing `n ≤ λ(n) * μ(n) ≤ 4 * C_u ^ 2 * K_s * n` for
   subsymmetric bases via cyclic-shift averaging, and `step2_dual_mu_bounds` deducing
   `(1 / C₂) * n ^ (1 / q) ≤ μ(n) ≤ C₂ * n ^ (1 / q)` for `1 / p + 1 / q = 1`.
3. **Step 3 & Step 5 (`main.tex:262-277`, Krivine–Lindenstrauss–Tzafriri Theorem 3.a.10 &
   duality)**: `step3_upper_lp_bound`, `step3_upper_lq_dual_bound`, and `step5_lower_lp_bound`,
   completing `(2) ==> (1)` (`thm_2_3_two_imp_one`).

## Main declarations

- `Papers.arxiv_2202_07057.lambdaSeq`, `Papers.arxiv_2202_07057.muSeq`
- `Papers.arxiv_2202_07057.isSeminormalized_of_isSubsymmetric`,
  `Papers.arxiv_2202_07057.isSubsymmetric_dualBasis`
- `Papers.arxiv_2202_07057.step1_quasiMultiplicative`,
  `Papers.arxiv_2202_07057.step1_lambda_dichotomy`
- `Papers.arxiv_2202_07057.lt_prop_3_a_6_subsymmetric`,
  `Papers.arxiv_2202_07057.step2_dual_mu_bounds`
- `Papers.arxiv_2202_07057.step3_upper_lp_bound`,
  `Papers.arxiv_2202_07057.step3_upper_lq_dual_bound`,
  `Papers.arxiv_2202_07057.step5_lower_lp_bound`
- `Papers.arxiv_2202_07057.thm_2_3_two_imp_one`

## Source correspondence

Corresponds to `main.tex`:
- Theorem 2.3 `(2) ==> (1)` Steps 1–5 at `main.tex:232-277`: `lambdaSeq`, `muSeq`,
  `step1_quasiMultiplicative`, `step1_lambda_dichotomy`, `lt_prop_3_a_6_subsymmetric`,
  `step2_dual_mu_bounds`, `step3_upper_lp_bound`, `step3_upper_lq_dual_bound`,
  `step5_lower_lp_bound`, `thm_2_3_two_imp_one`.
-/

namespace Papers.arxiv_2202_07057

open Filter Topology
open scoped ZeroAtInfty lp ENNReal

public section

section SequencesAndHelpers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Norm of the `n`-th initial partial sum `λ(n) = ‖∑ i ∈ Finset.range n, b i‖` (`main.tex:233`). -/
@[expose] noncomputable def lambdaSeq (b : UnconditionalSchauderBasis ℕ 𝕜 X) (n : ℕ) : ℝ :=
  ‖∑ i ∈ Finset.range n, b i‖

theorem lambdaSeq_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) (n : ℕ) :
    lambdaSeq b n = ‖∑ i ∈ Finset.range n, b i‖ :=
  rfl

@[simp]
theorem lambdaSeq_apply (b : UnconditionalSchauderBasis ℕ 𝕜 X) (n : ℕ) :
    lambdaSeq b n = ‖∑ i ∈ Finset.range n, b i‖ :=
  rfl

theorem lambdaSeq_zero (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    lambdaSeq b 0 = 0 := by
  simp [lambdaSeq]

/-- Norm of the `n`-th dual initial partial sum `μ(n) = ‖∑ i ∈ Finset.range n, b.coord i‖`
(`main.tex:233`). -/
@[expose] noncomputable def muSeq (b : UnconditionalSchauderBasis ℕ 𝕜 X) (n : ℕ) : ℝ :=
  ‖∑ i ∈ Finset.range n, b.coord i‖

theorem muSeq_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) (n : ℕ) :
    muSeq b n = ‖∑ i ∈ Finset.range n, b.coord i‖ :=
  rfl

@[simp]
theorem muSeq_apply (b : UnconditionalSchauderBasis ℕ 𝕜 X) (n : ℕ) :
    muSeq b n = ‖∑ i ∈ Finset.range n, b.coord i‖ :=
  rfl

theorem muSeq_zero (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    muSeq b 0 = 0 := by
  simp [muSeq]

theorem lambdaSeq_dualBasis [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X) (n : ℕ) :
    lambdaSeq b.dualBasis n = muSeq b n := by
  rw [lambdaSeq_apply, muSeq_apply, ← Submodule.norm_coe, Submodule.coe_sum]
  simp

private noncomputable def projConst (b : UnconditionalSchauderBasis ℕ 𝕜 X) : ℝ :=
  max (b.nnNormProjBound : ℝ) 1

private lemma one_le_projConst (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    1 ≤ projConst b :=
  le_max_right _ _

private lemma pos_projConst (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    0 < projConst b :=
  lt_of_lt_of_le zero_lt_one (one_le_projConst b)

private lemma norm_proj_le_projConst [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (S : Finset ℕ) :
    ‖b.proj S‖ ≤ projConst b :=
  le_trans (b.norm_proj_le_nnNormProjBound S) (le_max_left _ _)

private lemma norm_sum_mul_smul_le [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (A : Finset ℕ) {w : ℕ → 𝕜} {t : ℝ} (ht : 0 ≤ t) (hw : ∀ i ∈ A, ‖w i‖ ≤ t)
    (c : ℕ → 𝕜) :
    ‖∑ i ∈ A, (w i * c i) • b i‖ ≤ 4 * t * projConst b * ‖∑ i ∈ A, c i • b i‖ := by
  have heq : ∑ i ∈ A, (w i * c i) • b i =
      ∑ i ∈ A, w i • b.coord i (∑ j ∈ A, c j • b j) • b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [b.coord_sum c hi, mul_smul]
  rw [heq]
  exact b.norm_sum_smul_coord_smul_le (norm_proj_le_projConst b) A ht hw _

private lemma lambdaSeq_pos (b : UnconditionalSchauderBasis ℕ 𝕜 X) {n : ℕ} (hn : 1 ≤ n) :
    0 < lambdaSeq b n := by
  rw [lambdaSeq_apply, norm_pos_iff]
  intro h0
  have h1 : b.coord 0 (∑ i ∈ Finset.range n, b i) = 1 := by
    have hsum : ∑ i ∈ Finset.range n, b i = ∑ i ∈ Finset.range n, (1 : 𝕜) • b i := by simp
    rw [hsum, b.coord_sum _ (Finset.mem_range.mpr (by omega))]
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

private lemma muSeq_pos (b : UnconditionalSchauderBasis ℕ 𝕜 X) {n : ℕ} (hn : 1 ≤ n) :
    0 < muSeq b n := by
  rw [muSeq_apply, norm_pos_iff]
  intro h0
  have h1 : (∑ i ∈ Finset.range n, b.coord i) (b 0) = 1 := by
    simp only [FunLike.coe_sum, Finset.sum_apply, b.ortho, Pi.single_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; simp [hi0]
    · intro h0'; exact absurd (Finset.mem_range.mpr (by omega)) h0'
  rw [h0] at h1
  simp at h1

private lemma lambdaSeq_le_of_le [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {m n : ℕ} (hmn : m ≤ n) :
    lambdaSeq b m ≤ projConst b * lambdaSeq b n := by
  have hproj : b.proj (Finset.range m) (∑ i ∈ Finset.range n, b i) = ∑ i ∈ Finset.range m, b i := by
    rw [b.proj_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have h1 : ∑ j ∈ Finset.range n, b j = ∑ j ∈ Finset.range n, (1 : 𝕜) • b j := by simp
    rw [h1, b.coord_sum _ (Finset.range_mono hmn hi), one_smul]
  rw [lambdaSeq_apply, lambdaSeq_apply, ← hproj]
  calc ‖b.proj (Finset.range m) (∑ i ∈ Finset.range n, b i)‖
      ≤ ‖b.proj (Finset.range m)‖ * ‖∑ i ∈ Finset.range n, b i‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ projConst b * ‖∑ i ∈ Finset.range n, b i‖ :=
        mul_le_mul_of_nonneg_right (norm_proj_le_projConst b _) (norm_nonneg _)

private lemma sum_range_mul_eq_sum_finBlock (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (m n : ℕ) (c : 𝕜) :
    ∑ i ∈ Finset.range m, c • finBlockBasis b n (fun _ ↦ (1 : 𝕜)) i =
      c • ∑ k ∈ Finset.range (m * n), b k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add, ← smul_add]
    congr 1
    simp only [finBlockBasis_apply, one_smul, Nat.add_comm]

/-- A subsymmetric unconditional Schauder basis on `ℕ` is seminormalized. -/
theorem isSeminormalized_of_isSubsymmetric {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) :
    b.IsSeminormalized := by
  obtain ⟨K, hK1, hsub⟩ := (b.isSubsymmetric_def).1 hb
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hb0 : 0 < ‖b 0‖ := by
    have h1 : ‖b 0‖ = lambdaSeq b 1 := by simp [lambdaSeq]
    rw [h1]
    exact lambdaSeq_pos b le_rfl
  rw [b.isSeminormalized_iff]
  refine ⟨⟨‖b 0‖ / K, div_pos hb0 hK0, fun i ↦ ?_⟩, ⟨K * ‖b 0‖, fun i ↦ ?_⟩⟩
  · have hsub_i := hsub (fun k ↦ i + k) (fun _ _ hac ↦ Nat.add_lt_add_left hac i)
    rw [b.isKEquivalentToSeq_def] at hsub_i
    have hbound := (hsub_i.2 {0} (fun _ ↦ 1)).2
    simp only [Finset.sum_singleton, one_smul, add_zero] at hbound
    rwa [div_le_iff₀ hK0, mul_comm]
  · have hsub_i := hsub (fun k ↦ i + k) (fun _ _ hac ↦ Nat.add_lt_add_left hac i)
    rw [b.isKEquivalentToSeq_def] at hsub_i
    have hbound := (hsub_i.2 {0} (fun _ ↦ 1)).1
    simp only [Finset.sum_singleton, one_smul, add_zero, one_div, inv_mul_le_iff₀ hK0] at hbound
    exact hbound

/-- The dual basic sequence `b.dualBasis` of a subsymmetric unconditional basis `b` on `ℕ` is
also subsymmetric. -/
theorem isSubsymmetric_dualBasis [CompleteSpace X] {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) :
    b.dualBasis.IsSubsymmetric := by
  obtain ⟨K_s, hKs1, hsub⟩ := (b.isSubsymmetric_def).1 hb
  set C_u : ℝ := projConst b
  have hK1 : 1 ≤ K_s * C_u := one_le_mul_of_one_le_of_one_le hKs1 (one_le_projConst b)
  rw [b.dualBasis.isSubsymmetric_def]
  refine ⟨K_s * C_u, hK1, fun φ hφ ↦ ?_⟩
  rw [b.dualBasis.isKEquivalentToSeq_def]
  refine ⟨hK1, fun A a ↦ ?_⟩
  let f : StrongDual 𝕜 X := ∑ i ∈ A, a i • b.coord i
  let g : StrongDual 𝕜 X := ∑ i ∈ A, a i • b.coord (φ i)
  have hf_norm : ‖∑ i ∈ A, a i • b.dualBasis i‖ = ‖f‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_sum]; simp [f]
  have hg_norm : ‖∑ i ∈ A, a i • b.dualBasis (φ i)‖ = ‖g‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_sum]; simp [g]
  have hf_le_g : ‖f‖ ≤ K_s * C_u * ‖g‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    let y : X := ∑ j ∈ A, b.coord j x • b (φ j)
    have hfx : f x = g y := by
      simp only [f, g, y, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [b.ortho, mul_comm]
      · intro j _ hji
        have hne : φ j ≠ φ i := fun h ↦ hji (hφ.injective h)
        simp [b.ortho, hne]
      · intro hiA; exact absurd hi hiA
    have hy_norm : ‖y‖ ≤ K_s * C_u * ‖x‖ := by
      calc ‖y‖ ≤ K_s * ‖∑ j ∈ A, b.coord j x • b j‖ :=
            (hsub φ hφ).norm_seq_sum_le A (fun j ↦ b.coord j x)
        _ ≤ K_s * (C_u * ‖x‖) := by
            rw [← b.proj_apply]
            exact mul_le_mul_of_nonneg_left
              ((b.proj A).le_of_opNorm_le (norm_proj_le_projConst b A) x) (by linarith)
        _ = K_s * C_u * ‖x‖ := by ring
    calc ‖f x‖ ≤ ‖g‖ * ‖y‖ := by rw [hfx]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ K_s * C_u * ‖g‖ * ‖x‖ := by nlinarith [norm_nonneg g, hy_norm]
  have hg_le_f : ‖g‖ ≤ K_s * C_u * ‖f‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    let y : X := ∑ j ∈ A, b.coord (φ j) x • b j
    have hgx : g x = f y := by
      simp only [f, g, y, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [b.ortho, mul_comm]
      · intro j _ hji; simp [b.ortho, hji]
      · intro hiA; exact absurd hi hiA
    have hy_norm : ‖y‖ ≤ K_s * C_u * ‖x‖ := by
      have hproj_eq : ∑ j ∈ A, b.coord (φ j) x • b (φ j) = b.proj (A.image φ) x := by
        rw [b.proj_apply, Finset.sum_image (fun _ _ _ _ hij ↦ hφ.injective hij)]
      calc ‖y‖ ≤ K_s * ‖∑ j ∈ A, b.coord (φ j) x • b (φ j)‖ :=
            (hsub φ hφ).norm_basis_sum_le A (fun j ↦ b.coord (φ j) x)
        _ ≤ K_s * (C_u * ‖x‖) := by
            rw [hproj_eq]
            exact mul_le_mul_of_nonneg_left
              ((b.proj (A.image φ)).le_of_opNorm_le (norm_proj_le_projConst b _) x) (by linarith)
        _ = K_s * C_u * ‖x‖ := by ring
    calc ‖g x‖ ≤ ‖f‖ * ‖y‖ := by rw [hgx]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ K_s * C_u * ‖f‖ * ‖x‖ := by nlinarith [norm_nonneg f, hy_norm]
  rw [hf_norm, hg_norm, one_div, inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one hK1)]
  exact ⟨hg_le_f, hf_le_g⟩

end SequencesAndHelpers

section Step1AndStep2

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- **Step 1 (`main.tex:238-245`, quasi-multiplicativity)**: under uniform `K`-equivalence of
finitely supported unit-vector block bases, `λ(n) = ‖∑ i ∈ Finset.range n, b i‖` satisfies
`(1 / K) * (λ(m) * λ(n)) ≤ λ(m * n) ≤ K * (λ(m) * λ(n))` for all `m, n ≥ 1`. -/
theorem step1_quasiMultiplicative {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (h2 : HasUniformFinBlockEquiv b) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (1 / K) * (lambdaSeq b m * lambdaSeq b n) ≤ lambdaSeq b (m * n) ∧
        lambdaSeq b (m * n) ≤ K * (lambdaSeq b m * lambdaSeq b n) := by
  obtain ⟨K, hK1, hblock⟩ := (hasUniformFinBlockEquiv_def b).1 h2
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨K, hK1, fun m n hm hn ↦ ?_⟩
  have hln_pos : 0 < lambdaSeq b n := lambdaSeq_pos b hn
  let c : 𝕜 := (RCLike.ofReal (lambdaSeq b n))⁻¹
  have hc_norm : ‖c‖ = (lambdaSeq b n)⁻¹ := by simp [c, norm_inv]
  have hunit : ‖finBlockBasis b n (fun _ ↦ c) 0‖ = 1 := by
    rw [finBlockBasis_zero_eq, ← Finset.smul_sum, norm_smul, hc_norm, ← lambdaSeq_apply]
    exact inv_mul_cancel₀ hln_pos.ne'
  have hkeq := hblock n (fun _ ↦ c) hn hunit
  rw [b.isKEquivalentToSeq_def] at hkeq
  have hsum_eq :
      ∑ i ∈ Finset.range m, (1 : 𝕜) • finBlockBasis b n (fun _ ↦ c) i =
        c • ∑ k ∈ Finset.range (m * n), b k := by
    have h1 : ∀ i : ℕ, (1 : 𝕜) • finBlockBasis b n (fun _ ↦ c) i =
        c • finBlockBasis b n (fun _ ↦ (1 : 𝕜)) i := fun i ↦ by
      simp [finBlockBasis_apply, Finset.smul_sum]
    simp_rw [h1]
    exact sum_range_mul_eq_sum_finBlock b m n c
  have hbounds := hkeq.2 (Finset.range m) (fun _ ↦ (1 : 𝕜))
  have hnorm_lhs :
      ‖∑ i ∈ Finset.range m, (1 : 𝕜) • finBlockBasis b n (fun _ ↦ c) i‖ =
        (lambdaSeq b n)⁻¹ * lambdaSeq b (m * n) := by
    rw [hsum_eq, norm_smul, hc_norm]; rfl
  have hnorm_rhs : ‖∑ i ∈ Finset.range m, (1 : 𝕜) • b i‖ = lambdaSeq b m := by
    simp [lambdaSeq_apply]
  rw [hnorm_lhs, hnorm_rhs] at hbounds
  refine ⟨?_, ?_⟩
  · have h3 : lambdaSeq b m * lambdaSeq b n ≤ K * lambdaSeq b (m * n) := by
      calc lambdaSeq b m * lambdaSeq b n
          ≤ (K * ((lambdaSeq b n)⁻¹ * lambdaSeq b (m * n))) * lambdaSeq b n :=
            mul_le_mul_of_nonneg_right hbounds.2 hln_pos.le
        _ = K * (((lambdaSeq b n)⁻¹ * lambdaSeq b n) * lambdaSeq b (m * n)) := by ring
        _ = K * lambdaSeq b (m * n) := by rw [inv_mul_cancel₀ hln_pos.ne', one_mul]
    rwa [one_div, inv_mul_le_iff₀ hK0]
  · have h1' := hbounds.1
    rw [one_div, inv_mul_le_iff₀ hK0, inv_mul_le_iff₀ hln_pos] at h1'
    have hcomm : lambdaSeq b n * (K * lambdaSeq b m) = K * (lambdaSeq b m * lambdaSeq b n) := by
      ring
    linarith

/-- **Step 1 (`main.tex:246-250`, growth dichotomy)**: for a seminormalized unconditional basis
`b` satisfying `HasUniformFinBlockEquiv b`, either `b` is equivalent to the unit vector basis of
`C₀(ℕ, 𝕜)` or there exist `1 ≤ p` and `C > 0` with
`(1 / C) * n ^ (1 / p) ≤ λ(n) ≤ C * n ^ (1 / p)` for all `n ≥ 1`. -/
theorem step1_lambda_dichotomy {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSeminormalized) (h2 : HasUniformFinBlockEquiv b) :
    b.IsEquivalent (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) ∨
      ∃ p : ℝ, 1 ≤ p ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (1 / C) * (n : ℝ) ^ (1 / p) ≤ lambdaSeq b n ∧
          lambdaSeq b n ≤ C * (n : ℝ) ^ (1 / p) := by
  obtain ⟨K, hK1, hqmult⟩ := step1_quasiMultiplicative h2
  obtain ⟨_, ⟨M, hupp⟩⟩ := b.isSeminormalized_iff.1 hb
  let M₀ : ℝ := max M 1
  have hM₀ : 0 < M₀ := by positivity
  have hlin : ∀ n : ℕ, 1 ≤ n → lambdaSeq b n ≤ M₀ * (n : ℝ) := fun n _ ↦ by
    calc lambdaSeq b n = ‖∑ i ∈ Finset.range n, b i‖ := rfl
      _ ≤ ∑ i ∈ Finset.range n, ‖b i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range n, M₀ := Finset.sum_le_sum fun i _ ↦
            le_trans (hupp i) (le_max_left _ _)
      _ = M₀ * (n : ℝ) := by simp [mul_comm]
  rcases UnconditionalSchauderBasis.exists_rpow_bounds_of_quasiMultiplicative
      hK1 (one_le_projConst b) hM₀ (fun _ hn ↦ lambdaSeq_pos b hn)
      (fun _ _ _ hmn ↦ lambdaSeq_le_of_le b hmn) hlin (fun m hm n hn ↦ hqmult m n hm hn)
      with ⟨B, hB⟩ | hrpow
  · left
    refine b.isEquivalent_zeroAtInfty_of_bddAbove_norm_sum_one hb ⟨max B 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp
    | succ n => exact le_trans (hB ⟨n, rfl⟩) (le_max_left _ _)
  · exact Or.inr hrpow

/-- **Step 2 (`main.tex:252-260`, Lindenstrauss–Tzafriri Proposition 3.a.6)**: for a subsymmetric
unconditional Schauder basis `b` on `ℕ`,
`n ≤ λ(n) * μ(n) ≤ 4 * (max (b.nnnormProjBound : ℝ) 1) ^ 2 * K_s * n` for all `n ≥ 1`. -/
theorem lt_prop_3_a_6_subsymmetric {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) :
    ∃ K_s : ℝ, 1 ≤ K_s ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ≤ lambdaSeq b n * muSeq b n ∧
        lambdaSeq b n * muSeq b n ≤
          4 * (max (b.nnNormProjBound : ℝ) 1) ^ 2 * K_s * (n : ℝ) := by
  obtain ⟨K_s, hKs1, hsub⟩ := (b.isSubsymmetric_def).1 hb
  set C_u : ℝ := projConst b
  have hCu1 : 1 ≤ C_u := one_le_projConst b
  refine ⟨K_s, hKs1, fun n hn ↦ ⟨?_, ?_⟩⟩
  · let g : StrongDual 𝕜 X := ∑ i ∈ Finset.range n, b.coord i
    let x : X := ∑ j ∈ Finset.range n, b j
    have hgx : g x = (n : 𝕜) := by
      simp only [g, x, FunLike.coe_sum, Finset.sum_apply, map_sum, b.ortho]
      simp [Finset.filter_true_of_mem fun _ hx ↦ Finset.mem_range.mp hx]
    calc (n : ℝ) = ‖g x‖ := by rw [hgx, RCLike.norm_natCast (K := 𝕜)]
      _ ≤ ‖g‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = lambdaSeq b n * muSeq b n := by simp [g, x, lambdaSeq, muSeq, mul_comm]
  · let x : X := ∑ j ∈ Finset.range n, b j
    obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector 𝕜 x (lambdaSeq_pos b hn).ne'
    let c : ℕ → 𝕜 := fun r ↦ f (b r)
    have hsum_c : ∑ r ∈ Finset.range n, c r = RCLike.ofReal (lambdaSeq b n) := by
      simpa [c, x, map_sum, lambdaSeq_apply] using hfx
    let fShift : ℕ → StrongDual 𝕜 X := fun s ↦
      ∑ j ∈ Finset.range n, c ((j + s) % n) • b.coord j
    have hsum_shift :
        ∑ s ∈ Finset.range n, fShift s =
          (RCLike.ofReal (K := 𝕜) (lambdaSeq b n)) • ∑ j ∈ Finset.range n, b.coord j := by
      ext y
      simp only [fShift, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      rw [← Finset.sum_mul]; congr 1
      have hbij : ∑ s ∈ Finset.range n, c ((j + s) % n) = ∑ r ∈ Finset.range n, c r := by
        refine Finset.sum_nbij (fun s ↦ (j + s) % n)
          (fun s _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) ?_ ?_ (fun _ _ ↦ rfl)
        · intro s₁ hs₁ s₂ hs₂ heq
          have hs₁_lt := Finset.mem_range.mp hs₁; have hs₂_lt := Finset.mem_range.mp hs₂
          have hmod : (j + s₁) % n = (j + s₂) % n := heq
          by_cases h1 : j + s₁ < n <;> by_cases h2 : j + s₂ < n
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt h2] at hmod; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · intro r hr
          have hr_lt := Finset.mem_range.mp hr
          by_cases hjr : j ≤ r
          · exact ⟨r - j, Finset.mem_range.mpr (by omega), by
              dsimp only; rw [show j + (r - j) = r by omega, Nat.mod_eq_of_lt hr_lt]⟩
          · exact ⟨n + r - j, Finset.mem_range.mpr (by omega), by
              dsimp only
              rw [show j + (n + r - j) = n + r by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hr_lt]⟩
      rw [hbij, hsum_c]
    have hshift_norm : ∀ s ∈ Finset.range n, ‖fShift s‖ ≤ 4 * C_u ^ 2 * K_s := by
      intro s hs
      have hs_lt := Finset.mem_range.mp hs
      have hsplit : Finset.range n = Finset.Ico 0 (n - s) ∪ Finset.Ico (n - s) n := by
        rw [Finset.range_eq_Ico]
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.sub_le n s)).symm
      let g₁ : StrongDual 𝕜 X := ∑ j ∈ Finset.Ico 0 (n - s), c (j + s) • b.coord j
      let g₂ : StrongDual 𝕜 X := ∑ j ∈ Finset.Ico (n - s) n, c (j + s - n) • b.coord j
      have hfShift_eq : fShift s = g₁ + g₂ := by
        simp only [fShift, g₁, g₂, hsplit,
          Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (n - s) n)]
        congr 1
        · exact Finset.sum_congr rfl fun j hj ↦ by
            have := (Finset.mem_Ico.mp hj).2; rw [Nat.mod_eq_of_lt (by omega)]
        · exact Finset.sum_congr rfl fun j hj ↦ by
            obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hg₁_norm : ‖g₁‖ ≤ K_s * C_u := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro y
        have heval : g₁ y = f (∑ j ∈ Finset.Ico 0 (n - s), b.coord j y • b (j + s)) := by
          simp [g₁, c, map_sum, map_smul, mul_comm]
        rw [heval]
        calc ‖f (∑ j ∈ Finset.Ico 0 (n - s), b.coord j y • b (j + s))‖
            ≤ ‖f‖ * ‖∑ j ∈ Finset.Ico 0 (n - s), b.coord j y • b (j + s)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ K_s * ‖∑ j ∈ Finset.Ico 0 (n - s), b.coord j y • b j‖ := by
              rw [hf_norm, one_mul]
              exact (hsub (fun j ↦ j + s)
                (fun _ _ hac ↦ Nat.add_lt_add_right hac s)).norm_seq_sum_le _ _
          _ ≤ K_s * (C_u * ‖y‖) := by
              rw [← b.proj_apply]
              exact mul_le_mul_of_nonneg_left
                ((b.proj _).le_of_opNorm_le (norm_proj_le_projConst b _) y) (by linarith)
          _ = K_s * C_u * ‖y‖ := by ring
      have hg₂_norm : ‖g₂‖ ≤ K_s * C_u := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro y
        let shiftBack : ℕ → ℕ := fun j ↦ j - (n - s)
        let I₂Shift : Finset ℕ := (Finset.Ico (n - s) n).image shiftBack
        have himage : ∀ g : ℕ → X,
            ∑ j ∈ Finset.Ico (n - s) n, g j = ∑ r ∈ I₂Shift, g (r + (n - s)) := fun g ↦ by
          rw [Finset.sum_image]
          · exact Finset.sum_congr rfl fun j hj ↦ by
              have := (Finset.mem_Ico.mp hj).1
              rw [show shiftBack j + (n - s) = j by dsimp [shiftBack]; omega]
          · intro j₁ hj₁ j₂ hj₂ heq
            have := (Finset.mem_Ico.mp hj₁).1; have := (Finset.mem_Ico.mp hj₂).1
            dsimp [shiftBack] at heq; omega
        have heval : g₂ y = f (∑ r ∈ I₂Shift, b.coord (r + (n - s)) y • b r) := by
          have h1 : g₂ y = f (∑ j ∈ Finset.Ico (n - s) n, b.coord j y • b (shiftBack j)) := by
            simp only [g₂, shiftBack, c, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, map_sum, map_smul]
            exact Finset.sum_congr rfl fun j hj ↦ by
              have := (Finset.mem_Ico.mp hj).1
              rw [show j + s - n = j - (n - s) by omega, mul_comm]
          rw [h1, himage]
          congr 1
          exact Finset.sum_congr rfl fun r hr ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
            have := (Finset.mem_Ico.mp hj).1
            dsimp only [shiftBack]
            rw [show j - (n - s) + (n - s) - (n - s) = j - (n - s) by omega]
        rw [heval]
        calc ‖f (∑ r ∈ I₂Shift, b.coord (r + (n - s)) y • b r)‖
            ≤ ‖f‖ * ‖∑ r ∈ I₂Shift, b.coord (r + (n - s)) y • b r‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ K_s * ‖∑ r ∈ I₂Shift, b.coord (r + (n - s)) y • b (r + (n - s))‖ := by
              rw [hf_norm, one_mul]
              exact (hsub (fun r ↦ r + (n - s))
                (fun _ _ hac ↦ Nat.add_lt_add_right hac (n - s))).norm_basis_sum_le _ _
          _ ≤ K_s * (C_u * ‖y‖) := by
              rw [← himage (fun j ↦ b.coord j y • b j), ← b.proj_apply]
              exact mul_le_mul_of_nonneg_left
                ((b.proj _).le_of_opNorm_le (norm_proj_le_projConst b _) y) (by linarith)
          _ = K_s * C_u * ‖y‖ := by ring
      calc ‖fShift s‖ ≤ ‖g₁‖ + ‖g₂‖ := by rw [hfShift_eq]; exact norm_add_le _ _
        _ ≤ 2 * K_s * C_u := by linarith [hg₁_norm, hg₂_norm]
        _ ≤ 4 * C_u ^ 2 * K_s := by nlinarith [sq_nonneg (C_u - 1)]
    have hnorm_total : ‖∑ s ∈ Finset.range n, fShift s‖ = lambdaSeq b n * muSeq b n := by
      rw [hsum_shift, norm_smul, RCLike.norm_ofReal (K := 𝕜), abs_of_pos (lambdaSeq_pos b hn),
        muSeq_apply]
    calc lambdaSeq b n * muSeq b n = ‖∑ s ∈ Finset.range n, fShift s‖ := hnorm_total.symm
      _ ≤ ∑ s ∈ Finset.range n, ‖fShift s‖ := norm_sum_le _ _
      _ ≤ ∑ _s ∈ Finset.range n, (4 * C_u ^ 2 * K_s) := Finset.sum_le_sum hshift_norm
      _ = 4 * C_u ^ 2 * K_s * (n : ℝ) := by simp [mul_comm]

/-- **Step 2 (`main.tex:252-260`)**: combining Step 1's power-law bounds for `λ(n)` with
`lt_prop_3_a_6_subsymmetric` yields `(1 / C₂) * n ^ (1 / q) ≤ μ(n) ≤ C₂ * n ^ (1 / q)` for
`1 < p` and `q = p / (p - 1)`. -/
theorem step2_dual_mu_bounds {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) {p C₁ : ℝ} (hp : 1 < p) (hC₁ : 0 < C₁)
    (hlam : ∀ n : ℕ, 1 ≤ n →
      (1 / C₁) * (n : ℝ) ^ (1 / p) ≤ lambdaSeq b n ∧
        lambdaSeq b n ≤ C₁ * (n : ℝ) ^ (1 / p)) :
    let q : ℝ := p / (p - 1)
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
      (1 / C₂) * (n : ℝ) ^ (1 / q) ≤ muSeq b n ∧
        muSeq b n ≤ C₂ * (n : ℝ) ^ (1 / q) := by
  intro q
  obtain ⟨K_s, hKs1, hlt⟩ := lt_prop_3_a_6_subsymmetric hb
  set C_LT : ℝ := 4 * (projConst b) ^ 2 * K_s
  have hCLT1 : 1 ≤ C_LT := by
    have hCu1 : 1 ≤ projConst b := one_le_projConst b
    nlinarith [sq_nonneg (projConst b - 1)]
  have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  have hinv_sum : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  set C₂ : ℝ := C₁ * C_LT
  refine ⟨C₂, mul_pos hC₁ (by linarith), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod_rpow : (n : ℝ) ^ (1 / p) * (n : ℝ) ^ (1 / q) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, hinv_sum, Real.rpow_one]
  have hpos_p : 0 < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hn_pos _
  refine ⟨?_, ?_⟩
  · have hmul : (n : ℝ) ≤ (n : ℝ) ^ (1 / p) * (C₁ * muSeq b n) := by
      have h1 := le_trans (hlt n hn).1 (mul_le_mul_of_nonneg_right (hlam n hn).2 (norm_nonneg _))
      have hrew : (C₁ * (n : ℝ) ^ (1 / p)) * muSeq b n =
          (n : ℝ) ^ (1 / p) * (C₁ * muSeq b n) := by ring
      linarith [h1, hrew]
    rw [one_div, inv_mul_le_iff₀ (mul_pos hC₁ (by linarith))]
    have hC₁_le : C₁ ≤ C₂ := le_mul_of_one_le_right hC₁.le hCLT1
    apply le_of_mul_le_mul_left _ hpos_p
    calc (n : ℝ) ^ (1 / p) * (n : ℝ) ^ (1 / q) = (n : ℝ) := hprod_rpow
      _ ≤ (n : ℝ) ^ (1 / p) * (C₁ * muSeq b n) := hmul
      _ ≤ (n : ℝ) ^ (1 / p) * (C₂ * muSeq b n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₁_le (norm_nonneg _)) hpos_p.le
  · have h2 := (hlam n hn).1
    rw [one_div, inv_mul_le_iff₀ hC₁] at h2
    apply le_of_mul_le_mul_left _ hpos_p
    calc (n : ℝ) ^ (1 / p) * muSeq b n
        ≤ C₁ * (lambdaSeq b n * muSeq b n) := by
          have hrew : (C₁ * lambdaSeq b n) * muSeq b n = C₁ * (lambdaSeq b n * muSeq b n) := by ring
          have hmu0 : 0 ≤ muSeq b n := norm_nonneg _
          linarith [mul_le_mul_of_nonneg_right h2 hmu0, hrew]
      _ ≤ C₁ * (C_LT * (n : ℝ)) := mul_le_mul_of_nonneg_left (hlt n hn).2 hC₁.le
      _ = C₁ * C_LT * ((n : ℝ) ^ (1 / p) * (n : ℝ) ^ (1 / q)) := by rw [hprod_rpow]; ring
      _ = (n : ℝ) ^ (1 / p) * (C₂ * (n : ℝ) ^ (1 / q)) := by dsimp [C₂]; ring

end Step1AndStep2

section Step3AndStep5

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private def tensorLen (N : ℕ) : ℕ → ℕ
  | 0 => N
  | m + 1 => tensorLen N m * tensorLen N m

private lemma one_le_tensorLen {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : 1 ≤ tensorLen N m := by
  induction m with
  | zero => exact hN
  | succ m ih => exact Nat.mul_pos ih ih

private def tensorCoeff {N : ℕ} (hN : 1 ≤ N) (a : Fin N → 𝕜) : (m : ℕ) → Fin (tensorLen N m) → 𝕜
  | 0 => a
  | m + 1 => fun idx ↦
      have hm : 0 < tensorLen N m := Nat.pos_of_ne_zero (by have := one_le_tensorLen hN m; omega)
      tensorCoeff hN a m ⟨idx.val / tensorLen N m, Nat.div_lt_of_lt_mul idx.isLt⟩ *
        tensorCoeff hN a m ⟨idx.val % tensorLen N m, Nat.mod_lt _ hm⟩

private lemma tensorCoeff_sum_rpow_le_one {N : ℕ} (hN : 1 ≤ N) (a : Fin N → 𝕜) {p : ℝ}
    (ha : ∑ i : Fin N, ‖a i‖ ^ p ≤ 1) (m : ℕ) :
    ∑ idx : Fin (tensorLen N m), ‖tensorCoeff hN a m idx‖ ^ p ≤ 1 := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    let L : ℕ := tensorLen N m
    have hL : 0 < L := Nat.pos_of_ne_zero (by have := one_le_tensorLen hN m; omega)
    have heq :
        ∑ idx : Fin (L * L), ‖tensorCoeff hN a (m + 1) idx‖ ^ p =
          ∑ sr : Fin L × Fin L, ‖tensorCoeff hN a m sr.1‖ ^ p * ‖tensorCoeff hN a m sr.2‖ ^ p := by
      refine Fintype.sum_equiv (finProdFinEquiv : Fin L × Fin L ≃ Fin (L * L)).symm _ _ fun idx ↦ ?_
      have hfst : ((finProdFinEquiv : Fin L × Fin L ≃ Fin (L * L)).symm idx).1 =
          ⟨idx.val / L, Nat.div_lt_of_lt_mul idx.isLt⟩ := by ext; simp [finProdFinEquiv]
      have hsnd : ((finProdFinEquiv : Fin L × Fin L ≃ Fin (L * L)).symm idx).2 =
          ⟨idx.val % L, Nat.mod_lt _ hL⟩ := by ext; simp [finProdFinEquiv]
      simp only [tensorCoeff, L, hfst, hsnd, norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    calc ∑ idx : Fin (L * L), ‖tensorCoeff hN a (m + 1) idx‖ ^ p
        = ∑ sr : Fin L × Fin L, ‖tensorCoeff hN a m sr.1‖ ^ p * ‖tensorCoeff hN a m sr.2‖ ^ p := heq
      _ = (∑ s : Fin L, ‖tensorCoeff hN a m s‖ ^ p) *
            (∑ r : Fin L, ‖tensorCoeff hN a m r‖ ^ p) := by
          rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ ≤ 1 * (∑ r : Fin L, ‖tensorCoeff hN a m r‖ ^ p) :=
          mul_le_mul_of_nonneg_right ih
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ 1 := by simpa using ih

private lemma tensorCoeff_lower_bound {N : ℕ} (hN : 1 ≤ N) (a : Fin N → 𝕜) {δ : ℝ}
    (hδ : 0 ≤ δ) (hlow : ∀ i : Fin N, a i ≠ 0 → δ ≤ ‖a i‖) (m : ℕ)
    (idx : Fin (tensorLen N m)) (hidx : tensorCoeff hN a m idx ≠ 0) :
    δ ^ (2 ^ m) ≤ ‖tensorCoeff hN a m idx‖ := by
  induction m with
  | zero => rw [pow_zero, pow_one]; exact hlow idx hidx
  | succ m ih =>
    simp only [tensorCoeff, ne_eq, mul_eq_zero, not_or] at hidx
    calc δ ^ (2 ^ (m + 1)) = δ ^ (2 ^ m) * δ ^ (2 ^ m) := by rw [pow_succ, pow_mul, sq]
      _ ≤ ‖tensorCoeff hN a m _‖ * ‖tensorCoeff hN a m _‖ :=
          mul_le_mul (ih _ hidx.1) (ih _ hidx.2) (pow_nonneg hδ _) (norm_nonneg _)
      _ = ‖tensorCoeff hN a (m + 1) idx‖ := by simp [tensorCoeff, norm_mul]

omit [CompleteSpace X] in
private lemma tensor_norm_lower_bound {b : UnconditionalSchauderBasis ℕ 𝕜 X} {K : ℝ}
    (hK : 1 ≤ K)
    (hblock : ∀ (m : ℕ) (coeff : ℕ → 𝕜),
      1 ≤ m → ‖finBlockBasis b m coeff 0‖ = 1 → b.IsKEquivalentToSeq K (finBlockBasis b m coeff))
    {N : ℕ} (hN : 1 ≤ N) (a : Fin N → 𝕜) (m : ℕ) :
    ‖∑ i : Fin N, a i • b i.val‖ ^ (2 ^ m) ≤
      K ^ (2 ^ m - 1) * ‖∑ idx : Fin (tensorLen N m), tensorCoeff hN a m idx • b idx.val‖ := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let v : ℕ → X := fun k ↦ ∑ idx : Fin (tensorLen N k), tensorCoeff hN a k idx • b idx.val
  change ‖v 0‖ ^ (2 ^ m) ≤ K ^ (2 ^ m - 1) * ‖v m‖
  have hstep : ∀ k : ℕ, ‖v k‖ ^ 2 ≤ K * ‖v (k + 1)‖ := by
    intro k
    by_cases hvk : v k = 0
    · rw [hvk, norm_zero, sq, zero_mul]; exact mul_nonneg hK0.le (norm_nonneg _)
    · have hvk_pos : 0 < ‖v k‖ := norm_pos_iff.mpr hvk
      let L : ℕ := tensorLen N k
      have hL1 : 1 ≤ L := one_le_tensorLen hN k
      have hL0 : 0 < L := Nat.pos_of_ne_zero (by omega)
      let c_ext : ℕ → 𝕜 := fun r ↦
        if hr : r < L then (RCLike.ofReal (K := 𝕜) ‖v k‖)⁻¹ * tensorCoeff hN a k ⟨r, hr⟩ else 0
      have h0_eq : finBlockBasis b L c_ext 0 = (RCLike.ofReal (K := 𝕜) ‖v k‖)⁻¹ • v k := by
        rw [finBlockBasis_zero_eq, Finset.smul_sum, Finset.sum_fin_eq_sum_range]
        exact Finset.sum_congr rfl fun r hr ↦ by simp [c_ext, L, Finset.mem_range.mp hr, mul_smul]
      have hunit : ‖finBlockBasis b L c_ext 0‖ = 1 := by
        rw [h0_eq, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
        exact inv_mul_cancel₀ hvk_pos.ne'
      have hkeq := hblock L c_ext hL1 hunit
      rw [b.isKEquivalentToSeq_def] at hkeq
      let outer : ℕ → 𝕜 := fun s ↦ if hs : s < L then tensorCoeff hN a k ⟨s, hs⟩ else 0
      have houter_eq : ∑ s ∈ Finset.range L, outer s • b s = v k := by
        dsimp only [v]; rw [Finset.sum_fin_eq_sum_range]
        exact Finset.sum_congr rfl fun s hs ↦ by simp [outer, L, Finset.mem_range.mp hs]
      have hsum_eq :
          ∑ s ∈ Finset.range L, outer s • finBlockBasis b L c_ext s =
            (RCLike.ofReal (K := 𝕜) ‖v k‖)⁻¹ • v (k + 1) := by
        have h1 :
            ∑ s ∈ Finset.range L, outer s • finBlockBasis b L c_ext s =
              ∑ sr : Fin L × Fin L,
                ((RCLike.ofReal (K := 𝕜) ‖v k‖)⁻¹ *
                  (tensorCoeff hN a k sr.1 * tensorCoeff hN a k sr.2)) •
                  b (sr.1.val * L + sr.2.val) := by
          symm
          rw [Fintype.sum_prod_type, Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp only [outer, L, Finset.mem_range.mp hs, ↓reduceDIte, finBlockBasis_apply,
            Finset.smul_sum, Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          simp only [c_ext, L, Finset.mem_range.mp hr, ↓reduceDIte, smul_smul]; ring_nf
        rw [h1]; dsimp only [v]; rw [Finset.smul_sum]
        refine (Fintype.sum_equiv (finProdFinEquiv : Fin L × Fin L ≃ Fin (L * L)).symm
          _ _ fun idx ↦ ?_).symm
        have hfst : ((finProdFinEquiv : Fin L × Fin L ≃ Fin (L * L)).symm idx).1 =
            ⟨idx.val / L, Nat.div_lt_of_lt_mul idx.isLt⟩ := by ext; simp [finProdFinEquiv]
        have hsnd : ((finProdFinEquiv : Fin L × Fin L ≃ Fin (L * L)).symm idx).2 =
            ⟨idx.val % L, Nat.mod_lt _ hL0⟩ := by ext; simp [finProdFinEquiv]
        have hval : ((finProdFinEquiv : Fin L × Fin L ≃ Fin (L * L)).symm idx).1.val * L +
            ((finProdFinEquiv : Fin L × Fin L ≃ Fin (L * L)).symm idx).2.val = idx.val := by
          rw [hfst, hsnd]; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]
        simp only [tensorCoeff, L, hfst, hsnd, smul_smul]
        congr 2
        exact hval.symm
      have hlow := (hkeq.2 (Finset.range L) outer).2
      rw [houter_eq, hsum_eq, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm] at hlow
      calc ‖v k‖ ^ 2 = ‖v k‖ * ‖v k‖ := sq _
        _ ≤ ‖v k‖ * (K * (‖v k‖⁻¹ * ‖v (k + 1)‖)) := mul_le_mul_of_nonneg_left hlow hvk_pos.le
        _ = (‖v k‖ * ‖v k‖⁻¹) * (K * ‖v (k + 1)‖) := by ring
        _ = K * ‖v (k + 1)‖ := by rw [mul_inv_cancel₀ hvk_pos.ne', one_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hexp : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by rw [pow_succ]; omega
    calc ‖v 0‖ ^ (2 ^ (m + 1)) = (‖v 0‖ ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (K ^ (2 ^ m - 1) * ‖v m‖) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
      _ = K ^ (2 * (2 ^ m - 1)) * ‖v m‖ ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm]
      _ ≤ K ^ (2 * (2 ^ m - 1)) * (K * ‖v (m + 1)‖) :=
          mul_le_mul_of_nonneg_left (hstep m) (pow_nonneg hK0.le _)
      _ = K ^ (2 ^ (m + 1) - 1) * ‖v (m + 1)‖ := by
          rw [← mul_assoc, ← pow_succ, hexp]

omit [CompleteSpace X] in
private lemma norm_sum_orderEmb_le {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) {k : ℕ} (emb : Fin k ↪o ℕ) (a : Fin k → 𝕜) :
    ‖∑ r : Fin k, a r • b (emb r)‖ ≤
      Classical.choose ((b.isSubsymmetric_def).1 hb) * ‖∑ r : Fin k, a r • b r.val‖ := by
  obtain ⟨_, hsub⟩ := Classical.choose_spec ((b.isSubsymmetric_def).1 hb)
  let M : ℕ := (Finset.univ.image emb).sup id + 1
  let φ : ℕ → ℕ := fun r ↦ if hr : r < k then emb ⟨r, hr⟩ else M + r
  have hφ_mono : StrictMono φ := by
    intro r₁ r₂ hr12
    by_cases h₂ : r₂ < k
    · have h₁ : r₁ < k := Nat.lt_trans hr12 h₂
      simp only [φ, h₁, h₂, ↓reduceDIte]; exact emb.strictMono (Fin.mk_lt_mk.mpr hr12)
    · by_cases h₁ : r₁ < k
      · simp only [φ, h₁, h₂, ↓reduceDIte]
        have hle : emb ⟨r₁, h₁⟩ ≤ (Finset.univ.image emb).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨⟨r₁, h₁⟩, Finset.mem_univ _, rfl⟩)
        omega
      · simp only [φ, h₁, h₂, ↓reduceDIte]; omega
  have h1 : ∑ r : Fin k, a r • b (emb r) =
      ∑ r ∈ Finset.range k, (if hr : r < k then a ⟨r, hr⟩ else 0) • b (φ r) := by
    rw [Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun r hr ↦ by simp [φ, Finset.mem_range.mp hr]
  have h2' : ∑ r : Fin k, a r • b r.val =
      ∑ r ∈ Finset.range k, (if hr : r < k then a ⟨r, hr⟩ else 0) • b r := by
    rw [Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.mp hr]
  rw [h1, h2']
  exact (hsub φ hφ_mono).norm_seq_sum_le (Finset.range k) _

private lemma dyadic_shell_norm_le {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) {p C : ℝ} (hp : 1 < p) (hC : 0 < C)
    (hlam : ∀ n : ℕ, 1 ≤ n → lambdaSeq b n ≤ C * (n : ℝ) ^ (1 / p))
    {L : ℕ} (c : Fin L → 𝕜) (hc : ∑ idx : Fin L, ‖c idx‖ ^ p ≤ 1) (d : ℕ) :
    let K_s : ℝ := Classical.choose ((b.isSubsymmetric_def).1 hb)
    let S_d : Finset (Fin L) := Finset.univ.filter fun idx ↦
      (1 / 2 : ℝ) ^ (d + 1) < ‖c idx‖ ∧ ‖c idx‖ ≤ (1 / 2 : ℝ) ^ d
    ‖∑ idx ∈ S_d, c idx • b idx.val‖ ≤ 8 * projConst b * K_s * C := by
  intro K_s S_d
  obtain ⟨hKs1, _⟩ := Classical.choose_spec ((b.isSubsymmetric_def).1 hb)
  have hKs0 : 0 < K_s := lt_of_lt_of_le zero_lt_one hKs1
  set C_u : ℝ := projConst b
  have hCu0 : 0 ≤ C_u := (pos_projConst b).le
  by_cases hSd : S_d = ∅
  · rw [hSd, Finset.sum_empty, norm_zero]; positivity
  · have hSd_ne : S_d.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSd
    let k : ℕ := S_d.card
    have hk1 : 1 ≤ k := Finset.card_pos.mpr hSd_ne
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    let iso : Fin k ≃o S_d := S_d.orderIsoOfFin rfl
    let emb : Fin k ↪o ℕ := OrderEmbedding.ofStrictMono (fun r ↦ (iso r).1.1)
      (fun _ _ h ↦ iso.strictMono h)
    have hsum_emb : ∑ idx ∈ S_d, b idx.val = ∑ r : Fin k, (1 : 𝕜) • b (emb r) := by
      rw [← Finset.sum_coe_sort S_d (fun idx ↦ b idx.val)]
      exact (Fintype.sum_equiv iso.toEquiv (fun r ↦ (1 : 𝕜) • b (emb r))
        (fun (x : S_d) ↦ b x.1.1) (fun _ ↦ one_smul _ _)).symm
    have hblock_norm : ‖∑ idx ∈ S_d, b idx.val‖ ≤ K_s * lambdaSeq b k := by
      rw [hsum_emb]
      have h1 := norm_sum_orderEmb_le hb emb (fun _ ↦ (1 : 𝕜))
      have h2' : ∑ r : Fin k, (1 : 𝕜) • b r.val = ∑ r ∈ Finset.range k, b r := by
        rw [Finset.sum_fin_eq_sum_range]
        exact Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.mp hr]
      rwa [h2', ← lambdaSeq_apply] at h1
    let w : ℕ → 𝕜 := fun n ↦
      if hn : n < L then if ⟨n, hn⟩ ∈ S_d then c ⟨n, hn⟩ else 0 else 0
    have hw_le : ∀ n ∈ Finset.range L, ‖w n‖ ≤ (1 / 2 : ℝ) ^ d := by
      intro n hn; simp only [w, Finset.mem_range.mp hn, ↓reduceDIte]
      split_ifs with hmem
      · exact (Finset.mem_filter.mp hmem).2.2
      · simp
    let ind : ℕ → 𝕜 := fun n ↦
      if hn : n < L then if ⟨n, hn⟩ ∈ S_d then (1 : 𝕜) else 0 else 0
    have hvec_eq : ∑ idx ∈ S_d, c idx • b idx.val = ∑ n ∈ Finset.range L, (w n * ind n) • b n := by
      rw [← Finset.univ_inter S_d, ← Finset.sum_ite_mem Finset.univ S_d,
        Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun n hn ↦ by
        by_cases hmem : (⟨n, Finset.mem_range.mp hn⟩ : Fin L) ∈ S_d <;>
          simp [w, ind, Finset.mem_range.mp hn, hmem]
    have hproj_eq : ∑ n ∈ Finset.range L, ind n • b n = ∑ idx ∈ S_d, b idx.val := by
      rw [← Finset.univ_inter S_d, ← Finset.sum_ite_mem Finset.univ S_d,
        Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun n hn ↦ by
        by_cases hmem : (⟨n, Finset.mem_range.mp hn⟩ : Fin L) ∈ S_d <;>
          simp [ind, Finset.mem_range.mp hn, hmem]
    have hunc : ‖∑ idx ∈ S_d, c idx • b idx.val‖ ≤
        4 * (1 / 2 : ℝ) ^ d * C_u * ‖∑ idx ∈ S_d, b idx.val‖ := by
      rw [hvec_eq]
      have hmul := norm_sum_mul_smul_le b (Finset.range L) (pow_nonneg (by norm_num) d) hw_le ind
      rwa [hproj_eq] at hmul
    have hk_bound : (k : ℝ) ^ (1 / p) * (1 / 2 : ℝ) ^ d ≤ 2 := by
      have hpow_le : (k : ℝ) * ((1 / 2 : ℝ) ^ (d + 1)) ^ p ≤ 1 := by
        calc (k : ℝ) * ((1 / 2 : ℝ) ^ (d + 1)) ^ p
            = ∑ _idx ∈ S_d, ((1 / 2 : ℝ) ^ (d + 1)) ^ p := by simp [k]
          _ ≤ ∑ idx ∈ S_d, ‖c idx‖ ^ p := Finset.sum_le_sum fun idx hmem ↦
              Real.rpow_le_rpow (pow_nonneg (by norm_num) _)
                (le_of_lt (Finset.mem_filter.mp hmem).2.1) (by linarith)
          _ ≤ ∑ idx : Fin L, ‖c idx‖ ^ p := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          _ ≤ 1 := hc
      have h1p : 0 < 1 / p := div_pos zero_lt_one (by linarith)
      have hrpow_le := Real.rpow_le_rpow
        (mul_nonneg hk0.le (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)) hpow_le h1p.le
      rw [Real.one_rpow, Real.mul_rpow hk0.le (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _),
        ← Real.rpow_mul (pow_nonneg (by norm_num) _), mul_one_div_cancel (by linarith : p ≠ 0),
        Real.rpow_one, pow_succ] at hrpow_le
      linarith
    calc ‖∑ idx ∈ S_d, c idx • b idx.val‖
        ≤ 4 * (1 / 2 : ℝ) ^ d * C_u * ‖∑ idx ∈ S_d, b idx.val‖ := hunc
      _ ≤ 4 * (1 / 2 : ℝ) ^ d * C_u * (K_s * lambdaSeq b k) :=
          mul_le_mul_of_nonneg_left hblock_norm (by positivity)
      _ ≤ 4 * (1 / 2 : ℝ) ^ d * C_u * (K_s * (C * (k : ℝ) ^ (1 / p))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hlam k hk1) hKs0.le) (by positivity)
      _ = 4 * C_u * K_s * C * ((k : ℝ) ^ (1 / p) * (1 / 2 : ℝ) ^ d) := by ring
      _ ≤ 4 * C_u * K_s * C * 2 := mul_le_mul_of_nonneg_left hk_bound (by positivity)
      _ = 8 * projConst b * K_s * C := by ring

private lemma step3_fin_unit_bound {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) (h2 : HasUniformFinBlockEquiv b)
    {p C : ℝ} (hp : 1 < p) (hC : 0 < C)
    (hlam : ∀ n : ℕ, 1 ≤ n → lambdaSeq b n ≤ C * (n : ℝ) ^ (1 / p))
    {N : ℕ} (hN : 1 ≤ N) (a : Fin N → 𝕜) (ha : ∑ i : Fin N, ‖a i‖ ^ p ≤ 1) :
    ‖∑ i : Fin N, a i • b i.val‖ ≤ Classical.choose ((hasUniformFinBlockEquiv_def b).1 h2) := by
  set K : ℝ := Classical.choose ((hasUniformFinBlockEquiv_def b).1 h2)
  obtain ⟨hK1, hblock⟩ := Classical.choose_spec ((hasUniformFinBlockEquiv_def b).1 h2)
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  let A₀ : Finset (Fin N) := Finset.univ.filter fun i ↦ a i ≠ 0
  by_cases hA₀ : A₀ = ∅
  · have hzero : ∑ i : Fin N, a i • b i.val = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have hi : a i = 0 := by
        by_contra hne
        have : i ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hA₀] at this; exact Finset.notMem_empty i this
      simp [hi]
    rw [hzero, norm_zero]; exact hK0.le
  · have hA₀_ne : A₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA₀
    let δ : ℝ := A₀.inf' hA₀_ne fun i ↦ ‖a i‖
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i hi ↦
      norm_pos_iff.mpr (Finset.mem_filter.mp hi).2
    have hlow_a : ∀ i : Fin N, a i ≠ 0 → δ ≤ ‖a i‖ := fun i hi ↦
      Finset.inf'_le (fun j ↦ ‖a j‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    obtain ⟨R₀, hR₀⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
    let K_s : ℝ := Classical.choose ((b.isSubsymmetric_def).1 hb)
    have hKs1 : 1 ≤ K_s := (Classical.choose_spec ((b.isSubsymmetric_def).1 hb)).1
    let B₀ : ℝ := 8 * projConst b * K_s * C
    have hB₀ : 0 < B₀ := by have := pos_projConst b; positivity
    have hvm_upper : ∀ m : ℕ,
        ‖∑ idx : Fin (tensorLen N m), tensorCoeff hN a m idx • b idx.val‖ ≤
          ((R₀ * 2 ^ m : ℕ) : ℝ) * B₀ := by
      intro m
      let L : ℕ := tensorLen N m
      let c : Fin L → 𝕜 := tensorCoeff hN a m
      have hc_sum : ∑ idx : Fin L, ‖c idx‖ ^ p ≤ 1 := tensorCoeff_sum_rpow_le_one hN a ha m
      let S : ℕ → Finset (Fin L) := fun d ↦ Finset.univ.filter fun idx ↦
        (1 / 2 : ℝ) ^ (d + 1) < ‖c idx‖ ∧ ‖c idx‖ ≤ (1 / 2 : ℝ) ^ d
      have hdecomp :
          ∑ idx : Fin L, c idx • b idx.val =
            ∑ d ∈ Finset.range (R₀ * 2 ^ m), ∑ idx ∈ S d, c idx • b idx.val := by
        rw [← Finset.sum_biUnion]
        · rw [← Finset.sum_subset (Finset.subset_univ _)]
          intro idx _ hnot
          have hc0 : c idx = 0 := by
            by_contra hcne
            have hle1 : ‖c idx‖ ≤ 1 := by
              have hp_le : ‖c idx‖ ^ p ≤ 1 := le_trans
                (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                  (Finset.mem_univ idx)) hc_sum
              by_contra hgt; push Not at hgt
              have : (1 : ℝ) ^ p < ‖c idx‖ ^ p := Real.rpow_lt_rpow zero_le_one hgt (by linarith)
              rw [Real.one_rpow] at this; linarith
            have hgt_pow : (1 / 2 : ℝ) ^ (R₀ * 2 ^ m) < ‖c idx‖ := by
              calc (1 / 2 : ℝ) ^ (R₀ * 2 ^ m) = ((1 / 2 : ℝ) ^ R₀) ^ (2 ^ m) := by rw [pow_mul]
                _ < δ ^ (2 ^ m) := pow_lt_pow_left₀ hR₀ (pow_nonneg (by norm_num) _)
                    (Nat.ne_of_gt Nat.one_le_two_pow)
                _ ≤ ‖c idx‖ := tensorCoeff_lower_bound hN a hδ_pos.le hlow_a m idx hcne
            let hex := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hcne)
              (by norm_num : (1 / 2 : ℝ) < 1)
            let d₀ : ℕ := Nat.find hex
            have hd₀_lt : (1 / 2 : ℝ) ^ d₀ < ‖c idx‖ := Nat.find_spec hex
            have hd₀_pos : 1 ≤ d₀ := by
              by_contra hd₀0; have : d₀ = 0 := by omega
              rw [this, pow_zero] at hd₀_lt; linarith
            have hprev : ‖c idx‖ ≤ (1 / 2 : ℝ) ^ (d₀ - 1) := by
              by_contra hgt'; push Not at hgt'
              exact Nat.find_min hex (by omega : d₀ - 1 < d₀) hgt'
            have hd₀_bound : d₀ - 1 < R₀ * 2 ^ m := by
              by_contra hge; push Not at hge
              have : (1 / 2 : ℝ) ^ (d₀ - 1) ≤ (1 / 2 : ℝ) ^ (R₀ * 2 ^ m) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
              linarith
            apply hnot; rw [Finset.mem_biUnion]
            refine ⟨d₀ - 1, Finset.mem_range.mpr hd₀_bound,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hprev⟩⟩
            have hsucc : d₀ - 1 + 1 = d₀ := by omega
            rwa [hsucc]
          simp [hc0]
        · intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro idx h1 h2'
          obtain ⟨h1_lo, h1_hi⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨h2_lo, h2_hi⟩ := (Finset.mem_filter.mp h2').2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (1 / 2 : ℝ) ^ d₂ ≤ (1 / 2 : ℝ) ^ (d₁ + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith
          · have : (1 / 2 : ℝ) ^ d₁ ≤ (1 / 2 : ℝ) ^ (d₂ + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith
      calc ‖∑ idx : Fin L, c idx • b idx.val‖
          = ‖∑ d ∈ Finset.range (R₀ * 2 ^ m), ∑ idx ∈ S d, c idx • b idx.val‖ := by rw [hdecomp]
        _ ≤ ∑ d ∈ Finset.range (R₀ * 2 ^ m), ‖∑ idx ∈ S d, c idx • b idx.val‖ := norm_sum_le _ _
        _ ≤ ∑ _d ∈ Finset.range (R₀ * 2 ^ m), B₀ :=
            Finset.sum_le_sum fun d _ ↦ dyadic_shell_norm_le hb hp hC hlam c hc_sum d
        _ = ((R₀ * 2 ^ m : ℕ) : ℝ) * B₀ := by simp
    by_contra hgt; push Not at hgt
    let r : ℝ := ‖∑ i : Fin N, a i • b i.val‖ / K
    have hr1 : 1 < r := (one_lt_div hK0).mpr hgt
    set ε : ℝ := r - 1
    have hε : 0 < ε := sub_pos.mpr hr1
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * ((R₀ : ℝ) * B₀) / ε ^ 2 + 2)
    have hM₀_lt : 2 ^ M₀ > M₀ := Nat.lt_two_pow_self
    let n : ℕ := 2 ^ M₀
    have hn2 : 2 ≤ n := by
      have hM1 : 1 ≤ M₀ := by
        by_contra h0; have : M₀ = 0 := by omega
        subst this
        have hnonneg : 0 ≤ 2 * ((R₀ : ℝ) * B₀) / ε ^ 2 := by positivity
        linarith
      simpa [n] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hM1
    have hlow_n : r ^ n ≤ ((R₀ * n : ℕ) : ℝ) * B₀ := by
      have h3 : ‖∑ i : Fin N, a i • b i.val‖ ^ n ≤ K ^ n * (((R₀ * n : ℕ) : ℝ) * B₀) := by
        calc ‖∑ i : Fin N, a i • b i.val‖ ^ n
            ≤ K ^ (n - 1) * ‖∑ idx : Fin (tensorLen N M₀), tensorCoeff hN a M₀ idx • b idx.val‖ :=
              tensor_norm_lower_bound hK1 hblock hN a M₀
          _ ≤ K ^ (n - 1) * (((R₀ * n : ℕ) : ℝ) * B₀) :=
              mul_le_mul_of_nonneg_left (hvm_upper M₀) (pow_nonneg hK0.le _)
          _ ≤ (K ^ (n - 1) * K) * (((R₀ * n : ℕ) : ℝ) * B₀) :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (pow_nonneg hK0.le _) hK1) (by positivity)
          _ = K ^ n * (((R₀ * n : ℕ) : ℝ) * B₀) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [div_pow, div_le_iff₀ (pow_pos hK0 n)]; linarith
    have hquad : ((n : ℝ) * ((n : ℝ) - 1) / 2) * ε ^ 2 ≤ r ^ n := by
      have hr_eq : r = ε + 1 := by ring
      rw [hr_eq, add_pow]
      have hmem2 : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      calc ((n : ℝ) * ((n : ℝ) - 1) / 2) * ε ^ 2
          = ε ^ 2 * 1 ^ (n - 2) * ↑(n.choose 2) := by
            rw [one_pow, mul_one, Nat.choose_two_right,
              Nat.cast_div (Even.two_dvd (Nat.even_mul_pred_self n)) (by norm_num),
              Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
        _ ≤ ∑ k ∈ Finset.range (n + 1), ε ^ k * 1 ^ (n - k) * ↑(n.choose k) :=
            Finset.single_le_sum
              (f := fun k ↦ ε ^ k * 1 ^ (n - k) * ↑(n.choose k)) (fun k _ ↦ by positivity) hmem2
    have hn_gt : 2 * ((R₀ : ℝ) * B₀) / ε ^ 2 + 2 < (n : ℝ) :=
      lt_trans hM₀ (Nat.cast_lt.mpr hM₀_lt)
    have hcontra : ((R₀ * n : ℕ) : ℝ) * B₀ < ((n : ℝ) * ((n : ℝ) - 1) / 2) * ε ^ 2 := by
      have hdiv : 2 * ((R₀ : ℝ) * B₀) / ε ^ 2 < (n : ℝ) - 1 := by linarith
      rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hdiv; rw [Nat.cast_mul]
      nlinarith [(by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < (n : ℝ))]
    linarith

/-- **Step 3 (`main.tex:262-264`, Krivine–Lindenstrauss–Tzafriri Theorem 3.a.10)**: for a
subsymmetric unconditional Schauder basis `b` satisfying `HasUniformFinBlockEquiv b` and
`λ(n) ≤ C * n ^ (1 / p)` (`1 < p`), `‖∑ i ∈ A, a i • b i‖ ≤ C_p * (∑ i ∈ A, ‖a i‖ ^ p) ^ (1 / p)`
for all finite sets `A` and scalar families `a`. -/
theorem step3_upper_lp_bound {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) (h2 : HasUniformFinBlockEquiv b)
    {p C : ℝ} (hp : 1 < p) (hC : 0 < C)
    (hlam : ∀ n : ℕ, 1 ≤ n → lambdaSeq b n ≤ C * (n : ℝ) ^ (1 / p)) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ i ∈ A, a i • b i‖ ≤ C_p * (∑ i ∈ A, ‖a i‖ ^ p) ^ (1 / p) := by
  set K_s : ℝ := Classical.choose ((b.isSubsymmetric_def).1 hb)
  set K : ℝ := Classical.choose ((hasUniformFinBlockEquiv_def b).1 h2)
  have hKs1 : 1 ≤ K_s := (Classical.choose_spec ((b.isSubsymmetric_def).1 hb)).1
  have hK1 : 1 ≤ K := (Classical.choose_spec ((hasUniformFinBlockEquiv_def b).1 h2)).1
  have hKs0 : 0 < K_s := lt_of_lt_of_le zero_lt_one hKs1
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨K_s * K, mul_pos hKs0 hK0, fun A a ↦ ?_⟩
  by_cases hA : A = ∅
  · subst hA; simp only [Finset.sum_empty, norm_zero]; positivity
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    let N : ℕ := A.card
    have hN1 : 1 ≤ N := Finset.card_pos.mpr hAne
    let iso : Fin N ≃o A := A.orderIsoOfFin rfl
    let emb : Fin N ↪o ℕ := OrderEmbedding.ofStrictMono (fun i ↦ (iso i).1)
      (fun _ _ h ↦ iso.strictMono h)
    let a' : Fin N → 𝕜 := fun i ↦ a (emb i)
    have hsum_eq : ∑ i ∈ A, a i • b i = ∑ i : Fin N, a' i • b (emb i) := by
      rw [← Finset.sum_coe_sort A (fun i ↦ a i • b i)]
      exact (Fintype.sum_equiv iso.toEquiv (fun i ↦ a' i • b (emb i))
        (fun (x : A) ↦ a x.1 • b x.1) (fun _ ↦ rfl)).symm
    have hpow_eq : ∑ i ∈ A, ‖a i‖ ^ p = ∑ i : Fin N, ‖a' i‖ ^ p := by
      rw [← Finset.sum_coe_sort A (fun i ↦ ‖a i‖ ^ p)]
      exact (Fintype.sum_equiv iso.toEquiv (fun i ↦ ‖a' i‖ ^ p)
        (fun (x : A) ↦ ‖a x.1‖ ^ p) (fun _ ↦ rfl)).symm
    have hsub_le : ‖∑ i ∈ A, a i • b i‖ ≤ K_s * ‖∑ i : Fin N, a' i • b i.val‖ := by
      rw [hsum_eq]; exact norm_sum_orderEmb_le hb emb a'
    rw [hpow_eq]
    set S : ℝ := (∑ i : Fin N, ‖a' i‖ ^ p) ^ (1 / p)
    have hS_nonneg : 0 ≤ S := Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    by_cases hS : S = 0
    · have ha'_zero : ∀ i : Fin N, a' i = 0 := by
        intro i
        have hsum0 : ∑ j : Fin N, ‖a' j‖ ^ p = 0 := by
          by_contra hne
          have hpos : 0 < ∑ j : Fin N, ‖a' j‖ ^ p := lt_of_le_of_ne
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Ne.symm hne)
          exact (Real.rpow_pos_of_pos hpos _).ne' hS
        have hterm0 : ‖a' i‖ ^ p = 0 := le_antisymm
          (le_trans (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.mem_univ i)) (le_of_eq hsum0)) (Real.rpow_nonneg (norm_nonneg _) _)
        by_contra hne; exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p).ne' hterm0
      have hzero : ∑ i ∈ A, a i • b i = 0 := by
        rw [hsum_eq]; exact Finset.sum_eq_zero fun i _ ↦ by simp [ha'_zero i]
      rw [hzero, norm_zero, hS, mul_zero]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS)
      let d : Fin N → 𝕜 := fun i ↦ (RCLike.ofReal (K := 𝕜) S)⁻¹ * a' i
      have hd_sum : ∑ i : Fin N, ‖d i‖ ^ p ≤ 1 := by
        have hSp : S ^ p = ∑ i : Fin N, ‖a' i‖ ^ p := by
          dsimp only [S]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
        exact le_of_eq (by
          calc ∑ i : Fin N, ‖d i‖ ^ p
              = ∑ i : Fin N, (S⁻¹ * ‖a' i‖) ^ p := Finset.sum_congr rfl fun i _ ↦ by
                simp [d, norm_inv, abs_of_pos hS_pos]
            _ = (S ^ p)⁻¹ * ∑ i : Fin N, ‖a' i‖ ^ p := by
                simp_rw [Real.mul_rpow (inv_nonneg.mpr hS_pos.le) (norm_nonneg _),
                  Real.inv_rpow hS_pos.le]
                rw [← Finset.mul_sum]
            _ = 1 := by rw [← hSp, inv_mul_cancel₀ (Real.rpow_pos_of_pos hS_pos p).ne'])
      have hd_norm : ‖∑ i : Fin N, d i • b i.val‖ ≤ K :=
        step3_fin_unit_bound hb h2 hp hC hlam hN1 d hd_sum
      have ha'_norm : ‖∑ i : Fin N, a' i • b i.val‖ = S * ‖∑ i : Fin N, d i • b i.val‖ := by
        have hS_ne : (RCLike.ofReal (K := 𝕜) S) ≠ 0 := by
          rw [ne_eq, RCLike.ofReal_eq_zero]; exact hS_pos.ne'
        have heq : ∑ i : Fin N, a' i • b i.val =
            (RCLike.ofReal (K := 𝕜) S) • ∑ i : Fin N, d i • b i.val := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [d, smul_smul, mul_inv_cancel_left₀ hS_ne]
        rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_pos hS_pos]
      calc ‖∑ i ∈ A, a i • b i‖ ≤ K_s * ‖∑ i : Fin N, a' i • b i.val‖ := hsub_le
        _ = K_s * (S * ‖∑ i : Fin N, d i • b i.val‖) := by rw [ha'_norm]
        _ ≤ K_s * (S * K) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_norm hS_pos.le) hKs0.le
        _ = K_s * K * S := by ring

/-- **Step 3 (dual, `main.tex:264-265`)**: applying `step3_upper_lp_bound` to the subsymmetric
dual basic sequence `b.dualBasis` with conjugate exponent `q = p / (p - 1)` yields
`‖∑ i ∈ A, a i • b.dualBasis i‖ ≤ C_q * (∑ i ∈ A, ‖a i‖ ^ q) ^ (1 / q)`. -/
theorem step3_upper_lq_dual_bound {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) (h2 : HasDualUniformFinBlockEquiv b)
    {p C₁ : ℝ} (hp : 1 < p) (hC₁ : 0 < C₁)
    (hlam : ∀ n : ℕ, 1 ≤ n →
      (1 / C₁) * (n : ℝ) ^ (1 / p) ≤ lambdaSeq b n ∧
        lambdaSeq b n ≤ C₁ * (n : ℝ) ^ (1 / p)) :
    let q : ℝ := p / (p - 1)
    ∃ C_q : ℝ, 0 < C_q ∧ ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ i ∈ A, a i • b.dualBasis i‖ ≤ C_q * (∑ i ∈ A, ‖a i‖ ^ q) ^ (1 / q) := by
  intro q
  rw [hasDualUniformFinBlockEquiv_def] at h2
  have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  have hq1 : 1 < q := by
    have hqinv_lt : q⁻¹ < 1 := by
      linarith [hpq.inv_add_inv_eq_one, inv_pos.mpr (by linarith : 0 < p)]
    simpa using (one_lt_inv₀ (inv_pos.mpr hpq.symm.pos)).2 hqinv_lt
  obtain ⟨C₂, hC₂, hmu⟩ := step2_dual_mu_bounds hb hp hC₁ hlam
  exact step3_upper_lp_bound (isSubsymmetric_dualBasis hb) h2.2 hq1 hC₂ fun n hn ↦ by
    rw [lambdaSeq_dualBasis]; exact (hmu n hn).2

/-- **Step 5 (`main.tex:269-275`, duality lower bound)**: from the upper `ℓ^q` bound on
`b.dualBasis`, duality yields `(∑ i ∈ A, ‖a i‖ ^ p) ^ (1 / p) ≤ C_q * ‖∑ i ∈ A, a i • b i‖`. -/
theorem step5_lower_lp_bound {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    {p C_q : ℝ} (hp : 1 < p) (hCq : 0 < C_q)
    (hdual : ∀ (A : Finset ℕ) (d : ℕ → 𝕜),
      ‖∑ i ∈ A, d i • b.dualBasis i‖ ≤
        C_q * (∑ i ∈ A, ‖d i‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))) :
    ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      (∑ i ∈ A, ‖a i‖ ^ p) ^ (1 / p) ≤ C_q * ‖∑ i ∈ A, a i • b i‖ := by
  intro A a
  let q : ℝ := p / (p - 1)
  have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  have hinv_sum : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  set S : ℝ := ∑ i ∈ A, ‖a i‖ ^ p
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  by_cases hS : S = 0
  · rw [hS, Real.zero_rpow (by positivity : (1 / p) ≠ 0)]; positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS)
    let d : ℕ → 𝕜 := fun i ↦
      if a i = 0 then 0 else
        RCLike.ofReal (K := 𝕜) (‖a i‖ ^ (p - 1)) * (RCLike.ofReal (K := 𝕜) ‖a i‖ / a i)
    have hd_rpow : ∀ i ∈ A, ‖d i‖ ^ q = ‖a i‖ ^ p := by
      intro i _
      by_cases hai : a i = 0
      · simp [d, hai, Real.zero_rpow hq0.ne', Real.zero_rpow hp0.ne']
      · have hnorm_d : ‖d i‖ = ‖a i‖ ^ (p - 1) := by
          simp only [d, hai, ↓reduceIte, norm_mul, norm_div, RCLike.norm_ofReal, abs_norm,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          rw [div_self (norm_ne_zero_iff.mpr hai), mul_one]
        have hexp : (p - 1) * q = p := by dsimp only [q]; field_simp [sub_ne_zero.mpr hp.ne']
        rw [hnorm_d, ← Real.rpow_mul (norm_nonneg _), hexp]
    have hd_pair : ∀ i ∈ A, d i * a i = RCLike.ofReal (K := 𝕜) (‖a i‖ ^ p) := by
      intro i _
      by_cases hai : a i = 0
      · simp [d, hai, Real.zero_rpow hp0.ne']
      · have hrpow_add : ‖a i‖ ^ (p - 1) * ‖a i‖ = ‖a i‖ ^ p := by
          conv_lhs => rhs; rw [← Real.rpow_one ‖a i‖]
          rw [← Real.rpow_add (norm_pos_iff.mpr hai), sub_add_cancel]
        simp only [d, hai, ↓reduceIte, mul_assoc, div_mul_cancel₀ _ hai, ← RCLike.ofReal_mul,
          hrpow_add]
    let φ : StrongDual 𝕜 X := ∑ i ∈ A, d i • b.coord i
    have hφ_norm : ‖φ‖ ≤ C_q * S ^ (1 / q) := by
      have hcoe : φ = ((∑ i ∈ A, d i • b.dualBasis i :
          (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure) : StrongDual 𝕜 X) := by
        rw [Submodule.coe_sum]; simp [φ]
      rw [hcoe, Submodule.norm_coe]
      calc ‖∑ i ∈ A, d i • b.dualBasis i‖ ≤ C_q * (∑ i ∈ A, ‖d i‖ ^ q) ^ (1 / q) := hdual A d
        _ = C_q * S ^ (1 / q) := by rw [Finset.sum_congr rfl hd_rpow]
    have hφ_apply : φ (∑ j ∈ A, a j • b j) = RCLike.ofReal (K := 𝕜) S := by
      simp only [φ, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_sum, map_smul]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hsum_eq : ∑ y ∈ A, ∑ x ∈ A, a x * (d y * b.coord y (b x)) = ∑ i ∈ A, d i * a i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [b.ortho, mul_comm]
        · intro j _ hji; simp [b.ortho, hji]
        · intro hiA; exact absurd hi hiA
      rw [hsum_eq, Finset.sum_congr rfl hd_pair, ← map_sum]
    have hS_rpow : S ^ (1 / p) * S ^ (1 / q) = S := by
      rw [← Real.rpow_add hS_pos, hinv_sum, Real.rpow_one]
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hS_pos (1 / q))
    calc (∑ i ∈ A, ‖a i‖ ^ p) ^ (1 / p) * S ^ (1 / q) = S := hS_rpow
      _ = ‖RCLike.ofReal (K := 𝕜) S‖ := by rw [RCLike.norm_ofReal, abs_of_pos hS_pos]
      _ = ‖φ (∑ j ∈ A, a j • b j)‖ := by rw [hφ_apply]
      _ ≤ ‖φ‖ * ‖∑ j ∈ A, a j • b j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_q * S ^ (1 / q)) * ‖∑ j ∈ A, a j • b j‖ :=
          mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg _)
      _ = (C_q * ‖∑ j ∈ A, a j • b j‖) * S ^ (1 / q) := by ring

private lemma norm_sum_smul_lp_unconditionalBasis {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) (hq_pos : 0 < q.toReal) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hq i‖ =
      (∑ i ∈ A, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal) := by
  have heq : ∑ i ∈ A, a i • lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hq i =
      ∑ i ∈ A, lp.single q i (a i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [lp.unconditionalBasis_apply, ← lp.single_smul, smul_eq_mul, mul_one]
  have hpow := lp.norm_sum_single hq_pos a A
  calc ‖∑ i ∈ A, a i • lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hq i‖
      = ‖∑ i ∈ A, lp.single q i (a i)‖ := by rw [heq]
    _ = (‖∑ i ∈ A, lp.single q i (a i)‖ ^ q.toReal) ^ (1 / q.toReal) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ = (∑ i ∈ A, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal) := by rw [hpow]

/-- **Theorem 2.3 `(2) ==> (1)` (`main.tex:232-277`)**: if a subsymmetric unconditional Schauder
basis `b` on `ℕ` satisfies `HasDualUniformFinBlockEquiv b`, then `b` is equivalent to the
canonical unit vector basis of `C₀(ℕ, 𝕜)` or `ℓ^p(ℕ, 𝕜)` for some `1 ≤ p < ∞`. -/
theorem thm_2_3_two_imp_one {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) (h2 : HasDualUniformFinBlockEquiv b) :
    IsEquivalentToClassicalUnitBasis b := by
  have hsemi : b.IsSeminormalized := isSeminormalized_of_isSubsymmetric hb
  have h2_pair := (hasDualUniformFinBlockEquiv_def b).1 h2
  rw [isEquivalentToClassicalUnitBasis_def]
  rcases step1_lambda_dichotomy hsemi h2_pair.1 with hc0 | ⟨p, hp1, C₁, hC₁, hlam⟩
  · exact Or.inl hc0
  · have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
    refine Or.inr ⟨p, hp1, ?_⟩
    rcases eq_or_lt_of_le hp1 with rfl | hp_gt
    · intro _
      obtain ⟨K_s, hKs1, hlt⟩ := lt_prop_3_a_6_subsymmetric hb
      set C_LT : ℝ := 4 * (max (b.nnNormProjBound : ℝ) 1) ^ 2 * K_s
      have hbdd_dual : BddAbove (Set.range (fun n : ℕ ↦ ‖∑ i ∈ Finset.range n, b.coord i‖)) := by
        refine ⟨C₁ * C_LT, ?_⟩
        rintro _ ⟨n, rfl⟩
        cases n with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, norm_zero]; positivity
        | succ n =>
          have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
          have h1 := (hlam (n + 1) hn1).1
          simp only [div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.rpow_one, one_div,
            inv_mul_le_iff₀ hC₁] at h1
          have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn1
          have hmul : ((n + 1 : ℕ) : ℝ) * muSeq b (n + 1) ≤
              ((n + 1 : ℕ) : ℝ) * (C₁ * C_LT) := by
            calc ((n + 1 : ℕ) : ℝ) * muSeq b (n + 1)
                ≤ (C₁ * lambdaSeq b (n + 1)) * muSeq b (n + 1) :=
                  mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ = C₁ * (lambdaSeq b (n + 1) * muSeq b (n + 1)) := by ring
              _ ≤ C₁ * (C_LT * ((n + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hlt (n + 1) hn1).2 hC₁.le
              _ = ((n + 1 : ℕ) : ℝ) * (C₁ * C_LT) := by ring
          simpa [muSeq_apply] using le_of_mul_le_mul_left hmul hn_pos
      have heq1 := b.isEquivalent_lp_one_of_bddAbove_dual_norm_sum_one hsemi hbdd_dual
      have heq_ofReal1 :
          (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
            (p := ENNReal.ofReal 1) ENNReal.ofReal_ne_top).IsEquivalent
            (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top) := by
        rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds]
        refine ⟨1, zero_lt_one, 1, zero_lt_one, fun A a ↦ ?_⟩
        rw [norm_sum_smul_lp_unconditionalBasis ENNReal.ofReal_ne_top (by simp),
          norm_sum_smul_lp_unconditionalBasis ENNReal.one_ne_top (by simp)]
        simp
      exact heq1.trans heq_ofReal1.symm
    · intro _
      obtain ⟨C_p, hCp, hupp⟩ :=
        step3_upper_lp_bound hb h2_pair.1 hp_gt hC₁ (fun n hn ↦ (hlam n hn).2)
      obtain ⟨C_q, hCq, hdual⟩ := step3_upper_lq_dual_bound hb h2 hp_gt hC₁ hlam
      have hlow := step5_lower_lp_bound hp_gt hCq hdual
      let ep := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
        (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
      rw [b.isEquivalent_iff_exists_norm_sum_bounds ep]
      refine ⟨C_p⁻¹, inv_pos.mpr hCp, C_q, hCq, fun A a ↦ ?_⟩
      have hp0 : 0 < p := by linarith
      have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
      have hep_norm := norm_sum_smul_lp_unconditionalBasis ENNReal.ofReal_ne_top
        (by rw [htoReal]; exact hp0) A a
      rw [htoReal] at hep_norm
      rw [hep_norm, inv_mul_le_iff₀ hCp]
      exact ⟨hupp A a, hlow A a⟩

end Step3AndStep5


end

end Papers.arxiv_2202_07057
