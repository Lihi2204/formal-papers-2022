module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erin George, Yotam Yaniv, Deanna Needell, "Multi-Randomized Kaczmarz for Latent Class
Regression", arXiv:2212.03962v1 (2022-12-07), https://arxiv.org/abs/2212.03962. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_03962.Uniqueness

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Source Proof-Step Counterexamples and Sharp Repairs

Compiles genuine-carrier counterexamples and sharp repaired statements for the three proof-step
discrepancies in Sections 3.2 of Erin George, Yotam Yaniv, and Deanna Needell,
*"Multi-Randomized Kaczmarz for Latent Class Regression"* (`arXiv:2212.03962`,
`AsilomarArxivVersion.tex`):

1. **Line 237 (Proof of Lemma 1, `lem:bdd_op_norms`)**: the claimed linear-residual bound
   `‖A T v‖ ≤ ‖v₁‖ + (1 - |M_{ℓ_{a_i}} v₂| / ‖M_{ℓ_{a_i}}‖)` fails on non-collinear unit
   vectors (every `η ∈ (0, 1)` satisfies `1 - η < √(1 - η²)`); `not_lemma1_line237_linear_bound`
   gives an explicit full-rank `2 × 2` counterexample and
   `repaired_lemma1_line237_pythagorean_bound` proves the sharp Pythagorean replacement
   `‖v₁‖ + √(1 - η²) * ‖v‖`.
2. **Line 258 (Proof of Theorem 2, `thm:almost_sure`)**: defining the compact non-basin set
   coordinatewise by `C = {x | ∀ i, ε / (n + 1) ≤ ‖x i - x_star i‖ ^ 2 ≤ D ^ 2}` fails the
   converse `x ∉ C → mrkSqError x_star x < ε` whenever `n ≥ 1`, because one coordinate can vanish
   while another carries error `≥ ε`; `not_theorem2_line258_non_C_implies_sqError_lt` constructs a
   reachable witness on the two-class system `exists_nondegenerate_mrk_system` for every `ε > 0`.
3. **Line 263 (Proof of Theorem 2, `thm:almost_sure`)**: the residual functional
   `mrkMinStepNorm M b` is asserted to remain strictly positive on `C`, whereas any relabeled
   solution `x_star ∘ σ` for a fixed-point-free permutation `σ` satisfies
   `mrkMinStepNorm M b (x_star ∘ σ) = 0` while lying inside `C` (and inside the naive total-error
   compact set `{x | (∀ i, ‖x i - x_star i‖ ≤ D) ∧ ε ≤ mrkSqError x_star x}`);
   `not_theorem2_line263_minStepNorm_pos_on_C` refutes this on `exists_nondegenerate_mrk_system`,
   and `repaired_theorem2_perm_nonBasin_pos` establishes compactness, complement escape, and strict
   positivity of `mrkMinStepNorm` on the permutation-invariant non-basin `mrkPermNonBasin`.

## Main declarations

- `Papers.arxiv_2212_03962.not_lemma1_line237_linear_bound`
- `Papers.arxiv_2212_03962.repaired_lemma1_line237_pythagorean_bound`
- `Papers.arxiv_2212_03962.not_theorem2_line258_non_C_implies_sqError_lt`
- `Papers.arxiv_2212_03962.not_theorem2_line263_minStepNorm_pos_on_C`
- `Papers.arxiv_2212_03962.mrkPermNonBasin`
- `Papers.arxiv_2212_03962.repaired_theorem2_perm_nonBasin_pos`

## Source correspondence

- `AsilomarArxivVersion.tex`:
  - Section 3.2, Proof of Lemma 1 (line 237): `not_lemma1_line237_linear_bound`,
    `repaired_lemma1_line237_pythagorean_bound`.
  - Section 3.2, Proof of Theorem 2 (lines 258, 263):
    `not_theorem2_line258_non_C_implies_sqError_lt`, `not_theorem2_line263_minStepNorm_pos_on_C`,
    `repaired_theorem2_perm_nonBasin_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2212_03962

open scoped InnerProductSpace

/-! ### 1. Line 237 (Proof of Lemma 1): Linear vs Pythagorean Orthocomplement Bound -/

section Lemma1Line237

private lemma inner_toLp_left_errata {d : ℕ} (a : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 a, v⟫_ℝ = a ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_toLp_errata {d : ℕ} (a : Fin d → ℝ) :
    ‖WithLp.toLp 2 a‖ ^ 2 = a ⬝ᵥ a := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_left_errata]

/-- Every `η ∈ (0, 1)` satisfies `1 - η < Real.sqrt (1 - η ^ 2)`, explaining why replacing
`√(1 - η²)` by `1 - η` is invalid on unit orthocomplement components. -/
theorem sqrt_one_sub_sq_gt_one_sub {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    1 - η < Real.sqrt (1 - η ^ 2) := by
  have h0 : 0 < 1 - η := sub_pos.mpr hη1
  have hsq : (1 - η) ^ 2 < 1 - η ^ 2 := by nlinarith
  exact (Real.lt_sqrt_of_sq_lt hsq)

/-- Counterexample refuting the linear orthocomplement bound
`‖v₁‖ + (1 - |M ℓ ⬝ᵥ v₂| / ‖M ℓ‖) ≥ ‖A T v‖`: on the full-rank `2 × 2` system
`M = ![![1, 0], ![1, 1]]` with `P₀ = [0]`, `ℓ = 1`, `S = rowSpanSubmodule M [0]`, and unit
vector `v = (0, 1) ∈ rowSpanSubmodule M [0, 1]`, we have `v₁ = S.starProjection v = 0`,
`v₂ = v - v₁ = v ∈ Sᗮ`, `‖A T v‖ = 1 / √2`, and yet
`‖v₁‖ + (1 - |M 1 ⬝ᵥ v₂| / ‖M 1‖) = 1 - 1 / √2 < ‖A T v‖`. -/
theorem not_lemma1_line237_linear_bound :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => 1 | 1, 1 => 1
    let P₀ : List (Fin 2) := [0]
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Matrix.rowSpanSubmodule M P₀
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦
      match j with
      | 0 => (0 : ℝ) | 1 => 1
    let v₁ : EuclideanSpace ℝ (Fin 2) := S.starProjection v
    let v₂ : EuclideanSpace ℝ (Fin 2) := v - v₁
    (∀ i : Fin 2, M i ≠ 0) ∧
      Module.finrank ℝ S = 1 ∧
      Module.finrank ℝ (Matrix.rowSpanSubmodule M [0, 1]) = 2 ∧
      v ∈ Matrix.rowSpanSubmodule M [0, 1] ∧
      ‖v‖ = 1 ∧
      v₁ ∈ S ∧ v₂ ∈ Sᗮ ∧
      ‖v₁‖ + (1 - |M 1 ⬝ᵥ v₂.ofLp| / ‖WithLp.toLp 2 (M 1)‖) <
        ‖Matrix.kaczmarzProjLin (M 1) (Matrix.kaczmarzSeqLinear M P₀ v)‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 1 | 1, 1 => 1
  let P₀ : List (Fin 2) := [0]
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Matrix.rowSpanSubmodule M P₀
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦
    match j with
    | 0 => (0 : ℝ) | 1 => 1
  have hM : ∀ i : Fin 2, M i ≠ 0 := fun i h0 ↦ by
    have h00 := congr_fun h0 0
    fin_cases i <;> simp [M] at h00
  have hS_span : S = ℝ ∙ WithLp.toLp 2 (M 0) := by
    change Matrix.rowSpanSubmodule M [0] = _
    rw [Matrix.rowSpanSubmodule_def]
    congr 1
    ext x
    simp
  have hw0_ne : WithLp.toLp 2 (M 0) ≠ 0 := fun h0 ↦
    hM 0 (funext fun j ↦ congr_fun (congr_arg WithLp.ofLp h0) j)
  have hfin_S : Module.finrank ℝ S = 1 := by
    rw [hS_span, finrank_span_singleton hw0_ne]
  have hv_mem : v ∈ Matrix.rowSpanSubmodule M [0, 1] := by
    have hv_eq : v = WithLp.toLp 2 (M 1) - WithLp.toLp 2 (M 0) := by
      apply WithLp.ofLp_injective 2
      ext j
      fin_cases j <;> simp [M, v]
    rw [hv_eq]
    exact Submodule.sub_mem _
      (Matrix.rowVec_mem_rowSpanSubmodule (by simp))
      (Matrix.rowVec_mem_rowSpanSubmodule (by simp))
  have hR_top : Matrix.rowSpanSubmodule M [0, 1] = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hu : u = u.ofLp 0 • WithLp.toLp 2 (M 0) + u.ofLp 1 • v := by
      apply WithLp.ofLp_injective 2
      ext j
      fin_cases j <;> simp [M, v]
    rw [hu]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Matrix.rowVec_mem_rowSpanSubmodule (by simp)))
      (Submodule.smul_mem _ _ hv_mem)
  have hfin_R : Module.finrank ℝ (Matrix.rowSpanSubmodule M [0, 1]) = 2 := by
    rw [hR_top, finrank_top, finrank_euclideanSpace_fin]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [v, dotProduct, Fin.sum_univ_two]
    nlinarith [norm_nonneg v]
  have hv_orth : v ∈ Sᗮ := by
    rw [hS_span, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_toLp_left_errata]
    simp [M, dotProduct, Fin.sum_univ_two]
  have hv₁_zero : S.starProjection v = 0 := by
    have hinner : ⟪S.starProjection v, S.starProjection v⟫_ℝ = 0 := by
      have horth1 : ⟪S.starProjection v, v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' _ _).mp hv_orth _ (S.starProjection_apply_mem v)
      have horth2 : ⟪S.starProjection v, v - S.starProjection v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' _ _).mp (S.sub_starProjection_mem_orthogonal v) _
          (S.starProjection_apply_mem v)
      have hsub : ⟪S.starProjection v, S.starProjection v⟫_ℝ =
          ⟪S.starProjection v, v⟫_ℝ - ⟪S.starProjection v, v - S.starProjection v⟫_ℝ := by
        rw [inner_sub_right]; ring
      rw [hsub, horth1, horth2, sub_zero]
    exact inner_self_eq_zero.mp hinner
  have hM1_norm : ‖WithLp.toLp 2 (M 1)‖ = Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 (M 1)‖ ^ 2 = 2 := by
      rw [norm_sq_toLp_errata]
      simp [M, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hT_v : Matrix.kaczmarzSeqLinear M P₀ v = v :=
    Matrix.kaczmarzSeqLinear_eq_self_of_mem_orthogonal M P₀ hv_orth
  have hATv : Matrix.kaczmarzProjLin (M 1) (Matrix.kaczmarzSeqLinear M P₀ v) =
      WithLp.toLp 2 fun j : Fin 2 ↦ match j with | 0 => (-1 / 2 : ℝ) | 1 => 1 / 2 := by
    rw [hT_v]
    apply WithLp.ofLp_injective 2
    ext j
    rw [Matrix.kaczmarzProjLin_apply]
    have hdot1 : M 1 ⬝ᵥ v.ofLp = 1 := by simp [M, v, dotProduct, Fin.sum_univ_two]
    have hdot11 : M 1 ⬝ᵥ M 1 = 2 := by simp [M, dotProduct, Fin.sum_univ_two]; norm_num
    fin_cases j <;> simp [M, v, hdot1, hdot11] <;> norm_num
  have hATv_norm :
      ‖Matrix.kaczmarzProjLin (M 1) (Matrix.kaczmarzSeqLinear M P₀ v)‖ = 1 / Real.sqrt 2 := by
    rw [hATv]
    have hsq :
        ‖WithLp.toLp 2 (fun j : Fin 2 ↦ match j with | 0 => (-1 / 2 : ℝ) | 1 => 1 / 2)‖ ^ 2 =
          (1 / Real.sqrt 2) ^ 2 := by
      rw [norm_sq_toLp_errata, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      simp [dotProduct, Fin.sum_univ_two]
      norm_num
    have hnn1 : 0 ≤ ‖WithLp.toLp 2
        (fun j : Fin 2 ↦ match j with | 0 => (-1 / 2 : ℝ) | 1 => 1 / 2)‖ := norm_nonneg _
    have hnn2 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    nlinarith
  have hv₁_mem : S.starProjection v ∈ S := S.starProjection_apply_mem v
  have hv₂_mem : v - S.starProjection v ∈ Sᗮ := S.sub_starProjection_mem_orthogonal v
  refine ⟨hM, hfin_S, hfin_R, hv_mem, hv_norm, hv₁_mem, hv₂_mem, ?_⟩
  have hLHS : ‖S.starProjection v‖ +
      (1 - |M 1 ⬝ᵥ (v - S.starProjection v).ofLp| / ‖WithLp.toLp 2 (M 1)‖) =
      1 - 1 / Real.sqrt 2 := by
    rw [hv₁_zero, norm_zero, zero_add]
    have hdot_v2' : |M 1 ⬝ᵥ (v - 0).ofLp| = 1 := by
      rw [sub_zero]
      simp [M, v, dotProduct, Fin.sum_univ_two]
    rw [hdot_v2', hM1_norm]
  change ‖S.starProjection v‖ +
      (1 - |M 1 ⬝ᵥ (v - S.starProjection v).ofLp| / ‖WithLp.toLp 2 (M 1)‖) <
    ‖Matrix.kaczmarzProjLin (M 1) (Matrix.kaczmarzSeqLinear M P₀ v)‖
  rw [hLHS, hATv_norm]
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [sub_lt_iff_lt_add, one_div]
  have h2div : 1 < (2 : ℝ) / Real.sqrt 2 := (one_lt_div hsqrt_pos).mpr hsqrt_lt
  linarith [show (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = (2 : ℝ) / Real.sqrt 2 by ring]

/-- Sharp Pythagorean orthocomplement bound: for any `M` with nonzero rows, subspace
`S = Matrix.rowSpanSubmodule M P₀`, and new independent row `M ℓ ∉ S`, setting
`w₂ := w - S.starProjection w` (`w := WithLp.toLp 2 (M ℓ)`) and `η := ‖w₂‖ / ‖w‖ ∈ (0, 1]`,
every `v ∈ Matrix.rowSpanSubmodule M (P₀ ++ [ℓ])` satisfies
`‖kaczmarzProjLin (M ℓ) (kaczmarzSeqLinear M P₀ v)‖ ≤ ‖S.starProjection v‖ + √(1 - η²) * ‖v‖`. -/
theorem repaired_lemma1_line237_pythagorean_bound {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (hM : ∀ i : Fin m, M i ≠ 0) (P₀ : List (Fin m)) (ℓ : Fin m)
    (hnot : WithLp.toLp 2 (M ℓ) ∉ Matrix.rowSpanSubmodule M P₀)
    (v : EuclideanSpace ℝ (Fin d)) (hv : v ∈ Matrix.rowSpanSubmodule M (P₀ ++ [ℓ])) :
    let S := Matrix.rowSpanSubmodule M P₀
    let w := WithLp.toLp 2 (M ℓ)
    let w₂ := w - S.starProjection w
    let η := ‖w₂‖ / ‖w‖
    η ∈ Set.Ioc (0 : ℝ) 1 ∧
      ‖Matrix.kaczmarzProjLin (M ℓ) (Matrix.kaczmarzSeqLinear M P₀ v)‖ ≤
        ‖S.starProjection v‖ + Real.sqrt (1 - η ^ 2) * ‖v‖ := by
  let S := Matrix.rowSpanSubmodule M P₀
  let w := WithLp.toLp 2 (M ℓ)
  let w₂ := w - S.starProjection w
  let η := ‖w₂‖ / ‖w‖
  have hw_ne : w ≠ 0 := fun h0 ↦
    hM ℓ (funext fun j ↦ congr_fun (congr_arg WithLp.ofLp h0) j)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have heq : WithLp.toLp 2 (M ℓ) = S.starProjection w := sub_eq_zero.mp h0
    exact hnot (heq ▸ S.starProjection_apply_mem w)
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  have hw₂_orth : w₂ ∈ Sᗮ := S.sub_starProjection_mem_orthogonal w
  have hw₂_le : ‖w₂‖ ≤ ‖w‖ := by
    have hsplit : w = S.starProjection w + w₂ := by simp [w₂]
    have horth : ⟪S.starProjection w, w₂⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hw₂_orth _ (S.starProjection_apply_mem w)
    have hpyth : ‖w‖ ^ 2 = ‖S.starProjection w‖ ^ 2 + ‖w₂‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖S.starProjection w‖])
  have hη_pos : 0 < η := div_pos hw₂_pos hw_pos
  have hη_le : η ≤ 1 := (div_le_one hw_pos).mpr hw₂_le
  have h1_nn : 0 ≤ 1 - η ^ 2 := sub_nonneg.mpr ((sq_le_one_iff₀ hη_pos.le).mpr hη_le)
  refine ⟨⟨hη_pos, hη_le⟩, ?_⟩
  let v₁ := S.starProjection v
  let v₂ := v - v₁
  have hv₁_mem : v₁ ∈ S := S.starProjection_apply_mem v
  have hv₂_orth : v₂ ∈ Sᗮ := S.sub_starProjection_mem_orthogonal v
  have hR_eq : Matrix.rowSpanSubmodule M (P₀ ++ [ℓ]) = S ⊔ (ℝ ∙ w) := by
    rw [Matrix.rowSpanSubmodule_append]
    congr 1
    rw [Matrix.rowSpanSubmodule_def]
    simp [w]
  have hv_mem' : v ∈ S ⊔ (ℝ ∙ w) := hR_eq ▸ hv
  have hv₂_mem : v₂ ∈ S ⊔ (ℝ ∙ w) :=
    (S ⊔ (ℝ ∙ w)).sub_mem hv_mem' ((le_sup_left : S ≤ S ⊔ (ℝ ∙ w)) hv₁_mem)
  have hw₂_mem : w₂ ∈ Sᗮ ⊓ (S ⊔ (ℝ ∙ w)) :=
    ⟨hw₂_orth, (S ⊔ (ℝ ∙ w)).sub_mem
      ((le_sup_right : ℝ ∙ w ≤ S ⊔ (ℝ ∙ w)) (Submodule.mem_span_singleton_self w))
      ((le_sup_left : S ≤ S ⊔ (ℝ ∙ w)) (S.starProjection_apply_mem w))⟩
  have hfin_orth : Module.finrank ℝ (Sᗮ ⊓ (S ⊔ (ℝ ∙ w)) :
      Submodule ℝ (EuclideanSpace ℝ (Fin d))) = 1 := by
    have hsum := Submodule.finrank_add_inf_finrank_orthogonal (le_sup_left : S ≤ S ⊔ (ℝ ∙ w))
    have hdisj : S ⊓ (ℝ ∙ w) = ⊥ := by
      rw [eq_bot_iff]
      intro z ⟨hzS, hzw⟩
      change z ∈ ℝ ∙ w at hzw
      rw [Submodule.mem_span_singleton] at hzw
      obtain ⟨t, rfl⟩ := hzw
      by_cases ht : t = 0
      · simp [ht]
      · exact absurd (by simpa [ht] using S.smul_mem t⁻¹ hzS) hnot
    have hfin_top := Submodule.finrank_sup_add_finrank_inf_eq S (ℝ ∙ w)
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hw_ne] at hfin_top
    omega
  have hv₂_span : v₂ ∈ ℝ ∙ w₂ := by
    have heq_sub : (ℝ ∙ w₂) = (Sᗮ ⊓ (S ⊔ (ℝ ∙ w)) : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hw₂_mem)
        (by rw [finrank_span_singleton hw₂_ne, hfin_orth])
    rw [heq_sub]
    exact ⟨hv₂_orth, hv₂_mem⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hv₂_span
  have hTv₂ : Matrix.kaczmarzSeqLinear M P₀ v₂ = v₂ :=
    Matrix.kaczmarzSeqLinear_eq_self_of_mem_orthogonal M P₀ hv₂_orth
  have hsplit : v = v₁ + v₂ := by simp [v₂]
  have hlin : Matrix.kaczmarzProjLin (M ℓ) (Matrix.kaczmarzSeqLinear M P₀ v) =
      Matrix.kaczmarzProjLin (M ℓ) (Matrix.kaczmarzSeqLinear M P₀ v₁) +
        Matrix.kaczmarzProjLin (M ℓ) v₂ := by
    conv_lhs => rw [hsplit, map_add, hTv₂, map_add]
  have hv₂_le : ‖v₂‖ ≤ ‖v‖ := by
    have horth : ⟪v₁, v₂⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hv₂_orth _ hv₁_mem
    have hpyth : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖v₁‖])
  have hAv₂_norm : ‖Matrix.kaczmarzProjLin (M ℓ) v₂‖ = Real.sqrt (1 - η ^ 2) * ‖v₂‖ := by
    have hsq := Matrix.norm_kaczmarzProjLin_sq_eq (hM ℓ) v₂
    have hinner_v₂ : M ℓ ⬝ᵥ v₂.ofLp = t * ‖w₂‖ ^ 2 := by
      rw [← inner_toLp_left_errata]
      change ⟪w, v₂⟫_ℝ = t * ‖w₂‖ ^ 2
      rw [← ht, real_inner_smul_right]
      have hww₂ : ⟪w, w₂⟫_ℝ = ‖w₂‖ ^ 2 := by
        have hsp : w = S.starProjection w + w₂ := by simp [w₂]
        have ho : ⟪S.starProjection w, w₂⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal' _ _).mp hw₂_orth _ (S.starProjection_apply_mem w)
        conv_lhs => rw [hsp, inner_add_left, ho, zero_add, real_inner_self_eq_norm_sq]
      rw [hww₂]
    have hnorm_v₂ : ‖v₂‖ ^ 2 = t ^ 2 * ‖w₂‖ ^ 2 := by
      rw [← ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hdiv : M ℓ ⬝ᵥ M ℓ = ‖w‖ ^ 2 := (norm_sq_toLp_errata (M ℓ)).symm
    have hdot : (M ℓ ⬝ᵥ v₂.ofLp) ^ 2 / (M ℓ ⬝ᵥ M ℓ) = η ^ 2 * ‖v₂‖ ^ 2 := by
      rw [hinner_v₂, hdiv]
      have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := (pow_pos hw_pos 2).ne'
      simp only [η, div_pow, hnorm_v₂]
      field_simp [hw_sq_ne]
    rw [hdot, show ‖v₂‖ ^ 2 - η ^ 2 * ‖v₂‖ ^ 2 = (1 - η ^ 2) * ‖v₂‖ ^ 2 by ring] at hsq
    have hsqrt_eq := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul h1_nn,
      Real.sqrt_sq (norm_nonneg _)] at hsqrt_eq
  rw [hlin]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Matrix.norm_kaczmarzProjLin_le _ _).trans (Matrix.norm_kaczmarzSeqLinear_le M P₀ v₁)
  · rw [hAv₂_norm]
    exact mul_le_mul_of_nonneg_left hv₂_le (Real.sqrt_nonneg _)

end Lemma1Line237

/-! ### 2. Lines 258 and 263 (Proof of Theorem 2): Compact Non-Basin Discrepancies & Repair -/

section Theorem2Lines258And263

/-- Counterexample refuting coordinatewise non-basin escape: on the concrete non-degenerate
two-class system `(M, b, D_pmf, x_star)` from `exists_nondegenerate_mrk_system`, for every
`ε > 0` there exist an initial state `x₀ : MRKState 1 2` and a uniform reachable-iterate error
bound `D > 0` (`‖y i - x_star i‖ ≤ D` for all `y` reachable from `x₀`) such that `x₀` fails
the coordinatewise lower bound `∀ i, ε / 2 ≤ ‖x₀ i - x_star i‖ ^ 2 ≤ D ^ 2` (so `x₀ ∉ C`),
yet `ε ≤ mrkSqError x_star x₀`. -/
theorem not_theorem2_line258_non_C_implies_sqError_lt :
    ∃ (M : Matrix (Fin 6) (Fin 2) ℝ) (b : Fin 6 → ℝ) (D_pmf : PMF (Fin 6))
      (x_star : MRKState 1 2),
      (∀ ℓ : Fin 6, M ℓ ≠ 0) ∧ (∀ ℓ : Fin 6, 0 < D_pmf ℓ) ∧
        IsConsistentMultiSystem M b x_star ∧ IsUniqueUpToRelabeling M b x_star ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ x₀ : MRKState 1 2, ∃ D : ℝ, 0 < D ∧
            (∀ y : MRKState 1 2, mrkReachable M b x₀ y → ∀ i : Fin 2, ‖y i - x_star i‖ ≤ D) ∧
            ¬ (∀ i : Fin 2, ε / 2 ≤ ‖x₀ i - x_star i‖ ^ 2 ∧ ‖x₀ i - x_star i‖ ^ 2 ≤ D ^ 2) ∧
            ε ≤ mrkSqError x_star x₀ := by
  obtain ⟨M, b, D_pmf, x_star, hM, hD_pmf, hcons, huniq, _⟩ := exists_nondegenerate_mrk_system
  refine ⟨M, b, D_pmf, x_star, hM, hD_pmf, hcons, huniq, fun ε hε ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x₀ : MRKState 1 2 := fun i ↦
    match i with
    | 0 => x_star 0
    | 1 => x_star 1 + Real.sqrt ε • e₀
  obtain ⟨D_bd, hD_bd_pos, hD_bd⟩ := exists_norm_bound_of_mrkReachable hM b x₀
  let C_x : ℝ := max ‖x_star 0‖ ‖x_star 1‖
  let D : ℝ := D_bd + C_x
  have hD_pos : 0 < D := by
    have hCx : 0 ≤ C_x := le_max_of_le_left (norm_nonneg _)
    linarith
  refine ⟨x₀, D, hD_pos, ?_, ?_, ?_⟩
  · intro y hy i
    refine (norm_sub_le (y i) (x_star i)).trans (add_le_add (hD_bd y hy i) ?_)
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro hC
    have h0 := (hC 0).1
    have hx₀0 : ‖x₀ 0 - x_star 0‖ ^ 2 = 0 := by simp [x₀]
    linarith
  · rw [mrkSqError_def, Fin.sum_univ_two]
    have h0 : ‖x₀ 0 - x_star 0‖ ^ 2 = 0 := by simp [x₀]
    have h1 : ‖x₀ 1 - x_star 1‖ ^ 2 = ε := by
      have hsub : x₀ 1 - x_star 1 = Real.sqrt ε • e₀ := by simp [x₀]
      rw [hsub, norm_smul, he₀, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg ε),
        Real.sq_sqrt hε.le]
    linarith

private lemma mrkMinStepNorm_comp_perm_eq_zero {n d m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} {x_star : MRKState n d}
    (hcons : IsConsistentMultiSystem M b x_star) (σ : Equiv.Perm (Fin (n + 1))) :
    mrkMinStepNorm M b (x_star ∘ σ) = 0 := by
  rw [mrkMinStepNorm_of_pos hm]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun ℓ _ ↦ ?_
    obtain ⟨i, hi⟩ := (hcons.comp_perm σ) ℓ
    have hres0 : mrkResidual M b (x_star ∘ σ) ℓ i = 0 := by
      rw [mrkResidual_def, (isInClass_iff M b (x_star ∘ σ) ℓ i).mp hi, sub_self, abs_zero, zero_div]
    calc Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin (n + 1) ↦ mrkResidual M b (x_star ∘ σ) ℓ j)
        ≤ mrkResidual M b (x_star ∘ σ) ℓ i := Finset.inf'_le _ (Finset.mem_univ i)
      _ = 0 := hres0
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ⟨0, hm⟩))
    exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦ mrkResidual_nonneg M b (x_star ∘ σ) ⟨0, hm⟩ i

/-- Counterexample refuting strict positivity of `mrkMinStepNorm` on fixed-labeling non-basins:
on the concrete non-degenerate two-class system `(M, b, D_pmf, x_star)` from
`exists_nondegenerate_mrk_system`, taking the relabeled solution `x₀ := x_star ∘ Equiv.swap 0 1`,
there exist a uniform reachable-iterate error bound `D > 0` and threshold `ε₀ > 0`
(`ε₀ = 2 * ‖x_star 0 - x_star 1‖ ^ 2`) such that for every `ε ∈ (0, ε₀]`, `x₀` belongs to both
the coordinatewise non-basin set `C` and the total-error non-basin set
`{x | (∀ i, ‖x i - x_star i‖ ≤ D) ∧ ε ≤ mrkSqError x_star x}`, yet `mrkMinStepNorm M b x₀ = 0`. -/
theorem not_theorem2_line263_minStepNorm_pos_on_C :
    ∃ (M : Matrix (Fin 6) (Fin 2) ℝ) (b : Fin 6 → ℝ) (D_pmf : PMF (Fin 6))
      (x_star x₀ : MRKState 1 2) (D ε₀ : ℝ),
      (∀ ℓ : Fin 6, M ℓ ≠ 0) ∧ (∀ ℓ : Fin 6, 0 < D_pmf ℓ) ∧
        IsConsistentMultiSystem M b x_star ∧ IsUniqueUpToRelabeling M b x_star ∧
        0 < D ∧ 0 < ε₀ ∧
        (∀ y : MRKState 1 2, mrkReachable M b x₀ y → ∀ i : Fin 2, ‖y i - x_star i‖ ≤ D) ∧
        (∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
          (∀ i : Fin 2, ε / 2 ≤ ‖x₀ i - x_star i‖ ^ 2 ∧ ‖x₀ i - x_star i‖ ^ 2 ≤ D ^ 2) ∧
            ε ≤ mrkSqError x_star x₀) ∧
        mrkMinStepNorm M b x₀ = 0 := by
  obtain ⟨M, b, D_pmf, x_star, hM, hD_pmf, hcons, huniq, hne⟩ := exists_nondegenerate_mrk_system
  let x₀ : MRKState 1 2 := x_star ∘ Equiv.swap (0 : Fin 2) 1
  obtain ⟨D_bd, hD_bd_pos, hD_bd⟩ := exists_norm_bound_of_mrkReachable hM b x₀
  let C_x : ℝ := max ‖x_star 0‖ ‖x_star 1‖
  let D : ℝ := D_bd + C_x
  have hD_pos : 0 < D := by
    have hCx : 0 ≤ C_x := le_max_of_le_left (norm_nonneg _)
    linarith
  have hreach_err : ∀ y : MRKState 1 2, mrkReachable M b x₀ y →
      ∀ i : Fin 2, ‖y i - x_star i‖ ≤ D := fun y hy i ↦ by
    refine (norm_sub_le (y i) (x_star i)).trans (add_le_add (hD_bd y hy i) ?_)
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  let s : ℝ := ‖x_star 0 - x_star 1‖ ^ 2
  have hs_pos : 0 < s := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hsq_eq : ∀ i : Fin 2, ‖x₀ i - x_star i‖ ^ 2 = s := fun i ↦ by
    fin_cases i
    · simp [x₀, s, norm_sub_rev]
    · simp [x₀, s]
  have hle_D : ∀ i : Fin 2, ‖x₀ i - x_star i‖ ^ 2 ≤ D ^ 2 := fun i ↦
    pow_le_pow_left₀ (norm_nonneg _) (hreach_err x₀ (mrkReachable_self M b x₀) i) 2
  have htot_eq : mrkSqError x_star x₀ = 2 * s := by
    rw [mrkSqError_def, Fin.sum_univ_two, hsq_eq 0, hsq_eq 1]
    ring
  refine ⟨M, b, D_pmf, x_star, x₀, D, 2 * s, hM, hD_pmf, hcons, huniq, hD_pos, by linarith,
    hreach_err, fun ε hε ↦ ⟨fun i ↦ ⟨by rw [hsq_eq i]; linarith [hε.2], hle_D i⟩,
      by rw [htot_eq]; exact hε.2⟩,
    mrkMinStepNorm_comp_perm_eq_zero (by decide) hcons (Equiv.swap (0 : Fin 2) 1)⟩

/-- Permutation-invariant compact non-basin set:
`{x | (∀ i, ‖x i‖ ≤ D_bd) ∧ ε_basin ≤ mrkPermSqError x_star x}`. -/
def mrkPermNonBasin {n d : ℕ} (x_star : MRKState n d) (D_bd ε_basin : ℝ) :
    Set (MRKState n d) :=
  {x | (∀ i : Fin (n + 1), ‖x i‖ ≤ D_bd) ∧ ε_basin ≤ mrkPermSqError x_star x}

theorem mrkPermNonBasin_def {n d : ℕ} (x_star : MRKState n d) (D_bd ε_basin : ℝ) :
    mrkPermNonBasin x_star D_bd ε_basin =
      {x | (∀ i : Fin (n + 1), ‖x i‖ ≤ D_bd) ∧ ε_basin ≤ mrkPermSqError x_star x} :=
  rfl

@[simp, grind =]
theorem mem_mrkPermNonBasin {n d : ℕ} (x_star : MRKState n d) (D_bd ε_basin : ℝ)
    (x : MRKState n d) :
    x ∈ mrkPermNonBasin x_star D_bd ε_basin ↔
      (∀ i : Fin (n + 1), ‖x i‖ ≤ D_bd) ∧ ε_basin ≤ mrkPermSqError x_star x :=
  Iff.rfl

/-- Compactness, basin-complement escape, and strict positivity of `mrkMinStepNorm` on
`mrkPermNonBasin x_star D_bd ε_basin` (`0 < ε_basin`, `0 < m`, nonzero rows, and
`IsUniqueUpToRelabeling`):
1. any state bounded by `D_bd` lying outside `mrkPermNonBasin` lies in the permutation basin
   `mrkPermSqError x_star x < ε_basin`;
2. `mrkPermNonBasin x_star D_bd ε_basin` is compact; and
3. `mrkMinStepNorm M b` has a uniform strictly positive lower bound `c_min > 0` on
   `mrkPermNonBasin x_star D_bd ε_basin`. -/
theorem repaired_theorem2_perm_nonBasin_pos {n d m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin d) ℝ} (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) {b : Fin m → ℝ}
    {x_star : MRKState n d} (huniq : IsUniqueUpToRelabeling M b x_star) (D_bd : ℝ)
    {ε_basin : ℝ} (hε : 0 < ε_basin) :
    (∀ x : MRKState n d, (∀ i : Fin (n + 1), ‖x i‖ ≤ D_bd) →
      x ∉ mrkPermNonBasin x_star D_bd ε_basin → mrkPermSqError x_star x < ε_basin) ∧
      IsCompact (mrkPermNonBasin x_star D_bd ε_basin) ∧
      ∃ c_min : ℝ, 0 < c_min ∧
        ∀ x ∈ mrkPermNonBasin x_star D_bd ε_basin, c_min ≤ mrkMinStepNorm M b x := by
  have houtside : ∀ x : MRKState n d, (∀ i : Fin (n + 1), ‖x i‖ ≤ D_bd) →
      x ∉ mrkPermNonBasin x_star D_bd ε_basin → mrkPermSqError x_star x < ε_basin := by
    intro x hbd hnot
    rw [mem_mrkPermNonBasin, not_and] at hnot
    exact lt_of_not_ge (hnot hbd)
  let ballBox : Set (MRKState n d) := {x | ∀ i : Fin (n + 1), ‖x i‖ ≤ D_bd}
  have hball_eq : ballBox = Set.univ.pi fun _ : Fin (n + 1) ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D_bd := by
    ext x
    simp [ballBox, Metric.mem_closedBall, dist_zero_right]
  have hball_comp : IsCompact ballBox := by
    rw [hball_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 D_bd
  have hC_eq : mrkPermNonBasin x_star D_bd ε_basin =
      ballBox ∩ {x | ε_basin ≤ mrkPermSqError x_star x} := by
    ext x
    simp [ballBox, mrkPermNonBasin_def]
  have hC_comp : IsCompact (mrkPermNonBasin x_star D_bd ε_basin) := by
    rw [hC_eq]
    exact hball_comp.inter_right (isClosed_le continuous_const (continuous_mrkPermSqError x_star))
  refine ⟨houtside, hC_comp, ?_⟩
  by_cases hC_ne : (mrkPermNonBasin x_star D_bd ε_basin).Nonempty
  · obtain ⟨x_min, hx_mem, hx_min⟩ :=
      hC_comp.exists_isMinOn hC_ne (continuous_mrkMinStepNorm M b).continuousOn
    refine ⟨mrkMinStepNorm M b x_min, ?_, fun x hx ↦ hx_min hx⟩
    refine lt_of_le_of_ne (mrkMinStepNorm_nonneg M b x_min) ?_
    intro hzero
    obtain ⟨σ, hσ⟩ := exists_perm_of_mrkMinStepNorm_eq_zero hm hM huniq hzero.symm
    have hperm0 : mrkPermSqError x_star x_min = 0 := by
      refine le_antisymm ?_ (mrkPermSqError_nonneg x_star x_min)
      calc mrkPermSqError x_star x_min
          ≤ mrkSqError (x_star ∘ σ) x_min := mrkPermSqError_le x_star x_min σ
        _ = 0 := by rw [hσ, mrkSqError_self]
    rw [mem_mrkPermNonBasin] at hx_mem
    linarith [hx_mem.2]
  · exact ⟨1, one_pos, fun x hx ↦ absurd ⟨x, hx⟩ hC_ne⟩

end Theorem2Lines258And263

end Papers.arxiv_2212_03962
