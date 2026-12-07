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
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Classical Direction `(1) ==> (2), (3)` of Theorem 2.3

This module formalizes the implication `(1) ==> (2)` and `(1) ==> (3)` of Theorem 2.3 in
P. G. Casazza, *Bases equivalent to the unit vector basis of $c_0$ or $\ell_p$*
(`arXiv:2202.07057v1`, `main.tex:208`), proved under standard Lean axioms:
1. Equivalence-invariance of `HasUniformFinBlockEquiv`, `HasUniformFinBlockComplemented`, and
   `UnconditionalSchauderBasis.dualBasis`.
2. Direct verification of uniform `1`-equivalence and `1`-complementation of finitely supported
   unit-vector block bases for the canonical unit vector bases of `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)`
   (`1 ≤ p < ∞`).
3. Identification of the dual basic sequences of `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)` with the canonical
   unit vector bases of `ℓ^1(ℕ, 𝕜)`, `C₀(ℕ, 𝕜)`, and `ℓ^q(ℕ, 𝕜)` (`1 / p + 1 / q = 1`).
4. `thm_2_3_one_imp_two_and_three`: if an unconditional basis `b` of a Banach space is equivalent
   to the unit vector basis of `C₀(ℕ, 𝕜)` or `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`), then `b` satisfies both
   `HasDualUniformFinBlockEquiv b` and `HasDualUniformFinBlockComplemented b`.

## Main declarations

- `Papers.arxiv_2202_07057.HasUniformFinBlockEquiv.of_isEquivalent`
- `Papers.arxiv_2202_07057.HasUniformFinBlockComplemented.of_isEquivalent`
- `Papers.arxiv_2202_07057.dualBasis_isEquivalent_of_isEquivalent`
- `Papers.arxiv_2202_07057.zeroAtInfty_hasUniformFinBlockEquiv`
- `Papers.arxiv_2202_07057.zeroAtInfty_hasUniformFinBlockComplemented`
- `Papers.arxiv_2202_07057.lp_hasUniformFinBlockEquiv`
- `Papers.arxiv_2202_07057.lp_hasUniformFinBlockComplemented`
- `Papers.arxiv_2202_07057.zeroAtInfty_dualBasis_isEquivalent_lp_one`
- `Papers.arxiv_2202_07057.lp_one_dualBasis_isEquivalent_zeroAtInfty`
- `Papers.arxiv_2202_07057.lp_dualBasis_isEquivalent_lp_conj`
- `Papers.arxiv_2202_07057.thm_2_3_one_imp_two_and_three`

## Source correspondence

Corresponds to `main.tex`:
- Theorem 2.3 `(1) ==> (2), (3)` at `main.tex:195-208`: `thm_2_3_one_imp_two_and_three`.
-/

namespace Papers.arxiv_2202_07057

open scoped ZeroAtInfty lp ENNReal

public section

section EquivalenceTransfer

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private theorem map_finBlockBasis (T : X →L[𝕜] Y) (b₁ : UnconditionalSchauderBasis ℕ 𝕜 X)
    (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y) (hT : ∀ i, T (b₁ i) = b₂ i) (m : ℕ)
    (coeff : ℕ → 𝕜) (i : ℕ) :
    T (finBlockBasis b₁ m coeff i) = finBlockBasis b₂ m coeff i := by
  simp only [finBlockBasis_apply, map_sum, map_smul, hT]

private theorem finBlockBasis_smul_coeff (b : UnconditionalSchauderBasis ℕ 𝕜 X) (m : ℕ)
    (coeff : ℕ → 𝕜) (c : 𝕜) (i : ℕ) :
    finBlockBasis b m (fun r ↦ c * coeff r) i = c • finBlockBasis b m coeff i := by
  simp only [finBlockBasis_apply, mul_smul, ← Finset.smul_sum]

/-- Uniform `K`-equivalence of finitely supported unit-vector block bases is invariant under
basis equivalence (`main.tex:198-200`, `main.tex:208`). -/
theorem HasUniformFinBlockEquiv.of_isEquivalent
    {b₁ : UnconditionalSchauderBasis ℕ 𝕜 X} {b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y}
    (heq : b₁.IsEquivalent b₂) (h₁ : HasUniformFinBlockEquiv b₁) :
    HasUniformFinBlockEquiv b₂ := by
  rw [GeneralSchauderBasis.isEquivalent_def] at heq
  rw [hasUniformFinBlockEquiv_def] at h₁ ⊢
  obtain ⟨T, hT⟩ := heq
  obtain ⟨K₁, hK₁, hblock₁⟩ := h₁
  have hTsymm : ∀ i, T.symm (b₂ i) = b₁ i := fun i ↦ by
    rw [← hT i, T.symm_apply_apply]
  let C₁ : ℝ := max ‖(T : X →L[𝕜] Y)‖ 1
  let C₂ : ℝ := max ‖(T.symm : Y →L[𝕜] X)‖ 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  have hC₂ : 1 ≤ C₂ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := by linarith
  have hC₂_pos : 0 < C₂ := by linarith
  have hK₂_ge : 1 ≤ C₁ ^ 2 * C₂ ^ 2 * K₁ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC₁) (one_le_pow₀ hC₂)) hK₁
  refine ⟨C₁ ^ 2 * C₂ ^ 2 * K₁, hK₂_ge, ?_⟩
  intro m coeff hm hα₂
  set α₁ : X := finBlockBasis b₁ m coeff 0
  have hTα₁ : T α₁ = finBlockBasis b₂ m coeff 0 :=
    map_finBlockBasis (T : X →L[𝕜] Y) b₁ b₂ hT m coeff 0
  have hα₁_le : ‖α₁‖ ≤ C₂ := by
    have hsymm0 : T.symm (finBlockBasis b₂ m coeff 0) = α₁ :=
      map_finBlockBasis (T.symm : Y →L[𝕜] X) b₂ b₁ hTsymm m coeff 0
    calc ‖α₁‖ = ‖T.symm (finBlockBasis b₂ m coeff 0)‖ := by rw [hsymm0]
      _ = ‖(T.symm : Y →L[𝕜] X) (finBlockBasis b₂ m coeff 0)‖ := rfl
      _ ≤ ‖(T.symm : Y →L[𝕜] X)‖ * ‖finBlockBasis b₂ m coeff 0‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₂ * 1 := by rw [hα₂]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le_one
      _ = C₂ := mul_one _
  have hα₁_ge : 1 ≤ C₁ * ‖α₁‖ := by
    calc 1 = ‖finBlockBasis b₂ m coeff 0‖ := hα₂.symm
      _ = ‖(T : X →L[𝕜] Y) α₁‖ := by rw [← hTα₁]; rfl
      _ ≤ ‖(T : X →L[𝕜] Y)‖ * ‖α₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₁ * ‖α₁‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hα₁_pos : 0 < ‖α₁‖ := by
    by_contra hle
    push Not at hle
    have : ‖α₁‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [this, mul_zero] at hα₁_ge
    linarith
  have hα₁_inv_le : ‖α₁‖⁻¹ ≤ C₁ := by
    have hmul : ‖α₁‖⁻¹ * ‖α₁‖ ≤ C₁ * ‖α₁‖ := by rwa [inv_mul_cancel₀ hα₁_pos.ne']
    exact le_of_mul_le_mul_right hmul hα₁_pos
  let coeff' : ℕ → 𝕜 := fun r ↦ ((‖α₁‖ : ℝ) : 𝕜)⁻¹ * coeff r
  have hnorm₁ : ‖finBlockBasis b₁ m coeff' 0‖ = 1 := by
    rw [finBlockBasis_smul_coeff, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
    exact inv_mul_cancel₀ hα₁_pos.ne'
  have hseq₁ := hblock₁ m coeff' hm hnorm₁
  rw [UnconditionalSchauderBasis.isKEquivalentToSeq_def] at hseq₁ ⊢
  refine ⟨hK₂_ge, fun A a ↦ ?_⟩
  set S₁ : X := ∑ i ∈ A, a i • finBlockBasis b₁ m coeff i
  set S₁' : X := ∑ i ∈ A, a i • finBlockBasis b₁ m coeff' i
  set S₂ : Y := ∑ i ∈ A, a i • finBlockBasis b₂ m coeff i
  set B₁ : X := ∑ i ∈ A, a i • b₁ i
  set B₂ : Y := ∑ i ∈ A, a i • b₂ i
  have hS₁' : S₁' = ((‖α₁‖ : ℝ) : 𝕜)⁻¹ • S₁ := by
    dsimp only [S₁', S₁]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [coeff']
    rw [finBlockBasis_smul_coeff, smul_comm]
  have hS₁'_norm : ‖S₁'‖ = ‖α₁‖⁻¹ * ‖S₁‖ := by
    rw [hS₁', norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
  have hTS₁ : (T : X →L[𝕜] Y) S₁ = S₂ := by
    simp only [S₁, S₂, map_sum, map_smul, map_finBlockBasis (T : X →L[𝕜] Y) b₁ b₂ hT]
  have hTsymmS₂ : (T.symm : Y →L[𝕜] X) S₂ = S₁ := by
    simp only [S₁, S₂, map_sum, map_smul,
      map_finBlockBasis (T.symm : Y →L[𝕜] X) b₂ b₁ hTsymm]
  have hTB₁ : (T : X →L[𝕜] Y) B₁ = B₂ := by
    simp only [B₁, B₂, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i • ·) (hT i)
  have hTsymmB₂ : (T.symm : Y →L[𝕜] X) B₂ = B₁ := by
    simp only [B₁, B₂, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i • ·) (hTsymm i)
  have hS₁_le : ‖S₁‖ ≤ C₂ * ‖S₂‖ := by
    rw [← hTsymmS₂]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hS₂_le : ‖S₂‖ ≤ C₁ * ‖S₁‖ := by
    rw [← hTS₁]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hB₁_le : ‖B₁‖ ≤ C₂ * ‖B₂‖ := by
    rw [← hTsymmB₂]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hB₂_le : ‖B₂‖ ≤ C₁ * ‖B₁‖ := by
    rw [← hTB₁]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨hlow₁, hupp₁⟩ := hseq₁.2 A a
  have hK₂_pos : 0 < C₁ ^ 2 * C₂ ^ 2 * K₁ := lt_of_lt_of_le zero_lt_one hK₂_ge
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hK₂_pos]
    have hS₁'_le_K₁B₁ : ‖S₁'‖ ≤ K₁ * ‖B₁‖ := by
      rwa [one_div, inv_mul_le_iff₀ (by linarith)] at hlow₁
    have hS₁_eq : ‖S₁‖ = ‖α₁‖ * ‖S₁'‖ := by
      rw [hS₁'_norm, ← mul_assoc, mul_inv_cancel₀ hα₁_pos.ne', one_mul]
    calc ‖S₂‖ ≤ C₁ * ‖S₁‖ := hS₂_le
      _ = C₁ * (‖α₁‖ * ‖S₁'‖) := by rw [hS₁_eq]
      _ ≤ C₁ * (C₂ * (K₁ * ‖B₁‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hα₁_le hS₁'_le_K₁B₁ (norm_nonneg _) hC₂_pos.le) hC₁_pos.le
      _ ≤ C₁ * (C₂ * (K₁ * (C₂ * ‖B₂‖))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hB₁_le (by linarith)) hC₂_pos.le) hC₁_pos.le
      _ = (C₁ * C₂ ^ 2 * K₁) * ‖B₂‖ := by ring
      _ ≤ (C₁ ^ 2 * C₂ ^ 2 * K₁) * ‖B₂‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have : C₁ ≤ C₁ ^ 2 := by nlinarith
        nlinarith [sq_nonneg C₂]
  · calc ‖B₂‖ ≤ C₁ * ‖B₁‖ := hB₂_le
      _ ≤ C₁ * (K₁ * ‖S₁'‖) := mul_le_mul_of_nonneg_left hupp₁ hC₁_pos.le
      _ = C₁ * (K₁ * (‖α₁‖⁻¹ * ‖S₁‖)) := by rw [hS₁'_norm]
      _ ≤ C₁ * (K₁ * (C₁ * (C₂ * ‖S₂‖))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hα₁_inv_le hS₁_le (norm_nonneg _) hC₁_pos.le) (by linarith))
          hC₁_pos.le
      _ = (C₁ ^ 2 * C₂ * K₁) * ‖S₂‖ := by ring
      _ ≤ (C₁ ^ 2 * C₂ ^ 2 * K₁) * ‖S₂‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have : C₂ ≤ C₂ ^ 2 := by nlinarith
        nlinarith [sq_nonneg C₁]

/-- Uniform `K`-complementation of the closed spans of finitely supported unit-vector block bases
is invariant under basis equivalence (`main.tex:198`, `main.tex:201-203`, `main.tex:208`). -/
theorem HasUniformFinBlockComplemented.of_isEquivalent
    {b₁ : UnconditionalSchauderBasis ℕ 𝕜 X} {b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y}
    (heq : b₁.IsEquivalent b₂) (h₁ : HasUniformFinBlockComplemented b₁) :
    HasUniformFinBlockComplemented b₂ := by
  rw [GeneralSchauderBasis.isEquivalent_def] at heq
  rw [hasUniformFinBlockComplemented_def] at h₁ ⊢
  obtain ⟨T, hT⟩ := heq
  obtain ⟨K₁, hK₁, hcomp₁⟩ := h₁
  let C₁ : ℝ := max ‖(T : X →L[𝕜] Y)‖ 1
  let C₂ : ℝ := max ‖(T.symm : Y →L[𝕜] X)‖ 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  have hC₂ : 1 ≤ C₂ := le_max_right _ _
  refine ⟨C₁ * C₂ * K₁,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₁ hC₂) hK₁, ?_⟩
  intro m coeff hm hα₂
  set α₁ : X := finBlockBasis b₁ m coeff 0
  have hTα₁ : T α₁ = finBlockBasis b₂ m coeff 0 :=
    map_finBlockBasis (T : X →L[𝕜] Y) b₁ b₂ hT m coeff 0
  have hα₁_ge : 1 ≤ C₁ * ‖α₁‖ := by
    calc 1 = ‖finBlockBasis b₂ m coeff 0‖ := hα₂.symm
      _ = ‖(T : X →L[𝕜] Y) α₁‖ := by rw [← hTα₁]; rfl
      _ ≤ ‖(T : X →L[𝕜] Y)‖ * ‖α₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₁ * ‖α₁‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hα₁_pos : 0 < ‖α₁‖ := by
    by_contra hle
    push Not at hle
    have : ‖α₁‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [this, mul_zero] at hα₁_ge
    linarith
  let c : 𝕜 := ((‖α₁‖ : ℝ) : 𝕜)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (by exact_mod_cast hα₁_pos.ne')
  let coeff' : ℕ → 𝕜 := fun r ↦ c * coeff r
  have hnorm₁ : ‖finBlockBasis b₁ m coeff' 0‖ = 1 := by
    rw [finBlockBasis_smul_coeff, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
    exact inv_mul_cancel₀ hα₁_pos.ne'
  obtain ⟨P₁, hrange₁, hidem₁, hP₁_norm⟩ :=
    (Submodule.isKComplemented_def _ _).1 (hcomp₁ m coeff' hm hnorm₁)
  let P₂ : Y →L[𝕜] Y := (T : X →L[𝕜] Y).comp (P₁.comp (T.symm : Y →L[𝕜] X))
  have hspan_pre : T ⁻¹' (Submodule.span 𝕜 (Set.range (finBlockBasis b₂ m coeff)) : Set Y) =
      (Submodule.span 𝕜 (Set.range (finBlockBasis b₁ m coeff')) : Set X) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe]
    have hmap : Submodule.span 𝕜 (Set.range (finBlockBasis b₂ m coeff)) =
        (Submodule.span 𝕜 (Set.range (finBlockBasis b₁ m coeff'))).map T.toLinearMap := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨c⁻¹ • finBlockBasis b₁ m coeff' i, Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
        rw [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
          finBlockBasis_smul_coeff, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        exact map_finBlockBasis (T : X →L[𝕜] Y) b₁ b₂ hT m coeff i
      · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_toLinearEquiv, finBlockBasis_smul_coeff, T.map_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
        exact (map_finBlockBasis (T : X →L[𝕜] Y) b₁ b₂ hT m coeff i).symm
    rw [hmap]
    constructor
    · rintro ⟨z, hz, hTz⟩
      have : T.symm (T z) = T.symm (T x) := congrArg T.symm hTz
      rw [T.symm_apply_apply, T.symm_apply_apply] at this
      exact this ▸ hz
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hclos_iff : ∀ y : Y,
      y ∈ (Submodule.span 𝕜 (Set.range (finBlockBasis b₂ m coeff))).topologicalClosure ↔
        T.symm y ∈
          (Submodule.span 𝕜 (Set.range (finBlockBasis b₁ m coeff'))).topologicalClosure := by
    intro y
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Submodule.topologicalClosure_coe, ← hspan_pre]
    exact ⟨fun hy ↦ mem_closure_iff_nhds.2 fun U hU ↦ by
        obtain ⟨z, hzU, hzS⟩ := (mem_closure_iff_nhds.1 hy) (T.symm ⁻¹' U)
          (T.symm.continuous.continuousAt hU)
        refine ⟨T.symm z, hzU, ?_⟩
        rw [Set.mem_preimage, T.apply_symm_apply]
        exact hzS,
      fun hy ↦ mem_closure_iff_nhds.2 fun V hV ↦ by
        have hV' : V ∈ nhds (T (T.symm y)) := by rwa [T.apply_symm_apply]
        obtain ⟨x, hxV, hxS⟩ := (mem_closure_iff_nhds.1 hy) (T ⁻¹' V)
          (T.continuous.continuousAt hV')
        exact ⟨T x, hxV, hxS⟩⟩
  rw [Submodule.isKComplemented_def]
  refine ⟨P₂, ?_, ?_, ?_⟩
  · ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, P₂,
      ContinuousLinearMap.comp_apply, hclos_iff, ← hrange₁]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨T.symm z, by simp⟩
    · rintro ⟨x, hx⟩
      refine ⟨T x, ?_⟩
      simp only [ContinuousLinearEquiv.coe_coe, T.symm_apply_apply, hx, T.apply_symm_apply]
  · ext y
    simp only [ContinuousLinearMap.comp_apply, P₂, ContinuousLinearEquiv.coe_coe,
      T.symm_apply_apply]
    have h1 := DFunLike.congr_fun hidem₁ (T.symm y)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1]
  · calc ‖P₂‖ ≤ ‖(T : X →L[𝕜] Y)‖ * ‖P₁.comp (T.symm : Y →L[𝕜] X)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(T : X →L[𝕜] Y)‖ * (‖P₁‖ * ‖(T.symm : Y →L[𝕜] X)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ C₁ * (K₁ * C₂) :=
        mul_le_mul (le_max_left _ _)
          (mul_le_mul hP₁_norm (le_max_left _ _) (norm_nonneg _) (by linarith))
          (by positivity) (by linarith)
      _ = C₁ * C₂ * K₁ := by ring

/-- Equivalent unconditional bases on `ℕ` have equivalent dual basic sequences
(`main.tex:198-203`, `main.tex:208`). -/
theorem dualBasis_isEquivalent_of_isEquivalent [CompleteSpace X] [CompleteSpace Y]
    {b₁ : UnconditionalSchauderBasis ℕ 𝕜 X} {b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y}
    (heq : b₁.IsEquivalent b₂) :
    b₁.dualBasis.IsEquivalent b₂.dualBasis := by
  rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds]
  let T : X ≃L[𝕜] Y := heq.equiv
  let C₁ : ℝ := max ‖(T : X →L[𝕜] Y)‖ 1
  let C₂ : ℝ := max ‖(T.symm : Y →L[𝕜] X)‖ 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C₁⁻¹, inv_pos.mpr hC₁, C₂, hC₂, fun A a ↦ ?_⟩
  have hcomp₁ : ((∑ i ∈ A, a i • b₁.dualBasis i :
      (Submodule.span 𝕜 (Set.range b₁.coord)).topologicalClosure) : StrongDual 𝕜 X) =
      ((∑ i ∈ A, a i • b₂.dualBasis i :
        (Submodule.span 𝕜 (Set.range b₂.coord)).topologicalClosure) : StrongDual 𝕜 Y).comp
        (T : X →L[𝕜] Y) := by
    ext x
    simp only [Submodule.coe_sum, Submodule.coe_smul,
      UnconditionalSchauderBasis.coe_dualBasis_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heq.coord_equiv i x]
  have hcomp₂ : ((∑ i ∈ A, a i • b₂.dualBasis i :
      (Submodule.span 𝕜 (Set.range b₂.coord)).topologicalClosure) : StrongDual 𝕜 Y) =
      ((∑ i ∈ A, a i • b₁.dualBasis i :
        (Submodule.span 𝕜 (Set.range b₁.coord)).topologicalClosure) : StrongDual 𝕜 X).comp
        (T.symm : Y →L[𝕜] X) := by
    ext y
    simp only [Submodule.coe_sum, Submodule.coe_smul,
      UnconditionalSchauderBasis.coe_dualBasis_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := heq.coord_equiv i (T.symm y)
    dsimp only [T] at h ⊢
    rw [T.apply_symm_apply] at h
    rw [h]
  have hnorm₁ : ‖∑ i ∈ A, a i • b₁.dualBasis i‖ ≤ C₁ * ‖∑ i ∈ A, a i • b₂.dualBasis i‖ := by
    rw [← Submodule.norm_coe, hcomp₁]
    calc ‖((∑ i ∈ A, a i • b₂.dualBasis i :
            (Submodule.span 𝕜 (Set.range b₂.coord)).topologicalClosure) : StrongDual 𝕜 Y).comp
            (T : X →L[𝕜] Y)‖
        ≤ ‖((∑ i ∈ A, a i • b₂.dualBasis i :
            (Submodule.span 𝕜 (Set.range b₂.coord)).topologicalClosure) : StrongDual 𝕜 Y)‖ *
            ‖(T : X →L[𝕜] Y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖∑ i ∈ A, a i • b₂.dualBasis i‖ * C₁ := by
        rw [Submodule.norm_coe]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
      _ = C₁ * ‖∑ i ∈ A, a i • b₂.dualBasis i‖ := mul_comm _ _
  have hnorm₂ : ‖∑ i ∈ A, a i • b₂.dualBasis i‖ ≤ C₂ * ‖∑ i ∈ A, a i • b₁.dualBasis i‖ := by
    rw [← Submodule.norm_coe, hcomp₂]
    calc ‖((∑ i ∈ A, a i • b₁.dualBasis i :
            (Submodule.span 𝕜 (Set.range b₁.coord)).topologicalClosure) : StrongDual 𝕜 X).comp
            (T.symm : Y →L[𝕜] X)‖
        ≤ ‖((∑ i ∈ A, a i • b₁.dualBasis i :
            (Submodule.span 𝕜 (Set.range b₁.coord)).topologicalClosure) : StrongDual 𝕜 X)‖ *
            ‖(T.symm : Y →L[𝕜] X)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖∑ i ∈ A, a i • b₁.dualBasis i‖ * C₂ := by
        rw [Submodule.norm_coe]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
      _ = C₂ * ‖∑ i ∈ A, a i • b₁.dualBasis i‖ := mul_comm _ _
  exact ⟨(inv_mul_le_iff₀ hC₁).2 hnorm₁, hnorm₂⟩

end EquivalenceTransfer

section ZeroAtInftyBlocks

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem zeroAtInfty_finBlockBasis_eval {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜) (i n : ℕ) :
    finBlockBasis (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) m coeff i n =
      if i = n / m then coeff (n % m) else 0 := by
  rw [finBlockBasis_apply]
  have heval : (∑ r ∈ Finset.range m, coeff r •
      ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (i * m + r)) n =
      ∑ r ∈ Finset.range m, coeff r * (if n = i * m + r then (1 : 𝕜) else 0) := by
    rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ZeroAtInftyContinuousMap.unconditionalBasis_apply, ZeroAtInftyContinuousMap.single_apply]
  rw [heval]
  by_cases hi : i = n / m
  · subst hi
    have hmod_lt : n % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt n (by omega))
    rw [Finset.sum_eq_single (n % m)]
    · simp only [Nat.div_add_mod', ↓reduceIte, mul_one]
    · intro r _ hr
      have hne : n ≠ n / m * m + r := by
        have := Nat.div_add_mod' n m
        omega
      simp [hne]
    · intro hmem; exact absurd hmod_lt hmem
  · simp only [hi, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hne : n ≠ i * m + r := by
      intro h
      apply hi
      rw [h, Nat.mul_comm i m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hr_lt, add_zero]
    simp [hne]

private theorem zeroAtInfty_finBlockBasis_sum_eval {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜)
    (A : Finset ℕ) (a : ℕ → 𝕜) (n : ℕ) :
    (∑ i ∈ A, a i •
      finBlockBasis (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) m coeff i) n =
      (∑ i ∈ A, a i •
        ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) i) (n / m) *
        coeff (n % m) := by
  have hlhs : (∑ i ∈ A, a i •
      finBlockBasis (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) m coeff i) n =
      ∑ i ∈ A, a i * (if i = n / m then coeff (n % m) else 0) := by
    rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zeroAtInfty_finBlockBasis_eval hm]
  have hrhs : (∑ i ∈ A, a i •
      ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) i) (n / m) =
      ∑ i ∈ A, a i * (if n / m = i then (1 : 𝕜) else 0) := by
    rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ZeroAtInftyContinuousMap.unconditionalBasis_apply, ZeroAtInftyContinuousMap.single_apply]
  rw [hlhs, hrhs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = n / m <;> simp [hi, eq_comm]

private theorem zeroAtInfty_exists_unit_coeff {m : ℕ} (hm : 1 ≤ m) {coeff : ℕ → 𝕜}
    (hα : ‖finBlockBasis (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜))
      m coeff 0‖ = 1) :
    ∃ r₀ < m, ‖coeff r₀‖ = 1 := by
  obtain ⟨r₀, hr₀⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm
    (finBlockBasis (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) m coeff 0)
  rw [hα, zeroAtInfty_finBlockBasis_eval hm] at hr₀
  by_cases h0 : 0 = r₀ / m
  · have hr₀_lt : r₀ < m := by
      by_contra hge
      push Not at hge
      have : 1 ≤ r₀ / m := Nat.div_pos hge (by omega)
      omega
    have hmod : r₀ % m = r₀ := Nat.mod_eq_of_lt hr₀_lt
    simp only [h0, ↓reduceIte, hmod] at hr₀
    exact ⟨r₀, hr₀_lt, hr₀⟩
  · simp [h0] at hr₀

/-- Every finitely supported unit-vector block basis of `C₀(ℕ, 𝕜)` is `1`-equivalent to the
canonical unit vector basis of `C₀(ℕ, 𝕜)` (`main.tex:198-199`, `main.tex:208`). -/
theorem zeroAtInfty_hasUniformFinBlockEquiv :
    HasUniformFinBlockEquiv (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) := by
  let e0 := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  rw [hasUniformFinBlockEquiv_def]
  refine ⟨1, le_rfl, fun m coeff hm hα ↦ ?_⟩
  rw [UnconditionalSchauderBasis.isKEquivalentToSeq_def]
  refine ⟨le_rfl, fun A a ↦ ?_⟩
  have hcoeff_le : ∀ r < m, ‖coeff r‖ ≤ 1 := by
    intro r hr
    have hev : finBlockBasis e0 m coeff 0 r = coeff r := by
      rw [zeroAtInfty_finBlockBasis_eval hm]
      simp [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
    rw [← hev, ← hα]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm _ r
  obtain ⟨r₀, hr₀_lt, hr₀_norm⟩ := zeroAtInfty_exists_unit_coeff hm hα
  have hnorm_eq : ‖∑ i ∈ A, a i • finBlockBasis e0 m coeff i‖ = ‖∑ i ∈ A, a i • e0 i‖ := by
    apply le_antisymm
    · rw [ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)]
      intro n
      rw [zeroAtInfty_finBlockBasis_sum_eval hm, norm_mul]
      calc ‖(∑ i ∈ A, a i • e0 i) (n / m)‖ * ‖coeff (n % m)‖
          ≤ ‖∑ i ∈ A, a i • e0 i‖ * 1 :=
            mul_le_mul (ZeroAtInftyContinuousMap.norm_coe_le_norm _ _)
              (hcoeff_le (n % m) (Nat.mod_lt n (by omega))) (norm_nonneg _) (norm_nonneg _)
        _ = ‖∑ i ∈ A, a i • e0 i‖ := mul_one _
    · rw [ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)]
      intro i
      let n : ℕ := i * m + r₀
      have hdiv : n / m = i := by
        change (i * m + r₀) / m = i
        rw [Nat.mul_comm i m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hr₀_lt, add_zero]
      have hmod : n % m = r₀ := by
        change (i * m + r₀) % m = r₀
        rw [Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]
      have hev := zeroAtInfty_finBlockBasis_sum_eval hm coeff A a n
      rw [hdiv, hmod] at hev
      calc ‖(∑ j ∈ A, a j • e0 j) i‖ = ‖(∑ j ∈ A, a j • e0 j) i‖ * ‖coeff r₀‖ := by
            rw [hr₀_norm, mul_one]
        _ = ‖(∑ j ∈ A, a j • finBlockBasis e0 m coeff j) n‖ := by rw [hev, norm_mul]
        _ ≤ ‖∑ j ∈ A, a j • finBlockBasis e0 m coeff j‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm _ n
  exact ⟨by rw [one_div, inv_one, one_mul, hnorm_eq], by rw [one_mul, hnorm_eq]⟩

private noncomputable def zeroAtInftyBlockProj {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜) {r₀ : ℕ}
    (hr₀_norm : ‖coeff r₀‖ = 1) (hcoeff_le : ∀ r < m, ‖coeff r‖ ≤ 1) :
    C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) := by
  have htendsto : ∀ f : C₀(ℕ, 𝕜), Filter.Tendsto
      (fun n : ℕ ↦ (coeff (n % m) / coeff r₀) * f ((n / m) * m + r₀))
      Filter.cofinite (nhds 0) := by
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hf := Metric.tendsto_nhds.1 f.tendsto_cofinite ε hε
    rw [Filter.eventually_cofinite] at hf ⊢
    refine (hf.biUnion fun k _ ↦
      (Finset.range m).finite_toSet.image fun r ↦ (k - r₀) + r).subset ?_
    intro n hn
    simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hn
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, dist_zero_right, not_lt, Set.mem_image,
      Finset.mem_coe, Finset.mem_range, exists_prop]
    refine ⟨(n / m) * m + r₀, ?_, n % m, Nat.mod_lt n (by omega), ?_⟩
    · have hnorm_le : ‖(coeff (n % m) / coeff r₀) * f ((n / m) * m + r₀)‖ ≤
          ‖f ((n / m) * m + r₀)‖ := by
        rw [norm_mul, norm_div, hr₀_norm, div_one]
        exact mul_le_of_le_one_left (norm_nonneg _) (hcoeff_le (n % m) (Nat.mod_lt n (by omega)))
      exact hn.trans hnorm_le
    · have := Nat.div_add_mod' n m
      omega
  let raw : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜) :=
    { toFun := fun f ↦ ZeroAtInftyContinuousMap.mkOfDiscrete _ (htendsto f)
      map_add' := fun f g ↦ by
        ext n
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, add_apply]
        ring
      map_smul' := fun c f ↦ by
        ext n
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, RingHom.id_apply, smul_apply,
          smul_eq_mul]
        ring }
  refine raw.mkContinuous 1 fun f ↦ ?_
  rw [one_mul, ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)]
  intro n
  simp only [raw, LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
    norm_mul, norm_div, hr₀_norm, div_one]
  calc ‖coeff (n % m)‖ * ‖f ((n / m) * m + r₀)‖
      ≤ 1 * ‖f‖ := mul_le_mul (hcoeff_le (n % m) (Nat.mod_lt n (by omega)))
        (ZeroAtInftyContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) zero_le_one
    _ = ‖f‖ := one_mul _

private theorem zeroAtInftyBlockProj_norm_le {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜) {r₀ : ℕ}
    (hr₀_norm : ‖coeff r₀‖ = 1) (hcoeff_le : ∀ r < m, ‖coeff r‖ ≤ 1) :
    ‖zeroAtInftyBlockProj hm coeff hr₀_norm hcoeff_le‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)]
  intro n
  dsimp only [zeroAtInftyBlockProj]
  rw [LinearMap.mkContinuous_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
    norm_mul, norm_div, hr₀_norm, div_one]
  calc ‖coeff (n % m)‖ * ‖f ((n / m) * m + r₀)‖
      ≤ 1 * ‖f‖ := mul_le_mul (hcoeff_le (n % m) (Nat.mod_lt n (by omega)))
        (ZeroAtInftyContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) zero_le_one
    _ = ‖f‖ := one_mul _

private theorem zeroAtInfty_range_subset_closure_blockSpan {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜)
    (r₀ : ℕ) (P : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))
    (hP_apply : ∀ (f : C₀(ℕ, 𝕜)) (n : ℕ),
      P f n = (coeff (n % m) / coeff r₀) * f ((n / m) * m + r₀)) :
    LinearMap.range P.toLinearMap ≤
      (Submodule.span 𝕜 (Set.range (finBlockBasis
        (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜))
        m coeff))).topologicalClosure := by
  let e0 := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  rintro _ ⟨f, rfl⟩
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_nhds]
  intro U hU
  have hmul_tendsto : Filter.Tendsto (fun N : ℕ ↦ N * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦
      ⟨b, fun N hN ↦ le_trans hN (Nat.le_mul_of_pos_right N (by omega))⟩
  have htendsto0 : Filter.Tendsto (fun N : ℕ ↦ e0.toSchauderBasis.proj (N * m) (P f))
      Filter.atTop (nhds (P f)) :=
    (e0.toSchauderBasis.tendsto_proj (P f)).comp hmul_tendsto
  have htendsto : Filter.Tendsto (fun N : ℕ ↦ e0.proj (Finset.range (N * m)) (P f))
      Filter.atTop (nhds (P f)) := by
    simpa only [UnconditionalSchauderBasis.toSchauderBasis_proj] using htendsto0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htendsto hU)
  refine ⟨e0.proj (Finset.range (N * m)) (P f), hN N le_rfl, ?_⟩
  have hproj_eq : e0.proj (Finset.range (N * m)) (P f) =
      ∑ i ∈ Finset.range N, (f (i * m + r₀) / coeff r₀) • finBlockBasis e0 m coeff i := by
    ext n
    rw [ZeroAtInftyContinuousMap.unconditionalBasis_proj_apply, hP_apply,
      zeroAtInfty_finBlockBasis_sum_eval hm]
    have heval : (∑ i ∈ Finset.range N,
        (f (i * m + r₀) / coeff r₀) • e0 i) (n / m) =
        if n / m < N then f ((n / m) * m + r₀) / coeff r₀ else 0 := by
      rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
      simp only [e0, ZeroAtInftyContinuousMap.unconditionalBasis_apply, FunLike.coe_smul,
        Pi.smul_apply, ZeroAtInftyContinuousMap.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      by_cases hlt : n / m < N
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single (n / m)]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro hmem; exact absurd (Finset.mem_range.2 hlt) hmem
      · simp only [hlt, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i hi
        have hne : n / m ≠ i := by have := Finset.mem_range.1 hi; omega
        simp [hne]
    rw [heval]
    by_cases hn : n < N * m
    · have hdiv_lt : n / m < N := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).2 hn
      simp only [Finset.mem_range, hn, ↓reduceIte, hdiv_lt]
      ring
    · have hdiv_ge : ¬ n / m < N := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < m)]
        exact hn
      simp [Finset.mem_range, hn, hdiv_ge]
  rw [SetLike.mem_coe, hproj_eq]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every finitely supported unit-vector block basis of `C₀(ℕ, 𝕜)` is `1`-complemented in
`C₀(ℕ, 𝕜)` (`main.tex:198`, `main.tex:201-202`, `main.tex:208`). -/
theorem zeroAtInfty_hasUniformFinBlockComplemented :
    HasUniformFinBlockComplemented
      (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) := by
  let e0 := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  rw [hasUniformFinBlockComplemented_def]
  refine ⟨1, le_rfl, fun m coeff hm hα ↦ ?_⟩
  have hcoeff_le : ∀ r < m, ‖coeff r‖ ≤ 1 := by
    intro r hr
    have hev : finBlockBasis e0 m coeff 0 r = coeff r := by
      rw [zeroAtInfty_finBlockBasis_eval hm]
      simp [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
    rw [← hev, ← hα]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm _ r
  obtain ⟨r₀, hr₀_lt, hr₀_norm⟩ := zeroAtInfty_exists_unit_coeff hm hα
  have hr₀_ne : coeff r₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hr₀_norm
    exact zero_ne_one hr₀_norm
  let P := zeroAtInftyBlockProj hm coeff hr₀_norm hcoeff_le
  have hP_apply : ∀ (f : C₀(ℕ, 𝕜)) (n : ℕ),
      P f n = (coeff (n % m) / coeff r₀) * f ((n / m) * m + r₀) := fun f n ↦ by
    dsimp only [P, zeroAtInftyBlockProj]
    rw [LinearMap.mkContinuous_apply]
    exact congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n
  have hP_block : ∀ i : ℕ, P (finBlockBasis e0 m coeff i) = finBlockBasis e0 m coeff i := by
    intro i
    ext n
    rw [hP_apply, zeroAtInfty_finBlockBasis_eval hm, zeroAtInfty_finBlockBasis_eval hm]
    have hdiv : ((n / m) * m + r₀) / m = n / m := by
      rw [Nat.mul_comm (n / m) m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hr₀_lt,
        add_zero]
    have hmod : ((n / m) * m + r₀) % m = r₀ := by
      rw [Nat.mul_comm (n / m) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]
    rw [hdiv, hmod]
    by_cases hi : i = n / m
    · simp [hi, div_mul_cancel₀ _ hr₀_ne]
    · simp [hi]
  have hidem : P.comp P = P := by
    ext f n
    simp only [ContinuousLinearMap.comp_apply, hP_apply]
    have hdiv : ((n / m) * m + r₀) / m = n / m := by
      rw [Nat.mul_comm (n / m) m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hr₀_lt,
        add_zero]
    have hmod : ((n / m) * m + r₀) % m = r₀ := by
      rw [Nat.mul_comm (n / m) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]
    rw [hdiv, hmod, div_self hr₀_ne, one_mul]
  rw [Submodule.isKComplemented_def]
  refine ⟨P, ?_, hidem, zeroAtInftyBlockProj_norm_le hm coeff hr₀_norm hcoeff_le⟩
  apply le_antisymm
  · exact zeroAtInfty_range_subset_closure_blockSpan hm coeff r₀ P hP_apply
  · have hclosed : IsClosed (LinearMap.range P.toLinearMap : Set C₀(ℕ, 𝕜)) := by
      have heq_ker : (LinearMap.range P.toLinearMap : Set C₀(ℕ, 𝕜)) =
          (LinearMap.ker (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) - P).toLinearMap : Set C₀(ℕ, 𝕜)) := by
        ext g
        simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          LinearMap.mem_ker, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
        constructor
        · rintro ⟨f, rfl⟩
          have h := DFunLike.congr_fun hidem f
          simp only [ContinuousLinearMap.comp_apply] at h
          exact h.symm
        · intro hg
          exact ⟨g, hg.symm⟩
      rw [heq_ker]
      exact ContinuousLinearMap.isClosed_ker _
    have hle : Submodule.span 𝕜 (Set.range (finBlockBasis e0 m coeff)) ≤
        LinearMap.range P.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨finBlockBasis e0 m coeff i, hP_block i⟩
    exact Submodule.topologicalClosure_minimal _ hle hclosed

end ZeroAtInftyBlocks

section LpBlocks

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem lp_finBlockBasis_apply_coord {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜) (i n : ℕ) :
    finBlockBasis (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp) m coeff i n =
      if i = n / m then coeff (n % m) else 0 := by
  rw [finBlockBasis_apply]
  have heval : (∑ r ∈ Finset.range m, coeff r •
      lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp (i * m + r)) n =
      ∑ r ∈ Finset.range m, coeff r * (if n = i * m + r then (1 : 𝕜) else 0) := by
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unconditionalBasis_apply,
      lp.single_apply, Pi.single_apply]
  rw [heval]
  by_cases hi : i = n / m
  · subst hi
    have hmod_lt : n % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt n (by omega))
    rw [Finset.sum_eq_single (n % m)]
    · simp only [Nat.div_add_mod', ↓reduceIte, mul_one]
    · intro r _ hr
      have hne : n ≠ n / m * m + r := by
        have := Nat.div_add_mod' n m
        omega
      simp [hne]
    · intro hmem; exact absurd hmod_lt hmem
  · simp only [hi, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hne : n ≠ i * m + r := by
      intro h
      apply hi
      rw [h, Nat.mul_comm i m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hr_lt, add_zero]
    simp [hne]

private theorem lp_finBlockBasis_sum_coord {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜) (A : Finset ℕ) (a : ℕ → 𝕜) (n : ℕ) :
    (∑ i ∈ A, a i •
      finBlockBasis (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp) m coeff i) n =
      (∑ i ∈ A, a i •
        lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp i) (n / m) * coeff (n % m) := by
  have hlhs : (∑ i ∈ A, a i •
      finBlockBasis (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp) m coeff i) n =
      ∑ i ∈ A, a i * (if i = n / m then coeff (n % m) else 0) := by
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp_finBlockBasis_apply_coord hp hm]
  have hrhs : (∑ i ∈ A, a i •
      lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp i) (n / m) =
      ∑ i ∈ A, a i * (if n / m = i then (1 : 𝕜) else 0) := by
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unconditionalBasis_apply,
      lp.single_apply, Pi.single_apply]
  rw [hlhs, hrhs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = n / m <;> simp [hi, eq_comm]

private theorem sum_range_mul_blocks {M m : ℕ} (hm : 1 ≤ m) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.range (M * m), g n =
      ∑ i ∈ Finset.range M, ∑ r ∈ Finset.range m, g (i * m + r) := by
  symm
  rw [← Finset.sum_product']
  refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 * m + p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨i, r⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    calc i * m + r < i * m + m := Nat.add_lt_add_left hp.2 _
      _ = (i + 1) * m := by ring
      _ ≤ M * m := Nat.mul_le_mul_right m hp.1
  · intro ⟨i₁, r₁⟩ hp₁ ⟨i₂, r₂⟩ hp₂ h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp₁ hp₂
    dsimp only at h
    have hi : i₁ = i₂ := by
      have hdiv := congrArg (· / m) h
      simp only [Nat.mul_comm _ m, Nat.mul_add_div (by omega : 0 < m),
        Nat.div_eq_of_lt hp₁.2, Nat.div_eq_of_lt hp₂.2, add_zero] at hdiv
      exact hdiv
    ext
    · exact hi
    · subst hi; omega
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_range] at hn
    refine ⟨(n / m, n % m), ?_, Nat.div_add_mod' n m⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    exact ⟨(Nat.div_lt_iff_lt_mul (by omega : 0 < m)).2 hn, Nat.mod_lt n (by omega)⟩

private theorem lp_coeff_sum_rpow_eq_one {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {m : ℕ} {coeff : ℕ → 𝕜}
    (hα : ‖finBlockBasis (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
      (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top) m coeff 0‖ = 1) :
    ∑ r ∈ Finset.range m, ‖coeff r‖ ^ p = 1 := by
  let pE := ENNReal.ofReal p
  have hpE_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hpE_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hpE_toReal]; linarith
  have heq : finBlockBasis (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
      (p := pE) ENNReal.ofReal_ne_top) m coeff 0 =
      ∑ r ∈ Finset.range m, lp.single pE r (coeff r) := by
    rw [finBlockBasis_zero_eq]
    apply Finset.sum_congr rfl
    intro r _
    rw [lp.unconditionalBasis_apply, ← lp.single_smul, smul_eq_mul, mul_one]
  have hnorm := lp.norm_sum_single hpE_pos coeff (Finset.range m)
  rw [← heq, hα, hpE_toReal, Real.one_rpow] at hnorm
  exact hnorm.symm

/-- Every finitely supported unit-vector block basis of `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`) is
`1`-equivalent to the canonical unit vector basis of `ℓ^p(ℕ, 𝕜)` (`main.tex:198-199`,
`main.tex:208`). -/
theorem lp_hasUniformFinBlockEquiv {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    HasUniformFinBlockEquiv
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top) := by
  let pE := ENNReal.ofReal p
  let ep := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := pE) ENNReal.ofReal_ne_top
  have hpE_toReal : pE.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hpE_pos : 0 < pE.toReal := by rw [hpE_toReal]; linarith
  rw [hasUniformFinBlockEquiv_def]
  refine ⟨1, le_rfl, fun m coeff hm hα ↦ ?_⟩
  have hcoeff_sum := lp_coeff_sum_rpow_eq_one hp hα
  rw [UnconditionalSchauderBasis.isKEquivalentToSeq_def]
  refine ⟨le_rfl, fun A a ↦ ?_⟩
  let M : ℕ := A.sup id + 1
  have hAM : A ⊆ Finset.range M := fun i hi ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hblock_eq : ∑ i ∈ A, a i • finBlockBasis ep m coeff i =
      ∑ n ∈ Finset.range (M * m),
        lp.single pE n ((if n / m ∈ A then a (n / m) else 0) * coeff (n % m)) := by
    ext n
    rw [lp_finBlockBasis_sum_coord ENNReal.ofReal_ne_top hm]
    have hep_eval : (∑ i ∈ A, a i • ep i) (n / m) = if n / m ∈ A then a (n / m) else 0 := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp [ep, lp.unconditionalBasis_apply, lp.single_apply, Pi.single_apply]
    rw [hep_eval]
    have hsum_eval : (∑ k ∈ Finset.range (M * m),
        lp.single pE k ((if k / m ∈ A then a (k / m) else 0) * coeff (k % m))) n =
        if n < M * m then (if n / m ∈ A then a (n / m) else 0) * coeff (n % m) else 0 := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp [lp.single_apply, Pi.single_apply]
    rw [hsum_eval]
    by_cases hnA : n / m ∈ A
    · have hn_lt : n < M * m := by
        have hdiv_lt : n / m < M := Finset.mem_range.1 (hAM hnA)
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).1 hdiv_lt
      simp [hnA, hn_lt]
    · simp [hnA]
  have hnorm_block_rpow : ‖∑ i ∈ A, a i • finBlockBasis ep m coeff i‖ ^ p =
      ∑ i ∈ A, ‖a i‖ ^ p := by
    rw [hblock_eq]
    have h1 := lp.norm_sum_single hpE_pos
      (fun n : ℕ ↦ (if n / m ∈ A then a (n / m) else 0) * coeff (n % m))
      (Finset.range (M * m))
    rw [hpE_toReal] at h1
    rw [h1, sum_range_mul_blocks hm]
    have hinner : ∑ i ∈ Finset.range M, ∑ r ∈ Finset.range m,
        ‖(if (i * m + r) / m ∈ A then a ((i * m + r) / m) else 0) * coeff ((i * m + r) % m)‖ ^ p =
        (∑ i ∈ Finset.range M, ‖if i ∈ A then a i else 0‖ ^ p) *
          ∑ r ∈ Finset.range m, ‖coeff r‖ ^ p := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hr_lt : r < m := Finset.mem_range.1 hr
      have hdiv : (i * m + r) / m = i := by
        rw [Nat.mul_comm i m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hr_lt, add_zero]
      have hmod : (i * m + r) % m = r := by
        rw [Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      rw [hdiv, hmod, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [hinner, hcoeff_sum, mul_one, ← Finset.sum_subset hAM]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [hi]
    · intro i _ hiA
      simp [hiA, Real.zero_rpow (by linarith : p ≠ 0)]
  have hnorm_ep_rpow : ‖∑ i ∈ A, a i • ep i‖ ^ p = ∑ i ∈ A, ‖a i‖ ^ p := by
    have heq : ∑ i ∈ A, a i • ep i = ∑ i ∈ A, lp.single pE i (a i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [lp.unconditionalBasis_apply, ← lp.single_smul, smul_eq_mul, mul_one]
    have h1 := lp.norm_sum_single hpE_pos a A
    rw [← heq, hpE_toReal] at h1
    exact h1
  have hnorm_eq : ‖∑ i ∈ A, a i • finBlockBasis ep m coeff i‖ = ‖∑ i ∈ A, a i • ep i‖ := by
    have hpow : (‖∑ i ∈ A, a i • finBlockBasis ep m coeff i‖ ^ p) ^ p⁻¹ =
        (‖∑ i ∈ A, a i • ep i‖ ^ p) ^ p⁻¹ := by
      rw [hnorm_block_rpow, hnorm_ep_rpow]
    rwa [Real.rpow_rpow_inv (norm_nonneg _) (by linarith),
      Real.rpow_rpow_inv (norm_nonneg _) (by linarith)] at hpow
  dsimp only [ep] at hnorm_eq
  exact ⟨by rw [one_div, inv_one, one_mul, hnorm_eq], by rw [one_mul, hnorm_eq]⟩

private noncomputable def lpBlockDualCoeff (p : ℝ) (coeff : ℕ → 𝕜) (s : ℕ) : 𝕜 :=
  if coeff s = 0 then 0 else star (coeff s) * RCLike.ofReal (‖coeff s‖ ^ (p - 2))

private theorem lpBlockDualCoeff_mul_self {p : ℝ} (hp : 1 ≤ p) (coeff : ℕ → 𝕜) (s : ℕ) :
    lpBlockDualCoeff p coeff s * coeff s = RCLike.ofReal (‖coeff s‖ ^ p) := by
  unfold lpBlockDualCoeff
  by_cases hs : coeff s = 0
  · simp [hs, Real.zero_rpow (by linarith : p ≠ 0)]
  · simp only [hs, ↓reduceIte]
    have hstar : star (coeff s) * coeff s = RCLike.ofReal (‖coeff s‖ ^ 2) := by
      rw [RCLike.star_def, mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
    calc star (coeff s) * RCLike.ofReal (‖coeff s‖ ^ (p - 2)) * coeff s
        = (star (coeff s) * coeff s) * RCLike.ofReal (‖coeff s‖ ^ (p - 2)) := by ring
      _ = RCLike.ofReal (‖coeff s‖ ^ 2 * ‖coeff s‖ ^ (p - 2)) := by
        rw [hstar, RCLike.ofReal_mul]
      _ = RCLike.ofReal (‖coeff s‖ ^ (2 : ℝ) * ‖coeff s‖ ^ (p - 2)) := by norm_cast
      _ = RCLike.ofReal (‖coeff s‖ ^ (2 + (p - 2))) := by
        rw [← Real.rpow_add (norm_pos_iff.mpr hs)]
      _ = RCLike.ofReal (‖coeff s‖ ^ p) := by ring_nf

private theorem norm_lpBlockDualCoeff (p : ℝ) (coeff : ℕ → 𝕜) (s : ℕ) :
    ‖lpBlockDualCoeff p coeff s‖ = if coeff s = 0 then 0 else ‖coeff s‖ ^ (p - 1) := by
  unfold lpBlockDualCoeff
  by_cases hs : coeff s = 0
  · simp [hs]
  · simp only [hs, ↓reduceIte, norm_mul, norm_star, RCLike.norm_ofReal,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖coeff s‖ * ‖coeff s‖ ^ (p - 2)
        = ‖coeff s‖ ^ (1 : ℝ) * ‖coeff s‖ ^ (p - 2) := by rw [Real.rpow_one]
      _ = ‖coeff s‖ ^ (1 + (p - 2)) := (Real.rpow_add (norm_pos_iff.mpr hs) 1 (p - 2)).symm
      _ = ‖coeff s‖ ^ (p - 1) := by ring_nf

private theorem norm_sum_lpBlockDualCoeff_rpow_le {p : ℝ} (hp : 1 ≤ p) {m : ℕ}
    {coeff : ℕ → 𝕜} (hcoeff_sum : ∑ r ∈ Finset.range m, ‖coeff r‖ ^ p = 1) (y : ℕ → 𝕜) :
    ‖∑ s ∈ Finset.range m, lpBlockDualCoeff p coeff s * y s‖ ^ p ≤
      ∑ s ∈ Finset.range m, ‖y s‖ ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [Real.rpow_one]
    calc ‖∑ s ∈ Finset.range m, lpBlockDualCoeff 1 coeff s * y s‖
        ≤ ∑ s ∈ Finset.range m, ‖lpBlockDualCoeff 1 coeff s * y s‖ := norm_sum_le _ _
      _ = ∑ s ∈ Finset.range m, ‖lpBlockDualCoeff 1 coeff s‖ * ‖y s‖ := by simp [norm_mul]
      _ ≤ ∑ s ∈ Finset.range m, 1 * ‖y s‖ := by
        apply Finset.sum_le_sum
        intro s _
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [norm_lpBlockDualCoeff]
        split_ifs <;> simp
      _ = ∑ s ∈ Finset.range m, ‖y s‖ ^ (1 : ℝ) := by simp
  · let q : ℝ := p / (p - 1)
    have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp1
    have hq_pos : 0 < q := hpq.symm.pos
    have hγq : ∑ s ∈ Finset.range m, ‖lpBlockDualCoeff p coeff s‖ ^ q = 1 := by
      rw [← hcoeff_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [norm_lpBlockDualCoeff]
      by_cases hs : coeff s = 0
      · simp [hs, Real.zero_rpow hq_pos.ne', Real.zero_rpow (by linarith : p ≠ 0)]
      · simp only [hs, ↓reduceIte, ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range m)
      (f := fun s ↦ ‖y s‖) (g := fun s ↦ ‖lpBlockDualCoeff p coeff s‖) hpq
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    rw [hγq, Real.one_rpow, mul_one] at hholder
    have htri : ‖∑ s ∈ Finset.range m, lpBlockDualCoeff p coeff s * y s‖ ≤
        (∑ s ∈ Finset.range m, ‖y s‖ ^ p) ^ (1 / p) := by
      calc ‖∑ s ∈ Finset.range m, lpBlockDualCoeff p coeff s * y s‖
          ≤ ∑ s ∈ Finset.range m, ‖lpBlockDualCoeff p coeff s * y s‖ := norm_sum_le _ _
        _ = ∑ s ∈ Finset.range m, ‖y s‖ * ‖lpBlockDualCoeff p coeff s‖ := by
          simp [norm_mul, mul_comm]
        _ ≤ (∑ s ∈ Finset.range m, ‖y s‖ ^ p) ^ (1 / p) := hholder
    calc ‖∑ s ∈ Finset.range m, lpBlockDualCoeff p coeff s * y s‖ ^ p
        ≤ ((∑ s ∈ Finset.range m, ‖y s‖ ^ p) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) htri (by linarith)
      _ = ∑ s ∈ Finset.range m, ‖y s‖ ^ p := by
        rw [one_div, Real.rpow_inv_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by linarith)]

private noncomputable def lpBlockProj {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜)
    (hcoeff_sum : ∑ r ∈ Finset.range m, ‖coeff r‖ ^ p = 1) :
    ℓ^(ENNReal.ofReal p)(ℕ, 𝕜) →L[𝕜] ℓ^(ENNReal.ofReal p)(ℕ, 𝕜) := by
  let pE := ENNReal.ofReal p
  have hpE_toReal : pE.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hpE_pos : 0 < pE.toReal := by rw [hpE_toReal]; linarith
  let γ := lpBlockDualCoeff p coeff
  let rawFun : ℓ^pE(ℕ, 𝕜) → ℕ → 𝕜 := fun f n ↦
    coeff (n % m) * ∑ s ∈ Finset.range m, γ s * f ((n / m) * m + s)
  have hblock_bound : ∀ (f : ℓ^pE(ℕ, 𝕜)) (N : ℕ),
      ∑ n ∈ Finset.range (N * m), ‖rawFun f n‖ ^ p ≤ ‖f‖ ^ p := by
    intro f N
    rw [sum_range_mul_blocks hm]
    have h1 : ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range m, ‖rawFun f (i * m + r)‖ ^ p =
        ∑ i ∈ Finset.range N,
          ‖∑ s ∈ Finset.range m, γ s * f (i * m + s)‖ ^ p := by
      apply Finset.sum_congr rfl
      intro i _
      have hinner : ∑ r ∈ Finset.range m, ‖rawFun f (i * m + r)‖ ^ p =
          (∑ r ∈ Finset.range m, ‖coeff r‖ ^ p) *
            ‖∑ s ∈ Finset.range m, γ s * f (i * m + s)‖ ^ p := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r hr
        have hr_lt : r < m := Finset.mem_range.1 hr
        have hdiv : (i * m + r) / m = i := by
          rw [Nat.mul_comm i m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hr_lt,
            add_zero]
        have hmod : (i * m + r) % m = r := by
          rw [Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [rawFun, hdiv, hmod, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      rw [hinner, hcoeff_sum, one_mul]
    rw [h1]
    calc ∑ i ∈ Finset.range N, ‖∑ s ∈ Finset.range m, γ s * f (i * m + s)‖ ^ p
        ≤ ∑ i ∈ Finset.range N, ∑ s ∈ Finset.range m, ‖f (i * m + s)‖ ^ p :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_lpBlockDualCoeff_rpow_le hp hcoeff_sum _
      _ = ∑ n ∈ Finset.range (N * m), ‖f n‖ ^ p :=
        (sum_range_mul_blocks hm fun n ↦ ‖f n‖ ^ p).symm
      _ ≤ ∑' n, ‖f n‖ ^ p :=
        ((lp.memℓp f).summable hpE_pos |> fun hs ↦ by
          rw [hpE_toReal] at hs
          exact hs.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖f‖ ^ p := by
        have h := lp.norm_rpow_eq_tsum hpE_pos f
        rw [hpE_toReal] at h
        exact h.symm
  have hmem : ∀ f : ℓ^pE(ℕ, 𝕜), Memℓp (rawFun f) pE := by
    intro f
    rw [memℓp_gen_iff'' hpE_pos]
    refine ⟨‖f‖ ^ p, Real.rpow_nonneg (norm_nonneg _) _, fun u ↦ ?_⟩
    rw [hpE_toReal]
    let N : ℕ := u.sup id + 1
    have hu : u ⊆ Finset.range (N * m) := by
      intro n hn
      rw [Finset.mem_range]
      have hn_lt : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
      exact lt_of_lt_of_le hn_lt (Nat.le_mul_of_pos_right N (by omega))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _).trans (hblock_bound f N)
  let rawLin : ℓ^pE(ℕ, 𝕜) →ₗ[𝕜] ℓ^pE(ℕ, 𝕜) :=
    { toFun := fun f ↦ ⟨rawFun f, hmem f⟩
      map_add' := fun f g ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply, rawFun, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext n
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, rawFun,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  refine rawLin.mkContinuous 1 fun f ↦ ?_
  rw [one_mul]
  have htsum : ∑' n, ‖rawFun f n‖ ^ p ≤ ‖f‖ ^ p := by
    have hsum := (hmem f).summable hpE_pos
    rw [hpE_toReal] at hsum
    refine hsum.tsum_le_of_sum_le fun u ↦ ?_
    let N : ℕ := u.sup id + 1
    have hu : u ⊆ Finset.range (N * m) := by
      intro n hn
      rw [Finset.mem_range]
      have hn_lt : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
      exact lt_of_lt_of_le hn_lt (Nat.le_mul_of_pos_right N (by omega))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _).trans (hblock_bound f N)
  have hnorm_rpow := lp.norm_rpow_eq_tsum hpE_pos (rawLin f)
  rw [hpE_toReal] at hnorm_rpow
  have hle : ‖rawLin f‖ ^ p ≤ ‖f‖ ^ p := hnorm_rpow.trans_le htsum
  have hp_pos : 0 < p := by linarith [hp]
  have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle
    (inv_nonneg.2 hp_pos.le)
  rwa [Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne',
    Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne'] at hinv

private theorem lpBlockProj_apply {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜)
    (hcoeff_sum : ∑ r ∈ Finset.range m, ‖coeff r‖ ^ p = 1)
    (f : ℓ^(ENNReal.ofReal p)(ℕ, 𝕜)) (n : ℕ) :
    lpBlockProj hp hm coeff hcoeff_sum f n =
      coeff (n % m) * ∑ s ∈ Finset.range m, lpBlockDualCoeff p coeff s * f ((n / m) * m + s) :=
  rfl

private theorem lpBlockProj_norm_le {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜)
    (hcoeff_sum : ∑ r ∈ Finset.range m, ‖coeff r‖ ^ p = 1) :
    ‖lpBlockProj hp hm coeff hcoeff_sum‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  let pE := ENNReal.ofReal p
  have hp_pos : 0 < p := by linarith [hp]
  have hpE_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hpE_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hpE_toReal]; exact hp_pos
  have htsum : ∑' n, ‖lpBlockProj hp hm coeff hcoeff_sum f n‖ ^ p ≤ ‖f‖ ^ p := by
    have hsum := (lp.memℓp (lpBlockProj hp hm coeff hcoeff_sum f)).summable hpE_pos
    rw [hpE_toReal] at hsum
    refine hsum.tsum_le_of_sum_le fun u ↦ ?_
    let N : ℕ := u.sup id + 1
    have hu : u ⊆ Finset.range (N * m) := by
      intro n hn
      rw [Finset.mem_range]
      have hn_lt : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
      exact lt_of_lt_of_le hn_lt (Nat.le_mul_of_pos_right N (by omega))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _).trans ?_
    rw [sum_range_mul_blocks hm]
    have h1 : ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range m,
        ‖lpBlockProj hp hm coeff hcoeff_sum f (i * m + r)‖ ^ p =
        ∑ i ∈ Finset.range N,
          ‖∑ s ∈ Finset.range m, lpBlockDualCoeff p coeff s * f (i * m + s)‖ ^ p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ∑ r ∈ Finset.range m,
          ‖lpBlockProj hp hm coeff hcoeff_sum f (i * m + r)‖ ^ p =
          (∑ r ∈ Finset.range m, ‖coeff r‖ ^ p) *
            ‖∑ s ∈ Finset.range m, lpBlockDualCoeff p coeff s * f (i * m + s)‖ ^ p := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_lt : r < m := Finset.mem_range.1 hr
        have hdiv : (i * m + r) / m = i := by
          rw [Nat.mul_comm i m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hr_lt,
            add_zero]
        have hmod : (i * m + r) % m = r := by
          rw [Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [lpBlockProj_apply, hdiv, hmod, norm_mul,
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      rw [hinner, hcoeff_sum, one_mul]
    rw [h1]
    calc ∑ i ∈ Finset.range N,
          ‖∑ s ∈ Finset.range m, lpBlockDualCoeff p coeff s * f (i * m + s)‖ ^ p
        ≤ ∑ i ∈ Finset.range N, ∑ s ∈ Finset.range m, ‖f (i * m + s)‖ ^ p :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_lpBlockDualCoeff_rpow_le hp hcoeff_sum _
      _ = ∑ n ∈ Finset.range (N * m), ‖f n‖ ^ p :=
        (sum_range_mul_blocks hm fun n ↦ ‖f n‖ ^ p).symm
      _ ≤ ∑' n, ‖f n‖ ^ p :=
        ((lp.memℓp f).summable hpE_pos |> fun hs ↦ by
          rw [hpE_toReal] at hs
          exact hs.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖f‖ ^ p := by
        have h := lp.norm_rpow_eq_tsum hpE_pos f
        rw [hpE_toReal] at h
        exact h.symm
  have hnorm_rpow := lp.norm_rpow_eq_tsum hpE_pos (lpBlockProj hp hm coeff hcoeff_sum f)
  rw [hpE_toReal] at hnorm_rpow
  have hle : ‖lpBlockProj hp hm coeff hcoeff_sum f‖ ^ p ≤ ‖f‖ ^ p := hnorm_rpow.trans_le htsum
  have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle
    (inv_nonneg.2 hp_pos.le)
  rw [one_mul]
  rwa [Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne',
    Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne'] at hinv

private theorem lp_range_subset_closure_blockSpan {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {m : ℕ} (hm : 1 ≤ m) (coeff : ℕ → 𝕜)
    (P : ℓ^(ENNReal.ofReal p)(ℕ, 𝕜) →L[𝕜] ℓ^(ENNReal.ofReal p)(ℕ, 𝕜))
    (hP_apply : ∀ (f : ℓ^(ENNReal.ofReal p)(ℕ, 𝕜)) (n : ℕ),
      P f n = coeff (n % m) * ∑ s ∈ Finset.range m,
        lpBlockDualCoeff p coeff s * f ((n / m) * m + s)) :
    LinearMap.range P.toLinearMap ≤
      (Submodule.span 𝕜 (Set.range (finBlockBasis
        (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
        m coeff))).topologicalClosure := by
  let pE := ENNReal.ofReal p
  let ep := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := pE) ENNReal.ofReal_ne_top
  let γ := lpBlockDualCoeff p coeff
  rintro _ ⟨f, rfl⟩
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_nhds]
  intro U hU
  have hmul_tendsto : Filter.Tendsto (fun N : ℕ ↦ N * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦
      ⟨b, fun N hN ↦ le_trans hN (Nat.le_mul_of_pos_right N (by omega))⟩
  have htendsto0 : Filter.Tendsto (fun N : ℕ ↦ ep.toSchauderBasis.proj (N * m) (P f))
      Filter.atTop (nhds (P f)) :=
    (ep.toSchauderBasis.tendsto_proj (P f)).comp hmul_tendsto
  have htendsto : Filter.Tendsto (fun N : ℕ ↦ ep.proj (Finset.range (N * m)) (P f))
      Filter.atTop (nhds (P f)) := by
    simpa only [UnconditionalSchauderBasis.toSchauderBasis_proj] using htendsto0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htendsto hU)
  refine ⟨ep.proj (Finset.range (N * m)) (P f), hN N le_rfl, ?_⟩
  have hproj_eq : ep.proj (Finset.range (N * m)) (P f) =
      ∑ i ∈ Finset.range N,
        (∑ s ∈ Finset.range m, γ s * f (i * m + s)) • finBlockBasis ep m coeff i := by
    ext n
    rw [lp.unconditionalBasis_proj_apply, hP_apply,
      lp_finBlockBasis_sum_coord ENNReal.ofReal_ne_top hm]
    have heval : (∑ i ∈ Finset.range N,
        (∑ s ∈ Finset.range m, γ s * f (i * m + s)) • ep i) (n / m) =
        if n / m < N then ∑ s ∈ Finset.range m, γ s * f ((n / m) * m + s) else 0 := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      by_cases hlt : n / m < N
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single (n / m)]
        · simp [ep, lp.unconditionalBasis_apply, lp.single_apply]
        · intro i _ hi
          simp [ep, lp.unconditionalBasis_apply, lp.single_apply, Ne.symm hi]
        · intro hmem; exact absurd (Finset.mem_range.2 hlt) hmem
      · simp only [hlt, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i hi
        have hne : n / m ≠ i := by have := Finset.mem_range.1 hi; omega
        simp [ep, lp.unconditionalBasis_apply, lp.single_apply, hne]
    rw [heval]
    by_cases hn : n < N * m
    · have hdiv_lt : n / m < N := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).2 hn
      simp only [Finset.mem_range, hn, ↓reduceIte, hdiv_lt]
      ring
    · have hdiv_ge : ¬ n / m < N := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < m)]
        exact hn
      simp [Finset.mem_range, hn, hdiv_ge]
  rw [SetLike.mem_coe, hproj_eq]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every finitely supported unit-vector block basis of `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`) is
`1`-complemented in `ℓ^p(ℕ, 𝕜)` (`main.tex:198`, `main.tex:201-202`, `main.tex:208`). -/
theorem lp_hasUniformFinBlockComplemented {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    HasUniformFinBlockComplemented
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top) := by
  let pE := ENNReal.ofReal p
  let ep := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := pE) ENNReal.ofReal_ne_top
  rw [hasUniformFinBlockComplemented_def]
  refine ⟨1, le_rfl, fun m coeff hm hα ↦ ?_⟩
  have hcoeff_sum := lp_coeff_sum_rpow_eq_one hp hα
  let γ := lpBlockDualCoeff p coeff
  have hγ_sum : ∑ s ∈ Finset.range m, γ s * coeff s = 1 := by
    simp only [γ, lpBlockDualCoeff_mul_self hp, ← RCLike.ofReal_sum, hcoeff_sum, RCLike.ofReal_one]
  let P := lpBlockProj hp hm coeff hcoeff_sum
  have hP_apply : ∀ (f : ℓ^pE(ℕ, 𝕜)) (n : ℕ),
      P f n = coeff (n % m) * ∑ s ∈ Finset.range m, γ s * f ((n / m) * m + s) :=
    lpBlockProj_apply hp hm coeff hcoeff_sum
  have hP_block : ∀ i : ℕ, P (finBlockBasis ep m coeff i) = finBlockBasis ep m coeff i := by
    intro i
    ext n
    rw [hP_apply, lp_finBlockBasis_apply_coord ENNReal.ofReal_ne_top hm]
    have hinner : ∑ s ∈ Finset.range m, γ s *
        finBlockBasis ep m coeff i ((n / m) * m + s) = if i = n / m then 1 else 0 := by
      by_cases hi : i = n / m
      · simp only [hi, ↓reduceIte]
        have heq : ∑ s ∈ Finset.range m,
            γ s * finBlockBasis ep m coeff (n / m) ((n / m) * m + s) =
            ∑ s ∈ Finset.range m, γ s * coeff s := by
          apply Finset.sum_congr rfl
          intro s hs
          have hs_lt : s < m := Finset.mem_range.1 hs
          rw [lp_finBlockBasis_apply_coord ENNReal.ofReal_ne_top hm]
          have hdiv : ((n / m) * m + s) / m = n / m := by
            rw [Nat.mul_comm (n / m) m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hs_lt,
              add_zero]
          have hmod : ((n / m) * m + s) % m = s := by
            rw [Nat.mul_comm (n / m) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hs_lt]
          simp [hdiv, hmod]
        rw [heq, hγ_sum]
      · simp only [hi, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro s hs
        have hs_lt : s < m := Finset.mem_range.1 hs
        rw [lp_finBlockBasis_apply_coord ENNReal.ofReal_ne_top hm]
        have hdiv : ((n / m) * m + s) / m = n / m := by
          rw [Nat.mul_comm (n / m) m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hs_lt,
            add_zero]
        simp [hdiv, hi]
    rw [hinner]
    by_cases hi : i = n / m <;> simp [hi]
  have hidem : P.comp P = P := by
    ext f n
    simp only [ContinuousLinearMap.comp_apply, hP_apply]
    have hinner : ∑ s ∈ Finset.range m, γ s * (coeff (((n / m) * m + s) % m) *
        ∑ t ∈ Finset.range m, γ t * f ((((n / m) * m + s) / m) * m + t)) =
        (∑ s ∈ Finset.range m, γ s * coeff s) *
          ∑ t ∈ Finset.range m, γ t * f ((n / m) * m + t) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      have hs_lt : s < m := Finset.mem_range.1 hs
      have hdiv : ((n / m) * m + s) / m = n / m := by
        rw [Nat.mul_comm (n / m) m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hs_lt,
          add_zero]
      have hmod : ((n / m) * m + s) % m = s := by
        rw [Nat.mul_comm (n / m) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hs_lt]
      rw [hdiv, hmod]
      ring
    rw [hinner, hγ_sum, one_mul]
  rw [Submodule.isKComplemented_def]
  refine ⟨P, ?_, hidem, lpBlockProj_norm_le hp hm coeff hcoeff_sum⟩
  apply le_antisymm
  · exact lp_range_subset_closure_blockSpan hm coeff P hP_apply
  · have hclosed : IsClosed (LinearMap.range P.toLinearMap : Set ℓ^pE(ℕ, 𝕜)) := by
      have heq_ker : (LinearMap.range P.toLinearMap : Set ℓ^pE(ℕ, 𝕜)) =
          (LinearMap.ker (ContinuousLinearMap.id 𝕜 ℓ^pE(ℕ, 𝕜) - P).toLinearMap :
            Set ℓ^pE(ℕ, 𝕜)) := by
        ext g
        simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          LinearMap.mem_ker, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
        constructor
        · rintro ⟨f, rfl⟩
          have h := DFunLike.congr_fun hidem f
          simp only [ContinuousLinearMap.comp_apply] at h
          exact h.symm
        · intro hg
          exact ⟨g, hg.symm⟩
      rw [heq_ker]
      exact ContinuousLinearMap.isClosed_ker _
    have hle : Submodule.span 𝕜 (Set.range (finBlockBasis ep m coeff)) ≤
        LinearMap.range P.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨finBlockBasis ep m coeff i, hP_block i⟩
    exact Submodule.topologicalClosure_minimal _ hle hclosed

end LpBlocks

section ClassicalDualIdentification

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The dual basic sequence of the canonical unit vector basis of `C₀(ℕ, 𝕜)` is `1`-equivalent
(hence equivalent) to the canonical unit vector basis of `ℓ^1(ℕ, 𝕜)` (`main.tex:198-203`,
`main.tex:208`). -/
theorem zeroAtInfty_dualBasis_isEquivalent_lp_one :
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).dualBasis.IsEquivalent
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top) := by
  let e0 := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  let e1 := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top
  refine GeneralSchauderBasis.IsKEquivalent.isEquivalent (K := 1) ?_
  rw [UnconditionalSchauderBasis.isKEquivalent_iff_isKEquivalentToSeq,
    UnconditionalSchauderBasis.isKEquivalentToSeq_def]
  refine ⟨le_rfl, fun A a ↦ ?_⟩
  let Φ := (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm
  have hnorm : ‖∑ i ∈ A, a i • e0.dualBasis i‖ = ‖∑ i ∈ A, a i • e1 i‖ := by
    rw [← Submodule.norm_coe, ← Φ.norm_map]
    congr 1; dsimp only [Φ]
    simp only [Submodule.coe_sum, Submodule.coe_smul,
      UnconditionalSchauderBasis.coe_dualBasis_apply, map_sum, map_smul, e0, e1,
      ZeroAtInftyContinuousMap.unconditionalBasis_coord,
      ZeroAtInftyContinuousMap.dualEquiv_symm_evalCLM, lp.unconditionalBasis_apply]
  exact ⟨by rw [one_div, inv_one, one_mul, hnorm], by rw [one_mul, hnorm]⟩

/-- The dual basic sequence of the canonical unit vector basis of `ℓ^1(ℕ, 𝕜)` is `1`-equivalent
(hence equivalent) to the canonical unit vector basis of `C₀(ℕ, 𝕜)` (`main.tex:198-203`,
`main.tex:208`). -/
theorem lp_one_dualBasis_isEquivalent_zeroAtInfty :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).dualBasis.IsEquivalent
      (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) := by
  let e1 := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top
  let e0 := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  refine GeneralSchauderBasis.IsKEquivalent.isEquivalent (K := 1) ?_
  rw [UnconditionalSchauderBasis.isKEquivalent_iff_isKEquivalentToSeq,
    UnconditionalSchauderBasis.isKEquivalentToSeq_def]
  refine ⟨le_rfl, fun A a ↦ ?_⟩
  let Φ := (lp.dualEquiv 𝕜 ℕ ⊤ 1 ENNReal.one_ne_top).symm
  have hΦ_coord : ∀ i : ℕ, Φ (e1.coord i) = ZeroAtInftyContinuousMap.toLpInfty 𝕜 (e0 i) :=
    fun i ↦ by
      ext j
      simp only [Φ, lp.dualEquiv_symm_apply, e1, e0, lp.unconditionalBasis_coord,
        lp.evalCLM_apply, lp.single_apply, Pi.single_apply,
        ZeroAtInftyContinuousMap.toLpInfty_apply,
        ZeroAtInftyContinuousMap.unconditionalBasis_apply,
        ZeroAtInftyContinuousMap.single_apply, eq_comm]
  have hnorm : ‖∑ i ∈ A, a i • e1.dualBasis i‖ = ‖∑ i ∈ A, a i • e0 i‖ := by
    rw [← Submodule.norm_coe, ← Φ.norm_map, ← (ZeroAtInftyContinuousMap.toLpInfty 𝕜).norm_map]
    congr 1
    simp only [Submodule.coe_sum, Submodule.coe_smul,
      UnconditionalSchauderBasis.coe_dualBasis_apply, map_sum, map_smul, hΦ_coord]
  exact ⟨by rw [one_div, inv_one, one_mul, hnorm], by rw [one_mul, hnorm]⟩

/-- For Hölder conjugate exponents `1 < p, q < ∞` (`1 / p + 1 / q = 1`), the dual basic sequence
of the canonical unit vector basis of `ℓ^p(ℕ, 𝕜)` is `1`-equivalent (hence equivalent) to the
canonical unit vector basis of `ℓ^q(ℕ, 𝕜)` (`main.tex:198-203`, `main.tex:208`). -/
theorem lp_dualBasis_isEquivalent_lp_conj {p q : ℝ} (_hp : 1 < p) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
      (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top).dualBasis.IsEquivalent
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
        (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top) := by
  let pE := ENNReal.ofReal p
  let qE := ENNReal.ofReal q
  let ep := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := pE) ENNReal.ofReal_ne_top
  let eq := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := qE) ENNReal.ofReal_ne_top
  have hpqE : qE.HolderConjugate pE := by
    simpa [pE, qE] using ENNReal.HolderConjugate.inv_inv hpq.symm.inv_add_inv_ennreal
  let Φ := (lp.dualEquiv 𝕜 ℕ qE pE ENNReal.ofReal_ne_top).symm
  refine GeneralSchauderBasis.IsKEquivalent.isEquivalent (K := 1) ?_
  rw [UnconditionalSchauderBasis.isKEquivalent_iff_isKEquivalentToSeq,
    UnconditionalSchauderBasis.isKEquivalentToSeq_def]
  refine ⟨le_rfl, fun A a ↦ ?_⟩
  have hΦ_coord : ∀ i : ℕ, Φ (ep.coord i) = eq i := fun i ↦ by
    ext j
    simp only [Φ, lp.dualEquiv_symm_apply, ep, eq, lp.unconditionalBasis_coord,
      lp.evalCLM_apply, lp.single_apply, Pi.single_apply, lp.unconditionalBasis_apply, eq_comm]
  have hnorm : ‖∑ i ∈ A, a i • ep.dualBasis i‖ = ‖∑ i ∈ A, a i • eq i‖ := by
    rw [← Submodule.norm_coe, ← Φ.norm_map]; congr 1
    simp only [Submodule.coe_sum, Submodule.coe_smul,
      UnconditionalSchauderBasis.coe_dualBasis_apply, map_sum, map_smul, hΦ_coord]
  exact ⟨by rw [one_div, inv_one, one_mul, hnorm], by rw [one_mul, hnorm]⟩

end ClassicalDualIdentification

section MainTheoremClassicalDirection

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem isEquivalent_lp_one_of_ofReal_one
    {b : UnconditionalSchauderBasis ℕ 𝕜 X} {pE : ℝ≥0∞} (h1 : pE = 1) (hpE : pE ≠ ⊤)
    [Fact (1 ≤ pE)]
    (h : b.IsEquivalent (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hpE)) :
    b.IsEquivalent (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top) := by
  subst h1; exact h

private theorem lp_ofReal_one_isEquivalent_lp_one (inst : Fact (1 ≤ ENNReal.ofReal 1)) :
    let _ := inst
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
      (p := ENNReal.ofReal 1) ENNReal.ofReal_ne_top).IsEquivalent
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top) :=
  isEquivalent_lp_one_of_ofReal_one ENNReal.ofReal_one ENNReal.ofReal_ne_top
    (GeneralSchauderBasis.IsEquivalent.refl _)

private theorem lp_one_hasUniformFinBlockEquiv :
    HasUniformFinBlockEquiv (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top) := by
  have inst : Fact (1 ≤ ENNReal.ofReal 1) := ⟨by simp⟩
  exact (lp_hasUniformFinBlockEquiv (𝕜 := 𝕜) (p := 1) le_rfl).of_isEquivalent
    (lp_ofReal_one_isEquivalent_lp_one inst)

private theorem lp_one_hasUniformFinBlockComplemented :
    HasUniformFinBlockComplemented
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top) := by
  have inst : Fact (1 ≤ ENNReal.ofReal 1) := ⟨by simp⟩
  exact (lp_hasUniformFinBlockComplemented (𝕜 := 𝕜) (p := 1) le_rfl).of_isEquivalent
    (lp_ofReal_one_isEquivalent_lp_one inst)

private theorem dualBasis_hasUniformFinBlock {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (h : IsEquivalentToClassicalUnitBasis b) :
    HasUniformFinBlockEquiv b.dualBasis ∧ HasUniformFinBlockComplemented b.dualBasis := by
  let e0 := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  let e1 := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top
  rw [isEquivalentToClassicalUnitBasis_def] at h
  rcases h with heq0 | ⟨p, hp, hpeq⟩
  · have hdual_e1 : b.dualBasis.IsEquivalent e1 :=
      (dualBasis_isEquivalent_of_isEquivalent heq0).trans
        zeroAtInfty_dualBasis_isEquivalent_lp_one
    exact ⟨lp_one_hasUniformFinBlockEquiv.of_isEquivalent hdual_e1.symm,
      lp_one_hasUniformFinBlockComplemented.of_isEquivalent hdual_e1.symm⟩
  · have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    let ep := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    have heqp : b.IsEquivalent ep := hpeq
    rcases eq_or_lt_of_le hp with rfl | hp1
    · have heq1 : b.IsEquivalent e1 :=
        isEquivalent_lp_one_of_ofReal_one ENNReal.ofReal_one ENNReal.ofReal_ne_top heqp
      have hdual_e0 : b.dualBasis.IsEquivalent e0 :=
        (dualBasis_isEquivalent_of_isEquivalent heq1).trans
          lp_one_dualBasis_isEquivalent_zeroAtInfty
      exact ⟨zeroAtInfty_hasUniformFinBlockEquiv.of_isEquivalent hdual_e0.symm,
        zeroAtInfty_hasUniformFinBlockComplemented.of_isEquivalent hdual_e0.symm⟩
    · let q : ℝ := p / (p - 1)
      have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp1
      have hq1 : 1 ≤ q := by
        have hpinv_pos : 0 < p⁻¹ := inv_pos.mpr (by linarith)
        have hqinv_lt : q⁻¹ < 1 := by linarith [hpq.inv_add_inv_eq_one]
        exact (by simpa using (one_lt_inv₀ (inv_pos.mpr hpq.symm.pos)).2 hqinv_lt : 1 < q).le
      have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq1⟩
      let eq := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
        (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top
      have hdual_eq : b.dualBasis.IsEquivalent eq :=
        (dualBasis_isEquivalent_of_isEquivalent heqp).trans
          (lp_dualBasis_isEquivalent_lp_conj hp1 hpq)
      exact ⟨(lp_hasUniformFinBlockEquiv hq1).of_isEquivalent hdual_eq.symm,
        (lp_hasUniformFinBlockComplemented hq1).of_isEquivalent hdual_eq.symm⟩

/-- Theorem 2.3 `(1) ==> (2)` and `(1) ==> (3)` (`main.tex:195-208`): if an unconditional basis
`b` of a Banach space is equivalent to the canonical unit vector basis of `C₀(ℕ, 𝕜)` or
`ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`), then both `b` and `b.dualBasis` satisfy uniform `K`-equivalence and
uniform `K`-complementation for all finitely supported unit-vector block bases. -/
theorem thm_2_3_one_imp_two_and_three {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (h : IsEquivalentToClassicalUnitBasis b) :
    HasDualUniformFinBlockEquiv b ∧ HasDualUniformFinBlockComplemented b := by
  obtain ⟨hdual_eq, hdual_cp⟩ := dualBasis_hasUniformFinBlock h
  rw [isEquivalentToClassicalUnitBasis_def] at h
  rw [hasDualUniformFinBlockEquiv_def, hasDualUniformFinBlockComplemented_def]
  rcases h with heq0 | ⟨p, hp, hpeq⟩
  · exact ⟨⟨zeroAtInfty_hasUniformFinBlockEquiv.of_isEquivalent heq0.symm, hdual_eq⟩,
      ⟨zeroAtInfty_hasUniformFinBlockComplemented.of_isEquivalent heq0.symm, hdual_cp⟩⟩
  · have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    exact ⟨⟨(lp_hasUniformFinBlockEquiv hp).of_isEquivalent hpeq.symm, hdual_eq⟩,
      ⟨(lp_hasUniformFinBlockComplemented hp).of_isEquivalent hpeq.symm, hdual_cp⟩⟩

end MainTheoremClassicalDirection

end

end Papers.arxiv_2202_07057
