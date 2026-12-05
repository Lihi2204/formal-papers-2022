module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Cristian Conde, Hamid
   Reza Moradi, "Further numerical radius inequalities", arXiv:2204.12045,
   https://arxiv.org/abs/2204.12045. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12045.Preliminaries

/-!
# Six-Operator Product Numerical Radius Bounds (`arXiv:2204.12045`)

Formalization of Theorem 2.4, Remark 2.2, Corollary 2.5, Corollary 2.6, and Kittaneh's
norm-plus-square bound (`\eqref{16}`) from Sababheh, Conde, and
Moradi (`arXiv:2204.12045`).

## Main declarations

- `Papers.arxiv_2204_12045.numericalRadius_sq_mul_mul_add_le`,
  `Papers.arxiv_2204_12045.numericalRadius_sq_mul_mul_add_le_half_min`: Theorem 2.4,
  the `t ∈ [0, 1]` six-operator bound for `w(A B C + D E F)^2` and its `t ∈ {0, 1}` minimum
  specialization.
- `Papers.arxiv_2204_12045.numericalRadius_sq_mul_add_le_of_one`,
  `Papers.arxiv_2204_12045.numericalRadius_sq_mul_mul_le_half_min`: Remark 2.2 specializations
  `B = E = 1` and `D = E = F = 0`.
- `Papers.arxiv_2204_12045.numericalRadius_mul_le_half_min`,
  `Papers.arxiv_2204_12045.numericalRadius_mul_sq_le_half_opNorm_add`,
  `numericalRadius_mul_le_half_opNorm_modulus_sq_add`: Corollary 2.5 and its two extracted
  product inequalities.
- `Papers.arxiv_2204_12045.numericalRadius_le_half_min_rpow_modulus_add`,
  `Papers.arxiv_2204_12045.numericalRadius_sq_le_half_opNorm_modulus_sq_add`,
  `Papers.arxiv_2204_12045.numericalRadius_le_half_opNorm_modulus_add`: Corollary 2.6
  (`\label{wAB}`, repaired) and Kittaneh's single-operator modulus bounds.
- `Papers.arxiv_2204_12045.numericalRadius_le_half_opNorm_add_sqrt_sq`: Kittaneh's bound
  `w(A) ≤ (1 / 2) * (‖A‖ + √‖A ^ 2‖)` (`\eqref{16}`).

## Source correspondence

- `main.tex` (`arXiv:2204.12045`, Sections 1–2):
  - `\eqref{16}`: `numericalRadius_le_half_opNorm_add_sqrt_sq`.
  - `\label{1}`: `numericalRadius_sq_mul_mul_add_le`,
    `numericalRadius_sq_mul_mul_add_le_half_min`.
  - Remark 2.2: `numericalRadius_sq_mul_add_le_of_one`,
    `numericalRadius_sq_mul_mul_le_half_min`.
  - `\label{2}`: `numericalRadius_mul_le_half_min`,
    `numericalRadius_mul_sq_le_half_opNorm_add`,
    `numericalRadius_mul_le_half_opNorm_modulus_sq_add`.
  - `\label{wAB}`: `numericalRadius_le_half_min_rpow_modulus_add`,
    `numericalRadius_sq_le_half_opNorm_modulus_sq_add`,
    `numericalRadius_le_half_opNorm_modulus_add`.

## Formalization Notes

In Corollary 2.6 (`\label{wAB}`, line 444 of `main.tex`), the
statement appends `= \beta_1` after `w(T) ≤ (1 / 2) min {α_1, β_1}`, which fails whenever `β_1 > 0`
(for example `T = 1` on `ℂ^2` with `t = 1 / 2` gives `1 = 2`). Here we formalize the valid bound
`w(T) ≤ (1 / 2) min {α_1, β_1}`.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

namespace Papers.arxiv_2204_12045

open ContinuousLinearMap
open PaperLib.ContinuousLinearMap

section BlockRpow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma modulus_blockOp_diag (B E₀ : E →L[ℂ] E) :
    (blockOp (0 : E →L[ℂ] E) 0 0 0 + blockOp B 0 0 E₀).modulus =
      blockOp B.modulus 0 0 E₀.modulus := by
  have hzero : blockOp (0 : E →L[ℂ] E) 0 0 0 + blockOp B 0 0 E₀ = blockOp B 0 0 E₀ := by
    rw [blockOp_zero, zero_add]
  rw [hzero, eq_comm, eq_modulus_iff]
  refine ⟨?_, ?_⟩
  · rw [isPositive_def]
    refine ⟨(isSelfAdjoint_blockOp_iff.mpr ⟨B.isSelfAdjoint_modulus, E₀.isSelfAdjoint_modulus,
        by simp⟩).isSymmetric, fun z ↦ ?_⟩
    rw [reApplyInnerSelf_apply, ← inner_conj_symm _ z, inner_blockOp_apply]
    simp only [zero_apply, inner_zero_right, add_zero, map_add,
      RCLike.re_to_complex, Complex.conj_re]
    have hB : 0 ≤ RCLike.re ⟪z.fst, B.modulus z.fst⟫_ℂ := by
      rw [← B.isSelfAdjoint_modulus.isSymmetric.apply_clm]
      simpa [reApplyInnerSelf_apply] using B.isPositive_modulus.2 z.fst
    have hE : 0 ≤ RCLike.re ⟪z.snd, E₀.modulus z.snd⟫_ℂ := by
      rw [← E₀.isSelfAdjoint_modulus.isSymmetric.apply_clm]
      simpa [reApplyInnerSelf_apply] using E₀.isPositive_modulus.2 z.snd
    exact add_nonneg hB hE
  · rw [adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp]
    simp

private lemma blockOp_diag_nonneg {P Q : E →L[ℂ] E} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (0 : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ≤ blockOp P 0 0 Q := by
  rw [nonneg_iff_isPositive, isPositive_def]
  have hP' := nonneg_iff_isPositive.mp hP
  have hQ' := nonneg_iff_isPositive.mp hQ
  refine ⟨(isSelfAdjoint_blockOp_iff.mpr ⟨hP'.isSelfAdjoint, hQ'.isSelfAdjoint,
      by simp⟩).isSymmetric, fun z ↦ ?_⟩
  rw [reApplyInnerSelf_apply, ← inner_conj_symm _ z, inner_blockOp_apply]
  simp only [zero_apply, inner_zero_right, add_zero, map_add,
    RCLike.re_to_complex, Complex.conj_re]
  have hPz : 0 ≤ (⟪z.fst, P z.fst⟫_ℂ).re := by
    rw [← hP'.isSymmetric.apply_clm]
    simpa [reApplyInnerSelf_apply] using hP'.2 z.fst
  have hQz : 0 ≤ (⟪z.snd, Q z.snd⟫_ℂ).re := by
    rw [← hQ'.isSymmetric.apply_clm]
    simpa [reApplyInnerSelf_apply] using hQ'.2 z.snd
  exact add_nonneg hPz hQz

private lemma rpow_blockOp_diag {P Q : E →L[ℂ] E} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {s : ℝ} (hs : 0 ≤ s) :
    (blockOp P 0 0 Q) ^ s = blockOp (P ^ s) 0 0 (Q ^ s) := by
  have hPQ : (0 : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ≤ blockOp P 0 0 Q :=
    blockOp_diag_nonneg hP hQ
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [CFC.rpow_zero _ hPQ, CFC.rpow_zero _ hP, CFC.rpow_zero _ hQ, blockOp_one]
  · have hP_sa : IsSelfAdjoint P := (nonneg_iff_isPositive.mp hP).isSelfAdjoint
    have hQ_sa : IsSelfAdjoint Q := (nonneg_iff_isPositive.mp hQ).isSelfAdjoint
    have hPQ_sa : IsSelfAdjoint (blockOp P 0 0 Q) :=
      isSelfAdjoint_blockOp_iff.mpr ⟨hP_sa, hQ_sa, by simp⟩
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ s) (Set.Ici 0) :=
      continuousOn_id.rpow_const fun r hr ↦ by
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hr0
        · exact Or.inr hpos.le
        · exact Or.inl hr0.ne'
    have hspec1 : spectrum ℝ P ∪ spectrum ℝ (blockOp P 0 0 Q) ⊆ Set.Ici 0 :=
      Set.union_subset (fun _ hr ↦ spectrum_nonneg_of_nonneg hP hr)
        (fun _ hr ↦ spectrum_nonneg_of_nonneg hPQ hr)
    have hspec2 : spectrum ℝ Q ∪ spectrum ℝ (blockOp P 0 0 Q) ⊆ Set.Ici 0 :=
      Set.union_subset (fun _ hr ↦ spectrum_nonneg_of_nonneg hQ hr)
        (fun _ hr ↦ spectrum_nonneg_of_nonneg hPQ hr)
    have hV1 : WithLp.inlL 2 ℂ E E ∘L P = blockOp P 0 0 Q ∘L WithLp.inlL 2 ℂ E E := by
      ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
    have hV2 : WithLp.inrL 2 ℂ E E ∘L Q = blockOp P 0 0 Q ∘L WithLp.inrL 2 ℂ E E := by
      ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
    have hint1 := cfc_comp_eq_comp_cfc hP_sa hPQ_sa hV1 (hcont.mono hspec1)
    have hint2 := cfc_comp_eq_comp_cfc hQ_sa hPQ_sa hV2 (hcont.mono hspec2)
    rw [CFC.rpow_eq_cfc_real hPQ, CFC.rpow_eq_cfc_real hP, CFC.rpow_eq_cfc_real hQ]
    ext z
    have hz : z = WithLp.inlL 2 ℂ E E z.fst + WithLp.inrL 2 ℂ E E z.snd :=
      WithLp.ofLp_injective 2 <| Prod.ext (add_zero z.fst).symm (zero_add z.snd).symm
    have h1 := congrFun (congrArg DFunLike.coe hint1) z.fst
    have h2 := congrFun (congrArg DFunLike.coe hint2) z.snd
    simp only [comp_apply] at h1 h2
    conv_lhs => rw [hz, map_add, ← h1, ← h2]
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

end BlockRpow

section SixOperatorBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Theorem 2.4 (`\label{1}`, first display, repaired): for all `A, B, C, D, E₀, F : E →L[ℂ] E` and
`0 ≤ t ≤ 1`,
`w(A B C + D E₀ F)^2 ≤ (1 / 2) w((A |B†|^{2(1-t)} A† + D |E₀†|^{2(1-t)} D†)(C† |B|^{2t} C +`
`F† |E₀|^{2t} F)) + (1 / 2) ‖C† |B|^{2t} C + F† |E₀|^{2t} F‖ ‖A |B†|^{2(1-t)} A† +`
`D |E₀†|^{2(1-t)} D†‖`. -/
theorem numericalRadius_sq_mul_mul_add_le (A B C D E₀ F : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (A ∘L B ∘L C + D ∘L E₀ ∘L F).numericalRadius ^ 2 ≤
      (1 / 2) *
        ((A ∘L ((B†).modulus ^ (2 * (1 - t))) ∘L A† +
          D ∘L ((E₀†).modulus ^ (2 * (1 - t))) ∘L D†) ∘L
         (C† ∘L (B.modulus ^ (2 * t)) ∘L C +
          F† ∘L (E₀.modulus ^ (2 * t)) ∘L F)).numericalRadius +
      (1 / 2) *
        ‖C† ∘L (B.modulus ^ (2 * t)) ∘L C +
          F† ∘L (E₀.modulus ^ (2 * t)) ∘L F‖ *
        ‖A ∘L ((B†).modulus ^ (2 * (1 - t))) ∘L A† +
          D ∘L ((E₀†).modulus ^ (2 * (1 - t))) ∘L D†‖ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  set PR : E →L[ℂ] E :=
    C† ∘L (B.modulus ^ (2 * t)) ∘L C + F† ∘L (E₀.modulus ^ (2 * t)) ∘L F
  set PL : E →L[ℂ] E :=
    A ∘L ((B†).modulus ^ (2 * (1 - t))) ∘L A† +
      D ∘L ((E₀†).modulus ^ (2 * (1 - t))) ∘L D†
  have hPL_sa : IsSelfAdjoint PL := by
    have hB_sa : IsSelfAdjoint ((B†).modulus ^ (2 * (1 - t))) :=
      (CFC.rpow_nonneg (a := (B†).modulus) (y := 2 * (1 - t))).isSelfAdjoint
    have hE_sa : IsSelfAdjoint ((E₀†).modulus ^ (2 * (1 - t))) :=
      (CFC.rpow_nonneg (a := (E₀†).modulus) (y := 2 * (1 - t))).isSelfAdjoint
    rw [isSelfAdjoint_iff', map_add, adjoint_comp, adjoint_comp, adjoint_comp, adjoint_comp,
      adjoint_adjoint, adjoint_adjoint, hB_sa.adjoint_eq, hE_sa.adjoint_eq, comp_assoc, comp_assoc]
  have hPR_pos : PR.IsPositive := by
    have h1 : (B.modulus ^ (2 * t)).IsPositive :=
      nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := B.modulus) (y := 2 * t))
    have h2 : (E₀.modulus ^ (2 * t)).IsPositive :=
      nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := E₀.modulus) (y := 2 * t))
    simpa [PR, adjoint_adjoint] using (h1.conj_adjoint (C†)).add (h2.conj_adjoint (F†))
  have hPL_pos : PL.IsPositive := by
    have h1 : ((B†).modulus ^ (2 * (1 - t))).IsPositive :=
      nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := (B†).modulus) (y := 2 * (1 - t)))
    have h2 : ((E₀†).modulus ^ (2 * (1 - t))).IsPositive :=
      nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := (E₀†).modulus) (y := 2 * (1 - t)))
    exact (h1.conj_adjoint A).add (h2.conj_adjoint D)
  set rhs : ℝ := (1 / 2) * (PL ∘L PR).numericalRadius + (1 / 2) * ‖PR‖ * ‖PL‖
  have hrhs_nn : 0 ≤ rhs := by
    have h1 := (PL ∘L PR).numericalRadius_nonneg
    dsimp [rhs]; positivity
  have hw_le : (A ∘L B ∘L C + D ∘L E₀ ∘L F).numericalRadius ≤ √rhs := by
    rw [numericalRadius_le_iff (Real.sqrt_nonneg _)]
    intro x hx
    refine Real.le_sqrt_of_sq_le ?_
    set M : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) := blockOp B 0 0 E₀
    set u : WithLp 2 (E × E) := WithLp.toLp 2 (C x, F x)
    set v : WithLp 2 (E × E) := WithLp.toLp 2 ((A†) x, (D†) x)
    have hinner : ⟪v, M u⟫_ℂ = ⟪x, (A ∘L B ∘L C + D ∘L E₀ ∘L F) x⟫_ℂ := by
      rw [inner_blockOp_apply]
      simp only [u, v, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right,
        add_zero, add_apply, comp_apply, inner_add_right, adjoint_inner_left]
    have hM_mod : M.modulus = blockOp B.modulus 0 0 E₀.modulus := by
      simpa [M] using modulus_blockOp_diag B E₀
    have hMadj_mod : (M†).modulus = blockOp (B†).modulus 0 0 (E₀†).modulus := by
      rw [adjoint_blockOp]
      simpa using modulus_blockOp_diag (B†) (E₀†)
    have hM_rpow : M.modulus ^ (2 * t) =
        blockOp (B.modulus ^ (2 * t)) 0 0 (E₀.modulus ^ (2 * t)) := by
      rw [hM_mod]
      exact rpow_blockOp_diag B.modulus_nonneg E₀.modulus_nonneg (mul_nonneg zero_le_two ht.1)
    have hMadj_rpow : (M†).modulus ^ (2 * (1 - t)) =
        blockOp ((B†).modulus ^ (2 * (1 - t))) 0 0 ((E₀†).modulus ^ (2 * (1 - t))) := by
      rw [hMadj_mod]
      exact rpow_blockOp_diag (B†).modulus_nonneg (E₀†).modulus_nonneg
        (mul_nonneg zero_le_two h1t)
    have hu_quad : RCLike.re ⟪(M.modulus ^ (2 * t)) u, u⟫_ℂ = RCLike.re ⟪PR x, x⟫_ℂ := by
      have hB_sa : IsSelfAdjoint (B.modulus ^ (2 * t)) :=
        (CFC.rpow_nonneg (a := B.modulus) (y := 2 * t)).isSelfAdjoint
      have hE_sa : IsSelfAdjoint (E₀.modulus ^ (2 * t)) :=
        (CFC.rpow_nonneg (a := E₀.modulus) (y := 2 * t)).isSelfAdjoint
      rw [hM_rpow, ← inner_conj_symm _ u, inner_blockOp_apply]
      simp only [u, PR, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right,
        add_zero, add_apply, comp_apply, inner_add_left, adjoint_inner_left,
        map_add, RCLike.re_to_complex, Complex.conj_re, hB_sa.isSymmetric.apply_clm,
        hE_sa.isSymmetric.apply_clm]
    have hv_quad : RCLike.re ⟪((M†).modulus ^ (2 * (1 - t))) v, v⟫_ℂ =
        RCLike.re ⟪PL x, x⟫_ℂ := by
      rw [hMadj_rpow, ← inner_conj_symm _ v, inner_blockOp_apply, ← inner_conj_symm (PL x) x]
      simp only [v, PL, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right,
        add_zero, add_apply, comp_apply, inner_add_right, adjoint_inner_left,
        map_add, RCLike.re_to_complex, Complex.conj_re]
    have hkato := M.norm_inner_sq_le_re_inner_rpow_modulus_mul ht u v
    rw [← inner_conj_symm, hinner, Complex.norm_conj, hu_quad, hv_quad] at hkato
    have hPR_re : RCLike.re ⟪PR x, x⟫_ℂ = ‖⟪PR x, x⟫_ℂ‖ := by
      have him : (⟪PR x, x⟫_ℂ).im = 0 := by
        have hsym : starRingEnd ℂ ⟪PR x, x⟫_ℂ = ⟪PR x, x⟫_ℂ :=
          (inner_conj_symm _ _).trans (hPR_pos.isSymmetric.apply_clm x x).symm
        exact Complex.conj_eq_iff_im.mp hsym
      have hre : 0 ≤ (⟪PR x, x⟫_ℂ).re := by
        simpa [reApplyInnerSelf_apply] using hPR_pos.2 x
      rw [RCLike.re_to_complex, Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
        Real.sqrt_mul_self hre]
    have hPL_re : RCLike.re ⟪PL x, x⟫_ℂ = ‖⟪x, PL x⟫_ℂ‖ := by
      have him : (⟪PL x, x⟫_ℂ).im = 0 := by
        have hsym : starRingEnd ℂ ⟪PL x, x⟫_ℂ = ⟪PL x, x⟫_ℂ :=
          (inner_conj_symm _ _).trans (hPL_sa.isSymmetric.apply_clm x x).symm
        exact Complex.conj_eq_iff_im.mp hsym
      have hre : 0 ≤ (⟪PL x, x⟫_ℂ).re := by
        simpa [reApplyInnerSelf_apply] using hPL_pos.2 x
      rw [← hPL_sa.isSymmetric.apply_clm x x, RCLike.re_to_complex, Complex.norm_def,
        Complex.normSq_apply, him, mul_zero, add_zero, Real.sqrt_mul_self hre]
    have hbuz := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := ℂ) (PR x) (PL x) x
    rw [hx, one_pow, mul_one] at hbuz
    have hinner_PLR : ⟪PR x, PL x⟫_ℂ = ⟪(PL ∘L PR) x, x⟫_ℂ := by
      rw [comp_apply, hPL_sa.isSymmetric.apply_clm (PR x) x]
    have h1 : ‖⟪PR x, PL x⟫_ℂ‖ ≤ (PL ∘L PR).numericalRadius := by
      rw [hinner_PLR, ← inner_conj_symm, Complex.norm_conj]
      simpa [hx] using (PL ∘L PR).norm_inner_apply_self_le_numericalRadius x
    have h2 : ‖PR x‖ * ‖PL x‖ ≤ ‖PR‖ * ‖PL‖ :=
      mul_le_mul (by simpa [hx] using PR.le_opNorm x) (by simpa [hx] using PL.le_opNorm x)
        (norm_nonneg _) (norm_nonneg _)
    calc ‖⟪x, (A ∘L B ∘L C + D ∘L E₀ ∘L F) x⟫_ℂ‖ ^ 2
        ≤ RCLike.re ⟪PR x, x⟫_ℂ * RCLike.re ⟪PL x, x⟫_ℂ := hkato
      _ = ‖⟪PR x, x⟫_ℂ * ⟪x, PL x⟫_ℂ‖ := by rw [hPR_re, hPL_re, norm_mul]
      _ ≤ (‖PR x‖ * ‖PL x‖ + ‖⟪PR x, PL x⟫_ℂ‖) / 2 := hbuz
      _ ≤ rhs := by dsimp [rhs]; linarith
  calc (A ∘L B ∘L C + D ∘L E₀ ∘L F).numericalRadius ^ 2
      ≤ (√rhs) ^ 2 := pow_le_pow_left₀ (numericalRadius_nonneg _) hw_le 2
    _ = rhs := Real.sq_sqrt hrhs_nn

/-- Theorem 2.4 (`\label{1}`, second display, repaired): `t ∈ {0, 1}` minimum bound
`w(A B C + D E₀ F)^2 ≤ (1 / 2) min α β`. -/
theorem numericalRadius_sq_mul_mul_add_le_half_min (A B C D E₀ F : E →L[ℂ] E) :
    (A ∘L B ∘L C + D ∘L E₀ ∘L F).numericalRadius ^ 2 ≤
      (1 / 2) * min
        ((((A†).modulus ^ 2 + (D†).modulus ^ 2) ∘L
            (C† ∘L (B.modulus ^ 2) ∘L C + F† ∘L (E₀.modulus ^ 2) ∘L F)).numericalRadius +
          ‖C† ∘L (B.modulus ^ 2) ∘L C + F† ∘L (E₀.modulus ^ 2) ∘L F‖ *
            ‖(A†).modulus ^ 2 + (D†).modulus ^ 2‖)
        (((A ∘L ((B†).modulus ^ 2) ∘L A† + D ∘L ((E₀†).modulus ^ 2) ∘L D†) ∘L
            (C.modulus ^ 2 + F.modulus ^ 2)).numericalRadius +
          ‖C.modulus ^ 2 + F.modulus ^ 2‖ *
            ‖A ∘L ((B†).modulus ^ 2) ∘L A† + D ∘L ((E₀†).modulus ^ 2) ∘L D†‖) := by
  have h1 := numericalRadius_sq_mul_mul_add_le A B C D E₀ F (t := 1) (by norm_num)
  have h0 := numericalRadius_sq_mul_mul_add_le A B C D E₀ F (t := 0) (by norm_num)
  have hmod_sq : ∀ X : E →L[ℂ] E, X† ∘L X = X.modulus ^ 2 := fun X ↦ by
    rw [sq, mul_def, modulus_comp_modulus]
  have hmod_adj_sq : ∀ X : E →L[ℂ] E, X ∘L X† = (X†).modulus ^ 2 := fun X ↦ by
    rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint]
  have hrpow2 : ∀ (X : E →L[ℂ] E), 0 ≤ X → X ^ (2 : ℝ) = X ^ (2 : ℕ) :=
    fun X hX ↦ CFC.rpow_natCast X 2 hX
  have h1' : (A ∘L B ∘L C + D ∘L E₀ ∘L F).numericalRadius ^ 2 ≤
      (1 / 2) *
        ((((A†).modulus ^ 2 + (D†).modulus ^ 2) ∘L
            (C† ∘L (B.modulus ^ 2) ∘L C + F† ∘L (E₀.modulus ^ 2) ∘L F)).numericalRadius +
          ‖C† ∘L (B.modulus ^ 2) ∘L C + F† ∘L (E₀.modulus ^ 2) ∘L F‖ *
            ‖(A†).modulus ^ 2 + (D†).modulus ^ 2‖) := by
    norm_num [CFC.rpow_zero _ (B†).modulus_nonneg, CFC.rpow_zero _ (E₀†).modulus_nonneg] at h1
    rw [hrpow2 B.modulus B.modulus_nonneg, hrpow2 E₀.modulus E₀.modulus_nonneg] at h1
    simp only [one_def, id_comp, hmod_adj_sq, ← add_comp, ← comp_add] at h1
    linarith
  have h0' : (A ∘L B ∘L C + D ∘L E₀ ∘L F).numericalRadius ^ 2 ≤
      (1 / 2) *
        (((A ∘L ((B†).modulus ^ 2) ∘L A† + D ∘L ((E₀†).modulus ^ 2) ∘L D†) ∘L
            (C.modulus ^ 2 + F.modulus ^ 2)).numericalRadius +
          ‖C.modulus ^ 2 + F.modulus ^ 2‖ *
            ‖A ∘L ((B†).modulus ^ 2) ∘L A† + D ∘L ((E₀†).modulus ^ 2) ∘L D†‖) := by
    norm_num [CFC.rpow_zero _ B.modulus_nonneg, CFC.rpow_zero _ E₀.modulus_nonneg] at h0
    rw [hrpow2 (B†).modulus (B†).modulus_nonneg, hrpow2 (E₀†).modulus (E₀†).modulus_nonneg] at h0
    simp only [one_def, id_comp, hmod_sq, ← add_comp, ← comp_add] at h0
    linarith
  have hmin := le_min h1' h0'
  rwa [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmin

/-- Remark 2.2 (I, repaired): specialization `B = E₀ = 1` of Theorem 2.4. -/
theorem numericalRadius_sq_mul_add_le_of_one (A C D F : E →L[ℂ] E) :
    (A ∘L C + D ∘L F).numericalRadius ^ 2 ≤
      (1 / 2) *
        ((((A†).modulus ^ 2 + (D†).modulus ^ 2) ∘L
            (C.modulus ^ 2 + F.modulus ^ 2)).numericalRadius +
          ‖C.modulus ^ 2 + F.modulus ^ 2‖ * ‖(A†).modulus ^ 2 + (D†).modulus ^ 2‖) := by
  have h := numericalRadius_sq_mul_mul_add_le A 1 C D 1 F (t := 1) (by norm_num)
  have hmod_sq : ∀ X : E →L[ℂ] E, X† ∘L X = X.modulus ^ 2 := fun X ↦ by
    rw [sq, mul_def, modulus_comp_modulus]
  have hmod_adj_sq : ∀ X : E →L[ℂ] E, X ∘L X† = (X†).modulus ^ 2 := fun X ↦ by
    rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint]
  have h0 : (2 : ℝ) * (1 - (1 : ℝ)) = 0 := by norm_num
  have h2 : (2 : ℝ) * (1 : ℝ) = 2 := by norm_num
  have hrpow2 : (1 : E →L[ℂ] E) ^ (2 : ℝ) = 1 := by
    have h' : (1 : E →L[ℂ] E) ^ (2 : ℝ) = (1 : E →L[ℂ] E) ^ (2 : ℕ) :=
      CFC.rpow_natCast _ 2 zero_le_one
    rw [h', one_pow]
  rw [h0, h2, adjoint_one, modulus_one, CFC.rpow_zero _ zero_le_one, hrpow2] at h
  simp only [one_def, id_comp, hmod_sq, hmod_adj_sq] at h
  linarith

/-- Remark 2.2 (II, repaired): specialization `D = E₀ = F = 0` of Theorem 2.4. -/
theorem numericalRadius_sq_mul_mul_le_half_min (A B C : E →L[ℂ] E) :
    (A ∘L B ∘L C).numericalRadius ^ 2 ≤
      (1 / 2) * min
        ((((A†).modulus ^ 2) ∘L (C† ∘L (B.modulus ^ 2) ∘L C)).numericalRadius +
          ‖A‖ ^ 2 * ‖C† ∘L (B.modulus ^ 2) ∘L C‖)
        (((A ∘L ((B†).modulus ^ 2) ∘L A†) ∘L (C.modulus ^ 2)).numericalRadius +
          ‖C‖ ^ 2 * ‖A ∘L ((B†).modulus ^ 2) ∘L A†‖) := by
  have h := numericalRadius_sq_mul_mul_add_le_half_min A B C 0 0 0
  have hA_norm : ‖(A†).modulus ^ 2‖ = ‖A‖ ^ 2 := by
    rw [sq, (A†).isSelfAdjoint_modulus.norm_mul_self, norm_modulus,
      LinearIsometryEquiv.norm_map, sq]
  have hC_norm : ‖C.modulus ^ 2‖ = ‖C‖ ^ 2 := by
    rw [sq, C.isSelfAdjoint_modulus.norm_mul_self, norm_modulus, sq]
  simpa [hA_norm, hC_norm, mul_comm (‖A‖ ^ 2), mul_comm (‖C‖ ^ 2)] using h

private lemma norm_realPart_exp_mul_sq_le_quarter_min (A B : E →L[ℂ] E) (θ : ℝ) :
    ‖(ℜ (Complex.exp (θ * Complex.I) • (A ∘L B)) : E →L[ℂ] E)‖ ^ 2 ≤
      (1 / 4) * min
        (2 * ‖B† ∘L (A.modulus ^ 2) ∘L B + A ∘L ((B†).modulus ^ 2) ∘L A†‖)
        (‖(A†).modulus ^ 2 + B.modulus ^ 2‖ ^ 2) := by
  set e₁ : ℂ := Complex.exp (θ * Complex.I)
  set e₂ : ℂ := Complex.exp (-(θ * Complex.I))
  have hconj : star e₁ = e₂ := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    dsimp [e₂]; ring_nf
  have hconj' : star e₂ = e₁ := by rw [← hconj, star_star]
  have hre2 : (2 : ℂ) • (ℜ (e₁ • (A ∘L B)) : E →L[ℂ] E) =
      (e₁ • (1 : E →L[ℂ] E)) ∘L A ∘L B + (e₂ • (1 : E →L[ℂ] E)) ∘L (B†) ∘L (A†) := by
    ext x
    simp [realPart_apply_coe, star_eq_adjoint, adjoint_comp, hconj]
    module
  have hmod_unit : ∀ c : ℂ, ‖c‖ = 1 → (c • (1 : E →L[ℂ] E)).modulus = 1 := by
    intro c hc
    rw [eq_comm, eq_modulus_iff]
    refine ⟨isPositive_one, ?_⟩
    have hcc : star c * c = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow,
        Complex.ofReal_one]
    rw [← star_eq_adjoint, star_smul, star_eq_adjoint, adjoint_one, smul_comp, comp_smul,
      smul_smul, hcc, one_smul, one_def, comp_id]
  have he₁_norm : ‖e₁‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have he₂_norm : ‖e₂‖ = 1 := by
    have h : -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [e₂]; rw [h]; exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hmod_e₁ : (e₁ • (1 : E →L[ℂ] E)).modulus = 1 := hmod_unit e₁ he₁_norm
  have hmod_e₂ : (e₂ • (1 : E →L[ℂ] E)).modulus = 1 := hmod_unit e₂ he₂_norm
  have hmod_e₁_adj : ((e₁ • (1 : E →L[ℂ] E))†).modulus = 1 := by
    rw [← star_eq_adjoint, star_smul, star_eq_adjoint, adjoint_one, hconj]; exact hmod_e₂
  have hmod_e₂_adj : ((e₂ • (1 : E →L[ℂ] E))†).modulus = 1 := by
    rw [← star_eq_adjoint, star_smul, star_eq_adjoint, adjoint_one, hconj']; exact hmod_e₁
  have hsa2 : IsSelfAdjoint ((2 : ℂ) • (ℜ (e₁ • (A ∘L B)) : E →L[ℂ] E)) := by
    rw [isSelfAdjoint_iff', map_smulₛₗ, Complex.conj_ofNat,
      (ℜ (e₁ • (A ∘L B))).2.adjoint_eq]
  have hnorm_2re : ‖(2 : ℂ) • (ℜ (e₁ • (A ∘L B)) : E →L[ℂ] E)‖ =
      ((2 : ℂ) • (ℜ (e₁ • (A ∘L B)) : E →L[ℂ] E)).numericalRadius :=
    hsa2.numericalRadius_eq_opNorm.symm
  have hmain := numericalRadius_sq_mul_mul_add_le_half_min
    (e₁ • (1 : E →L[ℂ] E)) A B (e₂ • (1 : E →L[ℂ] E)) (B†) (A†)
  rw [← hre2, ← hnorm_2re, norm_smul, Complex.norm_ofNat, mul_pow] at hmain
  set S₁ : E →L[ℂ] E := B† ∘L (A.modulus ^ 2) ∘L B + A ∘L ((B†).modulus ^ 2) ∘L A†
  set S₂ : E →L[ℂ] E := (A†).modulus ^ 2 + B.modulus ^ 2
  have halpha : ((((e₁ • (1 : E →L[ℂ] E))†).modulus ^ 2 + ((e₂ • (1 : E →L[ℂ] E))†).modulus ^ 2) ∘L
      (B† ∘L (A.modulus ^ 2) ∘L B + (A†)† ∘L ((B†).modulus ^ 2) ∘L (A†))).numericalRadius +
      ‖B† ∘L (A.modulus ^ 2) ∘L B + (A†)† ∘L ((B†).modulus ^ 2) ∘L (A†)‖ *
        ‖((e₁ • (1 : E →L[ℂ] E))†).modulus ^ 2 + ((e₂ • (1 : E →L[ℂ] E))†).modulus ^ 2‖ =
      2 * (S₁.numericalRadius + ‖S₁‖ * ‖(1 : E →L[ℂ] E)‖) := by
    rw [hmod_e₁_adj, hmod_e₂_adj, one_pow, ← two_smul ℝ (1 : E →L[ℂ] E),
      adjoint_adjoint, ← Complex.coe_smul, smul_comp, numericalRadius_smul, norm_smul]
    norm_num [S₁, one_def, id_comp]
    simp only [one_def, id_comp]
    ring
  have hS₁_sa : IsSelfAdjoint S₁ := by
    have hA_sa : IsSelfAdjoint (A.modulus ^ 2) := A.isSelfAdjoint_modulus.pow 2
    have hB_sa : IsSelfAdjoint ((B†).modulus ^ 2) := (B†).isSelfAdjoint_modulus.pow 2
    rw [isSelfAdjoint_iff', map_add, adjoint_comp, adjoint_comp, adjoint_comp, adjoint_comp,
      adjoint_adjoint, adjoint_adjoint, hA_sa.adjoint_eq, hB_sa.adjoint_eq, comp_assoc, comp_assoc]
  have hS₁_term : 2 * (S₁.numericalRadius + ‖S₁‖ * ‖(1 : E →L[ℂ] E)‖) ≤ 4 * ‖S₁‖ := by
    rw [hS₁_sa.numericalRadius_eq_opNorm]
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg S₁]
  have hbeta : ((((e₁ • (1 : E →L[ℂ] E)) ∘L ((A†).modulus ^ 2) ∘L (e₁ • (1 : E →L[ℂ] E))† +
      (e₂ • (1 : E →L[ℂ] E)) ∘L (((B†)†).modulus ^ 2) ∘L (e₂ • (1 : E →L[ℂ] E))†) ∘L
        (B.modulus ^ 2 + (A†).modulus ^ 2)).numericalRadius +
      ‖B.modulus ^ 2 + (A†).modulus ^ 2‖ *
        ‖(e₁ • (1 : E →L[ℂ] E)) ∘L ((A†).modulus ^ 2) ∘L (e₁ • (1 : E →L[ℂ] E))† +
          (e₂ • (1 : E →L[ℂ] E)) ∘L (((B†)†).modulus ^ 2) ∘L (e₂ • (1 : E →L[ℂ] E))†‖) =
      (S₂ ^ 2).numericalRadius + ‖S₂‖ ^ 2 := by
    have he12 : e₁ * e₂ = 1 := by
      dsimp [e₁, e₂]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hconj1' : ∀ X : E →L[ℂ] E,
        (e₁ • (1 : E →L[ℂ] E)) ∘L X ∘L (e₁ • (1 : E →L[ℂ] E))† = X := fun X ↦ by
      rw [← star_eq_adjoint, star_smul, star_eq_adjoint, adjoint_one, hconj, smul_comp,
        comp_smul, one_def, id_comp, comp_id, smul_smul, he12, one_smul]
    have hconj2' : ∀ X : E →L[ℂ] E,
        (e₂ • (1 : E →L[ℂ] E)) ∘L X ∘L (e₂ • (1 : E →L[ℂ] E))† = X := fun X ↦ by
      rw [← star_eq_adjoint, star_smul, star_eq_adjoint, adjoint_one, hconj', smul_comp,
        comp_smul, one_def, id_comp, comp_id, smul_smul, mul_comm e₂ e₁, he12, one_smul]
    rw [adjoint_adjoint, hconj1', hconj2', add_comm (B.modulus ^ 2), ← mul_def, ← sq]
    dsimp [S₂]; ring
  have hS₂_term : (S₂ ^ 2).numericalRadius + ‖S₂‖ ^ 2 ≤ 2 * ‖S₂‖ ^ 2 := by
    have h1 := (S₂ ^ 2).numericalRadius_le_opNorm
    have h2 : ‖S₂ ^ 2‖ ≤ ‖S₂‖ ^ 2 := by rw [sq, sq]; exact opNorm_comp_le S₂ S₂
    linarith
  rw [halpha, hbeta] at hmain
  have hmin_le : min (2 * (S₁.numericalRadius + ‖S₁‖ * ‖(1 : E →L[ℂ] E)‖))
      ((S₂ ^ 2).numericalRadius + ‖S₂‖ ^ 2) ≤ min (4 * ‖S₁‖) (2 * ‖S₂‖ ^ 2) :=
    min_le_min hS₁_term hS₂_term
  have h4 : (2 : ℝ) ^ 2 * ‖(ℜ (e₁ • (A ∘L B)) : E →L[ℂ] E)‖ ^ 2 ≤
      (1 / 2) * min (4 * ‖S₁‖) (2 * ‖S₂‖ ^ 2) := hmain.trans (by gcongr)
  dsimp [S₁, S₂] at h4
  have h_eq : (1 / 4 : ℝ) * min (2 * ‖B† ∘L (A.modulus ^ 2) ∘L B +
        A ∘L ((B†).modulus ^ 2) ∘L A†‖) (‖(A†).modulus ^ 2 + B.modulus ^ 2‖ ^ 2) =
      (1 / 8 : ℝ) * min (4 * ‖B† ∘L (A.modulus ^ 2) ∘L B +
        A ∘L ((B†).modulus ^ 2) ∘L A†‖) (2 * ‖(A†).modulus ^ 2 + B.modulus ^ 2‖ ^ 2) := by
    rcases le_total (2 * ‖B† ∘L (A.modulus ^ 2) ∘L B + A ∘L ((B†).modulus ^ 2) ∘L A†‖)
      (‖(A†).modulus ^ 2 + B.modulus ^ 2‖ ^ 2) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  rw [h_eq]
  linarith

/-- Corollary 2.5:
`w(A B) ≤ (1 / 2) min (√2 √‖B† |A|^2 B + A |B†|^2 A†‖) ‖|A†|^2 + |B|^2‖`. -/
theorem numericalRadius_mul_le_half_min (A B : E →L[ℂ] E) :
    (A ∘L B).numericalRadius ≤
      (1 / 2) * min
        (Real.sqrt 2 * √‖B† ∘L (A.modulus ^ 2) ∘L B + A ∘L ((B†).modulus ^ 2) ∘L A†‖)
        ‖(A†).modulus ^ 2 + B.modulus ^ 2‖ := by
  set α₀ : ℝ := Real.sqrt 2 * √‖B† ∘L (A.modulus ^ 2) ∘L B + A ∘L ((B†).modulus ^ 2) ∘L A†‖
  set β₀ : ℝ := ‖(A†).modulus ^ 2 + B.modulus ^ 2‖
  have hα_nn : 0 ≤ α₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hβ_nn : 0 ≤ β₀ := norm_nonneg _
  have hmin_nn : 0 ≤ (1 / 2) * min α₀ β₀ := mul_nonneg (by norm_num) (le_min hα_nn hβ_nn)
  have hα₀_sq : α₀ ^ 2 =
      2 * ‖B† ∘L (A.modulus ^ 2) ∘L B + A ∘L ((B†).modulus ^ 2) ∘L A†‖ := by
    dsimp [α₀]; rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (norm_nonneg _)]
  rw [numericalRadius_eq_sSup_norm_cartesianSlice (A ∘L B)]
  refine Real.sSup_le ?_ hmin_nn
  rintro _ ⟨θ, rfl⟩
  dsimp only
  have hslice : cartesianSlice (A ∘L B) θ =
      (ℜ (Complex.exp ((-θ : ℝ) * Complex.I) • (A ∘L B)) : E →L[ℂ] E) := by
    rw [← realPart_exp_neg_mul_I_smul (A ∘L B) θ]
    congr 2; simp only [Complex.ofReal_neg, neg_mul]
  rw [hslice]
  have hsq := norm_realPart_exp_mul_sq_le_quarter_min A B (-θ)
  rw [← hα₀_sq] at hsq
  have hmin_sq : ((1 / 2) * min α₀ β₀) ^ 2 = (1 / 4) * min (α₀ ^ 2) (β₀ ^ 2) := by
    rcases le_total α₀ β₀ with h | h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ hα_nn h 2)]; linarith
    · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hβ_nn h 2)]; linarith
  have hsq' : ‖(ℜ (Complex.exp ((-θ : ℝ) * Complex.I) • (A ∘L B)) : E →L[ℂ] E)‖ ^ 2 ≤
      ((1 / 2) * min α₀ β₀) ^ 2 := by
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) hmin_nn).mp hsq'

/-- First extracted bound of Corollary 2.5 (line 439):
`w(A B)^2 ≤ (1 / 2) ‖B† |A|^2 B + A |B†|^2 A†‖`. -/
theorem numericalRadius_mul_sq_le_half_opNorm_add (A B : E →L[ℂ] E) :
    (A ∘L B).numericalRadius ^ 2 ≤
      (1 / 2) * ‖B† ∘L (A.modulus ^ 2) ∘L B + A ∘L ((B†).modulus ^ 2) ∘L A†‖ := by
  have h := (numericalRadius_mul_le_half_min A B).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hsq : (A ∘L B).numericalRadius ^ 2 ≤
      ((1 / 2) * (Real.sqrt 2 *
        √‖B† ∘L (A.modulus ^ 2) ∘L B + A ∘L ((B†).modulus ^ 2) ∘L A†‖)) ^ 2 :=
    pow_le_pow_left₀ (numericalRadius_nonneg _) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (norm_nonneg _)] at hsq
  linarith

/-- Second extracted bound of Corollary 2.5 (line 439, Kittaneh `\eqref{10}`):
`w(A B) ≤ (1 / 2) ‖|A†|^2 + |B|^2‖`. -/
theorem numericalRadius_mul_le_half_opNorm_modulus_sq_add (A B : E →L[ℂ] E) :
    (A ∘L B).numericalRadius ≤ (1 / 2) * ‖(A†).modulus ^ 2 + B.modulus ^ 2‖ :=
  (numericalRadius_mul_le_half_min A B).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))

/-- Corollary 2.6 (`\label{wAB}`, repaired): for any `T : E →L[ℂ] E` and `0 ≤ t ≤ 1`,
`w(T) ≤ (1 / 2) min (√2 √‖|T|^2 + |T†|^2‖) ‖|T†|^{2(1-t)} + |T|^{2t}‖`. -/
theorem numericalRadius_le_half_min_rpow_modulus_add (T : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.numericalRadius ≤
      (1 / 2) * min
        (Real.sqrt 2 * √‖T.modulus ^ 2 + (T†).modulus ^ 2‖)
        ‖(T†).modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)‖ := by
  have h1 : T.numericalRadius ≤
      (1 / 2) * (Real.sqrt 2 * √‖T.modulus ^ 2 + (T†).modulus ^ 2‖) := by
    have h := T.numericalRadius_le_sqrt_half_norm_modulus_sq_add
    have hmod1 : T† ∘L T = T.modulus ^ 2 := by rw [sq, mul_def, modulus_comp_modulus]
    have hmod2 : T ∘L T† = (T†).modulus ^ 2 := by
      rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint]
    rw [hmod1, hmod2, ← smul_add, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.sqrt_mul (by positivity)] at h
    have hsq : Real.sqrt (1 / 2) = (1 / 2) * Real.sqrt 2 := by
      rw [one_div, Real.sqrt_inv, inv_eq_one_div,
        div_eq_iff (Real.sqrt_ne_zero'.mpr zero_lt_two)]
      calc (1 : ℝ) = (1 / 2) * 2 := by norm_num
        _ = (1 / 2) * (Real.sqrt 2 * Real.sqrt 2) := by rw [Real.mul_self_sqrt zero_le_two]
        _ = ((1 / 2) * Real.sqrt 2) * Real.sqrt 2 := by rw [mul_assoc]
        _ = (2⁻¹ * Real.sqrt 2) * Real.sqrt 2 := by rw [one_div]
    rw [hsq] at h
    linarith
  have h2 : T.numericalRadius ≤
      (1 / 2) * ‖(T†).modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)‖ := by
    simpa [add_comm] using T.numericalRadius_le_half_norm_rpow_modulus_add ht
  have hmin : T.numericalRadius ≤
      min ((1 / 2) * (Real.sqrt 2 * √‖T.modulus ^ 2 + (T†).modulus ^ 2‖))
        ((1 / 2) * ‖(T†).modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)‖) :=
    le_min h1 h2
  rwa [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmin

/-- First extracted bound of Corollary 2.6 (line 451, Kittaneh):
`w(T)^2 ≤ (1 / 2) ‖|T|^2 + |T†|^2‖`. -/
theorem numericalRadius_sq_le_half_opNorm_modulus_sq_add (T : E →L[ℂ] E) :
    T.numericalRadius ^ 2 ≤ (1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ := by
  have h := (numericalRadius_le_half_min_rpow_modulus_add T (t := 1 / 2) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hsq : T.numericalRadius ^ 2 ≤
      ((1 / 2) * (Real.sqrt 2 * √‖T.modulus ^ 2 + (T†).modulus ^ 2‖)) ^ 2 :=
    pow_le_pow_left₀ (numericalRadius_nonneg _) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (norm_nonneg _)] at hsq
  linarith

/-- Second extracted bound of Corollary 2.6 (line 451, Kittaneh):
`w(T) ≤ (1 / 2) ‖|T| + |T†|‖`. -/
theorem numericalRadius_le_half_opNorm_modulus_add (T : E →L[ℂ] E) :
    T.numericalRadius ≤ (1 / 2) * ‖T.modulus + (T†).modulus‖ :=
  T.numericalRadius_le_half_norm_modulus_add

private lemma norm_rpow_half_mul_rpow_half_le {P Q : E →L[ℂ] E}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    ‖(P ^ (1 / 2 : ℝ)) ∘L (Q ^ (1 / 2 : ℝ))‖ ≤ √‖P ∘L Q‖ := by
  set P12 : E →L[ℂ] E := P ^ (1 / 2 : ℝ)
  set Q12 : E →L[ℂ] E := Q ^ (1 / 2 : ℝ)
  have hP12_sa : IsSelfAdjoint P12 := (CFC.rpow_nonneg (a := P) (y := 1 / 2)).isSelfAdjoint
  have hQ12_sa : IsSelfAdjoint Q12 := (CFC.rpow_nonneg (a := Q) (y := 1 / 2)).isSelfAdjoint
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hP12_sq : P12 ∘L P12 = P := by
    dsimp [P12]
    rw [← rpow_add_of_nonneg hP (by norm_num) (by norm_num), hhalf, CFC.rpow_one P hP]
  have hQ12_sq : Q12 ∘L Q12 = Q := by
    dsimp [Q12]
    rw [← rpow_add_of_nonneg hQ (by norm_num) (by norm_num), hhalf, CFC.rpow_one Q hQ]
  set S : E →L[ℂ] E := Q12 ∘L P ∘L Q12
  have hS_sa : IsSelfAdjoint S := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, hQ12_sa.adjoint_eq,
      hP.isSelfAdjoint.adjoint_eq, comp_assoc]
  have hS_le : ‖S‖ ≤ ‖P ∘L Q‖ := by
    rw [← cfc_id' ℝ S hS_sa]
    refine norm_cfc_le (norm_nonneg _) fun r hr ↦ ?_
    rw [Real.norm_eq_abs]
    by_contra hgt
    push Not at hgt
    have hr_abs : 0 < |r| := (norm_nonneg (P ∘L Q)).trans_lt hgt
    have hr_ne : (r : ℂ) ≠ 0 := by
      intro h0
      have hr0 : r = 0 := Complex.ofReal_eq_zero.mp h0
      rw [hr0, abs_zero] at hr_abs
      exact lt_irrefl 0 hr_abs
    have hlt1 : ‖((r : ℂ)⁻¹) • (P ∘L Q)‖ < 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_inv_mul,
        div_lt_one hr_abs]
      exact hgt
    have hu1 : IsUnit ((1 : E →L[ℂ] E) - ((r : ℂ)⁻¹) • (P ∘L Q)) :=
      isUnit_one_sub_of_norm_lt_one hlt1
    have hid1 : (1 : E →L[ℂ] E) ∘L (1 : E →L[ℂ] E) = 1 := by rw [one_def, comp_id]
    have hsc1 : opSchurComplement11 (1 : E →L[ℂ] E) (((r : ℂ)⁻¹) • Q12) (P ∘L Q12) 1 =
        (1 : E →L[ℂ] E) - ((r : ℂ)⁻¹) • (P ∘L Q) := by
      rw [opSchurComplement11_def]
      ext y
      have hQ12y : Q12 (Q12 y) = Q y := by
        rw [← comp_apply (g := Q12) (f := Q12), hQ12_sq]
      simp [hQ12y]
    have hsc2 : opSchurComplement22 (1 : E →L[ℂ] E) (((r : ℂ)⁻¹) • Q12) (P ∘L Q12) 1 =
        (1 : E →L[ℂ] E) - ((r : ℂ)⁻¹) • S := by
      rw [opSchurComplement22_def]
      ext y
      simp [S, smul_comp]
    have hblk : IsUnit (blockOp (1 : E →L[ℂ] E) (((r : ℂ)⁻¹) • Q12) (P ∘L Q12) 1) :=
      (isUnit_blockOp_iff_of_inverse11 (((r : ℂ)⁻¹) • Q12) (P ∘L Q12) 1 hid1 hid1).mpr
        (by rwa [hsc1])
    have hu2 : IsUnit ((1 : E →L[ℂ] E) - ((r : ℂ)⁻¹) • S) := by
      rw [← hsc2]
      exact (isUnit_blockOp_iff_of_inverse22 (1 : E →L[ℂ] E) (((r : ℂ)⁻¹) • Q12) (P ∘L Q12)
        hid1 hid1).mp hblk
    have heq : (r : ℂ) • (1 : E →L[ℂ] E) - S =
        (algebraMap ℂ (E →L[ℂ] E) r) * ((1 : E →L[ℂ] E) - ((r : ℂ)⁻¹) • S) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul,
        mul_inv_cancel₀ hr_ne, one_smul]
    have huS : IsUnit ((r : ℂ) • (1 : E →L[ℂ] E) - S) := by
      rw [heq]; exact IsUnit.mul (RingHom.isUnit_map _ (Ne.isUnit hr_ne)) hu2
    apply hr
    rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
    exact huS
  have hsq : ‖P12 ∘L Q12‖ ^ 2 ≤ ‖P ∘L Q‖ := by
    rw [sq, ← norm_adjoint_comp_self, adjoint_comp, hP12_sa.adjoint_eq, hQ12_sa.adjoint_eq,
      comp_assoc, ← comp_assoc P12, hP12_sq]
    exact hS_le
  exact Real.le_sqrt_of_sq_le hsq

/-- Kittaneh's norm-plus-square bound (`\eqref{16}`):
`w(A) ≤ (1 / 2) * (‖A‖ + √‖A ^ 2‖)`. -/
theorem numericalRadius_le_half_opNorm_add_sqrt_sq (A : E →L[ℂ] E) :
    A.numericalRadius ≤ (1 / 2) * (‖A‖ + √‖A ^ 2‖) := by
  have hPQ_le : ‖A.modulus ∘L (A†).modulus‖ ≤ ‖A ^ 2‖ := by
    have h1 := polarFactor_comp_rpow_modulus_comp_adjoint_polarFactor_of_pos (A†) zero_lt_one
    rw [polarFactor_adjoint, CFC.rpow_one _ (A†).modulus_nonneg,
      CFC.rpow_one _ ((A†)†).modulus_nonneg, adjoint_adjoint] at h1
    have h2 := polarFactor_comp_rpow_modulus_comp_adjoint_polarFactor_of_pos A zero_lt_one
    rw [CFC.rpow_one _ A.modulus_nonneg, CFC.rpow_one _ (A†).modulus_nonneg] at h2
    have hpf1 := polarFactor_comp_rpow_modulus A zero_le_one
    rw [CFC.rpow_one _ A.modulus_nonneg, CFC.rpow_one _ (A†).modulus_nonneg] at hpf1
    have h0 : A.polarFactor ∘L A.modulus = A := polarFactor_comp_modulus A
    have hpfA : (A.polarFactor†) ∘L A = A.modulus := by
      calc (A.polarFactor†) ∘L A
          = (A.polarFactor†) ∘L (A.polarFactor ∘L A.modulus) := by rw [h0]
        _ = (A.polarFactor†) ∘L ((A†).modulus ∘L A.polarFactor) := by rw [hpf1]
        _ = A.modulus := h1.trans (by rw [adjoint_adjoint])
    have hPQ_eq : A.modulus ∘L (A†).modulus = (A.polarFactor†) ∘L (A ^ 2) ∘L (A.polarFactor†) := by
      calc A.modulus ∘L (A†).modulus
          = ((A.polarFactor†) ∘L A) ∘L (A.polarFactor ∘L A.modulus ∘L (A.polarFactor†)) := by
            rw [hpfA, h2]
        _ = (A.polarFactor†) ∘L (A ∘L (A.polarFactor ∘L A.modulus)) ∘L (A.polarFactor†) := by
            simp only [comp_assoc]
        _ = (A.polarFactor†) ∘L (A ^ 2) ∘L (A.polarFactor†) := by
            rw [h0, ← mul_def (f := A) (g := A), ← sq A]
    have hpf_adj_norm : ‖A.polarFactor†‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact norm_polarFactor_le_one A
    rw [hPQ_eq]
    calc ‖(A.polarFactor†) ∘L (A ^ 2) ∘L (A.polarFactor†)‖
        ≤ ‖A.polarFactor†‖ * ‖(A ^ 2) ∘L (A.polarFactor†)‖ := opNorm_comp_le _ _
      _ ≤ ‖A.polarFactor†‖ * (‖A ^ 2‖ * ‖A.polarFactor†‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * (‖A ^ 2‖ * 1) := by gcongr
      _ = ‖A ^ 2‖ := by ring
  have hhalf_le : ‖(A.modulus ^ (1 / 2 : ℝ)) ∘L ((A†).modulus ^ (1 / 2 : ℝ))‖ ≤ √‖A ^ 2‖ :=
    (norm_rpow_half_mul_rpow_half_le A.modulus_nonneg (A†).modulus_nonneg).trans
      (Real.sqrt_le_sqrt hPQ_le)
  have hsum :=
    opNorm_add_le_max_add_opNorm_rpow_half_mul A.isPositive_modulus (A†).isPositive_modulus
  rw [A.isPositive_modulus.modulus_eq, (A†).isPositive_modulus.modulus_eq, norm_modulus,
    norm_modulus, LinearIsometryEquiv.norm_map, max_self] at hsum
  have hw := numericalRadius_le_half_opNorm_modulus_add A
  linarith

end SixOperatorBounds

end Papers.arxiv_2204_12045
