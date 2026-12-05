module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuad Kittaneh, Hamid Reza Moradi, Mohammad
   Sababheh, "Norm and numerical radius inequalities for operator matrices", arXiv:2206.12966,
   https://arxiv.org/abs/2206.12966. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_12966.Section2
public import PaperLib.Analysis.InnerProductSpace.KatoInequality

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Weighted Operator Norm Bounds for Block Operator Matrices

Formalization of Theorems `\ref{1}` and `\ref{thm_2}`, the generalized `f, g` form, Remarks 1--2,
normal-operator corollaries, and errata counterexamples from Section 3 of Fuad Kittaneh, Hamid
Reza Moradi, and Mohammad Sababheh, *"Norm and numerical radius inequalities for operator matrices"*
(`arXiv:2206.12966`), proved under standard Lean axioms.

## Main declarations

* `norm_blockOp_le_half_max_cfc_modulus_sq`: generalized `(f, g)` maximum-form upper bound on
  `‖blockOp T₁ T₂ T₃ T₄‖` (repaired `T₂†` / `T₃†` pairing).
* `norm_blockOp_le_half_max_rpow_modulus`, `exists_counterexample_theorem_1`: repaired
  power-weighted Theorem `\ref{1}` for `t ∈ [0, 1]` and an explicit `2 × 2` scalar counterexample
  to the un-repaired formulation.
* `norm_blockOp_adjoint_offDiag_le`, `exists_counterexample_remark_1`: repaired
  Hermitian-off-diagonal Remark 1 and an explicit `EuclideanSpace ℂ (Fin 2)` counterexample to
  the literal statement.
* `norm_blockOp_symm_offDiag`, `max_norm_add_sub_le_half_sum_rpow_modulus`,
  `max_norm_add_sub_le_half_sum_modulus`, `norm_add_le_norm_modulus_add_of_isStarNormal`,
  `exists_counterexample_norm_add_le_norm_modulus_add`: Remark 2 norm identities, `t = 1 / 2`
  specialization, normal-operator triangle bound, and Bhatia's non-normal counterexample.
* `norm_blockOp_le_half_sum_cfc_modulus`, `norm_blockOp_le_half_sum_rpow_modulus`: Theorem
  `\ref{thm_2}` four-term additive upper bounds in `(f, g)` and `t ∈ [0, 1]` forms.

## Source correspondence

Cites `main.tex` (Section 3):
* Theorem `\ref{1}` (lines 456--465): `norm_blockOp_le_half_max_rpow_modulus` (repaired),
  `exists_counterexample_theorem_1`.
* Generalized `f, g` bound (lines 552--556): `norm_blockOp_le_half_max_cfc_modulus_sq` (repaired).
* Remark 1 (lines 558--567): `norm_blockOp_adjoint_offDiag_le` (repaired),
  `exists_counterexample_remark_1`.
* Remark 2 (lines 571--586): `norm_blockOp_symm_offDiag`,
  `max_norm_add_sub_le_half_sum_rpow_modulus`, `max_norm_add_sub_le_half_sum_modulus`,
  `norm_add_le_norm_modulus_add_of_isStarNormal`,
  `exists_counterexample_norm_add_le_norm_modulus_add`.
* Theorem `\ref{thm_2}` (lines 594--611): `norm_blockOp_le_half_sum_cfc_modulus`,
  `norm_blockOp_le_half_sum_rpow_modulus`.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ComplexConjugate ComplexStarModule InnerProduct InnerProductSpace

namespace Papers.arxiv_2206_12966

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Helper Lemmas for Unit-Bilinear Norms and Functional Calculus -/

private lemma opNorm_le_of_forall_unit_norm_inner_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {M : E →L[ℂ] F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (x : E) (y : F), ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪M x, y⟫_ℂ‖ ≤ C) :
    ‖M‖ ≤ C := by
  refine opNorm_le_bound M hC fun u ↦ ?_
  by_cases hu : u = 0
  · simp [hu]
  by_cases hMu : M u = 0
  · rw [hMu, norm_zero]
    exact mul_nonneg hC (norm_nonneg u)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hMu_pos : 0 < ‖M u‖ := norm_pos_iff.mpr hMu
  let x : E := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  let y : F := ((‖M u‖⁻¹ : ℝ) : ℂ) • M u
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ hu_pos.ne']
  have hy : ‖y‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (M u))),
      inv_mul_cancel₀ hMu_pos.ne']
  have hinner : ⟪M x, y⟫_ℂ = ((‖M u‖ / ‖u‖ : ℝ) : ℂ) := by
    rw [show M x = ((‖u‖⁻¹ : ℝ) : ℂ) • M u from map_smul M _ u, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, sq,
      RCLike.ofReal_eq_complex_ofReal]
    push_cast
    have hne : (‖M u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMu_pos.ne'
    field_simp [hne]
  have hb := h x y hx hy
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    at hb
  exact (div_le_iff₀ hu_pos).mp hb

private lemma re_inner_le_opNorm_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪A x, x⟫_ℂ ≤ ‖A‖ * ‖x‖ ^ 2 := by
  refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm (A x) x).trans ?_
  calc ‖A x‖ * ‖x‖
      ≤ (‖A‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

private lemma re_inner_cfc_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : 0 ≤ A) {h : ℝ → ℝ}
    (hh : ∀ t ≥ 0, 0 ≤ h t) (x : E) :
    0 ≤ RCLike.re ⟪cfc h A x, x⟫_ℂ := by
  have hpos : 0 ≤ cfc h A :=
    cfc_nonneg fun r hr ↦ hh r (spectrum_nonneg_of_nonneg hA hr)
  exact (nonneg_iff_isPositive.mp hpos).re_inner_nonneg_left x

private lemma sq_modulus_nonneg (U : H →L[ℂ] H) : 0 ≤ U.modulus ^ 2 := by
  rw [sq, ContinuousLinearMap.mul_def, modulus_comp_modulus]
  exact nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self U)

private lemma sqrt_mul_add_sqrt_mul_le {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    √(a₁ * b₁) + √(a₂ * b₂) ≤ √((a₁ + a₂) * (b₁ + b₂)) := by
  refine (sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (mul_nonneg (add_nonneg ha₁ ha₂) (add_nonneg hb₁ hb₂)), add_pow_two,
    Real.sq_sqrt (mul_nonneg ha₁ hb₁), Real.sq_sqrt (mul_nonneg ha₂ hb₂)]
  have hcross : 2 * (√(a₁ * b₁) * √(a₂ * b₂)) ≤ a₁ * b₂ + a₂ * b₁ := by
    rw [← Real.sqrt_mul (mul_nonneg ha₁ hb₁),
      show (a₁ * b₁) * (a₂ * b₂) = (a₁ * b₂) * (a₂ * b₁) by ring,
      Real.sqrt_mul (mul_nonneg ha₁ hb₂), ← mul_assoc]
    exact (two_mul_le_add_sq (√(a₁ * b₂)) (√(a₂ * b₁))).trans_eq <| by
      rw [Real.sq_sqrt (mul_nonneg ha₁ hb₂), Real.sq_sqrt (mul_nonneg ha₂ hb₁)]
  linarith

private lemma cfc_comp_sq {A : H →L[ℂ] H} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) :
    cfc (fun x ↦ f (x ^ 2)) A = cfc f (A ^ 2) := by
  have hsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hsub : (fun x : ℝ ↦ x ^ 2) '' spectrum ℝ A ⊆ Set.Ici 0 := by
    rintro _ ⟨r, _, rfl⟩
    exact sq_nonneg r
  exact cfc_comp_pow f 2 A (hf.mono hsub) hsa

private lemma rpow_two_mul_eq_cfc_sq {A : H →L[ℂ] H} (hA : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    A ^ (2 * t) = cfc (fun x : ℝ ↦ (x ^ t) ^ 2) A := by
  rw [CFC.rpow_eq_cfc_real hA]
  refine cfc_congr fun r hr ↦ ?_
  have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg hA hr
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · by_cases ht0 : t = 0
    · simp [ht0]
    · simp [Real.zero_rpow ht0, show 2 * t ≠ 0 by positivity]
  · rw [← Real.rpow_natCast (r ^ t) 2, ← Real.rpow_mul hr_pos.le]
    push_cast
    rw [mul_comm t 2]

private lemma rpow_two_mul_eq_cfc_sq_op {A : H →L[ℂ] H} (hA : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    A ^ (2 * t) = cfc (fun x : ℝ ↦ x ^ t) (A ^ 2) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ t) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun r hr ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
      · exact Or.inr ht
      · exact Or.inl hpos.ne'
  rw [rpow_two_mul_eq_cfc_sq hA ht, ← cfc_comp_sq hA hcont]
  refine cfc_congr fun r hr ↦ ?_
  have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg hA hr
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · by_cases ht0 : t = 0
    · simp [ht0]
    · simp [Real.zero_rpow ht0]
  · rw [← Real.rpow_natCast (r ^ t) 2, ← Real.rpow_mul hr_pos.le]
    push_cast
    rw [mul_comm t 2, Real.rpow_mul hr_pos.le]
    norm_cast

private lemma nonneg_of_continuousOn_mul_eq_id {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hfg : ∀ x ≥ 0, f x * g x = x) (hf1 : 0 < f 1) :
    (∀ x ≥ 0, 0 ≤ f x) ∧ (∀ x ≥ 0, 0 ≤ g x) := by
  have hpos_Ioi : ∀ x > 0, 0 < f x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hne : f x ≠ 0 := fun h0 ↦ by
      have hmul := hfg x hx.le
      rw [h0, zero_mul] at hmul
      linarith
    have hlt : f x < 0 := lt_of_le_of_ne hle hne
    rcases le_or_gt x 1 with hx1 | hx1
    · have hsub : Set.Icc x 1 ⊆ Set.Ici 0 := fun z hz ↦ hx.le.trans hz.1
      have h0_mem : (0 : ℝ) ∈ Set.Icc (f x) (f 1) := ⟨hlt.le, hf1.le⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hx1 (hf.mono hsub) h0_mem
      have hc_pos : 0 < c := hx.trans_le hc.1
      have hmul := hfg c hc_pos.le
      rw [hfc, zero_mul] at hmul
      linarith
    · have hsub : Set.Icc 1 x ⊆ Set.Ici 0 := fun z hz ↦ zero_le_one.trans hz.1
      have h0_mem : (0 : ℝ) ∈ Set.Icc (f x) (f 1) := ⟨hlt.le, hf1.le⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx1.le (hf.mono hsub) h0_mem
      have hc_pos : 0 < c := zero_lt_one.trans_le hc.1
      have hmul := hfg c hc_pos.le
      rw [hfc, zero_mul] at hmul
      linarith
  have hf_nn : ∀ x ≥ 0, 0 ≤ f x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hpos
    · have hcont : ContinuousWithinAt f (Set.Ioi 0) 0 :=
        (hf 0 (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self
      have hnonneg : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ f y := fun y hy ↦ (hpos_Ioi y hy).le
      exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall hnonneg)
    · exact (hpos_Ioi x hpos).le
  have hg_nn : ∀ x ≥ 0, 0 ≤ g x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hpos
    · have hcont : ContinuousWithinAt g (Set.Ioi 0) 0 :=
        (hg 0 (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self
      have hnonneg : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ g y := fun y hy ↦ by
        have hy_pos : (0 : ℝ) < y := hy
        have hfx := hpos_Ioi y hy_pos
        have hmul := hfg y hy_pos.le
        by_contra! hg_neg
        have : f y * g y < 0 := mul_neg_of_pos_of_neg hfx hg_neg
        linarith
      exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall hnonneg)
    · have hfx := hpos_Ioi x hpos
      have hmul := hfg x hx
      by_contra! hg_neg
      have : f x * g x < 0 := mul_neg_of_pos_of_neg hfx hg_neg
      linarith
  exact ⟨hf_nn, hg_nn⟩

/-! ### 2. Repaired Theorem `\ref{1}`, Generalized `(f, g)` Form, and Errata Witnesses -/

private lemma norm_blockOp_le_half_max_cfc_modulus_sq_of_nonneg
    (T₁ T₂ T₃ T₄ : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hg_nn : ∀ x ≥ 0, 0 ≤ g x)
    (hfg : ∀ x ≥ 0, f x * g x = x) :
    ‖blockOp T₁ T₂ T₃ T₄‖ ≤
      (1 / 2 : ℝ) *
        max ‖cfc f (T₁.modulus ^ 2) + cfc f (T₃.modulus ^ 2)‖
            ‖cfc f (T₄.modulus ^ 2) + cfc f (T₂.modulus ^ 2)‖ +
      (1 / 2 : ℝ) *
        max ‖cfc g ((T₁†).modulus ^ 2) + cfc g ((T₂†).modulus ^ 2)‖
            ‖cfc g ((T₄†).modulus ^ 2) + cfc g ((T₃†).modulus ^ 2)‖ := by
  let F : ℝ → ℝ := fun x ↦ √(f (x ^ 2))
  let G : ℝ → ℝ := fun x ↦ √(g (x ^ 2))
  have hF : ContinuousOn F (Set.Ici 0) :=
    Real.continuous_sqrt.comp_continuousOn
      (hf.comp (continuousOn_pow 2) fun _ _ ↦ sq_nonneg _)
  have hG : ContinuousOn G (Set.Ici 0) :=
    Real.continuous_sqrt.comp_continuousOn
      (hg.comp (continuousOn_pow 2) fun _ _ ↦ sq_nonneg _)
  have hFG : ∀ x ≥ 0, F x * G x = x := by
    intro x hx
    dsimp only [F, G]
    rw [← Real.sqrt_mul (hf_nn (x ^ 2) (sq_nonneg x)), hfg (x ^ 2) (sq_nonneg x),
      Real.sqrt_sq hx]
  have hF_sq (U : H →L[ℂ] H) : cfc (fun x ↦ F x ^ 2) U.modulus = cfc f (U.modulus ^ 2) := by
    rw [← cfc_comp_sq U.modulus_nonneg hf]
    refine cfc_congr fun r _ ↦ ?_
    exact Real.sq_sqrt (hf_nn _ (sq_nonneg r))
  have hG_sq (U : H →L[ℂ] H) :
      cfc (fun x ↦ G x ^ 2) (U†).modulus = cfc g ((U†).modulus ^ 2) := by
    rw [← cfc_comp_sq (U†).modulus_nonneg hg]
    refine cfc_congr fun r _ ↦ ?_
    exact Real.sq_sqrt (hg_nn _ (sq_nonneg r))
  set M_f : ℝ := max ‖cfc f (T₁.modulus ^ 2) + cfc f (T₃.modulus ^ 2)‖
    ‖cfc f (T₄.modulus ^ 2) + cfc f (T₂.modulus ^ 2)‖
  set M_g : ℝ := max ‖cfc g ((T₁†).modulus ^ 2) + cfc g ((T₂†).modulus ^ 2)‖
    ‖cfc g ((T₄†).modulus ^ 2) + cfc g ((T₃†).modulus ^ 2)‖
  refine opNorm_le_of_forall_unit_norm_inner_le (by positivity) fun x y hx hy ↦ ?_
  have hxsq : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
  have hysq : ‖y.fst‖ ^ 2 + ‖y.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hy, one_pow]
  have htri : ‖⟪blockOp T₁ T₂ T₃ T₄ x, y⟫_ℂ‖ ≤
      (‖⟪T₁ x.fst, y.fst⟫_ℂ‖ + ‖⟪T₄ x.snd, y.snd⟫_ℂ‖) +
        (‖⟪T₂ x.snd, y.fst⟫_ℂ‖ + ‖⟪T₃ x.fst, y.snd⟫_ℂ‖) := by
    rw [norm_inner_symm, inner_blockOp_apply]
    calc ‖⟪y.fst, T₁ x.fst⟫_ℂ + ⟪y.fst, T₂ x.snd⟫_ℂ +
            ⟪y.snd, T₃ x.fst⟫_ℂ + ⟪y.snd, T₄ x.snd⟫_ℂ‖
        = ‖(⟪y.fst, T₁ x.fst⟫_ℂ + ⟪y.snd, T₄ x.snd⟫_ℂ) +
            (⟪y.fst, T₂ x.snd⟫_ℂ + ⟪y.snd, T₃ x.fst⟫_ℂ)‖ := by ring_nf
      _ ≤ ‖⟪y.fst, T₁ x.fst⟫_ℂ + ⟪y.snd, T₄ x.snd⟫_ℂ‖ +
            ‖⟪y.fst, T₂ x.snd⟫_ℂ + ⟪y.snd, T₃ x.fst⟫_ℂ‖ := norm_add_le _ _
      _ ≤ (‖⟪y.fst, T₁ x.fst⟫_ℂ‖ + ‖⟪y.snd, T₄ x.snd⟫_ℂ‖) +
            (‖⟪y.fst, T₂ x.snd⟫_ℂ‖ + ‖⟪y.snd, T₃ x.fst⟫_ℂ‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = (‖⟪T₁ x.fst, y.fst⟫_ℂ‖ + ‖⟪T₄ x.snd, y.snd⟫_ℂ‖) +
            (‖⟪T₂ x.snd, y.fst⟫_ℂ‖ + ‖⟪T₃ x.fst, y.snd⟫_ℂ‖) := by
          rw [norm_inner_symm (T₁ x.fst) y.fst, norm_inner_symm (T₄ x.snd) y.snd,
            norm_inner_symm (T₂ x.snd) y.fst, norm_inner_symm (T₃ x.fst) y.snd]
  have hk1 := T₁.norm_inner_le_sqrt_re_inner_cfc_modulus hF hG hFG x.fst y.fst
  have hk2 := T₂.norm_inner_le_sqrt_re_inner_cfc_modulus hF hG hFG x.snd y.fst
  have hk3 := T₃.norm_inner_le_sqrt_re_inner_cfc_modulus hF hG hFG x.fst y.snd
  have hk4 := T₄.norm_inner_le_sqrt_re_inner_cfc_modulus hF hG hFG x.snd y.snd
  rw [hF_sq, hG_sq] at hk1 hk2 hk3 hk4
  let a₁ := RCLike.re ⟪cfc f (T₁.modulus ^ 2) x.fst, x.fst⟫_ℂ
  let a₂ := RCLike.re ⟪cfc f (T₂.modulus ^ 2) x.snd, x.snd⟫_ℂ
  let a₃ := RCLike.re ⟪cfc f (T₃.modulus ^ 2) x.fst, x.fst⟫_ℂ
  let a₄ := RCLike.re ⟪cfc f (T₄.modulus ^ 2) x.snd, x.snd⟫_ℂ
  let b₁ := RCLike.re ⟪cfc g ((T₁†).modulus ^ 2) y.fst, y.fst⟫_ℂ
  let b₂ := RCLike.re ⟪cfc g ((T₂†).modulus ^ 2) y.fst, y.fst⟫_ℂ
  let b₃ := RCLike.re ⟪cfc g ((T₃†).modulus ^ 2) y.snd, y.snd⟫_ℂ
  let b₄ := RCLike.re ⟪cfc g ((T₄†).modulus ^ 2) y.snd, y.snd⟫_ℂ
  have ha₁ : 0 ≤ a₁ := re_inner_cfc_nonneg (sq_modulus_nonneg T₁) hf_nn x.fst
  have ha₂ : 0 ≤ a₂ := re_inner_cfc_nonneg (sq_modulus_nonneg T₂) hf_nn x.snd
  have ha₃ : 0 ≤ a₃ := re_inner_cfc_nonneg (sq_modulus_nonneg T₃) hf_nn x.fst
  have ha₄ : 0 ≤ a₄ := re_inner_cfc_nonneg (sq_modulus_nonneg T₄) hf_nn x.snd
  have hb₁ : 0 ≤ b₁ := re_inner_cfc_nonneg (sq_modulus_nonneg (T₁†)) hg_nn y.fst
  have hb₂ : 0 ≤ b₂ := re_inner_cfc_nonneg (sq_modulus_nonneg (T₂†)) hg_nn y.fst
  have hb₃ : 0 ≤ b₃ := re_inner_cfc_nonneg (sq_modulus_nonneg (T₃†)) hg_nn y.snd
  have hb₄ : 0 ≤ b₄ := re_inner_cfc_nonneg (sq_modulus_nonneg (T₄†)) hg_nn y.snd
  have hdiag : ‖⟪T₁ x.fst, y.fst⟫_ℂ‖ + ‖⟪T₄ x.snd, y.snd⟫_ℂ‖ ≤
      (1 / 2 : ℝ) * ((a₁ + a₄) + (b₁ + b₄)) := by
    have hcs := (add_le_add hk1 hk4).trans (sqrt_mul_add_sqrt_mul_le ha₁ ha₄ hb₁ hb₄)
    have ham := two_mul_le_add_sq (√(a₁ + a₄)) (√(b₁ + b₄))
    rw [Real.sq_sqrt (add_nonneg ha₁ ha₄), Real.sq_sqrt (add_nonneg hb₁ hb₄)] at ham
    have ham' : √((a₁ + a₄) * (b₁ + b₄)) ≤ (1 / 2 : ℝ) * ((a₁ + a₄) + (b₁ + b₄)) := by
      rw [Real.sqrt_mul (add_nonneg ha₁ ha₄)]
      linarith
    exact hcs.trans ham'
  have hoff : ‖⟪T₂ x.snd, y.fst⟫_ℂ‖ + ‖⟪T₃ x.fst, y.snd⟫_ℂ‖ ≤
      (1 / 2 : ℝ) * ((a₂ + a₃) + (b₂ + b₃)) := by
    have hcs := (add_le_add hk2 hk3).trans (sqrt_mul_add_sqrt_mul_le ha₂ ha₃ hb₂ hb₃)
    have ham := two_mul_le_add_sq (√(a₂ + a₃)) (√(b₂ + b₃))
    rw [Real.sq_sqrt (add_nonneg ha₂ ha₃), Real.sq_sqrt (add_nonneg hb₂ hb₃)] at ham
    have ham' : √((a₂ + a₃) * (b₂ + b₃)) ≤ (1 / 2 : ℝ) * ((a₂ + a₃) + (b₂ + b₃)) := by
      rw [Real.sqrt_mul (add_nonneg ha₂ ha₃)]
      linarith
    exact hcs.trans ham'
  have ha13 : a₁ + a₃ ≤ M_f * ‖x.fst‖ ^ 2 := by
    have hadd : a₁ + a₃ =
        RCLike.re ⟪(cfc f (T₁.modulus ^ 2) + cfc f (T₃.modulus ^ 2)) x.fst, x.fst⟫_ℂ := by
      simp only [a₁, a₃, ← map_add, ← inner_add_left, ← add_apply]
    rw [hadd]
    exact (re_inner_le_opNorm_mul_norm_sq _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have ha42 : a₄ + a₂ ≤ M_f * ‖x.snd‖ ^ 2 := by
    have hadd : a₄ + a₂ =
        RCLike.re ⟪(cfc f (T₄.modulus ^ 2) + cfc f (T₂.modulus ^ 2)) x.snd, x.snd⟫_ℂ := by
      simp only [a₄, a₂, ← map_add, ← inner_add_left, ← add_apply]
    rw [hadd]
    exact (re_inner_le_opNorm_mul_norm_sq _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hb12 : b₁ + b₂ ≤ M_g * ‖y.fst‖ ^ 2 := by
    have hadd : b₁ + b₂ =
        RCLike.re ⟪(cfc g ((T₁†).modulus ^ 2) + cfc g ((T₂†).modulus ^ 2)) y.fst, y.fst⟫_ℂ := by
      simp only [b₁, b₂, ← map_add, ← inner_add_left, ← add_apply]
    rw [hadd]
    exact (re_inner_le_opNorm_mul_norm_sq _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hb43 : b₄ + b₃ ≤ M_g * ‖y.snd‖ ^ 2 := by
    have hadd : b₄ + b₃ =
        RCLike.re ⟪(cfc g ((T₄†).modulus ^ 2) + cfc g ((T₃†).modulus ^ 2)) y.snd, y.snd⟫_ℂ := by
      simp only [b₄, b₃, ← map_add, ← inner_add_left, ← add_apply]
    rw [hadd]
    exact (re_inner_le_opNorm_mul_norm_sq _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hsum_a : a₁ + a₄ + (a₂ + a₃) ≤ M_f := by
    have hx_eq : M_f * ‖x.fst‖ ^ 2 + M_f * ‖x.snd‖ ^ 2 = M_f := by
      rw [← mul_add, hxsq, mul_one]
    linarith
  have hsum_b : b₁ + b₄ + (b₂ + b₃) ≤ M_g := by
    have hy_eq : M_g * ‖y.fst‖ ^ 2 + M_g * ‖y.snd‖ ^ 2 = M_g := by
      rw [← mul_add, hysq, mul_one]
    linarith
  linarith

/-- Generalized `(f, g)` maximum-form upper bound on `‖blockOp T₁ T₂ T₃ T₄‖` for continuous
functions `f, g : ℝ → ℝ` on `[0, ∞)` satisfying `f x * g x = x` (repaired `T₂†` / `T₃†`
pairing). -/
theorem norm_blockOp_le_half_max_cfc_modulus_sq (T₁ T₂ T₃ T₄ : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hfg : ∀ x ≥ 0, f x * g x = x) :
    ‖blockOp T₁ T₂ T₃ T₄‖ ≤
      (1 / 2 : ℝ) *
        max ‖cfc f (T₁.modulus ^ 2) + cfc f (T₃.modulus ^ 2)‖
            ‖cfc f (T₄.modulus ^ 2) + cfc f (T₂.modulus ^ 2)‖ +
      (1 / 2 : ℝ) *
        max ‖cfc g ((T₁†).modulus ^ 2) + cfc g ((T₂†).modulus ^ 2)‖
            ‖cfc g ((T₄†).modulus ^ 2) + cfc g ((T₃†).modulus ^ 2)‖ := by
  have hf1_ne : f 1 ≠ 0 := fun h0 ↦ by
    have h1 := hfg 1 zero_le_one
    rw [h0, zero_mul] at h1
    norm_num at h1
  rcases lt_or_gt_of_ne hf1_ne with hf1_neg | hf1_pos
  · have hfg_neg : ∀ x ≥ 0, (-f) x * (-g) x = x := fun x hx ↦ by
      simpa using hfg x hx
    have hnf1_pos : 0 < (-f) 1 := by change 0 < -f 1; linarith
    obtain ⟨hnf_nn, hng_nn⟩ :=
      nonneg_of_continuousOn_mul_eq_id hf.neg hg.neg hfg_neg hnf1_pos
    have hmain := norm_blockOp_le_half_max_cfc_modulus_sq_of_nonneg
      T₁ T₂ T₃ T₄ hf.neg hg.neg hnf_nn hng_nn hfg_neg
    have hneg_add (A B : H →L[ℂ] H) (u : ℝ → ℝ) :
        ‖cfc (-u) A + cfc (-u) B‖ = ‖cfc u A + cfc u B‖ := by
      rw [congrFun (cfc_neg' u) A, congrFun (cfc_neg' u) B, Pi.neg_apply, Pi.neg_apply,
        ← neg_add, norm_neg]
    simpa only [hneg_add] using hmain
  · obtain ⟨hf_nn, hg_nn⟩ :=
      nonneg_of_continuousOn_mul_eq_id hf hg hfg hf1_pos
    exact norm_blockOp_le_half_max_cfc_modulus_sq_of_nonneg
      T₁ T₂ T₃ T₄ hf hg hf_nn hg_nn hfg

/-- Repaired power-weighted maximum-form upper bound on `‖blockOp T₁ T₂ T₃ T₄‖` for
`t ∈ Set.Icc 0 1`:
`‖blockOp T₁ T₂ T₃ T₄‖ ≤ (1 / 2) * max ‖|T₁|^{2t} + |T₃|^{2t}‖ ‖|T₄|^{2t} + |T₂|^{2t}‖ +`
`(1 / 2) * max ‖|T₁*|^{2(1-t)} + |T₂*|^{2(1-t)}‖ ‖|T₄*|^{2(1-t)} + |T₃*|^{2(1-t)}‖`. -/
theorem norm_blockOp_le_half_max_rpow_modulus (T₁ T₂ T₃ T₄ : H →L[ℂ] H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖blockOp T₁ T₂ T₃ T₄‖ ≤
      (1 / 2 : ℝ) *
        max ‖T₁.modulus ^ (2 * t) + T₃.modulus ^ (2 * t)‖
            ‖T₄.modulus ^ (2 * t) + T₂.modulus ^ (2 * t)‖ +
      (1 / 2 : ℝ) *
        max ‖(T₁†).modulus ^ (2 * (1 - t)) + (T₂†).modulus ^ (2 * (1 - t))‖
            ‖(T₄†).modulus ^ (2 * (1 - t)) + (T₃†).modulus ^ (2 * (1 - t))‖ := by
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hf : ContinuousOn (fun x : ℝ ↦ x ^ t) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun r hr ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
      · exact Or.inr ht.1
      · exact Or.inl hpos.ne'
  have hg : ContinuousOn (fun x : ℝ ↦ x ^ (1 - t)) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun r hr ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
      · exact Or.inr ht1
      · exact Or.inl hpos.ne'
  have hfg : ∀ x : ℝ, 0 ≤ x → x ^ t * x ^ (1 - t) = x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · by_cases ht0 : t = 0
      · simp [ht0]
      · rw [Real.zero_rpow ht0, zero_mul]
    · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
  have h := norm_blockOp_le_half_max_cfc_modulus_sq T₁ T₂ T₃ T₄ hf hg hfg
  rw [← rpow_two_mul_eq_cfc_sq_op T₁.modulus_nonneg ht.1,
    ← rpow_two_mul_eq_cfc_sq_op T₂.modulus_nonneg ht.1,
    ← rpow_two_mul_eq_cfc_sq_op T₃.modulus_nonneg ht.1,
    ← rpow_two_mul_eq_cfc_sq_op T₄.modulus_nonneg ht.1,
    ← rpow_two_mul_eq_cfc_sq_op (T₁†).modulus_nonneg ht1,
    ← rpow_two_mul_eq_cfc_sq_op (T₂†).modulus_nonneg ht1,
    ← rpow_two_mul_eq_cfc_sq_op (T₃†).modulus_nonneg ht1,
    ← rpow_two_mul_eq_cfc_sq_op (T₄†).modulus_nonneg ht1] at h
  exact h

/-- Counterexample showing that swapping `T₂†` and `T₃†` in the second maximum fails even for
`blockOp 1 1 0 0` on `WithLp 2 (ℂ × ℂ)` at `t = 1 / 2`. -/
theorem exists_counterexample_theorem_1 :
    ∃ (T₁ T₂ T₃ T₄ : ℂ →L[ℂ] ℂ) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) *
        max ‖T₁.modulus ^ (2 * t) + T₃.modulus ^ (2 * t)‖
            ‖T₄.modulus ^ (2 * t) + T₂.modulus ^ (2 * t)‖ +
      (1 / 2 : ℝ) *
        max ‖(T₁†).modulus ^ (2 * (1 - t)) + (T₃†).modulus ^ (2 * (1 - t))‖
            ‖(T₄†).modulus ^ (2 * (1 - t)) + (T₂†).modulus ^ (2 * (1 - t))‖ <
      ‖blockOp T₁ T₂ T₃ T₄‖ := by
  refine ⟨1, 1, 0, 0, 1 / 2, by norm_num, ?_⟩
  have h1m : (1 : ℂ →L[ℂ] ℂ).modulus = 1 := isPositive_one.modulus_eq
  have h1a : (1 : ℂ →L[ℂ] ℂ)† = 1 := adjoint_one
  have h0a : (0 : ℂ →L[ℂ] ℂ)† = 0 := map_zero _
  have h0m : (0 : ℂ →L[ℂ] ℂ).modulus = 0 := modulus_zero
  have hr1 : (1 : ℂ →L[ℂ] ℂ) ^ (1 : ℝ) = 1 := CFC.rpow_one 1 zero_le_one
  have hr0 : (0 : ℂ →L[ℂ] ℂ) ^ (1 : ℝ) = 0 := CFC.rpow_one 0 le_rfl
  norm_num [h1m, h1a, h0a, h0m, hr1, hr0, one_def, ContinuousLinearMap.norm_id]
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let x : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (c, c)
  have hc_sq : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hx_norm : ‖x‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [x, hc_sq]
    norm_num
  let M₀ := blockOp (1 : ℂ →L[ℂ] ℂ) (1 : ℂ →L[ℂ] ℂ) (0 : ℂ →L[ℂ] ℂ) (0 : ℂ →L[ℂ] ℂ)
  have hMx_norm : ‖M₀ x‖ = Real.sqrt 2 := by
    have hfst : (M₀ x).fst = 2 * c := by
      simp [M₀, blockOp_apply, x, two_mul]
    have hsnd : (M₀ x).snd = 0 := by
      simp [M₀, blockOp_apply]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd, norm_zero, zero_pow two_ne_zero, add_zero,
      norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow, hc_sq, Real.sq_sqrt zero_le_two]
    norm_num
  have hge := M₀.le_opNorm x
  rw [hMx_norm, hx_norm, mul_one] at hge
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

/-! ### 3. Remark 1 (Hermitian Off-Diagonal Case) and Remark 2 (Sum/Difference and Normal Case) -/

/-- Repaired Hermitian-off-diagonal specialization of the power-weighted maximum-form norm bound
for `t ∈ Set.Icc 0 1`. -/
theorem norm_blockOp_adjoint_offDiag_le (T₁ T₂ T₃ : H →L[ℂ] H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖blockOp T₁ T₂ (T₂†) T₃‖ ≤
      (1 / 2 : ℝ) *
        max ‖T₁.modulus ^ (2 * t) + (T₂†).modulus ^ (2 * t)‖
            ‖T₃.modulus ^ (2 * t) + T₂.modulus ^ (2 * t)‖ +
      (1 / 2 : ℝ) *
        max ‖(T₁†).modulus ^ (2 * (1 - t)) + (T₂†).modulus ^ (2 * (1 - t))‖
            ‖(T₃†).modulus ^ (2 * (1 - t)) + T₂.modulus ^ (2 * (1 - t))‖ := by
  have h := norm_blockOp_le_half_max_rpow_modulus T₁ T₂ (T₂†) T₃ ht
  rwa [adjoint_adjoint] at h

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` showing that the swapped-adjoint
Hermitian-off-diagonal maximum inequality fails at `t = 1 / 2`. -/
theorem exists_counterexample_remark_1 :
    ∃ (T₁ T₂ T₃ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) *
        max ‖T₁.modulus ^ (2 * t) + (T₂†).modulus ^ (2 * t)‖
            ‖T₃.modulus ^ (2 * t) + T₂.modulus ^ (2 * t)‖ +
      (1 / 2 : ℝ) *
        max ‖(T₁†).modulus ^ (2 * (1 - t)) + T₂.modulus ^ (2 * (1 - t))‖
            ‖(T₂†).modulus ^ (2 * (1 - t)) + (T₃†).modulus ^ (2 * (1 - t))‖ <
      ‖blockOp T₁ T₂ (T₂†) T₃‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₁ e₁
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₁
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have he0_norm : ‖e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), h00]
    norm_num
  have he1_norm : ‖e₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), h11]
    norm_num
  have hP0_pos : P₀.IsPositive := InnerProductSpace.isPositive_rankOne_self e₀
  have hP1_pos : P₁.IsPositive := InnerProductSpace.isPositive_rankOne_self e₁
  have hP0_mod : P₀.modulus = P₀ := hP0_pos.modulus_eq
  have hP0_adj : P₀† = P₀ := hP0_pos.isSelfAdjoint.adjoint_eq
  have hS_adj : S† = InnerProductSpace.rankOne ℂ e₁ e₀ := InnerProductSpace.adjoint_rankOne e₀ e₁
  have hS_mod : S.modulus = P₁ := (eq_modulus_iff.mpr ⟨hP1_pos, by
    apply DFunLike.ext
    intro x
    change P₁ (P₁ x) = (S†) (S x)
    rw [hS_adj]
    dsimp only [P₁, S]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, h00, h11, mul_one]⟩).symm
  have hSa_mod : (S†).modulus = P₀ := (eq_modulus_iff.mpr ⟨hP0_pos, by
    rw [adjoint_adjoint]
    apply DFunLike.ext
    intro x
    change P₀ (P₀ x) = S ((S†) x)
    rw [hS_adj]
    dsimp only [P₀, S]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, h00, h11, mul_one]⟩).symm
  have hP0_norm : ‖P₀‖ = 1 := by
    rw [InnerProductSpace.norm_rankOne, he0_norm, mul_one]
  have hP1_norm : ‖P₁‖ = 1 := by
    rw [InnerProductSpace.norm_rankOne, he1_norm, mul_one]
  have hP0P1_norm : ‖P₀ + P₁‖ = 1 := by
    have hsum1 : P₀ + P₁ = 1 := by
      ext x i
      fin_cases i
      · simp [P₀, P₁, InnerProductSpace.rankOne_apply, e₀, e₁,
          EuclideanSpace.inner_single_left]
      · simp [P₀, P₁, InnerProductSpace.rankOne_apply, e₀, e₁,
          EuclideanSpace.inner_single_left]
    rw [hsum1, one_def, ContinuousLinearMap.norm_id]
  have hP0_twice : ‖P₀ + P₀‖ = 2 := by
    rw [← two_smul ℝ P₀, norm_smul, Real.norm_ofNat, hP0_norm, mul_one]
  refine ⟨P₀, S, 0, 1 / 2, by norm_num, ?_⟩
  have h2t : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have h21t : (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
  rw [h2t, h21t, hP0_adj, hP0_mod, hS_mod, hSa_mod, map_zero, modulus_zero,
    CFC.rpow_one P₀ (nonneg_iff_isPositive.mpr hP0_pos),
    CFC.rpow_one P₁ (nonneg_iff_isPositive.mpr hP1_pos),
    CFC.rpow_one (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) le_rfl,
    add_zero, zero_add, hP0_twice, hP1_norm, hP0P1_norm, hP0_norm]
  have hrhs : (1 / 2 : ℝ) * max (2 : ℝ) 1 + (1 / 2 : ℝ) * max (1 : ℝ) 1 = 3 / 2 := by norm_num
  rw [hrhs]
  let M := blockOp P₀ S (S†) 0
  let v : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
    WithLp.toLp 2 (e₀, e₁)
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, he0_norm, he1_norm]
    norm_num
  have hMv_sq : ‖M v‖ ^ 2 = 5 := by
    have hfst : (M v).fst = (2 : ℂ) • e₀ := by
      change P₀ e₀ + S e₁ = (2 : ℂ) • e₀
      simp only [P₀, S, InnerProductSpace.rankOne_apply, h00, h11, one_smul, two_smul]
    have hsnd : (M v).snd = e₁ := by
      change (S†) e₀ + (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₁ = e₁
      rw [hS_adj, InnerProductSpace.rankOne_apply, h00, one_smul, zero_apply, add_zero]
    rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      he0_norm, he1_norm]
    norm_num
  have hle := M.le_opNorm v
  have hM_sq : (5 : ℝ) / 2 ≤ ‖M‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg (M v)) hle 2
    rw [mul_pow, hv_sq, hMv_sq] at h1
    linarith
  have hM_gt : (3 / 2 : ℝ) < ‖M‖ := by
    refine (sq_lt_sq₀ (by norm_num) (norm_nonneg M)).mp ?_
    linarith
  exact hM_gt

section HadamardSymm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def hadamardIso' : WithLp 2 (E × E) ≃ₗᵢ[ℂ] WithLp 2 (E × E) where
  toFun x := ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)
  invFun x := ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)
  left_inv x := by
    have hc2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd) + (Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd)) =
        x.fst
      rw [← smul_add, smul_smul, hc2, show (x.fst + x.snd) + (x.fst - x.snd) = (2 : ℂ) • x.fst by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd) - (Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd)) =
        x.snd
      rw [← smul_sub, smul_smul, hc2, show (x.fst + x.snd) - (x.fst - x.snd) = (2 : ℂ) • x.snd by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  right_inv x := by
    have hc2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd) + (Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd)) =
        x.fst
      rw [← smul_add, smul_smul, hc2, show (x.fst + x.snd) + (x.fst - x.snd) = (2 : ℂ) • x.fst by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd) - (Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd)) =
        x.snd
      rw [← smul_sub, smul_smul, hc2, show (x.fst + x.snd) - (x.fst - x.snd) = (2 : ℂ) • x.snd by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  map_add' x y := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (Real.sqrt 2 : ℂ)⁻¹ • ((x.fst + y.fst) + (x.snd + y.snd)) =
        (Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd) + (Real.sqrt 2 : ℂ)⁻¹ • (y.fst + y.snd)
      rw [← smul_add, show (x.fst + y.fst) + (x.snd + y.snd) =
        (x.fst + x.snd) + (y.fst + y.snd) by abel]
    · change (Real.sqrt 2 : ℂ)⁻¹ • ((x.fst + y.fst) - (x.snd + y.snd)) =
        (Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd) + (Real.sqrt 2 : ℂ)⁻¹ • (y.fst - y.snd)
      rw [← smul_add, show (x.fst + y.fst) - (x.snd + y.snd) =
        (x.fst - x.snd) + (y.fst - y.snd) by abel]
  map_smul' c x := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (Real.sqrt 2 : ℂ)⁻¹ • (c • x.fst + c • x.snd) =
        c • ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd))
      rw [← smul_add, smul_comm]
    · change (Real.sqrt 2 : ℂ)⁻¹ • (c • x.fst - c • x.snd) =
        c • ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd))
      rw [← smul_sub, smul_comm]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(Real.sqrt 2 : ℂ)⁻¹ • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change (√2)⁻¹ ^ 2 * (‖x.fst + x.snd‖ ^ 2 + ‖x.fst - x.snd‖ ^ 2) = ‖x‖ ^ 2
    rw [parallelogram_law_with_norm ℂ x.fst x.snd, ← WithLp.prod_norm_sq_eq_of_L2, inv_pow,
      Real.sq_sqrt zero_le_two]
    ring

private lemma hadamardIso'_apply (x : WithLp 2 (E × E)) :
    hadamardIso' x = ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd) := rfl

private lemma hadamardIso'_symm_apply (x : WithLp 2 (E × E)) :
    (hadamardIso' (E := E)).symm x =
      ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd) := rfl

private lemma opNorm_blockOp_diag_eq_max (A D : E →L[ℂ] E) :
    ‖blockOp A 0 0 D‖ = max ‖A‖ ‖D‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (le_max_of_le_left (norm_nonneg A)) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hfst : (blockOp A 0 0 D x).fst = A x.fst := by simp [blockOp_apply]
    have hsnd : (blockOp A 0 0 D x).snd = D x.snd := by simp [blockOp_apply]
    rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖A x.fst‖ ^ 2 ≤ (max ‖A‖ ‖D‖) ^ 2 * ‖x.fst‖ ^ 2 := by
      have hA : ‖A x.fst‖ ≤ max ‖A‖ ‖D‖ * ‖x.fst‖ :=
        (A.le_opNorm x.fst).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans_eq (mul_pow _ _ _)
    have h2 : ‖D x.snd‖ ^ 2 ≤ (max ‖A‖ ‖D‖) ^ 2 * ‖x.snd‖ ^ 2 := by
      have hD : ‖D x.snd‖ ≤ max ‖A‖ ‖D‖ * ‖x.snd‖ :=
        (D.le_opNorm x.snd).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hD 2).trans_eq (mul_pow _ _ _)
    nlinarith [h1, h2]
  · refine max_le ?_ ?_
    · simpa using opNorm_blockEntry11_le (blockOp A 0 0 D)
    · simpa using opNorm_blockEntry22_le (blockOp A 0 0 D)

/-- Symmetric block-operator norm identity: `max ‖T₁ + T₂‖ ‖T₁ - T₂‖ = ‖blockOp T₁ T₂ T₂ T₁‖`. -/
theorem norm_blockOp_symm_offDiag (T₁ T₂ : E →L[ℂ] E) :
    max ‖T₁ + T₂‖ ‖T₁ - T₂‖ = ‖blockOp T₁ T₂ T₂ T₁‖ := by
  let U := (hadamardIso' (E := E))
  have hconj : ((U.symm : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ∘L
      blockOp (T₁ + T₂) 0 0 (T₁ - T₂) ∘L
      (U : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))) = blockOp T₁ T₂ T₂ T₁ := by
    have hc2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    ext x
    change U.symm (blockOp (T₁ + T₂) 0 0 (T₁ - T₂) (U x)) = blockOp T₁ T₂ T₂ T₁ x
    rw [hadamardIso'_symm_apply, hadamardIso'_apply]
    simp only [blockOp_apply, zero_apply, add_zero, zero_add]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          ((T₁ + T₂) ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd)) +
            (T₁ - T₂) ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd))) = T₁ x.fst + T₂ x.snd
      rw [map_smul, map_smul, ← smul_add, smul_smul, hc2,
        show (T₁ + T₂) (x.fst + x.snd) + (T₁ - T₂) (x.fst - x.snd) =
          (2 : ℂ) • (T₁ x.fst + T₂ x.snd) by
          simp only [add_apply, sub_apply, map_add, map_sub, two_smul]; abel,
        smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          ((T₁ + T₂) ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd)) -
            (T₁ - T₂) ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd))) = T₂ x.fst + T₁ x.snd
      rw [map_smul, map_smul, ← smul_sub, smul_smul, hc2,
        show (T₁ + T₂) (x.fst + x.snd) - (T₁ - T₂) (x.fst - x.snd) =
          (2 : ℂ) • (T₂ x.fst + T₁ x.snd) by
          simp only [add_apply, sub_apply, map_add, map_sub, two_smul]; abel,
        smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hnorm_eq : ‖((U.symm : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ∘L
      blockOp (T₁ + T₂) 0 0 (T₁ - T₂) ∘L
      (U : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)))‖ = ‖blockOp (T₁ + T₂) 0 0 (T₁ - T₂)‖ := by
    set M := blockOp (T₁ + T₂) 0 0 (T₁ - T₂)
    set N := (U.symm : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ∘L M ∘L
      (U : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound N (norm_nonneg M) fun x ↦ ?_
      change ‖U.symm (M (U x))‖ ≤ ‖M‖ * ‖x‖
      rw [LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map U x]
      exact M.le_opNorm (U x)
    · refine opNorm_le_bound M (norm_nonneg N) fun x ↦ ?_
      have hMx : M x = U (N (U.symm x)) := by
        change M x = U (U.symm (M (U (U.symm x))))
        simp
      rw [hMx, LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map U.symm x]
      exact N.le_opNorm (U.symm x)
  rw [← hconj, hnorm_eq, opNorm_blockOp_diag_eq_max]

end HadamardSymm

/-- Power-weighted norm bound for sums and differences: for all `t ∈ Set.Icc 0 1`,
`max ‖T₁ + T₂‖ ‖T₁ - T₂‖ ≤`
`(1 / 2) * (‖|T₁|^{2t} + |T₂|^{2t}‖ + ‖|T₁*|^{2(1-t)} + |T₂*|^{2(1-t)}‖)`. -/
theorem max_norm_add_sub_le_half_sum_rpow_modulus (T₁ T₂ : H →L[ℂ] H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    max ‖T₁ + T₂‖ ‖T₁ - T₂‖ ≤
      (1 / 2 : ℝ) *
        (‖T₁.modulus ^ (2 * t) + T₂.modulus ^ (2 * t)‖ +
          ‖(T₁†).modulus ^ (2 * (1 - t)) + (T₂†).modulus ^ (2 * (1 - t))‖) := by
  have h := norm_blockOp_le_half_max_rpow_modulus T₁ T₂ T₂ T₁ ht
  rw [← norm_blockOp_symm_offDiag T₁ T₂, max_self, max_self] at h
  linarith

/-- El-Haddad–Kittaneh modulus bound for sums and differences:
`max ‖T₁ + T₂‖ ‖T₁ - T₂‖ ≤ (1 / 2) * (‖|T₁| + |T₂|‖ + ‖|T₁*| + |T₂*|‖)`. -/
theorem max_norm_add_sub_le_half_sum_modulus (T₁ T₂ : H →L[ℂ] H) :
    max ‖T₁ + T₂‖ ‖T₁ - T₂‖ ≤
      (1 / 2 : ℝ) * (‖T₁.modulus + T₂.modulus‖ + ‖(T₁†).modulus + (T₂†).modulus‖) := by
  have h := max_norm_add_sub_le_half_sum_rpow_modulus T₁ T₂ (t := 1 / 2) (by norm_num)
  norm_num [CFC.rpow_one T₁.modulus T₁.modulus_nonneg,
    CFC.rpow_one T₂.modulus T₂.modulus_nonneg,
    CFC.rpow_one (T₁†).modulus (T₁†).modulus_nonneg,
    CFC.rpow_one (T₂†).modulus (T₂†).modulus_nonneg] at h
  exact max_le h.1 h.2

/-- Normal-operator modulus triangle inequality: when `T₁` and `T₂` are normal (`IsStarNormal`),
`‖T₁ + T₂‖ ≤ ‖T₁.modulus + T₂.modulus‖`. -/
theorem norm_add_le_norm_modulus_add_of_isStarNormal {T₁ T₂ : H →L[ℂ] H}
    (hT₁ : IsStarNormal T₁) (hT₂ : IsStarNormal T₂) :
    ‖T₁ + T₂‖ ≤ ‖T₁.modulus + T₂.modulus‖ := by
  have hadj_mod (T : H →L[ℂ] H) (hT : IsStarNormal T) : (T†).modulus = T.modulus := by
    refine (eq_modulus_iff.mpr ⟨T.isPositive_modulus, ?_⟩).symm
    rw [adjoint_adjoint, modulus_comp_modulus]
    have hcomm : star T * T = T * star T := hT.star_comm_self.eq
    simpa [star_eq_adjoint, mul_def] using hcomm
  have h := max_norm_add_sub_le_half_sum_modulus T₁ T₂
  rw [hadj_mod T₁ hT₁, hadj_mod T₂ hT₂] at h
  exact (le_max_left _ _).trans (h.trans_eq (by ring))

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` showing that `‖T₁ + T₂‖ ≤ ‖|T₁| + |T₂|‖`
fails when `T₁` and `T₂` are not normal. -/
theorem exists_counterexample_norm_add_le_norm_modulus_add :
    ∃ T₁ T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ‖T₁.modulus + T₂.modulus‖ < ‖T₁ + T₂‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let T₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₁
  let T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₁ e₁
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have he0_norm : ‖e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), h00]
    norm_num
  have he1_norm : ‖e₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), h11]
    norm_num
  have hT1_mod : T₁.modulus = P₁ := (eq_modulus_iff.mpr
    ⟨InnerProductSpace.isPositive_rankOne_self e₁, by
      apply DFunLike.ext
      intro x
      change P₁ (P₁ x) = (T₁†) (T₁ x)
      dsimp only [T₁, P₁]
      rw [InnerProductSpace.adjoint_rankOne]
      simp only [InnerProductSpace.rankOne_apply, inner_smul_right, h00, h11, mul_one]⟩).symm
  have hT2_mod : T₂.modulus = P₀ := (InnerProductSpace.isPositive_rankOne_self e₀).modulus_eq
  have hsum1 : T₁.modulus + T₂.modulus = 1 := by
    rw [hT1_mod, hT2_mod]
    ext x i
    fin_cases i
    · simp [P₀, P₁, InnerProductSpace.rankOne_apply, e₀, e₁, EuclideanSpace.inner_single_left]
    · simp [P₀, P₁, InnerProductSpace.rankOne_apply, e₀, e₁, EuclideanSpace.inner_single_left]
  refine ⟨T₁, T₂, ?_⟩
  rw [hsum1, one_def, ContinuousLinearMap.norm_id]
  let v : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  have hv_norm : ‖v‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt zero_le_two]
    simp [v, e₀, e₁]
    norm_num
  have hTv : (T₁ + T₂) v = (2 : ℂ) • e₀ := by
    have hv0 : ⟪e₀, v⟫_ℂ = 1 := by
      simp [v, e₀, e₁, inner_add_right, EuclideanSpace.inner_single_left]
    have hv1 : ⟪e₁, v⟫_ℂ = 1 := by
      simp [v, e₀, e₁, inner_add_right, EuclideanSpace.inner_single_left]
    simp [T₁, T₂, add_apply, InnerProductSpace.rankOne_apply, hv0, hv1, two_smul]
  have hle := (T₁ + T₂).le_opNorm v
  rw [hTv, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num, he0_norm, mul_one, hv_norm] at hle
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  nlinarith [Real.sq_sqrt zero_le_two]

/-! ### 4. Theorem `\ref{thm_2}`: Four-Term Additive Weighted Norm Bounds -/

/-- Four-term additive upper bound on `‖blockOp T₁ T₂ T₃ T₄‖` for continuous `f, g : ℝ → ℝ` on
`[0, ∞)` satisfying `f x * g x = x`. -/
theorem norm_blockOp_le_half_sum_cfc_modulus (T₁ T₂ T₃ T₄ : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hfg : ∀ x ≥ 0, f x * g x = x) :
    ‖blockOp T₁ T₂ T₃ T₄‖ ≤
      (1 / 2 : ℝ) *
        (‖cfc (fun x ↦ f x ^ 2) T₁.modulus + cfc (fun x ↦ f x ^ 2) T₃.modulus‖ +
          ‖cfc (fun x ↦ g x ^ 2) (T₁†).modulus + cfc (fun x ↦ g x ^ 2) (T₂†).modulus‖ +
          ‖cfc (fun x ↦ f x ^ 2) T₂.modulus + cfc (fun x ↦ f x ^ 2) T₄.modulus‖ +
          ‖cfc (fun x ↦ g x ^ 2) (T₃†).modulus + cfc (fun x ↦ g x ^ 2) (T₄†).modulus‖) := by
  refine opNorm_le_of_forall_unit_norm_inner_le (by positivity) fun x y hx hy ↦ ?_
  have hxsq : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
  have hysq : ‖y.fst‖ ^ 2 + ‖y.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hy, one_pow]
  have htri : ‖⟪blockOp T₁ T₂ T₃ T₄ x, y⟫_ℂ‖ ≤
      ‖⟪T₁ x.fst, y.fst⟫_ℂ‖ + ‖⟪T₂ x.snd, y.fst⟫_ℂ‖ +
        ‖⟪T₃ x.fst, y.snd⟫_ℂ‖ + ‖⟪T₄ x.snd, y.snd⟫_ℂ‖ := by
    rw [norm_inner_symm, inner_blockOp_apply]
    calc ‖⟪y.fst, T₁ x.fst⟫_ℂ + ⟪y.fst, T₂ x.snd⟫_ℂ +
            ⟪y.snd, T₃ x.fst⟫_ℂ + ⟪y.snd, T₄ x.snd⟫_ℂ‖
        ≤ ‖⟪y.fst, T₁ x.fst⟫_ℂ + ⟪y.fst, T₂ x.snd⟫_ℂ + ⟪y.snd, T₃ x.fst⟫_ℂ‖ +
            ‖⟪y.snd, T₄ x.snd⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖⟪y.fst, T₁ x.fst⟫_ℂ + ⟪y.fst, T₂ x.snd⟫_ℂ‖ +
            ‖⟪y.snd, T₃ x.fst⟫_ℂ‖ + ‖⟪y.snd, T₄ x.snd⟫_ℂ‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖⟪y.fst, T₁ x.fst⟫_ℂ‖ + ‖⟪y.fst, T₂ x.snd⟫_ℂ‖ +
            ‖⟪y.snd, T₃ x.fst⟫_ℂ‖ + ‖⟪y.snd, T₄ x.snd⟫_ℂ‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖⟪T₁ x.fst, y.fst⟫_ℂ‖ + ‖⟪T₂ x.snd, y.fst⟫_ℂ‖ +
            ‖⟪T₃ x.fst, y.snd⟫_ℂ‖ + ‖⟪T₄ x.snd, y.snd⟫_ℂ‖ := by
          rw [norm_inner_symm (T₁ x.fst) y.fst, norm_inner_symm (T₂ x.snd) y.fst,
            norm_inner_symm (T₃ x.fst) y.snd, norm_inner_symm (T₄ x.snd) y.snd]
  have hk1 := T₁.norm_inner_le_sqrt_re_inner_cfc_modulus hf hg hfg x.fst y.fst
  have hk2 := T₂.norm_inner_le_sqrt_re_inner_cfc_modulus hf hg hfg x.snd y.fst
  have hk3 := T₃.norm_inner_le_sqrt_re_inner_cfc_modulus hf hg hfg x.fst y.snd
  have hk4 := T₄.norm_inner_le_sqrt_re_inner_cfc_modulus hf hg hfg x.snd y.snd
  have hsqrt_am (U : H →L[ℂ] H) (u v : H) :
      √(RCLike.re ⟪cfc (fun t ↦ f t ^ 2) U.modulus u, u⟫_ℂ *
          RCLike.re ⟪cfc (fun t ↦ g t ^ 2) (U†).modulus v, v⟫_ℂ) ≤
        (1 / 2 : ℝ) *
          (RCLike.re ⟪cfc (fun t ↦ f t ^ 2) U.modulus u, u⟫_ℂ +
            RCLike.re ⟪cfc (fun t ↦ g t ^ 2) (U†).modulus v, v⟫_ℂ) := by
    have ha : 0 ≤ RCLike.re ⟪cfc (fun t ↦ f t ^ 2) U.modulus u, u⟫_ℂ :=
      re_inner_cfc_nonneg U.modulus_nonneg (fun _ _ ↦ sq_nonneg _) u
    have hb : 0 ≤ RCLike.re ⟪cfc (fun t ↦ g t ^ 2) (U†).modulus v, v⟫_ℂ :=
      re_inner_cfc_nonneg (U†).modulus_nonneg (fun _ _ ↦ sq_nonneg _) v
    have ham := two_mul_le_add_sq
      (√(RCLike.re ⟪cfc (fun t ↦ f t ^ 2) U.modulus u, u⟫_ℂ))
      (√(RCLike.re ⟪cfc (fun t ↦ g t ^ 2) (U†).modulus v, v⟫_ℂ))
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at ham
    rw [Real.sqrt_mul ha]
    linarith
  have hm1 := hk1.trans (hsqrt_am T₁ x.fst y.fst)
  have hm2 := hk2.trans (hsqrt_am T₂ x.snd y.fst)
  have hm3 := hk3.trans (hsqrt_am T₃ x.fst y.snd)
  have hm4 := hk4.trans (hsqrt_am T₄ x.snd y.snd)
  have hs13 :
      RCLike.re ⟪cfc (fun t ↦ f t ^ 2) T₁.modulus x.fst, x.fst⟫_ℂ +
        RCLike.re ⟪cfc (fun t ↦ f t ^ 2) T₃.modulus x.fst, x.fst⟫_ℂ ≤
        ‖cfc (fun x ↦ f x ^ 2) T₁.modulus + cfc (fun x ↦ f x ^ 2) T₃.modulus‖ * ‖x.fst‖ ^ 2 := by
    rw [← map_add, ← inner_add_left, ← add_apply]
    exact re_inner_le_opNorm_mul_norm_sq _ _
  have hs24 :
      RCLike.re ⟪cfc (fun t ↦ f t ^ 2) T₂.modulus x.snd, x.snd⟫_ℂ +
        RCLike.re ⟪cfc (fun t ↦ f t ^ 2) T₄.modulus x.snd, x.snd⟫_ℂ ≤
        ‖cfc (fun x ↦ f x ^ 2) T₂.modulus + cfc (fun x ↦ f x ^ 2) T₄.modulus‖ * ‖x.snd‖ ^ 2 := by
    rw [← map_add, ← inner_add_left, ← add_apply]
    exact re_inner_le_opNorm_mul_norm_sq _ _
  have hg12 :
      RCLike.re ⟪cfc (fun t ↦ g t ^ 2) (T₁†).modulus y.fst, y.fst⟫_ℂ +
        RCLike.re ⟪cfc (fun t ↦ g t ^ 2) (T₂†).modulus y.fst, y.fst⟫_ℂ ≤
        ‖cfc (fun x ↦ g x ^ 2) (T₁†).modulus + cfc (fun x ↦ g x ^ 2) (T₂†).modulus‖ *
          ‖y.fst‖ ^ 2 := by
    rw [← map_add, ← inner_add_left, ← add_apply]
    exact re_inner_le_opNorm_mul_norm_sq _ _
  have hg34 :
      RCLike.re ⟪cfc (fun t ↦ g t ^ 2) (T₃†).modulus y.snd, y.snd⟫_ℂ +
        RCLike.re ⟪cfc (fun t ↦ g t ^ 2) (T₄†).modulus y.snd, y.snd⟫_ℂ ≤
        ‖cfc (fun x ↦ g x ^ 2) (T₃†).modulus + cfc (fun x ↦ g x ^ 2) (T₄†).modulus‖ *
          ‖y.snd‖ ^ 2 := by
    rw [← map_add, ← inner_add_left, ← add_apply]
    exact re_inner_le_opNorm_mul_norm_sq _ _
  have hx1_le : ‖x.fst‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖x.snd‖, hxsq]
  have hx2_le : ‖x.snd‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖x.fst‖, hxsq]
  have hy1_le : ‖y.fst‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖y.snd‖, hysq]
  have hy2_le : ‖y.snd‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖y.fst‖, hysq]
  have hb1 : ‖cfc (fun x ↦ f x ^ 2) T₁.modulus + cfc (fun x ↦ f x ^ 2) T₃.modulus‖ * ‖x.fst‖ ^ 2 ≤
      ‖cfc (fun x ↦ f x ^ 2) T₁.modulus + cfc (fun x ↦ f x ^ 2) T₃.modulus‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hx1_le
  have hb2 : ‖cfc (fun x ↦ f x ^ 2) T₂.modulus + cfc (fun x ↦ f x ^ 2) T₄.modulus‖ * ‖x.snd‖ ^ 2 ≤
      ‖cfc (fun x ↦ f x ^ 2) T₂.modulus + cfc (fun x ↦ f x ^ 2) T₄.modulus‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hx2_le
  have hb3 : ‖cfc (fun x ↦ g x ^ 2) (T₁†).modulus + cfc (fun x ↦ g x ^ 2) (T₂†).modulus‖ *
      ‖y.fst‖ ^ 2 ≤
      ‖cfc (fun x ↦ g x ^ 2) (T₁†).modulus + cfc (fun x ↦ g x ^ 2) (T₂†).modulus‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hy1_le
  have hb4 : ‖cfc (fun x ↦ g x ^ 2) (T₃†).modulus + cfc (fun x ↦ g x ^ 2) (T₄†).modulus‖ *
      ‖y.snd‖ ^ 2 ≤
      ‖cfc (fun x ↦ g x ^ 2) (T₃†).modulus + cfc (fun x ↦ g x ^ 2) (T₄†).modulus‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hy2_le
  linarith

/-- Power-weighted four-term additive upper bound on `‖blockOp T₁ T₂ T₃ T₄‖` for
`t ∈ Set.Icc 0 1`:
`‖blockOp T₁ T₂ T₃ T₄‖ ≤ (1 / 2) * (‖|T₁|^{2t} + |T₃|^{2t}‖ + ‖|T₁*|^{2(1-t)} + |T₂*|^{2(1-t)}‖ +`
`‖|T₂|^{2t} + |T₄|^{2t}‖ + ‖|T₃*|^{2(1-t)} + |T₄*|^{2(1-t)}‖)`. -/
theorem norm_blockOp_le_half_sum_rpow_modulus (T₁ T₂ T₃ T₄ : H →L[ℂ] H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖blockOp T₁ T₂ T₃ T₄‖ ≤
      (1 / 2 : ℝ) *
        (‖T₁.modulus ^ (2 * t) + T₃.modulus ^ (2 * t)‖ +
          ‖(T₁†).modulus ^ (2 * (1 - t)) + (T₂†).modulus ^ (2 * (1 - t))‖ +
          ‖T₂.modulus ^ (2 * t) + T₄.modulus ^ (2 * t)‖ +
          ‖(T₃†).modulus ^ (2 * (1 - t)) + (T₄†).modulus ^ (2 * (1 - t))‖) := by
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hf : ContinuousOn (fun x : ℝ ↦ x ^ t) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun r hr ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
      · exact Or.inr ht.1
      · exact Or.inl hpos.ne'
  have hg : ContinuousOn (fun x : ℝ ↦ x ^ (1 - t)) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun r hr ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
      · exact Or.inr ht1
      · exact Or.inl hpos.ne'
  have hfg : ∀ x : ℝ, 0 ≤ x → x ^ t * x ^ (1 - t) = x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · by_cases ht0 : t = 0
      · simp [ht0]
      · rw [Real.zero_rpow ht0, zero_mul]
    · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
  have h := norm_blockOp_le_half_sum_cfc_modulus T₁ T₂ T₃ T₄ hf hg hfg
  rw [← rpow_two_mul_eq_cfc_sq T₁.modulus_nonneg ht.1,
    ← rpow_two_mul_eq_cfc_sq T₂.modulus_nonneg ht.1,
    ← rpow_two_mul_eq_cfc_sq T₃.modulus_nonneg ht.1,
    ← rpow_two_mul_eq_cfc_sq T₄.modulus_nonneg ht.1,
    ← rpow_two_mul_eq_cfc_sq (T₁†).modulus_nonneg ht1,
    ← rpow_two_mul_eq_cfc_sq (T₂†).modulus_nonneg ht1,
    ← rpow_two_mul_eq_cfc_sq (T₃†).modulus_nonneg ht1,
    ← rpow_two_mul_eq_cfc_sq (T₄†).modulus_nonneg ht1] at h
  exact h

end Papers.arxiv_2206_12966
