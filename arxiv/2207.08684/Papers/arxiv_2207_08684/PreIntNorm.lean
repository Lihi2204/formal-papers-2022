module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v1, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Papers.arxiv_2207_08684.CanonicalCore

/-!
# The $L^1$-Norm and Quotient Space on a Pre-Integration Space

This module formalizes Proposition `thm: pre-int norm` from Section 10 of Petrakis and Zeuner,
*Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*:
the integral-zero equivalence relation `l1Rel` (`=_{∫}`) on indices of a pre-integration space `L`,
well-definedness of the integral and raw `L¹`-seminorm `l1NormRaw` modulo `l1Rel`, the quotient
type `L1Quotient L` equipped with Mathlib `NormedAddCommGroup` and `NormedSpace ℝ` instances, the
continuous linear integral functional `l1IntegralCLM`, and the explicit `(I, l1Rel L)` vector-space
and norm laws with neutral element `0 • p`.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.l1Rel`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1Rel_refl`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1Rel_symm`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1Rel_trans`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1Setoid`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1Rel_of_equiv`
- `Papers.arxiv_2207_08684.BishopMeasure.integral_eq_of_l1Rel`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1NormRaw`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1NormRaw_nonneg`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1NormRaw_eq_of_l1Rel`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1NormRaw_smul`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1NormRaw_add_le`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1NormRaw_sub_eq_zero_iff`
- `Papers.arxiv_2207_08684.BishopMeasure.L1Quotient`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1Mk`,
  `Papers.arxiv_2207_08684.BishopMeasure.instAddCommGroupL1Quotient`,
  `Papers.arxiv_2207_08684.BishopMeasure.instModuleRealL1Quotient`,
  `Papers.arxiv_2207_08684.BishopMeasure.instNormL1Quotient`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1NormCore`,
  `Papers.arxiv_2207_08684.BishopMeasure.instNormedAddCommGroupL1Quotient`,
  `Papers.arxiv_2207_08684.BishopMeasure.instNormedSpaceRealL1Quotient`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1IntegralCLM`
- `Papers.arxiv_2207_08684.BishopMeasure.add_zero_p_l1Rel`,
  `Papers.arxiv_2207_08684.BishopMeasure.add_neg_l1Rel_zero_p`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1Mk_zero_smul`,
  `Papers.arxiv_2207_08684.BishopMeasure.preIntNorm_vecSpace_and_norm`

## Source correspondence

`main.tex` (Section 10, lines 4246–4277):
- `\label{thm: pre-int norm}`:
  - `(i)`: `l1Rel`, `l1Rel_refl`, `l1Rel_symm`, `l1Rel_trans`, `l1Setoid`, `l1Rel_of_equiv`
  - `(ii)`: `integral_eq_of_l1Rel`
  - `(iii)`: `L1Quotient`, `instAddCommGroupL1Quotient`, `instModuleRealL1Quotient`,
    `l1Mk_zero_smul`, `add_zero_p_l1Rel`, `add_neg_l1Rel_zero_p`, and the `(I, l1Rel L)`
    vector-space laws in `preIntNorm_vecSpace_and_norm`
  - `(iv)`: `l1NormRaw`, `l1NormRaw_*`, `instNormedAddCommGroupL1Quotient`,
    `instNormedSpaceRealL1Quotient`, `l1IntegralCLM`, and `preIntNorm_vecSpace_and_norm`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v

section L1RelationAndNorm
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-! ### 1. The Equivalence Relation `=_{∫}` and Raw `L¹`-Norm (`thm: pre-int norm (i)–(ii)`) -/

/-- The integral-zero equivalence relation `i =_{∫} j` on `I`, defined by `∫ |i - j| = 0`. -/
def l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) : Prop :=
  L.integral (L.absOp (L.subOp i j)) = 0

/-- Definitional unfolding of `l1Rel`. -/
lemma l1Rel_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    l1Rel L i j ↔ L.integral (L.absOp (L.subOp i j)) = 0 := Iff.rfl

/-- Characterization of `l1Rel` in terms of `L.integral (L.absOp (L.subOp i j)) = 0`. -/
lemma l1Rel_iff (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    l1Rel L i j ↔ L.integral (L.absOp (L.subOp i j)) = 0 := Iff.rfl

private lemma integral_absOp_eq_zero_of_apply_eq_zero (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    {k : I} (h : ∀ w : (L.family.domFamily.subset k).Carrier, L.family.apply k w = 0) :
    L.integral (L.absOp k) = 0 := by
  have hnonneg : 0 ≤ L.integral (L.absOp k) :=
    integral_nonneg_of_isNonneg L (L.isNonneg_absOp k)
  have hle : L.integral (L.absOp k) ≤ L.integral (L.smulOp 0 k) := by
    refine integral_le_of_le L fun p ↦ ?_
    obtain ⟨u, _, hval1⟩ := exists_of_absOp_pt L p.1.1
    obtain ⟨v, _, hval2⟩ := exists_of_smulOp_pt L 0 p.1.2
    rw [hval1, hval2, h u, abs_zero, zero_mul]
  rw [L.pis1_int, zero_mul] at hle
  linarith

private lemma l1Rel_of_pointwise_eq (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (h : ∀ (u : (L.family.domFamily.subset i).Carrier)
        (v : (L.family.domFamily.subset j).Carrier),
      (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset j).toFun v →
      L.family.apply i u = L.family.apply j v) :
    l1Rel L i j := by
  rw [l1Rel_def]
  refine integral_absOp_eq_zero_of_apply_eq_zero L fun w ↦ ?_
  obtain ⟨u, v, hu, hv, hval⟩ := exists_of_subOp_pt L w
  rw [hval, h u v (Setoid.trans hu (Setoid.symm hv)), sub_self]

private lemma integral_absOp_subOp_le_symm (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (i j : I) :
    L.integral (L.absOp (L.subOp i j)) ≤ L.integral (L.absOp (L.subOp j i)) := by
  refine integral_le_of_le L fun p ↦ ?_
  obtain ⟨w₁, hw₁, hval₁⟩ := exists_of_absOp_pt L p.1.1
  obtain ⟨u₁, v₁, hu₁, hv₁, hsub₁⟩ := exists_of_subOp_pt L w₁
  obtain ⟨w₂, hw₂, hval₂⟩ := exists_of_absOp_pt L p.1.2
  obtain ⟨v₂, u₂, hv₂, hu₂, hsub₂⟩ := exists_of_subOp_pt L w₂
  have hu : L.family.apply i u₁ = L.family.apply i u₂ :=
    L.apply_eq_of_toFun_equiv (Setoid.trans hu₁ (Setoid.trans hw₁
      (Setoid.trans p.2 (Setoid.symm (Setoid.trans hu₂ hw₂)))))
  have hv : L.family.apply j v₁ = L.family.apply j v₂ :=
    L.apply_eq_of_toFun_equiv (Setoid.trans hv₁ (Setoid.trans hw₁
      (Setoid.trans p.2 (Setoid.symm (Setoid.trans hv₂ hw₂)))))
  rw [hval₁, hval₂, hsub₁, hsub₂, hu, hv, abs_sub_comm]

private lemma integral_absOp_subOp_symm (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    L.integral (L.absOp (L.subOp i j)) = L.integral (L.absOp (L.subOp j i)) :=
  le_antisymm (integral_absOp_subOp_le_symm L i j) (integral_absOp_subOp_le_symm L j i)

private lemma integral_absOp_subOp_triangle (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (i j k : I) :
    L.integral (L.absOp (L.subOp i k)) ≤
      L.integral (L.absOp (L.subOp i j)) + L.integral (L.absOp (L.subOp j k)) := by
  rw [← L.pis2_int]
  refine integral_le_of_le L fun p ↦ ?_
  obtain ⟨w₁, hw₁, hval₁⟩ := exists_of_absOp_pt L p.1.1
  obtain ⟨u₁, v₁, hu₁, hv₁, hsub₁⟩ := exists_of_subOp_pt L w₁
  obtain ⟨w₂, w₃, hw₂, hw₃, hadd⟩ := exists_of_addOp_pt L p.1.2
  obtain ⟨w₂', hw₂', hval₂⟩ := exists_of_absOp_pt L w₂
  obtain ⟨u₂, v₂, hu₂, hv₂, hsub₂⟩ := exists_of_subOp_pt L w₂'
  obtain ⟨w₃', hw₃', hval₃⟩ := exists_of_absOp_pt L w₃
  obtain ⟨u₃, v₃, hu₃, hv₃, hsub₃⟩ := exists_of_subOp_pt L w₃'
  have hu : L.family.apply i u₁ = L.family.apply i u₂ :=
    L.apply_eq_of_toFun_equiv (Setoid.trans hu₁ (Setoid.trans hw₁
      (Setoid.trans p.2 (Setoid.symm (Setoid.trans hu₂ (Setoid.trans hw₂' hw₂))))))
  have hv : L.family.apply j v₂ = L.family.apply j u₃ :=
    L.apply_eq_of_toFun_equiv (Setoid.trans hv₂ (Setoid.trans hw₂'
      (Setoid.trans hw₂ (Setoid.symm (Setoid.trans hu₃ (Setoid.trans hw₃' hw₃))))))
  have hw : L.family.apply k v₁ = L.family.apply k v₃ :=
    L.apply_eq_of_toFun_equiv (Setoid.trans hv₁ (Setoid.trans hw₁
      (Setoid.trans p.2 (Setoid.symm (Setoid.trans hv₃ (Setoid.trans hw₃' hw₃))))))
  rw [hval₁, hadd, hval₂, hval₃, hsub₁, hsub₂, hsub₃, hu, hv, hw]
  exact abs_sub_le _ _ _

/-- Reflexivity of `l1Rel L` (`thm: pre-int norm (i)`). -/
theorem l1Rel_refl (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) : l1Rel L i i :=
  l1Rel_of_pointwise_eq L fun _ _ h ↦ L.apply_eq_of_toFun_equiv h

/-- Symmetry of `l1Rel L` (`thm: pre-int norm (i)`). -/
theorem l1Rel_symm (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (h : l1Rel L i j) : l1Rel L j i := by
  rw [l1Rel_def, integral_absOp_subOp_symm L j i]
  exact h

/-- Transitivity of `l1Rel L` (`thm: pre-int norm (i)`). -/
theorem l1Rel_trans (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j k : I}
    (hij : l1Rel L i j) (hjk : l1Rel L j k) : l1Rel L i k := by
  rw [l1Rel_def] at hij hjk ⊢
  have hnonneg : 0 ≤ L.integral (L.absOp (L.subOp i k)) :=
    integral_nonneg_of_isNonneg L (L.isNonneg_absOp (L.subOp i k))
  have htri := integral_absOp_subOp_triangle L i j k
  linarith

/-- The setoid `(I, =_{∫})` induced by `l1Rel L` (`thm: pre-int norm (i)`). -/
@[instance_reducible]
def l1Setoid (L : PreIntegrationSpace.{uᵢ, u, v} X I) : Setoid I where
  r := l1Rel L
  iseqv := ⟨l1Rel_refl L, l1Rel_symm L, l1Rel_trans L⟩

/-- Characterization of equivalence in `l1Setoid L`. -/
lemma l1Setoid_r (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    (l1Setoid L).r i j ↔ l1Rel L i j := Iff.rfl

/-- Index equivalence `i ≈ j` implies `l1Rel L i j`. -/
theorem l1Rel_of_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (h : i ≈ j) : l1Rel L i j :=
  l1Rel_of_pointwise_eq L fun _ _ huv ↦ L.family.apply_eq_of_equiv h huv

/-- Well-definedness of `L.integral` with respect to `l1Rel L` (`thm: pre-int norm (ii)`). -/
theorem integral_eq_of_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (h : l1Rel L i j) : L.integral i = L.integral j := by
  rw [l1Rel_def] at h
  have habs := abs_integral_le_integral_abs L (L.subOp i j)
  rw [L.pis_sub_int, h] at habs
  have heq : L.integral i - L.integral j = 0 := abs_nonpos_iff.mp habs
  linarith

/-- The raw `L¹`-norm `‖i‖₁ := ∫ |i|` on indices `I` (`thm: pre-int norm (iv)`). -/
def l1NormRaw (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) : ℝ :=
  L.integral (L.absOp i)

/-- Definitional unfolding of `l1NormRaw`. -/
lemma l1NormRaw_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    l1NormRaw L i = L.integral (L.absOp i) := rfl

/-- Non-negativity of `l1NormRaw L`. -/
lemma l1NormRaw_nonneg (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    0 ≤ l1NormRaw L i :=
  integral_nonneg_of_isNonneg L (L.isNonneg_absOp i)

private lemma integral_absOp_le_add_sub (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    L.integral (L.absOp i) ≤
      L.integral (L.absOp j) + L.integral (L.absOp (L.subOp i j)) := by
  rw [← L.pis2_int]
  refine integral_le_of_le L fun p ↦ ?_
  obtain ⟨u, hu, hval1⟩ := exists_of_absOp_pt L p.1.1
  obtain ⟨w₂, w₃, hw₂, hw₃, hadd⟩ := exists_of_addOp_pt L p.1.2
  obtain ⟨v, hv, hval2⟩ := exists_of_absOp_pt L w₂
  obtain ⟨w_sub, hw_sub, hval3⟩ := exists_of_absOp_pt L w₃
  obtain ⟨u', v', hu', hv', hsub⟩ := exists_of_subOp_pt L w_sub
  have hu_eq : L.family.apply i u = L.family.apply i u' :=
    L.apply_eq_of_toFun_equiv (Setoid.trans hu
      (Setoid.trans p.2 (Setoid.symm (Setoid.trans hu' (Setoid.trans hw_sub hw₃)))))
  have hv_eq : L.family.apply j v = L.family.apply j v' :=
    L.apply_eq_of_toFun_equiv (Setoid.trans hv (Setoid.trans hw₂
      (Setoid.symm (Setoid.trans hv' (Setoid.trans hw_sub hw₃)))))
  rw [hval1, hadd, hval2, hval3, hsub, hu_eq, hv_eq]
  have htri := abs_add_le (L.family.apply j v') (L.family.apply i u' - L.family.apply j v')
  simpa only [add_sub_cancel] using htri

/-- Invariance of `l1NormRaw L` under `l1Rel L`. -/
theorem l1NormRaw_eq_of_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (h : l1Rel L i j) : l1NormRaw L i = l1NormRaw L j := by
  have h1 := integral_absOp_le_add_sub L i j
  have h2 := integral_absOp_le_add_sub L j i
  have hji := l1Rel_symm L h
  rw [l1Rel_def] at h hji
  rw [l1NormRaw_def, l1NormRaw_def]
  linarith

/-- Absolute homogeneity of `l1NormRaw L`: `‖a • i‖₁ = |a| * ‖i‖₁`. -/
theorem l1NormRaw_smul (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) (i : I) :
    l1NormRaw L (L.smulOp a i) = |a| * l1NormRaw L i :=
  integral_absOp_smulOp L a i

/-- Triangle inequality for `l1NormRaw L`: `‖i + j‖₁ ≤ ‖i‖₁ + ‖j‖₁`. -/
theorem l1NormRaw_add_le (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    l1NormRaw L (L.addOp i j) ≤ l1NormRaw L i + l1NormRaw L j := by
  rw [l1NormRaw_def, l1NormRaw_def, l1NormRaw_def, ← L.pis2_int]
  refine integral_le_of_le L fun p ↦ ?_
  obtain ⟨w_add, hw_add, hval1⟩ := exists_of_absOp_pt L p.1.1
  obtain ⟨u₁, v₁, hu₁, hv₁, hadd1⟩ := exists_of_addOp_pt L w_add
  obtain ⟨w₂, w₃, hw₂, hw₃, hadd2⟩ := exists_of_addOp_pt L p.1.2
  obtain ⟨u₂, hu₂, hval2⟩ := exists_of_absOp_pt L w₂
  obtain ⟨v₂, hv₂, hval3⟩ := exists_of_absOp_pt L w₃
  have hu : L.family.apply i u₁ = L.family.apply i u₂ :=
    L.apply_eq_of_toFun_equiv (Setoid.trans hu₁ (Setoid.trans hw_add
      (Setoid.trans p.2 (Setoid.symm (Setoid.trans hu₂ hw₂)))))
  have hv : L.family.apply j v₁ = L.family.apply j v₂ :=
    L.apply_eq_of_toFun_equiv (Setoid.trans hv₁ (Setoid.trans hw_add
      (Setoid.trans p.2 (Setoid.symm (Setoid.trans hv₂ hw₃)))))
  rw [hval1, hadd2, hval2, hval3, hadd1, hu, hv]
  exact abs_add_le _ _

/-- Definiteness equivalence `l1NormRaw L (L.subOp i j) = 0 ↔ l1Rel L i j`. -/
lemma l1NormRaw_sub_eq_zero_iff (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    l1NormRaw L (L.subOp i j) = 0 ↔ l1Rel L i j :=
  Iff.rfl

end L1RelationAndNorm

/-! ### 2. `l1Rel`-Congruence and Vector-Space Laws on `I` -/

section RawVecLaws
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- Scaling `L.smulOp a` respects `l1Rel L`. -/
theorem smulOp_congr_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) {i₁ i₂ : I}
    (h : l1Rel L i₁ i₂) : l1Rel L (L.smulOp a i₁) (L.smulOp a i₂) := by
  rw [l1Rel_def] at h ⊢
  have hnonneg : 0 ≤ L.integral (L.absOp (L.subOp (L.smulOp a i₁) (L.smulOp a i₂))) :=
    integral_nonneg_of_isNonneg L (L.isNonneg_absOp _)
  have hle : L.integral (L.absOp (L.subOp (L.smulOp a i₁) (L.smulOp a i₂))) ≤
      L.integral (L.smulOp |a| (L.absOp (L.subOp i₁ i₂))) := by
    refine integral_le_of_le L fun p ↦ ?_
    obtain ⟨w₁, hw₁, hval1⟩ := exists_of_absOp_pt L p.1.1
    obtain ⟨us₁, us₂, hus₁, hus₂, hsub1⟩ := exists_of_subOp_pt L w₁
    obtain ⟨u₁, hu₁, hsmul1⟩ := exists_of_smulOp_pt L a us₁
    obtain ⟨u₂, hu₂, hsmul2⟩ := exists_of_smulOp_pt L a us₂
    obtain ⟨w₂, hw₂, hsmul3⟩ := exists_of_smulOp_pt L |a| p.1.2
    obtain ⟨w₃, hw₃, hval3⟩ := exists_of_absOp_pt L w₂
    obtain ⟨u₁', u₂', hu₁', hu₂', hsub3⟩ := exists_of_subOp_pt L w₃
    have heq1 : L.family.apply i₁ u₁ = L.family.apply i₁ u₁' :=
      L.apply_eq_of_toFun_equiv (Setoid.trans hu₁ (Setoid.trans hus₁ (Setoid.trans hw₁
        (Setoid.trans p.2 (Setoid.symm (Setoid.trans hu₁'
          (Setoid.trans hw₃ (Setoid.trans hw₂ (Setoid.refl _)))))))))
    have heq2 : L.family.apply i₂ u₂ = L.family.apply i₂ u₂' :=
      L.apply_eq_of_toFun_equiv (Setoid.trans hu₂ (Setoid.trans hus₂ (Setoid.trans hw₁
        (Setoid.trans p.2 (Setoid.symm (Setoid.trans hu₂'
          (Setoid.trans hw₃ (Setoid.trans hw₂ (Setoid.refl _)))))))))
    rw [hval1, hsub1, hsmul1, hsmul2, hsmul3, hval3, hsub3, heq1, heq2, ← mul_sub, abs_mul]
  rw [L.pis1_int, h, mul_zero] at hle
  linarith

/-- Addition `L.addOp` respects `l1Rel L` in both arguments. -/
theorem addOp_congr_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i₁ i₂ j₁ j₂ : I}
    (hi : l1Rel L i₁ i₂) (hj : l1Rel L j₁ j₂) :
    l1Rel L (L.addOp i₁ j₁) (L.addOp i₂ j₂) := by
  rw [l1Rel_def] at hi hj ⊢
  have hnonneg : 0 ≤ L.integral (L.absOp (L.subOp (L.addOp i₁ j₁) (L.addOp i₂ j₂))) :=
    integral_nonneg_of_isNonneg L (L.isNonneg_absOp _)
  have hle : L.integral (L.absOp (L.subOp (L.addOp i₁ j₁) (L.addOp i₂ j₂))) ≤
      L.integral (L.addOp (L.absOp (L.subOp i₁ i₂)) (L.absOp (L.subOp j₁ j₂))) := by
    refine integral_le_of_le L fun p ↦ ?_
    obtain ⟨w₁, hw₁, hval1⟩ := exists_of_absOp_pt L p.1.1
    obtain ⟨ua₁, ua₂, hua₁, hua₂, hsub1⟩ := exists_of_subOp_pt L w₁
    obtain ⟨ui₁, uj₁, hui₁, huj₁, hadd1⟩ := exists_of_addOp_pt L ua₁
    obtain ⟨ui₂, uj₂, hui₂, huj₂, hadd2⟩ := exists_of_addOp_pt L ua₂
    obtain ⟨wr₁, wr₂, hwr₁, hwr₂, haddr⟩ := exists_of_addOp_pt L p.1.2
    obtain ⟨wri, hwri, hvalr1⟩ := exists_of_absOp_pt L wr₁
    obtain ⟨ui₁', ui₂', hui₁', hui₂', hsubi⟩ := exists_of_subOp_pt L wri
    obtain ⟨wrj, hwrj, hvalr2⟩ := exists_of_absOp_pt L wr₂
    obtain ⟨uj₁', uj₂', huj₁', huj₂', hsubj⟩ := exists_of_subOp_pt L wrj
    have hfi₁ : L.family.apply i₁ ui₁ = L.family.apply i₁ ui₁' :=
      L.apply_eq_of_toFun_equiv (Setoid.trans hui₁ (Setoid.trans hua₁ (Setoid.trans hw₁
        (Setoid.trans p.2 (Setoid.symm (Setoid.trans hui₁' (Setoid.trans hwri hwr₁)))))))
    have hfi₂ : L.family.apply i₂ ui₂ = L.family.apply i₂ ui₂' :=
      L.apply_eq_of_toFun_equiv (Setoid.trans hui₂ (Setoid.trans hua₂ (Setoid.trans hw₁
        (Setoid.trans p.2 (Setoid.symm (Setoid.trans hui₂' (Setoid.trans hwri hwr₁)))))))
    have hfj₁ : L.family.apply j₁ uj₁ = L.family.apply j₁ uj₁' :=
      L.apply_eq_of_toFun_equiv (Setoid.trans huj₁ (Setoid.trans hua₁ (Setoid.trans hw₁
        (Setoid.trans p.2 (Setoid.symm (Setoid.trans huj₁' (Setoid.trans hwrj hwr₂)))))))
    have hfj₂ : L.family.apply j₂ uj₂ = L.family.apply j₂ uj₂' :=
      L.apply_eq_of_toFun_equiv (Setoid.trans huj₂ (Setoid.trans hua₂ (Setoid.trans hw₁
        (Setoid.trans p.2 (Setoid.symm (Setoid.trans huj₂' (Setoid.trans hwrj hwr₂)))))))
    rw [hval1, hsub1, hadd1, hadd2, haddr, hvalr1, hvalr2, hsubi, hsubj, hfi₁, hfi₂, hfj₁, hfj₂]
    have htri := abs_add_le
      (L.family.apply i₁ ui₁' - L.family.apply i₂ ui₂')
      (L.family.apply j₁ uj₁' - L.family.apply j₂ uj₂')
    have heq : (L.family.apply i₁ ui₁' + L.family.apply j₁ uj₁') -
        (L.family.apply i₂ ui₂' + L.family.apply j₂ uj₂') =
        (L.family.apply i₁ ui₁' - L.family.apply i₂ ui₂') +
          (L.family.apply j₁ uj₁' - L.family.apply j₂ uj₂') := by ring
    rw [heq]; exact htri
  rw [L.pis2_int, hi, hj, add_zero] at hle
  linarith

/-- Neutral element `L.smulOp 0 p` is invariant under changing `p : I` modulo `l1Rel L`. -/
lemma l1Rel_zero_smulOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) (p q : I) :
    l1Rel L (L.smulOp 0 p) (L.smulOp 0 q) := by
  refine l1Rel_of_pointwise_eq L fun u v _ ↦ ?_
  obtain ⟨u', _, h1⟩ := exists_of_smulOp_pt L 0 u
  obtain ⟨v', _, h2⟩ := exists_of_smulOp_pt L 0 v
  rw [h1, h2, zero_mul, zero_mul]

/-- Right neutral element law `(i + 0 • p) =_{∫} i` for any `p : I`
(`thm: pre-int norm (iii)`). -/
theorem add_zero_p_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i p : I) :
    l1Rel L (L.addOp i (L.smulOp 0 p)) i := by
  refine l1Rel_of_pointwise_eq L fun u v huv ↦ ?_
  obtain ⟨u₁, u₂, hu₁, _, hadd⟩ := exists_of_addOp_pt L u
  obtain ⟨_, _, hsmul⟩ := exists_of_smulOp_pt L 0 u₂
  rw [hadd, hsmul, zero_mul, add_zero]
  exact L.apply_eq_of_toFun_equiv (Setoid.trans hu₁ huv)

/-- Additive inverse law `(i + (-1) • i) =_{∫} 0 • p` for any `p : I`
(`thm: pre-int norm (iii)`). -/
theorem add_neg_l1Rel_zero_p (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i p : I) :
    l1Rel L (L.addOp i (L.smulOp (-1) i)) (L.smulOp 0 p) := by
  refine l1Rel_of_pointwise_eq L fun u v _ ↦ ?_
  obtain ⟨u₁, u₂, hu₁, hu₂, hadd⟩ := exists_of_addOp_pt L u
  obtain ⟨u₂', hu₂', hsmul⟩ := exists_of_smulOp_pt L (-1) u₂
  obtain ⟨_, _, hzero⟩ := exists_of_smulOp_pt L 0 v
  have heq : L.family.apply i u₁ = L.family.apply i u₂' :=
    L.apply_eq_of_toFun_equiv (Setoid.trans hu₁ (Setoid.symm (Setoid.trans hu₂' hu₂)))
  rw [hadd, hsmul, hzero, heq]; ring

/-- Commutativity of `L.addOp` modulo `l1Rel L`. -/
theorem addOp_comm_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    l1Rel L (L.addOp i j) (L.addOp j i) := by
  refine l1Rel_of_equiv L (L.isSet_inj_equiv ?_)
  exact PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis2_fun i j))
    (PartialFun.equiv_trans (pAdd_comm (L.partialFun i) (L.partialFun j)) (L.pis2_fun j i))

/-- Associativity of `L.addOp` modulo `l1Rel L`. -/
theorem addOp_assoc_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j k : I) :
    l1Rel L (L.addOp (L.addOp i j) k) (L.addOp i (L.addOp j k)) := by
  refine l1Rel_of_equiv L (L.isSet_inj_equiv ?_)
  have hL : PartialFun.Equiv (L.partialFun (L.addOp (L.addOp i j) k))
      (pAdd (pAdd (L.partialFun i) (L.partialFun j)) (L.partialFun k)) :=
    PartialFun.equiv_symm (PartialFun.equiv_trans
      (pAdd_congr (L.pis2_fun i j) (PartialFun.equiv_refl (L.partialFun k)))
      (L.pis2_fun (L.addOp i j) k))
  have hR : PartialFun.Equiv (pAdd (L.partialFun i) (pAdd (L.partialFun j) (L.partialFun k)))
      (L.partialFun (L.addOp i (L.addOp j k))) :=
    PartialFun.equiv_trans
      (pAdd_congr (PartialFun.equiv_refl (L.partialFun i)) (L.pis2_fun j k))
      (L.pis2_fun i (L.addOp j k))
  exact PartialFun.equiv_trans hL (PartialFun.equiv_trans
    (pAdd_assoc (L.partialFun i) (L.partialFun j) (L.partialFun k)) hR)

/-- Scalar identity `1 • i =_{∫} i`. -/
theorem one_smulOp_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    l1Rel L (L.smulOp 1 i) i :=
  l1Rel_of_equiv L (L.isSet_inj_equiv (PartialFun.equiv_trans
    (PartialFun.equiv_symm (L.pis1_fun i 1)) (pSmul_one (L.partialFun i))))

/-- Scalar multiplication associativity `a • (b • i) =_{∫} (a * b) • i`. -/
theorem smulOp_smulOp_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a b : ℝ) (i : I) :
    l1Rel L (L.smulOp a (L.smulOp b i)) (L.smulOp (a * b) i) :=
  l1Rel_of_equiv L (L.isSet_inj_equiv (PartialFun.equiv_trans
    (PartialFun.equiv_symm (PartialFun.equiv_trans
      (pSmul_congr a (L.pis1_fun i b)) (L.pis1_fun (L.smulOp b i) a)))
    (PartialFun.equiv_trans (pSmul_smul a b (L.partialFun i)) (L.pis1_fun i (a * b)))))

/-- Left distributivity `a • (i + j) =_{∫} a • i + a • j`. -/
theorem smulOp_addOp_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) (i j : I) :
    l1Rel L (L.smulOp a (L.addOp i j)) (L.addOp (L.smulOp a i) (L.smulOp a j)) :=
  l1Rel_of_equiv L (L.isSet_inj_equiv (PartialFun.equiv_trans
    (PartialFun.equiv_symm (PartialFun.equiv_trans
      (pSmul_congr a (L.pis2_fun i j)) (L.pis1_fun (L.addOp i j) a)))
    (PartialFun.equiv_trans (pSmul_add a (L.partialFun i) (L.partialFun j))
      (PartialFun.equiv_trans (pAdd_congr (L.pis1_fun i a) (L.pis1_fun j a))
        (L.pis2_fun (L.smulOp a i) (L.smulOp a j))))))

/-- Right distributivity `(a + b) • i =_{∫} a • i + b • i`. -/
theorem addOp_smulOp_l1Rel (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a b : ℝ) (i : I) :
    l1Rel L (L.smulOp (a + b) i) (L.addOp (L.smulOp a i) (L.smulOp b i)) :=
  l1Rel_of_equiv L (L.isSet_inj_equiv (PartialFun.equiv_trans
    (PartialFun.equiv_symm (L.pis1_fun i (a + b)))
    (PartialFun.equiv_trans (PartialFun.equiv_symm (pAdd_smul a b (L.partialFun i)))
      (PartialFun.equiv_trans (pAdd_congr (L.pis1_fun i a) (L.pis1_fun i b))
        (L.pis2_fun (L.smulOp a i) (L.smulOp b i))))))

end RawVecLaws

/-! ### 3. Quotient Normed Space `L1Quotient` (`thm: pre-int norm (iii)–(iv)`) -/

section QuotientNormedSpace
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- The quotient `I / =_{∫}` of indices of `L` modulo `l1Rel L` (`thm: pre-int norm (iii)`). -/
def L1Quotient (L : PreIntegrationSpace.{uᵢ, u, v} X I) : Type uᵢ :=
  Quotient (l1Setoid L)

/-- Canonical projection `I → L1Quotient L`. -/
def l1Mk (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) : L1Quotient L :=
  Quotient.mk (l1Setoid L) i

/-- Definitional unfolding of `l1Mk`. -/
lemma l1Mk_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    l1Mk L i = Quotient.mk (l1Setoid L) i := rfl

/-- Equality in `L1Quotient L` coincides with `l1Rel L`. -/
lemma l1Mk_eq_iff {L : PreIntegrationSpace.{uᵢ, u, v} X I} {i j : I} :
    l1Mk L i = l1Mk L j ↔ l1Rel L i j :=
  Quotient.eq (r := l1Setoid L)

/-- Soundness of `l1Mk L` under `l1Rel L`. -/
lemma l1Mk_sound {L : PreIntegrationSpace.{uᵢ, u, v} X I} {i j : I}
    (h : l1Rel L i j) : l1Mk L i = l1Mk L j :=
  Quotient.sound (s := l1Setoid L) h

/-- Surjectivity of `l1Mk L`. -/
lemma l1Mk_surjective (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    Function.Surjective (l1Mk L) :=
  Quotient.mk_surjective

/-- Induction principle on `L1Quotient L` via `l1Mk L`. -/
@[elab_as_elim]
lemma l1Quotient_ind {L : PreIntegrationSpace.{uᵢ, u, v} X I} {P : L1Quotient L → Prop}
    (h : ∀ i : I, P (l1Mk L i)) (x : L1Quotient L) : P x :=
  Quotient.ind h x

/-- Zero element `0` on `L1Quotient L` induced by `0 • p` for a normalizing element in `L.pis6`. -/
noncomputable instance instZeroL1Quotient (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    Zero (L1Quotient L) where
  zero := l1Mk L (L.smulOp 0 (Classical.choose L.pis6))

/-- Addition on `L1Quotient L` induced by `L.addOp`. -/
noncomputable instance instAddL1Quotient (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    Add (L1Quotient L) where
  add := Quotient.lift₂ (fun i j ↦ l1Mk L (L.addOp i j)) fun _ _ _ _ h1 h2 ↦
    l1Mk_sound (addOp_congr_l1Rel L h1 h2)

/-- Negation on `L1Quotient L` induced by `L.smulOp (-1)`. -/
noncomputable instance instNegL1Quotient (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    Neg (L1Quotient L) where
  neg := Quotient.lift (fun i ↦ l1Mk L (L.smulOp (-1) i)) fun _ _ h ↦
    l1Mk_sound (smulOp_congr_l1Rel L (-1) h)

/-- Scalar multiplication by `ℝ` on `L1Quotient L` induced by `L.smulOp`. -/
noncomputable instance instSMulRealL1Quotient (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    SMul ℝ (L1Quotient L) where
  smul a := Quotient.lift (fun i ↦ l1Mk L (L.smulOp a i)) fun _ _ h ↦
    l1Mk_sound (smulOp_congr_l1Rel L a h)

/-- Compatibility of `l1Mk L` with `L.addOp`. -/
@[simp] lemma l1Mk_addOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    l1Mk L (L.addOp i j) = l1Mk L i + l1Mk L j := rfl

/-- Compatibility of `l1Mk L` with `L.smulOp`. -/
@[simp] lemma l1Mk_smulOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) (i : I) :
    l1Mk L (L.smulOp a i) = a • l1Mk L i := rfl

/-- Additive commutative group structure on `L1Quotient L` (`thm: pre-int norm (iii)`). -/
noncomputable instance instAddCommGroupL1Quotient (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    AddCommGroup (L1Quotient L) where
  add_assoc x y z := l1Quotient_ind (fun i ↦ l1Quotient_ind (fun j ↦
    l1Quotient_ind (fun k ↦ l1Mk_sound (addOp_assoc_l1Rel L i j k)) z) y) x
  zero_add x := l1Quotient_ind (fun i ↦
    l1Mk_sound (l1Rel_trans L (addOp_comm_l1Rel L _ i) (add_zero_p_l1Rel L i _))) x
  add_zero x := l1Quotient_ind (fun i ↦ l1Mk_sound (add_zero_p_l1Rel L i _)) x
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := l1Quotient_ind (fun i ↦
    l1Mk_sound (l1Rel_trans L (addOp_comm_l1Rel L _ i) (add_neg_l1Rel_zero_p L i _))) x
  add_comm x y := l1Quotient_ind (fun i ↦ l1Quotient_ind
    (fun j ↦ l1Mk_sound (addOp_comm_l1Rel L i j)) y) x

/-- Real vector space structure on `L1Quotient L` (`thm: pre-int norm (iii)`). -/
noncomputable instance instModuleRealL1Quotient (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    Module ℝ (L1Quotient L) where
  one_smul x := l1Quotient_ind (fun i ↦ l1Mk_sound (one_smulOp_l1Rel L i)) x
  mul_smul a b x := l1Quotient_ind
    (fun i ↦ l1Mk_sound (l1Rel_symm L (smulOp_smulOp_l1Rel L a b i))) x
  smul_zero a := l1Mk_sound (l1Rel_trans L
    (smulOp_smulOp_l1Rel L a 0 (Classical.choose L.pis6))
    (by rw [mul_zero]; exact l1Rel_refl L _))
  smul_add a x y := l1Quotient_ind (fun i ↦ l1Quotient_ind
    (fun j ↦ l1Mk_sound (smulOp_addOp_l1Rel L a i j)) y) x
  add_smul a b x := l1Quotient_ind (fun i ↦ l1Mk_sound (addOp_smulOp_l1Rel L a b i)) x
  zero_smul x := l1Quotient_ind
    (fun i ↦ l1Mk_sound (l1Rel_zero_smulOp L i (Classical.choose L.pis6))) x

/-- Compatibility of `l1Mk L` with `L.subOp`. -/
@[simp] lemma l1Mk_subOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    l1Mk L (L.subOp i j) = l1Mk L i - l1Mk L j := by
  rw [PreIntegrationSpace.subOp_def, l1Mk_addOp, l1Mk_smulOp, neg_one_smul, sub_eq_add_neg]

/-- Neutral element equality: `l1Mk L (L.smulOp 0 p) = 0` for every `p : I`
(`thm: pre-int norm (iii)`). -/
theorem l1Mk_zero_smul (L : PreIntegrationSpace.{uᵢ, u, v} X I) (p : I) :
    l1Mk L (L.smulOp 0 p) = 0 := by
  rw [l1Mk_smulOp, zero_smul]

/-- Quotient `L¹`-norm `‖x‖` on `L1Quotient L` (`thm: pre-int norm (iv)`). -/
noncomputable instance instNormL1Quotient (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    Norm (L1Quotient L) where
  norm := Quotient.lift (l1NormRaw L) fun _ _ h ↦ l1NormRaw_eq_of_l1Rel L h

/-- Norm of a canonical representative `l1Mk L i` in `L1Quotient L`. -/
@[simp] lemma l1Quotient_norm_mk (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    ‖l1Mk L i‖ = L.integral (L.absOp i) := rfl

/-- Core normed-space axioms for `L1Quotient L` (`thm: pre-int norm (iv)`). -/
theorem l1NormCore (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    NormedSpace.Core ℝ (L1Quotient L) where
  norm_nonneg x := l1Quotient_ind (l1NormRaw_nonneg L) x
  norm_smul a x := l1Quotient_ind (fun i ↦ by
    rw [← l1Mk_smulOp, l1Quotient_norm_mk, l1Quotient_norm_mk, integral_absOp_smulOp,
      Real.norm_eq_abs]) x
  norm_triangle x y := l1Quotient_ind (fun i ↦ l1Quotient_ind (fun j ↦ by
    rw [← l1Mk_addOp, l1Quotient_norm_mk, l1Quotient_norm_mk, l1Quotient_norm_mk]
    exact l1NormRaw_add_le L i j) y) x
  norm_eq_zero_iff x := l1Quotient_ind (fun i ↦ by
    rw [l1Quotient_norm_mk, ← l1Mk_zero_smul L i, l1Mk_eq_iff]
    constructor
    · intro hi0
      have hsub : L.integral (L.absOp (L.subOp i (L.smulOp 0 i))) ≤ L.integral (L.absOp i) := by
        refine integral_le_of_le L fun p ↦ ?_
        obtain ⟨w, hw, hval1⟩ := exists_of_absOp_pt L p.1.1
        obtain ⟨u, v, hu, _, hsub⟩ := exists_of_subOp_pt L w
        obtain ⟨_, _, hzero⟩ := exists_of_smulOp_pt L 0 v
        obtain ⟨u', hu', hval2⟩ := exists_of_absOp_pt L p.1.2
        have hu_eq : L.family.apply i u = L.family.apply i u' :=
          L.apply_eq_of_toFun_equiv (Setoid.trans hu (Setoid.trans hw
            (Setoid.trans p.2 (Setoid.symm hu'))))
        rw [hval1, hsub, hzero, zero_mul, sub_zero, hval2, hu_eq]
      have hnonneg : 0 ≤ L.integral (L.absOp (L.subOp i (L.smulOp 0 i))) :=
        integral_nonneg_of_isNonneg L (L.isNonneg_absOp _)
      rw [l1Rel_def]
      linarith
    · intro hi0
      rw [← l1NormRaw_def, l1NormRaw_eq_of_l1Rel L hi0, l1NormRaw_smul, abs_zero, zero_mul]) x

/-- Normed additive commutative group structure on `L1Quotient L` (`thm: pre-int norm (iv)`). -/
noncomputable instance instNormedAddCommGroupL1Quotient
    (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    NormedAddCommGroup (L1Quotient L) :=
  NormedAddCommGroup.ofCore (l1NormCore L)

/-- Real normed vector space structure on `L1Quotient L` (`thm: pre-int norm (iv)`). -/
noncomputable instance instNormedSpaceRealL1Quotient
    (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    NormedSpace ℝ (L1Quotient L) :=
  NormedSpace.ofCore (l1NormCore L)

/-- Distance formula on `L1Quotient L` in terms of `L.integral (L.absOp (L.subOp i j))`. -/
lemma l1Quotient_dist_mk (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    dist (l1Mk L i) (l1Mk L j) = L.integral (L.absOp (L.subOp i j)) := by
  rw [dist_eq_norm, ← l1Mk_subOp, l1Quotient_norm_mk]

/-- The linear integral map `L1Quotient L →ₗ[ℝ] ℝ` induced by `L.integral`. -/
noncomputable def l1IntegralLM (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    L1Quotient L →ₗ[ℝ] ℝ where
  toFun := Quotient.lift L.integral fun _ _ h ↦ integral_eq_of_l1Rel L h
  map_add' x y := l1Quotient_ind (fun i ↦ l1Quotient_ind (fun j ↦ by
    change Quotient.lift L.integral _ (l1Mk L (L.addOp i j)) =
      Quotient.lift L.integral _ (l1Mk L i) + Quotient.lift L.integral _ (l1Mk L j)
    exact L.pis2_int i j) y) x
  map_smul' a x := l1Quotient_ind (fun i ↦ by
    change Quotient.lift L.integral _ (l1Mk L (L.smulOp a i)) =
      a * Quotient.lift L.integral _ (l1Mk L i)
    exact L.pis1_int i a) x

/-- The continuous linear integral functional `L1Quotient L →L[ℝ] ℝ` with operator norm `≤ 1`
(`thm: pre-int norm (ii), (iv)`). -/
noncomputable def l1IntegralCLM (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    L1Quotient L →L[ℝ] ℝ :=
  LinearMap.mkContinuous (l1IntegralLM L) 1 fun x ↦ l1Quotient_ind (fun i ↦ by
    change ‖L.integral i‖ ≤ 1 * ‖l1Mk L i‖
    rw [one_mul, Real.norm_eq_abs, l1Quotient_norm_mk]
    exact abs_integral_le_integral_abs L i) x

/-- Evaluation of `l1IntegralCLM` on `l1Mk L i`. -/
@[simp] lemma l1IntegralCLM_apply_mk (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    l1IntegralCLM L (l1Mk L i) = L.integral i := rfl

/-- Integral bound `|∫ x| ≤ ‖x‖` on `L1Quotient L`. -/
theorem abs_l1IntegralCLM_le_norm (L : PreIntegrationSpace.{uᵢ, u, v} X I) (x : L1Quotient L) :
    |l1IntegralCLM L x| ≤ ‖x‖ :=
  l1Quotient_ind (fun i ↦ by
    rw [l1IntegralCLM_apply_mk, l1Quotient_norm_mk]
    exact abs_integral_le_integral_abs L i) x

/-- Explicit statement of `thm: pre-int norm (iii)–(iv)` directly on `(I, l1Rel L)` with neutral
element `L.smulOp 0 p` (for `p : I` with `L.integral p = 1`) and raw `L¹`-norm `l1NormRaw L`. -/
theorem preIntNorm_vecSpace_and_norm (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (p : I) (hp : L.integral p = 1) :
    l1IntegralCLM L (l1Mk L p) = 1 ∧
    l1Mk L (L.smulOp 0 p) = 0 ∧
    (∀ i j k : I, l1Rel L (L.addOp (L.addOp i j) k) (L.addOp i (L.addOp j k))) ∧
    (∀ i j : I, l1Rel L (L.addOp i j) (L.addOp j i)) ∧
    (∀ i : I, l1Rel L (L.addOp i (L.smulOp 0 p)) i) ∧
    (∀ i : I, l1Rel L (L.addOp (L.smulOp 0 p) i) i) ∧
    (∀ i : I, l1Rel L (L.addOp i (L.smulOp (-1) i)) (L.smulOp 0 p)) ∧
    (∀ i : I, l1Rel L (L.smulOp 1 i) i) ∧
    (∀ (a b : ℝ) (i : I), l1Rel L (L.smulOp a (L.smulOp b i)) (L.smulOp (a * b) i)) ∧
    (∀ (a : ℝ) (i j : I),
      l1Rel L (L.smulOp a (L.addOp i j)) (L.addOp (L.smulOp a i) (L.smulOp a j))) ∧
    (∀ (a b : ℝ) (i : I),
      l1Rel L (L.smulOp (a + b) i) (L.addOp (L.smulOp a i) (L.smulOp b i))) ∧
    (∀ i : I, 0 ≤ l1NormRaw L i) ∧
    (∀ i : I, l1NormRaw L i = 0 ↔ l1Rel L i (L.smulOp 0 p)) ∧
    (∀ (a : ℝ) (i : I), l1NormRaw L (L.smulOp a i) = |a| * l1NormRaw L i) ∧
    (∀ i j : I, l1NormRaw L (L.addOp i j) ≤ l1NormRaw L i + l1NormRaw L j) := by
  refine ⟨hp, l1Mk_zero_smul L p, addOp_assoc_l1Rel L, addOp_comm_l1Rel L,
    fun i ↦ add_zero_p_l1Rel L i p,
    fun i ↦ l1Rel_trans L (addOp_comm_l1Rel L _ i) (add_zero_p_l1Rel L i p),
    fun i ↦ add_neg_l1Rel_zero_p L i p, one_smulOp_l1Rel L, smulOp_smulOp_l1Rel L,
    smulOp_addOp_l1Rel L, addOp_smulOp_l1Rel L, l1NormRaw_nonneg L, fun i ↦ ?_,
    l1NormRaw_smul L, l1NormRaw_add_le L⟩
  rw [l1NormRaw_def, ← l1Quotient_norm_mk, norm_eq_zero, ← l1Mk_zero_smul L p, l1Mk_eq_iff]

end QuotientNormedSpace

end Papers.arxiv_2207_08684.BishopMeasure
