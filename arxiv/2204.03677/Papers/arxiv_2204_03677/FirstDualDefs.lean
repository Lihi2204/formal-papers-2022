module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.AG2WeylGroup
public import Papers.arxiv_2204_03677.RationalShiftOp

/-!
# First Dual Difference Operator $\mathcal{D}_1$: Coefficients, Symmetry, and Degree Zero

This module defines, under standard Lean axioms, the first rational bispectral dual difference
operator $\mathcal{D}_1 = \sum_{\tau \in 2G_2} a_\tau(z)(T_\tau - 1)$ for the configuration
$AG_2$, proves its $G_2$ Weyl-group symmetry $(D_3)$ (`lemma: G2 symmetry of another D`), its
degree-zero property $(D_1)$, and explicit positive-root linear-factor decompositions on orbit
representatives.

## Main declarations

* `ag2FirstCoeff`, `ag2FirstDualOp`: rational shift coefficients $a_\tau(z)$ for $\tau \in 2G_2$
  and difference operator $\mathcal{D}_1 \in \mathrm{RationalShiftOp}\, 2$.
* `ag2FirstCoeff_two_smul_ag2Beta`, `ag2FirstCoeff_neg_two_smul_ag2Beta`,
  `ag2FirstCoeff_two_smul_ag2Alpha`, `ag2FirstCoeff_neg_two_smul_ag2Alpha`: explicit product
  formulas on $\pm 2\beta_j$ and $\pm 2\alpha_j$.
* `ratMapLinearEquiv_ag2FirstCoeff`, `satisfiesSymmetryCond_ag2FirstCoeff`: $G_2$ Weyl symmetry
  $w a_\tau = a_{w\tau}$ for all $w \in W$.
* `ratFuncDeg_ag2FirstCoeff`, `satisfiesDegreeZeroCond_ag2FirstCoeff`: degree-zero condition
  $(D_1)$.
* `ag2FirstCoeff_two_smul_ag2Beta_zero_eq_listProd`,
  `ag2FirstCoeff_two_smul_ag2Alpha_zero_eq_listProd`,
  `ag2FirstCoeff_two_smul_ag2Alpha_one_eq_reducedListProd`: positive-root factor-list
  decompositions on orbit representatives $2\beta_1$ and $2\alpha_1$.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 4 (, lines 729–796):

* Equations `(4.1)`–`(4.3)` (,
  , , lines 734–767):
  `ag2FirstCoeff`, `ag2FirstDualOp`, `ag2FirstCoeff_two_smul_ag2Beta`,
  `ag2FirstCoeff_neg_two_smul_ag2Beta`, `ag2FirstCoeff_two_smul_ag2Alpha`,
  `ag2FirstCoeff_neg_two_smul_ag2Alpha`.
* Lemma 4.1 (, lines 771–777):
  `ratMapLinearEquiv_ag2FirstCoeff`, `satisfiesSymmetryCond_ag2FirstCoeff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03677

/-! ### 1. Rational Coefficients $a_\tau(z)$ and Difference Operator $\mathcal{D}_1$ -/

section Definitions

/-- Rational coefficient $a_\tau(z) \in \mathrm{RatFuncn}\, 2$ of the first $AG_2$ difference
operator $\mathcal{D}_1$ for shifts $\tau \in 2G_2$ (and `0` outside $2G_2$). -/
noncomputable def ag2FirstCoeff (ω : ℂ) (m : ℕ) (τ : Fin 2 → ℂ) : RatFuncn 2 := by
  classical
  let u : Fin 2 → ℂ := (1 / 2 : ℂ) • τ
  exact if u ∈ g2ShortRoots ω then
    algebraMap ℂ (RatFuncn 2) 3 *
      (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
          ratLinFactor γ (-(3 * (m : ℂ)) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ) *
          ratLinFactor γ ((3 * (m : ℂ) - 1) * bilinPair γ γ) (bilinPair γ γ)) *
      (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
      (ratLinFactor u ((3 * (m : ℂ) + 2) * bilinPair u u) 0 *
        ratLinFactor u (3 * (m : ℂ) * bilinPair u u) (-bilinPair u u))
  else if u ∈ g2LongRoots ω then
    (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 3),
      ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
        ratLinFactor γ ((3 * (m : ℂ) + 1) * bilinPair γ γ) (-bilinPair γ γ) *
        ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ)) *
      (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
      (ratLinFactor u ((m : ℂ) * bilinPair u u) 0 *
        ratLinFactor u ((m : ℂ) * bilinPair u u) (-bilinPair u u))
  else 0

/-- First bispectral dual difference operator $\mathcal{D}_1 = \sum_{\tau \in 2G_2} a_\tau(z)
(T_\tau - 1)$ for the configuration $AG_2$. -/
noncomputable def ag2FirstDualOp (ω : ℂ) (m : ℕ) : RationalShiftOp 2 :=
  diffOp (twoG2Shifts ω) (ag2FirstCoeff ω m)

/-- Definitional expansion of `ag2FirstDualOp`. -/
theorem ag2FirstDualOp_def (ω : ℂ) (m : ℕ) :
    ag2FirstDualOp ω m = diffOp (twoG2Shifts ω) (ag2FirstCoeff ω m) := by rfl

private lemma half_smul_two_smul (u : Fin 2 → ℂ) : (1 / 2 : ℂ) • ((2 : ℂ) • u) = u := by
  rw [smul_smul]; norm_num

/-- Formula for `ag2FirstCoeff ω m ((2 : ℂ) • u)` when `u ∈ g2ShortRoots ω`. -/
theorem ag2FirstCoeff_of_mem_g2ShortRoots {ω : ℂ} (m : ℕ) {u : Fin 2 → ℂ}
    (hu : u ∈ g2ShortRoots ω) :
    ag2FirstCoeff ω m ((2 : ℂ) • u) =
      algebraMap ℂ (RatFuncn 2) 3 *
        (∏ γ ∈ (by
          classical
          exact (g2ShortRoots ω).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • u) (coroot ((2 : ℂ) • γ)) = 1)),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ (-(3 * (m : ℂ)) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ) *
            ratLinFactor γ ((3 * (m : ℂ) - 1) * bilinPair γ γ) (bilinPair γ γ)) *
        (∏ γ ∈ (by
          classical
          exact (g2LongRoots ω).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • u) (coroot ((2 : ℂ) • γ)) = 1)),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
        (ratLinFactor u ((3 * (m : ℂ) + 2) * bilinPair u u) 0 *
          ratLinFactor u (3 * (m : ℂ) * bilinPair u u) (-bilinPair u u)) := by
  classical
  unfold ag2FirstCoeff
  simp only [half_smul_two_smul, hu, ↓reduceIte]

/-- Formula for `ag2FirstCoeff ω m ((2 : ℂ) • u)` when `u ∈ g2LongRoots ω` and `ω ≠ 0`. -/
theorem ag2FirstCoeff_of_mem_g2LongRoots {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) {u : Fin 2 → ℂ}
    (hu : u ∈ g2LongRoots ω) :
    ag2FirstCoeff ω m ((2 : ℂ) • u) =
      (∏ γ ∈ (by
        classical
        exact (g2ShortRoots ω).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • u) (coroot ((2 : ℂ) • γ)) = 3)),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ ((3 * (m : ℂ) + 1) * bilinPair γ γ) (-bilinPair γ γ) *
            ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ)) *
        (∏ γ ∈ (by
          classical
          exact (g2LongRoots ω).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • u) (coroot ((2 : ℂ) • γ)) = 1)),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
        (ratLinFactor u ((m : ℂ) * bilinPair u u) 0 *
          ratLinFactor u ((m : ℂ) * bilinPair u u) (-bilinPair u u)) := by
  have hnotS : u ∉ g2ShortRoots ω :=
    Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots hω) hu
  classical
  unfold ag2FirstCoeff
  simp only [half_smul_two_smul, hnotS, hu, ↓reduceIte]

/-- `ag2FirstCoeff ω m τ = 0` outside `twoG2Shifts ω`. -/
theorem ag2FirstCoeff_of_notMem (ω : ℂ) (m : ℕ) {τ : Fin 2 → ℂ} (hτ : τ ∉ twoG2Shifts ω) :
    ag2FirstCoeff ω m τ = 0 := by
  classical
  have hnotG : (1 / 2 : ℂ) • τ ∉ g2Roots ω := fun hu ↦ hτ (mem_twoG2Shifts.mpr
    ⟨(1 / 2 : ℂ) • τ, hu, by rw [smul_smul]; norm_num⟩)
  rw [mem_g2Roots, not_or] at hnotG
  unfold ag2FirstCoeff
  simp only [hnotG.1, hnotG.2, ↓reduceIte]

/-- Explicit product formula for $a_{2\beta_j}(z)$ (`j : Fin 3`). -/
theorem ag2FirstCoeff_two_smul_ag2Beta (ω : ℂ) (m : ℕ) (j : Fin 3) :
    ag2FirstCoeff ω m ((2 : ℂ) • ag2Beta ω j) =
      algebraMap ℂ (RatFuncn 2) 3 *
        (∏ γ ∈ (by
          classical
          exact (g2ShortRoots ω).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω j) (coroot ((2 : ℂ) • γ)) = 1)),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ (-(3 * (m : ℂ)) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ) *
            ratLinFactor γ ((3 * (m : ℂ) - 1) * bilinPair γ γ) (bilinPair γ γ)) *
        (∏ γ ∈ (by
          classical
          exact (g2LongRoots ω).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω j) (coroot ((2 : ℂ) • γ)) = 1)),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
        (ratLinFactor (ag2Beta ω j)
            ((3 * (m : ℂ) + 2) * bilinPair (ag2Beta ω j) (ag2Beta ω j)) 0 *
          ratLinFactor (ag2Beta ω j)
            (3 * (m : ℂ) * bilinPair (ag2Beta ω j) (ag2Beta ω j))
            (-bilinPair (ag2Beta ω j) (ag2Beta ω j))) :=
  ag2FirstCoeff_of_mem_g2ShortRoots m (mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩)

/-- Explicit product formula for $a_{-2\beta_j}(z)$ (`j : Fin 3`). -/
theorem ag2FirstCoeff_neg_two_smul_ag2Beta (ω : ℂ) (m : ℕ) (j : Fin 3) :
    ag2FirstCoeff ω m (-((2 : ℂ) • ag2Beta ω j)) =
      algebraMap ℂ (RatFuncn 2) 3 *
        (∏ γ ∈ (by
          classical
          exact (g2ShortRoots ω).filter
            (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Beta ω j)) (coroot ((2 : ℂ) • γ)) = 1)),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ (-(3 * (m : ℂ)) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ) *
            ratLinFactor γ ((3 * (m : ℂ) - 1) * bilinPair γ γ) (bilinPair γ γ)) *
        (∏ γ ∈ (by
          classical
          exact (g2LongRoots ω).filter
            (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Beta ω j)) (coroot ((2 : ℂ) • γ)) = 1)),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
        (ratLinFactor (-ag2Beta ω j)
            ((3 * (m : ℂ) + 2) * bilinPair (ag2Beta ω j) (ag2Beta ω j)) 0 *
          ratLinFactor (-ag2Beta ω j)
            (3 * (m : ℂ) * bilinPair (ag2Beta ω j) (ag2Beta ω j))
            (-bilinPair (ag2Beta ω j) (ag2Beta ω j))) := by
  have h := ag2FirstCoeff_of_mem_g2ShortRoots (ω := ω) m (u := -ag2Beta ω j)
    (mem_g2ShortRoots.mpr ⟨j, Or.inr rfl⟩)
  rw [smul_neg] at h
  simpa only [bilinPair_neg_left, bilinPair_neg_right, neg_neg] using h

/-- Explicit product formula for $a_{2\alpha_j}(z)$ (`j : Fin 3`, `ω ≠ 0`). -/
theorem ag2FirstCoeff_two_smul_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2FirstCoeff ω m ((2 : ℂ) • ag2Alpha ω j) =
      (∏ γ ∈ (by
        classical
        exact (g2ShortRoots ω).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω j) (coroot ((2 : ℂ) • γ)) = 3)),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ ((3 * (m : ℂ) + 1) * bilinPair γ γ) (-bilinPair γ γ) *
            ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ)) *
        (∏ γ ∈ (by
          classical
          exact (g2LongRoots ω).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω j) (coroot ((2 : ℂ) • γ)) = 1)),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
        (ratLinFactor (ag2Alpha ω j)
            ((m : ℂ) * bilinPair (ag2Alpha ω j) (ag2Alpha ω j)) 0 *
          ratLinFactor (ag2Alpha ω j)
            ((m : ℂ) * bilinPair (ag2Alpha ω j) (ag2Alpha ω j))
            (-bilinPair (ag2Alpha ω j) (ag2Alpha ω j))) :=
  ag2FirstCoeff_of_mem_g2LongRoots hω m (mem_g2LongRoots.mpr ⟨j, Or.inl rfl⟩)

/-- Explicit product formula for $a_{-2\alpha_j}(z)$ (`j : Fin 3`, `ω ≠ 0`). -/
theorem ag2FirstCoeff_neg_two_smul_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2FirstCoeff ω m (-((2 : ℂ) • ag2Alpha ω j)) =
      (∏ γ ∈ (by
        classical
        exact (g2ShortRoots ω).filter
            (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Alpha ω j)) (coroot ((2 : ℂ) • γ)) = 3)),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ ((3 * (m : ℂ) + 1) * bilinPair γ γ) (-bilinPair γ γ) *
            ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ)) *
        (∏ γ ∈ (by
          classical
          exact (g2LongRoots ω).filter
            (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Alpha ω j)) (coroot ((2 : ℂ) • γ)) = 1)),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
        (ratLinFactor (-ag2Alpha ω j)
            ((m : ℂ) * bilinPair (ag2Alpha ω j) (ag2Alpha ω j)) 0 *
          ratLinFactor (-ag2Alpha ω j)
            ((m : ℂ) * bilinPair (ag2Alpha ω j) (ag2Alpha ω j))
            (-bilinPair (ag2Alpha ω j) (ag2Alpha ω j))) := by
  have h := ag2FirstCoeff_of_mem_g2LongRoots hω m (u := -ag2Alpha ω j)
    (mem_g2LongRoots.mpr ⟨j, Or.inr rfl⟩)
  rw [smul_neg] at h
  simpa only [bilinPair_neg_left, bilinPair_neg_right, neg_neg] using h

end Definitions

/-! ### 2. $G_2$ Weyl Group Symmetry and Degree-Zero Condition $(D_1)$ -/

section SymmetryAndDegree

/-- For any `cfg : RootConfig 2` with `cfg.roots ⊆ ag2Roots ω`, `ag2FirstCoeff ω m` is
equivariant under `weylGroup cfg` (`w (a_τ) = a_{w τ}`) for all `m : ℕ` and `τ : Fin 2 → ℂ`. -/
theorem ratMapLinearEquiv_ag2FirstCoeff_of_subset {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    {cfg : RootConfig 2} (hsub : cfg.roots ⊆ ag2Roots ω)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv w (ag2FirstCoeff ω m τ) = ag2FirstCoeff ω m (w τ) := by
  classical
  have hbil := bilinPair_weylGroup hw
  have hS_iff : ∀ v, w v ∈ g2ShortRoots ω ↔ v ∈ g2ShortRoots ω := fun _ ↦
    weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub hw
  have hL_iff : ∀ v, w v ∈ g2LongRoots ω ↔ v ∈ g2LongRoots ω := fun _ ↦
    weylGroup_mem_g2LongRoots_iff_of_subset hω hsub hw
  have hcor : ∀ γ, bilinPair (w τ) (coroot ((2 : ℂ) • w γ)) =
      bilinPair τ (coroot ((2 : ℂ) • γ)) := fun γ ↦ by
    rw [← map_smul, coroot_weylGroup hw, hbil]
  have hprod_S : ∀ (c : ℂ) (F : (Fin 2 → ℂ) → RatFuncn 2),
      (∀ γ, ratMapLinearEquiv w (F γ) = F (w γ)) →
      ratMapLinearEquiv w
        (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = c), F γ) =
      ∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair (w τ) (coroot ((2 : ℂ) • γ)) = c),
        F γ := by
    intro c F hF
    rw [map_prod]
    refine Finset.prod_nbij' (fun γ ↦ w γ) (fun γ ↦ w⁻¹ γ)
      (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
      (fun γ _ ↦ w.symm_apply_apply γ) (fun γ _ ↦ w.apply_symm_apply γ)
      (fun γ _ ↦ hF γ)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_filter.mpr ⟨(hS_iff γ).mpr h1, by rw [hcor, h2]⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
      have hw1 : w⁻¹ γ ∈ g2ShortRoots ω :=
        (weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub (inv_mem hw)).mpr h1
      refine Finset.mem_filter.mpr ⟨hw1, ?_⟩
      have hc := hcor (w⁻¹ γ)
      rw [show w (w⁻¹ γ) = γ from w.apply_symm_apply γ] at hc
      rwa [← hc]
  have hprod_L : ∀ (c : ℂ) (F : (Fin 2 → ℂ) → RatFuncn 2),
      (∀ γ, ratMapLinearEquiv w (F γ) = F (w γ)) →
      ratMapLinearEquiv w
        (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = c), F γ) =
      ∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair (w τ) (coroot ((2 : ℂ) • γ)) = c),
        F γ := by
    intro c F hF
    rw [map_prod]
    refine Finset.prod_nbij' (fun γ ↦ w γ) (fun γ ↦ w⁻¹ γ)
      (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
      (fun γ _ ↦ w.symm_apply_apply γ) (fun γ _ ↦ w.apply_symm_apply γ)
      (fun γ _ ↦ hF γ)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_filter.mpr ⟨(hL_iff γ).mpr h1, by rw [hcor, h2]⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
      have hw1 : w⁻¹ γ ∈ g2LongRoots ω :=
        (weylGroup_mem_g2LongRoots_iff_of_subset hω hsub (inv_mem hw)).mpr h1
      refine Finset.mem_filter.mpr ⟨hw1, ?_⟩
      have hc := hcor (w⁻¹ γ)
      rw [show w (w⁻¹ γ) = γ from w.apply_symm_apply γ] at hc
      rwa [← hc]
  unfold ag2FirstCoeff
  dsimp only
  have hmemS : (1 / 2 : ℂ) • w τ ∈ g2ShortRoots ω ↔ (1 / 2 : ℂ) • τ ∈ g2ShortRoots ω := by
    rw [← map_smul w (1 / 2 : ℂ) τ, hS_iff]
  have hmemL : (1 / 2 : ℂ) • w τ ∈ g2LongRoots ω ↔ (1 / 2 : ℂ) • τ ∈ g2LongRoots ω := by
    rw [← map_smul w (1 / 2 : ℂ) τ, hL_iff]
  by_cases hS : (1 / 2 : ℂ) • τ ∈ g2ShortRoots ω
  · have hwS : (1 / 2 : ℂ) • w τ ∈ g2ShortRoots ω := hmemS.mpr hS
    simp only [hS, hwS, ↓reduceIte, map_mul, AlgEquiv.commutes]
    congr 1
    · congr 1
      · congr 1
        exact hprod_S 1 _ fun γ ↦ by
          simp only [map_mul, ratMapLinearEquiv_ratLinFactor hbil, hbil]
      · exact hprod_L 1 _ fun γ ↦ by
          simp only [ratMapLinearEquiv_ratLinFactor hbil, hbil]
    · rw [← map_smul w (1 / 2 : ℂ) τ]
      simp only [ratMapLinearEquiv_ratLinFactor hbil, hbil]
  · have hwS : (1 / 2 : ℂ) • w τ ∉ g2ShortRoots ω := mt hmemS.mp hS
    by_cases hL : (1 / 2 : ℂ) • τ ∈ g2LongRoots ω
    · have hwL : (1 / 2 : ℂ) • w τ ∈ g2LongRoots ω := hmemL.mpr hL
      simp only [hS, hwS, hL, hwL, ↓reduceIte, map_mul]
      congr 1
      · congr 1
        · exact hprod_S 3 _ fun γ ↦ by
            simp only [map_mul, ratMapLinearEquiv_ratLinFactor hbil, hbil]
        · exact hprod_L 1 _ fun γ ↦ by
            simp only [ratMapLinearEquiv_ratLinFactor hbil, hbil]
      · rw [← map_smul w (1 / 2 : ℂ) τ]
        simp only [ratMapLinearEquiv_ratLinFactor hbil, hbil]
    · have hwL : (1 / 2 : ℂ) • w τ ∉ g2LongRoots ω := mt hmemL.mp hL
      simp only [hS, hwS, hL, hwL, ↓reduceIte, map_zero]

/-- $G_2$ Weyl symmetry $w a_\tau = a_{w\tau}$ of `ag2FirstCoeff ω m` under
`weylGroup (ag2Config ω hω m hm)`. -/
theorem ratMapLinearEquiv_ag2FirstCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup (ag2Config ω hω m hm))
    (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv w (ag2FirstCoeff ω m τ) = ag2FirstCoeff ω m (w τ) :=
  ratMapLinearEquiv_ag2FirstCoeff_of_subset hω m (by simp) hw τ

/-- Condition $(D_3)$ (`SatisfiesSymmetryCond`) for `ag2FirstCoeff ω m`. -/
theorem satisfiesSymmetryCond_ag2FirstCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    SatisfiesSymmetryCond (ag2Config ω hω m hm) (twoG2Shifts ω) (ag2FirstCoeff ω m) :=
  fun _ hw τ _ ↦ ratMapLinearEquiv_ag2FirstCoeff hω m hm hw τ

private lemma ne_zero_of_mem_g2ShortRoots {ω : ℂ} (hω : ω ≠ 0) {γ : Fin 2 → ℂ}
    (hγ : γ ∈ g2ShortRoots ω) : γ ≠ 0 := by
  apply ne_zero_of_bilinPair_self_ne_zero
  rw [bilinPair_self_of_mem_g2ShortRoots hγ]
  exact pow_ne_zero 2 hω

private lemma ne_zero_of_mem_g2LongRoots {ω : ℂ} (hω : ω ≠ 0) {γ : Fin 2 → ℂ}
    (hγ : γ ∈ g2LongRoots ω) : γ ≠ 0 := by
  apply ne_zero_of_bilinPair_self_ne_zero
  rw [bilinPair_self_of_mem_g2LongRoots hγ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)

/-- Every coefficient `ag2FirstCoeff ω m τ` with `τ ∈ twoG2Shifts ω` (`ω ≠ 0`) has total degree
`0`. -/
theorem ratFuncDeg_ag2FirstCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) {τ : Fin 2 → ℂ}
    (hτ : τ ∈ twoG2Shifts ω) : ratFuncDeg (ag2FirstCoeff ω m τ) = 0 := by
  classical
  obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
  rcases mem_g2Roots.mp hu with huL | huS
  · rw [ag2FirstCoeff_of_mem_g2LongRoots hω m huL]
    have hu0 := ne_zero_of_mem_g2LongRoots hω huL
    rw [ratFuncDeg_mul, ratFuncDeg_mul, ratFuncDeg_mul,
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦ by
        have hγ0 := ne_zero_of_mem_g2ShortRoots hω (Finset.mem_filter.mp hγ).1
        rw [ratFuncDeg_mul, ratFuncDeg_mul, ratFuncDeg_ratLinFactor hγ0,
          ratFuncDeg_ratLinFactor hγ0, ratFuncDeg_ratLinFactor hγ0]; simp,
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦
        ratFuncDeg_ratLinFactor (ne_zero_of_mem_g2LongRoots hω (Finset.mem_filter.mp hγ).1) _ _,
      ratFuncDeg_ratLinFactor hu0, ratFuncDeg_ratLinFactor hu0]
    simp
  · rw [ag2FirstCoeff_of_mem_g2ShortRoots m huS]
    have hu0 := ne_zero_of_mem_g2ShortRoots hω huS
    rw [ratFuncDeg_mul, ratFuncDeg_mul, ratFuncDeg_mul, ratFuncDeg_mul,
      ratFuncDeg_algebraMap_C_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0),
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦ by
        have hγ0 := ne_zero_of_mem_g2ShortRoots hω (Finset.mem_filter.mp hγ).1
        rw [ratFuncDeg_mul, ratFuncDeg_mul, ratFuncDeg_ratLinFactor hγ0,
          ratFuncDeg_ratLinFactor hγ0, ratFuncDeg_ratLinFactor hγ0]; simp,
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦
        ratFuncDeg_ratLinFactor (ne_zero_of_mem_g2LongRoots hω (Finset.mem_filter.mp hγ).1) _ _,
      ratFuncDeg_ratLinFactor hu0, ratFuncDeg_ratLinFactor hu0]
    simp

/-- Condition $(D_1)$ (`SatisfiesDegreeZeroCond`) for `ag2FirstCoeff ω m`. -/
theorem satisfiesDegreeZeroCond_ag2FirstCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    SatisfiesDegreeZeroCond (twoG2Shifts ω) (ag2FirstCoeff ω m) :=
  fun _ hτ ↦ ratFuncDeg_ag2FirstCoeff hω m hτ

end SymmetryAndDegree

/-! ### 3. Orbit-Representative Factor Lists and Singularity Condition $(D_2)$ -/

section SingularityCond

/-- Short roots $\gamma \in W\beta_1$ satisfying $\langle 2\beta_1, (2\gamma)^\vee \rangle = 1$
are precisely $\{\beta_2, -\beta_3\}$. -/
theorem filter_g2ShortRoots_two_smul_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2ShortRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 1) =
      {ag2Beta ω 1, -ag2Beta ω 2} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2ShortRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i
      · simp only [Fin.zero_eta, bilinPair_ag2Beta_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
      · exact Or.inl rfl
      · simp only [Fin.reduceFinMk, bilinPair_ag2Beta_zero_two, bilinPair_ag2Beta_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
    · fin_cases i
      · simp only [Fin.zero_eta, bilinPair_neg_right, bilinPair_neg_left,
          bilinPair_ag2Beta_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
      · simp only [Fin.mk_one, bilinPair_neg_right, bilinPair_neg_left,
          bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨1, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]; field_simp [hsq]
    · refine ⟨⟨2, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_right, bilinPair_neg_left, bilinPair_ag2Beta_zero_two,
        bilinPair_ag2Beta_self]
      field_simp [hsq]

/-- Long roots $\gamma \in W\alpha_1$ satisfying $\langle 2\beta_1, (2\gamma)^\vee \rangle = 1$
are precisely $\{-\alpha_2, \alpha_3\}$. -/
theorem filter_g2LongRoots_two_smul_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2LongRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 1) =
      {-ag2Alpha ω 1, ag2Alpha ω 2} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2LongRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i
      · simp only [Fin.zero_eta, bilinPair_ag2Beta_ag2Alpha_same, mul_zero, zero_div] at hc
        exact absurd hc zero_ne_one
      · simp only [Fin.mk_one, bilinPair_comm (ag2Beta ω 0), bilinPair_ag2Alpha_one_ag2Beta_zero,
          bilinPair_ag2Alpha_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
      · exact Or.inr rfl
    · fin_cases i
      · simp only [Fin.zero_eta, bilinPair_neg_right, bilinPair_ag2Beta_ag2Alpha_same, neg_zero,
          mul_zero, zero_div] at hc
        exact absurd hc zero_ne_one
      · exact Or.inl rfl
      · simp only [Fin.reduceFinMk, bilinPair_neg_right, bilinPair_neg_left,
          bilinPair_comm (ag2Beta ω 0), bilinPair_ag2Alpha_two_ag2Beta_zero,
          bilinPair_ag2Alpha_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
  · rintro (rfl | rfl)
    · refine ⟨⟨1, Or.inr rfl⟩, ?_⟩
      simp only [bilinPair_neg_right, bilinPair_neg_left, bilinPair_comm (ag2Beta ω 0),
        bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_self]
      field_simp [hsq]
    · refine ⟨⟨2, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_comm (ag2Beta ω 0), bilinPair_ag2Alpha_two_ag2Beta_zero,
        bilinPair_ag2Alpha_self]
      field_simp [hsq]

/-- Short roots $\gamma \in W\beta_1$ satisfying $\langle 2\alpha_1, (2\gamma)^\vee \rangle = 3$
are precisely $\{\beta_2, \beta_3\}$. -/
theorem filter_g2ShortRoots_two_smul_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • γ)) = 3)] :
    (g2ShortRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • γ)) = 3) =
      {ag2Beta ω 1, ag2Beta ω 2} := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2ShortRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i
      · simp only [Fin.zero_eta, bilinPair_ag2Alpha_ag2Beta_same, mul_zero, zero_div] at hc
        norm_num at hc
      · exact Or.inl rfl
      · exact Or.inr rfl
    · fin_cases i
      · simp only [Fin.zero_eta, bilinPair_neg_right, bilinPair_ag2Alpha_ag2Beta_same, neg_zero,
          mul_zero, zero_div] at hc
        norm_num at hc
      · simp only [Fin.mk_one, bilinPair_neg_right, bilinPair_neg_left,
          bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Beta_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
      · simp only [Fin.reduceFinMk, bilinPair_neg_right, bilinPair_neg_left,
          bilinPair_ag2Alpha_zero_ag2Beta_two, bilinPair_ag2Beta_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
  · rintro (rfl | rfl)
    · refine ⟨⟨1, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Beta_self]; field_simp [hsq]
    · refine ⟨⟨2, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_ag2Alpha_zero_ag2Beta_two, bilinPair_ag2Beta_self]; field_simp [hsq]

/-- Long roots $\gamma \in W\alpha_1$ satisfying $\langle 2\alpha_1, (2\gamma)^\vee \rangle = 1$
are precisely $\{\alpha_2, \alpha_3\}$. -/
theorem filter_g2LongRoots_two_smul_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0)
    [DecidablePred (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • γ)) = 1)] :
    (g2LongRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • γ)) = 1) =
      {ag2Alpha ω 1, ag2Alpha ω 2} := by
  classical
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  ext γ
  simp only [Finset.mem_filter, mem_g2LongRoots, Finset.mem_insert, Finset.mem_singleton,
    bilinPair_coroot_two_smul, bilinPair_smul_left]
  constructor
  · rintro ⟨⟨i, rfl | rfl⟩, hc⟩
    · fin_cases i
      · simp only [Fin.zero_eta, bilinPair_ag2Alpha_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
      · exact Or.inl rfl
      · exact Or.inr rfl
    · fin_cases i
      · simp only [Fin.zero_eta, bilinPair_neg_right, bilinPair_neg_left,
          bilinPair_ag2Alpha_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
      · simp only [Fin.mk_one, bilinPair_neg_right, bilinPair_neg_left,
          bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
      · simp only [Fin.reduceFinMk, bilinPair_neg_right, bilinPair_neg_left,
          bilinPair_ag2Alpha_zero_two, bilinPair_ag2Alpha_self] at hc
        exfalso; field_simp [hsq] at hc; norm_num at hc
  · rintro (rfl | rfl)
    · refine ⟨⟨1, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]; field_simp [hsq]
    · refine ⟨⟨2, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_ag2Alpha_zero_two, bilinPair_ag2Alpha_self]; field_simp [hsq]

private lemma ratLinFactor_neg_root {n : ℕ} (γ : Fin n → ℂ) (num pole : ℂ) :
    ratLinFactor (-γ) num pole = ratLinFactor γ (-num) (-pole) := by
  have h := ratLinFactor_smul (c := -1) (by norm_num) γ (-num) (-pole)
  simpa using h

private lemma ag2Beta_one_ne_neg_two {ω : ℂ} (hω : ω ≠ 0) :
    ag2Beta ω 1 ≠ -ag2Beta ω 2 := by
  intro h
  have h1 := congrFun h 1
  simp only [ag2Beta_one_one, Pi.neg_apply, ag2Beta_two_one] at h1
  exact mul_ne_zero sqrt3C_ne_zero hω (by linear_combination h1)

private lemma neg_ag2Alpha_one_ne_two {ω : ℂ} (hω : ω ≠ 0) :
    -ag2Alpha ω 1 ≠ ag2Alpha ω 2 := by
  intro h
  have h1 := congrFun h 1
  simp only [Pi.neg_apply, ag2Alpha_one_one, ag2Alpha_two_one] at h1
  exact mul_ne_zero sqrt3C_ne_zero hω (by linear_combination -h1)

/-- Distinct short simple-orbit vectors `ag2Beta ω i` are unequal for `ω ≠ 0`. -/
theorem ag2Beta_ne {ω : ℂ} (hω : ω ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    ag2Beta ω i ≠ ag2Beta ω j :=
  fun h ↦ hij (ag2Beta_injective hω h)

/-- Distinct long simple-orbit vectors `ag2Alpha ω i` are unequal for `ω ≠ 0`. -/
theorem ag2Alpha_ne {ω : ℂ} (hω : ω ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    ag2Alpha ω i ≠ ag2Alpha ω j :=
  fun h ↦ hij (ag2Alpha_injective hω h)

/-- No long root `ag2Alpha ω i` equals a short root `ag2Beta ω j` when `ω ≠ 0`. -/
theorem ag2Alpha_ne_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (i j : Fin 3) :
    ag2Alpha ω i ≠ ag2Beta ω j := by
  intro h
  have hsq := congrArg (fun v ↦ bilinPair v v) h
  rw [bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self] at hsq
  exact pow_ne_zero 2 hω (by linear_combination hsq / 2)

/-- Positive-root factor-list expansion of `ag2FirstCoeff ω m ((2 : ℂ) • ag2Beta ω 0)`. -/
theorem ag2FirstCoeff_two_smul_ag2Beta_zero_eq_listProd {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2FirstCoeff ω m ((2 : ℂ) • ag2Beta ω 0) =
      algebraMap ℂ (RatFuncn 2) 3 *
        ([ (ag2Beta ω 1, (0 : ℤ), (3 * (m : ℤ) + 2 : ℤ)),
           (ag2Beta ω 1, -2, -(3 * (m : ℤ) + 2)),
           (ag2Beta ω 1, 1, 3 * (m : ℤ)),
           (ag2Beta ω 2, 0, -(3 * (m : ℤ) + 2)),
           (ag2Beta ω 2, 2, 3 * (m : ℤ) + 2),
           (ag2Beta ω 2, -1, -(3 * (m : ℤ))),
           (ag2Alpha ω 1, 0, -(m : ℤ)),
           (ag2Alpha ω 2, 0, (m : ℤ)),
           (ag2Beta ω 0, 0, 3 * (m : ℤ) + 2),
           (ag2Beta ω 0, -1, 3 * (m : ℤ) - 1) ].map
          (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
            ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod := by
  rw [ag2FirstCoeff_two_smul_ag2Beta, filter_g2ShortRoots_two_smul_ag2Beta_zero hω,
    filter_g2LongRoots_two_smul_ag2Beta_zero hω,
    Finset.prod_pair (ag2Beta_one_ne_neg_two hω),
    Finset.prod_pair (neg_ag2Alpha_one_ne_two hω)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ratLinFactor_neg_root, bilinPair_neg_left, bilinPair_neg_right]
  push_cast
  simp only [mul_assoc]
  congr 1
  repeat refine congrArg₂ (· * ·) (congrArg₂ (ratLinFactor _) (by ring) (by ring)) ?_
  exact congrArg₂ (ratLinFactor _) (by ring) (by ring)

/-- Positive-root factor-list expansion of `ag2FirstCoeff ω m ((2 : ℂ) • ag2Alpha ω 0)` for all
`m : ℕ` (prior to `m = 1` pole-zero cancellation). -/
theorem ag2FirstCoeff_two_smul_ag2Alpha_zero_eq_listProd {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2FirstCoeff ω m ((2 : ℂ) • ag2Alpha ω 0) =
      ([ (ag2Beta ω 1, (0 : ℤ), (3 * (m : ℤ) + 2 : ℤ)),
         (ag2Beta ω 1, -1, 3 * (m : ℤ)),
         (ag2Beta ω 1, -2, 3 * (m : ℤ) - 2),
         (ag2Beta ω 2, 0, 3 * (m : ℤ) + 2),
         (ag2Beta ω 2, -1, 3 * (m : ℤ)),
         (ag2Beta ω 2, -2, 3 * (m : ℤ) - 2),
         (ag2Alpha ω 1, 0, (m : ℤ)),
         (ag2Alpha ω 2, 0, (m : ℤ)),
         (ag2Alpha ω 0, 0, (m : ℤ)),
         (ag2Alpha ω 0, -1, (m : ℤ) - 1) ].map
        (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
          ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod := by
  rw [ag2FirstCoeff_two_smul_ag2Alpha hω, filter_g2ShortRoots_two_smul_ag2Alpha_zero hω,
    filter_g2LongRoots_two_smul_ag2Alpha_zero hω,
    Finset.prod_pair (ag2Beta_ne hω (by decide)),
    Finset.prod_pair (ag2Alpha_ne hω (by decide))]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  push_cast
  simp only [mul_assoc]
  repeat refine congrArg₂ (· * ·) (congrArg₂ (ratLinFactor _) (by ring) (by ring)) ?_
  exact congrArg₂ (ratLinFactor _) (by ring) (by ring)

/-- Cancelled positive-root factor-list expansion of
`ag2FirstCoeff ω 1 ((2 : ℂ) • ag2Alpha ω 0)`. -/
theorem ag2FirstCoeff_two_smul_ag2Alpha_one_eq_reducedListProd {ω : ℂ} (hω : ω ≠ 0) :
    ag2FirstCoeff ω 1 ((2 : ℂ) • ag2Alpha ω 0) =
      algebraMap ℂ (RatFuncn 2) 1 *
        ([ (ag2Beta ω 1, (0 : ℤ), (5 : ℤ)),
           (ag2Beta ω 1, -1, 3),
           (ag2Beta ω 1, -2, 1),
           (ag2Beta ω 2, 0, 5),
           (ag2Beta ω 2, -1, 3),
           (ag2Beta ω 2, -2, 1),
           (ag2Alpha ω 1, 0, 1),
           (ag2Alpha ω 2, 0, 1),
           (ag2Alpha ω 0, -1, 1) ].map
          (fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
            ((x.2.1 : ℂ) * bilinPair x.1 x.1))).prod := by
  rw [ag2FirstCoeff_two_smul_ag2Alpha_zero_eq_listProd hω 1, map_one, one_mul]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  have hα0 : ag2Alpha ω 0 ≠ 0 :=
    ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Alpha_self_ne_zero hω 0)
  rw [ratLinFactor_eq_div hα0, ratLinFactor_eq_div hα0, ratLinFactor_eq_div hα0]
  have hL0 : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
      (affineLinearForm (ag2Alpha ω 0) 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero hα0 0)
  have ha1 : ((0 : ℤ) : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0) +
      ((((1 : ℕ) : ℤ) - 0 : ℤ) : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0) =
      ((-1 : ℤ) : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0) +
        (((1 - -1 : ℤ) : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0)) := by push_cast; ring
  have ha2 : ((-1 : ℤ) : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0) +
      ((((1 : ℕ) : ℤ) - 1 - -1 : ℤ) : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0) = 0 := by
    push_cast; ring
  have hp0 : ((0 : ℤ) : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0) = 0 := by simp
  rw [ha1, ha2, hp0]; exact div_mul_div_cancel₀ hL0


end SingularityCond

end Papers.arxiv_2204_03677
