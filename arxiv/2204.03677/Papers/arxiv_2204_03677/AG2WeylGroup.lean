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

public import Papers.arxiv_2204_03677.AG2Config
public import Papers.arxiv_2204_03677.WeylSingularitySet
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# $G_2$ Weyl Group Orbits on $AG_2$ and Elementary Rational Linear Factors

This module establishes, under standard Lean axioms, the $G_2$ Weyl group invariance of the $AG_2$
root configuration, root orbits, and shift sets (`2G_2` and `2AG_2`), together with the reusable
algebraic calculus of elementary rational linear factors
`ratLinFactor γ num pole = 1 - num / (⟨γ, z⟩ - pole)` (total degree zero, orthogonal equivariance,
pole structure, hyperplane vanishing, and degree-`(-1)` asymptotic expansion of finite products).

## Main declarations

* `weylGroup_mem_g2LongRoots_iff_of_subset`, `weylGroup_mem_g2ShortRoots_iff_of_subset`,
  `weylGroup_mem_g2Roots_iff_of_subset`, `weylGroup_mem_ag2Roots_iff_of_subset`: invariance of
  $G_2$ and $AG_2$ root subsets under `weylGroup cfg` whenever `cfg.roots ⊆ ag2Roots ω`.
* `isWeylInvariantConfig_ag2Config`, `isWeylInvariantAxiomatics_ag2Config`,
  `isWeylInvariantShifts_twoG2Shifts`, `isWeylInvariantShifts_twoAG2Shifts`: $W$-invariance of
  `ag2Config`, its axiomatics, and the shift finsets `twoG2Shifts` and `twoAG2Shifts`.
* `exists_weylGroup_ag2Alpha_zero`, `exists_weylGroup_ag2Beta_zero`: $W$-orbit transitivity from
  $\alpha_1$ and $\beta_1$ onto `g2LongRoots ω` and `g2ShortRoots ω`.
* `ratLinFactor`, `ratFuncDeg_ratLinFactor`, `ratFuncDeg_prod_of_eq_zero`,
  `ratMapLinearEquiv_ratLinFactor`, `isRegularAtHyperplane_ratLinFactor_of_not_dvd`,
  `ratFuncDeg_ratLinFactor_sub_inv`, `exists_prod_eq_one_add_sum_add_rem`: elementary rational
  factors $1 - \mathrm{num} / (\langle \gamma, z \rangle - \mathrm{pole})$ and their degree,
  symmetry, regularity, and $z^{-1}$ product expansion.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

* Sections 4–7 $G_2$ Weyl-invariance and rational-factor structure (lines 738–778, 916–930,
  1063–1132, 1254–1276): `isWeylInvariantConfig_ag2Config`, `ratLinFactor`,
  `exists_prod_eq_one_add_sum_add_rem`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03677

/-! ### 1. $G_2$ Weyl Group Invariance and Root Orbits -/

section AG2WeylInvariance

private def invSubgroupOfSet {n : ℕ} (S : Finset (Fin n → ℂ)) :
    Subgroup ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) where
  carrier := {w | ∀ v, v ∈ S ↔ w v ∈ S}
  mul_mem' {w₁ w₂} hw₁ hw₂ v := (hw₂ v).trans (hw₁ (w₂ v))
  one_mem' _ := Iff.rfl
  inv_mem' {w} hw v := by
    have h := hw (w⁻¹ v)
    simpa using h.symm

private def invSubgroupOfMult (ω : ℂ) (m : ℕ) :
    Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) where
  carrier := {u | ∀ x, ag2Mult ω m (u x) = ag2Mult ω m x}
  mul_mem' {u₁ u₂} h₁ h₂ x := (h₁ (u₂ x)).trans (h₂ x)
  one_mem' _ := rfl
  inv_mem' {u} hu x := by simpa using (hu (u⁻¹ x)).symm

private lemma weylGroup_mem_finset_iff {n : ℕ} {cfg : RootConfig n} {S : Finset (Fin n → ℂ)}
    (hrefl : ∀ α ∈ cfg.roots, ∀ v ∈ S, orthoReflect α v ∈ S)
    {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hw : w ∈ weylGroup cfg) {v : Fin n → ℂ} :
    w v ∈ S ↔ v ∈ S := by
  have hle : weylGroup cfg ≤ invSubgroupOfSet S := by
    rw [weylGroup_def, Subgroup.closure_le]
    rintro _ ⟨α, hα_mem, hα_ni, rfl⟩ u
    refine ⟨fun hu ↦ by simpa [orthoReflectEquiv_apply] using hrefl α hα_mem u hu, fun hu ↦ ?_⟩
    have h := hrefl α hα_mem (orthoReflect α u) (by simpa [orthoReflectEquiv_apply] using hu)
    rwa [orthoReflect_orthoReflect hα_ni] at h
  exact (hle hw v).symm

/-- For any `cfg : RootConfig 2` with `cfg.roots ⊆ ag2Roots ω`, `weylGroup cfg` preserves
`g2LongRoots ω`. -/
theorem weylGroup_mem_g2LongRoots_iff_of_subset {ω : ℂ} (hω : ω ≠ 0) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw : w ∈ weylGroup cfg) {v : Fin 2 → ℂ} :
    w v ∈ g2LongRoots ω ↔ v ∈ g2LongRoots ω :=
  weylGroup_mem_finset_iff (fun _ hα _ hv ↦ orthoReflect_mem_g2LongRoots hω (hsub hα) hv) hw

/-- For any `cfg : RootConfig 2` with `cfg.roots ⊆ ag2Roots ω`, `weylGroup cfg` preserves
`g2ShortRoots ω`. -/
theorem weylGroup_mem_g2ShortRoots_iff_of_subset {ω : ℂ} (hω : ω ≠ 0) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw : w ∈ weylGroup cfg) {v : Fin 2 → ℂ} :
    w v ∈ g2ShortRoots ω ↔ v ∈ g2ShortRoots ω :=
  weylGroup_mem_finset_iff (fun _ hα _ hv ↦ orthoReflect_mem_g2ShortRoots hω (hsub hα) hv) hw

/-- For any `cfg : RootConfig 2` with `cfg.roots ⊆ ag2Roots ω`, `weylGroup cfg` preserves
`g2Roots ω`. -/
theorem weylGroup_mem_g2Roots_iff_of_subset {ω : ℂ} (hω : ω ≠ 0) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw : w ∈ weylGroup cfg) {v : Fin 2 → ℂ} :
    w v ∈ g2Roots ω ↔ v ∈ g2Roots ω := by
  rw [mem_g2Roots, mem_g2Roots, weylGroup_mem_g2LongRoots_iff_of_subset hω hsub hw,
    weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub hw]

/-- For any `cfg : RootConfig 2` with `cfg.roots ⊆ ag2Roots ω`, `weylGroup cfg` preserves
`ag2Roots ω`. -/
theorem weylGroup_mem_ag2Roots_iff_of_subset {ω : ℂ} (hω : ω ≠ 0) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw : w ∈ weylGroup cfg) {v : Fin 2 → ℂ} :
    w v ∈ ag2Roots ω ↔ v ∈ ag2Roots ω :=
  weylGroup_mem_finset_iff (fun _ hα _ hv ↦ orthoReflect_mem_ag2Roots hω (hsub hα) hv) hw

/-- For any `cfg : RootConfig 2` with `cfg.roots ⊆ ag2Roots ω`, `ag2Mult ω m` is invariant under
`weylGroup cfg`. -/
theorem ag2Mult_weylGroup_of_subset {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw : w ∈ weylGroup cfg) (v : Fin 2 → ℂ) :
    ag2Mult ω m (w v) = ag2Mult ω m v := by
  have hle : weylGroup cfg ≤ invSubgroupOfMult ω m := by
    rw [weylGroup_def, Subgroup.closure_le]
    rintro _ ⟨α, hα_mem, _, rfl⟩ x
    simpa [orthoReflectEquiv_apply] using ag2Mult_orthoReflect hω (hsub hα_mem) m x
  exact hle hw v

/-- `ag2Config ω hω m hm` satisfies `IsWeylInvariantConfig`. -/
theorem isWeylInvariantConfig_ag2Config {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    IsWeylInvariantConfig (ag2Config ω hω m hm) := by
  have hsub : (ag2Config ω hω m hm).roots ⊆ ag2Roots ω := by simp
  refine ⟨fun w hw α hα ↦ ?_, fun w hw α _ ↦ ?_⟩
  · rw [ag2Config_roots] at hα ⊢
    exact (weylGroup_mem_ag2Roots_iff_of_subset hω hsub hw).mpr hα
  · simp only [ag2Config_mult]
    exact ag2Mult_weylGroup_of_subset hω m hsub hw α

/-- `(ag2Config ω hω m hm).axiomShifts` satisfies `IsWeylInvariantAxiomatics`. -/
theorem isWeylInvariantAxiomatics_ag2Config {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    IsWeylInvariantAxiomatics (ag2Config ω hω m hm) (ag2Config ω hω m hm).axiomShifts :=
  isWeylInvariantAxiomatics_axiomShifts (isWeylInvariantConfig_ag2Config hω m hm)

/-- `twoG2Shifts ω` satisfies `IsWeylInvariantShifts` for any `cfg` with
`cfg.roots ⊆ ag2Roots ω`. -/
theorem isWeylInvariantShifts_twoG2Shifts_of_subset {ω : ℂ} (hω : ω ≠ 0) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) :
    IsWeylInvariantShifts cfg (twoG2Shifts ω) := by
  refine ⟨?_, fun w hw τ hτ ↦ ?_⟩
  · rintro h0
    obtain ⟨u, hu, hu0⟩ := mem_twoG2Shifts.mp h0
    have hu_zero : u = 0 := smul_right_injective (Fin 2 → ℂ) (two_ne_zero' ℂ) (by simpa using hu0)
    subst hu_zero
    rcases mem_g2Roots.mp hu with hL | hS
    · rcases mem_g2LongRoots.mp hL with ⟨i, h | h⟩ <;>
      · apply bilinPair_ag2Alpha_self_ne_zero hω i
        have hp := congrArg (fun x ↦ bilinPair x x) h
        simpa using hp.symm
    · rcases mem_g2ShortRoots.mp hS with ⟨i, h | h⟩ <;>
      · apply bilinPair_ag2Beta_self_ne_zero hω i
        have hp := congrArg (fun x ↦ bilinPair x x) h
        simpa using hp.symm
  · obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
    rw [map_smul]
    exact mem_twoG2Shifts.mpr ⟨w u,
      (weylGroup_mem_g2Roots_iff_of_subset hω hsub hw).mpr hu, rfl⟩

/-- `twoG2Shifts ω` is $W$-invariant under `weylGroup (ag2Config ω hω m hm)`. -/
theorem isWeylInvariantShifts_twoG2Shifts {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    IsWeylInvariantShifts (ag2Config ω hω m hm) (twoG2Shifts ω) :=
  isWeylInvariantShifts_twoG2Shifts_of_subset hω (by simp)

/-- `twoAG2Shifts ω` is $W$-invariant under `weylGroup (ag2Config ω hω m hm)`. -/
theorem isWeylInvariantShifts_twoAG2Shifts {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    IsWeylInvariantShifts (ag2Config ω hω m hm) (twoAG2Shifts ω) := by
  have hsub : (ag2Config ω hω m hm).roots ⊆ ag2Roots ω := by simp
  refine ⟨?_, fun w hw τ hτ ↦ ?_⟩
  · rintro h0
    obtain ⟨u, hu, hu0⟩ := mem_twoAG2Shifts.mp h0
    have hu_zero : u = 0 := smul_right_injective (Fin 2 → ℂ) (two_ne_zero' ℂ) (by simpa using hu0)
    subst hu_zero
    exact (ag2Config ω hω m hm).nonisotropic 0 (by simpa using hu) (by simp)
  · obtain ⟨u, hu, rfl⟩ := mem_twoAG2Shifts.mp hτ
    rw [map_smul]
    exact mem_twoAG2Shifts.mpr ⟨w u,
      (weylGroup_mem_ag2Roots_iff_of_subset hω hsub hw).mpr hu, rfl⟩

private lemma exists_weylGroup_of_foldr_simple {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (gs : List (Fin 2 → ℂ)) (hgs : ∀ g ∈ gs, g = ag2Alpha ω 1 ∨ g = ag2Beta ω 0)
    (v₀ : Fin 2 → ℂ) :
    ∃ w ∈ weylGroup (ag2Config ω hω m hm), w v₀ = gs.foldr orthoReflect v₀ := by
  induction gs with
  | nil => exact ⟨1, one_mem _, rfl⟩
  | cons g tl ih =>
    obtain ⟨w_tl, hw_tl, heq_tl⟩ := ih fun x hx ↦ hgs x (List.mem_cons_of_mem g hx)
    have hg_pos : g ∈ (ag2Config ω hω m hm).posRoots := by
      rw [ag2Config_posRoots]
      rcases hgs g List.mem_cons_self with rfl | rfl
      · exact mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr
          (Or.inl (mem_g2LongPosRoots.mpr ⟨1, rfl⟩))))
      · exact mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr
          (Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩))))
    have hg_ni : bilinPair g g ≠ 0 :=
      (ag2Config ω hω m hm).nonisotropic g ((ag2Config ω hω m hm).posRoots_subset_roots hg_pos)
    let sg := orthoReflectEquiv g hg_ni
    have hsg : sg ∈ weylGroup (ag2Config ω hω m hm) :=
      orthoReflectEquiv_mem_weylGroup_of_mem_posRoots hg_pos
    refine ⟨sg * w_tl, mul_mem hsg hw_tl, ?_⟩
    simp only [List.foldr_cons, mul_apply_eq_comp, ← heq_tl, sg, orthoReflectEquiv_apply]

/-- Every long root `v ∈ g2LongRoots ω` lies in the `weylGroup (ag2Config ω hω m hm)`-orbit of
`ag2Alpha ω 0`. -/
theorem exists_weylGroup_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {v : Fin 2 → ℂ} (hv : v ∈ g2LongRoots ω) :
    ∃ w ∈ weylGroup (ag2Config ω hω m hm), w (ag2Alpha ω 0) = v := by
  obtain ⟨gs, hgs, rfl⟩ := exists_foldr_orthoReflect_ag2Alpha_zero hω hv
  exact exists_weylGroup_of_foldr_simple hω m hm gs hgs (ag2Alpha ω 0)

/-- Every short root `v ∈ g2ShortRoots ω` lies in the `weylGroup (ag2Config ω hω m hm)`-orbit of
`ag2Beta ω 0`. -/
theorem exists_weylGroup_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {v : Fin 2 → ℂ} (hv : v ∈ g2ShortRoots ω) :
    ∃ w ∈ weylGroup (ag2Config ω hω m hm), w (ag2Beta ω 0) = v := by
  obtain ⟨gs, hgs, rfl⟩ := exists_foldr_orthoReflect_ag2Beta_zero hω hv
  exact exists_weylGroup_of_foldr_simple hω m hm gs hgs (ag2Beta ω 0)

end AG2WeylInvariance

/-! ### 2. Elementary Rational Linear Factors `ratLinFactor` -/

section RatLinFactor

/-- Elementary rational linear factor
$1 - \frac{\mathrm{num}}{\langle \gamma, z \rangle - \mathrm{pole}}$ in `RatFuncn n`. -/
noncomputable def ratLinFactor {n : ℕ} (γ : Fin n → ℂ) (num pole : ℂ) : RatFuncn n :=
  1 - algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.C num) /
    algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ pole)

theorem ratLinFactor_def {n : ℕ} (γ : Fin n → ℂ) (num pole : ℂ) :
    ratLinFactor γ num pole =
      1 - algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.C num) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ pole) := by rfl

/-- When `γ ≠ 0`, `totalDegree (affineLinearForm γ a) = 1`. -/
theorem totalDegree_affineLinearForm {n : ℕ} {γ : Fin n → ℂ} (hγ : γ ≠ 0) (a : ℂ) :
    (affineLinearForm γ a).totalDegree = 1 := by
  apply le_antisymm
  · rw [affineLinearForm_def, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_dotLinearForm hγ]
    · simp
  · obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
      by_contra hc; push Not at hc; exact hγ (funext hc)
    by_contra hlt
    have h0 : (affineLinearForm γ a).totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have he1 := congrArg (MvPolynomial.eval (Pi.single i 1)) h0
    have he0 := congrArg (MvPolynomial.eval (0 : Fin n → ℂ)) h0
    simp only [eval_affineLinearForm, bilinPair_single_right, mul_one, bilinPair_zero_right,
      MvPolynomial.eval_C] at he1 he0
    apply hi
    linear_combination he1 - he0

/-- Quotient form `ratLinFactor γ num pole = (⟨γ, z⟩ - (pole + num)) / (⟨γ, z⟩ - pole)` for
`γ ≠ 0`. -/
theorem ratLinFactor_eq_div {n : ℕ} {γ : Fin n → ℂ} (hγ : γ ≠ 0) (num pole : ℂ) :
    ratLinFactor γ num pole =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ (pole + num)) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ pole) := by
  have hden_ne : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm γ pole) ≠ 0 :=
    (map_ne_zero_iff _
      (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n))).mpr
      (affineLinearForm_ne_zero hγ pole)
  rw [ratLinFactor_def, one_sub_div hden_ne]
  congr 1
  rw [← map_sub]
  congr 1
  rw [affineLinearForm_def, affineLinearForm_def, map_add]
  ring

/-- Every `ratLinFactor γ num pole` with `γ ≠ 0` is non-zero in `RatFuncn n`. -/
theorem ratLinFactor_ne_zero {n : ℕ} {γ : Fin n → ℂ} (hγ : γ ≠ 0) (num pole : ℂ) :
    ratLinFactor γ num pole ≠ 0 := by
  rw [ratLinFactor_eq_div hγ]
  exact div_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (affineLinearForm_ne_zero hγ (pole + num)))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (affineLinearForm_ne_zero hγ pole))

/-- Every `ratLinFactor γ num pole` with `γ ≠ 0` has `ratFuncDeg = 0`. -/
theorem ratFuncDeg_ratLinFactor {n : ℕ} {γ : Fin n → ℂ} (hγ : γ ≠ 0) (num pole : ℂ) :
    ratFuncDeg (ratLinFactor γ num pole) = 0 := by
  rw [ratLinFactor_eq_div hγ,
    ratFuncDeg_div (affineLinearForm_ne_zero hγ (pole + num)) (affineLinearForm_ne_zero hγ pole),
    totalDegree_affineLinearForm hγ, totalDegree_affineLinearForm hγ]
  simp

/-- Any finite product of rational functions with `ratFuncDeg = 0` has `ratFuncDeg = 0`. -/
theorem ratFuncDeg_prod_of_eq_zero {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RatFuncn n)
    (h : ∀ i ∈ s, ratFuncDeg (f i) = 0) :
    ratFuncDeg (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ratFuncDeg_mul, h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi), add_zero]

/-- Orthogonal equivariance of `ratLinFactor`. -/
theorem ratMapLinearEquiv_ratLinFactor {n : ℕ} {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hw : ∀ u v : Fin n → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (γ : Fin n → ℂ) (num pole : ℂ) :
    ratMapLinearEquiv w (ratLinFactor γ num pole) = ratLinFactor (w γ) num pole := by
  rw [ratLinFactor_def, map_sub, map_one, map_div₀, ratMapLinearEquiv_algebraMap,
    ratMapLinearEquiv_algebraMap, polyMapLinearEquiv_affineLinearForm hw]
  have hC : polyMapLinearEquiv w (MvPolynomial.C num) = MvPolynomial.C num := by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
  rw [hC, ratLinFactor_def]

/-- Scaling invariance of `ratLinFactor`. -/
theorem ratLinFactor_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (γ : Fin n → ℂ) (num pole : ℂ) :
    ratLinFactor (c • γ) (c * num) (c * pole) = ratLinFactor γ num pole := by
  have haff : affineLinearForm (c • γ) (c * pole) =
      MvPolynomial.C c * affineLinearForm γ pole := by
    rw [affineLinearForm_def, affineLinearForm_def, MvPolynomial.dotLinearForm_smul,
      MvPolynomial.smul_eq_C_mul, mul_sub, ← map_mul]
  have hCc_ne : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.C c) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by simpa using hc)
  have hCn : MvPolynomial.C (c * num) =
      (MvPolynomial.C c : MvPolynomial (Fin n) ℂ) * MvPolynomial.C num :=
    map_mul MvPolynomial.C c num
  rw [ratLinFactor_def, ratLinFactor_def, haff, hCn, map_mul, map_mul,
    mul_div_mul_left _ _ hCc_ne]

/-- Divisibility between two non-constant `affineLinearForm`s reduces to collinearity. -/
theorem affineLinearForm_dvd_affineLinearForm_iff {n : ℕ} {α₁ α₂ : Fin n → ℂ}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {a₁ a₂ : ℂ} :
    affineLinearForm α₁ a₁ ∣ affineLinearForm α₂ a₂ ↔
      ∃ c : ℂ, c ≠ 0 ∧ α₂ = c • α₁ ∧ a₂ = c * a₁ := by
  rw [← associated_affineLinearForm_iff hα₁ hα₂]
  exact ⟨fun hdvd ↦ (prime_affineLinearForm hα₁ a₁).irreducible.associated_of_dvd
    (prime_affineLinearForm hα₂ a₂).irreducible hdvd, Associated.dvd⟩

/-- `ratLinFactor γ num pole` is regular at `(α, a)` whenever `affineLinearForm α a` does not
divide `affineLinearForm γ pole`. -/
theorem isRegularAtHyperplane_ratLinFactor_of_not_dvd {n : ℕ} {α γ : Fin n → ℂ} {a : ℂ}
    (hγ : γ ≠ 0) (num pole : ℂ) (hndvd : ¬ affineLinearForm α a ∣ affineLinearForm γ pole) :
    IsRegularAtHyperplane α a (ratLinFactor γ num pole) := by
  rw [ratLinFactor_eq_div hγ num pole]
  exact isRegularAtHyperplane_of_div _ hndvd

/-- Degree-`(-1)` asymptotic approximation of `ratLinFactor γ num pole`:
`(1 - num / (⟨γ, z⟩ - pole)) - (1 - num / ⟨γ, z⟩)` has `ratFuncDeg ≤ -2`. -/
theorem ratFuncDeg_ratLinFactor_sub_inv {n : ℕ} {γ : Fin n → ℂ} (hγ : γ ≠ 0) (num pole : ℂ) :
    ratFuncDeg (ratLinFactor γ num pole -
      (1 - algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.C num) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.dotLinearForm γ))) ≤
      ((-2 : ℤ) : WithBot ℤ) := by
  set L := MvPolynomial.dotLinearForm γ
  set A := affineLinearForm γ pole
  have hL_ne : L ≠ 0 := by
    have h0 : L = affineLinearForm γ 0 := by simp [L]
    rw [h0]
    exact affineLinearForm_ne_zero hγ 0
  have hA_ne : A ≠ 0 := affineLinearForm_ne_zero hγ pole
  have hmL : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) L ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hL_ne
  have hmA : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) A ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hA_ne
  have hAL_ne : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (A * L) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hmA hmL
  have hdiff : ratLinFactor γ num pole -
      (1 - algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.C num) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) L) =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.C (-num * pole)) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (A * L) := by
    rw [ratLinFactor_def]
    have hAL : A - L = -MvPolynomial.C pole := by
      dsimp only [A, L]; rw [affineLinearForm_def]; ring
    let φ := algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
    apply mul_right_cancel₀ hAL_ne
    rw [div_mul_cancel₀ _ hAL_ne]
    change (1 - φ (MvPolynomial.C num) / φ A - (1 - φ (MvPolynomial.C num) / φ L)) *
        φ (A * L) = φ (MvPolynomial.C (-num * pole))
    calc (1 - φ (MvPolynomial.C num) / φ A - (1 - φ (MvPolynomial.C num) / φ L)) * φ (A * L)
        = (1 - φ (MvPolynomial.C num) / φ A - (1 - φ (MvPolynomial.C num) / φ L)) *
            (φ A * φ L) := by rw [map_mul]
      _ = φ (MvPolynomial.C num) * (φ A - φ L) := by dsimp [φ]; field_simp [hmA, hmL]; ring
      _ = φ (MvPolynomial.C num * (A - L)) := by rw [map_mul, map_sub]
      _ = φ (MvPolynomial.C (-num * pole)) := by
            rw [hAL, mul_neg, ← map_mul, ← map_neg]; congr 2; ring
  rw [hdiff]
  by_cases hnp : -num * pole = 0
  · rw [hnp, map_zero, map_zero, zero_div, ratFuncDeg_zero]; exact bot_le
  · have hC_ne : (MvPolynomial.C (-num * pole) : MvPolynomial (Fin n) ℂ) ≠ 0 := by simpa using hnp
    rw [ratFuncDeg_div hC_ne (mul_ne_zero hA_ne hL_ne),
      MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_mul_of_isDomain hA_ne hL_ne,
      totalDegree_affineLinearForm hγ, MvPolynomial.totalDegree_dotLinearForm hγ]
    simp

/-- Degree-`(-1)` expansion of a finite product: if each factor `F i` satisfies
`F i = 1 + L i + R_i` with `ratFuncDeg (L i) ≤ -1` and `ratFuncDeg R_i ≤ -2`, then
`∏ i ∈ s, F i = 1 + ∑ i ∈ s, L i + R` for some `R` with `ratFuncDeg R ≤ -2`. -/
theorem exists_prod_eq_one_add_sum_add_rem {n : ℕ} {ι : Type*} (s : Finset ι)
    (F L : ι → RatFuncn n)
    (hL : ∀ i ∈ s, ratFuncDeg (L i) ≤ ((-1 : ℤ) : WithBot ℤ))
    (hrem : ∀ i ∈ s, ratFuncDeg (F i - (1 + L i)) ≤ ((-2 : ℤ) : WithBot ℤ)) :
    ∃ R : RatFuncn n, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      ∏ i ∈ s, F i = 1 + (∑ i ∈ s, L i) + R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨R_s, hR_s_deg, hprod_s⟩ := ih
      (fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hrem i (Finset.mem_insert_of_mem hi))
    set R_a := F a - (1 + L a)
    have hR_a_deg : ratFuncDeg R_a ≤ ((-2 : ℤ) : WithBot ℤ) :=
      hrem a (Finset.mem_insert_self a s)
    have hL_a_deg : ratFuncDeg (L a) ≤ ((-1 : ℤ) : WithBot ℤ) :=
      hL a (Finset.mem_insert_self a s)
    set S_s := ∑ i ∈ s, L i
    have hS_s_deg : ratFuncDeg S_s ≤ ((-1 : ℤ) : WithBot ℤ) :=
      ratFuncDeg_finset_sum_le s L _ fun i hi ↦ hL i (Finset.mem_insert_of_mem hi)
    have hFa_eq : F a = 1 + L a + R_a := by dsimp only [R_a]; ring
    let R_new : RatFuncn n := R_s + R_a * (1 + S_s + R_s) + L a * (S_s + R_s)
    refine ⟨R_new, ?_, ?_⟩
    · have h1_deg : ratFuncDeg (1 + S_s + R_s) ≤ 0 := by
        refine (ratFuncDeg_add_le _ _).trans (max_le ?_ (hR_s_deg.trans (by decide)))
        exact (ratFuncDeg_add_le _ _).trans (max_le (by simp) (hS_s_deg.trans (by decide)))
      have hSr_deg : ratFuncDeg (S_s + R_s) ≤ ((-1 : ℤ) : WithBot ℤ) :=
        (ratFuncDeg_add_le _ _).trans (max_le hS_s_deg (hR_s_deg.trans (by decide)))
      have ht2 : ratFuncDeg (R_a * (1 + S_s + R_s)) ≤ ((-2 : ℤ) : WithBot ℤ) := by
        rw [ratFuncDeg_mul]
        calc ratFuncDeg R_a + ratFuncDeg (1 + S_s + R_s)
            ≤ ((-2 : ℤ) : WithBot ℤ) + (0 : WithBot ℤ) := add_le_add hR_a_deg h1_deg
          _ = ((-2 : ℤ) : WithBot ℤ) := by rfl
      have ht3 : ratFuncDeg (L a * (S_s + R_s)) ≤ ((-2 : ℤ) : WithBot ℤ) := by
        rw [ratFuncDeg_mul]
        calc ratFuncDeg (L a) + ratFuncDeg (S_s + R_s)
            ≤ ((-1 : ℤ) : WithBot ℤ) + ((-1 : ℤ) : WithBot ℤ) := add_le_add hL_a_deg hSr_deg
          _ = ((-2 : ℤ) : WithBot ℤ) := by rfl
      exact (ratFuncDeg_add_le _ _).trans
        (max_le ((ratFuncDeg_add_le _ _).trans (max_le hR_s_deg ht2)) ht3)
    · rw [Finset.prod_insert ha, Finset.sum_insert ha, hprod_s, hFa_eq]
      dsimp only [R_new, S_s]
      ring

end RatLinFactor

end Papers.arxiv_2204_03677
