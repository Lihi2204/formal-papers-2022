module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Koebe's theorem for trinomials with fold symmetry", arXiv:2206.01697v1,
   https://arxiv.org/abs/2206.01697. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01697.BudanBounds
public import Papers.arxiv_2206_01697.Defs
public import Papers.arxiv_2206_01697.UnivalenceDomain

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Compact

/-!
# Boundary Reduction, Main-Direction Contraction, and Curves $\Gamma_1, \Gamma_2^+$

Bridges the univalence domain `univalenceDomain T` with its closed parametric region
`univalenceRegion T`, proves that every minimizer of the squared boundary distance `Φ(a, b, φ)`
on `U_T` lies on `frontier (univalenceDomain T)`, develops the main-direction contraction
`min_{(a,b) ∈ U_T} H(a, b) = H(a₀, b₀)` with unique minimizer `(a₀, b₀)`, characterizes special
directions `IsSpecialDirection`, and proves the strict Koebe lower bounds on the boundary curves
`Γ₂⁺` (no special direction) and `Γ₁` (special direction everywhere, minimized at the generalized
Suffridge trinomial), formalized under standard Lean axioms.

## Main declarations

* `univalenceDomain_eq_univalenceRegion`, `isCompact_univalenceDomain`,
  `extremalCoeffs_mem_univalenceDomain`, `neg_extremalCoeffs_mem_univalenceDomain`: identification,
  compactness, and extremal-point membership for `univalenceDomain T`.
* `mem_frontier_of_isMinOn_boundaryDistSq`, `mem_boundary_curves_of_mem_frontier_univalenceDomain`:
  extremum-on-the-boundary reduction (Section 3.2).
* `IsSpecialDirection`, `isSpecialDirection_iff`, `unique_isSpecialDirection`: special-direction
  predicate, exact characterization, and uniqueness (Section 3.3).
* `mainDirSigned_strictAntiOn_gamma1`, `mainDirSigned_strictAntiOn_gamma2Plus`,
  `mainDirSigned_ge_extremal`, `mainDirDistSq_ge_extremal`, `mainDirDistSq_eq_extremal_iff`:
  main-direction contraction and unique global minimizer `(a₀, b₀)` (Section 3.4).
* `no_specialDirection_on_gamma2Plus`, `boundaryDistSq_gt_koebeRadius_sq_on_gamma2Plus`: curve
  `Γ₂⁺` analysis (Section 3.5.1).
* `sin_pi_alpha_div_two_lt_alpha_mul_two_sub`, `exists_unique_specialDirection_on_gamma1`,
  `boundaryDistSq_ge_suffridge_on_gamma1`, `boundaryDistSq_gt_koebeRadius_sq_on_gamma1`: curve
  `Γ₁` analysis and Suffridge trinomial bound (Section 3.5.2).

## Source correspondence

Formalizes Sections 3.1--3.5.2 of `koebe.tex`.
-/

public section

open Filter Metric Set
open scoped Real Topology

namespace Papers.arxiv_2206_01697

/-! ### 1. Domain Identification, Compactness, and Boundary Curves -/

/-- The continuous boundary coordinate `curveACont` coincides with `univalenceCurveA`. -/
theorem curveACont_eq_univalenceCurveA (α t : ℝ) :
    curveACont α t = univalenceCurveA α t := by
  rw [curveACont_def, curveA_def, curveU_def, curveW_def, univalenceCurveA_def]

/-- The continuous boundary coordinate `curveBCont` coincides with `univalenceCurveB`. -/
theorem curveBCont_eq_univalenceCurveB (α t : ℝ) :
    curveBCont α t = univalenceCurveB α t := by
  rw [curveBCont_def, curveB_def, curveV_def, curveW_def, univalenceCurveB_def]

/-- Exact equality `univalenceDomain T = univalenceRegion T` for every `1 ≤ T`. -/
theorem univalenceDomain_eq_univalenceRegion {T : ℕ} (hT : 1 ≤ T) :
    univalenceDomain T = univalenceRegion T := by
  ext ⟨a, b⟩
  rw [univalenceDomain_def, Set.mem_ofPred_eq, foldTrinomial_def,
    isSchlicht_trinomial_iff_mem_univalenceRegion hT]

/-- Compactness of `univalenceDomain T` in `ℝ × ℝ` for every `1 ≤ T`. -/
theorem isCompact_univalenceDomain {T : ℕ} (hT : 1 ≤ T) : IsCompact (univalenceDomain T) := by
  rw [univalenceDomain_eq_univalenceRegion hT]
  exact isCompact_univalenceRegion hT

/-- `univalenceDomain T` is closed in `ℝ × ℝ` for every `1 ≤ T`. -/
theorem isClosed_univalenceDomain {T : ℕ} (hT : 1 ≤ T) : IsClosed (univalenceDomain T) :=
  (isCompact_univalenceDomain hT).isClosed

/-- Every point of `gamma1Set T` belongs to `univalenceDomain T`. -/
theorem gamma1Set_subset_univalenceDomain {T : ℕ} (hT : 1 ≤ T) :
    gamma1Set T ⊆ univalenceDomain T := by
  intro ⟨a, b⟩ hab
  rw [univalenceDomain_eq_univalenceRegion hT]
  rw [gamma1Set_def] at hab
  rcases hab with ⟨t, ht, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  rw [foldAlpha_def] at ht ⊢
  exact mem_univalenceRegion_of_gamma1 hT (abs_le.mpr ht) rfl

/-- Every point of `gamma2PlusSet T` belongs to `univalenceDomain T`. -/
theorem gamma2PlusSet_subset_univalenceDomain {T : ℕ} (hT : 1 ≤ T) :
    gamma2PlusSet T ⊆ univalenceDomain T := by
  intro ⟨a, b⟩ hab
  rw [univalenceDomain_eq_univalenceRegion hT]
  rw [gamma2PlusSet_def] at hab
  rcases hab with ⟨s, hs, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  rw [foldAlpha_def] at hs ⊢
  exact mem_univalenceRegion_of_gamma2Plus hT hs

/-- Every point of `gamma3PlusSet T` belongs to `univalenceDomain T`. -/
theorem gamma3PlusSet_subset_univalenceDomain {T : ℕ} (hT : 1 ≤ T) :
    gamma3PlusSet T ⊆ univalenceDomain T := by
  intro ⟨a, b⟩ hab
  rw [univalenceDomain_eq_univalenceRegion hT]
  rw [gamma3PlusSet_def] at hab
  rcases hab with ⟨t, ht, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  rw [curveACont_eq_univalenceCurveA, curveBCont_eq_univalenceCurveB, foldAlpha_def]
  exact mem_univalenceRegion_of_gamma3Plus hT ht

/-- The extremal coefficient pair `(extremalCoeffA T, extremalCoeffB T)` lies in
`univalenceDomain T`. -/
theorem extremalCoeffs_mem_univalenceDomain {T : ℕ} (hT : 1 ≤ T) :
    (extremalCoeffA T, extremalCoeffB T) ∈ univalenceDomain T :=
  gamma3PlusSet_subset_univalenceDomain hT (extremalCoeffs_mem_gamma3PlusSet hT)

/-- The reflected extremal pair `(-extremalCoeffA T, extremalCoeffB T)` lies in
`univalenceDomain T`. -/
theorem neg_extremalCoeffs_mem_univalenceDomain {T : ℕ} (hT : 1 ≤ T) :
    (-extremalCoeffA T, extremalCoeffB T) ∈ univalenceDomain T :=
  (neg_fst_mem_univalenceDomain_iff hT _ _).mpr (extremalCoeffs_mem_univalenceDomain hT)

/-- The generalized Suffridge coefficients lie in `univalenceDomain T`. -/
theorem suffridgeCoeffs_mem_univalenceDomain {T : ℕ} (hT : 1 ≤ T) :
    (suffridgeCoeffA T, suffridgeCoeffB T) ∈ univalenceDomain T :=
  gamma1Set_subset_univalenceDomain hT (suffridgeCoeffs_mem_gamma1Set hT)

/-- Boundary decomposition of `frontier (univalenceDomain T)` into `Γ₁`, `Γ₂⁺`, and `Γ₃⁺`
up to the axial symmetry `a ↦ -a`. -/
theorem mem_boundary_curves_of_mem_frontier_univalenceDomain {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hf : (a, b) ∈ frontier (univalenceDomain T)) :
    (|a|, b) ∈ gamma1Set T ∨ (|a|, b) ∈ gamma2PlusSet T ∨ (|a|, b) ∈ gamma3PlusSet T := by
  rw [univalenceDomain_eq_univalenceRegion hT] at hf
  have h := mem_boundary_curves_of_mem_frontier_univalenceRegion hT hf
  dsimp only at h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨t, ht, ha, hb⟩
  · left
    rw [gamma1Set_def]
    refine ⟨|a|, ⟨?_, ?_⟩, ?_⟩
    · rw [foldAlpha_def]; linarith [abs_nonneg a]
    · rw [foldAlpha_def]; exact ha
    · rw [foldAlpha_def, hb]
  · right; left
    rw [gamma2PlusSet_def]
    refine ⟨|a|, ?_, ?_⟩
    · rw [foldAlpha_def]; exact ha
    · rw [foldAlpha_def, hb]
  · right; right
    rw [gamma3PlusSet_def]
    refine ⟨t, ht, ?_⟩
    rw [curveACont_eq_univalenceCurveA, curveBCont_eq_univalenceCurveB, foldAlpha_def, ha, hb]

/-! ### 2. Section 3.2: Extremum on the Boundary -/

/-- Strict positivity `0 < boundaryDistSq T a b φ` for every `(a, b) ∈ univalenceDomain T`
and `φ : ℝ`, coming from the Koebe 1/4 theorem. -/
theorem boundaryDistSq_pos_of_mem_univalenceDomain {T : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) (φ : ℝ) : 0 < boundaryDistSq T a b φ := by
  have hS : Complex.IsSchlicht (foldTrinomial T a b) := by
    rw [univalenceDomain_def] at hab; exact hab
  have hq : (1 / 4 : ℝ) ≤ Complex.koebeRadius (foldTrinomial T a b '' Metric.ball 0 1) :=
    Complex.quarter_le_koebeRadius_of_isSchlicht hS
  have hsq : Complex.koebeRadius (foldTrinomial T a b '' Metric.ball 0 1) ^ 2 ≤
      boundaryDistSq T a b φ :=
    koebeRadius_foldTrinomial_sq_le_boundaryDistSq hab φ
  have h16 : (0 : ℝ) < (1 / 4 : ℝ) ^ 2 := by norm_num
  exact h16.trans_le ((pow_le_pow_left₀ (by norm_num) hq 2).trans hsq)

/-- Every local minimizer `(a, b) ∈ univalenceDomain T` of `p ↦ boundaryDistSq T p.1 p.2 φ`
for fixed `φ` lies on `frontier (univalenceDomain T)`. -/
theorem mem_frontier_of_isMinOn_boundaryDistSq {T : ℕ} (hT : 1 ≤ T) (φ : ℝ) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T)
    (hmin : IsMinOn (fun p : ℝ × ℝ ↦ boundaryDistSq T p.1 p.2 φ) (univalenceDomain T) (a, b)) :
    (a, b) ∈ frontier (univalenceDomain T) := by
  refine ⟨subset_closure hab, fun hint ↦ ?_⟩
  have hnhds : univalenceDomain T ∈ 𝓝 (a, b) := mem_interior_iff_mem_nhds.mp hint
  have hmin_a : IsLocalMin (fun x : ℝ ↦ boundaryDistSq T x b φ) a := by
    have hpre : (fun x : ℝ ↦ (x, b)) ⁻¹' univalenceDomain T ∈ 𝓝 a :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hnhds
    exact Filter.mem_of_superset hpre fun x hx ↦ hmin hx
  have hmin_b : IsLocalMin (fun y : ℝ ↦ boundaryDistSq T a y φ) b := by
    have hpre : (fun y : ℝ ↦ (a, y)) ⁻¹' univalenceDomain T ∈ 𝓝 b :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hnhds
    exact Filter.mem_of_superset hpre fun y hy ↦ hmin hy
  have hcrit := deriv_boundaryDistSq_a_b_eq_zero_of_ne_zero
    (boundaryDistSq_pos_of_mem_univalenceDomain hab φ).ne'
    hmin_a.deriv_eq_zero hmin_b.deriv_eq_zero
  rw [univalenceDomain_eq_univalenceRegion hT, hcrit.1, hcrit.2] at hab
  exact not_mem_univalenceRegion_neg_two_cos_one hT φ hab

/-- Boundary-reduction theorem: for every `(a, b) ∈ univalenceDomain T` and
`φ : ℝ`, there exist `(a', b') ∈ Γ₁ ∪ Γ₂⁺ ∪ Γ₃⁺` and `φ' ∈ [0, π / T]` with
`boundaryDistSq T a' b' φ' ≤ boundaryDistSq T a b φ`. -/
theorem exists_boundary_curve_le_boundaryDistSq {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) (φ : ℝ) :
    ∃ a' b' φ' : ℝ,
      ((a', b') ∈ gamma1Set T ∨ (a', b') ∈ gamma2PlusSet T ∨ (a', b') ∈ gamma3PlusSet T) ∧
      φ' ∈ Set.Icc 0 (Real.pi / (T : ℝ)) ∧
      boundaryDistSq T a' b' φ' ≤ boundaryDistSq T a b φ := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ boundaryDistSq T p.1 p.2 φ) := by
    have : (fun p : ℝ × ℝ ↦ boundaryDistSq T p.1 p.2 φ) =
        fun p : ℝ × ℝ ↦ 1 + p.1 ^ 2 + p.2 ^ 2 + 2 * p.1 * (1 + p.2) * Real.cos ((T : ℝ) * φ) +
          2 * p.2 * Real.cos (2 * (T : ℝ) * φ) := by
      ext p; exact boundaryDistSq_def T p.1 p.2 φ
    rw [this]; fun_prop
  obtain ⟨⟨a₀, b₀⟩, hmem, hmin⟩ := (isCompact_univalenceDomain hT).exists_isMinOn
    (univalenceDomain_nonempty T) hcont.continuousOn
  have hf := mem_frontier_of_isMinOn_boundaryDistSq hT φ hmem hmin
  have hbd := mem_boundary_curves_of_mem_frontier_univalenceDomain hT hf
  have hle0 : boundaryDistSq T a₀ b₀ φ ≤ boundaryDistSq T a b φ := hmin hab
  rcases le_or_gt 0 a₀ with ha0 | ha0
  · rw [abs_of_nonneg ha0] at hbd
    obtain ⟨φ', hφ', hEq⟩ := exists_mem_Icc_pi_div_boundaryDistSq_eq hT a₀ b₀ φ
    exact ⟨a₀, b₀, φ', hbd, hφ', hEq.le.trans hle0⟩
  · rw [abs_of_neg ha0] at hbd
    have hneg : boundaryDistSq T (-a₀) b₀ (Real.pi / (T : ℝ) - φ) = boundaryDistSq T a₀ b₀ φ :=
      by rw [boundaryDistSq_neg_a hT a₀ b₀]
    obtain ⟨φ', hφ', hEq⟩ :=
      exists_mem_Icc_pi_div_boundaryDistSq_eq hT (-a₀) b₀ (Real.pi / (T : ℝ) - φ)
    exact ⟨-a₀, b₀, φ', hbd, hφ', (hEq.trans hneg).le.trans hle0⟩

/-! ### 3. Section 3.3: Special Directions -/

/-- A direction `φhat ∈ [0, π / T)` is a *special direction* for `(T, a, b)` if it minimizes
`boundaryDistSq T a b` on `[0, π / T)` with a strictly smaller value than the main direction
`π / T`. -/
def IsSpecialDirection (T : ℕ) (a b φhat : ℝ) : Prop :=
  φhat ∈ Set.Ico 0 (Real.pi / (T : ℝ)) ∧
    (∀ φ ∈ Set.Ico 0 (Real.pi / (T : ℝ)), boundaryDistSq T a b φhat ≤ boundaryDistSq T a b φ) ∧
    boundaryDistSq T a b φhat < boundaryDistSq T a b (Real.pi / (T : ℝ))

/-- Definitional characterization of `IsSpecialDirection`. -/
@[simp, grind =] theorem isSpecialDirection_iff {T : ℕ} {a b φhat : ℝ} :
    IsSpecialDirection T a b φhat ↔
      φhat ∈ Set.Ico 0 (Real.pi / (T : ℝ)) ∧
        (∀ φ ∈ Set.Ico 0 (Real.pi / (T : ℝ)),
          boundaryDistSq T a b φhat ≤ boundaryDistSq T a b φ) ∧
        boundaryDistSq T a b φhat < boundaryDistSq T a b (Real.pi / (T : ℝ)) := by
  rfl

/-- Definitional unfolding of `IsSpecialDirection`. -/
theorem isSpecialDirection_def (T : ℕ) (a b φhat : ℝ) :
    IsSpecialDirection T a b φhat =
      (φhat ∈ Set.Ico 0 (Real.pi / (T : ℝ)) ∧
        (∀ φ ∈ Set.Ico 0 (Real.pi / (T : ℝ)),
          boundaryDistSq T a b φhat ≤ boundaryDistSq T a b φ) ∧
        boundaryDistSq T a b φhat < boundaryDistSq T a b (Real.pi / (T : ℝ))) := by
  rfl

/-- Exact characterization of `IsSpecialDirection` when `1 ≤ T` and `0 < b`: a special direction
occurs either at the interior critical point `cos (T * φhat) = -μ(a, b)` (when `-1 ≤ μ(a, b) < 1`)
or at the boundary point `φhat = 0` (when `μ(a, b) < -1`). -/
theorem isSpecialDirection_iff_of_pos {T : ℕ} (hT : 1 ≤ T) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (φhat : ℝ) :
    IsSpecialDirection T a b φhat ↔
      φhat ∈ Set.Ico 0 (Real.pi / (T : ℝ)) ∧
        (Real.cos ((T : ℝ) * φhat) = -specialDirParam a b ∨
          (specialDirParam a b < -1 ∧ φhat = 0)) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  constructor
  · rintro ⟨hmem, hmin, hlt⟩
    rw [boundaryDistSq_pi_div hT] at hlt
    have hμ_lt : specialDirParam a b < 1 := by
      by_contra hge; push Not at hge
      exact hlt.not_ge (mainDirDistSq_le_boundaryDistSq_of_one_le_specialDirParam T a hb hge φhat)
    rcases le_or_gt (-1) (specialDirParam a b) with hμ_ge | hμ_lt_neg
    · obtain ⟨φ₀, ⟨hφ₀_mem, hcos₀, hval₀⟩, _⟩ :=
        exists_unique_specialDir_angle hT a hb hμ_ge hμ_lt
      have hle := hmin φ₀ hφ₀_mem
      rw [hval₀, boundaryDistSq_eq_specialDirVal_add T a hb.ne' φhat] at hle
      have hsq0 : (Real.cos ((T : ℝ) * φhat) + specialDirParam a b) ^ 2 = 0 :=
        le_antisymm (by nlinarith) (sq_nonneg _)
      exact ⟨hmem, Or.inl (by linarith [sq_eq_zero_iff.mp hsq0])⟩
    · refine ⟨hmem, Or.inr ⟨hμ_lt_neg, ?_⟩⟩
      have hle0 := hmin 0 ⟨le_rfl, by positivity⟩
      rw [boundaryDistSq_eq_specialDirVal_add T a hb.ne' φhat,
        boundaryDistSq_eq_specialDirVal_add T a hb.ne' 0] at hle0
      have hcos_eq : Real.cos ((T : ℝ) * φhat) = 1 := by
        have hcos_le := Real.cos_le_one ((T : ℝ) * φhat)
        simp only [mul_zero, Real.cos_zero] at hle0
        have hsq : (Real.cos ((T : ℝ) * φhat) + specialDirParam a b) ^ 2 ≤
            (1 + specialDirParam a b) ^ 2 :=
          le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 4 * b)
        nlinarith
      have hinj := Real.injOn_cos
        ⟨mul_nonneg hT_pos.le hmem.1, by
          rw [← mul_div_cancel₀ Real.pi hT_pos.ne']
          exact mul_le_mul_of_nonneg_left hmem.2.le hT_pos.le⟩
        ⟨le_rfl, Real.pi_pos.le⟩ (by simpa using hcos_eq)
      exact mul_left_cancel₀ hT_pos.ne' (by simpa using hinj)
  · rintro ⟨hmem, hcos | ⟨hμ_neg, rfl⟩⟩
    · have hval : boundaryDistSq T a b φhat = specialDirVal a b := by
        rw [boundaryDistSq_eq_specialDirVal_add T a hb.ne' φhat, hcos, neg_add_cancel, sq,
          mul_zero, mul_zero, add_zero]
      have hμ_lt : specialDirParam a b < 1 := by
        have hlt_pi : (T : ℝ) * φhat < Real.pi := by
          rw [← mul_div_cancel₀ Real.pi hT_pos.ne']
          exact mul_lt_mul_of_pos_left hmem.2 hT_pos
        have hcos_gt : -1 < Real.cos ((T : ℝ) * φhat) := by
          simpa [Real.cos_pi] using Real.strictAntiOn_cos
            ⟨mul_nonneg hT_pos.le hmem.1, hlt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi
        linarith
      refine ⟨hmem, fun φ _ ↦ ?_, ?_⟩
      · rw [hval]; exact specialDirVal_le_boundaryDistSq T a hb φ
      · rw [hval, boundaryDistSq_pi_div hT]
        exact specialDirVal_lt_mainDirDistSq a hb hμ_lt
    · refine ⟨hmem, fun φ _ ↦ ?_, ?_⟩
      · rw [boundaryDistSq_eq_specialDirVal_add T a hb.ne' 0,
          boundaryDistSq_eq_specialDirVal_add T a hb.ne' φ]
        simp only [mul_zero, Real.cos_zero]
        have hcos_le := Real.cos_le_one ((T : ℝ) * φ)
        have hsq : (1 + specialDirParam a b) ^ 2 ≤
            (Real.cos ((T : ℝ) * φ) + specialDirParam a b) ^ 2 := by nlinarith
        linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * b)]
      · rw [boundaryDistSq_eq_specialDirVal_add T a hb.ne' 0,
          boundaryDistSq_eq_specialDirVal_add T a hb.ne' (Real.pi / (T : ℝ)),
          mul_div_cancel₀ _ hT_pos.ne', mul_zero, Real.cos_zero, Real.cos_pi]
        have hsq : (1 + specialDirParam a b) ^ 2 < (-1 + specialDirParam a b) ^ 2 := by nlinarith
        linarith [mul_lt_mul_of_pos_left hsq (by positivity : 0 < 4 * b)]

/-- Uniqueness of the special direction whenever `1 ≤ T` and `0 < b`. -/
theorem unique_isSpecialDirection {T : ℕ} (hT : 1 ≤ T) (a : ℝ) {b : ℝ} (hb : 0 < b)
    {φ₁ φ₂ : ℝ} (h₁ : IsSpecialDirection T a b φ₁) (h₂ : IsSpecialDirection T a b φ₂) :
    φ₁ = φ₂ := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  obtain ⟨hmem₁, hcase₁⟩ := (isSpecialDirection_iff_of_pos hT a hb φ₁).mp h₁
  obtain ⟨hmem₂, hcase₂⟩ := (isSpecialDirection_iff_of_pos hT a hb φ₂).mp h₂
  rcases hcase₁ with hcos₁ | ⟨hμ₁, rfl⟩
  · rcases hcase₂ with hcos₂ | ⟨hμ₂, rfl⟩
    · have hinj := Real.injOn_cos
        ⟨mul_nonneg hT_pos.le hmem₁.1, by
          rw [← mul_div_cancel₀ Real.pi hT_pos.ne']
          exact mul_le_mul_of_nonneg_left hmem₁.2.le hT_pos.le⟩
        ⟨mul_nonneg hT_pos.le hmem₂.1, by
          rw [← mul_div_cancel₀ Real.pi hT_pos.ne']
          exact mul_le_mul_of_nonneg_left hmem₂.2.le hT_pos.le⟩
        (hcos₁.trans hcos₂.symm)
      exact mul_left_cancel₀ hT_pos.ne' hinj
    · linarith [Real.cos_le_one ((T : ℝ) * φ₁)]
  · rcases hcase₂ with hcos₂ | ⟨_, rfl⟩
    · linarith [Real.cos_le_one ((T : ℝ) * φ₂)]
    · rfl

/-! ### 4. Section 3.4: Contraction in the Main Direction -/

/-- Along `Γ₁`, the signed main-direction shift `t ↦ mainDirSigned t (α / (2 - α))` is
strictly decreasing. -/
theorem mainDirSigned_strictAntiOn_gamma1 (T : ℕ) :
    StrictAnti (fun t : ℝ ↦ mainDirSigned t (foldAlpha T / (2 - foldAlpha T))) := by
  intro t₁ t₂ hlt; dsimp only
  rw [mainDirSigned_def, mainDirSigned_def]; linarith

/-- Along `Γ₂⁺`, the signed main-direction shift `t ↦ mainDirSigned t ((t - α) / (2 - α))`
is strictly decreasing (`1 ≤ T`). -/
theorem mainDirSigned_strictAntiOn_gamma2Plus {T : ℕ} (hT : 1 ≤ T) :
    StrictAnti (fun t : ℝ ↦ mainDirSigned t ((t - foldAlpha T) / (2 - foldAlpha T))) := by
  have hα_pos : 0 < foldAlpha T := foldAlpha_pos T
  have hα_le : foldAlpha T ≤ 1 / 2 := foldAlpha_le_half hT
  have h2α : 0 < 2 - foldAlpha T := by linarith
  have h1α : 0 < 1 - foldAlpha T := by linarith
  intro t₁ t₂ hlt; dsimp only
  rw [mainDirSigned_def, mainDirSigned_def]
  have hformula (t : ℝ) : -t + (t - foldAlpha T) / (2 - foldAlpha T) =
      -((1 - foldAlpha T) * t + foldAlpha T) / (2 - foldAlpha T) := by
    field_simp [h2α.ne']; ring
  rw [hformula, hformula]
  exact div_lt_div_of_pos_right (by nlinarith) h2α

/-- Exact value `mainDirSigned (extremalCoeffA T) (extremalCoeffB T) = -1 + trinomialKoebeRadius T`.
-/
theorem mainDirSigned_extremalCoeffs (T : ℕ) :
    mainDirSigned (extremalCoeffA T) (extremalCoeffB T) = -1 + trinomialKoebeRadius T := by
  rw [mainDirSigned_def]
  linarith [one_sub_extremalCoeffA_add_extremalCoeffB T]

/-- Exact value `mainDirDistSq (extremalCoeffA T) (extremalCoeffB T) = trinomialKoebeRadius T ^ 2`.
-/
theorem mainDirDistSq_extremalCoeffs (T : ℕ) :
    mainDirDistSq (extremalCoeffA T) (extremalCoeffB T) = trinomialKoebeRadius T ^ 2 := by
  rw [mainDirDistSq_def, one_sub_extremalCoeffA_add_extremalCoeffB T]

private lemma mainDirSigned_ge_on_boundary_curves {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hbd : (a, b) ∈ gamma1Set T ∨ (a, b) ∈ gamma2PlusSet T ∨ (a, b) ∈ gamma3PlusSet T) :
    mainDirSigned (extremalCoeffA T) (extremalCoeffB T) ≤ mainDirSigned a b ∧
      ((a, b) ≠ (extremalCoeffA T, extremalCoeffB T) →
        mainDirSigned (extremalCoeffA T) (extremalCoeffB T) < mainDirSigned a b) := by
  set α : ℝ := foldAlpha T
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨foldAlpha_pos T, foldAlpha_lt_one hT⟩
  have hα_le : α ≤ 1 / 2 := foldAlpha_le_half hT
  have hval_ext : mainDirSigned (extremalCoeffA T) (extremalCoeffB T) =
      -1 + 4 * Real.cos (Real.pi / (3 - α)) ^ 2 := by
    rw [mainDirSigned_extremalCoeffs, trinomialKoebeRadius_eq_alpha]
  have h_gamma3 {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
      mainDirSigned (extremalCoeffA T) (extremalCoeffB T) ≤
          mainDirSigned (curveACont α t) (curveBCont α t) ∧
        (t ≠ Real.pi / (3 - α) →
          mainDirSigned (extremalCoeffA T) (extremalCoeffB T) <
            mainDirSigned (curveACont α t) (curveBCont α t)) := by
    rw [hval_ext, mainDirSigned_def, curveACont_def, curveBCont_def, curveA_def, curveB_def,
      curveU_def, curveV_def, curveW_def]
    exact neg_curveACont_add_curveBCont_unique_min hα_Ioo ht
  have htStar_lt_pi2 : Real.pi / (3 - α) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have htStar_pos : 0 < Real.pi / (3 - α) := div_pos Real.pi_pos (by linarith)
  rcases hbd with h1 | h2 | h3
  · rw [gamma1Set_def] at h1
    rcases h1 with ⟨t, ht, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have hpi2 := (h_gamma3 ⟨by positivity, le_rfl⟩).2 htStar_lt_pi2.ne'
    have hstep : mainDirSigned (curveACont α (Real.pi / 2)) (curveBCont α (Real.pi / 2)) ≤
        mainDirSigned a (α / (2 - α)) := by
      rw [← suffridgeCoeffA_eq_curveACont_pi_div_two hT,
        ← suffridgeCoeffB_eq_curveBCont_pi_div_two hT, suffridgeCoeffA_def, suffridgeCoeffB_def]
      exact (mainDirSigned_strictAntiOn_gamma1 T).antitone ht.2
    have hlt := hpi2.trans_le hstep
    exact ⟨hlt.le, fun _ ↦ hlt⟩
  · rw [gamma2PlusSet_def] at h2
    rcases h2 with ⟨t, ht, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have h0 := (h_gamma3 ⟨le_rfl, by positivity⟩).2 htStar_pos.ne
    have hstep : mainDirSigned (curveACont α 0) (curveBCont α 0) ≤
        mainDirSigned a ((a - α) / (2 - α)) := by
      have hcA0 : curveACont α 0 = 4 * α / (3 - α) := by rw [curveACont_def]; simp
      have hcB0 : curveBCont α 0 = (4 * α / (3 - α) - α) / (2 - α) := by
        rw [curveBCont_def]; simp
      rw [hcA0, hcB0]
      exact (mainDirSigned_strictAntiOn_gamma2Plus hT).antitone ht.2
    have hlt := h0.trans_le hstep
    exact ⟨hlt.le, fun _ ↦ hlt⟩
  · rw [gamma3PlusSet_def] at h3
    rcases h3 with ⟨t, ht, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have h3m := h_gamma3 ht
    refine ⟨h3m.1, fun hne ↦ h3m.2 fun ht_eq ↦ hne ?_⟩
    rw [ht_eq, curveACont_pi_div_three_sub hT, curveBCont_pi_div_three_sub hT]

/-- Global minimum of `mainDirSigned` on `univalenceDomain T`: for every
`(a, b) ∈ univalenceDomain T`, `mainDirSigned (extremalCoeffA T) (extremalCoeffB T) ≤
mainDirSigned a b`, strictly unless `(a, b) = (extremalCoeffA T, extremalCoeffB T)`. -/
theorem mainDirSigned_ge_extremal {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) :
    mainDirSigned (extremalCoeffA T) (extremalCoeffB T) ≤ mainDirSigned a b ∧
      ((a, b) ≠ (extremalCoeffA T, extremalCoeffB T) →
        mainDirSigned (extremalCoeffA T) (extremalCoeffB T) < mainDirSigned a b) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ mainDirSigned p.1 p.2) := by
    have : (fun p : ℝ × ℝ ↦ mainDirSigned p.1 p.2) = fun p : ℝ × ℝ ↦ -p.1 + p.2 := by
      ext p; exact mainDirSigned_def p.1 p.2
    rw [this]; fun_prop
  obtain ⟨⟨a₀, b₀⟩, hmem₀, hmin₀⟩ := (isCompact_univalenceDomain hT).exists_isMinOn
    (univalenceDomain_nonempty T) hcont.continuousOn
  have hnot_int : (a₀, b₀) ∉ interior (univalenceDomain T) := by
    intro hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (a₀, b₀) hint
    have hq : (a₀ + r / 2, b₀) ∈ univalenceDomain T := interior_subset (hball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos (half_pos hr), half_lt_self hr, hr]))
    have hle : mainDirSigned a₀ b₀ ≤ mainDirSigned (a₀ + r / 2) b₀ := hmin₀ hq
    rw [mainDirSigned_def, mainDirSigned_def] at hle; linarith
  have hf₀ : (a₀, b₀) ∈ frontier (univalenceDomain T) := ⟨subset_closure hmem₀, hnot_int⟩
  have hbd₀ := mem_boundary_curves_of_mem_frontier_univalenceDomain hT hf₀
  have hge₀ := (mainDirSigned_ge_on_boundary_curves hT hbd₀).1
  have habs_le : mainDirSigned (|a₀|) b₀ ≤ mainDirSigned a₀ b₀ := by
    rw [mainDirSigned_def, mainDirSigned_def]; linarith [le_abs_self a₀]
  have hmin_ge : mainDirSigned (extremalCoeffA T) (extremalCoeffB T) ≤ mainDirSigned a b :=
    (hge₀.trans habs_le).trans (hmin₀ hab)
  refine ⟨hmin_ge, fun hne ↦ lt_of_le_of_ne hmin_ge fun heq ↦ hne ?_⟩
  have hmin_ab : IsMinOn (fun p : ℝ × ℝ ↦ mainDirSigned p.1 p.2) (univalenceDomain T) (a, b) := by
    intro p hp
    have hp_ge : mainDirSigned (extremalCoeffA T) (extremalCoeffB T) ≤ mainDirSigned p.1 p.2 :=
      (hge₀.trans habs_le).trans (hmin₀ hp)
    change mainDirSigned a b ≤ mainDirSigned p.1 p.2
    linarith
  have hnot_int_ab : (a, b) ∉ interior (univalenceDomain T) := by
    intro hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (a, b) hint
    have hq : (a + r / 2, b) ∈ univalenceDomain T := interior_subset (hball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos (half_pos hr), half_lt_self hr, hr]))
    have hle : mainDirSigned a b ≤ mainDirSigned (a + r / 2) b := hmin_ab hq
    rw [mainDirSigned_def, mainDirSigned_def] at hle; linarith
  have hf_ab : (a, b) ∈ frontier (univalenceDomain T) := ⟨subset_closure hab, hnot_int_ab⟩
  have hbd_ab := mem_boundary_curves_of_mem_frontier_univalenceDomain hT hf_ab
  have hgt_or := mainDirSigned_ge_on_boundary_curves hT hbd_ab
  have ha_nonneg : 0 ≤ a := by
    by_contra hlt; push Not at hlt
    have h1 : mainDirSigned (|a|) b < mainDirSigned a b := by
      rw [mainDirSigned_def, mainDirSigned_def, abs_of_neg hlt]; linarith
    linarith [hgt_or.1]
  rw [abs_of_nonneg ha_nonneg] at hgt_or
  by_contra hne'
  exact (hgt_or.2 hne').ne heq

/-- Global minimum of `H(a, b) = mainDirDistSq a b` on `univalenceDomain T`:
`trinomialKoebeRadius T ^ 2 ≤ mainDirDistSq a b`, with strict inequality unless
`(a, b) = (extremalCoeffA T, extremalCoeffB T)`. -/
theorem mainDirDistSq_ge_extremal {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) :
    trinomialKoebeRadius T ^ 2 ≤ mainDirDistSq a b ∧
      ((a, b) ≠ (extremalCoeffA T, extremalCoeffB T) →
        trinomialKoebeRadius T ^ 2 < mainDirDistSq a b) := by
  have hr_pos : 0 < trinomialKoebeRadius T := trinomialKoebeRadius_pos hT
  have hm := mainDirSigned_ge_extremal hT hab
  rw [mainDirSigned_extremalCoeffs] at hm
  rw [mainDirDistSq_eq_one_add_mainDirSigned_sq]
  have h1 : trinomialKoebeRadius T ≤ 1 + mainDirSigned a b := by linarith [hm.1]
  refine ⟨pow_le_pow_left₀ hr_pos.le h1 2, fun hne ↦ ?_⟩
  exact pow_lt_pow_left₀ (by linarith [hm.2 hne]) hr_pos.le two_ne_zero

/-- Exact uniqueness characterization of the global minimizer of `H(a, b) = mainDirDistSq a b`
on `univalenceDomain T`. -/
theorem mainDirDistSq_eq_extremal_iff {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) :
    mainDirDistSq a b = trinomialKoebeRadius T ^ 2 ↔
      (a, b) = (extremalCoeffA T, extremalCoeffB T) := by
  constructor
  · intro heq; by_contra hne
    exact ((mainDirDistSq_ge_extremal hT hab).2 hne).ne' heq
  · rintro hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact mainDirDistSq_extremalCoeffs T

/-! ### 5. Section 3.5.1: Curve `Γ₂⁺` -/

/-- On the positive-`b` portion `t ∈ (α, 4α / (3 - α)]` of `Γ₂⁺`, `μ(t, (t - α)/(2 - α)) ≥ 6/5 > 1`.
-/
theorem specialDirParam_ge_six_fifths_on_gamma2Plus {α t : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (ht : t ∈ Set.Ioc α (4 * α / (3 - α))) :
    (6 / 5 : ℝ) ≤ specialDirParam t ((t - α) / (2 - α)) := by
  have hα0 : 0 < α := hα.1; have hα2 : α ≤ 1 / 2 := hα.2
  have h2α : 0 < 2 - α := by linarith
  have h3α : 0 < 3 - α := by linarith
  have h1pα : 0 < 1 + α := by linarith
  have hta : 0 < t - α := sub_pos.mpr ht.1
  have hμ_eq : specialDirParam t ((t - α) / (2 - α)) = (t ^ 2 + 2 * t * (1 - α)) / (4 * (t - α)) :=
    by rw [specialDirParam_def]; field_simp [h2α.ne', hta.ne']; ring
  rw [hμ_eq]
  set t1 : ℝ := 4 * α / (3 - α)
  have ht1_sub : 0 < t1 - α := by
    dsimp [t1]; rw [sub_pos, lt_div_iff₀ h3α]; nlinarith
  have hstep1 : (t1 ^ 2 + 2 * t1 * (1 - α)) / (4 * (t1 - α)) ≤
      (t ^ 2 + 2 * t * (1 - α)) / (4 * (t - α)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (t ^ 2 + 2 * t * (1 - α)) * (4 * (t1 - α)) -
        (t1 ^ 2 + 2 * t1 * (1 - α)) * (4 * (t - α)) =
        4 * (t1 - t) * ((t1 - t) * (t1 - α) + t1 * (2 * α - t1) + 2 * α * (1 - α)) := by ring
    have ht1_le : t1 ≤ 2 * α := by
      dsimp [t1]; rw [div_le_iff₀ h3α]; nlinarith
    have ht1_pos : 0 < t1 := by dsimp [t1]; positivity
    have hfac : 0 ≤ (t1 - t) * (t1 - α) + t1 * (2 * α - t1) + 2 * α * (1 - α) := by
      have h1 : 0 ≤ (t1 - t) * (t1 - α) := mul_nonneg (sub_nonneg.mpr ht.2) ht1_sub.le
      have h2 : 0 ≤ t1 * (2 * α - t1) := mul_nonneg ht1_pos.le (sub_nonneg.mpr ht1_le)
      have h3 : 0 ≤ 2 * α * (1 - α) := by nlinarith
      linarith
    linarith [mul_nonneg (mul_nonneg four_pos.le (sub_nonneg.mpr ht.2)) hfac]
  have hstep2 : (6 / 5 : ℝ) ≤ (t1 ^ 2 + 2 * t1 * (1 - α)) / (4 * (t1 - α)) := by
    have hsub_eq : t1 - α = α * (1 + α) / (3 - α) := by
      dsimp [t1]; field_simp [h3α.ne']; ring
    have hnum_eq : t1 ^ 2 + 2 * t1 * (1 - α) = 8 * α * (α ^ 2 - 2 * α + 3) / (3 - α) ^ 2 := by
      dsimp [t1]; field_simp [h3α.ne']; ring
    have hval : (t1 ^ 2 + 2 * t1 * (1 - α)) / (4 * (t1 - α)) =
        2 * (α ^ 2 - 2 * α + 3) / ((3 - α) * (1 + α)) := by
      rw [hnum_eq, hsub_eq]; field_simp [h3α.ne', h1pα.ne', hα0.ne']; ring
    rw [hval, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hquad : 0 ≤ 4 * (1 - 2 * α) * (3 - 2 * α) :=
      mul_nonneg (mul_nonneg four_pos.le (by linarith)) (by linarith)
    linarith
  exact hstep2.trans hstep1

/-- On `Γ₂⁺`, there is no special direction: `mainDirDistSq a b ≤ boundaryDistSq T a b φ` for all
`(a, b) ∈ gamma2PlusSet T` and `φ : ℝ`. -/
theorem mainDirDistSq_le_boundaryDistSq_on_gamma2Plus {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ gamma2PlusSet T) (φ : ℝ) :
    mainDirDistSq a b ≤ boundaryDistSq T a b φ := by
  rw [gamma2PlusSet_def] at hab
  rcases hab with ⟨t, ht, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  set α : ℝ := foldAlpha T
  have hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨foldAlpha_pos T, foldAlpha_le_half hT⟩
  have h2α : 0 < 2 - α := by linarith [hα.2]
  rcases le_or_gt a α with hta | hta
  · refine mainDirDistSq_le_boundaryDistSq_of_nonpos T ?_ ?_ ht.1 φ
    · rw [le_div_iff₀ h2α]; linarith [ht.1, hα.2]
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) h2α.le
  · have hb_pos : 0 < (a - α) / (2 - α) := div_pos (sub_pos.mpr hta) h2α
    have hμ : 1 ≤ specialDirParam a ((a - α) / (2 - α)) :=
      (by norm_num : (1 : ℝ) ≤ 6 / 5).trans
        (specialDirParam_ge_six_fifths_on_gamma2Plus hα ⟨hta, ht.2⟩)
    exact mainDirDistSq_le_boundaryDistSq_of_one_le_specialDirParam T a hb_pos hμ φ

/-- No point on `Γ₂⁺` admits a special direction. -/
theorem no_specialDirection_on_gamma2Plus {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ gamma2PlusSet T) (φ : ℝ) : ¬ IsSpecialDirection T a b φ := by
  intro hsp
  have hlt := hsp.2.2
  rw [boundaryDistSq_pi_div hT] at hlt
  exact hlt.not_ge (mainDirDistSq_le_boundaryDistSq_on_gamma2Plus hT hab φ)

/-- Strict Koebe lower bound on `Γ₂⁺`: `trinomialKoebeRadius T ^ 2 < boundaryDistSq T a b φ` for
every `(a, b) ∈ gamma2PlusSet T` and `φ : ℝ`. -/
theorem boundaryDistSq_gt_koebeRadius_sq_on_gamma2Plus {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ gamma2PlusSet T) (φ : ℝ) :
    trinomialKoebeRadius T ^ 2 < boundaryDistSq T a b φ := by
  have hmem := gamma2PlusSet_subset_univalenceDomain hT hab
  have hne : (a, b) ≠ (extremalCoeffA T, extremalCoeffB T) := by
    intro hEq
    rw [gamma2PlusSet_def] at hab
    rcases hab with ⟨t, ht, hEq'⟩; rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
    set α : ℝ := foldAlpha T
    have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨foldAlpha_pos T, foldAlpha_lt_one hT⟩
    have htStar_pos : 0 < Real.pi / (3 - α) := div_pos Real.pi_pos (by linarith [hα_Ioo.2])
    have htStar_le : Real.pi / (3 - α) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith [foldAlpha_le_half hT])
    have hA_lt : 4 * α / (3 - α) < extremalCoeffA T := by
      rw [← curveACont_pi_div_three_sub hT]
      have h0 : curveACont α 0 = 4 * α / (3 - α) := by rw [curveACont_def]; simp
      rw [← h0, curveACont_eq_univalenceCurveA, curveACont_eq_univalenceCurveA]
      exact (strictMonoOn_univalenceCurveA hα_Ioo) ⟨le_rfl, by positivity⟩
        ⟨htStar_pos.le, htStar_le⟩ htStar_pos
    have h_a : a = extremalCoeffA T := congrArg Prod.fst hEq
    linarith [ht.2]
  exact ((mainDirDistSq_ge_extremal hT hmem).2 hne).trans_le
    (mainDirDistSq_le_boundaryDistSq_on_gamma2Plus hT hab φ)

/-! ### 6. Section 3.5.2: Curve `Γ₁` and Generalized Suffridge Trinomial -/

/-- Strict sine bound `sin (π * α / 2) < α * (2 - α)` for every `α ∈ (0, 1 / 2]`. -/
theorem sin_pi_alpha_div_two_lt_alpha_mul_two_sub {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Real.sin (Real.pi * α / 2) < α * (2 - α) := by
  have hα0 : 0 < α := hα.1; have hα2 : α ≤ 1 / 2 := hα.2
  have hsqrt2 : Real.sqrt 2 < 142 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  set f : ℝ → ℝ := fun x ↦ x * (2 - x) - Real.sin (Real.pi * x / 2)
  have hf_deriv (x : ℝ) :
      HasDerivAt f (2 - 2 * x - (Real.pi / 2) * Real.cos (Real.pi * x / 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (2 - t)) (2 - 2 * x) x := by
      convert (hasDerivAt_id' x).fun_mul ((hasDerivAt_const x 2).fun_sub (hasDerivAt_id' x))
        using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) x := by
      have hlin := (hasDerivAt_id' x).const_mul (Real.pi / 2)
      have heq : (fun t : ℝ ↦ Real.pi / 2 * t) = fun t : ℝ ↦ Real.pi * t / 2 := by ext t; ring
      rw [heq, mul_one] at hlin; exact hlin
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t / 2))
        (Real.cos (Real.pi * x / 2) * (Real.pi / 2)) x := h2.sin
    convert h1.fun_sub h3 using 1; ring
  have hf_deriv2 (x : ℝ) :
      HasDerivAt (fun t : ℝ ↦ 2 - 2 * t - (Real.pi / 2) * Real.cos (Real.pi * t / 2))
        (-2 + (Real.pi / 2) ^ 2 * Real.sin (Real.pi * x / 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 - 2 * t) (-2) x := by
      convert (hasDerivAt_const x 2).fun_sub ((hasDerivAt_id' x).const_mul 2) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) x := by
      have hlin := (hasDerivAt_id' x).const_mul (Real.pi / 2)
      have heq : (fun t : ℝ ↦ Real.pi / 2 * t) = fun t : ℝ ↦ Real.pi * t / 2 := by ext t; ring
      rw [heq, mul_one] at hlin; exact hlin
    have h3 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * Real.cos (Real.pi * t / 2))
        ((Real.pi / 2) * (-Real.sin (Real.pi * x / 2) * (Real.pi / 2))) x :=
      h2.cos.const_mul (Real.pi / 2)
    convert h1.fun_sub h3 using 1; ring
  have hconcave : StrictConcaveOn ℝ (Set.Icc 0 (1 / 2)) f := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 (1 / 2)) (by dsimp [f]; fun_prop)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hderiv_eq : deriv f =
        fun t : ℝ ↦ 2 - 2 * t - (Real.pi / 2) * Real.cos (Real.pi * t / 2) := by
      ext t; exact (hf_deriv t).deriv
    change deriv (deriv f) x < 0
    rw [hderiv_eq, (hf_deriv2 x).deriv]
    have hsin_le : Real.sin (Real.pi * x / 2) ≤ Real.sqrt 2 / 2 := by
      rw [← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by nlinarith [Real.pi_pos, hx.2])
    have hsin_nn : 0 ≤ Real.sin (Real.pi * x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
        (by nlinarith [Real.pi_pos, hx.2])
    have hpi2 : (Real.pi / 2) ^ 2 < (315 / 200 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    nlinarith
  have hf0 : f 0 = 0 := by simp [f]
  have hf_half : 0 < f (1 / 2) := by
    dsimp [f]
    rw [show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    linarith
  rcases eq_or_lt_of_le hα2 with rfl | hα_lt
  · exact sub_pos.mp hf_half
  · have hcomb : (1 - 2 * α) • (0 : ℝ) + (2 * α) • (1 / 2 : ℝ) = α := by
      simp only [smul_eq_mul]; ring
    have hlt := hconcave.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
      (by linarith : 0 < 1 - 2 * α) (by linarith : 0 < 2 * α) (by ring)
    rw [hcomb, hf0] at hlt
    simp only [smul_eq_mul, mul_zero, zero_add] at hlt
    exact sub_pos.mp ((mul_pos (by linarith) hf_half).trans hlt)

/-- On `Γ₁`, the special-direction parameter satisfies `μ(a, α / (2 - α)) = a / (2 * α)` and
`|μ(a, α / (2 - α))| < 1`. -/
theorem specialDirParam_on_gamma1 {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ gamma1Set T) :
    specialDirParam a b = a / (2 * foldAlpha T) ∧ |specialDirParam a b| < 1 := by
  rw [gamma1Set_def] at hab
  rcases hab with ⟨t, ht, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  set α : ℝ := foldAlpha T
  have hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨foldAlpha_pos T, foldAlpha_le_half hT⟩
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hμ : specialDirParam a (α / (2 - α)) = a / (2 * α) := by
    rw [specialDirParam_def]; field_simp [hα.1.ne', h2α.ne']; ring
  refine ⟨hμ, ?_⟩
  rw [hμ, abs_div, abs_of_pos (mul_pos two_pos hα.1), div_lt_one (mul_pos two_pos hα.1)]
  have habs_le : |a| ≤ 2 / (2 - α) * Real.sin (Real.pi * α / 2) := abs_le.mpr ht
  have hlt : 2 / (2 - α) * Real.sin (Real.pi * α / 2) < 2 * α := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2α]
    linarith [sin_pi_alpha_div_two_lt_alpha_mul_two_sub hα]
  exact habs_le.trans_lt hlt

/-- Every point `(a, b) ∈ gamma1Set T` admits a unique special direction `φhat ∈ [0, π / T)`. -/
theorem exists_unique_specialDirection_on_gamma1 {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ gamma1Set T) :
    ∃! φhat : ℝ, IsSpecialDirection T a b φhat ∧
      boundaryDistSq T a b φhat = specialDirVal a b := by
  have hb : 0 < b := by
    rw [gamma1Set_def] at hab
    rcases hab with ⟨_, _, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
    exact div_pos (foldAlpha_pos T) (by linarith [foldAlpha_le_half hT])
  have hμ := (specialDirParam_on_gamma1 hT hab).2
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hμ
  obtain ⟨φhat, ⟨hmem, hcos, hval⟩, _⟩ :=
    exists_unique_specialDir_angle hT a hb hlo.le hhi
  have hsp : IsSpecialDirection T a b φhat :=
    (isSpecialDirection_iff_of_pos hT a hb φhat).mpr ⟨hmem, Or.inl hcos⟩
  refine ⟨φhat, ⟨hsp, hval⟩, ?_⟩
  rintro φ' ⟨hsp', _⟩
  exact unique_isSpecialDirection hT a hb hsp' hsp

/-- Special-direction value on `Γ₁` in terms of `t` and `α = foldAlpha T`. -/
theorem specialDirVal_on_gamma1 {T : ℕ} (hT : 1 ≤ T) (t : ℝ) :
    specialDirVal t (foldAlpha T / (2 - foldAlpha T)) =
      4 * (1 - foldAlpha T) ^ 2 / (2 - foldAlpha T) ^ 2 *
        (1 - (2 - foldAlpha T) / (4 * foldAlpha T) * t ^ 2) := by
  have hα0 : foldAlpha T ≠ 0 := (foldAlpha_pos T).ne'
  have h2α : 2 - foldAlpha T ≠ 0 := by linarith [foldAlpha_le_half hT]
  rw [specialDirVal_def]; field_simp [hα0, h2α]; ring

/-- Minimum of `boundaryDistSq` on `Γ₁` is bounded below by the generalized Suffridge
trinomial's squared special-direction distance `R²`. -/
theorem boundaryDistSq_ge_suffridge_on_gamma1 {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ gamma1Set T) (φ : ℝ) :
    4 * (1 - foldAlpha T) ^ 2 / (2 - foldAlpha T) ^ 2 *
        (1 - 1 / (foldAlpha T * (2 - foldAlpha T)) * Real.sin (Real.pi * foldAlpha T / 2) ^ 2) ≤
      boundaryDistSq T a b φ := by
  rw [gamma1Set_def] at hab
  rcases hab with ⟨t, ht, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  set α : ℝ := foldAlpha T
  have hα0 : 0 < α := foldAlpha_pos T
  have hα2 : α ≤ 1 / 2 := foldAlpha_le_half hT
  have h2α : 0 < 2 - α := by linarith
  have hb : 0 < α / (2 - α) := div_pos hα0 h2α
  have h1 := specialDirVal_le_boundaryDistSq T a hb φ
  rw [specialDirVal_on_gamma1 hT a] at h1
  have habs_le : |a| ≤ 2 / (2 - α) * Real.sin (Real.pi * α / 2) := abs_le.mpr ht
  have ha2_le : a ^ 2 ≤ (2 / (2 - α) * Real.sin (Real.pi * α / 2)) ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) habs_le 2
  have hterm : (2 - α) / (4 * α) * a ^ 2 ≤
      1 / (α * (2 - α)) * Real.sin (Real.pi * α / 2) ^ 2 := by
    have hrhs : (2 - α) / (4 * α) * (2 / (2 - α) * Real.sin (Real.pi * α / 2)) ^ 2 =
        1 / (α * (2 - α)) * Real.sin (Real.pi * α / 2) ^ 2 := by
      field_simp [hα0.ne', h2α.ne']; ring
    rw [← hrhs]
    exact mul_le_mul_of_nonneg_left ha2_le (by positivity)
  have hpref : 0 ≤ 4 * (1 - α) ^ 2 / (2 - α) ^ 2 := by positivity
  exact (mul_le_mul_of_nonneg_left (by linarith) hpref).trans h1

/-- Strict Koebe lower bound on `Γ₁`: `trinomialKoebeRadius T ^ 2 < boundaryDistSq T a b φ` for
every `(a, b) ∈ gamma1Set T` and `φ : ℝ`. -/
theorem boundaryDistSq_gt_koebeRadius_sq_on_gamma1 {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ gamma1Set T) (φ : ℝ) :
    trinomialKoebeRadius T ^ 2 < boundaryDistSq T a b φ := by
  have hα : foldAlpha T ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨foldAlpha_pos T, foldAlpha_le_half hT⟩
  rw [trinomialKoebeRadius_eq_alpha]
  exact (lemma_5_2_suffridge_gt_koebeSq hα).trans_le
    (boundaryDistSq_ge_suffridge_on_gamma1 hT hab φ)

end Papers.arxiv_2206_01697
