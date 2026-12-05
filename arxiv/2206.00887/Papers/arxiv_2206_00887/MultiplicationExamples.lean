module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Kruse, Christian Seifert, "A note
   on the Lumer--Phillips theorem for bi-continuous semigroups", arXiv:2206.00887,
   https://arxiv.org/abs/2206.00887, DOI: https://doi.org/10.4171/ZAA/1709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.BoundedContinuousSaks
public import PaperLib.Analysis.Semigroups.BiContinuous
public import PaperLib.Analysis.Semigroups.BiContinuousGeneration
public import Papers.arxiv_2206_00887.LumerPhillips
public import Papers.arxiv_2206_00887.SaksExamples

/-!
# Section 3 (Multiplication Operator Examples): Examples 3.14, 3.16, and 3.20

This module formalizes the multiplication operator examples in Section 3 of Karsten Kruse and
Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous semigroups*
(`arXiv:2206.00887v1`, `lumer_phillips-rev01.tex`, lines 774–813,
849–880, 947–955), using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`arXiv:2206.00887v1`)

* Example 3.14 (`ex:multiplication_complete`, lines 777–813): `mulOperatorDomain`, `mulOperator`,
  `mulOperatorResolvent`, `mulOperator_surjective_of_notMem_closure_range`,
  `mulOperator_isSeminormDissipative_strictSeminorms`,
  `mulOperator_isSeminormDissipative_strictUnitSeminorms`, `mulOperator_isBiDenseDomain`,
  `mulOperator_isClosed_mixed`, `example3_14_multiplication_complete`
* Example 3.16 (`ex:multiplication_dual`, lines 849–880):
  `norm_mixedDualToNormDual_boundedContinuousSaksNatMixedDualEquiv`,
  `mulOperator_nat_dual_dissipative`, `example3_16_multiplication_dual`
* Example 3.20 (`ex:multiplication_semi_reflexive`, lines 947–955):
  `example3_20_multiplication_semi_reflexive`
-/

public section

namespace Papers.arxiv_2206_00887

open Filter Function Set Topology LocallyConvex
open scoped BoundedContinuousFunction ENNReal NNReal

universe v

/-! ### 1. Example 3.14 (`ex:multiplication_complete`): Multiplication Operator `M_q` -/

section Example3_14

variable {Ω : Type v} [TopologicalSpace Ω]

/-- Domain `D(M_q) = {f ∈ C_b(Ω, ℂ) | q · f ∈ C_b(Ω, ℂ)}` of the multiplication operator `M_q`. -/
def mulOperatorDomain (q : C(Ω, ℂ)) : Submodule ℂ (Ω →ᵇ ℂ) where
  carrier := {f : Ω →ᵇ ℂ | ∃ g : Ω →ᵇ ℂ, ∀ x : Ω, g x = q x * f x}
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    exact ⟨g₁ + g₂, fun x ↦ by simp [hg₁ x, hg₂ x, mul_add]⟩
  zero_mem' := ⟨0, fun x ↦ by simp⟩
  smul_mem' := by
    rintro c f ⟨g, hg⟩
    exact ⟨c • g, fun x ↦ by simp [hg x]; ring⟩

@[simp]
theorem mem_mulOperatorDomain_iff (q : C(Ω, ℂ)) (f : Ω →ᵇ ℂ) :
    f ∈ mulOperatorDomain q ↔ ∃ g : Ω →ᵇ ℂ, ∀ x : Ω, g x = q x * f x :=
  Iff.rfl

/-- The multiplication operator `(M_q, D(M_q))` on `C_b(Ω, ℂ)` defined by `(M_q f)(x) = q(x) f(x)`
(`ex:multiplication_complete`, `lumer_phillips-rev01.tex:779–783`). -/
noncomputable def mulOperator (q : C(Ω, ℂ)) : (Ω →ᵇ ℂ) →ₗ.[ℂ] (Ω →ᵇ ℂ) where
  domain := mulOperatorDomain q
  toFun :=
    { toFun := fun f ↦ Classical.choose f.2
      map_add' := fun f₁ f₂ ↦ by
        ext x
        have h1 := Classical.choose_spec f₁.2 x
        have h2 := Classical.choose_spec f₂.2 x
        have h12 := Classical.choose_spec (f₁ + f₂).2 x
        simp only [FunLike.coe_add, Pi.add_apply] at h12 ⊢
        rw [h12, h1, h2]
        change q x * (f₁.1 x + f₂.1 x) = q x * f₁.1 x + q x * f₂.1 x
        ring
      map_smul' := fun c f ↦ by
        ext x
        have hf := Classical.choose_spec f.2 x
        have hcf := Classical.choose_spec (c • f).2 x
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hcf ⊢
        rw [hcf, hf]
        change q x * (c * f.1 x) = c * (q x * f.1 x)
        ring }

@[simp]
theorem mulOperator_apply (q : C(Ω, ℂ)) (f : (mulOperator q).domain) (x : Ω) :
    mulOperator q f x = q x * f.1 x :=
  Classical.choose_spec f.2 x

private lemma exists_pos_le_norm_sub_of_notMem_closure (q : C(Ω, ℂ)) {lam : ℂ}
    (hlam : lam ∉ closure (Set.range q)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Ω, δ ≤ ‖lam - q x‖ := by
  rw [Metric.mem_closure_iff] at hlam
  push Not at hlam
  obtain ⟨δ, hδ, hdist⟩ := hlam
  refine ⟨δ, hδ, fun x ↦ ?_⟩
  simpa [dist_eq_norm] using hdist (q x) (mem_range_self x)

/-- Explicit resolvent `R(λ, M_q) f = (λ - q)⁻¹ · f` for `λ ∈ ℂ \ closure(q(Ω))`
(`ex:multiplication_complete`, `lumer_phillips-rev01.tex:784–789`). -/
noncomputable def mulOperatorResolvent (q : C(Ω, ℂ)) {lam : ℂ}
    (hlam : lam ∉ closure (Set.range q)) : (Ω →ᵇ ℂ) →L[ℂ] (Ω →ᵇ ℂ) := by
  let δ : ℝ := Classical.choose (exists_pos_le_norm_sub_of_notMem_closure q hlam)
  have hδ : 0 < δ ∧ ∀ x : Ω, δ ≤ ‖lam - q x‖ :=
    Classical.choose_spec (exists_pos_le_norm_sub_of_notMem_closure q hlam)
  have hne : ∀ x : Ω, lam - q x ≠ 0 := fun x h0 ↦ by
    have := hδ.2 x
    rw [h0, norm_zero] at this
    linarith [hδ.1]
  have hinv_cont : Continuous (fun x : Ω ↦ (lam - q x)⁻¹) :=
    (continuous_const.sub q.continuous).inv₀ hne
  have hinv_bd : ∀ x : Ω, ‖(lam - q x)⁻¹‖ ≤ δ⁻¹ := fun x ↦ by
    rw [norm_inv]
    exact inv_anti₀ hδ.1 (hδ.2 x)
  let R_lin : (Ω →ᵇ ℂ) →ₗ[ℂ] (Ω →ᵇ ℂ) :=
    { toFun := fun f ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun x ↦ (lam - q x)⁻¹ * f x, hinv_cont.mul f.continuous⟩ (2 * (δ⁻¹ * ‖f‖))
          fun x y ↦ by
            change dist ((lam - q x)⁻¹ * f x) ((lam - q y)⁻¹ * f y) ≤ 2 * (δ⁻¹ * ‖f‖)
            rw [dist_eq_norm]
            calc ‖(lam - q x)⁻¹ * f x - (lam - q y)⁻¹ * f y‖
                ≤ ‖(lam - q x)⁻¹ * f x‖ + ‖(lam - q y)⁻¹ * f y‖ := norm_sub_le _ _
              _ = ‖(lam - q x)⁻¹‖ * ‖f x‖ + ‖(lam - q y)⁻¹‖ * ‖f y‖ := by
                  rw [norm_mul, norm_mul]
              _ ≤ δ⁻¹ * ‖f‖ + δ⁻¹ * ‖f‖ := add_le_add
                  (mul_le_mul (hinv_bd x) (f.norm_coe_le_norm x) (norm_nonneg _)
                    (inv_nonneg.mpr hδ.1.le))
                  (mul_le_mul (hinv_bd y) (f.norm_coe_le_norm y) (norm_nonneg _)
                    (inv_nonneg.mpr hδ.1.le))
              _ = 2 * (δ⁻¹ * ‖f‖) := by ring
      map_add' := fun f g ↦ by ext x; simp [mul_add]
      map_smul' := fun c f ↦ by ext x; simp; ring }
  exact LinearMap.mkContinuous R_lin δ⁻¹ fun f ↦ by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (inv_nonneg.mpr hδ.1.le)
      (norm_nonneg f))).mpr fun x ↦ ?_
    change ‖(lam - q x)⁻¹ * f x‖ ≤ δ⁻¹ * ‖f‖
    rw [norm_mul]
    exact mul_le_mul (hinv_bd x) (f.norm_coe_le_norm x) (norm_nonneg _) (inv_nonneg.mpr hδ.1.le)

@[simp]
theorem mulOperatorResolvent_apply (q : C(Ω, ℂ)) {lam : ℂ}
    (hlam : lam ∉ closure (Set.range q)) (f : Ω →ᵇ ℂ) (x : Ω) :
    mulOperatorResolvent q hlam f x = (lam - q x)⁻¹ * f x := by
  dsimp only [mulOperatorResolvent]
  rfl

theorem mulOperatorResolvent_mem_domain (q : C(Ω, ℂ)) {lam : ℂ}
    (hlam : lam ∉ closure (Set.range q)) (f : Ω →ᵇ ℂ) :
    mulOperatorResolvent q hlam f ∈ (mulOperator q).domain := by
  obtain ⟨δ, hδ, hbd⟩ := exists_pos_le_norm_sub_of_notMem_closure q hlam
  refine ⟨lam • mulOperatorResolvent q hlam f - f, fun x ↦ ?_⟩
  have hne : lam - q x ≠ 0 := fun h0 ↦ by
    have := hbd x; rw [h0, norm_zero] at this; linarith
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mulOperatorResolvent_apply]
  field_simp [hne]
  ring

theorem mulOperator_sub_resolvent (q : C(Ω, ℂ)) {lam : ℂ}
    (hlam : lam ∉ closure (Set.range q)) (f : Ω →ᵇ ℂ) :
    lam • mulOperatorResolvent q hlam f -
        mulOperator q ⟨mulOperatorResolvent q hlam f,
          mulOperatorResolvent_mem_domain q hlam f⟩ = f := by
  obtain ⟨δ, hδ, hbd⟩ := exists_pos_le_norm_sub_of_notMem_closure q hlam
  ext x
  have hne : lam - q x ≠ 0 := fun h0 ↦ by
    have := hbd x; rw [h0, norm_zero] at this; linarith
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mulOperator_apply, mulOperatorResolvent_apply]
  field_simp [hne]

theorem mulOperator_resolvent_sub (q : C(Ω, ℂ)) {lam : ℂ}
    (hlam : lam ∉ closure (Set.range q)) (f : (mulOperator q).domain) :
    mulOperatorResolvent q hlam (lam • (f : Ω →ᵇ ℂ) - mulOperator q f) = f := by
  obtain ⟨δ, hδ, hbd⟩ := exists_pos_le_norm_sub_of_notMem_closure q hlam
  ext x
  have hne : lam - q x ≠ 0 := fun h0 ↦ by
    have := hbd x; rw [h0, norm_zero] at this; linarith
  simp only [mulOperatorResolvent_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, mulOperator_apply]
  field_simp [hne]

/-- For every `λ ∈ ℂ \ closure(q(Ω))`, `λ - M_q : D(M_q) → C_b(Ω)` is surjective
(`ex:multiplication_complete`, `lumer_phillips-rev01.tex:788–789`). -/
theorem mulOperator_surjective_of_notMem_closure_range (q : C(Ω, ℂ)) {lam : ℂ}
    (hlam : lam ∉ closure (Set.range q)) :
    Function.Surjective (fun f : (mulOperator q).domain ↦ lam • (f : Ω →ᵇ ℂ) - mulOperator q f) :=
  fun g ↦ ⟨⟨mulOperatorResolvent q hlam g, mulOperatorResolvent_mem_domain q hlam g⟩,
    mulOperator_sub_resolvent q hlam g⟩

theorem notMem_closure_range_of_re_nonpos {q : C(Ω, ℂ)} (hq : ∀ x : Ω, (q x).re ≤ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    (algebraMap ℝ ℂ lam) ∉ closure (Set.range q) := by
  rw [Metric.mem_closure_iff]
  push Not
  refine ⟨lam, hlam, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [dist_eq_norm]
  have hre : lam ≤ (algebraMap ℝ ℂ lam - q x).re := by
    simp only [Complex.sub_re, Complex.coe_algebraMap, Complex.ofReal_re]
    linarith [hq x]
  exact hre.trans (Complex.re_le_norm _)

theorem mulOperator_isSeminormDissipative_strictSeminorms {q : C(Ω, ℂ)}
    (hq : ∀ x : Ω, (q x).re ≤ 0) :
    (mulOperator q).IsSeminormDissipative (strictSeminorms ℂ Ω) := by
  rw [LinearPMap.isSeminormDissipative_iff]
  intro lam hlam f p hp
  obtain ⟨ν, hν, rfl⟩ := (mem_strictSeminorms_iff ℂ).mp hp
  have hle_rhs : 0 ≤ lam⁻¹ * strictSeminorm ℂ hν (algebraMap ℝ ℂ lam • (f : Ω →ᵇ ℂ) -
      mulOperator q f) :=
    mul_nonneg (inv_nonneg.mpr hlam.le) (apply_nonneg _ _)
  have hdiv : strictSeminorm ℂ hν (f : Ω →ᵇ ℂ) ≤
      lam⁻¹ * strictSeminorm ℂ hν (algebraMap ℝ ℂ lam • (f : Ω →ᵇ ℂ) - mulOperator q f) := by
    rw [strictSeminorm_le_iff ℂ hν hle_rhs]
    intro x
    have hre : lam ≤ ‖algebraMap ℝ ℂ lam - q x‖ := by
      have h1 : lam ≤ (algebraMap ℝ ℂ lam - q x).re := by
        simp only [Complex.sub_re, Complex.coe_algebraMap, Complex.ofReal_re]
        linarith [hq x]
      exact h1.trans (Complex.re_le_norm _)
    have hpt : lam * (‖f.1 x‖ * ν x) ≤
        ‖(algebraMap ℝ ℂ lam • (f : Ω →ᵇ ℂ) - mulOperator q f) x‖ * ν x := by
      have hval : (algebraMap ℝ ℂ lam • (f : Ω →ᵇ ℂ) - mulOperator q f) x =
          (algebraMap ℝ ℂ lam - q x) * f.1 x := by
        simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          mulOperator_apply]
        ring
      rw [hval, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hre (norm_nonneg _)) ((isVanishingWeight_iff.mp hν).1 x)
    have hbound := mul_le_strictSeminorm ℂ hν
      (algebraMap ℝ ℂ lam • (f : Ω →ᵇ ℂ) - mulOperator q f) x
    exact (le_inv_mul_iff₀ hlam).mpr (hpt.trans hbound)
  exact (le_inv_mul_iff₀ hlam).mp hdiv

theorem mulOperator_isSeminormDissipative_strictUnitSeminorms {q : C(Ω, ℂ)}
    (hq : ∀ x : Ω, (q x).re ≤ 0) :
    (mulOperator q).IsSeminormDissipative (strictUnitSeminorms ℂ Ω) := by
  rw [LinearPMap.isSeminormDissipative_iff]
  intro lam hlam f p hp
  obtain ⟨ν, hν, _, rfl⟩ := (mem_strictUnitSeminorms_iff ℂ).mp hp
  exact (LinearPMap.isSeminormDissipative_iff _ _).mp
    (mulOperator_isSeminormDissipative_strictSeminorms hq) hlam f _
    ((mem_strictSeminorms_iff ℂ).mpr ⟨ν, hν, rfl⟩)

/-- For `Re q ≤ 0`, `D(M_q)` is bi-dense (hence `β₀`-dense) in `(C_b(Ω), ‖·‖_∞, τ_co)`, witnessed
by `g_n(x) = (n + 1) / ((n + 1) - q(x)) · f(x)`. -/
theorem mulOperator_isBiDenseDomain {q : C(Ω, ℂ)} (hq : ∀ x : Ω, (q x).re ≤ 0) :
    (boundedContinuousSaks ℂ Ω).IsBiDenseDomain (mulOperator q) := by
  rw [SaksSpace.isBiDenseDomain_iff]
  intro f
  have hpos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let R (n : ℕ) := mulOperatorResolvent q (notMem_closure_range_of_re_nonpos hq (hpos n))
  let u (n : ℕ) : (mulOperator q).domain :=
    ⟨algebraMap ℝ ℂ ((n : ℝ) + 1) • R n f,
      (mulOperator q).domain.smul_mem _ (mulOperatorResolvent_mem_domain q _ f)⟩
  refine ⟨u, ?_, ?_⟩
  · refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨‖f‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦ ?_
    have hu_x : (u n).1 x = ((n : ℝ) + 1 : ℂ) * ((((n : ℝ) + 1 : ℂ) - q x)⁻¹ * f x) := by
      simp [u, R]
    rw [hu_x, norm_mul, norm_mul, norm_inv]
    have hre : (n : ℝ) + 1 ≤ ‖((n : ℝ) + 1 : ℂ) - q x‖ := by
      have h1 : (n : ℝ) + 1 ≤ (((n : ℝ) + 1 : ℂ) - q x).re := by
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
        linarith [hq x]
      exact h1.trans (Complex.re_le_norm _)
    have hnorm_n : ‖((n : ℝ) + 1 : ℂ)‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℝ) + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos n)]
    rw [hnorm_n]
    have hratio : ((n : ℝ) + 1) * ‖((n : ℝ) + 1 : ℂ) - q x‖⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ ((hpos n).trans_le hre), one_mul]
      exact hre
    calc ((n : ℝ) + 1) * (‖((n : ℝ) + 1 : ℂ) - q x‖⁻¹ * ‖f x‖)
        = (((n : ℝ) + 1) * ‖((n : ℝ) + 1 : ℂ) - q x‖⁻¹) * ‖f x‖ := by ring
      _ ≤ 1 * ‖f‖ := mul_le_mul hratio (f.norm_coe_le_norm x) (norm_nonneg _) zero_le_one
      _ = ‖f‖ := one_mul _
  · have hws := (isNormingSeminormSystem_compactOpenSeminorms ℂ Ω).isSeminormSystem.withSeminorms
    change Tendsto (fun n ↦ toWithLinTop ℂ (boundedContinuousSaks ℂ Ω).coarseTopology (u n).1)
      atTop (𝓝 (toWithLinTop ℂ (boundedContinuousSaks ℂ Ω).coarseTopology f))
    rw [boundedContinuousSaks_coarseTopology, hws.tendsto_nhds _ _]
    rintro ⟨p, hp⟩ ε hε
    obtain ⟨K, hK, rfl⟩ := (mem_compactOpenSeminorms_iff ℂ).mp hp
    obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖q x‖ ≤ M := by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
      · obtain ⟨x₀, _, hx₀⟩ :=
          hK.exists_isMaxOn hKne (continuous_norm.comp q.continuous).continuousOn
        exact ⟨‖q x₀‖, norm_nonneg _, fun x hx ↦ hx₀ hx⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (M * ‖f‖ / ε)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    change boundedCompactSupSeminorm ℂ K hK ((u n).1 - f) < ε
    have hle : boundedCompactSupSeminorm ℂ K hK ((u n).1 - f) ≤ M * ‖f‖ / ((n : ℝ) + 1) := by
      rw [boundedCompactSupSeminorm_le_iff ℂ hK (by positivity)]
      intro x hx
      have hre : (n : ℝ) + 1 ≤ ‖((n : ℝ) + 1 : ℂ) - q x‖ := by
        have h1 : (n : ℝ) + 1 ≤ (((n : ℝ) + 1 : ℂ) - q x).re := by
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
          linarith [hq x]
        exact h1.trans (Complex.re_le_norm _)
      have hne : ((n : ℝ) + 1 : ℂ) - q x ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hre; linarith [hpos n]
      have hdiff : ((u n).1 - f) x = q x * (((n : ℝ) + 1 : ℂ) - q x)⁻¹ * f x := by
        have hu_x : (u n).1 x = ((n : ℝ) + 1 : ℂ) * ((((n : ℝ) + 1 : ℂ) - q x)⁻¹ * f x) := by
          simp [u, R]
        rw [FunLike.coe_sub, Pi.sub_apply, hu_x]
        field_simp [hne]
        ring
      rw [hdiff, norm_mul, norm_mul, norm_inv]
      calc ‖q x‖ * ‖((n : ℝ) + 1 : ℂ) - q x‖⁻¹ * ‖f x‖
          ≤ M * ((n : ℝ) + 1)⁻¹ * ‖f‖ := by
            refine mul_le_mul (mul_le_mul (hM x hx) (inv_anti₀ (hpos n) hre)
              (inv_nonneg.mpr (norm_nonneg _)) hM0) (f.norm_coe_le_norm x) (norm_nonneg _)
              (by positivity)
        _ = M * ‖f‖ / ((n : ℝ) + 1) := by ring
    refine hle.trans_lt ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := hpos n
    rw [div_lt_iff₀ hn_pos]
    have hlt : M * ‖f‖ / ε < (n : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast (show N ≤ n + 1 by omega))
    have h1 := (div_lt_iff₀ hε).mp hlt
    linarith

/-- For `Re q ≤ 0`, `(M_q, D(M_q))` is `β₀`-closed (`ex:multiplication_complete`, via Proposition
3.7(b) and `Ran(1 - M_q) = C_b(Ω)`). -/
theorem mulOperator_isClosed_mixed {q : C(Ω, ℂ)} (hq : ∀ x : Ω, (q x).re ≤ 0) :
    ((mulOperator q).conj
      (toWithLinTop ℂ (boundedContinuousSaks ℂ Ω).mixedTopology)).IsClosed := by
  have hΓ : IsSeminormSystem ℂ (boundedContinuousSaks ℂ Ω).mixedTopology (strictSeminorms ℂ Ω) := by
    rw [← strictTopology_eq_mixedTopology_boundedContinuousSaks]
    exact isSeminormSystem_strictSeminorms ℂ Ω
  have hsurj : Function.Surjective (fun f : (mulOperator q).domain ↦
      algebraMap ℝ ℂ 1 • (f : Ω →ᵇ ℂ) - mulOperator q f) :=
    mulOperator_surjective_of_notMem_closure_range q
      (notMem_closure_range_of_re_nonpos hq zero_lt_one)
  exact (prop3_7_closed_of_closed_range hΓ
    (mulOperator_isSeminormDissipative_strictSeminorms hq)).1
    ⟨1, zero_lt_one, by
      rw [hsurj.range_eq]
      exact @isClosed_univ _ (boundedContinuousSaks ℂ Ω).mixedTopology⟩

/-- Shared conclusion for Examples 3.14, 3.16, and 3.20: `(M_q, D(M_q))` generates a
`β₀`-strongly continuous, `β₀`-equicontinuous semigroup `U` on `S.Mixed` and a
`τ_co`-bi-continuous, `(‖·‖_∞, τ_co)`-equitight contraction semigroup `T` with
`T.generator = M_q`. -/
abbrev MulOperatorGenerates (q : C(Ω, ℂ)) : Prop :=
  let S := boundedContinuousSaks ℂ Ω
  let e := toWithLinTop ℂ S.mixedTopology
  ∃ (U : LCSemigroup ℂ S.Mixed) (T : BiContinuousSemigroup S),
    IsEquicontinuousFamily ℝ≥0 (fun t ↦ (U t).toLinearMap) ∧
    T.IsContraction ∧
    S.IsEquitightFamily ℝ≥0 (fun t ↦ (T t).toLinearMap) ∧
    U.lcGenerator = (mulOperator q).conj e ∧
    T.generator = mulOperator q

/-- **Example 3.14** (`ex:multiplication_complete`, `lumer_phillips-rev01.tex:777–813`): for a
Hausdorff `k_ℝ`-space `Ω` and `q ∈ C(Ω, ℂ)` with `∀ x, Re(q x) ≤ 0`, the multiplication operator
`(M_q, D(M_q))` on `(C_b(Ω), ‖·‖_∞, τ_co)` is `β₀`-closed, `β₀`-densely defined, and dissipative
for both `strictSeminorms` and the norming system `strictUnitSeminorms`. By Theorem 3.10 (a)–(c),
`M_q` generates a `β₀`-strongly continuous, `β₀`-equicontinuous semigroup `U` and a
`τ_co`-bi-continuous, `(‖·‖_∞, τ_co)`-equitight contraction semigroup `T` with `T.generator = M_q`.
-/
theorem example3_14_multiplication_complete [IsKRSpace Ω] {q : C(Ω, ℂ)}
    (hq : ∀ x : Ω, (q x).re ≤ 0) :
    MulOperatorGenerates q := by
  let S := boundedContinuousSaks ℂ Ω
  let e := toWithLinTop ℂ S.mixedTopology
  have _ : CompleteSpace S.Mixed := completeSpace_boundedContinuousSaks_mixed ℂ Ω
  have hnorm : IsNormingSeminormSystem ℂ S.mixedTopology (strictUnitSeminorms ℂ Ω) := by
    rw [← strictTopology_eq_mixedTopology_boundedContinuousSaks]
    exact isNormingSeminormSystem_strictUnitSeminorms ℂ Ω
  have hD : Dense (((mulOperator q).conj e).domain : Set S.Mixed) :=
    (mulOperator_isBiDenseDomain hq).dense_mixed
  have hclosed : ((mulOperator q).conj e).IsClosed := mulOperator_isClosed_mixed hq
  have hcl_eq : ((mulOperator q).conj e).closure = (mulOperator q).conj e :=
    LinearPMap.eq_of_eq_graph
      (hclosed.isClosable.graph_closure_eq_closure_graph.symm.trans
        hclosed.submodule_topologicalClosure_eq)
  have hrange : ∃ lam : ℝ, 0 < lam ∧ Dense (Set.range fun f : (mulOperator q).domain ↦
      e (algebraMap ℝ ℂ lam • (f : Ω →ᵇ ℂ) - mulOperator q f)) := by
    refine ⟨1, zero_lt_one, ?_⟩
    have hsurj := mulOperator_surjective_of_notMem_closure_range q
      (notMem_closure_range_of_re_nonpos hq zero_lt_one)
    have hset : Set.range (fun f : (mulOperator q).domain ↦
        e (algebraMap ℝ ℂ 1 • (f : Ω →ᵇ ℂ) - mulOperator q f)) = Set.univ := by
      ext y; simp only [Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨f, hf⟩ := hsurj (e.symm y)
      dsimp only at hf
      exact ⟨f, by rw [hf, toWithLinTop_apply_symm]⟩
    rw [hset]
    exact dense_univ
  obtain ⟨U, T, hU_equi, hT_contr, hT_equitight, hU_gen, hT_gen⟩ :=
    lumer_phillips_mixed_type_norming S hnorm hD
      (mulOperator_isSeminormDissipative_strictUnitSeminorms hq) hrange
  refine ⟨U, T, hU_equi, hT_contr, hT_equitight, ?_, ?_⟩
  · rw [hU_gen, hcl_eq]
  · rw [hT_gen, hcl_eq, LinearPMap.conj_symm_conj]

end Example3_14

/-! ### 2. Example 3.16 (`ex:multiplication_dual`): Multiplication Operator via Dual `ℓ¹` -/

section Example3_16

private lemma lpOne_norm_eq_tsum_complex (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    ‖a‖ = ∑' n : ℕ, ‖a n‖ := by
  have h := lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by norm_num) a
  simpa using h

private lemma lpOne_summable_norm_complex (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖a n‖) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp a)
  simpa using h

private lemma lpOne_summable_mul_complex (f : ℕ →ᵇ ℂ) (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    Summable (fun n : ℕ ↦ a n * f n) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((lpOne_summable_norm_complex a).mul_right ‖f‖)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm n) (norm_nonneg _)

/-- The dual norm `‖·‖_{X_γ'}` on `(C_b(ℕ), β₀)'` agrees with the `ℓ¹`-norm under
`boundedContinuousSaksNatMixedDualEquiv`. -/
theorem norm_mixedDualToNormDual_boundedContinuousSaksNatMixedDualEquiv
    (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    ‖(boundedContinuousSaks ℂ ℕ).mixedDualToNormDual
        (boundedContinuousSaksNatMixedDualEquiv ℂ a)‖ = ‖a‖ := by
  let S := boundedContinuousSaks ℂ ℕ
  let φ := S.mixedDualToNormDual (boundedContinuousSaksNatMixedDualEquiv ℂ a)
  have hφ_apply (f : ℕ →ᵇ ℂ) : φ f = ∑' n : ℕ, a n * f n := by
    rw [SaksSpace.mixedDualToNormDual_apply, boundedContinuousSaksNatMixedDualEquiv_apply,
      toWithLinTop_symm_apply]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun f ↦ ?_
    rw [hφ_apply]
    calc ‖∑' n : ℕ, a n * f n‖
        ≤ ∑' n : ℕ, ‖a n * f n‖ := norm_tsum_le_tsum_norm (lpOne_summable_mul_complex f a).norm
      _ ≤ ∑' n : ℕ, ‖a n‖ * ‖f‖ := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) (lpOne_summable_mul_complex f a).norm
            ((lpOne_summable_norm_complex a).mul_right ‖f‖)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm n) (norm_nonneg _)
      _ = (∑' n : ℕ, ‖a n‖) * ‖f‖ := tsum_mul_right
      _ = ‖a‖ * ‖f‖ := by rw [lpOne_norm_eq_tsum_complex]
  · rw [lpOne_norm_eq_tsum_complex]
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    let fN : ℕ →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
      ⟨fun n ↦ if n < N ∧ a n ≠ 0 then starRingEnd ℂ (a n) / (‖a n‖ : ℂ) else 0,
        continuous_of_discreteTopology⟩ 2
      fun n m ↦ by
        rw [dist_eq_norm]
        have hle1 (k : ℕ) :
            ‖if k < N ∧ a k ≠ 0 then starRingEnd ℂ (a k) / (‖a k‖ : ℂ) else 0‖ ≤ 1 := by
          split_ifs with h
          · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h.2)]
          · simp
        calc ‖(if n < N ∧ a n ≠ 0 then starRingEnd ℂ (a n) / (‖a n‖ : ℂ) else 0) -
              (if m < N ∧ a m ≠ 0 then starRingEnd ℂ (a m) / (‖a m‖ : ℂ) else 0)‖
            ≤ ‖if n < N ∧ a n ≠ 0 then starRingEnd ℂ (a n) / (‖a n‖ : ℂ) else 0‖ +
              ‖if m < N ∧ a m ≠ 0 then starRingEnd ℂ (a m) / (‖a m‖ : ℂ) else 0‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hle1 n) (hle1 m)
          _ = 2 := by norm_num
    have hfN_norm : ‖fN‖ ≤ 1 := by
      refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun n ↦ ?_
      change ‖if n < N ∧ a n ≠ 0 then starRingEnd ℂ (a n) / (‖a n‖ : ℂ) else 0‖ ≤ 1
      split_ifs with h
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h.2)]
      · simp
    have hval : φ fN = ((∑ n ∈ Finset.range N, ‖a n‖ : ℝ) : ℂ) := by
      rw [hφ_apply]
      have hterm (n : ℕ) : a n * fN n = if n < N then (‖a n‖ : ℂ) else 0 := by
        change a n * (if n < N ∧ a n ≠ 0 then starRingEnd ℂ (a n) / (‖a n‖ : ℂ) else 0) = _
        by_cases hn : n < N
        · by_cases ha : a n = 0
          · simp [hn, ha]
          · simp only [hn, ha, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            rw [mul_div_assoc', Complex.mul_conj', sq]
            have hne : (‖a n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
            exact mul_div_cancel_right₀ _ hne
        · simp [hn]
      simp_rw [hterm]
      rw [tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by
        simp [Finset.mem_range.not.mp hn])]
      have hsum : (∑ n ∈ Finset.range N, if n < N then (‖a n‖ : ℂ) else 0) =
          ∑ n ∈ Finset.range N, (‖a n‖ : ℂ) :=
        Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
      rw [hsum]
      push_cast
      rfl
    have hbd := φ.le_opNorm fN
    rw [hval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hbd
    exact hbd.trans (mul_le_of_le_one_right (norm_nonneg φ) hfN_norm)

/-- The `β₀`-dual operator `M_q'` of the multiplication operator `M_q` on `C_b(ℕ) = ℓ^∞` is
`‖·‖_{X_γ'}`-dissipative whenever `∀ n, Re(q n) ≤ 0` (`ex:multiplication_dual`,
`lumer_phillips-rev01.tex:864–877`). -/
theorem mulOperator_nat_dual_dissipative {q : C(ℕ, ℂ)} (hq : ∀ n : ℕ, (q n).re ≤ 0) :
    let S := boundedContinuousSaks ℂ ℕ
    let e := toWithLinTop ℂ S.mixedTopology
    let hD : Dense (((mulOperator q).conj e).domain : Set S.Mixed) :=
      (mulOperator_isBiDenseDomain hq).dense_mixed
    ∀ ⦃lam : ℝ⦄, 0 < lam →
      ∀ x' : (((mulOperator q).conj e).dualOperator hD).domain,
        lam * ‖S.mixedDualToNormDual (x' : StrongDual ℂ S.Mixed)‖ ≤
          ‖S.mixedDualToNormDual (algebraMap ℝ ℂ lam • (x' : StrongDual ℂ S.Mixed) -
            ((mulOperator q).conj e).dualOperator hD x')‖ := by
  intro S e hD lam hlam x'
  let eqv := boundedContinuousSaksNatMixedDualEquiv ℂ
  let a : lp (fun _ : ℕ ↦ ℂ) 1 := eqv.symm (x' : StrongDual ℂ S.Mixed)
  let b : lp (fun _ : ℕ ↦ ℂ) 1 := eqv.symm (((mulOperator q).conj e).dualOperator hD x')
  have hxa : (x' : StrongDual ℂ S.Mixed) = eqv a := (eqv.apply_symm_apply _).symm
  have hxb : ((mulOperator q).conj e).dualOperator hD x' = eqv b := (eqv.apply_symm_apply _).symm
  have hb_eq (n : ℕ) : b n = q n * a n := by
    let δn : ℕ →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
      ⟨fun k ↦ if k = n then (1 : ℂ) else 0, continuous_of_discreteTopology⟩ 1
      fun k m ↦ by
        rw [dist_eq_norm]
        by_cases hk : k = n <;> by_cases hm : m = n <;> simp [hk, hm]
    have hδn_dom : δn ∈ (mulOperator q).domain := by
      refine ⟨q n • δn, fun k ↦ ?_⟩
      change q n * (if k = n then (1 : ℂ) else 0) = q k * (if k = n then (1 : ℂ) else 0)
      by_cases hk : k = n
      · subst hk; simp
      · simp [hk]
    have hdual := ((mulOperator q).conj e).dualOperator_apply_apply hD x'
      ⟨e δn, LinearPMap.mem_conj_domain.mpr (by simpa using hδn_dom)⟩
    have hconj : ((mulOperator q).conj e)
        ⟨e δn, LinearPMap.mem_conj_domain.mpr (by simpa using hδn_dom)⟩ =
        e (mulOperator q ⟨δn, hδn_dom⟩) := by
      rw [LinearPMap.conj_apply]
      congr 1
    rw [hconj, hxa, hxb] at hdual
    have heqv_apply (c : lp (fun _ : ℕ ↦ ℂ) 1) (f : ℕ →ᵇ ℂ) :
        eqv c (e f) = ∑' k : ℕ, c k * f k := by
      dsimp only [eqv, e, S]
      rw [boundedContinuousSaksNatMixedDualEquiv_apply, toWithLinTop_symm_apply]
    rw [heqv_apply b δn, heqv_apply a (mulOperator q ⟨δn, hδn_dom⟩)] at hdual
    have hlhs : (∑' k : ℕ, b k * δn k) = b n := by
      have hterm : (fun k : ℕ ↦ b k * δn k) = fun k ↦ if k = n then b n else 0 := by
        ext k; change b k * (if k = n then (1 : ℂ) else 0) = _
        by_cases hk : k = n <;> simp [hk]
      rw [hterm, tsum_ite_eq]
    have hrhs : (∑' k : ℕ, a k * mulOperator q ⟨δn, hδn_dom⟩ k) = a n * q n := by
      have hterm : (fun k : ℕ ↦ a k * mulOperator q ⟨δn, hδn_dom⟩ k) =
          fun k ↦ if k = n then a n * q n else 0 := by
        ext k
        rw [mulOperator_apply]
        change a k * (q k * (if k = n then (1 : ℂ) else 0)) = _
        by_cases hk : k = n
        · subst hk; simp
        · simp [hk]
      rw [hterm, tsum_ite_eq]
    rw [hlhs, hrhs] at hdual
    simpa [mul_comm] using hdual
  have hsub_eq : algebraMap ℝ ℂ lam • (x' : StrongDual ℂ S.Mixed) -
      ((mulOperator q).conj e).dualOperator hD x' =
      eqv (algebraMap ℝ ℂ lam • a - b) := by
    rw [hxa, hxb, map_sub, map_smul]
  rw [hsub_eq, hxa, norm_mixedDualToNormDual_boundedContinuousSaksNatMixedDualEquiv,
    norm_mixedDualToNormDual_boundedContinuousSaksNatMixedDualEquiv,
    lpOne_norm_eq_tsum_complex, lpOne_norm_eq_tsum_complex, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) ((lpOne_summable_norm_complex a).mul_left lam)
    (lpOne_summable_norm_complex (algebraMap ℝ ℂ lam • a - b))
  have hcoord : (algebraMap ℝ ℂ lam • a - b) n = (algebraMap ℝ ℂ lam - q n) * a n := by
    rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hb_eq n]
    ring
  rw [hcoord, norm_mul]
  have hre : lam ≤ ‖algebraMap ℝ ℂ lam - q n‖ := by
    have h1 : lam ≤ (algebraMap ℝ ℂ lam - q n).re := by
      simp only [Complex.sub_re, Complex.coe_algebraMap, Complex.ofReal_re]
      linarith [hq n]
    exact h1.trans (Complex.re_le_norm _)
  exact mul_le_mul_of_nonneg_right hre (norm_nonneg _)

/-- **Example 3.16** (`ex:multiplication_dual`, `lumer_phillips-rev01.tex:849–880`): on `Ω = ℕ`
with `C_b(ℕ) = ℓ^∞` and `β₀ = μ(ℓ^∞, ℓ¹)`, applying Corollary 3.15 (`lumer_phillips_dual`) to the
multiplication operator `M_q` (`Re q ≤ 0`) yields a `μ(ℓ^∞, ℓ¹)`-strongly continuous,
`μ(ℓ^∞, ℓ¹)`-equicontinuous semigroup `U` and a `τ_co`-bi-continuous, `(‖·‖_∞, τ_co)`-equitight
contraction semigroup `T` with `T.generator = M_q`. -/
theorem example3_16_multiplication_dual {q : C(ℕ, ℂ)} (hq : ∀ n : ℕ, (q n).re ≤ 0) :
    MulOperatorGenerates q := by
  let S := boundedContinuousSaks ℂ ℕ
  let e := toWithLinTop ℂ S.mixedTopology
  have _ : CompleteSpace S.Mixed := completeSpace_boundedContinuousSaks_mixed ℂ ℕ
  have hnorm : IsNormingSeminormSystem ℂ S.mixedTopology (strictUnitSeminorms ℂ ℕ) := by
    rw [← strictTopology_eq_mixedTopology_boundedContinuousSaks]
    exact isNormingSeminormSystem_strictUnitSeminorms ℂ ℕ
  have hD : Dense (((mulOperator q).conj e).domain : Set S.Mixed) :=
    (mulOperator_isBiDenseDomain hq).dense_mixed
  have hclosed : ((mulOperator q).conj e).IsClosed := mulOperator_isClosed_mixed hq
  have hcl_eq : ((mulOperator q).conj e).closure = (mulOperator q).conj e :=
    LinearPMap.eq_of_eq_graph
      (hclosed.isClosable.graph_closure_eq_closure_graph.symm.trans
        hclosed.submodule_topologicalClosure_eq)
  obtain ⟨U, T, hU_equi, _, hU_gen, hT_gen, hT_equitight, hcontr⟩ :=
    lumer_phillips_dual S hnorm.isSeminormSystem hD
      (mulOperator_isSeminormDissipative_strictUnitSeminorms hq)
      (mulOperator_nat_dual_dissipative hq)
  refine ⟨U, T, hU_equi, hcontr hnorm, hT_equitight, ?_, ?_⟩
  · rw [hU_gen, hcl_eq]
  · rw [hT_gen, hcl_eq, LinearPMap.conj_symm_conj]

end Example3_16

/-! ### 3. Example 3.20 (`ex:multiplication_semi_reflexive`): Semi-Reflexive Generation on `ℓ^∞` -/

section Example3_20

/-- **Example 3.20** (`ex:multiplication_semi_reflexive`, `lumer_phillips-rev01.tex:947–955`):
since `(C_b(ℕ), ‖·‖_∞, τ_co)` is a complete, semi-reflexive Saks space (Remark 3.19(a)), Theorem
3.18 (`lumer_phillips_semi_reflexive`) applies directly to `(M_q, D(M_q))` (`Re q ≤ 0`) to produce
the generated `μ(ℓ^∞, ℓ¹)`-strongly continuous, `μ(ℓ^∞, ℓ¹)`-equicontinuous semigroup `U` and
`τ_co`-bi-continuous, `(‖·‖_∞, τ_co)`-equitight contraction semigroup `T` with `T.generator = M_q`.
-/
theorem example3_20_multiplication_semi_reflexive {q : C(ℕ, ℂ)} (hq : ∀ n : ℕ, (q n).re ≤ 0) :
    MulOperatorGenerates q := by
  let S := boundedContinuousSaks ℂ ℕ
  let e := toWithLinTop ℂ S.mixedTopology
  have _ : CompleteSpace S.Mixed := completeSpace_boundedContinuousSaks_mixed ℂ ℕ
  have _ : IsSemiReflexive ℂ S.Mixed := isSemiReflexive_boundedContinuousSaks_mixed ℂ ℕ
  have hnorm : IsNormingSeminormSystem ℂ S.mixedTopology (strictUnitSeminorms ℂ ℕ) := by
    rw [← strictTopology_eq_mixedTopology_boundedContinuousSaks]
    exact isNormingSeminormSystem_strictUnitSeminorms ℂ ℕ
  have hsurj : ∃ lam : ℝ, 0 < lam ∧ Function.Surjective
      (fun f : (mulOperator q).domain ↦ algebraMap ℝ ℂ lam • (f : ℕ →ᵇ ℂ) - mulOperator q f) :=
    ⟨1, zero_lt_one, mulOperator_surjective_of_notMem_closure_range q
      (notMem_closure_range_of_re_nonpos hq zero_lt_one)⟩
  obtain ⟨_, _, U, T, hU_equi, _, hU_gen, hT_gen, hT_equitight, hcontr⟩ :=
    lumer_phillips_semi_reflexive S hnorm.isSeminormSystem
      (mulOperator_isSeminormDissipative_strictUnitSeminorms hq) hsurj
  exact ⟨U, T, hU_equi, hcontr hnorm, hT_equitight, hU_gen, hT_gen⟩

end Example3_20

end Papers.arxiv_2206_00887
