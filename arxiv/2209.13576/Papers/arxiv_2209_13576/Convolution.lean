module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Papers.arxiv_2209_13576.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2209_13576.MultiDimLevitan

/-!
# Convolution Invariance for Metrical Levitan Almost Periodicity and Bebutov Uniform Recurrence

Formalization of Subsections 3.1 and 3.2 of B. Chaouchi, M. Kostić, and D. Velinov
(`arXiv:2209.13576v1`), establishing Hille's theorem for closed unbounded linear operators,
invariance of metrical Levitan almost periodicity and Bebutov uniform recurrence under
one-dimensional infinite operator-valued convolution products (Proposition 3.1 and Remark 3.2(iii)),
and invariance under multi-dimensional scalar–vector `L¹` convolutions (Proposition 3.3 and
Remark 3.4(ii)).

## Main declarations

- `linearPMap_integral_mem_and_apply`: Hille's theorem commuting a closed `LinearPMap` with Bochner
  integration on an arbitrary measure space.
- `continuous_linearPMap_apply_of_levitanAlmostPeriodic`,
  `continuous_linearPMap_apply_of_bebutovUniformlyRecurrent`: automatic continuity of `t ↦ A(f(t))`
  from uniform-on-compacts approximation by continuous translates `f(· + τ_k)`.
- `infiniteConvProduct`, `infiniteConvProduct_eq_Ioi`,
  `infiniteConvProduct_levitanAlmostPeriodic`, `infiniteConvProduct_bebutovUniformlyRecurrent`,
  `infiniteConvProduct_isLevitanNAlmostPeriodic`: Subsection 3.1 infinite convolution product,
  Proposition 3.1, and Remark 3.2(iii).
- `l1Conv`, `l1Conv_eq_swap`, `l1Conv_eq_convolution`, `l1Conv_levitanAlmostPeriodic`,
  `l1Conv_bebutovUniformlyRecurrent`, `l1Conv_isLevitanNCAlmostPeriodic`,
  `l1Conv_isUniformlyPoissonCStable`, `l1Conv_isLevitanNAlmostPeriodic`: Subsection 3.2
  multi-dimensional `L¹` convolution, Proposition 3.3, `(N, Λ', c)` / Poisson `c`-stability
  specializations, and Remark 3.4(ii).

## Source correspondence

- `main.tex` lines 622–677: `infiniteConvProduct`, `infiniteConvProduct_eq_Ioi`,
  `infiniteConvProduct_mem_domain_and_apply`, `infiniteConvProduct_levitanAlmostPeriodic`,
  `infiniteConvProduct_bebutovUniformlyRecurrent`, `infiniteConvProduct_isLevitanNAlmostPeriodic`.
- `main.tex` lines 694–716: `l1Conv`, `l1Conv_eq_swap`, `l1Conv_eq_convolution`,
  `l1Conv_mem_domain_and_apply`, `l1Conv_levitanAlmostPeriodic`,
  `l1Conv_bebutovUniformlyRecurrent`, `l1Conv_isLevitanNCAlmostPeriodic`,
  `l1Conv_isUniformlyPoissonCStable`, `l1Conv_isLevitanNAlmostPeriodic`.

## Formalization Notes

None in Subsections 3.1–3.2 (see `README.md#formalization-notes` for Section 2 items).
-/

public section

namespace Papers.arxiv_2209_13576

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal NNReal

/-! ### 1. Hille's Theorem for Closed Operators and Automatic Continuity of `t ↦ A(f(t))` -/

section HilleAndAutoContinuity

/-- Hille's theorem for closed unbounded linear operators: if `A : X →ₗ.[ℂ] Y` has closed graph,
`g : Ω → X` and `gA : Ω → Y` are Bochner integrable, and `A(g ω) = gA ω` holds `μ`-a.e., then
`∫ ω, g ω ∂μ` belongs to `A.domain` and `A(∫ ω, g ω ∂μ) = ∫ ω, gA ω ∂μ`. -/
theorem linearPMap_integral_mem_and_apply {X Y Ω : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [MeasurableSpace Ω] {μ : Measure Ω} {A : X →ₗ.[ℂ] Y} (hA : A.IsClosed) {g : Ω → X}
    {gA : Ω → Y} (hg : Integrable g μ) (hgA : Integrable gA μ)
    (hae : ∀ᵐ ω ∂μ, ∃ h : g ω ∈ A.domain, A ⟨g ω, h⟩ = gA ω) :
    ∃ hmem : (∫ ω, g ω ∂μ) ∈ A.domain, A ⟨∫ ω, g ω ∂μ, hmem⟩ = ∫ ω, gA ω ∂μ := by
  let p : Ω → X × Y := fun ω ↦
    ContinuousLinearMap.inl ℝ X Y (g ω) + ContinuousLinearMap.inr ℝ X Y (gA ω)
  have hp_eq : ∀ ω, p ω = (g ω, gA ω) := fun ω ↦ by ext <;> simp [p]
  have hp_int : Integrable p μ := ((ContinuousLinearMap.inl ℝ X Y).integrable_comp hg).add
    ((ContinuousLinearMap.inr ℝ X Y).integrable_comp hgA)
  have hint_prod : ∫ ω, p ω ∂μ = (∫ ω, g ω ∂μ, ∫ ω, gA ω ∂μ) := Prod.ext
    (by simpa [hp_eq] using ((ContinuousLinearMap.fst ℝ X Y).integral_comp_comm hp_int).symm)
    (by simpa [hp_eq] using ((ContinuousLinearMap.snd ℝ X Y).integral_comp_comm hp_int).symm)
  let S : Submodule ℝ (X × Y) := A.graph.restrictScalars ℝ
  have hmem_graph : (∫ ω, p ω ∂μ) ∈ (S : Set (X × Y)) := by
    by_contra hnotmem
    have hcl : _root_.IsClosed (S : Set (X × Y)) := hA
    rcases geometric_hahn_banach_point_closed S.convex hcl hnotmem with ⟨L, u, hLu, huL⟩
    have hL_zero : ∀ b ∈ (S : Set (X × Y)), L b = 0 := fun b hb ↦ by
      by_contra hne
      have hsmul := huL (((u - 1) / L b) • b) (S.smul_mem _ hb)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hsmul; linarith
    have hu_neg : u < 0 := by simpa using huL 0 S.zero_mem
    have hLp_ae : (fun ω ↦ L (p ω)) =ᵐ[μ] 0 := by
      filter_upwards [hae] with ω ⟨hdom, hval⟩
      exact hL_zero (p ω) (hp_eq ω ▸ (LinearPMap.mem_graph_iff A).mpr ⟨⟨g ω, hdom⟩, rfl, hval⟩)
    have hLint : L (∫ ω, p ω ∂μ) = 0 := by
      rw [← L.integral_comp_comm hp_int, integral_congr_ae hLp_ae]; simp
    linarith
  rw [hint_prod] at hmem_graph
  rcases (LinearPMap.mem_graph_iff A).mp hmem_graph with ⟨⟨x, hx⟩, hx_eq, hAx⟩
  dsimp only at hx_eq; subst hx_eq; exact ⟨hx, hAx⟩

private theorem norm_shift_sub_linearPMap_of_levitan {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Λ' : Set (EuclideanSpace ℝ (Fin n))}
    {A : X →ₗ.[ℂ] X} {f : EuclideanSpace ℝ (Fin n) → X} (hf_dom : ∀ t, f t ∈ A.domain)
    (hf_ap : IsLevitanAlmostPeriodic univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ f t))
    {ε : ℝ} (hε : 0 < ε) {K : Set (EuclideanSpace ℝ (Fin n))} (hcK : IsCompact K)
    (hneK : K.Nonempty) :
    ∃ l : ℝ, 0 < l ∧ ∀ t₀ ∈ Λ', ∃ τ ∈ closedBall t₀ l ∩ Λ',
      ∀ t ∈ K, ‖f (t + τ) - A ⟨f t, hf_dom t⟩‖ ≤ ε := by
  rcases isLevitanAlmostPeriodic_iff.mp hf_ap univ rfl ε hε K
    (isCompactInter_univ_iff.mpr ⟨hcK, hneK⟩) with ⟨l, hl, hτ⟩
  refine ⟨l, hl, fun t₀ ht₀ ↦ ?_⟩
  rcases hτ t₀ ht₀ with ⟨τ, hτ_mem, y, hy, hmem, hsup⟩
  refine ⟨τ, hτ_mem, fun t ht ↦ ?_⟩
  have hle := (pseudonorm_supBoundedPseudometric_le_iff (hmem () trivial) hε.le).mp
    ((supPseudonormOn_le_ofReal_iff hε.le).mp hsup () trivial) ⟨t, ht, trivial⟩
  rcases mem_linearPMapRel_iff.mp (mem_relImage_iff.mp (hy t trivial () trivial)) with ⟨hx, hy_eq⟩
  dsimp only at hx hy_eq
  have hA_eq : A ⟨f t, hx⟩ = A ⟨f t, hf_dom t⟩ := rfl
  simpa [hy_eq, hA_eq] using hle

private theorem norm_shift_sub_linearPMap_of_bebutov {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Λ' : Set (EuclideanSpace ℝ (Fin n))}
    {A : X →ₗ.[ℂ] X} {f : EuclideanSpace ℝ (Fin n) → X} (hf_dom : ∀ t, f t ∈ A.domain)
    (hf_ur : IsBebutovUniformlyRecurrent univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ f t))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcK : IsCompact K) (hneK : K.Nonempty) :
    ∃ τ : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, τ k ∈ Λ') ∧ Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t ∈ K, ‖f (t + τ k) - A ⟨f t, hf_dom t⟩‖ ≤ ε := by
  rcases isBebutovUniformlyRecurrent_iff.mp hf_ur univ rfl K
    (isCompactInter_univ_iff.mpr ⟨hcK, hneK⟩) with ⟨τ, hτ, hnorm, y, hconv⟩
  rcases bebutovConvergesOn_iff.mp hconv with ⟨hy, hmem, htend⟩
  refine ⟨τ, hτ, hnorm, fun ε hε ↦ ?_⟩
  rcases tendsto_supPseudonormOn_zero_iff.mp htend ε hε with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk t ht ↦ ?_⟩
  have hle := (pseudonorm_supBoundedPseudometric_le_iff (hmem k () trivial) hε.le).mp
    (hk₀ k hk () trivial).le ⟨t, ht, trivial⟩
  rcases mem_linearPMapRel_iff.mp (mem_relImage_iff.mp (hy 0 t trivial () trivial))
    with ⟨hx, hy_eq⟩
  dsimp only at hx hy_eq
  have hA_eq : A ⟨f t, hx⟩ = A ⟨f t, hf_dom t⟩ := rfl
  simpa [hy_eq, hA_eq] using hle

private theorem continuous_of_approx_by_shifts {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    {f g : EuclideanSpace ℝ (Fin n) → X} (hf : Continuous f)
    (happrox : ∀ M : ℝ, 0 ≤ M → ∀ m : ℕ, ∃ τ : EuclideanSpace ℝ (Fin n),
      ∀ t ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) M,
        ‖f (t + τ) - g t‖ ≤ 1 / ((m : ℝ) + 1)) :
    Continuous g := by
  rw [continuous_iff_continuousAt]; intro t₀
  let M : ℝ := ‖t₀‖ + 1
  choose τ hτ using happrox M (by positivity)
  have hunif : TendstoUniformlyOn (fun m t ↦ f (t + τ m)) g atTop
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) M) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε)
    filter_upwards [Ici_mem_atTop m₀] with m hm t ht
    rw [dist_eq_norm, norm_sub_rev]
    refine (hτ m t ht).trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    nlinarith [(div_lt_iff₀ hε).mp hm₀, show (m₀ : ℝ) ≤ m from Nat.cast_le.mpr hm]
  have hcontOn := hunif.continuousOn ((Eventually.of_forall fun m ↦
    (hf.comp (continuous_id.add continuous_const)).continuousOn).frequently)
  exact hcontOn.continuousAt (closedBall_mem_nhds_of_mem (by simp [M] : dist t₀ 0 < M))

/-- Automatic continuity of `t ↦ A(f(t))` when `f` is continuous, `Λ'` is nonempty, and `f` is
Levitan `(x, Λ', A, C(K))`-almost periodic. -/
theorem continuous_linearPMap_apply_of_levitanAlmostPeriodic {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Λ' : Set (EuclideanSpace ℝ (Fin n))}
    (hΛ' : Λ'.Nonempty) {A : X →ₗ.[ℂ] X} {f : EuclideanSpace ℝ (Fin n) → X} (hf : Continuous f)
    (hf_dom : ∀ t, f t ∈ A.domain)
    (hf_ap : IsLevitanAlmostPeriodic univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ f t)) :
    Continuous (fun t ↦ A ⟨f t, hf_dom t⟩) := by
  rcases hΛ' with ⟨t₀, ht₀⟩
  refine continuous_of_approx_by_shifts hf fun M hM m ↦ ?_
  rcases norm_shift_sub_linearPMap_of_levitan hf_dom hf_ap (by positivity : (0 : ℝ) < 1 / (m + 1))
    (isCompact_closedBall 0 M) ⟨0, mem_closedBall_self hM⟩ with ⟨_, _, hτ⟩
  rcases hτ t₀ ht₀ with ⟨τ, _, hbound⟩; exact ⟨τ, hbound⟩

/-- Automatic continuity of `t ↦ A(f(t))` when `f` is continuous and Bebutov
`(x, Λ', A, C(K))`-uniformly recurrent. -/
theorem continuous_linearPMap_apply_of_bebutovUniformlyRecurrent {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Λ' : Set (EuclideanSpace ℝ (Fin n))}
    {A : X →ₗ.[ℂ] X} {f : EuclideanSpace ℝ (Fin n) → X} (hf : Continuous f)
    (hf_dom : ∀ t, f t ∈ A.domain)
    (hf_ur : IsBebutovUniformlyRecurrent univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ f t)) :
    Continuous (fun t ↦ A ⟨f t, hf_dom t⟩) := by
  refine continuous_of_approx_by_shifts hf fun M hM m ↦ ?_
  rcases norm_shift_sub_linearPMap_of_bebutov hf_dom hf_ur
    (isCompact_closedBall 0 M) ⟨0, mem_closedBall_self hM⟩ with ⟨τ, _, _, hconv⟩
  rcases hconv (1 / ((m : ℝ) + 1)) (by positivity) with ⟨k₀, hk₀⟩
  exact ⟨τ k₀, hk₀ k₀ le_rfl⟩

private theorem continuous_weightedDiff_linearPMap {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {K : Set (EuclideanSpace ℝ (Fin n))}
    {A : X →ₗ.[ℂ] X} {F : EuclideanSpace ℝ (Fin n) → X} (hF : Continuous F)
    (hF_dom : ∀ t, F t ∈ A.domain) (hAF : Continuous (fun t ↦ A ⟨F t, hF_dom t⟩))
    (τ : EuclideanSpace ℝ (Fin n)) :
    Continuous (weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
      (fun t ↦ F (t + τ)) (fun t ↦ A ⟨F t, hF_dom t⟩)) := by
  have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
      (fun t ↦ F (t + τ)) (fun t ↦ A ⟨F t, hF_dom t⟩) =
      fun t : ↥(K ∩ univ) ↦ ‖F (t.1 + τ) - A ⟨F t.1, hF_dom t.1⟩‖₊ := by ext; simp
  exact heq ▸ continuous_nnNorm.comp ((hF.comp (continuous_subtype_val.add continuous_const)).sub
    (hAF.comp continuous_subtype_val))

private theorem levitanAlmostPeriodic_of_norm_shift_sub_linearPMap {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Λ' : Set (EuclideanSpace ℝ (Fin n))}
    {A : X →ₗ.[ℂ] X} {F : EuclideanSpace ℝ (Fin n) → X} (hF : Continuous F)
    (hF_dom : ∀ t, F t ∈ A.domain) (hAF : Continuous (fun t ↦ A ⟨F t, hF_dom t⟩))
    (hAP : ∀ ε : ℝ, 0 < ε → ∀ K, IsCompact K → K.Nonempty → ∃ l : ℝ, 0 < l ∧
      ∀ t₀ ∈ Λ', ∃ τ ∈ closedBall t₀ l ∩ Λ', ∀ t ∈ K, ‖F (t + τ) - A ⟨F t, hF_dom t⟩‖ ≤ ε) :
    IsLevitanAlmostPeriodic univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ F t) := by
  rw [isLevitanAlmostPeriodic_iff]; intro B hB ε hε K hK; subst hB
  rcases hAP ε hε K hK.isCompact (isCompactInter_univ_iff.mp hK).2 with ⟨l, hl, hτ⟩
  refine ⟨l, hl, fun t₀ ht₀ ↦ ?_⟩
  rcases hτ t₀ ht₀ with ⟨τ, hτ_mem, hbound⟩
  have _ : CompactSpace ↥(K ∩ univ) :=
    isCompact_iff_compactSpace.mp (hK.isCompact.inter_right isClosed_univ)
  have hmem : ∀ _x ∈ (univ : Set Unit),
      weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ F (t + τ)) (fun t ↦ A ⟨F t, hF_dom t⟩) ∈
        (supContinuousPseudometric univ K).carrier := fun _ _ ↦
    mem_supContinuousPseudometric_of_compact.mpr
      (continuous_weightedDiff_linearPMap hF hF_dom hAF τ)
  refine ⟨τ, hτ_mem, fun t _ ↦ A ⟨F t, hF_dom t⟩,
    fun t _ _ _ ↦ mem_relImage_iff.mpr (mem_linearPMapRel_iff.mpr ⟨hF_dom t, rfl⟩), hmem,
    (supPseudonormOn_le_ofReal_iff hε.le).mpr fun x hx ↦
      (pseudonorm_supBoundedPseudometric_le_iff (hmem x hx) hε.le).mpr fun t ↦ ?_⟩
  simpa using hbound t.1 t.2.1

private theorem bebutovUniformlyRecurrent_of_norm_shift_sub_linearPMap {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Λ' : Set (EuclideanSpace ℝ (Fin n))}
    {A : X →ₗ.[ℂ] X} {F : EuclideanSpace ℝ (Fin n) → X} (hF : Continuous F)
    (hF_dom : ∀ t, F t ∈ A.domain) (hAF : Continuous (fun t ↦ A ⟨F t, hF_dom t⟩))
    (hUR : ∀ K, IsCompact K → K.Nonempty → ∃ τ : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, τ k ∈ Λ') ∧ Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t ∈ K, ‖F (t + τ k) - A ⟨F t, hF_dom t⟩‖ ≤ ε) :
    IsBebutovUniformlyRecurrent univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ F t) := by
  rw [isBebutovUniformlyRecurrent_iff]; intro B hB K hK; subst hB
  rcases hUR K hK.isCompact (isCompactInter_univ_iff.mp hK).2 with ⟨τ, hτ, hnorm, hconv⟩
  have _ : CompactSpace ↥(K ∩ univ) :=
    isCompact_iff_compactSpace.mp (hK.isCompact.inter_right isClosed_univ)
  have hmem : ∀ k, ∀ _x ∈ (univ : Set Unit),
      weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ F (t + τ k)) (fun t ↦ A ⟨F t, hF_dom t⟩) ∈
        (supContinuousPseudometric univ K).carrier := fun k _ _ ↦
    mem_supContinuousPseudometric_of_compact.mpr
      (continuous_weightedDiff_linearPMap hF hF_dom hAF (τ k))
  refine ⟨τ, hτ, hnorm, fun t _ ↦ A ⟨F t, hF_dom t⟩, bebutovConvergesOn_iff.mpr
    ⟨fun _ t _ _ _ ↦ mem_relImage_iff.mpr (mem_linearPMapRel_iff.mpr ⟨hF_dom t, rfl⟩),
      hmem, tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩⟩
  rcases hconv (ε / 2) (half_pos hε) with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk x hx ↦ ?_⟩
  linarith [(pseudonorm_supBoundedPseudometric_le_iff (hmem k x hx) (half_pos hε).le).mpr
    fun t ↦ by simpa using hk₀ k hk t.1 t.2.1]

private def smulLinearPMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (c : ℂ) : X →ₗ.[ℂ] X where
  domain := ⊤
  toFun := (c • LinearMap.id).comp (⊤ : Submodule ℂ X).subtype

private theorem isClosed_smulLinearPMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (c : ℂ) : (smulLinearPMap (X := X) c).IsClosed := by
  have heq : ((smulLinearPMap (X := X) c).graph : Set (X × X)) = {p | p.2 = c • p.1} := by
    ext ⟨x, y⟩; simp [LinearPMap.mem_graph_iff, smulLinearPMap, eq_comm]
  change _root_.IsClosed ((smulLinearPMap (X := X) c).graph : Set (X × X))
  exact heq ▸ isClosed_eq continuous_snd (continuous_const.smul continuous_fst)

private theorem linearPMapRel_smulLinearPMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (c : ℂ) : linearPMapRel (smulLinearPMap (X := X) c) = smulRel c := by
  ext ⟨x, y⟩; simp [smulLinearPMap]

end HilleAndAutoContinuity

/-! ### 2. Subsection 3.1: Infinite Convolution Products (`Proposition 3.1` & `Remark 3.2(iii)`) -/

section InfiniteConvProduct

private def euclidOne (s : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ s

private lemma euclidOne_eq_smul (s : ℝ) :
    euclidOne s = s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext j; rw [Subsingleton.elim j 0]; change s = (s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  simp

private lemma continuous_euclidOne : Continuous euclidOne := by
  rw [funext euclidOne_eq_smul]; exact continuous_id.smul continuous_const

private lemma euclidOne_add_eq (s : ℝ) (τ : EuclideanSpace ℝ (Fin 1)) :
    euclidOne (s + τ 0) = euclidOne s + τ := by
  ext j; rw [Subsingleton.elim j 0]; rfl

private lemma norm_euclidOne (s : ℝ) : ‖euclidOne s‖ = |s| := by
  simp [euclidOne, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]

/-- One-dimensional infinite operator-valued convolution product
`F(t) = ∫_{-∞}^{t_0} R(t_0 - s) f(s) ds` (`main.tex:628-629`, equation `(3.1)`). -/
noncomputable def infiniteConvProduct {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (R : ℝ → (X →L[ℂ] X)) (f : EuclideanSpace ℝ (Fin 1) → X)
    (t : EuclideanSpace ℝ (Fin 1)) : X :=
  ∫ s in Set.Iic (t 0), R (t 0 - s) (f (WithLp.toLp 2 fun _ ↦ s))

/-- Function-level definitional formula for `infiniteConvProduct`. -/
theorem infiniteConvProduct_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (R : ℝ → (X →L[ℂ] X)) (f : EuclideanSpace ℝ (Fin 1) → X) :
    infiniteConvProduct R f =
      fun t ↦ ∫ s in Set.Iic (t 0), R (t 0 - s) (f (WithLp.toLp 2 fun _ ↦ s)) := by rfl

/-- Pointwise evaluation formula for `infiniteConvProduct`. -/
@[simp] theorem infiniteConvProduct_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (R : ℝ → (X →L[ℂ] X)) (f : EuclideanSpace ℝ (Fin 1) → X)
    (t : EuclideanSpace ℝ (Fin 1)) :
    infiniteConvProduct R f t =
      ∫ s in Set.Iic (t 0), R (t 0 - s) (f (WithLp.toLp 2 fun _ ↦ s)) := by rfl

/-- Change-of-variables representation `F(t) = ∫_0^∞ R(s) f(t - s) ds` (`main.tex:649`). -/
theorem infiniteConvProduct_eq_Ioi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (R : ℝ → (X →L[ℂ] X)) (f : EuclideanSpace ℝ (Fin 1) → X)
    (t : EuclideanSpace ℝ (Fin 1)) :
    infiniteConvProduct R f t =
      ∫ s in Set.Ioi (0 : ℝ), R s (f (WithLp.toLp 2 fun _ ↦ t 0 - s)) := by
  have _ : (volume : Measure ℝ).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving.map_eq⟩
  rw [infiniteConvProduct_apply, setIntegral_congr_set Iio_ae_eq_Iic.symm,
    ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
  let G : ℝ → X := (Set.Ioi (0 : ℝ)).indicator
    (fun u ↦ R u (f (WithLp.toLp 2 fun _ ↦ t 0 - u)))
  have hind : (fun s ↦ (Set.Iio (t 0)).indicator
      (fun s ↦ R (t 0 - s) (f (WithLp.toLp 2 fun _ ↦ s))) s) = fun s ↦ G (t 0 - s) := by
    ext s
    by_cases hs : s < t 0
    · simp [G, hs, sub_pos.mpr hs, sub_sub_cancel]
    · simp [G, hs, not_lt.mpr (sub_nonpos.mpr (not_lt.mp hs))]
  rw [hind, MeasureTheory.integral_sub_left_eq_self G volume (t 0)]

/-- Strong continuity of `R` on `(0, ∞)` on a complete space `X` makes `s ↦ R s (ψ s)` continuous
on `(0, ∞)` for every continuous `ψ : ℝ → X` via Banach–Steinhaus on compact intervals. -/
private theorem continuousOn_apply_of_stronglyContinuousOn {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {R : ℝ → (X →L[ℂ] X)}
    (hR_sc : ∀ x : X, ContinuousOn (fun s ↦ R s x) (Set.Ioi 0)) {ψ : ℝ → X}
    (hψ : Continuous ψ) :
    ContinuousOn (fun s ↦ R s (ψ s)) (Set.Ioi 0) := by
  intro s₀ hs₀; rw [mem_Ioi] at hs₀
  refine ContinuousAt.continuousWithinAt ?_
  let K : Set ℝ := Set.Icc (s₀ / 2) (s₀ + 1)
  have hK_sub : K ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le (half_pos hs₀) hs.1
  have hK_nhds : K ∈ nhds s₀ := Icc_mem_nhds (half_lt_self hs₀) (lt_add_one s₀)
  have _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hpt_bdd : ∀ x : X, ∃ Cx : ℝ, ∀ i : ↥K, ‖R i.1 x‖ ≤ Cx := fun x ↦ by
    rcases (isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn ((hR_sc x).mono hK_sub))).bddAbove with ⟨Cx, hCx⟩
    exact ⟨Cx, fun i ↦ hCx ⟨i.1, i.2, rfl⟩⟩
  rcases banach_steinhaus (g := fun i : ↥K ↦ R i.1) hpt_bdd with ⟨M, hM⟩
  let M' : ℝ := max M 0
  have hRs₀ : ContinuousAt (fun s ↦ R s (ψ s₀)) s₀ :=
    (hR_sc (ψ s₀) s₀ hs₀).continuousAt (isOpen_Ioi.mem_nhds hs₀)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun s ↦ M' * ‖ψ s - ψ s₀‖ + ‖R s (ψ s₀) - R s₀ (ψ s₀)‖)
      (nhds s₀) (nhds 0) := by
    have h1 : Tendsto (fun s ↦ M' * ‖ψ s - ψ s₀‖) (nhds s₀) (nhds 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hψ.continuousAt).const_mul M'
    simpa using h1.add (tendsto_iff_norm_sub_tendsto_zero.mp hRs₀)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [hK_nhds] with s hs
  have hMs : ‖R s‖ ≤ M' := (hM ⟨s, hs⟩).trans (le_max_left _ _)
  rw [show R s (ψ s) - R s₀ (ψ s₀) = R s (ψ s - ψ s₀) + (R s (ψ s₀) - R s₀ (ψ s₀)) by
    rw [map_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((R s).le_opNorm (ψ s - ψ s₀) |>.trans (mul_le_mul_of_nonneg_right hMs (norm_nonneg _))) le_rfl)

/-- Integrability of `s ↦ R s (f (t - s))` on `(0, ∞)` for bounded continuous `f`. -/
theorem integrableOn_infiniteConvProduct_Ioi {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {R : ℝ → (X →L[ℂ] X)}
    (hR_sc : ∀ x : X, ContinuousOn (fun s ↦ R s x) (Set.Ioi 0))
    (hR_int : IntegrableOn (fun s ↦ ‖R s‖) (Set.Ioi 0) volume)
    {f : EuclideanSpace ℝ (Fin 1) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (t : EuclideanSpace ℝ (Fin 1)) :
    IntegrableOn (fun s ↦ R s (f (WithLp.toLp 2 fun _ ↦ t 0 - s))) (Set.Ioi 0) volume := by
  rcases hf_bdd with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hψ : Continuous (fun s : ℝ ↦ f (WithLp.toLp 2 fun _ ↦ t 0 - s)) :=
    hf_cont.comp (continuous_euclidOne.comp (continuous_const.sub continuous_id))
  refine (hR_int.const_mul C').mono'
    ((continuousOn_apply_of_stronglyContinuousOn hR_sc hψ).aestronglyMeasurable measurableSet_Ioi)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  exact ((R s).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    ((hC _).trans (le_max_left _ _)) (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- Pointwise norm bound `‖F(t)‖ ≤ C * ∫_{0}^{∞} ‖R(s)‖ ds` for `infiniteConvProduct`. -/
theorem norm_infiniteConvProduct_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {R : ℝ → (X →L[ℂ] X)}
    (hR_sc : ∀ x : X, ContinuousOn (fun s ↦ R s x) (Set.Ioi 0))
    (hR_int : IntegrableOn (fun s ↦ ‖R s‖) (Set.Ioi 0) volume)
    {f : EuclideanSpace ℝ (Fin 1) → X} {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (t : EuclideanSpace ℝ (Fin 1)) :
    ‖infiniteConvProduct R f t‖ ≤ C * ∫ s in Set.Ioi (0 : ℝ), ‖R s‖ := by
  rw [infiniteConvProduct_eq_Ioi]
  have hint := integrableOn_infiniteConvProduct_Ioi hR_sc hR_int ⟨C, hC⟩ hf_cont t
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint.norm
    (hR_int.const_mul C) ?_).trans_eq (integral_const_mul C _))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  exact ((R s).le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)).trans_eq
    (mul_comm _ _))

/-- Boundedness of `infiniteConvProduct R f` when `f` is bounded and continuous. -/
theorem bdd_infiniteConvProduct {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {R : ℝ → (X →L[ℂ] X)}
    (hR_sc : ∀ x : X, ContinuousOn (fun s ↦ R s x) (Set.Ioi 0))
    (hR_int : IntegrableOn (fun s ↦ ‖R s‖) (Set.Ioi 0) volume)
    {f : EuclideanSpace ℝ (Fin 1) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) :
    ∃ C' : ℝ, ∀ t, ‖infiniteConvProduct R f t‖ ≤ C' := by
  rcases hf_bdd with ⟨C, hC⟩
  exact ⟨C * ∫ s in Set.Ioi (0 : ℝ), ‖R s‖, fun t ↦
    norm_infiniteConvProduct_le hR_sc hR_int hC hf_cont t⟩

/-- Continuity of `infiniteConvProduct R f` via dominated convergence (`main.tex:650-651`). -/
theorem continuous_infiniteConvProduct {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {R : ℝ → (X →L[ℂ] X)}
    (hR_sc : ∀ x : X, ContinuousOn (fun s ↦ R s x) (Set.Ioi 0))
    (hR_int : IntegrableOn (fun s ↦ ‖R s‖) (Set.Ioi 0) volume)
    {f : EuclideanSpace ℝ (Fin 1) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) :
    Continuous (infiniteConvProduct R f) := by
  rcases hf_bdd with ⟨C, hC⟩
  let C' : ℝ := max C 0
  rw [continuous_iff_continuousAt]; intro t₀
  change Tendsto (fun t ↦ infiniteConvProduct R f t) (nhds t₀) (nhds (infiniteConvProduct R f t₀))
  simp_rw [infiniteConvProduct_eq_Ioi]
  refine tendsto_integral_filter_of_dominated_convergence (l := nhds t₀) (fun s ↦ C' * ‖R s‖)
    (Eventually.of_forall fun t ↦
      (integrableOn_infiniteConvProduct_Ioi hR_sc hR_int ⟨C, hC⟩ hf_cont t).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_) (hR_int.const_mul C') ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    exact ((R s).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((hC _).trans (le_max_left _ _)) (norm_nonneg _)).trans_eq (mul_comm _ _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    have hproj : Continuous (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    exact ((R s).continuous.comp (hf_cont.comp
      (continuous_euclidOne.comp (hproj.sub continuous_const)))).continuousAt

/-- Closed-operator commutation `A(F(t)) = ∫_0^∞ R(s) A(f(t - s)) ds` (`main.tex:651`). -/
theorem infiniteConvProduct_mem_domain_and_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A : X →ₗ.[ℂ] X} (hA : A.IsClosed)
    {R : ℝ → (X →L[ℂ] X)} (hR_sc : ∀ x : X, ContinuousOn (fun s ↦ R s x) (Set.Ioi 0))
    (hR_comm : ∀ s > 0, ∀ x (hx : x ∈ A.domain),
      ∃ hRx : R s x ∈ A.domain, R s (A ⟨x, hx⟩) = A ⟨R s x, hRx⟩)
    (hR_int : IntegrableOn (fun s ↦ ‖R s‖) (Set.Ioi 0) volume)
    {f : EuclideanSpace ℝ (Fin 1) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (hf_dom : ∀ t, f t ∈ A.domain)
    (hAf_bdd : ∃ C : ℝ, ∀ t, ‖A ⟨f t, hf_dom t⟩‖ ≤ C)
    (hAf_cont : Continuous (fun t ↦ A ⟨f t, hf_dom t⟩)) (t : EuclideanSpace ℝ (Fin 1)) :
    ∃ hFt : infiniteConvProduct R f t ∈ A.domain,
      A ⟨infiniteConvProduct R f t, hFt⟩ =
        infiniteConvProduct R (fun u ↦ A ⟨f u, hf_dom u⟩) t := by
  rw [infiniteConvProduct_eq_Ioi, infiniteConvProduct_eq_Ioi]
  refine linearPMap_integral_mem_and_apply hA
    (integrableOn_infiniteConvProduct_Ioi hR_sc hR_int hf_bdd hf_cont t)
    (integrableOn_infiniteConvProduct_Ioi hR_sc hR_int hAf_bdd hAf_cont t) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rcases hR_comm s hs _ (hf_dom _) with ⟨hRx, hEq⟩
  exact ⟨hRx, hEq.symm⟩

private theorem exists_tail_Ioi_lt {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0) volume)
    {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∫ s in Set.Ioi L, g s < η := by
  let S : ℕ → Set ℝ := fun m ↦ Set.Ioi ((m : ℝ) + 1)
  have hanti : Antitone S := fun _ _ hm _ hs ↦
    lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add_right hm 1) hs
  have hinter : (⋂ m : ℕ, S m) = ∅ := by
    ext s; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt, S]
    obtain ⟨m, hm⟩ := exists_nat_gt s; exact ⟨m, by linarith⟩
  have htend := tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ioi) hanti
    ⟨0, hg.mono_set fun s hs ↦ lt_trans zero_lt_one (by simpa [S] using hs)⟩
  rw [hinter, setIntegral_empty] at htend
  rcases eventually_atTop.mp (htend.eventually (gt_mem_nhds hη)) with ⟨m, hm⟩
  exact ⟨(m : ℝ) + 1, by positivity, hm m le_rfl⟩

/-- Quantitative compact-set shift transfer for `infiniteConvProduct` (`main.tex:652-665`). -/
private theorem exists_ball_shift_bound_infiniteConvProduct {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {R : ℝ → (X →L[ℂ] X)}
    (hR_sc : ∀ x : X, ContinuousOn (fun s ↦ R s x) (Set.Ioi 0))
    (hR_int : IntegrableOn (fun s ↦ ‖R s‖) (Set.Ioi 0) volume)
    {f g : EuclideanSpace ℝ (Fin 1) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (hg_bdd : ∃ C : ℝ, ∀ t, ‖g t‖ ≤ C) (hg_cont : Continuous g)
    {K : Set (EuclideanSpace ℝ (Fin 1))} (hcK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ τ : EuclideanSpace ℝ (Fin 1),
      (∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) N, ‖f (w + τ) - g w‖ ≤ δ) →
      ∀ t ∈ K, ‖infiniteConvProduct R f (t + τ) - infiniteConvProduct R g t‖ ≤ ε := by
  rcases hf_bdd with ⟨Cf₀, hCf₀⟩; rcases hg_bdd with ⟨Cg₀, hCg₀⟩
  let Cf : ℝ := max Cf₀ 0; let Cg : ℝ := max Cg₀ 0
  have hCf : ∀ w, ‖f w‖ ≤ Cf := fun w ↦ (hCf₀ w).trans (le_max_left _ _)
  have hCg : ∀ w, ‖g w‖ ≤ Cg := fun w ↦ (hCg₀ w).trans (le_max_left _ _)
  have hCsum_pos : 0 < Cf + Cg + 1 := by linarith [le_max_right Cf₀ 0, le_max_right Cg₀ 0]
  rcases hcK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1)) with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  rcases exists_tail_Ioi_lt hR_int (div_pos (half_pos hε) hCsum_pos) with ⟨L, hL, htail⟩
  let I : ℝ := ∫ s in Set.Ioi (0 : ℝ), ‖R s‖
  have hI_nonneg : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  let δ : ℝ := (ε / 2) / (I + 1)
  have hδ_pos : 0 < δ := div_pos (half_pos hε) (by positivity)
  refine ⟨M + L + 1, by positivity, δ, hδ_pos, fun τ hτ t ht ↦ ?_⟩
  have ht_norm : |t 0| ≤ M := by
    have h1 : ‖t‖ ≤ M := (mem_closedBall_zero_iff.mp (hM₀ ht)).trans (le_max_left _ _)
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le t 0).trans h1
  have hint1 : IntegrableOn (fun s ↦ R s (f (euclidOne (t 0 - s) + τ))) (Set.Ioi 0) volume :=
    integrableOn_infiniteConvProduct_Ioi hR_sc hR_int ⟨Cf, fun u ↦ hCf (u + τ)⟩
      (hf_cont.comp (continuous_id.add continuous_const)) t
  have hint2 : IntegrableOn (fun s ↦ R s (g (euclidOne (t 0 - s)))) (Set.Ioi 0) volume :=
    integrableOn_infiniteConvProduct_Ioi hR_sc hR_int ⟨Cg, hCg⟩ hg_cont t
  have hshift_eq : infiniteConvProduct R f (t + τ) =
      ∫ s in Set.Ioi (0 : ℝ), R s (f (euclidOne (t 0 - s) + τ)) := by
    rw [infiniteConvProduct_eq_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have harg : (WithLp.toLp 2 fun _ : Fin 1 ↦ (t + τ) 0 - s) = euclidOne (t 0 - s) + τ := by
      rw [PiLp.add_apply, show t 0 + τ 0 - s = (t 0 - s) + τ 0 by ring, ← euclidOne_add_eq]; rfl
    rw [harg]
  have hg_eq : infiniteConvProduct R g t =
      ∫ s in Set.Ioi (0 : ℝ), R s (g (euclidOne (t 0 - s))) := infiniteConvProduct_eq_Ioi R g t
  let d : ℝ → X := fun s ↦ R s (f (euclidOne (t 0 - s) + τ) - g (euclidOne (t 0 - s)))
  have hd_eq : (fun s ↦ R s (f (euclidOne (t 0 - s) + τ)) - R s (g (euclidOne (t 0 - s)))) = d :=
    funext fun s ↦ (map_sub (R s) _ _).symm
  have hint_d : IntegrableOn (fun s ↦ ‖d s‖) (Set.Ioi 0) volume := by
    rw [← funext fun s ↦ congr_arg Norm.norm (congr_fun hd_eq s)]
    exact (hint1.sub hint2).norm
  rw [hshift_eq, hg_eq, ← integral_sub hint1 hint2]
  change ‖∫ s in Set.Ioi (0 : ℝ),
    (R s (f (euclidOne (t 0 - s) + τ)) - R s (g (euclidOne (t 0 - s))))‖ ≤ ε
  rw [hd_eq]
  have hsplit : ∫ s in Set.Ioi (0 : ℝ), ‖d s‖ =
      (∫ s in Set.Ioc (0 : ℝ) L, ‖d s‖) + ∫ s in Set.Ioi L, ‖d s‖ := by
    rw [← Ioc_union_Ioi_eq_Ioi hL.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_d.mono_set Ioc_subset_Ioi_self) (hint_d.mono_set (Ioi_subset_Ioi hL.le))]
  have h1 : ∫ s in Set.Ioc (0 : ℝ) L, ‖d s‖ ≤ ε / 2 := by
    have hle : ∫ s in Set.Ioc (0 : ℝ) L, ‖d s‖ ≤ ∫ s in Set.Ioc (0 : ℝ) L, δ * ‖R s‖ := by
      refine integral_mono_ae (hint_d.mono_set Ioc_subset_Ioi_self)
        ((hR_int.mono_set Ioc_subset_Ioi_self).const_mul δ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hw : euclidOne (t 0 - s) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (M + L + 1) := by
        rw [mem_closedBall_zero_iff, norm_euclidOne]
        linarith [abs_sub (t 0) s, abs_of_pos hs.1, hs.2]
      exact ((R s).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (hτ _ hw) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hleI : δ * ∫ s in Set.Ioc (0 : ℝ) L, ‖R s‖ ≤ δ * I :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hR_int
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ hs ↦ Ioc_subset_Ioi_self hs)) hδ_pos.le
    refine (hle.trans_eq (integral_const_mul δ _)).trans (hleI.trans ?_)
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < I + 1)]; nlinarith
  have h2 : ∫ s in Set.Ioi L, ‖d s‖ ≤ ε / 2 := by
    have hle : ∫ s in Set.Ioi L, ‖d s‖ ≤ ∫ s in Set.Ioi L, (Cf + Cg + 1) * ‖R s‖ := by
      refine integral_mono_ae (hint_d.mono_set (Ioi_subset_Ioi hL.le))
        ((hR_int.mono_set (Ioi_subset_Ioi hL.le)).const_mul (Cf + Cg + 1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hfg : ‖f (euclidOne (t 0 - s) + τ) - g (euclidOne (t 0 - s))‖ ≤ Cf + Cg + 1 := by
        linarith [norm_sub_le (f (euclidOne (t 0 - s) + τ)) (g (euclidOne (t 0 - s))),
          hCf (euclidOne (t 0 - s) + τ), hCg (euclidOne (t 0 - s))]
      exact ((R s).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hfg (norm_nonneg _)).trans_eq (mul_comm _ _))
    exact (hle.trans_eq (integral_const_mul _ _)).trans ((lt_div_iff₀' hCsum_pos).mp htail).le
  linarith [norm_integral_le_integral_norm d (μ := volume.restrict (Set.Ioi 0))]

/-- **Proposition 3.1 (Levitan part)** (`\label{mkmkpik}`, `main.tex:634-642`): invariance of
boundedness, continuity, `A`-domain boundedness, and Levitan `(x, Λ', A, C(K))`-almost periodicity
under the infinite convolution product `infiniteConvProduct R f`. -/
theorem infiniteConvProduct_levitanAlmostPeriodic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Λ' : Set (EuclideanSpace ℝ (Fin 1))}
    (hΛ' : Λ'.Nonempty) {A : X →ₗ.[ℂ] X} (hA : A.IsClosed) {R : ℝ → (X →L[ℂ] X)}
    (hR_sc : ∀ x : X, ContinuousOn (fun s ↦ R s x) (Set.Ioi 0))
    (hR_comm : ∀ s > 0, ∀ x (hx : x ∈ A.domain),
      ∃ hRx : R s x ∈ A.domain, R s (A ⟨x, hx⟩) = A ⟨R s x, hRx⟩)
    (hR_int : IntegrableOn (fun s ↦ ‖R s‖) (Set.Ioi 0) volume)
    {f : EuclideanSpace ℝ (Fin 1) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (hf_dom : ∀ t, f t ∈ A.domain)
    (hAf_bdd : ∃ C : ℝ, ∀ t, ‖A ⟨f t, hf_dom t⟩‖ ≤ C)
    (hf_ap : IsLevitanAlmostPeriodic univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ f t)) :
    (∃ C : ℝ, ∀ t, ‖infiniteConvProduct R f t‖ ≤ C) ∧
      Continuous (infiniteConvProduct R f) ∧
      (∃ hF_dom : ∀ t, infiniteConvProduct R f t ∈ A.domain,
        ∃ C : ℝ, ∀ t, ‖A ⟨infiniteConvProduct R f t, hF_dom t⟩‖ ≤ C) ∧
      IsLevitanAlmostPeriodic univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
        (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K)
        (fun t _ ↦ infiniteConvProduct R f t) := by
  have hAf_cont := continuous_linearPMap_apply_of_levitanAlmostPeriodic hΛ' hf_cont hf_dom hf_ap
  choose hF_dom hAF_eq using infiniteConvProduct_mem_domain_and_apply hA hR_sc hR_comm hR_int
    hf_bdd hf_cont hf_dom hAf_bdd hAf_cont
  have hF_cont := continuous_infiniteConvProduct hR_sc hR_int hf_bdd hf_cont
  have hAF_cont : Continuous (fun t ↦ A ⟨infiniteConvProduct R f t, hF_dom t⟩) :=
    (funext hAF_eq) ▸ continuous_infiniteConvProduct hR_sc hR_int hAf_bdd hAf_cont
  rcases bdd_infiniteConvProduct hR_sc hR_int hAf_bdd hAf_cont with ⟨CA, hCA⟩
  refine ⟨bdd_infiniteConvProduct hR_sc hR_int hf_bdd hf_cont, hF_cont,
    ⟨hF_dom, CA, fun t ↦ (hAF_eq t).symm ▸ hCA t⟩,
    levitanAlmostPeriodic_of_norm_shift_sub_linearPMap hF_cont hF_dom hAF_cont fun ε hε K hcK _ ↦
      ?_⟩
  rcases exists_ball_shift_bound_infiniteConvProduct hR_sc hR_int hf_bdd hf_cont hAf_bdd hAf_cont
    hcK hε with ⟨N, hN, δ, hδ, hshift⟩
  rcases norm_shift_sub_linearPMap_of_levitan hf_dom hf_ap hδ
    (isCompact_closedBall 0 N) ⟨0, mem_closedBall_self hN.le⟩ with ⟨l, hl, hτ⟩
  refine ⟨l, hl, fun t₀ ht₀ ↦ ?_⟩
  rcases hτ t₀ ht₀ with ⟨τ, hτ_mem, hbound⟩
  exact ⟨τ, hτ_mem, fun t ht ↦ hAF_eq t ▸ hshift τ hbound t ht⟩

/-- **Proposition 3.1 (Bebutov part)** (`\label{mkmkpik}`, `main.tex:634-666`): invariance of
boundedness, continuity, `A`-domain boundedness, and Bebutov `(x, Λ', A, C(K))`-uniform recurrence
under the infinite convolution product `infiniteConvProduct R f`. -/
theorem infiniteConvProduct_bebutovUniformlyRecurrent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Λ' : Set (EuclideanSpace ℝ (Fin 1))}
    {A : X →ₗ.[ℂ] X} (hA : A.IsClosed) {R : ℝ → (X →L[ℂ] X)}
    (hR_sc : ∀ x : X, ContinuousOn (fun s ↦ R s x) (Set.Ioi 0))
    (hR_comm : ∀ s > 0, ∀ x (hx : x ∈ A.domain),
      ∃ hRx : R s x ∈ A.domain, R s (A ⟨x, hx⟩) = A ⟨R s x, hRx⟩)
    (hR_int : IntegrableOn (fun s ↦ ‖R s‖) (Set.Ioi 0) volume)
    {f : EuclideanSpace ℝ (Fin 1) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (hf_dom : ∀ t, f t ∈ A.domain)
    (hAf_bdd : ∃ C : ℝ, ∀ t, ‖A ⟨f t, hf_dom t⟩‖ ≤ C)
    (hf_ur : IsBebutovUniformlyRecurrent univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ f t)) :
    (∃ C : ℝ, ∀ t, ‖infiniteConvProduct R f t‖ ≤ C) ∧
      Continuous (infiniteConvProduct R f) ∧
      (∃ hF_dom : ∀ t, infiniteConvProduct R f t ∈ A.domain,
        ∃ C : ℝ, ∀ t, ‖A ⟨infiniteConvProduct R f t, hF_dom t⟩‖ ≤ C) ∧
      IsBebutovUniformlyRecurrent univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
        (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K)
        (fun t _ ↦ infiniteConvProduct R f t) := by
  have hAf_cont := continuous_linearPMap_apply_of_bebutovUniformlyRecurrent hf_cont hf_dom hf_ur
  choose hF_dom hAF_eq using infiniteConvProduct_mem_domain_and_apply hA hR_sc hR_comm hR_int
    hf_bdd hf_cont hf_dom hAf_bdd hAf_cont
  have hF_cont := continuous_infiniteConvProduct hR_sc hR_int hf_bdd hf_cont
  have hAF_cont : Continuous (fun t ↦ A ⟨infiniteConvProduct R f t, hF_dom t⟩) :=
    (funext hAF_eq) ▸ continuous_infiniteConvProduct hR_sc hR_int hAf_bdd hAf_cont
  rcases bdd_infiniteConvProduct hR_sc hR_int hAf_bdd hAf_cont with ⟨CA, hCA⟩
  refine ⟨bdd_infiniteConvProduct hR_sc hR_int hf_bdd hf_cont, hF_cont,
    ⟨hF_dom, CA, fun t ↦ (hAF_eq t).symm ▸ hCA t⟩,
    bebutovUniformlyRecurrent_of_norm_shift_sub_linearPMap hF_cont hF_dom hAF_cont fun K hcK _ ↦ ?_⟩
  have hex : ∀ m : ℕ, ∃ v ∈ Λ', (m : ℝ) ≤ ‖v‖ ∧ ∀ t ∈ K,
      ‖infiniteConvProduct R f (t + v) - A ⟨infiniteConvProduct R f t, hF_dom t⟩‖ ≤
        1 / ((m : ℝ) + 1) := fun m ↦ by
    rcases exists_ball_shift_bound_infiniteConvProduct hR_sc hR_int hf_bdd hf_cont
      hAf_bdd hAf_cont hcK (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) with
      ⟨N, hN, δ, hδ, hshift⟩
    rcases norm_shift_sub_linearPMap_of_bebutov hf_dom hf_ur
      (isCompact_closedBall 0 N) ⟨0, mem_closedBall_self hN.le⟩ with ⟨σ, hσ, hnorm, hconv⟩
    rcases eventually_atTop.mp (hnorm.eventually_ge_atTop (m : ℝ)) with ⟨k₁, hk₁⟩
    rcases hconv δ hδ with ⟨k₂, hk₂⟩
    exact ⟨σ (max k₁ k₂), hσ _, hk₁ _ (le_max_left _ _),
      fun t ht ↦ hAF_eq t ▸ hshift _ (hk₂ _ (le_max_right _ _)) t ht⟩
  choose τ hτ hnorm hbound using hex
  refine ⟨τ, hτ, tendsto_atTop_mono hnorm tendsto_natCast_atTop_atTop, fun ε hε ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨m₀, fun k hk t ht ↦ (hbound k t ht).trans ((div_le_iff₀ (by positivity)).mpr ?_)⟩
  nlinarith [(div_lt_iff₀ hε).mp hm₀, show (m₀ : ℝ) ≤ k from Nat.cast_le.mpr hk]

/-- **Remark 3.2(iii)** (`\label{ejha}(iii)`, `main.tex:674-676`): invariance of boundedness,
continuity, and Levitan `N`-almost periodicity (`E_{η;N} ± E_{η;N} ⊆ E(ε, N)`) under
`infiniteConvProduct R f`. -/
theorem infiniteConvProduct_isLevitanNAlmostPeriodic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {R : ℝ → (X →L[ℂ] X)}
    (hR_sc : ∀ x : X, ContinuousOn (fun s ↦ R s x) (Set.Ioi 0))
    (hR_int : IntegrableOn (fun s ↦ ‖R s‖) (Set.Ioi 0) volume)
    {f : EuclideanSpace ℝ (Fin 1) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_ap : IsLevitanNAlmostPeriodic f) :
    (∃ C : ℝ, ∀ t, ‖infiniteConvProduct R f t‖ ≤ C) ∧
      Continuous (infiniteConvProduct R f) ∧
      IsLevitanNAlmostPeriodic (infiniteConvProduct R f) := by
  rcases isLevitanNAlmostPeriodicType1_iff.mp (isLevitanNAlmostPeriodic_iff_type1.mp hf_ap) with
    ⟨hf_cont, freqs, hfreqs⟩
  have hF_cont := continuous_infiniteConvProduct hR_sc hR_int hf_bdd hf_cont
  refine ⟨bdd_infiniteConvProduct hR_sc hR_int hf_bdd hf_cont, hF_cont,
    isLevitanNAlmostPeriodic_iff_type1.mpr (isLevitanNAlmostPeriodicType1_iff.mpr
      ⟨hF_cont, freqs, fun N _ ε hε ↦ ?_⟩)⟩
  rcases exists_ball_shift_bound_infiniteConvProduct hR_sc hR_int hf_bdd hf_cont hf_bdd hf_cont
    (isCompact_closedBall 0 N) hε with ⟨N', hN', δ', hδ', hshift⟩
  rcases hfreqs N' hN' δ' hδ' with ⟨k, hk, δ, hδ, hτ⟩
  refine ⟨k, hk, δ, hδ, fun τ hmod ↦ mem_almostPeriodSet_iff.mpr fun t ht ↦ ?_⟩
  have hτ_f := mem_almostPeriodSet_iff.mp (hτ τ hmod)
  exact hshift τ (fun w hw ↦ hτ_f w (mem_closedBall_zero_iff.mp hw)) t
    (mem_closedBall_zero_iff.mpr ht)

end InfiniteConvProduct

/-! ### 3. Subsection 3.2: Multi-Dimensional `L¹` Convolutions (`Prop. 3.3` & `Rem. 3.4(ii)`) -/

section L1Convolution

/-- Multi-dimensional scalar–vector `L¹` convolution
`H(t) = (h * f)(t) = ∫_{ℝ^n} h(t - s) • f(s) ds` (`main.tex:703-705`). -/
noncomputable def l1Conv {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (h : EuclideanSpace ℝ (Fin n) → ℂ) (f : EuclideanSpace ℝ (Fin n) → X)
    (t : EuclideanSpace ℝ (Fin n)) : X :=
  ∫ s : EuclideanSpace ℝ (Fin n), h (t - s) • f s

/-- Function-level definitional formula for `l1Conv`. -/
theorem l1Conv_def {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (h : EuclideanSpace ℝ (Fin n) → ℂ) (f : EuclideanSpace ℝ (Fin n) → X) :
    l1Conv h f = fun t ↦ ∫ s : EuclideanSpace ℝ (Fin n), h (t - s) • f s := by rfl

/-- Pointwise evaluation formula for `l1Conv`. -/
@[simp] theorem l1Conv_apply {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (h : EuclideanSpace ℝ (Fin n) → ℂ) (f : EuclideanSpace ℝ (Fin n) → X)
    (t : EuclideanSpace ℝ (Fin n)) :
    l1Conv h f t = ∫ s : EuclideanSpace ℝ (Fin n), h (t - s) • f s := by rfl

/-- Haar change-of-variables representation `l1Conv h f t = ∫ u, h u • f (t - u)`. -/
theorem l1Conv_eq_swap {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (h : EuclideanSpace ℝ (Fin n) → ℂ) (f : EuclideanSpace ℝ (Fin n) → X)
    (t : EuclideanSpace ℝ (Fin n)) :
    l1Conv h f t = ∫ u : EuclideanSpace ℝ (Fin n), h u • f (t - u) := by
  have _ : (volume : Measure (EuclideanSpace ℝ (Fin n))).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).measurePreserving.map_eq⟩
  rw [l1Conv_apply]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun u : EuclideanSpace ℝ (Fin n) ↦ h u • f (t - u)) volume t
  simpa [sub_sub_self] using hsub

/-- Bridge identifying `l1Conv` with `MeasureTheory.convolution` for `ContinuousLinearMap.lsmul ℂ ℂ`
and Lebesgue measure `volume`. -/
theorem l1Conv_eq_convolution {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (h : EuclideanSpace ℝ (Fin n) → ℂ) (f : EuclideanSpace ℝ (Fin n) → X) :
    l1Conv h f = (h ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f) := by
  ext t; rw [l1Conv_eq_swap, MeasureTheory.convolution_lsmul]

/-- Left scalar linearity of `l1Conv`. -/
theorem l1Conv_smul_left {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (c : ℂ) (h : EuclideanSpace ℝ (Fin n) → ℂ) (f : EuclideanSpace ℝ (Fin n) → X) :
    l1Conv (c • h) f = c • l1Conv h f := by
  rw [l1Conv_eq_convolution, l1Conv_eq_convolution, MeasureTheory.smul_convolution]

/-- Right scalar linearity of `l1Conv`. -/
theorem l1Conv_smul_right {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (c : ℂ) (h : EuclideanSpace ℝ (Fin n) → ℂ) (f : EuclideanSpace ℝ (Fin n) → X) :
    l1Conv h (c • f) = c • l1Conv h f := by
  rw [l1Conv_eq_convolution, l1Conv_eq_convolution, MeasureTheory.convolution_smul]

/-- Integrability of `u ↦ h u • f (t - u)` for `h ∈ L¹(ℝ^n)` and bounded continuous `f`. -/
theorem integrable_l1Conv_swap {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (t : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ h u • f (t - u)) volume := by
  rcases hf_bdd with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hmeas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin n) ↦ h u • f (t - u)) volume :=
    hh.aestronglyMeasurable.smul
      (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine (hh.norm.const_mul C').mono' hmeas (Eventually.of_forall fun u ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC (t - u)).trans (le_max_left _ _)) (norm_nonneg _)

/-- Integrability of `s ↦ h (t - s) • f s` for `h ∈ L¹(ℝ^n)` and bounded continuous `f`. -/
theorem integrable_l1Conv_integrand {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (t : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun s : EuclideanSpace ℝ (Fin n) ↦ h (t - s) • f s) volume := by
  have _ : (volume : Measure (EuclideanSpace ℝ (Fin n))).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).measurePreserving.map_eq⟩
  simpa [sub_sub_self] using (integrable_l1Conv_swap hh hf_bdd hf_cont t).comp_sub_left t

/-- Young `L¹–L^∞` pointwise bound `‖(h * f)(t)‖ ≤ C * ∫ ‖h‖`. -/
theorem norm_l1Conv_le {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f : EuclideanSpace ℝ (Fin n) → X} {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (t : EuclideanSpace ℝ (Fin n)) :
    ‖l1Conv h f t‖ ≤ C * ∫ u : EuclideanSpace ℝ (Fin n), ‖h u‖ := by
  rw [l1Conv_eq_swap]
  have hint := integrable_l1Conv_swap hh ⟨C, hC⟩ hf_cont t
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint.norm
    (hh.norm.const_mul C) fun u ↦ ?_).trans_eq (integral_const_mul C _))
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC (t - u)) (norm_nonneg _)

/-- Boundedness of `l1Conv h f` for `h ∈ L¹(ℝ^n)` and bounded continuous `f`. -/
theorem bdd_l1Conv {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) :
    ∃ C' : ℝ, ∀ t, ‖l1Conv h f t‖ ≤ C' := by
  rcases hf_bdd with ⟨C, hC⟩
  exact ⟨C * ∫ u : EuclideanSpace ℝ (Fin n), ‖h u‖, fun t ↦ norm_l1Conv_le hh hC hf_cont t⟩

/-- Continuity of `l1Conv h f` for `h ∈ L¹(ℝ^n)` and bounded continuous `f`. -/
theorem continuous_l1Conv {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) :
    Continuous (l1Conv h f) := by
  rcases hf_bdd with ⟨C, hC⟩
  have hbg : BddAbove (range fun x : EuclideanSpace ℝ (Fin n) ↦ ‖f x‖) :=
    ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  rw [l1Conv_eq_convolution]
  exact hbg.continuous_convolution_right_of_integrable (ContinuousLinearMap.lsmul ℂ ℂ) hh hf_cont

/-- Closed-operator commutation `A((h * f)(t)) = (h * (Af))(t)` (`main.tex:699-708`). -/
theorem l1Conv_mem_domain_and_apply {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A : X →ₗ.[ℂ] X} (hA : A.IsClosed)
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (hf_dom : ∀ t, f t ∈ A.domain)
    (hAf_bdd : ∃ C : ℝ, ∀ t, ‖A ⟨f t, hf_dom t⟩‖ ≤ C)
    (hAf_cont : Continuous (fun t ↦ A ⟨f t, hf_dom t⟩)) (t : EuclideanSpace ℝ (Fin n)) :
    ∃ hHt : l1Conv h f t ∈ A.domain,
      A ⟨l1Conv h f t, hHt⟩ = l1Conv h (fun u ↦ A ⟨f u, hf_dom u⟩) t := by
  rw [l1Conv_eq_swap, l1Conv_eq_swap]
  refine linearPMap_integral_mem_and_apply hA (integrable_l1Conv_swap hh hf_bdd hf_cont t)
    (integrable_l1Conv_swap hh hAf_bdd hAf_cont t) (Eventually.of_forall fun u ↦
      ⟨A.domain.smul_mem (h u) (hf_dom (t - u)), A.map_smul (h u) ⟨f (t - u), hf_dom (t - u)⟩⟩)

private theorem exists_tail_compl_closedBall_lt {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Integrable g volume) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧
      ∫ u in (closedBall (0 : EuclideanSpace ℝ (Fin n)) L)ᶜ, g u < η := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ (closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1))ᶜ
  have hanti : Antitone S := fun _ _ hm ↦ compl_subset_compl.mpr
    (closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hm 1))
  have hinter : (⋂ m : ℕ, S m) = ∅ := by
    ext u; simp only [mem_iInter, mem_compl_iff, mem_closedBall_zero_iff, not_le,
      mem_empty_iff_false, iff_false, not_forall, not_lt, S]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖u‖; exact ⟨m, by linarith⟩
  have htend := tendsto_setIntegral_of_antitone
    (fun _ ↦ isClosed_closedBall.measurableSet.compl) hanti ⟨0, hg.integrableOn⟩
  rw [hinter, setIntegral_empty] at htend
  rcases eventually_atTop.mp (htend.eventually (gt_mem_nhds hη)) with ⟨m, hm⟩
  exact ⟨(m : ℝ) + 1, by positivity, hm m le_rfl⟩

/-- Quantitative compact-set shift transfer for `l1Conv`: given `h ∈ L¹(ℝ^n)`, bounded continuous
`f, g : ℝ^n → X`, compact `K ⊆ ℝ^n`, and `ε > 0`, there exist `N > 0` and `δ > 0` such that
`‖f(w + τ) - g(w)‖ ≤ δ` on `closedBall 0 N` implies `‖l1Conv h f (t + τ) - l1Conv h g t‖ ≤ ε` for
all `t ∈ K`. -/
theorem exists_ball_shift_bound_l1Conv {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f g : EuclideanSpace ℝ (Fin n) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (hg_bdd : ∃ C : ℝ, ∀ t, ‖g t‖ ≤ C) (hg_cont : Continuous g)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ τ : EuclideanSpace ℝ (Fin n),
      (∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) N, ‖f (w + τ) - g w‖ ≤ δ) →
      ∀ t ∈ K, ‖l1Conv h f (t + τ) - l1Conv h g t‖ ≤ ε := by
  rcases hf_bdd with ⟨Cf₀, hCf₀⟩; rcases hg_bdd with ⟨Cg₀, hCg₀⟩
  let Cf : ℝ := max Cf₀ 0; let Cg : ℝ := max Cg₀ 0
  have hCf : ∀ w, ‖f w‖ ≤ Cf := fun w ↦ (hCf₀ w).trans (le_max_left _ _)
  have hCg : ∀ w, ‖g w‖ ≤ Cg := fun w ↦ (hCg₀ w).trans (le_max_left _ _)
  have hCsum_pos : 0 < Cf + Cg + 1 := by linarith [le_max_right Cf₀ 0, le_max_right Cg₀ 0]
  rcases hcK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  rcases exists_tail_compl_closedBall_lt hh.norm (div_pos (half_pos hε) hCsum_pos) with
    ⟨L, _, htail⟩
  let I : ℝ := ∫ u : EuclideanSpace ℝ (Fin n), ‖h u‖
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  let δ : ℝ := (ε / 2) / (I + 1)
  have hδ_pos : 0 < δ := div_pos (half_pos hε) (by positivity)
  refine ⟨M + L + 1, by positivity, δ, hδ_pos, fun τ hτ t ht ↦ ?_⟩
  have ht_norm : ‖t‖ ≤ M := (mem_closedBall_zero_iff.mp (hM₀ ht)).trans (le_max_left _ _)
  have hint1 := integrable_l1Conv_swap hh ⟨Cf, fun u ↦ hCf (u + τ)⟩
    (hf_cont.comp (continuous_id.add continuous_const)) t
  have hint2 := integrable_l1Conv_swap hh ⟨Cg, hCg⟩ hg_cont t
  have hshift_eq : l1Conv h f (t + τ) =
      ∫ u : EuclideanSpace ℝ (Fin n), h u • f ((t - u) + τ) := by
    rw [l1Conv_eq_swap]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [show t + τ - u = (t - u) + τ by abel]
  let d : EuclideanSpace ℝ (Fin n) → X := fun u ↦ h u • (f ((t - u) + τ) - g (t - u))
  have hd_eq : (fun u ↦ h u • f ((t - u) + τ) - h u • g (t - u)) = d :=
    funext fun u ↦ (smul_sub (h u) _ _).symm
  have hint_d : Integrable (fun u ↦ ‖d u‖) volume := by
    rw [← funext fun u ↦ congr_arg Norm.norm (congr_fun hd_eq u)]
    exact (hint1.sub hint2).norm
  rw [hshift_eq, l1Conv_eq_swap, ← integral_sub hint1 hint2]
  change ‖∫ u : EuclideanSpace ℝ (Fin n), (h u • f ((t - u) + τ) - h u • g (t - u))‖ ≤ ε
  rw [hd_eq]
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 L
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hsplit := (integral_add_compl hB_meas hint_d).symm
  have h1 : ∫ u in B, ‖d u‖ ≤ ε / 2 := by
    have hle : ∫ u in B, ‖d u‖ ≤ ∫ u in B, δ * ‖h u‖ := by
      refine integral_mono_ae hint_d.integrableOn (hh.norm.integrableOn.const_mul δ) ?_
      filter_upwards [ae_restrict_mem hB_meas] with u hu
      have hw : t - u ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (M + L + 1) := by
        rw [mem_closedBall_zero_iff]
        linarith [norm_sub_le t u, mem_closedBall_zero_iff.mp hu]
      dsimp only [d]; rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hτ _ hw) (norm_nonneg _)
    have hleI : δ * ∫ u in B, ‖h u‖ ≤ δ * I := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hh.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)) hδ_pos.le
    refine (hle.trans_eq (integral_const_mul δ _)).trans (hleI.trans ?_)
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < I + 1)]; nlinarith
  have h2 : ∫ u in Bᶜ, ‖d u‖ ≤ ε / 2 := by
    have hle : ∫ u in Bᶜ, ‖d u‖ ≤ ∫ u in Bᶜ, (Cf + Cg + 1) * ‖h u‖ := by
      refine integral_mono_ae hint_d.integrableOn
        (hh.norm.integrableOn.const_mul (Cf + Cg + 1)) ?_
      filter_upwards [ae_restrict_mem hB_meas.compl] with u _
      have hfg : ‖f ((t - u) + τ) - g (t - u)‖ ≤ Cf + Cg + 1 := by
        linarith [norm_sub_le (f ((t - u) + τ)) (g (t - u)), hCf ((t - u) + τ), hCg (t - u)]
      dsimp only [d]; rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right hfg (norm_nonneg _)
    exact (hle.trans_eq (integral_const_mul _ _)).trans ((lt_div_iff₀' hCsum_pos).mp htail).le
  linarith [norm_integral_le_integral_norm d (μ := volume)]

/-- **Proposition 3.3 (Levitan part)** (`\label{mkmkpik1}`, `main.tex:699-708`): invariance of
boundedness, continuity, `A`-domain boundedness, and Levitan `(x, Λ', A, C(K))`-almost periodicity
under the multi-dimensional `L¹` convolution `l1Conv h f`. -/
theorem l1Conv_levitanAlmostPeriodic {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Λ' : Set (EuclideanSpace ℝ (Fin n))}
    (hΛ' : Λ'.Nonempty) {A : X →ₗ.[ℂ] X} (hA : A.IsClosed)
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_cont : Continuous f) (hf_dom : ∀ t, f t ∈ A.domain)
    (hAf_bdd : ∃ C : ℝ, ∀ t, ‖A ⟨f t, hf_dom t⟩‖ ≤ C)
    (hf_ap : IsLevitanAlmostPeriodic univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ f t)) :
    (∃ C : ℝ, ∀ t, ‖l1Conv h f t‖ ≤ C) ∧
      Continuous (l1Conv h f) ∧
      (∃ hH_dom : ∀ t, l1Conv h f t ∈ A.domain,
        ∃ C : ℝ, ∀ t, ‖A ⟨l1Conv h f t, hH_dom t⟩‖ ≤ C) ∧
      IsLevitanAlmostPeriodic univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
        (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K)
        (fun t _ ↦ l1Conv h f t) := by
  have hAf_cont := continuous_linearPMap_apply_of_levitanAlmostPeriodic hΛ' hf_cont hf_dom hf_ap
  choose hH_dom hAH_eq using l1Conv_mem_domain_and_apply hA hh hf_bdd hf_cont hf_dom hAf_bdd
    hAf_cont
  have hH_cont := continuous_l1Conv hh hf_bdd hf_cont
  have hAH_cont : Continuous (fun t ↦ A ⟨l1Conv h f t, hH_dom t⟩) :=
    (funext hAH_eq) ▸ continuous_l1Conv hh hAf_bdd hAf_cont
  rcases bdd_l1Conv hh hAf_bdd hAf_cont with ⟨CA, hCA⟩
  refine ⟨bdd_l1Conv hh hf_bdd hf_cont, hH_cont,
    ⟨hH_dom, CA, fun t ↦ (hAH_eq t).symm ▸ hCA t⟩,
    levitanAlmostPeriodic_of_norm_shift_sub_linearPMap hH_cont hH_dom hAH_cont fun ε hε K hcK _ ↦
      ?_⟩
  rcases exists_ball_shift_bound_l1Conv hh hf_bdd hf_cont hAf_bdd hAf_cont hcK hε with
    ⟨N, hN, δ, hδ, hshift⟩
  rcases norm_shift_sub_linearPMap_of_levitan hf_dom hf_ap hδ
    (isCompact_closedBall 0 N) ⟨0, mem_closedBall_self hN.le⟩ with ⟨l, hl, hτ⟩
  refine ⟨l, hl, fun t₀ ht₀ ↦ ?_⟩
  rcases hτ t₀ ht₀ with ⟨τ, hτ_mem, hbound⟩
  exact ⟨τ, hτ_mem, fun t ht ↦ hAH_eq t ▸ hshift τ hbound t ht⟩

/-- **Proposition 3.3 (Bebutov part)** (`\label{mkmkpik1}`, `main.tex:699-708`): invariance of
boundedness, continuity, `A`-domain boundedness, and Bebutov `(x, Λ', A, C(K))`-uniform recurrence
under the multi-dimensional `L¹` convolution `l1Conv h f`. -/
theorem l1Conv_bebutovUniformlyRecurrent {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Λ' : Set (EuclideanSpace ℝ (Fin n))}
    {A : X →ₗ.[ℂ] X} (hA : A.IsClosed) {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume) {f : EuclideanSpace ℝ (Fin n) → X}
    (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C) (hf_cont : Continuous f)
    (hf_dom : ∀ t, f t ∈ A.domain) (hAf_bdd : ∃ C : ℝ, ∀ t, ‖A ⟨f t, hf_dom t⟩‖ ≤ C)
    (hf_ur : IsBebutovUniformlyRecurrent univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ f t)) :
    (∃ C : ℝ, ∀ t, ‖l1Conv h f t‖ ≤ C) ∧
      Continuous (l1Conv h f) ∧
      (∃ hH_dom : ∀ t, l1Conv h f t ∈ A.domain,
        ∃ C : ℝ, ∀ t, ‖A ⟨l1Conv h f t, hH_dom t⟩‖ ≤ C) ∧
      IsBebutovUniformlyRecurrent univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
        (linearPMapRel A) (fun K _ ↦ supContinuousPseudometric univ K)
        (fun t _ ↦ l1Conv h f t) := by
  have hAf_cont := continuous_linearPMap_apply_of_bebutovUniformlyRecurrent hf_cont hf_dom hf_ur
  choose hH_dom hAH_eq using l1Conv_mem_domain_and_apply hA hh hf_bdd hf_cont hf_dom hAf_bdd
    hAf_cont
  have hH_cont := continuous_l1Conv hh hf_bdd hf_cont
  have hAH_cont : Continuous (fun t ↦ A ⟨l1Conv h f t, hH_dom t⟩) :=
    (funext hAH_eq) ▸ continuous_l1Conv hh hAf_bdd hAf_cont
  rcases bdd_l1Conv hh hAf_bdd hAf_cont with ⟨CA, hCA⟩
  refine ⟨bdd_l1Conv hh hf_bdd hf_cont, hH_cont,
    ⟨hH_dom, CA, fun t ↦ (hAH_eq t).symm ▸ hCA t⟩,
    bebutovUniformlyRecurrent_of_norm_shift_sub_linearPMap hH_cont hH_dom hAH_cont fun K hcK _ ↦ ?_⟩
  have hex : ∀ m : ℕ, ∃ v ∈ Λ', (m : ℝ) ≤ ‖v‖ ∧ ∀ t ∈ K,
      ‖l1Conv h f (t + v) - A ⟨l1Conv h f t, hH_dom t⟩‖ ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
    rcases exists_ball_shift_bound_l1Conv hh hf_bdd hf_cont hAf_bdd hAf_cont hcK
      (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) with ⟨N, hN, δ, hδ, hshift⟩
    rcases norm_shift_sub_linearPMap_of_bebutov hf_dom hf_ur
      (isCompact_closedBall 0 N) ⟨0, mem_closedBall_self hN.le⟩ with ⟨σ, hσ, hnorm, hconv⟩
    rcases eventually_atTop.mp (hnorm.eventually_ge_atTop (m : ℝ)) with ⟨k₁, hk₁⟩
    rcases hconv δ hδ with ⟨k₂, hk₂⟩
    exact ⟨σ (max k₁ k₂), hσ _, hk₁ _ (le_max_left _ _),
      fun t ht ↦ hAH_eq t ▸ hshift _ (hk₂ _ (le_max_right _ _)) t ht⟩
  choose τ hτ hnorm hbound using hex
  refine ⟨τ, hτ, tendsto_atTop_mono hnorm tendsto_natCast_atTop_atTop, fun ε hε ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨m₀, fun k hk t ht ↦ (hbound k t ht).trans ((div_le_iff₀ (by positivity)).mpr ?_)⟩
  nlinarith [(div_lt_iff₀ hε).mp hm₀, show (m₀ : ℝ) ≤ k from Nat.cast_le.mpr hk]

/-- Specialization of Proposition 3.3 (`A = c • I`): `l1Conv h f` preserves boundedness and
Levitan `(N, Λ', c)`-almost periodicity (`main.tex:729-731, 755-757, 784-786`). -/
theorem l1Conv_isLevitanNCAlmostPeriodic {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Λ' : Set (EuclideanSpace ℝ (Fin n))} {c : ℂ}
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_ap : IsLevitanNCAlmostPeriodic Λ' c f) :
    (∃ C : ℝ, ∀ t, ‖l1Conv h f t‖ ≤ C) ∧ IsLevitanNCAlmostPeriodic Λ' c (l1Conv h f) := by
  have hf_cont : Continuous f := (isLevitanNCAlmostPeriodic_iff.mp hf_ap).1
  have hH_bdd := bdd_l1Conv hh hf_bdd hf_cont
  have hH_cont := continuous_l1Conv hh hf_bdd hf_cont
  by_cases hΛ' : Λ'.Nonempty
  · rcases hf_bdd with ⟨C, hC⟩
    have hcf_bdd : ∃ C' : ℝ, ∀ t, ‖(smulLinearPMap (X := X) c) ⟨f t, Submodule.mem_top⟩‖ ≤ C' :=
      ⟨‖c‖ * max C 0, fun t ↦ by
        change ‖c • f t‖ ≤ ‖c‖ * max C 0; rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((hC t).trans (le_max_left _ _)) (norm_nonneg _)⟩
    have hf_ap' : IsLevitanAlmostPeriodic univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
        (linearPMapRel (smulLinearPMap (X := X) c))
        (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ f t) := by
      rw [linearPMapRel_smulLinearPMap]
      exact (isLevitanNCAlmostPeriodic_iff_levitanAlmostPeriodic hf_cont).mp hf_ap
    rcases l1Conv_levitanAlmostPeriodic hΛ' (isClosed_smulLinearPMap c) hh ⟨C, hC⟩ hf_cont
      (fun _ ↦ Submodule.mem_top) hcf_bdd hf_ap' with ⟨_, _, _, hH_ap'⟩
    rw [linearPMapRel_smulLinearPMap] at hH_ap'
    exact ⟨hH_bdd, (isLevitanNCAlmostPeriodic_iff_levitanAlmostPeriodic hH_cont).mpr hH_ap'⟩
  · rw [not_nonempty_iff_eq_empty] at hΛ'; subst hΛ'
    exact ⟨hH_bdd, isLevitanNCAlmostPeriodic_iff.mpr
      ⟨hH_cont, fun _ _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ ht₀ ↦ False.elim ht₀⟩⟩⟩

/-- Specialization of Proposition 3.3 (`A = c • I`): `l1Conv h f` preserves boundedness and
uniform Poisson `(Λ', c)`-stability (`main.tex:729-731, 755-757, 784-786`). -/
theorem l1Conv_isUniformlyPoissonCStable {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Λ' : Set (EuclideanSpace ℝ (Fin n))} {c : ℂ}
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_ur : IsUniformlyPoissonCStable Λ' c f) :
    (∃ C : ℝ, ∀ t, ‖l1Conv h f t‖ ≤ C) ∧ IsUniformlyPoissonCStable Λ' c (l1Conv h f) := by
  have hf_cont : Continuous f := (isUniformlyPoissonCStable_iff.mp hf_ur).1
  have hH_cont := continuous_l1Conv hh hf_bdd hf_cont
  rcases hf_bdd with ⟨C, hC⟩
  have hcf_bdd : ∃ C' : ℝ, ∀ t, ‖(smulLinearPMap (X := X) c) ⟨f t, Submodule.mem_top⟩‖ ≤ C' :=
    ⟨‖c‖ * max C 0, fun t ↦ by
      change ‖c • f t‖ ≤ ‖c‖ * max C 0; rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hC t).trans (le_max_left _ _)) (norm_nonneg _)⟩
  have hf_ur' : IsBebutovUniformlyRecurrent univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel (smulLinearPMap (X := X) c))
      (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ f t) := by
    rw [linearPMapRel_smulLinearPMap]
    exact (isUniformlyPoissonCStable_iff_bebutov hf_cont).mp hf_ur
  rcases l1Conv_bebutovUniformlyRecurrent (isClosed_smulLinearPMap c) hh ⟨C, hC⟩ hf_cont
    (fun _ ↦ Submodule.mem_top) hcf_bdd hf_ur' with ⟨hH_bdd, _, _, hH_ur'⟩
  rw [linearPMapRel_smulLinearPMap] at hH_ur'
  exact ⟨hH_bdd, (isUniformlyPoissonCStable_iff_bebutov hH_cont).mpr hH_ur'⟩

/-- Specialization of Proposition 3.3 (`Λ' = univ`, `c = 1`): `l1Conv h f` preserves boundedness
and classical uniform Poisson stability. -/
theorem l1Conv_isUniformlyPoissonStable {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume) {f : EuclideanSpace ℝ (Fin n) → X}
    (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C) (hf_ps : IsUniformlyPoissonStable f) :
    (∃ C : ℝ, ∀ t, ‖l1Conv h f t‖ ≤ C) ∧ IsUniformlyPoissonStable (l1Conv h f) := by
  rcases l1Conv_isUniformlyPoissonCStable hh hf_bdd
    (isUniformlyPoissonCStable_univ_one_iff.mpr hf_ps) with ⟨hbdd, hps⟩
  exact ⟨hbdd, isUniformlyPoissonCStable_univ_one_iff.mp hps⟩

/-- **Remark 3.4(ii)** (`\label{ejha1}(ii)`, `main.tex:713-715`): invariance of boundedness,
continuity, and multi-dimensional Levitan `N`-almost periodicity (`E_{η;N} ± E_{η;N} ⊆ E(ε, N)`)
under `l1Conv h f`. -/
theorem l1Conv_isLevitanNAlmostPeriodic {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (hf_ap : IsLevitanNAlmostPeriodic f) :
    (∃ C : ℝ, ∀ t, ‖l1Conv h f t‖ ≤ C) ∧ Continuous (l1Conv h f) ∧
      IsLevitanNAlmostPeriodic (l1Conv h f) := by
  rcases isLevitanNAlmostPeriodicType1_iff.mp (isLevitanNAlmostPeriodic_iff_type1.mp hf_ap) with
    ⟨hf_cont, freqs, hfreqs⟩
  have hH_cont := continuous_l1Conv hh hf_bdd hf_cont
  refine ⟨bdd_l1Conv hh hf_bdd hf_cont, hH_cont,
    isLevitanNAlmostPeriodic_iff_type1.mpr (isLevitanNAlmostPeriodicType1_iff.mpr
      ⟨hH_cont, freqs, fun N _ ε hε ↦ ?_⟩)⟩
  rcases exists_ball_shift_bound_l1Conv hh hf_bdd hf_cont hf_bdd hf_cont
    (isCompact_closedBall 0 N) hε with ⟨N', hN', δ', hδ', hshift⟩
  rcases hfreqs N' hN' δ' hδ' with ⟨k, hk, δ, hδ, hτ⟩
  refine ⟨k, hk, δ, hδ, fun τ hmod ↦ mem_almostPeriodSet_iff.mpr fun t ht ↦ ?_⟩
  have hτ_f := mem_almostPeriodSet_iff.mp (hτ τ hmod)
  exact hshift τ (fun w hw ↦ hτ_f w (mem_closedBall_zero_iff.mp hw)) t
    (mem_closedBall_zero_iff.mpr ht)

end L1Convolution

end Papers.arxiv_2209_13576
