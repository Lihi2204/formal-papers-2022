module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Approximation
public import PaperLib.Analysis.Semigroups.KurtzConvergence
public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Normed.Operator.Exponential
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Convergence of Semigroups: Trotter–Kato Equivalence and Kurtz's Singular Convergence Theorem

Formalizes Section 8 (, `konkusarchiv.tex`, ll. 1303–1328) of Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354v1`, under standard Lean axioms:

1. **Resolvent scaling and bounded-generator resolvent bridges**:
   * `resolvent_smul_linearPMap`, `resolvent_smul_contractionGenerator_eq`,
     `resolventFun_rescale_contractionSemigroup`, `resolventFun_rescale_inv_contractionSemigroup`,
     `resolvent_ofBounded_generator_eq`.
2. **Classical Trotter–Kato Theorem for `ε ∈ (0, 1]` as `ε → 0⁺` (`\eqref{alt:1}`, ll. 1307–1312)**:
   * `trotter_kato_nhdsGT_compact_of_tendsto_resolvent`,
     `tendsto_resolvent_nhdsGT_of_tendsto_semigroup`,
     `hasGrowthBound_limit_of_tendsto_semigroup_nhdsGT`,
     `trotter_kato_nhdsGT_tfae`, `tendsto_semigroup_nhdsGT_iff_exists_tendsto_resolvent`,
     `tendsto_semigroup_nhdsGT_iff_forall_tendsto_resolvent`.
3. **Asymptotic projection properties, Banach–Steinhaus construction, and Abel small-`λ` limit**:
   * `existsUnique_limitProjection_of_forall_exists_tendsto`, `limitProjection_comp_self`,
     `limitProjection_eq_self_of_mem_range`, `isClosed_range_limitProjection`,
     `tendsto_smul_resolvent_nhdsGT_zero_of_tendsto_atTop`,
     `tendsto_smul_resolventFun_nhdsGT_zero_of_tendsto_atTop`.
4. **Necessity of `\eqref{alt:3}` and Kurtz's singular convergence theorem (`\ref{tkurtza}`,
   ll. 1314–1327)**:
   * `tendsto_resolvent_of_tendsto_singular_semigroup`,
     `tendstoUniformlyOn_kurtz_compact_Ici_of_mem_range`,
     `tendstoUniformlyOn_kurtz_compact_Ioi`, `tendsto_kurtz_of_pos`,
     `kurtz_singular_convergence`, `kurtz_contraction_resolventFun`,
     `kurtz_contraction_ofBounded`, and the concrete two-scale witness
     `exists_kurtz_nhdsGT_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory OperatorSemigroup Set TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2204_09354

/-! ### 1. Resolvent scaling and bounded-generator resolvent identities -/

section ResolventScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `lam / c` belongs to the resolvent set of an unbounded operator `A` and `c ≠ 0`, then
`c⁻¹ • LinearPMap.resolvent A (lam / c)` is the resolvent of `c • A` at `lam`. -/
theorem isResolventAt_smul_linearPMap (A : E →ₗ.[ℝ] E) {c lam : ℝ} (hc : c ≠ 0)
    (hmem : lam / c ∈ LinearPMap.resolventSet A) :
    LinearPMap.IsResolventAt (c • A) lam (c⁻¹ • LinearPMap.resolvent A (lam / c)) := by
  let R : E →L[ℝ] E := LinearPMap.resolvent A (lam / c)
  have hdom : ∀ y : E, (c⁻¹ • R) y ∈ (c • A).domain := fun y ↦ by
    change c⁻¹ • R y ∈ A.domain
    exact Submodule.smul_mem A.domain c⁻¹ (LinearPMap.resolvent_mem_domain hmem y)
  refine ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hRy : R y ∈ A.domain := LinearPMap.resolvent_mem_domain hmem y
    have hsub : (⟨(c⁻¹ • R) y, hdom y⟩ : (c • A).domain) = c⁻¹ • (⟨R y, hRy⟩ : A.domain) :=
      Subtype.ext rfl
    change lam • (c⁻¹ • R y) - (c • A) ⟨(c⁻¹ • R) y, hdom y⟩ = y
    rw [hsub]
    change lam • (c⁻¹ • R y) - c • A (c⁻¹ • ⟨R y, hRy⟩) = y
    rw [A.map_smul, smul_comm c c⁻¹, smul_comm lam c⁻¹, ← smul_sub]
    have hkey : c • ((lam / c) • R y - A ⟨R y, hRy⟩) = lam • R y - c • A ⟨R y, hRy⟩ := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ lam hc]
    rw [← hkey, LinearPMap.smul_sub_apply_resolvent hmem y, inv_smul_smul₀ hc]
  · let xA : A.domain := ⟨(x : E), x.2⟩
    have hkey : lam • (x : E) - (c • A) x = c • ((lam / c) • (x : E) - A xA) := by
      change lam • (x : E) - c • A xA = c • ((lam / c) • (x : E) - A xA)
      rw [smul_sub, smul_smul, mul_div_cancel₀ lam hc]
    change c⁻¹ • R (lam • (x : E) - (c • A) x) = (x : E)
    rw [hkey, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact LinearPMap.resolvent_smul_sub_apply hmem xA

/-- Membership of `lam` in `LinearPMap.resolventSet (c • A)` when `c ≠ 0` and
`lam / c ∈ LinearPMap.resolventSet A`. -/
theorem mem_resolventSet_smul_linearPMap (A : E →ₗ.[ℝ] E) {c lam : ℝ} (hc : c ≠ 0)
    (hmem : lam / c ∈ LinearPMap.resolventSet A) :
    lam ∈ LinearPMap.resolventSet (c • A) :=
  (isResolventAt_smul_linearPMap A hc hmem).mem_resolventSet

/-- Scaling identity `(λ - c A)⁻¹ = c⁻¹ (λ / c - A)⁻¹` for unbounded linear operators. -/
theorem resolvent_smul_linearPMap (A : E →ₗ.[ℝ] E) {c lam : ℝ} (hc : c ≠ 0)
    (hmem : lam / c ∈ LinearPMap.resolventSet A) :
    LinearPMap.resolvent (c • A) lam = c⁻¹ • LinearPMap.resolvent A (lam / c) :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_smul_linearPMap A hc hmem)

/-- For a contraction semigroup `T` on a real Banach space and `ε, lam > 0`, the resolvent of
`ε • T.generator` at `lam` equals `ε⁻¹ • T.resolventFun (lam / ε)`. -/
theorem resolvent_smul_contractionGenerator_eq [CompleteSpace E] (T : ContractionSemigroup E)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    LinearPMap.resolvent (ε • T.toStronglyContinuousSemigroup.generator) lam =
      ε⁻¹ • T.resolventFun (lam / ε) := by
  have hdiv : 0 < lam / ε := div_pos hlam hε
  have hmem := T.toStronglyContinuousSemigroup.mem_resolventSet_generator T.hasGrowthBound hdiv
  rw [resolvent_smul_linearPMap _ hε.ne' hmem, T.generator_resolvent_eq hdiv,
    T.resolventFun_of_pos hdiv]

/-- For a contraction semigroup `T` on a real Banach space and `c > 0`, `lam > 0`, the Laplace
resolvent of the time-rescaled semigroup `T.rescale c` satisfies
`(T.rescale c).resolventFun lam = c⁻¹ • T.resolventFun (lam / c)`. -/
theorem resolventFun_rescale_contractionSemigroup [CompleteSpace E] (T : ContractionSemigroup E)
    {c : ℝ≥0} (hc : 0 < c) {lam : ℝ} (hlam : 0 < lam) :
    (T.rescale c).resolventFun lam = (c : ℝ)⁻¹ • T.resolventFun (lam / (c : ℝ)) := by
  have hc_real : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  rw [(T.rescale c).resolventFun_of_pos hlam, ← (T.rescale c).generator_resolvent_eq hlam,
    T.rescale_toStronglyContinuousSemigroup,
    T.toStronglyContinuousSemigroup.rescale_generator_of_pos hc,
    resolvent_smul_contractionGenerator_eq T hc_real hlam]

/-- For a contraction semigroup `T` on a real Banach space and `ε, lam > 0`, accelerating `T` by
`ε⁻¹` transforms its resolvent according to
`(T.rescale ⟨ε⁻¹, _⟩).resolventFun lam = ε • T.resolventFun (ε * lam)`. -/
theorem resolventFun_rescale_inv_contractionSemigroup [CompleteSpace E]
    (T : ContractionSemigroup E) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    (T.rescale ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩).resolventFun lam = ε • T.resolventFun (ε * lam) := by
  have hc : 0 < (⟨ε⁻¹, inv_nonneg.mpr hε.le⟩ : ℝ≥0) :=
    NNReal.coe_pos.mp (inv_pos.mpr hε)
  rw [resolventFun_rescale_contractionSemigroup T hc hlam]
  change (ε⁻¹)⁻¹ • T.resolventFun (lam / ε⁻¹) = ε • T.resolventFun (ε * lam)
  rw [inv_inv, div_inv_eq_mul, mul_comm lam ε]

/-- Explicit resolvent witness for a bounded-generator semigroup `ofBounded B` from a two-sided
continuous linear inverse `R_B` of `lam • id - B`. -/
theorem isResolventAt_ofBounded_generator [CompleteSpace E] (B R_B : E →L[ℝ] E) (lam : ℝ)
    (hright : (lam • ContinuousLinearMap.id ℝ E - B).comp R_B = ContinuousLinearMap.id ℝ E)
    (hleft : R_B.comp (lam • ContinuousLinearMap.id ℝ E - B) = ContinuousLinearMap.id ℝ E) :
    LinearPMap.IsResolventAt (StronglyContinuousSemigroup.ofBounded B).generator lam R_B := by
  have hdom : ∀ y : E, R_B y ∈ (StronglyContinuousSemigroup.ofBounded B).generator.domain :=
    fun y ↦ by
      rw [StronglyContinuousSemigroup.generator_domain,
        StronglyContinuousSemigroup.ofBounded_domain_eq_top]
      trivial
  have hgen : ∀ z : (StronglyContinuousSemigroup.ofBounded B).generator.domain,
      (StronglyContinuousSemigroup.ofBounded B).generator z = B (z : E) := fun z ↦ by
    simpa using (LinearPMap.ext_iff.mp (StronglyContinuousSemigroup.ofBounded_generator B)).2
      (x := (z : E)) (hf := z.2) (hg := trivial)
  refine ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
  · change lam • R_B y - (StronglyContinuousSemigroup.ofBounded B).generator ⟨R_B y, hdom y⟩ = y
    rw [hgen ⟨R_B y, hdom y⟩]
    simpa only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun hright y
  · change R_B (lam • (x : E) - (StronglyContinuousSemigroup.ofBounded B).generator x) = (x : E)
    rw [hgen x]
    simpa only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun hleft (x : E)

/-- If `R_B` is a two-sided inverse of `lam • id - B`, then `lam` belongs to the resolvent set of
`(ofBounded B).generator` and its resolvent at `lam` equals `R_B`. -/
theorem resolvent_ofBounded_generator_eq [CompleteSpace E] (B R_B : E →L[ℝ] E) (lam : ℝ)
    (hright : (lam • ContinuousLinearMap.id ℝ E - B).comp R_B = ContinuousLinearMap.id ℝ E)
    (hleft : R_B.comp (lam • ContinuousLinearMap.id ℝ E - B) = ContinuousLinearMap.id ℝ E) :
    lam ∈ LinearPMap.resolventSet (StronglyContinuousSemigroup.ofBounded B).generator ∧
      LinearPMap.resolvent (StronglyContinuousSemigroup.ofBounded B).generator lam = R_B := by
  have his := isResolventAt_ofBounded_generator B R_B lam hright hleft
  exact ⟨his.mem_resolventSet, LinearPMap.resolvent_eq_of_isResolventAt his⟩

end ResolventScaling

/-! ### 2. Classical Trotter–Kato Theorem on `(0, 1]` (`ε → 0⁺`) -/

section TrotterKato

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma mem_nhdsGT_Ioc_zero_one : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
  Ioc_mem_nhdsGT zero_lt_one

omit [CompleteSpace E] in
/-- Automatic uniform boundedness of a limit semigroup `S`: if `(T ε)` has growth bound `(0, M)` for
all `ε ∈ (0, 1]` and `T ε t f → S t f` pointwise as `ε → 0⁺`, then `S` also has growth bound
`(0, M)`. -/
theorem hasGrowthBound_limit_of_tendsto_semigroup_nhdsGT
    {T : ℝ → StronglyContinuousSemigroup E} {S : StronglyContinuousSemigroup E} {M : ℝ}
    (hbT : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    (hpt : ∀ (t : ℝ≥0) (f : E), Tendsto (fun ε : ℝ ↦ T ε t f) (𝓝[>] 0) (𝓝 (S t f))) :
    S.HasGrowthBound 0 M := by
  have hM1 : 1 ≤ M := (hbT (1 / 2) ⟨by norm_num, by norm_num⟩).one_le
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hM1 fun t ht ↦ ?_
  rw [zero_mul, Real.exp_zero, mul_one, ← Real.coe_toNNReal t ht, S.realOperator_coe]
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hM1) fun f ↦ ?_
  refine le_of_tendsto (hpt t.toNNReal f).norm ?_
  filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε
  have hbound : ‖T ε t.toNNReal‖ ≤ M := by
    rw [← (T ε).realOperator_coe]
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      (hbT ε hε).bound _ (t.toNNReal).coe_nonneg
  exact ((T ε t.toNNReal).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg f))

/-- Forward Trotter–Kato convergence on compact subsets of `[0, ∞)` as `ε → 0⁺`: for semigroups
`T ε` equibounded on `(0, 1]` and a bounded limit semigroup `S`, single-point strong resolvent
convergence at `lam₀ > 0` implies uniform strong convergence on every compact `K ⊆ [0, ∞)`. -/
theorem trotter_kato_nhdsGT_compact_of_tendsto_resolvent
    {T : ℝ → StronglyContinuousSemigroup E} {S : StronglyContinuousSemigroup E}
    {M M₀ lam₀ : ℝ} (hbT : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    (hbS : S.HasGrowthBound 0 M₀) (hlam₀ : 0 < lam₀)
    (hres : ∀ f : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam₀ f)
      (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S.generator lam₀ f)))
    (f : E) {K : Set ℝ} (hK0 : K ⊆ Set.Ici (0 : ℝ)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t f)
      (fun t : ℝ ↦ S.realOperator t f) (𝓝[>] 0) K := by
  classical
  let T' : ℝ → StronglyContinuousSemigroup E :=
    fun ε ↦ if ε ∈ Set.Ioc (0 : ℝ) 1 then T ε else S
  let B : ℝ := max M M₀
  have hbS' : S.HasGrowthBound 0 B := hbS.mono_const (le_max_right M M₀)
  have hbT' : ∀ ε : ℝ, (T' ε).HasGrowthBound 0 B := fun ε ↦ by
    dsimp only [T']
    split_ifs with hε
    · exact (hbT ε hε).mono_const (le_max_left M M₀)
    · exact hbS'
  have hres' : ∀ g : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T' ε).generator lam₀ g)
      (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S.generator lam₀ g)) := fun g ↦ by
    refine (hres g).congr' ?_
    filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε
    simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]
  obtain ⟨r, hr⟩ := hK.bddAbove
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) r := fun t ht ↦ ⟨hK0 ht, hr ht⟩
  have hunif' :=
    (S.tendstoUniformlyOn_realOperator_of_tendsto_resolvent hbS' hbT' hlam₀ hres' f r).mono hK_sub
  refine hunif'.congr ?_
  filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε t _
  simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]

/-- Converse Laplace direction of Trotter–Kato as `ε → 0⁺`: pointwise semigroup convergence for all
`t ≥ 0` implies strong resolvent convergence at every `lam > 0`. -/
theorem tendsto_resolvent_nhdsGT_of_tendsto_semigroup
    {T : ℝ → StronglyContinuousSemigroup E} {S : StronglyContinuousSemigroup E}
    {M M₀ : ℝ} (hbT : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    (hbS : S.HasGrowthBound 0 M₀)
    (hpt : ∀ t : ℝ, 0 ≤ t → ∀ f : E,
      Tendsto (fun ε : ℝ ↦ (T ε).realOperator t f) (𝓝[>] 0) (𝓝 (S.realOperator t f)))
    {lam : ℝ} (hlam : 0 < lam) (f : E) :
    Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam f)
      (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S.generator lam f)) := by
  classical
  let T' : ℝ → StronglyContinuousSemigroup E :=
    fun ε ↦ if ε ∈ Set.Ioc (0 : ℝ) 1 then T ε else S
  let B : ℝ := max M M₀
  have hbS' : S.HasGrowthBound 0 B := hbS.mono_const (le_max_right M M₀)
  have hbT' : ∀ ε : ℝ, (T' ε).HasGrowthBound 0 B := fun ε ↦ by
    dsimp only [T']
    split_ifs with hε
    · exact (hbT ε hε).mono_const (le_max_left M M₀)
    · exact hbS'
  have hpt' : ∀ (t : ℝ≥0) (g : E), Tendsto (fun ε : ℝ ↦ T' ε t g) (𝓝[>] 0) (𝓝 (S t g)) :=
    fun t g ↦ by
      have htg : Tendsto (fun ε : ℝ ↦ T ε t g) (𝓝[>] 0) (𝓝 (S t g)) := by
        simpa only [StronglyContinuousSemigroup.realOperator_coe] using hpt (t : ℝ) t.coe_nonneg g
      refine htg.congr' ?_
      filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε
      simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]
  refine (S.tendsto_resolvent_of_tendsto_semigroup hbS' hbT' hpt' hlam f).congr' ?_
  filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε
  simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]

/-- Classical Trotter–Kato five-way equivalence for equibounded `C₀`-semigroups `T ε` (`ε ∈ (0, 1]`)
and a bounded `C₀`-semigroup `S` as `ε → 0⁺`: compact-subset uniform convergence on `[0, ∞)`,
pointwise semigroup convergence on `[0, ∞)`, strong resolvent convergence for all `lam > 0`, strong
resolvent convergence at a fixed `lam₀ > 0`, and strong resolvent convergence at some `lam > 0` are
all equivalent. -/
theorem trotter_kato_nhdsGT_tfae
    {T : ℝ → StronglyContinuousSemigroup E} {S : StronglyContinuousSemigroup E}
    {M M₀ lam₀ : ℝ} (hbT : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    (hbS : S.HasGrowthBound 0 M₀) (hlam₀ : 0 < lam₀) :
    List.TFAE
      [∀ (f : E) {K : Set ℝ}, K ⊆ Set.Ici (0 : ℝ) → IsCompact K →
         TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t f)
           (fun t : ℝ ↦ S.realOperator t f) (𝓝[>] 0) K,
       ∀ t : ℝ, 0 ≤ t → ∀ f : E,
         Tendsto (fun ε : ℝ ↦ (T ε).realOperator t f) (𝓝[>] 0) (𝓝 (S.realOperator t f)),
       ∀ lam : ℝ, 0 < lam → ∀ f : E,
         Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam f)
           (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S.generator lam f)),
       ∀ f : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam₀ f)
         (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S.generator lam₀ f)),
       ∃ lam : ℝ, 0 < lam ∧ ∀ f : E,
         Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam f)
           (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S.generator lam f))] := by
  tfae_have 1 → 2 := fun hunif t ht f ↦
    (hunif f (singleton_subset_iff.mpr ht) isCompact_singleton).tendsto_at (mem_singleton t)
  tfae_have 2 → 3 := fun hpt lam hlam f ↦
    tendsto_resolvent_nhdsGT_of_tendsto_semigroup hbT hbS hpt hlam f
  tfae_have 3 → 4 := fun hall f ↦ hall lam₀ hlam₀ f
  tfae_have 4 → 5 := fun h₀ ↦ ⟨lam₀, hlam₀, h₀⟩
  tfae_have 5 → 1 := by
    rintro ⟨lam, hlam, hres⟩ f K hK0 hK
    exact trotter_kato_nhdsGT_compact_of_tendsto_resolvent hbT hbS hlam hres f hK0 hK
  tfae_finish

/-- Equivalence between pointwise semigroup convergence on `[0, ∞)` and single-point strong
resolvent convergence at some `lam > 0` as `ε → 0⁺`. -/
theorem tendsto_semigroup_nhdsGT_iff_exists_tendsto_resolvent
    {T : ℝ → StronglyContinuousSemigroup E} {S : StronglyContinuousSemigroup E}
    {M M₀ : ℝ} (hbT : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    (hbS : S.HasGrowthBound 0 M₀) :
    (∀ t : ℝ, 0 ≤ t → ∀ f : E,
      Tendsto (fun ε : ℝ ↦ (T ε).realOperator t f) (𝓝[>] 0) (𝓝 (S.realOperator t f))) ↔
      ∃ lam : ℝ, 0 < lam ∧ ∀ f : E,
        Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam f)
          (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S.generator lam f)) :=
  (trotter_kato_nhdsGT_tfae hbT hbS one_pos).out 2 5

/-- Equivalence between pointwise semigroup convergence on `[0, ∞)` and strong resolvent
convergence for all `lam > 0` as `ε → 0⁺`. -/
theorem tendsto_semigroup_nhdsGT_iff_forall_tendsto_resolvent
    {T : ℝ → StronglyContinuousSemigroup E} {S : StronglyContinuousSemigroup E}
    {M M₀ : ℝ} (hbT : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    (hbS : S.HasGrowthBound 0 M₀) :
    (∀ t : ℝ, 0 ≤ t → ∀ f : E,
      Tendsto (fun ε : ℝ ↦ (T ε).realOperator t f) (𝓝[>] 0) (𝓝 (S.realOperator t f))) ↔
      ∀ lam : ℝ, 0 < lam → ∀ f : E,
        Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam f)
          (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S.generator lam f)) :=
  (trotter_kato_nhdsGT_tfae hbT hbS one_pos).out 2 3

end TrotterKato

/-! ### 3. Asymptotic projections, Banach–Steinhaus construction, and Abel small-`λ` limit -/

section AsymptoticProjectionAndAbel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `S₀.realOperator t f` converges as `t → ∞` for every `f` in a real Banach space `E`, then by
Banach–Steinhaus there is a unique bounded linear operator `P : E →L[ℝ] E` realizing the pointwise
asymptotic limit `S₀.realOperator t f → P f`. -/
theorem existsUnique_limitProjection_of_forall_exists_tendsto [CompleteSpace E]
    (S₀ : StronglyContinuousSemigroup E)
    (hlim : ∀ f : E, ∃ y : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 y)) :
    ∃! P : E →L[ℝ] E, ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f)) := by
  let p : E → E := fun f ↦ Classical.choose (hlim f)
  have hp : ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (p f)) :=
    fun f ↦ Classical.choose_spec (hlim f)
  have hpt_bdd : ∀ f : E, ∃ C : ℝ, ∀ t : ℝ≥0, ‖S₀ t f‖ ≤ C := fun f ↦ by
    obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hp f) 1 one_pos)
    let T₀ : ℝ := max T 0
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖S₀.realOperator t f‖) (Icc (0 : ℝ) T₀) :=
      (S₀.continuous_realOperator_apply f).norm.continuousOn
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    refine ⟨max B (‖p f‖ + 1), fun t ↦ ?_⟩
    rcases le_or_gt (t : ℝ) T₀ with ht | ht
    · exact (hB ⟨(t : ℝ), ⟨t.coe_nonneg, ht⟩, by simp⟩).trans (le_max_left _ _)
    · have hdist : ‖S₀.realOperator (t : ℝ) f - p f‖ < 1 := by
        simpa [dist_eq_norm] using hT (t : ℝ) ((le_max_left T 0).trans ht.le)
      have htri : ‖S₀ t f‖ ≤ ‖S₀.realOperator (t : ℝ) f - p f‖ + ‖p f‖ := by
        rw [← S₀.realOperator_coe]
        calc ‖S₀.realOperator (t : ℝ) f‖
            = ‖(S₀.realOperator (t : ℝ) f - p f) + p f‖ := by rw [sub_add_cancel]
          _ ≤ ‖S₀.realOperator (t : ℝ) f - p f‖ + ‖p f‖ := norm_add_le _ _
      exact (htri.trans (by linarith)).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt_bdd
  let pLin : E →ₗ[ℝ] E :=
    { toFun := p
      map_add' := fun f g ↦ tendsto_nhds_unique (hp (f + g)) <| by
        simpa only [map_add] using (hp f).add (hp g)
      map_smul' := fun c f ↦ tendsto_nhds_unique (hp (c • f)) <| by
        simpa only [map_smul, RingHom.id_apply] using (hp f).const_smul c }
  have hp_bound : ∀ f : E, ‖pLin f‖ ≤ max C 0 * ‖f‖ := fun f ↦ by
    have htend : Tendsto (fun t : ℝ ↦ ‖S₀.realOperator t f‖) atTop (𝓝 ‖p f‖) := (hp f).norm
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← Real.coe_toNNReal t ht, S₀.realOperator_coe]
    exact ((S₀ t.toNNReal).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((hC t.toNNReal).trans (le_max_left C 0)) (norm_nonneg f))
  let P : E →L[ℝ] E := pLin.mkContinuous (max C 0) hp_bound
  refine ⟨P, fun f ↦ hp f, fun Q hQ ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  exact tendsto_nhds_unique (hQ f) (hp f)

/-- Any asymptotic semigroup limit operator `P` satisfies `P.comp P = P`. -/
theorem limitProjection_comp_self {S₀ : StronglyContinuousSemigroup E} {P : E →L[ℝ] E}
    (hS₀ : ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f))) :
    P.comp P = P :=
  S₀.isIdempotent_limit_of_tendsto_atTop hS₀

/-- An asymptotic semigroup limit `P` fixes every element in its range `E₀ = range P`. -/
theorem limitProjection_eq_self_of_mem_range {S₀ : StronglyContinuousSemigroup E} {P : E →L[ℝ] E}
    (hS₀ : ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f)))
    {f : E} (hf : f ∈ LinearMap.range P.toLinearMap) :
    P f = f := by
  rcases hf with ⟨g, rfl⟩
  exact DFunLike.congr_fun (S₀.isIdempotent_limit_of_tendsto_atTop hS₀) g

/-- The range subspace `E₀ = range P` of an asymptotic semigroup limit `P` is closed in `E`. -/
theorem isClosed_range_limitProjection {S₀ : StronglyContinuousSemigroup E} {P : E →L[ℝ] E}
    (hS₀ : ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f))) :
    IsClosed ((LinearMap.range P.toLinearMap : Submodule ℝ E) : Set E) :=
  S₀.isClosed_range_limit hS₀

/-- Abel small-`λ` limit for bounded `C₀`-semigroups: if `S₀` has growth bound `(0, M)` and
`S₀.realOperator t f → y` as `t → ∞`, then `lam • S₀.resolventFun hb lam f → y` as `lam → 0⁺`. -/
theorem tendsto_smul_resolventFun_nhdsGT_zero_of_tendsto_atTop [CompleteSpace E]
    {S₀ : StronglyContinuousSemigroup E} {M : ℝ} (hb : S₀.HasGrowthBound 0 M)
    {f y : E} (hlim : Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 y)) :
    Tendsto (fun lam : ℝ ↦ lam • S₀.resolventFun hb lam f) (𝓝[>] 0) (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := M * ‖f‖ + ‖y‖
  have hK_nn : 0 ≤ K :=
    add_nonneg (mul_nonneg (zero_le_one.trans hb.one_le) (norm_nonneg f)) (norm_nonneg y)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hKR1 : 0 < K * R + 1 := by nlinarith [mul_nonneg hK_nn hR_nn]
  let δ : ℝ := ε / (2 * (K * R + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with lam ⟨hlam_pos, hlam_lt⟩
  have hexp_int : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) = lam⁻¹ := by
    simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, pow_one, one_div,
      neg_mul, zero_add] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hlam_pos
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-(lam * t))) (volume.restrict (Ioi 0)) := by
    simpa only [neg_mul] using (exp_neg_integrableOn_Ioi 0 hlam_pos).integrable
  have hint_S : Integrable (fun t : ℝ ↦ Real.exp (-(lam * t)) • S₀.realOperator t f)
      (volume.restrict (Ioi 0)) :=
    (S₀.integrableOn_resolvent_integrand hb lam hlam_pos f).integrable
  have hint_y : Integrable (fun t : ℝ ↦ Real.exp (-(lam * t)) • y)
      (volume.restrict (Ioi 0)) := hint_exp.smul_const y
  have hy_eq : lam • (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • y) = y := by
    rw [integral_smul_const, hexp_int, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
  have hdiff_eq : lam • S₀.resolventFun hb lam f - y =
      lam • ∫ t in Ioi (0 : ℝ),
        (Real.exp (-(lam * t)) • S₀.realOperator t f - Real.exp (-(lam * t)) • y) := by
    conv_lhs => rw [S₀.resolventFun_apply hb hlam_pos f, ← hy_eq]
    rw [← smul_sub, ← integral_sub hint_S hint_y]
  let maj : ℝ → ℝ := fun t ↦
    (Set.Ioo (0 : ℝ) R).indicator (fun _ ↦ K) t + (ε / 2) * Real.exp (-(lam * t))
  have hint_ind : Integrable ((Set.Ioo (0 : ℝ) R).indicator (fun _ ↦ K))
      (volume.restrict (Ioi 0)) :=
    ((integrableOn_const (hs := by simp [Real.volume_Ioo])).integrable_indicator
      measurableSet_Ioo).restrict
  have hint_maj : Integrable maj (volume.restrict (Ioi 0)) :=
    hint_ind.add (hint_exp.const_mul (ε / 2))
  have hae_le : (fun t : ℝ ↦
      ‖Real.exp (-(lam * t)) • S₀.realOperator t f - Real.exp (-(lam * t)) • y‖) ≤ᵐ[
        volume.restrict (Ioi 0)] maj := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
    change ‖Real.exp (-(lam * t)) • S₀.realOperator t f - Real.exp (-(lam * t)) • y‖ ≤ maj t
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp_le : Real.exp (-(lam * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam_pos.le ht.le))
    rcases lt_or_ge t R with htR | htR
    · have hS_le : ‖S₀.realOperator t f - y‖ ≤ K := by
        have hb_t : ‖S₀.realOperator t‖ ≤ M := by
          simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound t ht.le
        have h1 : ‖S₀.realOperator t f‖ ≤ M * ‖f‖ :=
          ((S₀.realOperator t).le_opNorm f).trans
            (mul_le_mul_of_nonneg_right hb_t (norm_nonneg f))
        exact (norm_sub_le _ _).trans (by dsimp only [K]; linarith)
      have hind : (Set.Ioo (0 : ℝ) R).indicator (fun _ ↦ K) t = K :=
        Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ht, htR⟩) _
      dsimp only [maj]
      rw [hind]
      have hprod : Real.exp (-(lam * t)) * ‖S₀.realOperator t f - y‖ ≤ 1 * K :=
        mul_le_mul hexp_le hS_le (norm_nonneg _) zero_le_one
      have hpos_tail : 0 ≤ (ε / 2) * Real.exp (-(lam * t)) := by positivity
      linarith
    · have hclose : ‖S₀.realOperator t f - y‖ < ε / 2 := by
        simpa [dist_eq_norm] using hR₀ t ((le_max_left R₀ 0).trans htR)
      have hind : (Set.Ioo (0 : ℝ) R).indicator (fun _ ↦ K) t = 0 :=
        Set.indicator_of_notMem (fun hmem ↦ htR.not_gt (Set.mem_Ioo.mp hmem).2) _
      dsimp only [maj]
      rw [hind, zero_add, mul_comm (ε / 2)]
      exact mul_le_mul_of_nonneg_left hclose.le (Real.exp_nonneg _)
  have hmaj_int : ∫ t in Ioi (0 : ℝ), maj t = K * R + (ε / 2) * lam⁻¹ := by
    dsimp only [maj]
    rw [integral_add hint_ind (hint_exp.const_mul (ε / 2)),
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Ioo_subset_Ioi_self,
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hR_nn, smul_eq_mul, mul_comm R K, integral_const_mul, hexp_int]
  have hint_norm :
      ‖∫ t in Ioi (0 : ℝ),
        (Real.exp (-(lam * t)) • S₀.realOperator t f - Real.exp (-(lam * t)) • y)‖ ≤
      K * R + (ε / 2) * lam⁻¹ :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hint_S.sub hint_y).norm hint_maj hae_le).trans_eq hmaj_int)
  rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg hlam_pos.le]
  calc lam * ‖∫ t in Ioi (0 : ℝ),
        (Real.exp (-(lam * t)) • S₀.realOperator t f - Real.exp (-(lam * t)) • y)‖
      ≤ lam * (K * R + (ε / 2) * lam⁻¹) := mul_le_mul_of_nonneg_left hint_norm hlam_pos.le
    _ = lam * (K * R) + ε / 2 := by field_simp [hlam_pos.ne']
    _ ≤ lam * (K * R + 1) + ε / 2 := by nlinarith
    _ < δ * (K * R + 1) + ε / 2 := by nlinarith
    _ = ε := by dsimp only [δ]; field_simp; ring

/-- Abel small-`λ` limit in generator-resolvent form: if `S₀` has growth bound `(0, M)` and
`S₀.realOperator t f → y` as `t → ∞`, then `lam • R(lam, S₀.generator) f → y` as `lam → 0⁺`. -/
theorem tendsto_smul_resolvent_nhdsGT_zero_of_tendsto_atTop [CompleteSpace E]
    {S₀ : StronglyContinuousSemigroup E} {M : ℝ} (hb : S₀.HasGrowthBound 0 M)
    {f y : E} (hlim : Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 y)) :
    Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent S₀.generator lam f) (𝓝[>] 0) (𝓝 y) := by
  refine (tendsto_smul_resolventFun_nhdsGT_zero_of_tendsto_atTop hb hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [S₀.resolventFun_of_lt hb hlam, S₀.generator_resolvent_eq hb hlam]

/-- Abel small-`λ` limit for any `C₀`-semigroup `S₀` that converges strongly as `t → ∞` to `P`
(using Banach–Steinhaus to deduce uniform boundedness automatically). -/
theorem tendsto_smul_resolvent_nhdsGT_zero_of_forall_tendsto_atTop [CompleteSpace E]
    {S₀ : StronglyContinuousSemigroup E} {P : E →L[ℝ] E}
    (hS₀ : ∀ g : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t g) atTop (𝓝 (P g))) (f : E) :
    Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent S₀.generator lam f) (𝓝[>] 0) (𝓝 (P f)) := by
  obtain ⟨M₀, hb₀⟩ := S₀.exists_hasGrowthBound_zero_of_tendsto_atTop hS₀
  exact tendsto_smul_resolvent_nhdsGT_zero_of_tendsto_atTop hb₀ (hS₀ f)

end AsymptoticProjectionAndAbel

/-! ### 4. Singular perturbation necessity and Kurtz's singular convergence theorem -/

section KurtzTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Necessity of strong resolvent convergence `R(lam, B_ε) f → R(lam, B) (P f)` whenever
equibounded semigroups `T ε` (`ε ∈ (0, 1]`) converge pointwise for `t > 0` to `e^{t B} P f`. -/
theorem tendsto_resolvent_of_tendsto_singular_semigroup
    {T : ℝ → StronglyContinuousSemigroup E} {M : ℝ}
    (hbT : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    {P : E →L[ℝ] E} (hP : P.comp P = P)
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {ω₁ M₁ : ℝ} (hb_lim : S_lim.HasGrowthBound ω₁ M₁)
    (hpt : ∀ t : ℝ, 0 < t → ∀ f : E,
      Tendsto (fun ε : ℝ ↦ (T ε).realOperator t f) (𝓝[>] 0)
        (𝓝 (S_lim.realOperator t ⟨P f, f, rfl⟩ : E)))
    {lam : ℝ} (hlam0 : 0 < lam) (hlamω : ω₁ < lam) (f : E) :
    Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam f) (𝓝[>] 0)
      (𝓝 ((LinearPMap.resolvent S_lim.generator lam
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
          LinearMap.range P.toLinearMap) : E)) := by
  have hE₀_closed : IsClosed ((LinearMap.range P.toLinearMap : Submodule ℝ E) : Set E) := by
    rw [show ((LinearMap.range P.toLinearMap : Submodule ℝ E) : Set E) = {x | P x = x} from
      Set.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ by rw [← hy]; exact DFunLike.congr_fun hP y, fun hx ↦ ⟨x, hx⟩⟩]
    exact isClosed_eq P.continuous continuous_id
  have hE₀_complete : CompleteSpace (LinearMap.range P.toLinearMap) :=
    hE₀_closed.completeSpace_coe
  let u : LinearMap.range P.toLinearMap :=
    P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f
  have hlim_int : ((LinearPMap.resolvent S_lim.generator lam u :
      LinearMap.range P.toLinearMap) : E) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • (S_lim.realOperator t u : E) := by
    rw [S_lim.generator_resolvent_eq hb_lim hlamω, S_lim.resolvent_apply hb_lim lam hlamω u]
    have hint := (S_lim.integrableOn_resolvent_integrand hb_lim lam hlamω u).integrable
    simpa only [Submodule.subtypeL_apply, map_smul] using
      ((LinearMap.range P.toLinearMap).subtypeL.integral_comp_comm hint).symm
  classical
  let T' : ℝ → StronglyContinuousSemigroup E :=
    fun ε ↦ if ε ∈ Set.Ioc (0 : ℝ) 1 then T ε else StronglyContinuousSemigroup.id E
  have hM1 : 1 ≤ M := (hbT (1 / 2) ⟨by norm_num, by norm_num⟩).one_le
  have hbT' : ∀ ε : ℝ, (T' ε).HasGrowthBound 0 M := fun ε ↦ by
    dsimp only [T']
    split_ifs with hε
    · exact hbT ε hε
    · exact StronglyContinuousSemigroup.id_hasGrowthBound.mono_const hM1
  have hT'_int : ∀ ε : ℝ, LinearPMap.resolvent (T' ε).generator lam f =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • (T' ε).realOperator t f := fun ε ↦ by
    rw [(T' ε).generator_resolvent_eq (hbT' ε) hlam0,
      (T' ε).resolvent_apply (hbT' ε) lam hlam0 f]
  have htend' : Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T' ε).generator lam f) (𝓝[>] 0)
      (𝓝 ((LinearPMap.resolvent S_lim.generator lam u : LinearMap.range P.toLinearMap) : E)) := by
    simp_rw [hT'_int, hlim_int]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ M * ‖f‖ * Real.exp (-(lam - 0) * t)) ?_ ?_
      ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hlam0)).integrable.const_mul (M * ‖f‖)) ?_
    · exact Eventually.of_forall fun ε ↦
        ((T' ε).integrableOn_resolvent_integrand (hbT' ε) lam hlam0 f).aestronglyMeasurable
    · exact Eventually.of_forall fun ε ↦
        (ae_restrict_mem measurableSet_Ioi).mono fun _ (ht : 0 < _) ↦
          (T' ε).norm_resolvent_integrand_le (hbT' ε) lam f ht.le
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
      refine ((hpt t ht f).const_smul (Real.exp (-(lam * t)))).congr' ?_
      filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε
      simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]
  refine htend'.congr' ?_
  filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε
  simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]

/-- Kurtz convergence on compact subsets of `[0, ∞)` for initial data in `E₀ = range P`. -/
theorem tendstoUniformlyOn_kurtz_compact_Ici_of_mem_range
    {T : ℝ → StronglyContinuousSemigroup E} {M : ℝ}
    (hM : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    {S₀ : StronglyContinuousSemigroup E} {P : E →L[ℝ] E}
    (hS₀_limit : ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f)))
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hlam₁_mem : lam₁ ∈ LinearPMap.resolventSet S_lim.generator)
    (hres₁ : ∀ f : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam₁ f)
      (𝓝[>] 0) (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
          LinearMap.range P.toLinearMap) : E)))
    {f : E} (hf : f ∈ LinearMap.range P.toLinearMap)
    {K : Set ℝ} (hK0 : K ⊆ Set.Ici (0 : ℝ)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t f)
      (fun t : ℝ ↦ (S_lim.realOperator t ⟨f, hf⟩ : E)) (𝓝[>] 0) K := by
  classical
  let T' : ℝ → StronglyContinuousSemigroup E :=
    fun ε ↦ if ε ∈ Set.Ioc (0 : ℝ) 1 then T ε else StronglyContinuousSemigroup.id E
  have hM1 : 1 ≤ M := (hM (1 / 2) ⟨by norm_num, by norm_num⟩).one_le
  have hbT' : ∀ ε : ℝ, (T' ε).HasGrowthBound 0 M := fun ε ↦ by
    dsimp only [T']
    split_ifs with hε
    · exact hM ε hε
    · exact StronglyContinuousSemigroup.id_hasGrowthBound.mono_const hM1
  have hres₁' : ∀ g : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T' ε).generator lam₁ g)
      (𝓝[>] 0) (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) g) :
          LinearMap.range P.toLinearMap) : E)) := fun g ↦ by
    refine (hres₁ g).congr' ?_
    filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε
    simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]
  obtain ⟨b, hb⟩ := hK.bddAbove
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) b := fun t ht ↦ ⟨hK0 ht, hb ht⟩
  have hunif' := (tendstoUniformlyOn_kurtz_of_mem_range hbT' hS₀_limit hlam₁ hlam₁_mem hres₁' hf
    b).mono hK_sub
  refine hunif'.congr ?_
  filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε t _
  simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]

/-- Kurtz convergence on compact subsets of `(0, ∞)` for arbitrary initial data `f : E`. -/
theorem tendstoUniformlyOn_kurtz_compact_Ioi
    {T : ℝ → StronglyContinuousSemigroup E} {M : ℝ}
    (hM : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    {S₀ : StronglyContinuousSemigroup E} {P : E →L[ℝ] E}
    (hS₀_limit : ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres₀ : ∀ f : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (ε • (T ε).generator) lam₀ f)
      (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S₀.generator lam₀ f)))
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hlam₁_mem : lam₁ ∈ LinearPMap.resolventSet S_lim.generator)
    (hres₁ : ∀ f : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam₁ f)
      (𝓝[>] 0) (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
          LinearMap.range P.toLinearMap) : E)))
    (f : E) {K : Set ℝ} (hK_pos : K ⊆ Set.Ioi (0 : ℝ)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t f)
      (fun t : ℝ ↦ (S_lim.realOperator t ⟨P f, f, rfl⟩ : E)) (𝓝[>] 0) K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  obtain ⟨a, haK, hmin⟩ := hK.exists_isMinOn hKne continuousOn_id
  obtain ⟨b, hb⟩ := hK.bddAbove
  have ha_pos : 0 < a := hK_pos haK
  have hK_sub : K ⊆ Set.Icc a b := fun t ht ↦ ⟨hmin ht, hb ht⟩
  classical
  let T' : ℝ → StronglyContinuousSemigroup E :=
    fun ε ↦ if ε ∈ Set.Ioc (0 : ℝ) 1 then T ε else StronglyContinuousSemigroup.id E
  have hM1 : 1 ≤ M := (hM (1 / 2) ⟨by norm_num, by norm_num⟩).one_le
  have hbT' : ∀ ε : ℝ, (T' ε).HasGrowthBound 0 M := fun ε ↦ by
    dsimp only [T']
    split_ifs with hε
    · exact hM ε hε
    · exact StronglyContinuousSemigroup.id_hasGrowthBound.mono_const hM1
  have hε_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε.toNNReal :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ Real.toNNReal_pos.mpr hε
  have hε_tendsto : Tendsto (fun ε : ℝ ↦ (ε.toNNReal : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (Real.coe_toNNReal ε hε.le).symm
  have hres₀' : ∀ g : E,
      Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent ((ε.toNNReal : ℝ) • (T' ε).generator) lam₀ g)
        (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S₀.generator lam₀ g)) := fun g ↦ by
    refine (hres₀ g).congr' ?_
    filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε
    rw [Real.coe_toNNReal ε hε.1.le]
    simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]
  have hres₁' : ∀ g : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T' ε).generator lam₁ g)
      (𝓝[>] 0) (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) g) :
          LinearMap.range P.toLinearMap) : E)) := fun g ↦ by
    refine (hres₁ g).congr' ?_
    filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε
    simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]
  have hunif' := (tendstoUniformlyOn_kurtz_Icc_pos_of_smul hbT' hε_pos hε_tendsto hS₀_limit
    hlam₀ hres₀' hlam₁ hlam₁_mem hres₁' f ha_pos b).mono hK_sub
  refine hunif'.congr ?_
  filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε t _
  simp only [T', ite_eq_left_iff.mpr fun h ↦ absurd hε h]

/-- Pointwise Kurtz convergence at every strictly positive time `t > 0` as `ε → 0⁺`. -/
theorem tendsto_kurtz_of_pos
    {T : ℝ → StronglyContinuousSemigroup E} {M : ℝ}
    (hM : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    {S₀ : StronglyContinuousSemigroup E} {P : E →L[ℝ] E}
    (hS₀_limit : ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres₀ : ∀ f : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (ε • (T ε).generator) lam₀ f)
      (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S₀.generator lam₀ f)))
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hlam₁_mem : lam₁ ∈ LinearPMap.resolventSet S_lim.generator)
    (hres₁ : ∀ f : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam₁ f)
      (𝓝[>] 0) (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
          LinearMap.range P.toLinearMap) : E)))
    {t : ℝ} (ht : 0 < t) (f : E) :
    Tendsto (fun ε : ℝ ↦ (T ε).realOperator t f) (𝓝[>] 0)
      (𝓝 (S_lim.realOperator t ⟨P f, f, rfl⟩ : E)) :=
  (tendstoUniformlyOn_kurtz_compact_Ioi hM hS₀_limit hlam₀ hres₀ hlam₁ hlam₁_mem hres₁ f
    (singleton_subset_iff.mpr ht) isCompact_singleton).tendsto_at (mem_singleton t)

/-- **Kurtz's resolvent-version singular convergence theorem**: if `T ε` (`ε ∈ (0, 1]`) are
equibounded `C₀`-semigroups on a real Banach space `E`, `R(lam₀, ε B_ε) f → R(lam₀, A₀) f` at some
`lam₀ > 0` where `e^{t A₀} f → P f` as `t → ∞`, and `R(lam₁, B_ε) f → R(lam₁, B) (P f)` at some
`lam₁ > 0` in the resolvent set of `B = S_lim.generator` on `E₀ = range P`, then:
1. `P` is a bounded idempotent projection onto the closed subspace `E₀`,
2. `(T ε).realOperator t f → S_lim.realOperator t (P f)` for all `t > 0` and `f : E`, uniformly on
   compact subsets of `(0, ∞)`, and
3. for `f ∈ E₀`, convergence holds uniformly on compact subsets of `[0, ∞)`. -/
theorem kurtz_singular_convergence
    {T : ℝ → StronglyContinuousSemigroup E} {M : ℝ}
    (hM : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 M)
    {S₀ : StronglyContinuousSemigroup E} {P : E →L[ℝ] E}
    (hS₀_limit : ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres₀ : ∀ f : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (ε • (T ε).generator) lam₀ f)
      (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S₀.generator lam₀ f)))
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hlam₁_mem : lam₁ ∈ LinearPMap.resolventSet S_lim.generator)
    (hres₁ : ∀ f : E, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator lam₁ f)
      (𝓝[>] 0) (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
          LinearMap.range P.toLinearMap) : E))) :
    P.comp P = P ∧
    IsClosed ((LinearMap.range P.toLinearMap : Submodule ℝ E) : Set E) ∧
    (∀ t : ℝ, 0 < t → ∀ f : E,
      Tendsto (fun ε : ℝ ↦ (T ε).realOperator t f) (𝓝[>] 0)
        (𝓝 (S_lim.realOperator t ⟨P f, f, rfl⟩ : E))) ∧
    (∀ (f : E) {K : Set ℝ}, K ⊆ Set.Ioi (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t f)
        (fun t : ℝ ↦ (S_lim.realOperator t ⟨P f, f, rfl⟩ : E)) (𝓝[>] 0) K) ∧
    (∀ {f : E} (hf : f ∈ LinearMap.range P.toLinearMap) {K : Set ℝ},
      K ⊆ Set.Ici (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t f)
        (fun t : ℝ ↦ (S_lim.realOperator t ⟨f, hf⟩ : E)) (𝓝[>] 0) K) :=
  ⟨limitProjection_comp_self hS₀_limit,
   isClosed_range_limitProjection hS₀_limit,
   fun _ ht f ↦ tendsto_kurtz_of_pos hM hS₀_limit hlam₀ hres₀ hlam₁ hlam₁_mem hres₁ ht f,
   fun f _ hK_pos hK ↦
     tendstoUniformlyOn_kurtz_compact_Ioi hM hS₀_limit hlam₀ hres₀ hlam₁ hlam₁_mem hres₁ f
       hK_pos hK,
   fun hf _ hK0 hK ↦
     tendstoUniformlyOn_kurtz_compact_Ici_of_mem_range hM hS₀_limit hlam₁ hlam₁_mem hres₁ hf
       hK0 hK⟩

/-- Contraction-semigroup `resolventFun` formulation of Kurtz's singular convergence theorem for
fast-slow perturbation families `T : ℝ → ContractionSemigroup E`: replaces unbounded generator
resolvents by `ε⁻¹ • (T ε).resolventFun (lam₀ / ε)` on the fast scale and `(T ε).resolventFun lam₁`
on the slow scale. -/
theorem kurtz_contraction_resolventFun
    {T : ℝ → ContractionSemigroup E} {S₀ : ContractionSemigroup E} {P : E →L[ℝ] E}
    (hS₀_limit : ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres₀ : ∀ f : E,
      Tendsto (fun ε : ℝ ↦ ε⁻¹ • (T ε).resolventFun (lam₀ / ε) f) (𝓝[>] 0)
        (𝓝 (S₀.resolventFun lam₀ f)))
    {S_lim : StronglyContinuousSemigroup (LinearMap.range P.toLinearMap)}
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hlam₁_mem : lam₁ ∈ LinearPMap.resolventSet S_lim.generator)
    (hres₁ : ∀ f : E, Tendsto (fun ε : ℝ ↦ (T ε).resolventFun lam₁ f) (𝓝[>] 0)
      (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
          LinearMap.range P.toLinearMap) : E))) :
    (∀ t : ℝ, 0 < t → ∀ f : E,
      Tendsto (fun ε : ℝ ↦ (T ε).realOperator t f) (𝓝[>] 0)
        (𝓝 (S_lim.realOperator t ⟨P f, f, rfl⟩ : E))) ∧
    (∀ (f : E) {K : Set ℝ}, K ⊆ Set.Ioi (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t f)
        (fun t : ℝ ↦ (S_lim.realOperator t ⟨P f, f, rfl⟩ : E)) (𝓝[>] 0) K) ∧
    (∀ {f : E} (hf : f ∈ LinearMap.range P.toLinearMap) {K : Set ℝ},
      K ⊆ Set.Ici (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t f)
        (fun t : ℝ ↦ (S_lim.realOperator t ⟨f, hf⟩ : E)) (𝓝[>] 0) K) := by
  have hM : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).toStronglyContinuousSemigroup.HasGrowthBound 0 1 :=
    fun ε _ ↦ (T ε).hasGrowthBound
  have hres₀_gen : ∀ f : E,
      Tendsto (fun ε : ℝ ↦
        LinearPMap.resolvent (ε • (T ε).toStronglyContinuousSemigroup.generator) lam₀ f)
        (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S₀.toStronglyContinuousSemigroup.generator lam₀ f)) :=
    fun f ↦ by
      rw [S₀.generator_resolvent_eq hlam₀, ← S₀.resolventFun_of_pos hlam₀]
      refine (hres₀ f).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [resolvent_smul_contractionGenerator_eq (T ε) hε hlam₀, smul_apply]
  have hres₁_gen : ∀ f : E,
      Tendsto (fun ε : ℝ ↦
        LinearPMap.resolvent (T ε).toStronglyContinuousSemigroup.generator lam₁ f)
        (𝓝[>] 0) (𝓝 ((LinearPMap.resolvent S_lim.generator lam₁
          (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
            LinearMap.range P.toLinearMap) : E)) := fun f ↦
    (hres₁ f).congr fun ε ↦ by
      rw [(T ε).generator_resolvent_eq hlam₁, ← (T ε).resolventFun_of_pos hlam₁]
  have hk := kurtz_singular_convergence hM hS₀_limit hlam₀ hres₀_gen hlam₁ hlam₁_mem hres₁_gen
  exact ⟨hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2⟩

/-- Bounded-limit specialization of `kurtz_contraction_resolventFun`: when the limit semigroup on
`E₀ = range P` is generated by a bounded operator `B : E₀ →L[ℝ] E₀` whose resolvent `(lam₁ - B)⁻¹`
is witnessed by a two-sided inverse `R_B`, `(T ε).realOperator t f` converges to
`NormedSpace.exp (t • B) ⟨P f, f, rfl⟩` uniformly on compact subsets of `(0, ∞)` (and on compact
subsets of `[0, ∞)` for `f ∈ E₀`). -/
theorem kurtz_contraction_ofBounded
    {T : ℝ → ContractionSemigroup E} {S₀ : ContractionSemigroup E} {P : E →L[ℝ] E}
    (hS₀_limit : ∀ f : E, Tendsto (fun t : ℝ ↦ S₀.realOperator t f) atTop (𝓝 (P f)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres₀ : ∀ f : E,
      Tendsto (fun ε : ℝ ↦ ε⁻¹ • (T ε).resolventFun (lam₀ / ε) f) (𝓝[>] 0)
        (𝓝 (S₀.resolventFun lam₀ f)))
    (B R_B : LinearMap.range P.toLinearMap →L[ℝ] LinearMap.range P.toLinearMap)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hright : (lam₁ • ContinuousLinearMap.id ℝ (LinearMap.range P.toLinearMap) - B).comp R_B =
      ContinuousLinearMap.id ℝ (LinearMap.range P.toLinearMap))
    (hleft : R_B.comp (lam₁ • ContinuousLinearMap.id ℝ (LinearMap.range P.toLinearMap) - B) =
      ContinuousLinearMap.id ℝ (LinearMap.range P.toLinearMap))
    (hres₁ : ∀ f : E, Tendsto (fun ε : ℝ ↦ (T ε).resolventFun lam₁ f) (𝓝[>] 0)
      (𝓝 ((R_B (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
        LinearMap.range P.toLinearMap) : E))) :
    (∀ t : ℝ, 0 < t → ∀ f : E,
      Tendsto (fun ε : ℝ ↦ (T ε).realOperator t f) (𝓝[>] 0)
        (𝓝 ((NormedSpace.exp (t • B) ⟨P f, f, rfl⟩ : LinearMap.range P.toLinearMap) : E))) ∧
    (∀ (f : E) {K : Set ℝ}, K ⊆ Set.Ioi (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t f)
        (fun t : ℝ ↦ ((NormedSpace.exp (t • B) ⟨P f, f, rfl⟩ :
          LinearMap.range P.toLinearMap) : E))
        (𝓝[>] 0) K) ∧
    (∀ {f : E} (hf : f ∈ LinearMap.range P.toLinearMap) {K : Set ℝ},
      K ⊆ Set.Ici (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t f)
        (fun t : ℝ ↦ ((NormedSpace.exp (t • B) ⟨f, hf⟩ : LinearMap.range P.toLinearMap) : E))
        (𝓝[>] 0) K) := by
  have hE₀_complete : CompleteSpace (LinearMap.range P.toLinearMap) :=
    (isClosed_range_limitProjection hS₀_limit).completeSpace_coe
  obtain ⟨hmem, hR_eq⟩ := resolvent_ofBounded_generator_eq B R_B lam₁ hright hleft
  have hres₁' : ∀ f : E, Tendsto (fun ε : ℝ ↦ (T ε).resolventFun lam₁ f) (𝓝[>] 0)
      (𝓝 ((LinearPMap.resolvent (StronglyContinuousSemigroup.ofBounded B).generator lam₁
        (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
          LinearMap.range P.toLinearMap) : E)) := by
    simpa only [hR_eq] using hres₁
  obtain ⟨hpt, hIoi, hIci⟩ :=
    kurtz_contraction_resolventFun hS₀_limit hlam₀ hres₀ hlam₁ hmem hres₁'
  refine ⟨fun t ht f ↦ ?_, fun f K hK_pos hK ↦ ?_, fun {f} hf K hK0 hK ↦ ?_⟩
  · simpa only [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg B ht.le]
      using hpt t ht f
  · refine (hIoi f hK_pos hK).congr_right fun t ht ↦ ?_
    dsimp only
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg B (hK_pos ht).le]
  · refine (hIci hf hK0 hK).congr_right fun t ht ↦ ?_
    dsimp only
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg B (hK0 ht)]

/-- Concrete non-degenerate two-scale witness on `ℝ × ℝ` over `ε ∈ (0, 1]` (`ε → 0⁺`):
`T ε t (x, y) = (exp (-t) x, exp (-ε⁻¹ t) y)` has proper nonzero limit subspace `ℝ × {0}`,
satisfies all hypotheses of `kurtz_singular_convergence`, converges uniformly on compact subsets of
`(0, ∞)` at `(1, 1)` and on `[0, ∞)` at `(1, 0)`, and fails uniform convergence on `[0, 1]` at
`(0, 1)`. -/
theorem exists_kurtz_nhdsGT_witness :
    ∃ (T : ℝ → StronglyContinuousSemigroup (ℝ × ℝ))
      (S₀ : StronglyContinuousSemigroup (ℝ × ℝ))
      (P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      ⊥ < LinearMap.range P.toLinearMap ∧
      LinearMap.range P.toLinearMap < ⊤ ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 1) ∧
      (∀ p : ℝ × ℝ, Tendsto (fun t : ℝ ↦ S₀.realOperator t p) atTop (𝓝 (P p))) ∧
      (∀ {K : Set ℝ}, K ⊆ Set.Ioi (0 : ℝ) → IsCompact K →
        TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t (1, 1))
          (fun t : ℝ ↦ (Real.exp (-t), (0 : ℝ))) (𝓝[>] 0) K) ∧
      ¬ TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t (0, 1))
          (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) (𝓝[>] 0) (Set.Icc 0 1) := by
  let S_rate (c : ℝ) : StronglyContinuousSemigroup ℝ :=
    StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ ℝ)
  have h_apply : ∀ (c : ℝ) (t : ℝ≥0) (x : ℝ), S_rate c t x = Real.exp (c * (t : ℝ)) * x :=
    fun c t x ↦ by
      rw [StronglyContinuousSemigroup.ofBounded_apply_apply, smul_smul, mul_comm (t : ℝ) c,
        ContinuousLinearMap.exp_apply_of_apply_eq_smul _ rfl, ← Real.exp_eq_exp_ℝ, smul_eq_mul]
  have h_gb : ∀ {c : ℝ}, c ≤ 0 → (S_rate c).HasGrowthBound 0 1 := fun {c} hc ↦ by
    refine StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
    rw [zero_mul, Real.exp_zero, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [← Real.coe_toNNReal t ht, StronglyContinuousSemigroup.realOperator_coe,
      h_apply, Real.coe_toNNReal t ht, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg x)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc ht))
  have h_gen : ∀ (c : ℝ) (x : (S_rate c).generator.domain),
      (S_rate c).generator x = c * (x : ℝ) := fun c x ↦ by
    simpa [smul_eq_mul] using (LinearPMap.ext_iff.mp
      (StronglyContinuousSemigroup.ofBounded_generator (c • ContinuousLinearMap.id ℝ ℝ))).2
      (x := (x : ℝ)) (hf := x.2) (hg := trivial)
  let T : ℝ → StronglyContinuousSemigroup (ℝ × ℝ) := fun ε ↦
    (S_rate (-1)).prod (S_rate (-ε⁻¹))
  let S₀ : StronglyContinuousSemigroup (ℝ × ℝ) :=
    (StronglyContinuousSemigroup.id ℝ).prod (S_rate (-1))
  let P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let E₀ : Submodule ℝ (ℝ × ℝ) := LinearMap.range P.toLinearMap
  have hE₀_iff : ∀ p : ℝ × ℝ, p ∈ E₀ ↔ p.2 = 0 := fun p ↦ by
    simp only [E₀, LinearMap.mem_range, ContinuousLinearMap.coe_coe, P,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ rfl, fun hp2 ↦ ⟨(p.1, 0), Prod.ext rfl hp2.symm⟩⟩
  have hT_gb : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (T ε).HasGrowthBound 0 1 := fun ε hε ↦ by
    simpa only [max_self] using (h_gb (by norm_num : (-1 : ℝ) ≤ 0)).prod
      (h_gb (neg_nonpos.mpr (inv_nonneg.mpr hε.1.le)))
  have hS₀_limit : ∀ p : ℝ × ℝ, Tendsto (fun t : ℝ ↦ S₀.realOperator t p) atTop (𝓝 (P p)) := by
    intro p
    have h1 : Tendsto (fun t : ℝ ↦ (p.1, Real.exp (-1 * t) * p.2)) atTop (𝓝 (p.1, 0)) :=
      tendsto_const_nhds.prodMk_nhds
        (by simpa only [neg_mul, one_mul, zero_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.mul_const p.2)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← Real.coe_toNNReal t ht, StronglyContinuousSemigroup.realOperator_coe,
      StronglyContinuousSemigroup.prod_apply_apply, StronglyContinuousSemigroup.id_apply_apply,
      h_apply, Real.coe_toNNReal t ht]
  have hT_res : ∀ {ε lam : ℝ}, 0 < ε → 0 < lam → ∀ p : ℝ × ℝ,
      LinearPMap.resolvent (T ε).generator lam p =
        ((lam + 1)⁻¹ * p.1, (lam + ε⁻¹)⁻¹ * p.2) := fun {ε lam} hε hlam p ↦ by
    let Rcand : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((lam + 1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((lam + ε⁻¹)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hdom : (T ε).generator.domain = ⊤ := by
      rw [(T ε).generator_domain, StronglyContinuousSemigroup.prod_domain]
      ext q; simp [S_rate]
    have hl1 : lam + 1 ≠ 0 := by linarith
    have hl2 : lam + ε⁻¹ ≠ 0 := by positivity
    have his : LinearPMap.IsResolventAt (T ε).generator lam Rcand := by
      refine ⟨fun _ ↦ hdom ▸ Submodule.mem_top, fun q ↦ ?_, fun q ↦ ?_⟩
      · change lam • Rcand q - (T ε).generator ⟨Rcand q, _⟩ = q
        rw [(S_rate (-1)).prod_generator_apply (S_rate (-ε⁻¹)) ⟨Rcand q, _⟩, h_gen, h_gen]
        ext <;> simp [Rcand] <;> field_simp
      · rw [(S_rate (-1)).prod_generator_apply (S_rate (-ε⁻¹)) q, h_gen, h_gen]
        ext <;> simp [Rcand] <;> field_simp
    rw [LinearPMap.resolvent_eq_of_isResolventAt his]
    rfl
  have hS₀_res : ∀ p : ℝ × ℝ, LinearPMap.resolvent S₀.generator 1 p = (p.1, (2 : ℝ)⁻¹ * p.2) :=
    fun p ↦ by
      let Rcand : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hdom : S₀.generator.domain = ⊤ := by
        rw [S₀.generator_domain, StronglyContinuousSemigroup.prod_domain]
        ext q; simp [S_rate]
      have hid_gen : ∀ x : (StronglyContinuousSemigroup.id ℝ).generator.domain,
          (StronglyContinuousSemigroup.id ℝ).generator x = 0 := fun x ↦ by
        simpa using (LinearPMap.ext_iff.mp StronglyContinuousSemigroup.id_generator_eq_zero).2
          (x := (x : ℝ)) (hf := x.2) (hg := trivial)
      have his : LinearPMap.IsResolventAt S₀.generator 1 Rcand := by
        refine ⟨fun _ ↦ hdom ▸ Submodule.mem_top, fun q ↦ ?_, fun q ↦ ?_⟩
        · change (1 : ℝ) • Rcand q - S₀.generator ⟨Rcand q, _⟩ = q
          rw [(StronglyContinuousSemigroup.id ℝ).prod_generator_apply (S_rate (-1)) ⟨Rcand q, _⟩,
            hid_gen, h_gen]
          ext <;> simp [Rcand]; ring
        · rw [(StronglyContinuousSemigroup.id ℝ).prod_generator_apply (S_rate (-1)) q,
            hid_gen, h_gen]
          ext <;> simp [Rcand]; ring
      rw [LinearPMap.resolvent_eq_of_isResolventAt his]
      rfl
  have hE₀_complete : CompleteSpace E₀ :=
    (isClosed_range_limitProjection hS₀_limit).completeSpace_coe
  let B : E₀ →L[ℝ] E₀ := (-1 : ℝ) • ContinuousLinearMap.id ℝ E₀
  let R_B : E₀ →L[ℝ] E₀ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E₀
  obtain ⟨h1_mem, hSlim_res⟩ := resolvent_ofBounded_generator_eq B R_B 1
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
      change (1 : ℝ) • ((2 : ℝ)⁻¹ • (x : ℝ × ℝ)) - (-1 : ℝ) • ((2 : ℝ)⁻¹ • (x : ℝ × ℝ)) =
        (x : ℝ × ℝ)
      ext <;> simp <;> ring)
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
      change (2 : ℝ)⁻¹ • ((1 : ℝ) • (x : ℝ × ℝ) - (-1 : ℝ) • (x : ℝ × ℝ)) = (x : ℝ × ℝ)
      ext <;> simp <;> ring)
  have hres₀ : ∀ p : ℝ × ℝ,
      Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (ε • (T ε).generator) 1 p)
        (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S₀.generator 1 p)) := fun p ↦ by
    rw [hS₀_res p]
    have htend : Tendsto (fun ε : ℝ ↦ ((1 + ε)⁻¹ * p.1, (2 : ℝ)⁻¹ * p.2)) (𝓝[>] 0)
        (𝓝 (p.1, (2 : ℝ)⁻¹ * p.2)) := by
      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      have h1 : Tendsto (fun ε : ℝ ↦ (1 + ε)⁻¹ * p.1) (𝓝 0) (𝓝 ((1 + (0 : ℝ))⁻¹ * p.1)) :=
        (((continuous_const.add continuous_id).tendsto 0).inv₀ (by norm_num)).mul_const p.1
      simpa using h1.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [mem_nhdsGT_Ioc_zero_one] with ε hε
    have hdiv : 0 < 1 / ε := div_pos one_pos hε.1
    have hmem_div := (T ε).mem_resolventSet_generator (hT_gb ε hε) hdiv
    rw [resolvent_smul_linearPMap _ hε.1.ne' hmem_div, smul_apply, hT_res hε.1 hdiv p]
    have hε0 : ε ≠ 0 := hε.1.ne'
    ext <;> simp [smul_eq_mul]
    · field_simp
    · field_simp; ring
  have hres₁ : ∀ p : ℝ × ℝ, Tendsto (fun ε : ℝ ↦ LinearPMap.resolvent (T ε).generator 1 p)
      (𝓝[>] 0) (𝓝 ((LinearPMap.resolvent (StronglyContinuousSemigroup.ofBounded B).generator 1
        (P.codRestrict E₀ (fun y ↦ ⟨y, rfl⟩) p) : E₀) : ℝ × ℝ)) := fun p ↦ by
    rw [hSlim_res]
    have hrhs : ((R_B (P.codRestrict E₀ (fun y ↦ ⟨y, rfl⟩) p) : E₀) : ℝ × ℝ) =
        ((2 : ℝ)⁻¹ * p.1, 0) := Prod.ext rfl (mul_zero _)
    rw [hrhs]
    have h2 : Tendsto (fun ε : ℝ ↦ ε * (ε + 1)⁻¹ * p.2) (𝓝[>] 0) (𝓝 0) := by
      have h2' : Tendsto (fun ε : ℝ ↦ ε * (ε + 1)⁻¹ * p.2) (𝓝 0)
          (𝓝 (0 * ((0 : ℝ) + 1)⁻¹ * p.2)) :=
        ((tendsto_id.mul (((continuous_id.add continuous_const).tendsto (0 : ℝ)).inv₀
          (by norm_num))).mul_const p.2)
      simpa using h2'.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun ε : ℝ ↦ ((2 : ℝ)⁻¹ * p.1, (1 + ε⁻¹)⁻¹ * p.2)) (𝓝[>] 0)
        (𝓝 ((2 : ℝ)⁻¹ * p.1, 0)) := by
      refine Tendsto.prodMk_nhds tendsto_const_nhds (h2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hε0 : ε ≠ 0 := hε.ne'
      have hε1 : ε + 1 ≠ 0 := by linarith
      field_simp
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hT_res hε one_pos p]
    norm_num
  have hk := kurtz_singular_convergence hT_gb hS₀_limit one_pos hres₀ one_pos h1_mem hres₁
  have hIoi_11 : ∀ {K : Set ℝ}, K ⊆ Set.Ioi (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t (1, 1))
        (fun t : ℝ ↦ (Real.exp (-t), (0 : ℝ))) (𝓝[>] 0) K := fun {K} hK_pos hK ↦ by
    refine (hk.2.2.2.1 (1, 1) hK_pos hK).congr_right fun t ht ↦ ?_
    let u : E₀ := P.codRestrict E₀ (fun y ↦ ⟨y, rfl⟩) (1, 1)
    change ((StronglyContinuousSemigroup.ofBounded B).realOperator t u : ℝ × ℝ) =
      (Real.exp (-t), (0 : ℝ))
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg B (hK_pos ht).le,
      show B = (-1 : ℝ) • ContinuousLinearMap.id ℝ E₀ from rfl,
      smul_smul, mul_comm t (-1), neg_one_mul,
      ContinuousLinearMap.exp_apply_of_apply_eq_smul _ rfl, ← Real.exp_eq_exp_ℝ]
    exact Prod.ext (mul_one _) (mul_zero _)
  have hnot_01 : ¬ TendstoUniformlyOn (fun (ε : ℝ) (t : ℝ) ↦ (T ε).realOperator t (0, 1))
      (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) (𝓝[>] 0) (Set.Icc 0 1) := by
    intro hunif
    have hmem := (Metric.tendstoUniformlyOn_iff.mp hunif) (1 / 2) (by norm_num)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    let ε₀ : ℝ := min (δ / 2) (1 / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδ) (by norm_num)
    have hε₀_ball : ε₀ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ), hε₀_pos⟩
    have h0 := hsub hε₀_ball 0 ⟨le_rfl, zero_le_one⟩
    rw [(T ε₀).realOperator_zero_apply, dist_eq_norm] at h0
    have hnorm : (1 : ℝ) ≤ ‖((0 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ))‖ := by simp
    linarith
  have hE₀_bot : ⊥ < E₀ := by
    rw [bot_lt_iff_ne_bot, Submodule.ne_bot_iff]
    exact ⟨(1, 0), (hE₀_iff (1, 0)).mpr rfl, by simp⟩
  have hE₀_top : E₀ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : ((0 : ℝ), (1 : ℝ)) ∈ E₀ := htop ▸ trivial
    rw [hE₀_iff] at hmem
    norm_num at hmem
  exact ⟨T, S₀, P, hE₀_bot, hE₀_top, hT_gb, hS₀_limit, hIoi_11, hnot_01⟩

end KurtzTheorem

end Papers.arxiv_2204_09354

end

end
