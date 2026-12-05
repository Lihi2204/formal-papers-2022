module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ernö Csetnek, Mikhail A.
   Karapetyants, "A fast continuous time approach for non-smooth convex optimization with time
   scaling and Tikhonov regularization", arXiv:2207.12023, https://arxiv.org/abs/2207.12023.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12023.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Papers.arxiv_2207_12023.MoreauTikhonov
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# First-Order Reformulations and Global Well-Posedness for `arxiv-2207.12023`

Global existence and uniqueness of strong solutions to the damped inertial dynamical system with
Hessian-driven damping, time scaling, and Tikhonov regularization from Section 2 of
Csetnek–Karapetyants (`arXiv:2207.12023`). We establish:

1. An unrestricted Hilbert-space absolute-continuity and almost-everywhere differentiability
   theorem (`hilbert_ae_hasDerivAt_of_norm_sub_le_integral`) for curves whose increments are
   dominated by an $L^1$ modulus, valid in arbitrary (possibly non-separable) real Hilbert spaces.
2. Exact equivalences between strong global solutions of `\eqref{Syst}` and the Section 2
   first-order systems in `(x, z)` and `(x, y)` for both `β > 0` and `β = 0`.
3. Global existence and uniqueness on `[t₀, ∞)` via $L^1$-Carathéodory-Lipschitz contraction and
   interval gluing (`existsUnique_strongGlobalSolution`).

## Main declarations

* `Papers.arxiv_2207_12023.hilbert_ae_hasDerivAt_of_norm_sub_le_integral`: Hilbert-space AC
  differentiability and fundamental theorem of calculus under an $L^1$ increment bound.
* `Papers.arxiv_2207_12023.moreauGrad_comp_absolutelyContinuous_and_ae_hasDerivAt`: local
  absolute continuity and locally integrable a.e. derivative of `t ↦ ∇ Φ_{λ(t)}(x(t))`.
* `Papers.arxiv_2207_12023.IsFirstOrderSolutionZ`,
  `Papers.arxiv_2207_12023.firstOrderVecFieldPos`, `Papers.arxiv_2207_12023.firstOrderInitPos`,
  `Papers.arxiv_2207_12023.IsFirstOrderSolutionY`,
  `Papers.arxiv_2207_12023.firstOrderVecFieldZero`,
  `Papers.arxiv_2207_12023.IsFirstOrderSolutionZero`: Section 2 first-order systems.
* `Papers.arxiv_2207_12023.isStrongGlobalSolution_iff_firstOrderZ`,
  `Papers.arxiv_2207_12023.isStrongGlobalSolution_iff_firstOrderY`,
  `Papers.arxiv_2207_12023.isStrongGlobalSolution_iff_firstOrderZero`: equivalences between the
  second-order dynamics and the first-order reformulations.
* `Papers.arxiv_2207_12023.existsUnique_strongGlobalSolution`: global existence and uniqueness
  of strong solutions on `[t₀, ∞)`.

## Source correspondence

* `arXiv:2207.12023`, Section 2 (lines 251–293):
  * `(x, z)` first-order equivalence (`β > 0`): `IsFirstOrderSolutionZ`,
    `isStrongGlobalSolution_iff_firstOrderZ`.
  * `(x, y)` first-order equivalence (`β > 0` and `β = 0`): `firstOrderVecFieldPos`,
    `firstOrderInitPos`, `IsFirstOrderSolutionY`, `isStrongGlobalSolution_iff_firstOrderY`,
    `firstOrderVecFieldZero`, `IsFirstOrderSolutionZero`,
    `isStrongGlobalSolution_iff_firstOrderZero`.
  * Existence and uniqueness theorem: `existsUnique_strongGlobalSolution`.

## Formalization Notes

* Section 1 states `β > 0` while Section 2 explicitly derives the `β = 0` first-order system and
  applies the existence and uniqueness theorem to both `β > 0` and `β = 0`;
  `existsUnique_strongGlobalSolution` covers all `0 ≤ β`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2207_12023

section HilbertAC

private lemma absolutelyContinuousOnInterval_of_norm_sub_le_integral
    {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b) {γ : ℝ → E} {m : ℝ → ℝ}
    (hm_int : IntegrableOn m (Icc a b)) (hm_nn : ∀ t ∈ Icc a b, 0 ≤ m t)
    (hγ_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖γ t - γ s‖ ≤ ∫ u in s..t, m u) :
    AbsolutelyContinuousOnInterval γ a b := by
  have hm_ii : IntervalIntegrable m volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hm_int
  let M : ℝ → ℝ := fun t ↦ ∫ u in a..t, m u
  have hM_ac : AbsolutelyContinuousOnInterval M a b :=
    hm_ii.absolutelyContinuousOnInterval_intervalIntegral (uIcc_of_le hab ▸ left_mem_Icc.mpr hab)
  have hdist : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) ≤ dist (M s) (M t) := by
    have hle_case : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        dist (γ s) (γ t) ≤ dist (M s) (M t) := by
      intro s hs t ht hst
      have has : IntervalIntegrable m volume a s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (hm_int.mono_set (Icc_subset_Icc_right hs.2))
      have hst_i : IntervalIntegrable m volume s t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
          (hm_int.mono_set (Icc_subset_Icc hs.1 ht.2))
      have hsub : M t - M s = ∫ u in s..t, m u := by
        dsimp only [M]
        linarith [intervalIntegral.integral_add_adjacent_intervals has hst_i]
      have hnn_int : 0 ≤ ∫ u in s..t, m u :=
        intervalIntegral.integral_nonneg hst fun u hu ↦ hm_nn u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      rw [dist_eq_norm, norm_sub_rev, Real.dist_eq, abs_sub_comm, hsub, abs_of_nonneg hnn_int]
      exact hγ_lip s hs t ht hst
    intro s hs t ht
    rcases le_total s t with hst | hts
    · exact hle_case s hs t ht hst
    · rw [dist_comm (γ s), dist_comm (M s)]
      exact hle_case t ht s hs hts
  rw [absolutelyContinuousOnInterval_iff] at hM_ac ⊢
  intro ε hε
  obtain ⟨δ, hδ, hM⟩ := hM_ac ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ (Finset.sum_le_sum fun i hi ↦ ?_).trans_lt (hM E hE hlen)⟩
  by_cases heq : (E.2 i).1 = (E.2 i).2
  · simp [heq]
  · have hsub : uIoc (E.2 i).1 (E.2 i).2 ⊆ uIoc a b :=
      AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin hE (Finset.mem_range.mp hi)
    have hcl : uIcc (E.2 i).1 (E.2 i).2 ⊆ Icc a b := by
      rw [← closure_uIoc heq, ← uIcc_of_le hab]
      exact (closure_mono hsub).trans (isClosed_Icc.closure_subset_iff.mpr uIoc_subset_uIcc)
    exact hdist _ (hcl left_mem_uIcc) _ (hcl right_mem_uIcc)

private lemma countable_of_orthonormal_separable
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [TopologicalSpace.SeparableSpace U]
    {ι : Type*} {v : ι → U} (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  have hlt1 : dist (v i) (v j) < 1 := by
    calc dist (v i) (v j) ≤ dist (v i) z + dist z (v j) := dist_triangle _ _ _
      _ = dist z (v i) + dist z (v j) := by rw [dist_comm (v i) z]
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp hzi) (Metric.mem_ball.mp hzj)
      _ = 1 := by norm_num
  rw [dist_eq_norm] at hlt1
  have h0 : 0 ≤ ‖v i - v j‖ := norm_nonneg _
  nlinarith

private lemma mem_topologicalClosure_intervalIntegral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Submodule ℝ H) {g : ℝ → H} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (hmem : ∀ s, g s ∈ K.topologicalClosure) :
    (∫ s in a..b, g s) ∈ K.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro v hv
  have hv' : ∀ u ∈ K.topologicalClosure, ⟪v, u⟫ = 0 := by
    have hcl : IsClosed {u : H | ⟪v, u⟫ = 0} :=
      isClosed_eq (innerSL ℝ v).continuous continuous_const
    exact closure_minimal (fun w hw ↦ by change ⟪v, w⟫ = 0; rw [real_inner_comm]; exact hv w hw) hcl
  have hcomm := (innerSL ℝ v).intervalIntegral_comp_comm hg
  change (innerSL ℝ v) (∫ s in a..b, g s) = 0
  rw [← hcomm]
  have hzero : ∀ s, (innerSL ℝ v) (g s) = 0 := fun s ↦ hv' (g s) (hmem s)
  simp [hzero]

private lemma tendsto_sum_finset_real {α ι : Type*} {l : Filter α} (F : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ F, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ F, f i a) l (𝓝 (∑ i ∈ F, c i)) := by
  classical
  induction F using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert j s hjs ih =>
    simp only [Finset.sum_insert hjs]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma bessel_deriv_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} {v : ι → H} (hv : Orthonormal ℝ v)
    {a b t : ℝ} (ht : t ∈ Ioo a b) {γ : ℝ → H} {M : ℝ → ℝ} {m : ℝ → ℝ}
    (hγ_lip : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≤ r → ‖γ r - γ s‖ ≤ M r - M s)
    (hM : HasDerivAt M (m t) t)
    (hc : ∀ i, HasDerivAt (fun s ↦ ⟪v i, γ s⟫) (deriv (fun s ↦ ⟪v i, γ s⟫) t) t)
    (F : Finset ι) :
    ∑ i ∈ F, ‖deriv (fun s ↦ ⟪v i, γ s⟫) t‖ ^ (2 : ℝ) ≤ m t ^ 2 := by
  have hlim_lhs : Tendsto
      (fun h : ℝ ↦ ∑ i ∈ F, ((⟪v i, γ (t + h)⟫ - ⟪v i, γ t⟫) / h) ^ 2)
      (𝓝[>] 0) (𝓝 (∑ i ∈ F, (deriv (fun s ↦ ⟪v i, γ s⟫) t) ^ 2)) := by
    refine tendsto_sum_finset_real F fun i _ ↦ ?_
    have hd := (hc i).tendsto_slope_zero_right
    simpa only [smul_eq_mul, inv_mul_eq_div] using hd.pow 2
  have hlim_rhs : Tendsto (fun h : ℝ ↦ ((M (t + h) - M t) / h) ^ 2)
      (𝓝[>] 0) (𝓝 (m t ^ 2)) := by
    have hd := hM.tendsto_slope_zero_right
    simpa only [smul_eq_mul, inv_mul_eq_div] using hd.pow 2
  have hle_ev : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∑ i ∈ F, ((⟪v i, γ (t + h)⟫ - ⟪v i, γ t⟫) / h) ^ 2) ≤
        ((M (t + h) - M t) / h) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
    have hh_pos : 0 < h := hh.1
    have hth_mem : t + h ∈ Icc a b := ⟨by linarith [ht.1], by linarith [hh.2]⟩
    have ht_mem : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hbessel := hv.sum_inner_products_le (x := h⁻¹ • (γ (t + h) - γ t)) (s := F)
    have hterm : ∀ i ∈ F,
        ((⟪v i, γ (t + h)⟫ - ⟪v i, γ t⟫) / h) ^ 2 =
          ‖⟪v i, h⁻¹ • (γ (t + h) - γ t)⟫‖ ^ 2 := by
      intro i _
      rw [real_inner_smul_right, inner_sub_right, Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
    rw [Finset.sum_congr rfl hterm]
    refine hbessel.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh_pos]
    have hinc := hγ_lip t ht_mem (t + h) hth_mem (by linarith)
    have hdiv : h⁻¹ * ‖γ (t + h) - γ t‖ ≤ (M (t + h) - M t) / h := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hinc (inv_nonneg.mpr hh_pos.le)
    exact pow_le_pow_left₀ (by positivity) hdiv 2
  have hsq_le := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_ev
  refine le_trans ?_ hsq_le
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- **Hilbert-space AC differentiability under an $L^1$ increment bound.**
In an arbitrary (possibly non-separable) real Hilbert space `H`, if `a ≤ b`, `m ∈ L¹([a, b])` is
nonnegative on `[a, b]`, and `‖γ t - γ s‖ ≤ ∫ u in s..t, m u` whenever `a ≤ s ≤ t ≤ b`, then `γ`
is absolutely continuous on `[a, b]` and admits a Bochner-integrable derivative `g` a.e. on
`[a, b]` satisfying `‖g t‖ ≤ m t` a.e. and `γ t = γ a + ∫ s in a..t, g s` for every `t ∈ [a, b]`. -/
theorem hilbert_ae_hasDerivAt_of_norm_sub_le_integral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → H} {m : ℝ → ℝ}
    (hm_int : IntegrableOn m (Icc a b)) (hm_nn : ∀ t ∈ Icc a b, 0 ≤ m t)
    (hγ_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖γ t - γ s‖ ≤ ∫ u in s..t, m u) :
    AbsolutelyContinuousOnInterval γ a b ∧
      ∃ g : ℝ → H, IntegrableOn g (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (g t) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ m t) ∧
        (∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, g s) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨.rfl, 0, integrableOn_zero, by simp, by simp, fun t ht ↦ ?_⟩
    rcases mem_Icc.mp ht with ⟨h1, h2⟩
    obtain rfl : t = a := le_antisymm h2 h1
    simp
  have hγ_ac : AbsolutelyContinuousOnInterval γ a b :=
    absolutelyContinuousOnInterval_of_norm_sub_le_integral hab hm_int hm_nn hγ_lip
  have hγ_cont : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ_ac.continuousOn
  let S₀ : Submodule ℝ H := Submodule.span ℝ (γ '' Icc a b)
  let U : Submodule ℝ H := S₀.topologicalClosure
  have hU_closed : IsClosed (U : Set H) := S₀.isClosed_topologicalClosure
  let _ : CompleteSpace U := hU_closed.completeSpace_coe
  have hsep_img : TopologicalSpace.IsSeparable (γ '' Icc a b) := by
    obtain ⟨d, hd_cnt, hd_dense⟩ := TopologicalSpace.exists_countable_dense (Icc a b)
    refine ⟨(fun q : Icc a b ↦ γ q.1) '' d, hd_cnt.image _, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hcont_sub : Continuous (fun q : Icc a b ↦ γ q.1) :=
      hγ_cont.comp_continuous continuous_subtype_val Subtype.prop
    exact image_closure_subset_closure_image hcont_sub ⟨⟨t, ht⟩, hd_dense ⟨t, ht⟩, rfl⟩
  have hsep_U : TopologicalSpace.IsSeparable (U : Set H) := by
    obtain ⟨d, hd_cnt, hd_sub⟩ := hsep_img.span (R := ℝ)
    exact ⟨d, hd_cnt, closure_minimal hd_sub isClosed_closure⟩
  let _ : TopologicalSpace.SeparableSpace U := hsep_U.separableSpace
  have hγ_mem : ∀ t ∈ Icc a b, γ t ∈ U := fun t ht ↦
    S₀.le_topologicalClosure (Submodule.subset_span ⟨t, ht, rfl⟩)
  obtain ⟨w, e, _⟩ := exists_hilbertBasis ℝ U
  have hv_ortho : Orthonormal ℝ (fun i : w ↦ (e i : H)) :=
    U.subtypeₗᵢ.orthonormal_comp_iff.mpr e.orthonormal
  let _ : Countable w := countable_of_orthonormal_separable e.orthonormal
  let c : w → ℝ → ℝ := fun i t ↦ ⟪(e i : H), γ t⟫
  have hc_ac : ∀ i : w, AbsolutelyContinuousOnInterval (c i) a b := fun i ↦
    (innerSL ℝ (e i : H)).lipschitzWith.comp_absolutelyContinuousOnInterval hγ_ac
  have hc_ae : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i : w, HasDerivAt (c i) (deriv (c i) t) t := by
    rw [MeasureTheory.ae_all_iff]
    intro i
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(hc_ac i).ae_differentiableAt] with t ht hmem
    exact (ht (uIcc_of_le hab ▸ hmem)).hasDerivAt
  have hm_ii : IntervalIntegrable m volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hm_int
  let M : ℝ → ℝ := fun t ↦ ∫ u in a..t, m u
  have hM_sub : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≤ r → ‖γ r - γ s‖ ≤ M r - M s := by
    intro s hs r hr hsr
    have has : IntervalIntegrable m volume a s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hm_int.mono_set (Icc_subset_Icc_right hs.2))
    have hsr_i : IntervalIntegrable m volume s r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hsr).mpr
        (hm_int.mono_set (Icc_subset_Icc hs.1 hr.2))
    have hsub : M r - M s = ∫ u in s..r, m u := by
      dsimp only [M]
      linarith [intervalIntegral.integral_add_adjacent_intervals has hsr_i]
    rw [hsub]
    exact hγ_lip s hs r hr hsr
  have hM_ae : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt M (m t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hm_ii.ae_hasDerivAt_integral] with t ht hmem
    exact ht (uIcc_of_le hab ▸ hmem) a (uIcc_of_le hab ▸ left_mem_Icc.mpr hab)
  have hIoo_ae : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have ha : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    have hb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [ha, hb] with t hta htb ht
    exact ⟨ht.1.lt_of_ne' hta, ht.2.lt_of_ne htb⟩
  classical
  let g : ℝ → H := fun t ↦
    if h : Memℓp (fun i : w ↦ deriv (c i) t) 2 then
      (e.repr.symm ⟨fun i ↦ deriv (c i) t, h⟩ : U)
    else 0
  have hg_mem_U : ∀ t, g t ∈ U := by
    intro t; dsimp only [g]; split_ifs with h
    · exact (e.repr.symm ⟨fun i ↦ deriv (c i) t, h⟩).2
    · exact U.zero_mem
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hg_good : ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖g t‖ ≤ m t ∧ (∀ i : w, ⟪(e i : H), g t⟫ = deriv (c i) t) ∧
        HasSum (fun i : w ↦ deriv (c i) t • (e i : H)) (g t) := by
    filter_upwards [hIoo_ae, hM_ae, hc_ae] with t ht hMt hct
    have ht_mem : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hmt_nn : 0 ≤ m t := hm_nn t ht_mem
    have hfin : ∀ F : Finset w, ∑ i ∈ F, ‖deriv (c i) t‖ ^ (2 : ℝ≥0∞).toReal ≤ m t ^ 2 := by
      intro F
      simpa only [ENNReal.toReal_ofNat] using
        bessel_deriv_sq_le hv_ortho ht hM_sub hMt hct F
    have hmem_lp : Memℓp (fun i : w ↦ deriv (c i) t) 2 :=
      (memℓp_gen_iff'' hp2).mpr ⟨m t ^ 2, sq_nonneg _, hfin⟩
    let φ : lp (fun _ : w ↦ ℝ) 2 := ⟨fun i ↦ deriv (c i) t, hmem_lp⟩
    have hgt : g t = (e.repr.symm φ : U) := by
      dsimp only [g]
      rw [dite_eq_left_of_eq_true (eq_true hmem_lp)]
    refine ⟨?_, ?_, ?_⟩
    · rw [hgt, Submodule.norm_coe, LinearIsometryEquiv.norm_map, lp.norm_eq_tsum_rpow hp2]
      have hsum_le : (∑' i : w, ‖φ i‖ ^ (2 : ℝ≥0∞).toReal) ≤ m t ^ 2 :=
        Real.tsum_le_of_sum_le (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _) hfin
      have hrpow := Real.rpow_le_rpow
        (tsum_nonneg fun i : w ↦ Real.rpow_nonneg (norm_nonneg (φ i)) _)
        hsum_le (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ≥0∞).toReal)
      have hm_eq : (m t ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) = m t := by
        rw [ENNReal.toReal_ofNat, ← Real.rpow_two (m t), ← Real.rpow_mul hmt_nn]
        norm_num
      rwa [hm_eq] at hrpow
    · intro i
      rw [hgt]
      rw [← Submodule.coe_inner, ← e.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    · rw [hgt]
      have hsum_U := (U.subtypeL : U →L[ℝ] H).hasSum (e.hasSum_repr_symm φ)
      simpa only [Submodule.subtypeL_apply, Submodule.coe_smul_of_tower] using hsum_U
  have _ : (atTop : Filter (Finset w)).IsCountablyGenerated :=
    Filter.atTop_basis.isCountablyGenerated
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset w)))
      (f := fun (F : Finset w) t ↦ ∑ i ∈ F, deriv (c i) t • (e i : H)) ?_ ?_
    · intro F
      exact Finset.aestronglyMeasurable_fun_sum F fun i _ ↦
        (aestronglyMeasurable_deriv (c i) _).smul_const (e i : H)
    · filter_upwards [hg_good] with t ⟨_, _, hsum⟩
      exact hsum
  have hg_int : IntegrableOn g (Icc a b) := by
    refine hm_int.mono' hg_meas ?_
    filter_upwards [hg_good] with t ⟨hnorm, _, _⟩
    exact hnorm
  have hg_ftc : ∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, g s := by
    intro t ht
    have hg_ii_t : IntervalIntegrable g volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg_int.mono_set (Icc_subset_Icc_right ht.2))
    have hint_mem : (∫ s in a..t, g s) ∈ U :=
      mem_topologicalClosure_intervalIntegral S₀ hg_ii_t hg_mem_U
    have hrhs_mem : γ a + ∫ s in a..t, g s ∈ U :=
      U.add_mem (hγ_mem a (left_mem_Icc.mpr hab)) hint_mem
    have hlhs_mem : γ t ∈ U := hγ_mem t ht
    let u₁ : U := ⟨γ t, hlhs_mem⟩
    let u₂ : U := ⟨γ a + ∫ s in a..t, g s, hrhs_mem⟩
    suffices hu : u₁ = u₂ from congrArg Subtype.val hu
    refine e.repr.injective ?_
    ext i
    rw [e.repr_apply_apply, e.repr_apply_apply, Submodule.coe_inner, Submodule.coe_inner]
    change c i t = ⟪(e i : H), γ a + ∫ s in a..t, g s⟫
    rw [inner_add_right]
    have hcomm := (innerSL ℝ (e i : H)).intervalIntegral_comp_comm hg_ii_t
    change c i t = c i a + (innerSL ℝ (e i : H)) (∫ s in a..t, g s)
    rw [← hcomm]
    have hcongr : ∀ᵐ s, s ∈ uIoc a t → (innerSL ℝ (e i : H)) (g s) = deriv (c i) s := by
      have hg_sub := ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_right ht.2) hg_good
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_sub] with s hs hst
      rw [uIoc_of_le ht.1] at hst
      rw [innerSL_apply_apply]
      exact (hs ⟨hst.1.le, hst.2⟩).2.1 i
    rw [intervalIntegral.integral_congr_ae hcongr]
    have hc_ac_t : AbsolutelyContinuousOnInterval (c i) a t :=
      (hc_ac i).mono (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
    rw [hc_ac_t.integral_deriv_eq_sub]
    ring
  have hac_deriv :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hg_int).mpr hg_ftc
  refine ⟨hγ_ac, g, hg_int, hac_deriv.2, ?_, hg_ftc⟩
  filter_upwards [hg_good] with t ⟨hnorm, _, _⟩
  exact hnorm

private lemma iUnion_Icc_nat_eq_Ici (t₀ : ℝ) :
    (⋃ n : ℕ, Icc t₀ (t₀ + (n : ℝ) + 1)) = Ici t₀ := by
  ext t
  simp only [mem_iUnion, mem_Icc, mem_Ici]
  refine ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ⟨⌈t - t₀⌉₊, ht, ?_⟩⟩
  have hceil : t - t₀ ≤ (⌈t - t₀⌉₊ : ℝ) := Nat.le_ceil (t - t₀)
  linarith

private lemma ae_restrict_Ici_iff_forall_nat {P : ℝ → Prop} (t₀ : ℝ) :
    (∀ᵐ t ∂volume.restrict (Ici t₀), P t) ↔
      ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc t₀ (t₀ + (n : ℝ) + 1)), P t := by
  rw [← iUnion_Icc_nat_eq_Ici t₀, ae_restrict_iUnion_iff]

private lemma locallyIntegrableOn_Ici_iff {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ : ℝ} :
    LocallyIntegrableOn f (Ici t₀) ↔ ∀ T ≥ t₀, IntegrableOn f (Icc t₀ T) := by
  refine ⟨fun hf T _ ↦ hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc,
    fun h t ht ↦ ?_⟩
  refine ⟨Ici t₀ ∩ Iio (t + 1), inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one t)), ?_⟩
  exact (h (t + 1) (by linarith [mem_Ici.mp ht])).mono_set
    (fun s hs ↦ ⟨hs.1, hs.2.le⟩)

/-- **Local absolute continuity and a.e. differentiability of `t ↦ ∇ Φ_{λ(t)}(x(t))`.**
Along any curve `x : ℝ → H` with continuous right/two-sided derivative `dx` on `[t₀, ∞)` and a
monotone differentiable Moreau parameter `lam ≥ lam₀ > 0` on `[t₀, ∞)`, the composite Moreau
gradient `t ↦ moreauGrad Φ (lam t) (x t)` is locally absolutely continuous on `[t₀, ∞)` and
admits a locally Bochner-integrable a.e. derivative `dg` on `[t₀, ∞)`. -/
theorem moreauGrad_comp_absolutelyContinuous_and_ae_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ : ℝ} {lam : ℝ → ℝ} (hlam_lb : ∃ lam₀ > 0, ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    {x dx : ℝ → H} (hdx_cont : ContinuousOn dx (Ici t₀))
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t) :
    (∀ c d, t₀ ≤ c → c ≤ d →
      AbsolutelyContinuousOnInterval (fun t ↦ moreauGrad Φ (lam t) (x t)) c d) ∧
      ∃ dg : ℝ → H, LocallyIntegrableOn dg (Ici t₀) ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt (fun s ↦ moreauGrad Φ (lam s) (x s)) (dg t) t := by
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := hlam_lb
  let γ : ℝ → H := fun t ↦ moreauGrad Φ (lam t) (x t)
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  have hlam_cont : ContinuousOn lam (Ici t₀) :=
    monotoneOn_continuousOn_of_differentiableWithinAt hlam_diff
  have hγ_cont : ContinuousOn γ (Ici t₀) :=
    (continuousOn_moreauGrad_uncurry hΦ hconv hlsc).comp (hlam_cont.prodMk hx_cont)
      (fun t ht ↦ ⟨hlam₀_pos.trans_le (hlam₀ t ht), mem_univ _⟩)
  have hloc : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval γ t₀ T ∧
      IntegrableOn (deriv γ) (Icc t₀ T) ∧
      ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt γ (deriv γ t) t := by
    intro T hT
    obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hγ_cont.mono (Icc_subset_Ici_self : Icc t₀ T ⊆ Ici t₀))
    set B : ℝ := max M_g 0
    have hB_nn : 0 ≤ B := le_max_right M_g 0
    let m : ℝ → ℝ := fun u ↦
      lam₀⁻¹ * ‖dx u‖ + lam₀⁻¹ * B * derivWithin lam (Ici t₀) u
    have hm_nn : ∀ u ∈ Icc t₀ T, 0 ≤ m u := fun u _ ↦
      add_nonneg (mul_nonneg (inv_nonneg.mpr hlam₀_pos.le) (norm_nonneg _))
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam₀_pos.le) hB_nn)
          (monotoneOn_derivWithin_nonneg hlam_mono u))
    have hlam_int_Icc : IntegrableOn (fun u ↦ derivWithin lam (Ici t₀) u) (Icc t₀ T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
        (monotoneOn_intervalIntegrable_derivWithin hlam_mono hlam_diff le_rfl hT)
    have hm_int : IntegrableOn m (Icc t₀ T) :=
      ((continuousOn_const.mul (hdx_cont.mono Icc_subset_Ici_self).norm).integrableOn_Icc).add
        (hlam_int_Icc.const_mul (lam₀⁻¹ * B))
    have hγ_lip : ∀ s ∈ Icc t₀ T, ∀ t ∈ Icc t₀ T, s ≤ t →
        ‖γ t - γ s‖ ≤ ∫ u in s..t, m u := by
      intro s hs t ht hst
      have hs_pos : 0 < lam s := hlam₀_pos.trans_le (hlam₀ s hs.1)
      have ht_pos : 0 < lam t := hlam₀_pos.trans_le (hlam₀ t ht.1)
      have hinv_le : (lam t)⁻¹ ≤ lam₀⁻¹ := inv_anti₀ hlam₀_pos (hlam₀ t ht.1)
      have hst_sub : Icc s t ⊆ Ici t₀ := fun u hu ↦ hs.1.trans hu.1
      have hx_sub_eq : x t - x s = ∫ u in s..t, dx u := by
        have hx_c : ContinuousOn x (Icc s t) := hx_cont.mono hst_sub
        have hx_d : ∀ u ∈ Ioo s t, HasDerivAt x (dx u) u := fun u hu ↦
          (hx_deriv u (hs.1.trans hu.1.le)).hasDerivAt (Ici_mem_nhds (hs.1.trans_lt hu.1))
        have hdx_ii : IntervalIntegrable dx volume s t :=
          (hdx_cont.mono hst_sub).intervalIntegrable_of_Icc hst
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hx_c hx_d hdx_ii).symm
      have hx_norm_le : ‖x t - x s‖ ≤ ∫ u in s..t, ‖dx u‖ := by
        rw [hx_sub_eq]
        exact intervalIntegral.norm_integral_le_integral_norm hst
      have hlam_sub : |lam t - lam s| = ∫ u in s..t, derivWithin lam (Ici t₀) u := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hlam_mono hs.1 ht.1 hst)),
          monotoneOn_integral_derivWithin_eq_sub hlam_mono hlam_diff hs.1 hst]
      have hγs_le : ‖γ s‖ ≤ B := (hM_g s hs).trans (le_max_left M_g 0)
      have hmg := norm_moreauGrad_sub_le hΦ hconv hlsc hs_pos ht_pos (x s) (x t)
      have hstep : ‖γ t - γ s‖ ≤
          lam₀⁻¹ * (∫ u in s..t, ‖dx u‖) +
            (lam₀⁻¹ * B) * ∫ u in s..t, derivWithin lam (Ici t₀) u := by
        calc ‖γ t - γ s‖ = ‖moreauGrad Φ (lam s) (x s) - moreauGrad Φ (lam t) (x t)‖ :=
            norm_sub_rev _ _
          _ ≤ (lam t)⁻¹ * ‖x s - x t‖ + (lam t)⁻¹ * |lam t - lam s| * ‖γ s‖ := hmg
          _ = (lam t)⁻¹ * ‖x t - x s‖ + (lam t)⁻¹ * ‖γ s‖ * |lam t - lam s| := by
              rw [norm_sub_rev (x s) (x t)]; ring
          _ ≤ lam₀⁻¹ * (∫ u in s..t, ‖dx u‖) +
                (lam₀⁻¹ * B) * ∫ u in s..t, derivWithin lam (Ici t₀) u := by
              rw [hlam_sub]
              refine add_le_add (mul_le_mul hinv_le hx_norm_le (norm_nonneg _)
                (inv_nonneg.mpr hlam₀_pos.le)) ?_
              refine mul_le_mul (mul_le_mul hinv_le hγs_le (norm_nonneg _)
                (inv_nonneg.mpr hlam₀_pos.le)) le_rfl ?_
                (mul_nonneg (inv_nonneg.mpr hlam₀_pos.le) hB_nn)
              rw [← hlam_sub]
              exact abs_nonneg _
      have hi1 : IntervalIntegrable (fun u ↦ lam₀⁻¹ * ‖dx u‖) volume s t :=
        (continuousOn_const.mul (hdx_cont.mono hst_sub).norm).intervalIntegrable_of_Icc hst
      have hi2 : IntervalIntegrable
          (fun u ↦ lam₀⁻¹ * B * derivWithin lam (Ici t₀) u) volume s t :=
        (monotoneOn_intervalIntegrable_derivWithin hlam_mono hlam_diff hs.1 hst).const_mul _
      have hint_eq : lam₀⁻¹ * (∫ u in s..t, ‖dx u‖) +
          (lam₀⁻¹ * B) * (∫ u in s..t, derivWithin lam (Ici t₀) u) = ∫ u in s..t, m u := by
        dsimp only [m]
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      rwa [hint_eq] at hstep
    obtain ⟨hγ_ac, g_T, hg_T_int, hg_T_deriv, _, _⟩ :=
      hilbert_ae_hasDerivAt_of_norm_sub_le_integral hT hm_int hm_nn hγ_lip
    have hderiv_ae : ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt γ (deriv γ t) t := by
      filter_upwards [hg_T_deriv] with t ht
      rwa [ht.deriv]
    have hcongr_ae : g_T =ᵐ[volume.restrict (Icc t₀ T)] deriv γ := by
      filter_upwards [hg_T_deriv] with t ht
      exact ht.deriv.symm
    exact ⟨hγ_ac, hg_T_int.congr_fun_ae hcongr_ae, hderiv_ae⟩
  refine ⟨fun c d hc hcd ↦ ?_, deriv γ, ?_, ?_⟩
  · exact (hloc d (hc.trans hcd)).1.mono
      (by rw [uIcc_of_le hcd, uIcc_of_le (hc.trans hcd)]; exact Icc_subset_Icc_left hc)
  · exact locallyIntegrableOn_Ici_iff.mpr fun T hT ↦ (hloc T hT).2.1
  · exact (ae_restrict_Ici_iff_forall_nat t₀).mpr fun n ↦
      (hloc (t₀ + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2.2

end HilbertAC

section FirstOrderSystems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Solution predicate for the intermediate `(x, z)` first-order system (`β > 0`) on `[t₀, ∞)`. -/
@[expose] def IsFirstOrderSolutionZ (Φ : H → EReal) (t₀ α β : ℝ) (lam b eps : ℝ → ℝ)
    (x₀ dx₀ : H) (x z : ℝ → H) : Prop :=
  x t₀ = x₀ ∧ z t₀ = -(dx₀ + β • moreauGrad Φ (lam t₀) x₀) ∧
    (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval x c d) ∧
    (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval z c d) ∧
    (∀ᵐ t ∂volume.restrict (Ici t₀),
      HasDerivAt x (-(β • moreauGrad Φ (lam t) (x t) + z t)) t) ∧
    (∀ᵐ t ∂volume.restrict (Ici t₀),
      HasDerivAt z
        ((α / t) • (-(β • moreauGrad Φ (lam t) (x t) + z t)) +
          b t • moreauGrad Φ (lam t) (x t) + eps t • x t) t)

theorem isFirstOrderSolutionZ_def (Φ : H → EReal) (t₀ α β : ℝ) (lam b eps : ℝ → ℝ)
    (x₀ dx₀ : H) (x z : ℝ → H) :
    IsFirstOrderSolutionZ Φ t₀ α β lam b eps x₀ dx₀ x z =
      (x t₀ = x₀ ∧ z t₀ = -(dx₀ + β • moreauGrad Φ (lam t₀) x₀) ∧
        (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval x c d) ∧
        (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval z c d) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt x (-(β • moreauGrad Φ (lam t) (x t) + z t)) t) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt z
            ((α / t) • (-(β • moreauGrad Φ (lam t) (x t) + z t)) +
              b t • moreauGrad Φ (lam t) (x t) + eps t • x t) t)) := rfl

@[simp]
theorem isFirstOrderSolutionZ_iff {Φ : H → EReal} {t₀ α β : ℝ} {lam b eps : ℝ → ℝ}
    {x₀ dx₀ : H} {x z : ℝ → H} :
    IsFirstOrderSolutionZ Φ t₀ α β lam b eps x₀ dx₀ x z ↔
      x t₀ = x₀ ∧ z t₀ = -(dx₀ + β • moreauGrad Φ (lam t₀) x₀) ∧
        (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval x c d) ∧
        (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval z c d) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt x (-(β • moreauGrad Φ (lam t) (x t) + z t)) t) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt z
            ((α / t) • (-(β • moreauGrad Φ (lam t) (x t) + z t)) +
              b t • moreauGrad Φ (lam t) (x t) + eps t • x t) t) := Iff.rfl

/-- The `H × H` first-order vector field `F_pos` for `β > 0` in the `(x, y)` coordinates. -/
@[expose] noncomputable def firstOrderVecFieldPos (Φ : H → EReal) (t₀ α β : ℝ)
    (lam b eps : ℝ → ℝ) (t : ℝ) (p : H × H) : H × H :=
  (-(β • moreauGrad Φ (lam t) p.1 + (α / t - b t / β) • p.1 + β⁻¹ • p.2),
    (derivWithin b (Ici t₀) t + α * β / t ^ 2 + β * eps t + b t ^ 2 / β - α * b t / t) • p.1 -
      (b t / β) • p.2)

theorem firstOrderVecFieldPos_def (Φ : H → EReal) (t₀ α β : ℝ) (lam b eps : ℝ → ℝ)
    (t : ℝ) (p : H × H) :
    firstOrderVecFieldPos Φ t₀ α β lam b eps t p =
      (-(β • moreauGrad Φ (lam t) p.1 + (α / t - b t / β) • p.1 + β⁻¹ • p.2),
        (derivWithin b (Ici t₀) t + α * β / t ^ 2 + β * eps t + b t ^ 2 / β -
          α * b t / t) • p.1 - (b t / β) • p.2) := rfl

@[simp, grind =]
theorem firstOrderVecFieldPos_apply (Φ : H → EReal) (t₀ α β : ℝ) (lam b eps : ℝ → ℝ)
    (t : ℝ) (p : H × H) :
    firstOrderVecFieldPos Φ t₀ α β lam b eps t p =
      (-(β • moreauGrad Φ (lam t) p.1 + (α / t - b t / β) • p.1 + β⁻¹ • p.2),
        (derivWithin b (Ici t₀) t + α * β / t ^ 2 + β * eps t + b t ^ 2 / β -
          α * b t / t) • p.1 - (b t / β) • p.2) := rfl

/-- The initial condition `(x₀, y₀)` in `H × H` for `firstOrderVecFieldPos` (`β > 0`). -/
@[expose] noncomputable def firstOrderInitPos (Φ : H → EReal) (t₀ α β : ℝ)
    (lam b : ℝ → ℝ) (x₀ dx₀ : H) : H × H :=
  (x₀, -(β • (dx₀ + β • moreauGrad Φ (lam t₀) x₀)) + (b t₀ - α * β / t₀) • x₀)

theorem firstOrderInitPos_def (Φ : H → EReal) (t₀ α β : ℝ) (lam b : ℝ → ℝ)
    (x₀ dx₀ : H) :
    firstOrderInitPos Φ t₀ α β lam b x₀ dx₀ =
      (x₀, -(β • (dx₀ + β • moreauGrad Φ (lam t₀) x₀)) + (b t₀ - α * β / t₀) • x₀) := rfl

@[simp, grind =]
theorem firstOrderInitPos_apply (Φ : H → EReal) (t₀ α β : ℝ) (lam b : ℝ → ℝ)
    (x₀ dx₀ : H) :
    firstOrderInitPos Φ t₀ α β lam b x₀ dx₀ =
      (x₀, -(β • (dx₀ + β • moreauGrad Φ (lam t₀) x₀)) + (b t₀ - α * β / t₀) • x₀) := rfl

/-- Global Carathéodory solution predicate for the `(x, y)` first-order system (`β > 0`). -/
@[expose] def IsFirstOrderSolutionY (Φ : H → EReal) (t₀ α β : ℝ) (lam b eps : ℝ → ℝ)
    (x₀ dx₀ : H) (p : ℝ → H × H) : Prop :=
  p t₀ = firstOrderInitPos Φ t₀ α β lam b x₀ dx₀ ∧
    (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval p c d) ∧
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      HasDerivAt p (firstOrderVecFieldPos Φ t₀ α β lam b eps t (p t)) t

theorem isFirstOrderSolutionY_def (Φ : H → EReal) (t₀ α β : ℝ) (lam b eps : ℝ → ℝ)
    (x₀ dx₀ : H) (p : ℝ → H × H) :
    IsFirstOrderSolutionY Φ t₀ α β lam b eps x₀ dx₀ p =
      (p t₀ = firstOrderInitPos Φ t₀ α β lam b x₀ dx₀ ∧
        (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval p c d) ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt p (firstOrderVecFieldPos Φ t₀ α β lam b eps t (p t)) t) := rfl

@[simp]
theorem isFirstOrderSolutionY_iff {Φ : H → EReal} {t₀ α β : ℝ} {lam b eps : ℝ → ℝ}
    {x₀ dx₀ : H} {p : ℝ → H × H} :
    IsFirstOrderSolutionY Φ t₀ α β lam b eps x₀ dx₀ p ↔
      p t₀ = firstOrderInitPos Φ t₀ α β lam b x₀ dx₀ ∧
        (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval p c d) ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt p (firstOrderVecFieldPos Φ t₀ α β lam b eps t (p t)) t := Iff.rfl

/-- The `H × H` first-order vector field `F_zero` for `β = 0`. -/
@[expose] noncomputable def firstOrderVecFieldZero (Φ : H → EReal) (α : ℝ)
    (lam b eps : ℝ → ℝ) (t : ℝ) (p : H × H) : H × H :=
  (p.2, -((α / t) • p.2 + b t • moreauGrad Φ (lam t) p.1 + eps t • p.1))

theorem firstOrderVecFieldZero_def (Φ : H → EReal) (α : ℝ) (lam b eps : ℝ → ℝ)
    (t : ℝ) (p : H × H) :
    firstOrderVecFieldZero Φ α lam b eps t p =
      (p.2, -((α / t) • p.2 + b t • moreauGrad Φ (lam t) p.1 + eps t • p.1)) := rfl

@[simp, grind =]
theorem firstOrderVecFieldZero_apply (Φ : H → EReal) (α : ℝ) (lam b eps : ℝ → ℝ)
    (t : ℝ) (p : H × H) :
    firstOrderVecFieldZero Φ α lam b eps t p =
      (p.2, -((α / t) • p.2 + b t • moreauGrad Φ (lam t) p.1 + eps t • p.1)) := rfl

/-- Global Carathéodory solution predicate for the `(x, y)` first-order system (`β = 0`). -/
@[expose] def IsFirstOrderSolutionZero (Φ : H → EReal) (t₀ α : ℝ) (lam b eps : ℝ → ℝ)
    (x₀ dx₀ : H) (p : ℝ → H × H) : Prop :=
  p t₀ = (x₀, dx₀) ∧
    (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval p c d) ∧
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      HasDerivAt p (firstOrderVecFieldZero Φ α lam b eps t (p t)) t

theorem isFirstOrderSolutionZero_def (Φ : H → EReal) (t₀ α : ℝ) (lam b eps : ℝ → ℝ)
    (x₀ dx₀ : H) (p : ℝ → H × H) :
    IsFirstOrderSolutionZero Φ t₀ α lam b eps x₀ dx₀ p =
      (p t₀ = (x₀, dx₀) ∧
        (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval p c d) ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt p (firstOrderVecFieldZero Φ α lam b eps t (p t)) t) := rfl

@[simp]
theorem isFirstOrderSolutionZero_iff {Φ : H → EReal} {t₀ α : ℝ} {lam b eps : ℝ → ℝ}
    {x₀ dx₀ : H} {p : ℝ → H × H} :
    IsFirstOrderSolutionZero Φ t₀ α lam b eps x₀ dx₀ p ↔
      p t₀ = (x₀, dx₀) ∧
        (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval p c d) ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt p (firstOrderVecFieldZero Φ α lam b eps t (p t)) t := Iff.rfl

private lemma locallyAC_hasDerivWithinAt_of_ae_hasDerivAt_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t₀ : ℝ} {f f' : ℝ → E}
    (hf_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval f c d)
    (hf'_cont : ContinuousOn f' (Ici t₀))
    (hf_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt f (f' t) t) :
    ∀ t ≥ t₀, HasDerivWithinAt f (f' t) (Ici t₀) t := by
  intro t (ht : t₀ ≤ t)
  set T : ℝ := t + 1
  have hT : t₀ ≤ T := by linarith
  have hf'_int : IntegrableOn f' (Icc t₀ T) :=
    (hf'_cont.mono Icc_subset_Ici_self).integrableOn_Icc
  have hsub_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ T), HasDerivAt f (f' s) s :=
    ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hf_ae
  have heq : ∀ s ∈ Icc t₀ T, f s = f t₀ + ∫ u in t₀..s, f' u :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
      hf'_int).mp ⟨hf_ac t₀ T le_rfl hT, hsub_ae⟩
  have hf'_ii : IntervalIntegrable f' volume t₀ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf'_int
  have hi : IntervalIntegrable f' volume t₀ t := hf'_ii.mono_set
    (by rw [uIcc_of_le ht, uIcc_of_le hT]; exact Icc_subset_Icc_right (by linarith))
  rcases ht.eq_or_lt with rfl | hlt
  · have hftc : HasDerivWithinAt (fun s ↦ f t₀ + ∫ u in t₀..s, f' u) (f' t₀) (Ici t₀) t₀ := by
      have hsm : StronglyMeasurableAtFilter f' (𝓝[>] t₀) :=
        (hf'_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t₀).filter_mono
          (nhdsWithin_mono _ fun u hu ↦ hu.le)
      have hct : ContinuousWithinAt f' (Ioi t₀) t₀ := (hf'_cont t₀ le_rfl).mono fun u hu ↦ hu.le
      exact (intervalIntegral.integral_hasDerivWithinAt_right hi hsm hct).const_add (f t₀)
    refine hftc.congr_of_eventuallyEq ?_ (heq t₀ ⟨le_rfl, by linarith⟩)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀)), self_mem_nhdsWithin]
      with s hsT hst
    exact heq s ⟨hst, hsT.le⟩
  · have hda : HasDerivAt f (f' t) t := by
      refine (intervalIntegral.integral_hasDerivAt_right hi
        ((hf'_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t).filter_mono
          (le_inf le_rfl (le_principal_iff.mpr (Ici_mem_nhds hlt))))
        ((hf'_cont t ht).continuousAt (Ici_mem_nhds hlt))).const_add (f t₀)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hlt (lt_add_one t)] with s hs
      exact heq s ⟨hs.1.le, hs.2.le⟩
    exact hda.hasDerivWithinAt

private lemma continuousOn_of_locallyAC {E : Type*} [NormedAddCommGroup E]
    {t₀ : ℝ} {f : ℝ → E}
    (hf_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval f c d) :
    ContinuousOn f (Ici t₀) := by
  intro t (ht : t₀ ≤ t)
  have hlt : t₀ ≤ t + 1 := by linarith
  have hc : ContinuousOn f (Icc t₀ (t + 1)) :=
    uIcc_of_le hlt ▸ (hf_ac t₀ (t + 1) le_rfl hlt).continuousOn
  have hmem : Icc t₀ (t + 1) ∈ 𝓝[Ici t₀] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one t)))
  exact (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma locallyAC_of_hasDerivWithinAt_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t₀ : ℝ} {f f' : ℝ → E}
    (hf'_cont : ContinuousOn f' (Ici t₀))
    (hf_deriv : ∀ t ≥ t₀, HasDerivWithinAt f (f' t) (Ici t₀) t) :
    ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval f c d := by
  intro c d hc hcd
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf'_cont.mono (fun _ hu ↦ hc.trans hu.1))
  have hlip : LipschitzOnWith (Real.toNNReal (max M 0)) f (uIcc c d) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs r hr
    rw [uIcc_of_le hcd] at hs hr
    have hinc : ∀ u ∈ Icc c d, ∀ v ∈ Icc c d, u ≤ v →
        dist (f u) (f v) ≤ max M 0 * dist u v := by
      intro u hu v hv huv
      have hsub_uv : Icc u v ⊆ Ici t₀ := fun w hw ↦ hc.trans (hu.1.trans hw.1)
      have hf_c : ContinuousOn f (Icc u v) := fun w hw ↦
        (hf_deriv w (hsub_uv hw)).continuousWithinAt.mono hsub_uv
      have hf_d : ∀ w ∈ Ioo u v, HasDerivAt f (f' w) w := fun w hw ↦
        (hf_deriv w (hc.trans (hu.1.trans hw.1.le))).hasDerivAt
          (Ici_mem_nhds (hc.trans_lt (hu.1.trans_lt hw.1)))
      have hf'_ii : IntervalIntegrable f' volume u v :=
        (hf'_cont.mono hsub_uv).intervalIntegrable_of_Icc huv
      have heq := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hf_c hf_d hf'_ii).symm
      rw [dist_eq_norm, norm_sub_rev, heq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr huv)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M 0) fun w hw ↦ by
        rw [uIoc_of_le huv] at hw
        exact (hM w ⟨hu.1.trans hw.1.le, hw.2.trans hv.2⟩).trans (le_max_left M 0)
      rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at hle
    rw [Real.coe_toNNReal _ (le_max_right M 0)]
    rcases le_total s r with hsr | hrs
    · exact hinc s hs r hr hsr
    · rw [dist_comm (f s), dist_comm s r]; exact hinc r hr s hs hrs
  exact hlip.absolutelyContinuousOnInterval

private lemma continuousOn_div_Ici {t₀ : ℝ} (ht₀ : 0 < t₀) (c : ℝ) :
    ContinuousOn (fun t : ℝ ↦ c / t) (Ici t₀) :=
  continuousOn_const.div continuousOn_id fun _ ht ↦ (ht₀.trans_le ht).ne'

private lemma locallyAC_inv_linear_Ici {t₀ : ℝ} (ht₀ : 0 < t₀) (c : ℝ) :
    (∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval (fun t : ℝ ↦ c / t) a b) ∧
      ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt (fun s : ℝ ↦ c / s) (-(c / t ^ 2)) t := by
  refine ⟨fun a b ha hab ↦ (contDiffOn_const.div contDiffOn_id fun t ht ↦ ?_)
    |>.absolutelyContinuousOnInterval, ?_⟩
  · rw [uIcc_of_le hab] at ht; exact (ht₀.trans_le (ha.trans ht.1)).ne'
  · rw [ae_restrict_iff' measurableSet_Ici]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hinv := (hasDerivAt_inv (ht₀.trans_le ht).ne').const_mul c
    exact (hinv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [div_eq_mul_inv])).congr_deriv (by ring)

private lemma locallyAC_hasDerivAt_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ : ℝ} {φ φ' : ℝ → ℝ} {v v' : ℝ → E}
    (hφ_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval φ c d)
    (hv_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval v c d)
    (hφ_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt φ (φ' t) t)
    (hv_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt v (v' t) t) :
    (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval (fun t ↦ φ t • v t) c d) ∧
      ∀ᵐ t ∂volume.restrict (Ici t₀),
        HasDerivAt (fun s ↦ φ s • v s) (φ' t • v t + φ t • v' t) t := by
  refine ⟨fun c d hc hcd ↦ (hφ_ac c d hc hcd).smul (hv_ac c d hc hcd), ?_⟩
  filter_upwards [hφ_ae, hv_ae] with t hφt hvt
  exact (hφt.smul hvt).congr_deriv (add_comm _ _)

private lemma ae_hasDerivAt_proj_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ : ℝ} {p : ℝ → E × E} {v : ℝ → E × E}
    (hp_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt p (v t) t) :
    (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt (fun s ↦ (p s).1) (v t).1 t) ∧
      (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt (fun s ↦ (p s).2) (v t).2 t) :=
  ⟨hp_ae.mono fun t ht ↦ (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t ht,
   hp_ae.mono fun t ht ↦ (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t ht⟩

private lemma locallyAC_proj_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ : ℝ} {p : ℝ → E × E}
    (hp_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval p c d) :
    (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval (fun s ↦ (p s).1) c d) ∧
      (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval (fun s ↦ (p s).2) c d) :=
  ⟨fun c d hc hcd ↦
      (ContinuousLinearMap.fst ℝ E E).lipschitzWith.comp_absolutelyContinuousOnInterval
        (hp_ac c d hc hcd),
   fun c d hc hcd ↦
      (ContinuousLinearMap.snd ℝ E E).lipschitzWith.comp_absolutelyContinuousOnInterval
        (hp_ac c d hc hcd)⟩

private lemma continuousOn_moreauGrad_comp_const {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ lam₀ : ℝ} (T : ℝ) {lam : ℝ → ℝ} (hlam₀_pos : 0 < lam₀) (hlam₀ : ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_cont : ContinuousOn lam (Ici t₀)) (x : H) :
    ContinuousOn (fun t ↦ moreauGrad Φ (lam t) x) (Icc t₀ T) :=
  (continuousOn_moreauGrad_uncurry hΦ hconv hlsc).comp
    ((hlam_cont.mono Icc_subset_Ici_self).prodMk continuousOn_const)
    fun t ht ↦ ⟨hlam₀_pos.trans_le (hlam₀ t ht.1), mem_univ _⟩

private lemma norm_moreauGrad_lip_bound {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam₀ lam_t : ℝ} (hlam₀_pos : 0 < lam₀) (hlam_ge : lam₀ ≤ lam_t) (x y : H) :
    ‖moreauGrad Φ lam_t x - moreauGrad Φ lam_t y‖ ≤ lam₀⁻¹ * ‖x - y‖ := by
  have hlam_pos : 0 < lam_t := hlam₀_pos.trans_le hlam_ge
  have hlam_t : (0 : ℝ≥0) < lam_t.toNNReal := Real.toNNReal_pos.mpr hlam_pos
  have h1 := (TauCeti.lipschitzWith_gradient_moreauEnvelope hΦ hconv hlsc hlam_t).dist_le_mul x y
  simp only [NNReal.coe_inv, Real.coe_toNNReal lam_t hlam_pos.le, dist_eq_norm,
    ← moreauGrad_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hlam₀_pos hlam_ge) (norm_nonneg _))

/-- **Equivalence between strong global solutions and the `(x, z)` first-order system
(`β > 0`).** -/
theorem isStrongGlobalSolution_iff_firstOrderZ
    {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ α β : ℝ} (ht₀ : 0 < t₀) {lam b eps : ℝ → ℝ}
    (hlam_lb : ∃ lam₀ > 0, ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_cont : ContinuousOn b (Ici t₀)) (heps_cont : ContinuousOn eps (Ici t₀))
    {x₀ dx₀ : H} {x : ℝ → H} :
    IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x ↔
      ∃ z : ℝ → H, IsFirstOrderSolutionZ Φ t₀ α β lam b eps x₀ dx₀ x z := by
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := hlam_lb
  have hlam_cont := monotoneOn_continuousOn_of_differentiableWithinAt hlam_diff
  constructor
  · rintro ⟨hx₀, dx, hdx₀, hdx_cont, hx_deriv, hdx_ac, hg_ac, ddx, dg,
      _, _, hdx_ae, hg_ae, hode_ae⟩
    let z : ℝ → H := fun t ↦ -(dx t + β • moreauGrad Φ (lam t) (x t))
    refine ⟨z, hx₀, by simp [z, hdx₀, hx₀],
      locallyAC_of_hasDerivWithinAt_continuousOn hdx_cont hx_deriv,
      fun c d hc hcd ↦ ((hdx_ac c d hc hcd).add ((hg_ac c d hc hcd).const_smul β)).neg, ?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ici]
      have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t ht₀_ne ht
      have hderiv := (hx_deriv t ht).hasDerivAt (Ici_mem_nhds (lt_of_le_of_ne ht (Ne.symm ht₀_ne)))
      simpa only [z, neg_add_rev, add_neg_cancel_right, neg_neg] using hderiv
    · filter_upwards [hdx_ae, hg_ae, hode_ae] with t hdx_t hg_t hode_t
      refine (hdx_t.add (hg_t.const_smul β)).neg.congr_deriv ?_
      have hdx_eq : -(β • moreauGrad Φ (lam t) (x t) + z t) = dx t := by dsimp only [z]; module
      rw [hdx_eq]
      exact eq_of_sub_eq_zero (by
        calc -(ddx t + β • dg t) -
                ((α / t) • dx t + b t • moreauGrad Φ (lam t) (x t) + eps t • x t)
            = -(ddx t + (α / t) • dx t + β • dg t + b t • moreauGrad Φ (lam t) (x t) +
                eps t • x t) := by module
          _ = 0 := by rw [hode_t, neg_zero])
  · rintro ⟨z, hx₀, hz₀, hx_ac, hz_ac, hx_ae, hz_ae⟩
    let dx : ℝ → H := fun t ↦ -(β • moreauGrad Φ (lam t) (x t) + z t)
    have hx_cont := continuousOn_of_locallyAC hx_ac
    have hz_cont := continuousOn_of_locallyAC hz_ac
    have hg_cont : ContinuousOn (fun t ↦ moreauGrad Φ (lam t) (x t)) (Ici t₀) :=
      (continuousOn_moreauGrad_uncurry hΦ hconv hlsc).comp (hlam_cont.prodMk hx_cont)
        fun t ht ↦ ⟨hlam₀_pos.trans_le (hlam₀ t ht), mem_univ _⟩
    have hdx_cont : ContinuousOn dx (Ici t₀) := ((hg_cont.const_smul β).add hz_cont).neg
    have hx_deriv := locallyAC_hasDerivWithinAt_of_ae_hasDerivAt_continuousOn hx_ac hdx_cont hx_ae
    obtain ⟨hg_ac, dg, hdg_loc, hg_ae⟩ :=
      moreauGrad_comp_absolutelyContinuous_and_ae_hasDerivAt hΦ hconv hlsc ⟨lam₀, hlam₀_pos, hlam₀⟩
        hlam_mono hlam_diff hdx_cont hx_deriv
    let dz : ℝ → H := fun t ↦ (α / t) • dx t + b t • moreauGrad Φ (lam t) (x t) + eps t • x t
    have hdz_cont : ContinuousOn dz (Ici t₀) :=
      (((continuousOn_div_Ici ht₀ α).smul hdx_cont).add (hb_cont.smul hg_cont)).add
        (heps_cont.smul hx_cont)
    have hdz_loc : LocallyIntegrableOn dz (Ici t₀) :=
      locallyIntegrableOn_Ici_iff.mpr fun _ _ ↦
        (hdz_cont.mono Icc_subset_Ici_self).integrableOn_Icc
    let ddx : ℝ → H := fun t ↦ -(dz t + β • dg t)
    refine ⟨hx₀, dx, by dsimp only [dx]; rw [hx₀, hz₀]; module, hdx_cont, hx_deriv,
      fun c d hc hcd ↦ ((hg_ac c d hc hcd).const_smul β |>.add (hz_ac c d hc hcd)).neg,
      hg_ac, ddx, dg, (hdz_loc.add (hdg_loc.smul β)).neg, hdg_loc, ?_, hg_ae,
      Eventually.of_forall fun t ↦ by dsimp only [ddx, dz]; module⟩
    filter_upwards [hz_ae, hg_ae] with t hzt hgt
    exact ((hgt.const_smul β).add hzt).neg.congr_deriv (by dsimp only [ddx, dz]; module)

/-- **Equivalence between strong global solutions and the `(x, y)` first-order system
(`β > 0`).** -/
theorem isStrongGlobalSolution_iff_firstOrderY
    {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ α β : ℝ} (ht₀ : 0 < t₀) (hβ : 0 < β) {lam b eps : ℝ → ℝ}
    (hlam_lb : ∃ lam₀ > 0, ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_cont : ContinuousOn eps (Ici t₀))
    {x₀ dx₀ : H} {x : ℝ → H} :
    IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x ↔
      ∃ y : ℝ → H, IsFirstOrderSolutionY Φ t₀ α β lam b eps x₀ dx₀ (fun t ↦ (x t, y t)) := by
  have hb_cont := monotoneOn_continuousOn_of_differentiableWithinAt hb_diff
  have hb_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval b c d := fun c d hc hcd ↦
    monotoneOn_absolutelyContinuousOnInterval hb_mono hb_diff hc hcd
  have hb_ae := monotoneOn_ae_hasDerivAt hb_diff
  obtain ⟨hinv_ac, hinv_ae⟩ := locallyAC_inv_linear_Ici ht₀ (α * β)
  let c_ab : ℝ → ℝ := fun t ↦ b t - α * β / t
  have hcab_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval c_ab c d :=
    fun c d hc hcd ↦ (hb_ac c d hc hcd).sub (hinv_ac c d hc hcd)
  have hcab_ae : ∀ᵐ t ∂volume.restrict (Ici t₀),
      HasDerivAt c_ab (derivWithin b (Ici t₀) t + α * β / t ^ 2) t := by
    filter_upwards [hb_ae, hinv_ae] with t hbt hit
    exact (hbt.sub hit).congr_deriv (by ring)
  rw [isStrongGlobalSolution_iff_firstOrderZ hΦ hconv hlsc ht₀ hlam_lb hlam_mono hlam_diff
    hb_cont heps_cont]
  constructor
  · rintro ⟨z, hx₀, hz₀, hx_ac, hz_ac, hx_ae, hz_ae⟩
    let y : ℝ → H := fun t ↦ β • z t + c_ab t • x t
    refine ⟨y, ?_, fun c d hc hcd ↦ (hx_ac c d hc hcd).prodMk
        (((hz_ac c d hc hcd).const_smul β).add ((hcab_ac c d hc hcd).smul (hx_ac c d hc hcd))), ?_⟩
    · ext
      · exact hx₀
      · simp only [y, c_ab, hz₀, hx₀, firstOrderInitPos_apply]; module
    · have hprod := locallyAC_hasDerivAt_smul hcab_ac hx_ac hcab_ae hx_ae
      filter_upwards [hx_ae, hz_ae, hprod.2] with t hxt hzt hyprod
      have hxt' : HasDerivAt x (firstOrderVecFieldPos Φ t₀ α β lam b eps t (x t, y t)).1 t := by
        refine hxt.congr_deriv ?_
        simp only [firstOrderVecFieldPos_apply, y, c_ab]
        rw [smul_add, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, smul_smul,
          show β⁻¹ * (b t - α * β / t) = b t / β - α / t by field_simp [hβ.ne']]
        module
      refine hxt'.prodMk ((hzt.const_smul β).add hyprod |>.congr_deriv ?_)
      simp only [y, c_ab]
      set g := moreauGrad Φ (lam t) (x t)
      set dx := -(β • g + z t)
      have hzt_eq : β • ((α / t) • dx + b t • g + eps t • x t) =
          (α * β / t - b t) • dx - b t • z t + (β * eps t) • x t := by
        have hbg : β • g = -dx - z t := by dsimp only [dx]; module
        calc β • ((α / t) • dx + b t • g + eps t • x t)
            = (β * (α / t)) • dx + b t • (β • g) + (β * eps t) • x t := by module
          _ = (α * β / t) • dx + b t • (-dx - z t) + (β * eps t) • x t := by
                rw [hbg, show β * (α / t) = α * β / t by ring]
          _ = (α * β / t - b t) • dx - b t • z t + (β * eps t) • x t := by module
      rw [hzt_eq, smul_add, smul_smul, show (b t / β) * β = b t by field_simp [hβ.ne'], smul_smul,
        show (b t / β) * (b t - α * β / t) = b t ^ 2 / β - α * b t / t by field_simp [hβ.ne']]
      module
  · rintro ⟨y, hp₀, hp_ac, hp_ae⟩
    let z : ℝ → H := fun t ↦ β⁻¹ • (y t - c_ab t • x t)
    obtain ⟨hx_ac, hy_ac⟩ := locallyAC_proj_prod hp_ac
    obtain ⟨hx_ae, hy_ae⟩ := ae_hasDerivAt_proj_prod hp_ae
    have hx₀ : x t₀ = x₀ := congrArg Prod.fst hp₀
    have hy₀ : y t₀ = (firstOrderInitPos Φ t₀ α β lam b x₀ dx₀).2 := congrArg Prod.snd hp₀
    have hz₀ : z t₀ = -(dx₀ + β • moreauGrad Φ (lam t₀) x₀) := by
      simp only [z, c_ab, hy₀, hx₀, firstOrderInitPos_apply]
      rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero, smul_neg, smul_smul,
        inv_mul_cancel₀ hβ.ne', one_smul]
    refine ⟨z, hx₀, hz₀, hx_ac, fun c d hc hcd ↦ ?_, ?_, ?_⟩
    · exact ((hy_ac c d hc hcd).sub ((hcab_ac c d hc hcd).smul (hx_ac c d hc hcd))).const_smul β⁻¹
    · filter_upwards [hx_ae] with t hxt
      refine hxt.congr_deriv ?_
      simp only [firstOrderVecFieldPos_apply, z, c_ab]
      rw [smul_sub, smul_smul, show β⁻¹ * (b t - α * β / t) = b t / β - α / t by
        field_simp [hβ.ne']]
      module
    · have hprod := locallyAC_hasDerivAt_smul hcab_ac hx_ac hcab_ae hx_ae
      filter_upwards [hx_ae, hy_ae, hprod.2] with t hxt hyt hyprod
      refine ((hyt.sub hyprod).const_smul β⁻¹).congr_deriv ?_
      simp only [firstOrderVecFieldPos_apply, z, c_ab]
      set g := moreauGrad Φ (lam t) (x t)
      set dx := -(β • g + (α / t - b t / β) • x t + β⁻¹ • y t)
      have h1_dx : -(β • g + β⁻¹ • (y t - (b t - α * β / t) • x t)) = dx := by
        dsimp only [dx]
        rw [smul_sub, smul_smul, show β⁻¹ * (b t - α * β / t) = b t / β - α / t by
          field_simp [hβ.ne']]
        module
      have hy_re : (b t / β) • y t =
          (b t / β) • (-(β • dx + β ^ 2 • g + (α * β / t - b t) • x t)) := by
        congr 1; dsimp only [dx]
        rw [smul_neg, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          mul_inv_cancel₀ hβ.ne', one_smul, show β * (α / t - b t / β) = α * β / t - b t by
            field_simp [hβ.ne'], sq]
        module
      have hcb2 : (b t / β) * β ^ 2 = β * b t := by field_simp [hβ.ne']
      have hcba : (b t / β) * (α * β / t - b t) = α * b t / t - b t ^ 2 / β := by
        field_simp [hβ.ne']
      have hbb : (b t / β) * β = b t := div_mul_cancel₀ _ hβ.ne'
      have hy_re' : (b t / β) • y t =
          -(b t • dx + (β * b t) • g + (α * b t / t - b t ^ 2 / β) • x t) := by
        rw [hy_re, smul_neg, smul_add, smul_add, smul_smul, smul_smul, smul_smul, hbb, hcb2, hcba]
      rw [h1_dx, hy_re']
      have hmid : (derivWithin b (Ici t₀) t + α * β / t ^ 2 + β * eps t + b t ^ 2 / β -
            α * b t / t) • x t -
          (-(b t • dx + (β * b t) • g + (α * b t / t - b t ^ 2 / β) • x t)) -
          ((derivWithin b (Ici t₀) t + α * β / t ^ 2) • x t + (b t - α * β / t) • dx) =
          (β * eps t) • x t + (β * b t) • g + (α * β / t) • dx := by module
      have hc_eps : β⁻¹ * (β * eps t) = eps t := by field_simp [hβ.ne']
      have hc_b : β⁻¹ * (β * b t) = b t := by field_simp [hβ.ne']
      have hc_a : β⁻¹ * (α * β / t) = α / t := by field_simp [hβ.ne']
      rw [hmid, smul_add, smul_add, smul_smul, smul_smul, smul_smul, hc_eps, hc_b, hc_a]
      module

/-- **Equivalence between strong global solutions and the `(x, y)` first-order system
(`β = 0`).** -/
theorem isStrongGlobalSolution_iff_firstOrderZero
    {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ α : ℝ} (ht₀ : 0 < t₀) {lam b eps : ℝ → ℝ}
    (hlam_lb : ∃ lam₀ > 0, ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_cont : ContinuousOn b (Ici t₀)) (heps_cont : ContinuousOn eps (Ici t₀))
    {x₀ dx₀ : H} {x : ℝ → H} :
    IsStrongGlobalSolution Φ t₀ α 0 lam b eps x₀ dx₀ x ↔
      ∃ y : ℝ → H, IsFirstOrderSolutionZero Φ t₀ α lam b eps x₀ dx₀ (fun t ↦ (x t, y t)) := by
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := hlam_lb
  have hlam_cont := monotoneOn_continuousOn_of_differentiableWithinAt hlam_diff
  constructor
  · rintro ⟨hx₀, dx, hdx₀, hdx_cont, hx_deriv, hdx_ac, _, ddx, _, _, _, hdx_ae, _, hode_ae⟩
    refine ⟨dx, by ext <;> assumption, fun c d hc hcd ↦
      (locallyAC_of_hasDerivWithinAt_continuousOn hdx_cont hx_deriv c d hc hcd).prodMk
        (hdx_ac c d hc hcd), ?_⟩
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
    filter_upwards [hne, (ae_restrict_iff' measurableSet_Ici).mp hdx_ae,
      (ae_restrict_iff' measurableSet_Ici).mp hode_ae] with t ht₀_ne hdx_t hode_t ht
    refine ((hx_deriv t ht).hasDerivAt (Ici_mem_nhds (lt_of_le_of_ne ht (Ne.symm ht₀_ne)))).prodMk
      ((hdx_t ht).congr_deriv ?_)
    have hsum : ddx t + (α / t) • dx t + b t • moreauGrad Φ (lam t) (x t) + eps t • x t = 0 := by
      simpa only [zero_smul, add_zero] using hode_t ht
    have heq : ddx t - -((α / t) • dx t + b t • moreauGrad Φ (lam t) (x t) + eps t • x t) = 0 := by
      calc ddx t - -((α / t) • dx t + b t • moreauGrad Φ (lam t) (x t) + eps t • x t)
          = ddx t + (α / t) • dx t + b t • moreauGrad Φ (lam t) (x t) + eps t • x t := by module
        _ = 0 := hsum
    exact eq_of_sub_eq_zero heq
  · rintro ⟨y, hp₀, hp_ac, hp_ae⟩
    obtain ⟨hx_ac, hy_ac⟩ := locallyAC_proj_prod hp_ac
    obtain ⟨hx_ae, hy_ae⟩ := ae_hasDerivAt_proj_prod hp_ae
    have hx_cont := continuousOn_of_locallyAC hx_ac
    have hy_cont := continuousOn_of_locallyAC hy_ac
    have hx_deriv := locallyAC_hasDerivWithinAt_of_ae_hasDerivAt_continuousOn hx_ac hy_cont hx_ae
    obtain ⟨hg_ac, dg, hdg_loc, hg_ae⟩ :=
      moreauGrad_comp_absolutelyContinuous_and_ae_hasDerivAt hΦ hconv hlsc ⟨lam₀, hlam₀_pos, hlam₀⟩
        hlam_mono hlam_diff hy_cont hx_deriv
    have hg_cont : ContinuousOn (fun t ↦ moreauGrad Φ (lam t) (x t)) (Ici t₀) :=
      (continuousOn_moreauGrad_uncurry hΦ hconv hlsc).comp (hlam_cont.prodMk hx_cont)
        fun t ht ↦ ⟨hlam₀_pos.trans_le (hlam₀ t ht), mem_univ _⟩
    let ddx : ℝ → H := fun t ↦ -((α / t) • y t + b t • moreauGrad Φ (lam t) (x t) + eps t • x t)
    have hddx_cont : ContinuousOn ddx (Ici t₀) :=
      ((((continuousOn_div_Ici ht₀ α).smul hy_cont).add (hb_cont.smul hg_cont)).add
        (heps_cont.smul hx_cont)).neg
    have hddx_loc : LocallyIntegrableOn ddx (Ici t₀) :=
      locallyIntegrableOn_Ici_iff.mpr fun _ _ ↦
        (hddx_cont.mono Icc_subset_Ici_self).integrableOn_Icc
    exact ⟨congrArg Prod.fst hp₀, y, congrArg Prod.snd hp₀, hy_cont, hx_deriv, hy_ac, hg_ac,
      ddx, dg, hddx_loc, hdg_loc, hy_ae, hg_ae,
      Eventually.of_forall fun t ↦ by dsimp only [ddx]; rw [zero_smul]; module⟩

end FirstOrderSystems

section GlobalWellPosedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isCaratheodoryLipschitzOn_firstOrderVecFieldPos
    {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ α β : ℝ} (ht₀ : 0 < t₀) (hβ : 0 < β) {lam b eps : ℝ → ℝ}
    (hlam_lb : ∃ lam₀ > 0, ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_cont : ContinuousOn eps (Ici t₀))
    {T : ℝ} (hT : t₀ ≤ T) :
    ∃ k : ℝ → ℝ,
      ODE.IsCaratheodoryLipschitzOn (firstOrderVecFieldPos Φ t₀ α β lam b eps) t₀ T k := by
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := hlam_lb
  have hlam_cont := monotoneOn_continuousOn_of_differentiableWithinAt hlam_diff
  have hb_cont := monotoneOn_continuousOn_of_differentiableWithinAt hb_diff
  have hb_int : IntegrableOn (fun t ↦ derivWithin b (Ici t₀) t) (Icc t₀ T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (monotoneOn_intervalIntegrable_derivWithin hb_mono hb_diff le_rfl hT)
  let c₁ : ℝ → ℝ := fun t ↦ α / t - b t / β
  let c₀ : ℝ → ℝ := fun t ↦ α * β / t ^ 2 + β * eps t + b t ^ 2 / β - α * b t / t
  let c₂ : ℝ → ℝ := fun t ↦
    derivWithin b (Ici t₀) t + α * β / t ^ 2 + β * eps t + b t ^ 2 / β - α * b t / t
  have hc₂_eq : c₂ = fun t ↦ derivWithin b (Ici t₀) t + c₀ t := by
    ext t; dsimp only [c₂, c₀]; ring
  have hc₁_cont : ContinuousOn c₁ (Icc t₀ T) :=
    ((continuousOn_div_Ici ht₀ α).sub (hb_cont.div_const β)).mono Icc_subset_Ici_self
  have hc₀_cont : ContinuousOn c₀ (Icc t₀ T) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ α * β / t ^ 2) (Ici t₀) :=
      continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (ht₀.trans_le ht).ne'
    have h2 : ContinuousOn (fun t : ℝ ↦ β * eps t) (Ici t₀) := continuousOn_const.mul heps_cont
    have h3 : ContinuousOn (fun t : ℝ ↦ b t ^ 2 / β) (Icc t₀ T) :=
      ((hb_cont.mono Icc_subset_Ici_self).pow 2).div_const β
    have h4 : ContinuousOn (fun t : ℝ ↦ α * b t / t) (Ici t₀) :=
      (continuousOn_const.mul hb_cont).div continuousOn_id fun t ht ↦ (ht₀.trans_le ht).ne'
    exact (((h1.mono Icc_subset_Ici_self).add (h2.mono Icc_subset_Ici_self)).add h3).sub
      (h4.mono Icc_subset_Ici_self)
  have hbdiv_cont : ContinuousOn (fun t : ℝ ↦ b t / β) (Icc t₀ T) :=
    (hb_cont.mono Icc_subset_Ici_self).div_const β
  let k : ℝ → ℝ := fun t ↦ (β * lam₀⁻¹ + |c₁ t| + β⁻¹) + (|c₂ t| + |b t / β|)
  refine ⟨k, hT, ?_, Eventually.of_forall fun t ↦ by dsimp only [k]; positivity, ?_, ?_, ?_⟩
  · have hconst : IntegrableOn (fun _ : ℝ ↦ β * lam₀⁻¹) (Icc t₀ T) :=
      continuousOn_const.integrableOn_Icc
    have hconst' : IntegrableOn (fun _ : ℝ ↦ β⁻¹) (Icc t₀ T) :=
      continuousOn_const.integrableOn_Icc
    have hc₂_int : IntegrableOn (fun t ↦ |c₂ t|) (Icc t₀ T) := by
      rw [hc₂_eq]; exact (hb_int.add hc₀_cont.integrableOn_Icc).abs
    exact ((hconst.add hc₁_cont.abs.integrableOn_Icc).add hconst').add
      (hc₂_int.add hbdiv_cont.abs.integrableOn_Icc)
  · intro p
    have hmg := continuousOn_moreauGrad_comp_const hΦ hconv hlsc T hlam₀_pos hlam₀ hlam_cont p.1
    have hfst : ContinuousOn
        (fun t ↦ -(β • moreauGrad Φ (lam t) p.1 + c₁ t • p.1 + β⁻¹ • p.2)) (Icc t₀ T) :=
      (((hmg.const_smul β).add (hc₁_cont.smul continuousOn_const)).add continuousOn_const).neg
    have hc₂_meas : AEStronglyMeasurable c₂ (volume.restrict (Icc t₀ T)) := by
      rw [hc₂_eq]
      exact hb_int.aestronglyMeasurable.add (hc₀_cont.aestronglyMeasurable measurableSet_Icc)
    have hsnd : AEStronglyMeasurable (fun t ↦ c₂ t • p.1 - (b t / β) • p.2)
        (volume.restrict (Icc t₀ T)) :=
      (hc₂_meas.smul_const p.1).sub
        ((hbdiv_cont.aestronglyMeasurable measurableSet_Icc).smul_const p.2)
    exact (hfst.aestronglyMeasurable measurableSet_Icc).prodMk hsnd
  · have hmg0 :=
      continuousOn_moreauGrad_comp_const hΦ hconv hlsc T hlam₀_pos hlam₀ hlam_cont (0 : H)
    have heq0 : (fun t ↦ firstOrderVecFieldPos Φ t₀ α β lam b eps t 0) =
        fun t ↦ (-(β • moreauGrad Φ (lam t) 0), (0 : H)) := by
      ext t <;> simp [firstOrderVecFieldPos_apply]
    rw [heq0]
    exact ((hmg0.const_smul β).neg.prodMk continuousOn_const).integrableOn_Icc
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht p q ↦ ?_
    have hmg_lip := norm_moreauGrad_lip_bound hΦ hconv hlsc hlam₀_pos (hlam₀ t ht.1) p.1 q.1
    have hp1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := le_max_left _ _
    have hp2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := le_max_right _ _
    have hfst : ‖(firstOrderVecFieldPos Φ t₀ α β lam b eps t p).1 -
        (firstOrderVecFieldPos Φ t₀ α β lam b eps t q).1‖ ≤
        (β * lam₀⁻¹ + |c₁ t| + β⁻¹) * ‖p - q‖ := by
      have heq : (firstOrderVecFieldPos Φ t₀ α β lam b eps t p).1 -
          (firstOrderVecFieldPos Φ t₀ α β lam b eps t q).1 =
          -(β • (moreauGrad Φ (lam t) p.1 - moreauGrad Φ (lam t) q.1) +
            c₁ t • (p.1 - q.1) + β⁻¹ • (p.2 - q.2)) := by
        simp only [firstOrderVecFieldPos_apply, c₁]; module
      rw [heq, norm_neg]
      have htri : ‖β • (moreauGrad Φ (lam t) p.1 - moreauGrad Φ (lam t) q.1) +
            c₁ t • (p.1 - q.1) + β⁻¹ • (p.2 - q.2)‖ ≤
          β * ‖moreauGrad Φ (lam t) p.1 - moreauGrad Φ (lam t) q.1‖ +
            |c₁ t| * ‖p.1 - q.1‖ + β⁻¹ * ‖p.2 - q.2‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans_eq ?_
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hβ.le, Real.norm_eq_abs,
          Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
      refine htri.trans (le_trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hmg_lip.trans
          (mul_le_mul_of_nonneg_left hp1 (inv_nonneg.mpr hlam₀_pos.le))) hβ.le)
        (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hp2 (inv_nonneg.mpr hβ.le))) (by ring_nf; rfl))
    have hsnd : ‖(firstOrderVecFieldPos Φ t₀ α β lam b eps t p).2 -
        (firstOrderVecFieldPos Φ t₀ α β lam b eps t q).2‖ ≤
        (|c₂ t| + |b t / β|) * ‖p - q‖ := by
      have heq : (firstOrderVecFieldPos Φ t₀ α β lam b eps t p).2 -
          (firstOrderVecFieldPos Φ t₀ α β lam b eps t q).2 =
          c₂ t • (p.1 - q.1) - (b t / β) • (p.2 - q.2) := by
        simp only [firstOrderVecFieldPos_apply, c₂]; module
      rw [heq]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (c₂ t), abs_nonneg (b t / β)]
    rw [Prod.norm_def]
    exact max_le
      (hfst.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)))
      (hsnd.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)))

private lemma isCaratheodoryLipschitzOn_firstOrderVecFieldZero
    {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ α : ℝ} (ht₀ : 0 < t₀) {lam b eps : ℝ → ℝ}
    (hlam_lb : ∃ lam₀ > 0, ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_cont : ContinuousOn b (Ici t₀)) (heps_cont : ContinuousOn eps (Ici t₀))
    {T : ℝ} (hT : t₀ ≤ T) :
    ∃ k : ℝ → ℝ,
      ODE.IsCaratheodoryLipschitzOn (firstOrderVecFieldZero Φ α lam b eps) t₀ T k := by
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := hlam_lb
  have hlam_cont := monotoneOn_continuousOn_of_differentiableWithinAt hlam_diff
  have ha_cont : ContinuousOn (fun t : ℝ ↦ α / t) (Icc t₀ T) :=
    (continuousOn_div_Ici ht₀ α).mono Icc_subset_Ici_self
  have hb_c : ContinuousOn b (Icc t₀ T) := hb_cont.mono Icc_subset_Ici_self
  have heps_c : ContinuousOn eps (Icc t₀ T) := heps_cont.mono Icc_subset_Ici_self
  let k : ℝ → ℝ := fun t ↦ 1 + (|α / t| + |b t| * lam₀⁻¹ + |eps t|)
  refine ⟨k, hT, ?_, Eventually.of_forall fun t ↦ by dsimp only [k]; positivity, ?_, ?_, ?_⟩
  · have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc t₀ T) :=
      continuousOn_const.integrableOn_Icc
    exact hconst.add
      ((ha_cont.abs.add (hb_c.abs.mul continuousOn_const)).add heps_c.abs).integrableOn_Icc
  · intro p
    have hmg := continuousOn_moreauGrad_comp_const hΦ hconv hlsc T hlam₀_pos hlam₀ hlam_cont p.1
    exact (continuousOn_const.prodMk (((ha_cont.smul continuousOn_const).add
      (hb_c.smul hmg)).add (heps_c.smul continuousOn_const)).neg).aestronglyMeasurable
      measurableSet_Icc
  · have hmg0 :=
      continuousOn_moreauGrad_comp_const hΦ hconv hlsc T hlam₀_pos hlam₀ hlam_cont (0 : H)
    have heq0 : (fun t ↦ firstOrderVecFieldZero Φ α lam b eps t 0) =
        fun t ↦ ((0 : H), -(b t • moreauGrad Φ (lam t) 0)) := by
      ext t <;> simp [firstOrderVecFieldZero_apply]
    rw [heq0]
    exact (continuousOn_const.prodMk (hb_c.smul hmg0).neg).integrableOn_Icc
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht p q ↦ ?_
    have hmg_lip := norm_moreauGrad_lip_bound hΦ hconv hlsc hlam₀_pos (hlam₀ t ht.1) p.1 q.1
    have hp1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := le_max_left _ _
    have hp2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := le_max_right _ _
    have hfst : ‖(firstOrderVecFieldZero Φ α lam b eps t p).1 -
        (firstOrderVecFieldZero Φ α lam b eps t q).1‖ ≤ 1 * ‖p - q‖ := by
      simpa only [firstOrderVecFieldZero_apply, one_mul] using hp2
    have hsnd : ‖(firstOrderVecFieldZero Φ α lam b eps t p).2 -
        (firstOrderVecFieldZero Φ α lam b eps t q).2‖ ≤
        (|α / t| + |b t| * lam₀⁻¹ + |eps t|) * ‖p - q‖ := by
      have heq : (firstOrderVecFieldZero Φ α lam b eps t p).2 -
          (firstOrderVecFieldZero Φ α lam b eps t q).2 =
          -((α / t) • (p.2 - q.2) + b t • (moreauGrad Φ (lam t) p.1 - moreauGrad Φ (lam t) q.1) +
            eps t • (p.1 - q.1)) := by
        simp only [firstOrderVecFieldZero_apply]; module
      rw [heq, norm_neg]
      have htri : ‖(α / t) • (p.2 - q.2) +
            b t • (moreauGrad Φ (lam t) p.1 - moreauGrad Φ (lam t) q.1) + eps t • (p.1 - q.1)‖ ≤
          |α / t| * ‖p.2 - q.2‖ + |b t| * ‖moreauGrad Φ (lam t) p.1 - moreauGrad Φ (lam t) q.1‖ +
            |eps t| * ‖p.1 - q.1‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans_eq ?_
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      refine htri.trans (le_trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hp2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hmg_lip.trans
          (mul_le_mul_of_nonneg_left hp1 (inv_nonneg.mpr hlam₀_pos.le))) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _))) (by ring_nf; rfl))
    rw [Prod.norm_def]
    exact max_le
      (hfst.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)))
      (hsnd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)))

private lemma existsUnique_global_caratheodory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (t₀ : ℝ) (p₀ : E)
    (hcar : ∀ n : ℕ, ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn f t₀ (t₀ + (n : ℝ) + 1) k) :
    ∃ p : ℝ → E, p t₀ = p₀ ∧
      (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval p c d) ∧
      (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt p (f t (p t)) t) ∧
      ∀ q : ℝ → E, q t₀ = p₀ →
        (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval q c d) →
        (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt q (f t (q t)) t) →
        Set.EqOn q p (Ici t₀) := by
  let T : ℕ → ℝ := fun n ↦ t₀ + (n : ℝ) + 1
  choose k hk using hcar
  let sol : ℕ → ℝ → E := fun n ↦ (hk n).forwardSol p₀
  let p : ℝ → E := fun t ↦ sol ⌈t - t₀⌉₊ t
  have hsol_compat : ∀ {m n : ℕ}, m ≤ n → Set.EqOn (sol n) (sol m) (Icc t₀ (T m)) := by
    intro m n hmn
    have hsub : Icc t₀ (T m) ⊆ Icc t₀ (T n) :=
      Icc_subset_Icc_right (by dsimp only [T]; linarith [Nat.cast_le (α := ℝ).mpr hmn])
    exact (hk m).eqOn_forwardSol_of_eq_add_intervalIntegral
      (((hk n).continuousOn_forwardSol p₀).mono hsub)
      fun t ht ↦ (hk n).forwardSol_eq_add_intervalIntegral p₀ t (hsub ht)
  have hp_eq_sol : ∀ n : ℕ, Set.EqOn p (sol n) (Icc t₀ (T n)) := by
    intro n t ht
    have hceil : t - t₀ ≤ (⌈t - t₀⌉₊ : ℝ) := Nat.le_ceil (t - t₀)
    rcases le_total n ⌈t - t₀⌉₊ with hle | hle
    · exact hsol_compat hle ht
    · exact (hsol_compat hle ⟨ht.1, by dsimp only [T]; linarith⟩).symm
  have hp_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval p c d := by
    intro c d hc hcd
    set n : ℕ := ⌈d - t₀⌉₊
    have hsub : uIcc c d ⊆ Icc t₀ (T n) := by
      rw [uIcc_of_le hcd]
      exact Icc_subset_Icc hc (by dsimp only [T, n]; linarith [Nat.le_ceil (d - t₀)])
    exact (((hk n).absolutelyContinuousOnInterval_forwardSol p₀).mono
      (by rwa [uIcc_of_le (hk n).le])).congr fun t ht ↦ (hp_eq_sol n (hsub ht)).symm
  have hp_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt p (f t (p t)) t := by
    rw [ae_restrict_Ici_iff_forall_nat t₀]
    intro n
    have hIoo_ae : ∀ᵐ t ∂volume.restrict (Icc t₀ (T n)), t ∈ Ioo t₀ (T n) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have ha : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
      have hb : ∀ᵐ t : ℝ, t ≠ T n := by simp [ae_iff, measure_singleton]
      filter_upwards [ha, hb] with t hta htb ht
      exact ⟨ht.1.lt_of_ne' hta, ht.2.lt_of_ne htb⟩
    filter_upwards [(hk n).ae_hasDerivAt_forwardSol p₀, hIoo_ae] with t ht_deriv ht_Ioo
    rw [hp_eq_sol n (Ioo_subset_Icc_self ht_Ioo)]
    refine ht_deriv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
    exact hp_eq_sol n (Ioo_subset_Icc_self hs)
  refine ⟨p, ?_, hp_ac, hp_ae, fun q hq₀ hq_ac hq_ae t ht ↦ ?_⟩
  · change sol ⌈t₀ - t₀⌉₊ t₀ = p₀
    rw [show ⌈t₀ - t₀⌉₊ = 0 by simp]
    exact (hk 0).forwardSol_initial p₀
  · set n : ℕ := ⌈t - t₀⌉₊
    have ht_mem : t ∈ Icc t₀ (T n) := ⟨ht, by dsimp only [T, n]; linarith [Nat.le_ceil (t - t₀)]⟩
    have hq_cont : ContinuousOn q (Icc t₀ (T n)) := by
      have hc := (hq_ac t₀ (T n) le_rfl (hk n).le).continuousOn
      rw [uIcc_of_le (hk n).le] at hc
      exact hc
    have hq_sol :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral (hk n).le
        ((hk n).integrableOn_comp hq_cont)).mp
        ⟨hq_ac t₀ (T n) le_rfl (hk n).le,
          ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hq_ae⟩
    exact ((hk n).eqOn_forwardSol_of_eq_add_intervalIntegral hq_cont
      (fun s hs ↦ by rw [← hq₀]; exact hq_sol s hs) ht_mem).trans (hp_eq_sol n ht_mem).symm

/-- **Global existence and uniqueness of strong solutions (`arXiv:2207.12023`, Section 2).**
For every proper lower semicontinuous convex functional `Φ : H → EReal` on an arbitrary real
Hilbert space `H`, `t₀ > 0`, `α : ℝ`, `β ≥ 0`, non-decreasing differentiable `λ ≥ λ₀ > 0`,
non-decreasing differentiable `b`, differentiable `ε` on `[t₀, ∞)`, and Cauchy initial data
`(x₀, dx₀) ∈ H × H`, there exists a strong global solution `x : ℝ → H` of `\eqref{Syst}` on
`[t₀, ∞)`, and any two strong global solutions agree on `[t₀, ∞)`. -/
theorem existsUnique_strongGlobalSolution
    {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ α β : ℝ} (ht₀ : 0 < t₀) (hβ : 0 ≤ β) {lam b eps : ℝ → ℝ}
    (hlam_lb : ∃ lam₀ > 0, ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (x₀ dx₀ : H) :
    ∃ x : ℝ → H, IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x ∧
      ∀ y : ℝ → H, IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ y → Set.EqOn y x (Ici t₀) := by
  have hb_cont := monotoneOn_continuousOn_of_differentiableWithinAt hb_diff
  have heps_cont := monotoneOn_continuousOn_of_differentiableWithinAt heps_diff
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · obtain ⟨p, hp₀, hp_ac, hp_ae, hp_uniq⟩ := existsUnique_global_caratheodory
      (firstOrderVecFieldZero Φ α lam b eps) t₀ (x₀, dx₀) fun n ↦
        isCaratheodoryLipschitzOn_firstOrderVecFieldZero hΦ hconv hlsc ht₀ hlam_lb hlam_diff
          hb_cont heps_cont (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have heq (x : ℝ → H) := isStrongGlobalSolution_iff_firstOrderZero hΦ hconv hlsc ht₀ hlam_lb
      hlam_mono hlam_diff hb_cont heps_cont (α := α) (x₀ := x₀) (dx₀ := dx₀) (x := x)
    refine ⟨fun t ↦ (p t).1, (heq (fun t ↦ (p t).1)).mpr ⟨fun t ↦ (p t).2, hp₀, hp_ac, hp_ae⟩,
      fun z hz t ht ↦ ?_⟩
    obtain ⟨w, hw₀, hw_ac, hw_ae⟩ := (heq z).mp hz
    exact congrArg Prod.fst (hp_uniq (fun s ↦ (z s, w s)) hw₀ hw_ac hw_ae ht)
  · obtain ⟨p, hp₀, hp_ac, hp_ae, hp_uniq⟩ := existsUnique_global_caratheodory
      (firstOrderVecFieldPos Φ t₀ α β lam b eps) t₀ (firstOrderInitPos Φ t₀ α β lam b x₀ dx₀)
      fun n ↦ isCaratheodoryLipschitzOn_firstOrderVecFieldPos hΦ hconv hlsc ht₀ hβ_pos hlam_lb
        hlam_diff hb_mono hb_diff heps_cont (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have heq (x : ℝ → H) := isStrongGlobalSolution_iff_firstOrderY hΦ hconv hlsc ht₀ hβ_pos
      hlam_lb hlam_mono hlam_diff hb_mono hb_diff heps_cont (α := α) (x₀ := x₀) (dx₀ := dx₀)
      (x := x)
    refine ⟨fun t ↦ (p t).1, (heq (fun t ↦ (p t).1)).mpr ⟨fun t ↦ (p t).2, hp₀, hp_ac, hp_ae⟩,
      fun z hz t ht ↦ ?_⟩
    obtain ⟨w, hw₀, hw_ac, hw_ae⟩ := (heq z).mp hz
    exact congrArg Prod.fst (hp_uniq (fun s ↦ (z s, w s)) hw₀ hw_ac hw_ae ht)

end GlobalWellPosedness

end Papers.arxiv_2207_12023
