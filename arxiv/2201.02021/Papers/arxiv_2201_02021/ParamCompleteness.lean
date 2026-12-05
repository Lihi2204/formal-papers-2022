module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Wang, Zheng Chen, Han Wang, Jun Li,
   "Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target",
   arXiv:2201.02021v1, https://arxiv.org/abs/2201.02021, DOI: https://doi.org/10.2514/1.G006666.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02021.Existence
public import Papers.arxiv_2201_02021.OptimalityConditions

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parameterized Completeness, Exit Time, and Lemma 3 / Lemma 4 Repairs

This module formalizes the single-valued command counterexample to Lemma 3,
the parameterized collinearity exit time `T(α, β)` (Eq. , `main.tex:398`),
sign-reflection symmetry of `paramTriple` in `β`, the boundary counterexample and repaired
completeness theorem Lemma 4 (, Eq. , `main.tex:402-413`) of
Kun Wang, Zheng Chen, Han Wang, and Jun Li,
*Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target* (`arXiv:2201.02021v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02021.lemma3_single_valued_counterexample`,
  `Papers.arxiv_2201_02021.not_exists_singleValued_command`:
  symmetric non-uniqueness of optimal initial controls at `(r_c, σ_c, t_g) = (1, 0, 2)` and
  impossibility of a globally single-valued optimal command map `C(r_c, σ_c, t_g)`.
* `Papers.arxiv_2201_02021.paramCollinearTimeSet`,
  `Papers.arxiv_2201_02021.paramExitTime`,
  `Papers.arxiv_2201_02021.le_paramExitTime_of_forall_ne_one`,
  `Papers.arxiv_2201_02021.lt_paramExitTime_of_forall_ne_one_Ioc_of_pos`,
  `Papers.arxiv_2201_02021.paramExitTime_eq_top_of_forall_ne_one`,
  `Papers.arxiv_2201_02021.paramExitTime_endpoint_no_min`:
  extended-real exit time `T(α, β)` and its order/endpoint properties.
* `Papers.arxiv_2201_02021.paramX_neg_beta`, `Papers.arxiv_2201_02021.paramY_neg_beta`,
  `Papers.arxiv_2201_02021.paramTheta_neg_beta`, `Papers.arxiv_2201_02021.paramD_neg_beta`,
  `Papers.arxiv_2201_02021.paramSinSigma_neg_beta`:
  `β ↦ -β` reflection symmetry of `paramTriple`, `paramD`, and `paramSinSigma`.
* `Papers.arxiv_2201_02021.lemma4_endpoint_counterexamples`,
  `Papers.arxiv_2201_02021.lemma4_repaired_of_continuous_optimal_sin_pos`,
  `Papers.arxiv_2201_02021.lemma4_repaired`:
  boundary failure of literal Lemma 4 at `r_c = t_g` and repaired completeness on `r_c < t_g`.

## Source correspondence

* `main.tex`:
  * Section 3.3 (, lines 344--349): `lemma3_single_valued_counterexample`,
    `not_exists_singleValued_command`.
  * Section 4 (line 398, , Eq. , lines 402--413) and
    Appendix B (, lines 907--934):
    `paramCollinearTimeSet`, `paramExitTime`, `paramExitTime_endpoint_no_min`,
    `lemma4_endpoint_counterexamples`, `lemma4_repaired_of_continuous_optimal_sin_pos`,
    `lemma4_repaired`.

## Formalization notes

* Section 3.3 (, line 344) treats the optimal command `C(r_c, σ_c, t_g)` as a
  single-valued function of `(r_c, σ_c, t_g)`; at `(r_c, σ_c, t_g) = (1, 0, 2)`, symmetry gives
  two opposite optimal initial controls `u₁ ≠ -u₁` (`lemma3_single_valued_counterexample`),
  refuting single-valuedness (`not_exists_singleValued_command`).
* Line 398 writes `T(α, β) = min {t > 0 | cos Σ(t, α, β) = 1}`, which attains no minimum and
  collapses to `0` at `β ∈ {0, π}` (`paramExitTime_endpoint_no_min`) and is empty for figure-8
  parameters (`paramExitTime_eq_top_of_forall_ne_one`). `paramCollinearTimeSet` guards
  `0 < paramR α β t` against singular `paramR = 0` points, and `paramExitTime` formalizes `T`
  via `sInf` in `WithTop ℝ`.
* Lemma 4 omits the strict interior condition `r_c < t_g`: at `r_c = t_g = 1`
  with `σ_c = 0`, `IsPolarFeasible 1 0 1` holds yet no `(α, β) ∈ (0, ∞) × [0, π]` achieves
  `paramR α β 1 = 1` with `paramCosSigma α β ≠ 1` on `(0, 1)` (`lemma4_endpoint_counterexamples`).
  Moreover, Appendix B's proof (`main.tex:927-932`) does not verify `p_y' > 0` (`β ∈ (0, π)`);
  `lemma4_repaired_of_continuous_optimal_sin_pos` rules out `p_y' ≤ 0` via `paramD_neg_beta`
  and `paramD_pos_on_Ioc_halfMidTime`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_02021

/-! ### Single-Valued Counterexample to Lemma 3 -/

/-- Symmetry-based counterexample at `(x₀, y₀, θ₀) = (-1, 0, 0)` and `t_g = 2` (`(r_c, σ_c, t_g) =
(1, 0, 2)`): there exist two distinct opposite optimal initial controls `u₁ ≠ u₂` (`u₂ = -u₁`)
for the same polar state `(1, 0, 2)`. -/
theorem lemma3_single_valued_counterexample :
    ∃ u₁ u₂ : ℝ, u₁ ≠ u₂ ∧ u₂ = -u₁ ∧
      IsOptimalInitialControl 1 0 2 u₁ ∧ IsOptimalInitialControl 1 0 2 u₂ := by
  have htf : (0 : ℝ) < 2 := by norm_num
  have hr1 : polarRadius (-1 : ℝ) 0 = 1 := polarRadius_neg_left_zero zero_le_one
  have hr_lt : polarRadius (-1 : ℝ) 0 < 2 := by rw [hr1]; norm_num
  obtain ⟨u_raw, hu_raw⟩ := exists_isOptimalControl_of_dist_lt htf hr_lt
  obtain ⟨p_x, p_y, hext, hopt, _⟩ := isOptimalControl_exists_extremal hu_raw
  let u_ext : ℝ → ℝ := fun t ↦ p_x * posYOf 0 0 u_raw t - p_y * posXOf (-1) 0 u_raw t
  change IsExtremal 2 (-1) 0 0 p_x p_y u_ext at hext
  change IsOptimalControl 2 (-1) 0 0 u_ext at hopt
  have hu0_ne : u_ext 0 ≠ 0 := by
    intro hu0
    have hpy : p_y = 0 := by
      have heq := hext.eq_control (left_mem_Icc.mpr htf.le)
      simp only [posYOf_zero, posXOf_zero] at heq
      linarith
    have hm0 : p_x * Real.sin (headingOf 0 u_ext 0) -
        p_y * Real.cos (headingOf 0 u_ext 0) = 0 := by simp [headingOf_zero, hpy]
    exact not_zero_and_deriv_zero_of_isExtremal_of_dist_lt hr_lt hext
      (left_mem_Icc.mpr htf.le) ⟨hu0, hm0⟩
  have hcos : cosLookAngle (-1 : ℝ) 0 0 = Real.cos 0 := by
    simpa only [neg_zero] using cosLookAngle_neg_left_zero one_pos 0
  have hsin : sinLookAngle (-1 : ℝ) 0 0 = Real.sin 0 := by
    simpa only [neg_zero] using sinLookAngle_neg_left_zero one_pos 0
  have hopt1 : IsOptimalInitialControl 1 0 2 (u_ext 0) :=
    isOptimalInitialControl_mk hr1 hcos hsin hopt hext.cont rfl
  have hopt2 : IsOptimalInitialControl 1 0 2 (-u_ext 0) := by
    simpa only [neg_zero] using
      (isOptimalInitialControl_neg_iff (1 : ℝ) 0 2 (u_ext 0)).mpr hopt1
  exact ⟨u_ext 0, -u_ext 0, fun heq ↦ hu0_ne (by linarith), rfl, hopt1, hopt2⟩

/-- No single-valued function `C : ℝ → ℝ → ℝ → ℝ` of `(r_c, σ_c, t_g)` can agree with `u 0` on
every continuous optimal control with `0 < polarRadius x₀ y₀`. -/
theorem not_exists_singleValued_command :
    ¬ ∃ C : ℝ → ℝ → ℝ → ℝ,
      ∀ t_f x₀ y₀ θ₀ u, IsOptimalControl t_f x₀ y₀ θ₀ u →
        ContinuousOn u (Icc 0 t_f) → 0 < polarRadius x₀ y₀ →
        C (polarRadius x₀ y₀) (lookAngle x₀ y₀ θ₀) t_f = u 0 := by
  rintro ⟨C, hC⟩
  obtain ⟨u₁, u₂, hne, _, h1, h2⟩ := lemma3_single_valued_counterexample
  rw [isOptimalInitialControl_iff] at h1 h2
  obtain ⟨x₁, y₁, θ₁, f₁, hr₁, hcos₁, _, hopt₁, hcont₁, hf₁⟩ := h1
  obtain ⟨x₂, y₂, θ₂, f₂, hr₂, hcos₂, _, hopt₂, hcont₂, hf₂⟩ := h2
  have hC1 : C 1 0 2 = u₁ := by
    have h := hC 2 x₁ y₁ θ₁ f₁ hopt₁ hcont₁ (hr₁.symm ▸ one_pos)
    rwa [hr₁, lookAngle_def, hcos₁, Real.cos_zero, Real.arccos_one, hf₁] at h
  have hC2 : C 1 0 2 = u₂ := by
    have h := hC 2 x₂ y₂ θ₂ f₂ hopt₂ hcont₂ (hr₂.symm ▸ one_pos)
    rwa [hr₂, lookAngle_def, hcos₂, Real.cos_zero, Real.arccos_one, hf₂] at h
  exact hne (hC1.symm.trans hC2)

/-! ### Parameterized Exit Time `paramCollinearTimeSet` & `paramExitTime` -/

/-- Set of positive times `t > 0` with `0 < paramR α β t` at which the parameterized trajectory
is collinear with the line of sight in the inward direction (`cos Σ(t, α, β) = 1`). -/
def paramCollinearTimeSet (α β : ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ 0 < paramR α β t ∧ paramCosSigma α β t = 1}

lemma paramCollinearTimeSet_def (α β : ℝ) :
    paramCollinearTimeSet α β =
      {t : ℝ | 0 < t ∧ 0 < paramR α β t ∧ paramCosSigma α β t = 1} := by rfl

lemma mem_paramCollinearTimeSet_iff (α β t : ℝ) :
    t ∈ paramCollinearTimeSet α β ↔
      0 < t ∧ 0 < paramR α β t ∧ paramCosSigma α β t = 1 := by exact Iff.rfl

/-- Extended-real exit time `T(α, β) ∈ WithTop ℝ` (Eq. `main.tex:398`): the infimum of positive
times with `0 < paramR α β t` where `cos Σ(t, α, β) = 1`, or `⊤` when `cos Σ(t, α, β) ≠ 1` for
all `t > 0` with `0 < paramR α β t`. -/
noncomputable def paramExitTime (α β : ℝ) : WithTop ℝ :=
  @ite _ (paramCollinearTimeSet α β).Nonempty (Classical.propDecidable _)
    ((sInf (paramCollinearTimeSet α β) : ℝ) : WithTop ℝ) ⊤

lemma paramExitTime_def (α β : ℝ) :
    paramExitTime α β =
      @ite _ (paramCollinearTimeSet α β).Nonempty (Classical.propDecidable _)
        ((sInf (paramCollinearTimeSet α β) : ℝ) : WithTop ℝ) ⊤ := by rfl

/-- Evaluation of `paramExitTime` when `paramCollinearTimeSet` is nonempty. -/
lemma paramExitTime_eq_coe_of_nonempty {α β : ℝ} (h : (paramCollinearTimeSet α β).Nonempty) :
    paramExitTime α β = ((sInf (paramCollinearTimeSet α β) : ℝ) : WithTop ℝ) := by
  rw [paramExitTime_def, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Evaluation of `paramExitTime` when `paramCollinearTimeSet` is empty. -/
lemma paramExitTime_eq_top_of_not_nonempty {α β : ℝ}
    (h : ¬ (paramCollinearTimeSet α β).Nonempty) : paramExitTime α β = ⊤ := by
  rw [paramExitTime_def, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- If `cos Σ(s, α, β) ≠ 1` whenever `s ∈ (0, t)` and `0 < paramR α β s`, then
`t ≤ paramExitTime α β`. -/
theorem le_paramExitTime_of_forall_ne_one {α β t : ℝ} (ht : 0 ≤ t)
    (hne : ∀ s ∈ Ioo 0 t, 0 < paramR α β s → paramCosSigma α β s ≠ 1) :
    (t : WithTop ℝ) ≤ paramExitTime α β := by
  classical
  by_cases hne_set : (paramCollinearTimeSet α β).Nonempty
  · rw [paramExitTime_eq_coe_of_nonempty hne_set]
    refine WithTop.coe_le_coe.mpr (le_csInf hne_set fun s hs ↦ ?_)
    rcases eq_or_lt_of_le ht with rfl | _
    · exact hs.1.le
    · by_contra! hlt
      exact hne s ⟨hs.1, hlt⟩ hs.2.1 hs.2.2
  · rw [paramExitTime_eq_top_of_not_nonempty hne_set]
    exact le_top

/-- If `0 < t`, `0 < paramR α β t`, and `cos Σ(s, α, β) ≠ 1` whenever `s ∈ (0, t]` and
`0 < paramR α β s`, then `t < paramExitTime α β`. -/
theorem lt_paramExitTime_of_forall_ne_one_Ioc_of_pos {α β t : ℝ} (ht : 0 < t)
    (hR : 0 < paramR α β t)
    (hne : ∀ s ∈ Ioc 0 t, 0 < paramR α β s → paramCosSigma α β s ≠ 1) :
    (t : WithTop ℝ) < paramExitTime α β := by
  classical
  by_cases hne_set : (paramCollinearTimeSet α β).Nonempty
  · rw [paramExitTime_eq_coe_of_nonempty hne_set]
    refine WithTop.coe_lt_coe.mpr ?_
    have hcont_cos : ContinuousAt (paramCosSigma α β) t :=
      (((continuousOn_paramN α β).continuousAt (Ici_mem_nhds ht)).div
        ((continuousOn_paramR α β).continuousAt (Ici_mem_nhds ht)) hR.ne').congr
        (Eventually.of_forall fun s ↦ (paramCosSigma_eq_paramN_div α β s).symm)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (hcont_cos.eventually_ne (hne t ⟨ht, le_rfl⟩ hR))
    have hle : t + δ ≤ sInf (paramCollinearTimeSet α β) := by
      refine le_csInf hne_set fun s hs ↦ ?_
      have hts : t < s := by
        by_contra! hle_t
        exact hne s ⟨hs.1, hle_t⟩ hs.2.1 hs.2.2
      by_contra! hlt_d
      exact hball (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]; linarith)) hs.2.2
    linarith
  · rw [paramExitTime_eq_top_of_not_nonempty hne_set]
    exact WithTop.coe_lt_top t

/-- If `cos Σ(s, α, β) ≠ 1` whenever `s > 0` and `0 < paramR α β s`, then
`paramExitTime α β = ⊤`. -/
theorem paramExitTime_eq_top_of_forall_ne_one {α β : ℝ}
    (hne : ∀ s > 0, 0 < paramR α β s → paramCosSigma α β s ≠ 1) : paramExitTime α β = ⊤ :=
  paramExitTime_eq_top_of_not_nonempty fun ⟨s, hs⟩ ↦ hne s hs.1 hs.2.1 hs.2.2

/-- At the degenerate endpoints `β ∈ {0, π}`, `paramCollinearTimeSet α β = Ioi 0`, no minimum
time exists, and `paramExitTime α β = 0`. -/
theorem paramExitTime_endpoint_no_min (α : ℝ) {β : ℝ} (hβ : β = 0 ∨ β = Real.pi) :
    paramCollinearTimeSet α β = Ioi 0 ∧
      (¬ ∃ t ∈ paramCollinearTimeSet α β, ∀ s ∈ paramCollinearTimeSet α β, t ≤ s) ∧
      paramExitTime α β = (0 : WithTop ℝ) := by
  have hset : paramCollinearTimeSet α β = Ioi 0 := by
    ext t
    simp only [mem_paramCollinearTimeSet_iff, mem_Ioi]
    refine ⟨fun h ↦ h.1, fun ht ↦ ?_⟩
    rcases hβ with rfl | rfl
    · exact ⟨ht, (param_at_zero_obs α ht).1.symm ▸ ht, (param_at_zero_obs α ht).2.1⟩
    · exact ⟨ht, (param_at_pi_obs α ht).1.symm ▸ ht, (param_at_pi_obs α ht).2.1⟩
  have hno_min : ¬ ∃ t ∈ paramCollinearTimeSet α β,
      ∀ s ∈ paramCollinearTimeSet α β, t ≤ s := by
    rintro ⟨t, ht, hmin⟩
    rw [hset, mem_Ioi] at ht
    rw [hset] at hmin
    linarith [hmin (t / 2) (half_pos ht)]
  have hsInf0 : sInf (Ioi (0 : ℝ)) = 0 := by
    have hnn : 0 ≤ sInf (Ioi (0 : ℝ)) := le_csInf ⟨1, one_pos⟩ fun _ h ↦ h.le
    refine le_antisymm ?_ hnn
    by_contra! hpos
    linarith [csInf_le (⟨0, fun _ h ↦ h.le⟩ : BddBelow (Ioi (0 : ℝ))) (half_pos hpos)]
  have hexit : paramExitTime α β = (0 : WithTop ℝ) := by
    rw [paramExitTime_eq_coe_of_nonempty (hset ▸ ⟨1, one_pos⟩), hset, hsInf0]
    rfl
  exact ⟨hset, hno_min, hexit⟩

/-! ### Sign-Reflection Symmetry of `paramTriple` in `β` -/

private lemma paramTriple_neg_beta_aux {α β t : ℝ} (ht : 0 ≤ t) :
    paramX α β t = paramX α (-β) t ∧
      -paramY α β t = paramY α (-β) t ∧
      -paramTheta α β t = paramTheta α (-β) t := by
  refine paramTriple_unique (α := α) (β := -β) ht
    ((continuousOn_paramX α β).mono Icc_subset_Ici_self)
    ((continuousOn_paramY α β).mono Icc_subset_Ici_self).neg
    ((continuousOn_paramTheta α β).mono Icc_subset_Ici_self).neg
    (paramX_zero α β) (by simp) (by simp)
    (fun s hs ↦ (paramX_hasDerivAt α β hs.1).congr_deriv (by
      change -Real.cos (paramTheta α β s) = -Real.cos (-paramTheta α β s)
      rw [Real.cos_neg]))
    (fun s hs ↦ (paramY_hasDerivAt α β hs.1).neg.congr_deriv (by
      change -(-Real.sin (paramTheta α β s)) = -Real.sin (-paramTheta α β s)
      rw [Real.sin_neg]))
    (fun s hs ↦ (paramTheta_hasDerivAt α β hs.1).neg.congr_deriv (by
      change -(-α * (paramY α β s * Real.cos β - paramX α β s * Real.sin β)) =
        -α * (-paramY α β s * Real.cos (-β) - paramX α β s * Real.sin (-β))
      rw [Real.cos_neg, Real.sin_neg]; ring))
    t ⟨ht, le_rfl⟩

/-- `paramX` is even in `β` for `t ≥ 0`. -/
theorem paramX_neg_beta (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    paramX α (-β) t = paramX α β t :=
  (paramTriple_neg_beta_aux ht).1.symm

/-- `paramY` is odd in `β` for `t ≥ 0`. -/
theorem paramY_neg_beta (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    paramY α (-β) t = -paramY α β t :=
  (paramTriple_neg_beta_aux ht).2.1.symm

/-- `paramTheta` is odd in `β` for `t ≥ 0`. -/
theorem paramTheta_neg_beta (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    paramTheta α (-β) t = -paramTheta α β t :=
  (paramTriple_neg_beta_aux ht).2.2.symm

/-- `paramR` is even in `β` for `t ≥ 0`. -/
theorem paramR_neg_beta (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    paramR α (-β) t = paramR α β t := by
  rw [paramR_def, paramR_def, paramX_neg_beta α β ht, paramY_neg_beta α β ht, polarRadius_neg_y]

/-- `paramD` is odd in `β` for `t ≥ 0`. -/
theorem paramD_neg_beta (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    paramD α (-β) t = -paramD α β t := by
  rw [paramD_eq_cartesian, paramD_eq_cartesian, paramX_neg_beta α β ht, paramY_neg_beta α β ht,
    paramTheta_neg_beta α β ht, Real.sin_neg, Real.cos_neg]
  ring

/-- `paramSinSigma` is odd in `β` for `t ≥ 0`. -/
theorem paramSinSigma_neg_beta (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    paramSinSigma α (-β) t = -paramSinSigma α β t := by
  rw [paramSinSigma_eq_paramD_div, paramSinSigma_eq_paramD_div, paramD_neg_beta α β ht,
    paramR_neg_beta α β ht, neg_div]

/-! ### Boundary Counterexample and Repaired Completeness for Lemma 4 -/

private lemma isFeasibleControl_paramU_rev_aux {α β T : ℝ} (hT : 0 < T) :
    IsFeasibleControl T (paramX α β T) (paramY α β T) (paramTheta α β T)
      (fun s ↦ paramU α β (T - s)) := by
  let x_rev : ℝ → ℝ := fun s ↦ paramX α β (T - s)
  let y_rev : ℝ → ℝ := fun s ↦ paramY α β (T - s)
  let θ_rev : ℝ → ℝ := fun s ↦ paramTheta α β (T - s)
  let u_rev : ℝ → ℝ := fun s ↦ paramU α β (T - s)
  have hmaps : MapsTo (fun s ↦ T - s) (Icc 0 T) (Ici 0) := fun _ hs ↦ sub_nonneg.mpr hs.2
  have hsub : ContinuousOn (fun s ↦ T - s) (Icc 0 T) :=
    (continuous_const.sub continuous_id).continuousOn
  have hu_cont : ContinuousOn u_rev (Icc 0 T) := (continuousOn_paramU α β).comp hsub hmaps
  have hx_cont : ContinuousOn x_rev (Icc 0 T) := (continuousOn_paramX α β).comp hsub hmaps
  have hy_cont : ContinuousOn y_rev (Icc 0 T) := (continuousOn_paramY α β).comp hsub hmaps
  have hθ_cont : ContinuousOn θ_rev (Icc 0 T) := (continuousOn_paramTheta α β).comp hsub hmaps
  have heq := eq_trajectory_of_hasDerivWithinAt hT.le hu_cont hx_cont hy_cont hθ_cont
    (fun s hs ↦ ((paramX_hasDerivAt α β (sub_pos.mpr hs.2)).comp s
      ((hasDerivAt_id s).const_sub T)).congr_deriv (by dsimp only [θ_rev]; ring))
    (fun s hs ↦ ((paramY_hasDerivAt α β (sub_pos.mpr hs.2)).comp s
      ((hasDerivAt_id s).const_sub T)).congr_deriv (by dsimp only [θ_rev]; ring))
    (fun s hs ↦ ((paramTheta_hasDerivAt α β (sub_pos.mpr hs.2)).comp s
      ((hasDerivAt_id s).const_sub T)).congr_deriv (by
        dsimp only [x_rev, y_rev, u_rev]; rw [paramU_def]; ring))
  obtain ⟨_, hxT, hyT⟩ := heq T (right_mem_Icc.mpr hT.le)
  have hx0 : x_rev 0 = paramX α β T := by simp [x_rev]
  have hy0 : y_rev 0 = paramY α β T := by simp [y_rev]
  have hθ0 : θ_rev 0 = paramTheta α β T := by simp [θ_rev]
  rw [hx0, hθ0] at hxT
  rw [hy0, hθ0] at hyT
  refine isFeasibleControl_mk hT (isL2Control_of_continuousOn hu_cont) ?_ ?_
  · rw [← hxT]; simp [x_rev]
  · rw [← hyT]; simp [y_rev]

private lemma paramR_lt_of_pos {α β t : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) (ht : 0 < t) :
    paramR α β t < t := by
  have hfeas := isFeasibleControl_paramU_rev_aux (α := α) (β := β) ht
  have hle : paramR α β t ≤ t := by
    rw [paramR_def, polarRadius_def]
    exact dist_le_time_of_isFeasibleControl hfeas
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [paramR_def, polarRadius_def] at heq
  obtain ⟨hae, _, _⟩ := straight_line_of_feasible_eq hfeas heq
  have hu_cont : ContinuousOn (fun s ↦ paramU α β (t - s)) (Icc 0 t) :=
    (continuousOn_paramU α β).comp (continuous_const.sub continuous_id).continuousOn
      (fun _ hs ↦ sub_nonneg.mpr hs.2)
  have heq0 := Measure.eqOn_Icc_of_ae_eq volume ht.ne hae hu_cont continuousOn_const
  let s₀ := min (t / 2) (halfPeriod α β / 2)
  have hs₀_pos : 0 < s₀ := lt_min (half_pos ht) (half_pos (halfPeriod_pos hα hβ))
  have hs₀_lt_t : s₀ < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hs₀_lt_hp : s₀ < halfPeriod α β :=
    (min_le_right _ _).trans_lt (half_lt_self (halfPeriod_pos hα hβ))
  have h0 := heq0 ⟨sub_nonneg.mpr hs₀_lt_t.le, sub_le_self t hs₀_pos.le⟩
  dsimp only at h0
  rw [sub_sub_cancel, Pi.zero_apply] at h0
  linarith [paramU_pos_on_Ioo_halfPeriod hα hβ ⟨hs₀_pos, hs₀_lt_hp⟩]

/-- Boundary counterexamples to literal Lemma 4 (, Eq. ):
at `(r_c, σ_c, t_g) = (1, 0, 1)`, `IsPolarFeasible 1 0 1` holds, yet no `(α, β) ∈ (0, ∞) × [0, π]`
can satisfy `paramR α β 1 = 1` together with either `∀ s ∈ Ioo 0 1, paramCosSigma α β s ≠ 1` or
`(1 : WithTop ℝ) ≤ paramExitTime α β` (because `β ∈ {0, π}` forces `cos Σ ≡ 1` and
`paramExitTime = 0`, while `β ∈ (0, π)` forces `paramR α β 1 < 1`). -/
theorem lemma4_endpoint_counterexamples :
    IsPolarFeasible 1 0 1 ∧
      (¬ ∃ α β : ℝ, 0 < α ∧ β ∈ Icc 0 Real.pi ∧
        (∀ s ∈ Ioo 0 1, paramCosSigma α β s ≠ 1) ∧ paramR α β 1 = 1) ∧
      (¬ ∃ α β : ℝ, 0 < α ∧ β ∈ Icc 0 Real.pi ∧
        (1 : WithTop ℝ) ≤ paramExitTime α β ∧ paramR α β 1 = 1) := by
  have hpf : IsPolarFeasible 1 0 1 := by
    rw [isPolarFeasible_iff]
    exact ⟨one_pos, ⟨le_rfl, Real.pi_pos.le⟩, one_pos, le_rfl, fun _ ↦ rfl⟩
  have hno1 : ¬ ∃ α β : ℝ, 0 < α ∧ β ∈ Icc 0 Real.pi ∧
      (∀ s ∈ Ioo 0 1, paramCosSigma α β s ≠ 1) ∧ paramR α β 1 = 1 := by
    rintro ⟨α, β, hα, hβ, hne, hR⟩
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
    · exact hne (1 / 2) ⟨by norm_num, by norm_num⟩
        (param_at_zero_obs α (by norm_num : (0 : ℝ) < 1 / 2)).2.1
    · rcases eq_or_lt_of_le hβ.2 with rfl | hβpi
      · exact hne (1 / 2) ⟨by norm_num, by norm_num⟩
          (param_at_pi_obs α (by norm_num : (0 : ℝ) < 1 / 2)).2.1
      · exact (paramR_lt_of_pos hα ⟨hβ0, hβpi⟩ one_pos).ne hR
  have hno2 : ¬ ∃ α β : ℝ, 0 < α ∧ β ∈ Icc 0 Real.pi ∧
      (1 : WithTop ℝ) ≤ paramExitTime α β ∧ paramR α β 1 = 1 := by
    rintro ⟨α, β, hα, hβ, hle, hR⟩
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
    · have h10 : ((1 : ℝ) : WithTop ℝ) ≤ ((0 : ℝ) : WithTop ℝ) :=
        hle.trans_eq (paramExitTime_endpoint_no_min α (Or.inl rfl)).2.2
      linarith [WithTop.coe_le_coe.mp h10]
    · rcases eq_or_lt_of_le hβ.2 with rfl | hβpi
      · have h10 : ((1 : ℝ) : WithTop ℝ) ≤ ((0 : ℝ) : WithTop ℝ) :=
          hle.trans_eq (paramExitTime_endpoint_no_min α (Or.inr rfl)).2.2
        linarith [WithTop.coe_le_coe.mp h10]
      · exact (paramR_lt_of_pos hα ⟨hβ0, hβpi⟩ one_pos).ne hR
  exact ⟨hpf, hno1, hno2⟩

private lemma exists_polar_of_y_pos {p_x p_y : ℝ} (hpy : 0 < p_y) :
    let α := Real.sqrt (p_x ^ 2 + p_y ^ 2)
    ∃ β ∈ Ioo 0 Real.pi, 0 < α ∧ p_x = α * Real.cos β ∧ p_y = α * Real.sin β := by
  intro α
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα2 : α ^ 2 = p_x ^ 2 + p_y ^ 2 := Real.sq_sqrt (by positivity)
  let c : ℝ := p_x / α
  have hc2 : c ^ 2 < 1 := by
    dsimp only [c]; rw [div_pow, div_lt_one (sq_pos_of_pos hα_pos)]; nlinarith [sq_pos_of_pos hpy]
  have hc_lt : -1 < c ∧ c < 1 := ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith⟩
  let β := Real.arccos c
  have hcos : Real.cos β = c := Real.cos_arccos hc_lt.1.le hc_lt.2.le
  have hβ_mem : β ∈ Ioo 0 Real.pi := by
    refine ⟨lt_of_le_of_ne (Real.arccos_nonneg c) ?_,
      lt_of_le_of_ne (Real.arccos_le_pi c) ?_⟩
    · intro h0; rw [← h0, Real.cos_zero] at hcos; linarith
    · intro hpi; rw [hpi, Real.cos_pi] at hcos; linarith
  have hsin : Real.sin β = p_y / α := by
    rw [show β = Real.arccos c from rfl, Real.sin_arccos]
    have h1mc : 1 - c ^ 2 = (p_y / α) ^ 2 := by
      dsimp only [c]; field_simp [hα_pos.ne']; linarith
    rw [h1mc, Real.sqrt_sq (div_nonneg hpy.le hα_pos.le)]
  refine ⟨β, hβ_mem, hα_pos, ?_, ?_⟩
  · rw [hcos]; dsimp only [c]; field_simp [hα_pos.ne']
  · rw [hsin]; field_simp [hα_pos.ne']

/-- Repaired Lemma 4 (, Eq. ) for a continuous optimal
trajectory with `r₀ < t_g` and positive interior `sinLookAngle`: there exist `(α, β)` with
`α > 0` and `β ∈ (0, π)` matching `(r₀, σ₀, t_g, u 0)` and staying below `paramExitTime α β`. -/
theorem lemma4_repaired_of_continuous_optimal_sin_pos {t_g x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hr : polarRadius x₀ y₀ < t_g)
    (hopt : IsOptimalControl t_g x₀ y₀ θ₀ u) (hu_cont : ContinuousOn u (Icc 0 t_g))
    (hsin_pos : ∀ t ∈ Ioo 0 t_g,
      0 < sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t)) :
    ∃ α > 0, ∃ β ∈ Ioo 0 Real.pi,
      (∀ s ∈ Ioo 0 t_g, paramCosSigma α β s ≠ 1) ∧
      ((t_g : WithTop ℝ) ≤ paramExitTime α β) ∧
      paramR α β t_g = polarRadius x₀ y₀ ∧
      paramSigma α β t_g = lookAngle x₀ y₀ θ₀ ∧
      u 0 = paramU α β t_g := by
  have htg : 0 < t_g := hopt.feasible.pos
  have huL2 : IsL2Control t_g u := hopt.feasible.l2
  obtain ⟨p_x, p_y, hext⟩ := isOptimalControl_continuous_implies_isExtremal hu_cont hopt
  let φ := -headingOf θ₀ u t_g
  let x₀' := x₀ * Real.cos φ - y₀ * Real.sin φ
  let y₀' := x₀ * Real.sin φ + y₀ * Real.cos φ
  let θ₀' := θ₀ + φ
  let p_x' := p_x * Real.cos φ - p_y * Real.sin φ
  let p_y' := p_x * Real.sin φ + p_y * Real.cos φ
  have hext' : IsExtremal t_g x₀' y₀' θ₀' p_x' p_y' u := hext.rotate φ
  have hθf' : headingOf θ₀' u t_g = 0 := by
    dsimp only [θ₀', φ]; rw [headingOf_add_const]; ring
  have hr' : polarRadius x₀' y₀' < t_g := by
    rw [show polarRadius x₀' y₀' = polarRadius x₀ y₀ from polarRadius_rotate x₀ y₀ φ]; exact hr
  have hp_ne : p_x' ≠ 0 ∨ p_y' ≠ 0 := hext'.ne_zero_of_dist_lt hr'
  have hsin_pos' : ∀ t ∈ Ioo 0 t_g,
      0 < sinLookAngle (posXOf x₀' θ₀' u t) (posYOf y₀' θ₀' u t) (headingOf θ₀' u t) := by
    intro t ht
    rw [posXOf_rotate htg.le x₀ y₀ θ₀ φ huL2 (Ioo_subset_Icc_self ht),
      posYOf_rotate htg.le x₀ y₀ θ₀ φ huL2 (Ioo_subset_Icc_self ht),
      show headingOf θ₀' u t = headingOf θ₀ u t + φ from headingOf_add_const θ₀ φ u t,
      sinLookAngle_rotate]
    exact hsin_pos t ht
  have hpy_pos : 0 < p_y' := by
    rcases lt_trichotomy p_y' 0 with hneg | hzero | hpos
    · exfalso
      let α := Real.sqrt (p_x' ^ 2 + (-p_y') ^ 2)
      obtain ⟨β', hβ', hα_pos, hpx_eq, hnpy_eq⟩ := exists_polar_of_y_pos (neg_pos.mpr hneg)
      change 0 < α at hα_pos
      change p_x' = α * Real.cos β' at hpx_eq
      change -p_y' = α * Real.sin β' at hnpy_eq
      have hpx_neg : p_x' = α * Real.cos (-β') := by rw [Real.cos_neg, hpx_eq]
      have hpy_neg : p_y' = α * Real.sin (-β') := by rw [Real.sin_neg]; linarith
      have hcorr := extremal_eq_paramTriple_rev hext' hθf' hpx_neg hpy_neg
      let s := min (t_g / 2) (halfPeriod α β' / 2)
      have hs_pos : 0 < s := lt_min (half_pos htg) (half_pos (halfPeriod_pos hα_pos hβ'))
      have hs_lt_tg : s < t_g := (min_le_left _ _).trans_lt (half_lt_self htg)
      have hsin_gt := hsin_pos' (t_g - s) ⟨sub_pos.mpr hs_lt_tg, sub_lt_self t_g hs_pos⟩
      obtain ⟨hx_eq, hy_eq, hθ_eq, _⟩ := hcorr s ⟨hs_pos.le, hs_lt_tg.le⟩
      rw [hx_eq, hy_eq, hθ_eq, ← paramSinSigma_def, paramSinSigma_neg_beta α β' hs_pos.le,
        paramSinSigma_eq_paramD_div] at hsin_gt
      have hD_pos := paramD_pos_on_Ioc_halfMidTime hα_pos hβ' ⟨hs_pos, min_le_right _ _⟩
      linarith [neg_nonpos.mpr (div_nonneg hD_pos.le (paramR_nonneg α β' s))]
    · exfalso
      have hpx_ne : p_x' ≠ 0 := hp_ne.resolve_right (not_not.mpr hzero)
      let α := |p_x'|
      have hsin_gt := hsin_pos' (t_g - t_g / 2) ⟨by linarith, by linarith⟩
      have hmid_Icc : t_g / 2 ∈ Icc 0 t_g := ⟨(half_pos htg).le, (half_lt_self htg).le⟩
      rcases lt_or_gt_of_ne hpx_ne with hpx_neg | hpx_pos
      · obtain ⟨hx_eq, hy_eq, hθ_eq, _⟩ := extremal_eq_paramTriple_rev hext' hθf'
          (by simp only [α, abs_of_neg hpx_neg, Real.cos_pi]; ring : p_x' = α * Real.cos Real.pi)
          (by simp [hzero] : p_y' = α * Real.sin Real.pi) (t_g / 2) hmid_Icc
        rw [hx_eq, hy_eq, hθ_eq, ← paramSinSigma_def,
          (param_at_pi_obs α (half_pos htg)).2.2.1] at hsin_gt
        exact lt_irrefl 0 hsin_gt
      · obtain ⟨hx_eq, hy_eq, hθ_eq, _⟩ := extremal_eq_paramTriple_rev hext' hθf'
          (by simp only [α, abs_of_pos hpx_pos, Real.cos_zero, mul_one] : p_x' = α * Real.cos 0)
          (by simp [hzero] : p_y' = α * Real.sin 0) (t_g / 2) hmid_Icc
        rw [hx_eq, hy_eq, hθ_eq, ← paramSinSigma_def,
          (param_at_zero_obs α (half_pos htg)).2.2.1] at hsin_gt
        exact lt_irrefl 0 hsin_gt
    · exact hpos
  let α := Real.sqrt (p_x' ^ 2 + p_y' ^ 2)
  obtain ⟨β, hβ, hα_pos, hpx_eq, hpy_eq⟩ := exists_polar_of_y_pos hpy_pos
  change 0 < α at hα_pos
  change p_x' = α * Real.cos β at hpx_eq
  change p_y' = α * Real.sin β at hpy_eq
  have hcorr := extremal_eq_paramTriple_rev hext' hθf' hpx_eq hpy_eq
  obtain ⟨hx_tg, hy_tg, hθ_tg, hu_tg⟩ := hcorr t_g (right_mem_Icc.mpr htg.le)
  rw [sub_self] at hx_tg hy_tg hθ_tg hu_tg
  rw [posXOf_zero] at hx_tg
  rw [posYOf_zero] at hy_tg
  rw [headingOf_zero] at hθ_tg
  have hcos_lt := (lemma1_repaired_interior_polar hr hopt hu_cont).2.1
  have hne_one : ∀ s ∈ Ioo 0 t_g, paramCosSigma α β s ≠ 1 := by
    intro s hs
    have hts_Ioo : t_g - s ∈ Ioo 0 t_g := ⟨sub_pos.mpr hs.2, sub_lt_self t_g hs.1⟩
    obtain ⟨hx_s, hy_s, hθ_s, _⟩ := hcorr s (Ioo_subset_Icc_self hs)
    have hcos_eq : paramCosSigma α β s =
        cosLookAngle (posXOf x₀ θ₀ u (t_g - s)) (posYOf y₀ θ₀ u (t_g - s))
          (headingOf θ₀ u (t_g - s)) := by
      rw [paramCosSigma_def, ← hx_s, ← hy_s, ← hθ_s,
        posXOf_rotate htg.le x₀ y₀ θ₀ φ huL2 (Ioo_subset_Icc_self hts_Ioo),
        posYOf_rotate htg.le x₀ y₀ θ₀ φ huL2 (Ioo_subset_Icc_self hts_Ioo),
        show headingOf θ₀' u (t_g - s) = headingOf θ₀ u (t_g - s) + φ from
          headingOf_add_const θ₀ φ u (t_g - s),
        cosLookAngle_rotate]
    have hlt := hcos_lt (t_g - s) hts_Ioo
    rw [← hcos_eq] at hlt
    exact (abs_lt.mp hlt).2.ne
  have hR_eq : paramR α β t_g = polarRadius x₀ y₀ := by
    rw [paramR_def, ← hx_tg, ← hy_tg, polarRadius_rotate]
  have hSigma_eq : paramSigma α β t_g = lookAngle x₀ y₀ θ₀ := by
    rw [paramSigma_def, lookAngle_def, lookAngle_def, ← hx_tg, ← hy_tg, ← hθ_tg,
      cosLookAngle_rotate]
  exact ⟨α, hα_pos, β, hβ, hne_one,
    le_paramExitTime_of_forall_ne_one htg.le (fun s hs _ ↦ hne_one s hs),
    hR_eq, hSigma_eq, hu_tg⟩

/-- Repaired Lemma 4 (, Eq. ): for every interior polar
feasible state `(r_c, σ_c, t_g)` with `IsPolarFeasible r_c σ_c t_g` and `r_c < t_g`, there
exist `α > 0` and `β ∈ (0, π)` such that `paramCosSigma α β ≠ 1` on `(0, t_g)` (and on
`(0, t_g]` with strict `t_g < paramExitTime α β` whenever `0 < σ_c`), `paramR α β t_g = r_c`,
`paramSigma α β t_g = σ_c`, and `IsOptimalInitialControl r_c σ_c t_g (paramU α β t_g)`. -/
theorem lemma4_repaired {r_c σ_c t_g : ℝ} (h : IsPolarFeasible r_c σ_c t_g) (hr_lt : r_c < t_g) :
    ∃ α > 0, ∃ β ∈ Ioo 0 Real.pi,
      (∀ s ∈ Ioo 0 t_g, paramCosSigma α β s ≠ 1) ∧
      ((t_g : WithTop ℝ) ≤ paramExitTime α β) ∧
      (0 < σ_c →
        (∀ s ∈ Ioc 0 t_g, paramCosSigma α β s ≠ 1) ∧
        (t_g : WithTop ℝ) < paramExitTime α β) ∧
      paramR α β t_g = r_c ∧
      paramSigma α β t_g = σ_c ∧
      IsOptimalInitialControl r_c σ_c t_g (paramU α β t_g) := by
  obtain ⟨u_raw, hu_raw⟩ := h.exists_isOptimalControl
  obtain ⟨p_x, p_y, hext, hopt, _⟩ := isOptimalControl_exists_extremal hu_raw
  let u : ℝ → ℝ :=
    fun t ↦ p_x * posYOf 0 (-σ_c) u_raw t - p_y * posXOf (-r_c) (-σ_c) u_raw t
  change IsExtremal t_g (-r_c) 0 (-σ_c) p_x p_y u at hext
  change IsOptimalControl t_g (-r_c) 0 (-σ_c) u at hopt
  have hr_eq : polarRadius (-r_c) 0 = r_c := polarRadius_neg_left_zero h.r_pos.le
  have hr_lt_init : polarRadius (-r_c) 0 < t_g := hr_eq.symm ▸ hr_lt
  have hcos_init := cosLookAngle_neg_left_zero h.r_pos σ_c
  have hsin_init := sinLookAngle_neg_left_zero h.r_pos σ_c
  have hlook_init := lookAngle_neg_left_zero h.r_pos h.sigma_mem
  have hpos_ex : ∃ θ₀ : ℝ, ∃ w : ℝ → ℝ,
      cosLookAngle (-r_c) 0 θ₀ = Real.cos σ_c ∧ sinLookAngle (-r_c) 0 θ₀ = Real.sin σ_c ∧
      lookAngle (-r_c) 0 θ₀ = σ_c ∧ IsOptimalControl t_g (-r_c) 0 θ₀ w ∧
      ContinuousOn w (Icc 0 t_g) ∧
      ∀ t ∈ Ioo 0 t_g,
        0 < sinLookAngle (posXOf (-r_c) θ₀ w t) (posYOf 0 θ₀ w t) (headingOf θ₀ w t) := by
    rcases (lemma1_repaired_interior_polar hr_lt_init hopt hext.cont).2.2 with hpos | hneg
    · exact ⟨-σ_c, u, hcos_init, hsin_init, hlook_init, hopt, hext.cont, hpos⟩
    · have hsin_le : Real.sin σ_c ≤ 0 := by
        by_contra! hsin_gt
        let g : ℝ → ℝ := fun t ↦
          posXOf (-r_c) (-σ_c) u t * Real.sin (headingOf (-σ_c) u t) -
            posYOf 0 (-σ_c) u t * Real.cos (headingOf (-σ_c) u t)
        have hL2 := hopt.feasible.l2
        have hg_cont : ContinuousOn g (Icc 0 t_g) :=
          ((continuousOn_posXOf h.tg_pos.le (-r_c) (-σ_c) hL2).mul
            (Real.continuous_sin.comp_continuousOn
              (continuousOn_headingOf h.tg_pos.le (-σ_c) hL2))).sub
            ((continuousOn_posYOf h.tg_pos.le 0 (-σ_c) hL2).mul
              (Real.continuous_cos.comp_continuousOn
                (continuousOn_headingOf h.tg_pos.le (-σ_c) hL2)))
        have hg0 : 0 < g 0 := by
          have h0 : g 0 / polarRadius (-r_c) 0 = Real.sin σ_c := by
            rw [← hsin_init, sinLookAngle_def]; simp [g]
          rw [hr_eq] at h0
          rw [(div_eq_iff h.r_pos.ne').mp h0]
          exact mul_pos hsin_gt h.r_pos
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
          (hg_cont 0 (left_mem_Icc.mpr h.tg_pos.le)) (g 0 / 2) (half_pos hg0)
        let t := min (δ / 2) (t_g / 2)
        have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos h.tg_pos)
        have ht_lt : t < t_g := (min_le_right _ _).trans_lt (half_lt_self h.tg_pos)
        have hgt_mem := hball ⟨ht_pos.le, ht_lt.le⟩ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ))
        rw [Real.dist_eq] at hgt_mem
        have hgt_pos : 0 < g t := by linarith [(abs_lt.mp hgt_mem).1]
        have hsin_lt := hneg t ⟨ht_pos, ht_lt⟩
        rw [sinLookAngle_def] at hsin_lt
        exact hsin_lt.not_ge (div_nonneg hgt_pos.le (polarRadius_nonneg _ _))
      have hsin0 : Real.sin σ_c = 0 :=
        le_antisymm hsin_le (Real.sin_nonneg_of_mem_Icc h.sigma_mem)
      refine ⟨σ_c, fun s ↦ -u s, ?_, ?_, ?_, ?_, hext.cont.neg, ?_⟩
      · rw [show (0 : ℝ) = -0 from neg_zero.symm, show σ_c = -(-σ_c) from (neg_neg σ_c).symm,
          cosLookAngle_neg, neg_neg, hcos_init]
      · rw [show (0 : ℝ) = -0 from neg_zero.symm, show σ_c = -(-σ_c) from (neg_neg σ_c).symm,
          sinLookAngle_neg, neg_neg, hsin_init, hsin0, neg_zero]
      · rw [show (0 : ℝ) = -0 from neg_zero.symm, show σ_c = -(-σ_c) from (neg_neg σ_c).symm,
          lookAngle_neg, neg_neg, hlook_init]
      · simpa only [neg_zero, neg_neg] using isOptimalControl_neg_iff.mpr hopt
      · intro t ht
        rw [show (0 : ℝ) = -0 from neg_zero.symm, show σ_c = -(-σ_c) from (neg_neg σ_c).symm,
          posXOf_neg, posYOf_neg, headingOf_neg, sinLookAngle_neg]
        linarith [hneg t ht]
  obtain ⟨θ₀, w, hcos_w, hsin_w, hlook_w, hopt_w, hcont_w, hsin_w_pos⟩ := hpos_ex
  obtain ⟨α, hα, β, hβ, hIoo, hexit_le, hR, hSigma, hw0⟩ :=
    lemma4_repaired_of_continuous_optimal_sin_pos hr_lt_init hopt_w hcont_w hsin_w_pos
  rw [hr_eq] at hR; rw [hlook_w] at hSigma
  refine ⟨α, hα, β, hβ, hIoo, hexit_le, fun hσ_pos ↦ ?_, hR, hSigma, ?_⟩
  · have hcos_lt : Real.cos σ_c < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ h.sigma_mem hσ_pos
    have hcos_tg : paramCosSigma α β t_g = Real.cos σ_c := by
      have hb := abs_le.mp (abs_cosLookAngle_le_one (paramX α β t_g) (paramY α β t_g)
        (paramTheta α β t_g))
      rw [← paramCosSigma_def] at hb
      rw [← hSigma, paramSigma_eq_arccos, Real.cos_arccos hb.1 hb.2]
    have hIoc : ∀ s ∈ Ioc 0 t_g, paramCosSigma α β s ≠ 1 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rw [hcos_tg]; exact hcos_lt.ne
      · exact hIoo s ⟨hs.1, hlt⟩
    exact ⟨hIoc, lt_paramExitTime_of_forall_ne_one_Ioc_of_pos h.tg_pos (hR.symm ▸ h.r_pos)
      fun s hs _ ↦ hIoc s hs⟩
  · exact isOptimalInitialControl_mk hr_eq hcos_w hsin_w hopt_w hcont_w hw0

end Papers.arxiv_2201_02021
