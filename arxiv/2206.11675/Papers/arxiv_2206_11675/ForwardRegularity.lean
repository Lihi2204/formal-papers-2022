module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.ForwardProblem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Joint $C^1$ Regularity of Forward RTE Integral Solutions

This module establishes the joint $C^1$ regularity (`ContDiffOn ℝ 1`) away from the point-source
singularity $\{\mathbf{x} = \mathbf{x}_\alpha\}$ for any continuous solution
$u \in C(\overline{D^{n+1}} \times [-d, d])$ of the forward radiative transport integral equation
`(2.25)`, via differentiation of Picard iterates `(2.31)` under a weighted Bielecki norm.

## Main declarations

* `contDiffOn_of_eq_rteIntegralRHS`: any continuous solution of `u = rteIntegralRHS ... u` on
  `rteSlab n b ×ˢ Set.Icc (-d) d` belongs to `ContDiffOn ℝ 1` on
  `{q ∈ rteSlab n b ×ˢ Set.Icc (-d) d | q.1 ≠ rteSourcePoint n q.2}`.

## Source correspondence

* `arXiv:2206.11675v1`, Section 2, `(2.29)`--`(2.33)`: `contDiffOn_of_eq_rteIntegralRHS`.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_11675

open Filter MeasureTheory Metric Set intervalIntegral
open scoped Topology Interval RealInnerProductSpace

/-! ### Section 1: Convex Parametric Integrals and Vanishing-Product Derivatives -/

private lemma exists_uniform_ball_on_Icc
    {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]
    {S : Set E} {c e : ℝ} (hce : c ≤ e) {F : E → ℝ → H}
    (hF_cont : ContinuousOn (Function.uncurry F) (S ×ˢ Set.Icc c e))
    {q : E} (hq : q ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ S, dist p q < δ → ∀ β ∈ Set.Icc c e, ‖F p β - F q β‖ ≤ ε := by
  classical
  have hcov : ∀ β : ℝ, ∃ δ > 0, β ∈ Set.Icc c e →
      ∀ p ∈ S, ∀ β' ∈ Set.Icc c e, dist p q < δ → dist β' β < δ →
        ‖F p β' - F q β‖ < ε / 2 := fun β ↦ by
    by_cases hβ : β ∈ Set.Icc c e
    · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
        (hF_cont (q, β) ⟨hq, hβ⟩) (ε / 2) (half_pos hε)
      refine ⟨δ, hδ_pos, fun _ p hp β' hβ' hdp hdβ ↦ ?_⟩
      have hball : (p, β') ∈ Metric.ball (q, β) δ :=
        Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt hdp hdβ)
      simpa [Function.uncurry, dist_eq_norm] using hδ ⟨hp, hβ'⟩ hball
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hβ⟩
  choose δ hδ_pos hδ_spec using hcov
  obtain ⟨t, ht_sub, ht_cov⟩ := isCompact_Icc.elim_nhds_subcover (fun β ↦ Metric.ball β (δ β))
    fun β _ ↦ Metric.ball_mem_nhds β (hδ_pos β)
  have ht_ne : t.Nonempty := by
    obtain ⟨β, hβt, _⟩ := mem_iUnion₂.mp (ht_cov ⟨le_rfl, hce⟩)
    exact ⟨β, hβt⟩
  refine ⟨t.inf' ht_ne δ, (Finset.lt_inf'_iff ht_ne).mpr fun β _ ↦ hδ_pos β,
    fun p hp hdp β' hβ' ↦ ?_⟩
  obtain ⟨β, hβt, hβ'ball⟩ := mem_iUnion₂.mp (ht_cov hβ')
  have h1 := hδ_spec β (ht_sub β hβt) p hp β' hβ' (hdp.trans_le (Finset.inf'_le _ hβt)) hβ'ball
  have h2 := hδ_spec β (ht_sub β hβt) q hq β' hβ' ((dist_self q).symm ▸ hδ_pos β) hβ'ball
  calc ‖F p β' - F q β'‖
      = ‖(F p β' - F q β) - (F q β' - F q β)‖ := by congr 1; abel
    _ ≤ ‖F p β' - F q β‖ + ‖F q β' - F q β‖ := norm_sub_le _ _
    _ ≤ ε := by linarith

private lemma continuousOn_parametric_intervalIntegral
    {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {c e : ℝ} (hce : c ≤ e) {F : E → ℝ → G}
    (hF_cont : ContinuousOn (Function.uncurry F) (S ×ˢ Set.Icc c e)) :
    ContinuousOn (fun p ↦ ∫ β in c..e, F p β) S := by
  intro q hq; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let M : ℝ := |e - c| + 1; have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_uniform_ball_on_Icc hce hF_cont hq (div_pos hε hM_pos)
  refine ⟨δ, hδ_pos, fun p hp hdp ↦ ?_⟩
  have hInt : ∀ x ∈ S, IntervalIntegrable (F x) volume c e := fun x hx ↦
    (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun β (hβ : β ∈ Set.Icc c e) ↦ ⟨hx, hβ⟩).intervalIntegrable_of_Icc hce
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hInt p hp) (hInt q hq)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := e) (C := ε / M)
    fun β hβ ↦ hδ p hp hdp β (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hce ▸ hβ))).trans_lt ?_
  calc (ε / M) * |e - c| < (ε / M) * M :=
      mul_lt_mul_of_pos_left (by dsimp [M]; linarith) (div_pos hε hM_pos)
    _ = ε := by field_simp

private lemma hasFDerivWithinAt_parametric_intervalIntegral
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {S : Set E} (hS : Convex ℝ S) {c e : ℝ} (hce : c ≤ e)
    {F : E → ℝ → G} {F' : E → ℝ → (E →L[ℝ] G)}
    (hF_cont : ContinuousOn (Function.uncurry F) (S ×ˢ Set.Icc c e))
    (hF'_cont : ContinuousOn (Function.uncurry F') (S ×ˢ Set.Icc c e))
    (hderiv : ∀ p ∈ S, ∀ β ∈ Set.Icc c e, HasFDerivWithinAt (fun x ↦ F x β) (F' p β) S p) :
    ∀ q ∈ S, HasFDerivWithinAt (fun p ↦ ∫ β in c..e, F p β) (∫ β in c..e, F' q β) S q := by
  intro q hq; rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let M : ℝ := |e - c| + 1; have hM_pos : 0 < M := by positivity
  let ε' : ℝ := ε / M; have hε'_pos : 0 < ε' := div_pos hε hM_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_uniform_ball_on_Icc hce hF'_cont hq hε'_pos
  refine ⟨δ, hδ_pos, fun p hp hdp ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, abs_norm]
  have hmv : ∀ β ∈ Set.Icc c e, ‖F p β - F q β - F' q β (p - q)‖ ≤ ε' * ‖p - q‖ := fun β hβ ↦
    (hS.inter (convex_ball q δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun x (hx : x ∈ S ∩ Metric.ball q δ) ↦ (hderiv x hx.1 β hβ).mono Set.inter_subset_left)
      (fun x (hx : x ∈ S ∩ Metric.ball q δ) ↦ hδ x hx.1 hx.2 β hβ)
      ⟨hq, Metric.mem_ball_self hδ_pos⟩ ⟨hp, hdp⟩
  have hIntF : ∀ x ∈ S, IntervalIntegrable (F x) volume c e := fun x hx ↦
    (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun β (hβ : β ∈ Set.Icc c e) ↦ ⟨hx, hβ⟩).intervalIntegrable_of_Icc hce
  have hF'q_cont : ContinuousOn (F' q) (Set.Icc c e) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun β (hβ : β ∈ Set.Icc c e) ↦ ⟨hq, hβ⟩
  have hIntF' : IntervalIntegrable (F' q) volume c e := hF'q_cont.intervalIntegrable_of_Icc hce
  have hIntApp : IntervalIntegrable (fun β ↦ F' q β (p - q)) volume c e :=
    ((ContinuousLinearMap.apply ℝ G (p - q)).continuous.comp_continuousOn
      hF'q_cont).intervalIntegrable_of_Icc hce
  have h_eq : (∫ β in c..e, F p β) - (∫ β in c..e, F q β) - (∫ β in c..e, F' q β) (p - q) =
      ∫ β in c..e, (F p β - F q β - F' q β (p - q)) := by
    have hcomm : (∫ β in c..e, F' q β) (p - q) = ∫ β in c..e, F' q β (p - q) :=
      ((ContinuousLinearMap.apply ℝ G (p - q)).intervalIntegral_comp_comm hIntF').symm
    rw [hcomm, ← intervalIntegral.integral_sub (hIntF p hp) (hIntF q hq),
      ← intervalIntegral.integral_sub ((hIntF p hp).sub (hIntF q hq)) hIntApp]
  rw [h_eq]
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := e)
    (C := ε' * ‖p - q‖) fun β hβ ↦ hmv β (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hce ▸ hβ))
  by_cases hpq : ‖p - q‖ = 0
  · simp [hpq, hε]
  · have hpq_pos : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpq)
    calc ‖p - q‖⁻¹ * ‖∫ β in c..e, (F p β - F q β - F' q β (p - q))‖
        ≤ ‖p - q‖⁻¹ * (ε' * ‖p - q‖ * |e - c|) :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hpq_pos.le)
      _ = ε' * |e - c| := by field_simp [hpq_pos.ne']
      _ < ε' * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) hε'_pos
      _ = ε := by dsimp [ε']; field_simp

private lemma notMem_rtePrism_mem_closure_compl {n : ℕ} {A a b : ℝ}
    {r : EuclideanSpace ℝ (Fin (n + 1))} (hr : r ∉ rtePrism n A a b) :
    r ∈ closure (rteClosedPrism n A a b)ᶜ := by
  classical
  let e : Fin (n + 1) → ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun k s ↦
    WithLp.toLp 2 fun j ↦ if j = k then s else 0
  have he_self : ∀ k s, e k s k = s := fun k s ↦ by simp [e]
  have hdir : ∃ v : EuclideanSpace ℝ (Fin (n + 1)), ∀ m : ℕ,
      r + (1 / ((m : ℝ) + 1)) • v ∉ rteClosedPrism n A a b := by
    have hpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun _ ↦ by positivity
    by_cases h1 : ∃ i : Fin n, A ≤ r i.castSucc
    · obtain ⟨i, hi⟩ := h1; refine ⟨e i.castSucc 1, fun m hm ↦ ?_⟩
      have hc := (mem_rteClosedPrism.mp hm).1 i; have := hpos m
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he_self, mul_one, Set.mem_Icc] at hc
      linarith
    · by_cases h2 : ∃ i : Fin n, r i.castSucc ≤ -A
      · obtain ⟨i, hi⟩ := h2; refine ⟨e i.castSucc (-1), fun m hm ↦ ?_⟩
        have hc := (mem_rteClosedPrism.mp hm).1 i; have := hpos m
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he_self, mul_neg, mul_one,
          Set.mem_Icc] at hc; linarith
      · by_cases h3 : b ≤ r (Fin.last n)
        · refine ⟨e (Fin.last n) 1, fun m hm ↦ ?_⟩
          have hc := (mem_rteClosedPrism.mp hm).2; have := hpos m
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he_self, mul_one,
            Set.mem_Icc] at hc; linarith
        · refine ⟨e (Fin.last n) (-1), fun m hm ↦ ?_⟩
          have h4 : r (Fin.last n) ≤ a := by
            by_contra hlt; exact hr <| mem_rtePrism.mpr ⟨fun i ↦
              ⟨not_le.mp fun h ↦ h2 ⟨i, h⟩, not_le.mp fun h ↦ h1 ⟨i, h⟩⟩,
              ⟨not_le.mp hlt, not_le.mp h3⟩⟩
          have hc := (mem_rteClosedPrism.mp hm).2; have := hpos m
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he_self, mul_neg, mul_one,
            Set.mem_Icc] at hc; linarith
  obtain ⟨v, hv⟩ := hdir
  exact mem_closure_of_tendsto
    (by
      simpa using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v))
    (Eventually.of_forall hv)

private lemma fderiv_eq_zero_of_notMem_rtePrism {n : ℕ} {A a b : ℝ}
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {r : EuclideanSpace ℝ (Fin (n + 1))} (hr : r ∉ rtePrism n A a b) :
    fderiv ℝ μs r = 0 := by
  have hopen : IsOpen (rteClosedPrism n A a b)ᶜ := (isClosed_rteClosedPrism n A a b).isOpen_compl
  have hzero : ∀ z ∈ (rteClosedPrism n A a b)ᶜ, fderiv ℝ μs z = 0 := fun z hz ↦ by
    have hcongr : μs =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem (hopen.mem_nhds hz)
      fun w hw ↦ hμs0 w fun h ↦ hw (rtePrism_subset_rteClosedPrism n A a b h)
    simpa [fderiv_const] using hcongr.fderiv_eq
  exact (isClosed_singleton.preimage (hμs_cd.continuous_fderiv (by simp))).closure_subset_iff.mpr
    hzero (notMem_rtePrism_mem_closure_compl hr)

private lemma hasFDerivWithinAt_mul_vanishing_outside_rtePrism
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ} {A a b : ℝ}
    {S : Set P} {r : P → EuclideanSpace ℝ (Fin (n + 1))}
    {r' : P → P →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hr_deriv : ∀ p ∈ S, HasFDerivWithinAt r (r' p) S p)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {H : P → ℝ} {H' : P → P →L[ℝ] ℝ} {M_H : ℝ}
    (hH_bound : ∀ p ∈ S, r p ∈ rtePrism n A a b → |H p| ≤ M_H)
    (hH_deriv : ∀ p ∈ S, r p ∈ rtePrism n A a b → HasFDerivWithinAt H (H' p) S p)
    {p : P} (hp : p ∈ S) :
    HasFDerivWithinAt (fun x ↦ μs (r x) * H x)
      (@ite _ (r p ∈ rtePrism n A a b) (Classical.propDecidable _)
        (H p • ((fderiv ℝ μs (r p)).comp (r' p)) + μs (r p) • H' p) 0) S p := by
  classical
  have hμs_at : HasFDerivAt μs (fderiv ℝ μs (r p)) (r p) :=
    ((hμs_cd.differentiable (by simp)) (r p)).hasFDerivAt
  by_cases hrp : r p ∈ rtePrism n A a b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrp h]
    have hmul := (hμs_at.comp_hasFDerivWithinAt p (hr_deriv p hp)).mul (hH_deriv p hp hrp)
    rw [add_comm ((μs ∘ r) p • H' p)] at hmul; exact hmul
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrp]
    have hμs_comp : HasFDerivWithinAt (fun x ↦ μs (r x)) (0 : P →L[ℝ] ℝ) S p := by
      simpa [fderiv_eq_zero_of_notMem_rtePrism hμs_cd hμs0 hrp, Function.comp_def] using
        hμs_at.comp_hasFDerivWithinAt p (hr_deriv p hp)
    have h_o : (fun x ↦ μs (r x)) =o[𝓝[S] p] fun x ↦ x - p := by
      simpa [hμs0 (r p) hrp] using hμs_comp.isLittleO
    rw [hasFDerivWithinAt_iff_isLittleO]
    have hprod_o : (fun x ↦ μs (r x) * H x) =o[𝓝[S] p] fun x ↦ x - p := by
      refine Asymptotics.IsBigO.trans_isLittleO
        (Asymptotics.isBigO_iff.mpr ⟨max 0 M_H, ?_⟩) h_o
      filter_upwards [self_mem_nhdsWithin] with x hx
      by_cases hrx : r x ∈ rtePrism n A a b
      · rw [Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hH_bound x hx hrx).trans (le_max_right _ _))
          (abs_nonneg _)
      · simp [hμs0 (r x) hrx]
    simpa [hμs0 (r p) hrp] using hprod_o

private lemma continuousOn_mul_vanishing_outside_rtePrism
    {Q P : Type*} [NormedAddCommGroup Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ} {A a b : ℝ}
    {S : Set Q} {r : Q → EuclideanSpace ℝ (Fin (n + 1))}
    {r' : Q → P →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hr_cont : ContinuousOn r S) (hr'_cont : ContinuousOn r' S)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {H : Q → ℝ} {H' : Q → P →L[ℝ] ℝ} {M_H M_H' : ℝ}
    (hH_cont : ContinuousOn H (S ∩ r ⁻¹' rtePrism n A a b))
    (hH'_cont : ContinuousOn H' (S ∩ r ⁻¹' rtePrism n A a b))
    (hH_bound : ∀ z ∈ S, r z ∈ rtePrism n A a b → |H z| ≤ M_H)
    (hH'_bound : ∀ z ∈ S, r z ∈ rtePrism n A a b → ‖H' z‖ ≤ M_H') :
    ContinuousOn (fun z ↦
      @ite _ (r z ∈ rtePrism n A a b) (Classical.propDecidable _)
        (H z • ((fderiv ℝ μs (r z)).comp (r' z)) + μs (r z) • H' z) 0) S := by
  classical
  intro z₀ hz₀
  let G : Q → P →L[ℝ] ℝ := fun z ↦
    @ite _ (r z ∈ rtePrism n A a b) (Classical.propDecidable _)
      (H z • ((fderiv ℝ μs (r z)).comp (r' z)) + μs (r z) • H' z) 0
  let S_in : Set Q := S ∩ r ⁻¹' rtePrism n A a b
  change ContinuousWithinAt G S z₀
  by_cases hrz : r z₀ ∈ rtePrism n A a b
  · have hnhds : S_in ∈ 𝓝[S] z₀ := inter_mem self_mem_nhdsWithin
      ((hr_cont z₀ hz₀).preimage_mem_nhdsWithin ((isOpen_rtePrism n A a b).mem_nhds hrz))
    have hfd_c : ContinuousOn (fun z ↦ fderiv ℝ μs (r z)) S_in :=
      (hμs_cd.continuous_fderiv (by simp)).comp_continuousOn (hr_cont.mono Set.inter_subset_left)
    have hcont_sub : ContinuousWithinAt
        (fun z ↦ H z • ((fderiv ℝ μs (r z)).comp (r' z)) + μs (r z) • H' z) S_in z₀ :=
      ((hH_cont z₀ ⟨hz₀, hrz⟩).smul
        ((hfd_c z₀ ⟨hz₀, hrz⟩).clm_comp ((hr'_cont z₀ hz₀).mono Set.inter_subset_left))).add
        (((hμs_cd.continuous.comp_continuousOn
          (hr_cont.mono Set.inter_subset_left)) z₀ ⟨hz₀, hrz⟩).smul (hH'_cont z₀ ⟨hz₀, hrz⟩))
    exact (hcont_sub.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun z hz ↦ by
        dsimp [G]; exact ite_eq_left_iff.mpr fun h ↦ absurd hz.2 h)
      (by dsimp [G]; exact ite_eq_left_iff.mpr fun h ↦ absurd hrz h)
  · have hG0 : G z₀ = 0 := by dsimp [G]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hrz
    rw [ContinuousWithinAt, hG0, tendsto_zero_iff_norm_tendsto_zero]
    let B : Q → ℝ := fun z ↦
      max 0 M_H * ‖fderiv ℝ μs (r z)‖ * ‖r' z‖ + |μs (r z)| * max 0 M_H'
    have hB_tend : Tendsto B (𝓝[S] z₀) (𝓝 0) := by
      have hfd_t : Tendsto (fun z ↦ ‖fderiv ℝ μs (r z)‖) (𝓝[S] z₀) (𝓝 0) := by
        simpa [fderiv_eq_zero_of_notMem_rtePrism hμs_cd hμs0 hrz] using
          ((hμs_cd.continuous_fderiv (by simp)).continuousAt.tendsto.comp (hr_cont z₀ hz₀)).norm
      have hm_t : Tendsto (fun z ↦ |μs (r z)|) (𝓝[S] z₀) (𝓝 0) := by
        simpa [hμs0 (r z₀) hrz] using
          (hμs_cd.continuous.continuousAt.tendsto.comp (hr_cont z₀ hz₀)).abs
      simpa using ((tendsto_const_nhds.mul hfd_t).mul (hr'_cont z₀ hz₀).norm).add
        (hm_t.mul tendsto_const_nhds)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB_tend
    filter_upwards [self_mem_nhdsWithin] with z hz
    by_cases hrz' : r z ∈ rtePrism n A a b
    · simp only [G, ite_eq_left_iff.mpr fun h ↦ absurd hrz' h]
      calc ‖H z • ((fderiv ℝ μs (r z)).comp (r' z)) + μs (r z) • H' z‖
          ≤ |H z| * ‖(fderiv ℝ μs (r z)).comp (r' z)‖ + |μs (r z)| * ‖H' z‖ :=
            (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
        _ ≤ max 0 M_H * (‖fderiv ℝ μs (r z)‖ * ‖r' z‖) + |μs (r z)| * max 0 M_H' :=
            add_le_add (mul_le_mul ((hH_bound z hz hrz').trans (le_max_right _ _))
              (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (le_max_left _ _))
              (mul_le_mul_of_nonneg_left ((hH'_bound z hz hrz').trans (le_max_right _ _))
                (abs_nonneg _))
        _ = B z := by ring
    · simp only [G, ite_eq_right_iff.mpr fun h ↦ absurd h hrz', norm_zero]; dsimp [B]; positivity

private lemma uniqueDiffOn_rteClosedPrism_prod_Icc {n : ℕ} {A a b d : ℝ}
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) :
    UniqueDiffOn ℝ (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) := by
  have hconv_prism : Convex ℝ (rteClosedPrism n A a b) := fun x hx y hy u v hu hv huv ↦
    mem_rteClosedPrism.mpr ⟨fun i ↦ by
      have hxi := (mem_rteClosedPrism.mp hx).1 i; have hyi := (mem_rteClosedPrism.mp hy).1 i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
      exact ⟨by nlinarith [hxi.1, hyi.1,
          show u * (-A) + v * (-A) = -A by linear_combination -A * huv],
        by nlinarith [hxi.2, hyi.2,
          show u * A + v * A = A by linear_combination A * huv]⟩, by
      have hxL := (mem_rteClosedPrism.mp hx).2; have hyL := (mem_rteClosedPrism.mp hy).2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
      exact ⟨by nlinarith [hxL.1, hyL.1, show u * a + v * a = a by linear_combination a * huv],
        by nlinarith [hxL.2, hyL.2, show u * b + v * b = b by linear_combination b * huv]⟩⟩
  refine uniqueDiffOn_convex (hconv_prism.prod ((convex_Icc (-d) d).prod (convex_Icc (-d) d)))
    ⟨(WithLp.toLp 2 (Fin.lastCases ((a + b) / 2) fun _ : Fin n ↦ (0 : ℝ)), 0, 0), ?_⟩
  refine interior_maximal (Set.prod_mono (rtePrism_subset_rteClosedPrism n A a b)
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
    ((isOpen_rtePrism n A a b).prod (isOpen_Ioo.prod isOpen_Ioo))
    ⟨mem_rtePrism.mpr ⟨fun _ ↦ by
      simp only [Set.mem_Ioo, Fin.lastCases_castSucc]; exact ⟨by linarith, hA⟩,
      by simp only [Set.mem_Ioo, Fin.lastCases_last]; constructor <;> linarith⟩,
      ⟨by linarith, hd⟩, ⟨by linarith, hd⟩⟩

/-! ### Section 2: Box Volterra Picard Differentiation on `[a, b] × [-X, X]^n × [-d, d]` -/

private abbrev BoxE (n : ℕ) := ℝ × (Fin n → ℝ) × ℝ

private def BoxSet (n : ℕ) (a b X d : ℝ) : Set (BoxE n) :=
  Set.Icc a b ×ˢ ((Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-X) X) ×ˢ Set.Icc (-d) d)

private lemma convex_boxSet {n : ℕ} {a b X d : ℝ} : Convex ℝ (BoxSet n a b X d) :=
  (convex_Icc a b).prod ((convex_pi fun _ _ ↦ convex_Icc (-X) X).prod (convex_Icc (-d) d))

private lemma isCompact_boxSet {n : ℕ} {a b X d : ℝ} : IsCompact (BoxSet n a b X d) :=
  isCompact_Icc.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc)

private lemma nonempty_boxSet {n : ℕ} {a b X d : ℝ} (hab : a ≤ b) (hX : 0 ≤ X) (hd : 0 ≤ d) :
    (BoxSet n a b X d).Nonempty :=
  ⟨(a, fun _ ↦ 0, 0), ⟨le_rfl, hab⟩, fun _ _ ↦ ⟨neg_nonpos.mpr hX, hX⟩, ⟨neg_nonpos.mpr hd, hd⟩⟩

private def boxJoinCLM (n : ℕ) : BoxE n →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ WithLp.toLp 2 (Fin.lastCases q.1 q.2.1)
      map_add' := fun _ _ ↦ by ext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp
      map_smul' := fun _ _ ↦ by ext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp }

@[simp] private lemma boxJoinCLM_last {n : ℕ} (q : BoxE n) :
    boxJoinCLM n q (Fin.last n) = q.1 := by simp [boxJoinCLM]

@[simp] private lemma boxJoinCLM_castSucc {n : ℕ} (q : BoxE n) (i : Fin n) :
    boxJoinCLM n q i.castSucc = q.2.1 i := by simp [boxJoinCLM]

private def boxSplitCLM (n : ℕ) : (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) →L[ℝ] BoxE n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ (q.1 (Fin.last n), fun i : Fin n ↦ q.1 i.castSucc, q.2)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }

private lemma boxJoinCLM_boxSplitCLM {n : ℕ} (q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    boxJoinCLM n (boxSplitCLM n q) = q.1 := by
  ext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp [boxSplitCLM]

private def boxProjCLM (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] BoxE n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (0, fun i : Fin n ↦ z i.castSucc, 0)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }

private def boxSrcPointCLM (n : ℕ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := rteSourcePoint n
      map_add' := fun _ _ ↦ by ext k; simp [rteSourcePoint_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by ext k; simp [rteSourcePoint_apply] }

private lemma coe_boxSrcPointCLM (n : ℕ) : ⇑(boxSrcPointCLM n) = rteSourcePoint n := rfl

private def boxRay (n : ℕ) (a : ℝ) (q : BoxE n) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  rteRayPoint n (boxJoinCLM n q) q.2.2 ((a + t * (q.1 - a)) / q.1)

private lemma boxRay_last {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {q : BoxE n} (hq : q.1 ≠ 0) (t : ℝ) :
    boxRay n a q t (Fin.last n) = a + t * (q.1 - a) := by
  rw [boxRay, rteRayPoint_last hn, boxJoinCLM_last, div_mul_cancel₀ _ hq]

private def boxNext (n : ℕ) (a : ℝ) (q : BoxE n) (t β : ℝ) : BoxE n :=
  (a + t * (q.1 - a), fun i : Fin n ↦ boxRay n a q t i.castSucc, β)

private lemma boxNext_mem_boxSet {n : ℕ} {a b X d : ℝ} (ha : 0 < a) (hdX : d ≤ X)
    {q : BoxE n} (hq : q ∈ BoxSet n a b X d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {β : ℝ} (hβ : β ∈ Set.Icc (-d) d) : boxNext n a q t β ∈ BoxSet n a b X d := by
  have hy_pos : 0 < q.1 := ha.trans_le hq.1.1
  have hz_mem : a + t * (q.1 - a) ∈ Set.Icc a b :=
    ⟨by nlinarith [ht.1, hq.1.1], by nlinarith [ht.2, hq.1.1, hq.1.2]⟩
  have hs_mem : (a + t * (q.1 - a)) / q.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (ha.le.trans hz_mem.1) hy_pos.le,
      (div_le_one hy_pos).mpr (by nlinarith [ht.2, hq.1.1])⟩
  refine ⟨hz_mem, fun i _ ↦ ?_, hβ⟩
  have hxi := hq.2.1 i (Set.mem_univ i); have hα := hq.2.2
  have hsrc : rteSourcePoint n q.2.2 i.castSucc ∈ Set.Icc (-X) X := by
    rw [rteSourcePoint_apply]; split_ifs
    · exact ⟨(neg_le_neg hdX).trans hα.1, hα.2.trans hdX⟩
    · exact ⟨by linarith [hdX, hα.1, hα.2], by linarith [hdX, hα.1, hα.2]⟩
  dsimp only [boxNext, boxRay]
  rw [rteRayPoint_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    boxJoinCLM_castSucc]
  exact ⟨by nlinarith [hs_mem.1, hs_mem.2, hsrc.1, hxi.1],
    by nlinarith [hs_mem.1, hs_mem.2, hsrc.2, hxi.2]⟩

private def boxRayFDeriv (n : ℕ) (a : ℝ) (q : BoxE n) (t : ℝ) :
    BoxE n →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (fderiv ℝ (fun p : BoxE n × ℝ ↦ boxRay n a p.1 p.2) (q, t)).comp
    (ContinuousLinearMap.inl ℝ (BoxE n) ℝ)

private lemma contDiffOn_boxRay {n : ℕ} (a : ℝ) :
    ContDiffOn ℝ (2 : ℕ∞) (fun p : BoxE n × ℝ ↦ boxRay n a p.1 p.2)
      {p : BoxE n × ℝ | 0 < p.1.1} := by
  have hsrc : ContDiff ℝ (2 : ℕ∞) (fun p : BoxE n × ℝ ↦ rteSourcePoint n p.1.2.2) :=
    coe_boxSrcPointCLM n ▸ (boxSrcPointCLM n).contDiff.comp
      ((contDiff_snd.comp contDiff_snd).comp contDiff_fst)
  have hjoin : ContDiff ℝ (2 : ℕ∞) (fun p : BoxE n × ℝ ↦ boxJoinCLM n p.1) :=
    (boxJoinCLM n).contDiff.comp contDiff_fst
  have hs : ContDiffOn ℝ (2 : ℕ∞) (fun p : BoxE n × ℝ ↦ (a + p.2 * (p.1.1 - a)) / p.1.1)
      {p : BoxE n × ℝ | 0 < p.1.1} :=
    (contDiff_const.add (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).sub
      contDiff_const))).contDiffOn.div (contDiff_fst.comp contDiff_fst).contDiffOn
      fun _ hp ↦ ne_of_gt hp
  have heq : (fun p : BoxE n × ℝ ↦ boxRay n a p.1 p.2) = fun p ↦ rteSourcePoint n p.1.2.2 +
      ((a + p.2 * (p.1.1 - a)) / p.1.1) • (boxJoinCLM n p.1 - rteSourcePoint n p.1.2.2) := by
    ext p k; simp [boxRay, rteRayPoint_def]
  exact heq ▸ hsrc.contDiffOn.add (hs.smul (hjoin.contDiffOn.sub hsrc.contDiffOn))

private lemma hasFDerivAt_partial_fst_of_contDiffOn {P R G : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set (P × R)} (hU : IsOpen U) {f : P → R → G}
    (hf : ContDiffOn ℝ (2 : ℕ∞) (fun p : P × R ↦ f p.1 p.2) U) {p : P} {t : R} (hp : (p, t) ∈ U) :
    HasFDerivAt (fun x ↦ f x t)
      ((fderiv ℝ (fun z : P × R ↦ f z.1 z.2) (p, t)).comp (ContinuousLinearMap.inl ℝ P R)) p := by
  have hfd := (((hf (p, t) hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have heq : (fun x : P ↦ (x, t)) = fun x ↦ ContinuousLinearMap.inl ℝ P R x + (0, t) := by
    ext <;> simp
  exact hfd.comp p (heq ▸ (ContinuousLinearMap.inl ℝ P R).hasFDerivAt.add_const (0, t))

private lemma continuousOn_partial_fst_of_contDiffOn {P R G : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set (P × R)} (hU : IsOpen U) {f : P → R → G}
    (hf : ContDiffOn ℝ (2 : ℕ∞) (fun p : P × R ↦ f p.1 p.2) U) :
    ContinuousOn (fun z : P × R ↦
      (fderiv ℝ (fun w : P × R ↦ f w.1 w.2) z).comp (ContinuousLinearMap.inl ℝ P R)) U :=
  ((hf.continuousOn_fderivWithin hU.uniqueDiffOn (by simp)).congr fun z hz ↦
    (fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hz)
      (((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).symm).clm_comp
    continuousOn_const

private lemma hasFDerivAt_boxRay {n : ℕ} {a : ℝ} {q : BoxE n} (hq : 0 < q.1) (t : ℝ) :
    HasFDerivAt (fun p ↦ boxRay n a p t) (boxRayFDeriv n a q t) q :=
  hasFDerivAt_partial_fst_of_contDiffOn (isOpen_lt continuous_const
    (continuous_fst.comp continuous_fst)) (contDiffOn_boxRay (n := n) a) hq

private lemma continuousOn_boxRayFDeriv {n : ℕ} (a : ℝ) :
    ContinuousOn (fun p : BoxE n × ℝ ↦ boxRayFDeriv n a p.1 p.2) {p : BoxE n × ℝ | 0 < p.1.1} :=
  continuousOn_partial_fst_of_contDiffOn (isOpen_lt continuous_const
    (continuous_fst.comp continuous_fst)) (contDiffOn_boxRay (n := n) a)

private def boxNextFDeriv (n : ℕ) (a : ℝ) (q : BoxE n) (t : ℝ) : BoxE n →L[ℝ] BoxE n :=
  ((ContinuousLinearMap.inl ℝ ℝ ((Fin n → ℝ) × ℝ)).comp
      (t • ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × ℝ))) +
    (boxProjCLM n).comp (boxRayFDeriv n a q t)

private lemma hasFDerivAt_boxNext {n : ℕ} {a : ℝ} {q : BoxE n} (hq : 0 < q.1) (t β : ℝ) :
    HasFDerivAt (fun p ↦ boxNext n a p t β) (boxNextFDeriv n a q t) q := by
  have heq : (fun p : BoxE n ↦ boxNext n a p t β) = fun p ↦
      (ContinuousLinearMap.inl ℝ ℝ ((Fin n → ℝ) × ℝ) (a + t * (p.1 - a)) + (0, 0, β)) +
        boxProjCLM n (boxRay n a p t) := by ext p <;> simp [boxNext, boxProjCLM]
  have hlin : HasFDerivAt (fun p : BoxE n ↦ a + t * (p.1 - a))
      (t • ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × ℝ)) q := by
    simpa using (((ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × ℝ)).hasFDerivAt.sub_const
      a).const_smul t).const_add a
  exact heq ▸ ((((ContinuousLinearMap.inl ℝ ℝ ((Fin n → ℝ) × ℝ)).hasFDerivAt).comp q
    hlin).add_const ((0 : ℝ), (0 : Fin n → ℝ), β)).add
    ((boxProjCLM n).hasFDerivAt.comp q (hasFDerivAt_boxRay hq t))

private lemma continuousOn_boxNextFDeriv {n : ℕ} (a : ℝ) :
    ContinuousOn (fun p : BoxE n × ℝ ↦ boxNextFDeriv n a p.1 p.2)
      {p : BoxE n × ℝ | 0 < p.1.1} :=
  (continuousOn_const.clm_comp (continuousOn_snd.smul continuousOn_const)).add
    (continuousOn_const.clm_comp (continuousOn_boxRayFDeriv a))

private lemma contDiffOn_boxPre {n : ℕ} {a : ℝ} (hn : 1 ≤ n)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cd : ContDiff ℝ (2 : ℕ∞) μa) (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs) :
    ContDiffOn ℝ (2 : ℕ∞)
      (fun p : BoxE n × ℝ ↦
        (rteIntegratingFactor (rteAttenuation μa μs) (boxJoinCLM n p.1) p.1.2.2)⁻¹ *
          (‖boxJoinCLM n p.1 - rteSourcePoint n p.1.2.2‖ / p.1.1) *
          rteIntegratingFactor (rteAttenuation μa μs) (boxRay n a p.1 p.2) p.1.2.2)
      {p : BoxE n × ℝ | 0 < p.1.1 ∧ 0 < a + p.2 * (p.1.1 - a)} := by
  let U : Set (BoxE n × ℝ) := {p | 0 < p.1.1 ∧ 0 < a + p.2 * (p.1.1 - a)}
  have hc_cd := contDiffOn_rteIntegratingFactor
    (show ContDiff ℝ (2 : ℕ∞) (rteAttenuation μa μs) by
      rw [rteAttenuation_def]; exact hμa_cd.add hμs_cd)
  have hsrc : ContDiff ℝ (2 : ℕ∞) (fun p : BoxE n × ℝ ↦ rteSourcePoint n p.1.2.2) :=
    coe_boxSrcPointCLM n ▸ (boxSrcPointCLM n).contDiff.comp
      ((contDiff_snd.comp contDiff_snd).comp contDiff_fst)
  have hjoin : ContDiff ℝ (2 : ℕ∞) (fun p : BoxE n × ℝ ↦ boxJoinCLM n p.1) :=
    (boxJoinCLM n).contDiff.comp contDiff_fst
  have hα : ContDiff ℝ (2 : ℕ∞) (fun p : BoxE n × ℝ ↦ p.1.2.2) :=
    (contDiff_snd.comp contDiff_snd).comp contDiff_fst
  have h1_cd : ContDiffOn ℝ (2 : ℕ∞)
      (fun p : BoxE n × ℝ ↦
        (rteIntegratingFactor (rteAttenuation μa μs) (boxJoinCLM n p.1) p.1.2.2)⁻¹) U :=
    (hc_cd.comp (hjoin.prodMk hα).contDiffOn fun _ hp ↦
      rteSourcePoint_ne_of_last_pos hn (by simpa [boxJoinCLM] using hp.1)).inv
      fun _ _ ↦ (rteIntegratingFactor_pos _ _ _).ne'
  have hnorm_cd : ContDiffOn ℝ (2 : ℕ∞)
      (fun p : BoxE n × ℝ ↦ ‖boxJoinCLM n p.1 - rteSourcePoint n p.1.2.2‖) U := fun _ hp ↦
    ((hjoin.sub hsrc).contDiffAt.norm ℝ (sub_ne_zero.mpr
      (rteSourcePoint_ne_of_last_pos hn (by simpa [boxJoinCLM] using hp.1)))).contDiffWithinAt
  have h2_cd := hnorm_cd.div (contDiff_fst.comp contDiff_fst).contDiffOn fun _ hp ↦ hp.1.ne'
  have h3_cd : ContDiffOn ℝ (2 : ℕ∞)
      (fun p : BoxE n × ℝ ↦
        rteIntegratingFactor (rteAttenuation μa μs) (boxRay n a p.1 p.2) p.1.2.2) U :=
    hc_cd.comp (((contDiffOn_boxRay a).mono fun _ (hp : _ ∈ U) ↦ hp.1).prodMk hα.contDiffOn)
      fun p hp ↦ rteSourcePoint_ne_of_last_pos hn
        (by rw [boxRay_last hn a hp.1.ne' p.2]; exact hp.2)
  exact (h1_cd.mul h2_cd).mul h3_cd

private lemma contDiffOn_boxSrc {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cd : ContDiff ℝ (2 : ℕ∞) μa) (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs) :
    ContDiffOn ℝ (2 : ℕ∞)
      (fun q : BoxE n ↦
        (rteIntegratingFactor (rteAttenuation μa μs) (boxJoinCLM n q) q.2.2)⁻¹ *
          rteBallisticRadiance n ε (boxJoinCLM n q) q.2.2)
      {q : BoxE n | 0 < q.1} := by
  let U : Set (BoxE n) := {q | 0 < q.1}
  have ha_cd : ContDiff ℝ (2 : ℕ∞) (rteAttenuation μa μs) := by
    rw [rteAttenuation_def]; exact hμa_cd.add hμs_cd
  have hpair : ContDiffOn ℝ (2 : ℕ∞) (fun q : BoxE n ↦ (boxJoinCLM n q, q.2.2)) U :=
    ((boxJoinCLM n).contDiff.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hmap : ∀ q ∈ U, boxJoinCLM n q ≠ rteSourcePoint n q.2.2 := fun _ hq ↦
    rteSourcePoint_ne_of_last_pos hn (by rw [boxJoinCLM_last]; exact hq)
  exact (((contDiffOn_rteIntegratingFactor ha_cd).comp hpair hmap).inv
    fun _ _ ↦ (rteIntegratingFactor_pos _ _ _).ne').mul
    ((contDiffOn_rteBallisticRadiance hε).comp hpair hmap)

private def boxWeightedSup {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (a b X d lam : ℝ) (f : BoxE n → F) : ℝ :=
  sSup ((fun q : BoxE n ↦ Real.exp (-(lam * (q.1 - a))) * ‖f q‖) '' BoxSet n a b X d)

private lemma boxWeightedSup_nonneg {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (a b X d lam : ℝ) (f : BoxE n → F) : 0 ≤ boxWeightedSup a b X d lam f :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

private lemma norm_le_unweight_boxWeightedSup {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {a b X d lam : ℝ} {f : BoxE n → F} (hf : ContinuousOn f (BoxSet n a b X d))
    {q : BoxE n} (hq : q ∈ BoxSet n a b X d) :
    ‖f q‖ ≤ Real.exp (lam * (q.1 - a)) * boxWeightedSup a b X d lam f := by
  have hcont : ContinuousOn (fun p : BoxE n ↦ Real.exp (-(lam * (p.1 - a))) * ‖f p‖)
      (BoxSet n a b X d) := (Real.continuous_exp.comp
    (continuous_const.mul (continuous_fst.sub continuous_const)).neg).continuousOn.mul hf.norm
  have hle : Real.exp (-(lam * (q.1 - a))) * ‖f q‖ ≤ boxWeightedSup a b X d lam f :=
    le_csSup (isCompact_boxSet.image_of_continuousOn hcont).bddAbove ⟨q, hq, rfl⟩
  calc ‖f q‖ = Real.exp (lam * (q.1 - a)) * (Real.exp (-(lam * (q.1 - a))) * ‖f q‖) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

private lemma boxWeightedSup_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {a b X d lam B : ℝ} (hab : a ≤ b) (hX : 0 ≤ X) (hd : 0 ≤ d) {f : BoxE n → F}
    (hf : ∀ q ∈ BoxSet n a b X d, Real.exp (-(lam * (q.1 - a))) * ‖f q‖ ≤ B) :
    boxWeightedSup a b X d lam f ≤ B :=
  csSup_le ((nonempty_boxSet hab hX hd).image _) fun _ ⟨q, hq, hr⟩ ↦ hr ▸ hf q hq

private lemma exp_neg_mul_sub_integral_exp_le {lam a y : ℝ} (hlam : 0 < lam) (hay : a ≤ y) :
    Real.exp (-(lam * (y - a))) *
      ((y - a) * ∫ t in (0 : ℝ)..1, Real.exp (lam * t * (y - a))) ≤ 1 / lam := by
  rcases eq_or_lt_of_le hay with rfl | hlt
  · simp [hlam.le]
  have hpos : 0 < lam * (y - a) := mul_pos hlam (sub_pos.mpr hlt)
  have hcongr : (∫ t in (0 : ℝ)..1, Real.exp (lam * t * (y - a))) =
      ∫ t in (0 : ℝ)..1, Real.exp ((lam * (y - a)) * t) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring_nf
  rw [hcongr, intervalIntegral.integral_comp_mul_left Real.exp hpos.ne', integral_exp,
    smul_eq_mul, mul_zero, Real.exp_zero, mul_one,
    show (y - a) * ((lam * (y - a))⁻¹ * (Real.exp (lam * (y - a)) - 1)) =
      (Real.exp (lam * (y - a)) - 1) / lam by field_simp [hpos.ne', (sub_pos.mpr hlt).ne'],
    mul_div_assoc', mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hlam.le

private lemma exp_neg_mul_integral_exp_le_one {lam a y : ℝ} (hlam : 0 < lam) (hay : a ≤ y) :
    Real.exp (-(lam * (y - a))) * ∫ t in (0 : ℝ)..1, Real.exp (lam * t * (y - a)) ≤ 1 := by
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on
    (f := fun t ↦ Real.exp (-(lam * (y - a))) * Real.exp (lam * t * (y - a))) (g := fun _ ↦ 1)
    zero_le_one ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const))).intervalIntegrable 0 1)
    intervalIntegrable_const fun t ht ↦ ?_).trans_eq (by simp)
  rw [← Real.exp_add, Real.exp_le_one_iff,
    show -(lam * (y - a)) + lam * t * (y - a) = -(lam * (1 - t) * (y - a)) by ring]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr hay))

private lemma boxWeightedSup_congr {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {a b X d lam : ℝ} {f g : BoxE n → F} (hfg : ∀ q ∈ BoxSet n a b X d, f q = g q) :
    boxWeightedSup a b X d lam f = boxWeightedSup a b X d lam g := by
  dsimp only [boxWeightedSup]; congr 1; exact Set.image_congr fun q hq ↦ by rw [hfg q hq]

private lemma norm_double_integral_le_boxWeightedSup
    {n : ℕ} {W F : Type*} [NormedAddCommGroup W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a₀ b X d lam M : ℝ} (ha₀ : 0 < a₀) (hd : 0 < d) (hdX : d ≤ X) (hM : 0 ≤ M)
    {w : BoxE n → W} (hw_cont : ContinuousOn w (BoxSet n a₀ b X d))
    {φ : BoxE n → ℝ → ℝ → F}
    (hφ_cont : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ φ p.1.1 p.1.2 p.2)
      ((BoxSet n a₀ b X d ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (-d) d))
    (hφ_le : ∀ q ∈ BoxSet n a₀ b X d, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (-d) d,
      ‖φ q t β‖ ≤ M * ‖w (boxNext n a₀ q t β)‖)
    {q : BoxE n} (hq : q ∈ BoxSet n a₀ b X d) :
    ‖∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, φ q t β‖ ≤
      (2 * d * M) * boxWeightedSup a₀ b X d lam w *
        ∫ t in (0 : ℝ)..1, Real.exp (lam * t * (q.1 - a₀)) := by
  let Bw : ℝ := boxWeightedSup a₀ b X d lam w
  have hIβ_cont : ContinuousOn (fun p : BoxE n × ℝ ↦ ∫ β in (-d)..d, φ p.1 p.2 β)
      (BoxSet n a₀ b X d ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_parametric_intervalIntegral (by linarith) hφ_cont
  have hnorm_t_cont : ContinuousOn (fun t : ℝ ↦ ‖∫ β in (-d)..d, φ q t β‖) (Set.Icc (0 : ℝ) 1) :=
    (hIβ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hq, ht⟩).norm
  have hinner : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∫ β in (-d)..d, φ q t β‖ ≤ (2 * d * M * Bw) * Real.exp (lam * t * (q.1 - a₀)) := fun t ht ↦
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := -d) (b := d)
      (C := M * (Real.exp (lam * t * (q.1 - a₀)) * Bw)) fun β hβ ↦ by
        have hβm := Set.Ioc_subset_Icc_self (Set.uIoc_of_le (by linarith : -d ≤ d) ▸ hβ)
        have hw := norm_le_unweight_boxWeightedSup (lam := lam) hw_cont
          (boxNext_mem_boxSet ha₀ hdX hq ht hβm)
        rw [show (boxNext n a₀ q t β).1 - a₀ = t * (q.1 - a₀) by simp [boxNext], ← mul_assoc] at hw
        exact (hφ_le q hq t ht β hβm).trans (mul_le_mul_of_nonneg_left hw hM)).trans_eq
      (by rw [show d - -d = 2 * d by ring, abs_of_pos (by linarith)]; ring)
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on
      (g := fun t ↦ (2 * d * M * Bw) * Real.exp (lam * t * (q.1 - a₀))) zero_le_one
      (hnorm_t_cont.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).intervalIntegrable 0 1)
      hinner).trans_eq (by rw [intervalIntegral.integral_const_mul]))

private lemma intervalIntegrable_double_of_continuousOn
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a₀ b X d : ℝ} (hd : 0 < d) {ψ : BoxE n → ℝ → ℝ → F}
    (hψ : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ ψ p.1.1 p.1.2 p.2)
      ((BoxSet n a₀ b X d ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (-d) d))
    {q : BoxE n} (hq : q ∈ BoxSet n a₀ b X d) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun β ↦ ψ q t β) volume (-d) d) ∧
    IntervalIntegrable (fun t ↦ ∫ β in (-d)..d, ψ q t β) volume 0 1 := by
  have hIβ : ContinuousOn (fun p : BoxE n × ℝ ↦ ∫ β in (-d)..d, ψ p.1 p.2 β)
      (BoxSet n a₀ b X d ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_parametric_intervalIntegral (by linarith) hψ
  exact ⟨fun t ht ↦ (hψ.comp ((continuous_const (y := (q, t))).prodMk continuous_id).continuousOn
      fun _ hβ ↦ ⟨⟨hq, ht⟩, hβ⟩).intervalIntegrable_of_Icc (by linarith),
    (hIβ.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨hq, ht⟩).intervalIntegrable_of_Icc zero_le_one⟩

private lemma contDiffOn_boxSet_of_eq
    {n : ℕ} {A a a₀ b d ε X : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (hab : a < b) (ha₀ : 0 < a₀) (ha₀b : a₀ < b)
    (hd : 0 < d) (hε : 0 < ε) (hdX : d ≤ X)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cd : ContDiff ℝ (2 : ℕ∞) μa) (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs)
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cd : ContDiffOn ℝ (1 : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {U_box : BoxE n → ℝ} (hU_cont : ContinuousOn U_box (BoxSet n a₀ b X d))
    (hU_eq : ∀ q ∈ BoxSet n a₀ b X d, U_box q =
      (rteIntegratingFactor (rteAttenuation μa μs) (boxJoinCLM n q) q.2.2)⁻¹ *
          rteBallisticRadiance n ε (boxJoinCLM n q) q.2.2 +
        (q.1 - a₀) * ∫ t in (0 : ℝ)..1, ∫ β in (-d)..d,
          (μs (boxRay n a₀ q t) *
            (((rteIntegratingFactor (rteAttenuation μa μs) (boxJoinCLM n q) q.2.2)⁻¹ *
              (‖boxJoinCLM n q - rteSourcePoint n q.2.2‖ / q.1) *
              rteIntegratingFactor (rteAttenuation μa μs) (boxRay n a₀ q t) q.2.2) *
              K (boxRay n a₀ q t) q.2.2 β)) *
            U_box (boxNext n a₀ q t β)) :
    ∃ G_lim : BoxE n → (BoxE n →L[ℝ] ℝ),
      ContinuousOn G_lim (BoxSet n a₀ b X d) ∧
      ∀ q ∈ BoxSet n a₀ b X d, HasFDerivWithinAt U_box (G_lim q) (BoxSet n a₀ b X d) q := by
  classical
  let BS : Set (BoxE n) := BoxSet n a₀ b X d
  let K_unc : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ → ℝ := fun p ↦ K p.1 p.2.1 p.2.2
  let K_dom : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ) :=
    rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)
  let K_grad := fderivWithin ℝ K_unc K_dom
  have hK_cont : ContinuousOn K_unc K_dom := hK_cd.continuousOn
  have hK_grad_cont : ContinuousOn K_grad K_dom :=
    hK_cd.continuousOn_fderivWithin (uniqueDiffOn_rteClosedPrism_prod_Icc hA hab hd) (by simp)
  have hK_diff : ∀ p ∈ K_dom, HasFDerivWithinAt K_unc (K_grad p) K_dom p := fun p hp ↦
    (hK_cd.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  let boxPre : BoxE n → ℝ → ℝ := fun q t ↦
    (rteIntegratingFactor (rteAttenuation μa μs) (boxJoinCLM n q) q.2.2)⁻¹ *
      (‖boxJoinCLM n q - rteSourcePoint n q.2.2‖ / q.1) *
      rteIntegratingFactor (rteAttenuation μa μs) (boxRay n a₀ q t) q.2.2
  let U_pre : Set (BoxE n × ℝ) := {p | 0 < p.1.1 ∧ 0 < a₀ + p.2 * (p.1.1 - a₀)}
  have hU_pre_open : IsOpen U_pre :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_const.add
        (continuous_snd.mul ((continuous_fst.comp continuous_fst).sub continuous_const))))
  have hBS_pre : BS ×ˢ Set.Icc (0 : ℝ) 1 ⊆ U_pre := fun _ hp ↦
    ⟨ha₀.trans_le hp.1.1.1, by nlinarith [hp.1.1.1, hp.2.1, ha₀]⟩
  have hPre_cd : ContDiffOn ℝ (2 : ℕ∞) (fun p : BoxE n × ℝ ↦ boxPre p.1 p.2) U_pre :=
    contDiffOn_boxPre hn hμa_cd hμs_cd
  let boxPreFDeriv : BoxE n → ℝ → (BoxE n →L[ℝ] ℝ) := fun q t ↦
    (fderiv ℝ (fun p : BoxE n × ℝ ↦ boxPre p.1 p.2) (q, t)).comp
      (ContinuousLinearMap.inl ℝ (BoxE n) ℝ)
  have hPre_deriv : ∀ q ∈ BS, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt (fun p ↦ boxPre p t) (boxPreFDeriv q t) q := fun q hq t ht ↦
    hasFDerivAt_partial_fst_of_contDiffOn hU_pre_open hPre_cd (hBS_pre ⟨hq, ht⟩)
  have hPre_cont := hPre_cd.continuousOn.mono hBS_pre
  have hPre_fd_cont := (continuousOn_partial_fst_of_contDiffOn hU_pre_open hPre_cd).mono hBS_pre
  let boxSrc : BoxE n → ℝ := fun q ↦
    (rteIntegratingFactor (rteAttenuation μa μs) (boxJoinCLM n q) q.2.2)⁻¹ *
      rteBallisticRadiance n ε (boxJoinCLM n q) q.2.2
  let U_pos : Set (BoxE n) := {q | 0 < q.1}
  have hU_pos_open : IsOpen U_pos := isOpen_lt continuous_const continuous_fst
  have hBS_pos : BS ⊆ U_pos := fun _ hq ↦ ha₀.trans_le hq.1.1
  have hSrc_cd : ContDiffOn ℝ (2 : ℕ∞) boxSrc U_pos := contDiffOn_boxSrc hn hε hμa_cd hμs_cd
  have hSrc_deriv : ∀ q ∈ BS, HasFDerivAt boxSrc (fderiv ℝ boxSrc q) q := fun q hq ↦
    (((hSrc_cd q (hBS_pos hq)).contDiffAt (hU_pos_open.mem_nhds (hBS_pos hq))).differentiableAt
      (by simp)).hasFDerivAt
  have hSrc_fd_cont : ContinuousOn (fderiv ℝ boxSrc) BS :=
    ((hSrc_cd.continuousOn_fderivWithin hU_pos_open.uniqueDiffOn (by simp)).congr fun q hq ↦
      (fderivWithin_eq_fderiv (hU_pos_open.uniqueDiffWithinAt hq)
        (((hSrc_cd q hq).contDiffAt (hU_pos_open.mem_nhds hq)).differentiableAt
          (by simp))).symm).mono hBS_pos
  let Q_dom : Set ((BoxE n × ℝ) × ℝ) := (BS ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (-d) d
  have hQ_compact : IsCompact Q_dom := (isCompact_boxSet.prod isCompact_Icc).prod isCompact_Icc
  have hK_compact : IsCompact K_dom :=
    (isCompact_rteClosedPrism n A a b).prod (isCompact_Icc.prod isCompact_Icc)
  have hRay_cont : ContinuousOn (fun p : BoxE n × ℝ ↦ boxRay n a₀ p.1 p.2)
      (BS ×ˢ Set.Icc (0 : ℝ) 1) :=
    (contDiffOn_boxRay a₀).continuousOn.mono fun _ hp ↦ ha₀.trans_le hp.1.1.1
  have hRay_fd_cont : ContinuousOn (fun p : BoxE n × ℝ ↦ boxRayFDeriv n a₀ p.1 p.2)
      (BS ×ˢ Set.Icc (0 : ℝ) 1) :=
    (continuousOn_boxRayFDeriv a₀).mono fun _ hp ↦ ha₀.trans_le hp.1.1.1
  let boxAlphaCLM : BoxE n →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × ℝ))
  let boxKArgFDeriv : BoxE n → ℝ → (BoxE n →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ) :=
    fun q t ↦ (boxRayFDeriv n a₀ q t).prod (boxAlphaCLM.prod 0)
  have hArg_fd_cont : ContinuousOn (fun p : BoxE n × ℝ ↦ boxKArgFDeriv p.1 p.2)
      (BS ×ˢ Set.Icc (0 : ℝ) 1) :=
    (((continuousOn_const (c := ContinuousLinearMap.inl ℝ
        (EuclideanSpace ℝ (Fin (n + 1))) (ℝ × ℝ))).clm_comp hRay_fd_cont).add
      (continuousOn_const (c := (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin (n + 1))) (ℝ × ℝ)).comp (boxAlphaCLM.prod 0)))).congr
      fun _ _ ↦ by ext x <;> simp [boxKArgFDeriv]
  let H_ker : (BoxE n × ℝ) × ℝ → ℝ := fun p ↦
    boxPre p.1.1 p.1.2 * K (boxRay n a₀ p.1.1 p.1.2) p.1.1.2.2 p.2
  let H'_ker : (BoxE n × ℝ) × ℝ → (BoxE n →L[ℝ] ℝ) := fun p ↦
    K (boxRay n a₀ p.1.1 p.1.2) p.1.1.2.2 p.2 • boxPreFDeriv p.1.1 p.1.2 +
    boxPre p.1.1 p.1.2 •
      ((K_grad (boxRay n a₀ p.1.1 p.1.2, p.1.1.2.2, p.2)).comp (boxKArgFDeriv p.1.1 p.1.2))
  let kerCoeff : BoxE n → ℝ → ℝ → ℝ := fun q t β ↦ μs (boxRay n a₀ q t) * H_ker ((q, t), β)
  let kerCoeffDeriv : BoxE n → ℝ → ℝ → (BoxE n →L[ℝ] ℝ) := fun q t β ↦
    @ite _ (boxRay n a₀ q t ∈ rtePrism n A a b) (Classical.propDecidable _)
      (H_ker ((q, t), β) • ((fderiv ℝ μs (boxRay n a₀ q t)).comp (boxRayFDeriv n a₀ q t)) +
        μs (boxRay n a₀ q t) • H'_ker ((q, t), β)) 0
  have hBI_cp : IsCompact (BS ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_boxSet.prod isCompact_Icc
  obtain ⟨M_K, hM_K⟩ := hK_compact.exists_bound_of_continuousOn hK_cont
  obtain ⟨M_Kg, hM_Kg⟩ := hK_compact.exists_bound_of_continuousOn hK_grad_cont
  obtain ⟨M_pre, hM_pre⟩ := hBI_cp.exists_bound_of_continuousOn hPre_cont
  obtain ⟨M_prefd, hM_prefd⟩ := hBI_cp.exists_bound_of_continuousOn hPre_fd_cont
  obtain ⟨M_arg, hM_arg⟩ := hBI_cp.exists_bound_of_continuousOn hArg_fd_cont
  let M_H : ℝ := max 0 M_pre * max 0 M_K
  let M_H' : ℝ := max 0 M_K * max 0 M_prefd + max 0 M_pre * (max 0 M_Kg * max 0 M_arg)
  have hH_bound : ∀ p ∈ Q_dom, boxRay n a₀ p.1.1 p.1.2 ∈ rtePrism n A a b → |H_ker p| ≤ M_H :=
    fun p hp hrp ↦ by
      have hKm : (boxRay n a₀ p.1.1 p.1.2, p.1.1.2.2, p.2) ∈ K_dom :=
        ⟨rtePrism_subset_rteClosedPrism n A a b hrp, ⟨hp.1.1.2.2, hp.2⟩⟩
      dsimp [H_ker]; rw [abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _ ▸ hM_pre p.1 hp.1).trans (le_max_right _ _))
        ((Real.norm_eq_abs _ ▸ hM_K _ hKm).trans (le_max_right _ _)) (abs_nonneg _)
        (le_max_left _ _)
  have hH'_bound : ∀ p ∈ Q_dom, boxRay n a₀ p.1.1 p.1.2 ∈ rtePrism n A a b →
      ‖H'_ker p‖ ≤ M_H' := fun p hp hrp ↦ by
    have hKm : (boxRay n a₀ p.1.1 p.1.2, p.1.1.2.2, p.2) ∈ K_dom :=
      ⟨rtePrism_subset_rteClosedPrism n A a b hrp, ⟨hp.1.1.2.2, hp.2⟩⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((Real.norm_eq_abs _ ▸ hM_K _ hKm).trans (le_max_right _ _))
        ((hM_prefd p.1 hp.1).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((Real.norm_eq_abs _ ▸ hM_pre p.1 hp.1).trans (le_max_right _ _))
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          ((hM_Kg _ hKm).trans (le_max_right _ _)) ((hM_arg p.1 hp.1).trans (le_max_right _ _))
          (norm_nonneg _) (le_max_left _ _))) (norm_nonneg _) (le_max_left _ _)
  have hKer_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (-d) d,
      ∀ q ∈ BS, HasFDerivWithinAt (fun x ↦ kerCoeff x t β) (kerCoeffDeriv q t β) BS q := by
    intro t ht β hβ q hq
    refine hasFDerivWithinAt_mul_vanishing_outside_rtePrism (n := n) (A := A) (a := a) (b := b)
      (S := BS) (r := fun x ↦ boxRay n a₀ x t) (r' := fun x ↦ boxRayFDeriv n a₀ x t)
      (fun x hx ↦ (hasFDerivAt_boxRay (ha₀.trans_le hx.1.1) t).hasFDerivWithinAt)
      hμs_cd hμs0 (H := fun x ↦ H_ker ((x, t), β)) (H' := fun x ↦ H'_ker ((x, t), β))
      (M_H := M_H) (fun x hx hrx ↦ hH_bound ((x, t), β) ⟨⟨hx, ht⟩, hβ⟩ hrx)
      (fun x hx hrx ↦ ?_) hq
    have hnhds : BS ∩ (fun z ↦ boxRay n a₀ z t) ⁻¹' rtePrism n A a b ∈ 𝓝[BS] x :=
      inter_mem self_mem_nhdsWithin
        (((hasFDerivAt_boxRay (ha₀.trans_le hx.1.1) t).continuousAt.continuousWithinAt)
          |>.preimage_mem_nhdsWithin ((isOpen_rtePrism n A a b).mem_nhds hrx))
    have harg_d : HasFDerivWithinAt (fun z : BoxE n ↦ (boxRay n a₀ z t, z.2.2, β))
        (boxKArgFDeriv x t) (BS ∩ (fun z ↦ boxRay n a₀ z t) ⁻¹' rtePrism n A a b) x :=
      (((hasFDerivAt_boxRay (ha₀.trans_le hx.1.1) t).hasFDerivWithinAt).prodMk
        (boxAlphaCLM.hasFDerivAt.hasFDerivWithinAt.prodMk
          (hasFDerivWithinAt_const β x BS))).mono Set.inter_subset_left
    have hK_comp : HasFDerivWithinAt (fun z : BoxE n ↦ K (boxRay n a₀ z t) z.2.2 β)
        ((K_grad (boxRay n a₀ x t, x.2.2, β)).comp (boxKArgFDeriv x t)) BS x :=
      ((hK_diff _ ⟨rtePrism_subset_rteClosedPrism n A a b hrx, ⟨hx.2.2, hβ⟩⟩).comp x harg_d
        fun _ hz ↦ ⟨rtePrism_subset_rteClosedPrism n A a b hz.2, ⟨hz.1.2.2, hβ⟩⟩
        ).mono_of_mem_nhdsWithin hnhds
    convert ((hPre_deriv x hx t ht).hasFDerivWithinAt.mul hK_comp) using 1
    exact add_comm _ _
  let Q_in : Set ((BoxE n × ℝ) × ℝ) :=
    Q_dom ∩ (fun p : (BoxE n × ℝ) × ℝ ↦ boxRay n a₀ p.1.1 p.1.2) ⁻¹' rtePrism n A a b
  have hRay_Q : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ boxRay n a₀ p.1.1 p.1.2) Q_dom :=
    hRay_cont.comp continuous_fst.continuousOn fun _ (hp : _ ∈ Q_dom) ↦ hp.1
  have hArg_cont_in : ContinuousOn
      (fun p : (BoxE n × ℝ) × ℝ ↦ (boxRay n a₀ p.1.1 p.1.2, p.1.1.2.2, p.2)) Q_in :=
    (hRay_Q.mono Set.inter_subset_left).prodMk
      ((boxAlphaCLM.continuous.comp (continuous_fst.comp continuous_fst)).continuousOn.prodMk
        continuous_snd.continuousOn)
  have hArg_maps_in : Set.MapsTo
      (fun p : (BoxE n × ℝ) × ℝ ↦ (boxRay n a₀ p.1.1 p.1.2, p.1.1.2.2, p.2)) Q_in K_dom :=
    fun _ hp ↦ ⟨rtePrism_subset_rteClosedPrism n A a b hp.2, ⟨hp.1.1.1.2.2, hp.1.2⟩⟩
  have hKer_cont : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ kerCoeff p.1.1 p.1.2 p.2) Q_dom := by
    let Q_cl := Q_dom ∩ (fun p : (BoxE n × ℝ) × ℝ ↦ boxRay n a₀ p.1.1 p.1.2) ⁻¹'
      rteClosedPrism n A a b
    let Q_out := Q_dom ∩ (fun p : (BoxE n × ℝ) × ℝ ↦ boxRay n a₀ p.1.1 p.1.2) ⁻¹'
      (rtePrism n A a b)ᶜ
    have hUn : Q_dom = Q_cl ∪ Q_out := by
      ext p; refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases hr : boxRay n a₀ p.1.1 p.1.2 ∈ rtePrism n A a b
      · exact Or.inl ⟨hp, rtePrism_subset_rteClosedPrism n A a b hr⟩
      · exact Or.inr ⟨hp, hr⟩
    have ht1 : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ kerCoeff p.1.1 p.1.2 p.2) Q_cl :=
      (hμs_cd.continuous.comp_continuousOn (hRay_Q.mono Set.inter_subset_left)).mul
        ((hPre_cont.comp continuous_fst.continuousOn fun _ (h : _ ∈ Q_cl) ↦ h.1.1).mul
          (hK_cont.comp ((hRay_Q.mono Set.inter_subset_left).prodMk
            ((boxAlphaCLM.continuous.comp (continuous_fst.comp continuous_fst)).continuousOn.prodMk
              continuous_snd.continuousOn)) fun _ (h : _ ∈ Q_cl) ↦ ⟨h.2, ⟨h.1.1.1.2.2, h.1.2⟩⟩))
    have ht2 : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ kerCoeff p.1.1 p.1.2 p.2) Q_out :=
      (continuousOn_const (c := (0 : ℝ))).congr fun _ hp ↦ by simp [kerCoeff, hμs0 _ hp.2]
    exact hUn ▸ ht1.union_of_isClosed ht2
      (hRay_Q.preimage_isClosed_of_isClosed hQ_compact.isClosed (isClosed_rteClosedPrism n A a b))
      (hRay_Q.preimage_isClosed_of_isClosed hQ_compact.isClosed
        (isOpen_rtePrism n A a b).isClosed_compl)
  have hKer_fd_cont :
      ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ kerCoeffDeriv p.1.1 p.1.2 p.2) Q_dom := by
    have hp_in : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ boxPre p.1.1 p.1.2) Q_in :=
      hPre_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1.1
    have hk_in : ContinuousOn
        (fun p : (BoxE n × ℝ) × ℝ ↦ K (boxRay n a₀ p.1.1 p.1.2) p.1.1.2.2 p.2) Q_in :=
      hK_cont.comp hArg_cont_in hArg_maps_in
    refine continuousOn_mul_vanishing_outside_rtePrism (n := n) (A := A) (a := a) (b := b)
      (S := Q_dom) (r := fun p ↦ boxRay n a₀ p.1.1 p.1.2)
      (r' := fun p ↦ boxRayFDeriv n a₀ p.1.1 p.1.2) hRay_Q
      (hRay_fd_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
      hμs_cd hμs0 (H := H_ker) (H' := H'_ker) (M_H := M_H) (M_H' := M_H')
      (hp_in.mul hk_in) ?_ hH_bound hH'_bound
    exact (hk_in.smul (hPre_fd_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1.1)).add
      (hp_in.smul ((hK_grad_cont.comp hArg_cont_in hArg_maps_in).clm_comp
        (hArg_fd_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1.1)))
  have hNext_cont : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ boxNext n a₀ p.1.1 p.1.2 p.2)
      Q_dom :=
    (continuous_const.add ((continuous_snd.comp continuous_fst).mul
      ((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub
        continuous_const))).continuousOn.prodMk
      ((continuousOn_pi.mpr fun i : Fin n ↦
        (PiLp.continuous_apply 2 _ i.castSucc).comp_continuousOn hRay_Q).prodMk
        continuous_snd.continuousOn)
  have hNext_maps : Set.MapsTo (fun p : (BoxE n × ℝ) × ℝ ↦ boxNext n a₀ p.1.1 p.1.2 p.2)
      Q_dom BS := fun _ hp ↦ boxNext_mem_boxSet ha₀ hdX hp.1.1 hp.1.2 hp.2
  have hNfd_Q : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ boxNextFDeriv n a₀ p.1.1 p.1.2) Q_dom :=
    (continuousOn_boxNextFDeriv a₀).comp continuous_fst.continuousOn
      fun _ hp ↦ ha₀.trans_le hp.1.1.1.1
  let T_box : (BoxE n → ℝ) → (BoxE n → ℝ) := fun v q ↦
    boxSrc q + (q.1 - a₀) * ∫ t in (0 : ℝ)..1, ∫ β in (-d)..d,
      kerCoeff q t β * v (boxNext n a₀ q t β)
  let D_box : (BoxE n → ℝ) → (BoxE n → (BoxE n →L[ℝ] ℝ)) → (BoxE n → (BoxE n →L[ℝ] ℝ)) :=
    fun v G q ↦
      fderiv ℝ boxSrc q +
        (∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, kerCoeff q t β * v (boxNext n a₀ q t β)) •
          ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × ℝ) +
        (q.1 - a₀) • ∫ t in (0 : ℝ)..1, ∫ β in (-d)..d,
          (v (boxNext n a₀ q t β) • kerCoeffDeriv q t β +
            kerCoeff q t β • ((G (boxNext n a₀ q t β)).comp (boxNextFDeriv n a₀ q t)))
  have hStep : ∀ (v : BoxE n → ℝ) (G : BoxE n → (BoxE n →L[ℝ] ℝ)),
      ContinuousOn v BS → ContinuousOn G BS → (∀ q ∈ BS, HasFDerivWithinAt v (G q) BS q) →
      ContinuousOn (T_box v) BS ∧ ContinuousOn (D_box v G) BS ∧
        ∀ q ∈ BS, HasFDerivWithinAt (T_box v) (D_box v G q) BS q := by
    intro v G hv_cont hG_cont hv_deriv
    have hV_comp := hv_cont.comp hNext_cont hNext_maps
    have hF_cont : ContinuousOn
        (fun p : (BoxE n × ℝ) × ℝ ↦ kerCoeff p.1.1 p.1.2 p.2 * v (boxNext n a₀ p.1.1 p.1.2 p.2))
        Q_dom := hKer_cont.mul hV_comp
    have hIβ_cont := continuousOn_parametric_intervalIntegral (S := BS ×ˢ Set.Icc (0 : ℝ) 1)
      (F := fun z β ↦ kerCoeff z.1 z.2 β * v (boxNext n a₀ z.1 z.2 β)) (by linarith : -d ≤ d)
      hF_cont
    have hIt_cont := continuousOn_parametric_intervalIntegral (S := BS)
      (F := fun q t ↦ ∫ β in (-d)..d, kerCoeff q t β * v (boxNext n a₀ q t β)) zero_le_one hIβ_cont
    let F' : (BoxE n × ℝ) × ℝ → (BoxE n →L[ℝ] ℝ) := fun p ↦
      v (boxNext n a₀ p.1.1 p.1.2 p.2) • kerCoeffDeriv p.1.1 p.1.2 p.2 +
        kerCoeff p.1.1 p.1.2 p.2 •
          ((G (boxNext n a₀ p.1.1 p.1.2 p.2)).comp (boxNextFDeriv n a₀ p.1.1 p.1.2))
    have hF'_cont : ContinuousOn F' Q_dom := (hV_comp.smul hKer_fd_cont).add
      (hKer_cont.smul ((hG_cont.comp hNext_cont hNext_maps).clm_comp hNfd_Q))
    have hI'β_cont := continuousOn_parametric_intervalIntegral (S := BS ×ˢ Set.Icc (0 : ℝ) 1)
      (F := fun z β ↦ F' (z, β)) (by linarith : -d ≤ d) hF'_cont
    have hI't_cont := continuousOn_parametric_intervalIntegral (S := BS)
      (F := fun q t ↦ ∫ β in (-d)..d, F' ((q, t), β)) zero_le_one hI'β_cont
    refine ⟨(hSrc_cd.continuousOn.mono hBS_pos).add
        ((continuous_fst.sub continuous_const).continuousOn.mul hIt_cont),
      (hSrc_fd_cont.add (hIt_cont.smul continuousOn_const)).add
        ((continuous_fst.sub continuous_const).continuousOn.smul hI't_cont), fun q hq ↦ ?_⟩
    have hIβ_deriv : ∀ p ∈ BS, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasFDerivWithinAt
          (fun x ↦ ∫ β in (-d)..d, kerCoeff x t β * v (boxNext n a₀ x t β))
          (∫ β in (-d)..d, F' ((p, t), β)) BS p := by
      intro p hp t ht
      have hmap_t : Continuous (fun z : BoxE n × ℝ ↦ ((z.1, t), z.2)) :=
        (continuous_fst.prodMk continuous_const).prodMk continuous_snd
      have hmap_to : Set.MapsTo (fun z : BoxE n × ℝ ↦ ((z.1, t), z.2))
          (BS ×ˢ Set.Icc (-d) d) Q_dom := fun _ hz ↦ ⟨⟨hz.1, ht⟩, hz.2⟩
      refine hasFDerivWithinAt_parametric_intervalIntegral
        (F := fun x β ↦ kerCoeff x t β * v (boxNext n a₀ x t β))
        (F' := fun x β ↦ F' ((x, t), β)) convex_boxSet (by linarith : -d ≤ d)
        (hF_cont.comp hmap_t.continuousOn hmap_to)
        (hF'_cont.comp hmap_t.continuousOn hmap_to) (fun x hx β hβ ↦ ?_) p hp
      have hv_c := (hv_deriv (boxNext n a₀ x t β) (boxNext_mem_boxSet ha₀ hdX hx ht hβ)).comp x
        (hasFDerivAt_boxNext (a := a₀) (ha₀.trans_le hx.1.1) t β).hasFDerivWithinAt
        fun z hz ↦ boxNext_mem_boxSet ha₀ hdX hz ht hβ
      rw [show F' ((x, t), β) = _ from add_comm _ _]; exact (hKer_deriv t ht β hβ x hx).mul hv_c
    have hIt_deriv := hasFDerivWithinAt_parametric_intervalIntegral
      (F := fun x t ↦ ∫ β in (-d)..d, kerCoeff x t β * v (boxNext n a₀ x t β))
      (F' := fun x t ↦ ∫ β in (-d)..d, F' ((x, t), β))
      convex_boxSet zero_le_one hIβ_cont hI'β_cont hIβ_deriv q hq
    have hy_deriv : HasFDerivWithinAt (fun x : BoxE n ↦ x.1 - a₀)
        (ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × ℝ)) BS q :=
      ((ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × ℝ)).hasFDerivAt.sub_const a₀).hasFDerivWithinAt
    convert (hSrc_deriv q hq).hasFDerivWithinAt.add (hy_deriv.mul hIt_deriv) using 1
    dsimp only [D_box, F']; abel
  let seq : ℕ → (BoxE n → ℝ) × (BoxE n → (BoxE n →L[ℝ] ℝ)) :=
    Nat.rec (boxSrc, fderiv ℝ boxSrc) fun _ ih ↦ (T_box ih.1, D_box ih.1 ih.2)
  have hseq_prop : ∀ k : ℕ, ContinuousOn (seq k).1 BS ∧ ContinuousOn (seq k).2 BS ∧
      ∀ q ∈ BS, HasFDerivWithinAt (seq k).1 ((seq k).2 q) BS q := by
    intro k; induction k with
    | zero => exact ⟨hSrc_cd.continuousOn.mono hBS_pos, hSrc_fd_cont,
        fun q hq ↦ (hSrc_deriv q hq).hasFDerivWithinAt⟩
    | succ k ih => exact hStep (seq k).1 (seq k).2 ih.1 ih.2.1 ih.2.2
  obtain ⟨B_ker0, hB_ker0⟩ := hQ_compact.exists_bound_of_continuousOn hKer_cont
  obtain ⟨B_kerD0, hB_kerD0⟩ := hQ_compact.exists_bound_of_continuousOn hKer_fd_cont
  obtain ⟨B_nfd0, hB_nfd0⟩ := hQ_compact.exists_bound_of_continuousOn hNfd_Q
  let B_ker := max 0 B_ker0; let B_kerD := max 0 B_kerD0; let B_nfd := max 0 B_nfd0
  let C_v := 2 * d * B_ker; let C_1 := 2 * d * B_ker + 2 * d * B_kerD
  let C_2 := 2 * d * B_ker * B_nfd; let lam := max 1 (max (4 * C_v) (4 * C_2))
  have hlam_ge1 : 1 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  have hCv_div : C_v / lam ≤ 1 / 4 := (div_le_div_iff₀ hlam_pos (by norm_num)).mpr <| by
    have : 4 * C_v ≤ lam := (le_max_left _ _).trans (le_max_right _ _); linarith
  have hC2_div : C_2 / lam ≤ 1 / 4 := (div_le_div_iff₀ hlam_pos (by norm_num)).mpr <| by
    have : 4 * C_2 ≤ lam := (le_max_right _ _).trans (le_max_right _ _); linarith
  have hfst_norm : ‖ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [Prod.norm_def]
  have hT_contr : ∀ v₁ v₂ : BoxE n → ℝ, ContinuousOn v₁ BS → ContinuousOn v₂ BS →
      boxWeightedSup a₀ b X d lam (T_box v₁ - T_box v₂) ≤
        (1 / 4 : ℝ) * boxWeightedSup a₀ b X d lam (v₁ - v₂) := by
    intro v₁ v₂ hv₁ hv₂
    refine boxWeightedSup_le ha₀b.le (hd.le.trans hdX) hd.le fun q hq ↦ ?_
    have hI1 := intervalIntegrable_double_of_continuousOn hd
      (ψ := fun p t β ↦ kerCoeff p t β * v₁ (boxNext n a₀ p t β))
      (hKer_cont.mul (hv₁.comp hNext_cont hNext_maps)) hq
    have hI2 := intervalIntegrable_double_of_continuousOn hd
      (ψ := fun p t β ↦ kerCoeff p t β * v₂ (boxNext n a₀ p t β))
      (hKer_cont.mul (hv₂.comp hNext_cont hNext_maps)) hq
    have hdiff : T_box v₁ q - T_box v₂ q = (q.1 - a₀) * ∫ t in (0 : ℝ)..1, ∫ β in (-d)..d,
        kerCoeff q t β * (v₁ - v₂) (boxNext n a₀ q t β) := by
      dsimp only [T_box]
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub hI1.2 hI2.2]
      congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [← intervalIntegral.integral_sub (hI1.1 t ht) (hI2.1 t ht)]
      exact intervalIntegral.integral_congr fun β _ ↦ by simp [mul_sub]
    have hbd := norm_double_integral_le_boxWeightedSup (lam := lam) ha₀ hd hdX
      (le_max_left 0 B_ker0) (hv₁.sub hv₂)
      (φ := fun p t β ↦ kerCoeff p t β * (v₁ - v₂) (boxNext n a₀ p t β))
      (hKer_cont.mul ((hv₁.sub hv₂).comp hNext_cont hNext_maps))
      (fun p hp t ht β hβ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right
          ((hB_ker0 ((p, t), β) ⟨⟨hp, ht⟩, hβ⟩).trans (le_max_right _ _)) (norm_nonneg _)) hq
    have hW0 : 0 ≤ boxWeightedSup a₀ b X d lam (v₁ - v₂) := boxWeightedSup_nonneg _ _ _ _ _ _
    have hCv_nn : 0 ≤ C_v := mul_nonneg (by positivity) (le_max_left _ _)
    rw [Pi.sub_apply, hdiff, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq.1.1)]
    calc Real.exp (-(lam * (q.1 - a₀))) * ((q.1 - a₀) *
            ‖∫ t in (0 : ℝ)..1, ∫ β in (-d)..d,
              kerCoeff q t β * (v₁ - v₂) (boxNext n a₀ q t β)‖)
        ≤ C_v * boxWeightedSup a₀ b X d lam (v₁ - v₂) * (Real.exp (-(lam * (q.1 - a₀))) *
            ((q.1 - a₀) * ∫ t in (0 : ℝ)..1, Real.exp (lam * t * (q.1 - a₀)))) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hq.1.1))
            (Real.exp_pos _).le).trans_eq (by dsimp only [C_v]; ring)
      _ ≤ (C_v / lam) * boxWeightedSup a₀ b X d lam (v₁ - v₂) :=
          (mul_le_mul_of_nonneg_left (exp_neg_mul_sub_integral_exp_le hlam_pos hq.1.1)
            (mul_nonneg hCv_nn hW0)).trans_eq (by ring)
      _ ≤ (1 / 4 : ℝ) * boxWeightedSup a₀ b X d lam (v₁ - v₂) :=
          mul_le_mul_of_nonneg_right hCv_div hW0
  have hD_contr : ∀ (v₁ v₂ : BoxE n → ℝ) (G₁ G₂ : BoxE n → (BoxE n →L[ℝ] ℝ)),
      ContinuousOn v₁ BS → ContinuousOn v₂ BS → ContinuousOn G₁ BS → ContinuousOn G₂ BS →
      boxWeightedSup a₀ b X d lam (D_box v₁ G₁ - D_box v₂ G₂) ≤
        C_1 * boxWeightedSup a₀ b X d lam (v₁ - v₂) +
          (1 / 4 : ℝ) * boxWeightedSup a₀ b X d lam (G₁ - G₂) := by
    intro v₁ v₂ G₁ G₂ hv₁ hv₂ hG₁ hG₂
    refine boxWeightedSup_le ha₀b.le (hd.le.trans hdX) hd.le fun q hq ↦ ?_
    let φ₁ : BoxE n → ℝ → ℝ → ℝ := fun p t β ↦ kerCoeff p t β * (v₁ - v₂) (boxNext n a₀ p t β)
    let φ₂ : BoxE n → ℝ → ℝ → (BoxE n →L[ℝ] ℝ) := fun p t β ↦
      (v₁ - v₂) (boxNext n a₀ p t β) • kerCoeffDeriv p t β
    let φ₃ : BoxE n → ℝ → ℝ → (BoxE n →L[ℝ] ℝ) := fun p t β ↦
      kerCoeff p t β • (((G₁ - G₂) (boxNext n a₀ p t β)).comp (boxNextFDeriv n a₀ p t))
    have hφ₁_c : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ φ₁ p.1.1 p.1.2 p.2) Q_dom :=
      hKer_cont.mul ((hv₁.sub hv₂).comp hNext_cont hNext_maps)
    have hφ₂_c : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ φ₂ p.1.1 p.1.2 p.2) Q_dom :=
      ((hv₁.sub hv₂).comp hNext_cont hNext_maps).smul hKer_fd_cont
    have hφ₃_c : ContinuousOn (fun p : (BoxE n × ℝ) × ℝ ↦ φ₃ p.1.1 p.1.2 p.2) Q_dom :=
      hKer_cont.smul (((hG₁.sub hG₂).comp hNext_cont hNext_maps).clm_comp hNfd_Q)
    have hI1 := intervalIntegrable_double_of_continuousOn hd
      (ψ := fun p t β ↦ kerCoeff p t β * v₁ (boxNext n a₀ p t β))
      (hKer_cont.mul (hv₁.comp hNext_cont hNext_maps)) hq
    have hI2 := intervalIntegrable_double_of_continuousOn hd
      (ψ := fun p t β ↦ kerCoeff p t β * v₂ (boxNext n a₀ p t β))
      (hKer_cont.mul (hv₂.comp hNext_cont hNext_maps)) hq
    have hIF1 := intervalIntegrable_double_of_continuousOn hd
      (ψ := fun p t β ↦ v₁ (boxNext n a₀ p t β) • kerCoeffDeriv p t β +
        kerCoeff p t β • ((G₁ (boxNext n a₀ p t β)).comp (boxNextFDeriv n a₀ p t)))
      (((hv₁.comp hNext_cont hNext_maps).smul hKer_fd_cont).add
        (hKer_cont.smul ((hG₁.comp hNext_cont hNext_maps).clm_comp hNfd_Q))) hq
    have hIF2 := intervalIntegrable_double_of_continuousOn hd
      (ψ := fun p t β ↦ v₂ (boxNext n a₀ p t β) • kerCoeffDeriv p t β +
        kerCoeff p t β • ((G₂ (boxNext n a₀ p t β)).comp (boxNextFDeriv n a₀ p t)))
      (((hv₂.comp hNext_cont hNext_maps).smul hKer_fd_cont).add
        (hKer_cont.smul ((hG₂.comp hNext_cont hNext_maps).clm_comp hNfd_Q))) hq
    have hIφ2 := intervalIntegrable_double_of_continuousOn hd hφ₂_c hq
    have hIφ3 := intervalIntegrable_double_of_continuousOn hd hφ₃_c hq
    have hdiff : D_box v₁ G₁ q - D_box v₂ G₂ q =
        (∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, φ₁ q t β) •
          ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × ℝ) +
        (q.1 - a₀) • (∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, φ₂ q t β) +
        (q.1 - a₀) • (∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, φ₃ q t β) := by
      have ht1 : (∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, kerCoeff q t β * v₁ (boxNext n a₀ q t β)) -
          (∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, kerCoeff q t β * v₂ (boxNext n a₀ q t β)) =
          ∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, φ₁ q t β := by
        rw [← intervalIntegral.integral_sub hI1.2 hI2.2]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [← intervalIntegral.integral_sub (hI1.1 t ht) (hI2.1 t ht)]
        exact intervalIntegral.integral_congr fun β _ ↦ by simp [φ₁, mul_sub]
      have ht2 : (∫ t in (0 : ℝ)..1, ∫ β in (-d)..d,
          (v₁ (boxNext n a₀ q t β) • kerCoeffDeriv q t β +
            kerCoeff q t β • ((G₁ (boxNext n a₀ q t β)).comp (boxNextFDeriv n a₀ q t)))) -
          (∫ t in (0 : ℝ)..1, ∫ β in (-d)..d,
            (v₂ (boxNext n a₀ q t β) • kerCoeffDeriv q t β +
              kerCoeff q t β • ((G₂ (boxNext n a₀ q t β)).comp (boxNextFDeriv n a₀ q t)))) =
          (∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, φ₂ q t β) +
          (∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, φ₃ q t β) := by
        rw [← intervalIntegral.integral_sub hIF1.2 hIF2.2,
          ← intervalIntegral.integral_add hIφ2.2 hIφ3.2]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [← intervalIntegral.integral_sub (hIF1.1 t ht) (hIF2.1 t ht),
          ← intervalIntegral.integral_add (hIφ2.1 t ht) (hIφ3.1 t ht)]
        exact intervalIntegral.integral_congr fun β _ ↦
          ContinuousLinearMap.ext fun x ↦ by simp [φ₂, φ₃]; ring
      dsimp only [D_box]
      rw [show ∀ u₁ u₂ u₃ u₄ u₅ : BoxE n →L[ℝ] ℝ, (u₁ + u₂ + u₃) - (u₁ + u₄ + u₅) =
        (u₂ - u₄) + (u₃ - u₅) by intro _ _ _ _ _; abel,
        ← sub_smul _ _ (ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × ℝ)),
        ← smul_sub, ht1, ht2, smul_add, add_assoc]
    have hBker_nn : 0 ≤ B_ker := le_max_left _ _
    have hBkerD_nn : 0 ≤ B_kerD := le_max_left _ _
    have hBnfd_nn : 0 ≤ B_nfd := le_max_left _ _
    have hbd1 := norm_double_integral_le_boxWeightedSup (lam := lam) ha₀ hd hdX hBker_nn
      (hv₁.sub hv₂) hφ₁_c (fun p hp t ht β hβ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right
          ((hB_ker0 ((p, t), β) ⟨⟨hp, ht⟩, hβ⟩).trans (le_max_right _ _)) (norm_nonneg _)) hq
    have hbd2 := norm_double_integral_le_boxWeightedSup (lam := lam) ha₀ hd hdX hBkerD_nn
      (hv₁.sub hv₂) hφ₂_c (fun p hp t ht β hβ ↦ by
        dsimp only [φ₂]; rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hB_kerD0 ((p, t), β) ⟨⟨hp, ht⟩, hβ⟩).trans (le_max_right _ _)) (norm_nonneg _)) hq
    have hbd3 := norm_double_integral_le_boxWeightedSup (lam := lam) ha₀ hd hdX
      (mul_nonneg hBker_nn hBnfd_nn) (hG₁.sub hG₂) hφ₃_c (fun p hp t ht β hβ ↦
        (norm_smul (kerCoeff p t β) _).le.trans <|
          (mul_le_mul ((hB_ker0 ((p, t), β) ⟨⟨hp, ht⟩, hβ⟩).trans (le_max_right _ _))
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              ((hB_nfd0 ((p, t), β) ⟨⟨hp, ht⟩, hβ⟩).trans (le_max_right _ _)) (norm_nonneg _)))
            (norm_nonneg _) hBker_nn).trans_eq (by ring)) hq
    have hW1 : 0 ≤ boxWeightedSup a₀ b X d lam (v₁ - v₂) := boxWeightedSup_nonneg _ _ _ _ _ _
    have hW2 : 0 ≤ boxWeightedSup a₀ b X d lam (G₁ - G₂) := boxWeightedSup_nonneg _ _ _ _ _ _
    have hexp1 := exp_neg_mul_integral_exp_le_one hlam_pos hq.1.1
    have hexp2 := exp_neg_mul_sub_integral_exp_le hlam_pos hq.1.1
    have h1lam : 1 / lam ≤ 1 := (div_le_one hlam_pos).mpr hlam_ge1
    have hsub_nn : 0 ≤ q.1 - a₀ := sub_nonneg.mpr hq.1.1
    have hnorm_le : ‖D_box v₁ G₁ q - D_box v₂ G₂ q‖ ≤
        ‖∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, φ₁ q t β‖ +
        (q.1 - a₀) * ‖∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, φ₂ q t β‖ +
        (q.1 - a₀) * ‖∫ t in (0 : ℝ)..1, ∫ β in (-d)..d, φ₃ q t β‖ := by
      rw [hdiff]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left hfst_norm (norm_nonneg _)).trans_eq (mul_one _)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsub_nn]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsub_nn]
    rw [Pi.sub_apply]
    have hterm_all : Real.exp (-(lam * (q.1 - a₀))) * ‖D_box v₁ G₁ q - D_box v₂ G₂ q‖ ≤
        (2 * d * B_ker) * boxWeightedSup a₀ b X d lam (v₁ - v₂) * 1 +
        (2 * d * B_kerD) * boxWeightedSup a₀ b X d lam (v₁ - v₂) * (1 / lam) +
        C_2 * boxWeightedSup a₀ b X d lam (G₁ - G₂) * (1 / lam) := by
      calc Real.exp (-(lam * (q.1 - a₀))) * ‖D_box v₁ G₁ q - D_box v₂ G₂ q‖
          ≤ (2 * d * B_ker) * boxWeightedSup a₀ b X d lam (v₁ - v₂) *
              (Real.exp (-(lam * (q.1 - a₀))) *
                ∫ t in (0 : ℝ)..1, Real.exp (lam * t * (q.1 - a₀))) +
            (2 * d * B_kerD) * boxWeightedSup a₀ b X d lam (v₁ - v₂) *
              (Real.exp (-(lam * (q.1 - a₀))) *
                ((q.1 - a₀) * ∫ t in (0 : ℝ)..1, Real.exp (lam * t * (q.1 - a₀)))) +
            C_2 * boxWeightedSup a₀ b X d lam (G₁ - G₂) *
              (Real.exp (-(lam * (q.1 - a₀))) *
                ((q.1 - a₀) * ∫ t in (0 : ℝ)..1, Real.exp (lam * t * (q.1 - a₀)))) :=
            (mul_le_mul_of_nonneg_left (hnorm_le.trans
              (add_le_add (add_le_add hbd1 (mul_le_mul_of_nonneg_left hbd2 hsub_nn))
                (mul_le_mul_of_nonneg_left hbd3 hsub_nn))) (Real.exp_pos _).le).trans_eq
              (by dsimp only [C_2]; ring)
        _ ≤ _ := by gcongr
    have h_mid : (2 * d * B_kerD) * boxWeightedSup a₀ b X d lam (v₁ - v₂) * (1 / lam) ≤
        (2 * d * B_kerD) * boxWeightedSup a₀ b X d lam (v₁ - v₂) * 1 := by gcongr
    have h_last : C_2 * boxWeightedSup a₀ b X d lam (G₁ - G₂) * (1 / lam) ≤
        (1 / 4 : ℝ) * boxWeightedSup a₀ b X d lam (G₁ - G₂) :=
      (by ring : C_2 * boxWeightedSup a₀ b X d lam (G₁ - G₂) * (1 / lam) =
        (C_2 / lam) * boxWeightedSup a₀ b X d lam (G₁ - G₂)) ▸
        mul_le_mul_of_nonneg_right hC2_div hW2
    dsimp only [C_1]; linarith
  have hU_dist : ∀ k : ℕ, boxWeightedSup a₀ b X d lam (U_box - (seq k).1) ≤
      (1 / 4 : ℝ) ^ k * boxWeightedSup a₀ b X d lam (U_box - (seq 0).1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [boxWeightedSup_congr (f := U_box - (seq (k + 1)).1) (g := T_box U_box - T_box (seq k).1)
        fun q hq ↦ by rw [Pi.sub_apply, Pi.sub_apply, hU_eq q hq], pow_succ', mul_assoc]
      exact (hT_contr U_box (seq k).1 hU_cont (hseq_prop k).1).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  let D_v := boxWeightedSup a₀ b X d lam ((seq 1).1 - (seq 0).1)
  let D_G := boxWeightedSup a₀ b X d lam ((seq 1).2 - (seq 0).2)
  have hC1_nn : 0 ≤ C_1 := add_nonneg (mul_nonneg (by positivity) (le_max_left _ _))
    (mul_nonneg (by positivity) (le_max_left _ _))
  have hv_step : ∀ k : ℕ, boxWeightedSup a₀ b X d lam ((seq (k + 1)).1 - (seq k).1) ≤
      (1 / 4 : ℝ) ^ k * D_v := by
    intro k; induction k with
    | zero => simp [D_v]
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hT_contr (seq (k + 1)).1 (seq k).1 (hseq_prop (k + 1)).1 (hseq_prop k).1).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hG_step : ∀ k : ℕ, boxWeightedSup a₀ b X d lam ((seq (k + 1)).2 - (seq k).2) ≤
      (D_G + 4 * C_1 * D_v) * (1 / 2 : ℝ) ^ k := by
    intro k; induction k with
    | zero =>
      have := boxWeightedSup_nonneg a₀ b X d lam ((seq 1).1 - (seq 0).1); simp [D_G]; nlinarith
    | succ k ih =>
      have h1 := hD_contr (seq (k + 1)).1 (seq k).1 (seq (k + 1)).2 (seq k).2
        (hseq_prop (k + 1)).1 (hseq_prop k).1 (hseq_prop (k + 1)).2.1 (hseq_prop k).2.1
      have hDv : 0 ≤ D_v := boxWeightedSup_nonneg _ _ _ _ _ _
      have hDG : 0 ≤ D_G := boxWeightedSup_nonneg _ _ _ _ _ _
      have hpow : (1 / 4 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k := by gcongr; norm_num
      have h2 : C_1 * boxWeightedSup a₀ b X d lam ((seq (k + 1)).1 - (seq k).1) ≤
          C_1 * D_v * (1 / 2 : ℝ) ^ k :=
        (mul_le_mul_of_nonneg_left (hv_step k) hC1_nn).trans
          ((by gcongr : C_1 * ((1 / 4 : ℝ) ^ k * D_v) ≤ C_1 * ((1 / 2 : ℝ) ^ k * D_v)).trans_eq
            (by ring))
      have h3 := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
      exact (h1.trans (add_le_add h2 h3)).trans (by rw [pow_succ]; nlinarith)
  let E_b := Real.exp (lam * (b - a₀))
  have hunweight : ∀ {F : Type} [NormedAddCommGroup F] {f : BoxE n → F},
      ContinuousOn f BS → ∀ q ∈ BS, ‖f q‖ ≤ E_b * boxWeightedSup a₀ b X d lam f := fun hf q hq ↦
    (norm_le_unweight_boxWeightedSup (lam := lam) hf hq).trans <| mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hq.1.2 a₀) hlam_pos.le))
      (boxWeightedSup_nonneg _ _ _ _ _ _)
  let C_G := E_b * (D_G + 4 * C_1 * D_v)
  have hG_step_pt : ∀ q ∈ BS, ∀ m : ℕ,
      dist ((seq m).2 q) ((seq (m + 1)).2 q) ≤ C_G * (1 / 2 : ℝ) ^ m := fun q hq m ↦ by
    rw [dist_eq_norm, norm_sub_rev]
    exact (hunweight ((hseq_prop (m + 1)).2.1.sub (hseq_prop m).2.1) q hq).trans
      ((mul_le_mul_of_nonneg_left (hG_step m) (Real.exp_pos _).le).trans_eq
        (by dsimp only [C_G]; ring))
  have hG_cauchy : ∀ q ∈ BS, CauchySeq fun k ↦ (seq k).2 q := fun q hq ↦
    cauchySeq_of_le_geometric (1 / 2) C_G (by norm_num) (hG_step_pt q hq)
  let G_lim : BoxE n → (BoxE n →L[ℝ] ℝ) := fun q ↦
    if h : q ∈ BS then (cauchySeq_tendsto_of_complete (hG_cauchy q h)).choose else 0
  have hG_lim_tend : ∀ q ∈ BS, Tendsto (fun k ↦ (seq k).2 q) atTop (𝓝 (G_lim q)) := fun q hq ↦ by
    dsimp only [G_lim]; split_ifs
    exact (cauchySeq_tendsto_of_complete (hG_cauchy q hq)).choose_spec
  have hG_unif_dist : ∀ k : ℕ, ∀ q ∈ BS,
      ‖(seq k).2 q - G_lim q‖ ≤ 2 * C_G * (1 / 2 : ℝ) ^ k := fun k q hq ↦ by
    have hle := dist_le_of_le_geometric_of_tendsto (1 / 2) C_G (by norm_num)
      (hG_step_pt q hq) (hG_lim_tend q hq) k
    rw [dist_eq_norm] at hle; exact hle.trans_eq (by ring)
  have h0_G : Tendsto (fun k : ℕ ↦ 2 * C_G * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * C_G)
  have hG_unif : TendstoUniformlyOn (fun k ↦ (seq k).2) G_lim atTop BS := by
    rw [Metric.tendstoUniformlyOn_iff]; intro r hr
    filter_upwards [(tendsto_order.mp h0_G).2 r hr] with k hk q hq
    rw [dist_eq_norm, norm_sub_rev]; exact (hG_unif_dist k q hq).trans_lt hk
  have hG_cont : ContinuousOn G_lim BS :=
    hG_unif.continuousOn (Eventually.of_forall fun k ↦ (hseq_prop k).2.1).frequently
  have hV_tend : ∀ q ∈ BS, Tendsto (fun k ↦ (seq k).1 q) atTop (𝓝 (U_box q)) := fun q hq ↦ by
    rw [Metric.tendsto_atTop]; intro r hr
    let D₀ := E_b * boxWeightedSup a₀ b X d lam (U_box - (seq 0).1)
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * D₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_const D₀
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp h0).2 r hr)
    refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_eq_norm, norm_sub_rev]
    exact ((hunweight (hU_cont.sub (hseq_prop k).1) q hq).trans
      ((mul_le_mul_of_nonneg_left (hU_dist k) (Real.exp_pos _).le).trans_eq
        (by dsimp only [D₀]; ring))).trans_lt (hN k hk)
  refine ⟨G_lim, hG_cont, fun q hq ↦ ?_⟩
  rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]; intro r hr
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hG_cont q hq) (r / 3) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp h0_G).2 (r / 3) (by linarith))
  refine ⟨δ, hδ_pos, fun p hp hdp ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, abs_norm]
  have hmv_k : ∀ k ≥ N, ‖(seq k).1 p - (seq k).1 q - G_lim q (p - q)‖ ≤ (2 * r / 3) * ‖p - q‖ := by
    intro k hk
    refine (convex_boxSet.inter (convex_ball q δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun x (hx : x ∈ BS ∩ Metric.ball q δ) ↦
        ((hseq_prop k).2.2 x hx.1).mono Set.inter_subset_left)
      (fun x (hx : x ∈ BS ∩ Metric.ball q δ) ↦ ?_) ⟨hq, Metric.mem_ball_self hδ_pos⟩ ⟨hp, hdp⟩
    have h1 := (hG_unif_dist k x hx.1).trans (hN k hk).le
    have h2 : ‖G_lim x - G_lim q‖ ≤ r / 3 := by simpa only [dist_eq_norm] using (hδ hx.1 hx.2).le
    have : ‖(seq k).2 x - G_lim q‖ ≤ ‖(seq k).2 x - G_lim x‖ + ‖G_lim x - G_lim q‖ := by
      simpa using norm_add_le ((seq k).2 x - G_lim x) (G_lim x - G_lim q)
    linarith
  have hmv : ‖U_box p - U_box q - G_lim q (p - q)‖ ≤ (2 * r / 3) * ‖p - q‖ :=
    le_of_tendsto ((((hV_tend p hp).sub (hV_tend q hq)).sub tendsto_const_nhds).norm)
      (eventually_atTop.mpr ⟨N, hmv_k⟩)
  by_cases hpq : ‖p - q‖ = 0
  · simp [hpq, hr]
  · have hpq_pos : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpq)
    calc ‖p - q‖⁻¹ * ‖U_box p - U_box q - G_lim q (p - q)‖
        ≤ ‖p - q‖⁻¹ * ((2 * r / 3) * ‖p - q‖) :=
          mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr hpq_pos.le)
      _ = 2 * r / 3 := by field_simp [hpq_pos.ne']
      _ < r := by linarith

/-! ### Section 3: Global Joint $C^1$ Regularity Away from the Point-Source Singularity -/

/-- Joint $C^1$ regularity (`ContDiffOn ℝ 1`) away from the point-source singularity
$\{\mathbf{x} = \mathbf{x}_\alpha\}$ for any continuous solution of the forward radiative
transport integral equation `(2.25)`. -/
theorem contDiffOn_of_eq_rteIntegralRHS {n : ℕ} {A a b d ε : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hε : 0 < ε)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cd : ContDiff ℝ (2 : ℕ∞) μa) (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs)
    (hμa0 : ∀ z ∉ rtePrism n A a b, μa z = 0) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cd : ContDiffOn ℝ (1 : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
      (rteSlab n b ×ˢ Set.Icc (-d) d))
    (hu_eq : ∀ x ∈ rteSlab n b, ∀ α ∈ Set.Icc (-d) d,
      u x α = rteIntegralRHS n d ε μa μs K u x α) :
    ContDiffOn ℝ (1 : ℕ∞) (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
      {q ∈ rteSlab n b ×ˢ Set.Icc (-d) d | q.1 ≠ rteSourcePoint n q.2} := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
    {q ∈ rteSlab n b ×ˢ Set.Icc (-d) d | q.1 ≠ rteSourcePoint n q.2}
  let U : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → ℝ := fun q ↦ u q.1 q.2
  intro q₀ hq₀
  rcases lt_or_ge (q₀.1 (Fin.last n)) a with hlt | hge
  · -- Case 1: `y₀ < a`, where `u = rteBallisticRadiance`
    let V₁ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) := {q | q.1 (Fin.last n) < a}
    have hV₁_open : IsOpen V₁ :=
      isOpen_lt ((PiLp.continuous_apply 2 _ (Fin.last n)).comp continuous_fst) continuous_const
    have hnhds : S ∩ V₁ ∈ 𝓝[S] q₀ :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hV₁_open.mem_nhds hlt))
    have hU_eq_u0 : ∀ q ∈ S ∩ V₁, U q = rteBallisticRadiance n ε q.1 q.2 := by
      intro q hq
      have hq_slab := mem_rteSlab.mp hq.1.1.1
      have hqa : q.1 (Fin.last n) < a := hq.2
      have hc1 : rteIntegratingFactor (rteAttenuation μa μs) q.1 q.2 = 1 :=
        rteIntegratingFactor_eq_one_of_last_le hn
          (fun z hz ↦ rteAttenuation_eq_zero_of_notMem hμa0 hμs0 hz) hq_slab.1 hqa.le q.2
      have hint0 : (∫ t in (0 : ℝ)..1,
          rteIntegratingFactor (rteAttenuation μa μs) (rteRayPoint n q.1 q.2 t) q.2 *
            μs (rteRayPoint n q.1 q.2 t) *
            ∫ β in (-d)..d, K (rteRayPoint n q.1 q.2 t) q.2 β *
              u (rteRayPoint n q.1 q.2 t) β) = 0 := by
        refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hnot : rteRayPoint n q.1 q.2 t ∉ rtePrism n A a b := fun hm ↦ by
          have hlast := (mem_rtePrism.mp hm).2.1
          rw [rteRayPoint_last hn] at hlast; nlinarith [ht.1, ht.2, hq_slab.1, hqa]
        simp [hμs0 _ hnot]
      dsimp only [U]; rw [hu_eq q.1 hq.1.1.1 q.2 hq.1.1.2, rteIntegralRHS_def, hc1, hint0]; simp
    have hu0_cd : ContDiffWithinAt ℝ (1 : ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteBallisticRadiance n ε q.1 q.2) S q₀ :=
      ((contDiffOn_rteBallisticRadiance hε).of_le (by simp) q₀ hq₀.2).mono fun _ h ↦ h.2
    exact hu0_cd.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds hU_eq_u0)
      (hU_eq_u0 q₀ ⟨hq₀, hlt⟩)
  · -- Case 2: `a / 2 < a ≤ y₀`, transfer box Volterra regularity via `boxSplitCLM`
    let a₀ : ℝ := a / 2; have ha₀ : 0 < a₀ := half_pos ha
    have ha₀a : a₀ < a := by dsimp only [a₀]; linarith
    let X : ℝ := max d (‖q₀.1‖ + 1) + 1
    have hdX : d ≤ X := by dsimp only [X]; linarith [le_max_left d (‖q₀.1‖ + 1)]
    let U_box : BoxE n → ℝ := fun q ↦ u (boxJoinCLM n q) q.2.2
    have hU_box_cont : ContinuousOn U_box (BoxSet n a₀ b X d) :=
      hu_cont.comp ((boxJoinCLM n).continuous.prodMk
        (continuous_snd.comp continuous_snd)).continuousOn fun q hq ↦
        ⟨mem_rteSlab.mpr ⟨by rw [boxJoinCLM_last]; exact ha₀.le.trans hq.1.1,
          by rw [boxJoinCLM_last]; exact hq.1.2⟩, hq.2.2⟩
    have hU_box_eq : ∀ q ∈ BoxSet n a₀ b X d, U_box q =
        (rteIntegratingFactor (rteAttenuation μa μs) (boxJoinCLM n q) q.2.2)⁻¹ *
            rteBallisticRadiance n ε (boxJoinCLM n q) q.2.2 +
          (q.1 - a₀) * ∫ t in (0 : ℝ)..1, ∫ β in (-d)..d,
            (μs (boxRay n a₀ q t) *
              (((rteIntegratingFactor (rteAttenuation μa μs) (boxJoinCLM n q) q.2.2)⁻¹ *
                (‖boxJoinCLM n q - rteSourcePoint n q.2.2‖ / q.1) *
                rteIntegratingFactor (rteAttenuation μa μs) (boxRay n a₀ q t) q.2.2) *
                K (boxRay n a₀ q t) q.2.2 β)) *
              U_box (boxNext n a₀ q t β) := by
      intro q hq
      let x := boxJoinCLM n q; let α := q.2.2
      have hy_pos : 0 < q.1 := ha₀.trans_le hq.1.1
      have hx_last : x (Fin.last n) = q.1 := by simp [x]
      have hx_slab : x ∈ rteSlab n b :=
        mem_rteSlab.mpr ⟨hx_last ▸ hy_pos.le, hx_last ▸ hq.1.2⟩
      let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := rteRayPoint n x α
      have hγ_cont : Continuous γ := by
        have : γ = fun s ↦ rteSourcePoint n α + s • (x - rteSourcePoint n α) := by
          ext s k; simp [γ, rteRayPoint_def]
        rw [this]; exact continuous_const.add (continuous_id.smul continuous_const)
      have hγ_slab : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ rteSlab n b := fun s hs ↦ by
        rw [mem_rteSlab, rteRayPoint_last hn, hx_last]
        exact ⟨mul_nonneg hs.1 hy_pos.le, by nlinarith [hs.2, hy_pos, hq.1.2]⟩
      let I : ℝ → ℝ := fun s ↦ rteIntegratingFactor (rteAttenuation μa μs) (γ s) α * μs (γ s) *
        ∫ β in (-d)..d, K (γ s) α β * u (γ s) β
      have hI_cont : ContinuousOn I (Set.Icc (0 : ℝ) 1) := by
        have ha_cont : Continuous (rteAttenuation μa μs) := by
          rw [rteAttenuation_def]; exact hμa_cd.continuous.add hμs_cd.continuous
        have hc_cont : Continuous
            (fun s ↦ rteIntegratingFactor (rteAttenuation μa μs) (γ s) α) := by
          have heq : (fun s ↦ rteIntegratingFactor (rteAttenuation μa μs) (γ s) α) = fun s ↦
              Real.exp (‖γ s - rteSourcePoint n α‖ *
                ∫ τ in (0 : ℝ)..1, rteAttenuation μa μs (rteRayPoint n (γ s) α τ)) := by
            ext s; simp [rteIntegratingFactor_def, rteOpticalDepth_def]
          rw [heq]; refine Real.continuous_exp.comp (((hγ_cont.sub continuous_const).norm).mul ?_)
          have hray_eq : (fun p : ℝ × ℝ ↦ rteRayPoint n (γ p.1) α p.2) = fun p ↦
              rteSourcePoint n α + p.2 • (γ p.1 - rteSourcePoint n α) := by
            ext p k; simp [rteRayPoint_def]
          have hF_c : Continuous
              (fun p : ℝ × ℝ ↦ rteAttenuation μa μs (rteRayPoint n (γ p.1) α p.2)) := by
            change Continuous (rteAttenuation μa μs ∘ fun p : ℝ × ℝ ↦ rteRayPoint n (γ p.1) α p.2)
            rw [hray_eq]
            exact ha_cont.comp (continuous_const.add
              (continuous_snd.smul ((hγ_cont.comp continuous_fst).sub continuous_const)))
          exact continuousOn_univ.mp (continuousOn_parametric_intervalIntegral (S := Set.univ)
            (F := fun s τ ↦ rteAttenuation μa μs (rteRayPoint n (γ s) α τ)) zero_le_one
            (hF_c.continuousOn.mono (Set.subset_univ _)))
        let S₁ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' rteClosedPrism n A a b
        let S₂ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' (rtePrism n A a b)ᶜ
        have hUn : Set.Icc (0 : ℝ) 1 = S₁ ∪ S₂ := by
          ext s; refine ⟨fun hs ↦ ?_, fun h ↦ h.elim And.left And.left⟩
          by_cases hr : γ s ∈ rtePrism n A a b
          · exact Or.inl ⟨hs, rtePrism_subset_rteClosedPrism n A a b hr⟩
          · exact Or.inr ⟨hs, hr⟩
        have h1 : ContinuousOn I S₁ := by
          have hKu : ContinuousOn (fun p : ℝ × ℝ ↦ K (γ p.1) α p.2 * u (γ p.1) p.2)
              (S₁ ×ˢ Set.Icc (-d) d) :=
            (hK_cd.continuousOn.comp
              ((hγ_cont.comp continuous_fst).prodMk
                (continuous_const.prodMk continuous_snd)).continuousOn
              fun _ (hp : _ ∈ S₁ ×ˢ Set.Icc (-d) d) ↦ ⟨hp.1.2, ⟨hq.2.2, hp.2⟩⟩).mul
              (hu_cont.comp ((hγ_cont.comp continuous_fst).prodMk continuous_snd).continuousOn
                fun _ (hp : _ ∈ S₁ ×ˢ Set.Icc (-d) d) ↦ ⟨hγ_slab _ hp.1.1, hp.2⟩)
          exact ((hc_cont.mul (hμs_cd.continuous.comp hγ_cont)).continuousOn).mul
            (continuousOn_parametric_intervalIntegral (by linarith) hKu)
        have h2 : ContinuousOn I S₂ :=
          (continuousOn_const (c := (0 : ℝ))).congr fun _ hs ↦ by simp [I, hμs0 _ hs.2]
        exact hUn ▸ h1.union_of_isClosed h2
          (isClosed_Icc.inter ((isClosed_rteClosedPrism n A a b).preimage hγ_cont))
          (isClosed_Icc.inter ((isOpen_rtePrism n A a b).isClosed_compl.preimage hγ_cont))
      let s₀ : ℝ := a₀ / q.1
      have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ha₀.le hy_pos.le, (div_le_one hy_pos).mpr hq.1.1⟩
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hI_cont.mono (Set.Icc_subset_Icc_right hs₀_mem.2)).intervalIntegrable_of_Icc hs₀_mem.1)
        ((hI_cont.mono (Set.Icc_subset_Icc_left hs₀_mem.1)).intervalIntegrable_of_Icc hs₀_mem.2)
      have hzero : ∫ s in (0 : ℝ)..s₀, I s = 0 := by
        refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le hs₀_mem.1] at hs
        have hnot : γ s ∉ rtePrism n A a b := fun hm ↦ by
          have hlast := (mem_rtePrism.mp hm).2.1; rw [rteRayPoint_last hn, hx_last] at hlast
          have := (mul_le_mul_of_nonneg_right hs.2 hy_pos.le).trans_eq
            (div_mul_cancel₀ a₀ hy_pos.ne')
          linarith
        simp [I, hμs0 _ hnot]
      have hsub := intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (f := I)
        ((q.1 - a₀) / q.1) s₀
      have hhi : (q.1 - a₀) / q.1 * 1 + s₀ = 1 := by dsimp only [s₀]; field_simp [hy_pos.ne']; ring
      rw [mul_zero, zero_add, hhi] at hsub
      have hI_eq : (∫ s in (0 : ℝ)..1, I s) = ((q.1 - a₀) / q.1) *
          ∫ t in (0 : ℝ)..1, I ((a₀ + t * (q.1 - a₀)) / q.1) := by
        rw [← hsplit, hzero, zero_add, ← hsub]; congr 1
        exact intervalIntegral.integral_congr fun t _ ↦ congrArg I
          (by dsimp only [s₀]; field_simp [hy_pos.ne']; ring)
      have hjoin_next : ∀ t β, boxJoinCLM n (boxNext n a₀ q t β) = boxRay n a₀ q t := fun t β ↦ by
        ext k; refine Fin.lastCases ?_ (fun _ ↦ by rw [boxJoinCLM_castSucc]; rfl) k
        rw [boxJoinCLM_last, boxRay_last hn a₀ hy_pos.ne' t]; rfl
      dsimp only [U_box]; rw [hu_eq x hx_slab α hq.2.2, rteIntegralRHS_def]
      change (rteIntegratingFactor (rteAttenuation μa μs) x α)⁻¹ *
          ((‖x - rteSourcePoint n α‖ * ∫ s in (0 : ℝ)..1, I s) +
            rteBallisticRadiance n ε x α) = _
      rw [hI_eq, mul_add, add_comm]; congr 1
      calc (rteIntegratingFactor (rteAttenuation μa μs) x α)⁻¹ *
            (‖x - rteSourcePoint n α‖ * (((q.1 - a₀) / q.1) *
              ∫ t in (0 : ℝ)..1, I ((a₀ + t * (q.1 - a₀)) / q.1)))
          = (q.1 - a₀) * (((rteIntegratingFactor (rteAttenuation μa μs) x α)⁻¹ *
              (‖x - rteSourcePoint n α‖ / q.1)) *
              ∫ t in (0 : ℝ)..1, I ((a₀ + t * (q.1 - a₀)) / q.1)) := by ring
        _ = _ := by
            congr 1; rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp only [I, γ]
            have hray : rteRayPoint n x α ((a₀ + t * (q.1 - a₀)) / q.1) = boxRay n a₀ q t := rfl
            rw [hray, ← mul_assoc, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun β _ ↦ ?_
            rw [hjoin_next t β]; dsimp only [boxNext, x, α]; ring
    obtain ⟨G_lim, hG_cont, hG_deriv⟩ := contDiffOn_boxSet_of_eq hn hA hab ha₀ (ha₀a.trans hab)
      hd hε hdX hμa_cd hμs_cd hμs0 hK_cd hU_box_cont hU_box_eq
    let W := boxSplitCLM n ⁻¹' BoxSet n a₀ b X d
    let O : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
      {q | a₀ < q.1 (Fin.last n)} ∩ ⋂ i : Fin n, {q | q.1 i.castSucc ∈ Set.Ioo (-X) X}
    have hO_open : IsOpen O :=
      (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ (Fin.last n)).comp continuous_fst))
        |>.inter (isOpen_iInter_of_finite fun i ↦
          isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ i.castSucc).comp continuous_fst))
    have hq₀_O : q₀ ∈ O := ⟨ha₀a.trans_le hge, Set.mem_iInter.mpr fun i ↦ abs_lt.mp <|
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q₀.1 i.castSucc :
        |q₀.1 i.castSucc| ≤ ‖q₀.1‖).trans_lt
      (by dsimp only [X]; linarith [le_max_right d (‖q₀.1‖ + 1)])⟩
    have hSO_sub : S ∩ O ⊆ W := fun q hq ↦ ⟨⟨hq.2.1.le, (mem_rteSlab.mp hq.1.1.1).2⟩,
      fun i _ ↦ Set.Ioo_subset_Icc_self (Set.mem_iInter.mp hq.2.2 i), hq.1.1.2⟩
    let G' : EuclideanSpace ℝ (Fin (n + 1)) × ℝ →
        (EuclideanSpace ℝ (Fin (n + 1)) × ℝ →L[ℝ] ℝ) :=
      fun q ↦ (G_lim (boxSplitCLM n q)).comp (boxSplitCLM n)
    have hU_W_deriv : ∀ q ∈ W, HasFDerivWithinAt U (G' q) W q := fun q hq ↦ by
      have heq : U = U_box ∘ boxSplitCLM n := by
        ext p; dsimp only [U, U_box, Function.comp_def]; rw [boxJoinCLM_boxSplitCLM]; rfl
      rw [heq]
      exact (hG_deriv (boxSplitCLM n q) hq).comp q (boxSplitCLM n).hasFDerivAt.hasFDerivWithinAt
        fun _ h ↦ h
    have hU_W : ContDiffOn ℝ (1 : ℕ∞) U W := by
      change ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) U W
      rw [contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
      exact fun q hq ↦ ⟨W, by rw [Set.insert_eq_of_mem hq]; exact self_mem_nhdsWithin, by simp, G',
        hU_W_deriv, contDiffOn_zero.mpr
          ((hG_cont.comp (boxSplitCLM n).continuous.continuousOn fun _ h ↦ h).clm_comp
            continuousOn_const)⟩
    exact (hU_W q₀ (hSO_sub ⟨hq₀, hq₀_O⟩)).mono_of_mem_nhdsWithin <| Filter.mem_of_superset
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO_open.mem_nhds hq₀_O))) hSO_sub

end Papers.arxiv_2206_11675
